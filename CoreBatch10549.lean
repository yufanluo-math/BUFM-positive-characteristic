import CoreBatch10301
import CoreBatch00118
import BUFM.TraceSeparation
import CoreBatch10289
import CoreBatch10352
import CoreBatch10320
import BUFM.EigenFamily
import CoreBatch00673
import CoreBatch00571
import CoreBatch10517
import CoreBatch00127
import CoreBatch10492
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Index


-- RedGAverage
section


/-! # Vanishing of the two first cohomology groups by a normalized sum -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.LargeResidual.Auxiliary
open Matrix Module IsLocalRing Reduction SingleBlock
open scoped Classical
universe u
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 185000

variable {ι F : Type u} [Field F] [Fintype ι] [LinearOrder ι] {H : Subgroup (GL ι F)}
    [Fintype H]

theorem scalar_zero (hc : (Fintype.card H : F) ≠ 0)
    (f : H → F) (hf : ∀ g h, f (g*h) = f g + f h) (g : H) : f g = 0 := by
  have he : ∑ h, f (g*h) = ∑ h, f h := Equiv.sum_comp (Equiv.mulLeft g) f
  simp only [hf,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at he
  exact (mul_eq_zero.mp (add_eq_right.mp he)).resolve_left hc

theorem adjoint_zero (hc : (Fintype.card H : F) ≠ 0)
    (f : H → Matrix ι ι F) (ht : ∀ g, (f g).trace = 0)
    (hf : ∀ g h, f (g*h) = f g + adjoint H g (f h)) :
    ∃ A : Matrix ι ι F, A.trace = 0 ∧ ∀ g, f g = adjoint H g A - A := by
  let B := ∑ h, f h
  let a := (Fintype.card H : F)
  refine ⟨(-a⁻¹) • B,?_,fun g ↦ ?_⟩
  · simp only [B,trace_smul,trace_sum,ht,Finset.sum_const_zero,smul_zero]
  have he : ∑ h, f (g*h) = ∑ h, f h := Equiv.sum_comp (Equiv.mulLeft g) f
  simp only [hf,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ] at he
  have he' : a • f g + adjoint H g B = B := by
    simpa only [a,B,Nat.cast_smul_eq_nsmul,adjoint,Matrix.mul_sum,Matrix.sum_mul] using he
  have hs : adjoint H g B - B = -(a • f g) := by
    apply sub_eq_iff_eq_add.mpr
    simpa only [neg_add_cancel_left] using congrArg (fun X ↦ -(a • f g) + X) he'
  have ha : adjoint H g ((-a⁻¹) • B) = (-a⁻¹) • adjoint H g B := by
    rw [adjoint,Matrix.mul_smul,Matrix.smul_mul];rfl
  rw [ha,← smul_sub,hs,neg_smul,smul_neg,neg_neg,inv_smul_smul₀ hc]

end BUFM.PositiveBG.SinglePlace.LargeResidual.Auxiliary
end

end


-- RedGSpan
section




/-! # The span and trace-zero fixed-space conditions from Burnside density -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.LargeResidual.Auxiliary
open Matrix Module IsLocalRing Reduction SingleBlock
open scoped Classical
universe u
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 185000

variable {ι F : Type u} [Field F] [Fintype ι] [LinearOrder ι] {H : Subgroup (GL ι F)}

def groupMatrices (H : Subgroup (GL ι F)) : Set (Matrix ι ι F) :=
  Set.range (fun g : H ↦ g.val.val)

theorem full_span [IsAlgClosed F] (hs : Simple H) :
    Submodule.span F (groupMatrices H) = ⊤ := by
  let a := SingleBlock.action.comp H.subtype
  let e := Matrix.toLinAlgEquiv' (R:=F) (n:=ι)
  have hi : ∀ W, Reduction.Preserves a W → W = ⊥ ∨ W = ⊤ :=
    fun W hw ↦ hs W (fun x hx ↦ hw ⟨x,hx⟩)
  have he := Density.image_spanning a hi
  apply Submodule.eq_top_iff'.mpr
  intro X
  have hx : e X ∈ Submodule.span F (Set.range a) := by rw [he]; trivial
  have eq : Set.range a = e.toLinearMap '' groupMatrices H :=
    Set.range_comp (f := fun g : H ↦ g.val.val) (g := e.toLinearMap)
  rw [eq,← Submodule.map_span] at hx
  obtain ⟨Y,hy,heq⟩ := hx
  exact e.injective heq ▸ hy

theorem fixed_zero (hn : (Fintype.card ι : F) ≠ 0) (i : ι)
    (hs : Submodule.span F (groupMatrices H) = ⊤) (A : Matrix ι ι F) (ht : A.trace = 0)
    (ha : ∀ g, adjoint H g A = A) : A = 0 := by
  have hc (X : Matrix ι ι F) : Commute A X := by
    have hx : X ∈ Submodule.span F (groupMatrices H) := by rw [hs]; trivial
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨g,rfl⟩ := h
      have h := congrArg (fun B ↦ B * g.val.val) (ha g)
      exact (show g.val.val * A = A * g.val.val by
        simpa only [adjoint,mul_assoc,show g.val⁻¹.val*g.val.val = 1 from g.val.inv_val,mul_one] using h).symm
    | zero => exact Commute.zero_right _
    | add _ _ _ _ x y => exact x.add_right y
    | smul c _ _ h => exact h.smul_right c
  have he := Patch.scalar_of_commutes i hc
  rw [he,trace_smul,trace_one,smul_eq_mul] at ht
  rw [he,(mul_eq_zero.mp ht).resolve_right hn,zero_smul]

end BUFM.PositiveBG.SinglePlace.LargeResidual.Auxiliary
end

end


-- RedGAdequacy
section




/-! # Adequacy of simple finite images of order prime to the residue characteristic -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.LargeResidual.Auxiliary
open Matrix Module IsLocalRing Reduction SingleBlock
open scoped Classical
universe u
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 185000

def RegularOrder {G : Type u} [Group G] (ℓ : ℕ) (g : G) : Prop :=
  ∃ m : ℕ, ℓ.Coprime m ∧ g^m = 1

theorem RegularOrder.coprime {G : Type u} [Group G] {ℓ : ℕ} {g : G}
    (h : RegularOrder ℓ g) : ℓ.Coprime (orderOf g) := by
  obtain ⟨m,hc,hm⟩ := h
  exact hc.of_dvd_right (orderOf_dvd_of_pow_eq_one hm)

def Criterion.{a} : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {ι F : Type a} [Fintype ι] [LinearOrder ι]
    [Field F] [CharP F ℓ] [IsAlgClosed F] {H : Subgroup (GL ι F)}, Finite H →
    0 < Fintype.card ι → Fintype.card ι < ℓ → Simple H →
      (∀ g : H, RegularOrder ℓ g) → Adequate H ℓ

theorem criterion : Criterion.{u} := by
  intro ℓ hp ι F _ _ _ _ _ H hH hn hl hs ho
  letI := Fintype.ofFinite H
  have hcard : (Fintype.card H : F) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff F ℓ]
    intro hd
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card ℓ hd
    have ht := (ho x).coprime
    rw [hx,hp.out.coprime_iff_not_dvd] at ht
    exact ht (dvd_refl _)
  have hd : (Fintype.card ι : F) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff F ℓ _).mp (Nat.not_dvd_of_pos_of_lt hn hl)
  have hspan := full_span hs
  refine ⟨scalar_zero hcard,adjoint_zero hcard,
    fixed_zero hd (Fintype.card_pos_iff.mp hn).some hspan,?_⟩
  refine top_unique (hspan.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨g,rfl⟩
  exact ⟨g,(ho g).coprime.symm,rfl⟩

theorem Criterion.pass (h : Criterion.{u}) : Criterion.{u} := h

end BUFM.PositiveBG.SinglePlace.LargeResidual.Auxiliary
end

end


-- RedGInduced
section



/-! # Order control on cyclically induced characters and on changes of basis -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.LargeResidual.Auxiliary
open Matrix Module IsLocalRing Reduction SingleBlock
open scoped Classical
universe u
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 185000

open Induction
variable {G ι k : Type u} [Group G] [Fintype ι] [LinearOrder ι] [Field k]
    {ℓ : ℕ} {σ : G →* Equiv.Perm ι} {c : G} {o : ι}

def OrderControl {X : Type u} (ℓ : ℕ) (s : X → GL ι k) : Prop :=
  Fintype.card ι < ℓ → ∀ g, RegularOrder ℓ (s g)

theorem RegularOrder.map {G' : Type u} [Group G'] {g : G}
    (h : RegularOrder ℓ g) (f : G →* G') : RegularOrder ℓ (f g) := by
  obtain ⟨m,hm,hg⟩ := h
  exact ⟨m,hm,by rw [← map_pow,hg,map_one]⟩

theorem OrderControl.change {X : Type u} {s t : X → GL ι k}
    (hs : OrderControl ℓ s) (P : GL ι k)
    (h : ∀ g, (t g).val * P.val = P.val * (s g).val) : OrderControl ℓ t := by
  intro hl g
  have ht : t g * P = P * s g := Units.ext (h g)
  have he : t g = (MulAut.conj P).toMonoidHom (s g) := by
    change t g = P * s g * P⁻¹
    rw [← ht,mul_assoc,mul_inv_cancel,mul_one]
  rw [he]
  exact (hs hl g).map _

variable [Fact ℓ.Prime] [Finite k] [CharP k ℓ]

theorem order_units (k : Type u) [Field k] [Finite k] [CharP k ℓ] :
    ℓ.Coprime (Nat.card kˣ) := by
  letI := Fintype.ofFinite k
  obtain ⟨r,hp,hr⟩ := FiniteField.card k ℓ
  rw [Nat.card_units,Nat.card_eq_fintype_card,hr]
  have hc := (Nat.coprime_self_sub_right (pow_pos hp.pos r.val)).mpr (Nat.coprime_one_right _)
  exact hc.of_dvd_left (dvd_pow_self _ r.property.ne')

theorem order_induce (s : Section σ c o) (η : σ.ker →* kˣ) :
    OrderControl ℓ (s.induce η) := by
  intro hl g
  let n := (Fintype.card ι).factorial
  have hp : ℓ.Prime := Fact.out
  have hn : ℓ.Coprime n := hp.coprime_iff_not_dvd.mpr
    (mt hp.dvd_factorial.mp (not_le.mpr hl))
  have hg : g^n ∈ σ.ker := by
    rw [MonoidHom.mem_ker,map_pow]
    simpa only [Fintype.card_perm,n] using (pow_card_eq_one (x:=σ g))
  let x : σ.ker := ⟨g^n,hg⟩
  refine ⟨n*Nat.card kˣ,hn.mul_right (order_units k),?_⟩
  rw [pow_mul,← map_pow]
  apply Units.ext
  change ((s.induce η x.val) ^ Nat.card kˣ).val = (1:Matrix ι ι k)
  rw [Units.val_pow_eq_pow_val,s.diagonal_at η x,Matrix.diagonal_pow]
  refine Eq.trans (congrArg Matrix.diagonal (funext ?_)) Matrix.diagonal_one
  intro i
  exact (Units.val_pow_eq_pow_val _ _).symm.trans
    (congrArg Units.val (pow_card_eq_one' (x:=η (s.shift x.val i))))

end BUFM.PositiveBG.SinglePlace.LargeResidual.Auxiliary
end

end


-- RedGRefine
section




/-! # Retaining order information in the residual premise of ordinary lifting -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke SingleBlock Reduction.Avoidance Dwork.Binary
open LargeResidual.Auxiliary
universe u
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 195000
open scoped Classical

def RealParameters.withOrder (R : RealParameters.{u}) : RealParameters.{u} where
  ordinary := R.ordinary
  cusp := R.cusp
  residual := fun {ℓ} [_] {_ _} [_] [_] [_] [_] [_] {_} [_] [_] s ↦
    R.residual (ℓ:=ℓ) s ∧ OrderControl ℓ s

theorem RealParameters.invariant.withOrder {R : RealParameters.{u}} (h : R.invariant) :
    R.withOrder.invariant := by
  intro ℓ _ K k _ _ _ _ _ ι _ _ S T hs P hP
  exact ⟨h hs.1 P hP,hs.2.change P hP⟩

theorem Induction.Recognition.withOrder {R : RealParameters.{u}} (h : Recognition R) :
    Recognition R.withOrder := by
  intro ℓ _ K ι k _ _ _ _ _ _ _ o σ c θ s hK hℓ he ha hc
  exact ⟨h s hK hℓ he ha hc,order_induce s _⟩

namespace Induction.InductionSpectrum

variable (D : InductionSpectrum.{u})

def orderedOrdinary (R : RealParameters.{u}) := (D.ordinary R).withOrder

def orderedReal (R : RealParameters.{u}) := (D.real R).withOrder

theorem ordered_recognize (H : D.CyclicLaws) (R : RealParameters.{u}) :
    Recognition (D.orderedReal R) := Recognition.withOrder (D.recognize H R)

theorem ordered_lifting (A : Arithmetic.{u}) (R : RealParameters.{u})
    (h : (D.orderedOrdinary R).lifting) : (D.orderedReal R).lifting := by
  intro ℓ _ K E Ω _ _ _ _ _ _ _ _ ι _ _ V _ r J κ b i hK hn hℓ hz hb
    hs ht hc hf ho hi hj hr
  exact h hK hn hℓ hz hb hs ht hc hf ho hi hj ⟨D.ordinary_lift A hr.1,hr.2⟩

theorem ordered_laws (A : Arithmetic.{u}) (R : RealParameters.{u}) {B : Parameters.{u}}
    {A₀ : Spectra.{u}} (h : (D.orderedOrdinary R).lifting) (ht : R.galois B A₀) :
    RealParameterLaws (D.orderedReal R) B A₀ :=
  ⟨RealParameters.invariant.withOrder (D.invariant R),D.ordered_lifting A R h,ht⟩

end Induction.InductionSpectrum

end SinglePlace
end BUFM.PositiveBG
end

end


-- RedGCyclotomic
section


/-! # The actual cyclotomic image underlying ordinary lifting -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.LargeResidual.Auxiliary
open Matrix Module IsLocalRing Reduction SingleBlock
open scoped Classical
universe u
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 185000

open Primes AuxiliaryPrime Dwork.Binary
variable {K ι : Type u} [Field K] [Fintype ι] [LinearOrder ι] {ℓ : ℕ} [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} ℓ}

theorem restricted_adequate (T : Criterion.{u}) (r : GK K →* GL ι V.D)
    (hn : 0 < Fintype.card ι) (hl : 2*(Fintype.card ι + 1) ≤ ℓ)
    (hs : CyclotomicSimple ℓ (latticeBar r)) (ho : OrderControl ℓ (latticeBar r)) :
    Adequate (geometric (restricted r)).range ℓ := by
  have hd : Fintype.card ι < ℓ := by omega
  apply T (finite_geometric (restricted r)) hn hd
  · intro W hW
    apply hs _ (algebraMap (ResidueField V.D) (AlgebraicClosure (ResidueField V.D))) W
    exact fun g x hx ↦ hW _ ⟨g,rfl⟩ x hx
  rintro ⟨_,g,rfl⟩
  obtain ⟨m,hm,hg⟩ := (ho hd g.val).map
    (GeneralLinearGroup.map (algebraMap (ResidueField V.D) (AlgebraicClosure (ResidueField V.D))))
  exact ⟨m,hm,Subtype.ext hg⟩

end BUFM.PositiveBG.SinglePlace.LargeResidual.Auxiliary
end

end


-- RedGOrdinary
section




/-! # Ordinary lifting specialized to the residual class with controlled orders

The ordinary automorphy theorem retains its original hypotheses. Adequacy is
verified only on the restricted image of the specified auxiliary class.
-/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke SingleBlock Reduction.Avoidance Dwork.Binary
open LargeResidual.Auxiliary
universe u
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 195000
open scoped Classical

namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {S : Space B} {A : Spectra.{u}}

open AtCoefficient CutAt BaseChange
variable {Y : OtherSpectra.{u}}

def Space.OrderedTraceLifting (S : Space B) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K] [NumberField K]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {J : GL ι V.D} {κ : ℤ_[ℓ] →+* V.D},
    RealBase K → 0 < Fintype.card ι → 2*(Fintype.card ι+1) ≤ ℓ →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) →
    IntegralSimilitude κ r J → J.valᵀ = -J.val →
    (∀ m, IsLocallyConstant (modLevel r m)) → FiniteRamification r →
    OrdinaryExponents (fieldInc κ) (scalarExtension (base V) r) →
    CyclotomicSimple ℓ (latticeBar r) → OrdinaryResidual S κ (latticeBar r) →
    OrderControl ℓ (latticeBar r) →
    ∃ (e : Closure V.D ≃+* B.C) (π : ParameterData K ι B.C),
      B.real π ∧ MatchesAtGood π e r

theorem ordered_trace_lifting {O : OrdinarySpectrum B}
    (a : Criterion.{u}) (h₁ : FromOrdinaryGalois O S)
    (h₂ : OrdinaryTheorem O) : S.OrderedTraceLifting := by
  intro ℓ _ K _ _ ι _ _ V _ r J κ hK hn hl hz hJ ha hc hf ho hs hw hOrder
  exact h₂ hK hn (by omega) hz hJ ha (LargeResidual.odd κ J ha) hc hf ho
    (LargeResidual.simple r hs) (restricted_adequate a r hn hl hs hOrder)
    (ordinary_model h₁ hK hw)

def Space.OrderedLifting (S : Space B) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K E : Type u} [Field K] [NumberField K]
    [Field E] [CharZero E] [IsAlgClosed E]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {J : GL ι V.D} {κ : ℤ_[ℓ] →+* V.D}
    {b : FractionRing V.D →+* E},
    RealBase K → 0 < Fintype.card ι → 2*(Fintype.card ι+1) ≤ ℓ →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) →
    IntegralSimilitude κ r J → J.valᵀ = -J.val →
    (∀ m, IsLocallyConstant (modLevel r m)) → FiniteRamification r →
    AlgebraicAt (b.comp ((inc V).comp κ)) →
    OrdinaryExponents (b.comp ((inc V).comp κ)) (scalarExtension b r) →
    CyclotomicSimple ℓ (latticeBar r) → OrdinaryResidual S κ (latticeBar r) →
    OrderControl ℓ (latticeBar r) →
    ∃ (j : E ≃+* B.C) (π : ParameterData K ι B.C),
      B.real π ∧ CompatibleAt π ℓ j.toRingHom (scalarExtension b r)


theorem Space.OrderedTraceLifting.full (A : Arithmetic.{u})
    (C : ∀ K : Type u, ∀ [Field K] [NumberField K], Chebotarev K)
    (a : B.RealSystems Y) (h : S.OrderedTraceLifting) : S.OrderedLifting := by
  intro ℓ _ K E _ _ _ _ _ ι _ _ V _ r J κ b hK hn hl hz hJ ha hc hf hb ho hs hπ hOrder
  obtain ⟨q,hq⟩ := compare_closure hb
  obtain ⟨e,π,hP,ht⟩ := h hK hn hl hz hJ ha hc hf (at_closure q hq ho) hs hπ hOrder
  obtain ⟨T,P,hT,he⟩ := realize A (C K) a hK hP κ hs hc ht
  refine ⟨q.symm.trans e,π,hP,ChangeOfRealization.transfer q _ (mapped_conjugacy q hq he) ?_ hT⟩
  intro x
  exact congrArg e (q.symm_apply_apply x)


end Seed
open AtCoefficient CutAt

namespace Form.Catalogue
variable (B : Form.Catalogue.{u})

open SingleBlock AtCoefficient CutAt Reduction.Avoidance

def OrderedLift (D : InductionSpectrum.{u}) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K E : Type u} [Field K] [NumberField K]
    [Field E] [CharZero E] [IsAlgClosed E]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {J : GL ι V.D} {κ : ℤ_[ℓ] →+* V.D}
    {b : FractionRing V.D →+* E},
    RealBase K → 0 < Fintype.card ι → 2*(Fintype.card ι+1) ≤ ℓ →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) →
    IntegralSimilitude κ r J → J.valᵀ = -J.val →
    (∀ m, IsLocallyConstant (modLevel r m)) → FiniteRamification r →
    AlgebraicAt (b.comp ((inc V).comp κ)) →
    OrdinaryAtZero (b.comp ((inc V).comp κ)) (scalarExtension b r) →
    CyclotomicSimple ℓ (latticeBar r) → D.congruent ℓ (latticeBar r) →
    OrderControl ℓ (latticeBar r) →
    ∃ (j : E ≃+* B.C) (π : ParameterData K ι B.C),
      B.real π ∧ CompatibleAt π ℓ j.toRingHom (scalarExtension b r)

theorem ordered_lift {D : InductionSpectrum.{u}} (h : B.OrderedLift D) :
    (D.orderedOrdinary (B.realData D)).lifting := by
  intro ℓ _ K E Ω _ _ _ _ _ _ _ _ ι _ _ V _ r J κ b i hr hn _ hz hb hp ha h₁ h₂ ho _ hs hT
  have hl : 2*(Fintype.card ι+1) ≤ ℓ := by
    simpa only [finrank_top,Module.finrank_pi] using hb E ⊤
  obtain ⟨hc,hj,hu⟩ := ho
  obtain ⟨j,P,hP,hc⟩ := h hr hn hl hz hp ha h₁ h₂ hc hu hs hT.1 hT.2
  let f := j.symm.trans (RingEquiv.ofBijective i hj)
  exact ⟨_,⟨f,P,hP,rfl⟩,hc.move f (fun x ↦ congrArg i (j.symm_apply_apply x))⟩

end Form.Catalogue
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {S : Space B} {A : Spectra.{u}}

theorem ordered_lift (C : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K)
    (hd : S.Top D) (hm : S.Multiplicity) (hg : RealComparison B A) (h : S.OrderedLifting) :
    B.OrderedLift D := by
  intro ℓ _ K E _ _ _ _ _ ι _ _ V _ r J κ b hr hn hl hz hi ha h₁ h₂ hb ho hs hT hOrder
  exact h hr hn hl hz hi ha h₁ h₂ hb (ordinary_order.mp ho) hs (residual (C K) hd hm hg hr (by omega) κ hT) hOrder

end Seed

end SinglePlace
end BUFM.PositiveBG
end

end


-- RedGPencil
section



/-! # The geometric pencil retains the same ordinary condition -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke SingleBlock Reduction.Avoidance Dwork.Binary
open LargeResidual.Auxiliary
universe u
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 195000
open scoped Classical

end SinglePlace
open AuxiliaryPrime SingleBlock AtCoefficient CutAt Isometries SinglePlace
namespace RealCohomology
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 275000

theorem OrdinaryFamilies.ordered_geometric (h : OrdinaryFamilies.{u})
    (B : SinglePlace.Form.Catalogue.{u}) (D : Induction.InductionSpectrum.{u}) :
    GeometricFamilies (D.orderedReal (B.realData D)) := by
  intro p ℓ m _ _ im K ι _ _ _ _ hp hl hd hm hn hq ha hi he hr hz
  cases h hp hl hd hm hn hq ha hi he hr hz with
  | sheaves V W hV π hπ Z hZ S S' full hω hu hv h₁ h₂ ht =>
    refine .sheaves V W hV π hπ Z hZ S S' full hω hu hv h₁ h₂ ?_
    intro F _ _ _ Y hF a ha
    obtain ⟨hb,ho⟩ := ht Y hF a ha
    exact ⟨hb,fun hs ↦ ⟨closed_point S'.κ,Function.bijective_id,ordinary_order.mpr (ho hs)⟩⟩


end RealCohomology
end BUFM.PositiveBG

end


end


-- RedPIdentities
section


/-! # An alternating identity for every finite specialization of the eigen-traces

The characteristic-zero tests are used before specialization. No division
by an integer is made on the operator ring. Fixed left and right factors
between the alternating slots are allowed to depend on the slot.
-/
noncomputable section
namespace BUFM.Patch
open Matrix
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 380000

variable {G : Type u} [Group G]
variable {C : Type v} [Ring C]

def rowSize (n : ℕ) := n*n+1

def slotted {m : ℕ} (l x r : Fin m → G) (b : G) (σ : Equiv.Perm (Fin m)) :=
  (List.ofFn (fun i ↦ l i * x (σ i) * r i)).prod * b

def Alternates (f : G → C) (n : ℕ) : Prop :=
  ∀ (l x r : Fin (rowSize n) → G) (b : G),
    ∑ σ : Equiv.Perm (Fin (rowSize n)), (Equiv.Perm.sign σ : ℤ) •
      f (slotted l x r b σ) = 0

theorem Alternates.change {n : ℕ} {f : G → C} (h : Alternates f n)
    {D : Type*} [Ring D] (β : C →+* D) : Alternates (β ∘ f) n := by
  intro l x r b
  simpa only [map_sum,map_zsmul,map_zero,Function.comp_apply] using
    congrArg β (h l x r b)

variable {K ι : Type u} [Field K] [Fintype ι] [DecidableEq ι]

theorem matrix_alternates (ρ : G →* Matrix ι ι K) :
    Alternates (fun g ↦ (ρ g).trace) (Fintype.card ι) := by
  let m := rowSize (Fintype.card ι)
  intro l x r b
  let A := Matrix ι ι K
  let F : MultilinearMap K (fun _ : Fin m ↦ A) A :=
    (MultilinearMap.mkPiAlgebraFin K m A).compLinearMap
      (fun i ↦ LinearMap.mulLeftRight K (ρ (l i),ρ (r i)))
  let T : A →ₗ[K] K := (Matrix.traceLinearMap ι K K).comp (LinearMap.mulRight K (ρ b))
  let y : Fin m → A := ρ ∘ x
  have hd : ¬ LinearIndependent K y := by
    intro he
    have hh := he.fintype_card_le_finrank
    simp only [A, Module.finrank_matrix,Module.finrank_self, mul_one,Fintype.card_fin,m,rowSize] at hh
    omega
  have he := (MultilinearMap.alternatization (T.compMultilinearMap F)).map_linearDependent y hd
  simp only [MultilinearMap.alternatization_apply,Units.smul_def,MultilinearMap.domDomCongr_apply,
    LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply,LinearMap.mulLeftRight_apply,
    LinearMap.comp_apply, LinearMap.mulRight_apply, Matrix.traceLinearMap_apply,Function.comp_apply,
    slotted,map_mul, MonoidHom.map_list_prod, List.map_ofFn, Function.comp_def,T,F,y] at he ⊢
  exact he

variable {B E : Type u} [CommRing B] [Nonempty ι]
    {q : E → B →+* K} {r : E → G →* Matrix ι ι K} {c : G → ℕ → B}

theorem EigenValues.alternates (h : EigenValues q r c) :
    Alternates (firstCoeff ι c) (Fintype.card ι) := by
  intro l x y b
  apply h.separates
  intro i
  simp only [map_sum,map_zsmul,map_zero,h.trace_at]
  exact matrix_alternates (r i) l x y b

end BUFM.Patch
end

#print axioms BUFM.Patch.EigenValues.alternates


end


-- RedPInterface
section




/-! # Local constancy and simultaneous limits from finite trace recipes -/
noncomputable section
namespace BUFM.Patch
open Marked
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000

/-- Finiteness for the traces which have the actual matrix identity.
The operators themselves may be noncommutative. -/
def RedAll.{a} : Prop :=
  ∀ {G I₀ B : Type a} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [Finite I₀] [Ring B] [Finite B]
    {s : I₀ → G}, Generates s → ∀ n : ℕ,
    ∃ (D : Type a) (Y : G → D), IsLocallyConstant Y ∧
      ∀ f : G → B, IsLocallyConstant f → (∃ c, TraceRelation f n c) → Alternates f n →
        ∀ {x y}, Y x = Y y → f x = f y

end BUFM.Patch
end

noncomputable section
namespace BUFM.Patch.System
open Marked Filter Topology IsLocalRing
universe u
variable {G I₀ : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [Finite I₀] {s : I₀ → G}
variable {S V ι : Type u} [CommRing S] [CommRing V] [Algebra S V]
    [Fintype ι] [DecidableEq ι]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)]
    {I : ℕ → Ideal S} {T : System V ι I}
    {n : ℕ} {t : G → V}


structure RedTraces (T : System V ι I) (t : G → V) (n : ℕ) : Prop where
  recurrence : ∀ j, ∃ c, TraceRelation ((T.act j) ∘ t) n c
  lc : ∀ j, IsLocallyConstant ((T.act j) ∘ t)

  alt : ∀ j, Alternates ((T.act j) ∘ t) n

variable (Z : RedAll.{u}) (hs : Generates s) (h : T.RedTraces t n)
include Z hs h

theorem RedTraces.moving {g : G} {x : ℕ → G} (hx : Tendsto x atTop (𝓝 g)) (k : ℕ) :
    ∀ᶠ j in track, ∃ a : I j ≤ maximalIdeal S ^ k,
      descend a (T.act j (t (x j))) = proj (maximalIdeal S ^ k) (T.op (t g)) := by
  haveI : Finite (S ⧸ maximalIdeal S) := ‹Finite (ResidueField S)›
  haveI := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal S)) k
  let B := Matrix ι ι (S ⧸ maximalIdeal S ^ k)
  obtain ⟨D,Y,ht,H⟩ := Z (B:=B) hs n
  filter_upwards [T.matches_op (t g) k,(hx.eventually (ht.eventually_eq g)).filter_mono track_le]
    with j hj he
  obtain ⟨a,ha⟩ := hj
  obtain ⟨c,hc⟩ := h.recurrence j
  exact ⟨a,(H _ ((h.lc j).comp (descend a)) ⟨_,hc.change (descend a)⟩
      ((h.alt j).change (descend a)) he).trans ha⟩


theorem RedTraces.locally_constant (k : ℕ) :
    IsLocallyConstant (fun x ↦ proj (maximalIdeal S ^ k) (T.op (t x))) := by
  haveI : Finite (S ⧸ maximalIdeal S) := ‹Finite (ResidueField S)›
  haveI := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal S)) k
  let B := Matrix ι ι (S ⧸ maximalIdeal S ^ k)
  obtain ⟨D,Y,ht,H⟩ := Z (B:=B) hs n
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [ht.eventually_eq g] with x hx
  obtain ⟨j,⟨a,ha⟩,⟨b,hb⟩⟩ := ((T.matches_op (t x) k).and (T.matches_op (t g) k)).exists
  obtain ⟨c,hc⟩ := h.recurrence j
  exact ha.symm.trans ((H _ ((h.lc j).comp (descend a)) ⟨_,hc.change (descend a)⟩
      ((h.alt j).change (descend a)) hx).trans hb)


omit Z hs h in
theorem RedTraces.one_precision (h : T.RedTraces t n)
    (Z : RedAll.{u}) (hs : Generates s) (k : ℕ) :
    ∀ᶠ j in track, Simultaneous T t k j := by
  haveI : Finite (S ⧸ maximalIdeal S) := ‹Finite (ResidueField S)›
  haveI := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal S)) k
  let B := Matrix ι ι (S ⧸ maximalIdeal S ^ k)
  obtain ⟨D,Y,ht,H⟩ := Z (B:=B) hs n
  unfold Simultaneous
  apply common_at_finite_range _ ht.range_finite
  · intro j x y he h₀
    obtain ⟨a,ha⟩ := h₀
    obtain ⟨c,hc⟩ := h.recurrence j
    have e₁ := H _ ((h.lc j).comp (descend a)) ⟨_,hc.change (descend a)⟩
      ((h.alt j).change (descend a)) he
    obtain ⟨j',⟨b,hb⟩,⟨d,hd⟩⟩ := ((T.matches_op (t x) k).and (T.matches_op (t y) k)).exists
    obtain ⟨c',hc'⟩ := h.recurrence j'
    have e₂ := H _ ((h.lc j').comp (descend b)) ⟨_,hc'.change (descend b)⟩
      ((h.alt j').change (descend b)) he
    exact ⟨a,e₁.trans (ha.trans ((hb.symm.trans (e₂.trans hd)).symm))⟩
  · exact fun x ↦ T.matches_op (t x) k


end BUFM.Patch.System
end
noncomputable section
namespace BUFM.Patch.System
open MvPolynomial IsLocalRing FirstFrame Filter
universe u
variable {G J S κ : Type u} [CommRing S] [Fintype κ] [DecidableEq κ]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S}
    (T : System (MvPolynomial (G ⊕ J) S) κ I)

variable [Group G] [TopologicalSpace G] {n : ℕ}

omit [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S] [Finite (ResidueField S)] in

theorem words_redTraces (h : T.RedTraces (fun g ↦ X (.inl g)) n) :
    T.tracesOnly.RedTraces X n := by
  have ei (i : ℕ) : (T.tracesOnly.act i) ∘ X = (T.act i) ∘ (fun g ↦ X (.inl g)) := by
    funext g
    change T.act i (words S G J (X g)) = _
    rw [words_X]; rfl
  constructor
  · intro i; rw [ei]; exact h.recurrence i
  · intro i; rw [ei]; exact h.lc i
  intro i; rw [ei]; exact h.alt i
end BUFM.Patch.System
end

noncomputable section
namespace BUFM.Patch
open Matrix IsLocalRing Filter
universe u v w
variable {S V κ : Type u} [CommRing S] [CommRing V] [Algebra S V] [Fintype κ] [DecidableEq κ]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] {I : ℕ → Ideal S} {T : System V κ I}

namespace System
variable {G ι K : Type u} [Group G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B E : ℕ → Type u} [∀ n, CommRing (B n)] [Field K] [IsAlgClosed K] {z : G → V}


namespace Family
variable (H : Family T z ι B E K)


include H

omit [IsAlgClosed K] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] in
theorem redTraces [TopologicalSpace G] (hc : ∀ n, IsLocallyConstant (T.act n ∘ z)) :
    T.RedTraces z (Fintype.card ι) := by
  refine ⟨(H.traces hc).recurrence,hc,fun n ↦ ?_⟩
  rw [show T.act n ∘ z = H.β n ∘ firstCoeff ι (H.c n) from funext (H.eq n)]
  exact (H.eigen n).alternates.change (H.β n)


end Family
end System
end BUFM.Patch
end

#print axioms BUFM.Patch.System.Family.redTraces
#print axioms BUFM.Patch.System.RedTraces.moving
#print axioms BUFM.Patch.System.RedTraces.locally_constant
#print axioms BUFM.Patch.System.RedTraces.one_precision
#print axioms BUFM.Patch.System.words_redTraces


end


-- BDFacts
section


/-! # The precise matrix-group theorems used downstream -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}

/-- Only the two flag assertions and simplicity on the derived group enter
the applications. They are all proved here for the indicated fields. -/
structure FrameFacts.{a} : Prop where
  regular : ∀ {k ι : Type a} [Field k] [Fintype ι] [LinearOrder ι]
    {A M P : GL ι k} {H : Subgroup (GL ι k)} [IsAlgClosed k] [Nonempty ι],
    hull H = H → Simple H → ∀ {g : GL ι k} {d : ℕ},
    Block A → AllPowers M →
    (∀ i, Keeps A (flag P i)) → (∀ i, Keeps M (flag P i)) →
    A ∈ H → 0 < d → M^d ∈ H → g ∈ H.normalizer →
      ∃ z ∈ ⁅H,H⁆, Discriminant.value (z*g).val ≠ 0
  cyclic : ∀ {k ι : Type a} [Field k] [Fintype ι] [LinearOrder ι]
    {A : GL ι k} [IsAlgClosed k] [CharZero k], Block A → ∃ P, ∀ i, Keeps A (flag P i)
  simple : ∀ {k ι : Type a} [Field k] [Fintype ι] [LinearOrder ι]
    {A M P : GL ι k} {H : Subgroup (GL ι k)}, Simple H → A ∈ H → Block A →
    M ∈ H → AllPowers M → (∀ i, Keeps A (flag P i)) → (∀ i, Keeps M (flag P i)) →
      Simple ⁅H,H⁆

theorem frames : FrameFacts.{u} := ⟨@flag_component, @cyclic_flag, @simple_derived⟩

theorem FrameFacts.keep (f : FrameFacts.{u}) : FrameFacts.{u} := f

section
variable [IsAlgClosed k] [Nonempty ι]

theorem regular_frame (L : FrameFacts.{u}) (_E : Reduction.EndDensity.{u,u,u})
    (hc : hull H = H) (_ht : Connected H) (hs : Simple H) {g : GL ι k} {d : ℕ}
    (hu : Block A) (hf : AllPowers M) (hp : ∀ i, Keeps A (flag P i))
    (hm : ∀ i, Keeps M (flag P i)) (hm' : A ∈ H) (hd : 0 < d) (hd' : M^d ∈ H)
    (hg : g ∈ H.normalizer) :
    ∃ z ∈ ⁅H,H⁆, Discriminant.value (z*g).val ≠ 0 :=
  L.regular hc hs hu hf hp hm hm' hd hd' hg

end

variable [CharZero k] [IsAlgClosed k] [Nonempty ι]
theorem regular_power (L : FrameFacts.{u}) (_E : Reduction.EndDensity.{u,u,u})
    (hc : hull H = H) (_ht : Connected H) (hs : Simple H)
    {g : GL ι k} {m d q : ℕ} (hu : Block A)
    (hw : M⁻¹ * A * M = A^q) (hf : AllPowers M)
    (hm : 0 < m) (hm' : A^m ∈ H) (hd : 0 < d) (hd' : M^d ∈ H)
    (hg : g ∈ H.normalizer) :
    ∃ z ∈ ⁅H,H⁆, Discriminant.value (z*g).val ≠ 0 := by
  obtain ⟨Q,hQ⟩ := L.cyclic (hu.power hm)
  exact L.regular hc hs (hu.power hm) hf hQ
    (fun i ↦ hu.frobenius hw hm (hQ i)) hm' hd hd' hg


end BUFM.SingleBlock.Direct
end

end


-- BDOpen
section


/-! # Open subgroups of abelian kernels in all characteristics -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A M P : GL ι k} {H : Subgroup (GL ι k)}

variable {G : Type w} [Group G] {r : G →* GL ι k}
    {Q : Type v} [CommGroup Q] {χ : G →* Q}

section
variable [IsAlgClosed k] [Nonempty ι]

theorem simple_restricted (h : IdentityPart r H) (L : FrameFacts.{u})
    (hr : Simple r.range) (ha : A ∈ H) (hu : Block A) (hM : M ∈ H) (hf : AllPowers M)
    (hp : ∀ i, Keeps A (flag P i)) (hm : ∀ i, Keeps M (flag P i))
    (χ : G →* Q) (V : Subgroup G) [V.FiniteIndex] :
    Simple ((V ⊓ χ.ker).map r) := by
  have hs := L.simple (hr.restrict h.normalized ha hu) ha hu hM hf hp hm
  intro W hw
  exact hs W (fun x hx ↦ hw.on_hull x (h.derived χ V hx))

theorem reg_restricted (h : IdentityPart r H)
    (L : FrameFacts.{u}) (hr : Simple r.range)
    (ha : A ∈ H) (hu : Block A) (hM : M ∈ H) (hf : AllPowers M)
    (hp : ∀ i, Keeps A (flag P i)) (hm : ∀ i, Keeps M (flag P i))
    (χ : G →* Q) (V : Subgroup G) [V.FiniteIndex] (g : G) :
    ∃ t ∈ V ⊓ χ.ker, Discriminant.value (r (t*g)).val ≠ 0 := by
  have hs := hr.restrict h.normalized ha hu
  obtain ⟨Z,hZ,hD⟩ := L.regular h.closed hs hu hf hp hm ha
    Nat.one_pos (by rw [pow_one]; exact hM) (h.normalized (show r g ∈ r.range from ⟨_,rfl⟩))
  obtain ⟨_,⟨t,ht,rfl⟩,he⟩ := descend_discriminant (h.derived χ V hZ) hD
  exact ⟨t,ht,by rw [map_mul]; exact he⟩

end
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [IsAlgClosed k] [Nonempty ι] 

/-- Lemma 3.2, including the case of positive characteristic. The small
element can be taken in a normal subgroup so both coset conventions apply. -/
theorem open_kernel_cosets (L : FrameFacts.{u})
    (hr : Simple r.range) (h : IdentityPart r H)
    (ha : A ∈ H) (hu : Block A) (hM : M ∈ H) (hf : AllPowers M)
    (hp : ∀ i, Keeps A (flag P i)) (hm : ∀ i, Keeps M (flag P i))
    (χ : G →* Q) (U : Subgroup χ.ker) (ho : IsOpen (U : Set χ.ker)) :
    Simple (U.map (r.comp χ.ker.subtype)) ∧
      ∀ g : G, (∃ t ∈ U, (r (t.val * g)).val.charpoly.Separable) ∧
        ∃ t ∈ U, (r (g * t.val)).val.charpoly.Separable := by
  obtain ⟨V,hn,_,hle⟩ := open_in_kernel U ho
  constructor
  · rw [← Subgroup.map_map]
    exact (simple_restricted h L hr ha hu hM hf hp hm χ V).mono (Subgroup.map_mono hle)
  intro g
  obtain ⟨t,ht,he⟩ := reg_restricted h L hr ha hu hM hf hp hm χ V g
  have hs := (Discriminant.separable_iff _).mpr he
  have hi : g⁻¹*t*g ∈ V ⊓ χ.ker := by
    have h₀ := (inferInstance : (V ⊓ χ.ker).Normal).conj_mem _ ht g⁻¹
    rwa [inv_inv] at h₀
  obtain ⟨x,hx,hx'⟩ := hle ht
  obtain ⟨y,hy,hy'⟩ := hle hi
  refine ⟨⟨x,hx,?_⟩,y,hy,?_⟩
  · change x.val = t at hx'
    rwa [hx']
  · change y.val = g⁻¹*t*g at hy'
    rwa [hy',← mul_assoc,mul_inv_cancel_left]


end BUFM.SingleBlock.Direct
end

end


-- BDMonodromy
section



/-! # A regular monodromy operator and all abelian kernel cosets -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}

variable [CharZero k] [IsAlgClosed k] [Nonempty ι]
variable {G : Type w} [Group G] {r : G →* GL ι k} {x y : G}

theorem common_block_flag (L : FrameFacts.{u}) (h : IdentityPart r H)
    {Y : Module.End k (ι → k)} {q : k}
    (hY : Long Y) (he : ∀ z, Y (action (r y) z) = q • action (r y) (Y z))
    (hA : Block (r x)) (hc : Commute Y (action (r x))) (hf : AllPowers (r y)) :
    ∃ (A M P : GL ι k), A ∈ H ∧ Block A ∧ M ∈ H ∧ AllPowers M ∧
      (∀ i, Keeps A (flag P i)) ∧ ∀ i, Keeps M (flag P i) := by
  obtain ⟨a,ha,h₁⟩ := h.some_power x
  obtain ⟨m,hm,h₂⟩ := h.some_power y
  obtain ⟨P,hP⟩ := L.cyclic (hA.power ha)
  refine ⟨_,_,P,h₁,hA.power ha,h₂,?_,fun i ↦ hP i,?_⟩
  · intro i hi
    rw [← pow_mul]
    exact hf _ (Nat.mul_pos hm hi)
  · intro i
    have h' : Commute Y (action ((r x)^a)) := by rw [map_pow];exact hc.pow_right a
    exact (keeps_monodromy hY he (hA.power ha) h' (hP i)).power m

theorem single_monodromy_cosets [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (L : FrameFacts.{u}) (hr : Simple r.range)
    {Y : Module.End k (ι → k)} (hY : Long Y) {q : ℕ} (hq : 1 < q)
    (he : ∀ z, Y (action (r y) z) = (q : k) • action (r y) (Y z))
    {t : k} (ht : t ≠ 0) (m : ℕ) (b : ℕ → k)
    (hA : action (r x) - 1 = t • Y + ∑ i ∈ Finset.range m, b i • Y^(i+2))
    {Q : Type v} [CommGroup Q] (χ : G →* Q) :
    (∀ (V : Subgroup G) [V.FiniteIndex], Simple ((χ.ker ⊓ V).map r)) ∧
    ∀ (U : Subgroup χ.ker), IsOpen (U : Set χ.ker) →
      Simple (U.map (r.comp χ.ker.subtype)) ∧
      ∀ g : G, (∃ t ∈ U, (r (t.val * g)).val.charpoly.Separable) ∧
        ∃ t ∈ U, (r (g * t.val)).val.charpoly.Separable := by
  obtain ⟨H,h⟩ := identity_part r
  obtain ⟨h₁,h₂⟩ := monodromy_unipotent hY ht m b hA
  obtain ⟨A,M,P,ha,hu,hM,hf,hp,hm⟩ :=
    common_block_flag L h hY he h₁ h₂ (all_powers_of_covariance hY hq he)
  refine ⟨?_,open_kernel_cosets L hr h ha hu hM hf hp hm χ⟩
  intro V _
  rw [inf_comm]
  exact simple_restricted h L hr ha hu hM hf hp hm χ V


end BUFM.SingleBlock.Direct
end

end


-- RedECenters
section


/-! # All scalar transvections from a spanning family -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open LinearMap
open scoped MatrixGroups
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

namespace Form
variable {F : Form k V} {H : Subgroup (V ≃ₗ[k] V)} {x y z u v : V} {g h : V ≃ₗ[k] V}

theorem Full.join (hx : F.Full H x) (hy : F.Full H y) (hz : F.Full H z)
    (hxy : F.B x y = 0) (h₁ : F.B x z ≠ 0) (h₂ : F.B y z ≠ 0)
    (h₃ : F.B (x+y) z ≠ 0) : F.Full H (x+y) := by
  have h₄ : F.B (x+z) y ≠ 0 := by
    rw [BilinForm.add_left,hxy,zero_add]
    exact nonzero h₂
  have h₅ : F.B (x+z+y) (-z) ≠ 0 := by
    rw [show x+z+y = x+y+z by abel,BilinForm.neg_right,BilinForm.add_left,F.self,add_zero]
    exact neg_ne_zero.mpr h₃
  have ht := ((hx.add hz h₁).add hy h₄).add hz.neg h₅
  rw [show x+z+y+-z = x+y by abel] at ht
  exact ht

theorem offset {a b s : k} (ha : a ≠ 0) (hs : s ≠ -a / b) : a+s*b ≠ 0 := by
  intro h
  by_cases hb : b = 0
  · rw [hb,mul_zero,add_zero] at h; exact ha h
  apply hs
  rw [eq_div_iff hb]
  linear_combination h

theorem avoid [Fintype k] (hk : 3 < Fintype.card k) (a b : k) :
    ∃ s : k, s ≠ 0 ∧ s ≠ a ∧ s ≠ b := by
  by_contra! hn
  have he : (univ : Finset k) ⊆ {0,a,b} := by
    intro x _
    simp only [mem_insert,mem_singleton]
    by_cases h : x = 0
    · exact .inl h
    by_cases h' : x = a
    · exact .inr (.inl h')
    exact .inr (.inr (hn x h h'))
  have hh := (card_le_card he).trans card_le_three
  rw [card_univ] at hh
  omega

theorem Family.add [Fintype k] (t : F.Family H u) (hk : 3 < Fintype.card k)
    (hd : ∀ v ∈ directions H u, F.Full H v) (hx : F.Full H x)
    (hy : F.Full H y) : F.Full H (x+y) := by
  by_cases hx' : x = 0
  · rwa [hx',zero_add]
  by_cases hy' : y = 0
  · rwa [hy',add_zero]
  by_cases hz' : x+y = 0
  · rw [hz']; exact .zero _ _
  by_cases hxy : F.B x y = 0
  swap
  · exact hx.add hy hxy
  obtain ⟨w,hw,h₁,h₂⟩ := t.connected hx' hy'
  by_cases h₃ : F.B (x+y) w = 0
  swap
  · exact hx.join hy (hd _ hw) hxy h₁ h₂ h₃
  obtain ⟨v,hv,h₄,h₅⟩ := t.connected (right_ne h₁) hz'
  obtain ⟨s,hs,hs₁,hs₂⟩ := avoid hk (-F.B x w / F.B x v) (-F.B y w / F.B y v)
  refine hx.join hy ((hd _ hw).plus (hd _ hv) h₄ s) hxy ?_ ?_ ?_
  · rw [BilinForm.add_right,BilinForm.smul_right]; exact offset h₁ hs₁
  · rw [BilinForm.add_right,BilinForm.smul_right]; exact offset h₂ hs₂
  · rw [BilinForm.add_right,BilinForm.smul_right,h₃,zero_add]; exact mul_ne_zero hs h₅

theorem Family.full [Fintype k] [FiniteDimensional k V] (t : F.Family H u)
    (hk : 3 < Fintype.card k) (hu : F.Full H u) (x : V) : F.Full H x := by
  have hd : ∀ v ∈ directions H u, F.Full H v := by
    intro v hv s
    rw [← mem_scalars,t.constant hv]
    exact hu s
  have hx : x ∈ Submodule.span k (directions H u) :=
    t.span_eq_top.symm ▸ Submodule.mem_top
  exact Submodule.span_induction (p:=fun v _ ↦ F.Full H v)
    hd (.zero _ _) (fun _ _ _ _ ↦ t.add hk hd) (fun s _ _ h ↦ h.scale s) hx

end Form

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEGenerate
section


/-! # Elimination by symplectic transvections -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open LinearMap
open scoped MatrixGroups
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

namespace Form
variable {F : Form k V} {H : Subgroup (V ≃ₗ[k] V)} {x y z u v : V} {g h : V ≃ₗ[k] V}

theorem Iso.difference (hg : F.Iso g) (v y : V) (hy : g y = y) :
    F.B (g v-v) y = 0 := by
  rw [BilinForm.sub_left,sub_eq_zero]
  exact (congrArg (F.B (g v)) hy.symm).trans (hg v y)

theorem switch (hb : F.B y x ≠ 0) (hf : ∀ v, F.Full H v) :
    ∃ f ∈ H, f x = y ∧ ∀ w, F.B (y-x) w = 0 → f w = w := by
  refine ⟨F.tau (y-x) (F.B y x)⁻¹,hf _ _,?_,fun w hw ↦ ?_⟩
  · rw [tau_apply,BilinForm.sub_left,F.self,sub_zero,inv_mul_cancel₀ hb,one_smul]
    abel
  · rw [tau_apply,hw,mul_zero,zero_smul,add_zero]

theorem Family.improve (t : F.Family H u) (hf : ∀ v, F.Full H v)
    (hg : F.Iso g) (hx : g x ≠ x) :
    ∃ f ∈ H, f (g x) = x ∧ ∀ w, g w = w → f w = w := by
  by_cases he : F.B x (g x) = 0
  swap
  · obtain ⟨f,hm,h₁,h₂⟩ := switch he hf
    refine ⟨f,hm,h₁,fun w hw ↦ h₂ _ ?_⟩
    rw [← neg_sub,BilinForm.neg_left,hg.difference _ w hw,neg_zero]
  have hi : g.symm x - x ≠ 0 := by
    rw [sub_ne_zero]
    intro e
    exact hx (by rw [← e,LinearEquiv.apply_symm_apply,e])
  obtain ⟨w,_,h₁,h₂⟩ := t.connected hi (sub_ne_zero.mpr hx.symm)
  let z := g x + (g w - w)
  have h₃ : F.B z (g x) ≠ 0 := by
    apply nonzero
    rw [show z = _ from rfl,BilinForm.add_right,F.self,zero_add,BilinForm.sub_right,hg x w]
    rwa [BilinForm.sub_left] at h₂
  have h₄ : F.B x z ≠ 0 := by
    rw [show z = _ from rfl,BilinForm.add_right,he,zero_add,BilinForm.sub_right]
    have hh := hg (g.symm x) w
    rw [LinearEquiv.apply_symm_apply] at hh
    rw [hh]
    rwa [BilinForm.sub_left] at h₁
  obtain ⟨a,ha,ha',ha₀⟩ := switch h₃ hf
  obtain ⟨b,hb,hb',hb₀⟩ := switch h₄ hf
  refine ⟨b*a,H.mul_mem hb ha,by rw [LinearEquiv.mul_apply,ha',hb'],?_⟩
  intro v hv
  have hw : F.B (z-g x) v = 0 := by
    rw [show z-g x = g w - w by dsimp [z]; abel]
    exact hg.difference _ _ hv
  rw [LinearEquiv.mul_apply,ha₀ v hw]
  apply hb₀
  rw [show x-z = -(g x-x)-(z-g x) by abel,BilinForm.sub_left,BilinForm.neg_left,hw,
    hg.difference _ _ hv,neg_zero,sub_zero]

theorem Family.generate [Finite V] (t : F.Family H u) (hf : ∀ v, F.Full H v)
    (hg : F.Iso g) : g ∈ H := by
  letI : Fintype V := Fintype.ofFinite _
  letI : Finite (V ≃ₗ[k] V) :=
    Finite.of_injective (fun f : V ≃ₗ[k] V ↦ (f : V → V))
      (fun _ _ he ↦ LinearEquiv.ext (congrFun he))
  letI : Fintype H := Fintype.ofFinite H
  let W : H → Finset V := fun a ↦ {v | (a.val * g) v = v}
  obtain ⟨a,_,ha⟩ := exists_max_image (univ : Finset H) (fun b ↦ #(W b)) univ_nonempty
  have he : a.val * g = 1 := by
    apply LinearEquiv.ext
    intro x
    change (a.val*g) x = x
    by_contra hx
    obtain ⟨f,hm,h₁,h₂⟩ := t.improve hf ((t.iso a.property).mul hg) hx
    let b : H := ⟨f*a.val,H.mul_mem hm a.property⟩
    have hh : ∀ v ∈ W a, v ∈ W b := by
      intro v hv
      have hv' := (mem_filter.mp hv).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change ((f * a.val)*g) v = v
      rw [mul_assoc,LinearEquiv.mul_apply,hv',h₂ _ hv']
    have hlt : W a ⊂ W b := by
      refine ⟨hh,fun hn ↦ hx (mem_filter.mp (hn (show x ∈ W b from ?_))).2⟩
      exact mem_filter.mpr ⟨mem_univ _,h₁⟩
    exact not_lt_of_ge (ha b (mem_univ _)) (card_lt_card hlt)
  rw [← inv_eq_of_mul_eq_one_right he]
  exact H.inv_mem a.property

end Form

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedGMinimal
section




/-! # A minimal normal subgroup of a finite soluble group -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 200000

variable {F : Type u} [Group F] {N : Subgroup F}

structure Chief (N : Subgroup F) : Prop where
  ne : N ≠ ⊥
  minimal : ∀ J : Subgroup F, J.Normal → J ≠ ⊥ → J ≤ N → N ≤ J

theorem chief (F : Type u) [Group F] [Finite F] [Nontrivial F] :
    ∃ N : Subgroup F, N.Normal ∧ Chief N := by
  let S : Set (Subgroup F) := {J | J.Normal ∧ J ≠ ⊥}
  obtain ⟨N,⟨hn,ht⟩,hm⟩ := (wellFounded_lt (α:=Subgroup F)).has_min S
    ⟨⊤,inferInstance,top_ne_bot⟩
  exact ⟨N,hn,ht,fun J hj hne hle ↦ Classical.byContradiction (fun h ↦ hm J ⟨hj,hne⟩ ⟨hle,h⟩)⟩

variable [N.Normal] [IsSolvable F]

theorem Chief.comm (c : Chief N) {x y : F} (hx : x ∈ N) (hy : y ∈ N) : x*y = y*x := by
  have ht := IsSolvable.commutator_lt_of_ne_bot c.ne
  have h : ⁅N,N⁆ = ⊥ := by
    by_contra hn
    exact ht.2 (c.minimal _ (Subgroup.commutator_normal N N) hn ht.le)
  exact Subgroup.mem_centralizer_iff.mp
    (Subgroup.commutator_eq_bot_iff_le_centralizer.mp h hy) x hx

def Chief.commGroup (c : Chief N) : CommGroup N :=
  { (inferInstance : Group N) with
    mul_comm := fun x y ↦ Subtype.ext (c.comm x.property y.property) }

theorem Chief.prime [Finite F] (c : Chief N) : ∃ p : ℕ, p.Prime ∧ ∀ x : N, x^p = 1 := by
  haveI : Nontrivial N := N.nontrivial_iff_ne_bot.mpr c.ne
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α:=N)).ne'
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' p hd
  let P : Subgroup F :=
    { carrier := {x | x ∈ N ∧ x^p = 1}
      one_mem' := ⟨N.one_mem,one_pow _⟩
      mul_mem' := by
        rintro x z ⟨hx,hx'⟩ ⟨hz,hz'⟩
        refine ⟨N.mul_mem hx hz,?_⟩
        rw [(show Commute x z from c.comm hx hz).mul_pow,hx',hz',mul_one]
      inv_mem' := by
        rintro x ⟨hx,hx'⟩
        exact ⟨N.inv_mem hx, by rw [inv_pow,hx',inv_one]⟩ }
  have hP : P.Normal := by
    constructor
    rintro x ⟨hx,hx'⟩ g
    exact ⟨(inferInstance : N.Normal).conj_mem x hx g,
      by rw [conj_pow,hx',mul_one,mul_inv_cancel]⟩
  have hyt : y^p = 1 := hy ▸ pow_orderOf_eq_one y
  have hne : P ≠ ⊥ := by
    intro h
    have h1 : y.val ∈ P := ⟨y.property,congrArg Subtype.val hyt⟩
    rw [h,Subgroup.mem_bot] at h1
    have h2 : y = 1 := Subtype.ext h1
    rw [h2,orderOf_one] at hy
    exact hp.ne_one hy.symm
  refine ⟨p,hp,fun x ↦ Subtype.ext ?_⟩
  exact (c.minimal P hP hne (fun _ h ↦ h.1) x.property).2

theorem Chief.smaller [Finite F] (c : Chief N) : Nat.card (F ⧸ N) < Nat.card F := by
  haveI : Nontrivial N := N.nontrivial_iff_ne_bot.mpr c.ne
  rw [N.card_eq_card_quotient_mul_card_subgroup]
  simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (Finite.one_lt_card (α:=N))
    (Nat.card_pos (α:=F ⧸ N))

end BUFM.PositiveBG.LocalRank
end

end
