import CoreBatch10277
import CoreBatch10274
import CoreBatch10279
import CoreBatch00741
import CoreBatch10276
import BUFM.FiniteAvoidance
import CoreBatch00752
import CoreBatch00231


-- Positive.RealCyclotomy
section



/-! # Real embeddings exclude roots of unity of odd prime order -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime
namespace SinglePlace

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {m : ℕ}
    {ι K k : Type u} [Fintype ι] [LinearOrder ι] [Field K] [NumberField K] [Field k]
    {T : GK K →* GL ι k} {t : K}

theorem real_excludes (hr : RealBase K) (hl : ℓ ≠ 2) (ζ : K) : ¬ IsPrimitiveRoot ζ ℓ := by
  let φ : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c,hc⟩ := real_at (hr φ)
  apply excludes_root (g := c) _ ζ
  intro he
  have hz : PadicInt.toZModPow 1 (epsilon K ℓ c).val = 1 := congrArg Units.val he
  rw [hc.cyclo ℓ,map_neg,map_one] at hz
  let q := ZMod.castHom (show ℓ ∣ ℓ^1 by simp) (ZMod ℓ)
  have ht := congrArg q hz
  rw [map_neg,map_one] at ht
  exact odd_residue_two (ZMod ℓ) hl (by linear_combination -ht)

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.AuxiliarySimplicity
section



/-! # Absolute simplicity on the cyclotomic subgroup from a simultaneous isometry -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime
namespace SinglePlace

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {m : ℕ}
    {ι K k : Type u} [Fintype ι] [LinearOrder ι] [Field K] [NumberField K] [Field k]
    {T : GK K →* GL ι k} {t : K}

omit [NumberField K] in
theorem change_cyclotomic {R S : GK K → GL ι k} (P : GL ι k)
    (h : ∀ g, (R g).val * P.val = P.val * (S g).val)
    (hs : CyclotomicSimple ℓ S) : CyclotomicSimple ℓ R := by
  intro B _ f
  refine simple_congr P (fun _ ↦ 1) (fun g ↦ ?_) (hs B f)
  have he : R g.val * P = P * S g.val := Units.ext (h g.val)
  simp only [Function.comp_apply,Subgroup.coe_subtype,mul_assoc,he,
    inv_mul_cancel_left,map_one,one_mul]

omit [NumberField K] in
theorem full_residual {S : GK K → GL ι k} (h : CyclotomicSimple ℓ S) :
    ∀ (B : Type u) [Field B] (f : k →+* B), SimpleAt f S :=
  fun B _ f ↦ h.full B f

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.DiagonalOrbit
section


/-! # Coordinate projections for distinct characters on a diagonal subgroup -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime
namespace SinglePlace

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {m : ℕ}
    {ι K k : Type u} [Fintype ι] [LinearOrder ι] [Field K] [NumberField K] [Field k]
    {T : GK K →* GL ι k} {t : K}

variable {G : Type u} {E : Type u} [Field E] {f : k →+* E} {S : G → GL ι k}
    {W : Submodule E (ι → E)} {i : ι}

namespace DiagonalOrbit

def Separates (S : G → GL ι k) : Prop :=
  ∀ i j : ι, i ≠ j → ∃ (g : G) (d : ι → k), (S g).val = diagonal d ∧ d i ≠ d j

def Connects (S : G → GL ι k) : Prop :=
  ∀ i j : ι, ∃ g, (S g).val j i ≠ 0

theorem kill (hs : Separates S)
    (hw : ∀ g, ∀ x ∈ W, f.mapMatrix (S g).val *ᵥ x ∈ W)
    {x : ι → E} (hx : x ∈ W) (hi : x i ≠ 0) (A : Finset ι) (ha : i ∉ A) :
    ∃ y ∈ W, y i ≠ 0 ∧ ∀ j ∈ A, y j = 0 := by
  induction A using Finset.induction_on with
  | empty => exact ⟨x,hx,hi,by simp⟩
  | @insert j A _ ih =>
    rw [Finset.mem_insert,not_or] at ha
    obtain ⟨y,hy,hyi,hA⟩ := ih ha.2
    obtain ⟨g,d,hg,hd⟩ := hs i j ha.1
    let z := f.mapMatrix (S g).val *ᵥ y - f (d j) • y
    have hz (a : ι) : z a = (f (d a) - f (d j)) * y a := by
      simp [z,hg,mulVec,dotProduct,RingHom.mapMatrix_apply,diagonal_apply,sub_mul]
    refine ⟨z,W.sub_mem (hw g y hy) (W.smul_mem _ hy),?_,?_⟩
    · rw [hz]
      exact mul_ne_zero (sub_ne_zero.mpr (f.injective.ne hd)) hyi
    intro a h
    rw [hz]
    rcases Finset.mem_insert.mp h with rfl|hr
    · rw [sub_self,zero_mul]
    rw [hA a hr,mul_zero]

theorem single (hs : Separates S)
    (hw : ∀ g, ∀ x ∈ W, f.mapMatrix (S g).val *ᵥ x ∈ W)
    {x : ι → E} (hx : x ∈ W) (hi : x i ≠ 0) (a : E) : Pi.single i a ∈ W := by
  obtain ⟨y,hy,hyi,hz⟩ :=
    kill hs hw hx hi (Finset.univ.erase i) (by simp)
  have he : (a / y i) • y = Pi.single i a := by
    funext j
    by_cases h : j = i
    · subst j
      simp [div_mul_cancel₀ _ hyi]
    simp only [Pi.smul_apply,smul_eq_mul,hz j (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩),
      mul_zero,Pi.single_eq_of_ne h]
  exact he ▸ W.smul_mem _ hy

end DiagonalOrbit

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ConnectedCoordinates
section


/-! # Simplicity of the auxiliary induced representation after field extension -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime
namespace SinglePlace

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {m : ℕ}
    {ι K k : Type u} [Fintype ι] [LinearOrder ι] [Field K] [NumberField K] [Field k]
    {T : GK K →* GL ι k} {t : K}

variable {G : Type u} {E : Type u} [Field E] {f : k →+* E} {S : G → GL ι k}
    {W : Submodule E (ι → E)} {i : ι}

namespace DiagonalOrbit

theorem simple (hs : Separates S) (hc : Connects S) (f : k →+* E) : SimpleAt f S := by
  intro W hw
  by_cases ht : W = ⊥
  · exact Or.inl ht
  right
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx'
  have hu := single hs hw hx (show x i ≠ 0 from hi) 1
  apply top_unique
  intro y _
  rw [← Finset.univ_sum_single y]
  apply W.sum_mem
  intro j _
  obtain ⟨g,hg⟩ := hc i j
  apply single hs hw (hw g _ hu)
  simpa [mulVec_single] using (map_ne_zero f).mpr hg

omit [NumberField K] in
theorem cyclotomic {s : GK K →* GL ι k}
    (hs : Separates (s ∘ (epsBar K ℓ).ker.subtype))
    (hc : Connects (s ∘ (epsBar K ℓ).ker.subtype)) : CyclotomicSimple ℓ s :=
  fun _ _ f ↦ simple hs hc f

end DiagonalOrbit

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.PairedFibre
section





/-! # The symplectic cover point before any change of coefficients -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction Avoidance Completions AtCoefficient OrderedFlag
namespace SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [Finite k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} {A₀ : Spectra.{u}}

inductive PairedFibre (p : ℕ) [Fact p.Prime] (A₀ : Spectra.{u})
    (s : GK F →* GL ι k) (P : GL ι k) (C : AlgebraicField F) : Prop
  | point {L : Type u} [Field L] [NumberField L] [Algebra F L] (W : FieldView F L)
      (hr : RealBase L) (hd : W.subfield.fieldRange ⊓ C = ⊥)
      {R : Curves.Valuation.{u} p} [CharZero R.D] (κ : ℤ_[p] →+* R.D)
      (f : k →+* ResidueField R.D)
      (w : GK L →* GL ι R.D) (B : GL ι R.D) (u : GL ι (ResidueField R.D))
      (hw : IntegralSimilitude κ w B) (ha : B.valᵀ = -B.val)
      (hu : PolarizedIsometry f (s.comp W.emb) P w B u)
      {E : Type u} [Field E] [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]
      (j : FractionRing R.D →+* E) (T : GK L →* GL ι E)
      {Ω : Type u} [Field Ω] (i : E →+* Ω) (π : ParameterData L ι Ω)
      (hj : AdicMap j) (hrd : ∀ n, IsLocallyConstant (modLevel w n))
      (aux : Auxiliary π j i w) (aut : AutomorphicAt π p i T)
      (hT : A₀.real (j.comp ((inc R).comp κ)) T)

variable {C : AlgebraicField F}

omit [NumberField F] [Finite k] [CharP k p] in
theorem PairedFibre.realize (A : Arithmetic.{u}) (hn : 0 < Fintype.card ι)
    (a : PairedFibre p A₀ s P C) : SymplecticPoint p A₀ s P C := by
  letI := Fintype.card_pos_iff.mp hn
  cases a with
  | @point L _ _ _ W hr hd R _ κ f w B u hw ha hu E _ _ _ _ _ j T Ω _ i π hj hrd aux aut hT =>
    obtain ⟨ht,hs,⟨Z⟩⟩ := aux.untwisted A aut hj hrd
    obtain ⟨D,g,j',hg,hl,he,⟨h,⟨roots⟩⟩,large⟩ :=
      tame_enlargement (A.fields.extensions p Fact.out) j ι
    haveI : CharZero D.D := charZero_of_injective_ringHom hg
    have hi := hu.extend g
    refine .point W hr hd (g.comp κ) ((ResidueField.map g).comp f) h roots large
      _ _ _ (hw.dual_over g) ?_ hi.representation hi.inverse_form j' T
      (ht.extend he) hs Z ?_
    · exact inverse_alternating (B := GeneralLinearGroup.map g B) (skew_extend ha g)
    have h : j'.comp ((inc D).comp (g.comp κ)) = j.comp ((inc R).comp κ) :=
      RingHom.ext fun x ↦ he (κ x)
    rw [h]
    exact hT

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.OrdinaryFibre
section




/-! # The information from the auxiliary prime independent of the choice of the additional place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction Avoidance Completions AtCoefficient OrderedFlag
namespace SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [Finite k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} {A₀ : Spectra.{u}}

open Specialization
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra F L] {W : FieldView F L} {m ℓ r : ℕ} {t : L} {bad : Set ℕ}
    {C : AlgebraicField F}

/-- The auxiliary conclusion at an ordinary point. The target
representation T is semisimple. The integral cohomology w need not be. -/
inductive OrdinaryFibre (p ℓ m : ℕ) [Fact p.Prime] (A₀ : Spectra.{u})
    (s : GK F →* GL ι k) (P : GL ι k) (W : FieldView F L) (t : L) : Prop
  | point {R : Curves.Valuation.{u} p} [CharZero R.D] (κ : ℤ_[p] →+* R.D)
      (f : k →+* ResidueField R.D)
      (w : GK L →* GL ι R.D) (B : GL ι R.D) (u : GL ι (ResidueField R.D))
      (hw : IntegralSimilitude κ w B) (ha : B.valᵀ = -B.val)
      (hu : PolarizedIsometry f (s.comp W.emb) P w B u)
      {E : Type u} [Field E] [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]
      (j : FractionRing R.D →+* E) (T : GK L →* GL ι E)
      {Ω : Type u} [Field Ω] (i : E →+* Ω) (π : ParameterData L ι Ω)
      (hj : AdicMap j) (hrd : ∀ n, IsLocallyConstant (modLevel w n))
      {k₁ : Type u} [Field k₁] [CharZero k₁] (i₁ : k₁ →+* Ω) (T₁ : GK L →* GL ι k₁)
      (infty : AtInfinity m ℓ t T₁) (hπ : CompatibleAt π ℓ i₁ T₁)
      (counts : FibreCounts j i i₁ w T₁)
      (aut : AutomorphicAt π p i T)
      (hT : A₀.real (j.comp ((inc R).comp κ)) T)

omit [NumberField F] [Finite k] [CharP k p] in
theorem OrdinaryFibre.compare (A : Arithmetic.{u}) (h : OrdinaryFibre p ℓ m A₀ s P W t)
    (hL : RealBase L) (hd : W.subfield.fieldRange ⊓ C = ⊥)
    (hr : Further p ℓ m bad r) (ht : Signs p ℓ r t) :
    PairedFibre p A₀ s P C := by
  cases h with
  | point κ f w B u hw ha hu j T i π hj hrd i₁ T₁ hio hπ hcounts aut hT =>
    obtain ⟨z,hz⟩ := at_prime A L hr.prime
    exact .point W hL hd κ f w B u hw ha hu j T i π hj hrd
      (.atPrime ℓ i₁ T₁ z (hz ▸ hr.away) (hz ▸ hr.aux)
        (hio.block hr ht hz) hπ hcounts) aut hT

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.RealParameters
section




/-! # Ordinary lifting and local compatibility over totally real fields -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime
namespace SinglePlace

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {m : ℕ}
    {ι K k : Type u} [Fintype ι] [LinearOrder ι] [Field K] [NumberField K] [Field k]
    {T : GK K →* GL ι k} {t : K}

/-- The relations refer respectively to ordinary regular algebraic
representations of weight zero, residual ordinary automorphy with
the prescribed polarization, and weight-zero self-dual cuspidal
parameters. The first relation includes the coefficient embedding. -/
structure RealParameters.{a} where
  ordinary : ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K E Ω : Type a} [Field K] [NumberField K]
    [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {ι : Type a} [Fintype ι] [LinearOrder ι],
    (ℤ_[ℓ] →+* E) → (E →+* Ω) → (GK K →* GL ι E) → Prop
  residual : ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K k : Type a} [Field K] [NumberField K]
    [Field k] [Finite k] [CharP k ℓ] {ι : Type a} [Fintype ι] [LinearOrder ι],
    (GK K → GL ι k) → Prop
  cusp : ∀ {K ι Ω : Type a} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω], ParameterData K ι Ω → Prop

def RealParameters.invariant (R : RealParameters.{u}) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K k : Type u} [Field K] [NumberField K]
    [Field k] [Finite k] [CharP k ℓ] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {S T : GK K → GL ι k}, R.residual (ℓ := ℓ) S →
    ∀ P : GL ι k, (∀ g, (T g).val * P.val = P.val * (S g).val) → R.residual (ℓ := ℓ) T

/-- The totally real case of BLGGT 2.4.1 and the sufficient bound
of 2.1.2. The dimension bound is imposed on every subspace. -/
def RealParameters.lifting (R : RealParameters.{u}) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K E Ω : Type u} [Field K] [NumberField K]
    [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {J : GL ι V.D} {κ : ℤ_[ℓ] →+* V.D}
    {b : FractionRing V.D →+* E} {i : E →+* Ω},
    RealBase K → 0 < Fintype.card ι → 2 < ℓ → (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) →
    (∀ (F : Type u) [Field F] (s : Submodule F (ι → F)), 2*(finrank F s + 1) ≤ ℓ) →
    IntegralSimilitude κ r J → J.valᵀ = -J.val →
    (∀ m, IsLocallyConstant (modLevel r m)) → FiniteRamification r →
    R.ordinary (b.comp ((inc V).comp κ)) i (scalarExtension b r) →
    (∀ (B : Type u) [Field B] (f : ResidueField V.D →+* B), SimpleAt f (latticeBar r)) →
    CyclotomicSimple ℓ (latticeBar r) → R.residual (ℓ := ℓ) (latticeBar r) →
      ∃ π : ParameterData K ι Ω, R.cusp π ∧ CompatibleAt π ℓ i (scalarExtension b r)

def RealParameters.galois (R : RealParameters.{u}) (U : Parameters.{u}) (A₀ : Spectra.{u}) :
    Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K ι E Ω : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] [Field E] [CharZero E] [IsAlgClosed E]
    [TopologicalSpace E] [T2Space E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {π : ParameterData K ι Ω} {κ : ℤ_[p] →+* E} {i : E →+* Ω},
    RealBase K → U.coefficients κ i → R.cusp π → RegularAt π p →
    ∃ T : GK K →* GL ι E, AutomorphicAt π p i T ∧ A₀.real κ T

structure RealParameterLaws (R : RealParameters.{u}) (U : Parameters.{u}) (A₀ : Spectra.{u}) :
    Prop where
  invariant : R.invariant
  lift : R.lifting
  galois : R.galois U A₀

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.AuxiliaryRestriction
section




/-! # A finite disjointness condition for the cyclotomic auxiliary image -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime
namespace SinglePlace

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {m : ℕ}
    {ι K k : Type u} [Fintype ι] [LinearOrder ι] [Field K] [NumberField K] [Field k]
    {T : GK K →* GL ι k} {t : K}

variable {L : Type u} [Field L] [NumberField L] [Algebra K L] {V : FieldView K L}
    {R : RealParameters.{u}} {s : GK K →* GL ι k}

def SameValues (ℓ : ℕ) [Fact ℓ.Prime] (s : GK K →* GL ι k) (V : FieldView K L) : Prop :=
  ∀ g : GK K, ∃ x : GK L, s (V.emb x) = s g ∧ epsilon L ℓ x = epsilon K ℓ g

omit [NumberField L] [NumberField K] in
theorem SameValues.kernel (h : SameValues ℓ s V) (g : (epsBar K ℓ).ker) :
    ∃ x : (epsBar L ℓ).ker, s (V.emb x.val) = s g.val := by
  obtain ⟨x,hx,hg⟩ := h g.val
  refine ⟨⟨x,?_⟩,hx⟩
  apply MonoidHom.mem_ker.mpr
  rw [epsBar,MonoidHom.comp_apply,hg]
  exact g.property

omit [NumberField L] [NumberField K] in
theorem SameValues.simple (h : SameValues ℓ s V) (hs : CyclotomicSimple ℓ s) :
    CyclotomicSimple ℓ (s.comp V.emb) := by
  intro E _ f W hw
  apply hs E f W
  intro g x hx
  obtain ⟨y,hy⟩ := h.kernel g
  change f.mapMatrix (s g.val).val *ᵥ x ∈ W
  rw [← hy]
  exact hw y x hx

open DiagonalOrbit

/-- Properties of the fixed auxiliary representation, independent
of the representation being lifted and of the points of the pencil. -/
structure InducedSource (ℓ : ℕ) [Fact ℓ.Prime] (R : RealParameters.{u})
    (s : GK K →* GL ι k) [Finite k] [CharP k ℓ] : Prop where
  diagonal : Separates (s ∘ (epsBar K ℓ).ker.subtype)
  transit : Connects (s ∘ (epsBar K ℓ).ker.subtype)
  induction : ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L]
    (V : FieldView K L), RealBase L → SameValues ℓ s V →
      R.residual (ℓ := ℓ) (s.comp V.emb)

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.OrdinaryFromAuxiliary
section


/-! # Checking the ordinary lifting hypotheses after specialization -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime
namespace SinglePlace

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {m : ℕ}
    {ι K k : Type u} [Fintype ι] [LinearOrder ι] [Field K] [NumberField K] [Field k]
    {T : GK K →* GL ι k} {t : K}

variable {U : Parameters.{u}} {A₀ : Spectra.{u}} {R : RealParameters.{u}}
    {L : Type u} [Field L] [NumberField L] [Algebra K L] {V : FieldView K L}
    {D : Curves.Valuation.{u} ℓ} [CharZero D.D] {s : GK K →* GL ι (ResidueField D.D)}
    {E Ω : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {r : GK L →* GL ι D.D} {J : GL ι D.D} {κ : ℤ_[ℓ] →+* D.D}
    {b : FractionRing D.D →+* E} {i : E →+* Ω}

structure OrdinaryLattice (R : RealParameters.{u}) (κ : ℤ_[ℓ] →+* D.D)
    (b : FractionRing D.D →+* E) (i : E →+* Ω) (r : GK L →* GL ι D.D)
    (J : GL ι D.D) : Prop where
  integral : IntegralSimilitude κ r J
  alternating : J.valᵀ = -J.val
  levels : ∀ m, IsLocallyConstant (modLevel r m)
  finite : FiniteRamification r
  ordinary : R.ordinary (b.comp ((inc D).comp κ)) i (scalarExtension b r)

open DiagonalOrbit

omit [NumberField K] in
theorem OrdinaryLattice.parameters (w : OrdinaryLattice R κ b i r J)
    (H : RealParameterLaws R U A₀)
    (hr : RealBase L) (hn : 0 < Fintype.card ι) (hl : 2*(Fintype.card ι + 1) ≤ ℓ)
    (a : InducedSource ℓ R s) (ha : SameValues ℓ s V) (P : GL ι (ResidueField D.D))
    (he : ∀ g : GK L, (latticeBar r g).val * P.val = P.val * (s (V.emb g)).val) :
    ∃ π : ParameterData L ι Ω, R.cusp π ∧ CompatibleAt π ℓ i (scalarExtension b r) := by
  have hs : CyclotomicSimple ℓ (s.comp V.emb) :=
    ha.simple (cyclotomic a.diagonal a.transit)
  have hc := change_cyclotomic (R := latticeBar r) P he hs
  refine H.lift hr hn (by omega) (real_excludes hr (by omega)) ?_ w.integral w.alternating
    w.levels w.finite w.ordinary (full_residual hc) hc (H.invariant (a.induction V hr ha) P he)
  intro F _ X
  have hX := X.finrank_le
  rw [finrank_pi] at hX
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right hX 1)).trans hl

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.RealPencil
section


/-! # Data over a smooth point of the totally real family before matching -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime
namespace SinglePlace

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {m : ℕ}
    {ι K k : Type u} [Fintype ι] [LinearOrder ι] [Field K] [NumberField K] [Field k]
    {T : GK K →* GL ι k} {t : K}

variable {U : Parameters.{u}} {A₀ : Spectra.{u}} {R : RealParameters.{u}}
    {L : Type u} [Field L] [NumberField L] [Algebra K L] {V : FieldView K L}
    {A : Curves.Valuation.{u} p} {D : Curves.Valuation.{u} ℓ} [CharZero A.D] [CharZero D.D]
    {s₁ : GK K →* GL ι (ResidueField D.D)}
    {r₀ : GK L → GL ι (ResidueField A.D)} {r₁ : GK L → GL ι (ResidueField D.D)}
    {J : GL ι (ResidueField A.D)} {x : L}

/-- Projected cohomology, its two residual systems and the ordinary
calculation at the auxiliary prime. The residue identifications are
equalities in bases transported by the same path as the residual sheaves. -/
structure RealPencil (R : RealParameters.{u}) (U : Parameters.{u})
    (A : Curves.Valuation.{u} p) (D : Curves.Valuation.{u} ℓ)
    (r₀ : GK L → GL ι (ResidueField A.D)) (J : GL ι (ResidueField A.D))
    (r₁ : GK L → GL ι (ResidueField D.D)) (m : ℕ) (x : L) where
  E : Type u
  [field : Field E]
  [zero : CharZero E]
  [closed : IsAlgClosed E]
  [space : TopologicalSpace E]
  [sep : T2Space E]
  E' : Type u
  [field' : Field E']
  [zero' : CharZero E']
  [closed' : IsAlgClosed E']
  Ω : Type u
  [fieldΩ : Field Ω]
  [zeroΩ : CharZero Ω]
  [closedΩ : IsAlgClosed Ω]
  κ : ℤ_[p] →+* A.D
  b : FractionRing A.D →+* E
  j : E →+* Ω
  adic : AdicMap b
  coefficients : U.coefficients (b.comp ((inc A).comp κ)) j
  w : GK L →* GL ι A.D
  B : GL ι A.D
  integral : IntegralSimilitude κ w B
  skew : B.valᵀ = -B.val
  levels : ∀ n, IsLocallyConstant (modLevel w n)
  first : ∀ g, latticeBar w g = r₀ g
  matrix : GeneralLinearGroup.map (residue A.D) B = J
  κ' : ℤ_[ℓ] →+* D.D
  b' : FractionRing D.D →+* E'
  j' : E' →+* Ω
  w' : GK L →* GL ι D.D
  B' : GL ι D.D
  auxiliary : OrdinaryLattice R κ' b' j' w' B'
  second : ∀ g, latticeBar w' g = r₁ g
  boundary : OddBoundary m ℓ x (scalarExtension b' w')
  counts : FibreCounts b j j' w (scalarExtension b' w')

attribute [instance] RealPencil.field RealPencil.zero RealPencil.closed RealPencil.space
  RealPencil.sep RealPencil.field' RealPencil.zero' RealPencil.closed' RealPencil.fieldΩ
  RealPencil.zeroΩ RealPencil.closedΩ

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.RealPencilTransfer
section


/-! # From the two isometries on a smooth fibre to the ordinary representation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime
namespace SinglePlace

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {m : ℕ}
    {ι K k : Type u} [Fintype ι] [LinearOrder ι] [Field K] [NumberField K] [Field k]
    {T : GK K →* GL ι k} {t : K}

variable {U : Parameters.{u}} {A₀ : Spectra.{u}} {R : RealParameters.{u}}
    {L : Type u} [Field L] [NumberField L] [Algebra K L] {V : FieldView K L}
    {A : Curves.Valuation.{u} p} {D : Curves.Valuation.{u} ℓ} [CharZero A.D] [CharZero D.D]
    {s₁ : GK K →* GL ι (ResidueField D.D)}
    {r₀ : GK L → GL ι (ResidueField A.D)} {r₁ : GK L → GL ι (ResidueField D.D)}
    {J : GL ι (ResidueField A.D)} {x : L}

variable {F : Type u} [Field F] [NumberField F] [Algebra F K] [Algebra F L]
    [IsScalarTower F K L] {W : FieldView F K} {s : GK F →* GL ι k} {P : GL ι k}
    {f : k →+* ResidueField A.D}

omit [NumberField F] [NumberField K] [CharZero A.D] [CharZero D.D] in
theorem RealPencil.isometry (Y : RealPencil R U A D r₀ J r₁ m x)
    (a : Isometries.Space (GeneralLinearGroup.map f P⁻¹) J)
    (he : ∀ g, (r₀ g).val * a.val.val = a.val.val * f.mapMatrix (s (W.emb (V.emb g))).val) :
    PolarizedIsometry f (s.comp (W.tower V).emb) P Y.w Y.B a.val := by
  constructor
  · intro g
    have h := he g
    rw [← Y.first,W.tower_emb] at h
    exact h
  rw [show (residue A.D).mapMatrix Y.B.val = J.val from congrArg Units.val Y.matrix]
  exact a.property

omit [NumberField F] [NumberField K] in
theorem RealPencil.transfer (Y : RealPencil R U A D r₀ J r₁ m x)
    (H : RealParameterLaws R U A₀) (E₀ : Arithmetic.{u})
    (hr : RealBase L) (hn : 0 < Fintype.card ι) (hl : 2*(Fintype.card ι+1) ≤ ℓ)
    (hp : 2 < p) (hm : ¬ p ∣ m) (hne : p ≠ ℓ)
    (ht : ∀ v : Place L, Primes.below v = p → Small v 1 x)
    (haux : InducedSource ℓ R s₁) (hs : SameValues ℓ s₁ V)
    (a : Isometries.Space (GeneralLinearGroup.map f P⁻¹) J)
    (b : GL ι (ResidueField D.D))
    (he : ∀ g, (r₀ g).val * a.val.val = a.val.val * f.mapMatrix (s (W.emb (V.emb g))).val ∧
      (r₁ g).val * b.val = b.val * (s₁ (V.emb g)).val) :
    OrdinaryFibre p ℓ m A₀ s P (W.tower V) x := by
  obtain ⟨π,hc,ha⟩ := Y.auxiliary.parameters H hr hn hl haux hs b
    (fun g ↦ by rw [Y.second]; exact (he g).2)
  have hb := Y.boundary.primary E₀ hp hm hne ht
  obtain ⟨T,hat,hT⟩ := H.galois hr Y.coefficients hc (regular_at E₀ hb hne ha)
  have hm' : 0 < m := Nat.pos_of_ne_zero (fun hz ↦ hm (hz ▸ dvd_zero _))
  exact .point Y.κ f Y.w Y.B a.val Y.integral Y.skew
    (Y.isometry a (fun g ↦ (he g).1)) Y.b T Y.j π Y.adic Y.levels Y.j'
    (scalarExtension Y.b' Y.w') (Y.boundary.further hm') ha Y.counts hat hT

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.SymplecticCover
section




/-! # Separating the symplectic family from the extra specialization condition -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction Avoidance Completions AtCoefficient OrderedFlag
namespace SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [Finite k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} {A₀ : Spectra.{u}}

open Specialization
variable {C : AlgebraicField F}

/-- Data from the symplectic construction, in the proof of BLGGT,
Theorem 3.1.2, together with the cohomological comparisons on its fibres.
The comparison is requested under the two original local conditions
only. No choice of an additional prime or of a global point enters. -/
inductive SymplecticCover (p : ℕ) [Fact p.Prime] (A₀ : Spectra.{u})
    (s : GK F →* GL ι k) (P : GL ι k) (C : AlgebraicField F) : Prop
  | cover {K : Type u} [Field K] [NumberField K] [Algebra F K]
      (W : FieldView F K) (hK : RealBase K) (hW : W.subfield.fieldRange ⊓ C = ⊥)
      (B : AlgebraicField K) (hB : FiniteDimensional K B)
      (ℓ : ℕ) (hl : ℓ.Prime) (hne : p ≠ ℓ) (X : Family K)
      (fixed : ∀ (σ : K →+* ℂ) (c : GK K), RealLift σ c →
        RealIsomorphisms X c (s (W.emb c)) P⁻¹)
      (fibres : ∀ (L : Type u) [Field L] [NumberField L] [Algebra K L] [Algebra F L]
        [IsScalarTower F K L] [IsGalois K L] (V : FieldView K L) (x : X.A →ₐ[K] L),
        RealBase L → V.subfield.fieldRange ⊓ B = ⊥ →
        (∀ v : Place L, Primes.below v = p → Small v 1 (x X.t)) →
        (∀ v : Place L, Primes.below v = ℓ → Small v (x X.t) 1) →
        OrdinaryFibre p ℓ X.degree A₀ s P (W.tower V) (x X.t))

omit [Finite k] in
theorem SymplecticCover.choose (A : Arithmetic.{u}) (M : Approximation.{u})
    (h : SymplecticCover p A₀ s P C) (hs : SymplecticInput p s P)
    (hC : FiniteDimensional F C) {bad : Set ℕ} (hb : bad.Finite) :
    PairedFibre p A₀ s P C := by
  cases h with
  | @cover K _ _ _ W hK hW B hB ℓ hl hne X hf fibres =>
    have hX := real_isomorphisms (W := W) (X := X) hK hs hf
    obtain ⟨r,hr⟩ := further p ℓ X.degree hb
    obtain ⟨L,_,_,_,_,_,_,V,x,hL,ha,hd,ht⟩ :=
      specialize_above (X := X) M W hK hX Fact.out hl hne hr hC hW hB
    have hy := fibres L V x hL ha ht.target ht.auxiliary
    exact hy.compare A hL hd hr ht

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.FromSymplecticCover
section



/-! # Odd specialization from the symplectic family and affine approximation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction Avoidance Completions AtCoefficient OrderedFlag
namespace SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [Finite k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} {A₀ : Spectra.{u}}

open Specialization

def SymplecticConstruction (A₀ : Spectra.{u}) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (F : Type u) [Field F] [NumberField F], finrank ℚ F = 1 →
    ∀ (ι k : Type u) [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k p],
    0 < Fintype.card ι → Even (Fintype.card ι) →
    ∀ (s : GK F →* GL ι k) (P : GL ι k),
    SymplecticInput p s P →
    ∀ B : AlgebraicField F, FiniteDimensional F B → IsGalois F B → SymplecticCover p A₀ s P B

theorem SymplecticConstruction.specialize (A : Arithmetic.{u}) (M : Approximation.{u})
    (D : SymplecticConstruction A₀) : SymplecticSpecialization A₀ := by
  intro p _ hp F _ _ hF ι k _ _ _ _ _ hn he s P hl hs ha _ B hf hg
  have hi := symplectic_input hp he hl hs ha
  have h := D p hp F hF ι k hn he s P hi B hf hg
  obtain ⟨d,_⟩ := (FieldView.identity F).quiet_bound hf
  exact (h.choose A M hi hf (Set.finite_Iic d)).realize A hn

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.SymplecticMultiplier
section



/-! # Naturality of the common symplectic multiplier -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime
namespace SinglePlace

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {m : ℕ}
    {ι K k : Type u} [Fintype ι] [LinearOrder ι] [Field K] [NumberField K] [Field k]
    {T : GK K →* GL ι k} {t : K}

open Isometries
variable {F k₀ : Type u} [Field F] [NumberField F] [Algebra F K] [Field k₀]
    [CharP k p] [CharP k₀ p] {W : FieldView F K} {s : GK F →* GL ι k} {P : GL ι k}

abbrev oddMultiplier (p n : ℕ) [Fact p.Prime] (K k : Type u)
    [Field K] [Field k] [CharP k p] :=
  oddChar p n k (MonoidHom.id (GK K))

theorem coefficient_multiplier (W : FieldView F K) (n : ℕ) (f : k →+* k₀) :
    (Units.map f.toMonoidHom).comp ((oddMultiplier p n F k).comp W.emb) =
      oddMultiplier p n K k₀ := by
  let a := ZMod.castHom (show p ∣ p^1 by simp) k
  let b := ZMod.castHom (show p ∣ p^1 by simp) k₀
  have h : f.comp a = b := Subsingleton.elim _ _
  apply MonoidHom.ext
  intro g
  change Units.map f.toMonoidHom
    (Units.map a.toMonoidHom (epsBar F p (W.emb g)) ^ ((1:ℤ)-n)) =
    Units.map b.toMonoidHom (epsBar K p g) ^ ((1:ℤ)-n)
  rw [map_zpow,epsBar_view]
  exact congrArg (fun u : k₀ˣ ↦ u ^ ((1:ℤ)-n))
    (Units.ext (RingHom.congr_fun h (epsBar K p g).val))

theorem oddMultiplier.signed (hp : p ≠ 2) {n : ℕ} (hn : Even n) :
    Twin.Signed (oddMultiplier p n K k) :=
  ⟨odd_residue_two k hp,fun _ _ hc ↦ odd_residue_sign hn hc⟩

theorem SymplecticInput.restrict (h : SymplecticInput p s P) (W : FieldView F K) (f : k →+* k₀) :
    Alternating (extend f (s.comp W.emb)) (GeneralLinearGroup.map f P⁻¹)
      (oddMultiplier p (Fintype.card ι) K k₀) := by
  have a : Alternating s P⁻¹ (oddMultiplier p (Fintype.card ι) F k) := ⟨h.skew,h.form⟩
  rw [← coefficient_multiplier W _ f]
  exact (a.restrict W.emb).map f

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.SymplecticSystems
section



/-! # An odd-prime pencil chosen before specifying the target Galois action -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime
namespace SinglePlace

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {m : ℕ}
    {ι K k : Type u} [Fintype ι] [LinearOrder ι] [Field K] [NumberField K] [Field k]
    {T : GK K →* GL ι k} {t : K}

open Isometries
variable {U : Parameters.{u}} {A₀ : Spectra.{u}} {R : RealParameters.{u}}
    {A : Curves.Valuation.{u} p} {D : Curves.Valuation.{u} ℓ} [CharZero A.D] [CharZero D.D]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {F : Type u} [Field F] [NumberField F] [Algebra F K] [CharP k p]
    {W : FieldView F K} {s : GK F →* GL ι k} {P : GL ι k}
    {C : AlgebraicField F}

abbrev TwoSystems (π : Γ →* GK K) (ι : Type u) [Fintype ι] [LinearOrder ι]
    (A : Curves.Valuation.{u} p) (D : Curves.Valuation.{u} ℓ) :=
  Twin π ι (oddMultiplier p (Fintype.card ι) K (ResidueField A.D))
    (oddMultiplier ℓ (Fintype.card ι) K (ResidueField D.D))

def OrdinaryLocus (R : RealParameters.{u}) (U : Parameters.{u})
    (A : Curves.Valuation.{u} p) (D : Curves.Valuation.{u} ℓ)
    (Z : LinePaths π m) (H : TwoSystems π ι A D) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (V : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1),
    (∀ v : Place L, Primes.below v = ℓ → Small v x 1) →
      Nonempty (RealPencil R U A D (H.t ∘ Z.path V x hx) H.J (H.t' ∘ Z.path V x hx) m x)

/-- The arithmetic choice of a pencil, two coefficient primes and
the monomial auxiliary source. The chosen source is unrelated to
any prescribed representation over the field k. -/
inductive SymplecticSystems (p : ℕ) [Fact p.Prime]
    (R : RealParameters.{u}) (U : Parameters.{u})
    (ι k : Type u) [Fintype ι] [LinearOrder ι] [Field k] (C : AlgebraicField F) : Prop
  | systems {K : Type u} [Field K] [NumberField K] [Algebra F K]
    (W : FieldView F K) (hK : RealBase K) (hW : W.subfield.fieldRange ⊓ C = ⊥)
    {ℓ : ℕ} [Fact ℓ.Prime] (hl : 2*(Fintype.card ι+1) ≤ ℓ) (hne : p ≠ ℓ)
    {m : ℕ} (hm : ¬ p ∣ m)
    (A : Curves.Valuation.{u} p) (D : Curves.Valuation.{u} ℓ) [CharZero A.D] [CharZero D.D]
    (f : k →+* ResidueField A.D)
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies) (H : TwoSystems π ι A D)
    (h₁ : InducedSource ℓ R H.aux)
    (fibres : OrdinaryLocus R U A D Z H)

def EvenPencils (R : RealParameters.{u}) (U : Parameters.{u}) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (F : Type u) [Field F] [NumberField F], finrank ℚ F = 1 →
    ∀ (ι k : Type u) [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k p],
    0 < Fintype.card ι → Even (Fintype.card ι) →
    ∀ C : AlgebraicField F, FiniteDimensional F C → IsGalois F C →
      SymplecticSystems p R U ι k C

end SinglePlace

end BUFM.PositiveBG

end
end
