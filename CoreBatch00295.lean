import CoreBatch00285
import CoreBatch00287
import CoreBatch00286
import CoreBatch00277
import CoreBatch00269
import CoreBatch00191
import CoreBatch00282
import BUFM.DiscriminantChange
import CoreBatch00128


-- Positive.GlobalLevels
section




/-! # One system of open compact subgroups for the three changes of level -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open CompactPoints Common
variable {X₀ L₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 145000

structure GlobalLevels (T₀ : CompactPoints M₀) (C₀ : Grid.{u}) [MulAction C₀.GroupAt M₀]
    (R₀ : Representatives M₀ I) (base : Level M₀ X₀) (QY : Level M₀ Y)
    (Z₁ : MarkedSet p J) (P₀ : Parameters J O p j) (u₀ : ℕ) (deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1)
    (QX : Level M₀ X) (QL : Level M₀ L) (QL₀ : Level M₀ L₀)
    (ιw Ω : Type u) [CommGroup Ω] {a : ℕ}
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] where
  places : J → Panel.Place.{u}
  reciprocity : ResidueMaps Z₁ P₀ places
  [act : MulAction (ProductGroup places ι) M₀]
  q : T₀.Part (ProductGroup places ι)
  c : T₀.Part C₀.GroupAt
  U : Subgroup T₀.H
  V : Subgroup T₀.H
  UL : Subgroup T₀.H
  UX : Subgroup T₀.H
  UY : Subgroup T₀.H
  W₁ : C₀.Shape
  W₂ : C₀.Shape
  χ : U →* Factors ιw Ω p a
  variablesAtP : DiagonalCoordinates T₀ p u₀ ι χ
  retainedLevel : UL = kernelGroup χ
  raises : Raised c W₂ R₀ base QL₀ U
  ordinaryL : OrdinaryLevel c W₁ R₀ QL UL
  ordinaryX : OrdinaryLevel c W₁ R₀ QX UX
  ordinaryY : OrdinaryLevel c W₁ R₀ QY UY
  splitsL : Box q UL (hyperspecial places ι) V
  splitsX : Box q UX (iw places ι) V
  splitsY : Box q UY (kernelGroup (Panel.retained reciprocity.chars.δ ι)) V
  separates : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1
  apart : q.Apart c
  good : ∀ i j, Off q (R₀.good i j)
  lifts : Lifts q c χ R₀ QX QY QL
  units : ∀ u : iw places ι, ∀ z, QY.π (u.val⁻¹ • z) =
    Panel.retained reciprocity.chars.δ ι u • QY.π z

attribute [instance] GlobalLevels.act


end BUFM.Control.Cover

end
end


-- Positive.PanelsAtLevel
section



/-! # Constructing the affine and diagonal comparison maps from one adelic level -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open CompactPoints Common
variable {X₀ L₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 145000

namespace GlobalLevels
variable (B : GlobalLevels (a:=a) (ι:=ι) T₀ C₀ R₀ base QY Z₁ P₀ u₀ deep QX QL QL₀ ιw Ω)

def outside : Outside B.q B.V := Classical.choice B.splitsL.outside

def panel (hp : Lists (allFactors C₀.N) C₀.s R₀.positive) :
    PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω where
  places := B.places
  reciprocity := B.reciprocity
  M := B.outside.M
  F := B.splitsY.cut B.outside B.ordinaryY.level
  D := B.splitsX.cut B.outside B.ordinaryX.level
  B := B.splitsL.cut B.outside B.ordinaryL.level
  kernel := B.splitsY.kernel B.outside B.ordinaryY.level
  units := B.splitsY.units B.outside B.ordinaryY.level B.units
  fine := B.splitsX.cut_by B.outside B.ordinaryX.level
  coarse := B.splitsL.cut_by B.outside B.ordinaryL.level
  sep := B.splitsY.separated B.outside B.ordinaryY.level (B.apart.off hp) B.good
  projection := B.variablesAtP.panel B.ordinaryL.level B.retainedLevel B.splitsL
    B.outside B.separates
  atFine := B.splitsX.cut_π B.outside B.ordinaryX.level
  atCoarse := B.splitsL.cut_π B.outside B.ordinaryL.level
  together := B.lifts.together B.outside B.ordinaryX.level B.ordinaryY.level
    B.ordinaryL.level B.splitsX B.splitsY B.splitsL B.retainedLevel

include B

omit [Fintype J] [DecidableEq J] in
theorem raised : T₀.At QL₀ B.U := by
  obtain ⟨_,_,_,_,h,_⟩ := B.raises
  exact h

omit [Fintype J] [DecidableEq J] in
theorem deck : CompactDeck T₀ p ι (Factors ιw Ω p a) QL₀ QL :=
  B.variablesAtP.deck B.raised B.ordinaryL.level B.retainedLevel B.lifts.onto B.lifts.hyp

omit [Fintype J] [DecidableEq J] in
theorem diamonds : C₀.Diamonds R₀ QY (Factors ιw Ω p a) :=
  B.lifts.diamonds B.ordinaryY.separate

end GlobalLevels


end BUFM.Control.Cover

end
end


-- Positive.FrobeniusWithExponent
section




/-! # A common exponent for every unramified coefficient realization -/
noncomputable section
namespace BUFM.PositiveBG.RelativeFrobenius
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField Primes
variable {K B : Type u} [Field K] [NumberField K] [Field B] [NumberField B] [Algebra K B]
    {v : Place K} {l : RootIdeal K} {a b : GK K} {q : ℕ}
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 2200000

theorem downstairs (Y : FieldView K B) (z : Frobenius B) :
    ∃ (f : Frobenius K) (d : ℕ), 0 < d ∧ f.v = Reduction.below K z.v ∧
      Primes.norm z.v = (Primes.norm f.v)^d ∧
      ∀ {G : Type u} [Group G] (r : GK K →* G), Primes.Unramified r f.v →
        (r.comp Y.emb) z.φ⁻¹ = r (f.φ⁻¹ ^ d) := by
  obtain ⟨d,hd,he⟩ := power K z.v
  have hl := Y.above_below z.frob.1
  obtain ⟨a,ha⟩ := IntegralLevels.frobenius _ _ hl
  have hy := pull Y z
  rw [he] at hy
  have hi := coincident hy (iterate ha d)
  refine ⟨⟨_,_,a,ha⟩,d,hd,rfl,he,?_⟩
  intro G _ r hr
  have hm := hr _ hl _ hi
  rw [map_mul,map_inv,mul_inv_eq_one] at hm
  change r (Y.emb z.φ⁻¹) = r (a⁻¹ ^ d)
  rw [map_inv,map_inv,hm,inv_pow,map_inv]

end BUFM.PositiveBG.RelativeFrobenius

end
end


-- Positive.UpperResiduePower
section


/-! # Residue powers when Frobenius itself lifts -/
noncomputable section
namespace BUFM.PositiveBG.RelativeFrobenius
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField Primes
variable {K B : Type u} [Field K] [NumberField K] [Field B] [NumberField B] [Algebra K B]
    {v : Place K} {l : RootIdeal K} {a b : GK K} {q : ℕ}
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 2200000

variable {Y : FieldView K B} {g : GK B} {w : Place B} {t : RootIdeal B}

omit [NumberField K] [NumberField B] in
theorem action_up (h : Action l (Y.emb g) q) : Action (Y.transfer l) g q := by
  intro x
  obtain ⟨a,rfl⟩ := Y.integers.surjective x
  rw [← map_pow,Ideal.Quotient.eq,← Y.integral_compat,← map_pow,← map_sub,Y.transfer_iff]
  exact Ideal.Quotient.eq.mp ((h a).trans (map_pow _ _ _).symm)

theorem action_fixes (ht : Above t w) (h : Action t g q) (x : residueAt w) : x ^ q = x := by
  haveI := ht.1
  haveI : w.val.IsMaximal := res_max w
  letI := Ideal.Quotient.field w.val
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  apply (res_map ht).injective
  rw [map_pow]
  change Ideal.Quotient.mk t (embedInt B a) ^ q = Ideal.Quotient.mk t (embedInt B a)
  rw [← h]
  exact congrArg _ (show applyInt g (embedInt B a) = embedInt B a from
    Subtype.ext ((actOn g).commutes a.val))

end BUFM.PositiveBG.RelativeFrobenius

end
end


-- Positive.LiftedFrobenius
section


/-! # An upper Frobenius with the same norm at a degree-one place -/
noncomputable section
namespace BUFM.PositiveBG.RelativeFrobenius
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField Primes
variable {K B : Type u} [Field K] [NumberField K] [Field B] [NumberField B] [Algebra K B]
    {v : Place K} {l : RootIdeal K} {a b : GK K} {q : ℕ}
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 2200000

variable {Y : FieldView K B} {g : GK B} {w : Place B} {t : RootIdeal B}

theorem norm_up (K : Type u) [Field K] [NumberField K] [Algebra K B]
    (ht : Above t w) (h : Action t g (Primes.norm (Reduction.below K w))) :
    Primes.norm w = Primes.norm (Reduction.below K w) := by
  let v := Reduction.below K w
  haveI : v.val.IsMaximal := res_max v
  haveI : w.val.IsMaximal := res_max w
  letI := Ideal.Quotient.field v.val
  letI := Ideal.Quotient.field w.val
  letI : Algebra (residueAt v) (residueAt w) :=
    Ideal.Quotient.algebraQuotientOfLEComap (R := 𝓞 K) (A := 𝓞 B) (p:=v.val) (P:=w.val) le_rfl
  haveI := res_finite v
  let i := algebraMap (residueAt v) (residueAt w)
  have hi : Function.Surjective i := fun x ↦ power_descent i (action_fixes ht h x)
  exact (Nat.card_congr (Equiv.ofBijective i ⟨i.injective,hi⟩)).symm

theorem lift (Y : FieldView K B) (z : Frobenius K) (he : Y.emb g = z.φ⁻¹) :
    ∃ f : Frobenius B, f.w = Y.transfer z.w ∧ Reduction.below K f.v = z.v ∧
      Primes.norm f.v = Primes.norm z.v ∧ f.φ⁻¹ = g := by
  obtain ⟨w,hw⟩ := Y.transfer_above z.frob.1
  have hb := Y.below_eq z.frob.1 hw
  have ha : Action (Y.transfer z.w) g⁻¹ (Primes.norm z.v) := by
    apply action_up
    rw [map_inv,he,inv_inv]
    exact frob_red z.frob
  have hn : Primes.norm w = Primes.norm z.v := by
    rw [← hb]
    exact norm_up K hw (by rwa [hb])
  refine ⟨⟨w,_,g⁻¹,hw,fun x ↦ ?_⟩,rfl,hb,hn,inv_inv g⟩
  refine ⟨applyInt g⁻¹ x - x ^ Primes.norm w,?_,rfl⟩
  rw [← Ideal.Quotient.eq, map_pow, hn]
  exact ha x

end BUFM.PositiveBG.RelativeFrobenius

end
end


-- Positive.ResidueDegreeOfReturn
section


/-! # A return exponent is a multiple of the relative residue degree -/
noncomputable section
namespace BUFM.PositiveBG.RelativeFrobenius
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField Primes
variable {K B : Type u} [Field K] [NumberField K] [Field B] [NumberField B] [Algebra K B]
    {v : Place K} {l : RootIdeal K} {a b : GK K} {q : ℕ}
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 2200000

variable {Y : FieldView K B} {g : GK B} {w : Place B} {t : RootIdeal B}


theorem finite_degree {k k' : Type u} [Field k] [Field k'] [Finite k] [Finite k']
    [Algebra k k'] {m : ℕ} (hm : 0 < m)
    (h : ∀ x : k', x ^ (Nat.card k ^ m) = x) :
    ∃ d : ℕ, 0 < d ∧ Nat.card k' ^ d = Nat.card k ^ m := by
  letI := Fintype.ofFinite k
  letI := Fintype.ofFinite k'
  let σ := FiniteField.frobeniusAlgHom k k'
  have hpow (j : ℕ) (x : k') : (σ^j) x = x ^ (Nat.card k ^ j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',pow_succ]
      change σ ((σ^j) x) = _
      rw [ih,pow_mul,Nat.card_eq_fintype_card]
      rfl
  have hd : Module.finrank k k' ∣ m := by
    rw [← FiniteField.orderOf_frobeniusAlgHom,orderOf_dvd_iff_pow_eq_one]
    exact AlgHom.ext fun x ↦ (hpow m x).trans (h x)
  obtain ⟨d,rfl⟩ := hd
  exact ⟨d,Nat.pos_of_mul_pos_left hm,by rw [Module.natCard_eq_pow_finrank (K:=k),pow_mul]⟩

end BUFM.PositiveBG.RelativeFrobenius

end
end


-- Positive.NormAtReturn
section


/-! # The norm identity at every positive return -/
noncomputable section
namespace BUFM.PositiveBG.RelativeFrobenius
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField Primes
variable {K B : Type u} [Field K] [NumberField K] [Field B] [NumberField B] [Algebra K B]
    {v : Place K} {l : RootIdeal K} {a b : GK K} {q : ℕ}
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 2200000

variable {Y : FieldView K B} {g : GK B} {w : Place B} {t : RootIdeal B}


theorem norm_at (K : Type u) [Field K] [NumberField K] [Algebra K B]
    {m : ℕ} (hm : 0 < m)
    (ht : Above t w) (h : Action t g (Primes.norm (Reduction.below K w)^m)) :
    ∃ d : ℕ, 0 < d ∧ Primes.norm w ^ d = Primes.norm (Reduction.below K w)^m := by
  let v := Reduction.below K w
  haveI : v.val.IsMaximal := res_max v
  haveI : w.val.IsMaximal := res_max w
  letI := Ideal.Quotient.field v.val
  letI := Ideal.Quotient.field w.val
  letI : Algebra (residueAt v) (residueAt w) :=
    Ideal.Quotient.algebraQuotientOfLEComap (R := 𝓞 K) (A := 𝓞 B) (p:=v.val) (P:=w.val) le_rfl
  haveI := res_finite v

  haveI := res_finite w
  exact finite_degree (k := residueAt v) (k' := residueAt w) hm (action_fixes ht h)

theorem over_return (Y : FieldView K B) (z : Frobenius K) (m : ℕ) (hm : 0 < m)
    (h : z.φ⁻¹ ^ m ∈ Y.emb.range) :
    ∃ (w : Place B) (d : ℕ), Above (Y.transfer z.w) w ∧ 0 < d ∧
      Primes.norm w ^ d = Primes.norm z.v ^ m := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨w,hw⟩ := Y.transfer_above z.frob.1
  have hb := Y.below_eq z.frob.1 hw
  have ha : Action (Y.transfer z.w) g⁻¹ (Primes.norm z.v ^ m) := by
    apply action_up
    rw [map_inv,hg,inv_pow,inv_inv]
    exact iterate z.frob m
  obtain ⟨d,hd,hq⟩ := norm_at K hm hw (by rwa [hb])
  rw [hb] at hq
  exact ⟨w,d,hw,hd,hq⟩

end BUFM.PositiveBG.RelativeFrobenius

end
end


-- Positive.FermatSource
section




/-! # Recovering the entire special-fibre calculation from the full trace -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

open Fermat
variable {D : Numbers} {A : GL ι k}


variable {F : Type u} [Field F] [Fintype F] {e : ι ≃ Index D.r}

omit [DecidableEq ι] in
theorem admissible (D : Numbers) (e : ι ≃ Index D.r) :
    Admissible (labels D e) :=
  ⟨(exponent_inj D.odd D.size).comp e.injective,
    fun i ↦ exponent_ne D.odd D.size (e i), D.odd, sum_labels e⟩

/-- The integral lattice and its full Fermat cohomology realization.
The embedding of roots of unity uses the inverse of the character
in the pullback action. -/
structure FullAtZero (D : Numbers) (e : ι ≃ Index D.r) (A : GL ι k)
    (F : Type u) [Field F] [Fintype F] where
  O : Type u
  [ring : CommRing O]
  [normal : IsIntegrallyClosed O]
  K : Type u
  [fieldK : Field K]
  [alg : Algebra O K]
  [frac : IsFractionRing O K]
  [cz : CharZero K]
  q : O →+* k
  W : GL ι O
  red : GeneralLinearGroup.map q W = A
  β : rootsOfUnity D.m (AlgebraicClosure F) →* K
  inj : Function.Injective β
  full : FullTrace (labels D e) (Fintype.card F)
    (twist ((algebraMap K (AlgebraicClosure K)).toMonoidHom.comp β))
    (((algebraMap K (AlgebraicClosure K)).comp (algebraMap O K)).mapMatrix W.val)

attribute [instance] FullAtZero.ring FullAtZero.normal FullAtZero.fieldK
  FullAtZero.alg FullAtZero.frac FullAtZero.cz

theorem FullAtZero.specializes (T : FullAtZero D e A F)
    (d : D.m ∣ Fintype.card F - 1) : Nonempty (AtZero D e A) := by
  haveI : Nonempty ι := ⟨e.symm (Sum.inl 0)⟩
  let a := algebraMap T.K (AlgebraicClosure T.K)
  let f := algebraMap F (AlgebraicClosure F)
  let β' := a.toMonoidHom.comp T.β
  have hb : Function.Injective β' := a.injective.comp T.inj
  obtain ⟨ψ,hψ⟩ := exists_primitive F (AlgebraicClosure T.K)
  refine ⟨{ F := F, E := AlgebraicClosure F, f := f, d := d
            O := T.O, K := T.K, Ω := AlgebraicClosure T.K, a := a, q := T.q
            Δ := GeneralLinearGroup.det T.W, red := ?_
            χ := orbit f d β', inj := orbit_distinct f d hb
            χ₀ := fun b y ↦ orbit f d T.β b y, descent := orbit_descent f d T.β a
            ψ := ψ, primitive := hψ
            X := twist β', agree := orbit_agree f d β', trace := ?_ }⟩
  · exact (T.q.map_det T.W.val).trans (congrArg (fun B : GL ι k ↦ B.val.det) T.red)
  · exact ((a.comp (algebraMap T.O T.K)).map_det T.W.val).trans
      (T.full.determinant (admissible D e) (orbit_distinct f d hb) (orbit_agree f d β'))

end BUFM.Dwork.Matching

end
end


-- Positive.DiagonalSymmetries
section



/-! # Integral diagonal symmetries of the Dwork pencil -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
namespace Diagonal
variable {O E V ι : Type u} [CommRing O] [IsDomain O] [Field E] [Fintype V]
    [DecidableEq V] [Fintype ι] {m : ℕ} [NeZero m] {s : ι → ZMod m}
    {ξ : Oˣ} {f : O →+* E}
set_option maxHeartbeats 2400000

/-- We work before dividing by the scalars. -/
def symmetry (s : ι → ZMod m) (O : Type u) [CommRing O] :
    Subgroup (Slots s → rootsOfUnity m O) where
  carrier := {z | ∏ x, z x = 1}
  one_mem' := prod_const_one
  mul_mem' {a b} ha hb := by
    change ∏ x, a x * b x = 1
    rw [prod_mul_distrib,show ∏ x, a x = 1 from ha,one_mul];exact hb
  inv_mem' {a} ha := by
    change ∏ x, (a x)⁻¹ = 1
    rw [prod_inv_distrib,show ∏ x, a x = 1 from ha,inv_one]

theorem unit_order [DecidableEq ι] (s : ι → ZMod m) (hx : IsPrimitiveRoot ξ m) (hu : IsUnit (m : O)) :
    IsUnit (Fintype.card (symmetry s O) : O) := by
  have hd := (symmetry s O).card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_fun,
    hx.card_rootsOfUnity'] at hd
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) (by rw [Nat.cast_pow];exact hu.pow _)

def eigenvalue (f : O →+* E) (b : ZMod m) : rootsOfUnity m O →* E :=
  ((f.toMonoidHom.comp (Units.coeHom O)).comp (rootsOfUnity m O).subtype).comp
    (powMonoidHom b.val)

omit [IsDomain O] in
theorem eval_add (f : O →+* E) (b d : ZMod m) (x : rootsOfUnity m O) :
    eigenvalue f (b+d) x = eigenvalue f b x * eigenvalue f d x := by
  have h := (mem_rootsOfUnity _ x.val).mp x.prop
  change f (x.val.val ^ (b+d).val) = f (x.val.val ^ b.val) * f (x.val.val ^ d.val)
  rw [ZMod.val_add,← pow_eq_pow_mod _ (show x.val.val ^ m = 1 from congrArg Units.val h),
    pow_add,map_mul]

omit [IsDomain O] in
theorem separates (hf : Function.Injective f) (hx : IsPrimitiveRoot ξ m) :
    separates_differences (eigenvalue f (m := m)) := by
  let z : rootsOfUnity m O := ⟨ξ,(mem_rootsOfUnity _ _).mpr hx.pow_eq_one⟩
  intro i j a b h
  have he : eigenvalue f (i+b) z = eigenvalue f (a+j) z := by
    rw [eval_add,eval_add]
    have h₀ := h z
    rw [← div_eq_mul_inv,← div_eq_mul_inv] at h₀
    exact (div_eq_div_iff ((Group.isUnit z).map _).ne_zero ((Group.isUnit z).map _).ne_zero).mp h₀
  apply sub_eq_sub_iff_add_eq_add.mpr
  exact ZMod.val_injective m (hx.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (Units.ext (hf he)))

end Diagonal
end BUFM.Dwork.DualPair.Integral

end
end


-- Positive.IntegralTupleCharacter
section


/-! # Integral character and its extensions to the Fermat diagonal group -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
namespace Diagonal
variable {O E V ι : Type u} [CommRing O] [IsDomain O] [Field E] [Fintype V]
    [DecidableEq V] [Fintype ι] {m : ℕ} [NeZero m] {s : ι → ZMod m}
    {ξ : Oˣ} {f : O →+* E}
set_option maxHeartbeats 2400000

def coordinate (s : ι → ZMod m) (O : Type u) [CommRing O] (t : Slots s → ZMod m) :
    symmetry s O →* Oˣ where
  toFun z := ∏ i, (z.val i).val ^ (t i).val
  map_one' := by simp
  map_mul' a b := by
    simp only [Subgroup.coe_mul,Pi.mul_apply,mul_pow,prod_mul_distrib]

abbrev select (s : ι → ZMod m) (O : Type u) [CommRing O] :=
  coordinate s O (exponentAt s)

omit [IsDomain O] in
theorem eval (f : O →+* E) (t : Slots s → ZMod m) (z : symmetry s O) :
    f (coordinate s O t z).val = tupleChar (eigenvalue f) t z.val := by
  change f (∏ i, (z.val i).val ^ (t i).val : Oˣ).val = _
  rw [← Units.coeHom_apply,map_prod,map_prod]
  rfl

omit [IsDomain O] in
theorem extends_iff [Nonempty ι] (hs : Admissible s)
    (hf : Function.Injective f) (hx : IsPrimitiveRoot ξ m) (t : Characters (Slots s) m) :
    coordinate s O t.val = select s O ↔ t ∈ Set.range hs.row := by
  constructor
  · intro he
    apply hs.in_rows (separates hf hx)
    intro z hz
    let a : symmetry s O := ⟨z,hz⟩
    exact (eval f t.val a).symm.trans (by rw [he];exact eval f (exponentAt s) a)
  rintro ⟨i,rfl⟩
  have h₀ : same_on_kernel (eigenvalue f) (hs.row i).val (exponentAt s) :=
    (translation_iff (separates hf hx) (eval_add f)).mpr ⟨s i,fun _ ↦ rfl⟩
  apply MonoidHom.ext
  intro z
  apply Units.ext
  apply hf
  rw [select,eval,eval]
  exact h₀ z.val z.property

omit [IsDomain O] in
theorem negative (s : ι → ZMod m) :
    coordinate s O (-exponentAt s) = (select s O)⁻¹ := by
  apply MonoidHom.ext
  intro z
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm]
  change (∏ i, (z.val i).val ^ (exponentAt s i).val) *
    (∏ i, (z.val i).val ^ (-exponentAt s i).val) = 1
  rw [← prod_mul_distrib]
  refine prod_eq_one (fun i _ ↦ ?_)
  have h := (mem_rootsOfUnity _ _).mp (z.val i).property
  rw [← pow_add,pow_eq_pow_mod _ h,← ZMod.val_add,add_neg_cancel,ZMod.val_zero,pow_zero]

end Diagonal
end BUFM.Dwork.DualPair.Integral

end
end


-- Positive.ProjectorMultiplicity
section



/-! # Trace and multiplicity of an integral character projector -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

variable [IsDomain O] {J : Type u} [Fintype J] (b : J → (H →* Oˣ))
open scoped Classical

theorem sum_values (χ ψ : H →* Oˣ) :
    ∑ g, (χ g⁻¹).val * (ψ g).val =
      if ψ = χ then (Fintype.card H : O) else 0 := by
  split
  · subst ψ
    simp only [← Units.val_mul,← map_mul,inv_mul_cancel,map_one,Units.val_one,
      sum_const,card_univ,nsmul_one]
  rename_i hn
  let d := χ⁻¹ * ψ
  have h : (Units.coeHom O).comp d ≠ 1 := by
    intro he
    have h₀ : d = 1 := MonoidHom.ext fun g ↦ Units.ext (DFunLike.congr_fun he g)
    exact hn (inv_mul_eq_one.mp h₀).symm
  simp_rw [map_inv]
  exact sum_hom_units_eq_zero _ h

theorem trace_of_weights (a : H →* Matrix V V O) (χ : H →* Oˣ)
    (hc : c * (Fintype.card H : O) = 1)
    (ht : ∀ g, (a g).trace = ∑ j, (b j g).val) :
    (part a χ c).trace = (univ.filter fun j ↦ b j = χ).card := by
  rw [part,Matrix.trace_smul,Matrix.trace_sum]
  simp_rw [Matrix.trace_smul,ht,smul_eq_mul,mul_sum]
  rw [Finset.sum_comm,← sum_boole]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_sum,sum_values]
  split
  · exact hc
  exact mul_zero _

end Integral
end BUFM.Dwork.DualPair

end
end


-- Positive.DistinctFermatCharacters
section


/-! # The selected character is distinct from its inverse -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
namespace Diagonal
variable {O E V ι : Type u} [CommRing O] [IsDomain O] [Field E] [Fintype V]
    [DecidableEq V] [Fintype ι] {m : ℕ} [NeZero m] {s : ι → ZMod m}
    {ξ : Oˣ} {f : O →+* E}
set_option maxHeartbeats 2400000

omit [IsDomain O] in
theorem distinct [Nonempty ι] (hs : Admissible s) (hl : Fintype.card ι + 1 < m)
    (hf : Function.Injective f) (hx : IsPrimitiveRoot ξ m) :
    select s O ≠ (select s O)⁻¹ := by
  intro he
  rw [← negative] at he
  have ha : same_on_kernel (eigenvalue f) (exponentAt s) (-exponentAt s) := by
    intro z hz
    let a : symmetry s O := ⟨z,hz⟩
    exact (eval f (exponentAt s) a).symm.trans (by rw [← select,he];exact eval f _ a)
  obtain ⟨b,hb⟩ := restriction_translation (separates hf hx) ha
  have ht (i : Slots s) : (2 : ZMod m) * exponentAt s i = b := by
    have hi := hb i
    rw [Pi.neg_apply] at hi
    rw [two_mul]
    exact (eq_neg_add_iff_add_eq.mp hi)
  have hu : IsUnit (2 : ZMod m) := by
    have h := (two hs.odd).isUnit
    simpa [two] using h
  have hc : Fintype.card {z : ZMod m // z ∉ Set.range (removed s)} ≤ 1 := by
    rw [Fintype.card_le_one_iff]
    exact fun a d ↦ Subtype.ext (hu.mul_left_cancel ((ht (.inr a)).trans (ht (.inr d)).symm))
  have h := slot_count hs.injective
  unfold Slots at h
  rw [Fintype.card_sum] at h
  omega

omit [IsDomain O] in
theorem distinct_at_degree (D : Numbers) (e : ι ≃ Index D.r)
    {ξ : Oˣ} (hf : Function.Injective f) (hx : IsPrimitiveRoot ξ D.m) :
    select (labels D e) O ≠ (select (labels D e) O)⁻¹ := by
  have hn := D.n_pos
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by rw [rank_eq e];omega)
  refine distinct (admissible D e) ?_ hf hx
  rw [rank_eq e]
  have := D.size
  unfold Numbers.n Numbers.m
  omega

end Diagonal
end BUFM.Dwork.DualPair.Integral

end
end


-- Positive.FermatProjectorRank
section



/-! # Rank of the selected integral summand from the Fermat decomposition -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
namespace Diagonal
variable {O E V ι : Type u} [CommRing O] [IsDomain O] [Field E] [Fintype V]
    [DecidableEq V] [Fintype ι] {m : ℕ} [NeZero m] {s : ι → ZMod m}
    {ξ : Oˣ} {f : O →+* E}
set_option maxHeartbeats 2400000

/-- The Fermat eigenbasis in characteristic zero, before the choice
of a character of the subgroup preserving the pencil (Katz, Lemma 3.1). -/
structure Decomposition (s : ι → ZMod m) (f : O →+* E)
    (a : (Slots s → rootsOfUnity m O) →* Matrix V V O) where
  U : Matrix V (Characters (Slots s) m) E
  L : Matrix (Characters (Slots s) m) V E
  ul : U * L = 1
  lu : L * U = 1
  eigen : ∀ z, f.mapMatrix (a z) * U =
    U * diagonal fun t ↦ tupleChar (eigenvalue f) t.val z

variable {a : (Slots s → rootsOfUnity m O) →* Matrix V V O}

omit [IsDomain O] in
theorem trace_identity (C : Decomposition s f a) (hf : Function.Injective f)
    (z : symmetry s O) :
    ((a.comp (symmetry s O).subtype) z).trace =
      ∑ t : Characters (Slots s) m, (coordinate s O t.val z).val := by
  apply hf
  have h : f ((a.comp (symmetry s O).subtype) z).trace = (f.mapMatrix (a z.val)).trace := by
    rw [Matrix.trace,map_sum]
    rfl
  rw [h]
  conv_lhs =>
    enter [1]
    rw [← Matrix.mul_one (f.mapMatrix _),← C.ul,← Matrix.mul_assoc,C.eigen]
  rw [trace_mul_comm,← Matrix.mul_assoc,C.lu,Matrix.one_mul,trace_diagonal,map_sum]
  exact Finset.sum_congr rfl fun t _ ↦ (eval f t.val z).symm

theorem rank [DecidableEq ι] [Nonempty ι] (hs : Admissible s) (C : Decomposition s f a)
    (hf : Function.Injective f) (hx : IsPrimitiveRoot ξ m) {c : O}
    (hc : c * (Fintype.card (symmetry s O) : O) = 1) :
    (part (a.comp (symmetry s O).subtype) (select s O) c).trace = Fintype.card ι := by
  let b := fun t : Characters (Slots s) m ↦ coordinate s O t.val
  have he : univ.filter (fun t ↦ b t = select s O) = univ.image hs.row := by
    ext t
    rw [mem_filter,mem_image]
    simp only [mem_univ,true_and,b,extends_iff hs hf hx,Set.mem_range]
  rw [trace_of_weights b _ _ hc (trace_identity C hf),he,card_image_of_injective _ hs.row_injective,
    card_univ]

end Diagonal
end BUFM.Dwork.DualPair.Integral

end
end


-- Positive.CoordinateRestriction
section




/-! # Restriction of the characteristic polynomial to the surviving lines -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
namespace Diagonal
variable {O E V ι : Type u} [CommRing O] [IsDomain O] [Field E] [Fintype V]
    [DecidableEq V] [Fintype ι] {m : ℕ} [NeZero m] {s : ι → ZMod m}
    {ξ : Oˣ} {f : O →+* E}
set_option maxHeartbeats 2400000

variable [DecidableEq ι] {Z : Matrix V ι E} {T : Matrix ι ι E}

theorem restricted_polynomial (r : ι → V) (d : V → E)
    (hi : Function.Injective Z.mulVec) (h : ∀ i ∉ Set.range r, ∀ j, Z i j = 0)
    (he : diagonal d * Z = Z * T) : T.charpoly = (diagonal (d ∘ r)).charpoly := by
  let U := (selected_invertible r hi h).unit
  have hm : diagonal (d ∘ r) * U.val = U.val * T := by
    ext i j
    have hz := congrArg (fun A ↦ A (r i) j) he
    simp only [diagonal_mul] at hz
    rw [diagonal_mul]
    exact hz
  rw [← Discriminant.poly_conj U T,← hm,Matrix.mul_assoc,U.val_inv,Matrix.mul_one]

variable {a : (Slots s → rootsOfUnity m O) →* Matrix V V O}
   {c : O} (C : Decomposition s f a)
   (F : Frame (part (a.comp (symmetry s O).subtype) (select s O) c) ι)

def columns := C.L * F.U.map f

theorem inverse_left :
    F.L.map f * C.U * columns C F = 1 := by
  rw [columns,← Matrix.mul_assoc,Matrix.mul_assoc (F.L.map f),C.ul,
    Matrix.mul_one,← Matrix.map_mul,F.lu]
  exact f.mapMatrix.map_one

theorem columns_injective : Function.Injective (columns C F).mulVec := by
  have h : Function.LeftInverse (F.L.map f * C.U).mulVec (columns C F).mulVec := by
    intro x
    rw [Matrix.mulVec_mulVec,inverse_left,one_mulVec]
  exact h.injective

omit [IsDomain O] [DecidableEq ι] in
theorem eigen_dual (C : Decomposition s f a) (z : Slots s → rootsOfUnity m O) :
    (diagonal fun t : Characters (Slots s) m ↦ tupleChar (eigenvalue f) t.val z) * C.L =
      C.L * f.mapMatrix (a z) := by
  conv_lhs =>
    lhs
    rw [← Matrix.one_mul (diagonal _),← C.lu,Matrix.mul_assoc,← C.eigen]
  rw [Matrix.mul_assoc,Matrix.mul_assoc _ _ C.L,C.ul,Matrix.mul_one]

end Diagonal
end BUFM.Dwork.DualPair.Integral

end
end


-- Positive.CyclotomicOrientation
section


/-! # Matching primitive roots in the residue and coefficient fields -/
noncomputable section
namespace BUFM.Dwork.Fermat.Orientation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {F E : Type u} [Field F] [Field E] {m : ℕ} [NeZero m]
    {ζ : F} {ξ : E} (h : IsPrimitiveRoot ζ m) (g : IsPrimitiveRoot ξ m)

include h g in
theorem match_pow {a b : ℕ} : ζ ^ a = ζ ^ b ↔ ξ ^ a = ξ ^ b := by
  have h₁ : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,NeZero.pos m,h.pow_eq_one⟩
  have h₂ : IsOfFinOrder ξ := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,NeZero.pos m,g.pow_eq_one⟩
  rw [h₁.pow_eq_pow_iff_modEq,h₂.pow_eq_pow_iff_modEq,← h.eq_orderOf,← g.eq_orderOf]

def index (x : rootsOfUnity m F) : ℕ :=
  (h.eq_pow_of_pow_eq_one (show (x.val : F)^m = 1 by
    rw [← Units.val_pow_eq_pow_val,x.property,Units.val_one])).choose

theorem eval (x : rootsOfUnity m F) : ζ ^ index h x = x.val :=
  (h.eq_pow_of_pow_eq_one (show (x.val : F)^m = 1 by
    rw [← Units.val_pow_eq_pow_val,x.property,Units.val_one])).choose_spec.2

def mapRoot : rootsOfUnity m F →* E where
  toFun x := ξ ^ index h x
  map_one' := by
    rw [← pow_zero ξ,← match_pow h g,eval,pow_zero]
    rfl
  map_mul' x y := by
    rw [← pow_add,← match_pow h g,pow_add,eval,eval,eval]
    rfl

theorem injective : Function.Injective (mapRoot h g) := by
  intro x y he
  apply rootsOfUnity.coe_injective
  exact (eval h x).symm.trans (((match_pow h g).mpr he).trans (eval h y))

end BUFM.Dwork.Fermat.Orientation

end
end


-- Positive.RankOverIntegralBase
section



/-! # Constancy of the numerical rank of an idempotent over an integral base -/
noncomputable section
namespace BUFM.Dwork.DualPair
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace Integral
variable {O Γ V ι H : Type u} [CommRing O] [Group Γ] [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [CommGroup H] [Fintype H]
    {δ : Γ →* ℤ} {μ : Γ →* Oˣ}
    {a : H →* Matrix V V O} {χ ψ : H →* Oˣ} {c : O}
set_option maxHeartbeats 2200000

open scoped Classical
namespace Bundle
variable {A E I J : Type u} [CommRing A] [IsDomain A] [Field E] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {f : O →+* E}
set_option maxHeartbeats 3200000

omit [IsDomain A] in
theorem map_trace (g : A →+* E) (e : Matrix V V A) :
    (g.mapMatrix e).trace = g e.trace := by
  rw [Matrix.trace,Matrix.trace,map_sum]
  rfl

theorem trace_projection (e : Matrix V V E) (he : e * e = e) :
    ∃ d : ℕ, e.trace = (d : E) := by
  let l := toLin' e
  have hp : LinearMap.IsProj (LinearMap.range l) l := by
    refine ⟨fun _ ↦ LinearMap.mem_range_self l _,?_⟩
    rintro _ ⟨x,rfl⟩
    change ((toLin' e).comp (toLin' e)) x = toLin' e x
    rw [← toLin'_mul,he]
  refine ⟨finrank E (LinearMap.range l),?_⟩
  have hr := hp.trace
  rw [LinearMap.trace_eq_matrix_trace E (Pi.basisFun E V)] at hr
  change Matrix.trace (LinearMap.toMatrix' (toLin' e)) = _ at hr
  simpa using hr

theorem constant_rank (g h : A →+* E) (P : Matrix V V A) (hp : P * P = P) :
    (g.mapMatrix P).trace = (h.mapMatrix P).trace := by
  let t := algebraMap A (FractionRing A)
  obtain ⟨d,hd⟩ := trace_projection (t.mapMatrix P) (by rw [← map_mul,hp])
  rw [map_trace,← map_natCast t] at hd
  have he := IsFractionRing.injective A (FractionRing A) hd
  rw [map_trace,map_trace,he,map_natCast,map_natCast]

end Bundle

end Integral
end BUFM.Dwork.DualPair

end
end
