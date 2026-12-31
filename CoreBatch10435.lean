import CoreBatch10429
import CoreBatch10428
import CoreBatch10433
import CoreBatch10398
import CoreBatch00302
import CoreBatch10401
import CoreBatch00499
import CoreBatch10282
import CoreBatch10408
import Mathlib.FieldTheory.Normal.Basic
import CoreBatch10391
import CoreBatch10416


-- Positive.TheSemistableSubspaceTestUsingOnlySolutionDimensions
section




/-! # The subspace test from dimensions of finite solution spaces -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Monodromy
open Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R]
    {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

variable {δ : R →ₗ[k] R} {A : V →ₗ[K] V}
    {N : (R ⊗[K] V) → (R ⊗[K] V)}
    (hA : preserved A C) (hN : ∀ x y, N (x+y) = N x + N y)
    (hm : ∀ a x, N (a ⊗ₜ[K] x) = δ a ⊗ₜ[K] x + a ⊗ₜ[K] A x)

variable [Algebra k D] {j : R →ₐ[k] D} {l : L →ₐ[K] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {Y : Type u} [AddCommGroup Y] [Module k Y]
    (h : preserved ψ C) (hT : ∀ x y, T (x+y) = T x + T y)
    (he : ∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x)


open Canonical
attribute [local instance] Canonical.restricted Canonical.tower
variable {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable [Algebra k K] [FiniteDimensional K V] [Nontrivial R]
    {v : K → ℚ} {σ : K ≃ₐ[k] K} {p : ℕ}
    (hv : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (hi : ∀ a, v (σ a) = v a)
    (hj : Function.Injective ψ) (hp : ∀ x y, ψ (x+y) = ψ x + ψ y)
    (hs : ∀ a x, ψ (a • x) = σ a • ψ x) (rel : ∀ x, A (ψ x) = (p:K) • ψ (A x))
    (hf : Antitone f) (lo : ∃ a, f a = ⊤) (up : ∃ b, f b = ⊥)
    (hc : constants δ φ j Λ)
    (H : Compatible φ j i Λ T (periodStep l Λ f) e d)
    (HN : ∀ x, e (N x) = diff δ (e x))
    (cf : solutionDimension p δ φ i l Λ σ v)
include hN hm hT he hv hi hj hp hs rel hf lo up hc H HN cf in
theorem rank_criterion :
    weak v ψ A f C ↔ ∃ U, Matched e C U := by
  by_cases heq : C = ⊥
  · subst C
    have h0 : v 1 = 0 := by
      have := hv 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at this
      exact (add_eq_left.mp this.symm)
    exact iff_of_true (zero_test h0 ψ (by simpa using hp 0 0) A f)
      ⟨⊥,by rw [Matched,Submodule.baseChange_bot,Submodule.map_bot,Submodule.baseChange_bot]⟩
  have hx : 0 < finrank K C := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp heq)
  have hboth (hh : preserved ψ C) (ha : preserved A C) :=
    positive_rank C ha hN hm hh hT he hv hi hj hp hs rel hf lo up hc H HN cf hx
  constructor
  · rintro hw
    exact (hboth hw.choose hw.choose_spec.1).mp hw
  · rintro ⟨U,hU⟩
    obtain ⟨hψ,hA⟩ := stable_pair C hm he (zero_at_one hc) (of_match H HN hU)
    exact (hboth hψ hA).mpr ⟨U,hU⟩

end Monodromy

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheFullPeriodComparisonAndTheSolutionDimensionTheorem
section



/-! # From the dimension theorem to all subobjects of a semistable representation -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K]


namespace Monodromy
variable {W : Type u} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [FiniteDimensional K V]

theorem match_from_dimension [Nontrivial R] {p : ℕ} {δ : R →ₗ[k] R} {φ : R →ₐ[k] R} {i : R →ₐ[K] D}
    {l : L →ₐ[K] D} {Λ : ℤ → Set D} {σ : K ≃ₐ[k] K} {v : K → ℚ}
    (hd : ∀ a b, δ (a*b) = δ a * b + a * δ b)
    (hc : letI := scalarRing i k
          constants δ φ (overGround i k) Λ)
    (hv : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b) (hinv : ∀ a, v (σ a) = v a)
    (ht : solutionDimension p δ φ i l Λ σ v)
    (ψ : V → V) (A : V →ₗ[K] V) (f : ℤ → Submodule L (L ⊗[K] V))
    (inj : Function.Injective ψ) (add : ∀ x y, ψ (x+y) = ψ x + ψ y)
    (semi : ∀ a x, ψ (a • x) = σ a • ψ x)
    (rel : ∀ x, A (ψ x) = (p:K) • ψ (A x))
    (mono : Antitone f) (lo : ∃ a, f a = ⊤) (hi : ∃ b, f b = ⊥)
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    (hφ : ∀ x, value e (ψ x) = push φ (value e x))
    (hN : ∀ x, value e (A x) = diff δ (value e x))
    (H : filtered i l Λ f e) (C : Submodule K V) :
    weak v ψ A f C ↔ ∃ U, Matched e C U := by
  letI := scalarRing i k
  obtain ⟨d,he,hf⟩ := H
  have hb : Compatible φ (overGround i k) i Λ (transfer φ e) (periodStep l Λ f) e d :=
    ⟨he,fun _ ↦ e.apply_symm_apply _,hf⟩
  exact rank_criterion C (transported_add δ e) (transported_pure δ hd e A hN)
    (transfer_add _ _) (transfer_on_base φ e ψ hφ) hv hinv inj add semi rel mono lo hi
    hc hb (fun _ ↦ e.apply_symm_apply _) ht

end Monodromy

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.OneComparisonOverTheAlgebraicClosureOfTheRationalPrimeField
section



/-! # The algebraic closure and its valuation ring over the rational local field -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline
open IsLocalRing OrderedFlag Reduction SinglePlace Coefficient
universe u
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]

def AtComparison (κ : ℤ_[p] →+* V.D) (D : Coefficient.Comparison V.D) : Prop :=
  LocalCoefficients κ (base V) ∧
    letI := ((base V).comp ((inc V).comp κ)).toAlgebra
    D.A.toSubring = (integralClosure ℤ_[p] (Closure V.D)).toSubring

theorem at_comparison (κ : ℤ_[p] →+* V.D) (D : Coefficient.Comparison V.D) :
    AtComparison κ D := by
  refine ⟨local_coefficients κ (base V) (closed_point κ),?_⟩
  letI := ((base V).comp ((inc V).comp κ)).toAlgebra
  letI := κ.toAlgebra
  haveI := IsScalarTower.of_algebraMap_eq (R:=ℤ_[p]) (S:=V.D) (A:=Closure V.D)
    fun x ↦ base_eval V (κ x)
  haveI : Module.Finite ℤ_[p] V.D := finite_scalar_map κ
  apply SetLike.ext
  intro x
  change x ∈ D.A ↔ IsIntegral ℤ_[p] x
  rw [D.integers_iff]
  exact ⟨fun hx ↦ isIntegral_trans x hx, fun hx ↦ hx.tower_top⟩

end BUFM.PositiveBG.Crystalline

end
end


-- Positive.TheRationalTateTwistOfTheWholeRealPencil
section





/-! # Deriving the twist on the entire Betti realization before using any projector -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Untwisted
variable {W : Curves.Valuation.{u} p} [CharZero V.D] [CharZero W.D]
    {hω : IsPrimitiveRoot ω m} (f : V.D ≃+* W.D) (j : AlgebraicClosure K →+* world V)

variable [NumberField K]


namespace PrimeAction
variable (T : PrimeAction G p)
    {L : Type u} [Field L] [NumberField L] [Algebra K L]
    (Z : LinePaths π m) (Y : FieldView K L) (x : L) (hx : x^m ≠ 1)
    {P : DirectArtin.Family.{u}}

def smoothBasis (B : RationalTheory.{u}) (v : atPrime L p) : Prop :=
  ∀ (w : RootIdeal L) (hw : Above w v.val),
    (B.atPlace v w hw).invariantBasis (fun g ↦
      (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (T.s (Z.path Y x hx g.val)))

def shifted (d : ℕ) (g : GK L) :=
  (epsilon L p g).val ^ d • T.s (Z.path Y x hx g)

omit [NumberField K] in
theorem shiftedBasis (hB : Rational.LocalTate B) (v : atPrime L p)
    (h : T.smoothBasis Z Y x hx B v) (κ : ℤ_[p] →+* V.D)
    (w : RootIdeal L) (hw : Above w v.val) (d : ℕ) :
    (B.rings.atPlace κ v w hw).trivializes fun g ↦
      κ.mapMatrix (T.shifted Z Y x hx d g.val) := by
  obtain ⟨t,ht⟩ := hB v w hw
  apply Crystalline.invariant_extension B κ v w hw
  exact (B.atPlace v w hw).integral_twist (fun g ↦ epsilon L p g.val)
    t ht (fun g ↦ T.s (Z.path Y x hx g.val)) (h w hw) d

omit [CharZero V.D] [NumberField K] in
theorem shifted_eq (κ : ℤ_[p] →+* V.D) (d : ℕ) (g : GK L) :
    κ.mapMatrix (T.shifted Z Y x hx d g) =
      κ ((epsilon L p g).val ^ d) • (T.extend V κ).r (Z.path Y x hx g) :=
  RationalPeriods.scaleMap _ _ _

end PrimeAction
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.TheNormalizedRealProjectorOnTheWholeRationalBasis
section


/-! # The Tate twist of the real summand has a crystalline basis at good reduction -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Untwisted
variable {W : Curves.Valuation.{u} p} [CharZero V.D] [CharZero W.D]
    {hω : IsPrimitiveRoot ω m} (f : V.D ≃+* W.D) (j : AlgebraicClosure K →+* world V)

variable [NumberField K]


namespace PrimeAction
variable (T : PrimeAction G p)
    {L : Type u} [Field L] [NumberField L] [Algebra K L]
    (Z : LinePaths π m) (Y : FieldView K L) (x : L) (hx : x^m ≠ 1)
    {P : DirectArtin.Family.{u}}

variable {u : (world V)ˣ} {hu : IsPrimitiveRoot u m}

theorem goodSummand (hB : Rational.LocalTate B) {v : atPrime L p}
    (h : T.smoothBasis Z Y x hx B v) (κ : ℤ_[p] →+* V.D)
    (U : Projected C V hω hu ι) (ht : RootTrace m K) :
    let S := U.original (T.extend V κ) ht
    S.goodAt B (S.normalized Z Y x hx) v := by
  let S := U.original (T.extend V κ) ht
  intro S' w hw
  let d := degree m (Fintype.card ι)
  change (B.rings.atPlace κ v w hw).trivializes (fun g ↦
    (S.normalized Z Y x hx g.val).val)
  apply (B.rings.atPlace κ v w hw).on_summand
    (T.shiftedBasis Z Y x hx hB v h κ w hw d) U.basis
  · intro g
    rw [shifted_eq,Matrix.smul_mul,Matrix.mul_smul,U.commutes (T.extend V κ) ht]
  · intro g
    rw [shifted_eq,Matrix.smul_mul,U.basis.cut_columns _ (U.commutes _ ht)]
    let t := Z.path Y x hx g.val
    change _ • (U.basis.U * (S.r t).val) = U.basis.U * ((S.shift t).val • (S.r t).val)
    rw [Matrix.mul_smul,S.shift_value,show π t = Y.emb g.val from Z.square Y x hx g.val,
      Y.cyclotomic,Units.val_pow_eq_pow_val,map_pow]
    rfl

end PrimeAction
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.LocalTestsOnTheUntwistedWholeRealFibre
section



/-! # Tests on the real pencil before projection and Tate twist -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Untwisted
variable {W : Curves.Valuation.{u} p} [CharZero V.D] [CharZero W.D]
    {hω : IsPrimitiveRoot ω m} (f : V.D ≃+* W.D) (j : AlgebraicClosure K →+* world V)

variable [NumberField K]

open Induction
variable {P : DirectArtin.Family.{u}}

def PrimeAction.SmoothSplit (T : PrimeAction G p)
    (B : RationalTheory.{u}) (P : DirectArtin.Family.{u}) (Z : LinePaths π m)
    (ht : RootTrace m K) (hω : IsPrimitiveRoot ω m) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    Prop :=
  m ∣ p-1 → ∃ (V : Curves.Valuation.{u} p) (_ : CharZero V.D) (κ : ℤ_[p] ≃+* V.D)
    (j : AlgebraicClosure K →+* world V)
    (U : Projected C V hω (Betti.primitiveAt j hω) ι),
    let S := U.original (T.extend V κ.toRingHom) ht
    ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1),
    OddBoundary m p x (S.initial Z Y x hx) ∧
    (∀ v : atPrime L p, Nonempty (GoodPencil.ReductionAt v.val x m) →
      T.smoothBasis Z Y x hx B v) ∧
    (∀ v : PointAt L p, Small v.v x 1 →
      S.onAllUnits P (S.normalized Z Y x hx) v)

theorem PrimeAction.SmoothSplit.tests {T : PrimeAction G p} {Z : LinePaths π m}
    {ht : RootTrace m K} (h : T.SmoothSplit B P Z ht hω ι) (hB : Rational.LocalTate B) :
    T.OneSplit B P.inertiaSystem Z ht hω ι := by
  intro ha
  obtain ⟨V,hV,κ,j,U,h⟩ := h ha
  refine ⟨V,hV,κ,j,U,?_⟩
  intro L _ _ _ Y hr x hx
  obtain ⟨h₁,h₂,h₃⟩ := h Y hr x hx
  exact ⟨h₁,fun v hv ↦ T.goodSummand Z Y x hx hB (h₂ v hv) κ.toRingHom U ht,
    fun _ v hv ↦ (h₃ v hv).ordinary⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.TheRelativeHodgeBundleDeterminedByItsFermatLabels
section



/-! # Recovering the decomposition of the moving Hodge fibre from the Fermat fibre -/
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

open Bundle Hecke PositiveBG.AtCoefficient

structure Reference (s : ι → ZMod m) (f : O →+* E) (ω η : E) where
  A : Type u
  [ring : CommRing A]
  [domain : IsDomain A]
  i : O →+* A
  zero : A →+* E
  point : A →+* E
  over_zero : zero.comp i = f
  over_point : point.comp i = f
  V : Type u
  [finite : Fintype V]
  [eq : DecidableEq V]
  B : HodgeAction (symmetry s O) V A
  origin : Characters (Slots s) m → ℤ
  degree : ∀ t, first_degree ω η t (origin t)
  fermat : Split B zero f (fun t : Characters (Slots s) m ↦ coordinate s O t.val) origin
  separate : Specialization.separate B

attribute [instance] Reference.ring Reference.domain Reference.finite Reference.eq

variable {ω η : E}

def Reference.variation [CharZero E] (T : Reference s f ω η) (hi : Function.Injective f)
    (hu : IsUnit (Nat.card (symmetry s O) : O)) : Variation s f ω η where
  A := T.A
  i := T.i
  zero := T.zero
  point := T.point
  over_zero := T.over_zero
  over_point := T.over_point
  V := T.V
  B := T.B
  origin := T.origin
  degree := T.degree
  fermat := T.fermat
  I := Characters (Slots s) m
  b t := coordinate s O t.val
  w := T.origin
  fibre := (Specialization.split T.fermat T.over_zero T.over_point
    (show IsUnit (Fintype.card (symmetry s O) : O) by
      rwa [← Nat.card_eq_fintype_card]).val_inv_mul hi T.separate).some

end Diagonal
end BUFM.Dwork.DualPair.Integral

end
end


-- Positive.EnumeratingTheEmbeddingsByThePowersOfAFrobenius
section


/-! # All embeddings of a cyclic extension from powers of a generator -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput.Projected
open Module
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 470000
namespace LocalEmbeddings
variable {Q : Type} {K L E F S : Type u} [Field Q] [Field K] [Field L] [Field E] [Field F] 
    [Algebra Q K] [Algebra Q L] [Algebra Q E] [Algebra Q F]

theorem all_powers [FiniteDimensional Q K] [Algebra.IsSeparable Q K] [IsAlgClosed F]
    (β : K →ₐ[Q] F) (φ : K ≃ₐ[Q] K)
    {f : ℕ} (deg : finrank Q K = f) (ord : orderOf φ = f) :
    Function.Bijective (fun j : Fin f ↦ β.comp (φ ^ j.val).toAlgHom) := by
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, AlgHom.card, deg]
  refine ⟨?_,rfl⟩
  intro i j h
  apply Fin.ext
  refine pow_injOn_Iio_orderOf (x:=φ) (show i.val < orderOf φ by rw [ord]; exact i.isLt)
    (show j.val < orderOf φ by rw [ord]; exact j.isLt) ?_
  · apply AlgEquiv.ext
    intro y
    exact β.injective (AlgHom.congr_fun h y)

end LocalEmbeddings
end BUFM.Periods.Weil.Splitting.CrystalInput.Projected

end
end


-- Positive.ExtendingAnEmbeddingToAnAutomorphismOfANormalField
section



/-! # Conjugating one embedding into another over the ground field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput.Projected
open Module
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 470000
namespace LocalEmbeddings
variable {Q : Type} {K L E F S : Type u} [Field Q] [Field K] [Field L] [Field E] [Field F] 
    [Algebra Q K] [Algebra Q L] [Algebra Q E] [Algebra Q F]

theorem conjugate [Normal Q E] (a b : L →ₐ[Q] E) :
    ∃ τ : E ≃ₐ[Q] E, ∀ x, τ (a x) = b x := by
  letI : Algebra L E := a.toRingHom.toAlgebra
  haveI : IsScalarTower Q L E :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (a.commutes x).symm
  let g := b.liftNormal E
  refine ⟨AlgEquiv.ofBijective g (g.normal_bijective Q E E),fun x ↦ ?_⟩
  exact b.liftNormal_commutes E x

def continuation [Algebra E F] [IsScalarTower Q E F] [Normal Q F] (σ : E →ₐ[Q] F) :
    F ≃ₐ[Q] F :=
  (conjugate (IsScalarTower.toAlgHom Q E F) σ).choose

theorem extends_embedding [Algebra E F] [IsScalarTower Q E F] [Normal Q F]
    (σ : E →ₐ[Q] F) (x : E) : continuation σ (algebraMap E F x) = σ x :=
  (conjugate (IsScalarTower.toAlgHom Q E F) σ).choose_spec x

end LocalEmbeddings
end BUFM.Periods.Weil.Splitting.CrystalInput.Projected

end
end


-- Positive.TheFibreOfCoefficientEmbeddingsAtOneBaseLabel
section


/-! # Identifying every fibre with the embeddings fixing a chosen copy of the local field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput.Projected
open Module
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 470000
namespace LocalEmbeddings
variable {Q : Type} {K L E F S : Type u} [Field Q] [Field K] [Field L] [Field E] [Field F] 
    [Algebra Q K] [Algebra Q L] [Algebra Q E] [Algebra Q F]

variable [Algebra E F] [IsScalarTower Q E F] [Normal Q E]
    (b : S → L →ₐ[Q] E) (v : S)

def rotate (s : S) : E ≃ₐ[Q] E := (conjugate (b s) (b v)).choose

theorem rotate_on (s : S) (x : L) : rotate b v s (b s x) = b v x :=
  (conjugate (b s) (b v)).choose_spec x

def atBase (F : Type u) [Field F] [Algebra Q F] [Algebra E F] :=
  {σ : E →ₐ[Q] F // ∀ x, σ (b v x) = algebraMap E F (b v x)}

instance : Nonempty (atBase b v F) :=
  ⟨⟨IsScalarTower.toAlgHom Q E F,fun _ ↦ rfl⟩⟩

instance [FiniteDimensional Q E] : Fintype (atBase b v F) := by
  unfold atBase
  infer_instance

def combine (z : S × atBase b v F) : E →ₐ[Q] F :=
  z.2.val.comp (rotate b v z.1).toAlgHom

omit [IsScalarTower Q E F] in
theorem combine_on (z : S × atBase b v F) (x : L) :
    combine b v z (b z.1 x) = algebraMap E F (b v x) := by
  change z.2.val (rotate b v z.1 (b z.1 x)) = _
  rw [rotate_on,z.2.property]

end LocalEmbeddings
end BUFM.Periods.Weil.Splitting.CrystalInput.Projected

end
end


-- Positive.TheDistinctEmbeddingLabelsGiveDisjointFibres
section


/-! # Injectivity of the enumeration by a base label and a coefficient embedding -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput.Projected
open Module
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 470000
namespace LocalEmbeddings
variable {Q : Type} {K L E F S : Type u} [Field Q] [Field K] [Field L] [Field E] [Field F] 
    [Algebra Q K] [Algebra Q L] [Algebra Q E] [Algebra Q F]

variable [Algebra E F] [IsScalarTower Q E F] [Normal Q E]
    (b : S → L →ₐ[Q] E) (v : S)

omit [IsScalarTower Q E F] in
theorem distinct (h : Function.Injective b) :
    Function.Injective (combine b v (F:=F)) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ hst
  have e : s = t := by
    apply h
    ext x
    apply (combine b v (F:=F) (s,i)).injective
    exact (combine_on b v (s,i) x).trans (by rw [hst]; exact (combine_on b v (t,j) x).symm)
  subst t
  have hi : i = j := by
    apply Subtype.ext
    ext x
    obtain ⟨y,rfl⟩ := (rotate b v s).surjective x
    exact AlgHom.congr_fun hst y
  rw [hi]

end LocalEmbeddings
end BUFM.Periods.Weil.Splitting.CrystalInput.Projected

end
end


-- Positive.EveryCoefficientEmbeddingLiesOverOneLabel
section


/-! # Surjectivity by extending to a normal field and pulling back the base embedding -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput.Projected
open Module
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 470000
namespace LocalEmbeddings
variable {Q : Type} {K L E F S : Type u} [Field Q] [Field K] [Field L] [Field E] [Field F] 
    [Algebra Q K] [Algebra Q L] [Algebra Q E] [Algebra Q F]

variable [Algebra E F] [IsScalarTower Q E F] [Normal Q E]
    (b : S → L →ₐ[Q] E) (v : S)

variable [Normal Q F]

theorem covers (h : Function.Surjective (fun s ↦ (IsScalarTower.toAlgHom Q E F).comp (b s))) :
    Function.Surjective (combine b v (F:=F)) := by
  intro σ
  let β := (IsScalarTower.toAlgHom Q E F).comp (b v)
  obtain ⟨s,hs⟩ := h ((continuation σ).symm.toAlgHom.comp β)
  have he (x : L) : σ (b s x) = algebraMap E F (b v x) := by
    rw [← extends_embedding σ]
    have hj : algebraMap E F (b s x) = (continuation σ).symm (β x) :=
      AlgHom.congr_fun hs x
    rw [hj,AlgEquiv.apply_symm_apply]
    rfl
  let j := σ.comp (rotate b v s).symm.toAlgHom
  have hj (x : L) : j (b v x) = algebraMap E F (b v x) := by
    change σ ((rotate b v s).symm (b v x)) = _
    rw [← he x,← rotate_on b v s x,AlgEquiv.symm_apply_apply]
  refine ⟨(s,⟨j,hj⟩),?_⟩
  ext x
  change σ ((rotate b v s).symm (rotate b v s x)) = σ x
  rw [AlgEquiv.symm_apply_apply]

def index (h : Function.Injective b)
    (hh : Function.Surjective (fun s ↦ (IsScalarTower.toAlgHom Q E F).comp (b s))) :
    S × atBase b v F ≃ (E →ₐ[Q] F) :=
  Equiv.ofBijective (combine b v) ⟨distinct b v h,covers b v hh⟩

end LocalEmbeddings
end BUFM.Periods.Weil.Splitting.CrystalInput.Projected

end
end


-- Positive.LiftingAllLocalEmbeddingsToACommonNormalClosure
section



/-! # Factorization of the local embeddings through the coefficient field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput.Projected
open Module
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 470000
namespace LocalEmbeddings
variable {Q : Type} {K L E F S : Type u} [Field Q] [Field K] [Field L] [Field E] [Field F] 
    [Algebra Q K] [Algebra Q L] [Algebra Q E] [Algebra Q F]

open IntermediateField
variable (d : S ≃ (L →ₐ[Q] F)) (v : S) {C : IntermediateField Q F}
    (h : normalClosure Q L F ≤ C)

def localMap (s : S) : L →ₐ[Q] C :=
  (d s).codRestrict C.toSubalgebra fun x ↦
    h (show (d s) x ∈ normalClosure Q L F from
      (show (d s).fieldRange ≤ normalClosure Q L F from le_iSup _ (d s))
        (AlgHom.mem_fieldRange.mpr ⟨x,rfl⟩))

theorem injective : Function.Injective (localMap d h) := by
  intro i j e
  apply d.injective
  ext x
  exact congrArg Subtype.val (AlgHom.congr_fun e x)

theorem surjective :
    Function.Surjective (fun s ↦ (IsScalarTower.toAlgHom Q C F).comp (localMap d h s)) := by
  intro β
  obtain ⟨s,rfl⟩ := d.surjective β
  exact ⟨s,AlgHom.ext fun _ ↦ rfl⟩

variable [Normal Q C] [Normal Q F]
def numbering : S × atBase (localMap d h) v F ≃ (C →ₐ[Q] F) :=
  index (localMap d h) v (injective d h) (surjective d h)

theorem evaluate (z : S × atBase (localMap d h) v F) (x : L) :
    numbering d v h z (localMap d h z.1 x) = d v x :=
  combine_on (localMap d h) v z x

end LocalEmbeddings
end BUFM.Periods.Weil.Splitting.CrystalInput.Projected

end
end


-- Positive.TheUnramifiedExponentOfALocalEmbedding
section


/-! # The Frobenius exponent belongs to the local embedding independently of the coefficients -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput.Projected
open Module
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 470000
namespace LocalEmbeddings
variable {Q : Type} {K L E F S : Type u} [Field Q] [Field K] [Field L] [Field E] [Field F] 
    [Algebra Q K] [Algebra Q L] [Algebra Q E] [Algebra Q F]

open IntermediateField
variable (d : S ≃ (L →ₐ[Q] F)) (v : S) {C : IntermediateField Q F}
    (h : normalClosure Q L F ≤ C)

variable [FiniteDimensional Q K] [Algebra.IsSeparable Q K] [IsAlgClosed F]
    (t : K →ₐ[Q] L) (φ : K ≃ₐ[Q] K) {f : ℕ}
    (deg : finrank Q K = f) (ord : orderOf φ = f)

def exponents (s : S) : Fin f :=
  ((all_powers ((d v).comp t) φ deg ord).surjective ((d s).comp t)).choose

theorem restriction (s : S) (x : K) :
    d v (t ((φ ^ (exponents d v t φ deg ord s).val) x)) = d s (t x) :=
  AlgHom.congr_fun
    (((all_powers ((d v).comp t) φ deg ord).surjective ((d s).comp t)).choose_spec) x

variable [Normal Q C] [Normal Q F]

theorem selected (z : S × atBase (localMap d h) v F) (x : K) :
    numbering d v h z ((localMap d h v).comp t ((φ ^ (exponents d v t φ deg ord z.1).val) x)) =
      d v (t x) := by
  have hz : (localMap d h v).comp t ((φ ^ (exponents d v t φ deg ord z.1).val) x) =
      localMap d h z.1 (t x) :=
    Subtype.ext (restriction d v t φ deg ord z.1 x)
  rw [hz,evaluate]

end LocalEmbeddings
end BUFM.Periods.Weil.Splitting.CrystalInput.Projected

end
end


-- Positive.TheCanonicalProjectedCrystalAtAFixedCoefficientField
section


/-! # The coefficient fields of the projected crystal from the given local extension -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput.Projected
open Module
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 470000
namespace LocalEmbeddings

open BUFM.Jacquet IntermediateField Matrix
variable {p q : ℕ} [Fact p.Prime] {K L F S W : Type u} [Field K] [Field L] [Field F]
    [Fintype W] [DecidableEq W] [Algebra ℚ_[p] F] [IsAlgClosed F] [Normal ℚ_[p] F]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] K]
    (d : S ≃ (L →ₐ[ℚ_[p]] F)) (v : S) (t : K →ₐ[ℚ_[p]] L)
    (φ : K ≃ₐ[ℚ_[p]] K) {f : ℕ} (deg : finrank ℚ_[p] K = f)
    (ord : orderOf φ = f) (hf : 0 < f)
    {ν : Slope F q} (iso : ∀ (σ : F ≃ₐ[ℚ_[p]] F) (x : F), ν.val (σ x) = ν.val x)
    {C : IntermediateField ℚ_[p] F} [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C]
    (h : normalClosure ℚ_[p] L F ≤ C)
    {A : Matrix W W F} (ha : ∀ i j, A i j ∈ C)

def assembled : CoefficientFields p ν A (fun s ↦ (exponents d v t φ deg ord s).val) :=
  letI : Algebra K L := t.toRingHom.toAlgebra
  letI : Algebra L F := (d v).toRingHom.toAlgebra
  letI : Algebra K F := ((d v).comp t).toRingHom.toAlgebra
  { labels := ⟨v⟩
    K := K
    via := IsScalarTower.of_algebraMap_eq fun x ↦ (((d v).comp t).commutes x).symm
    L := L
    tower := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    E := C
    ι := (localMap d h v).comp t
    f := f
    residue := hf
    degree := deg
    φ₀ := φ
    order := ord
    P := Matrix.of fun i j ↦ ⟨A i j,ha i j⟩
    lift := Matrix.ext fun _ _ ↦ rfl
    J := atBase (localMap d h) v F
    τ := fun z ↦ (continuation (numbering d v h z)).toRingEquiv
    isometric := fun z x ↦ iso (continuation (numbering d v h z)) x
    σ := numbering d v h
    extend := fun z x ↦ (extends_embedding (numbering d v h z) x).symm
    select := fun z ↦ ⟨(exponents d v t φ deg ord z.1).isLt, selected d v h t φ deg ord z⟩ }

end LocalEmbeddings
end BUFM.Periods.Weil.Splitting.CrystalInput.Projected

end
end


-- Positive.CompatibilityOfTheCanonicalIndexingWithTheLocalLabels
section



/-! # The product indexing respects the base label -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput.Projected
open Module
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 470000
namespace LocalEmbeddings

open BUFM.Jacquet IntermediateField Matrix
variable {p q : ℕ} [Fact p.Prime] {K L F S W : Type u} [Field K] [Field L] [Field F]
    [Fintype W] [DecidableEq W] [Algebra ℚ_[p] F] [IsAlgClosed F] [Normal ℚ_[p] F]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] K]
    (d : S ≃ (L →ₐ[ℚ_[p]] F)) (v : S) (t : K →ₐ[ℚ_[p]] L)
    (φ : K ≃ₐ[ℚ_[p]] K) {f : ℕ} (deg : finrank ℚ_[p] K = f)
    (ord : orderOf φ = f) (hf : 0 < f)
    {ν : Slope F q} (iso : ∀ (σ : F ≃ₐ[ℚ_[p]] F) (x : F), ν.val (σ x) = ν.val x)
    {C : IntermediateField ℚ_[p] F} [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C]
    (h : normalClosure ℚ_[p] L F ≤ C)
    {A : Matrix W W F} (ha : ∀ i j, A i j ∈ C)

theorem respects : (assembled d v t φ deg ord hf iso h ha).indexed := by
  refine ⟨fun s ↦ (localMap d h s).toRingHom,?_,?_⟩
  · intro i j e
    apply injective d h
    apply AlgHom.ext
    intro x
    exact DFunLike.congr_fun e x
  · intro i x
    exact evaluate d v h i x

end LocalEmbeddings
end BUFM.Periods.Weil.Splitting.CrystalInput.Projected

end
end
