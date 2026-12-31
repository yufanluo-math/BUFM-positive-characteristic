import Lean
import Verify
import CoreBatch10883


-- CanonicalSolutions
section





/-! # The canonical simultaneous solution space -/

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 50000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]


variable [Algebra k K]
namespace Operators
variable {δ : R →ₗ[k] R} {φ : R →ₐ[k] R} {σ : K ≃ₐ[k] K}

/-- Scalar identities over the unramified base. -/
structure Compatible (δ : R →ₗ[k] R) (φ : R →ₐ[k] R) (σ : K ≃ₐ[k] K) : Prop where
  ground : ∀ a : k, algebraMap K R (algebraMap k K a) = algebraMap k R a
  frobenius : ∀ (c : K) (a : R), φ (c • a) = σ c • φ a
  monodromy : ∀ (c : K) (a : R), δ (c • a) = c • δ a

variable (h : Compatible δ φ σ) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V)

def inputs (φ : R →ₐ[k] R) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) :
    R →+ V →+ (R ⊗[K] V) where
  toFun a := {
    toFun := fun x ↦ φ a ⊗ₜ[K] ψ x
    map_zero' := by rw [map_zero,tmul_zero]
    map_add' := fun x y ↦ by rw [map_add,tmul_add] }
  map_zero' := by
    ext x
    change φ 0 ⊗ₜ[K] ψ x = 0
    rw [map_zero,zero_tmul]
  map_add' a b := by
    ext x
    change φ (a+b) ⊗ₜ[K] ψ x = _ + _
    rw [map_add,add_tmul]
    rfl

def frob : (R ⊗[K] V) →+ R ⊗[K] V :=
  liftAddHom (inputs φ ψ) (by
    intro c a x
    change φ (c • a) ⊗ₜ[K] ψ x = φ a ⊗ₜ[K] ψ (c • x)
    rw [h.frobenius,map_smulₛₗ,smul_tmul]
    rfl)

def inputsN (δ : R →ₗ[k] R) (A : V →ₗ[K] V) : R →+ V →+ (R ⊗[K] V) where
  toFun a := {
    toFun := fun x ↦ δ a ⊗ₜ[K] x + a ⊗ₜ[K] A x
    map_zero' := by rw [map_zero,tmul_zero,tmul_zero,add_zero]
    map_add' := fun x y ↦ by rw [map_add,tmul_add,tmul_add,add_add_add_comm] }
  map_zero' := by
    ext x
    change δ 0 ⊗ₜ[K] x + 0 ⊗ₜ[K] A x = 0
    rw [map_zero,zero_tmul,zero_tmul,add_zero]
  map_add' a b := by
    ext x
    change δ (a+b) ⊗ₜ[K] x + (a+b) ⊗ₜ[K] A x = _ + _
    rw [map_add,add_tmul,add_tmul,add_add_add_comm]
    rfl

def mono : (R ⊗[K] V) →+ (R ⊗[K] V) :=
  liftAddHom (inputsN δ A) (by
    intro c a x
    change δ (c • a) ⊗ₜ[K] x + (c • a) ⊗ₜ[K] A x =
      δ a ⊗ₜ[K] (c • x) + a ⊗ₜ[K] A (c • x)
    rw [h.monodromy,map_smul,smul_tmul,smul_tmul])


theorem frob_pure (a : R) (x : V) :
    frob h ψ (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x := by
  rw [frob,liftAddHom_tmul]
  rfl

theorem mono_pure (a : R) (x : V) :
    mono h A (a ⊗ₜ[K] x) = δ a ⊗ₜ[K] x + a ⊗ₜ[K] A x := by
  rw [mono,liftAddHom_tmul]
  rfl


end Operators
end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization
end

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 670000
set_option synthInstance.maxHeartbeats 19000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]


variable [Algebra k K]
namespace Operators
variable {δ : R →ₗ[k] R} {φ : R →ₐ[k] R} {σ : K ≃ₐ[k] K}

variable (h : Compatible δ φ σ) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V)

theorem frob_scalar (c : k) (z : R ⊗[K] V) :
    frob h ψ (c • z) = c • frob h ψ z := by
  change frob h ψ (algebraMap k R c • z) = algebraMap k R c • frob h ψ z
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul a x =>
    rw [smul_tmul',frob_pure,frob_pure,smul_tmul',smul_eq_mul,smul_eq_mul,
      map_mul,φ.commutes]

theorem mono_scalar (c : k) (z : R ⊗[K] V) :
    mono h A (c • z) = c • mono h A z := by
  change mono h A (algebraMap k R c • z) = algebraMap k R c • mono h A z
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul a x =>
    rw [smul_tmul',mono_pure,mono_pure,smul_add,smul_tmul',smul_tmul']
    rw [smul_eq_mul,smul_eq_mul (algebraMap k R c) (δ a),← Algebra.smul_def,← Algebra.smul_def,map_smul]


end Operators
end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization
end

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 670000
set_option synthInstance.maxHeartbeats 19000

namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]


variable [Algebra k K]
namespace Operators
variable {δ : R →ₗ[k] R} {φ : R →ₐ[k] R} {σ : K ≃ₐ[k] K}

variable (h : Compatible δ φ σ) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V)

variable (i : R →ₐ[K] D) (l : L →ₐ[K] D) (Λ : ℤ → Set D) (f : ℤ → Submodule L (L ⊗[K] V))

def periodSub (j : ℤ) : Submodule K (D ⊗[K] V) :=
  Submodule.span K {x | ∃ (n : ℤ) (b : D), b ∈ Λ (j - n) ∧
    ∃ y ∈ f n, b • push l y = x}

theorem filtered_zero :
    push i (0 : R ⊗[K] V) ∈ periodStep l Λ f 0 := by
  unfold push
  rw [map_zero]
  exact (periodSub l Λ f 0).zero_mem

theorem filtered_add {x y : R ⊗[K] V}
    (hx : push i x ∈ periodStep l Λ f 0) (hy : push i y ∈ periodStep l Λ f 0) :
    push i (x+y) ∈ periodStep l Λ f 0 := by
  unfold push
  rw [map_add]
  exact (periodSub l Λ f 0).add_mem hx hy

include h in
theorem filtered_scalar (c : k) (x : R ⊗[K] V)
    (hx : push i x ∈ periodStep l Λ f 0) :
    push i (algebraMap k R c • x) ∈ periodStep l Λ f 0 := by
  rw [Canonical.push_smul,← h.ground,i.commutes,
    IsScalarTower.algebraMap_smul D (algebraMap k K c) (push i x)]
  exact (periodSub l Λ f 0).smul_mem _ hx


end Operators
end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization
end

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 670000
set_option synthInstance.maxHeartbeats 19000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]


variable [Algebra k K]
namespace Operators
variable {δ : R →ₗ[k] R} {φ : R →ₐ[k] R} {σ : K ≃ₐ[k] K}

variable (h : Compatible δ φ σ) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V)

variable (i : R →ₐ[K] D) (l : L →ₐ[K] D) (Λ : ℤ → Set D) (f : ℤ → Submodule L (L ⊗[K] V))

/-- The three simultaneous equations, as a rational subspace. -/
def space : Submodule k (R ⊗[K] V) where
  carrier := { x | frob h ψ x = x ∧ mono h A x = 0 ∧ push i x ∈ periodStep l Λ f 0 }
  zero_mem' := by
    refine ⟨map_zero _,map_zero _,?_⟩
    exact filtered_zero i l Λ f
  add_mem' {x y} hx hy := by
    rcases hx with ⟨hx₁,hx₂,hx₃⟩
    rcases hy with ⟨hy₁,hy₂,hy₃⟩
    refine ⟨(map_add _ _ _).trans (congrArg₂ (·+·) hx₁ hy₁),
      (map_add _ _ _).trans ((congrArg₂ (·+·) hx₂ hy₂).trans (zero_add _)),?_⟩
    exact filtered_add i l Λ f hx₃ hy₃
  smul_mem' c x hx := by
    rcases hx with ⟨hT,hN,hF⟩
    exact ⟨(frob_scalar h ψ c x).trans (congrArg (c • ·) hT),
      (mono_scalar h A c x).trans ((congrArg (c • ·) hN).trans (smul_zero _)),
      filtered_scalar h i l Λ f c x hF⟩


end Operators
end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization
end

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 670000
set_option synthInstance.maxHeartbeats 19000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]


variable [Algebra k K]
namespace Operators
variable {δ : R →ₗ[k] R} {φ : R →ₐ[k] R} {σ : K ≃ₐ[k] K}

variable (h : Compatible δ φ σ) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V)

/-- Numerical and comparison results on the space constructed above. -/
def comparison (p : ℕ) (i : R →ₐ[K] D) (l : L →ₐ[K] D)
    (Λ : ℤ → Set D) (v : K → ℚ) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    0 < finrank K V →
    ∀ (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V) (f : ℤ → Submodule L (L ⊗[K] V)),
    Function.Bijective ψ → (∀ x, A (ψ x) = (p:K) • ψ (A x)) →
    IsNilpotent (A : Module.End K V) →
    Antitone f → (∃ a, f a = ⊤) → (∃ b, f b = ⊥) →
    let S := space h ψ A i l Λ f
    (FiniteDimensional k S ↔ inequalities v ψ A f) ∧
    (∀ _ : FiniteDimensional k S, ∀ u : preserved ψ (⊤ : Submodule K V),
        hodge f ⊤ = newton v ψ ⊤ u ↔ finrank k S = finrank K V) ∧
    (inequalities v ψ A f →
      ∀ u : preserved ψ (⊤ : Submodule K V), hodge f ⊤ = newton v ψ ⊤ u →
        Function.Bijective (beta S))


end Operators
end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization
end

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 670000
set_option synthInstance.maxHeartbeats 19000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]


variable [Algebra k K]
namespace Operators
variable {δ : R →ₗ[k] R} {φ : R →ₐ[k] R} {σ : K ≃ₐ[k] K}

variable (h : Compatible δ φ σ) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V)

theorem comparison.test {p : ℕ} {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {Λ : ℤ → Set D} {v : K → ℚ} (H : comparison h p i l Λ v) :
    FilteredTest.test p δ φ i l Λ σ v := by
  intro V _ _ _ hv f A q hf ha hs hc hn hd hl hu
  let ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V :=
    { toFun := f, map_add' := ha, map_smul' := hs }
  obtain ⟨ho,he,hb⟩ := H V hv ψ A q hf hc hn hd hl hu
  refine ⟨frob h ψ,mono h A,space h ψ A i l Λ q,map_add _,frob_pure _ _,
    map_add _,mono_pure _ _,fun _ ↦ Iff.rfl,ho,?_⟩
  intro hm hp
  exact ⟨he hm hp, fun heq ↦ hb (ho.mp hm) hp ((he hm hp).mpr heq)⟩


end Operators
end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization
end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open IntermediateField
open scoped Classical
universe u v w
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 460000
variable {p : ℕ} [Fact p.Prime] {B : Model p}
    {D : Logarithm B} {L : IntermediateField ℚ_[p] (A p)}
namespace Logarithm.Change

open SinglePlace.Induction
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
    (d : Position v) (hB : Laws B) (h : FixedLaws D)


open Kummer CharacterPair.IntegralStalk
variable (T : CrystallineRings) (hT : T.BaseLaws) (h₀ : Valid T.cris)

open SinglePlace.OrdinaryGrading AtCoefficient.PrimitiveDescent


open BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Trivialization
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open scoped TensorProduct
namespace Shared
attribute [local instance] PeriodField.fieldBase
variable (P : PeriodField.{u} D) (W : P.Parameter)
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 850000
open FilteredTest Polynomial

open FilteredTest.Operators

/-- The negative polynomial derivative is linear over the field of
constants and Frobenius is semilinear there. -/
theorem compatibility {M₀ : Type u} [Field M₀] [Algebra ℚ_[p] M₀]
    (j : M₀ →ₐ[ℚ_[p]] ULift.{u} B.R) (σ : M₀ ≃ₐ[ℚ_[p]] M₀)
    (hσ : ∀ x, copyOp (frobenius D) (Polynomial.C (j x)) = Polynomial.C (j (σ x))) :
    letI := (Polynomial.C.comp j.toRingHom).toAlgebra
    FilteredTest.Operators.Compatible (-Monodromy.derivation ℚ_[p] (ULift.{u} B.R)) (copyOp (frobenius D)) σ := by
  letI := (Polynomial.C.comp j.toRingHom).toAlgebra
  constructor
  · intro a
    change Polynomial.C (j (algebraMap ℚ_[p] M₀ a)) = _
    rw [j.commutes,Polynomial.algebraMap_apply]
  · intro c a
    rw [Algebra.smul_def,Algebra.smul_def,map_mul]
    exact congrArg (· * _) (hσ c)
  · intro c a
    rw [Algebra.smul_def,Algebra.smul_def]
    change -derivative (Polynomial.C (j c) * a) = Polynomial.C (j c) * (-derivative a)
    rw [derivative_mul,derivative_C,zero_mul,zero_add]
    exact (_root_.mul_neg (Polynomial.C (j c)) (derivative a)).symm


end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational
end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open IntermediateField
open scoped Classical
universe u v w
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 460000
variable {p : ℕ} [Fact p.Prime] {B : Model p}
    {D : Logarithm B} {L : IntermediateField ℚ_[p] (A p)}
namespace Logarithm.Change

open SinglePlace.Induction
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
    (d : Position v) (hB : Laws B) (h : FixedLaws D)


open Kummer CharacterPair.IntegralStalk
variable (T : CrystallineRings) (hT : T.BaseLaws) (h₀ : Valid T.cris)

open SinglePlace.OrdinaryGrading AtCoefficient.PrimitiveDescent


open BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Trivialization
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open scoped TensorProduct
namespace Shared
attribute [local instance] PeriodField.fieldBase
variable (P : PeriodField.{u} D) (W : P.Parameter)
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 850000
open FilteredTest Polynomial

open FilteredTest.Operators

def CanonicalCriterion : Prop :=
  ∀ {M M₀ : Type u} [Field M] [Field M₀] [Algebra ℚ_[p] M] [Algebra ℚ_[p] M₀]
    [FiniteDimensional ℚ_[p] M] [FiniteDimensional ℚ_[p] M₀]
    (b : M →ₐ[ℚ_[p]] A p) (e : M₀ →ₐ[ℚ_[p]] M)
    (j : M₀ →ₐ[ℚ_[p]] ULift.{u} B.R) (σ : M₀ ≃ₐ[ℚ_[p]] M₀),
    (∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x = y) →
    ∀ hσ : (∀ x, copyOp (frobenius D) (Polynomial.C (j x)) = Polynomial.C (j (σ x))),
    letI := e.toRingHom.toAlgebra
    letI := (Polynomial.C.comp j.toRingHom).toAlgebra
    ∀ [Algebra M₀ P.Y] (i : Polynomial (ULift.{u} B.R) →ₐ[M₀] P.Y)
        (l : M →ₐ[M₀] P.Y), (∀ a, i a = P.j a) → (∀ y, l y = P.ι (b y)) →
      FilteredTest.Operators.comparison (compatibility j σ hσ) p i l (step P W) (degree p)

theorem CanonicalCriterion.reduce (H : CanonicalCriterion P W) : LocalCriterion P W := by
  intro M M₀ _ _ _ _ _ _ b e j σ he hσ
  letI := e.toRingHom.toAlgebra
  letI := (Polynomial.C.comp j.toRingHom).toAlgebra
  intro _ i l hi hl
  exact FilteredTest.Operators.comparison.test _ (H b e j σ he hσ i l hi hl)


end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Module IsLocalRing Reduction PositiveBG
universe u
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 700000
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open Crystalline Rational.AtLabel Rational.Logarithm Rational.OverUnramified Rational.RationalLT
open Rational.Logarithm.Change LocalModel.ScalarPeriods.FieldData Rational.Logarithm.LocalCrystal
open LocalIndices.Roster.CMFactors
namespace LocalIndices.Roster.CMFactors
namespace SplitComparison
namespace AtPrime
variable {p : ℕ} [Fact p.Prime]



structure CanonicalPeriods (T : Ground.Rings.{u}) : Prop where
  criterion : ∀ (p : ℕ) [Fact p.Prime], Shared.CanonicalCriterion (T.family.field p) (T.family.order p)
  ratios : ∀ (p : ℕ) [Fact p.Prime], (T.atPrime p).algebraicRatios
  lubinTate : ∀ (p : ℕ) [Fact p.Prime] (hs : senRational) (hf : completedFixed p),
    let Y := (T.family.order p).asPeriods hs hf
    let V₀ := (T.family.order p).asValuation hs hf
    separatePeriod T.family.base.rings.periods Y V₀

theorem CanonicalPeriods.localData {T : Ground.Rings.{u}} (H : CanonicalPeriods T) :
    LocalPeriods T :=
  ⟨fun p _ ↦ Shared.CanonicalCriterion.reduce _ _ (H.criterion p),H.ratios,H.lubinTate⟩


end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end


noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Theorems.{u})
    (Λ : Published.correspondenceAt d.fields) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.fields Λ W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.fields Λ W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.fields Λ W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ (Tilt.full P hs hf (Tilt.Division.recover hx)).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P hs hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.fields Λ W).core.transferForGivenSymbols)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.fields Λ W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.SingleLabelData (Tilt.full P hs hf (Tilt.Division.recover hx)) hP.localData.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.fields Λ W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenOverCompletions.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_the_canonical_solutions : Boston.Inertial.{u,u} :=
  torsion_from_one_local_criterion d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP.localData hL
    hr
    A S T₀ g c' a₀ r e M

theorem away_from_the_canonical_solutions : Boston.FiniteImage.{u,u} :=
  away_from_one_local_criterion d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP.localData hL
    hr
    A S T₀ g c' a₀ r e M

theorem statements_from_the_canonical_solutions : Boston.FullResults.{u} :=
  statements_from_one_local_criterion d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP.localData hL
    hr
    A S T₀ g c' a₀ r e M

theorem witt_from_the_canonical_solutions : Deformation.FullWittCorollary.{u} :=
  witt_from_one_local_criterion d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP.localData hL
    hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end


-- SenAdmissibility
section





/-! # Descent of invariant tensors to the full fixed field -/

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial.RationalSen.Descent
open Module TensorProduct
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 67000

variable {K E X G I : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup X] [Module E X] [Module K X] [IsScalarTower K E X]
    {D : Submodule K X} {b : Basis I E X}
    {σ : G → E →+* E} {F : G → X →+ X}

omit [Algebra K E] [IsScalarTower K E X] in
theorem invariant_basis (D : Submodule K X)
    (hs : Submodule.span E (D : Set X) = ⊤) :
    ∃ S : Set X, ∃ b : Basis S E X, ∀ i, b i ∈ D := by
  obtain ⟨S,hS,hsp,hi⟩ := exists_linearIndependent E (D : Set X)
  have h : ⊤ ≤ Submodule.span E (Set.range ((↑) : S → X)) := by
    rw [Subtype.range_coe,hsp,hs]
  exact ⟨S,Basis.mk hi h,fun i ↦ by rw [Basis.mk_apply];exact hS i.property⟩

omit [IsScalarTower K E X] in
theorem coefficients [Fintype I] (hb : ∀ i, b i ∈ D)
    (hD : ∀ x ∈ D, ∀ g, F g x = x)
    (hσ : ∀ c, (∀ g, σ g c = c) → ∃ k : K, algebraMap K E k = c)
    (ha : ∀ g c x, F g (c • x) = σ g c • F g x) (x : D) (i : I) :
    ∃ k : K, algebraMap K E k = b.repr x.val i := by
  apply hσ
  intro g
  have he : ∑ j, σ g (b.repr x.val j) • b j = x.val := by
    calc
      _ = ∑ j, F g (b.repr x.val j • b j) := by
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        rw [ha,hD _ (hb j)]
      _ = x.val := by rw [← map_sum,b.sum_repr,hD _ x.property]
  simpa [Basis.repr_self_apply, Finsupp.single_apply] using congrArg (b.coord i) he


end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial.RationalSen.Descent
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial.RationalSen.Descent
open Module TensorProduct
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 67000

variable {K E X G I : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup X] [Module E X] [Module K X] [IsScalarTower K E X]
    {D : Submodule K X} {b : Basis I E X}
    {σ : G → E →+* E} {F : G → X →+ X}

def inverse (hb : ∀ i, b i ∈ D) : X →ₗ[E] E ⊗[K] D :=
  b.constr E (fun i ↦ (1:E) ⊗ₜ[K] (⟨b i,hb i⟩ : D))

theorem evaluate_inverse (hb : ∀ i, b i ∈ D) :
    (LinearMap.liftBaseChange E D.subtype).comp (inverse hb) = LinearMap.id := by
  apply b.ext
  intro i
  rw [LinearMap.comp_apply,inverse,Basis.constr_basis,LinearMap.liftBaseChange_tmul,one_smul]
  rfl

theorem inverse_basis (hb : ∀ i, b i ∈ D) (c : K) (i : I) :
    inverse hb (c • b i) = (1:E) ⊗ₜ[K] (c • (⟨b i,hb i⟩ : D)) := by
  rw [← IsScalarTower.algebraMap_smul E c (b i),map_smul,inverse,Basis.constr_basis,
    smul_tmul',smul_eq_mul,mul_one,← smul_tmul,Algebra.smul_def,mul_one]


end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial.RationalSen.Descent
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial.RationalSen.Descent
open Module TensorProduct
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 67000

variable {K E X G I : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup X] [Module E X] [Module K X] [IsScalarTower K E X]
    {D : Submodule K X} {b : Basis I E X}
    {σ : G → E →+* E} {F : G → X →+ X}

theorem inverse_fixed [Fintype I] (hb : ∀ i, b i ∈ D)
    (hD : ∀ x ∈ D, ∀ g, F g x = x)
    (hσ : ∀ c, (∀ g, σ g c = c) → ∃ k : K, algebraMap K E k = c)
    (ha : ∀ g c x, F g (c • x) = σ g c • F g x) (x : D) :
    inverse hb x.val = (1:E) ⊗ₜ[K] x := by
  choose c hc using coefficients hb hD hσ ha x
  have he : ∑ j, c j • b j = x.val := by
    simpa only [← hc,IsScalarTower.algebraMap_smul] using b.sum_repr x.val
  have hD' : ∑ j, c j • (⟨b j,hb j⟩ : D) = x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact he
  conv => lhs; rw [← he,map_sum]
  conv => rhs; rw [← hD',TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ inverse_basis hb (c j) j)


end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial.RationalSen.Descent
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial.RationalSen.Descent
open Module TensorProduct
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 67000

variable {K E X G I : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup X] [Module E X] [Module K X] [IsScalarTower K E X]
    {D : Submodule K X} {b : Basis I E X}
    {σ : G → E →+* E} {F : G → X →+ X}

/-- If the invariant vectors span over the large field, descent to the
fixed field gives the comparison isomorphism. -/
theorem bijective [FiniteDimensional E X]
    (hD : ∀ x ∈ D, ∀ g, F g x = x)
    (hσ : ∀ c, (∀ g, σ g c = c) → ∃ k : K, algebraMap K E k = c)
    (ha : ∀ g c x, F g (c • x) = σ g c • F g x)
    (hs : Submodule.span E (D : Set X) = ⊤) :
    Function.Bijective (LinearMap.liftBaseChange E D.subtype) := by
  obtain ⟨S,b,hb⟩ := invariant_basis D hs
  letI : Fintype S := @Fintype.ofFinite S (Module.Finite.finite_basis b)
  have left : Function.LeftInverse (inverse hb) (LinearMap.liftBaseChange E D.subtype) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul c x =>
      rw [LinearMap.liftBaseChange_tmul,map_smul,Submodule.subtype_apply,
        inverse_fixed hb hD hσ ha x,smul_tmul',smul_eq_mul,mul_one]
  exact ⟨left.injective,fun x ↦ ⟨inverse hb x,LinearMap.congr_fun (evaluate_inverse hb) x⟩⟩


end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial.RationalSen.Descent
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial.RationalSen
open Module
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
  {M L : IntermediateField ℚ_[p] (A p)}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]

attribute [local instance] cpBase
variable (B M) (r : group M →* Module.End ℚ_[p] V)
/-- The fixed field of the completed scalar action. -/
def scalars : IntermediateField ℚ_[p] B.C where
  carrier := {x | ∀ g : group M, auto B g.val x = x}
  zero_mem' _ := map_zero _
  one_mem' _ := map_one _
  add_mem' hx hy g := (map_add _ _ _).trans (congrArg₂ (·+·) (hx g) (hy g))
  mul_mem' hx hy g := (map_mul _ _ _).trans (congrArg₂ (·*·) (hx g) (hy g))
  inv_mem' x hx g := (map_inv₀ _ x).trans (congrArg Inv.inv (hx g))
  algebraMap_mem' c g := (auto B g.val).commutes c

def semilinear (g : group M) :
    (B.C ⊗[ℚ_[p]] V) →+ (B.C ⊗[ℚ_[p]] V) :=
  (TensorProduct.map (auto B g.val).toLinearMap (r g)).toAddMonoidHom

theorem tensor_smul (g : group M) (c : B.C) (x : B.C ⊗[ℚ_[p]] V) :
    semilinear B M r g (c • x) = auto B g.val c • semilinear B M r g x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul y z =>
    change TensorProduct.map (auto B g.val).toLinearMap (r g) (c • (y ⊗ₜ[ℚ_[p]] z)) =
      auto B g.val c • TensorProduct.map (auto B g.val).toLinearMap (r g) (y ⊗ₜ[ℚ_[p]] z)
    rw [TensorProduct.smul_tmul',smul_eq_mul,TensorProduct.map_tmul,TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,map_mul,TensorProduct.smul_tmul',smul_eq_mul]


end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial.RationalSen
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial.RationalSen
open Module
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
  {M L : IntermediateField ℚ_[p] (A p)}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]

attribute [local instance] cpBase
variable (B M) (r : group M →* Module.End ℚ_[p] V)
/-- Invariants with the action of the actual fixed scalars. -/
def periods : Submodule (scalars B M) (B.C ⊗[ℚ_[p]] V) where
  carrier := fixedVectors B M r
  zero_mem' g := map_zero (semilinear B M r g)
  add_mem' hx hy g :=
    (map_add (semilinear B M r g) _ _).trans (congrArg₂ (·+·) (hx g) (hy g))
  smul_mem' c x hx g := by
    change semilinear B M r g (c.val • x) = c.val • x
    rw [tensor_smul,c.property g]
    exact congrArg (c.val • ·) (hx g)

def cpAdmissible : Prop :=
  Function.Bijective (LinearMap.liftBaseChange B.C (periods B M r).subtype)

theorem comparison [FiniteDimensional ℚ_[p] V] (h : spanned B M r) :
    cpAdmissible B M r := by
  exact Descent.bijective (σ:=fun g : group M ↦ (auto B g.val).toRingHom)
    (F:=semilinear B M r) (D:=periods B M r)
    (fun _ hx g ↦ hx g) (fun c hc ↦ ⟨⟨c,hc⟩,rfl⟩) (tensor_smul B M r) h


end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial.RationalSen
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial.RationalSen
open Module
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
  {M L : IntermediateField ℚ_[p] (A p)}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]

attribute [local instance] cpBase
variable (B M) (r : group M →* Module.End ℚ_[p] V)
theorem admissible_iff_span [FiniteDimensional ℚ_[p] V] :
    cpAdmissible B M r ↔ spanned B M r := by
  refine ⟨fun h ↦ ?_,comparison B M r⟩
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨t,rfl⟩ := h.2 x
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add];exact Submodule.add_mem _ ha hb
  | tmul c y =>
    rw [LinearMap.liftBaseChange_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span y.property)

/-- Fontaine, Exposé III, Section 3.2, over the completion of the maximal
unramified extension of M. The whole Galois group is inertia. -/
def senOverInertia : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : IntermediateField ℚ_[p] (A p))
    [FiniteDimensional ℚ_[p] M] (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    (r : group M →* Module.End ℚ_[p] V),
    Continuous (fun y : group M × V ↦ r y.1 y.2) →
    cpAdmissible (standardCp p) M r → (Set.range r).Finite


theorem criterion_iff : senOverInertia ↔ tensorCriterion := by
  constructor
  · intro h p _ M _ V _ _ _ r hc hs
    exact h p M V r hc (comparison _ _ _ hs)
  · intro h p _ M _ V _ _ _ r hc hs
    exact h p M V r hc ((admissible_iff_span _ _ _).mp hs)


end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial.RationalSen
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Theorems.{u})
    (Λ : Published.correspondenceAt d.fields) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.fields Λ W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.fields Λ W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.fields Λ W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.fields Λ W).core.transferForGivenSymbols)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.fields Λ W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.SingleLabelData (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)) hP.localData.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.fields Λ W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenOverCompletions.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_cp_admissibility : Boston.Inertial.{u,u} :=
  torsion_from_the_canonical_solutions d Λ W E₁ L T U iC m₁ B P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf hx hΦ hP hL
    hr
    A S T₀ g c' a₀ r e M

theorem away_from_cp_admissibility : Boston.FiniteImage.{u,u} :=
  away_from_the_canonical_solutions d Λ W E₁ L T U iC m₁ B P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf hx hΦ hP hL
    hr
    A S T₀ g c' a₀ r e M

theorem statements_from_cp_admissibility : Boston.FullResults.{u} :=
  statements_from_the_canonical_solutions d Λ W E₁ L T U iC m₁ B P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf hx hΦ hP hL
    hr
    A S T₀ g c' a₀ r e M

theorem witt_from_cp_admissibility : Deformation.FullWittCorollary.{u} :=
  witt_from_the_canonical_solutions d Λ W E₁ L T U iC m₁ B P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf hx hΦ hP hL
    hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end


-- AffineCoordinates
section





/-! # Approximation in finite affine coordinates -/

noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 86000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

open Completions Avoidance
open scoped TensorProduct

open SinglePlace.Induction.FiniteUnits Topology Filter
namespace CompletedPoints

variable (v : Place K)

open SinglePlace.Induction


namespace FiniteCoordinates
variable {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra K E]
    {ι : Type u} [Fintype ι] (x : ι → A)

/- Evaluation of a regular function is continuous in the values of
any generating family. -/
omit [Fintype ι] [NumberField K] in
theorem coordinates (hx : Algebra.adjoin K (Set.range x) = ⊤) (a : A) :
    ∃ f : (ι → E) → E, Continuous f ∧ ∀ P : A →ₐ[K] E, f (P ∘ x) = P a := by
  have ha : a ∈ Algebra.adjoin K (Set.range x) := by rw [hx];trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    exact ⟨fun z ↦ z i,continuous_apply i,fun _ ↦ rfl⟩
  | algebraMap c => exact ⟨fun _ ↦ algebraMap K E c,continuous_const,fun P ↦ (P.commutes c).symm⟩
  | add a b _ _ ha hb =>
    obtain ⟨f,hf,hu⟩ := ha
    obtain ⟨g,hg,hv⟩ := hb
    exact ⟨fun z ↦ f z + g z,hf.add hg,fun P ↦ by simp only [hu,hv,map_add]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨f,hf,hu⟩ := ha
    obtain ⟨g,hg,hv⟩ := hb
    exact ⟨fun z ↦ f z * g z,hf.mul hg,fun P ↦ by simp only [hu,hv,map_mul]⟩


end FiniteCoordinates
end CompletedPoints
end BUFM.PositiveBG.Specialization
end

noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 86000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

open Completions Avoidance
open scoped TensorProduct

open SinglePlace.Induction.FiniteUnits Topology Filter
namespace CompletedPoints

variable (v : Place K)

open SinglePlace.Induction


namespace FiniteCoordinates
variable {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra K E]
    {ι : Type u} [Fintype ι] (x : ι → A)

omit [NumberField K] in
theorem generators [Algebra.FiniteType K A] :
    ∃ x : Finset A, Algebra.adjoin K (Set.range (Subtype.val : ↥(x : Set A) → A)) = ⊤ := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R:=K) (A:=A)
  exact ⟨s,by rw [Subtype.range_coe];exact hs⟩

/- This form of the topology uses finite affine coordinates. -/
omit [NumberField K] [Fintype ι] in
theorem opens (hx : Algebra.adjoin K (Set.range x) = ⊤)
    {Ω : Set (A → E)} (h : IsOpen Ω) :
    ∃ U : Set (ι → E), IsOpen U ∧
      ∀ P : A →ₐ[K] E, P ∘ x ∈ U ↔ (fun a ↦ P a) ∈ Ω := by
  choose f hf hP using coordinates (E:=E) x hx
  let g : (ι → E) → A → E := fun y a ↦ f a y
  refine ⟨g ⁻¹' Ω,h.preimage (continuous_pi hf),fun P ↦ ?_⟩
  rw [Set.mem_preimage,show g (P ∘ x) = (fun a ↦ P a) from funext (fun a ↦ hP a P)]


end FiniteCoordinates
end CompletedPoints
end BUFM.PositiveBG.Specialization
end

noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 86000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

open Completions Avoidance
open scoped TensorProduct

open SinglePlace.Induction.FiniteUnits Topology Filter
namespace CompletedPoints

variable (v : Place K)

open SinglePlace.Induction


namespace FiniteCoordinates
variable {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra K E]
    {ι : Type u} [Fintype ι] (x : ι → A)

/-- Open sets in any affine presentation, tested only at algebra maps. -/
structure OpenCondition {v : Place K} (D : LocalClosure v) (A : Type u)
    [CommRing A] [Algebra K A] (x : ι → A) where
  E : IntermediateField D.F D.C
  finite : Module.Finite D.F E
  galois : IsGalois D.F E
  U : Set (ι → E)
  openSet : IsOpen U
  stable : ∀ (σ : E ≃ₐ[D.F] E) (P : A →ₐ[K] E),
    P ∘ x ∈ U → (fun i ↦ σ (P (x i))) ∈ U
  point : ∃ P : A →ₐ[K] E, P ∘ x ∈ U

variable {v : Place K} {D : LocalClosure v}

def restrict (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (Z : D.Condition A) : OpenCondition D A x where
  E := Z.E
  finite := Z.finite
  galois := Z.galois
  U := (opens x hx Z.isOpen).choose
  openSet := (opens x hx Z.isOpen).choose_spec.1
  stable σ P hp := by
    let Q := (σ.restrictScalars K).toAlgHom.comp P
    have h := (opens x hx Z.isOpen).choose_spec.2
    exact (h Q).mpr (Z.stable σ _ ((h P).mp hp))
  point := by
    obtain ⟨P,hP⟩ := Z.point
    exact ⟨P,((opens x hx Z.isOpen).choose_spec.2 P).mpr hP⟩


end FiniteCoordinates
end CompletedPoints
end BUFM.PositiveBG.Specialization
end

noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 86000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

open Completions Avoidance
open scoped TensorProduct

open SinglePlace.Induction.FiniteUnits Topology Filter
namespace CompletedPoints

variable (v : Place K)

open SinglePlace.Induction


namespace FiniteCoordinates
variable {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra K E]
    {ι : Type u} [Fintype ι] (x : ι → A)

/-- A continuous base map and an algebraic identification with a finite
extension suffice for continuity in both directions. -/
theorem homeomorphism {F N T : Type u} [NontriviallyNormedField F] [CompleteSpace F]
    [Field N] [TopologicalSpace N] [T2Space N] [IsTopologicalRing N]
    [Field T] [TopologicalSpace T] [T2Space T] [IsTopologicalRing T]
    [Algebra F T] [ContinuousSMul F T] [FiniteDimensional F T]
    (b : F →+* N) (hb : Continuous b) (e : N ≃+* T)
    (h : ∀ a, e (b a) = algebraMap F T a) :
    Continuous e ∧ Continuous e.symm := by
  letI := b.toAlgebra
  letI : ContinuousSMul F N := ⟨(hb.comp continuous_fst).mul continuous_snd⟩
  let f : N ≃ₗ[F] T := { e.toAddEquiv with
    toFun := e
    map_smul' := fun a y ↦ by
      change e (b a * y) = a • e y
      rw [map_mul,h,Algebra.smul_def] }
  letI : FiniteDimensional F N := Module.Finite.equiv f.symm
  exact ⟨f.toLinearMap.continuous_of_finiteDimensional,
    f.symm.toLinearMap.continuous_of_finiteDimensional⟩


end FiniteCoordinates
end CompletedPoints
end BUFM.PositiveBG.Specialization
end

noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 86000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

open Completions Avoidance
open scoped TensorProduct

open SinglePlace.Induction.FiniteUnits Topology Filter
namespace CompletedPoints

variable (v : Place K)

open SinglePlace.Induction

namespace FiniteCoordinates
variable [Algebra K L] (w : Place L)
    (Z : (actual (Reduction.below K w)).Condition A)
    (e : fieldAt w ≃+* Z.E) (he : ∀ y : fieldAt (Reduction.below K w),
      e (IdeleBase.fields rfl y) = algebraMap (actual (Reduction.below K w)).F Z.E y)

include he in
theorem continuous_pair : Continuous e ∧ Continuous e.symm := by
  letI := Z.finite
  exact homeomorphism (F:=(actual (Reduction.below K w)).F) (IdeleBase.fields rfl)
    (IdeleBase.fields_cts rfl) e he

def point (P : A →ₐ[K] L) : A →ₐ[K] Z.E where
  __ := e.toRingHom.comp ((algebraMap L (fieldAt w)).comp P.toRingHom)
  commutes' a := by
    change e (algebraMap L (fieldAt w) (P (algebraMap K A a))) = algebraMap K Z.E a
    rw [P.commutes,IsScalarTower.algebraMap_apply K (actual (Reduction.below K w)).F Z.E,
      ← he]
    exact congrArg e (IdeleBase.global (u₁:=w) rfl a).symm


end FiniteCoordinates
end CompletedPoints
end BUFM.PositiveBG.Specialization
end

noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 86000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

open Completions Avoidance
open scoped TensorProduct

open SinglePlace.Induction.FiniteUnits Topology Filter
namespace CompletedPoints

variable (v : Place K)

open SinglePlace.Induction

namespace FiniteCoordinates
variable [Algebra K L] (w : Place L)
    (Z : (actual (Reduction.below K w)).Condition A)
    (e : fieldAt w ≃+* Z.E) (he : ∀ y : fieldAt (Reduction.below K w),
      e (IdeleBase.fields rfl y) = algebraMap (actual (Reduction.below K w)).F Z.E y)

/-- Simultaneous approximation on affine varieties with open sets in
finitely many coordinates. The identifications of completions are
only required to be field isomorphisms over the lower completion. -/
def Approximation.{a} : Prop :=
  ∀ (K : Type a) [Field K] [NumberField K], RealBase K →
  ∀ (A : Type a) [CommRing A] [Algebra K A], Algebra.Smooth K A →
    IsDomain (A ⊗[K] AlgebraicClosure K) → (∀ σ : K →+* ℝ, ∃ P : A →+* ℝ, P.comp (algebraMap K A) = σ) →
  ∀ (ι : Type a) [Fintype ι] (x : ι → A), Algebra.adjoin K (Set.range x) = ⊤ →
  ∀ (S : Set (Place K)), S.Finite →
  ∀ (U : ∀ v : S, OpenCondition (actual v.val) A x),
  ∀ B : AlgebraicField K, FiniteDimensional K B → IsGalois K B →
    ∃ (L : AlgebraicField K) (_ : FiniteDimensional K L) (_ : IsGalois K L) (P : A →ₐ[K] L),
      (∀ σ : K →+* ℝ, ∃ τ : L →+* ℝ, τ.comp (algebraMap K L) = σ) ∧
      L.LinearDisjoint B ∧
      letI := NumberField.of_module_finite K L
      ∀ w : Place L, ∀ hw : Reduction.below K w ∈ S,
        let V := U ⟨Reduction.below K w, hw⟩
        ∃ e : fieldAt w ≃+* V.E, 
          (∀ x : fieldAt (Reduction.below K w), e (IdeleBase.fields rfl x) =
            algebraMap (actual (Reduction.below K w)).F V.E x) ∧
          (fun i ↦ e (algebraMap L _ (P (x i)))) ∈ V.U


theorem Approximation.prescribed (H : Approximation.{u}) : Prescribed.{u} := by
  intro K _ _ hK A _ _ hA hd hr S hs U B hf hg
  letI := hA
  obtain ⟨s,hx⟩ := generators (K:=K) (A:=A)
  let x : (↥(s : Set A)) → A := Subtype.val
  obtain ⟨L,hL,hg',P,hR,hd',hl⟩ :=
    H K hK A hA hd hr _ x hx S hs (fun v ↦ restrict x hx (U v)) B hf hg
  refine ⟨L,hL,hg',P,hR,hd',?_⟩
  letI := NumberField.of_module_finite K L
  intro w hw
  obtain ⟨e,he,hu⟩ := hl w hw
  let Z := U ⟨Reduction.below K w,hw⟩
  obtain ⟨hc,hi⟩ := continuous_pair w Z e he
  exact ⟨e,hc,hi,he,((opens x hx Z.isOpen).choose_spec.2 (point w Z e he P)).mp hu⟩


end FiniteCoordinates
end CompletedPoints
end BUFM.PositiveBG.Specialization
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Theorems.{u})
    (Λ : Published.correspondenceAt d.fields) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.fields Λ W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.fields Λ W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.fields Λ W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.fields Λ W).core.transferForGivenSymbols)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.fields Λ W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.SingleLabelData (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)) hP.localData.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.fields Λ W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenOverCompletions.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_finite_affine_coordinates : Boston.Inertial.{u,u} :=
  torsion_from_cp_admissibility d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    hr
    A S T₀ g c' a₀ r e M.prescribed

theorem away_from_finite_affine_coordinates : Boston.FiniteImage.{u,u} :=
  away_from_cp_admissibility d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    hr
    A S T₀ g c' a₀ r e M.prescribed

theorem statements_from_finite_affine_coordinates : Boston.FullResults.{u} :=
  statements_from_cp_admissibility d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    hr
    A S T₀ g c' a₀ r e M.prescribed

theorem witt_from_finite_affine_coordinates : Deformation.FullWittCorollary.{u} :=
  witt_from_cp_admissibility d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    hr
    A S T₀ g c' a₀ r e M.prescribed

end BUFM.PositiveBG

end


end


-- NormalizedSupport
section





/-! # The standard Weil representation on irreducible subquotients of normalized induction -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
variable {N : Type u} [Field N] [NumberField N] {y : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {τ : Type u} [Fintype τ] [LinearOrder τ] [Nonempty τ]
structure WeilAssignment (y : Place N) (R : LocalWeil.Reciprocity R₁) where
  param : ∀ {τ : Type u} [Fintype τ] [LinearOrder τ] [Nonempty τ]
    (V : LocalSpace (panel y) τ), V.simple → Parameter (reference y) (Fintype.card τ)
  normal : ∀ {τ : Type u} [Fintype τ] [LinearOrder τ] [Nonempty τ]
    (V : LocalSpace (panel y) τ) (h : V.simple), (param V h).FrobeniusSemisimple
  cusp : ∀ {τ : Type u} [Fintype τ] [LinearOrder τ] [Nonempty τ]
    (V : LocalSpace (panel y) τ) (h : V.isCuspidal), Irreducible (param V h.1).r
  centre : ∀ {τ : Type u} [Fintype τ] [LinearOrder τ] [Nonempty τ]
    (V : LocalSpace (panel y) τ) (h : V.isCuspidal)
    (χ : (panel y).Fˣ →* ℂ), V.centralAction χ →
    ∀ g, ((param V h.1).r g).val.det = χ ((R.atFrob (reference y)).toUnits g)
  support : ∀ {τ : Type u} [Fintype τ] [LinearOrder τ] [Nonempty τ]
    (V : LocalSpace (panel y) τ) (h : V.simple) (S : CuspidalSeries y τ),
    subquotient S.blocks 0 S.reps V →
    ∃ e, Identifies (param V h).r
      (fun i : Fin (Fintype.card S.indices) ↦
        (param (S.reps _) (S.cusps ((Fintype.equivFin S.indices).symm i)).1).r) e

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
variable {N : Type u} [Field N] [NumberField N] {y : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {τ : Type u} [Fintype τ] [LinearOrder τ] [Nonempty τ]

theorem WeilAssignment.trace (L : WeilAssignment y R) (V : LocalSpace (panel y) τ)
    (h : V.simple) (S : CuspidalSeries y τ) (hs : subquotient S.blocks 0 S.reps V) (g) :
    ((L.param V h).r g).val.trace =
      ∑ i, ((L.param (S.reps i) (S.cusps i).1).r g).val.trace := by
  obtain ⟨e, he⟩ := L.support V h S hs
  rw [← Equiv.sum_comp (Fintype.equivFin S.indices).symm]
  exact he.trace g

def WeilAssignment.smooth (L : WeilAssignment y R) : SmoothAssignment y R where
  param := L.param
  normal := L.normal
  cusp := L.cusp
  centre := L.centre
  trace := L.trace

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
variable {N : Type u} [Field N] [NumberField N] {y : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {τ : Type u} [Fintype τ] [LinearOrder τ] [Nonempty τ]

def SmoothAssignment.weil (L : SmoothAssignment y R) : WeilAssignment y R where
  param := L.param
  normal := L.normal
  cusp := L.cusp
  centre := L.centre
  support V h S hs := by
    refine from_traces (L.param V h) (summand L S) (slots S) (L.normal V h)
      (fun i ↦ L.normal _ (S.cusps ((Fintype.equivFin S.indices).symm i)).1) ?_
    intro g
    rw [L.trace V h S hs,← Equiv.sum_comp (Fintype.equivFin S.indices).symm]
    rfl

theorem WeilAssignment.smooth_weil (L : WeilAssignment y R) : L.smooth.weil = L := rfl

theorem SmoothAssignment.weil_smooth (L : SmoothAssignment y R) : L.weil.smooth = L := rfl

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
variable {N : Type u} [Field N] [NumberField N] {y : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {τ : Type u} [Fintype τ] [LinearOrder τ] [Nonempty τ]
structure LocalDictionary (b : Place N) (R : LocalWeil.Reciprocity R₁)
    extends WeilAssignment b R where
  onto : ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (D : Parameter (reference b) (Fintype.card ι)), D.FrobeniusSemisimple →
      ∃ (V : LocalSpace (panel b) ι) (h : V.simple), (param V h).label = D.label
  injective : ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V W : LocalSpace (panel b) ι) (h : V.simple) (h' : W.simple),
    (param V h).label = (param W h').label →
      ∃ e : V.space ≃ₗ[ULift.{u} ℂ] W.space, ∀ g x, e (V.r g x) = W.r g (e x)
  spherical : ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V : LocalSpace (panel b) ι) (h : V.simple),
    HasFixed V.compact.act ↔ Parameter.LocalClass.spherical (param V h).label
  flags : ∀ (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι],
    ∃ h : (ordinaryFlags b ι).simple,
      noSummand (param (ordinaryFlags b ι) h)
  twist : ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V : LocalSpace (panel b) ι) (h : V.simple) (α : ℂˣ),
    (param (changeScalar V α) (changeScalar_simple h α)).label =
      (unramShift R α (param V h)).label


end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
variable {N : Type u} [Field N] [NumberField N] {y : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {τ : Type u} [Fintype τ] [LinearOrder τ] [Nonempty τ]

def LocalDictionary.discrete (D : LocalDictionary y R) : DiscreteFlagsAt y R where
  toSmoothAssignment := D.toWeilAssignment.smooth
  onto := D.onto
  injective := D.injective
  spherical := D.spherical
  flags := D.flags
  twist := D.twist

def DiscreteFlagsAt.dictionary (D : DiscreteFlagsAt y R) : LocalDictionary y R where
  toWeilAssignment := D.toSmoothAssignment.weil
  onto := D.onto
  injective := D.injective
  spherical := D.spherical
  flags := D.flags
  twist := D.twist

structure LocalDictionaries.{a} {R₀ : ReciprocitySystem.{a}}
    (R₂ : LocalWeil.Reciprocity R₀) where
  atPlace : ∀ {F : Type a} [Field F] [NumberField F] (b : Place F), LocalDictionary b R₂

def LocalDictionaries.flags (D : LocalDictionaries R) : DiscreteFlags R where
  atPlace w := (D.atPlace w).discrete

def DiscreteFlags.dictionaries (D : DiscreteFlags R) : LocalDictionaries R where
  atPlace w := (D.atPlace w).dictionary

def LocalDictionaries.equiv : LocalDictionaries R ≃ DiscreteFlags R where
  toFun := LocalDictionaries.flags
  invFun := DiscreteFlags.dictionaries
  left_inv _ := rfl
  right_inv _ := rfl

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Theorems.{u})
    (Λ : LocalDictionaries d.fields.allFields.family.weilSystem) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.fields Λ.flags W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.fields Λ.flags W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.fields Λ.flags W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.fields Λ.flags W).core.transferForGivenSymbols)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.fields Λ.flags W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.fields Λ.flags W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.SingleLabelData (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)) hP.localData.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.fields Λ.flags W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.fields Λ.flags W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenOverCompletions.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_normalized_sums : Boston.Inertial.{u,u} :=
  torsion_from_finite_affine_coordinates d Λ.flags W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    hr
    A S T₀ g c' a₀ r e M

theorem away_from_normalized_sums : Boston.FiniteImage.{u,u} :=
  away_from_finite_affine_coordinates d Λ.flags W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    hr
    A S T₀ g c' a₀ r e M

theorem statements_from_normalized_sums : Boston.FullResults.{u} :=
  statements_from_finite_affine_coordinates d Λ.flags W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    hr
    A S T₀ g c' a₀ r e M

theorem witt_from_normalized_sums : Deformation.FullWittCorollary.{u} :=
  witt_from_finite_affine_coordinates d Λ.flags W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end
