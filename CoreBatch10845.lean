import CoreBatch10837
import CoreBatch10844
import CoreBatch10810
import CoreBatch00563
import Packed743.B0063


-- Extended755.E306
section



/-! # Equivalence of the arithmetic statements for any normalized system -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

namespace PlaceRing.DirectArtin
open Primes Primes.Catalogue
variable {P : LocalSymbols.{u}} {K : Type u} [Field K] [NumberField K]

open Sites Completions
open NormSymbol AlgebraicUnits AlgebraicUnits.Chart CompactSupport.Segment

theorem RingPairings.separate (N : P.FiniteNorm) (h : RingPairings P K) :
    PerPlacePairings K := by
  refine {h with exactness := ?_}
  obtain ⟨I,t⟩ := h.exactness
  let D : ∀ v : Place K, PlaceTrace v := fun v ↦
    ⟨P.localMap (O v),N.prime_test,I v⟩
  have tr (R : Infinity K) (x : Place K ⊕ R.W) (H : Subgroup (GK K))
      (f : Invariant H.subtype) (hf : TraceAt D R x H f) :
      Invariants.At I.finite.withReal.assembled.invariants R x H f := by
    cases hf with
    | finite v w hw => exact .finite v w hw
    | real i => exact .real i
  refine ⟨D,?_⟩
  intro ht p _ S hs hp R U _ f hf d φ hφ G _ _ _ _ π q e hl he b hb
  exact t ht p S hs hp R f hf d φ (fun i ↦ tr R _ _ _ (hφ i)) π q e hl he b hb
end PlaceRing.DirectArtin
end BUFM.PositiveBG
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

namespace Published
open PlaceRing.DirectArtin


theorem PerPlaceArithmetic.iff {P : LocalSymbols.{u}} (N : P.FiniteNorm) :
    PerPlaceArithmetic.{u} ↔ FiniteRingsAt P :=
  ⟨fun h ↦ h.fixed N,fun h ↦
    { h with
      dual := fun K _ _ ↦ RingPairings.separate N (h.dual K)
      old := fun p _ ↦ MatrixTheorem.FixedResidue.UnitType.Theorem.separate N (h.old p) }⟩
end Published
end BUFM.PositiveBG
end
end


-- Extended755.E364
section



/-! # The common parameter in the semistable and crystalline tests -/
set_option autoImplicit false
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


def TestsOnRings (T : Ground.Rings.{u}) : Prop :=
  let F := T.family
  Shared.injections F ∧ (∀ (p : ℕ) [Fact p.Prime],
    Shared.onRoots (F.base.atPrime p) (F.field p) (F.order p)) ∧
  (∀ (p : ℕ) [Fact p.Prime], completedFixed p) ∧
  ∀ (p : ℕ) [Fact p.Prime] (hs : senRational) (hf : completedFixed p),
    let Y := (F.order p).asPeriods hs hf
    let V₀ := (F.order p).asValuation hs hf
    (∀ {V : Curves.Valuation.{u} p} [CharZero V.D] (γ : Coefficient.Comparison V.D),
      solutionTestAt F.base.rings.periods Y V₀ γ) ∧ separatePeriod F.base.rings.periods Y V₀

theorem TestsOnRings.iff {T : Ground.Rings.{u}} :
    TestsOnRings T ↔ TestsWithSeparateSymbols T.family :=
  ⟨fun h ↦ ⟨h.1,⟨h.2.1,T.same_period,h.2.2.1⟩,h.2.2.2⟩,
   fun h ↦ ⟨h.1,h.2.1.roots,h.2.1.ax,h.2.2⟩⟩
end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end
end


-- Extended755.E370
section



/-! # Algebraic ratios after adjoining the logarithm -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace Ground
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B}
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral.Unprojected
attribute [local instance] LogField.base DeRham.valuation DeRham.complete DeRham.fractions
attribute [local instance] cpBase
variable {t : B.Rˣ}
open LocalModel.ScalarPeriods.FieldData

/-- Algebraic constants in the fraction field of the crystalline ring. -/
def DeRham.algebraicRatios (H : DeRham.{u} D t) : Prop :=
  ∀ (z : A p) (a b : B.R), H.V.ι b ≠ 0 →
    (H.canonical z).val * H.V.ι b = H.V.ι a → z ∈ maximalUnramified p

def ratioTest (P : PeriodField.{u} D) : Prop :=
  ∀ (z : A p) (a b : rawRing.{u} B), P.j b ≠ 0 →
    P.ι z * P.j b = P.j a → z ∈ maximalUnramified p

theorem DeRham.with_logarithm {H : DeRham.{u} D t} (h : H.algebraicRatios) :
    ratioTest H.period := by
  letI : Algebra B.R H.V.Y := H.V.ι.toAlgebra
  letI : IsScalarTower ℚ_[p] B.R H.V.Y :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (H.V.on_scalars r).symm
  intro z a b hb e
  have hq : IsIntegral ℚ_[p] (H.canonical z).val :=
    (Algebra.IsIntegral.isIntegral (R:=ℚ_[p]) z).map (H.O.val.comp H.canonical)
  have hz : IsIntegral B.R (H.canonical z).val := hq.tower_top
  obtain ⟨c,d,hd,he⟩ := TranscendentalScalar.ratio H.V.free hz
    (P:=down B b) (Q:=down B a) hb e
  exact h z c d hd he
end Ground
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
end
end


-- Extended755.E371
section




/-! # Tensor injectivity over the maximal unramified part by descent -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace Ground
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B}
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral.Unprojected
attribute [local instance] LogField.base DeRham.valuation DeRham.complete DeRham.fractions
attribute [local instance] cpBase
variable {t : B.Rˣ}
open LocalModel.ScalarPeriods.FieldData

attribute [local instance] PeriodField.fieldBase

/-- For the subgroup fixing the coefficient field, the normalized
coefficient of any minimal relation lies in its unramified part. -/
theorem ratioTest.tensor {P : PeriodField.{u} D} (h : ratioTest P) (W : P.Parameter)
    (hs : senRational) (hc : completedFixed p) : Shared.injectiveSemistable P := by
  intro E₀ E _ _ _ _ _ a h₀ b _
  letI := (Polynomial.C.comp b).toAlgebra
  intro f g hf hg
  let L := a.fieldRange
  haveI : FiniteDimensional ℚ_[p] L :=
    (AlgEquiv.ofInjectiveField a).toLinearEquiv.finiteDimensional
  let σ (γ : L.fixingSubgroup) := (P.ρ γ.val).toRingEquiv.toRingHom
  let τ (γ : L.fixingSubgroup) := (copyOp.{u} (act D γ.val)).toRingHom
  apply ScalarDescent.tensor_injective f g σ τ
  · intro γ z
    rw [hf,hf]
    exact P.onRing γ.val z
  · intro γ y
    rw [hg]
    change P.ρ γ.val (P.ι (a y)) = P.ι (a y)
    rw [P.onClosure,(L.mem_fixingSubgroup_iff γ.val).mp γ.prop _ (AlgHom.mem_fieldRange.mpr ⟨y,rfl⟩)]
  · intro a b e
    apply P.inclusion
    rw [← hf,← hf,e]
  · intro a₁ b₁ hb e
    obtain ⟨z,hz⟩ := W.algebraic_over hs hc L (f a₁ / f b₁)
      (fun γ hγ ↦ e ⟨γ,hγ⟩)
    have hz₀ : z.val ∈ maximalUnramified p := by
      apply h _ a₁ b₁
      · rw [← hf]; exact hb
      rw [hz,← hf,← hf,div_mul_cancel₀ _ hb]
    obtain ⟨y,hy⟩ := (show ∃ y, a y = z.val from z.property)
    obtain ⟨c,ec⟩ := (h₀ y).mp (hy.symm ▸ hz₀)
    exact ⟨c,by rw [← hz,← hy,← hg,← ec,AlgHom.commutes]⟩
end Ground
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
end
end


-- Extended755.E373
section



/-! # Testing a single quotient on the extension generated by its value -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace Ground
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B}
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral.Unprojected
attribute [local instance] LogField.base DeRham.valuation DeRham.complete DeRham.fractions
attribute [local instance] cpBase
variable {t : B.Rˣ}
open LocalModel.ScalarPeriods.FieldData

attribute [local instance] PeriodField.fieldBase
open IntermediateField

theorem ratioTest.of_tensor {P : PeriodField.{u} D} (h : Shared.injectiveSemistable P)
    (ha : Shared.agrees P) : ratioTest P := by
  intro z r s hs e
  let L := IntermediateField.adjoin ℚ_[p] ({z} : Set (A p))
  let M := L ⊓ maximalUnramified p
  let E := ULift.{u} L
  let E₀ := ULift.{u} M
  haveI : FiniteDimensional ℚ_[p] L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  haveI : FiniteDimensional ℚ_[p] E := (copy.{u} ℚ_[p] L).symm.toLinearEquiv.finiteDimensional
  let a : E →ₐ[ℚ_[p]] A p := L.val.comp (copy ℚ_[p] L).toAlgHom
  let u : E₀ →ₐ[ℚ_[p]] E := (copy ℚ_[p] L).symm.toAlgHom.comp
    ((IntermediateField.inclusion (show M ≤ L from inf_le_left)).comp (copy ℚ_[p] M).toAlgHom)
  let v : E₀ →ₐ[ℚ_[p]] maximalUnramified p :=
    (IntermediateField.inclusion (show M ≤ maximalUnramified p from inf_le_right)).comp
      (copy ℚ_[p] M).toAlgHom
  letI : Algebra E₀ E := u.toRingHom.toAlgebra
  have hc (x : E) : a x ∈ maximalUnramified p ↔ ∃ y : E₀, algebraMap E₀ E y = x := by
    constructor
    · intro hx
      exact ⟨ULift.up ⟨x.down.val,x.down.prop,hx⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact (v y).prop
  let b : E₀ →+* ULift.{u} B.R :=
    ((copy ℚ_[p] B.R).symm.toAlgHom.comp (B.j.comp v)).toRingHom
  letI : Algebra E₀ (rawRing.{u} B) := (Polynomial.C.comp b).toAlgebra
  letI : Algebra E₀ P.Y := ((P.ι.comp a).toRingHom.comp u.toRingHom).toAlgebra
  let f : rawRing.{u} B →ₐ[E₀] P.Y := ⟨P.j,fun y ↦ ha (v y)⟩
  let g : E →ₐ[E₀] P.Y := ⟨(P.ι.comp a).toRingHom,fun _ ↦ rfl⟩
  have hin := h a hc b f g (fun _ ↦ rfl) (fun _ ↦ rfl)
  let x : E := ULift.up ⟨z,mem_adjoin_simple_self _ _⟩
  refine (hc x).mpr ?_
  exact ScalarDescent.scalar_of_tensor f g hin (x:=x) (a:=r) (b:=s) hs e
end Ground
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace Ground
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B}
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral.Unprojected
attribute [local instance] LogField.base DeRham.valuation DeRham.complete DeRham.fractions
attribute [local instance] cpBase
variable {t : B.Rˣ}
open LocalModel.ScalarPeriods.FieldData

theorem DeRham.only_constants {H : DeRham.{u} D t} (h : ratioTest H.period) :
    H.algebraicRatios := by
  intro z a b hb e
  apply h z (C (ULift.up a)) (C (ULift.up b))
  · change H.V.inclusion (C (ULift.up b)) ≠ 0
    rw [H.V.constant_copy]
    exact hb
  change (H.canonical z).val * H.V.inclusion (C (ULift.up b)) =
    H.V.inclusion (C (ULift.up a))
  rw [H.V.constant_copy,H.V.constant_copy,e]
end Ground
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
end
end


-- Extended755.E374
section


/-! # The tensor and scalar tests are equivalent for the same period rings -/
set_option autoImplicit false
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


def TestsOnConstants (T : Ground.Rings.{u}) : Prop :=
  let F := T.family
  (∀ (p : ℕ) [Fact p.Prime], (T.atPrime p).algebraicRatios) ∧ (∀ (p : ℕ) [Fact p.Prime],
    Shared.onRoots (F.base.atPrime p) (F.field p) (F.order p)) ∧
  (∀ (p : ℕ) [Fact p.Prime], completedFixed p) ∧
  ∀ (p : ℕ) [Fact p.Prime] (hs : senRational) (hf : completedFixed p),
    let Y := (F.order p).asPeriods hs hf
    let V₀ := (F.order p).asValuation hs hf
    (∀ {V : Curves.Valuation.{u} p} [CharZero V.D] (γ : Coefficient.Comparison V.D),
      solutionTestAt F.base.rings.periods Y V₀ γ) ∧ separatePeriod F.base.rings.periods Y V₀

theorem TestsOnConstants.assemble {T : Ground.Rings.{u}}
    (hs : senRational) (h : TestsOnConstants T) : TestsOnRings T := by
  refine ⟨?_,h.2⟩
  intro p _
  exact (Ground.DeRham.with_logarithm (h.1 p)).tensor
    (T.family.order p) hs (h.2.2.1 p)
end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

set_option autoImplicit false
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


theorem TestsOnConstants.iff {T : Ground.Rings.{u}} (hs : senRational) :
    TestsOnConstants T ↔ TestsOnRings T := by
  refine ⟨TestsOnConstants.assemble hs,fun h ↦ ⟨?_,h.2⟩⟩
  intro p _
  exact Ground.DeRham.only_constants
    (Ground.ratioTest.of_tensor (h.1 p) (Shared.agrees_of_residue (h.2.1 p)))
end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end
end
