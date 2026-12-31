import LocalApplications
import CoreBatch16117
import CoreBatch16126
import InertiaOrder
import CoreBatch13109
import CoreBatch16110
import CoreBatch00721
import CoreBatch10822
import CoreBatch00699


-- AdelicJoint
section



/-! # All manuscript results for the same spaces of functions -/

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
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.AnalyticTheory.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules)) (m₁ : Published.CuspidalModel.HeckeIndependence ((Z.classes U).forms.model U.rules))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : Tilt.InertialTensors.injection P ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromGraded (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) (hP.filtered.canonical hΦ.1).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))
    (e : RealCohomology.IntegralPencil.EvenFromPrecision.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem all_from_adelic_spaces :
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.classes U) E₁ L T U.rules iC m₁ B P hs hf hx
        hΦ hP hL hr A S T₀ g c' a₀ r e M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.classes U) E₁ L T U.rules iC m₁ B P hs hf hx
        hΦ hP hL hr A S T₀ g c' a₀ r e M :=
  BUFM.CommonProof.resultsWithApplications d Λ (Z.classes U) E₁ L T U.rules iC m₁ B P hs hf hx
    hΦ hP hL hr A S T₀ g c' a₀ r e M

#print axioms all_from_adelic_spaces

end BUFM.PositiveBG

end


end


-- SeparatedJoint
section



/-! # All manuscript results for the separated critical values -/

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
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.AnalyticTheory.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules)) (m₁ : Published.CuspidalModel.HeckeIndependence ((Z.classes U).forms.model U.rules))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : Tilt.InertialTensors.injection P ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromSeparated (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) (hP.filtered.canonical hΦ.1).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))
    (e : RealCohomology.IntegralPencil.EvenFromSeparated.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem all_from_separated_turns :
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.classes U) E₁ L T U.rules iC m₁ B P hs hf hx
        hΦ hP hL hr A S T₀ ⟨g.1,g.2.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision e.node) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.classes U) E₁ L T U.rules iC m₁ B P hs hf hx
        hΦ hP hL hr A S T₀ ⟨g.1,g.2.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision e.node) M :=
  all_from_adelic_spaces d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision e.node) M

#print axioms all_from_separated_turns

end BUFM.PositiveBG

end


end


-- InertiaLift
section



/-! # Clearing a Witt denominator for an inertia invariant -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 560000
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
attribute [local instance] cpBase
attribute [local instance] Ambient.base
attribute [local instance] FilteredAmbient.valuation FilteredAmbient.complete FilteredAmbient.fractions
namespace FilteredAmbient
variable (P : FilteredAmbient.{u} D t)

open BUFM.FixedField
attribute [local instance] perfect_residue

theorem inertia_lift (hs : senRational)
    (J : W₀ p →+* P.O) (hj : ∀ a, P.θ (J a) = w p a)
    (hi : ∀ g, Inertia g → ∀ a, P.ρ g (J a).val = (J a).val)
    {x : P.V.Y} (hx : ∀ g, Inertia g → P.ρ g x = x) :
    ∃ a b : W₀ p, b ≠ 0 ∧ (J b).val * x = (J a).val := by
  by_cases hz : x = 0
  · exact ⟨0,1,one_ne_zero,by rw [hz,mul_zero,map_zero];rfl⟩
  obtain ⟨y,hy,_⟩ := P.inertia_order hs x hz hx
  have hr := P.inertia_reduction y (fun g h ↦ by rw [hy,hx g h])
  obtain ⟨z,hz⟩ := (cp_inertia (P.θ y)).mp hr
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A:=W₀ p) z
  have hne : b ≠ 0 := nonZeroDivisors.ne_zero hb
  rw [map_div₀,nr_witt,nr_witt,div_eq_iff ((map_ne_zero_iff _ (winj p)).mpr hne)] at hz
  refine ⟨a,b,hne,?_⟩
  have H := P.inertia_zero hs (y * J b - J a) (by
    intro g h
    change P.ρ g (y.val * (J b).val - (J a).val) = y.val * (J b).val - (J a).val
    rw [map_sub,map_mul,hi g h,hi g h,hy,hx g h])
    (by rw [map_sub,map_mul,hj,hj,hz,sub_self])
  change y.val * (J b).val - (J a).val = 0 at H
  rw [mul_comm,← hy]
  exact sub_eq_zero.mp H

end FilteredAmbient
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- UnramifiedPeriods
section



/-! # Rational inertia in the de Rham ring -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical TensorProduct nonZeroDivisors
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 460000
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] cpBase
open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt
attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants
namespace InertialTensors
attribute [local instance] perfect_residue
open Division Fontaine


variable (D : Package.{u})

theorem value_witt (z : W₀ p) :
    value D (algebraMap (W₀ p) (Kzero p) z) = mapInto D p (Tilt.inclusion p z) :=
  congrArg (D.atPrime p).V.ι (scalars₀_witt (D.F.crystal p) z)

/-- The full inertia fixed field is the actual image of the fraction
field of the Witt ring, using the given period map. -/
theorem full_inertia (hs : senRational) (h : input D)
    (hi : integralAt D p) (hθ : restricted D hi = theta p)
    (x : (D.atPrime p).V.Y) (hx : ∀ g, Inertia g → (D.atPrime p).ρ g x = x) :
    ∃ z : Kzero p, value D z = x := by
  let P := ((asRoot D).analytic (expansions D h)).atPrime p
  let J : W₀ p →+* P.O := (integralMapAt D hi).comp (Tilt.inclusion p)
  have hj (a : W₀ p) : P.θ (J a) = BUFM.FixedField.w p a :=
    DFunLike.congr_fun hθ (Tilt.inclusion p a)
  have hg (g : G p) (hg : Inertia g) (a : W₀ p) :
      P.ρ g (J a).val = (J a).val := by
    change (D.atPrime p).ρ g (mapInto D p (Tilt.inclusion p a)) =
      mapInto D p (Tilt.inclusion p a)
    rw [← value_witt,value_fixed D _ hg]
  obtain ⟨a,b,hb,he⟩ := P.inertia_lift hs J hj hg (x:=x) hx
  change mapInto D p (Tilt.inclusion p b) * x = mapInto D p (Tilt.inclusion p a) at he
  let i := algebraMap (W₀ p) (Kzero p)
  have hb' : value D (i b) ≠ 0 := (map_ne_zero_iff _ (value D).injective).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective (W₀ p) (Kzero p))).mpr hb)
  refine ⟨i a / i b,?_⟩
  rw [map_div₀,div_eq_iff hb',mul_comm]
  exact (value_witt D a).trans (he.symm.trans
    (congrArg (fun y ↦ y*x) (value_witt D b).symm))

end InertialTensors
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- AlgebraicIntersection
section




/-! # The inertia comparison from algebraic ratios -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical TensorProduct nonZeroDivisors
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 460000
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] cpBase
open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt
attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants
namespace InertialTensors
attribute [local instance] perfect_residue
open Division Fontaine


attribute [local instance] LogField.base
variable (D : Package.{u})

/-- Only algebraic fractions of crystalline elements are tested.
The assertion has no mention of the completed unramified field. -/
def unramified_ratios : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x : (D.atPrime p).V.Y)
    (a b : (D.F.crystal p).R), (D.atPrime p).V.ι b ≠ 0 →
    x * (D.atPrime p).V.ι b = (D.atPrime p).V.ι a →
    IsAlgebraic ℚ_[p] x → ∀ g, Inertia g → (D.atPrime p).ρ g x = x

def restrictAction (p : ℕ) [Fact p.Prime] :
    Inertial.subgroup p →* ((D.atPrime p).V.Y ≃+* (D.atPrime p).V.Y) where
  toFun g := ((D.atPrime p).ρ g.val).toRingEquiv
  map_one' := by ext1; simp; rfl
  map_mul' a b := by ext1; simp; rfl

theorem from_algebraic (hs : RationalSen.tensorCriterion) (h : input D)
    (hi : integralAt D p) (hθ : restricted D hi = theta p)
    (r : unramified_ratios D) (L : IntermediateField ℚ_[p] (A p)) [FiniteDimensional ℚ_[p] L] :
    comparison D L := by
  let F := (full D hs (fun p _ ↦ BUFM.FixedField.completed p) h).atPrime p
  let σ : A p →ₐ[ℚ_[p]] (D.atPrime p).V.Y := F.O.val.comp F.canonical
  letI : Algebra (Kzero p) (D.F.crystal p).R := (scalars₀ (D.F.crystal p)).toAlgebra
  letI : Algebra (Kzero p) (D.atPrime p).V.Y := (value D).toAlgebra
  letI : Algebra (Kzero p) (relative D L) := (land D L).toAlgebra
  let i : (D.F.crystal p).R →ₐ[Kzero p] (D.atPrime p).V.Y :=
    ⟨(D.atPrime p).V.ι,fun _ ↦ rfl⟩
  let j : relative D L →ₐ[Kzero p] (D.atPrime p).V.Y :=
    ⟨(relative D L).subtype,fun _ ↦ rfl⟩
  refine BUFM.FixedField.relative_test i j (restrictAction D p) L σ.toRingHom
    (fun g ↦ g.val) (algebraMap ℚ_[p] (D.F.crystal p).R) (D.atPrime p).V.injective
    (fun a ↦ ((D.atPrime p).V.on_scalars a).trans (σ.commutes a).symm)
    (fun g x ↦ F.natural g.val x) ?_ ?_ ?_ ?_
  · intro c hc
    exact full_inertia D hs.inertia h hi hθ c fun g hg ↦ hc ⟨g,hg⟩
  · intro a
    refine ⟨⟨σ a.val,?_⟩,rfl⟩
    intro g _ hg
    exact (F.natural g a.val).trans (congrArg σ ((L.mem_fixingSubgroup_iff g).mp hg _ a.property))
  · exact fun g hg y ↦ y.property _ g.property hg
  · intro a b c hn he g
    apply σ.injective
    have ha : IsAlgebraic ℚ_[p] (σ a) :=
      (Algebra.IsIntegral.isIntegral a).map σ |>.isAlgebraic
    exact (F.natural g.val a).symm.trans (r p (σ a) b c hn he ha g.val g.property)

end InertialTensors
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- FontaineFinite
section



/-! # Finite base change over the unramified part -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical TensorProduct nonZeroDivisors
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 460000
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] cpBase
open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt
attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants
namespace InertialTensors
attribute [local instance] perfect_residue
open Division Fontaine


variable (D : Package.{u})

def onInertia (p : ℕ) [Fact p.Prime] : Inertial.subgroup p →
    ((D.atPrime p).V.Y →+* (D.atPrime p).V.Y) :=
  fun g ↦ (restrictAction D p g).toRingHom

/-- Fontaine, Exposé II, 4.1.3. Only finite base change is used. -/
def finite_base_change : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], BUFM.FixedField.onFinite
    (D.atPrime p).V.ι (onInertia D p) ℚ_[p]

theorem finite_to_ratios (hs : RationalSen.tensorCriterion) (h : input D)
    (hi : ∀ (p : ℕ) [Fact p.Prime], integralAt D p)
    (hθ : ∀ (p : ℕ) [Fact p.Prime], restricted D (hi p) = theta p)
    (he : finite_base_change D) : unramified_ratios D := by
  intro p _ x a b hb hx ha g hg
  refine BUFM.FixedField.finite_ratio (D.atPrime p).V.ι (onInertia D p)
    (D.atPrime p).V.injective ?_ (he p) x hb hx ha ⟨g,hg⟩
  intro y hy
  obtain ⟨z,hz⟩ := full_inertia D hs.inertia h (hi p) (hθ p) y (fun g hg ↦ hy ⟨g,hg⟩)
  exact ⟨scalars₀ (D.F.crystal p) z,hz⟩

end InertialTensors
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end
