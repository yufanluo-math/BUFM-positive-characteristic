import PureRoute
import CoreBatch16120
import CoreBatch16126
import CoreBatch16111
import CoreBatch16127
import CoreBatch16130


-- ClassicalJoint
section



/-! # All manuscript statements on the fixed spaces of functions -/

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
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.InfinityParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules)) (m₁ : Published.CuspidalModel.HeckeIndependence ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : Tilt.InertialTensors.injection P ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromSeparated (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) (hP.filtered.canonical hΦ.1).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromSeparated.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_classical_vectors : Boston.Inertial.{u,u} :=
  torsion_from_pure_traces d Λ Z.theory E₁ L T U.promote iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_classical_vectors : Boston.FiniteImage.{u,u} :=
  away_from_pure_traces d Λ Z.theory E₁ L T U.promote iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_classical_vectors : Boston.FullResults.{u} :=
  statements_from_pure_traces d Λ Z.theory E₁ L T U.promote iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_classical_vectors : Deformation.FullWittCorollary.{u} :=
  witt_from_pure_traces d Λ Z.theory E₁ L T U.promote iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem all_from_classical_vectors : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B P hs hf hx
        hΦ hP hL hr A S T₀ ⟨g.1,g.2.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node e)) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B P hs hf hx
        hΦ hP hL hr A S T₀ ⟨g.1,g.2.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node e)) M :=
  all_from_pure_traces d Λ Z.theory E₁ L T U.promote iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

#print axioms torsion_from_classical_vectors
#print axioms away_from_classical_vectors
#print axioms statements_from_classical_vectors
#print axioms witt_from_classical_vectors
#print axioms all_from_classical_vectors
end BUFM.PositiveBG
end

end


-- ResidueJoint
section



/-! # All manuscript statements with compatible torsion systems -/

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
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.InfinityParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules)) (m₁ : Published.CuspidalModel.HeckeIndependence ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : Tilt.InertialTensors.injection P ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromResidues (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) (hP.filtered.canonical hΦ.1).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromResidues.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_residue_systems : Boston.Inertial.{u,u} :=
  torsion_from_classical_vectors d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.separated⟩ c' a₀ r e.separated M

theorem away_from_residue_systems : Boston.FiniteImage.{u,u} :=
  away_from_classical_vectors d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.separated⟩ c' a₀ r e.separated M

theorem statements_from_residue_systems : Boston.FullResults.{u} :=
  statements_from_classical_vectors d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.separated⟩ c' a₀ r e.separated M

theorem witt_from_residue_systems : Deformation.FullWittCorollary.{u} :=
  witt_from_classical_vectors d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.separated⟩ c' a₀ r e.separated M

theorem all_from_residue_systems : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B P hs hf hx
        hΦ hP hL hr A S T₀ ⟨g.1,g.2.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated e))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B P hs hf hx
        hΦ hP hL hr A S T₀ ⟨g.1,g.2.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated e))) M :=
  all_from_classical_vectors d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.separated⟩ c' a₀ r e.separated M

#print axioms torsion_from_residue_systems
#print axioms away_from_residue_systems
#print axioms statements_from_residue_systems
#print axioms witt_from_residue_systems
#print axioms all_from_residue_systems
end BUFM.PositiveBG
end

end


-- CanonicalJoint
section



/-! # All manuscript statements with canonical period rings -/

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
open Tilt.Division.Fontaine

abbrev canonicalPeriodRings (H : FontaineTheorem) : Tilt.Package.{u} :=
  packageOf (selected H)

theorem canonicalSeries (H : FontaineTheorem) :
    Tilt.Envelope.integralSeries (canonicalPeriodRings.{u} H) := realized (selected H)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.InfinityParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules)) (m₁ : Published.CuspidalModel.HeckeIndependence ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)

variable (hΦ : Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromResidues (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromResidues.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_canonical_periods : Boston.Inertial.{u,u} :=
  torsion_from_residue_systems d Λ Z E₁ L T U iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H) ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_canonical_periods : Boston.FiniteImage.{u,u} :=
  away_from_residue_systems d Λ Z E₁ L T U iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H) ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_canonical_periods : Boston.FullResults.{u} :=
  statements_from_residue_systems d Λ Z E₁ L T U iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H) ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_canonical_periods : Deformation.FullWittCorollary.{u} :=
  witt_from_residue_systems d Λ Z E₁ L T U iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H) ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr
    A S T₀ g c' a₀ r e M

theorem all_from_canonical_periods : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,g.2.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated e))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,g.2.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated e))) M :=
  all_from_residue_systems d Λ Z E₁ L T U iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H) ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr
    A S T₀ g c' a₀ r e M

#print axioms torsion_from_canonical_periods
#print axioms away_from_canonical_periods
#print axioms statements_from_canonical_periods
#print axioms witt_from_canonical_periods
#print axioms all_from_canonical_periods
end BUFM.PositiveBG
end

end


-- BettiJoint
section



/-! # All manuscript statements with the marked singular homology of the Fermat fibre -/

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
open Tilt.Division.Fontaine

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.InfinityParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules)) (m₁ : Published.CuspidalModel.HeckeIndependence ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)

variable (hΦ : Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromBetti (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromBetti.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_marked_homology : Boston.Inertial.{u,u} :=
  torsion_from_canonical_periods d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.residues⟩ c' a₀ r e.residues M

theorem away_from_marked_homology : Boston.FiniteImage.{u,u} :=
  away_from_canonical_periods d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.residues⟩ c' a₀ r e.residues M

theorem statements_from_marked_homology : Boston.FullResults.{u} :=
  statements_from_canonical_periods d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.residues⟩ c' a₀ r e.residues M

theorem witt_from_marked_homology : Deformation.FullWittCorollary.{u} :=
  witt_from_canonical_periods d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.residues⟩ c' a₀ r e.residues M

theorem all_from_marked_homology : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,g.2.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues e)))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,g.2.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues e)))) M :=
  all_from_canonical_periods d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.residues⟩ c' a₀ r e.residues M

#print axioms torsion_from_marked_homology
#print axioms away_from_marked_homology
#print axioms statements_from_marked_homology
#print axioms witt_from_marked_homology
#print axioms all_from_marked_homology
end BUFM.PositiveBG
end

end


-- CoverJoint
section



/-! # All manuscript statements after the analytic comparison on finite covers -/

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
open Tilt.Division.Fontaine

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.InfinityParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules)) (m₁ : Published.CuspidalModel.HeckeIndependence ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)

variable (hΦ : Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromCovers (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromCovers.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_algebraic_covers : Boston.Inertial.{u,u} :=
  torsion_from_marked_homology d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.betti⟩ c' a₀ r e.betti M

theorem away_from_algebraic_covers : Boston.FiniteImage.{u,u} :=
  away_from_marked_homology d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.betti⟩ c' a₀ r e.betti M

theorem statements_from_algebraic_covers : Boston.FullResults.{u} :=
  statements_from_marked_homology d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.betti⟩ c' a₀ r e.betti M

theorem witt_from_algebraic_covers : Deformation.FullWittCorollary.{u} :=
  witt_from_marked_homology d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.betti⟩ c' a₀ r e.betti M

theorem all_from_algebraic_covers : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,g.2.betti.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti e))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,g.2.betti.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti e))))) M :=
  all_from_marked_homology d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.betti⟩ c' a₀ r e.betti M

#print axioms torsion_from_algebraic_covers
#print axioms away_from_algebraic_covers
#print axioms statements_from_algebraic_covers
#print axioms witt_from_algebraic_covers
#print axioms all_from_algebraic_covers
end BUFM.PositiveBG
end

end


-- BundleJoint
section



/-! # All manuscript conclusions with the integral monodromy constructed on the pencil -/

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
open Tilt.Division.Fontaine

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.InfinityParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules)) (m₁ : Published.CuspidalModel.HeckeIndependence ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)

variable (hΦ : Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromBundles (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromBundles.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_homology_bundles : Boston.Inertial.{u,u} :=
  torsion_from_algebraic_covers d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.covers⟩ c' a₀ r e.covers M

theorem away_from_homology_bundles : Boston.FiniteImage.{u,u} :=
  away_from_algebraic_covers d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.covers⟩ c' a₀ r e.covers M

theorem statements_from_homology_bundles : Boston.FullResults.{u} :=
  statements_from_algebraic_covers d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.covers⟩ c' a₀ r e.covers M

theorem witt_from_homology_bundles : Deformation.FullWittCorollary.{u} :=
  witt_from_algebraic_covers d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.covers⟩ c' a₀ r e.covers M

theorem all_from_homology_bundles : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,g.2.covers.betti.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers e)))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,g.2.covers.betti.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers e)))))) M :=
  all_from_algebraic_covers d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.covers⟩ c' a₀ r e.covers M

-- The shared kernel audit checks each of the five roots below the final statement.

end BUFM.PositiveBG
end

end


-- DiskJoint
section



/-! # All conclusions with an intersection form and a Morse ball in the full pencil -/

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
open Tilt.Division.Fontaine

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.InfinityParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules)) (m₁ : Published.CuspidalModel.HeckeIndependence ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)

variable (hΦ : Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromDisks (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromDisks.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_one_morse_ball : Boston.Inertial.{u,u} :=
  torsion_from_homology_bundles d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.bundles⟩ c' a₀ r e.bundles M

theorem away_from_one_morse_ball : Boston.FiniteImage.{u,u} :=
  away_from_homology_bundles d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.bundles⟩ c' a₀ r e.bundles M

theorem statements_from_one_morse_ball : Boston.FullResults.{u} :=
  statements_from_homology_bundles d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.bundles⟩ c' a₀ r e.bundles M

theorem witt_from_one_morse_ball : Deformation.FullWittCorollary.{u} :=
  witt_from_homology_bundles d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.bundles⟩ c' a₀ r e.bundles M

theorem all_from_one_morse_ball : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,g.2.bundles.covers.betti.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles e))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,g.2.bundles.covers.betti.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles e))))))) M :=
  all_from_homology_bundles d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.bundles⟩ c' a₀ r e.bundles M

#print axioms torsion_from_one_morse_ball
#print axioms away_from_one_morse_ball
#print axioms statements_from_one_morse_ball
#print axioms witt_from_one_morse_ball
#print axioms all_from_one_morse_ball
end BUFM.PositiveBG
end

end


-- PairingJoint
section



/-! # All conclusions with local monodromy constructed from the Dwork equation -/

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
open Tilt.Division.Fontaine

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.InfinityParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules)) (m₁ : Published.CuspidalModel.HeckeIndependence ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)

variable (hΦ : Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromPairing (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromPairing.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_the_intersection_pairing : Boston.Inertial.{u,u} :=
  torsion_from_one_morse_ball d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.disks⟩ c' a₀ r e.disks M

theorem away_from_the_intersection_pairing : Boston.FiniteImage.{u,u} :=
  away_from_one_morse_ball d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.disks⟩ c' a₀ r e.disks M

theorem statements_from_the_intersection_pairing : Boston.FullResults.{u} :=
  statements_from_one_morse_ball d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.disks⟩ c' a₀ r e.disks M

theorem witt_from_the_intersection_pairing : Deformation.FullWittCorollary.{u} :=
  witt_from_one_morse_ball d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.disks⟩ c' a₀ r e.disks M

theorem all_from_the_intersection_pairing : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,g.2.disks.bundles.covers.betti.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks e)))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,g.2.disks.bundles.covers.betti.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks e)))))))) M :=
  all_from_one_morse_ball d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.disks⟩ c' a₀ r e.disks M

#print axioms torsion_from_the_intersection_pairing
#print axioms away_from_the_intersection_pairing
#print axioms statements_from_the_intersection_pairing
#print axioms witt_from_the_intersection_pairing
#print axioms all_from_the_intersection_pairing
end BUFM.PositiveBG
end

end


-- DegreeJoint
section



/-! # Joint finite-image and Witt results with a chain-level degree calculation -/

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
open Tilt.Division.Fontaine

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.InfinityParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules)) (m₁ : Published.CuspidalModel.HeckeIndependence ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)

variable (hΦ : Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromDegree (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromDegree.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_integral_degree : Boston.Inertial.{u,u} :=
  torsion_from_the_intersection_pairing d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.pairing⟩ c' a₀ r e.pairing M

theorem away_from_integral_degree : Boston.FiniteImage.{u,u} :=
  away_from_the_intersection_pairing d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.pairing⟩ c' a₀ r e.pairing M

theorem statements_from_integral_degree : Boston.FullResults.{u} :=
  statements_from_the_intersection_pairing d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.pairing⟩ c' a₀ r e.pairing M

theorem witt_from_integral_degree : Deformation.FullWittCorollary.{u} :=
  witt_from_the_intersection_pairing d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.pairing⟩ c' a₀ r e.pairing M

theorem all_from_integral_degree : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,g.2.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing e))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,g.2.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing e))))))))) M :=
  all_from_the_intersection_pairing d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.pairing⟩ c' a₀ r e.pairing M

#print axioms torsion_from_integral_degree
#print axioms away_from_integral_degree
#print axioms statements_from_integral_degree
#print axioms witt_from_integral_degree
#print axioms all_from_integral_degree
end BUFM.PositiveBG
end

end
