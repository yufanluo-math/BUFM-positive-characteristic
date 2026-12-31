import CoreBatch16130
import CoreBatch18154
import CoreBatch10903
import CoreBatch16132
import CoreBatch16179
import CoreBatch10924
import CoreBatch16182
import CoreBatch16185


-- CompletionJoint
section



/-! # Joint finite-image and Witt results with chosen local comparisons for the pencils -/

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
open Published.CuspidalModel.Adelic
open Rational.Logarithm.Change.Ground.Radicals
open Tilt.Division.Fontaine

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.UnitaryParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.ClassicalLaws)
    (iC : CyclicForms.restriction Z) (m₁ : CyclicForms.separated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)

variable (hΦ : Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.PeriodAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromCompletions (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromCompletions.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_chosen_completions : Boston.Inertial.{u,u} :=
  torsion_from_one_period d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.covers (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r e.covers M

theorem away_from_chosen_completions : Boston.FiniteImage.{u,u} :=
  away_from_one_period d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.covers (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r e.covers M

theorem statements_from_chosen_completions : Boston.FullResults.{u} :=
  statements_from_one_period d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.covers (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r e.covers M

theorem witt_from_chosen_completions : Deformation.FullWittCorollary.{u} :=
  witt_from_one_period d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.covers (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r e.covers M

theorem all_from_chosen_completions : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests hr.sign A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (g.2.covers (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality e.covers (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests hr.sign A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (g.2.covers (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality e.covers (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_one_period d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.covers (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r e.covers M






end BUFM.PositiveBG
end

end


-- PowerFlagJoint
section




/-! # Joint finite-image and Witt results with one ordinary flag tested on open inertia -/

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
open Published.CuspidalModel.Adelic
open Rational.Logarithm.Change.Ground.Radicals
open Tilt.Division.Fontaine

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.UnitaryParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.ClassicalLaws)
    (iC : CyclicForms.restriction Z) (m₁ : CyclicForms.separated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)

variable (hΦ : Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.PeriodAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromCompletions (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromPowers.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_open_inertia : Boston.Inertial.{u,u} :=
  torsion_from_chosen_completions d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ g c' a₀ r (e.completions (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients))) M

theorem away_from_open_inertia : Boston.FiniteImage.{u,u} :=
  away_from_chosen_completions d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ g c' a₀ r (e.completions (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients))) M

theorem statements_from_open_inertia : Boston.FullResults.{u} :=
  statements_from_chosen_completions d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ g c' a₀ r (e.completions (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients))) M

theorem witt_from_open_inertia : Deformation.FullWittCorollary.{u} :=
  witt_from_chosen_completions d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ g c' a₀ r (e.completions (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients))) M

theorem all_from_open_inertia : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests hr.sign A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (g.2.covers (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (e.completions (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests hr.sign A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (g.2.covers (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (e.completions (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_chosen_completions d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ g c' a₀ r (e.completions (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients))) M






end BUFM.PositiveBG
end

end


-- LocalFieldJoint
section



/-! # Finite image from comparisons over the local fields -/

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
open Published.CuspidalModel.Adelic
open Rational.Logarithm.Change.Ground.Radicals
open Tilt.Division.Fontaine

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.UnitaryParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.ClassicalLaws)
    (iC : CyclicForms.restriction Z) (m₁ : CyclicForms.separated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)

variable (hΦ : Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.PeriodAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromLocalFields (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromPowers.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_local_grading : Boston.Inertial.{u,u} :=
  torsion_from_open_inertia d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.completions⟩ c' a₀ r e M

theorem away_from_local_grading : Boston.FiniteImage.{u,u} :=
  away_from_open_inertia d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.completions⟩ c' a₀ r e M

theorem statements_from_local_grading : Boston.FullResults.{u} :=
  statements_from_open_inertia d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.completions⟩ c' a₀ r e M

theorem witt_from_local_grading : Deformation.FullWittCorollary.{u} :=
  witt_from_open_inertia d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.completions⟩ c' a₀ r e M

theorem all_from_local_grading : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests hr.sign A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers g.2.completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (e.completions (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests hr.sign A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers g.2.completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (e.completions (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_open_inertia d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.completions⟩ c' a₀ r e M






end BUFM.PositiveBG
end

end


-- LocalFlagJoint
section




/-! # A common reciprocity law, one ordinary flag and one lattice -/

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
open Published.CuspidalModel.Adelic
open Rational.Logarithm.Change.Ground.Radicals
open Tilt.Division.Fontaine

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.UnitaryParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.ClassicalLaws)
    (iC : CyclicForms.restriction Z) (m₁ : CyclicForms.separated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)

variable (hΦ : Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ChosenAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromLocalFields (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromPowers.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_local_flags : Boston.Inertial.{u,u} :=
  torsion_from_local_grading d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL (hr.spectrum.period d.theorems.fields.test)
    A S T₀ g c' a₀ (r.classes d.theorems.fields.test) e M

theorem away_from_local_flags : Boston.FiniteImage.{u,u} :=
  away_from_local_grading d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL (hr.spectrum.period d.theorems.fields.test)
    A S T₀ g c' a₀ (r.classes d.theorems.fields.test) e M

theorem statements_from_local_flags : Boston.FullResults.{u} :=
  statements_from_local_grading d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL (hr.spectrum.period d.theorems.fields.test)
    A S T₀ g c' a₀ (r.classes d.theorems.fields.test) e M

theorem witt_from_local_flags : Deformation.FullWittCorollary.{u} :=
  witt_from_local_grading d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL (hr.spectrum.period d.theorems.fields.test)
    A S T₀ g c' a₀ (r.classes d.theorems.fields.test) e M

theorem all_from_local_flags : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (hr.spectrum.period d.theorems.fields.test).sign A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers g.2.completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (r.classes d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (e.completions (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (hr.spectrum.period d.theorems.fields.test).sign A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers g.2.completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (r.classes d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (e.completions (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_local_grading d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL (hr.spectrum.period d.theorems.fields.test)
    A S T₀ g c' a₀ (r.classes d.theorems.fields.test) e M






end BUFM.PositiveBG
end

end


-- OneLiftJoint
section




/-! # The three automorphy applications with one Frobenius per prime -/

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
open Published.CuspidalModel.Adelic
open Rational.Logarithm.Change.Ground.Radicals
open Tilt.Division.Fontaine

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.UnitaryParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.ClassicalLaws)
    (iC : CyclicForms.restriction Z) (m₁ : CyclicForms.separated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)

variable (hΦ : Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.OneTraceAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.CMOneLift (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromLocalFields (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference hr)
    (e : RealCohomology.IntegralPencil.EvenFromPowers.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_one_lift : Boston.Inertial.{u,u} :=
  torsion_from_local_flags d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL (hr.chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients))
    (A.good (hr.chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ g c' a₀ (r.lift d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) e M

theorem away_from_one_lift : Boston.FiniteImage.{u,u} :=
  away_from_local_flags d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL (hr.chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients))
    (A.good (hr.chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ g c' a₀ (r.lift d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) e M

theorem statements_from_one_lift : Boston.FullResults.{u} :=
  statements_from_local_flags d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL (hr.chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients))
    (A.good (hr.chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ g c' a₀ (r.lift d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) e M

theorem witt_from_one_lift : Deformation.FullWittCorollary.{u} :=
  witt_from_local_flags d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL (hr.chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients))
    (A.good (hr.chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ g c' a₀ (r.lift d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) e M

theorem all_from_one_lift : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests ((hr.chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (A.good (hr.chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers g.2.completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (r.lift d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (e.completions (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests ((hr.chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (A.good (hr.chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers g.2.completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (r.lift d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (e.completions (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_local_flags d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL (hr.chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients))
    (A.good (hr.chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ g c' a₀ (r.lift d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) e M






end BUFM.PositiveBG
end

end


-- ScalarJoint
section





/-! # Automorphy via independent tests on single spherical operators -/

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
open Published.CuspidalModel.Adelic
open Rational.Logarithm.Change.Ground.Radicals
open Tilt.Division.Fontaine

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.UnitaryParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.ClassicalLaws)
    (iC : CyclicForms.restriction Z) (m₁ : CyclicForms.separated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)

variable (hΦ : Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromLocalFields (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromPowers.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_scalar_tests : Boston.Inertial.{u,u} :=
  torsion_from_one_lift d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL (hr.one hL.1)
    (A.one hL.1) S T₀ g c' a₀ (r.one hL.1) e M

theorem away_from_scalar_tests : Boston.FiniteImage.{u,u} :=
  away_from_one_lift d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL (hr.one hL.1)
    (A.one hL.1) S T₀ g c' a₀ (r.one hL.1) e M

theorem statements_from_scalar_tests : Boston.FullResults.{u} :=
  statements_from_one_lift d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL (hr.one hL.1)
    (A.one hL.1) S T₀ g c' a₀ (r.one hL.1) e M

theorem witt_from_scalar_tests : Deformation.FullWittCorollary.{u} :=
  witt_from_one_lift d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL (hr.one hL.1)
    (A.one hL.1) S T₀ g c' a₀ (r.one hL.1) e M

theorem all_from_scalar_tests : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers g.2.completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (r.one hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (e.completions (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers g.2.completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (r.one hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (e.completions (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_one_lift d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL (hr.one hL.1)
    (A.one hL.1) S T₀ g c' a₀ (r.one hL.1) e M






end BUFM.PositiveBG
end

end


-- FirstJoint
section



/-! # A single spherical trace for each of the three automorphy arguments -/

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
open Published.CuspidalModel.Adelic
open Rational.Logarithm.Change.Ground.Radicals
open Tilt.Division.Fontaine

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.UnitaryParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.ClassicalLaws)
    (iC : CyclicForms.restriction Z) (m₁ : CyclicForms.separated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)

variable (hΦ : Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromLocalFields (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromPowers.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_first_tests : Boston.Inertial.{u,u} :=
  torsion_from_scalar_tests d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr A S T₀ g c' a₀
    (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) e M

theorem away_from_first_tests : Boston.FiniteImage.{u,u} :=
  away_from_scalar_tests d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr A S T₀ g c' a₀
    (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) e M

theorem statements_from_first_tests : Boston.FullResults.{u} :=
  statements_from_scalar_tests d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr A S T₀ g c' a₀
    (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) e M

theorem witt_from_first_tests : Deformation.FullWittCorollary.{u} :=
  witt_from_scalar_tests d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr A S T₀ g c' a₀
    (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) e M

theorem all_from_first_tests : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers g.2.completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (e.completions (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers g.2.completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (e.completions (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_scalar_tests d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr A S T₀ g c' a₀
    (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) e M






end BUFM.PositiveBG
end

end
