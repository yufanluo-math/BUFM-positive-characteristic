import CoreBatch16132
import CoreBatch18178
import CoreBatch10822
import CoreBatch16183


-- ProjectiveWordJoint
section




/-! # Frobenius comparisons using the geometric projective fixed points -/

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
      CharacterPair.OddFromProjectiveCounts (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromProjectiveCounts.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_projective_words : Boston.Inertial.{u,u} :=
  torsion_from_first_tests d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr A S T₀
    ⟨g.1,g.2.localFields⟩ c' a₀ r e.powers M

theorem away_from_projective_words : Boston.FiniteImage.{u,u} :=
  away_from_first_tests d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr A S T₀
    ⟨g.1,g.2.localFields⟩ c' a₀ r e.powers M

theorem statements_from_projective_words : Boston.FullResults.{u} :=
  statements_from_first_tests d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr A S T₀
    ⟨g.1,g.2.localFields⟩ c' a₀ r e.powers M

theorem witt_from_projective_words : Deformation.FullWittCorollary.{u} :=
  witt_from_first_tests d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr A S T₀
    ⟨g.1,g.2.localFields⟩ c' a₀ r e.powers M

theorem all_from_projective_words : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers g.2.localFields.completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions e.powers (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers g.2.localFields.completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions e.powers (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_first_tests d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr A S T₀
    ⟨g.1,g.2.localFields⟩ c' a₀ r e.powers M






end BUFM.PositiveBG
end

end


-- TracePencilsJoint
section




/-! # Rational cohomological trace comparisons in the two pencils -/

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
      CharacterPair.OddFromRationalTraces (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromRationalTraces.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_rational_comparisons : Boston.Inertial.{u,u} :=
  torsion_from_projective_words d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr A S T₀
    ⟨g.1,g.2.counts⟩ c' a₀ r e.counts M

theorem away_from_rational_comparisons : Boston.FiniteImage.{u,u} :=
  away_from_projective_words d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr A S T₀
    ⟨g.1,g.2.counts⟩ c' a₀ r e.counts M

theorem statements_from_rational_comparisons : Boston.FullResults.{u} :=
  statements_from_projective_words d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr A S T₀
    ⟨g.1,g.2.counts⟩ c' a₀ r e.counts M

theorem witt_from_rational_comparisons : Deformation.FullWittCorollary.{u} :=
  witt_from_projective_words d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr A S T₀
    ⟨g.1,g.2.counts⟩ c' a₀ r e.counts M

theorem all_from_rational_comparisons : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers e.counts) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers e.counts) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_projective_words d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr A S T₀
    ⟨g.1,g.2.counts⟩ c' a₀ r e.counts M






end BUFM.PositiveBG
end

end


-- FixedFieldJoint
section



/-! # The common positive-characteristic conclusions with the fixed field proved -/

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

variable (hΦ : Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromRationalTraces (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromRationalTraces.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_fixed_field : Boston.Inertial.{u,u} :=
  torsion_from_rational_comparisons d Λ Z E₁ L T U iC m₁ B H hs (fun p _ ↦ BUFM.FixedField.completed p) hΦ hP hL hr A S T₀ g c' a₀ r e M

theorem away_from_fixed_field : Boston.FiniteImage.{u,u} :=
  away_from_rational_comparisons d Λ Z E₁ L T U iC m₁ B H hs (fun p _ ↦ BUFM.FixedField.completed p) hΦ hP hL hr A S T₀ g c' a₀ r e M

theorem statements_from_fixed_field : Boston.FullResults.{u} :=
  statements_from_rational_comparisons d Λ Z E₁ L T U iC m₁ B H hs (fun p _ ↦ BUFM.FixedField.completed p) hΦ hP hL hr A S T₀ g c' a₀ r e M

theorem witt_from_fixed_field : Deformation.FullWittCorollary.{u} :=
  witt_from_rational_comparisons d Λ Z E₁ L T U iC m₁ B H hs (fun p _ ↦ BUFM.FixedField.completed p) hΦ hP hL hr A S T₀ g c' a₀ r e M

theorem all_from_fixed_field : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers e.counts) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers e.counts) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_rational_comparisons d Λ Z E₁ L T U iC m₁ B H hs (fun p _ ↦ BUFM.FixedField.completed p) hΦ hP hL hr A S T₀ g c' a₀ r e M






end BUFM.PositiveBG
end

end


-- RelativeJoint
section



/-! # The common conclusions using only algebraic fractions for the inertial comparison -/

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
theorem inertialComparison (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (r : Tilt.InertialTensors.unramified_ratios (canonicalPeriodRings.{u} H)) :
    Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H) := by
  intro p hp L hL
  exact Tilt.InertialTensors.from_algebraic (canonicalPeriodRings.{u} H)
    (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs)
    (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)
    (Tilt.Division.Fontaine.integral (selected H) p)
    (RingHom.ext fun a ↦ Tilt.Division.Fontaine.restrict_eq (selected H) a) r L

variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.UnitaryParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.ClassicalLaws)
    (iC : CyclicForms.restriction Z) (m₁ : CyclicForms.separated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)

variable (hΦ : Tilt.InertialTensors.unramified_ratios (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromRationalTraces (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical (inertialComparison H hs hΦ)).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromRationalTraces.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_algebraic_intersection : Boston.Inertial.{u,u} :=
  torsion_from_fixed_field d Λ Z E₁ L T U iC m₁ B H hs (inertialComparison H hs hΦ) hP hL hr A S T₀ g c' a₀ r e M

theorem away_from_algebraic_intersection : Boston.FiniteImage.{u,u} :=
  away_from_fixed_field d Λ Z E₁ L T U iC m₁ B H hs (inertialComparison H hs hΦ) hP hL hr A S T₀ g c' a₀ r e M

theorem statements_from_algebraic_intersection : Boston.FullResults.{u} :=
  statements_from_fixed_field d Λ Z E₁ L T U iC m₁ B H hs (inertialComparison H hs hΦ) hP hL hr A S T₀ g c' a₀ r e M

theorem witt_from_algebraic_intersection : Deformation.FullWittCorollary.{u} :=
  witt_from_fixed_field d Λ Z E₁ L T U iC m₁ B H hs (inertialComparison H hs hΦ) hP hL hr A S T₀ g c' a₀ r e M

theorem all_from_algebraic_intersection : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} H)
        ⟨inertialComparison H hs hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers e.counts) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} H)
        ⟨inertialComparison H hs hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers e.counts) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_fixed_field d Λ Z E₁ L T U iC m₁ B H hs (inertialComparison H hs hΦ) hP hL hr A S T₀ g c' a₀ r e M






end BUFM.PositiveBG
end

end


-- FinitePeriodJoint
section



/-! # Common conclusions under crystalline base change for finite local fields -/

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
theorem finiteRatios (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (r : Tilt.InertialTensors.finite_base_change (canonicalPeriodRings.{u} H)) :
    Tilt.InertialTensors.unramified_ratios (canonicalPeriodRings.{u} H) :=
  Tilt.InertialTensors.finite_to_ratios (canonicalPeriodRings.{u} H)
    (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs)
    (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)
    (Tilt.Division.Fontaine.integral (selected H))
    (fun _ _ ↦ RingHom.ext fun a ↦ Tilt.Division.Fontaine.restrict_eq (selected H) a) r

variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.UnitaryParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.ClassicalLaws)
    (iC : CyclicForms.restriction Z) (m₁ : CyclicForms.separated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)

variable (hΦ : Tilt.InertialTensors.finite_base_change (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromRationalTraces (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical (inertialComparison H hs (finiteRatios H hs hΦ))).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromRationalTraces.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_finite_base_change : Boston.Inertial.{u,u} :=
  torsion_from_algebraic_intersection d Λ Z E₁ L T U iC m₁ B H hs (finiteRatios H hs hΦ) hP hL hr A S T₀ g c' a₀ r e M

theorem away_from_finite_base_change : Boston.FiniteImage.{u,u} :=
  away_from_algebraic_intersection d Λ Z E₁ L T U iC m₁ B H hs (finiteRatios H hs hΦ) hP hL hr A S T₀ g c' a₀ r e M

theorem statements_from_finite_base_change : Boston.FullResults.{u} :=
  statements_from_algebraic_intersection d Λ Z E₁ L T U iC m₁ B H hs (finiteRatios H hs hΦ) hP hL hr A S T₀ g c' a₀ r e M

theorem witt_from_finite_base_change : Deformation.FullWittCorollary.{u} :=
  witt_from_algebraic_intersection d Λ Z E₁ L T U iC m₁ B H hs (finiteRatios H hs hΦ) hP hL hr A S T₀ g c' a₀ r e M

theorem all_from_finite_base_change : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} H)
        ⟨inertialComparison H hs (finiteRatios H hs hΦ),Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers e.counts) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} H)
        ⟨inertialComparison H hs (finiteRatios H hs hΦ),Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers e.counts) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_algebraic_intersection d Λ Z E₁ L T U iC m₁ B H hs (finiteRatios H hs hΦ) hP hL hr A S T₀ g c' a₀ r e M






end BUFM.PositiveBG
end

end


-- HomologyJoint
section




/-! # Common conclusions with Betti operators constructed on integral homology -/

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

variable (hΦ : Tilt.InertialTensors.finite_base_change (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromHomology (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical (inertialComparison H hs (finiteRatios H hs hΦ))).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromHomology.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_central_actions : Boston.Inertial.{u,u} :=
  torsion_from_finite_base_change d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ ⟨g.1,g.2.realize⟩ c' a₀ r e.realize M

theorem away_from_central_actions : Boston.FiniteImage.{u,u} :=
  away_from_finite_base_change d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ ⟨g.1,g.2.realize⟩ c' a₀ r e.realize M

theorem statements_from_central_actions : Boston.FullResults.{u} :=
  statements_from_finite_base_change d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ ⟨g.1,g.2.realize⟩ c' a₀ r e.realize M

theorem witt_from_central_actions : Deformation.FullWittCorollary.{u} :=
  witt_from_finite_base_change d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ ⟨g.1,g.2.realize⟩ c' a₀ r e.realize M

theorem all_from_central_actions : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} H)
        ⟨inertialComparison H hs (finiteRatios H hs hΦ),Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.realize.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts e.realize)) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} H)
        ⟨inertialComparison H hs (finiteRatios H hs hΦ),Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.realize.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts e.realize)) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_finite_base_change d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ ⟨g.1,g.2.realize⟩ c' a₀ r e.realize M






end BUFM.PositiveBG
end

end
