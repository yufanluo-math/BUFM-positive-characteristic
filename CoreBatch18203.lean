import CoreBatch18182
import CoreBatch10902
import CoreBatch16187
import CoreBatch16128


-- UnitCriterionJoint
section



/-! # Positive characteristic over finite local symbols without a conductor assumption -/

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
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.FiniteReciprocity.{u})
    (Λ : LocalDictionaries d.every.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.UnitaryParameters.{u}) (E₁ : Published.DensityArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.ClassicalLaws)
    (iC : CyclicForms.restriction Z) (m₁ : CyclicForms.separated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.every.theorems.fields.allFields K)
    (H : FundamentalSequence)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)

variable (hΦ : Tilt.InertialTensors.finite_base_change (canonicalPeriodRings.{u} (complete_frobenius H)))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CoordinateComparison d.every (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs).inertia (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.periods (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (hF : BUFM.Singular.Central.Fourier.Chenevert.{u})
    (hD : BUFM.Singular.Central.FermatTopology.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromCohomology hF hD (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)) (hP.inputs.filtered.canonical (inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ))).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromCohomology hF hD (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs H hF hD g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_unit_criterion : Boston.Inertial.{u,u} :=
  torsion_from_derived_tame d.every Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem away_from_unit_criterion : Boston.FiniteImage.{u,u} :=
  away_from_derived_tame d.every Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem statements_from_unit_criterion : Boston.FullResults.{u} :=
  statements_from_derived_tame d.every Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem witt_from_unit_criterion : Deformation.FullWittCorollary.{u} :=
  witt_from_derived_tame d.every Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem all_from_unit_criterion : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d.every Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁.expand L T U.unitary.promote.promote.rules (iC.read U.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.inputs hL.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.expand B).1 hL.1 (fun K _ _ ↦ (E₁.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.expand B).1 hL.1 (fun K _ _ ↦ (E₁.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.expand B).1 hL.1 (fun K _ _ ↦ (E₁.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.expand.split K).quotients)) (fun K _ _ ↦ (E₁.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.every.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.expand B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.expand B).1 (arithmetic_of_norm_classes d.every E₁.expand B).2 hL.1 (fun K _ _ ↦ (E₁.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e.oriented))))) (fun K _ _ ↦ (E₁.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ (E₁.expand.split K).quotients)))) (fun K _ _ ↦ (E₁.expand.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d.every Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁.expand L T U.unitary.promote.promote.rules (iC.read U.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.inputs hL.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.expand B).1 hL.1 (fun K _ _ ↦ (E₁.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.expand B).1 hL.1 (fun K _ _ ↦ (E₁.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.expand B).1 hL.1 (fun K _ _ ↦ (E₁.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.expand.split K).quotients)) (fun K _ _ ↦ (E₁.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.every.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.expand B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.expand B).1 (arithmetic_of_norm_classes d.every E₁.expand B).2 hL.1 (fun K _ _ ↦ (E₁.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e.oriented))))) (fun K _ _ ↦ (E₁.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ (E₁.expand.split K).quotients)))) (fun K _ _ ↦ (E₁.expand.split K).quotients)))))))))))) M :=
  all_from_derived_tame d.every Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M






end BUFM.PositiveBG
end

end


-- CyclicInvariantJoint
section



/-! # Positive characteristic with cyclic evaluation of the Brauer invariant -/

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
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.FiniteReciprocity.{u})
    (Λ : LocalDictionaries d.every.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.UnitaryParameters.{u}) (E₁ : Published.CyclicArithmetic d)
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.ClassicalLaws)
    (iC : CyclicForms.restriction Z) (m₁ : CyclicForms.separated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.every.theorems.fields.allFields K)
    (H : FundamentalSequence)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)

variable (hΦ : Tilt.InertialTensors.finite_base_change (canonicalPeriodRings.{u} (complete_frobenius H)))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CoordinateComparison d.every (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs).inertia (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.periods (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (hF : BUFM.Singular.Central.Fourier.Chenevert.{u})
    (hD : BUFM.Singular.Central.FermatTopology.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromCohomology hF hD (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)) (hP.inputs.filtered.canonical (inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ))).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromCohomology hF hD (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs H hF hD g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_cyclic_invariant : Boston.Inertial.{u,u} :=
  torsion_from_unit_criterion d Λ Z E₁.full L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem away_from_cyclic_invariant : Boston.FiniteImage.{u,u} :=
  away_from_unit_criterion d Λ Z E₁.full L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem statements_from_cyclic_invariant : Boston.FullResults.{u} :=
  statements_from_unit_criterion d Λ Z E₁.full L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem witt_from_cyclic_invariant : Deformation.FullWittCorollary.{u} :=
  witt_from_unit_criterion d Λ Z E₁.full L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem all_from_cyclic_invariant : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d.every Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁.full.expand L T U.unitary.promote.promote.rules (iC.read U.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.inputs hL.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.full.expand.split K).quotients)) (fun K _ _ ↦ (E₁.full.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.every.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.expand B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.full.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.expand B).1 (arithmetic_of_norm_classes d.every E₁.full.expand B).2 hL.1 (fun K _ _ ↦ (E₁.full.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e.oriented))))) (fun K _ _ ↦ (E₁.full.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ (E₁.full.expand.split K).quotients)))) (fun K _ _ ↦ (E₁.full.expand.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d.every Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁.full.expand L T U.unitary.promote.promote.rules (iC.read U.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.inputs hL.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.full.expand.split K).quotients)) (fun K _ _ ↦ (E₁.full.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.every.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.expand B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.full.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.expand B).1 (arithmetic_of_norm_classes d.every E₁.full.expand B).2 hL.1 (fun K _ _ ↦ (E₁.full.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e.oriented))))) (fun K _ _ ↦ (E₁.full.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ (E₁.full.expand.split K).quotients)))) (fun K _ _ ↦ (E₁.full.expand.split K).quotients)))))))))))) M :=
  all_from_unit_criterion d Λ Z E₁.full L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M






end BUFM.PositiveBG
end

end


-- FramedComponentJoint
section



/-! # Positive characteristic with a constructed framed ring at the tame places -/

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
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.FiniteReciprocity.{u})
    (Λ : LocalDictionaries d.every.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.UnitaryParameters.{u}) (E₁ : Published.FramedArithmetic d)
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.ClassicalLaws)
    (iC : CyclicForms.restriction Z) (m₁ : CyclicForms.separated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.every.theorems.fields.allFields K)
    (H : FundamentalSequence)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)

variable (hΦ : Tilt.InertialTensors.finite_base_change (canonicalPeriodRings.{u} (complete_frobenius H)))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CoordinateComparison d.every (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs).inertia (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.periods (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (hF : BUFM.Singular.Central.Fourier.Chenevert.{u})
    (hD : BUFM.Singular.Central.FermatTopology.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromCohomology hF hD (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)) (hP.inputs.filtered.canonical (inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ))).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromCohomology hF hD (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs H hF hD g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_framed_components : Boston.Inertial.{u,u} :=
  torsion_from_cyclic_invariant d Λ Z E₁.full L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem away_from_framed_components : Boston.FiniteImage.{u,u} :=
  away_from_cyclic_invariant d Λ Z E₁.full L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem statements_from_framed_components : Boston.FullResults.{u} :=
  statements_from_cyclic_invariant d Λ Z E₁.full L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem witt_from_framed_components : Deformation.FullWittCorollary.{u} :=
  witt_from_cyclic_invariant d Λ Z E₁.full L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem all_from_framed_components : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d.every Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁.full.full.expand L T U.unitary.promote.promote.rules (iC.read U.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.inputs hL.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.every.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 (arithmetic_of_norm_classes d.every E₁.full.full.expand B).2 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e.oriented))))) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)))) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d.every Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁.full.full.expand L T U.unitary.promote.promote.rules (iC.read U.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.inputs hL.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.every.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 (arithmetic_of_norm_classes d.every E₁.full.full.expand B).2 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e.oriented))))) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)))) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)))))))))))) M :=
  all_from_cyclic_invariant d Λ Z E₁.full L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M






end BUFM.PositiveBG
end

end


-- ProjectedCharacterJoint
section



/-! # Positive characteristic with the normalized local character constructed -/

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
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.FiniteReciprocity.{u})
    (Λ : LocalDictionaries d.every.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.UnitaryParameters.{u}) (E₁ : Published.FramedArithmetic d)
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.ClassicalLaws)
    (iC : CyclicForms.restriction Z) (m₁ : CyclicForms.separated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.every.theorems.fields.allFields K)
    (H : FundamentalSequence)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)

variable (hΦ : Tilt.InertialTensors.finite_base_change (canonicalPeriodRings.{u} (complete_frobenius H)))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.ProjectedComparison d.every (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs).inertia (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.periods (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (hF : BUFM.Singular.Central.Fourier.Chenevert.{u})
    (hD : BUFM.Singular.Central.FermatTopology.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromCohomology hF hD (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)) (hP.full.inputs.filtered.canonical (inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ))).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromCohomology hF hD (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs H hF hD g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_projected_character : Boston.Inertial.{u,u} :=
  torsion_from_framed_components d Λ Z E₁ L T U iC m₁ B H hs hΦ hP.full hL hr A S T₀ hF hD g c' a₀ r e M

theorem away_from_projected_character : Boston.FiniteImage.{u,u} :=
  away_from_framed_components d Λ Z E₁ L T U iC m₁ B H hs hΦ hP.full hL hr A S T₀ hF hD g c' a₀ r e M

theorem statements_from_projected_character : Boston.FullResults.{u} :=
  statements_from_framed_components d Λ Z E₁ L T U iC m₁ B H hs hΦ hP.full hL hr A S T₀ hF hD g c' a₀ r e M

theorem witt_from_projected_character : Deformation.FullWittCorollary.{u} :=
  witt_from_framed_components d Λ Z E₁ L T U iC m₁ B H hs hΦ hP.full hL hr A S T₀ hF hD g c' a₀ r e M

theorem all_from_projected_character : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d.every Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁.full.full.expand L T U.unitary.promote.promote.rules (iC.read U.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.full.inputs hL.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.every.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 (arithmetic_of_norm_classes d.every E₁.full.full.expand B).2 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e.oriented))))) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)))) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d.every Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁.full.full.expand L T U.unitary.promote.promote.rules (iC.read U.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.full.inputs hL.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.every.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 (arithmetic_of_norm_classes d.every E₁.full.full.expand B).2 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e.oriented))))) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)))) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)))))))))))) M :=
  all_from_framed_components d Λ Z E₁ L T U iC m₁ B H hs hΦ hP.full hL hr A S T₀ hF hD g c' a₀ r e M






end BUFM.PositiveBG
end

end


-- FourierSeparationJoint
section



/-! # Positive characteristic with compactness and normalization of the Fourier integral -/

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
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.FiniteReciprocity.{u})
    (Λ : LocalDictionaries d.every.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.UnitaryParameters.{u}) (E₁ : Published.FramedArithmetic d)
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.ExpansionLaws)
    (iC : CyclicForms.restriction Z) (m₁ : CyclicForms.separated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.every.theorems.fields.allFields K)
    (H : FundamentalSequence)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)

variable (hΦ : Tilt.InertialTensors.finite_base_change (canonicalPeriodRings.{u} (complete_frobenius H)))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.ProjectedComparison d.every (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs).inertia (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.extend.theory.classes U.full.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.full.unitary.promote.promote).forms.model U.full.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.periods (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.extend.theory.classes U.full.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.full.unitary.promote.promote).forms.model U.full.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.extend.theory.classes U.full.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.full.unitary.promote.promote).forms.model U.full.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (hF : BUFM.Singular.Central.Fourier.Chenevert.{u})
    (hD : BUFM.Singular.Central.FermatTopology.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromCohomology hF hD (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)) (hP.full.inputs.filtered.canonical (inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ))).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromCohomology hF hD (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs H hF hD g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_fourier_separation : Boston.Inertial.{u,u} :=
  torsion_from_projected_character d Λ Z E₁ L T U.full iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem away_from_fourier_separation : Boston.FiniteImage.{u,u} :=
  away_from_projected_character d Λ Z E₁ L T U.full iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem statements_from_fourier_separation : Boston.FullResults.{u} :=
  statements_from_projected_character d Λ Z E₁ L T U.full iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem witt_from_fourier_separation : Deformation.FullWittCorollary.{u} :=
  witt_from_projected_character d Λ Z E₁ L T U.full iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem all_from_fourier_separation : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d.every Λ (Z.extend.theory.classes U.full.unitary.promote.promote) E₁.full.full.expand L T U.full.unitary.promote.promote.rules (iC.read U.full.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.full.unitary m₁) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.full.inputs hL.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.full.unitary d.every.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (CyclicForms.independent U.full.unitary m₁) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 (arithmetic_of_norm_classes d.every E₁.full.full.expand B).2 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e.oriented))))) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)))) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d.every Λ (Z.extend.theory.classes U.full.unitary.promote.promote) E₁.full.full.expand L T U.full.unitary.promote.promote.rules (iC.read U.full.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.full.unitary m₁) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.full.inputs hL.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.full.unitary d.every.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (CyclicForms.independent U.full.unitary m₁) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 (arithmetic_of_norm_classes d.every E₁.full.full.expand B).2 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e.oriented))))) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)))) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)))))))))))) M :=
  all_from_projected_character d Λ Z E₁ L T U.full iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M






end BUFM.PositiveBG
end

end
