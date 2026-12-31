import CoreBatch18206
import CoreBatch16164
import CoreBatch10929
import CoreBatch16143
import CoreBatch16131


-- IntegralChamberJoint
section



/-! # Positive characteristic with integral models at inert places -/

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
    (Λ : LocalDictionaries d.every.theorems.fields.allFields.family.weilSystem) (Z : ArchAtPlace.System.{u}) (E₁ : Published.FramedArithmetic d)
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : CyclicForms.integralRestriction Z.embeddings) (m₁ : CyclicForms.integralSeparated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.every.theorems.fields.allFields K)
    (H : FundamentalSequence)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)

variable (hΦ : Tilt.InertialTensors.finite_base_change (canonicalPeriodRings.{u} (complete_frobenius H)))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.ProjectedComparison d.every (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs).inertia (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.IntegralTransfers (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.realizations).core ((Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.model U.full.full.full.full.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.periods (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.realizations).core ((Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.model U.full.full.full.full.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.realizations).core ((Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.model U.full.full.full.full.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (hF : BUFM.Singular.Central.Fourier.Chenevert.{u})
    (hD : BUFM.Singular.Central.FermatTopology.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromCanonicalFibres hF hD (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)) (hP.full.inputs.filtered.canonical (inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ))).localData.solutions)
    (c' : CyclicForms.integralDescent Z.embeddings)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromCanonicalFibres hF hD (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs H hF hD g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_integral_chambers : Boston.Inertial.{u,u} :=
  torsion_from_canonical_fibres d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL.decomposed hr A S T₀ hF hD g c' a₀ r e M

theorem away_from_integral_chambers : Boston.FiniteImage.{u,u} :=
  away_from_canonical_fibres d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL.decomposed hr A S T₀ hF hD g c' a₀ r e M

theorem statements_from_integral_chambers : Boston.FullResults.{u} :=
  statements_from_canonical_fibres d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL.decomposed hr A S T₀ hF hD g c' a₀ r e M

theorem witt_from_integral_chambers : Deformation.FullWittCorollary.{u} :=
  witt_from_canonical_fibres d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL.decomposed hr A S T₀ hF hD g c' a₀ r e M

theorem all_from_integral_chambers : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d.every Λ (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote) E₁.full.full.expand L T U.full.full.full.full.unitary.promote.promote.rules (CyclicForms.restriction.read iC.usual U.full.full.full.full.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.full.full.full.full.unitary m₁.usual) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.full.inputs hL.decomposed.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields (g.2.katz (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)).cohomology.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.full.full.full.full.unitary d.every.theorems.fields Λ.flags c'.usual hL.1 m₁.usual) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (CyclicForms.independent U.full.full.full.full.unitary m₁.usual) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 (arithmetic_of_norm_classes d.every E₁.full.full.expand B).2 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCohomology.oriented (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromImage.cohomology (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCanonicalFibres.image (hF:=hF) (hD:=hD) e (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients))))))))) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)))) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d.every Λ (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote) E₁.full.full.expand L T U.full.full.full.full.unitary.promote.promote.rules (CyclicForms.restriction.read iC.usual U.full.full.full.full.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.full.full.full.full.unitary m₁.usual) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.full.inputs hL.decomposed.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields (g.2.katz (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)).cohomology.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.full.full.full.full.unitary d.every.theorems.fields Λ.flags c'.usual hL.1 m₁.usual) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 hL.1 (CyclicForms.independent U.full.full.full.full.unitary m₁.usual) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every E₁.full.full.expand B).1 (arithmetic_of_norm_classes d.every E₁.full.full.expand B).2 hL.1 (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCohomology.oriented (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromImage.cohomology (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCanonicalFibres.image (hF:=hF) (hD:=hD) e (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients))))))))) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)))) (fun K _ _ ↦ (E₁.full.full.expand.split K).quotients)))))))))))) M :=
  all_from_canonical_fibres d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL.decomposed hr A S T₀ hF hD g c' a₀ r e M






end BUFM.PositiveBG
end

end


-- KernelPairingJoint
section



/-! # Positive characteristic from cup-product detection -/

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
    (Λ : LocalDictionaries d.every.theorems.fields.allFields.family.weilSystem) (Z : ArchAtPlace.System.{u}) (E₁ : Published.KernelArithmetic d)
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : CyclicForms.integralRestriction Z.embeddings) (m₁ : CyclicForms.integralSeparated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.every.theorems.fields.allFields K)
    (H : FundamentalSequence)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)

variable (hΦ : Tilt.InertialTensors.finite_base_change (canonicalPeriodRings.{u} (complete_frobenius H)))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.ProjectedComparison d.every (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs).inertia (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.IntegralTransfers (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.realizations).core ((Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.model U.full.full.full.full.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.periods (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.realizations).core ((Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.model U.full.full.full.full.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.realizations).core ((Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.model U.full.full.full.full.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (hF : BUFM.Singular.Central.Fourier.Chenevert.{u})
    (hD : BUFM.Singular.Central.FermatTopology.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromCanonicalFibres hF hD (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)) (hP.full.inputs.filtered.canonical (inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ))).localData.solutions)
    (c' : CyclicForms.integralDescent Z.embeddings)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromCanonicalFibres hF hD (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs H hF hD g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_cup_kernels : Boston.Inertial.{u,u} :=
  torsion_from_integral_chambers d Λ Z (E₁.framed B) L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem away_from_cup_kernels : Boston.FiniteImage.{u,u} :=
  away_from_integral_chambers d Λ Z (E₁.framed B) L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem statements_from_cup_kernels : Boston.FullResults.{u} :=
  statements_from_integral_chambers d Λ Z (E₁.framed B) L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem witt_from_cup_kernels : Deformation.FullWittCorollary.{u} :=
  witt_from_integral_chambers d Λ Z (E₁.framed B) L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem all_from_cup_kernels : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d.every Λ (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote) (E₁.framed B).full.full.expand L T U.full.full.full.full.unitary.promote.promote.rules (CyclicForms.restriction.read iC.usual U.full.full.full.full.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.full.full.full.full.unitary m₁.usual) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.full.inputs hL.decomposed.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields (g.2.katz (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).cohomology.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.full.full.full.full.unitary d.every.theorems.fields Λ.flags c'.usual hL.1 m₁.usual) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (CyclicForms.independent U.full.full.full.full.unitary m₁.usual) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).2 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCohomology.oriented (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromImage.cohomology (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCanonicalFibres.image (hF:=hF) (hD:=hD) e (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients))))))))) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)))) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d.every Λ (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote) (E₁.framed B).full.full.expand L T U.full.full.full.full.unitary.promote.promote.rules (CyclicForms.restriction.read iC.usual U.full.full.full.full.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.full.full.full.full.unitary m₁.usual) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.full.inputs hL.decomposed.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields (g.2.katz (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).cohomology.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.full.full.full.full.unitary d.every.theorems.fields Λ.flags c'.usual hL.1 m₁.usual) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (CyclicForms.independent U.full.full.full.full.unitary m₁.usual) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).2 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCohomology.oriented (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromImage.cohomology (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCanonicalFibres.image (hF:=hF) (hD:=hD) e (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients))))))))) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)))) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)))))))))))) M :=
  all_from_integral_chambers d Λ Z (E₁.framed B) L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M






end BUFM.PositiveBG
end

end


-- SmoothAtlasJoint
section



/-! # Positive characteristic via smooth affine charts -/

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
    (Λ : LocalDictionaries d.every.theorems.fields.allFields.family.weilSystem) (Z : ArchAtPlace.System.{u}) (E₁ : Published.KernelArithmetic d)
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : CyclicForms.integralRestriction Z.embeddings) (m₁ : CyclicForms.integralSeparated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.every.theorems.fields.allFields K)
    (H : FundamentalSequence)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)

variable (hΦ : Tilt.InertialTensors.finite_base_change (canonicalPeriodRings.{u} (complete_frobenius H)))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.ProjectedComparison d.every (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs).inertia (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.IntegralTransfers (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.realizations).core ((Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.model U.full.full.full.full.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.periods (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.realizations).core ((Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.model U.full.full.full.full.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.realizations).core ((Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.model U.full.full.full.full.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (hF : BUFM.Singular.Central.Fourier.Chenevert.{u})
    (hD : BUFM.Singular.Central.FermatTopology.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromAtlas hF hD (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)) (hP.full.inputs.filtered.canonical (inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ))).localData.solutions)
    (c' : CyclicForms.integralDescent Z.embeddings)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromAtlas hF hD (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs H hF hD g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_smooth_atlas : Boston.Inertial.{u,u} :=
  torsion_from_cup_kernels d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD ⟨g.1,g.2.canonical⟩ c' a₀ r e.canonical M

theorem away_from_smooth_atlas : Boston.FiniteImage.{u,u} :=
  away_from_cup_kernels d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD ⟨g.1,g.2.canonical⟩ c' a₀ r e.canonical M

theorem statements_from_smooth_atlas : Boston.FullResults.{u} :=
  statements_from_cup_kernels d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD ⟨g.1,g.2.canonical⟩ c' a₀ r e.canonical M

theorem witt_from_smooth_atlas : Deformation.FullWittCorollary.{u} :=
  witt_from_cup_kernels d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD ⟨g.1,g.2.canonical⟩ c' a₀ r e.canonical M

theorem all_from_smooth_atlas : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d.every Λ (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote) (E₁.framed B).full.full.expand L T U.full.full.full.full.unitary.promote.promote.rules (CyclicForms.restriction.read iC.usual U.full.full.full.full.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.full.full.full.full.unitary m₁.usual) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.full.inputs hL.decomposed.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields (g.2.canonical.katz (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).cohomology.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.full.full.full.full.unitary d.every.theorems.fields Λ.flags c'.usual hL.1 m₁.usual) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (CyclicForms.independent U.full.full.full.full.unitary m₁.usual) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).2 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCohomology.oriented (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromImage.cohomology (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCanonicalFibres.image (hF:=hF) (hD:=hD) e.canonical (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients))))))))) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)))) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d.every Λ (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote) (E₁.framed B).full.full.expand L T U.full.full.full.full.unitary.promote.promote.rules (CyclicForms.restriction.read iC.usual U.full.full.full.full.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.full.full.full.full.unitary m₁.usual) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.full.inputs hL.decomposed.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields (g.2.canonical.katz (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).cohomology.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.full.full.full.full.unitary d.every.theorems.fields Λ.flags c'.usual hL.1 m₁.usual) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (CyclicForms.independent U.full.full.full.full.unitary m₁.usual) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).2 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCohomology.oriented (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromImage.cohomology (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCanonicalFibres.image (hF:=hF) (hD:=hD) e.canonical (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients))))))))) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)))) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)))))))))))) M :=
  all_from_cup_kernels d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD ⟨g.1,g.2.canonical⟩ c' a₀ r e.canonical M






end BUFM.PositiveBG
end

end


-- PoleReductionJoint
section



/-! # Positive characteristic via the pole reduction theorem -/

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
    (Λ : LocalDictionaries d.every.theorems.fields.allFields.family.weilSystem) (Z : ArchAtPlace.System.{u}) (E₁ : Published.KernelArithmetic d)
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : CyclicForms.integralRestriction Z.embeddings) (m₁ : CyclicForms.integralSeparated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.every.theorems.fields.allFields K)
    (H : FundamentalSequence)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)

variable (hΦ : Tilt.InertialTensors.finite_base_change (canonicalPeriodRings.{u} (complete_frobenius H)))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.ProjectedComparison d.every (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs).inertia (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.IntegralTransfers (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.realizations).core ((Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.model U.full.full.full.full.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.periods (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.realizations).core ((Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.model U.full.full.full.full.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.realizations).core ((Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.model U.full.full.full.full.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (hF : BUFM.Singular.Central.Fourier.Chenevert.{u})
    (hD : BUFM.Singular.Central.FermatTopology.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromGradedPoles hF hD (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)) (hP.full.inputs.filtered.canonical (inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ))).localData.solutions)
    (c' : CyclicForms.integralDescent Z.embeddings)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromAtlas hF hD (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs H hF hD g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_pole_reduction : Boston.Inertial.{u,u} :=
  torsion_from_smooth_atlas d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD ⟨g.1,g.2.atlas⟩ c' a₀ r e M

theorem away_from_pole_reduction : Boston.FiniteImage.{u,u} :=
  away_from_smooth_atlas d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD ⟨g.1,g.2.atlas⟩ c' a₀ r e M

theorem statements_from_pole_reduction : Boston.FullResults.{u} :=
  statements_from_smooth_atlas d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD ⟨g.1,g.2.atlas⟩ c' a₀ r e M

theorem witt_from_pole_reduction : Deformation.FullWittCorollary.{u} :=
  witt_from_smooth_atlas d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD ⟨g.1,g.2.atlas⟩ c' a₀ r e M

theorem all_from_pole_reduction : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d.every Λ (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote) (E₁.framed B).full.full.expand L T U.full.full.full.full.unitary.promote.promote.rules (CyclicForms.restriction.read iC.usual U.full.full.full.full.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.full.full.full.full.unitary m₁.usual) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.full.inputs hL.decomposed.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields (g.2.atlas.canonical.katz (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).cohomology.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.full.full.full.full.unitary d.every.theorems.fields Λ.flags c'.usual hL.1 m₁.usual) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (CyclicForms.independent U.full.full.full.full.unitary m₁.usual) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).2 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCohomology.oriented (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromImage.cohomology (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCanonicalFibres.image (hF:=hF) (hD:=hD) e.canonical (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients))))))))) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)))) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d.every Λ (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote) (E₁.framed B).full.full.expand L T U.full.full.full.full.unitary.promote.promote.rules (CyclicForms.restriction.read iC.usual U.full.full.full.full.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.full.full.full.full.unitary m₁.usual) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.full.inputs hL.decomposed.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields (g.2.atlas.canonical.katz (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).cohomology.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.full.full.full.full.unitary d.every.theorems.fields Λ.flags c'.usual hL.1 m₁.usual) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (CyclicForms.independent U.full.full.full.full.unitary m₁.usual) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).2 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCohomology.oriented (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromImage.cohomology (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCanonicalFibres.image (hF:=hF) (hD:=hD) e.canonical (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients))))))))) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)))) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)))))))))))) M :=
  all_from_smooth_atlas d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD ⟨g.1,g.2.atlas⟩ c' a₀ r e M






end BUFM.PositiveBG
end

end


-- CuspMultiplicityJoint
section



/-! # Positive characteristic via multiplicity one in the cusp forms -/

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
    (Λ : LocalDictionaries d.every.theorems.fields.allFields.family.weilSystem) (Z : ArchAtPlace.System.{u}) (E₁ : Published.KernelArithmetic d)
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : CyclicForms.integralRestriction Z.embeddings) (m₁ : CyclicForms.GlobalIndependence.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.every.theorems.fields.allFields K)
    (H : FundamentalSequence)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)

variable (hΦ : Tilt.InertialTensors.finite_base_change (canonicalPeriodRings.{u} (complete_frobenius H)))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.ProjectedComparison d.every (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs).inertia (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.IntegralTransfers (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.realizations).core ((Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.model U.full.full.full.full.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.periods (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.realizations).core ((Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.model U.full.full.full.full.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris (Published.withFiniteData d.every.theorems.fields Λ.flags (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.realizations).core ((Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote).forms.model U.full.full.full.full.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (hF : BUFM.Singular.Central.Fourier.Chenevert.{u})
    (hD : BUFM.Singular.Central.FermatTopology.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromGradedPoles hF hD (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)) (hP.full.inputs.filtered.canonical (inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ))).localData.solutions)
    (c' : CyclicForms.integralDescent Z.embeddings)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromAtlas hF hD (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs H hF hD g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_cuspidal_multiplicity : Boston.Inertial.{u,u} :=
  torsion_from_pole_reduction d Λ Z E₁ L T U iC (m₁.integral U.full.full.full.full.unitary) B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem away_from_cuspidal_multiplicity : Boston.FiniteImage.{u,u} :=
  away_from_pole_reduction d Λ Z E₁ L T U iC (m₁.integral U.full.full.full.full.unitary) B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem statements_from_cuspidal_multiplicity : Boston.FullResults.{u} :=
  statements_from_pole_reduction d Λ Z E₁ L T U iC (m₁.integral U.full.full.full.full.unitary) B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem witt_from_cuspidal_multiplicity : Deformation.FullWittCorollary.{u} :=
  witt_from_pole_reduction d Λ Z E₁ L T U iC (m₁.integral U.full.full.full.full.unitary) B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem all_from_cuspidal_multiplicity : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d.every Λ (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote) (E₁.framed B).full.full.expand L T U.full.full.full.full.unitary.promote.promote.rules (CyclicForms.restriction.read iC.usual U.full.full.full.full.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.full.full.full.full.unitary (CyclicForms.integralSeparated.usual (m₁.integral U.full.full.full.full.unitary))) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.full.inputs hL.decomposed.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields (g.2.atlas.canonical.katz (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).cohomology.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.full.full.full.full.unitary d.every.theorems.fields Λ.flags c'.usual hL.1 (CyclicForms.integralSeparated.usual (m₁.integral U.full.full.full.full.unitary))) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (CyclicForms.independent U.full.full.full.full.unitary (CyclicForms.integralSeparated.usual (m₁.integral U.full.full.full.full.unitary))) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).2 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCohomology.oriented (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromImage.cohomology (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCanonicalFibres.image (hF:=hF) (hD:=hD) e.canonical (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients))))))))) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)))) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d.every Λ (Z.embeddings.extend.theory.classes U.full.full.full.full.unitary.promote.promote) (E₁.framed B).full.full.expand L T U.full.full.full.full.unitary.promote.promote.rules (CyclicForms.restriction.read iC.usual U.full.full.full.full.unitary d.every.theorems.fields Λ.flags) (CyclicForms.independent U.full.full.full.full.unitary (CyclicForms.integralSeparated.usual (m₁.integral U.full.full.full.full.unitary))) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.full.inputs hL.decomposed.tests (((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).spectrum.period d.every.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields (g.2.atlas.canonical.katz (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).cohomology.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.full.full.full.full.unitary d.every.theorems.fields Λ.flags c'.usual hL.1 (CyclicForms.integralSeparated.usual (m₁.integral U.full.full.full.full.unitary))) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 hL.1 (CyclicForms.independent U.full.full.full.full.unitary (CyclicForms.integralSeparated.usual (m₁.integral U.full.full.full.full.unitary))) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) hL.1) d.every.theorems.fields.test (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).1 (arithmetic_of_norm_classes d.every (E₁.framed B).full.full.expand B).2 hL.1 (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)) d.every.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCohomology.oriented (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromImage.cohomology (hF:=hF) (hD:=hD) (RealCohomology.IntegralPencil.EvenFromCanonicalFibres.image (hF:=hF) (hD:=hD) e.canonical (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients))))))))) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients) d.every.theorems.fields.test (cyclotomic_from_norm_classes d.every B (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)))) (fun K _ _ ↦ ((E₁.framed B).full.full.expand.split K).quotients)))))))))))) M :=
  all_from_pole_reduction d Λ Z E₁ L T U iC (m₁.integral U.full.full.full.full.unitary) B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M






end BUFM.PositiveBG
end

end
