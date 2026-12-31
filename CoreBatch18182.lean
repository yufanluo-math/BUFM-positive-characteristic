import CoreBatch18179
import CoreBatch16135
import CoreBatch16132
import CoreBatch16141
import CoreBatch16111
import CoreBatch16187
import CoreBatch10838


-- FermatTracesJoint
section




/-! # Positive characteristic under a single complex Fermat trace law -/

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
    (hF : BUFM.Singular.Central.Fourier.Chenevert.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromFermat hF (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical (inertialComparison H hs (finiteRatios H hs hΦ))).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromFermat hF (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs H hF g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_fermat_traces : Boston.Inertial.{u,u} :=
  torsion_from_central_actions d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ ⟨g.1,g.2.homology⟩ c' a₀ r e.homology M

theorem away_from_fermat_traces : Boston.FiniteImage.{u,u} :=
  away_from_central_actions d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ ⟨g.1,g.2.homology⟩ c' a₀ r e.homology M

theorem statements_from_fermat_traces : Boston.FullResults.{u} :=
  statements_from_central_actions d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ ⟨g.1,g.2.homology⟩ c' a₀ r e.homology M

theorem witt_from_fermat_traces : Deformation.FullWittCorollary.{u} :=
  witt_from_central_actions d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ ⟨g.1,g.2.homology⟩ c' a₀ r e.homology M

theorem all_from_fermat_traces : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} H)
        ⟨inertialComparison H hs (finiteRatios H hs hΦ),Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.homology.realize.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize e.homology))) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} H)
        ⟨inertialComparison H hs (finiteRatios H hs hΦ),Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.homology.realize.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize e.homology))) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_central_actions d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ ⟨g.1,g.2.homology⟩ c' a₀ r e.homology M






end BUFM.PositiveBG
end

end


-- CapDualityJoint
section




/-! # Positive characteristic via classical topology and integral cap products -/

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
    (hF : BUFM.Singular.Central.Fourier.Chenevert.{u})
    (hD : BUFM.Singular.Central.FermatTopology.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromOrientation hF hD (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical (inertialComparison H hs (finiteRatios H hs hΦ))).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromOrientation hF hD (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs H hF hD g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_integral_cap : Boston.Inertial.{u,u} :=
  torsion_from_fermat_traces d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF ⟨g.1,g.2.fermat⟩ c' a₀ r e.fermat M

theorem away_from_integral_cap : Boston.FiniteImage.{u,u} :=
  away_from_fermat_traces d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF ⟨g.1,g.2.fermat⟩ c' a₀ r e.fermat M

theorem statements_from_integral_cap : Boston.FullResults.{u} :=
  statements_from_fermat_traces d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF ⟨g.1,g.2.fermat⟩ c' a₀ r e.fermat M

theorem witt_from_integral_cap : Deformation.FullWittCorollary.{u} :=
  witt_from_fermat_traces d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF ⟨g.1,g.2.fermat⟩ c' a₀ r e.fermat M

theorem all_from_integral_cap : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} H)
        ⟨inertialComparison H hs (finiteRatios H hs hΦ),Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e))))) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} H)
        ⟨inertialComparison H hs (finiteRatios H hs hΦ),Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e))))) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_fermat_traces d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF ⟨g.1,g.2.fermat⟩ c' a₀ r e.fermat M






end BUFM.PositiveBG
end

end


-- WittOperatorJoint
section



/-! # Positive characteristic with the explicit crystalline Frobenius -/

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
    (H : FundamentalSequence)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)

variable (hΦ : Tilt.InertialTensors.finite_base_change (canonicalPeriodRings.{u} (complete_frobenius H)))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (hF : BUFM.Singular.Central.Fourier.Chenevert.{u})
    (hD : BUFM.Singular.Central.FermatTopology.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromOrientation hF hD (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)) (hP.filtered.canonical (inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ))).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromOrientation hF hD (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs H hF hD g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_crystalline_operator : Boston.Inertial.{u,u} :=
  torsion_from_integral_cap d Λ Z E₁ L T U iC m₁ B (complete_frobenius H) hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem away_from_crystalline_operator : Boston.FiniteImage.{u,u} :=
  away_from_integral_cap d Λ Z E₁ L T U iC m₁ B (complete_frobenius H) hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem statements_from_crystalline_operator : Boston.FullResults.{u} :=
  statements_from_integral_cap d Λ Z E₁ L T U iC m₁ B (complete_frobenius H) hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem witt_from_crystalline_operator : Deformation.FullWittCorollary.{u} :=
  witt_from_integral_cap d Λ Z E₁ L T U iC m₁ B (complete_frobenius H) hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem all_from_crystalline_operator : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e))))) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e))))) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_integral_cap d Λ Z E₁ L T U iC m₁ B (complete_frobenius H) hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M






end BUFM.PositiveBG
end

end


-- LubinJoint
section



/-! # Positive characteristic with one Lubin–Tate period for the fixed Artin map -/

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
    (H : FundamentalSequence)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)

variable (hΦ : Tilt.InertialTensors.finite_base_change (canonicalPeriodRings.{u} (complete_frobenius H)))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CoordinateComparison d (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs).inertia (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (hF : BUFM.Singular.Central.Fourier.Chenevert.{u})
    (hD : BUFM.Singular.Central.FermatTopology.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromOrientation hF hD (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)) (hP.inputs.filtered.canonical (inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ))).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.FirstLifting (hr.one hL.1))
    (e : RealCohomology.IntegralPencil.EvenFromOrientation hF hD (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs H hF hD g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_single_lubin : Boston.Inertial.{u,u} :=
  torsion_from_crystalline_operator d Λ Z E₁ L T U iC m₁ B H hs hΦ hP.inputs hL hr A S T₀ hF hD g c' a₀ r e M

theorem away_from_single_lubin : Boston.FiniteImage.{u,u} :=
  away_from_crystalline_operator d Λ Z E₁ L T U iC m₁ B H hs hΦ hP.inputs hL hr A S T₀ hF hD g c' a₀ r e M

theorem statements_from_single_lubin : Boston.FullResults.{u} :=
  statements_from_crystalline_operator d Λ Z E₁ L T U iC m₁ B H hs hΦ hP.inputs hL hr A S T₀ hF hD g c' a₀ r e M

theorem witt_from_single_lubin : Deformation.FullWittCorollary.{u} :=
  witt_from_crystalline_operator d Λ Z E₁ L T U iC m₁ B H hs hΦ hP.inputs hL hr A S T₀ hF hD g c' a₀ r e M

theorem all_from_single_lubin : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.inputs hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e))))) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.inputs hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e))))) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_crystalline_operator d Λ Z E₁ L T U iC m₁ B H hs hΦ hP.inputs hL hr A S T₀ hF hD g c' a₀ r e M






end BUFM.PositiveBG
end

end


-- BettiCupJoint
section




/-! # Positive characteristic with singular comparison at finite precision -/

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
    (H : FundamentalSequence)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)

variable (hΦ : Tilt.InertialTensors.finite_base_change (canonicalPeriodRings.{u} (complete_frobenius H)))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CoordinateComparison d (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs).inertia (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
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

theorem torsion_from_torsion_betti : Boston.Inertial.{u,u} :=
  torsion_from_single_lubin d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD ⟨g.1,g.2.oriented⟩ c' a₀ r e.oriented M

theorem away_from_torsion_betti : Boston.FiniteImage.{u,u} :=
  away_from_single_lubin d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD ⟨g.1,g.2.oriented⟩ c' a₀ r e.oriented M

theorem statements_from_torsion_betti : Boston.FullResults.{u} :=
  statements_from_single_lubin d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD ⟨g.1,g.2.oriented⟩ c' a₀ r e.oriented M

theorem witt_from_torsion_betti : Deformation.FullWittCorollary.{u} :=
  witt_from_single_lubin d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD ⟨g.1,g.2.oriented⟩ c' a₀ r e.oriented M

theorem all_from_torsion_betti : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.inputs hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e.oriented))))) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.inputs hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.split K).quotients)) (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁ B).1 (arithmetic_of_norm_classes d E₁ B).2 hL.1 (fun K _ _ ↦ (E₁.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e.oriented))))) (fun K _ _ ↦ (E₁.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.split K).quotients)))) (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_single_lubin d Λ Z E₁ L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD ⟨g.1,g.2.oriented⟩ c' a₀ r e.oriented M






end BUFM.PositiveBG
end

end


-- TameTowerJoint
section



/-! # Positive characteristic with tame ramification proved over the local field -/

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
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.UnitaryParameters.{u}) (E₁ : Published.DensityArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.ClassicalLaws)
    (iC : CyclicForms.restriction Z) (m₁ : CyclicForms.separated.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FundamentalSequence)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)

variable (hΦ : Tilt.InertialTensors.finite_base_change (canonicalPeriodRings.{u} (complete_frobenius H)))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CoordinateComparison d (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs).inertia (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.DecomposedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.ScalarAttachment (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.ScalarPotential (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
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

theorem torsion_from_derived_tame : Boston.Inertial.{u,u} :=
  torsion_from_torsion_betti d Λ Z E₁.expand L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem away_from_derived_tame : Boston.FiniteImage.{u,u} :=
  away_from_torsion_betti d Λ Z E₁.expand L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem statements_from_derived_tame : Boston.FullResults.{u} :=
  statements_from_torsion_betti d Λ Z E₁.expand L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem witt_from_derived_tame : Deformation.FullWittCorollary.{u} :=
  witt_from_torsion_betti d Λ Z E₁.expand L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M

theorem all_from_derived_tame : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁.expand L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.inputs hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁.expand B).1 hL.1 (fun K _ _ ↦ (E₁.expand.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁.expand B).1 hL.1 (fun K _ _ ↦ (E₁.expand.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁.expand B).1 hL.1 (fun K _ _ ↦ (E₁.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.expand.split K).quotients)) (fun K _ _ ↦ (E₁.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁.expand B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.expand.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁.expand B).1 (arithmetic_of_norm_classes d E₁.expand B).2 hL.1 (fun K _ _ ↦ (E₁.expand.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e.oriented))))) (fun K _ _ ↦ (E₁.expand.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.expand.split K).quotients)))) (fun K _ _ ↦ (E₁.expand.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁.expand L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} (complete_frobenius H)) hs (fun p _ ↦ BUFM.FixedField.completed p) (canonicalSeries.{u} (complete_frobenius H))
        ⟨inertialComparison (complete_frobenius H) hs (finiteRatios (complete_frobenius H) hs hΦ),Tilt.Division.Fontaine.surjective (selected (complete_frobenius H))⟩ hP.inputs hL.tests (((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁.expand B).1 hL.1 (fun K _ _ ↦ (E₁.expand.split K).quotients)).spectrum.period d.theorems.fields.test).sign (Potential.CMOneLift.good (A.one hL.1) ((hr.one hL.1).chosen d.theorems.fields.test (arithmetic_of_norm_classes d E₁.expand B).1 hL.1 (fun K _ _ ↦ (E₁.expand.split K).quotients)) d.theorems.fields.test (arithmetic_of_norm_classes d E₁.expand B).1 hL.1 (fun K _ _ ↦ (E₁.expand.split K).quotients)) S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality (CharacterPair.OddFromCompletions.covers (CharacterPair.OddFromProjectiveCounts.localFields g.2.oriented.fermat.homology.realize.counts).completions (fun K _ _ ↦ (E₁.expand.split K).quotients)) (fun K _ _ ↦ (E₁.expand.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryLiftingAtOneLattice.classes (BaseChange.OrdinaryDual.OrdinaryPair.LiftingAtReference.lift (BaseChange.OrdinaryDual.OrdinaryPair.ScalarLifting.one (r.scalars d.theorems.fields.test (arithmetic_of_norm_classes d E₁.expand B).1 hL.1 (CyclicForms.independent U.unitary m₁) (fun K _ _ ↦ (E₁.expand.split K).quotients)) hL.1) d.theorems.fields.test (arithmetic_of_norm_classes d E₁.expand B).1 (arithmetic_of_norm_classes d E₁.expand B).2 hL.1 (fun K _ _ ↦ (E₁.expand.split K).quotients)) d.theorems.fields.test) (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality (RealCohomology.IntegralPencil.EvenFromCompletions.covers (RealCohomology.IntegralPencil.EvenFromPowers.completions (RealCohomology.IntegralPencil.EvenFromProjectiveCounts.powers (RealCohomology.IntegralPencil.EvenFromRationalTraces.counts (RealCohomology.IntegralPencil.EvenFromHomology.realize (RealCohomology.IntegralPencil.EvenFromFermat.homology (hF:=hF) (M:=(Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris) (RealCohomology.IntegralPencil.EvenFromOrientation.fermat (hF:=hF) (hD:=hD) e.oriented))))) (fun K _ _ ↦ (E₁.expand.split K).quotients) d.theorems.fields.test (cyclotomic_from_norm_classes d B (fun K _ _ ↦ (E₁.expand.split K).quotients)))) (fun K _ _ ↦ (E₁.expand.split K).quotients)))))))))))) M :=
  all_from_torsion_betti d Λ Z E₁.expand L T U iC m₁ B H hs hΦ hP hL hr A S T₀ hF hD g c' a₀ r e M






end BUFM.PositiveBG
end

end
