import JrLLCResidue
import CoreBatch10293
import CoreBatch10350
import CoreBatch16130
import CoreBatch16197
import CoreBatch16120
import CoreBatch16128
import CoreBatch16122
import CoreBatch16164
import CoreBatch16179


-- JrLLCWeilImage
section




/-! # The Weil group is preserved on every Galois quotient -/
set_option linter.unusedVariables false
set_option Elab.async false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 1390000
set_option synthInstance.maxHeartbeats 180000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}

namespace LocalLanglands.Level
open Topology Filter Patch IsLocalRing PlaceRing.DirectArtin
open DefiniteCatalogue.Intrinsic.Spherical
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L} {d : FractionRing (O y) ≃+* FractionRing (O x)}

open CongruenceTest

open DeligneSL CuspidalBlocks
open PositiveBG.CompletionOne PlaceRing.DirectArtin.AlgebraicUnits
open BUFM.Control.Adeles.SphericalHecke
open LocalLanglands.Journal


namespace Truncated

open Chart
variable {a : O y ≃+* O x} {q : Ω y ≃+* Ω x}


theorem weil_moves (ha : Lifts d a) (hq : aboveMap d q)
    (g : group (reference y)) :
    ∃ k : group (reference x), overLoc hq (localAction y g) = localAction x k := by
  let z := reference y
  let w := reference x
  let r := (PositiveBG.CompletionOne.chosen y).onto z.frob.1
  let s := (PositiveBG.CompletionOne.chosen x).onto w.frob.1
  let μ := s.toMulEquiv.toMonoidHom.comp ((overLoc hq).comp r.symm.toMulEquiv.toMonoidHom)
  let H := ((group w).comap ((decomp w.w).subtype.comp μ)).map (decomp z.w).subtype
  have hi : inertia z.w ≤ H := by
    intro c hc
    let t : decomp z.w := ⟨c,inertia_le _ hc⟩
    refine ⟨t,show (μ t).val ∈ group w from LocalWeil.contains w ?_,rfl⟩
    exact ((PositiveBG.CompletionOne.chosen x).inertia_iff w.frob.1 _).mp
      (action_pow ha hq (((PositiveBG.CompletionOne.chosen y).inertia_back z.frob.1 t).mpr hc))
  have hf : z.φ ∈ H := by
    let t : decomp z.w := ⟨z.φ,frob_decomp z.frob⟩
    refine ⟨t,show (μ t).val ∈ group w from ?_,rfl⟩
    have hp := action_pow ha hq (((PositiveBG.CompletionOne.chosen y).frobenius_back z.frob.1 t).mpr z.frob)
    rw [same_norm a] at hp
    exact change_lift w (LocalWeil.contains w) (((PositiveBG.CompletionOne.chosen x).frobenius_iff w.frob.1 _).mp hp) w.frob (frob w).prop
  let t : decomp z.w := Subgroup.inclusion (inside z) g
  have hg : (μ t).val ∈ group w := by
    obtain ⟨b,hb,he⟩ := (LocalWeil.lifted_iff hi hf) g.prop
    have h : b = t := Subtype.ext he
    subst b
    exact hb
  let k : group w := ⟨_,hg⟩
  refine ⟨k,?_⟩
  exact (s.symm_apply_apply (overLoc hq (localAction y g))).symm

theorem weil_image (ha : Lifts d a) (hq : aboveMap d q)
    (N : Subgroup (Loc x)) [N.Normal] :
    (readAt hq N).range = (atQuotient N).range := by
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    obtain ⟨k,hk⟩ := weil_moves ha hq g
    exact ⟨k,congrArg (QuotientGroup.mk' N) hk.symm⟩
  · rintro _ ⟨k,rfl⟩
    obtain ⟨g,hg⟩ := weil_moves ha.inverse (above_symm hq) k
    refine ⟨g,congrArg (QuotientGroup.mk' N) ?_⟩
    change overLoc hq (localAction y g) = localAction x k
    rw [← hg]
    apply AlgEquiv.ext
    intro c
    change q (q.symm (localAction x k (q (q.symm c)))) = localAction x k c
    rw [q.apply_symm_apply,q.apply_symm_apply]

end Truncated
end LocalLanglands.Level
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- DualityJoint
section



/-! # Joint finite-image and Witt results from spherical duality -/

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
      CharacterPair.OddFromDuality (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.theory.classes U.promote).forms.realizations).core ((Z.theory.classes U.promote).forms.model U.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromDuality.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_spherical_duality : Boston.Inertial.{u,u} :=
  torsion_from_integral_degree d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.degree⟩ c' a₀ r e.degree M

theorem away_from_spherical_duality : Boston.FiniteImage.{u,u} :=
  away_from_integral_degree d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.degree⟩ c' a₀ r e.degree M

theorem statements_from_spherical_duality : Boston.FullResults.{u} :=
  statements_from_integral_degree d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.degree⟩ c' a₀ r e.degree M

theorem witt_from_spherical_duality : Deformation.FullWittCorollary.{u} :=
  witt_from_integral_degree d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.degree⟩ c' a₀ r e.degree M

theorem all_from_spherical_duality : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,g.2.degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree e)))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.theory.classes U.promote) E₁ L T U.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,g.2.degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree e)))))))))) M :=
  all_from_integral_degree d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.degree⟩ c' a₀ r e.degree M






end BUFM.PositiveBG
end

end


-- UnitaryJoint
section



/-! # Joint finite-image and Witt results from unitary cuspidal data -/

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
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.UnitaryParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.promote.promote).forms.model U.promote.promote.rules)) (m₁ : Published.CuspidalModel.HeckeIndependence ((Z.extend.theory.classes U.promote.promote).forms.model U.promote.promote.rules))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)

variable (hΦ : Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.promote.promote).forms.model U.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.promote.promote).forms.model U.promote.promote.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.promote.promote).forms.model U.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromDuality (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.promote.promote).forms.model U.promote.promote.rules))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.promote.promote).forms.model U.promote.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromDuality.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_unitary_cusps : Boston.Inertial.{u,u} :=
  torsion_from_spherical_duality d Λ Z.extend E₁ L T U.promote iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_unitary_cusps : Boston.FiniteImage.{u,u} :=
  away_from_spherical_duality d Λ Z.extend E₁ L T U.promote iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_unitary_cusps : Boston.FullResults.{u} :=
  statements_from_spherical_duality d Λ Z.extend E₁ L T U.promote iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_unitary_cusps : Deformation.FullWittCorollary.{u} :=
  witt_from_spherical_duality d Λ Z.extend E₁ L T U.promote iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem all_from_unitary_cusps : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.promote.promote) E₁ L T U.promote.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,g.2.degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree e)))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.promote.promote) E₁ L T U.promote.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,g.2.degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree e)))))))))) M :=
  all_from_spherical_duality d Λ Z.extend E₁ L T U.promote iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ g c' a₀ r e M






end BUFM.PositiveBG
end

end


-- IndividualJoint
section



/-! # Joint finite-image and Witt results from individual finite covers -/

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
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.UnitaryParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.promote.promote).forms.model U.promote.promote.rules)) (m₁ : Published.CuspidalModel.HeckeIndependence ((Z.extend.theory.classes U.promote.promote).forms.model U.promote.promote.rules))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)

variable (hΦ : Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.promote.promote).forms.model U.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.promote.promote).forms.model U.promote.promote.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.promote.promote).forms.model U.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromIndividualCovers (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.promote.promote).forms.model U.promote.promote.rules))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.promote.promote).forms.model U.promote.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromIndividualCovers.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_individual_covers : Boston.Inertial.{u,u} :=
  torsion_from_unitary_cusps d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality g.2 (fun K _ _ ↦ (E₁.split K).quotients))⟩ c' a₀ r
      (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality e (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem away_from_individual_covers : Boston.FiniteImage.{u,u} :=
  away_from_unitary_cusps d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality g.2 (fun K _ _ ↦ (E₁.split K).quotients))⟩ c' a₀ r
      (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality e (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem statements_from_individual_covers : Boston.FullResults.{u} :=
  statements_from_unitary_cusps d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality g.2 (fun K _ _ ↦ (E₁.split K).quotients))⟩ c' a₀ r
      (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality e (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem witt_from_individual_covers : Deformation.FullWittCorollary.{u} :=
  witt_from_unitary_cusps d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality g.2 (fun K _ _ ↦ (E₁.split K).quotients))⟩ c' a₀ r
      (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality e (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem all_from_individual_covers : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.promote.promote) E₁ L T U.promote.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality g.2 (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality e (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.promote.promote) E₁ L T U.promote.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality g.2 (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality e (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_unitary_cusps d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality g.2 (fun K _ _ ↦ (E₁.split K).quotients))⟩ c' a₀ r
      (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality e (fun K _ _ ↦ (E₁.split K).quotients)) M






end BUFM.PositiveBG
end

end


-- SmoothJoint
section



/-! # Joint finite-image and Witt results with smooth bounded cusp forms -/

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
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.UnitaryParameters.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.ClassicalLaws)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules)) (m₁ : Published.CuspidalModel.HeckeIndependence ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (H : FontaineTheorem)
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)

variable (hΦ : Tilt.InertialTensors.injection (canonicalPeriodRings.{u} H))
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromIndividualCovers (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromIndividualCovers.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_smooth_cusps : Boston.Inertial.{u,u} :=
  torsion_from_individual_covers d Λ Z E₁ L T U.unitary iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_smooth_cusps : Boston.FiniteImage.{u,u} :=
  away_from_individual_covers d Λ Z E₁ L T U.unitary iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_smooth_cusps : Boston.FullResults.{u} :=
  statements_from_individual_covers d Λ Z E₁ L T U.unitary iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_smooth_cusps : Deformation.FullWittCorollary.{u} :=
  witt_from_individual_covers d Λ Z E₁ L T U.unitary iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem all_from_smooth_cusps : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality g.2 (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality e (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules iC m₁ B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality g.2 (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality e (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_individual_covers d Λ Z E₁ L T U.unitary iC m₁ B H hs hf hΦ hP hL hr
    A S T₀ g c' a₀ r e M






end BUFM.PositiveBG
end

end


-- CyclicJoint
section




/-! # Joint finite-image and Witt results with cyclic lifting on the unitary cuspidal spectrum -/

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
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromIndividualCovers (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromIndividualCovers.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_cyclic_forms : Boston.Inertial.{u,u} :=
  torsion_from_smooth_cusps d Λ Z E₁ L T U (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B H hs hf hΦ hP hL hr
    A S T₀ g (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ r e M

theorem away_from_cyclic_forms : Boston.FiniteImage.{u,u} :=
  away_from_smooth_cusps d Λ Z E₁ L T U (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B H hs hf hΦ hP hL hr
    A S T₀ g (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ r e M

theorem statements_from_cyclic_forms : Boston.FullResults.{u} :=
  statements_from_smooth_cusps d Λ Z E₁ L T U (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B H hs hf hΦ hP hL hr
    A S T₀ g (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ r e M

theorem witt_from_cyclic_forms : Deformation.FullWittCorollary.{u} :=
  witt_from_smooth_cusps d Λ Z E₁ L T U (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B H hs hf hΦ hP hL hr
    A S T₀ g (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ r e M

theorem all_from_cyclic_forms : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality g.2 (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality e (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL hr A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality g.2 (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality e (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_smooth_cusps d Λ Z E₁ L T U (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B H hs hf hΦ hP hL hr
    A S T₀ g (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ r e M






end BUFM.PositiveBG
end

end


-- LatticeJoint
section



/-! # Joint finite-image and Witt results with the lattice Satake calculation at all inert places -/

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
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base (canonicalPeriodRings.{u} H).F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromIndividualCovers (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromIndividualCovers.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_lattice_satake : Boston.Inertial.{u,u} :=
  torsion_from_cyclic_forms d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL.tests hr
    A S T₀ g c' a₀ r e M

theorem away_from_lattice_satake : Boston.FiniteImage.{u,u} :=
  away_from_cyclic_forms d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL.tests hr
    A S T₀ g c' a₀ r e M

theorem statements_from_lattice_satake : Boston.FullResults.{u} :=
  statements_from_cyclic_forms d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL.tests hr
    A S T₀ g c' a₀ r e M

theorem witt_from_lattice_satake : Deformation.FullWittCorollary.{u} :=
  witt_from_cyclic_forms d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL.tests hr
    A S T₀ g c' a₀ r e M

theorem all_from_lattice_satake : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests hr A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality g.2 (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality e (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests hr A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality g.2 (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality e (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_cyclic_forms d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL.tests hr
    A S T₀ g c' a₀ r e M






end BUFM.PositiveBG
end

end


-- PeriodJoint
section



/-! # Joint finite-image and Witt results with a single local coefficient field at each place above the prime -/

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
      CharacterPair.OddFromIndividualCovers (Tilt.full (canonicalPeriodRings.{u} H) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover (canonicalSeries.{u} H).tate.envelope.density)) (hP.filtered.canonical hΦ).localData.solutions)
    (c' : CyclicForms.descent Z)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.extend.theory.classes U.unitary.promote.promote).forms.realizations).core ((Z.extend.theory.classes U.unitary.promote.promote).forms.model U.unitary.promote.promote.rules))
    (e : RealCohomology.IntegralPencil.EvenFromIndividualCovers.{u} (Tilt.base (canonicalPeriodRings.{u} H).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf H g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_one_period : Boston.Inertial.{u,u} :=
  torsion_from_lattice_satake d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr.sign
    A S T₀ g c' a₀ r e M

theorem away_from_one_period : Boston.FiniteImage.{u,u} :=
  away_from_lattice_satake d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr.sign
    A S T₀ g c' a₀ r e M

theorem statements_from_one_period : Boston.FullResults.{u} :=
  statements_from_lattice_satake d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr.sign
    A S T₀ g c' a₀ r e M

theorem witt_from_one_period : Deformation.FullWittCorollary.{u} :=
  witt_from_lattice_satake d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr.sign
    A S T₀ g c' a₀ r e M

theorem all_from_one_period : 
    (Boston.FullResults.{u} ∧ Deformation.FullWittCorollary.{u} ∧
      BUFM.CommonProof.Supplements d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests hr.sign A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality g.2 (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality e (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M) ∧
      BUFM.CommonProof.LocalApplications d Λ (Z.extend.theory.classes U.unitary.promote.promote) E₁ L T U.unitary.promote.promote.rules (iC.read U.unitary d.theorems.fields Λ.flags) (CyclicForms.independent U.unitary m₁) B (canonicalPeriodRings.{u} H) hs hf (canonicalSeries.{u} H)
        ⟨hΦ,Tilt.Division.Fontaine.surjective (selected H)⟩ hP hL.tests hr.sign A S T₀ ⟨g.1,(CharacterPair.OddFromIndividualCovers.duality g.2 (fun K _ _ ↦ (E₁.split K).quotients)).degree.pairing.disks.bundles.covers.betti.residues.separated.node.graded⟩ (CyclicForms.descent.read U.unitary d.theorems.fields Λ.flags c' hL.1 m₁) a₀ r (RealCohomology.IntegralPencil.EvenFromNode.precision (RealCohomology.IntegralPencil.EvenFromSeparated.node (RealCohomology.IntegralPencil.EvenFromResidues.separated (RealCohomology.IntegralPencil.EvenFromBetti.residues (RealCohomology.IntegralPencil.EvenFromCovers.betti (RealCohomology.IntegralPencil.EvenFromBundles.covers (RealCohomology.IntegralPencil.EvenFromDisks.bundles (RealCohomology.IntegralPencil.EvenFromPairing.disks (RealCohomology.IntegralPencil.EvenFromDegree.pairing (RealCohomology.IntegralPencil.EvenFromDuality.degree (RealCohomology.IntegralPencil.EvenFromIndividualCovers.duality e (fun K _ _ ↦ (E₁.split K).quotients)))))))))))) M :=
  all_from_lattice_satake d Λ Z E₁ L T U iC m₁ B H hs hf hΦ hP hL hr.sign
    A S T₀ g c' a₀ r e M






end BUFM.PositiveBG
end

end
