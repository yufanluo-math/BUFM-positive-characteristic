import CoreBatch10864
import CoreBatch10865
import CoreBatch10851
import CoreBatch10845
import CoreBatch10785


-- Extended755.E287
section



/-! # Positive characteristic results together with the initial polarizations -/
set_option autoImplicit false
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
variable (W : Published.CuspidalData.{u}) (E₁ : Published.FiniteRingsAt W.symbols)
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets) (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K)
    (Φ : Rational.Logarithm.Change.Shared.Family.{u}) (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithColmezFontaineMonodromy W.symbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withClassTransfer)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.AttachmentsWithReferencePeriods Φ.base.rings.periods W.packets.spectrum W.symbols.family)

variable (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddThroughBoundary Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      RealCohomology.IntegralPencil.EvenNodalFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hS g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_the_shared_polarized_initial_data : Boston.Inertial.{u,u} :=
  torsion_from_inert_subquotients_on_one_spectrum W E₁.on_cochains L T U iC m₁ B
    PlaceRing.Definite.Adelic.class_numbers CellCalculation.complex_geometric_lemma Φ hΦ hP hS (hL.inert m₁)
    ⟨hr.1,hr.2.all (period_laws_of_residues hΦ hP.2.1 hS.inertia)⟩ A S T₀
      LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites g c' a₀ r (fun h _ ↦ e h) M

theorem away_from_the_shared_polarized_initial_data : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_the_shared_polarized_initial_data W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem statements_from_the_shared_polarized_initial_data : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_the_shared_polarized_initial_data W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem witt_from_the_shared_polarized_initial_data : Deformation.FullWittCorollary.{u} :=
  (statements_from_the_shared_polarized_initial_data W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E313
section



/-! # Positive characteristic results with separate local choices -/
set_option autoImplicit false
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
variable (W : Published.CuspidalData.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets) (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (Φ : Rational.Logarithm.Change.Shared.Family.{u}) (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithSeparateSymbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withPrimeTests)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment W.packets.spectrum ∧
      LocalWD.Polar.ReferenceAttachmentsWithSeparateMaps Φ.base.rings.periods W.packets.spectrum)

variable (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddThroughBoundary Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness W.packets.spectrum)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      RealCohomology.IntegralPencil.EvenWithLocalWitness
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hS g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_the_separate_local_comparisons : Boston.Inertial.{u,u} :=
  let N : W.symbols.FiniteNorm := hL.fixed.1
  let B' : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K := fun K _ _ ↦ (B K).fixed N
  let hr' : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.AttachmentsWithReferencePeriods Φ.base.rings.periods W.packets.spectrum W.symbols.family :=
    And.intro ((LocalWD.Polar.FinitePairs.SeparateAttachment.iff N).mp hr.1)
      (hr.2.fixed N)
  let r' : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family :=
    (BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness.iff N).mp r
  torsion_from_the_shared_polarized_initial_data
    W (E₁.fixed N) L T U iC m₁ B' Φ hΦ (hP.fixed N) hS hL.fixed hr' A S T₀ g c' a₀ r'
    (fun h ↦ (RealCohomology.IntegralPencil.EvenWithLocalWitness.iff N).mp (e h)) M

theorem away_from_the_separate_local_comparisons : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_the_separate_local_comparisons W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem statements_from_the_separate_local_comparisons : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_the_separate_local_comparisons W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem witt_from_the_separate_local_comparisons : Deformation.FullWittCorollary.{u} :=
  (statements_from_the_separate_local_comparisons W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E335
section



/-! # Positive characteristic results from the cyclic orbit by places -/
set_option autoImplicit false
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
variable (W : Published.CuspidalData.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets) (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (Φ : Rational.Logarithm.Change.Shared.Family.{u}) (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithSeparateSymbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withPrimeTests)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment W.packets.spectrum ∧
      LocalWD.Polar.ReferenceAttachmentsWithSeparateMaps Φ.base.rings.periods W.packets.spectrum)

variable (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddThroughBoundary Φ)
    (c' : Published.OrbitByPlaces W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness W.packets.spectrum)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      RealCohomology.IntegralPencil.EvenWithLocalWitness
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hS g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_cyclic_descent_by_places : Boston.Inertial.{u,u} :=
  torsion_from_the_separate_local_comparisons W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr A S T₀ g
    ((Published.orbit_of_local_comparisons E₁ B hL U m₁).mp c') a₀ r e M

theorem away_from_cyclic_descent_by_places : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_cyclic_descent_by_places W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem statements_from_cyclic_descent_by_places : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_cyclic_descent_by_places W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem witt_from_cyclic_descent_by_places : Deformation.FullWittCorollary.{u} :=
  (statements_from_cyclic_descent_by_places W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E351
section



/-! # Positive characteristic results with rational covariance on the Fermat fibres -/
set_option autoImplicit false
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
variable (W : Published.CuspidalData.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets) (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (Φ : Rational.Logarithm.Change.Shared.Family.{u}) (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithSeparateSymbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withPrimeTests)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment W.packets.spectrum ∧
      LocalWD.Polar.ReferenceAttachmentsWithSeparateMaps Φ.base.rings.periods W.packets.spectrum)

variable (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddRationalFibre Φ)
    (c' : Published.OrbitByPlaces W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness W.packets.spectrum)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      RealCohomology.IntegralPencil.EvenRationalFibre
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hS g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_the_rational_fermat_fibres : Boston.Inertial.{u,u} :=
  torsion_from_cyclic_descent_by_places W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr A S T₀
    ⟨g.1,CharacterPair.OddRationalFibre.iff.mp g.2⟩ c' a₀ r
    (fun h ↦ RealCohomology.IntegralPencil.EvenRationalFibre.iff.mp (e h)) M

theorem away_from_the_rational_fermat_fibres : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_the_rational_fermat_fibres W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem statements_from_the_rational_fermat_fibres : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_the_rational_fermat_fibres W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem witt_from_the_rational_fermat_fibres : Deformation.FullWittCorollary.{u} :=
  (statements_from_the_rational_fermat_fibres W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E365
section




/-! # Both initial cusps from the filtered fundamental sequence -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 26000000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 1600000

open BaseChange.Satake.Cuspidal Crystalline Published

theorem class_starts_from_the_filtered_fundamental_sequence
    (W : Published.CuspidalData.{u})
    (E₁ : Published.PerPlaceArithmetic.{u})
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (Φ : Rational.Logarithm.Change.Ground.Rings.{u})
    (hΦ : Φ.base.FrobeniusLaws ∧ Φ.filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsOnRings Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withPrimeTests)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment W.packets.spectrum ∧
      LocalWD.Polar.ReferenceAttachmentsWithSeparateMaps Φ.base.rings.periods W.packets.spectrum)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddCrystals Φ)
    (c' : Published.OrbitByPlaces W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness W.packets.spectrum)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      RealCohomology.IntegralPencil.EvenRationalFibre
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_the_rational_fermat_fibres W E₁ U iC m₁ B Φ.family hΦ.1
    (Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsOnRings.iff.mp hP)
    hS hL hr A S T₀ ⟨g.1,(CharacterPair.OddCrystals.iff hΦ.2).mp g.2⟩ c' a₀ r e M

end BUFM.PositiveBG

end
end


-- Extended755.E375
section



/-! # Both initial cusps from the crystalline ratio test -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 26000000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 1600000

open BaseChange.Satake.Cuspidal Crystalline Published

theorem class_starts_from_the_crystalline_ratio_test
    (W : Published.CuspidalData.{u})
    (E₁ : Published.PerPlaceArithmetic.{u})
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (Φ : Rational.Logarithm.Change.Ground.Rings.{u})
    (hΦ : Φ.base.FrobeniusLaws ∧ Φ.filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsOnConstants Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withPrimeTests)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment W.packets.spectrum ∧
      LocalWD.Polar.ReferenceAttachmentsWithSeparateMaps Φ.base.rings.periods W.packets.spectrum)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddCrystals Φ)
    (c' : Published.OrbitByPlaces W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness W.packets.spectrum)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      RealCohomology.IntegralPencil.EvenRationalFibre
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_the_filtered_fundamental_sequence W E₁ U iC m₁ B Φ hΦ
    (Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsOnConstants.assemble hS.inertia hP)
    hS hL hr A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end
end


-- Extended755.E366
section



/-! # Positive characteristic results from the filtered fundamental sequence -/
set_option autoImplicit false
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
variable (W : Published.CuspidalData.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets) (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (Φ : Rational.Logarithm.Change.Ground.Rings.{u}) (hΦ : Φ.base.FrobeniusLaws ∧ Φ.filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsOnRings Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withPrimeTests)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment W.packets.spectrum ∧
      LocalWD.Polar.ReferenceAttachmentsWithSeparateMaps Φ.base.rings.periods W.packets.spectrum)

variable (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddCrystals Φ)
    (c' : Published.OrbitByPlaces W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness W.packets.spectrum)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      RealCohomology.IntegralPencil.EvenRationalFibre
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hS g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_the_filtered_fundamental_sequence : Boston.Inertial.{u,u} :=
  torsion_from_the_rational_fermat_fibres W E₁ L T U iC m₁ B Φ.family hΦ.1
    (Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsOnRings.iff.mp hP)
    hS hL hr A S T₀ ⟨g.1,(CharacterPair.OddCrystals.iff hΦ.2).mp g.2⟩ c' a₀ r e M

theorem away_from_the_filtered_fundamental_sequence : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_the_filtered_fundamental_sequence W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem statements_from_the_filtered_fundamental_sequence : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_the_filtered_fundamental_sequence W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem witt_from_the_filtered_fundamental_sequence : Deformation.FullWittCorollary.{u} :=
  (statements_from_the_filtered_fundamental_sequence W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E376
section



/-! # Positive characteristic results from the crystalline ratio test -/
set_option autoImplicit false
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
variable (W : Published.CuspidalData.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets) (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (Φ : Rational.Logarithm.Change.Ground.Rings.{u}) (hΦ : Φ.base.FrobeniusLaws ∧ Φ.filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsOnConstants Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withPrimeTests)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment W.packets.spectrum ∧
      LocalWD.Polar.ReferenceAttachmentsWithSeparateMaps Φ.base.rings.periods W.packets.spectrum)

variable (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddCrystals Φ)
    (c' : Published.OrbitByPlaces W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness W.packets.spectrum)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      RealCohomology.IntegralPencil.EvenRationalFibre
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hS g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_the_crystalline_ratio_test : Boston.Inertial.{u,u} :=
  torsion_from_the_filtered_fundamental_sequence W E₁ L T U iC m₁ B Φ hΦ
    (Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsOnConstants.assemble hS.inertia hP)
    hS hL hr A S T₀ g c' a₀ r e M

theorem away_from_the_crystalline_ratio_test : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_the_crystalline_ratio_test W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem statements_from_the_crystalline_ratio_test : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_the_crystalline_ratio_test W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem witt_from_the_crystalline_ratio_test : Deformation.FullWittCorollary.{u} :=
  (statements_from_the_crystalline_ratio_test W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E391
section



/-! # Both polarized cusps with indecomposability on the flag quotient -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 26000000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 1600000

open BaseChange.Satake.Cuspidal Crystalline Published

namespace Published
open LocalWD PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors

structure DiscreteCusps.{a} where
  symbols : DirectArtin.LocalSymbols.{a}
  correspondence : LocalSupport.DiscreteFlags symbols.family.weilSystem
  factors : Realizations.{a}

def DiscreteCusps.core (W : DiscreteCusps.{u}) : CuspidalData.{u} :=
  ⟨W.symbols,W.correspondence.bijections,W.factors⟩

end Published

theorem class_starts_from_the_discrete_flag_quotient
    (W : Published.DiscreteCusps.{u})
    (E₁ : Published.PerPlaceArithmetic.{u})
    (U : Published.CharacterTensor W.core)
    (iC : Published.PrimeCyclicPolynomials W.core.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (Φ : Rational.Logarithm.Change.Ground.Rings.{u})
    (hΦ : Φ.base.FrobeniusLaws ∧ Φ.filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsOnConstants Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.core.withPrimeTests)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment W.core.packets.spectrum ∧
      LocalWD.Polar.ReferenceAttachmentsWithSeparateMaps Φ.base.rings.periods W.core.packets.spectrum)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddCrystals Φ)
    (c' : Published.OrbitByPlaces W.core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness W.core.packets.spectrum)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      RealCohomology.IntegralPencil.EvenRationalFibre
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_the_crystalline_ratio_test W.core E₁ U iC m₁ B Φ hΦ hP hS hL hr A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end
end


-- Extended755.E392
section



/-! # Positive characteristic results from the discrete flag quotient -/
set_option autoImplicit false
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
variable (W : Published.DiscreteCusps.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor W.core)
    (iC : Published.PrimeCyclicPolynomials W.core.packets) (m₁ : LocalWD.SatakeChoice.Independence W.core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (Φ : Rational.Logarithm.Change.Ground.Rings.{u}) (hΦ : Φ.base.FrobeniusLaws ∧ Φ.filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsOnConstants Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.core.withPrimeTests)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment W.core.packets.spectrum ∧
      LocalWD.Polar.ReferenceAttachmentsWithSeparateMaps Φ.base.rings.periods W.core.packets.spectrum)

variable (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddCrystals Φ)
    (c' : Published.OrbitByPlaces W.core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness W.core.packets.spectrum)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      RealCohomology.IntegralPencil.EvenRationalFibre
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hS g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_the_discrete_flag_quotient : Boston.Inertial.{u,u} :=
  torsion_from_the_crystalline_ratio_test W.core E₁ L T U iC m₁ B Φ hΦ hP hS hL hr A S T₀ g c' a₀ r e M

theorem away_from_the_discrete_flag_quotient : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_the_discrete_flag_quotient W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem statements_from_the_discrete_flag_quotient : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_the_discrete_flag_quotient W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem witt_from_the_discrete_flag_quotient : Deformation.FullWittCorollary.{u} :=
  (statements_from_the_discrete_flag_quotient W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end
