import CoreBatch10858
import CoreBatch10856
import CoreBatch10539


-- Extended755.E157
section



/-! # The positive characteristic conclusions with one transfer per scalar class -/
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
    (B₁ : Published.ClassNumbers.{u})
    (hZ : PlaceRing.ComplexGeometricLemma.{u})
    (Φ : Rational.Logarithm.Change.Shared.Family.{u}) (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithColmezFontaineMonodromy W.symbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withClassTransfer)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.AttachmentsWithReferencePeriods Φ.base.rings.periods W.packets.spectrum W.symbols.family)

variable (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (π₁ : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddThroughBoundary Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      ∀ s : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u},
      RealCohomology.IntegralPencil.EvenNodalFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all s) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include B₁ E₁ L T iC m₁ A S T₀ hS π₁ g B c' a₀ r hΦ e M hZ U hP hL hr

theorem torsion_from_transfer_once_per_scalar_class : Boston.Inertial.{u,u} :=
  torsion_from_inert_subquotients_on_one_spectrum W E₁.on_cochains L T U iC m₁ B B₁ hZ Φ hΦ hP hS (hL.inert m₁)
    ⟨hr.1,hr.2.all (period_laws_of_residues hΦ hP.2.1 hS.inertia)⟩ A S T₀ π₁ g c' a₀ r e M

theorem away_from_transfer_once_per_scalar_class : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_transfer_once_per_scalar_class W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem statements_from_transfer_once_per_scalar_class : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_transfer_once_per_scalar_class W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem witt_from_transfer_once_per_scalar_class : Deformation.FullWittCorollary.{u} :=
  (statements_from_transfer_once_per_scalar_class W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E180
section



/-! # The positive characteristic conclusions using the geometric fibre functor on the open line -/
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
    (B₁ : Published.ClassNumbers.{u})
    (hZ : PlaceRing.ComplexGeometricLemma.{u})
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

include B₁ E₁ L T iC m₁ A S T₀ hS g B c' a₀ r hΦ e M hZ U hP hL hr

theorem torsion_from_the_geometric_fibre_functor_on_the_open_line : Boston.Inertial.{u,u} :=
  torsion_from_inert_subquotients_on_one_spectrum W E₁.on_cochains L T U iC m₁ B B₁ hZ Φ hΦ hP hS (hL.inert m₁)
    ⟨hr.1,hr.2.all (period_laws_of_residues hΦ hP.2.1 hS.inertia)⟩ A S T₀
      LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites g c' a₀ r (fun h _ ↦ e h) M

theorem away_from_the_geometric_fibre_functor_on_the_open_line : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_the_geometric_fibre_functor_on_the_open_line W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem statements_from_the_geometric_fibre_functor_on_the_open_line : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_the_geometric_fibre_functor_on_the_open_line W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem witt_from_the_geometric_fibre_functor_on_the_open_line : Deformation.FullWittCorollary.{u} :=
  (statements_from_the_geometric_fibre_functor_on_the_open_line W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E212
section



/-! # The positive characteristic conclusions using the integral lattice class number theorem -/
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
    (hZ : PlaceRing.ComplexGeometricLemma.{u})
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

include E₁ L T iC m₁ A S T₀ hS g B c' a₀ r hΦ e M hZ U hP hL hr

theorem torsion_from_the_integral_lattice_class_number_theorem : Boston.Inertial.{u,u} :=
  torsion_from_inert_subquotients_on_one_spectrum W E₁.on_cochains L T U iC m₁ B
    PlaceRing.Definite.Adelic.class_numbers hZ Φ hΦ hP hS (hL.inert m₁)
    ⟨hr.1,hr.2.all (period_laws_of_residues hΦ hP.2.1 hS.inertia)⟩ A S T₀
      LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites g c' a₀ r (fun h _ ↦ e h) M

theorem away_from_the_integral_lattice_class_number_theorem : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_the_integral_lattice_class_number_theorem W E₁ L T U iC m₁ B hZ Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem statements_from_the_integral_lattice_class_number_theorem : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_the_integral_lattice_class_number_theorem W E₁ L T U iC m₁ B hZ Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem witt_from_the_integral_lattice_class_number_theorem : Deformation.FullWittCorollary.{u} :=
  (statements_from_the_integral_lattice_class_number_theorem W E₁ L T U iC m₁ B hZ Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E247
section




/-! # The positive characteristic conclusions using the normalized Bruhat filtration -/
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

theorem torsion_from_the_normalized_bruhat_filtration : Boston.Inertial.{u,u} :=
  torsion_from_inert_subquotients_on_one_spectrum W E₁.on_cochains L T U iC m₁ B
    PlaceRing.Definite.Adelic.class_numbers CellCalculation.complex_geometric_lemma Φ hΦ hP hS (hL.inert m₁)
    ⟨hr.1,hr.2.all (period_laws_of_residues hΦ hP.2.1 hS.inertia)⟩ A S T₀
      LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites g c' a₀ r (fun h _ ↦ e h) M

theorem away_from_the_normalized_bruhat_filtration : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_the_normalized_bruhat_filtration W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem statements_from_the_normalized_bruhat_filtration : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_the_normalized_bruhat_filtration W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M)

theorem witt_from_the_normalized_bruhat_filtration : Deformation.FullWittCorollary.{u} :=
  (statements_from_the_normalized_bruhat_filtration W E₁ L T U iC m₁ B Φ hΦ hP hS hL hr
    A S T₀ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end
