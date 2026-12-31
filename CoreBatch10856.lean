import CoreBatch10855
import CoreBatch10847
import CoreBatch10844
import CoreBatch10837
import CoreBatch10751
import Extended755.E345


-- Extended755.E084
section



/-! # The two initial cusps using integral vanishing-cycle formulas -/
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

theorem class_starts_from_the_two_nodal_formulas_before_projection
    (W : Published.CuspidalData.{u})
    (E₁ : Published.CochainAt W.symbols)
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K)
    (B₁ : Published.ClassNumbers.{u})
    (Φ : Rational.Logarithm.Change.Shared.Family.{u})
    (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithColmezFontaineMonodromy W.symbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withFixedParabolics)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.GaloisAttachments Φ.base.rings.periods W.packets.spectrum W.symbols.family)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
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
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_the_boundary_on_the_original_pencil W E₁ U iC m₁ B B₁ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r
    (fun h s ↦ RealCohomology.IntegralPencil.EvenNodalFamilies.ordinary (e h s)) M

end BUFM.PositiveBG

end
end


-- Extended755.E094
section



/-! # Inert inducing characters for the initial pair of cusps -/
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

theorem class_starts_from_inert_subquotients_on_one_spectrum
    (W : Published.CuspidalData.{u})
    (E₁ : Published.CochainAt W.symbols)
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K)
    (B₁ : Published.ClassNumbers.{u})
    (Φ : Rational.Logarithm.Change.Shared.Family.{u})
    (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithColmezFontaineMonodromy W.symbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withInertPrincipalSeries)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.GaloisAttachments Φ.base.rings.periods W.packets.spectrum W.symbols.family)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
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
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_the_two_nodal_formulas_before_projection W E₁ U iC m₁ B B₁ Φ hΦ hP hS hL.fixed hr
    A S T₀ π₁ g c' a₀ r e M

end BUFM.PositiveBG

end
end


-- Extended755.E103
section



/-! # The initial cusps with a single period trace comparison per prolongation -/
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

theorem class_starts_from_a_single_frobenius_lift_for_the_period_traces
    (W : Published.CuspidalData.{u})
    (E₁ : Published.CochainAt W.symbols)
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K)
    (B₁ : Published.ClassNumbers.{u})
    (Φ : Rational.Logarithm.Change.Shared.Family.{u})
    (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithColmezFontaineMonodromy W.symbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withInertPrincipalSeries)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.AttachmentsAtOneLift Φ.base.rings.periods W.packets.spectrum W.symbols.family)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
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
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_inert_subquotients_on_one_spectrum W E₁ U iC m₁ B B₁ Φ hΦ hP hS hL
    ⟨hr.1,attachments_of_residues hΦ hP.2.1 hS.inertia hr.2⟩ A S T₀ π₁ g c' a₀ r e M

end BUFM.PositiveBG

end
end


-- Extended755.E120
section



/-! # The initial cuspidal pair with one comparison at each coefficient place -/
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

theorem class_starts_from_reference_periods_at_the_coefficient_places
    (W : Published.CuspidalData.{u})
    (E₁ : Published.CochainAt W.symbols)
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K)
    (B₁ : Published.ClassNumbers.{u})
    (Φ : Rational.Logarithm.Change.Shared.Family.{u})
    (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithColmezFontaineMonodromy W.symbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withInertPrincipalSeries)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.AttachmentsWithReferencePeriods Φ.base.rings.periods W.packets.spectrum W.symbols.family)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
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
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_inert_subquotients_on_one_spectrum W E₁ U iC m₁ B B₁ Φ hΦ hP hS hL
    ⟨hr.1,hr.2.all (period_laws_of_residues hΦ hP.2.1 hS.inertia)⟩ A S T₀ π₁ g c' a₀ r e M

end BUFM.PositiveBG

end
end


-- Extended755.E142
section



/-! # The initial cuspidal pair from compact-first duality over finite coefficient rings -/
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

theorem class_starts_from_compact_first_duality_over_prime_power_rings
    (W : Published.CuspidalData.{u})
    (E₁ : Published.FiniteRingsAt W.symbols)
    (U : Published.CharacterTensor W)
    (iC : Published.PrimeCyclicPolynomials W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K)
    (B₁ : Published.ClassNumbers.{u})
    (Φ : Rational.Logarithm.Change.Shared.Family.{u})
    (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithColmezFontaineMonodromy W.symbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withInertPrincipalSeries)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.AttachmentsWithReferencePeriods Φ.base.rings.periods W.packets.spectrum W.symbols.family)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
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
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_inert_subquotients_on_one_spectrum W E₁.on_cochains U iC m₁ B B₁ Φ hΦ hP hS hL
    ⟨hr.1,hr.2.all (period_laws_of_residues hΦ hP.2.1 hS.inertia)⟩ A S T₀ π₁ g c' a₀ r e M

end BUFM.PositiveBG

end
end


-- Extended755.E085
section



/-! # The four statements from the two geometric variations -/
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
variable (W : Published.CuspidalData.{u}) (E₁ : Published.CochainAt W.symbols)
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
    (hL : W.withFixedParabolics)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.GaloisAttachments Φ.base.rings.periods W.packets.spectrum W.symbols.family)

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

theorem torsion_from_the_two_nodal_formulas_before_projection : Boston.Inertial.{u,u} :=
  torsion_from_the_boundary_on_the_original_pencil W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r
    (fun h s ↦ RealCohomology.IntegralPencil.EvenNodalFamilies.ordinary (e h s)) M

theorem away_from_the_two_nodal_formulas_before_projection : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_the_two_nodal_formulas_before_projection W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem statements_from_the_two_nodal_formulas_before_projection : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_the_two_nodal_formulas_before_projection W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem witt_from_the_two_nodal_formulas_before_projection : Deformation.FullWittCorollary.{u} :=
  (statements_from_the_two_nodal_formulas_before_projection W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E095
section



/-! # The four conclusions using local spherical inductions -/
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
variable (W : Published.CuspidalData.{u}) (E₁ : Published.CochainAt W.symbols)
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
    (hL : W.withInertPrincipalSeries)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.GaloisAttachments Φ.base.rings.periods W.packets.spectrum W.symbols.family)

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

theorem torsion_from_inert_subquotients_on_one_spectrum : Boston.Inertial.{u,u} :=
  torsion_from_the_two_nodal_formulas_before_projection W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL.fixed hr
    A S T₀ π₁ g c' a₀ r e M

theorem away_from_inert_subquotients_on_one_spectrum : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_inert_subquotients_on_one_spectrum W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem statements_from_inert_subquotients_on_one_spectrum : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_inert_subquotients_on_one_spectrum W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem witt_from_inert_subquotients_on_one_spectrum : Deformation.FullWittCorollary.{u} :=
  (statements_from_inert_subquotients_on_one_spectrum W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E104
section



/-! # Four conclusions with one arithmetic lift per period module -/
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
variable (W : Published.CuspidalData.{u}) (E₁ : Published.CochainAt W.symbols)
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
    (hL : W.withInertPrincipalSeries)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.AttachmentsAtOneLift Φ.base.rings.periods W.packets.spectrum W.symbols.family)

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

theorem torsion_from_a_single_frobenius_lift_for_the_period_traces : Boston.Inertial.{u,u} :=
  torsion_from_inert_subquotients_on_one_spectrum W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL
    ⟨hr.1,attachments_of_residues hΦ hP.2.1 hS.inertia hr.2⟩ A S T₀ π₁ g c' a₀ r e M

theorem away_from_a_single_frobenius_lift_for_the_period_traces : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_a_single_frobenius_lift_for_the_period_traces W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem statements_from_a_single_frobenius_lift_for_the_period_traces : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_a_single_frobenius_lift_for_the_period_traces W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem witt_from_a_single_frobenius_lift_for_the_period_traces : Deformation.FullWittCorollary.{u} :=
  (statements_from_a_single_frobenius_lift_for_the_period_traces W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E121
section



/-! # The positive characteristic results with one comparison at each coefficient place -/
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
variable (W : Published.CuspidalData.{u}) (E₁ : Published.CochainAt W.symbols)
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
    (hL : W.withInertPrincipalSeries)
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

theorem torsion_from_reference_periods_at_the_coefficient_places : Boston.Inertial.{u,u} :=
  torsion_from_inert_subquotients_on_one_spectrum W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL
    ⟨hr.1,hr.2.all (period_laws_of_residues hΦ hP.2.1 hS.inertia)⟩ A S T₀ π₁ g c' a₀ r e M

theorem away_from_reference_periods_at_the_coefficient_places : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_reference_periods_at_the_coefficient_places W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem statements_from_reference_periods_at_the_coefficient_places : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_reference_periods_at_the_coefficient_places W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem witt_from_reference_periods_at_the_coefficient_places : Deformation.FullWittCorollary.{u} :=
  (statements_from_reference_periods_at_the_coefficient_places W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E143
section



/-! # The positive characteristic conclusions from compact-first duality over finite coefficient rings -/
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
    (hL : W.withInertPrincipalSeries)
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

theorem torsion_from_compact_first_duality_over_prime_power_rings : Boston.Inertial.{u,u} :=
  torsion_from_inert_subquotients_on_one_spectrum W E₁.on_cochains L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL
    ⟨hr.1,hr.2.all (period_laws_of_residues hΦ hP.2.1 hS.inertia)⟩ A S T₀ π₁ g c' a₀ r e M

theorem away_from_compact_first_duality_over_prime_power_rings : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_compact_first_duality_over_prime_power_rings W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem statements_from_compact_first_duality_over_prime_power_rings : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_compact_first_duality_over_prime_power_rings W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem witt_from_compact_first_duality_over_prime_power_rings : Deformation.FullWittCorollary.{u} :=
  (statements_from_compact_first_duality_over_prime_power_rings W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E311
section



/-! # Allowing separate local tests on each even pencil -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}


open LinePaths.GeometricLine.Base.GeometricPoint



open PlaceRing.DirectArtin

def EvenWithLocalWitness (s₀ : AllPoints.{u}) (B : RationalTheory.{u}) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenNodalData Q.family.inertiaSystem s₀ B m K ι ht dim ho he

theorem EvenWithLocalWitness.iff {Q : LocalSymbols.{u}} (N : Q.FiniteNorm)
    {s₀ : AllPoints.{u}} :
    EvenWithLocalWitness s₀ B ↔ EvenNodalFamilies Q.family.inertiaSystem s₀ B := by
  unfold EvenWithLocalWitness EvenNodalFamilies
  simp only [WithSeparateMaps.iff N]
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end
end


-- Extended755.E348
section



/-! # The even pencil with rational covariance at zero -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}


open LinePaths.GeometricLine.Base.GeometricPoint



open PlaceRing.DirectArtin
inductive EvenCovariantData (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u}) (B : RationalTheory.{u})
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (C : Betti m K) (U : Circles C (s₀.line K m).pr)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (X : RealLabels.RankedFermat C)
    (hd : Circles.NodalPresentation X U)
    (s : Circles.full_prime_images hω X (Fintype.card ι) U)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ T : EvenCovariant (s₀.line K m) U p,
          let X := T.full.system ((hd.deck hω ho).geometric ho)
          (((hd.deck hω ho).geometric ho).prime X).integral.action.smoothTrace (s₀.line K m).sections hω ∧
          (((hd.deck hω ho).geometric ho).prime X).integral.action.openUnitComparison P B (s₀.line K m).sections hω (Fintype.card ι))
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end
end
