import CoreBatch10850
import CoreBatch10851
import CoreBatch10840
import CoreBatch10847
import Packed743.B0083


-- Extended755.E034
section



/-! # Initial cuspidal pairs using the crystalline solution map -/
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

theorem class_starts_from_the_crystalline_solution_map
    (W : Published.CuspidalData.{u})
    (E₁ : Published.CochainAt W.symbols)
    (U : Published.SmoothCharacterLaws W)
    (iC : Published.PrimeCyclicPolynomials W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K)
    (B₁ : Published.ClassNumbers.{u})
    (Φ : Rational.Logarithm.Change.Shared.Family.{u})
    (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithColmezFontaineMonodromy W.symbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withSupportFromTraces)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.GaloisAttachments Φ.base.rings.periods W.packets.spectrum W.symbols.family)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (π₁ : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddThroughSolutions Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      ∀ s : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u},
      RealCohomology.IntegralPencil.EvenOrdinaryFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all s) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_the_parameter_traces_for_the_cuspidal_blocks W E₁ U iC m₁ B B₁ Φ hΦ hP hS hL hr
    A S T₀ π₁ ⟨g.1,g.2.local_variation⟩ c' a₀ r e M

end BUFM.PositiveBG

end
end


-- Extended755.E044
section



/-! # Initial cuspidal pairs using the ordered local composition series -/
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

theorem class_starts_from_the_ordered_inductions
    (W : Published.CuspidalData.{u})
    (E₁ : Published.CochainAt W.symbols)
    (U : Published.SmoothCharacterLaws W)
    (iC : Published.PrimeCyclicPolynomials W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K)
    (B₁ : Published.ClassNumbers.{u})
    (Φ : Rational.Logarithm.Change.Shared.Family.{u})
    (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithColmezFontaineMonodromy W.symbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withOrderedInductions)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.GaloisAttachments Φ.base.rings.periods W.packets.spectrum W.symbols.family)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (π₁ : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddThroughSolutions Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      ∀ s : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u},
      RealCohomology.IntegralPencil.EvenOrdinaryFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all s) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_the_crystalline_solution_map W E₁ U iC m₁ B B₁ Φ hΦ hP hS hL.traces hr
    A S T₀ π₁ g c' a₀ r e M

end BUFM.PositiveBG

end
end


-- Extended755.E064
section



/-! # The initial cusps from smooth twists of discrete blocks -/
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

theorem class_starts_from_the_fixed_parabolics_and_the_discrete_twist_formula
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
      CharacterPair.OddThroughSolutions Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      ∀ s : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u},
      RealCohomology.IntegralPencil.EvenOrdinaryFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all s) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_the_ordered_inductions W E₁ (U.laws_of_fixed_parabolics hL) iC m₁ B B₁ Φ hΦ hP hS hL.ordered hr
    A S T₀ π₁ g c' a₀ r e M

end BUFM.PositiveBG

end
end


-- Extended755.E072
section



/-! # The initial pair using the original pencil at infinity -/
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

theorem class_starts_from_the_boundary_on_the_original_pencil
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
      RealCohomology.IntegralPencil.EvenOrdinaryFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all s) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_the_fixed_parabolics_and_the_discrete_twist_formula W E₁ U iC m₁ B B₁ Φ hΦ hP hS hL hr
    A S T₀ π₁ ⟨g.1,CharacterPair.OddThroughBoundary.solution g.2⟩ c' a₀ r e M

end BUFM.PositiveBG

end
end


-- Extended755.E035
section



/-! # Joint conclusions using the crystalline solution map -/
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
    (U : Published.SmoothCharacterLaws W)
    (iC : Published.PrimeCyclicPolynomials W.packets) (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K)
    (B₁ : Published.ClassNumbers.{u})
    (hZ : PlaceRing.ComplexGeometricLemma.{u})
    (Φ : Rational.Logarithm.Change.Shared.Family.{u}) (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithColmezFontaineMonodromy W.symbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withSupportFromTraces)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.GaloisAttachments Φ.base.rings.periods W.packets.spectrum W.symbols.family)

variable (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (π₁ : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddThroughSolutions Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      ∀ s : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u},
      RealCohomology.IntegralPencil.EvenOrdinaryFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all s) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include B₁ E₁ L T iC m₁ A S T₀ hS π₁ g B c' a₀ r hΦ e M hZ U hP hL hr

theorem torsion_from_the_crystalline_solution_map : Boston.Inertial.{u,u} :=
  torsion_from_the_parameter_traces_for_the_cuspidal_blocks W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ ⟨g.1,g.2.local_variation⟩ c' a₀ r e M

theorem away_from_the_crystalline_solution_map : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_the_crystalline_solution_map W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem statements_from_the_crystalline_solution_map : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_the_crystalline_solution_map W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem witt_from_the_crystalline_solution_map : Deformation.FullWittCorollary.{u} :=
  (statements_from_the_crystalline_solution_map W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E045
section



/-! # Joint conclusions using the ordered local composition series -/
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
    (U : Published.SmoothCharacterLaws W)
    (iC : Published.PrimeCyclicPolynomials W.packets) (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K)
    (B₁ : Published.ClassNumbers.{u})
    (hZ : PlaceRing.ComplexGeometricLemma.{u})
    (Φ : Rational.Logarithm.Change.Shared.Family.{u}) (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithColmezFontaineMonodromy W.symbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withOrderedInductions)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.GaloisAttachments Φ.base.rings.periods W.packets.spectrum W.symbols.family)

variable (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (π₁ : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddThroughSolutions Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      ∀ s : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u},
      RealCohomology.IntegralPencil.EvenOrdinaryFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all s) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include B₁ E₁ L T iC m₁ A S T₀ hS π₁ g B c' a₀ r hΦ e M hZ U hP hL hr

theorem torsion_from_the_ordered_inductions : Boston.Inertial.{u,u} :=
  torsion_from_the_crystalline_solution_map W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL.traces hr
    A S T₀ π₁ g c' a₀ r e M

theorem away_from_the_ordered_inductions : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_the_ordered_inductions W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem statements_from_the_ordered_inductions : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_the_ordered_inductions W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem witt_from_the_ordered_inductions : Deformation.FullWittCorollary.{u} :=
  (statements_from_the_ordered_inductions W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E065
section



/-! # The conclusions from one common parabolic and the discrete twist formula -/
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
      CharacterPair.OddThroughSolutions Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      ∀ s : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u},
      RealCohomology.IntegralPencil.EvenOrdinaryFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all s) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include B₁ E₁ L T iC m₁ A S T₀ hS π₁ g B c' a₀ r hΦ e M hZ U hP hL hr

theorem torsion_from_the_fixed_parabolics_and_the_discrete_twist_formula : Boston.Inertial.{u,u} :=
  torsion_from_the_ordered_inductions W E₁ L T (U.laws_of_fixed_parabolics hL) iC m₁ B B₁ hZ Φ hΦ hP hS hL.ordered hr
    A S T₀ π₁ g c' a₀ r e M

theorem away_from_the_fixed_parabolics_and_the_discrete_twist_formula : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_the_fixed_parabolics_and_the_discrete_twist_formula W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem statements_from_the_fixed_parabolics_and_the_discrete_twist_formula : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_the_fixed_parabolics_and_the_discrete_twist_formula W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem witt_from_the_fixed_parabolics_and_the_discrete_twist_formula : Deformation.FullWittCorollary.{u} :=
  (statements_from_the_fixed_parabolics_and_the_discrete_twist_formula W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E073
section



/-! # The joint consequences of the comparison on the original pencil -/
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
      RealCohomology.IntegralPencil.EvenOrdinaryFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all s) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include B₁ E₁ L T iC m₁ A S T₀ hS π₁ g B c' a₀ r hΦ e M hZ U hP hL hr

theorem torsion_from_the_boundary_on_the_original_pencil : Boston.Inertial.{u,u} :=
  torsion_from_the_fixed_parabolics_and_the_discrete_twist_formula W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ ⟨g.1,CharacterPair.OddThroughBoundary.solution g.2⟩ c' a₀ r e M

theorem away_from_the_boundary_on_the_original_pencil : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_the_boundary_on_the_original_pencil W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem statements_from_the_boundary_on_the_original_pencil : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_the_boundary_on_the_original_pencil W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem witt_from_the_boundary_on_the_original_pencil : Deformation.FullWittCorollary.{u} :=
  (statements_from_the_boundary_on_the_original_pencil W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E052
section



/-! # Initial cusps with the twist formula on discrete parameters -/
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

theorem class_starts_from_the_twists_of_the_discrete_parameters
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
    (hL : W.withDiscreteTwists)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.GaloisAttachments Φ.base.rings.periods W.packets.spectrum W.symbols.family)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (π₁ : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddThroughSolutions Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      ∀ s : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u},
      RealCohomology.IntegralPencil.EvenOrdinaryFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all s) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_the_ordered_inductions W E₁ (U.laws hL) iC m₁ B B₁ Φ hΦ hP hS hL.ordered hr
    A S T₀ π₁ g c' a₀ r e M

end BUFM.PositiveBG

end
end


-- Extended755.E053
section



/-! # The joint conclusions with twists tested on the discrete parameters -/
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
    (hL : W.withDiscreteTwists)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.GaloisAttachments Φ.base.rings.periods W.packets.spectrum W.symbols.family)

variable (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (π₁ : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddThroughSolutions Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      ∀ s : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u},
      RealCohomology.IntegralPencil.EvenOrdinaryFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all s) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include B₁ E₁ L T iC m₁ A S T₀ hS π₁ g B c' a₀ r hΦ e M hZ U hP hL hr

theorem torsion_from_the_twists_of_the_discrete_parameters : Boston.Inertial.{u,u} :=
  torsion_from_the_ordered_inductions W E₁ L T (U.laws hL) iC m₁ B B₁ hZ Φ hΦ hP hS hL.ordered hr
    A S T₀ π₁ g c' a₀ r e M

theorem away_from_the_twists_of_the_discrete_parameters : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_the_twists_of_the_discrete_parameters W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem statements_from_the_twists_of_the_discrete_parameters : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_the_twists_of_the_discrete_parameters W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem witt_from_the_twists_of_the_discrete_parameters : Deformation.FullWittCorollary.{u} :=
  (statements_from_the_twists_of_the_discrete_parameters W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E082
section


/-! # Geometric images at the primes of the real order -/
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

namespace Circles
open RealOrder RealOrder.ReductionMap
variable {U : Circles C π} (T : U.AtPrime p) [CharZero K]
  (hω : IsPrimitiveRoot ω m) (X : RealLabels.RankedFermat C) (n : ℕ)


open RealOrder.ReductionMap.Residual



variable {X hω n}


/-- Only the prime images are used from the monodromy computation
for the real summand. -/
def full_prime_images (hω : IsPrimitiveRoot ω m) (X : RealLabels.RankedFermat C)
    (n : ℕ) (U : Circles C π) : Prop :=
  ∀ s : Stable hω X n U,
    ∀ J : Ideal (real m ω X.j), J.IsMaximal → J ≠ ⊥ → Finite ((real m ω X.j) ⧸ J) →
      ∀ l, Nat.Prime l → 2 < l → ¬ l ∣ m → CharP ((real m ω X.j) ⧸ J) l →
        LatticeAction.onto J C.Q s

theorem NodalPresentation.deck (h : NodalPresentation X U) (hω : IsPrimitiveRoot ω m)
    (ho : Odd m) : DeckPresentation X U := (h.integral hω ho).1

theorem NodalPresentation.single
    (h : NodalPresentation X U)
    (ho : Odd m) (he : Even n) (hd : n+2 < m) (hi : full_prime_images hω X n U) :
    SingleTurn hω X n U := by
  obtain ⟨D,H⟩ := h.integral hω ho
  exact fun s ↦ ⟨D.at_one_of_orbit s ho he hd H,hi s⟩

end Circles
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Extended755.E083
section



/-! # The local computation on the even pencil before taking the real summand -/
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



inductive EvenNodalData (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u}) (B : RationalTheory.{u})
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
      ∃ T : EvenCovers (s₀.line K m) U p,
          let X := T.full.system ((hd.deck hω ho).geometric ho)
          (((hd.deck hω ho).geometric ho).prime X).integral.action.smoothTrace (s₀.line K m).sections hω ∧
          (((hd.deck hω ho).geometric ho).prime X).integral.action.openUnitComparison P B (s₀.line K m).sections hω (Fintype.card ι))

def EvenNodalFamilies (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u}) (B : RationalTheory.{u}) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      EvenNodalData P s₀ B m K ι ht dim ho he

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end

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




theorem EvenNodalFamilies.ordinary {P : ReciprocitySystem.{u}}
    {s₀ : AllPoints.{u}} (h : EvenNodalFamilies P s₀ B) :
    EvenOrdinaryFamilies P s₀ B := by
  intro m _ K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨C,U,hω,X,D,i,T⟩ := h hm hn he hr ht dim ho
  exact .sheaves C U hω X (D.deck hω ho) (D.single ho he dim i) T

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end
