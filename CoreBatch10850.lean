import Packed743.B0085
import CoreBatch10793
import Packed743.B0005
import CoreBatch10840
import CoreBatch10835
import CoreBatch10775
import Packed743.B0084
import Extended755.E076


-- Extended755.E009
section




/-! # Initial pairs using the same local correspondence for the two order tests -/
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

theorem Published.CuspidalData.sphericalOrder (W : Published.CuspidalData.{u}) :
    PlaceRing.ComplexOrder.{u} :=
  Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.LocalSpace.order_of_bijections
    W.correspondence

theorem class_starts_from_one_forward_local_correspondence
    (W : Published.CuspidalData.{u})
    (E₁ : Published.CochainAt W.symbols)
    (U : Published.SmoothCharacterLaws W)
    (iC : Published.PrimeCyclicChange W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K)
    (B₁ : Published.ClassNumbers.{u})
    (Φ : Rational.Logarithm.Change.Shared.Family.{u})
    (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithColmezFontaineMonodromy W.symbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withLanglandsRows)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.GaloisAttachments Φ.base.rings.periods W.packets.spectrum W.symbols.family)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (π₁ : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddFromLocalVariation Φ)
    (c' : Published.SmoothOrbit W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      ∀ s : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u},
      RealCohomology.IntegralPencil.EvenOrdinaryFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all s) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_the_local_picard_lefschetz_formula W E₁ U iC m₁ B B₁ Φ hΦ hP hS W.sphericalOrder hL hr
    A S T₀ π₁ g c' a₀ r e M

end BUFM.PositiveBG

end
end


-- Extended755.E017
section






/-! # Initial pairs from one descent independently of any norm character -/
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

theorem Published.CuspidalData.change_at_primes (W : Published.CuspidalData.{u})
    (iC : Published.PrimeCyclicPolynomials W.packets) :
    Published.PrimeCyclicChange W.packets :=
  iC.change (fun π v ↦ W.semisimple_at π v)

theorem Published.OrbitWithoutCharacter.smooth (W : Published.CuspidalData.{u})
    (h : Published.OrbitWithoutCharacter W)
    (U : Published.SmoothCharacterLaws W)
    (iC : Published.PrimeCyclicPolynomials W.packets)
    (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K)
    (hL : W.withLanglandsRows) :
    Published.SmoothOrbit W := by
  obtain ⟨B₀,_⟩ := hL.2.2
  exact h.recover hL m₁ (U.parameters W B₀) (W.change_at_primes iC) B

theorem class_starts_from_cyclic_descent_before_the_norm_character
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
    (hL : W.withLanglandsRows)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.GaloisAttachments Φ.base.rings.periods W.packets.spectrum W.symbols.family)
    (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u})
    (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (π₁ : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddFromLocalVariation Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      ∀ s : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u},
      RealCohomology.IntegralPencil.EvenOrdinaryFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all s) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_one_forward_local_correspondence W E₁ U (W.change_at_primes iC)
    m₁ B B₁ Φ hΦ hP hS hL hr A S T₀ π₁ g
    (Published.OrbitWithoutCharacter.smooth W c' U iC m₁ B hL) a₀ r e M

end BUFM.PositiveBG

end
end


-- Extended755.E024
section



/-! # The inducing lists for the initial pairs from a single local correspondence -/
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

theorem class_starts_from_the_parameter_traces_for_the_cuspidal_blocks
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
      CharacterPair.OddFromLocalVariation Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      ∀ s : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u},
      RealCohomology.IntegralPencil.EvenOrdinaryFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all s) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u}) :
    ClassStartsOnOneSpectrum.{u} :=
  class_starts_from_cyclic_descent_before_the_norm_character W E₁ U iC m₁ B B₁ Φ hΦ hP hS hL.rows hr
    A S T₀ π₁ g c' a₀ r e M

end BUFM.PositiveBG

end
end


-- Extended755.E010
section



/-! # Arithmetic consequences with spherical permutation invariance proved internally -/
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
    (iC : Published.PrimeCyclicChange W.packets) (m₁ : LocalWD.SatakeChoice.Independence W.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem W.symbols K)
    (B₁ : Published.ClassNumbers.{u})
    (hZ : PlaceRing.ComplexGeometricLemma.{u})
    (Φ : Rational.Logarithm.Change.Shared.Family.{u}) (hΦ : Φ.base.FrobeniusLaws)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithColmezFontaineMonodromy W.symbols Φ)
    (hS : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hL : W.withLanglandsRows)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.GaloisAttachments Φ.base.rings.periods W.packets.spectrum W.symbols.family)

variable (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (π₁ : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddFromLocalVariation Φ)
    (c' : Published.SmoothOrbit W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      ∀ s : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u},
      RealCohomology.IntegralPencil.EvenOrdinaryFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all s) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include B₁ E₁ L T iC m₁ A S T₀ hS π₁ g B c' a₀ r hΦ e M hZ U hP hL hr

theorem torsion_from_one_forward_local_correspondence : Boston.Inertial.{u,u} :=
  torsion_from_the_local_picard_lefschetz_formula W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS W.sphericalOrder hL hr
    A S T₀ π₁ g c' a₀ r e M

theorem away_from_one_forward_local_correspondence : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_one_forward_local_correspondence W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem statements_from_one_forward_local_correspondence : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_one_forward_local_correspondence W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem witt_from_one_forward_local_correspondence : Deformation.FullWittCorollary.{u} :=
  (statements_from_one_forward_local_correspondence W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E018
section



/-! # Joint statements with the norm characters recovered by strong multiplicity one -/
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
    (hL : W.withLanglandsRows)
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.GaloisAttachments Φ.base.rings.periods W.packets.spectrum W.symbols.family)

variable (A : ∀ h : Rational.Valid Φ.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} Φ.base.rings.cris h) W.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (π₁ : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddFromLocalVariation Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      ∀ s : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u},
      RealCohomology.IntegralPencil.EvenOrdinaryFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all s) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include B₁ E₁ L T iC m₁ A S T₀ hS π₁ g B c' a₀ r hΦ e M hZ U hP hL hr

theorem torsion_from_cyclic_descent_before_the_norm_character : Boston.Inertial.{u,u} :=
  torsion_from_one_forward_local_correspondence W E₁ L T U (W.change_at_primes iC)
    m₁ B B₁ hZ Φ hΦ hP hS hL hr A S T₀ π₁ g
    (Published.OrbitWithoutCharacter.smooth W c' U iC m₁ B hL) a₀ r e M

theorem away_from_cyclic_descent_before_the_norm_character : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_cyclic_descent_before_the_norm_character W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem statements_from_cyclic_descent_before_the_norm_character : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_cyclic_descent_before_the_norm_character W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem witt_from_cyclic_descent_before_the_norm_character : Deformation.FullWittCorollary.{u} :=
  (statements_from_cyclic_descent_before_the_norm_character W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E025
section



/-! # Joint conclusions using the Weil traces for cuspidal support -/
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
      CharacterPair.OddFromLocalVariation Φ)
    (c' : Published.OrbitWithoutCharacter W)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOverAllRoots W.packets.spectrum W.symbols.family)
    (e : ∀ h : Rational.Valid Φ.base.rings.cris,
      ∀ s : LinePaths.GeometricLine.Base.GeometricPoint.AffineSites.{u},
      RealCohomology.IntegralPencil.EvenOrdinaryFamilies W.symbols.family.inertiaSystem
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all s) (Rational.theory.{u} Φ.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include B₁ E₁ L T iC m₁ A S T₀ hS π₁ g B c' a₀ r hΦ e M hZ U hP hL hr

theorem torsion_from_the_parameter_traces_for_the_cuspidal_blocks : Boston.Inertial.{u,u} :=
  torsion_from_cyclic_descent_before_the_norm_character W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL.rows hr
    A S T₀ π₁ g c' a₀ r e M

theorem away_from_the_parameter_traces_for_the_cuspidal_blocks : Boston.FiniteImage.{u,u} :=
  Boston.Inertial.away (torsion_from_the_parameter_traces_for_the_cuspidal_blocks W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem statements_from_the_parameter_traces_for_the_cuspidal_blocks : Boston.FullResults.{u} :=
  Boston.Inertial.all_results (torsion_from_the_parameter_traces_for_the_cuspidal_blocks W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M)

theorem witt_from_the_parameter_traces_for_the_cuspidal_blocks : Deformation.FullWittCorollary.{u} :=
  (statements_from_the_parameter_traces_for_the_cuspidal_blocks W E₁ L T U iC m₁ B B₁ hZ Φ hΦ hP hS hL hr
    A S T₀ π₁ g c' a₀ r e M).deformation.full_corollary
end BUFM.PositiveBG

end
end


-- Extended755.E077
section



/-! # The action on the nodal chart normalized at the middle coordinate -/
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

namespace IntegralPencil.Circles
open RealOrder RealOrder.ReductionMap
open Dwork.Fermat
namespace Nodal
variable {m : ℕ} [NeZero m] {ι O E : Type u} [Fintype ι] [Field O] [Field E]
    {s : ι → ZMod m} (e : Fin m ≃ Slots s)

/-- A permutation of the projective coordinates identifies the two
product-one groups before dividing by the scalar diagonal. -/
def relabel : symmetry s O →* diagonals m O where
  toFun g := ⟨fun i ↦ g.val (e i),by
    change ∏ i : Fin m, g.val (e i) = 1
    exact (Equiv.prod_comp e g.val).trans g.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem onto : Function.Surjective (relabel (O:=O) e) := by
  intro g
  have h : ∏ i : Slots s, g.val (e.symm i) = 1 :=
    (Equiv.prod_comp e.symm g.val).trans g.property
  refine ⟨⟨fun i ↦ g.val (e.symm i),h⟩,Subtype.ext ?_⟩
  funext i
  exact congrArg g.val (e.symm_apply_apply i)

end Nodal
end IntegralPencil.Circles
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

namespace IntegralPencil.Circles
open RealOrder RealOrder.ReductionMap
open Dwork.Fermat
namespace Nodal
variable {m : ℕ} [NeZero m] {ι O E : Type u} [Fintype ι] [Field O] [Field E]
    {s : ι → ZMod m} (e : Fin m ≃ Slots s)


def reverseSlots : Equiv.Perm (Slots s) :=
  (e.symm.trans Fin.revPerm).trans e

omit [NeZero m] [Fintype ι] in
theorem reverse_on (i : Fin m) :
    reverseSlots e (e i) = e i.rev := by
  change e (e.symm (e i)).rev = _
  rw [Equiv.symm_apply_apply]

omit [Fintype ι] in
theorem reversed_center (ho : Odd m) :
    reverseSlots e (e (Mirror.center m)) = e (Mirror.center m) := by
  rw [reverse_on]
  apply congrArg e
  ext
  rcases ho with ⟨d,hd⟩
  simp only [Fin.val_rev,Mirror.center]
  omega

def reverseNode (ho : Odd m) (x : ChartPoints (e (Mirror.center m)) E) :
    ChartPoints (e (Mirror.center m)) E := by
  let y := x.val ∘ reverseSlots e
  have h : y (e (Mirror.center m)) = 1 := by
    rw [show y _ = x.val (reverseSlots e (e (Mirror.center m))) from rfl,reversed_center e ho]
    exact x.property.2
  have hn : y ≠ 0 := fun hz ↦ one_ne_zero (h.symm.trans (congrFun hz _))
  refine ⟨y,(critical_iff_powers hn).mpr ?_,h⟩
  intro i
  exact (critical_power x.property.1 (reverseSlots e i)).trans (Equiv.prod_comp (reverseSlots e) x.val).symm

def reversePermutation (ho : Odd m) : Equiv.Perm (ChartPoints (e (Mirror.center m)) E) :=
  Equiv.ofBijective (reverseNode e ho) (Function.Involutive.bijective (by
    intro x
    apply Subtype.ext
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    change x.val (reverseSlots e (reverseSlots e (e i))) = _
    rw [reverse_on,reverse_on,Fin.rev_rev]))

end Nodal
end IntegralPencil.Circles
end BUFM.PositiveBG.RealCohomology

end
end


-- Extended755.E078
section


/-! # The signed action of reversal in the Picard–Lefschetz formula -/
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

namespace IntegralPencil.Circles
open RealOrder RealOrder.ReductionMap
open Dwork.Fermat
namespace Nodal
variable {m : ℕ} [NeZero m] {ι O E : Type u} [Fintype ι] [Field O] [Field E]
    {s : ι → ZMod m} (e : Fin m ≃ Slots s)

variable {I V : Type u} [Fintype I] [AddCommGroup V] [Module E V]
    {B : LinearMap.BilinForm E V} {T R : End E V}

/-- A permutation of the nodes may reverse the orientations of some
cycles. Its action still commutes with the variation operator. -/
theorem signed_permutation (p : Equiv.Perm I) (d : I → V) (ε : E)
    (hb : ∀ x y, B (R x) (R y) = B x y)
    (hd : ∀ i, R (d i) = d (p i) ∨ R (d i) = -d (p i))
    (hf : ∀ v, T v = v + Diamond.variation B ε d v) :
    Commute T R := by
  apply LinearMap.ext
  intro x
  change T (R x) = R (T x)
  rw [hf,hf,map_add,add_right_inj]
  unfold Diamond.variation
  rw [map_sum]
  let F := fun i ↦ (ε * B (R x) (d i)) • d i
  refine (Equiv.sum_comp p F).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  change (ε * B (R x) (d (p i))) • d (p i) = _
  rw [map_smul,← hb x]
  rcases hd i with he|he
  · rw [he]
  · rw [he,map_neg,mul_neg,neg_smul,smul_neg,neg_neg]

end Nodal
end IntegralPencil.Circles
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

namespace IntegralPencil.Circles
open RealOrder RealOrder.ReductionMap
open Dwork.Fermat
namespace Nodal
variable {m : ℕ} [NeZero m] {ι O E : Type u} [Fintype ι] [Field O] [Field E]
    {s : ι → ZMod m} (e : Fin m ≃ Slots s)

variable {V : Type u} [AddCommGroup V] [Module E V]
    {B : LinearMap.BilinForm E V} {T R : End E V}
    {ρ : symmetry s O →* End E V} {f : O →+* E}

/-- The geometric variation on the whole even pencil. The chart is
normalized at the middle coordinate, which reversal fixes. The two
changes of orientation may depend on the point and on the symmetry. -/
def WithReversal (f : O →+* E) (B : LinearMap.BilinForm E V)
    (ρ : symmetry s O →* End E V) (R T : End E V) : Prop :=
  OrdinaryChart (e (Mirror.center m)) E →
  ∀ [Fintype (ChartPoints (e (Mirror.center m)) E)],
    ∃ (d : ChartPoints (e (Mirror.center m)) E → V) (ε : E), (ε = 1 ∨ ε = -1) ∧
      (∀ x y, x ≠ y → B (d x) (d y) = 0) ∧
      (∀ (g : symmetry s O) (x y : ChartPoints (e (Mirror.center m)) E),
        (∀ j, y.val j * nodeCoordinate f (g.val j) =
          x.val j * nodeCoordinate f (g.val (e (Mirror.center m)))) →
        ρ g (d x) = d y ∨ ρ g (d x) = -d y) ∧
      (∀ x y : ChartPoints (e (Mirror.center m)) E, (∀ i : Fin m, y.val (e i) = x.val (e i.rev)) →
        R (d x) = d y ∨ R (d x) = -d y) ∧
      ∀ v, T v = v + Diamond.variation B ε d v

variable {e}
theorem WithReversal.diagonal (h : WithReversal e f B ρ R T) :
    GeometricVariation f (e (Mirror.center m)) B ρ T := by
  intro ho _
  obtain ⟨d,ε,hε,hd,ha,_,hv⟩ := h ho
  exact ⟨d,ε,hε,hd,ha,hv⟩

theorem WithReversal.reversal [CharZero E] {ζ : O} (hζ : IsPrimitiveRoot ζ m)
    (hs : Function.Injective s) (ho : Odd m) (h : WithReversal e f B ρ R T)
    (hp : ∀ x y, B (R x) (R y) = B x y) : Commute T R := by
  let i := e (Mirror.center m)
  letI : Fintype (ChartPoints i E) := Fintype.ofEquiv _ (chartEquiv hζ f.injective i)
  obtain ⟨d,ε,_,_,_,hr,hv⟩ := h (ordinary_chart hζ f.injective hs i)
  refine signed_permutation (reversePermutation e ho) d ε hp (fun x ↦ hr x _ ?_) hv
  intro j
  change x.val (reverseSlots e (e j)) = _
  rw [reverse_on]

end Nodal
end IntegralPencil.Circles
end BUFM.PositiveBG.RealCohomology

end
end


-- Extended755.E079
section


/-! # Reindexing the diagonal orbit on the whole cohomology -/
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

namespace IntegralPencil.Circles
open RealOrder RealOrder.ReductionMap
open Dwork.Fermat
namespace Nodal
variable {m : ℕ} [NeZero m] {ι O E : Type u} [Fintype ι] [Field O] [Field E]
    {s : ι → ZMod m} (e : Fin m ≃ Slots s)


/-- The common fixed generator and its orbit after relabelling. -/
theorem one_orbit {V : Type u} [AddCommGroup V] [Module E V]
    {ρ : diagonals m O →* End E V} {T : End E V}
    (h : Diamond.OneOrbit (ρ.comp (relabel e)) T) : Diamond.OneOrbit ρ T := by
  obtain ⟨v,hv,hr⟩ := h
  refine ⟨v,hv,hr.trans (Submodule.span_mono ?_)⟩
  rintro _ ⟨g,rfl⟩
  exact ⟨relabel e g,rfl⟩

abbrev full (m : ℕ) : ULift.{u} (ZMod m) → ZMod m := ULift.down

omit [NeZero m] in
theorem full_injective (m : ℕ) : Function.Injective (full.{u} m) :=
  fun _ _ h ↦ ULift.ext _ _ h

def coordinates (m : ℕ) [NeZero m] : Fin m ≃ Slots (full.{u} m) :=
  (Fintype.equivFinOfCardEq (slot_count (full_injective m))).symm

end Nodal
end IntegralPencil.Circles
end BUFM.PositiveBG.RealCohomology

end
end


-- Extended755.E080
section




/-! # Pairing, the two symmetry identities and the orbit after reversal -/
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

namespace IntegralPencil.Circles
open RealOrder RealOrder.ReductionMap
open Dwork.Fermat
namespace Nodal
variable {m : ℕ} [NeZero m] {ι O E : Type u} [Fintype ι] [Field O] [Field E]
    {s : ι → ZMod m} (e : Fin m ≃ Slots s)

variable {V : Type u} [AddCommGroup V] [Module E V]
    {B : LinearMap.BilinForm E V} {T R : End E V}
    {ρ : diagonals m O →* End E V} {f : O →+* E}
variable {e}
theorem WithReversal.consequences [CharZero E] {ζ : O}
    (h : WithReversal e f B (ρ.comp (relabel e)) R T)
    (hζ : IsPrimitiveRoot ζ m) (hs : Function.Injective s) (ho : Odd m)
    (hB : ∀ x y, B x y = -B y x)
    (hb : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    (hr : ∀ x y, B (R x) (R y) = B x y) :
    Commute T R ∧ (∀ g, Commute T (ρ g)) ∧
    (∀ x y, B (T x) (T y) = B x y) ∧ Diamond.OneOrbit ρ T := by
  have ht := h.diagonal.labelled hζ f.injective hs
  refine ⟨h.reversal hζ hs ho hr,?_,ht.pairing hB,
    one_orbit e (ht.orbit hB (pullNode_onto hs _))⟩
  intro g
  obtain ⟨j,rfl⟩ := onto e g
  exact ht.natural (fun i ↦ hb (relabel e i)) j

end Nodal
end IntegralPencil.Circles
end BUFM.PositiveBG.RealCohomology

end
end


-- Extended755.E081
section




/-! # Descent of the geometric identities on the even pencil to the integral matrices -/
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


open Based Nodal

/-- The integral deck action with the nodal formula on the *full*
middle cohomology, before applying any character projector. -/
structure NodalPresentation (X : RealLabels.RankedFermat C) (U : Circles C π) : Prop where
  dense : generates U.etale
  symmetry : DiagonalSymmetry X
  conjugation : ∃ z, orbit X U z
  variation : WithReversal (Nodal.coordinates m) (std.symm.toRingHom.comp X.j)
    (Diamond.extendedCup Cplx.{u} C.Q.val)
    ((linear (C.stalk Cplx.{u}).ρ).comp (Nodal.relabel (Nodal.coordinates m)))
    (Diamond.extendedMap Cplx.{u} C.J) (complex_turn U)


end Circles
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

namespace Circles
open RealOrder RealOrder.ReductionMap
variable {U : Circles C π} (T : U.AtPrime p) [CharZero K]
  (hω : IsPrimitiveRoot ω m) (X : RealLabels.RankedFermat C) (n : ℕ)


open RealOrder.ReductionMap.Residual



variable {X hω n}

set_option maxHeartbeats 900000 in
theorem NodalPresentation.integral
    (h : NodalPresentation X U) (hω : IsPrimitiveRoot ω m) (ho : Odd m) :
    DeckPresentation X U ∧ Diamond.OneOrbit (linear (C.stalk Cplx.{u}).ρ) (complex_turn U) := by
  have H := h.variation.consequences hω (Nodal.full_injective m) ho
    (Diamond.extendedCup_skew (K:=Cplx.{u}) C.skew)
    (fun g ↦ (Diamond.extended_pairing_iff (J:=C.Q.val) (A:=C.a g) Cplx.{u}).mpr (C.cup g))
    ((Diamond.extended_pairing_iff (J:=C.Q.val) (A:=C.J) Cplx.{u}).mpr C.perm)
  refine ⟨⟨h.dense,h.symmetry,h.conjugation,?_,?_,?_⟩,H.2.2.2⟩
  · exact Diamond.commute_integral (C:=(U.betti 0).val) (A:=C.J) (K:=Cplx.{u}) H.1
  · exact fun g ↦ Diamond.commute_integral (C:=(U.betti 0).val) (A:=C.a g) (K:=Cplx.{u}) (H.2.1 g)
  · exact (Diamond.extended_pairing_iff (J:=C.Q.val) (A:=(U.betti 0).val) Cplx.{u}).mp H.2.2.1

end Circles
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end
