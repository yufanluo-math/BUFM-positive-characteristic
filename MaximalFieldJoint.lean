import CoreBatch19161
import CoreBatch10519
import CoreBatch10507





/-! # The Galois group defined by ramification indices -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12500000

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
    (Λ : LocalLanglands.Family d.every.theorems.fields.allFields.family.weilSystem) (Z : ArchAtPlace.Characters.{u}) (E₁ : Published.ResidueArithmetic d)
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.ArithmeticLaws)
    (iC : CyclicForms.scalarRestriction Z) (m₁ : CyclicForms.MatrixIndependence.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassNormLaw d.every.theorems.fields.allFields K)
    (H : FundamentalSequence)

variable (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.UnramifiedPeriods d.every (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp BUFM.Sen.Concrete.criterion).inertia (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp BUFM.Sen.Concrete.criterion) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)))
    (hL : Published.CuspidalModel.RestrictedTransfer (arithmetic_of_norm_classes d.every (E₁.kernels.framed (LocalWD.Infinity.Global.NormClasses.allQuotients B)).full.full.expand (LocalWD.Infinity.Global.NormClasses.allQuotients B)).2 (Published.withFiniteData d.every.theorems.fields Λ.forward.systems.flags (Z.system.embeddings.extend.theory.classes U.proper.simple.scalar.spectral.laws.full.full.full.full.unitary.promote.promote).forms.realizations).core ((Z.system.embeddings.extend.theory.classes U.proper.simple.scalar.spectral.laws.full.full.full.full.unitary.promote.promote).forms.model U.proper.simple.scalar.spectral.laws.full.full.full.full.unitary.promote.promote.rules))
    (hr : LocalWD.Polar.FinitePairs.WDAttachment (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.periods (Published.withFiniteData d.every.theorems.fields Λ.forward.systems.flags (Z.system.embeddings.extend.theory.classes U.proper.simple.scalar.spectral.laws.full.full.full.full.unitary.promote.promote).forms.realizations).core ((Z.system.embeddings.extend.theory.classes U.proper.simple.scalar.spectral.laws.full.full.full.full.unitary.promote.promote).forms.model U.proper.simple.scalar.spectral.laws.full.full.full.full.unitary.promote.promote.rules))

variable (A : Potential.PotentialOnSystem (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris hr)
    (S : Dwork.Binary.Elliptic.Curve.TorsionArithmetic.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (hF : BUFM.Singular.Central.Fourier.ComplexTrace.{u})
    (hD : BUFM.Singular.Central.ClosedTopology.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddSinglePeriods (hF.integral hD.projective) (BUFM.Singular.Central.ProjectiveTopology.topology hD.projective) (Tilt.full (canonicalPeriodRings.{u} (complete_frobenius H)) (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp BUFM.Sen.Concrete.criterion) (fun p _ ↦ BUFM.FixedField.completed p) (Tilt.Division.recover (canonicalSeries.{u} (complete_frobenius H)).tate.envelope.density)) ((hP.tensor (canonicalSeries.{u} (complete_frobenius H)).tate.envelope (inertialComparison (complete_frobenius H) BUFM.Sen.Concrete.criterion (finiteRatios (complete_frobenius H) BUFM.Sen.Concrete.criterion (Gauss.finite_extension.{u} (selected (complete_frobenius H)))))).descent.subobject.projected.full.inputs.filtered.canonical (inertialComparison (complete_frobenius H) BUFM.Sen.Concrete.criterion (finiteRatios (complete_frobenius H) BUFM.Sen.Concrete.criterion (Gauss.finite_extension.{u} (selected (complete_frobenius H)))))).localData.solutions)
    (c' : CyclicForms.scalarDescent Z)
    (a₀ : LargeResidual.WithMaximum.{u})

variable (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOnSystem hr)
    (e : RealCohomology.IntegralPencil.EvenPencilMaps (hF.integral hD.projective) (BUFM.Singular.Central.ProjectiveTopology.topology hD.projective) (Tilt.base (canonicalPeriodRings.{u} (complete_frobenius H)).F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ H hF hD g B c' a₀ r e M U hP hL hr

theorem torsion_from_maximal_field : Primes.GaloisModel.Inertial.{u,u} :=
  Primes.GaloisModel.inertial_iff.mp
    (torsion_from_prime_torsion d Λ Z E₁ L T U iC m₁ B H hP hL hr A S T₀ hF hD g c' a₀ r e M)

theorem away_from_maximal_field : Primes.GaloisModel.FiniteImage.{u,u} :=
  Primes.GaloisModel.away_iff.mp
    (away_from_prime_torsion d Λ Z E₁ L T U iC m₁ B H hP hL hr A S T₀ hF hD g c' a₀ r e M)

theorem separated_torsion_from_maximal_field : Primes.GaloisModel.SeparatedInertial.{u,u} :=
  Primes.GaloisModel.separated_inertial_iff.mp
    (separated_torsion_from_prime_torsion d Λ Z E₁ L T U iC m₁ B H hP hL hr A S T₀ hF hD g c' a₀ r e M)

theorem separated_away_from_maximal_field : Primes.GaloisModel.SeparatedFiniteImage.{u,u} :=
  Primes.GaloisModel.separated_away_iff.mp
    (separated_away_from_prime_torsion d Λ Z E₁ L T U iC m₁ B H hP hL hr A S T₀ hF hD g c' a₀ r e M)

theorem chosen_from_maximal_field : Primes.GaloisModel.Selected.{u,u} :=
  Primes.GaloisModel.selected_iff.mpr
    (torsion_from_maximal_field d Λ Z E₁ L T U iC m₁ B H hP hL hr A S T₀ hF hD g c' a₀ r e M)

theorem separated_chosen_from_maximal_field : Primes.GaloisModel.SeparatedSelected.{u,u} :=
  Primes.GaloisModel.separated_selected_iff.mpr
    (separated_torsion_from_maximal_field d Λ Z E₁ L T U iC m₁ B H hP hL hr A S T₀ hF hD g c' a₀ r e M)

theorem universal_from_maximal_field : Primes.GaloisModel.UniversalWitt.{u} :=
  Primes.GaloisModel.to_field
    (universal_from_prime_torsion d Λ Z E₁ L T U iC m₁ B H hP hL hr A S T₀ hF hD g c' a₀ r e M)



end BUFM.PositiveBG
end
