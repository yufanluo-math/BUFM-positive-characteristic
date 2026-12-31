import OrdinaryCrystallineBasis
import SenOverInertia
import CoreBatch19113
import CoreBatch16183
import CoreBatch10822
import AmbientDimension

/-! # Full crystalline dimension for subobjects of ordinary lattices -/


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 4500
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 560000
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
attribute [local instance] cpBase

open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt

attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

open BUFM.Periods.GhostLifts

namespace Fontaine
open BUFM.Periods

attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image
open BUFM.Periods.FiniteFiltration


attribute [local instance] crystallineAlg


namespace Ordinary
open BUFM.PositiveBG.Signed.LocalBound

open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open Tilt.InertialTensors

theorem sen : RationalSen.tensorCriterion :=
  RationalSen.criterion_iff.mp BUFM.Sen.Concrete.criterion

theorem canonical_input (M : Frobenii) : Tilt.input (packageOf.{u} M) :=
  Tilt.Division.recover (realized.{u} M).tate.envelope.density

theorem tensors (M : Frobenii) : Tilt.InertialTensors.injection (packageOf.{u} M) := by
  have h := canonical_input.{u} M
  have r := finite_to_ratios (packageOf.{u} M) sen h (Fontaine.integral M)
    (fun _ _ ↦ RingHom.ext fun a ↦ Fontaine.restrict_eq M a) (Gauss.finite_extension M)
  intro p hp L hL
  exact from_algebraic (packageOf.{u} M) sen h (Fontaine.integral M p)
    (RingHom.ext fun a ↦ Fontaine.restrict_eq M a) r L

theorem base_laws (M : Frobenii) : (Tilt.base (family M)).rings.BaseLaws := by
  let C := packageOf.{0} M
  let h : Tilt.input C := canonical_input M
  let R := Tilt.full C sen BUFM.FixedField.completed h
  have hr : Shared.ResidueTests R.family :=
    ⟨Tilt.prime_residues C sen BUFM.FixedField.completed h,R.same_period,BUFM.FixedField.completed⟩
  have ht := (realized.{0} M).tate.envelope
  have hl := Tilt.frobenius_laws C.F (ht.laws (tensors.{0} M).fractions_at)
  exact (common_crystalline_laws hr sen.inertia hl).base

theorem model_valid (M : Frobenii) : Valid (period_model M) :=
  OverUnramified.Formulas.valid (B:=period_model M) (fun p _ ↦ (base_laws M).crystalline p)

theorem tower_exists (M : Frobenii) (p : ℕ) [Fact p.Prime] :
    Nonempty (FilteredAmbient.{u}
        ((Tilt.base (family M)).rings.periods.log p) ((Tilt.base (family M)).rings.t p)) := by
  let C := packageOf.{u} M
  exact ⟨(C.atPrime p).realization ((C.atPrime p).comparison
    (Tilt.expansions C (canonical_input M) p)).choose⟩

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end



set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 4500
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 560000
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
attribute [local instance] cpBase

open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt

attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

open BUFM.Periods.GhostLifts

namespace Fontaine
open BUFM.Periods

attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image
open BUFM.Periods.FiniteFiltration


attribute [local instance] crystallineAlg


namespace Ordinary
open BUFM.PositiveBG.Signed.LocalBound

open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
attribute [local instance] structureMap
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
  (d : Position v) {M : Frobenii}

variable {I : Type v} [Fintype I] [DecidableEq I] {r : decomp v.w → Matrix I I ℚ_[p]}
  {W : Type u} [AddCommGroup W] [Module ℚ_[p] W]
  {E : Type w} [AddCommGroup E] [Module ℚ_[p] E]

theorem completed_dimension (M : Frobenii)
    [FiniteDimensional ℚ_[p] W] (b : decomp v.w → W →ₗ[ℚ_[p]] W)
    (f : W →ₗ[ℚ_[p]] (I → E)) (hi : Function.Injective f)
    (hc : ∀ g x i, f (b g x) i = ∑ l, r g i l • f x l)
    {T : Matrix I I (Bcris p)} (ht : IsUnit T)
    (hp : ∀ g, (r g).map (algebraMap ℚ_[p] (Bcris p)) *
      T.map (actB (d.lift g)).toRingHom = T) :
    Completion.fullDimension (period_model M p) d (fun σ ↦ b (d.C.onto v.above σ)) := by
  have h := model_valid M p
  obtain ⟨P⟩ := tower_exists.{u} M p
  exact (Completion.fullDimension_iff (period_model M p) d h b).mpr
    (dimension_at d h P sen.inertia (BUFM.FixedField.completed p) b f hi hc (T:=T) ht hp)

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end



set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 4500
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 560000
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
attribute [local instance] cpBase

open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt

attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

open BUFM.Periods.GhostLifts

namespace Fontaine
open BUFM.Periods

attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image
open BUFM.Periods.FiniteFiltration


attribute [local instance] crystallineAlg


namespace Ordinary
open BUFM.PositiveBG.Signed.LocalBound

open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
attribute [local instance] structureMap
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
  (d : Position v) {M : Frobenii}
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {ρ : decomp v.w → Matrix ι ι ℚ_[p]} {n : ι → ℕ}
  {t₀ u₀ : ι → (Bcris p)ˣ} {a : ι → ℤ_[p]ˣ}
  {W : Type u} [AddCommGroup W] [Module ℚ_[p] W]
  {E : Type w} [AddCommGroup E] [Module ℚ_[p] E]


theorem crystalline_dimension (M : Frobenii)
    (hr : ∀ g h, ρ (g*h) = ρ g * ρ h)
    (hc : ∀ j k, Continuous (fun g ↦ ρ g j k))
    (hu : weight_condition ρ n)
    (he : ∀ i (g : decomp v.w), ∃ c, c * ρ g i i = 1 ∧
      actB (d.lift g) (t₀ i).val = algebraMap ℚ_[p] (Bcris p) c * (t₀ i).val)
    (hv : ∀ i, ∃ u : (Bcris p)ˣ, t₀ i = u * tUnit p ^ n i ∧
      incl p u.val ∈ Odr p ∧ incl p (u⁻¹).val ∈ Odr p)
    (hf : ∀ i, (constructed p).φ (t₀ i).val =
      algebraMap ℚ_[p] (Bcris p) (slope_eigenvalue (a i) (n i)) * (t₀ i).val)
    (hν : ∀ i j, n j < n i → ∀ m : ℕ, 0 < m →
      slope_eigenvalue (a i) (n i) ^ m ≠
        ((p:ℚ_[p])*slope_eigenvalue (a j) (n j)) ^ m)
    [FiniteDimensional ℚ_[p] W] (b : decomp v.w → W →ₗ[ℚ_[p]] W)
    (f : W →ₗ[ℚ_[p]] (ι → E)) (hi : Function.Injective f)
    (hb : ∀ g x i, f (b g x) i = ∑ l, ρ g i l • f x l) :
    Completion.fullDimension (period_model M p) d (fun σ ↦ b (d.C.onto v.above σ)) := by
  obtain ⟨T,hT,hg⟩ := crystalline_basis d (model_valid M p) hr hc hu he hv hf hν
  refine completed_dimension d M b f hi hb hT ?_
  intro g
  exact Matrix.ext fun i j ↦ congrFun ((hg j).2.2 g) i

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end



#print axioms BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary.model_valid

#print axioms BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary.completed_dimension

#print axioms BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary.crystalline_dimension

