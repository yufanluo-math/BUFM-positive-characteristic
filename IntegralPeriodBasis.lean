import IntegralCoboundary

/-! # Integral periods of ordinary split local systems -/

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

theorem integral_basis (h : Rational.Laws (period_model M p))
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
        ((p:ℚ_[p])*slope_eigenvalue (a j) (n j)) ^ m) :
    ∀ i, ∃ z, upper_solution ρ n (fun g ↦ transport (d.lift g)) (Odr p) i z := by
  obtain ⟨m,hm,hh⟩ := local_facts d h
  have P := hh m (dvd_refl m)
  choose c hct hd hg using fun i ↦ eigen_hom (σ:=fun g ↦ actB (d.lift g))
    (act_one d) P.act (t₀ i) (hc i i) (he i)
  refine solved_local v P hr hc hu hd hct hg ?_ ?_
  · intro i j hj
    dsimp only
    constructor
    · obtain ⟨x,hx,hx₁,_⟩ := hv i
      obtain ⟨y,hy,_,hy₁⟩ := hv j
      rw [hx,hy]
      exact pole x y hx₁ hy₁ hj
    refine ⟨(slope_eigenvalue (a j) (n j) / slope_eigenvalue (a i) (n i))^m,
      ?_,eigen_iterate (eigen_ratio (slope_eigenvalue_ne _ _) (hf i) (hf j)) m⟩
    rw [div_pow,Ne,div_eq_one_iff_eq (pow_ne_zero _ (slope_eigenvalue_ne _ _))]
    exact distinct_slope_eigenvalue _ _ hj hm
  intro i j hj
  exact nonresonance P.periodic (hg i) (hg j) (local_tate d) (hd j)
    (fun g ↦ left_ne_zero_of_mul_eq_one (hd i g)) (hf i) (hf j)
    (frob_tate p) (slope_eigenvalue_ne _ _) (hν i j hj m hm)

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


theorem witt_integral (M : Frobenii)
    (hr : ∀ g h, ρ (g*h) = ρ g * ρ h)
    (hc : ∀ j k, Continuous (fun g ↦ ρ g j k))
    (hu : weight_condition ρ n)
    {x : ι → (W₀ p)ˣ}
    (hf : ∀ i, WittVector.frobenius (x i).val = Constants.base p (a i).val * (x i).val)
    (hw : same_weight a n)
    (he : ∀ i g, constant_factor (x i) (n i) (d.lift g) (ρ g i i))
    :
    ∀ i, ∃ z, upper_solution ρ n (fun g ↦ transport (d.lift g)) (Odr p) i z := by
  refine integral_basis d (model_valid M p) (t₀ := fun i ↦ witt_unit (x i) * tUnit p ^ n i)
    hr hc hu ?_ (fun i ↦ ⟨witt_unit (x i),rfl,unit_bounds _⟩)
    (fun i ↦ unit_frob (hf i) _) (avoids_tate hw)
  intro i g
  obtain ⟨c,hc,he⟩ := he i g
  exact ⟨_,he, unit_twist d hc _⟩

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end




