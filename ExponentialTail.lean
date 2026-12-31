import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring






/-! # Extracting the analytic quadratic factor of the exponential -/

noncomputable section
namespace BUFM.Singular.Pencil.LogChart
open Filter Set Topology
open scoped Classical ContDiff
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 550000

open FormalMultilinearSeries

def tail (z : ℂ) := dslope (dslope Complex.exp 0) 0 z

theorem series : HasFPowerSeriesAt tail (NormedSpace.expSeries ℂ ℂ).fslope.fslope 0 := by
  have he : HasFPowerSeriesAt Complex.exp (NormedSpace.expSeries ℂ ℂ) 0 := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.exp_hasFPowerSeriesAt_zero
  exact he.has_fpower_series_dslope_fslope.has_fpower_series_dslope_fslope

theorem tail_zero : tail 0 = 1/2 := by
  rw [← series.coeff_zero 1]
  change (NormedSpace.expSeries ℂ ℂ).fslope.fslope.coeff 0 = _
  rw [coeff_fslope,coeff_fslope]
  change NormedSpace.expSeries ℂ ℂ 2 (fun _ ↦ 1) = _
  rw [NormedSpace.expSeries_apply_eq_div]
  norm_num [Nat.factorial]

theorem tail_smooth : ContDiffAt ℂ 1 tail 0 :=
  series.analyticAt.contDiffAt

theorem expansion (z : ℂ) : Complex.exp z = 1 + z + z^2 * tail z := by
  have h₁ := sub_smul_dslope Complex.exp 0 z
  have h₂ := sub_smul_dslope (dslope Complex.exp 0) 0 z
  rw [sub_zero,smul_eq_mul,Complex.exp_zero] at h₁
  rw [sub_zero,smul_eq_mul,dslope_same,Complex.deriv_exp,Complex.exp_zero] at h₂
  change z * tail z = _ at h₂
  rw [←sub_add_cancel (Complex.exp z) 1,←h₁,pow_two,mul_assoc, h₂]
  ring


end BUFM.Singular.Pencil.LogChart
end
