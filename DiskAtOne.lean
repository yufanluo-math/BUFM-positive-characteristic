import CircleSegments
import Mathlib.Analysis.Complex.Basic




/-! # A closed parameter disk centred at the first singular value -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open scoped RealInnerProductSpace
namespace Pair
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Rotation
variable {R k : ℝ} (hR : 0 < R) (hk : |k| ≤ 1)
open scoped unitInterval

def asComplex (w : ↥disc) : ℂ := ⟨w.val.1,w.val.2⟩
def diskAtOne (r : ℝ) : C(↥disc,ℂ) where
  toFun w := 1 - (r:ℂ) * asComplex w
  continuous_toFun := by
    have hm : Continuous asComplex := Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val
    exact continuous_const.sub (continuous_const.mul hm)

variable {r : ℝ}
theorem real_part (w : ↥disc) : (diskAtOne r w).re = 1 - r * w.val.1 := by
  simp [diskAtOne,asComplex]

theorem imag_part (w : ↥disc) : (diskAtOne r w).im = -(r * w.val.2) := by
  simp [diskAtOne,asComplex]

theorem small_on_disk (hr : 0 < r) (w : ↥disc) : ‖diskAtOne r w - 1‖ ≤ r := by
  have e : ‖asComplex w‖ ≤ 1 := by
    have u := Complex.sq_norm_sub_sq_re (asComplex w)
    change ‖asComplex w‖^2 - w.val.1^2 = w.val.2^2 at u
    nlinarith [show w.val.1^2 + w.val.2^2 ≤ 1 from w.prop]
  change ‖1 - (r:ℂ) * asComplex w - 1‖ ≤ r
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le e

theorem avoids_other (hr : 0 < r) {a : ℂ} (ha : ‖a‖ = 1)
    (ht : r < 1 - (1 / a).re) (w : ↥disc) : (diskAtOne r w / a).re < 1 := by
  have e := Complex.re_le_norm ((diskAtOne r w - 1) / a)
  rw [norm_div,ha,div_one,sub_div,Complex.sub_re] at e
  linarith [e.trans (small_on_disk hr w)]

theorem starting (hr : 0 < r) : (diskAtOne r (circlePoint 0)).re < 1 := by
  rw [real_part,start_real,mul_one]
  exact sub_lt_self _ hr

theorem initial_arc (hr : 0 < r) {s : I} (hs : s ≤ early) (h : 0 < s.val) :
    (diskAtOne r (circlePoint s)).im < 0 := by
  rw [imag_part]
  exact neg_lt_zero.mpr (mul_pos hr (early_side hs h))

theorem middle_arc (hr : 0 < r) {s : I} (hs : early ≤ s) (h : s ≤ late) :
    1 < (diskAtOne r (circlePoint s)).re := by
  rw [real_part]
  linarith [mul_neg_of_pos_of_neg hr (behind hs h)]

theorem final_arc (hr : 0 < r) {s : I} (hs : late ≤ s) (h : s.val < 1) :
    0 < (diskAtOne r (circlePoint s)).im := by
  rw [imag_part]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg hr (late_side hs h))


end Rotation

end Pair

end BUFM.Singular
