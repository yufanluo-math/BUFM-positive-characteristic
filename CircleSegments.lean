import BlockTopology



/-! # The concrete circle meets the two sides of a slit in order -/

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

def early : I := ⟨1/2,by constructor <;> norm_num⟩
def late : I := ⟨4/5,by constructor <;> norm_num⟩
theorem increasing : early ≤ late := by change (1:ℝ)/2 ≤ 4/5; norm_num

theorem sine_pos {s : I} (hs : 0 < s.val) (ht : s.val < 1) : 0 < sineFactor s.val 1 := by
  simp only [sineFactor,mul_one]
  have hy : 0 < 1 - s.val ^ 2 := by nlinarith
  exact mul_pos (mul_pos zero_lt_two hs) (Real.sqrt_pos.mpr hy)

theorem early_side {s : I} (h : s ≤ early) (hs : 0 < s.val) :
    0 < (circlePoint s).val.2 := by
  change s.val ≤ 1/2 at h
  have ha : 0 < cosine s.val 1 := by
    simp only [cosine,mul_one]
    nlinarith
  exact mul_pos (mul_pos zero_lt_two ha) (sine_pos hs (by linarith))

theorem late_side {s : I} (h : late ≤ s) (hs : s.val < 1) :
    (circlePoint s).val.2 < 0 := by
  change 4/5 ≤ s.val at h
  have ha : cosine s.val 1 < 0 := by
    simp only [cosine,mul_one]
    nlinarith
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg zero_lt_two ha) (sine_pos (by linarith) hs)

theorem behind {s : I} (h : early ≤ s) (g : s ≤ late) :
    (circlePoint s).val.1 < 0 := by
  change 1/2 ≤ s.val at h
  change s.val ≤ 4/5 at g
  have p : cosine s.val 1 ≤ 1/2 := by simp only [cosine,mul_one]; nlinarith
  have q : -(1/2) ≤ cosine s.val 1 := by simp only [cosine,mul_one]; nlinarith
  change cosine s.val 1 ^ 2 - sineFactor s.val 1 ^ 2 < 0
  nlinarith [scalar_law (time_le s)]

theorem start_real : (circlePoint 0).val.1 = 1 := by
  change (parameter 0).1 = 1
  norm_num [parameter,cosine,sineFactor]

theorem start_imag : (circlePoint 0).val.2 = 0 := by
  change (parameter 0).2 = 0
  norm_num [parameter,cosine,sineFactor]

end Rotation

end Pair

end BUFM.Singular
