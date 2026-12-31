import CoreBatch10081



noncomputable section
namespace BUFM.Cheb
open NumberField Module
open scoped NumberField Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
universe u
variable {K : Type u} [Field K] [NumberField K]

open scoped nonZeroDivisors Topology
open Set Filter
variable {I J : Ideal (𝓞 K)}


def lowerW (K : Type u) [Field K] [NumberField K] :=
  (3 * (1 + lip K (3/2)))⁻¹

theorem lowerW_pos (K : Type u) [Field K] [NumberField K] : 0 < lowerW K :=
  inv_pos.mpr (by linarith [lip_nn K (3/2)])

@[simp] theorem den_zero : den (0 : 𝓞 K) = 0 := by simp [den]

theorem lowerW_le {x : 𝓞 K} (hx : x ≠ 0) (hg : Good (3/2) x) :
    lowerW K ≤ W x := by
  have hc : 2 ≤ C K := by unfold C; linarith [B_one K]
  have hraw : H x ≤ 3 * raw x := by
    have hl := mul_le_mul_of_nonneg_right hc (low_nn x)
    have hle : C K * low x - H x ≤ raw x := le_max_left _ _
    unfold Good at hg
    linarith
  have hg0 : Good (3/2) (0:𝓞 K) := by
    unfold Good
    rw [H_zero]
    exact mul_nonneg (by norm_num) (low_nn _)
  have hd : den x ≤ lip K (3/2) * H x := by
    simpa [abs_of_pos (den_pos hx)] using den_move hg hg0
  unfold lowerW W
  rw [← one_div,div_le_div_iff₀ (by linarith [lip_nn K (3/2)] : 0 < 3 * (1 + lip K (3/2)))
    (den_pos hx)]
  linarith only [hd,mul_le_mul_of_nonneg_left hraw (lip_nn K (3/2)),raw_nonneg x]

def width (K : Type u) [Field K] [NumberField K] := ((center K : ℝ) + size K) ^ deg K
def scale (K : Type u) [Field K] [NumberField K] : ℝ := 2^deg K

theorem width_ge (K : Type u) [Field K] [NumberField K] : 1 ≤ width K :=
  one_le_pow₀ (by linarith [center_gt K,size_nn K])

theorem scale_gt (K : Type u) [Field K] [NumberField K] : 1 < scale K :=
  one_lt_pow₀ (by norm_num) (deg_pos K).ne'

theorem sample_mass {k : ℕ} (v : Box K k) :
    mass (sample v) ≤ width K * scale K ^ k := by
  apply (mass_le _).trans
  apply (pow_le_pow_left₀ (nnH _) (sample_H v) _).trans
  rw [mul_pow,width,scale,← pow_mul,← pow_mul,mul_comm k]
  
def lowerC (K : Type u) [Field K] [NumberField K] := lowerW K * width K ^ (-(2:ℝ))

theorem lowerC_pos (K : Type u) [Field K] [NumberField K] : 0 < lowerC K :=
  mul_pos (lowerW_pos _) (Real.rpow_pos_of_pos (zero_lt_one.trans_le (width_ge _)) _)

theorem lower_term {k : ℕ} (v : Box K k) {s : ℝ} (hs : 1 < s) (hs' : s ≤ 2) :
    lowerC K * (scale K ^ k) ^ (-s) ≤ term (sample v) s := by
  have hp := zero_lt_one.trans_le (width_ge K)
  have hq := zero_lt_one.trans (scale_gt K)
  rw [lowerC,mul_assoc]
  refine mul_le_mul (lowerW_le (sample_ne v) (sample_good v)) ?_
    (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg (pow_nonneg hq.le _) _))
    (W_nonneg _)
  apply le_trans _ (Real.rpow_le_rpow_of_nonpos (mass_pos (sample_ne v))
    (sample_mass v) (show -s ≤ 0 by linarith))
  rw [Real.mul_rpow hp.le (pow_nonneg hq.le _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (width_ge K) (neg_le_neg hs'))
    (Real.rpow_nonneg (pow_nonneg hq.le _) _)

end BUFM.Cheb
end
