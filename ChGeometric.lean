import ChWeightLower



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


def massSeries (K : Type u) [Field K] [NumberField K] (s : ℝ) := ∑' x : 𝓞 K, term x s

theorem lower_each (K : Type u) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s)
    (hs' : s ≤ 2) (k : ℕ) :
    lowerC K * (scale K ^ (1 - s)) ^ k ≤ ∑' v : Box K k, term (sample v) s := by
  have hq := zero_lt_one.trans (scale_gt K)
  rw [tsum_fintype]
  apply le_trans _ (Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ lower_term v hs hs')
  rw [Finset.sum_const,Finset.card_univ,card_box,nsmul_eq_mul]
  have hcard : ((((2^k)^deg K : ℕ) : ℝ)) = scale K ^ k := by
    unfold scale
    push_cast
    rw [← pow_mul, ← pow_mul,mul_comm k]
  rw [hcard,sub_eq_add_neg,Real.rpow_add hq, Real.rpow_one,mul_pow,
    ← Real.rpow_natCast_mul hq.le, mul_comm (k:ℝ),Real.rpow_mul_natCast hq.le]
  exact le_of_eq (by ring)

theorem geometric_bound (K : Type u) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s)
    (hs' : s ≤ 2) :
    lowerC K * (1 - scale K ^ (1 - s))⁻¹ ≤ massSeries K s := by
  have hq := scale_gt K
  have hg := (hasSum_geometric_of_lt_one
    (Real.rpow_nonneg (zero_lt_one.trans hq).le _)
    (Real.rpow_lt_one_of_one_lt_of_neg hq (sub_neg.mpr hs))).mul_left (lowerC K)
  have ht := term_sum K hs
  have h : Summable (fun v : Σ k, Box K k ↦ term (select v) s) :=
    ht.comp_injective (select_inj K)
  rw [← hg.tsum_eq]
  apply (hg.summable.tsum_le_tsum (lower_each K hs hs') h.sigma).trans
  apply h.tsum_sigma.symm.le.trans
  exact h.tsum_le_tsum_of_inj select (select_inj K) (fun _ _ ↦ term_nn _ _)
    (fun _ ↦ le_rfl) ht

theorem lower_residue (K : Type u) [Field K] [NumberField K] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in 𝓝[>] (1:ℝ), δ ≤ (s - 1) * massSeries K s := by
  have ht := (slope_limit (scale_gt K)).inv₀ (Real.log_pos (scale_gt K)).ne'
  have ht' := ht.const_mul (lowerC K)
  have hp := mul_pos (lowerC_pos K) (inv_pos.mpr (Real.log_pos (scale_gt K)))
  refine ⟨_,half_pos hp,?_⟩
  filter_upwards [ht'.eventually_const_le (half_lt_self hp),
    Ioc_mem_nhdsGT (by norm_num : (1:ℝ) < 2)] with s hs hs'
  apply hs.trans
  rw [inv_div,div_eq_mul_inv,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (geometric_bound K hs'.1 hs'.2) (sub_nonneg.mpr hs'.1.le)

end BUFM.Cheb
end

