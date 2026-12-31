import CoreBatch10077
import Mathlib.NumberTheory.NumberField.EquivReindex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.NumberTheory.NumberField.ClassNumber
import BUFM.Statement
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv


-- ChCoordinates
section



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

/-- Integral coordinates reindexed by the complex embeddings. -/
def coords (x : 𝓞 K) (i : K →+* ℂ) := (RingOfIntegers.basis K).repr x (equivReindex K i)

theorem coords_inj (K : Type u) [Field K] [NumberField K] :
    Function.Injective (coords (K := K)) := by
  intro x y e
  apply (RingOfIntegers.basis K).repr.injective
  ext i
  obtain ⟨j,rfl⟩ := (equivReindex K).surjective i
  exact congrFun e j

def coordC (K : Type u) [Field K] [NumberField K] :=
  1 + ∑ i, ∑ j, ‖((basisMatrix K).transpose)⁻¹ i j‖

theorem coordC_pos (K : Type u) [Field K] [NumberField K] : 0 < coordC K :=
  add_pos_of_pos_of_nonneg zero_lt_one <|
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem coord_le {x : 𝓞 K} (hx : x ≠ 0) (i : K →+* ℂ) :
    1 + |(coords x i : ℝ)| ≤ coordC K * H x := by
  have e := inverse_basisMatrix_mulVec_eq_repr x i
  simp only [Basis.repr_reindex, Finsupp.mapDomain_equiv_apply, Equiv.symm_symm,
    RingOfIntegers.coe_eq_algebraMap, NumberField.integralBasis_repr_apply] at e
  have e' : ((basisMatrix K).transpose)⁻¹.mulVec
      (fun j ↦ canonicalEmbedding K (x : K) j) i = (coords x i : ℂ) := by
    simpa [coords, RingOfIntegers.coe_eq_algebraMap] using e
  rw [coordC,add_mul,one_mul,← Complex.norm_intCast,e'.symm]
  refine add_le_add (H_one_le hx) ?_
  let A := ((basisMatrix K).transpose)⁻¹
  change ‖∑ j, A i j * canonicalEmbedding K (x : K) j‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := (∑ j, ‖A i j‖) * H x)
  · rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ j) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun k ↦ ∑ j, ‖A k j‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)) (nnH _)

end BUFM.Cheb
end

end


-- ChPSeries
section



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

theorem summable_prod_pi {I : Type*} [Fintype I] {f : ℤ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hs : Summable f) : Summable fun x : I → ℤ ↦ ∏ i, f (x i) := by
  apply summable_of_sum_le (c := ∏ _ : I, ∑' n, f n)
    (fun _ ↦ Finset.prod_nonneg (fun _ _ ↦ hf _))
  intro u
  let t := fun i : I ↦ u.image (fun x ↦ x i)
  apply le_trans (b := ∑ x ∈ Fintype.piFinset (δ := fun _ : I ↦ ℤ) t, ∏ i, f (x i))
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      exact Fintype.mem_piFinset.mpr (fun i ↦ Finset.mem_image_of_mem _ hx)
    · exact fun x _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hf _
  rw [← Finset.prod_univ_sum (κ := fun _ : I ↦ ℤ) t (fun _ ↦ f)]
  exact Finset.prod_le_prod (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _)
    (fun _ _ ↦ hs.sum_le_tsum _ fun _ _ ↦ hf _)

def zetaTerm (s : ℝ) (n : ℤ) := (1 + |(n : ℝ)|) ^ (-s)

theorem zetaTerm_nn (s : ℝ) (n : ℤ) : 0 ≤ zetaTerm s n :=
  Real.rpow_nonneg (add_nonneg zero_le_one (abs_nonneg _)) _

theorem zetaTerm_sum {s : ℝ} (hs : 1 < s) : Summable (zetaTerm s) := by
  let a := fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 0
  have ha : Summable a := by
    apply summable_of_ne_finset_zero (s := {0})
    simp [a]
  refine Summable.of_nonneg_of_le (zetaTerm_nn s) ?_ (ha.add (Real.summable_abs_int_rpow hs))
  intro n
  by_cases hn : n = 0
  · simp [hn,a,zetaTerm,Real.zero_rpow (show -s ≠ 0 by linarith)]
  have h : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  simp only [Pi.add_apply,a,if_neg hn,zero_add,zetaTerm]
  exact Real.rpow_le_rpow_of_nonpos h (le_add_of_nonneg_left zero_le_one) (by linarith)

theorem bound_coords {s : ℝ} (hs : 1 < s) (x : 𝓞 K) :
    H x ^ (-((deg K : ℝ) * s)) ≤
    coordC K ^ ((deg K : ℝ) * s) * ∏ i, zetaTerm s (coords x i) := by
  have hp := coordC_pos K
  have hd : 0 < (deg K : ℝ) := by exact_mod_cast deg_pos K
  by_cases hx : x = 0
  · rw [hx,H_zero,Real.zero_rpow (neg_ne_zero.mpr (mul_ne_zero hd.ne' (show s ≠ 0 by linarith)))]
    exact mul_nonneg (Real.rpow_nonneg hp.le _) (Finset.prod_nonneg fun _ _ ↦ zetaTerm_nn _ _)
  have aux : ∏ _ : K →+* ℂ, (coordC K * H x) ^ (-s) ≤
      ∏ i, zetaTerm s (coords x i) :=
    Finset.prod_le_prod
      (fun _ _ ↦ Real.rpow_nonneg (mul_nonneg hp.le (nnH _)) _)
      (fun i _ ↦ Real.rpow_le_rpow_of_nonpos
        (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)) (coord_le hx i) (by linarith))
  apply le_trans _ (mul_le_mul_of_nonneg_left aux (Real.rpow_nonneg hp.le _))
  rw [Finset.prod_const,Finset.card_univ,Embeddings.card,
    ← Real.rpow_mul_natCast (mul_nonneg hp.le (nnH x)), mul_comm (-s), mul_neg,
    Real.mul_rpow hp.le (nnH _)]
  change _ ≤ _ * (coordC K ^ (-((deg K : ℝ) * s)) * _)
  rw [← mul_assoc, ← Real.rpow_add hp, add_neg_cancel,Real.rpow_zero,one_mul]

theorem summable_H {s : ℝ} (hs : 1 < s) (K : Type u) [Field K] [NumberField K] :
    Summable fun x : 𝓞 K ↦ H x ^ (-((deg K : ℝ) * s)) := by
  have h := (summable_prod_pi (I := K →+* ℂ) (zetaTerm_nn s) (zetaTerm_sum hs)).comp_injective
    (coords_inj K)
  exact Summable.of_nonneg_of_le (fun x ↦ Real.rpow_nonneg (nnH x) _) (bound_coords hs)
    (h.mul_left _)

theorem summable_step (K : Type u) [Field K] [NumberField K] :
    Summable fun x : 𝓞 K ↦ (H x ^ (deg K + 1))⁻¹ := by
  have hd : 0 < (deg K : ℝ) := by exact_mod_cast deg_pos K
  have hs := summable_H (show 1 < 1 + (deg K : ℝ)⁻¹ by simpa using inv_pos.mpr hd) K
  have he : (deg K : ℝ) * (1 + (deg K : ℝ)⁻¹) = ↑(deg K + 1 : ℕ) := by
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,mul_inv_cancel₀ hd.ne']
  simpa only [he, Real.rpow_neg (nnH _), Real.rpow_natCast] using hs

end BUFM.Cheb
end



end


-- ChMassPowers
section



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

def term (x : 𝓞 K) (s : ℝ) := W x * mass x ^ (-s)

theorem term_nn (x : 𝓞 K) (s : ℝ) : 0 ≤ term x s :=
  mul_nonneg (W_nonneg _) (Real.rpow_nonneg (by unfold mass; positivity) _)

@[simp] theorem term_zero (s : ℝ) : term (0 : 𝓞 K) s = 0 := by simp [term]

theorem term_unit_sum {x : 𝓞 K} (hx : x ≠ 0) (s : ℝ) :
    HasSum (fun u : (𝓞 K)ˣ ↦ term (u.val * x) s) (mass x ^ (-s)) := by
  simpa only [term,mass_mul,mass_unit,one_mul] using (W_sum hx).mul_right (mass x ^ (-s))

theorem term_bound {s : ℝ} (hs : 1 < s) (x : 𝓞 K) :
    term x s ≤ (C K ^ deg K) ^ s * H x ^ (-((deg K : ℝ) * s)) := by
  by_cases h : W x = 0
  · rw [term,h,zero_mul]
    exact mul_nonneg (Real.rpow_nonneg (pow_nonneg (C_pos K).le _) _)
      (Real.rpow_nonneg (nnH _) _)
  have hx : x ≠ 0 := fun e ↦ h (by simp [e])
  have hp := mass_pos hx
  refine (mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) (W_le x)).trans ?_
  rw [Real.rpow_neg hp.le,Real.rpow_neg (nnH _),Real.rpow_natCast_mul (nnH _),
    ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hp _)
      (Real.rpow_pos_of_pos (pow_pos (H_pos hx) _) _),one_mul,
    ← Real.mul_rpow (pow_nonneg (C_pos K).le _) hp.le]
  exact Real.rpow_le_rpow (pow_nonneg (nnH _) _) ((good_W h).norm (C_pos K).le) (by linarith)

theorem term_sum (K : Type u) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable (fun x : 𝓞 K ↦ term x s) :=
  Summable.of_nonneg_of_le (fun x ↦ term_nn x s) (term_bound hs)
    ((summable_H hs K).mul_left _)

theorem inverse_ratio {a b r s : ℝ} {d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 1 ≤ s) (hs' : s ≤ 2)
    (h : a ≤ (1 + r)^d * b) :
    b ^ (-s) - a ^ (-s) ≤ 2^(2*d) * r * a ^ (-s) := by
  rw [sub_le_iff_le_add', ← one_add_mul, Real.rpow_neg ha.le, Real.rpow_neg hb.le,
    ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hb _)
      (Real.rpow_pos_of_pos ha _), one_mul]
  apply (Real.rpow_le_rpow ha.le h (show 0 ≤ s by linarith)).trans
  rw [Real.mul_rpow (pow_nonneg (by linarith) _) hb.le]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hb.le _)
  refine (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by linarith : 1 ≤ 1 + r)) hs').trans ?_
  rw [Real.rpow_two,← pow_mul,mul_comm d 2]
  exact small_pow hr hr' _

theorem inverse_bound {a X b s : ℝ} {d : ℕ} (ha : 1 ≤ a)
    (hX : 0 ≤ X) (hs : 1 ≤ s) (h : X^d ≤ b^d * a) :
    a ^ (-s) * X^d ≤ b^d := by
  apply le_trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le ha (neg_le_neg hs)) (pow_nonneg hX d))
  rw [Real.rpow_neg (zero_le_one.trans ha), Real.rpow_one,inv_mul_le_iff₀ (zero_lt_one.trans_le ha),
    mul_comm a]
  exact h

end BUFM.Cheb
end

end


-- ChMassMove
section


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

def errC (K : Type u) [Field K] [NumberField K] :=
  (4 * C K * (C K + 1 + lip K (4 * C K)) + 2^(2*deg K) * (2 * C K)) *
      (2 * C K) ^ deg K

theorem errC_nn (K : Type u) [Field K] [NumberField K] : 0 ≤ errC K := by
  have := C_pos K
  have := lip_nn K (4 * C K)
  unfold errC
  positivity

theorem Close.inv_bounds {x y : 𝓞 K} (h : Close x y) {s : ℝ} (hs : 1 ≤ s) :
    mass x ^ (-s) * H x ^ deg K ≤ (2 * C K) ^ deg K ∧
    mass y ^ (-s) * H x ^ deg K ≤ (2 * C K) ^ deg K := by
  have hb : 0 ≤ 2 * C K := by linarith [C_one K]
  refine ⟨inverse_bound (mass_one_le h.left) (nnH x) hs ((show Good (2*C K) x from
    h.bounds.1).norm hb), inverse_bound (mass_one_le h.right) (nnH x) hs ?_⟩
  apply (pow_le_pow_left₀ (nnH x) h.bounds.2 _).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_mass (low_nn y) (low_le y)) (pow_nonneg hb _)

theorem Close.inv_move {x y : 𝓞 K} (h : Close x y) {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 2) :
    |mass x ^ (-s) - mass y ^ (-s)| * H x ^ deg K ≤
      2^(2*deg K) * relErr x y * (2 * C K) ^ deg K := by
  have he := mul_nonneg (by positivity : (0 : ℝ) ≤ 2^(2*deg K)) h.rel.1
  rw [← abs_of_nonneg (pow_nonneg (nnH x) (deg K)), ← abs_mul, abs_le]
  have m := mass_pos h.left
  have n := mass_pos h.right
  obtain ⟨i,j⟩ := h.inv_bounds hs
  constructor
  · rw [neg_le, ← neg_mul, neg_sub]
    apply (mul_le_mul_of_nonneg_right
      (inverse_ratio m n h.rel.1 h.rel.2 hs hs' h.ratios.1) (pow_nonneg (nnH _) _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left i he
  · apply (mul_le_mul_of_nonneg_right
      (inverse_ratio n m h.rel.1 h.rel.2 hs hs' h.ratios.2) (pow_nonneg (nnH _) _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left j he

theorem Close.term_move {x y : 𝓞 K} (h : Close x y) {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 2) :
    |term x s - term y s| ≤ errC K * H (x - y) * (H x ^ (deg K + 1))⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (H_pos h.left) _)]
  have hm : 0 ≤ mass x ^ (-s) := Real.rpow_nonneg (mass_pos h.left).le _
  have hk : 0 ≤ 4 * C K := by linarith [C_one K]
  have hw := W_change hk h.both.1 h.both.2
  have ht : |term x s - term y s| ≤ |W x - W y| * mass x ^ (-s) +
      |mass x ^ (-s) - mass y ^ (-s)| := by
    rw [show term x s - term y s =
        (W x - W y) * mass x ^ (-s) + W y * (mass x ^ (-s) - mass y ^ (-s))
        by unfold term; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hm,abs_of_nonneg (W_nonneg _)]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) (W_le y))
  apply (mul_le_mul_of_nonneg_right ht (pow_nonneg (nnH _) _)).trans
  have h₁ := mul_le_mul hw (h.inv_bounds hs).1
    (mul_nonneg hm (pow_nonneg (nnH _) _)) ((mul_nonneg (abs_nonneg _) (nnH _)).trans hw)
  have h₂ := mul_le_mul_of_nonneg_right (h.inv_move hs hs') (nnH x)
  have he : relErr x y * H x = 2 * C K * H (x - y) :=
    div_mul_cancel₀ _ (H_pos h.left).ne'
  rw [pow_succ]
  unfold errC
  linarith only [h₁,h₂,congrArg (fun z : ℝ ↦ 2^(2*deg K) * z * (2*C K)^deg K) he]

end BUFM.Cheb
end

end


-- ChTranslate
section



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

open scoped Topology
open Set Filter

def Bdd (a : 𝓞 K → ℂ) : Prop := ∀ x, ‖a x‖ ≤ 1

def summand (a : 𝓞 K → ℂ) (x : 𝓞 K) (s : ℝ) := a x * term x s

def series (a : 𝓞 K → ℂ) (s : ℝ) := ∑' x, summand a x s

theorem term_le (x : 𝓞 K) {s : ℝ} (hs : 1 ≤ s) : term x s ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  apply (mul_le_of_le_one_left (Real.rpow_nonneg (mass_pos hx).le _) (W_le x)).trans
  simpa using Real.rpow_le_rpow_of_exponent_le (mass_one_le hx) (show -s ≤ 0 by linarith)

theorem term_cont (x : 𝓞 K) : Continuous (term x) := by
  by_cases hx : x = 0
  · rw [hx,show term (0 : 𝓞 K) = fun _ ↦ (0 : ℝ) from funext term_zero]
    exact continuous_const
  refine continuous_const.mul (Continuous.comp (g := fun t : ℝ ↦ mass x ^ t) ?_ continuous_neg)
  exact continuous_iff_continuousAt.mpr (fun _ ↦
    Real.continuousAt_const_rpow (mass_pos hx).ne')

theorem summand_cont (a : 𝓞 K → ℂ) (x : 𝓞 K) : Continuous (summand a x) :=
  continuous_const.mul (Complex.continuous_ofReal.comp (term_cont x))

variable {a b : 𝓞 K → ℂ}

theorem Bdd.le (ha : Bdd a) (x : 𝓞 K) (s : ℝ) : ‖summand a x s‖ ≤ term x s := by
  rw [summand,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (term_nn _ _)]
  exact mul_le_of_le_one_left (term_nn _ _) (ha x)

theorem Bdd.sum (ha : Bdd a) {s : ℝ} (hs : 1 < s) :
    Summable fun x ↦ summand a x s :=
  Summable.of_norm_bounded _ (term_sum K hs) (fun x ↦ ha.le x s)

def bad (t x : 𝓞 K) : ℝ := if H x ≤ 4 * C K * H t then 2 else 0

def majorant (t x : 𝓞 K) :=
  bad t x + errC K * H t * (H x ^ (deg K + 1))⁻¹

theorem majorant_sum (t : 𝓞 K) : Summable (majorant t) := by
  have hb : Summable (bad t) := by
    apply summable_of_ne_finset_zero (s := (finite_height K (4 * C K * H t)).toFinset)
    intro x hx
    exact if_neg (fun he ↦ hx ((finite_height K _).mem_toFinset.mpr he))
  exact hb.add ((summable_step K).mul_left _)

theorem shiftH (x t : 𝓞 K) : H (x - (x + t)) = H t := by
  rw [sub_add_cancel_left]
  unfold H
  change ‖canonicalEmbedding K (-(t : K))‖ = _
  rw [map_neg,norm_neg]

theorem majorize (ha : Bdd a) (hb : Bdd b) (t x : 𝓞 K)
    (h : Close x (x + t) → a x = b (x + t)) {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 2) :
    ‖summand a x s - summand b (x + t) s‖ ≤ majorant t x := by
  have nn : 0 ≤ errC K * H t * (H x ^ (deg K + 1))⁻¹ :=
    mul_nonneg (mul_nonneg (errC_nn K) (nnH t)) (inv_nonneg.mpr (pow_nonneg (nnH _) _))
  unfold majorant bad
  split
  · apply (norm_sub_le _ _).trans
    linarith [(ha.le x s).trans (term_le _ hs.1), (hb.le (x+t) s).trans (term_le _ hs.1)]
  next h' =>
    rw [zero_add]
    by_cases hc : W x ≠ 0 ∨ W (x + t) ≠ 0
    · have cl : Close x (x + t) := ⟨by rw [shiftH]; exact lt_of_not_ge h', hc⟩
      rw [summand,summand,← h cl,← mul_sub,← Complex.ofReal_sub,norm_mul,
        Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_of_le_one_left (abs_nonneg _) (ha x)).trans
      simpa only [shiftH] using cl.term_move hs.1 hs.2
    push_neg at hc
    simpa only [summand,term,hc.1,hc.2,zero_mul,Complex.ofReal_zero,mul_zero,
      sub_zero,norm_zero] using nn

def Limit (f : ℝ → ℂ) : Prop := ∃ c, Tendsto f (𝓝[>] 1) (𝓝 c)

theorem translate (ha : Bdd a) (hb : Bdd b) (t : 𝓞 K)
    (h : ∀ x, Close x (x + t) → a x = b (x + t)) :
    Limit (fun s ↦ series a s - series b s) := by
  let f := fun x s ↦ summand a x s - summand b (x + t) s
  have hc : ContinuousOn (fun s ↦ ∑' x, f x s) (Icc (1 : ℝ) 2) :=
    continuousOn_tsum (f := f) (fun x ↦
      ((summand_cont a x).sub (summand_cont b (x + t))).continuousOn) (majorant_sum t)
      (fun x _ hs ↦ majorize ha hb t x (h x) hs)
  have ht' : 𝓝[>] (1 : ℝ) ≤ 𝓝[Icc 1 2] (1 : ℝ) :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsGT (by norm_num)))
  have hl := (hc 1 (by simp)).tendsto.mono_left ht'
  refine ⟨_,hl.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 1 < s at hs
  have ht : Summable fun x ↦ summand b (x+t) s :=
    (hb.sum hs).comp_injective (Equiv.addRight t).injective
  unfold f series
  rw [(ha.sum hs).tsum_sub ht]
  exact congrArg _ ((Equiv.addRight t).tsum_eq (fun x ↦ summand b x s))

end BUFM.Cheb
end



end


-- ChIdeal
section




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


def N (I : Ideal (𝓞 K)) : ℝ := Ideal.absNorm I

@[simp] theorem N_zero : N (0 : Ideal (𝓞 K)) = 0 := by simp [N]
@[simp] theorem N_one : N (1 : Ideal (𝓞 K)) = 1 := by simp [N]
theorem N_mul (I J : Ideal (𝓞 K)) : N (I * J) = N I * N J := by simp [N]
theorem N_nn (I : Ideal (𝓞 K)) : 0 ≤ N I := by unfold N; positivity
theorem N_span (x : 𝓞 K) : N (Ideal.span {x}) = mass x := by
  rw [N,Ideal.absNorm_span_singleton,mass]
theorem N_pos (hI : I ≠ 0) : 0 < N I := by
  have h : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  unfold N
  exact_mod_cast h

theorem N_one_le (hI : I ≠ 0) : 1 ≤ N I := by
  have h : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  unfold N
  exact_mod_cast (show 1 ≤ Ideal.absNorm I from h)

theorem ex_product {x : 𝓞 K} (hx : x ∈ J) : ∃ I, I * J = Ideal.span {x} := by
  obtain ⟨I,h⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hx)
  exact ⟨I,by rw [mul_comm,h]⟩

/-- On a nonzero ideal this indexes the ideal (x)/J. All other elements go to zero. -/
def idx (J : Ideal (𝓞 K)) (x : 𝓞 K) : Ideal (𝓞 K) :=
  if h : x ∈ J then (ex_product h).choose else 0

theorem idx_product {x : 𝓞 K} (hx : x ∈ J) : idx J x * J = Ideal.span {x} := by
  rw [idx,dif_pos hx]
  exact (ex_product hx).choose_spec

theorem idx_mem {x : 𝓞 K} (h : idx J x ≠ 0) : x ∈ J := by
  by_contra hn
  exact h (by rw [idx,dif_neg hn])

theorem idx_eq (hJ : J ≠ 0) {x : 𝓞 K} (h : I * J = Ideal.span {x}) :
    idx J x = I := by
  have hx := (Ideal.span_singleton_le_iff_mem J).mp
    (h ▸ (show I * J ≤ J from Ideal.mul_le_left) : Ideal.span {x} ≤ J)
  exact mul_right_cancel₀ hJ ((idx_product hx).trans h.symm)

theorem idx_zero (hJ : J ≠ 0) : idx J 0 = 0 :=
  idx_eq hJ (by rw [zero_mul]; exact (Ideal.span_singleton_eq_bot.mpr rfl).symm)

theorem idx_nz {x : 𝓞 K} (hx : x ∈ J) (hne : x ≠ 0) : idx J x ≠ 0 := by
  intro h
  apply hne
  apply Ideal.span_singleton_eq_bot.mp
  rw [← idx_product hx,h,zero_mul]
  rfl

theorem idx_dvd (hJ : J ≠ 0) {x : 𝓞 K} (hx : x ∈ J) :
    I ∣ idx J x ↔ x ∈ I * J := by
  rw [← Ideal.span_singleton_le_iff_mem, ← idx_product hx, ← Ideal.dvd_iff_le]
  exact (mul_dvd_mul_iff_right hJ).symm

def rep (c : ClassGroup (𝓞 K)) := (ClassGroup.mk0_surjective c⁻¹).choose.val

theorem rep_ne (c : ClassGroup (𝓞 K)) : rep c ≠ 0 :=
  nonZeroDivisors.coe_ne_zero _

def cls (I : Ideal (𝓞 K)) : ClassGroup (𝓞 K) :=
  if h : I ≠ 0 then ClassGroup.mk0 ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr h⟩ else 1

theorem class_fiber (hI : I ≠ 0) (c : ClassGroup (𝓞 K)) :
    (∃ x : 𝓞 K, idx (rep c) x = I) ↔ cls I = c := by
  let I' : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
  let J' := (ClassGroup.mk0_surjective c⁻¹).choose
  have he : (ClassGroup.mk0 J')⁻¹ = c := by rw [show ClassGroup.mk0 J' = c⁻¹ from
    (ClassGroup.mk0_surjective c⁻¹).choose_spec,inv_inv]
  have hs := ClassGroup.mk0_eq_mk0_inv_iff (I := I') (J := J')
  rw [he] at hs
  rw [cls,dif_pos hI]
  refine Iff.trans ?_ hs.symm
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨x,fun hx ↦ hI (hx ▸ idx_zero (rep_ne c)),idx_product (idx_mem hI)⟩
  · rintro ⟨x,_,e⟩
    exact ⟨x,idx_eq (rep_ne c) e⟩

end BUFM.Cheb
end


end


-- ChFiber
section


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


abbrev Fiber (J I : Ideal (𝓞 K)) := ↥((idx J) ⁻¹' {I})

theorem same_fiber (hJ : J ≠ 0) {x : 𝓞 K} (hx : idx J x = I) (hI : I ≠ 0)
    (y : 𝓞 K) : idx J y = I ↔ ∃ u : (𝓞 K)ˣ, u.val * x = y := by
  have h := idx_product (idx_mem (hx ▸ hI : idx J x ≠ 0))
  rw [hx] at h
  constructor
  · intro hy
    have h' := idx_product (idx_mem (hy ▸ hI : idx J y ≠ 0))
    rw [hy] at h'
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (h.symm.trans h')
    exact ⟨u, (mul_comm _ _).trans hu⟩
  · rintro ⟨u,rfl⟩
    apply idx_eq hJ
    rw [h, mul_comm u.val x, Ideal.span_singleton_mul_right_unit u.isUnit]

def fiberMap (hJ : J ≠ 0) {x : 𝓞 K} (hx : idx J x = I) (hI : I ≠ 0) (u : (𝓞 K)ˣ) :
    Fiber J I :=
  ⟨u.val * x, (same_fiber hJ hx hI _).mpr ⟨u,rfl⟩⟩

theorem fiber_bij (hJ : J ≠ 0) {x : 𝓞 K} (hx : idx J x = I) (hI : I ≠ 0) :
    Function.Bijective (fiberMap hJ hx hI) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hI (hx.symm.trans (idx_zero hJ))
  constructor
  · exact fun _ _ h ↦ Units.ext (mul_right_cancel₀ hx0 (congrArg Subtype.val h))
  · intro y
    obtain ⟨u,hu⟩ := (same_fiber hJ hx hI _).mp y.property
    exact ⟨u,Subtype.ext hu⟩

def withinClass (a : Ideal (𝓞 K) → ℂ) (J : Ideal (𝓞 K)) := fun x ↦ a (idx J x)
def contribution (a : Ideal (𝓞 K) → ℂ) (s : ℝ) (I : Ideal (𝓞 K)) :=
  a I * ((N I ^ (-s) : ℝ) : ℂ)
def sumClass (a : Ideal (𝓞 K) → ℂ) (s : ℝ) (J : Ideal (𝓞 K)) :=
  ((N J ^ s : ℝ) : ℂ) * series (withinClass a J) s

theorem tsum_fiber (a : Ideal (𝓞 K) → ℂ) (s : ℝ) (hJ : J ≠ 0) {x : 𝓞 K}
    (hx : idx J x = I) (hI : I ≠ 0) :
    ((N J ^ s : ℝ) : ℂ) * (∑' y : Fiber J I, summand (withinClass a J) y.val s) =
      contribution a s I := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hI (hx.symm.trans (idx_zero hJ))
  let e := Equiv.ofBijective _ (fiber_bij hJ hx hI)
  have h : HasSum (fun y : Fiber J I ↦ summand (withinClass a J) y.val s)
      (a I * (mass x ^ (-s) : ℝ)) := by
    apply e.hasSum_iff.mp
    apply ((Complex.hasSum_ofReal.mpr (term_unit_sum hx0 s)).mul_left (a I)).congr_fun
    intro u
    have he : idx J (e u).val = I := (e u).prop
    rw [Function.comp_apply, summand,withinClass, he]
    rfl
  have hN : mass x = N I * N J := by
    rw [← N_span,← idx_product (idx_mem (hx ▸ hI : idx J x ≠ 0)),hx,N_mul]
  rw [h.tsum_eq,contribution,hN,Real.mul_rpow (N_nn I) (N_nn J),
    Complex.ofReal_mul,Real.rpow_neg (N_nn J),Complex.ofReal_inv]
  have hn : ((N J ^ s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos (N_pos hJ) s).ne'
  field_simp

end BUFM.Cheb
end

end


-- ChClassSum
section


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


structure Coef (a : Ideal (𝓞 K) → ℂ) : Prop where
  zero : a 0 = 0
  le : ∀ I, ‖a I‖ ≤ 1

def Dirichlet (a : Ideal (𝓞 K) → ℂ) (s : ℝ) := ∑' I, contribution a s I

variable {a : Ideal (𝓞 K) → ℂ}

theorem Coef.bdd (ha : Coef a) (J : Ideal (𝓞 K)) : Bdd (withinClass a J) :=
  fun _ ↦ ha.le _

theorem Coef.byClass (ha : Coef a) {s : ℝ} (hs : 1 < s) (c : ClassGroup (𝓞 K)) :
    HasSum (fun I ↦ if cls I = c then contribution a s I else 0) (Cheb.sumClass a s (rep c)) := by
  apply ((((ha.bdd (rep c)).sum hs).hasSum.tsum_fiberwise (idx (rep c))).mul_left
    ((N (rep c) ^ s : ℝ) : ℂ)).congr_fun
  intro I
  by_cases hI : I = 0
  · subst I
    have e (y : Fiber (rep c) 0) :
        summand (withinClass a (rep c)) y.val s = 0 := by
      rw [summand,withinClass,show idx (rep c) y.val = 0 from y.property,ha.zero,zero_mul]
    simp only [contribution,ha.zero,zero_mul,ite_self,e,tsum_zero,mul_zero]
  by_cases h : cls I = c
  · obtain ⟨x,hx⟩ := (class_fiber hI c).mpr h
    rw [if_pos h]
    exact (tsum_fiber a s (rep_ne c) hx hI).symm
  · have hn : IsEmpty (Fiber (rep c) I) :=
      ⟨fun y ↦ h ((class_fiber hI c).mp ⟨y.val,y.property⟩)⟩
    rw [if_neg h,tsum_empty,mul_zero]

theorem Coef.hasSum (ha : Coef a) {s : ℝ} (hs : 1 < s) :
    HasSum (contribution a s) (∑ c : ClassGroup (𝓞 K), sumClass a s (rep c)) := by
  apply (hasSum_sum (f := fun c I ↦ if cls I = c then contribution a s I else 0)
    (s := Finset.univ) (a := fun c ↦ sumClass a s (rep c))
    (fun c _ ↦ ha.byClass hs c)).congr_fun
  intro I
  simp

theorem Coef.sum (ha : Coef a) {s : ℝ} (hs : 1 < s) : Summable (contribution a s) :=
  (ha.hasSum hs).summable

theorem Coef.decompose (ha : Coef a) {s : ℝ} (hs : 1 < s) :
    Dirichlet a s = ∑ c : ClassGroup (𝓞 K), sumClass a s (rep c) :=
  (ha.hasSum hs).tsum_eq

end BUFM.Cheb
end


end


-- ChCosets
section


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


variable {P M : Ideal (𝓞 K)}

theorem exists_mark (hJ : J ≠ 0) (hM : ¬ P ∣ M) :
    ∃ z ∈ M * J, z ∉ P * J := by
  have h : ¬ M * J ≤ P * J := by rwa [← Ideal.dvd_iff_le,mul_dvd_mul_iff_right hJ]
  exact Set.not_subset.mp h

theorem ring_scalar (hJ : J ≠ 0) (hP : Prime P) {z : 𝓞 K}
    (hz : z ∈ J) (hne : z ∉ P * J) {b : 𝓞 K} :
    z * b ∈ P * J ↔ b ∈ P := by
  constructor
  · have hd : ¬ P ∣ idx J z := mt (idx_dvd hJ hz).mp hne
    intro h
    have h' : P * J ∣ idx J z * Ideal.span {b} * J := by
      rw [mul_right_comm,idx_product hz, Ideal.span_singleton_mul_span_singleton,
        Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
      exact h
    rw [← Ideal.span_singleton_le_iff_mem,← Ideal.dvd_iff_le]
    exact (hP.dvd_or_dvd ((mul_dvd_mul_iff_right hJ).mp h')).resolve_left hd
  · intro h
    exact mul_comm b z ▸ Ideal.mul_mem_mul h hz

def offset (z : 𝓞 K) (b : 𝓞 K ⧸ P) : 𝓞 K := z * b.out

theorem offset_mem {z : 𝓞 K} (hz : z ∈ J) (b : 𝓞 K ⧸ P) : offset z b ∈ J :=
  J.mul_mem_right _ hz

theorem offset_eq (hJ : J ≠ 0) (hP : Prime P) {z : 𝓞 K}
    (hz : z ∈ J) (hne : z ∉ P * J) (a b : 𝓞 K ⧸ P) :
    offset z a - offset z b ∈ P * J ↔ a = b := by
  rw [offset,offset,← mul_sub,ring_scalar hJ hP hz hne, ← Ideal.Quotient.eq,
    Ideal.Quotient.mk_out,Ideal.Quotient.mk_out]

theorem span_offset (hP : Prime P) {z : 𝓞 K} (hz : z ∈ J) (hne : z ∉ P * J) :
    P * J ⊔ Ideal.span {z} = J := by
  have hn : ¬ idx J z ≤ P := fun e ↦ hne (by
    have h := mul_le_mul_left' e J
    rw [mul_comm J,idx_product hz,mul_comm J] at h
    exact h (Ideal.subset_span (Set.mem_singleton z)))
  have ht : P ⊔ idx J z = ⊤ := by
    by_contra h
    have hm := ((Ideal.prime_iff_isPrime hP.ne_zero).mp hP).isMaximal hP.ne_zero
    exact hn ((hm.eq_of_le h le_sup_left).symm ▸ le_sup_right)
  rw [← idx_product hz, ← Ideal.sup_mul,ht,Ideal.top_mul]

theorem offset_cover (hJ : J ≠ 0) (hP : Prime P) {z : 𝓞 K}
    (hz : z ∈ J) (hne : z ∉ P * J) {x : 𝓞 K} (hx : x ∈ J) :
    ∃! q : 𝓞 K ⧸ P, x - offset z q ∈ P * J := by
  have h : x ∈ P * J ⊔ Ideal.span {z} := (span_offset hP hz hne).symm ▸ hx
  obtain ⟨y,hy,b,hb,e⟩ := Submodule.mem_sup.mp h
  obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hb
  let q := Ideal.Quotient.mk P r
  have hq : x - offset z q ∈ P * J := by
    rw [← e,add_sub_assoc,offset,← mul_sub]
    exact (P*J).add_mem hy ((ring_scalar hJ hP hz hne).mpr
      (Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out q).symm))
  refine ⟨q,hq,fun a ha ↦ (offset_eq hJ hP hz hne _ _).mp ?_⟩
  simpa using (P*J).sub_mem hq ha

end BUFM.Cheb
end

end


-- ChBlock
section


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


variable {a : Ideal (𝓞 K) → ℂ} {P M : Ideal (𝓞 K)}

/-- Congruence condition needed for the translation argument. -/
def Stable (a : Ideal (𝓞 K) → ℂ) (M : Ideal (𝓞 K)) : Prop :=
  ∀ (J : Ideal (𝓞 K)), J ≠ 0 → ∀ x ∈ J, ∀ t ∈ M * J, Close x (x + t) →
    a (idx J x) = a (idx J (x + t))

def part (P : Ideal (𝓞 K)) (a : Ideal (𝓞 K) → ℂ) (I : Ideal (𝓞 K)) :=
  if P ∣ I then a I else 0

theorem Coef.part (ha : Coef a) (P : Ideal (𝓞 K)) : Coef (Cheb.part P a) := by
  refine ⟨by rw [Cheb.part,if_pos (dvd_zero P),ha.zero],fun I ↦ ?_⟩
  unfold Cheb.part
  split
  · exact ha.le _
  · simp

def block (a : Ideal (𝓞 K) → ℂ) (P J : Ideal (𝓞 K)) (z : 𝓞 K) (q : 𝓞 K ⧸ P)
    (x : 𝓞 K) := if x - offset z q ∈ P * J then a (idx J x) else 0

theorem Coef.block (ha : Coef a) (P J : Ideal (𝓞 K)) (z : 𝓞 K) (q : 𝓞 K ⧸ P) :
    Bdd (Cheb.block a P J z q) := by
  intro x
  unfold Cheb.block
  split
  · exact ha.le _
  · simp

theorem idx_out (ha : Coef a) {x : 𝓞 K} (hx : x ∉ J) : a (idx J x) = 0 := by
  rw [idx,dif_neg hx,ha.zero]

theorem block_sum (ha : Coef a) (hJ : J ≠ 0) (hP : Prime P)
    [Fintype (𝓞 K ⧸ P)] {z : 𝓞 K} (hz : z ∈ J) (hne : z ∉ P * J) (x : 𝓞 K) :
    ∑ q : 𝓞 K ⧸ P, block a P J z q x = withinClass a J x := by
  by_cases hx : x ∈ J
  · obtain ⟨q,hq,he⟩ := offset_cover hJ hP hz hne hx
    rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ _)]
    · exact if_pos hq
    · exact fun r _ hr ↦ if_neg fun h ↦ hr (he r h)
  · simp only [block,withinClass,idx_out ha hx,ite_self,Finset.sum_const_zero]

theorem block_series (ha : Coef a) (hJ : J ≠ 0) (hP : Prime P)
    [Fintype (𝓞 K ⧸ P)] {z : 𝓞 K} (hz : z ∈ J) (hne : z ∉ P * J) {s : ℝ}
    (hs : 1 < s) :
    ∑ q : 𝓞 K ⧸ P, series (block a P J z q) s = series (withinClass a J) s := by
  have h := hasSum_sum (s := Finset.univ)
    (f := fun q x ↦ summand (block a P J z q) x s)
    (a := fun q ↦ series (block a P J z q) s)
    (fun q _ ↦ ((ha.block P J z q).sum hs).hasSum)
  exact (h.congr_fun (g := fun x ↦ summand (withinClass a J) x s) (by
    intro x
    simp only [summand,← Finset.sum_mul,block_sum ha hJ hP hz hne])).tsum_eq.symm

theorem Stable.block_limit (h : Stable a M) (ha : Coef a) (hJ : J ≠ 0)
    {z : 𝓞 K} (hz : z ∈ M * J) (q : 𝓞 K ⧸ P) :
    Limit (fun s ↦ series (withinClass (part P a) J) s - series (block a P J z q) s) := by
  apply translate ((ha.part P).bdd J) (ha.block P J z q) (offset z q)
  intro x hc
  rw [withinClass,block,add_sub_cancel_right]
  by_cases hx : x ∈ J
  · simp only [part,idx_dvd hJ hx,h J hJ x hx _ (offset_mem hz q) hc]
  · rw [idx_out (ha.part P) hx,if_neg (fun e ↦ hx (Ideal.mul_le_left e))]

end BUFM.Cheb
end


end


-- ChClassLimit
section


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


variable {a : Ideal (𝓞 K) → ℂ} {P M : Ideal (𝓞 K)}

theorem Limit.sum {X : Type*} [Fintype X] {f : X → ℝ → ℂ}
    (h : ∀ i, Limit (f i)) : Limit (fun s ↦ ∑ i, f i s) := by
  unfold Limit at h
  choose c hc using h
  exact ⟨_,tendsto_finset_sum (f := f) (a := c) _ fun i _ ↦ hc i⟩

theorem Limit.congr {f g : ℝ → ℂ} (h : Limit f) (e : ∀ s, 1 < s → f s = g s) :
    Limit g := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,hc.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Ioi 1,self_mem_nhdsWithin,e⟩)⟩

theorem residue_finite (hP : P ≠ 0) : Finite (𝓞 K ⧸ P) :=
  (Ideal.absNorm_ne_zero_iff P).mp (mt Ideal.absNorm_eq_zero_iff.mp hP)

theorem N_card (P : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ P)] :
    (N P : ℂ) = Fintype.card (𝓞 K ⧸ P) := by
  rw [N,Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card,Complex.ofReal_natCast]

theorem Stable.single (h : Stable a M) (ha : Coef a) (hJ : J ≠ 0)
    (hP : Prime P) (hM : ¬P ∣ M) :
    Limit (fun s ↦ series (withinClass a J) s - (N P : ℂ) * series (withinClass (part P a) J) s) := by
  letI : Finite (𝓞 K ⧸ P) := residue_finite hP.ne_zero
  letI := Fintype.ofFinite (𝓞 K ⧸ P)
  obtain ⟨z,hz,hn⟩ := exists_mark hJ hM
  have ht : z ∈ J := Ideal.mul_le_left hz
  obtain ⟨c,hc⟩ := Limit.sum (fun q : 𝓞 K ⧸ P ↦ h.block_limit ha hJ hz q)
  refine Limit.congr ⟨-c,hc.neg⟩ ?_
  intro s hs
  rw [Finset.sum_sub_distrib,block_series ha hJ hP ht hn hs,neg_sub,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,N_card]

theorem Stable.weighted (h : Stable a M) (ha : Coef a) (hJ : J ≠ 0)
    (hP : Prime P) (hM : ¬P ∣ M) :
    Limit (fun s ↦ sumClass a s J - (N P : ℂ) * sumClass (part P a) s J) := by
  obtain ⟨c,hc⟩ := h.single ha hJ hP hM
  have hn : Tendsto (fun s : ℝ ↦ ((N J ^ s : ℝ) : ℂ)) (𝓝[>] 1) (𝓝 (↑(N J ^ (1 : ℝ)))) :=
    (Complex.continuous_ofReal.tendsto _).comp
      ((Real.continuousAt_const_rpow (N_pos hJ).ne').tendsto.mono_left nhdsWithin_le_nhds)
  refine Limit.congr ⟨_,hn.mul hc⟩ ?_
  intro s _
  unfold sumClass
  ring

theorem Stable.difference (h : Stable a M) (ha : Coef a) (hP : Prime P) (hM : ¬P ∣ M) :
    Limit (fun s ↦ Dirichlet a s - (N P : ℂ) * Dirichlet (part P a) s) := by
  apply (Limit.sum (fun c : ClassGroup (𝓞 K) ↦ h.weighted ha (rep_ne c) hP hM)).congr
  intro s hs
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,ha.decompose hs,(ha.part P).decompose hs]

end BUFM.Cheb
end

end


-- ChDirichlet
section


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


variable {a : Ideal (𝓞 K) →*₀ ℂ} {P M : Ideal (𝓞 K)}

theorem contribution_mul (a : Ideal (𝓞 K) →*₀ ℂ) (s : ℝ) (I J : Ideal (𝓞 K)) :
    contribution a s (I * J) = contribution a s I * contribution a s J := by
  unfold contribution
  rw [map_mul,N_mul,Real.mul_rpow (N_nn _) (N_nn _),Complex.ofReal_mul]
  ring

@[simp] theorem contribution_one (a : Ideal (𝓞 K) →*₀ ℂ) (s : ℝ) :
    contribution a s 1 = 1 := by simp only [contribution,map_one,N_one, Real.one_rpow,
      Complex.ofReal_one, mul_one]

@[simp] theorem contribution_zero (a : Ideal (𝓞 K) →*₀ ℂ) (s : ℝ) :
    contribution a s 0 = 0 := by rw [contribution,map_zero,zero_mul]

theorem Coef.part_mul (ha : Coef a) (hP : P ≠ 0) {s : ℝ} (hs : 1 < s) :
    Dirichlet (Cheb.part P a) s = contribution a s P * Dirichlet a s := by
  have hi : Function.Injective (fun I ↦ P * I) := fun _ _ e ↦ mul_left_cancel₀ hP e
  have hr : Function.support (contribution (Cheb.part P a) s) ⊆ range (fun I ↦ P * I) := by
    intro I h
    by_contra hn
    apply h
    rw [contribution,Cheb.part,if_neg (show ¬P ∣ I from fun ⟨J,hJ⟩ ↦ hn ⟨J,hJ.symm⟩),zero_mul]
  rw [Dirichlet,← hi.tsum_eq hr]
  apply HasSum.tsum_eq
  apply ((ha.sum hs).hasSum.mul_left (contribution a s P)).congr_fun
  intro I
  rw [← contribution_mul]
  simp only [contribution,Cheb.part, if_pos (dvd_mul_right _ _)]

theorem Stable.factor (h : Stable a M) (ha : Coef a) (hP : Prime P) (hM : ¬P ∣ M) :
    Limit (fun s ↦ (1 - a P * ((N P ^ (1-s) : ℝ) : ℂ)) * Dirichlet a s) := by
  apply (h.difference ha hP hM).congr
  intro s hs
  rw [ha.part_mul hP.ne_zero hs,contribution,sub_eq_add_neg (1:ℝ) s,Real.rpow_add (N_pos hP.ne_zero),
    Real.rpow_one,Complex.ofReal_mul]
  ring

theorem Stable.regular (h : Stable a M) (ha : Coef a) (hP : Prime P) (hM : ¬P ∣ M)
    (hne : a P ≠ 1) : Limit (Dirichlet a) := by
  have hn : Tendsto (fun s : ℝ ↦ 1 - a P * ((N P ^ (1-s) : ℝ) : ℂ)) (𝓝[>] 1)
      (𝓝 (1 - a P)) := by
    have hp : Continuous (fun t : ℝ ↦ N P ^ t) :=
      continuous_iff_continuousAt.mpr fun _ ↦ Real.continuousAt_const_rpow (N_pos hP.ne_zero).ne'
    have hq : Continuous (fun s : ℝ ↦ 1 - a P * ((N P ^ (1-s) : ℝ) : ℂ)) :=
      continuous_const.sub (continuous_const.mul
        (Complex.continuous_ofReal.comp (hp.comp (continuous_const.sub continuous_id'))))
    simpa using ((hq.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1)))
  have h0 : 1 - a P ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  obtain ⟨c,hc⟩ := h.factor ha hP hM
  refine ⟨_,(hc.div hn h0).congr' ?_⟩
  filter_upwards [hn.eventually_ne h0] with s hs
  exact mul_div_cancel_left₀ _ hs

end BUFM.Cheb
end


end


-- ChSieve
section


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

universe v
variable {a : Ideal (𝓞 K) →*₀ ℂ} {ι : Type v} {p : ι → Ideal (𝓞 K)}

def avoids (p : ι → Ideal (𝓞 K)) (t : Finset ι) (I : Ideal (𝓞 K)) :=
  ∀ i ∈ t, ¬ p i ∣ I

theorem avoids_mul (hp : ∀ i, Prime (p i)) (t : Finset ι) (I J : Ideal (𝓞 K)) :
    avoids p t (I * J) ↔ avoids p t I ∧ avoids p t J := by
  constructor
  · intro h
    exact ⟨fun i hi hd ↦ h i hi (dvd_mul_of_dvd_left hd _),
      fun i hi hd ↦ h i hi (dvd_mul_of_dvd_right hd _)⟩
  · exact fun ⟨h,g⟩ i hi hd ↦ ((hp i).dvd_or_dvd hd).elim (h i hi) (g i hi)

def sift (hp : ∀ i, Prime (p i)) (t : Finset ι) (a : Ideal (𝓞 K) →*₀ ℂ) :
    Ideal (𝓞 K) →*₀ ℂ where
  toFun I := if avoids p t I then a I else 0
  map_zero' := by rw [map_zero,ite_self]
  map_one' := by rw [if_pos (show avoids p t 1 from fun i _ ↦ (hp i).not_dvd_one),map_one]
  map_mul' I J := by rw [avoids_mul hp,map_mul]; split_ifs <;> simp_all

theorem sift_apply (hp : ∀ i, Prime (p i)) (t : Finset ι) (a : Ideal (𝓞 K) →*₀ ℂ)
    (I : Ideal (𝓞 K)) :
    sift hp t a I = if avoids p t I then a I else 0 := rfl

theorem Coef.sifted (ha : Coef a) (hp : ∀ i, Prime (p i)) (t : Finset ι) :
    Coef (sift hp t a) := by
  refine ⟨map_zero _,fun I ↦ ?_⟩
  rw [sift_apply]
  split
  · exact ha.le _
  · simp

theorem sift_insert (hp : ∀ i, Prime (p i)) (t : Finset ι) (j : ι) (s : ℝ) (I : Ideal (𝓞 K)) :
    contribution (sift hp (insert j t) a) s I = contribution (sift hp t a) s I -
      contribution (part (p j) (sift hp t a)) s I := by
  have h : avoids p (insert j t) I ↔ (¬ p j ∣ I) ∧ avoids p t I := by simp [avoids]
  unfold contribution part
  simp only [sift_apply,h]
  by_cases h' : p j ∣ I <;> simp [h']

theorem Coef.sieve (ha : Coef a) (hp : ∀ i, Prime (p i)) (hi : Function.Injective p)
    {s : ℝ} (hs : 1 < s) (t : Finset ι) :
    Dirichlet (sift hp t a) s =
      (∏ i ∈ t, (1 - contribution a s (p i))) * Dirichlet a s := by
  induction t using Finset.induction_on with
  | empty =>
    have h : sift hp ∅ a = a := by ext I; simp [sift_apply,avoids]
    rw [h, Finset.prod_empty, one_mul]
  | @insert j t hj ih =>
    have e : avoids p t (p j) := fun i h hd ↦ hj (hi (associated_iff_eq.mp
      (((hp i).dvd_prime_iff_associated (hp j)).mp hd)) ▸ h)
    have eq : contribution (sift hp t a) s (p j) = contribution a s (p j) := by
      rw [contribution,sift_apply,if_pos e]; rfl
    have hc := ha.sifted hp t
    have hn := (hc.sum hs).hasSum.sub ((hc.part (p j)).sum hs).hasSum
    have hZ : Dirichlet (sift hp (insert j t) a) s = Dirichlet (sift hp t a) s -
        Dirichlet (Cheb.part (p j) (sift hp t a)) s :=
      (hn.congr_fun (g := contribution (sift hp (insert j t) a) s)
        (sift_insert hp t j s)).tsum_eq
    rw [hZ,hc.part_mul (hp j).ne_zero hs,eq,ih,Finset.prod_insert hj]
    ring

end BUFM.Cheb
end

end


-- ChEuler
section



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

universe v
variable {a : Ideal (𝓞 K) →*₀ ℂ} {ι : Type v} {p : ι → Ideal (𝓞 K)}

def Covers (a : Ideal (𝓞 K) →*₀ ℂ) (p : ι → Ideal (𝓞 K)) : Prop :=
  ∀ P : Ideal (𝓞 K), Prime P → a P ≠ 0 → ∃ i, p i = P

theorem Covers.dvd (h : Covers a p) (hI : a I ≠ 0) (hne : I ≠ 1) :
    ∃ i, p i ∣ I := by
  have hn : ¬ IsUnit I := by rwa [Ideal.isUnit_iff,← Ideal.one_eq_top]
  obtain ⟨P,hP,hd⟩ := WfDvdMonoid.exists_irreducible_factor hn
    (show I ≠ 0 from fun e ↦ hI (e ▸ map_zero a))
  have h0 : a P ≠ 0 := by
    obtain ⟨J,hJ⟩ := hd
    intro e
    exact hI (by rw [hJ,map_mul,e,zero_mul])
  obtain ⟨i,rfl⟩ := h P (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP) h0
  exact ⟨i,hd⟩

theorem Covers.eventual (h : Covers a p) (hp : ∀ i, Prime (p i)) (s : ℝ)
    (I : Ideal (𝓞 K)) :
    ∀ᶠ t : Finset ι in atTop,
      contribution (sift hp t a) s I = if I = 1 then (1:ℂ) else 0 := by
  by_cases he : I = 1
  · subst I
    exact Eventually.of_forall fun _ ↦ by rw [contribution_one,if_pos rfl]
  rw [if_neg he]
  by_cases h0 : a I = 0
  · exact Eventually.of_forall fun _ ↦ by rw [contribution,sift_apply,h0,ite_self,zero_mul]
  obtain ⟨i,hi⟩ := h.dvd h0 he
  filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with t ht
  rw [contribution,sift_apply,if_neg (show ¬avoids p t I from
    fun hx ↦ hx i (ht (Finset.mem_singleton_self i)) hi),zero_mul]

theorem Covers.sift_limit (h : Covers a p) (ha : Coef a) (hp : ∀ i, Prime (p i)) {s : ℝ}
    (hs : 1 < s) :
    Tendsto (fun t : Finset ι ↦ Dirichlet (sift hp t a) s) atTop (𝓝 1) := by
  let f := fun t I ↦ contribution (sift hp t a) s I
  let g := fun I : Ideal (𝓞 K) ↦ if I = 1 then (1:ℂ) else 0
  have ht : Tendsto (∑' I, f · I) atTop (𝓝 (∑' I, g I)) := by
    apply tendsto_tsum_of_dominated_convergence (ha.sum hs).norm
    · intro I
      exact tendsto_const_nhds.congr' ((h.eventual hp s I).mono (fun _ e ↦ e.symm))
    · filter_upwards with t I
      change ‖contribution (sift hp t a) s I‖ ≤ _
      rw [contribution,sift_apply]
      split
      · exact le_rfl
      · rw [zero_mul,norm_zero]; exact norm_nonneg _
  have he : (∑' I, g I) = 1 := by simp [g]
  rw [he] at ht
  exact ht

theorem Covers.euler (h : Covers a p) (ha : Coef a) (hp : ∀ i, Prime (p i))
    (hi : Function.Injective p) {s : ℝ} (hs : 1 < s) :
    HasProd (fun i ↦ (1 - contribution a s (p i))⁻¹) (Dirichlet a s) := by
  have ht := (h.sift_limit ha hp hs).inv₀ one_ne_zero
  rw [inv_one] at ht
  have hz : Dirichlet a s ≠ 0 := by
    intro he
    have h₀ : Tendsto (fun t : Finset ι ↦ Dirichlet (sift hp t a) s) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun t ↦ by
        change 0 = Dirichlet (sift hp t a) s
        rw [ha.sieve hp hi hs,he,mul_zero])
    exact zero_ne_one (tendsto_nhds_unique h₀ (h.sift_limit ha hp hs))
  have hv := ht.const_mul (Dirichlet a s)
  rw [mul_one] at hv
  apply hv.congr'
  filter_upwards with t
  simp only [Pi.inv_apply,ha.sieve hp hi hs,Finset.prod_inv_distrib,mul_inv_rev]
  rw [← mul_assoc,mul_inv_cancel₀ hz,one_mul]

end BUFM.Cheb
end


end


-- ChPole
section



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


theorem slope_limit {b : ℝ} (hb : 1 < b) :
    Tendsto (fun s : ℝ ↦ (1 - b ^ (1-s)) / (s-1)) (𝓝[>] 1) (𝓝 (Real.log b)) := by
  have hp : 0 < b := by linarith
  have h : HasDerivAt (fun s : ℝ ↦ 1 - b ^ (1-s)) (Real.log b) 1 := by
    have h' := ((((hasDerivAt_id' (1:ℝ)).const_sub 1).const_mul (Real.log b)).exp).const_sub 1
    simpa only [Real.rpow_def_of_pos hp,sub_self,mul_zero,Real.exp_zero,one_mul,mul_neg,
      mul_one,neg_neg] using h'
  refine ((hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsGT_le_nhdsNE (1:ℝ))).congr' ?_
  exact Eventually.of_forall fun s ↦ by simp [slope_def_field]

theorem cslope_limit {b : ℝ} (hb : 1 < b) :
    Tendsto (fun s : ℝ ↦ (1 - ((b ^ (1-s) : ℝ) : ℂ)) / ((s : ℂ)-1))
      (𝓝[>] 1) (𝓝 (↑(Real.log b))) := by
  simpa only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one] using
    (Complex.continuous_ofReal.tendsto _).comp (slope_limit hb)

def polar (L : ℝ → ℂ) (s : ℝ) := ((s : ℂ) - 1) * L s

theorem depolarize {b : ℝ} (hb : 1 < b) {L : ℝ → ℂ}
    (h : Limit fun s ↦ (1 - ((b ^ (1-s) : ℝ) : ℂ)) * L s) : Limit (polar L) := by
  have h0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hb).ne'
  obtain ⟨c,hc⟩ := h
  refine ⟨_,(hc.div (cslope_limit hb) h0).congr' ?_⟩
  filter_upwards [(cslope_limit hb).eventually_ne h0] with s hs
  have hn : 1 - ((b ^ (1-s) : ℝ) : ℂ) ≠ 0 := left_ne_zero_of_mul
    (show (1 - ((b ^ (1-s) : ℝ) : ℂ)) * ((s:ℂ)-1)⁻¹ ≠ 0 by rwa [← div_eq_mul_inv])
  change (1 - ((b ^ (1-s) : ℝ) : ℂ)) * L s / ((1 - ((b ^ (1-s) : ℝ) : ℂ)) / ((s:ℂ)-1)) = _
  rw [div_div_eq_mul_div,mul_assoc,mul_div_cancel_left₀ _ hn,mul_comm]
  rfl

theorem Stable.polar {a : Ideal (𝓞 K) →*₀ ℂ} {M P : Ideal (𝓞 K)}
    (h : Stable a M) (ha : Coef a) (hP : Prime P) (hM : ¬ P ∣ M)
    (hp : 1 < N P) (ht : a P = 1) : Limit (Cheb.polar (Dirichlet a)) := by
  apply depolarize hp
  simpa only [ht,one_mul] using h.factor ha hP hM

end BUFM.Cheb
end


end


-- ChBox
section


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


abbrev Ix (K : Type u) [Field K] [NumberField K] := Free.ChooseBasisIndex ℤ (𝓞 K)
abbrev Box (K : Type u) [Field K] [NumberField K] (k : ℕ) := Ix K → Fin (2^k)

def size (K : Type u) [Field K] [NumberField K] := ∑ i, H (RingOfIntegers.basis K i)
def center (K : Type u) [Field K] [NumberField K] := (exists_nat_gt (5 * size K + 1)).choose

theorem center_gt (K : Type u) [Field K] [NumberField K] :
    5 * size K + 1 < (center K : ℝ) := (exists_nat_gt _).choose_spec

theorem size_nn (K : Type u) [Field K] [NumberField K] : 0 ≤ size K :=
  Finset.sum_nonneg (fun _ _ ↦ nnH _)

theorem card_box (K : Type u) [Field K] [NumberField K] (k : ℕ) :
    Fintype.card (Box K k) = (2^k)^deg K := by
  unfold Box Ix
  rw [Fintype.card_fun,Fintype.card_fin,← finrank_eq_card_chooseBasisIndex,
    RingOfIntegers.rank]

variable {k l : ℕ}

def point (v : Box K k) : 𝓞 K :=
  (RingOfIntegers.basis K).equivFun.symm (fun i ↦ (v i).val)

theorem point_inj : Function.Injective (point (K:=K) (k:=k)) := by
  intro x y he
  have e := (RingOfIntegers.basis K).equivFun.symm.injective he
  funext i
  exact Fin.ext (Int.ofNat_inj.mp (congrFun e i))

def sample (v : Box K k) : 𝓞 K := ↑(center K * 2^k) + point v

theorem H_sum {α : Type*} (t : Finset α) (f : α → 𝓞 K) :
    H (∑ i ∈ t, f i) ≤ ∑ i ∈ t, H (f i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (H_add _ _).trans (add_le_add le_rfl ih)

theorem arch_nat (n : ℕ) (w : InfinitePlace K) : w ((n : 𝓞 K) : K) = n := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_natCast,← w.norm_embedding_eq, map_natCast]
  simp

@[simp] theorem H_nat (n : ℕ) : H (n : 𝓞 K) = n := by
  obtain ⟨w,hw⟩ := peak (n : 𝓞 K)
  exact hw.trans (arch_nat n w)

@[simp] theorem low_nat (n : ℕ) : low (n : 𝓞 K) = n := by
  obtain ⟨w,hw⟩ := trough (n : 𝓞 K)
  exact hw.trans (arch_nat n w)

theorem H_point (v : Box K k) : H (point v) ≤ size K * 2^k := by
  rw [point,Basis.equivFun_symm_apply,size,Finset.sum_mul]
  refine (H_sum _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [natCast_zsmul, nsmul_eq_mul]
  apply (H_mul _ _).trans
  rw [H_nat,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (v i).isLt.le) (nnH _)

theorem sample_H (v : Box K k) : H (sample v) ≤ (center K + size K) * 2^k := by
  apply (H_add _ _).trans
  rw [H_nat,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,add_mul]
  exact add_le_add le_rfl (H_point _)

theorem sample_low (v : Box K k) : ((center K : ℝ) - size K) * 2^k ≤ low (sample v) := by
  have h := low_shift (↑(center K * 2^k) : 𝓞 K) (sample v)
  unfold sample at *
  rw [low_nat, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,shiftH] at h
  linarith only [h,H_point v]

theorem sample_ne (v : Box K k) : sample v ≠ 0 := by
  have h := (mul_pos (show 0 < (center K : ℝ) - size K by
    linarith [center_gt K,size_nn K]) (by positivity : (0:ℝ) < 2^k)).trans_le (sample_low v)
  intro he
  rw [he,show low (0:𝓞 K) = 0 by simpa using (low_nat (K:=K) 0)] at h
  exact lt_irrefl _ h

theorem sample_good (v : Box K k) : Good (3/2) (sample v) := by
  apply (sample_H v).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (sample_low v) (by norm_num : (0:ℝ) ≤ 3/2))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [center_gt K]) (by positivity)

theorem sample_lt (v : Box K k) (w : Box K l) (h : k < l) :
    H (sample v) < H (sample w) := by
  have ht : (2:ℝ)^k * 2 ≤ 2^l := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) h
  apply lt_of_le_of_lt (sample_H v)
  apply lt_of_lt_of_le _ ((sample_low w).trans
    ((low_le_least _).trans (least_le_H _)))
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left ht
    (by linarith [center_gt K,size_nn K] : 0 ≤ (center K:ℝ) - size K))
  rw [mul_comm ((2:ℝ)^k),← mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith [center_gt K,size_nn K]) (by positivity)

def select (v : Σ k, Box K k) := sample v.2

theorem select_inj (K : Type u) [Field K] [NumberField K] : Function.Injective (select (K:=K)) := by
  rintro ⟨k,v⟩ ⟨l,w⟩ h
  change sample v = sample w at h
  rcases lt_trichotomy k l with h'|rfl|h'
  · exact ((sample_lt v w h').ne (congrArg H h)).elim
  · exact congrArg (Sigma.mk k) (point_inj (add_left_cancel h))
  · exact ((sample_lt w v h').ne (congrArg H h.symm)).elim

end BUFM.Cheb
end



end
