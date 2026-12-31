import DiscExtraction
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Preparation on a smaller nonarchimedean disc

A direct proof by isolating one dominant coefficient at an intermediate
radius and iterating division by its monomial in bounded power series.
No noetherianity or discrete valuation is used.
-/

set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

/-- Remove the coefficients of degree less than n and shift down by n. -/
def high (n : ℕ) (f : K⟦X⟧) : K⟦X⟧ := mk fun j ↦ coeff K (j+n) f

theorem high_at (n j : ℕ) (f : K⟦X⟧) :
    coeff K j (high n f) = coeff K (j+n) f := coeff_mk _ _

theorem high_sub (n : ℕ) (f g : K⟦X⟧) :
    high n (f-g) = high n f - high n g := by
  ext l
  rw [high_at,map_sub,map_sub,high_at,high_at]

theorem high_add (n : ℕ) (f g : K⟦X⟧) :
    high n (f+g) = high n f + high n g := by
  ext l
  rw [high_at,map_add,map_add,high_at,high_at]

theorem high_pow (n : ℕ) (f : K⟦X⟧) : high n (X^n*f) = f := by
  ext l
  rw [high_at,coeff_X_pow_mul]

theorem polynomial_high (h : high n f = 1) : f = (trunc (n+1) f : K⟦X⟧) := by
  ext j
  rw [Polynomial.coeff_coe,coeff_trunc]
  split
  · rfl
  · next lt =>
      rw [show j = j-n+n by omega, ← high_at,h,coeff_one,if_neg (by omega)]

theorem Ball.high (h : Ball D f) (n : ℕ) : Ball D (high n f) :=
  fun i ↦ by rw [high_at]; exact h _

def coordLimit (x : ℕ → K⟦X⟧) (y : K⟦X⟧) : Prop :=
  ∀ j, Tendsto (fun l ↦ coeff K j (x l)) atTop (𝓝 (coeff K j y))

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

def step (n : ℕ) (h x : K⟦X⟧) := 1 - high n (h*x)

theorem step_bound (h : Ball D f) (hg : Ball 1 g) (n : ℕ) :
    Ball D (step n f g - 1) := by
  intro j
  rw [step,sub_right_comm,sub_self,zero_sub,map_neg,norm_neg]
  simpa only [mul_one] using (h.mul hg).high n j

theorem step_dist (h : Ball D f) {x y : K⟦X⟧} (he : Ball E (x-y)) (n : ℕ) :
    Ball (D*E) (step n f x - step n f y) := by
  intro j
  rw [step, step,sub_sub_sub_cancel_left,map_sub,norm_sub_rev,← map_sub,← high_sub,← mul_sub]
  exact (h.mul he).high n j

theorem step_limit {x : ℕ → K⟦X⟧} (h : coordLimit x g) (n : ℕ) :
    coordLimit (fun a ↦ step n f (x a)) (step n f g) := by
  intro j
  simp only [step,map_sub,high_at,coeff_mul]
  apply Tendsto.sub tendsto_const_nhds
  apply tendsto_finset_sum
  intro i _
  exact tendsto_const_nhds.mul (h _)

variable [CompleteSpace K]

theorem converges {x : ℕ → K⟦X⟧}
    (hD : D < 1) (h : ∀ l, Ball (D^(l+1)) (x l - x (l+1))) :
    ∃ y, coordLimit x y := by
  have H (i : ℕ) : CauchySeq (fun l ↦ coeff K i (x l)) := by
    apply cauchySeq_of_le_geometric D D hD
    intro l
    rw [dist_eq_norm,← map_sub,← pow_succ']
    exact h _ _
  choose y hy using fun i ↦ cauchySeq_tendsto_of_complete (H i)
  exact ⟨mk y, fun j ↦ by rw [coeff_mk];exact hy j⟩

theorem contract (h : Ball D f) (hd : D < 1) (n : ℕ) :
    ∃ y : K⟦X⟧, Ball D (y-1) ∧ y = step n f y := by
  let x : ℕ → K⟦X⟧ := Nat.rec 1 (fun _ v ↦ step n f v)
  have hx (l : ℕ) : x (l+1) = step n f (x l) := rfl
  have hu (l : ℕ) : Ball 1 (x l) := by
    induction l with
    | zero => exact unit_bound
    | succ l ih => exact from_diff (step_bound h ih n) hd.le
  have he (l : ℕ) : Ball (D^(l+1)) (x l - x (l+1)) := by
    induction l with
    | zero =>
        intro j
        rw [zero_add,pow_one,map_sub,norm_sub_rev,← map_sub]
        exact step_bound h (hu 0) n j
    | succ l ih =>
        rw [pow_succ']
        exact step_dist h ih n
  obtain ⟨y,hy⟩ := converges hd he
  have hh (j : ℕ) := (hy j).comp (tendsto_add_atTop_nat 1)
  refine ⟨y,?_,?_⟩
  · intro i
    rw [map_sub]
    apply le_of_tendsto ((hh i).sub tendsto_const_nhds).norm
    exact Eventually.of_forall fun l ↦ by
      change ‖coeff K i (x (l+1)) - coeff K i 1‖ ≤ D
      rw [← map_sub]
      exact step_bound h (hu l) n i
  ext j
  exact tendsto_nhds_unique (hh j) (step_limit (f:=f) hy n j)

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

/-- A unit in the ring of power series with bounded coefficients. -/
structure Dominant (f : K⟦X⟧) : Prop where
  nz : constantCoeff K f ≠ 0
  bound : Ball ‖constantCoeff K f‖ f

theorem Dominant.const (ha : a ≠ 0) : Dominant (C K a) := by
  constructor
  · simpa using ha
  · simpa using const_bound (le_refl ‖a‖)

theorem Dominant.mul (hf : Dominant f) (hg : Dominant g) : Dominant (f*g) := by
  constructor
  · rw [map_mul]
    exact mul_ne_zero hf.nz hg.nz
  · rw [map_mul,norm_mul]
    exact hf.bound.mul hg.bound

theorem Ball.rescale {z : K} (hf : Ball D f) (hz : ‖z‖ ≤ 1) :
    Ball D (PowerSeries.rescale z f) := by
  intro i
  rw [coeff_rescale,norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans (hf i)

theorem const_rescale (a : K) (f : K⟦X⟧) : constantCoeff K (rescale a f) = constantCoeff K f := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul, coeff_zero_eq_constantCoeff_apply]

theorem Dominant.rescale (hf : Dominant f) (ha : ‖a‖ ≤ 1) :
    Dominant (PowerSeries.rescale a f) :=
  ⟨by rw [const_rescale];exact hf.nz,by rw [const_rescale];exact hf.bound.rescale ha⟩

theorem Dominant.normalize (hf : Dominant f) : Ball 1 (C K (constantCoeff K f)⁻¹ * f) := by
  have h := (const_bound (le_refl ‖(constantCoeff K f)⁻¹‖)).mul hf.bound
  rw [norm_inv,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf.nz)] at h
  exact h

theorem Dominant.inv (hf : Dominant f) : Dominant f⁻¹ := by
  let x := constantCoeff K f
  have h : x ≠ 0 := hf.nz
  have hm := PowerSeries.mul_inv_cancel f h
  have hz : constantCoeff K f⁻¹ = x⁻¹ := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_inv,if_pos rfl]
  refine ⟨by rw [hz];exact inv_ne_zero h,?_⟩
  have h0 : constantCoeff K (C K x⁻¹ * f) = 1 := by simp [x,hf.nz]
  have hu := hf.normalize.inv h0
  rw [hz]
  suffices f⁻¹ = C K x⁻¹ * (C K x⁻¹ * f)⁻¹ by
    rw [this]
    simpa only [mul_one] using (const_bound (le_refl ‖x⁻¹‖)).mul hu
  have hh := PowerSeries.mul_inv_cancel (C K x⁻¹ * f) (show _ ≠ 0 by rw [h0];exact one_ne_zero)
  calc
    _ = f⁻¹ * ((C K x⁻¹ * f) * (C K x⁻¹ * f)⁻¹) := by rw [hh,mul_one]
    _ = f*f⁻¹ * (C K x⁻¹ * (C K x⁻¹*f)⁻¹) := by ring
    _ = _ := by rw [hm,one_mul]

theorem dominant_near (h : Ball D (f-1)) (hd : D < 1) : Dominant f := by
  have t := h 0
  rw [map_sub,coeff_zero_eq_constantCoeff_apply, coeff_zero_one] at t
  have he : ‖constantCoeff K f‖ = 1 := by
    apply le_antisymm
    · rw [← coeff_zero_eq_constantCoeff_apply]
      exact from_diff h hd.le 0
    by_contra! hi
    have hz := norm_add_le_max (1 - constantCoeff K f) (constantCoeff K f)
    rw [sub_add_cancel,norm_one,norm_sub_rev] at hz
    exact (not_lt.mpr hz) (max_lt (t.trans_lt hd) hi)
  exact ⟨norm_ne_zero_iff.mp (he ▸ one_ne_zero), by rw [he];exact from_diff h hd.le⟩

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

def Prepared (f : K⟦X⟧) : Prop := ∃ (P : Polynomial K) (v : K⟦X⟧), Dominant v ∧ f = P*v

theorem rescale_constant (a b : K) : rescale b (C K a) = C K a := by
  ext i
  rw [coeff_rescale,coeff_C]
  by_cases h : i = 0
  · simp [h]
  · simp [h]

theorem scale_polynomial (a : K) (P : Polynomial K) :
    ∃ Q : Polynomial K, rescale a (P : K⟦X⟧) = (Q : K⟦X⟧) := by
  induction P using Polynomial.induction_on' with
  | add P Q ih ih' =>
      obtain ⟨R,hR⟩ := ih
      obtain ⟨S,hS⟩ := ih'
      exact ⟨R+S,by rw [Polynomial.coe_add,Polynomial.coe_add,map_add,hR,hS]⟩
  | monomial n b =>
      refine ⟨Polynomial.C b*(Polynomial.C a*Polynomial.X)^n,?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_C,
        Polynomial.coe_pow,Polynomial.coe_X,map_mul,rescale_constant,map_pow,rescale_X,
        Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_mul,Polynomial.coe_C,
        Polynomial.coe_C,Polynomial.coe_X]

theorem Prepared.rescale (hf : Prepared f) (ha : ‖a‖ ≤ 1) :
    Prepared (PowerSeries.rescale a f) := by
  obtain ⟨P,v,hv,rfl⟩ := hf
  obtain ⟨Q,h⟩ := scale_polynomial a P
  exact ⟨Q,_,hv.rescale ha,by rw [map_mul,h]⟩

theorem Prepared.mul_unit (hf : Prepared f) (hg : Dominant g) : Prepared (g*f) := by
  obtain ⟨P,v,hv,rfl⟩ := hf
  exact ⟨P,_,hg.mul hv,by ring⟩

theorem prepare [CompleteSpace K] (hd : D < 1) (h : Ball D (f-X^n)) : Prepared f := by
  obtain ⟨y,hy,he⟩ := contract h hd n
  have hx := dominant_near hy hd
  have hh : high n (f*y) = 1 := by
    rw [step,sub_mul,high_sub,high_pow] at he
    exact (show high n (f*y) = 1 by
      have H := sub_eq_iff_eq_add.mp he.symm
      rw [add_sub_cancel] at H
      exact H.symm)
  exact ⟨_,_,hx.inv, by rw [← polynomial_high hh,mul_assoc,PowerSeries.mul_inv_cancel y hx.nz,mul_one]⟩

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

theorem peak (hf : f ≠ 0) (h : Ball D f) (hb : b ≠ 0) (hb' : ‖b‖ < 1) :
    ∃ n : ℕ, 0 < ‖coeff K n (rescale b f)‖ ∧
      (∀ i, ‖coeff K i (rescale b f)‖ ≤ ‖coeff K n (rescale b f)‖) ∧
      (∀ i < n, ‖coeff K i (rescale b f)‖ < ‖coeff K n (rescale b f)‖) := by
  classical
  let F := fun i ↦ ‖coeff K i (rescale b f)‖
  obtain ⟨j,hj⟩ : ∃ j, coeff K j f ≠ 0 := by
    by_contra! ht
    exact hf ((forall_coeff_eq_zero _).mp ht)
  have hp : 0 < F j := by
    unfold F
    rw [coeff_rescale]
    exact norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero _ hb) hj)
  have hl : Tendsto (fun n : ℕ ↦ ‖b‖^n * D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hb').mul_const D
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds hp))
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image (Finset.range (m+j+1)) F
    ⟨j,Finset.mem_range.mpr (by omega)⟩
  have hjr := hr j (Finset.mem_range.mpr (by omega))
  have all (i : ℕ) : F i ≤ F r := by
    by_cases hi : i < m+j+1
    · exact hr i (Finset.mem_range.mpr hi)
    apply le_trans _ hjr
    apply le_trans _ (hm i (by omega)).le
    unfold F
    rw [coeff_rescale,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (h _) (pow_nonneg (norm_nonneg _) _)
  have hex : ∃ n, F r ≤ F n := ⟨r,le_rfl⟩
  have ht := Nat.find_spec hex
  exact ⟨Nat.find hex,(hp.trans_le hjr).trans_le ht, fun i ↦ (all i).trans ht,
    fun i hi ↦ (not_le.mp (Nat.find_min hex hi)).trans_le ht⟩

theorem attenuate [IsAlgClosed K] (hb : b ≠ 0) (hb' : ‖b‖ < 1)
    (ht : D < 1) (n : ℕ) : ∃ z : K, ‖b‖ ≤ ‖z‖ ∧ ‖z‖ < 1 ∧ D < ‖z‖^n := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.mpr hb) n) ht
  have kn : k ≠ 0 := by
    intro he
    rw [he,pow_zero] at hk
    exact not_lt.mpr (pow_le_one₀ (norm_nonneg _) hb'.le) hk
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq b (Nat.pos_of_ne_zero kn)
  have h := congrArg norm hz
  rw [norm_pow] at h
  have h₁ : ‖z‖ < 1 := lt_of_pow_lt_pow_left₀ k zero_le_one (by rw [h,one_pow];exact hb')
  exact ⟨z,by rw [← h];exact pow_le_of_le_one (norm_nonneg _) h₁.le kn, h₁,
    lt_of_pow_lt_pow_left₀ k (pow_nonneg (norm_nonneg _) _) (by rw [pow_right_comm,h];exact hk)⟩

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

theorem strict [IsAlgClosed K] (hb : b ≠ 0) (hb' : ‖b‖ < 1)
    (h₀ : 0 < ‖coeff K n f‖) (h₁ : ∀ i, ‖coeff K i f‖ ≤ ‖coeff K n f‖)
    (h₂ : ∀ i < n, ‖coeff K i f‖ < ‖coeff K n f‖) :
    ∃ (z : K) (d : ℝ), ‖b‖ ≤ ‖z‖ ∧ ‖z‖ < 1 ∧ 0 ≤ d ∧
      d < ‖coeff K n (rescale z f)‖ ∧ ∀ i ≠ n, ‖coeff K i (rescale z f)‖ ≤ d := by
  have low : ∃ e : ℝ, 0 ≤ e ∧ e < ‖coeff K n f‖ ∧ ∀ i < n, ‖coeff K i f‖ ≤ e := by
    by_cases hn : n = 0
    · exact ⟨0,le_rfl,h₀,fun i hi ↦ by omega⟩
    obtain ⟨k,hk,h⟩ := Finset.exists_max_image (Finset.range n) (fun j ↦ ‖coeff K j f‖)
      ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hn)⟩
    exact ⟨_,norm_nonneg _,h₂ k (Finset.mem_range.mp hk),fun i hi ↦ h _ (Finset.mem_range.mpr hi)⟩
  obtain ⟨e,he,he',hl⟩ := low
  obtain ⟨z,hle,hlt,hz⟩ := attenuate hb hb' ((div_lt_one h₀).mpr he') n
  have hz' : 0 < ‖z‖ := (norm_pos_iff.mpr hb).trans_le hle
  let A := ‖coeff K n (rescale z f)‖
  have hA : A = ‖z‖^n * ‖coeff K n f‖ := by unfold A;rw [coeff_rescale,norm_mul,norm_pow]
  have heA : e < A := by rw [hA]; exact (div_lt_iff₀ h₀).mp hz
  refine ⟨z,max e (‖z‖ * A),hle,hlt,le_max_of_le_left he,max_lt heA
    (mul_lt_of_lt_one_left (he.trans_lt heA) hlt),?_⟩
  intro i hi
  rw [coeff_rescale,norm_mul,norm_pow]
  rcases lt_or_gt_of_ne hi with lt | gt
  · exact le_max_of_le_left
      ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hz'.le hlt.le)).trans (hl i lt))
  apply le_max_of_le_right
  rw [hA, ← mul_assoc,← pow_succ']
  exact mul_le_mul (pow_le_pow_of_le_one hz'.le hlt.le gt) (h₁ i) (norm_nonneg _)
    (pow_nonneg hz'.le _)

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

variable [CompleteSpace K]

theorem prepare_at (hd : 0 ≤ D) (h : D < ‖coeff K n f‖)
    (he : ∀ i ≠ n, ‖coeff K i f‖ ≤ D) : Prepared f := by
  let a := coeff K n f
  have ha : 0 < ‖a‖ := hd.trans_lt h
  have hn := norm_pos_iff.mp ha
  have hx : Ball (D / ‖a‖) (C K a⁻¹ * f - X^n) := by
    intro i
    rw [map_sub,coeff_C_mul,coeff_X_pow]
    by_cases hi : i = n
    · subst i
      rw [if_pos rfl, show coeff K n f = a from rfl,inv_mul_cancel₀ hn, sub_self,norm_zero]
      exact div_nonneg hd ha.le
    rw [if_neg hi, sub_zero,norm_mul,norm_inv,mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (he _ hi) ha.le
  have hu := (prepare ((div_lt_one ha).mpr h) hx).mul_unit (Dominant.const hn)
  rwa [← mul_assoc, ← map_mul, mul_inv_cancel₀ hn, map_one,one_mul] at hu

/-- A bounded series becomes a polynomial times a bounded unit on any
strictly smaller disc. This does not require a discrete valuation. -/
theorem preparation [IsAlgClosed K] (hf : Ball D f) (hc : ‖a‖ < 1) :
    Prepared (rescale a f) := by
  by_cases h : f = 0
  · exact ⟨0,_,Dominant.const (one_ne_zero : (1:K) ≠ 0),by simp [h]⟩
  by_cases ha : a = 0
  · exact ⟨Polynomial.C (constantCoeff K f),_,Dominant.const (one_ne_zero : (1:K) ≠ 0),
      by simp [ha]⟩
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a (n:=2) (by decide)
  have hn : b ≠ 0 := by intro hz; rw [hz,zero_pow (by decide : 2 ≠ 0)] at hb;exact ha hb.symm
  have hlt : ‖b‖ < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [← norm_pow,hb,one_pow];exact hc)
  obtain ⟨n,h₀,h₁,h₂⟩ := peak h hf hn hlt
  obtain ⟨z,d,hz,_,hd,he,hf'⟩ := strict hn hlt h₀ h₁ h₂
  have hz' := (norm_pos_iff.mpr hn).trans_le hz
  have hz0 := norm_pos_iff.mp hz'
  have hq : ‖b/z‖ ≤ 1 := by rw [norm_div];exact (div_le_one hz').mpr hz
  have hh := (prepare_at hd he hf').rescale hq
  rwa [rescale_rescale,rescale_rescale,mul_div_cancel₀ _ hz0,← pow_two,hb] at hh

end BUFM.Motion.Disc
end




#print axioms BUFM.Motion.Disc.preparation

