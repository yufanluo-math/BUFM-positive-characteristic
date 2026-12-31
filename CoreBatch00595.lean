import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import CoreBatch00589
import CoreBatch00306
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Instances.Matrix
import Mathlib.Order.Filter.AtTopBot.Prod
import CoreBatch00298
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set


-- PrismSums
section



/-! # The signs and order of deletion in a double boundary and a prism -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w

variable {n : ℕ} {A : Type u} [AddCommGroup A]

theorem cut_sum (i : Fin n) (f : Fin (n+1) → A) :
    ∑ j, f j = (∑ j : Fin n, if j ≤ i then f j.castSucc else 0) +
      ∑ j : Fin n, if i ≤ j then f j.succ else 0 := by
  rw [Fin.sum_univ_succAbove f i.castSucc]
  have eq : f i.castSucc = ∑ j : Fin n, if j = i then f j.castSucc else 0 := by simp
  rw [eq,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with h|h|h
  · rw [Fin.succAbove_castSucc_of_lt i j h,if_neg h.ne,if_pos h.le,if_neg (not_le.mpr h),zero_add,add_zero]
  · subst j
    simp
  rw [Fin.succAbove_castSucc_of_le i j h.le,if_neg h.ne',if_neg (not_le.mpr h),if_pos h.le]

theorem cancel_pairs (F : Fin n → Fin (n+1) → A)
    (h : ∀ i j, i ≤ j → F j i.castSucc = -F i j.succ) : ∑ i, ∑ j, F i j = 0 := by
  have he (i) := cut_sum i (F i)
  simp_rw [he]
  rw [sum_add_distrib,sum_comm,← sum_add_distrib]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun j _ ↦ ?_
  by_cases e : i ≤ j
  · rw [if_pos e,if_pos e,h i j e,neg_add_cancel]
  rw [if_neg e,if_neg e,zero_add]

theorem lower (F : Fin (n+1) → Fin (n+1) → A) :
    (∑ i, ∑ j, if j ≤ i then F i j else 0) =
      (∑ i, F i i) + ∑ a : Fin n, ∑ j : Fin (n+1), if j.val ≤ a.val then F a.succ j else 0 := by
  have he (i) : (∑ j, if j ≤ i then F i j else 0) =
      F i i + ∑ j, if j < i then F i j else 0 := by
    conv_rhs => lhs; rw [show F i i = ∑ j, if j = i then F i j else 0 by simp]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy j i with h|h|h
    · rw [if_pos h.le,if_neg h.ne,if_pos h,zero_add]
    · subst j; simp
    rw [if_neg (not_le.mpr h),if_neg h.ne',if_neg (not_lt.mpr h.le),zero_add]
  simp_rw [he]
  rw [sum_add_distrib,Fin.sum_univ_succ (fun i ↦ ∑ j, if j < i then F i j else 0)]
  simp only [Fin.val_zero,Nat.not_lt_zero,if_false,sum_const_zero,zero_add,Fin.lt_def,Fin.val_succ,Nat.lt_succ_iff]

theorem upper (F : Fin (n+1) → Fin (n+1) → A) :
    (∑ i, ∑ j, if i ≤ j then F i j else 0) =
      (∑ i, F i i) + ∑ a : Fin n, ∑ j : Fin (n+1), if a.val < j.val then F a.castSucc j else 0 := by
  have he (i) : (∑ j, if i ≤ j then F i j else 0) =
      F i i + ∑ j, if i < j then F i j else 0 := by
    conv_rhs => lhs; rw [show F i i = ∑ j, if j = i then F i j else 0 by simp]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h|h|h
    · rw [if_pos h.le,if_neg h.ne',if_pos h,zero_add]
    · subst j; simp
    rw [if_neg (not_le.mpr h),if_neg h.ne,if_neg (not_lt.mpr h.le),zero_add]
  simp_rw [he]
  rw [sum_add_distrib,Fin.sum_univ_castSucc (fun i ↦ ∑ j, if i < j then F i j else 0)]
  have hx : (∑ j, if Fin.last n < j then F (Fin.last n) j else 0) = 0 :=
    sum_eq_zero fun j _ ↦ if_neg (not_lt.mpr (Fin.le_last _))
  rw [hx,add_zero]
  rfl

theorem prism_total (F : Fin (n+1) → Fin (n+2) → A) (G : Fin n → Fin (n+1) → A)
    (D : ℕ → A)
    (h₁ : ∀ i, F i i.castSucc = D i.val)
    (h₂ : ∀ i, F i i.succ = -D (i.val+1))
    (h₃ : ∀ (a : Fin n) (j : Fin (n+1)), j.val ≤ a.val → F a.succ j.castSucc = - G a j)
    (h₄ : ∀ (a : Fin n) (j : Fin (n+1)), a.val < j.val → F a.castSucc j.succ = - G a j) :
    (∑ i, ∑ j, F i j) + (∑ a, ∑ j, G a j) = D 0 - D (n+1) := by
  have he (i) := cut_sum i (F i)
  simp_rw [he]
  rw [sum_add_distrib,lower (fun i j ↦ F i j.castSucc),upper (fun i j ↦ F i j.succ),
    add_add_add_comm,add_assoc]
  have hd : (∑ i, F i i.castSucc) + ∑ i, F i i.succ = D 0 - D (n+1) := by
    simp_rw [h₁,h₂]
    rw [← sum_add_distrib]
    simp_rw [←sub_eq_add_neg]
    exact (Fin.sum_univ_eq_sum_range (fun i ↦ D i - D (i+1)) (n+1)).trans (sum_range_sub' D _)
  rw [hd,add_eq_left,← sum_add_distrib,← sum_add_distrib]
  refine sum_eq_zero fun a _ ↦ ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_eq_zero fun j _ ↦ ?_
  rcases le_or_gt j.val a.val with h|h
  · rw [if_pos h,if_neg (not_lt.mpr h),h₃ a j h,add_zero,neg_add_cancel]
  rw [if_neg (not_le.mpr h),if_pos h,h₄ a j h,zero_add,neg_add_cancel]

end BUFM.Singular

end
end


-- NormalizedSections
section



/-! # Specializing the normalized coefficient map at a torus character -/
noncomputable section
namespace BUFM.PositiveBG.SignedSatake
open scoped Classical
open Module
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 160000
universe u
open BUFM.Control.Adeles.SphericalHecke
variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {L : Subgroup G}

variable {ι : Type}
namespace Chart
variable (D : Chart L ι)

variable [Fintype ι]

def principal (a : Tuple ι) : UnramifiedDatum L where
  B := D.P
  χ := D.normalized a
  trivial := D.normalized_integral a
  iwasawa := D.iwasawa

theorem section_value (a : Tuple ι) (q : G ⧸ L) :
    (D.principal a).sectionValue q.out =
      ULift.up ((D.half (D.index q) : ℂ) * mon (D.index q) a) := rfl

theorem specialize (ho : IsOpen (L : Set G)) (h : Test L) (a : Tuple ι) :
    (D.principal a).transform ho h = ULift.up (evaluate (D.transform ho h) a) := by
  rw [UnramifiedDatum.transform,Test.evaluation,Finsupp.sum_embDomain,
    Finsupp.sum,D.term]
  apply (ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).injective
  rw [map_sum]
  rfl

end Chart

end BUFM.PositiveBG.SignedSatake
end

end


-- SatakeSurjectivity
section




/-! # Inverting the scalar transform at all inducing characters simultaneously -/
noncomputable section
namespace BUFM.PositiveBG.SignedSatake
open scoped Classical
open Module
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 160000
universe u
open BUFM.Control.Adeles.SphericalHecke
variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {L : Subgroup G}

variable {ι : Type} [Fintype ι]

theorem Chamber.onto (C : Chamber L ι) (ho : IsOpen (L : Set G)) (hc : IsCompact (L : Set G))
    (f : Tuple ι → ℂ) (hf : f ∈ Algebra.adjoin ℂ (letter ι))
    (hw : ∀ a b, same a b → f a = f b) :
    ∃ h : Test L, ∀ a, (C.A.principal a).transform ho h = ULift.up (f a) := by
  obtain ⟨c,rfl,hc'⟩ := expand_invariant hf hw
  obtain ⟨t,ht⟩ := C.inversion ho hc c hc'
  refine ⟨t,fun a ↦ ?_⟩
  rw [C.A.specialize,ht]

end BUFM.PositiveBG.SignedSatake
end

end


-- NonarchBlocks
section






/-! # The two-block determinant estimate over an ultrametric field -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.HalfCuts

open Finset Matrix
open scoped Classical
universe u v
set_option maxHeartbeats 1500000

variable {E : Type u} [NormedField E] [IsUltrametricDist E]
variable {J : Type v} [Fintype J] [DecidableEq J]

theorem det_le (A : Matrix J J E) (r : J → ℝ) (hr : ∀ i, 0 ≤ r i)
    (ha : ∀ i j, ‖A i j‖ ≤ r i) : ‖A.det‖ ≤ ∏ i, r i := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (prod_nonneg fun i _ ↦ hr i)
    (fun σ _ ↦ ?_)
  have h : ‖∏ i, A (σ i) i‖ ≤ ∏ i, r i := by
    rw [norm_prod,← Equiv.prod_comp σ r]
    exact prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ ha (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;>
    simpa only [e,Units.smul_def,Units.val_neg,Units.val_one,one_smul,neg_smul,norm_neg] using h

def integral (A : Matrix J J E) : Prop := ∀ i j, ‖A i j‖ ≤ 1

omit [DecidableEq J] in
theorem integral.mul {A B : Matrix J J E} (ha : integral A) (hb : integral B) :
    integral (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun k _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_one₀ (ha i k) (norm_nonneg _) (hb k j)

def probe (π : E) (t : ℕ) (A : Matrix J J E) :=
  (1 - (π^(t+1) • A) * (π^t • A)).det

omit [IsUltrametricDist E] in
theorem rotate (π : E) (t : ℕ) (A B : Matrix J J E) :
    probe π t (A * B) = probe π t (B * A) := by
  unfold probe
  rw [← Matrix.mul_smul, Matrix.mul_assoc]
  rw [Matrix.det_one_sub_mul_comm]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

def cap (π : E) (t : ℕ) (d : J → E) (i : J) : ℝ :=
  max 1 (‖π^t‖ * ‖d i‖)

omit [IsUltrametricDist E] in
theorem cap_le (π : E) (t : ℕ) (d : J → E) {B : Matrix J J E} (hb : integral B)
    (i j : J) : ‖(π^t • (diagonal d * B)) i j‖ ≤ cap π t d i := by
  rw [Matrix.smul_apply, Matrix.diagonal_mul,smul_eq_mul,norm_mul,norm_mul,← mul_assoc]
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hb i j)).trans
    (le_max_right _ _)

omit [IsUltrametricDist E] in
theorem one_le_cap (π : E) (t : ℕ) (d : J → E) (i j : J) :
    ‖(1 : Matrix J J E) i j‖ ≤ cap π t d i := by
  refine le_trans ?_ (le_max_left _ _)
  rw [Matrix.one_apply]
  split <;> simp

theorem probe_integral (π : E) (t : ℕ) (d : J → E) {B : Matrix J J E} (hb : integral B) :
    ‖probe π t (diagonal d * B)‖ ≤ (∏ i, cap π t d i) * (∏ i, cap π (t+1) d i) := by
  let r : J ⊕ J → ℝ := Sum.elim (cap π t d) (cap π (t+1) d)
  have hr (i : J ⊕ J) : 0 ≤ r i := by
    cases i <;> exact zero_le_one.trans (le_max_left _ _)
  have hp : (∏ i, r i) = (∏ i, cap π t d i) * (∏ i, cap π (t+1) d i) := by
    rw [Fintype.prod_sum_type]; rfl
  rw [← hp,probe,← Matrix.det_fromBlocks_one₁₁]
  refine det_le _ r hr (fun i j ↦ ?_)
  cases i with
  | inl i =>
    cases j with
    | inl j => exact one_le_cap π t d i j
    | inr j => exact cap_le π t d hb i j
  | inr i =>
    cases j with
    | inl j => exact cap_le π (t+1) d hb i j
    | inr j => exact one_le_cap π (t+1) d i j

theorem probe_double (π : E) (t : ℕ) (d : J → E) {B C : Matrix J J E}
    (hb : integral B) (hc : integral C) :
    ‖probe π t (B * diagonal d * C)‖ ≤ (∏ i, cap π t d i) * (∏ i, cap π (t+1) d i) := by
  rw [Matrix.mul_assoc,rotate,Matrix.mul_assoc]
  exact probe_integral π t d (hc.mul hb)

end BUFM.PositiveBG.SignedSatake.HalfCuts
end

end


-- NonarchScalars
section


/-! # Exact evaluation on an upper triangular matrix -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.HalfCuts
open Matrix Finset
open scoped Classical
universe u v
set_option maxHeartbeats 1800000

variable {E : Type u} [NormedField E] {π : E} {q : ℝ}

theorem shifted (h : 1 < q) (hp : ‖π‖ = q⁻¹) {a : ℤ} {d : E}
    (hd : ‖d‖ = q^a) (t : ℕ) :
    ‖π^t‖ * ‖d‖ = q^(a - t : ℤ) := by
  rw [norm_pow,hp,hd,inv_pow,zpow_sub₀ (zero_lt_one.trans h).ne',zpow_natCast,
    div_eq_mul_inv,mul_comm]

theorem cap_pow (h : 1 < q) (hp : ‖π‖ = q⁻¹) {a : ℤ} {d : E}
    (hd : ‖d‖ = q^a) (t : ℕ) :
    max 1 (‖π^t‖ * ‖d‖) = q^(a - t : ℤ).toNat := by
  rw [shifted h hp hd]
  by_cases he : a ≤ (t:ℤ)
  · rw [max_eq_left,Int.toNat_eq_zero.mpr (by omega),pow_zero]
    simpa using zpow_le_zpow_right₀ h.le (show a - t ≤ (0:ℤ) by omega)
  · rw [max_eq_right,← zpow_natCast,Int.toNat_of_nonneg (by omega)]
    simpa using zpow_le_zpow_right₀ h.le (show (0:ℤ) ≤ a - t by omega)

variable [IsUltrametricDist E]

theorem scalar (h : 1 < q) (hp : ‖π‖ = q⁻¹) {a : ℤ} {d : E}
    (hd : ‖d‖ = q^a) (t : ℕ) :
    ‖(1:E) - (π^(t+1) * d) * (π^t * d)‖ =
      max 1 (‖π^t‖ * ‖d‖) * max 1 (‖π^(t+1)‖ * ‖d‖) := by
  let x := ‖π^t‖ * ‖d‖
  let y := ‖π^(t+1)‖ * ‖d‖
  have e : (x ≤ 1 ∧ y < 1) ∨ (1 < x ∧ 1 ≤ y) := by
    dsimp [x,y]; rw [shifted h hp hd,shifted h hp hd]
    by_cases he : a ≤ (t:ℤ)
    · left
      exact ⟨by simpa using zpow_le_zpow_right₀ h.le (show a - t ≤ (0:ℤ) by omega),
        by simpa using zpow_lt_zpow_right₀ h (show a - ↑(t+1) < (0:ℤ) by omega)⟩
    · right
      exact ⟨by simpa using zpow_lt_zpow_right₀ h (show (0:ℤ) < a - t by omega),
        by simpa using zpow_le_zpow_right₀ h.le (show (0:ℤ) ≤ a - ↑(t+1) by omega)⟩
  have hn : 1 ≠ y * x ∧ max 1 (y * x) = max 1 x * max 1 y := by
    rcases e with ⟨hx,hy⟩|⟨hx,hy⟩
    · have hc : y * x < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hx) hy
      exact ⟨hc.ne',by rw [max_eq_left hc.le,max_eq_left hx,max_eq_left hy.le,one_mul]⟩
    · have hc : 1 < y * x := hx.trans_le (le_mul_of_one_le_left (zero_le_one.trans hx.le) hy)
      exact ⟨hc.ne,by rw [max_eq_right hc.le,max_eq_right hx.le,max_eq_right hy,mul_comm]⟩
  rw [sub_eq_add_neg,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm]
  · simp only [norm_neg,norm_one,norm_mul]
    exact hn.2
  · simp only [norm_neg,norm_one,norm_mul]
    exact hn.1

end BUFM.PositiveBG.SignedSatake.HalfCuts
end

end


-- TriangularProbe
section


/-! # Evaluating the determinant on the unipotent orbits -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.HalfCuts
open Matrix Finset
universe u v
set_option maxHeartbeats 1800000

variable {E : Type u} [NormedField E] {π : E} {q : ℝ}
variable {J : Type v} [Fintype J] [LinearOrder J]

theorem upper_scale {A : Matrix J J E} (h : A.BlockTriangular id) (c : E) :
    (c • A).BlockTriangular id := by
  intro i j e
  rw [Matrix.smul_apply,h e,smul_zero]

theorem upper_mul {A B : Matrix J J E} (ha : A.BlockTriangular id) (hb : B.BlockTriangular id)
    (i : J) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · rw [ha (show id j < id i from h),zero_mul]
    · rw [hb (show id i < id j from h),mul_zero]
  · simp

theorem probe_triangular (π : E) (t : ℕ) (d : J → E) {U : Matrix J J E}
    (hu : U.BlockTriangular id) (he : ∀ i, U i i = 1) :
    probe π t (diagonal d * U) =
    ∏ i, (1 - (π^(t+1) * d i) * (π^t * d i)) := by
  have hd := (blockTriangular_diagonal (b:=id) d).mul hu
  have h₁ := upper_scale hd (π^(t+1))
  have h₂ := upper_scale hd (π^t)
  rw [probe,det_of_upperTriangular (blockTriangular_one.sub (h₁.mul h₂))]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Matrix.sub_apply,Matrix.one_apply_eq,upper_mul h₁ h₂,Matrix.smul_apply,Matrix.smul_apply,
    Matrix.diagonal_mul,he i,mul_one,smul_eq_mul,smul_eq_mul]

theorem probe_unipotent [IsUltrametricDist E] (h : 1 < q) (hp : ‖π‖ = q⁻¹)
    (t : ℕ) (d : J → E) (a : J → ℤ) (hd : ∀ i, ‖d i‖ = q ^ (a i))
    {U : Matrix J J E} (hu : U.BlockTriangular id) (he : ∀ i, U i i = 1) :
    ‖probe π t (diagonal d * U)‖ =
      (∏ i, cap π t d i) * (∏ i, cap π (t+1) d i) := by
  rw [probe_triangular π t d hu he,norm_prod,← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ scalar h hp (hd i) t

end BUFM.PositiveBG.SignedSatake.HalfCuts
end

end


-- SignedProbe
section



/-! # Extracting a strict support function for the signed torus -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.HalfCuts
open Matrix Finset
universe u v
set_option maxHeartbeats 1800000

variable {E : Type u} [NormedField E] {π : E} {q : ℝ}
variable {J ι δ : Type v} [Fintype J] [Fintype ι] [Fintype δ]

def entries (x : Weight ι) : ι ⊕ ι ⊕ δ → ℤ :=
  Sum.elim x (Sum.elim (fun i ↦ -(x i)) (fun _ ↦ 0))

theorem sum_entries (x : Weight ι) (σ : J ≃ ι ⊕ ι ⊕ δ) (t : ℕ) :
    (∑ i, (entries x (σ i) - (t:ℤ)).toNat) = excess x t := by
  rw [Equiv.sum_comp σ (fun j ↦ (entries x j - (t:ℤ)).toNat)]
  simp only [Fintype.sum_sum_type,entries,Sum.elim_inl,Sum.elim_inr]
  have he : (∑ _i : δ, ((0:ℤ) - t).toNat) = 0 := sum_eq_zero fun _ _ ↦ by omega
  rw [he,add_zero,← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ show _ = (x i).natAbs - t by omega

theorem product_cap (h : 1 < q) (hp : ‖π‖ = q⁻¹) (x : Weight ι) (σ : J ≃ ι ⊕ ι ⊕ δ)
    (d : J → E) (hd : ∀ i, ‖d i‖ = q^(entries x (σ i))) (t : ℕ) :
    (∏ i, cap π t d i) = q^(excess x t) := by
  rw [← sum_entries x σ t,← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun i _ ↦ cap_pow h hp (hd i) t

theorem support [LinearOrder J] [IsUltrametricDist E] (h : 1 < q) (hp : ‖π‖ = q⁻¹)
    (σ : J ≃ ι ⊕ ι ⊕ δ) (d : Weight ι → J → E)
    (hd : ∀ z i, ‖d z i‖ = q^(entries z (σ i)))
    (x y : Weight ι) {U B C : Matrix J J E}
    (hu : U.BlockTriangular id) (he : ∀ i, U i i = 1) (hb : integral B) (hc : integral C)
    (hi : diagonal (d y) * U = B * diagonal (d x) * C) :
    orbit x y ∨ energy y 0 < energy x 0 := by
  refine strict (fun t ↦ (pow_le_pow_iff_right₀ h).mp ?_)
  have H := probe_double π t (d x) hb hc
  rw [← hi,probe_unipotent h hp t _ _ (hd y) hu he,
    product_cap h hp y σ _ (hd y),product_cap h hp y σ _ (hd y),
    product_cap h hp x σ _ (hd x),product_cap h hp x σ _ (hd x),
    ← pow_add,← pow_add] at H
  exact H

end BUFM.PositiveBG.SignedSatake.HalfCuts
end

end


-- IntegralChamber
section



/-! # Building the chamber bound from an integral representation -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake
open Matrix
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 990000
universe u
variable {G : Type u} [Group G] {L : Subgroup G} {ι : Type}

structure IntegralModel {L : Subgroup G} {ι : Type} {A : Chart L ι} (U : FibreData A) where
  E : Type u
  [field : NormedField E]
  [ultra : IsUltrametricDist E]
  π : E
  q : ℝ
  large : 1 < q
  uniformizer : ‖π‖ = q⁻¹
  N : ℕ
  c : ℕ
  σ : Fin N ≃ ι ⊕ ι ⊕ Fin c
  ρ : G →* Matrix (Fin N) (Fin N) E
  d : Weight ι → Fin N → E
  units : ∀ k : L, HalfCuts.integral (ρ k.val)
  torus : ∀ x, ρ (A.lift x).val = diagonal (d x)
  weights : ∀ z i, ‖d z i‖ = q^(HalfCuts.entries z (σ i))
  radical : ∀ a : U.N, (ρ a.val).BlockTriangular id ∧ ∀ i, ρ a.val i i = 1

attribute [instance] IntegralModel.field IntegralModel.ultra

theorem IntegralModel.bound [Fintype ι] {A : Chart L ι} {U : FibreData A}
    (m : IntegralModel U) (x y : Weight ι) (a : U.N)
    (h : cell L (A.lift x).val ((A.lift y).val * a.val)) :
    orbit x y ∨ HalfCuts.energy y 0 < HalfCuts.energy x 0 := by
  obtain ⟨b,c,e⟩ := h
  apply HalfCuts.support m.large m.uniformizer m.σ m.d m.weights x y (m.radical a).1
    (m.radical a).2 (m.units b) (m.units c)
  have hd : (fun a b : Fin m.N ↦ LinearOrder.toDecidableEq a b) =
      (inferInstance : DecidableEq (Fin m.N)) := Subsingleton.elim _ _
  rw [hd]
  simpa only [map_mul,m.torus] using congrArg m.ρ e

structure IntegralChamber (L : Subgroup G) (ι : Type) where
  A : Chart L ι
  U : FibreData A
  symmetry : ∀ x y z, orbit y z → U.integralValue x y = U.integralValue x z
  matrix : IntegralModel U

def IntegralChamber.chamber [Fintype ι] (m : IntegralChamber L ι) : Chamber L ι where
  A := m.A
  U := m.U
  symmetry := m.symmetry
  bound := ⟨fun x ↦ HalfCuts.energy x 0,m.matrix.bound⟩

end BUFM.PositiveBG.SignedSatake
end

end


-- IntegralExponent
section




/-! # An integral binomial multiple uniform in every lower exponent -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

open Matrix Filter Topology
variable {E : Type u} [NormedField E] [IsUltrametricDist E]
    {p n : ℕ} {T : Matrix (Fin n) (Fin n) E}

def exponent (n p r : ℕ) := n.factorial * p^r

theorem exponent_pos (hp : 0 < p) (n r : ℕ) : 0 < exponent n p r :=
  Nat.mul_pos (Nat.factorial_pos _) (pow_pos hp _)

theorem binomial_dvd {m : ℕ} (hp : 0 < p) (hm : 0 < m) (hn : m ≤ n) (r : ℕ) :
    p^r ∣ (exponent n p r).choose m := by
  apply (Nat.mul_dvd_mul_iff_right hm).mp
  have h : p^r*m ∣ exponent n p r := by
    rw [mul_comm]
    exact mul_dvd_mul (Nat.dvd_factorial hm hn) (dvd_refl (p^r))
  have hl := exponent_pos hp n r
  generalize exponent n p r = k at *
  cases k with
  | zero => omega
  | succ k =>
    cases m with
    | zero => omega
    | succ i =>
      rw [← Nat.succ_mul_choose_eq]
      exact dvd_mul_of_dvd_left h _

theorem integer_bound (k : ℕ) : ‖(k:E)‖ ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    simp [ih]

theorem binomial_bound {m : ℕ} (hp : 0 < p) (hm : 0 < m) (hn : m ≤ n) (r : ℕ) :
    ‖(((exponent n p r).choose m : ℕ):E)‖ ≤ ‖(p:E)‖^r := by
  obtain ⟨k,hk⟩ := binomial_dvd hp hm hn r
  rw [hk,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (integer_bound _)

theorem decay (hp : ‖(p:E)‖ < 1) (A : Matrix (Fin n) (Fin n) E) :
    ∀ᶠ r : ℕ in atTop, ∀ (m i j : Fin n), ‖(p:E)‖^r * ‖(A^m.val) i j‖ ≤ 1 := by
  simp only [eventually_all]
  intro m i j
  apply Tendsto.eventually_le_const (show (0:ℝ) * ‖(A^m.val) i j‖ < 1 by simp)
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).mul_const _

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- UnipotentPowers
section



/-! # Arbitrarily high integral powers of an upper unitriangular matrix -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

open Matrix Filter Topology
variable {E : Type u} [NormedField E] [IsUltrametricDist E]
    {p n : ℕ} {T : Matrix (Fin n) (Fin n) E}

theorem support_power (hT : T.BlockTriangular id) (hu : ∀ i, T i i = 1)
    (m : ℕ) (i j : Fin n) (h : j.val < i.val + m) :
    ((T-1)^m) i j = 0 := by
  induction m generalizing i j with
  | zero => rw [pow_zero,Matrix.one_apply_ne (by omega)]
  | succ m ih =>
    rw [pow_succ,Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases he : k.val < i.val + m
    · rw [ih _ _ he,zero_mul]
    by_cases hj : k = j
    · subst k
      simp [hu]
    have hl : id j < id k := by change j.val < k.val; omega
    rw [Matrix.sub_apply,hT hl, Matrix.one_apply_ne hj,sub_zero,mul_zero]

theorem entry_scale (A : Matrix (Fin n) (Fin n) E) (k : ℕ) (i j : Fin n) :
    (A*(k : Matrix (Fin n) (Fin n) E)) i j = (k:E)*A i j := by
  rw [← (Nat.cast_commute k A).eq,← nsmul_eq_mul,Matrix.smul_apply,nsmul_eq_mul]

theorem unit_power (hT : T.BlockTriangular id) (hu : ∀ i, T i i = 1)
    (hp : 0 < p) (hs : ‖(p:E)‖ < 1) :
    ∀ᶠ r in atTop, HalfCuts.integral (T ^ exponent n p r) := by
  filter_upwards [decay hs (T-1)] with r hr
  have he := (Commute.one_right (T-1)).add_pow (exponent n p r)
  rw [sub_add_cancel] at he
  intro i j
  rw [he,Matrix.sum_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro m hm
  rw [one_pow,mul_one,entry_scale]
  by_cases hn : n ≤ m
  · rw [support_power hT hu m i j (by omega),mul_zero,norm_zero]
    exact zero_le_one
  by_cases h₀ : m = 0
  · subst m
    simp [Matrix.one_apply]
    split <;> simp
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (binomial_bound hp (by omega : 0 < m)
    (by omega : m ≤ n) r) (norm_nonneg _)).trans (hr ⟨m,by omega⟩ i j)

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- MatrixLimitLift
section




/-! # Lifting matrix limits using one compact coset -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Matrix Topology Filter
universe u v w
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {E : Type v} [NormedField E] {J : Type w} [Fintype J] [DecidableEq J]

/-- A compact tail and injectivity recover convergence in the group. -/
theorem compact_lift {Y : Type*} [TopologicalSpace Y] [T2Space Y] {ρ : G → Y}
    (co : Continuous ρ) (inj : Function.Injective ρ) {u : ℕ → G} {a : Y}
    (h : Tendsto (ρ ∘ u) atTop (𝓝 a)) {S : Set G} (hc : IsCompact S)
    (tail : ∀ᶠ i in atTop, u i ∈ S) : ∃ x, Tendsto u atTop (𝓝 x) ∧ ρ x = a := by
  have unique (x) (hx : MapClusterPt x atTop u) : ρ x = a :=
    eq_of_nhds_neBot ((hx.continuousAt_comp co.continuousAt).clusterPt.mono h)
  obtain ⟨x,_,hx⟩ := hc.exists_mapClusterPt (le_principal_iff.mpr (mem_map.mpr tail))
  exact ⟨x,hc.tendsto_nhds_of_unique_mapClusterPt tail
    (fun y _ hy ↦ inj ((unique y hy).trans (unique x hx).symm)),unique x hx⟩

theorem integral_near_one [IsUltrametricDist E] {α : Type*} {l : Filter α}
    {A : α → Matrix J J E} (h : Tendsto A l (𝓝 1)) :
    ∀ᶠ x in l, HalfCuts.integral (A x) := by
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  let e := (1 : Matrix J J E) i j
  have he : ‖e‖ ≤ 1 := by
    simp only [e,one_apply]
    split <;> simp
  have ht : Tendsto (fun x ↦ A x i j) l (𝓝 e) :=
    (continuous_id.matrix_elem i j).continuousAt.tendsto.comp h
  filter_upwards [ht.eventually (Metric.ball_mem_nhds e zero_lt_one)] with x hx
  have hd : ‖A x i j - e‖ < 1 := by rw [← dist_eq_norm]; exact hx
  rw [← sub_add_cancel (A x i j) e]
  exact (IsUltrametricDist.norm_add_le_max (A x i j-e) e).trans (max_le hd.le he)

theorem compact_tail [IsUltrametricDist E] (hc : IsCompact (K : Set G))
    (ρ : G →* Matrix J J E)
    (detect : ∀ g, HalfCuts.integral (ρ g) → HalfCuts.integral (ρ g⁻¹) → g ∈ K)
    {u : ℕ → G} {A B : Matrix J J E}
    (h : Tendsto (ρ ∘ u) atTop (𝓝 A))
    (hi : Tendsto (fun i ↦ ρ ((u i)⁻¹)) atTop (𝓝 B)) :
    ∃ S : Set G, IsCompact S ∧ ∀ᶠ i in atTop, u i ∈ S := by
  have he : B * A = 1 := by
    have ht := hi.mul h
    simp only [Function.comp_apply,← map_mul,inv_mul_cancel,map_one] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have ht : Tendsto (fun i : ℕ × ℕ ↦ ρ ((u i.1)⁻¹ * u i.2)) atTop (𝓝 1) := by
    rw [← prod_atTop_atTop_eq,← he]
    simp only [map_mul]
    exact (hi.comp tendsto_fst).mul (h.comp tendsto_snd)
  obtain ⟨r,hr⟩ := eventually_atTop_prod_self.mp (integral_near_one ht)
  refine ⟨(fun k : G ↦ u r * k) '' (K : Set G),
    hc.image (continuous_const.mul continuous_id),?_⟩
  filter_upwards [eventually_ge_atTop r] with i hi'
  refine ⟨(u r)⁻¹*u i,detect _ (hr r i le_rfl hi') ?_,mul_inv_cancel_left _ _⟩
  rw [_root_.mul_inv_rev,inv_inv]
  exact hr i r hi' le_rfl

theorem matrix_lift [IsUltrametricDist E] (hc : IsCompact (K : Set G))
    {ρ : G →* Matrix J J E} (co : Continuous ρ) (inj : Function.Injective ρ)
    (detect : ∀ g, HalfCuts.integral (ρ g) → HalfCuts.integral (ρ g⁻¹) → g ∈ K)
    {u : ℕ → G} {A B : Matrix J J E} (h : Tendsto (ρ ∘ u) atTop (𝓝 A))
    (hi : Tendsto (fun i ↦ ρ ((u i)⁻¹)) atTop (𝓝 B)) :
    ∃ x, Tendsto u atTop (𝓝 x) ∧ ρ x = A := by
  obtain ⟨S,hS,ht⟩ := compact_tail hc _ detect h hi
  exact compact_lift co inj h hS ht

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- WallSlope
section



/-! # A cocharacter separating exactly the blocks of a simple wall -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}

open HalfCuts Equiv
namespace WallSlope

def regular : Weight (Fin n) := fun i ↦ (i.val : ℤ) - n

theorem negative (i : Fin n) : regular i < 0 := by
  unfold regular
  omega

def readWeight (x : Weight (Fin n)) (z : ℤ) : ℤ :=
  if h : 0 ≤ (n : ℤ) + z ∧ z < 0 then x ⟨((n:ℤ)+z).toNat,by omega⟩
  else if h : 0 ≤ (n : ℤ) - z ∧ 0 < z then -x ⟨((n:ℤ)-z).toNat,by omega⟩
  else 0

theorem read_neg (x : Weight (Fin n)) (i : Fin n) : readWeight x (regular i) = x i := by
  unfold readWeight regular
  rw [dif_pos (by omega)]
  congr 1
  apply Fin.ext
  exact show ((n:ℤ) + ((i.val:ℤ) - n)).toNat = i.val by omega

theorem read_pos (x : Weight (Fin n)) (i : Fin n) : readWeight x (-regular i) = -x i := by
  unfold readWeight regular
  rw [dif_neg (by omega),dif_pos (by omega)]
  congr 2
  apply Fin.ext
  exact show ((n:ℤ) - (-((i.val:ℤ) - n))).toNat = i.val by omega

theorem read_zero (x : Weight (Fin n)) : readWeight x 0 = 0 := by
  simp [readWeight]

variable {c : ℕ}
theorem evaluate (x : Weight (Fin n)) (z : Fin n ⊕ Fin n ⊕ Fin c) :
    entries x z = readWeight x (entries regular z) := by
  rcases z with i|i|i
  · exact (read_neg x i).symm
  · exact (read_pos x i).symm
  · exact (read_zero x).symm

def push (t z : ℤ) : ℤ := if z = t then z+1 else if z = -t then z-1 else z

theorem mono {t : ℤ} (ht : t < 0) : Monotone (push t) := by
  intro x y h
  unfold push
  split_ifs <;> omega

theorem odd {t : ℤ} (ht : t < 0) (z : ℤ) : push t (-z) = -push t z := by
  unfold push
  split_ifs <;> omega

def onWall (i : Fin n) : Weight (Fin n) := push (regular i) ∘ regular

theorem values (i : Fin n) (z : Fin n ⊕ Fin n ⊕ Fin c) :
    entries (onWall i) z = push (regular i) (entries regular z) := by
  rcases z with k|k|k
  · rfl
  · exact (odd (negative i) (regular k)).symm
  · change 0 = push (regular i) 0
    have h := negative i
    unfold push
    split_ifs <;> omega

theorem fixed_pair (i j : Fin n) (h : i.val+1 = j.val) :
    exchange i j (onWall i) = onWall i := by
  have e : onWall i i = onWall i j := by
    simp only [onWall,Function.comp_apply,push,regular]
    split_ifs <;> omega
  funext k
  by_cases hk : k = i
  · subst k
    simpa only [exchange,swap_apply_left] using e.symm
  by_cases hj : k = j
  · subst k
    simpa only [exchange,swap_apply_right] using e
  simp only [exchange,swap_apply_of_ne_of_ne hk hj]

theorem fixed_last (i : Fin n) (h : i.val+1 = n) :
    negateAt i (onWall i) = onWall i := by
  funext k
  unfold negateAt
  split
  · subst k
    simp only [onWall,Function.comp_apply,push,regular]
    split_ifs <;> omega
  rfl

theorem choose (hs : Basic n s) :
    ∃ i : Fin n, s (onWall i) = onWall i ∧
      ∀ x, s x = x → ∀ z, readWeight x (push (regular i) z) = readWeight x z := by
  cases hs with
  | pair i j h =>
    refine ⟨i,fixed_pair i j h,fun x hx z ↦ ?_⟩
    have he : x j = x i := by simpa only [exchange,swap_apply_left] using congrFun hx i
    have e : regular i+1 = regular j := by unfold regular; omega
    have e' : -regular i-1 = -regular j := by omega
    unfold push
    split_ifs with ht ht'
    · rw [ht,e,read_neg,read_neg,he]
    · rw [ht',e',read_pos,read_pos,he]
    rfl
  | last i h =>
    refine ⟨i,fixed_last i h,fun x hx z ↦ ?_⟩
    have he : -x i = x i := by simpa only [negateAt,if_pos rfl] using congrFun hx i
    have hx0 : x i = 0 := by omega
    have e : regular i = -1 := by unfold regular; omega
    unfold push
    split_ifs with ht ht'
    · rw [ht,show regular i + 1 = 0 by omega,read_zero,read_neg,hx0]
    · rw [ht',show -regular i - 1 = 0 by omega,read_zero,read_pos,hx0,neg_zero]
    rfl

theorem separate {N : ℕ} (σ : Fin N ≃ Fin n ⊕ Fin n ⊕ Fin c)
    (ord : Monotone (entries regular ∘ σ)) (hs : Basic n s) :
    ∃ a, s a = a ∧ Monotone (entries a ∘ σ) ∧
      ∀ x, s x = x → ∀ i j, entries a (σ i) = entries a (σ j) →
        entries x (σ i) = entries x (σ j) := by
  obtain ⟨i,hi,hx⟩ := choose hs
  refine ⟨onWall i,hi,?_,?_⟩
  · intro j k hjk
    simp only [Function.comp_apply,values]
    exact mono (negative i) (ord hjk)
  intro x h j k he
  rw [values,values] at he
  rw [evaluate x,evaluate x,← hx x h (entries regular (σ j)),he,hx x h]

end WallSlope

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- UpperImage
section



/-! # Closed upper triangular and unitriangular subgroups in matrix coordinates -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Matrix Topology Filter
universe u v w
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {E : Type v} [NormedField E] {J : Type w} [Fintype J] [LinearOrder J]

namespace UpperImage
variable (ρ : G →* Matrix J J E)

def borel : Subgroup G where
  carrier := {g | (ρ g).BlockTriangular id}
  one_mem' := by change (ρ 1).BlockTriangular id; rw [map_one]; exact Matrix.blockTriangular_one
  mul_mem' := by
    intro g h hg hh
    change (ρ (g*h)).BlockTriangular id
    rw [map_mul]
    exact Matrix.BlockTriangular.mul hg hh
  inv_mem' := by
    intro g hg
    have eq : ρ (g⁻¹) * ρ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    letI := invertibleOfLeftInverse _ _ eq
    change (ρ (g⁻¹)).BlockTriangular id
    rw [← Matrix.inv_eq_left_inv eq]
    exact Matrix.blockTriangular_inv_of_blockTriangular hg

theorem upper (p : borel ρ) : (ρ p.val).BlockTriangular id := p.property

theorem closed (co : Continuous ρ) : IsClosed ((borel ρ : Subgroup G) : Set G) := by
  change IsClosed {g : G | ∀ i j : J, j < i → ρ g i j = 0}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq (co.matrix_elem i j) continuous_const

theorem mul_diag (p q : borel ρ) (i : J) :
    ρ (p*q).val i i = ρ p.val i i * ρ q.val i i := by
  rw [Subgroup.coe_mul,map_mul,HalfCuts.upper_mul (upper _ p) (upper _ q)]

theorem inverse_diag (p : borel ρ) (i : J) :
    ρ p.val i i * ρ (p⁻¹).val i i = 1 := by
  rw [← mul_diag,mul_inv_cancel,Subgroup.coe_one,map_one,one_apply_eq]

def strict : Subgroup G where
  carrier := {g | g ∈ borel ρ ∧ ∀ i, ρ g i i = 1}
  one_mem' := ⟨(borel ρ).one_mem,by simp⟩
  mul_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    refine ⟨(borel ρ).mul_mem ha hb,fun i ↦ ?_⟩
    rw [map_mul,HalfCuts.upper_mul ha hb,ha',hb',one_mul]
  inv_mem' := by
    rintro a ⟨ha,ha'⟩
    refine ⟨(borel ρ).inv_mem ha,fun i ↦ ?_⟩
    have h := inverse_diag ρ ⟨a,ha⟩ i
    change ρ a i i * ρ (a⁻¹) i i = 1 at h
    rwa [ha',one_mul] at h

theorem strict_closed (co : Continuous ρ) : IsClosed ((strict ρ : Subgroup G) : Set G) := by
  change IsClosed ((borel ρ : Set G) ∩ {g : G | ∀ i, ρ g i i = 1})
  rw [Set.setOf_forall]
  exact (closed ρ co).inter (isClosed_iInter fun i ↦
    isClosed_eq (co.matrix_elem i i) continuous_const)

theorem cancel (p q : borel ρ) (h : ∀ i, ρ p.val i i = ρ q.val i i) :
    (p*q⁻¹).val ∈ strict ρ := by
  refine ⟨(p*q⁻¹).property,fun i ↦ ?_⟩
  rw [mul_diag,h,inverse_diag]

end UpperImage

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- SignedWittBasis
section


/-! # Reflections of the two halves of an integral Witt basis -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000
namespace Hyperbolic
variable {N c : ℕ}

abbrev Slots (n c : ℕ) := Fin n ⊕ Fin n ⊕ Fin c

def flip : Slots n c → Slots n c
  | .inl i => .inr (.inl i)
  | .inr (.inl i) => .inl i
  | .inr (.inr k) => .inr (.inr k)

theorem flip_twice : Function.Involutive (flip : Slots n c → Slots n c) := by
  rintro (i|i|i) <;> rfl

theorem flip_entries (x : Weight (Fin n)) (i : Slots n c) :
    entries x (flip i) = -entries x i := by
  rcases i with i|i|i <;> simp [entries,flip]

def pair (i j : Fin n) : Slots n c → Slots n c
  | .inl k => .inl (Equiv.swap i j k)
  | .inr (.inl k) => .inr (.inl (Equiv.swap i j k))
  | .inr (.inr k) => .inr (.inr k)

def sign (i : Fin n) : Slots n c → Slots n c
  | .inl k => if k=i then .inr (.inl k) else .inl k
  | .inr (.inl k) => if k=i then .inl k else .inr (.inl k)
  | .inr (.inr k) => .inr (.inr k)

theorem permutation (hs : Basic n s) :
    ∃ p : Slots n c → Slots n c, Function.Involutive p ∧
      (∀ i, p (flip i) = flip (p i)) ∧
      (∀ x i, entries x (p i) = entries (s x) i) := by
  cases hs with
  | pair i j _ =>
    refine ⟨pair i j,?_,?_,?_⟩
    · rintro (k|k|k) <;> simp [pair]
    · rintro (k|k|k) <;> rfl
    intro x
    rintro (k|k|k) <;> rfl
  | last i _ =>
    refine ⟨sign i,?_,?_,?_⟩
    · rintro (k|k|k)
      · by_cases h : k = i <;> simp [sign,h]
      · by_cases h : k = i <;> simp [sign,h]
      rfl
    · rintro (k|k|k)
      · by_cases h : k = i <;> simp [sign,flip,h]
      · by_cases h : k = i <;> simp [sign,flip,h]
      rfl
    intro x
    rintro (k|k|k)
    · by_cases h : k = i <;> simp [sign,negateAt,entries,h]
    · by_cases h : k = i <;> simp [sign,negateAt,entries,h]
    rfl

variable (σ : Fin N ≃ Slots n c)

def opposite (i : Fin N) := σ.symm (flip (σ i))

theorem opposite_twice : Function.Involutive (opposite σ) := by
  intro i
  simp only [opposite,Equiv.apply_symm_apply,flip_twice _,Equiv.symm_apply_apply]

theorem opposite_entries (x : Weight (Fin n)) (i : Fin N) :
    entries x (σ (opposite σ i)) = -entries x (σ i) := by
  rw [opposite,σ.apply_symm_apply,flip_entries]

theorem realize_permutation (hs : Basic n s) :
    ∃ p : Fin N → Fin N, Function.Involutive p ∧
      (∀ i, p (opposite σ i) = opposite σ (p i)) ∧
      (∀ x i, entries x (σ (p i)) = entries (s x) (σ i)) := by
  obtain ⟨p,hp,ho,hx⟩ := permutation (c:=c) hs
  refine ⟨fun i ↦ σ.symm (p (σ i)),fun i ↦ ?_,fun i ↦ ?_,fun x i ↦ ?_⟩
  · simp only [Equiv.apply_symm_apply,hp _,Equiv.symm_apply_apply]
  · simp only [opposite,Equiv.apply_symm_apply,ho]
  rw [σ.apply_symm_apply,hx]

end Hyperbolic

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- OrderWittBasis
section



/-! # Ordering the isotropic lines of the existing integral basis -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection.Hyperbolic
open Matrix HalfCuts
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 430000
set_option linter.unusedSectionVars false
variable {n c N : ℕ}

open Hermitian

def extendPair (n c : ℕ) : (Slots n c ⊕ Fin 2) ≃ Slots (n+1) c where
  toFun
    | .inl (.inl i) => .inl i.succ
    | .inl (.inr (.inl i)) => .inr (.inl i.succ)
    | .inl (.inr (.inr k)) => .inr (.inr k)
    | .inr k => if k = 0 then .inl 0 else .inr (.inl 0)
  invFun
    | .inl i => Fin.cases (.inr 0) (fun k ↦ .inl (.inl k)) i
    | .inr (.inl i) => Fin.cases (.inr 1) (fun k ↦ .inl (.inr (.inl k))) i
    | .inr (.inr k) => .inl (.inr (.inr k))
  left_inv := by
    rintro ((i|i|i)|k)
    · rfl
    · rfl
    · rfl
    fin_cases k <;> rfl
  right_inv := by
    rintro (i|i|i)
    · cases i using Fin.cases <;> rfl
    · cases i using Fin.cases <;> rfl
    rfl

theorem flip_old (z : Slots n c) :
    flip (extendPair n c (.inl z)) = extendPair n c (.inl (flip z)) := by
  rcases z with i|i|i <;> rfl

theorem flip_new (i : Fin 2) :
    flip (extendPair n c (.inr i)) = extendPair n c (.inr i.rev) := by
  fin_cases i <;> rfl

variable {R : Type u} [CommRing R]

theorem append_entry (A : Matrix (Fin N) (Fin N) R) (B : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin N ⊕ Fin 2) :
    Hermitian.append A B (finSumFinEquiv i) (finSumFinEquiv j) =
      fromBlocks A 0 0 B i j := by
  rw [Hermitian.append,Matrix.reindexAlgEquiv_apply]
  simp only [Matrix.reindex_apply,submatrix_apply,Equiv.symm_apply_apply]

def Paired (A : Matrix (Fin N) (Fin N) R) (e : Slots n c ≃ Fin N) : Prop :=
  ∀ i j, A (e i) (e j) = if flip i = j then 1 else 0

theorem Paired.append {A : Matrix (Fin N) (Fin N) R} {e : Slots n c ≃ Fin N}
    (h : Paired A e) :
    ∃ f : Slots (n+1) c ≃ Fin (N+2), Paired (Hermitian.append A (plane R)) f := by
  let f := (Equiv.sumCongr e (Equiv.refl (Fin 2))).trans finSumFinEquiv
  refine ⟨(extendPair n c).symm.trans f,?_⟩
  intro i j
  obtain ⟨i,rfl⟩ := (extendPair n c).surjective i
  obtain ⟨j,rfl⟩ := (extendPair n c).surjective j
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply,f,append_entry]
  rcases i with i|i <;> rcases j with j|j
  · rw [flip_old]
    simp [h i j]
  · rw [flip_old]
    simp
  · rw [flip_new]
    simp
  · rw [flip_new]
    simp only [Equiv.apply_eq_iff_eq,Sum.inr.injEq,Equiv.sumCongr_apply,Sum.map_inr,
      Equiv.refl_apply,fromBlocks_apply₂₂]
    fin_cases i <;> fin_cases j <;> rfl

theorem indices (R : Type u) [CommRing R] (N : ℕ) :
    ∃ n c, N = 2*n+c ∧ c ≤ 1 ∧ ∃ e : Slots n c ≃ Fin N, Paired (hyperbolicForm R N) e := by
  induction N using Nat.twoStepInduction with
  | zero =>
    let e : Slots 0 0 ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
    exact ⟨0,0,rfl,by omega,e,fun i ↦ isEmptyElim i⟩
  | one =>
    let e : Slots 0 1 ≃ Fin 1 := Fintype.equivOfCardEq (by simp [Slots])
    refine ⟨0,1,rfl,by omega,e,?_⟩
    rintro (i|i|i) (j|j|j) <;> try exact Fin.elim0 i
    all_goals try exact Fin.elim0 j
    have hi : i = j := Subsingleton.elim _ _
    subst j
    simp [hyperbolicForm,flip]
  | more N ih _ =>
    obtain ⟨n,c,h,hc,e,he⟩ := ih
    exact ⟨n+1,c,by omega,hc,he.append⟩

theorem distinct (hc : c ≤ 1) :
    Function.Injective (entries WallSlope.regular : Slots n c → ℤ) := by
  rintro (i|i|i) (j|j|j) h <;>
    simp only [entries,WallSlope.regular,Sum.elim_inl,Sum.elim_inr,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h ⊢ <;> omega

theorem ordered_indices {α : Type} [Fintype α] (f : α → ℤ) (hf : Function.Injective f)
    (h : Fintype.card α = N) : ∃ e : Fin N ≃ α, StrictMono (f ∘ e) := by
  letI := LinearOrder.lift' f hf
  let a := Fintype.orderIsoFinOfCardEq α h
  exact ⟨a.toEquiv,fun i j hij ↦ show a i < a j from a.strictMono hij⟩

theorem ordered (R : Type u) [CommRing R] (N : ℕ) :
    ∃ c, ∃ σ : Fin N ≃ Slots (N/2) c, StrictMono (entries WallSlope.regular ∘ σ) ∧
      ∃ p : Equiv.Perm (Fin N), ∀ i j,
        hyperbolicForm R N (p i) (p j) = if opposite σ i = j then 1 else 0 := by
  obtain ⟨n,c,h,hc,e,he⟩ := indices R N
  have hn : n = N/2 := by omega
  subst n
  obtain ⟨a,ha⟩ := ordered_indices _ (distinct hc) ((Fintype.card_congr e).trans (Fintype.card_fin N))
  refine ⟨c,a,ha,a.trans e,fun i j ↦ ?_⟩
  simp only [Equiv.trans_apply,he _ _,opposite,Equiv.symm_apply_eq]

end BUFM.PositiveBG.SignedSatake.Reflection.Hyperbolic
end

end


-- NormalizedCosets
section




/-! # Normalized integration of the inverse image of a finite subset of a coset space -/

noncomputable section
open MeasureTheory TopologicalSpace
open scoped Classical ENNReal
namespace BUFM.PositiveBG.SignedSatake
universe u
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 310000

namespace CosetIntegral
variable {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] (K : Subgroup M)

def fibre (q : M ⧸ K) : Set M := {m | (m : M ⧸ K) = q}

theorem fibre_eq (q : M ⧸ K) :
    fibre K q = (fun m ↦ q.out⁻¹ * m) ⁻¹' (K : Set M) := by
  ext m
  change (m : M ⧸ K) = q ↔ q.out⁻¹ * m ∈ K
  have h : (q.out : M ⧸ K) = q := Quotient.out_eq q
  rw [← QuotientGroup.eq,h,eq_comm]

theorem mass (μ : Measure M) [μ.IsMulLeftInvariant] (h : μ K = 1) (q : M ⧸ K) :
    μ (fibre K q) = 1 := by
  rw [fibre_eq,measure_preimage_mul,h]

theorem open_fibre (ho : IsOpen (K : Set M)) (q : M ⧸ K) : IsOpen (fibre K q) := by
  rw [fibre_eq]
  exact ho.preimage (continuous_const.mul continuous_id)

theorem coset_integral (ho : IsOpen (K : Set M)) (μ : Measure M)
    [μ.IsMulLeftInvariant] (h : μ K = 1) (s : Set (M ⧸ K)) [Finite s] :
    (∫ a, ((fun m : M ↦ (m : M ⧸ K)) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) a ∂μ) =
      (Nat.card s : ℝ) := by
  letI := Fintype.ofFinite s
  have cover : (fun m : M ↦ (m : M ⧸ K)) ⁻¹' s = ⋃ i : s, fibre K i.val := by
    ext a
    rw [Set.mem_preimage,Set.mem_iUnion]
    exact ⟨fun ha ↦ ⟨⟨a,ha⟩,rfl⟩,fun ⟨i,hi⟩ ↦
      (show (a : M ⧸ K) = i.val from hi).symm ▸ i.property⟩
  have sep : Pairwise fun i j : s ↦ Disjoint (fibre K i.val) (fibre K j.val) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro a ha hb
    exact ne (Subtype.ext ((show (a : M ⧸ K) = i.val from ha).symm.trans hb))
  have meas : ∀ i : s, MeasurableSet (fibre K i.val) :=
    fun i ↦ (open_fibre K ho i.val).measurableSet
  rw [cover,integral_indicator_const _ (MeasurableSet.iUnion meas),smul_eq_mul,mul_one,
    Measure.real,measure_iUnion sep meas,tsum_fintype,Nat.card_eq_fintype_card]
  simp only [mass K μ h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    ENNReal.toReal_natCast]

end CosetIntegral

end BUFM.PositiveBG.SignedSatake
end

end
