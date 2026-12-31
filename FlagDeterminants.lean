import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals






/-! # The flag minors for a dominant integral weight -/
noncomputable section
namespace BUFM.DefiniteWeight
open Matrix
open scoped BigOperators
set_option maxHeartbeats 1700000
variable {n : ℕ}

def initial (i : Fin n) : Fin (i.val + 1) → Fin n := fun k ↦
  ⟨k.val,lt_of_lt_of_le k.isLt i.isLt⟩

theorem initial_inj (i : Fin n) : Function.Injective (initial i) :=
  fun _ _ h ↦ Fin.ext (congrArg (fun x : Fin n ↦ x.val) h)

theorem initial_le (i : Fin n) (k : Fin (i.val+1)) : initial i k ≤ i :=
  Nat.le_of_lt_succ k.isLt

theorem past_initial {i j : Fin n} (h : j ∉ Set.range (initial i)) : i < j := by
  by_contra! e
  exact h ⟨⟨j.val,Nat.lt_succ_of_le e⟩,rfl⟩

def block (i : Fin n) (g : Matrix (Fin n) (Fin n) ℂ) :=
  g.submatrix (initial i) (initial i)

theorem block_mul (i : Fin n) (g b : Matrix (Fin n) (Fin n) ℂ)
    (hb : b.BlockTriangular id) : block i (g*b) = block i g * block i b := by
  ext j k
  simp only [block,submatrix_apply,mul_apply]
  symm
  refine Fintype.sum_of_injective (initial i) (initial_inj i) _ _ ?_ (fun _ ↦ rfl)
  intro z hz
  have h : b z (initial i k) = 0 := hb ((initial_le i k).trans_lt (past_initial hz))
  rw [h,mul_zero]

theorem block_det (i : Fin n) (b : Matrix (Fin n) (Fin n) ℂ)
    (hb : b.BlockTriangular id) :
    (block i b).det = ∏ j, if j ≤ i then b j j else 1 := by
  have hm : (block i b).BlockTriangular id := fun _ _ h ↦ hb h
  rw [Matrix.det_of_upperTriangular hm]
  refine Fintype.prod_of_injective (initial i) (initial_inj i) _ _ ?_ ?_
  · intro z hz
    exact if_neg (not_le_of_gt (past_initial hz))
  intro k
  rw [if_pos (initial_le i k)]
  rfl

def height (a : Fin n → ℤ) (k : ℕ) := if h : k < n then a ⟨k,h⟩ else 0

def gap (a : Fin n → ℤ) (i : Fin n) : ℤ := height a i.val - height a (i.val + 1)

theorem gap_nonneg {a : Fin n → ℤ} (ha : Antitone a) (i : Fin n) (h : i.val+1 < n) :
    0 ≤ gap a i := by
  simp only [gap,height,dif_pos i.isLt,dif_pos h,sub_nonneg]
  exact ha (Nat.le_succ _ : i.val ≤ i.val+1)

theorem gap_sum (a : Fin n → ℤ) (j : Fin n) :
    ∑ i : Fin n, (if j ≤ i then gap a i else 0) = a j := by
  rw [← Finset.sum_filter]
  let l := fun i ↦ -(height a i)
  have e : ∑ i ∈ Finset.univ.filter (j ≤ ·), gap a i =
      ∑ k ∈ Finset.Ico j.val n, (l (k+1) - l k) := by
    refine Finset.sum_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2,i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun i _ ↦ ?_)
    · intro k hk
      obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hk
      exact ⟨⟨k,up⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lo⟩,rfl⟩
    · simp only [l,gap,neg_sub_neg]
  rw [e,Finset.sum_Ico_sub _ j.isLt.le]
  simp [l,height,j.isLt]

theorem prod_powers (c : ℂ) (hc : c ≠ 0) (d : Fin n → ℤ) (s : Finset (Fin n)) :
    ∏ i ∈ s, c ^ d i = c ^ ∑ i ∈ s, d i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ hc]

theorem prod_diagonal (b : Fin n → ℂ) (hb : ∀ i, b i ≠ 0) (a : Fin n → ℤ) :
    ∏ i, (∏ j, if j ≤ i then b j else 1) ^ gap a i = ∏ j, b j ^ a j := by
  simp only [← Finset.prod_zpow]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  calc
    _ = ∏ i, b j ^ (if j ≤ i then gap a i else 0) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : j ≤ i <;> simp [h]
    _ = _ := by rw [prod_powers _ (hb j),gap_sum]

end BUFM.DefiniteWeight
end
