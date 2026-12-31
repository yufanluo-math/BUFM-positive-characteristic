import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Minimizing the last nonzero coordinate along the standard flag. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Cells
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

def leading (i : ι) (x : ι → F) : Prop := x i ≠ 0 ∧ ∀ k, i < k → x k = 0

def column (j : ι) (x : ι → F) : Prop := x j = 1 ∧ ∀ k, j < k → x k = 0

theorem exists_leading (g : GL ι F) {x : ι → F} {j : ι} (h : column j x) :
    ∃ i, leading i (g.val *ᵥ x) := by
  let s := Finset.univ.filter (fun i ↦ (g.val *ᵥ x) i ≠ 0)
  have hs : s.Nonempty := by
    by_contra hn
    have hz : g.val *ᵥ x = 0 := by
      funext i
      exact Classical.byContradiction fun e ↦ hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
    letI := g.invertible
    have he := mulVec_injective_of_invertible g.val (hz.trans g.val.mulVec_zero.symm)
    exact one_ne_zero (h.1.symm.trans (congrFun he j))
  refine ⟨s.max' hs,(Finset.mem_filter.mp (s.max'_mem hs)).2,?_⟩
  intro k hk
  by_contra hne
  exact not_le.mpr hk (s.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩))

end BUFM.LLC.Cells

end

set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Cells
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

structure Pivot (g : GL ι F) (j i : ι) (x : ι → F) : Prop where
  admissible : column j x
  last : leading i (g.val *ᵥ x)
  least : ∀ {y : ι → F} {k : ι}, column j y → leading k (g.val *ᵥ y) → i ≤ k

theorem choose_pivot (g : GL ι F) (j : ι) : ∃ i x, Pivot g j i x := by
  let s := Finset.univ.filter (fun i ↦ ∃ y, column j y ∧ leading i (g.val *ᵥ y))
  have hs : s.Nonempty := by
    let x := fun i ↦ if i = j then (1:F) else 0
    have h : column j x := ⟨if_pos rfl,fun _ hk ↦ if_neg (ne_of_gt hk)⟩
    obtain ⟨i,hi⟩ := exists_leading g h
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,h,hi⟩⟩
  obtain ⟨x,hx,h⟩ := (Finset.mem_filter.mp (s.min'_mem hs)).2
  refine ⟨s.min' hs,x,hx,h,?_⟩
  intro y k hy hk
  exact s.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,hk⟩)

end BUFM.LLC.Cells

end

set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Cells
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

theorem Pivot.distinct {g : GL ι F} {a b i j : ι} {x y : ι → F}
    (hx : Pivot g a i x) (hy : Pivot g b j y) (hab : a < b) : i ≠ j := by
  rintro rfl
  let t := (g.val *ᵥ y) i / (g.val *ᵥ x) i
  have h : column b (y - t • x) := by
    constructor
    · change y b - t * x b = _
      rw [hy.admissible.1,hx.admissible.2 b hab,mul_zero,sub_zero]
    intro k hk
    change y k - t * x k = _
    rw [hy.admissible.2 k hk, hx.admissible.2 k (hab.trans hk),mul_zero,sub_zero]
  obtain ⟨k,hk⟩ := exists_leading g h
  have he := hy.least h hk
  apply hk.1
  rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rcases he.eq_or_lt with rfl|hl
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hx.last.1).symm
  rw [hy.last.2 k hl,hx.last.2 k hl,mul_zero,sub_zero]

theorem pivot_permutation (g : GL ι F) :
    ∃ (σ : Equiv.Perm ι) (x : ι → ι → F), ∀ j, Pivot g j (σ j) (x j) := by
  choose s x h using choose_pivot g
  have hs : Function.Injective s := by
    intro i j e
    rcases lt_trichotomy i j with h'|h'|h'
    · exact ((h i).distinct (h j) h' e).elim
    · exact h'
    · exact ((h j).distinct (h i) h' e.symm).elim
  exact ⟨Equiv.ofBijective s ((Fintype.bijective_iff_injective_and_card s).mpr ⟨hs,rfl⟩),x,h⟩

end BUFM.LLC.Cells
