import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp








set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset
namespace Ordinary
universe r
variable {F : Type v} {C : Type w} {K : Type r} [Field F] [Field C] [Field K]
  {W : Type u} [Fintype W] [DecidableEq W] {n : ℕ}
  {i : F →+* C} {j : K →+* C} {τ : ℕ → AddSubgroup C}
  {y : Fin n → C} {P : Matrix W (Fin n) C}

/-- Filtered comparison in eigenvector coordinates. Only one direction of
filtration compatibility is required. -/
def supported (j : K →+* C) (τ : ℕ → AddSubgroup C)
    (P : Matrix W (Fin n) C) : Prop :=
  ∀ a ≤ n, ∃ U : Submodule K (Fin n → K), n-a ≤ finrank K U ∧
    ∀ x ∈ U, ∀ l, (P *ᵥ (j ∘ x)) l ∈ τ a

/-- A rational linear combination of the coordinates of the k-th period
column belongs to the corresponding period line once it has order at least k. -/
def lines (i : F →+* C) (τ : ℕ → AddSubgroup C)
    (P : Matrix W (Fin n) C) (y : Fin n → C) : Prop :=
  ∀ (k : Fin n) (h : W → F), (∑ l, i (h l) * P l k) ∈ τ k.val →
    ∃ q : F, ∑ l, i (h l) * P l k = i q * y k

structure comparison (i : F →+* C) (j : K →+* C) (τ : ℕ → AddSubgroup C)
    (P : Matrix W (Fin n) C) (y : Fin n → C) : Prop where
  stable : ∀ a (x : F) (z : C), z ∈ τ a → i x * z ∈ τ a
  extend : ∀ a (x : K) (z : C), z ∈ τ a → j x * z ∈ τ a
  strict : ∀ (k : Fin n) a, k.val < a → y k ∉ τ a
  inject : ∀ x : Fin n → C, P *ᵥ x = 0 → x = 0
  filtration : supported j τ P
  descent : lines i τ P y

theorem comparison.nonzero (h : comparison i j τ P y) (k : Fin n) : y k ≠ 0 :=
  fun e ↦ h.strict k (k.val+1) (Nat.lt_succ_self _) (e.symm ▸ (τ _).zero_mem)

theorem supported.integral (h : supported j τ P) (l : W) (k : Fin n) :
    P l k ∈ τ 0 := by
  obtain ⟨U,hr,hs⟩ := h 0 (Nat.zero_le _)
  have ht : U = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    apply le_antisymm (Submodule.finrank_le U)
    simpa only [finrank_pi, Fintype.card_fin, Nat.sub_zero] using hr
  have hx := hs (Pi.single k 1) (ht.symm ▸ Submodule.mem_top) l
  simpa [Pi.single_apply, Matrix.mulVec, dotProduct, apply_ite] using hx

variable {P₀ : Matrix W (Fin (n+1)) C} {y₀ : Fin (n+1) → C}

theorem comparison.first (h : comparison i j τ P₀ y₀) :
    ∃ v : W → F, ∀ l, P₀ l 0 = i (v l) * y₀ 0 := by
  have hq (l : W) : ∃ q : F, P₀ l 0 = i q * y₀ 0 := by
    have hr := h.descent 0 (Pi.single l 1)
    simp [Pi.single_apply,apply_ite] at hr
    exact hr (h.filtration.integral l 0)
  exact ⟨fun l ↦ (hq l).choose, fun l ↦ (hq l).choose_spec⟩

theorem comparison.pivot (h : comparison i j τ P₀ y₀)
    {v : W → F} (hv : ∀ l, P₀ l 0 = i (v l) * y₀ 0) :
    ∃ b, v b ≠ 0 := by
  by_contra! hn
  have hz : P₀ *ᵥ Pi.single 0 1 = 0 := by
    funext l
    simp [Matrix.mulVec, dotProduct, Pi.single_apply,hv,hn]
  simpa using congrFun (h.inject _ hz) 0

end Ordinary
end BUFM.PoleProof
end

