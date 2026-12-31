import PencilFilteredAction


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

variable {G : Type u} [Group G]
  {M : G →* Matrix (Fin n) (Fin n) F}

def character (M : G →* Matrix (Fin n) (Fin n) F)
    (h : ∀ g, (M g).BlockTriangular id) (k : Fin n) : G →* Fˣ :=
  MonoidHom.toHomUnits {
    toFun g := M g k.rev k.rev
    map_one' := by rw [_root_.map_one, Matrix.one_apply_eq]
    map_mul' := fun g l ↦ by rw [_root_.map_mul, triangular_product (h g) (h l)] }

def initial (F : Type v) [Field F] (n j : ℕ) : Submodule F (Fin n → F) where
  carrier := {x | ∀ k : Fin n, n-j ≤ k.val → x k = 0}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro x y hx hy k h
    rw [Pi.add_apply,hx k h,hy k h,add_zero]
  smul_mem' := by
    intro c x hx k h
    rw [Pi.smul_apply, hx k h,smul_zero]

theorem initial_decreasing : Antitone (initial F n) := by
  intro a b hab x hx k hk
  exact hx k (by omega)

theorem initial_rank (j : ℕ) : finrank F (initial F n j) = n-j := by
  let f : initial F n j →ₗ[F] (Fin (n-j) → F) := {
    toFun x k := x.val ⟨k.val,by omega⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hf : Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      funext k
      by_cases hk : k.val < n-j
      · exact congrFun h (⟨k.val,hk⟩ : Fin (n-j))
      rw [x.property k (by omega),y.property k (by omega)]
    · intro z
      let x : Fin n → F := fun k ↦ if h : k.val < n-j then z ⟨k.val,h⟩ else 0
      have hx : x ∈ initial F n j := by
        intro k hk
        exact dif_neg (not_lt_of_ge hk)
      refine ⟨⟨x,hx⟩,?_⟩
      funext k
      exact dif_pos k.isLt
  rw [(LinearEquiv.ofBijective f hf).finrank_eq,finrank_pi,Fintype.card_fin]

theorem initial_stable {N : Matrix (Fin n) (Fin n) F} (h : N.BlockTriangular id)
    {x : Fin n → F} {j : ℕ} (hx : x ∈ initial F n j) : N *ᵥ x ∈ initial F n j := by
  intro k hk
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : l < k
  · rw [h (i:=k) (j:=l) hl,zero_mul]
  rw [hx l (by omega),mul_zero]

theorem initial_character {N : Matrix (Fin n) (Fin n) F} (h : N.BlockTriangular id)
    {x : Fin n → F} (a : Fin n) (hx : x ∈ initial F n a.val) :
    N *ᵥ x - N a.rev a.rev • x ∈ initial F n (a.val+1) := by
  intro k hk
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hka : k = a.rev
  · subst k
    rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single a.rev,sub_self]
    · intro l _ hl
      by_cases ht : l < a.rev
      · rw [h (i:=a.rev) (j:=l) ht,zero_mul]
      rw [hx l (by rw [Fin.lt_def,Fin.val_rev] at ht; have := Fin.val_rev a; omega),mul_zero]
    simp
  have hu : n-a.val ≤ k.val := by have := Fin.val_rev a; omega
  rw [initial_stable h hx k hu,hx k hu,mul_zero,sub_zero]

end Ordinary
end BUFM.PoleProof
end

