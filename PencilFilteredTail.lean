import PencilFiltered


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

variable {P₀ : Matrix W (Fin (n+1)) C} {y₀ : Fin (n+1) → C}
  (h : comparison i j τ P₀ y₀) {v : W → F} (hv : ∀ l, P₀ l 0 = i (v l) * y₀ 0)
  {b : W} (hb : v b ≠ 0)
def residual (i : F →+* C) (P₀ : Matrix W (Fin (n+1)) C) (v : W → F) (b : W) :
    Matrix W (Fin n) C :=
  Matrix.of fun l k ↦ P₀ l k.succ - i (v l / v b) * P₀ b k.succ

theorem residual_sum (l : W) (x : Fin n → C) :
    (residual i P₀ v b *ᵥ x) l =
      (∑ k, P₀ l k.succ * x k) - i (v l / v b) * ∑ k, P₀ b k.succ * x k := by
  simp only [Matrix.mulVec, dotProduct, residual, of_apply, sub_mul, sum_sub_distrib,
    mul_sum, mul_assoc]

theorem residual_form (f : W → F) (k : Fin n) :
    (∑ l, i (f l) * residual i P₀ v b l k) =
      ∑ l, i (f l - (Pi.single b (∑ t, f t * (v t / v b)) : W → F) l) * P₀ l k.succ := by
  simp only [residual,of_apply,mul_sub,sum_sub_distrib,map_sub,sub_mul]
  simp [Pi.single_apply,apply_ite,map_sum,map_mul,sum_mul,mul_assoc]

include hv hb in
theorem residual_action (l : W) (x : Fin (n+1) → K) :
    (residual i P₀ v b *ᵥ (j ∘ Fin.tail x)) l =
      (P₀ *ᵥ (j ∘ x)) l - i (v l / v b) * (P₀ *ᵥ (j ∘ x)) b := by
  have he : i (v l / v b) * P₀ b 0 = P₀ l 0 := by
    rw [hv,hv,← mul_assoc,← map_mul,div_mul_cancel₀ _ hb]
  rw [residual_sum]
  conv_rhs =>
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_succ,
      Fin.sum_univ_succ (fun k ↦ P₀ b k * (j ∘ x) k), mul_add, ← mul_assoc, he]
  simp [Fin.tail]

include h hv hb in
theorem residual_injective (x : Fin n → C) (hx : residual i P₀ v b *ᵥ x = 0) :
    x = 0 := by
  let α := -(∑ k, P₀ b k.succ * x k) / (i (v b) * y₀ 0)
  have he : P₀ *ᵥ Fin.cons α x = 0 := by
    funext l
    have he := congrFun hx l
    rw [residual_sum,Pi.zero_apply,sub_eq_zero] at he
    rw [Matrix.mulVec,dotProduct, Fin.sum_univ_succ,Fin.cons_zero,hv]
    simp only [Fin.cons_succ, he, Pi.zero_apply]
    dsimp only [α]
    rw [map_div₀]
    have hb' : i (v b) ≠ 0 := (map_ne_zero i).mpr hb
    have hy := h.nonzero 0
    field_simp
    ring
  funext k
  simpa only [Fin.cons_succ,Pi.zero_apply] using congrFun (h.inject _ he) k.succ

include h hv hb in
theorem residual_in_filtration {a : ℕ} {x : Fin (n+1) → K} (hx : Fin.tail x = 0)
    (hu : ∀ l, (P₀ *ᵥ (j ∘ x)) l ∈ τ (a+1)) : x = 0 := by
  have hx' (k : Fin n) : x k.succ = 0 := congrFun hx k
  have h₀ : i (v b) * y₀ 0 * j (x 0) ∈ τ (a+1) := by
    have he := hu b
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hv] at he
    simpa [hx'] using he
  have he : x 0 = 0 := by
    by_contra hn
    have e := h.stable _ (v b)⁻¹ _ (h.extend _ (x 0)⁻¹ _ h₀)
    apply h.strict 0 (a+1) (by simp)
    convert e using 1
    rw [map_inv₀,map_inv₀]
    have hb' : i (v b) ≠ 0 := (map_ne_zero i).mpr hb
    have hn' : j (x 0) ≠ 0 := (map_ne_zero j).mpr hn
    field_simp
  funext k
  exact Fin.cases he hx' k

include h hv hb in
theorem residual_support :
    supported j (fun a ↦ τ (a+1)) (residual i P₀ v b) := by
  intro a ha
  obtain ⟨U,hr,hu⟩ := h.filtration (a+1) (by omega)
  let f : U →ₗ[K] (Fin n → K) := {
    toFun x := Fin.tail x.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hf : Function.Injective f := by
    intro x y hxy
    have ht : Fin.tail (x - y).val = 0 := (map_sub f x y).trans (sub_eq_zero.mpr hxy)
    exact sub_eq_zero.mp (Subtype.ext (residual_in_filtration h hv hb ht (hu _ (x-y).property)))
  refine ⟨LinearMap.range f,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj hf]
    omega
  rintro _ ⟨x,rfl⟩ l
  change (residual i P₀ v b *ᵥ (j ∘ Fin.tail x.val)) l ∈ τ (a+1)
  rw [residual_action hv hb]
  exact (τ _).sub_mem (hu _ x.property _) (h.stable _ _ _ (hu _ x.property b))

include h hv hb in
theorem comparison.next :
    comparison i j (fun a ↦ τ (a+1)) (residual i P₀ v b) (Fin.tail y₀) := by
  refine ⟨fun a ↦ h.stable _, fun a ↦ h.extend _, ?_, residual_injective h hv hb,
    residual_support h hv hb, ?_⟩
  · intro k a hk
    exact h.strict k.succ (a+1) (by simpa using hk)
  intro k f hf
  rw [residual_form] at hf ⊢
  exact h.descent k.succ _ hf

end Ordinary
end BUFM.PoleProof
end

