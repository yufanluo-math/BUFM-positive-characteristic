import PencilFilteredTail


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

def border (x : C) (r : Fin n → C) (B : Matrix (Fin n) (Fin n) C) :
    Matrix (Fin (n+1)) (Fin (n+1)) C :=
  Matrix.of (Fin.cons (Fin.cons x r) (fun k ↦ Fin.cons 0 (B k)))

theorem border_upper (x : C) (r : Fin n → C) {B : Matrix (Fin n) (Fin n) C}
    (h : B.BlockTriangular id) : (border x r B).BlockTriangular id := by
  intro l k
  induction l using Fin.cases with
  | zero => simp
  | succ l =>
    induction k using Fin.cases with
    | zero => simp [border]
    | succ k =>
      intro hk
      simpa [border] using h (i:=l) (j:=k) (Fin.succ_lt_succ_iff.mp hk)

theorem border_diag {y : Fin (n+1) → C} (r : Fin n → C) {B : Matrix (Fin n) (Fin n) C}
    (h : ∀ k, B k k = Fin.tail y k) (k : Fin (n+1)) : border (y 0) r B k k = y k := by
  induction k using Fin.cases with
  | zero => simp [border]
  | succ k => simpa [border,Fin.tail] using h k

def augment (v : W → F) (V : Matrix W (Fin n) F) : Matrix W (Fin (n+1)) F :=
  Matrix.of (fun l ↦ Fin.cons (v l) (V l))

theorem border_factor {P₀ : Matrix W (Fin (n+1)) C} {y₀ : Fin (n+1) → C}
    {v : W → F} (hv : ∀ l, P₀ l 0 = i (v l) * y₀ 0) {b : W}
    {B : Matrix (Fin n) (Fin n) C} {V : Matrix W (Fin n) F}
    (h : residual i P₀ v b = V.map i * B) :
    P₀ = (augment v V).map i *
      border (y₀ 0) (fun k ↦ P₀ b k.succ / i (v b)) B := by
  ext l k
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  induction k using Fin.cases with
  | zero => simp [border,augment,hv]
  | succ k =>
    simp only [augment, border,map_apply,of_apply,Fin.cons_zero, Fin.cons_succ]
    have he := congrArg (fun M : Matrix W (Fin n) C ↦ M l k) h
    simp only [residual,of_apply,Matrix.mul_apply,map_apply,map_div₀] at he
    rw [← he]
    ring

theorem comparison.triangular (h : comparison i j τ P y) :
    ∃ (V : Matrix W (Fin n) F) (B : Matrix (Fin n) (Fin n) C), B.BlockTriangular id ∧
        (∀ k, B k k = y k) ∧ P = V.map i * B := by
  induction n generalizing τ with
  | zero =>
    refine ⟨0,0,?_,?_,?_⟩
    · intro a
      exact Fin.elim0 a
    · intro a
      exact Fin.elim0 a
    · ext l a
      exact Fin.elim0 a
  | succ n ih =>
    obtain ⟨v,hv⟩ := h.first
    obtain ⟨b,hb⟩ := h.pivot hv
    obtain ⟨V,B,hu,hd,hf⟩ := ih (h.next hv hb)
    exact ⟨_,_,border_upper _ _ hu,border_diag _ hd,border_factor hv hf⟩

theorem comparison.factor (h : comparison i j τ P y) :
    ∃ (V : Matrix W (Fin n) F) (B : Matrix (Fin n) (Fin n) C), B.BlockTriangular id ∧
        (∀ k, B k k = y k) ∧ P = V.map i * B ∧ IsUnit B.det := by
  obtain ⟨V,B,hu,hd,hf⟩ := h.triangular
  refine ⟨V,B,hu,hd,hf,?_⟩
  rw [det_of_upperTriangular hu, isUnit_iff_ne_zero]
  exact prod_ne_zero_iff.mpr (fun k _ ↦ hd k ▸ h.nonzero k)

end Ordinary
end BUFM.PoleProof
end

