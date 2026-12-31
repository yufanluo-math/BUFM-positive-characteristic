import PencilFilteredDescent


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
variable {F : Type v} {C : Type w} [Field F] [Field C]
    {W : Type u} [Fintype W] [DecidableEq W] {n : ℕ}
    {A Φ : Matrix W W F} {a : F}
    (b : F →+* C)
def stack (M N : Matrix W W F) : Matrix (W ⊕ W) W F :=
  Matrix.of fun k ↦ Sum.elim M N k

theorem stack_mulVec (M N : Matrix W W F) (x : W → F) :
    stack M N *ᵥ x = Sum.elim (M *ᵥ x) (N *ᵥ x) := by
  funext i
  cases i <;> rfl

theorem joint_eigen (hA : A*A = A) (hc : Commute Φ A)
    {x : W → C} (hx : A.map b *ᵥ x ≠ 0)
    (he : Φ.map b *ᵥ x = b a • x) :
    ∃ y : W → F, y ≠ 0 ∧ A *ᵥ y = y ∧ Φ *ᵥ y = a • y := by
  let M := stack (A - 1) (Φ - a • (1:Matrix W W F))
  by_contra! hr
  have hk : LinearMap.ker (Matrix.toLin' M) = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro y hy
    have hz : M *ᵥ y = 0 := hy
    dsimp only [M] at hz
    rw [stack_mulVec,Matrix.sub_mulVec,Matrix.sub_mulVec,
      smul_mulVec_assoc,one_mulVec] at hz
    by_contra h
    have h₁ : A *ᵥ y - y = 0 := funext fun i ↦ congrFun hz (Sum.inl i)
    have h₂ : Φ *ᵥ y - a • y = 0 := funext fun i ↦ congrFun hz (Sum.inr i)
    exact hr y h (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)
  obtain ⟨f,hf⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  let D := Matrix.toLin'.symm f
  have hD : D * M = 1 := by
    apply Matrix.toLin'.injective
    dsimp only [D]
    rw [Matrix.toLin'_mul,LinearEquiv.apply_symm_apply,hf,Matrix.toLin'_one]
  have hM : M.map b *ᵥ (A.map b *ᵥ x) = 0 := by
    have ha : A.map b *ᵥ (A.map b *ᵥ x) = A.map b *ᵥ x := by
      rw [mulVec_mulVec,← Matrix.map_mul,hA]
    have hp : Φ.map b *ᵥ (A.map b *ᵥ x) = b a • (A.map b *ᵥ x) := by
      rw [mulVec_mulVec,← Matrix.map_mul,hc.eq,Matrix.map_mul,← mulVec_mulVec,he,mulVec_smul]
    have hm : M.map b = stack (A.map b - 1) (Φ.map b - b a • (1:Matrix W W C)) := by
      have h₀ : M.map b = stack ((A-1).map b) ((Φ - a • (1:Matrix W W F)).map b) := by
        ext (i|i) l <;> rfl
      rw [h₀,Matrix.map_sub,Matrix.map_sub,Matrix.map_smul' b a _ (_root_.map_mul b),Matrix.map_one] <;> simp
    rw [hm,stack_mulVec,Matrix.sub_mulVec,Matrix.sub_mulVec,smul_mulVec_assoc,
      one_mulVec,ha,hp,sub_self,sub_self]
    ext (i|i) <;> rfl
  apply hx
  have ht := congrArg (D.map b).mulVec hM
  rw [mulVec_mulVec,← Matrix.map_mul,hD,Matrix.map_one,one_mulVec,mulVec_zero] at ht <;> simp_all only [_root_.map_zero, _root_.map_one]

end Ordinary
end BUFM.PoleProof
end

