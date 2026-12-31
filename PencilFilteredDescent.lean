import PencilFilteredSplit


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

variable {B : Matrix (Fin n) (Fin n) C} {V : Matrix W (Fin n) F}
  {R : Matrix W W F} {σ : C →+* C} {D : Matrix (Fin n) W F}

theorem comparison.frame (h : comparison i j τ P y) (hf : P = V.map i * B)
    (hb : IsUnit B.det) : ∃ D : Matrix (Fin n) W F, D * V = 1 := by
  have hk : LinearMap.ker (Matrix.toLin' V) = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    have hx : V *ᵥ x = 0 := hx
    have he : P *ᵥ (B⁻¹ *ᵥ (i ∘ x)) = 0 := by
      rw [mulVec_mulVec, hf, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hb, Matrix.mul_one]
      funext l
      rw [← RingHom.map_mulVec, hx, Pi.zero_apply, _root_.map_zero, Pi.zero_apply]
    have he' := congrArg (fun z ↦ B *ᵥ z) (h.inject _ he)
    simp only [mulVec_mulVec, Matrix.mul_nonsing_inv _ hb, one_mulVec, mulVec_zero] at he'
    have h₀ : x = 0 := by
      funext l
      apply i.injective
      rw [Pi.zero_apply, _root_.map_zero]
      exact congrFun he' l
    exact h₀
  obtain ⟨f,hf⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  refine ⟨Matrix.toLin'.symm f,Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul,LinearEquiv.apply_symm_apply,hf,Matrix.toLin'_one]

theorem preserves_frame (hf : P = V.map i * B) (hb : IsUnit B.det)
    (hr : R.map i * P = P) : R * V = V := by
  have hx := congrArg (fun M ↦ M * B⁻¹) hr
  simp only [hf,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hb,Matrix.mul_one] at hx
  apply Matrix.map_injective i.injective
  change (R*V).map i = V.map i
  rw [Matrix.map_mul]
  exact hx

theorem triangular_product {M N : Matrix (Fin n) (Fin n) F}
    (hm : M.BlockTriangular id) (hn : N.BlockTriangular id) (k : Fin n) :
    (M * N) k k = M k k * N k k := by
  rw [Matrix.mul_apply,Finset.sum_eq_single k]
  · intro l _ h
    rcases lt_or_gt_of_ne h with h|h
    · rw [hm (i:=k) (j:=l) h,zero_mul]
    · rw [hn (i:=l) (j:=k) h,mul_zero]
  simp

theorem galois_step (hf : P = V.map i * B) (hb : IsUnit B.det)
    (hu : B.BlockTriangular id) (hd : ∀ k, B k k = y k) (hv : D * V = 1)
    (hs : ∀ x, σ (i x) = i x) (hg : R.map i * P.map σ = P) :
    R * V = V * (D * R * V) ∧ (D * R * V).BlockTriangular id ∧
      ∀ k, i ((D * R * V) k k) * σ (y k) = y k := by
  let M := D * R * V
  have hx : (V.map i).map σ = V.map i := by ext; simp only [map_apply,hs]
  rw [hf, Matrix.map_mul,hx] at hg
  have hu' : (B.map σ).BlockTriangular id := by
    intro a b h
    rw [Matrix.map_apply,hu h,_root_.map_zero]
  have hb' : IsUnit (B.map σ).det := by
    change IsUnit (σ.mapMatrix B).det
    rw [← RingHom.map_det]
    exact hb.map σ
  have hD : D.map i * V.map i = 1 := by
    rw [← Matrix.map_mul, hv, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]
  have he : M.map i * B.map σ = B := by
    dsimp only [M]
    simp only [Matrix.map_mul,Matrix.mul_assoc]
    rw [hg,← Matrix.mul_assoc,hD,Matrix.one_mul]
  have hN : (M.map i).BlockTriangular id := by
    haveI := Matrix.invertibleOfIsUnitDet _ hb'
    have he' := congrArg (fun X ↦ X * (B.map σ)⁻¹) he
    simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hb',Matrix.mul_one] at he'
    rw [he']
    exact hu.mul (Matrix.blockTriangular_inv_of_blockTriangular hu')
  refine ⟨?_,?_,?_⟩
  · apply Matrix.map_injective i.injective
    change (R * V).map i = (V * M).map i
    have hr : (R * V).map i * B.map σ = (V * M).map i * B.map σ := by
      rw [Matrix.map_mul,Matrix.map_mul, Matrix.mul_assoc,Matrix.mul_assoc,he,hg]
    have hr' := congrArg (fun X ↦ X * (B.map σ)⁻¹) hr
    simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hb',Matrix.mul_one] using hr'
  · intro a b h
    exact (_root_.map_eq_zero i).mp (hN h)
  · intro k
    have he' := congrArg (fun X ↦ X k k) he
    simpa only [triangular_product hN hu',Matrix.map_apply,hd] using he'

end Ordinary
end BUFM.PoleProof
end

