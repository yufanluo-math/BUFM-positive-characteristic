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
universe r
variable {F : Type v} {C : Type w} {K : Type r} [Field F] [Field C] [Field K]
  {W : Type u} [Fintype W] [DecidableEq W] {n : ℕ}
  {i : F →+* C} {j : K →+* C} {τ : ℕ → AddSubgroup C}
  {y : Fin n → C} {P : Matrix W (Fin n) C}

variable {G : Type u} [Group G] {R : G →* Matrix W W F} {σ : G → C →+* C}
  {A : Matrix W W F}

theorem comparison.action (h : comparison i j τ P y) (ha : A.map i * P = P)
    (hs : ∀ g x, σ g (i x) = i x)
    (hg : ∀ g, (R g).map i * P.map (σ g) = P) :
    ∃ (V : Matrix W (Fin n) F) (D : Matrix (Fin n) W F) (M : G →* Matrix (Fin n) (Fin n) F),
      D * V = 1 ∧ A * V = V ∧
      (∀ g, R g * V = V * M g) ∧
      (∀ g, (M g).BlockTriangular id) ∧
      ∀ g k, i (M g k k) * σ g (y k) = y k := by
  obtain ⟨V,B,hu,hd,hf,hb⟩ := h.factor
  obtain ⟨D,hD⟩ := h.frame hf hb
  have hr := fun g ↦ galois_step hf hb hu hd hD (hs g) (hg g)
  let M : G →* Matrix (Fin n) (Fin n) F := {
    toFun g := D * R g * V
    map_one' := by rw [_root_.map_one,Matrix.mul_one,hD]
    map_mul' := by
      intro a b
      rw [_root_.map_mul,Matrix.mul_assoc, Matrix.mul_assoc, (hr b).1, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc] }
  exact ⟨V,D,M,hD,preserves_frame hf hb ha,fun g ↦ (hr g).1,fun g ↦ (hr g).2.1,fun g ↦ (hr g).2.2⟩

variable {E : Type u} [Field E]

theorem lift_action {V : Matrix W (Fin n) F} {D : Matrix (Fin n) W F}
    {M : G →* Matrix (Fin n) (Fin n) F}
    (hD : D * V = 1) (ha : A * V = V) (he : ∀ g, R g * V = V * M g)
    (hu : ∀ g, (M g).BlockTriangular id) (b : F →+* E) :
    D.map b * V.map b = 1 ∧ A.map b * V.map b = V.map b ∧
      (∀ g, (R g).map b * V.map b = V.map b * (M g).map b) ∧
      (∀ g, ((M g).map b).BlockTriangular id) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [← Matrix.map_mul, hD, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]
  · rw [← Matrix.map_mul, ha]
  · intro g
    rw [← Matrix.map_mul, he, Matrix.map_mul]
  · intro g a c h
    rw [Matrix.map_apply,hu g h,_root_.map_zero]

def twisted {J : Type*} [Fintype J] [DecidableEq J] (M : G →* Matrix J J F)
    (b : F →+* E) (ε : G →* Fˣ) (d : ℕ) : G →* Matrix J J E where
  toFun g := b ((ε g).val) ^ d • (M g).map b
  map_one' := by simp [_root_.map_one,Matrix.map_one]
  map_mul' := by
    intro g h
    rw [_root_.map_mul, _root_.map_mul, Units.val_mul, _root_.map_mul, mul_pow, Matrix.map_mul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem lifted_twist {V : Matrix W (Fin n) F}
    {M : G →* Matrix (Fin n) (Fin n) F} (he : ∀ g, R g * V = V * M g)
    (hu : ∀ g, (M g).BlockTriangular id) (b : F →+* E) (ε : G →* Fˣ) (d : ℕ) :
    (∀ g, twisted R b ε d g * V.map b = V.map b * twisted M b ε d g) ∧
    ∀ g, (twisted M b ε d g).BlockTriangular id := by
  constructor
  · intro g
    change (b (ε g).val ^ d • (R g).map b) * V.map b = V.map b * (b (ε g).val ^ d • (M g).map b)
    rw [Matrix.smul_mul,Matrix.mul_smul, ← Matrix.map_mul,he,Matrix.map_mul]
  · intro g a c hc
    simp only [twisted, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_apply, Matrix.map_apply,
      hu g hc, _root_.map_zero,smul_zero]

theorem inertia_diagonal {M : G →* Matrix (Fin n) (Fin n) F} (b : F →+* E)
    (ε : G →* Fˣ) (d : ℕ) {g : G} {k : Fin n}
    (h : i (M g k k) * σ g (y k) = y k) (hn : y k ≠ 0)
    (he : σ g (y k) = i ((ε g).val)^(d+k.val) * y k) :
    twisted M b ε d g k k = (b (ε g).val) ^ (-(k.val:ℤ)) := by
  rw [he,← mul_assoc] at h
  have hx : M g k k * (ε g).val ^ (d+k.val) = 1 := by
    apply i.injective
    rw [_root_.map_mul,_root_.map_pow,_root_.map_one]
    exact mul_right_cancel₀ hn (h.trans (one_mul _).symm)
  have hx' := congrArg b hx
  rw [_root_.map_mul,_root_.map_pow,_root_.map_one,pow_add] at hx'
  change b (ε g).val ^ d * b (M g k k) = _
  rw [zpow_neg, zpow_natCast]
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm (_ ^ d), mul_assoc]
  exact hx'

end Ordinary
end BUFM.PoleProof
end

