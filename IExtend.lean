import CoreBatch10650


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
namespace Enlargement
open TensorProduct
variable {K B V : Type u} [Field K] [Field B] [Algebra K B]
    [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} {τ : B ≃+* B} {ψ : V →ₛₗ[σ.toRingHom] V}
    {U : Submodule K V} {W : Submodule B (B ⊗[K] V)}
variable (e : ∀ a, τ (algebraMap K B a) = algebraMap K B (σ a))

private def act₂ (ψ : V →ₛₗ[σ.toRingHom] V) (τ : B ≃+* B) : B →+ V →+ B ⊗[K] V where
  toFun b :=
    { toFun := fun x ↦ (τ b) ⊗ₜ[K] ψ x
      map_zero' := by rw [map_zero,tmul_zero]
      map_add' := by intro x y; rw [map_add,tmul_add] }
  map_zero' := by
    ext x
    change τ 0 ⊗ₜ[K] ψ x = 0
    rw [map_zero,zero_tmul]
  map_add' := by
    intro a b
    ext x
    change τ (a+b) ⊗ₜ[K] ψ x = τ a ⊗ₜ[K] ψ x + τ b ⊗ₜ[K] ψ x
    rw [map_add,add_tmul]

def act (e : ∀ a, τ (algebraMap K B a) = algebraMap K B (σ a))
    (ψ : V →ₛₗ[σ.toRingHom] V) : B ⊗[K] V →+ B ⊗[K] V :=
  liftAddHom (act₂ ψ τ) (by
    intro a b x
    change τ (a • b) ⊗ₜ[K] ψ x = τ b ⊗ₜ[K] ψ (a • x)
    rw [Algebra.smul_def,map_mul,e,map_smulₛₗ,← Algebra.smul_def,smul_tmul]
    rfl)

def extend (e : ∀ a, τ (algebraMap K B a) = algebraMap K B (σ a))
    (ψ : V →ₛₗ[σ.toRingHom] V) : B ⊗[K] V →ₛₗ[τ.toRingHom] B ⊗[K] V where
  toAddHom := (act e ψ).toAddHom
  map_smul' a z := by
    change act e ψ (a • z) = τ a • act e ψ z
    induction z using TensorProduct.induction_on with
    | zero => rw [smul_zero,map_zero,smul_zero]
    | add z w hz hw => rw [smul_add,map_add,hz,hw,map_add,smul_add]
    | tmul c x =>
      rw [smul_tmul',smul_eq_mul]
      change τ (a*c) ⊗ₜ[K] ψ x = τ a • (τ c ⊗ₜ[K] ψ x)
      rw [map_mul,smul_tmul',smul_eq_mul]

theorem extend_tmul (ψ : V →ₛₗ[σ.toRingHom] V) (b : B) (x : V) :
    extend e ψ (b ⊗ₜ[K] x) = τ b ⊗ₜ[K] ψ x := rfl

include e in
theorem other : ∀ a, τ.symm (algebraMap K B a) = algebraMap K B (σ.symm a) := by
  intro a
  apply τ.injective
  rw [RingEquiv.apply_symm_apply,e,RingEquiv.apply_symm_apply]

local instance pairing (σ : K ≃+* K) : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
theorem extend_bijective (h : Function.Bijective ψ) : Function.Bijective (extend e ψ) := by
  let g := (LinearEquiv.ofBijective ψ h).symm
  have hl : Function.LeftInverse (extend (other e) g.toLinearMap) (extend e ψ) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | add z w hz hw => rw [map_add,map_add,hz,hw]
    | tmul c x =>
      rw [extend_tmul,extend_tmul,RingEquiv.symm_apply_apply]
      exact congrArg (fun y ↦ c ⊗ₜ[K] y) ((LinearEquiv.ofBijective ψ h).symm_apply_apply x)
  refine ⟨hl.injective,?_⟩
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,map_zero _⟩
  | add z w hz hw =>
    obtain ⟨z,rfl⟩ := hz
    obtain ⟨w,rfl⟩ := hw
    exact ⟨_,map_add _ z w⟩
  | tmul c x =>
    obtain ⟨y,rfl⟩ := h.2 x
    exact ⟨τ.symm c ⊗ₜ[K] y,by rw [extend_tmul,RingEquiv.apply_symm_apply]⟩

#print axioms extend_bijective
end Enlargement
end BUFM.Periods.FilteredDescent
end
