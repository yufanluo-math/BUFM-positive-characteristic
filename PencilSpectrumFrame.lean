import PencilSpectrumJoint
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Trace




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
theorem rank_idempotent [CharZero F] (hA : A*A = A) (ht : A.trace = (n:F)) :
    finrank F (LinearMap.range A.toLin') = n := by
  have hp : LinearMap.IsProj (LinearMap.range A.toLin') A.toLin' := by
    refine ⟨fun x ↦ ⟨x,rfl⟩, ?_⟩
    rintro x ⟨y,rfl⟩
    rw [Matrix.toLin'_apply,Matrix.toLin'_apply,mulVec_mulVec,hA]
  have h := hp.trace
  rw [LinearMap.trace_eq_matrix_trace F (Pi.basisFun F W)] at h
  change (LinearMap.toMatrix' A.toLin').trace = _ at h
  rw [LinearMap.toMatrix'_toLin',ht] at h
  exact Nat.cast_injective h.symm

theorem eigen_frame [CharZero F] (hA : A*A = A) (ht : A.trace = (n:F))
    {a : Fin n → F} (ha : Injective a)
    (h : ∀ i, ∃ y : W → F, y ≠ 0 ∧ A *ᵥ y = y ∧ Φ *ᵥ y = a i • y) :
    ∃ (V : Matrix W (Fin n) F) (D : Matrix (Fin n) W F),
      D * V = 1 ∧ V * D = A ∧ Φ * V = V * diagonal a := by
  choose v hv hA' hΦ using h
  let V := Matrix.of fun l k ↦ v k l
  have hl : LinearIndependent F v := Module.End.eigenvectors_linearIndependent' Φ.toLin' a ha v
    fun i ↦ ⟨Module.End.mem_eigenspace_iff.mpr (hΦ i),hv i⟩
  have hi : Injective V.toLin' := Matrix.mulVec_injective_iff.mpr hl
  obtain ⟨f,hf⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hi)
  let U := Matrix.toLin'.symm f
  have hU : U * V = 1 := by
    apply Matrix.toLin'.injective
    dsimp only [U]
    rw [Matrix.toLin'_mul,LinearEquiv.apply_symm_apply,hf,Matrix.toLin'_one]
  have ha' : A * V = V := Matrix.ext fun l k ↦ congrFun (hA' k) l
  have he : LinearMap.range V.toLin' = LinearMap.range A.toLin' := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro x ⟨y,rfl⟩
      refine ⟨V *ᵥ y,?_⟩
      rw [Matrix.toLin'_apply,Matrix.toLin'_apply,mulVec_mulVec,ha']
    rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi,Fintype.card_fin,rank_idempotent hA ht]
  refine ⟨V,U*A,?_,?_,?_⟩
  · rw [Matrix.mul_assoc,ha',hU]
  · apply Matrix.ext_of_mulVec_single
    intro k
    have hz : A *ᵥ Pi.single k 1 ∈ LinearMap.range V.toLin' := he.symm ▸
      (show A *ᵥ Pi.single k 1 ∈ LinearMap.range A.toLin' from ⟨_,rfl⟩)
    obtain ⟨z,hz⟩ := hz
    rw [Matrix.toLin'_apply] at hz
    rw [← mulVec_mulVec,← mulVec_mulVec,← hz,mulVec_mulVec _ U V,hU,one_mulVec]
  ext l k
  rw [Matrix.mul_diagonal,mul_comm]
  exact congrFun (hΦ k) l

end Ordinary
end BUFM.PoleProof
end

