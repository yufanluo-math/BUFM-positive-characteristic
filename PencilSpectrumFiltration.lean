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

/-- Hodge dimension bounds in the original coordinates of the full primitive cohomology. -/
def onSummand (j : K →+* C) (τ : ℕ → AddSubgroup C) (n : ℕ)
    (A : Matrix W W K) (M : Matrix W W C) : Prop :=
  ∀ a ≤ n, ∃ U : Submodule K (W → K), n-a ≤ finrank K U ∧
    ∀ x ∈ U, A *ᵥ x = x ∧ ∀ l, (M *ᵥ (j ∘ x)) l ∈ τ a

theorem supported_from_ambient {A : Matrix W W K} {M : Matrix W W C}
    {V : Matrix W (Fin n) K} {D : Matrix (Fin n) W K}
    (h : onSummand j τ n A M) (hv : V * D = A) :
    supported j τ (M * V.map j) := by
  intro a ha
  obtain ⟨U,hu,hx⟩ := h a ha
  let f := D.toLin'.comp U.subtype
  have hi : Injective f := by
    intro x y e
    have hs (z : U) : V *ᵥ f z = z.val := by
      change V *ᵥ (D *ᵥ z.val) = _
      rw [mulVec_mulVec,hv,(hx _ z.property).1]
    exact Subtype.ext ((hs x).symm.trans ((congrArg V.mulVec e).trans (hs y)))
  refine ⟨LinearMap.range f,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj hi]
    exact hu
  rintro _ ⟨x,rfl⟩ l
  have hz : V.map j *ᵥ (j ∘ f x) = j ∘ x.val := by
    funext k
    change (V.map j *ᵥ (j ∘ (D *ᵥ x.val))) k = _
    rw [← RingHom.map_mulVec,mulVec_mulVec,hv,(hx _ x.property).1]
    rfl
  rw [← mulVec_mulVec,hz]
  exact (hx _ x.property).2 l

theorem supported_mapped {A : Matrix W W F} {M : Matrix W W C}
    {V : Matrix W (Fin n) F} {D : Matrix (Fin n) W F} {b : F →+* K}
    (h : onSummand j τ n (A.map b) M) (hv : V * D = A)
    (hi : ∀ z, j (b z) = i z) :
    supported j τ (M * V.map i) := by
  have hm : (V.map b).map j = V.map i := Matrix.ext fun _ _ ↦ hi _
  rw [← hm]
  exact supported_from_ambient h (show V.map b * D.map b = A.map b by rw [← Matrix.map_mul,hv])

end Ordinary
end BUFM.PoleProof
end
