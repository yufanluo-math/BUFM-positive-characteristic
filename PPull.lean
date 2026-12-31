import CoreBatch10127
import CoreBatch10148




set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Parabolic Jacquet.Factors Filter Topology
namespace Pairings
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {B C : Subgroup G}
    {r : G →* End K V} {s : G →* End K W}
    {θ : G ≃* G}

structure Perfect (θ : G ≃* G) (r : G →* End K V) (s : G →* End K W) where
  f : V →ₗ[K] W →ₗ[K] K
  left : ∀ v, v ≠ 0 → ∃ w, f v w ≠ 0
  right : ∀ w, w ≠ 0 → ∃ v, f v w ≠ 0
  law : ∀ g v w, f (r g v) (s (θ g) w) = f v w

theorem Perfect.transport (D : Perfect (MulEquiv.refl _) r s)
    {t : G →* End K Z} (e : Z ≃ₗ[K] W) (he : ∀ g z, e (t (θ g) z) = s g (e z)) :
    Nonempty (Perfect θ r t) := by
  refine ⟨⟨(LinearMap.llcomp K _ _ _ |>.flip e.toLinearMap).comp D.f,?_,?_,?_⟩⟩
  · intro v hv
    obtain ⟨w,hw⟩ := D.left v hv
    obtain ⟨z,rfl⟩ := e.surjective w
    exact ⟨z,hw⟩
  · exact fun z hz ↦ D.right (e z) (e.map_ne_zero_iff.mpr hz)
  intro g v z
  change D.f _ (e _) = _
  rw [he]
  exact D.law g v (e z)

variable [TopologicalSpace G] [IsTopologicalGroup G] {p : C →* End K W}
    (d : B →* C) (hd : ∀ b, (d b).val = θ b.val) (ho : Function.Surjective d)
    (hc : Continuous θ) (hc' : Continuous θ.symm)
include hd ho hc hc'

theorem pull :
    ∃ e : smoothVectors p ≃ₗ[K] smoothVectors (p.comp d),
      ∀ g z, e (translate p (θ g) z) = translate (p.comp d) g (e z) := by
  have h₁ (z : smoothVectors p) : (fun g ↦ z.val (θ g)) ∈ smoothVectors (p.comp d) := by
    constructor
    · intro b g
      dsimp only
      rw [map_mul,← hd,z.prop.1]
      rfl
    have ht := hc.tendsto 1
    rw [map_one] at ht
    filter_upwards [ht.eventually z.prop.2] with u hu
    exact fun g ↦ by rw [map_mul,hu]
  have h₂ (z : smoothVectors (p.comp d)) : (fun g ↦ z.val (θ.symm g)) ∈ smoothVectors p := by
    constructor
    · intro c g
      obtain ⟨b,rfl⟩ := ho c
      dsimp only
      rw [map_mul,hd,MulEquiv.symm_apply_apply,z.prop.1]
      rfl
    have ht := hc'.tendsto 1
    rw [map_one] at ht
    filter_upwards [ht.eventually z.prop.2] with u hu
    exact fun g ↦ by rw [map_mul,hu]
  let e : smoothVectors p ≃ₗ[K] smoothVectors (p.comp d) := {
    toFun := fun z ↦ ⟨_,h₁ z⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun z ↦ ⟨_,h₂ z⟩
    left_inv := fun z ↦ Subtype.ext (funext fun g ↦ congrArg z.val (θ.apply_symm_apply g))
    right_inv := fun z ↦ Subtype.ext (funext fun g ↦ congrArg z.val (θ.symm_apply_apply g))
  }
  exact ⟨e,fun g z ↦ Subtype.ext (funext fun y ↦ congrArg z.val (map_mul θ y g).symm)⟩

end Pairings

end BUFM.LLC
end
