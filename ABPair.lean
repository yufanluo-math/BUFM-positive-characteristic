import CoreBatch10131
import CoreBatch10105




set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Factors Layers TensorProduct
open scoped TensorProduct
namespace Factor
variable {K G H V W Y Z : Type u} [Field K] [Group G] [Group H]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : H →* End K W} {t : G →* End K Y} {a : H →* End K Z}
    {M N : Submodule K (V ⊗[K] W)}

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H]

theorem Edge.pull {D : Type u} [Group D] {T : Submodule K V} {U : Submodule K Y} {q : Prop}
    (h : Edge q r T t U) (d : D →* G) : Edge q (r.comp d) T (t.comp d) U := by
  constructor
  · intro hq
    obtain ⟨p,hp,he⟩ := h.1 hq
    exact ⟨p,fun g ↦ hp (d g),he⟩
  intro hq
  obtain ⟨p,hp,he,hi⟩ := h.2 hq
  exact ⟨p,fun g ↦ hp (d g),he,hi⟩

theorem both (hr : LocallyFixed r) (hs : LocallyFixed s) (hg : Graded r) (hf : Graded s)
    (hM : Stable (cross r s) M) (hn : M ≠ ⊥) (q : Prop) :
    ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module K Y) (t : G →* End K Y)
      (Z : Type u) (_ : AddCommGroup Z) (_ : Module K Z) (a : H →* End K Z)
      (U : Submodule K (Y ⊗[K] Z)), Component r t ∧ Component s a ∧
      Stable (cross t a) U ∧ U ≠ ⊥ ∧ Edge q (cross r s) M (cross t a) U := by
  obtain ⟨Y,_,_,t,B,ht,hB,hb,h₁⟩ := project_left hr hg hM hn q
  obtain ⟨Z,_,_,a,C,ha,hC,hc,h₃⟩ := project_left hs hf (swap_stable hB) (swap_ne hb) q
  let d : G × H →* H × G := ⟨⟨Prod.swap,rfl⟩,fun _ _ ↦ rfl⟩
  have h₂ : Edge q (cross t s) B ((cross s t).comp d) (swapped B) :=
    Edge.iso q (TensorProduct.comm K Y W) (fun g x ↦ reverse x g) hB
  have h' : Stable ((cross a t).comp d) C := fun g ↦ hC (d g)
  have h₄ : Edge q ((cross a t).comp d) C (cross t a) (swapped C) :=
    Edge.iso q (TensorProduct.comm K Z Y) (fun g x ↦ reverse x (d g)) h'
  exact ⟨Y,inferInstance,inferInstance,t,Z,inferInstance,inferInstance,a,_,
    ht,ha,swap_stable hC,swap_ne hc,((h₁.trans h₂).trans (h₃.pull d)).trans h₄⟩

theorem project_factor (ht : Simple t) {p : (Y ⊗[K] Z) →ₗ[K] V ⊗[K] W}
    (hp : ∀ g x, p (cross t a g x) = cross r s g (p x)) (hn : p ≠ 0) :
    ∃ f : Y →ₗ[K] V, Function.Injective f ∧ ∀ g x, f (t g x) = r g (f x) := by
  have hh : ∃ y z, p (y ⊗ₜ[K] z) ≠ 0 := by
    by_contra! h
    apply hn
    ext y z
    exact h y z
  obtain ⟨y,z,h⟩ := hh
  obtain ⟨ℓ,hℓ⟩ : ∃ f : W →ₗ[K] K, coeff f (p (y ⊗ₜ[K] z)) ≠ 0 := by
    by_contra! hz
    exact h (coeff_sep hz)
  let f := (coeff ℓ).comp (p.comp ((TensorProduct.mk K Y Z).flip z))
  have hf (g) (x) : f (t g x) = r g (f x) := by
    have hm := congrArg (coeff ℓ) (hp (g,1) (x ⊗ₜ[K] z))
    simpa only [cross_pure,map_one,End.one_apply,coeff_action,
      show (1:End K W) = LinearMap.id from rfl,LinearMap.comp_id] using hm
  exact ⟨f,Homogeneous.Occurs.injective ht hf ⟨y,hℓ⟩,hf⟩

end Factor
end BUFM.LLC
end
