import CoreBatch16110



/-! # From finiteness for specified compact coefficients to multiplicities -/
noncomputable section
namespace BUFM.PositiveBG.CuspidalTensor.Multiplicity
open LinearMap Module Jacquet Jacquet.UnitaryForm
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
variable {k C V : Type u} [Field k] [Group C] [AddCommGroup V] [Module k V]
    {c : C →* Module.End k V} {D T : Submodule k V}

/-- Finiteness at fixed level when the coefficient functions of the
compact action lie in a single finite-dimensional space. -/
def TypeFiniteness (c : C →* Module.End k V) (T : Submodule k V) : Prop :=
  ∀ B : Submodule k (C → k), FiniteDimensional k B →
    ∀ W : Submodule k V, W ≤ T →
      (∀ x ∈ W, ∀ l : V →ₗ[k] k, (fun a ↦ l (c a x)) ∈ B) →
      FiniteDimensional k W

def coefficientMap (h : Preserved c D) (z : D) :
    (D →ₗ[k] k) →ₗ[k] (C → k) where
  toFun l a := l ⟨c a z.val,h a _ z.prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem TypeFiniteness.finite (hf : TypeFiniteness c T) (hD : SimplePart c D)
    (h : FiniteDimensional k D) : finiteMultiplicity hD.2.1 T := by
  letI := h
  obtain ⟨u,hu,hu'⟩ := (Submodule.ne_bot_iff _).mp hD.1
  let z : D := ⟨u,hu⟩
  let W := (homs hD.2.1 T).map (ev z)
  have hw : W ≤ T := by
    rintro _ ⟨f,hf,rfl⟩
    exact hf.2 z
  have hw' : FiniteDimensional k W := by
    apply hf (LinearMap.range (coefficientMap hD.2.1 z)) inferInstance W hw
    rintro _ ⟨f,hf',rfl⟩ l
    refine ⟨l.comp f,?_⟩
    funext a
    exact congrArg l (hf'.1 a z)
  let F : homs hD.2.1 T →ₗ[k] W :=
    ((ev z).comp (homs hD.2.1 T).subtype).codRestrict W
      (fun f ↦ ⟨f.val,f.prop,rfl⟩)
  have hi : Function.Injective F := by
    intro f g he
    have h0 : (f.val - g.val) z ∈ (⊥ : Submodule k V) := by
      exact (Submodule.mem_bot k).mpr (sub_eq_zero.mpr (congrArg Subtype.val he))
    have ha : f.val - g.val ∈ homs hD.2.1 ⊤ :=
      ⟨((homs hD.2.1 T).sub_mem f.prop g.prop).1,fun _ ↦ Submodule.mem_top⟩
    have hb : Preserved c (⊥ : Submodule k V) := by
      intro a x hx
      rw [Submodule.mem_bot] at hx ⊢
      rw [hx,map_zero]
    have hh := whole_type hD hb (z:=z) hu' ha h0
    exact Subtype.ext (sub_eq_zero.mp (LinearMap.ext (fun y ↦ (Submodule.mem_bot k).mp (hh.2 y))))
  exact FiniteDimensional.of_injective F hi

end BUFM.PositiveBG.CuspidalTensor.Multiplicity
end
