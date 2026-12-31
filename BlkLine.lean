import BlkAdjust



/-! # Transport of coordinate lines and nonzero entries -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix Module
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B M P : GL ι k} {H S : Subgroup (GL ι k)}

variable {i j r : ι}

def Carries (A : GL ι k) (i j : ι) := ∀ b, b ≠ j → A.val b i = 0

theorem colNonzero (A : GL ι k) (i : ι) : ∃ b, A.val b i ≠ 0 := by
  by_contra! h
  have e : (A.inv * A.val) i i = 1 := by rw [A.inv_val,Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at e
  simp [h] at e

theorem Carries.nonzero (h : Carries A i j) : A.val j i ≠ 0 := by
  obtain ⟨b,hb⟩ := colNonzero A i
  rwa [show j = b from (of_not_not fun e ↦ hb (h b e)).symm]

theorem Carries.entry (h : Carries B i j) (A : GL ι k) (r : ι) :
    (A*B).val r i = A.val r j * B.val j i := by
  rw [Units.val_mul,Matrix.mul_apply,Finset.sum_eq_single j]
  · intro b _ hb
    rw [h b hb,mul_zero]
  simp

theorem Carries.mul (ha : Carries A j r) (hb : Carries B i j) :
    Carries (A*B) i r := by
  intro s hs
  rw [hb.entry,ha s hs,zero_mul]

theorem Carries.inv (h : Carries A i j) : Carries A⁻¹ j i := by
  intro s hs
  apply (mul_eq_zero.mp _).resolve_right h.nonzero
  rw [← h.entry,inv_mul_cancel,Units.val_one,Matrix.one_apply_ne hs]

theorem Carries.same (ha : Carries A i j) (hb : Carries B i j) : A⁻¹ * B ∈ line k i :=
  (inLine i).mpr (ha.inv.mul hb)

theorem regularColumn (hs : Simple H) (x : GL ι k) (i j : ι) :
    ∃ g ∈ H, (g*x).val j i ≠ 0 := by
  let V : Submodule k (ι → k) := {
    carrier := {v | ∀ g ∈ H, action g v j = 0}
    add_mem' := fun {v u} a b g hg ↦ by rw [map_add,Pi.add_apply,a _ hg,b _ hg,add_zero]
    zero_mem' := fun _ _ ↦ by rw [map_zero]; rfl
    smul_mem' := fun c v a g hg ↦ by rw [map_smul,Pi.smul_apply,a _ hg,smul_zero] }
  have hv : Invariant H V := by
    intro g hg y hy z hz
    have h := hy (z*g) (H.mul_mem hz hg)
    rwa [map_mul] at h
  have hb := (hs V hv).resolve_right (fun h ↦ by
    have hv : (1 : ι → k) ∈ V := h.symm ▸ Submodule.mem_top
    have e := hv _ H.one_mem
    rw [map_one (action (k:=k) (ι:=ι))] at e
    exact (one_ne_zero : (1:k) ≠ 0) e)
  by_contra! ht
  have hx : (fun a ↦ x.val a i) ∈ V := by
    intro g hg
    exact ht g hg
  rw [hb,Submodule.mem_bot] at hx
  obtain ⟨a,ha⟩ := colNonzero x i
  exact ha (congrFun hx a)


end BUFM.SingleBlock.Direct
end
