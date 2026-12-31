import CoreBatch10019
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basis






/-! Reduction on principal fibres and diagonal coordinates after base change. -/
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

open Module Submodule.IsPrincipal TensorProduct
open scoped TensorProduct

variable {A : Type u} [CommRing A] {V : Type v} [AddCommGroup V] [Module A V]

theorem sequence_of_free [IsDomain A] [IsPrincipalIdealRing A]
    [Module.Free A V] [Module.Finite A V] :
    BUFM.FibreDimension.FibreSequence A V := by
  unfold BUFM.FibreDimension.FibreSequence
  dsimp only
  rw [Module.finrank_baseChange]
  intro I _
  let U := (Module.finBasis A V).equivFun
  let f : V →ₗ[A] (Fin (finrank A V) → A ⧸ I) :=
    LinearMap.pi fun i ↦ (Ideal.Quotient.mkₐ A I).toLinearMap.comp
      ((LinearMap.proj i).comp U.toLinearMap)
  refine ⟨generator I,generator_mem I,f,?_⟩
  intro x hx
  have h (i : Fin (finrank A V)) : U x i ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx i)
  choose y hy using fun i ↦ (mem_iff_eq_smul_generator I).mp (h i)
  refine ⟨U.symm y,U.injective ?_⟩
  rw [map_smul,U.apply_symm_apply]
  funext i
  exact (mul_comm (generator I) (y i)).trans (hy i).symm

variable {I : Type w} [Fintype I] (S : Type u) [CommRing S] [Algebra A S]
  (U : V ≃ₗ[A] (I → A))

def extend : (S ⊗[A] V) ≃ₗ[S] (I → S) :=
  (LinearEquiv.baseChange A S V _ U).trans (piScalarRight A S S I)

theorem extend_tmul (x : S) (v : V) (i : I) :
    extend S U (x ⊗ₜ[A] v) i = algebraMap A S (U v i) * x := by
  simp only [extend,LinearEquiv.trans_apply,LinearEquiv.baseChange,
    AlgebraTensorModule.congr_tmul,LinearEquiv.refl_apply,piScalarRight_apply,
    piScalarRightHom_tmul,Algebra.smul_def]

theorem extend_line (f : Module.End A V) (i : I) (a : A)
    (h : ∀ x, U (f x) i = a * U x i) (y : S ⊗[A] V) :
    extend S U (f.baseChange S y) i = algebraMap A S a * extend S U y i := by
  induction y with
  | zero => simp
  | tmul x v =>
    rw [LinearMap.baseChange_tmul,extend_tmul,extend_tmul,h,map_mul,mul_assoc]
  | add y z hy hz =>
    rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,hy,hz,mul_add]

theorem extend_projection (d : Module.End A V) (i : I) (p : Prop) [Decidable p]
    (h : ∀ x, U (d x) i = if p then U x i else 0) (y : S ⊗[A] V) :
    extend S U (d.baseChange S y) i = if p then extend S U y i else 0 := by
  by_cases hp : p
  · simpa only [hp,ite_true,map_one,one_mul] using
      extend_line S U d i 1 (fun v ↦ by simp [h,hp]) y
  simpa only [hp,ite_false,map_zero,zero_mul] using
    extend_line S U d i 0 (fun v ↦ by simp [h,hp]) y

end BUFM.PoleProof
end

