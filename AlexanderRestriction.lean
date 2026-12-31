import CoreBatch00728
import SphereUniversal




/-! # The local restriction of the middle form along an embedding -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {X : Type u} {Y : Type v} {U : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] {n : ℕ}

/-- The restriction square for Poincaré–Alexander duality. -/
def AtSupport (u : H X (top n)) (j : C(Y,X)) : Prop :=
  ∃ D : Coh Y n ≃+ Pair.Relative (Set.range j)ᶜ n,
    ∀ a : Coh X n, D (pullCoh n j a) =
      Pair.restrict (Set.range j)ᶜ n (cap (degree n) u a)

theorem supported_evaluation (P : Poincare X n) (j : C(Y,X)) (h : AtSupport P.fundamental j)
    (hy : LowerFree Y n) :
    ∃ D : Pair.Relative (Set.range j)ᶜ n ≃+ (H Y n →+ ℤ),
      ∀ x : H X n, ∀ y : H Y n, D (Pair.restrict (Set.range j)ᶜ n x) y =
        P.evaluation x (push n j y) := by
  obtain ⟨D,hd⟩ := h
  refine ⟨D.symm.trans (universal hy),fun x y ↦ ?_⟩
  have e : D (pullCoh n j (P.dual.symm x)) = Pair.restrict (Set.range j)ᶜ n x := by
    rw [hd]
    exact congrArg (Pair.restrict (Set.range j)ᶜ n) (P.dual.apply_symm_apply x)
  rw [← e,AddEquiv.trans_apply,D.symm_apply_apply,natural_universal hy P.lower]
  rfl


end BUFM.Singular.Integral
end
