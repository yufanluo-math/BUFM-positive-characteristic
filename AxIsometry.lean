import CoreBatch10308
import CoreBatch10276





/-! # Isometry of the entire Galois action on a chosen completion -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open BUFM.PositiveBG.SinglePlace.Hodge TateFixed
variable (D : Cp.{0} p)

theorem norm_action (g : G p) (x : D.C) : ‖action D g x‖ = ‖x‖ := by
  let h := Transport.inverse_on_base (upAction.{0} g) (fixed g)
  let D' : Cp.{0} p := Transport.completion (upAction.{0} g).symm h D.algebraic D
  refine (dense D).induction_on x (isClosed_eq (action_cont D g).norm continuous_norm) ?_
  intro z
  rw [on_base]
  exact D'.compare_norm D (ULift.up z)

theorem distances (L : IntermediateField ℚ_[p] (A p)) (x : D.C)
    (hx : ∀ g ∈ L.fixingSubgroup, operation D g x = x)
    (g : A p ≃ₐ[L] A p) (y : A p) : ‖emb D (g y) - x‖ = ‖emb D y - x‖ := by
  let g' : G p := g.restrictScalars ℚ_[p]
  have hg : g' ∈ L.fixingSubgroup :=
    (L.mem_fixingSubgroup_iff _).mpr (fun z hz ↦ g.commutes (⟨z,hz⟩:L))
  calc
    _ = ‖action D g' (emb D y - x)‖ := by
      rw [map_sub, on_base, show action D g' x = x from hx _ hg]
      rfl
    _ = _ := norm_action D g' _

end BUFM.FixedField
end
