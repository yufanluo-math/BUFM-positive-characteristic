import CoreBatch00414
import CoreBatch00503
import CoreBatch00425





/-! # Integral double cosets and the effect of constant shifts -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Matrix Control Control.Panel
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 430000
set_option linter.unusedSectionVars false
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}

open BUFM.Isobaric.Chamber Parabolic.Blocks

def diagPower (P : Panel.Place.{u}) (a : ι → ℤ) : GL ι P.F :=
  P.fullTorus ι (fun i ↦ P.uniformizer ^ a i)

theorem diagPower_shift {a b : ι → ℤ} {c : ℤ} (he : ∀ i, a i = b i + c) :
    diagPower P a = diagPower P b * scalarElement ι P.F (P.uniformizer^c) := by
  have hf : scalarElement ι P.F (P.uniformizer^c) =
      P.fullTorus ι (fun _ ↦ P.uniformizer ^ c) := Units.ext rfl
  rw [hf,diagPower,diagPower,← map_mul]
  congr 1
  funext i
  rw [Pi.mul_apply,he,zpow_add]

theorem diagPower_conj (a : ι → ℤ) (g : GL ι P.F) (i j : ι) :
    (diagPower P a * g * (diagPower P a)⁻¹).val i j =
      (P.uniformizer^(a i-a j)).val * g.val i j := by
  change (diagonal (fun i ↦ (P.uniformizer ^ a i).val) * g.val *
    diagonal (fun i ↦ ((P.uniformizer ^ a i)⁻¹).val)) i j = _
  rw [mul_diagonal,diagonal_mul,zpow_sub,Units.val_mul,mul_right_comm]

theorem diagonal_of_isolated {s : GL ι P.F} (h : isolatedAway s ∅) :
    ∃ u : ι → P.Fˣ, s = P.fullTorus ι u := by
  have hs : s ∈ P.standardB ι := by
    intro a b hb
    exact (h a (by simp) b (Ne.symm (ne_of_lt hb))).1
  refine ⟨P.diagonalMap ι ⟨s,hs⟩,Units.ext ?_⟩
  ext i j
  rw [Place.torus_matrix,diagonal_apply]
  split
  · subst j; rfl
  · exact (h i (by simp) j (by assumption)).1

theorem cartan (d : P.Valuation) (s : GL ι P.F) :
    ∃ k l : P.hyp ι, ∃ a : ι → ℤ, s = k.val * diagPower P a * l.val := by
  have he : isolatedAway s Finset.univ := fun i hi ↦ (hi (Finset.mem_univ _)).elim
  obtain ⟨g,h,ht⟩ := integral_diagonal_reduction d he
  obtain ⟨u,hu⟩ := diagonal_of_isolated ht
  obtain ⟨a,k,hk⟩ := Frame.mod_compact d u
  refine ⟨g⁻¹,k*h⁻¹,a.toAdd,?_⟩
  have hv : diagPower P a.toAdd * k.val = g.val * s * h.val := hk.symm.trans hu.symm
  rw [Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_inv,← mul_assoc,
      mul_assoc _ (diagPower _ _) k.val,hv,mul_assoc g.val s h.val,inv_mul_cancel_left,
      mul_inv_cancel_right]

end BUFM.Jacquet.Factors
end
