import CoreBatch10601
import CoreBatch00559
import BUFM.SinglePower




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
open BUFM.PositiveBG.RealCohomology
open Transvection Transvection.Slice BUFM.SingleBlock Matrix Module
namespace Pole
variable {k W : Type u} [Field k] [Fintype W] [DecidableEq W]
    {Q P B C D : Matrix W W k} {m n : ℕ}

theorem kernel_bound {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {b c : V ≃ₗ[k] V} (hb : ∀ x, b x = x → x = 0) (hc : Form.OneLine c) :
    finrank k (LinearMap.ker ((c⁻¹*b).toLinearMap - 1)) ≤ 1 := by
  let L := LinearMap.ker ((c⁻¹*b).toLinearMap - 1)
  have hx (x : L) : b x.val = c x.val := by
    have h : c.symm (b x.val) - x.val = 0 := x.prop
    exact c.symm_apply_eq.mp (sub_eq_zero.mp h)
  by_cases ha : ∃ x : L, c x.val ≠ x.val
  · obtain ⟨x,hu⟩ := ha
    apply finrank_le_one x
    intro y
    obtain ⟨s,hs⟩ := hc x.val y.val hu
    refine ⟨s,Subtype.ext ?_⟩
    rw [Submodule.coe_smul]
    symm
    apply sub_eq_zero.mp
    apply hb
    rw [map_sub,map_smul,hx,hx]
    rw [smul_sub] at hs
    rw [sub_eq_iff_eq_add.mp hs]
    abel
  · push_neg at ha
    apply finrank_le_one (0 : L)
    intro y
    exact ⟨0,by rw [smul_zero];exact Subtype.ext (hb _ ((hx y).trans (ha y))).symm⟩

theorem long [CharZero k] (d : Data Q P B C D m n) (q : IsUnit Q) (hm : 0 < m) :
    ∃ g : Space P ≃ₗ[k] Space P, Action P (D * B) g ∧ Long (g.toLinearMap - 1) := by
  have v : Valid Q P := ⟨q,d.skew,d.idem,d.adjoint⟩
  obtain ⟨b,hb⟩ := exists_action v d.deck d.deck_form
  obtain ⟨c,hc⟩ := exists_action v d.loop d.loop_form
  have h := (hc.inv d.left_inv).mul hb
  exact ⟨_,h,long_of_invariants ⟨n,h.nil d.idem d.unipotent⟩
    (kernel_bound (hb.no_fixed (Nat.cast_ne_zero.mpr hm.ne') d.sum) (hc.oneLine d.idem d.one_line))⟩
end Pole
end BUFM.PoleProof
end

