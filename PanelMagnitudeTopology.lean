import CoreBatch00619
import CoreBatch00744
import Mathlib.GroupTheory.OrderOfElement





/-! # Continuity of the normalized coordinates for a compact open local ring -/

noncomputable section
namespace BUFM.Control.Panel.Place.Valuation
open Matrix Filter Topology
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 460000
set_option linter.unusedSectionVars false
variable {P : Place.{u}} (d : P.Valuation)

open BUFM.PositiveBG.PlaceRing

theorem contracts_pi : d.gauge P.π < 1 := by
  rw [d.gauge_pi]
  exact inv_lt_one_of_one_lt₀ (large P)

theorem small_integer : ∃ p : ℕ, 0 < p ∧ d.gauge (p : P.F) < 1 := by
  refine ⟨Fintype.card P.K,Fintype.card_pos,?_⟩
  obtain ⟨a,ha⟩ := (P.kernel (Fintype.card P.K : P.O)).mp
    (by rw [map_natCast,Nat.cast_card_eq_zero])
  have h : (Fintype.card P.K : P.F) = P.π*a.val := by simpa using ha
  rw [h,d.gauge_mul]
  exact (mul_le_of_le_one_right (d.gauge_nonneg _) ((d.unit_ball _).mpr a.property)).trans_lt
    d.contracts_pi

theorem near {X : Type v} [TopologicalSpace X] (D : PanelTopology P) {f : X → P.F}
    (hf : letI := D.top; Continuous f) (x : X) (b : P.F) :
    ∀ᶠ y in 𝓝 x, (f y - f x) * b ∈ P.O := by
  letI := D.top
  letI := D.ring
  have ht : Continuous (fun y ↦ (f y - f x)*b) := (hf.sub continuous_const).mul continuous_const
  exact (ht.tendsto x).eventually (D.op.mem_nhds (by
    simp only [sub_self,zero_mul,SetLike.mem_coe]
    exact P.O.zero_mem))

theorem continuous_coordinates {X : Type v} [TopologicalSpace X]
    (D : PanelTopology P) {f : X → P.F} (hf : letI := D.top; Continuous f) :
    letI := d.absolute.toNormedField
    Continuous f := by
  letI := d.absolute.toNormedField
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one hε d.contracts_pi
  have h : d.gauge (P.π^r) < ε := by
    change ‖P.π^r‖ < ε
    rw [norm_pow]
    exact hr
  filter_upwards [near D hf x (P.π^r)⁻¹] with y hy
  rw [dist_eq_norm]
  exact ((d.compare _ _ (pow_ne_zero r P.nonzero)).mpr hy).trans_lt h

end BUFM.Control.Panel.Place.Valuation
end
