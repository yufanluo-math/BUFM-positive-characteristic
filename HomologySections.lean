import CoreBatch00621



/-! # Sections of the homology covering in an arbitrary chart -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 490000
universe u v w
namespace LocalSystem
universe z
variable {B : Type u} {E : Type v} {F : Type w} [TopologicalSpace B]
    [TopologicalSpace E] [TopologicalSpace F] {p : E → B}
    {b : B} {n : ℕ}

namespace Atlas
variable (D : Atlas p F)

variable [LocPathConnectedSpace B] (a d : Trivialization F p)

def plane (v : Sheet F n) (b : B) : D.Total n :=
  ⟨b,act (switch a (D.e b) b) v⟩

theorem bridge (ha : b ∈ a.baseSet) (hd : b ∈ d.baseSet) (v : Sheet F n) :
    D.plane a v b = D.plane d (act (switch a d b) v) b := by
  unfold plane
  rw [← act_comp,switch_trans _ _ _ ha hd (D.covers b)]

theorem preferred (b : B) (v : Sheet F n) :
    D.plane (D.e b) v b = (D.label n b v).val := by
  unfold plane
  rw [switch_self _ (D.covers _),act_id]
  rfl

theorem plane_chart (i : B) (ha : b ∈ a.baseSet) (hi : b ∈ (D.e i).baseSet)
    (v : Sheet F n) :
    (D.core n).localTriv i (D.plane a v b) = (b,act (switch a (D.e i) b) v) := by
  refine Prod.ext ?_ ?_
  · rfl
  change D.shift (trivial p) b i b (act (switch a (D.e b) b) v) = _
  rw [D.shift_eq (D.covers _) hi,← act_comp,switch_trans _ _ _ ha (D.covers _) hi]

omit [LocPathConnectedSpace B] in
private theorem continuous_chart {U : Type*} {Z : Type*} [TopologicalSpace U] [TopologicalSpace Z]
    {q : Z → B} (T : Trivialization U q) {x : B} (s : Set B) (h : x ∈ s) (hs : IsOpen s)
    (f : B → Z) (v : B → U) (hf : ∀ y, q (f y) = y) (hx : x ∈ T.baseSet)
    (hv : ContinuousOn v (s ∩ T.baseSet))
    (he : ∀ y ∈ s ∩ T.baseSet, T (f y) = (y,v y)) : ContinuousAt f x := by
  have S : s ∩ T.baseSet ∈ 𝓝 x := (hs.inter T.open_baseSet).mem_nhds ⟨h,hx⟩
  have i : f ⁻¹' T.source ∈ 𝓝 x := by
    filter_upwards [S] with y hy
    exact T.mem_source.mpr ((hf y).symm ▸ hy.2)
  refine (T.toPartialHomeomorph.continuousAt_iff_continuousAt_comp_left i).mpr ?_
  have k : ContinuousAt (fun y : B ↦ (y,v y)) x := continuousAt_id.prodMk (hv.continuousAt S)
  refine k.congr ?_
  filter_upwards [S] with y hy
  exact (he y hy).symm

theorem coordinate_continuous (v : Sheet F n) :
    ContinuousOn (fun b ↦ act (switch a d b) v) (a.baseSet ∩ d.baseSet) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have ht : pathComponentIn x (a.baseSet ∩ d.baseSet) ∈ 𝓝 x :=
    pathComponentIn_mem_nhds ((a.open_baseSet.inter d.open_baseSet).mem_nhds hx)
  apply continuousAt_const.congr
  filter_upwards [ht] with y hy
  exact along (switch a d) (switch_joint a d) hy v

theorem plane_continuous (v : Sheet F n) : ContinuousOn (D.plane a v) a.baseSet := by
  intro x hx
  exact (continuous_chart ((D.core n).localTriv x) a.baseSet hx a.open_baseSet
    (D.plane a v) (fun y ↦ act (switch a (D.e x) y) v)
    (fun _ ↦ rfl) (D.covers _) (coordinate_continuous a (D.e x) v)
    (fun _ h ↦ D.plane_chart a x h.1 h.2 v)).continuousWithinAt
end Atlas

end LocalSystem
end BUFM.Singular
end
