import PencilRHSpecialize
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.ProperSpace

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

namespace Track
variable {X : Type u} [Finite X]
  {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] [PreconnectedSpace Y]
  [FirstCountableTopology Y]
  {E : Type w} [MetricSpace E] [ProperSpace E]
  {f : Y → X → E} {g : ℕ → Y → E}

theorem gap (hf : ∀ i, Continuous (fun y => f y i)) (hi : ∀ y, Injective (f y))
    (a : Y) (i : X) : ∃ δ : ℝ, 0 < δ ∧ ∀ y j, j ≠ i → δ < dist (f y j) (f y i) := by
  have ht : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j, ∀ y, j ≠ i → δ < dist (f y j) (f y i) := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ _ hn => (hn hj).elim
    obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMinOn ⟨a,mem_univ a⟩
      ((hf j).dist (hf i)).continuousOn
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (dist_pos.mpr ((hi u).ne hj)))] with δ hδ
    exact fun y _ => lt_of_lt_of_le hδ (hu (mem_univ y))
  have hp : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hh⟩ := (hp.and ht).exists
  exact ⟨δ,hδ,fun y j hj => hh j y hj⟩

def Compatible (f : Y → X → E) (g : ℕ → Y → E) : Prop :=
  ∀ (k : ℕ → ℕ) (y : ℕ → Y) (a : Y) (b : E), Tendsto k atTop atTop →
    Tendsto y atTop (𝓝 a) → Tendsto (fun n => g (k n) (y n)) atTop (𝓝 b) →
      ∃ i, f a i = b

theorem boundary (hf : ∀ i, Continuous (fun y => f y i)) (hc : Compatible f g) (a : Y)
    (i : X) {δ : ℝ} (hd : 0 < δ) (hδ : ∀ y j, j ≠ i → δ < dist (f y j) (f y i)) :
    ∀ᶠ n in atTop, ∀ y : Y, dist (g n y) (f y i) ≠ δ := by
  by_contra! h
  obtain ⟨y₀,_,hmax⟩ := isCompact_univ.exists_isMaxOn ⟨a,mem_univ a⟩
    ((hf i).dist (continuous_const (y:=f a i))).continuousOn
  have he : ∀ n : ℕ, ∃ k ≥ n, ∃ y : Y, dist (g k y) (f y i) = δ := by
    intro n
    by_contra! he
    exact h (eventually_atTop.mpr ⟨n,he⟩)
  choose k hk y hy using he
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨c,_,u,hu,hc'⟩ := isCompact_univ.tendsto_subseq (x:=y) (fun _ => mem_univ _)
  have hw (n : ℕ) : g (k (u n)) (y (u n)) ∈ closedBall (f a i)
      (δ + dist (f y₀ i) (f a i)) := by
    rw [mem_closedBall]
    exact (dist_triangle _ (f (y (u n)) i) _).trans (add_le_add (hy _).le (hmax (mem_univ _)))
  obtain ⟨d,_,v,hv,hd'⟩ := (isCompact_closedBall _ _).tendsto_subseq hw
  obtain ⟨j,hj⟩ := hc (k ∘ u ∘ v) (y ∘ u ∘ v) c d
    (ht.comp (hu.tendsto_atTop.comp hv.tendsto_atTop)) (hc'.comp hv.tendsto_atTop) hd'
  have hd'' : dist (f c j) (f c i) = δ := by
    rw [hj]
    refine tendsto_nhds_unique (hd'.dist ((hf i).continuousAt.tendsto.comp
      (hc'.comp hv.tendsto_atTop))) ?_
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (hy _).symm)
  by_cases he : j = i
  · rw [he,dist_self] at hd''
    exact hd.ne hd''
  exact (hδ c j he).ne hd''.symm
end Track
end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

namespace Track
variable {X : Type u} [Finite X]
  {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] [PreconnectedSpace Y]
  [FirstCountableTopology Y]
  {E : Type w} [MetricSpace E] [ProperSpace E]
  {f : Y → X → E} {g : ℕ → Y → E}

theorem follow (hf : ∀ i, Continuous (fun y => f y i)) (hi : ∀ y, Injective (f y))
    (hg : ∀ n, Continuous (g n)) (hc : Compatible f g) (a : Y) (i : X)
    (h : Tendsto (fun n => g n a) atTop (𝓝 (f a i))) (b : Y) :
    Tendsto (fun n => g n b) atTop (𝓝 (f b i)) := by
  obtain ⟨δ,hδ,hg'⟩ := gap hf hi a i
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let d := min δ ε
  have hd : 0 < d := lt_min hδ hε
  have hbound := boundary hf hc a i hd (fun y j hj =>
    lt_of_le_of_lt (min_le_left _ _) (hg' y j hj))
  filter_upwards [hbound,Metric.tendsto_nhds.mp h d hd] with n hb hn
  apply lt_of_lt_of_le _ (show d ≤ ε from min_le_right _ _)
  by_contra! h'
  obtain ⟨y,hy⟩ := intermediate_value_univ a b ((hg n).dist (hf i))
    (show d ∈ Icc _ _ from ⟨hn.le,h'⟩)
  exact hb y hy

theorem anchor [Nonempty X] {s : X → E} (hs : Injective s) (k : ℕ → X) (i : X)
    (hk : Tendsto (fun n => s (k n)) atTop (𝓝 (s i))) :
    ∀ᶠ n in atTop, k n = i := by
  have hh : s i ∉ s '' {j | j ≠ i} := by
    rintro ⟨j,hj,hji⟩
    exact hj (hs hji)
  have hf : (s '' {j | j ≠ i}).Finite := (Set.toFinite _).image _
  filter_upwards [hk.eventually (hf.isClosed.isOpen_compl.eventually_mem hh)] with n hn
  exact by_contra fun e => hn ⟨k n,e,rfl⟩
end Track
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Track.follow
