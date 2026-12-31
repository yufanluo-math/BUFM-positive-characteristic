import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import CoreBatch00587


-- CesaroFixed
section


/-! # Simultaneous fixed points on a compact set of functionals

We only need stability under finite averages. Reindexing need not commute
on the ambient product, only on the compact subset under consideration.
-/
noncomputable section
namespace BUFM.InvariantMeans
open Filter Set Topology
universe u v
variable {I : Type u} {J : Type v}

def avg (n : ℕ) (a : ℕ → I → ℝ) (i : I) : ℝ := (∑ k ∈ Finset.range n, a k i) / n

structure Family (S : Set (I → ℝ)) : Prop where
  compact : IsCompact S
  nonempty : S.Nonempty
  bound : ∀ i, ∃ B, ∀ m ∈ S, |m i| ≤ B
  average : ∀ n : ℕ, 0 < n → ∀ a : ℕ → I → ℝ, (∀ k, a k ∈ S) → avg n a ∈ S

variable {S : Set (I → ℝ)}

theorem Family.single (C : Family S) (r : I → I)
    (stable : ∀ m ∈ S, m ∘ r ∈ S) :
    ∃ m ∈ S, m ∘ r = m := by
  obtain ⟨m,hm⟩ := C.nonempty
  let a (k : ℕ) := (fun f : I → ℝ ↦ f ∘ r)^[k] m
  have step (k : ℕ) : a (k+1) = a k ∘ r := Function.iterate_succ_apply' _ _ _
  have ha (k : ℕ) : a k ∈ S := by
    induction k with
    | zero => exact hm
    | succ k ih => rw [step]; exact stable _ ih
  let b (n : ℕ) := avg n a
  have hb : map b atTop ≤ 𝓟 S := by
    apply le_principal_iff.mpr
    rw [mem_map]
    exact (eventually_gt_atTop (0 : ℕ)).mono fun n hn ↦ C.average n hn _ ha
  obtain ⟨f,hf,hc⟩ := C.compact.exists_mapClusterPt hb
  refine ⟨f,hf,funext fun i ↦ sub_eq_zero.mp ?_⟩
  obtain ⟨B,hB⟩ := C.bound i
  let d (x : I → ℝ) := x (r i) - x i
  have hd : Continuous d := (continuous_apply _).sub (continuous_apply _)
  have eq (n : ℕ) : (d ∘ b) n = (a n i - a 0 i) / n := by
    change avg n a (r i) - avg n a i = _
    unfold avg
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simpa only [step, Function.comp_apply] using
      congrArg (fun t : ℝ ↦ t / n) (Finset.sum_range_sub (fun k ↦ a k i) n)
  have ht : Tendsto (d ∘ b) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_div_atTop_nhds_zero_nat (-(B+B)))
      (tendsto_const_div_atTop_nhds_zero_nat (B+B)) ?_ ?_
    · exact Eventually.of_forall fun n ↦ by
        rw [eq]
        exact div_le_div_of_nonneg_right
          (abs_le.mp ((abs_sub _ _).trans (add_le_add (hB _ (ha n)) (hB _ (ha 0))))).1
          (Nat.cast_nonneg _)
    exact Eventually.of_forall fun n ↦ by
      rw [eq]
      exact div_le_div_of_nonneg_right
        (abs_le.mp ((abs_sub _ _).trans (add_le_add (hB _ (ha n)) (hB _ (ha 0))))).2
        (Nat.cast_nonneg _)
  exact eq_of_nhds_neBot ((hc.continuousAt_comp hd.continuousAt).clusterPt.mono ht)

def fixed (S : Set (I → ℝ)) (r : J → I → I) :=
  {m ∈ S | ∀ j, m ∘ r j = m}

theorem fixed_compact (C : Family S) (r : J → I → I) : IsCompact (fixed S r) := by
  apply C.compact.inter_right
  change IsClosed {m : I → ℝ | ∀ j, m ∘ r j = m}
  rw [setOf_forall]
  exact isClosed_iInter fun j ↦
    isClosed_eq (continuous_pi fun i ↦ continuous_apply (r j i)) continuous_id

theorem Family.restrict (C : Family S) {r : J → I → I} (h : (fixed S r).Nonempty) :
    Family (fixed S r) where
  compact := fixed_compact C r
  nonempty := h
  bound i := by
    obtain ⟨b,hb⟩ := C.bound i
    exact ⟨b,fun m hm ↦ hb m hm.1⟩
  average n hn a ha := by
    refine ⟨C.average n hn a (fun k ↦ (ha k).1),fun j ↦ funext fun i ↦ ?_⟩
    exact congrArg (fun t : ℝ ↦ t / n) (Finset.sum_congr rfl
      (fun k _ ↦ congrFun ((ha k).2 j) i) :
        (∑ k ∈ Finset.range n, a k (r j i)) = ∑ k ∈ Finset.range n, a k i)

theorem Family.simultaneous (C : Family S) (r : J → I → I)
    (stable : ∀ j, ∀ m ∈ S, m ∘ r j ∈ S)
    (comm : ∀ j k, ∀ m ∈ S, (m ∘ r j) ∘ r k = (m ∘ r k) ∘ r j) :
    Family (fixed S r) := by
  classical
  have fin (u : Finset J) : (fixed S (fun j : u ↦ r j)).Nonempty := by
    induction u using Finset.induction_on with
    | empty =>
      obtain ⟨m,hm⟩ := C.nonempty
      exact ⟨m,hm,fun j ↦ by obtain ⟨j,hj⟩ := j; simp at hj⟩
    | @insert j u _ ih =>
      have st : ∀ m ∈ fixed S (fun k : u ↦ r k), m ∘ r j ∈ fixed S (fun k : u ↦ r k) := by
        intro m hm
        refine ⟨stable j m hm.1,fun k ↦ ?_⟩
        exact (comm j k m hm.1).trans (congrArg (· ∘ r j) (hm.2 k))
      obtain ⟨m,hm,he⟩ := (C.restrict ih).single (r j) st
      refine ⟨m,hm.1,?_⟩
      rintro ⟨k,hk⟩
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact he
      exact hm.2 ⟨k,hk⟩
  apply C.restrict
  have hclosed (j : J) : IsClosed {m : I → ℝ | m ∘ r j = m} :=
    isClosed_eq (continuous_pi fun i ↦ continuous_apply (r j i)) continuous_id
  obtain ⟨m,hm,hj⟩ := C.compact.inter_iInter_nonempty _ hclosed (by
    intro u
    obtain ⟨m,hm,h⟩ := fin u
    exact ⟨m,hm,mem_iInter₂.mpr fun j hj ↦ h ⟨j,hj⟩⟩)
  exact ⟨m,hm,fun j ↦ mem_iInter.mp hj j⟩

end BUFM.InvariantMeans
end

end


-- ProbabilityMeans
section


/-! # The compact family of real probability means -/
noncomputable section
namespace BUFM.InvariantMeans
open Filter Set Topology
open scoped CompactlySupported
universe u v
variable {X : Type u} [TopologicalSpace X] [CompactSpace X]

def means (X : Type u) [TopologicalSpace X] [CompactSpace X] : Set (C(X, ℝ) → ℝ) :=
  {m | (∀ f, |m f| ≤ ‖f‖) ∧ m 1 = 1 ∧ (∀ f g, m (f+g) = m f + m g) ∧
    (∀ (t : ℝ) f, m (t • f) = t * m f) ∧ ∀ f, 0 ≤ f → 0 ≤ m f}

theorem means_closed : IsClosed (means X) := by
  simp only [means, setOf_and, setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_) (IsClosed.inter ?_ (IsClosed.inter
    (isClosed_iInter fun f ↦ isClosed_iInter fun g ↦ ?_) (IsClosed.inter
      (isClosed_iInter fun t ↦ isClosed_iInter fun f ↦ ?_)
      (isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦ ?_))))
  · exact isClosed_le (continuous_apply i).abs continuous_const
  · exact isClosed_eq (continuous_apply 1) continuous_const
  · exact isClosed_eq (continuous_apply _) ((continuous_apply f).add (continuous_apply g))
  · exact isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply f))
  exact isClosed_le continuous_const (continuous_apply f)

theorem means_family [Nonempty X] : Family (means X) where
  compact := by
    have hc := isCompact_univ_pi (fun f : C(X, ℝ) ↦ isCompact_Icc (a := -‖f‖) (b := ‖f‖))
    exact hc.of_isClosed_subset means_closed fun _ hm f _ ↦ abs_le.mp (hm.1 f)
  nonempty := by
    let x := Classical.arbitrary X
    exact ⟨fun f ↦ f x, fun f ↦ by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x,
      rfl,fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ hf ↦ hf x⟩
  bound i := ⟨‖i‖,fun _ hm ↦ hm.1 i⟩
  average n hn a ha := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold avg
    refine ⟨fun f ↦ ?_,?_,fun f g ↦ ?_,fun t f ↦ ?_,fun f hf ↦ ?_⟩
    · rw [abs_div,abs_of_pos hn',div_le_iff₀ hn']
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _k ∈ Finset.range n, ‖f‖ := Finset.sum_le_sum fun k _ ↦ (ha k).1 f
        _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]
    · simp only [fun k ↦ (ha k).2.1, Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      exact div_self hn'.ne'
    · simp only [fun k ↦ (ha k).2.2.1 f g, Finset.sum_add_distrib, add_div]
    · simp only [fun k ↦ (ha k).2.2.2.1 t f, ← Finset.mul_sum,mul_div_assoc]
    exact div_nonneg (Finset.sum_nonneg (fun k _ ↦ (ha k).2.2.2.2 f hf)) hn'.le

def pull (r : C(X, X)) (f : C(X, ℝ)) := f.comp r

theorem pull_mean (r : C(X, X)) (m : C(X, ℝ) → ℝ) (h : m ∈ means X) :
    m ∘ pull r ∈ means X := by
  refine ⟨fun f ↦ ?_,h.2.1,fun f g ↦ h.2.2.1 (pull r f) (pull r g),
    fun t f ↦ h.2.2.2.1 t (pull r f), fun f hf ↦ h.2.2.2.2 _ (fun x ↦ hf (r x))⟩
  exact (h.1 _).trans (((pull r f).norm_le (norm_nonneg f)).mpr
    (fun x ↦ f.norm_coe_le_norm (r x)))

def lin (m : C(X, ℝ) → ℝ) (h : m ∈ means X) : C_c(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := m f.toContinuousMap
  map_add' f g := h.2.2.1 f.toContinuousMap g.toContinuousMap
  map_smul' t f := h.2.2.2.1 t f.toContinuousMap

theorem pos (m : C(X, ℝ) → ℝ) (h : m ∈ means X) :
    ∀ f, 0 ≤ f → 0 ≤ lin m h f := fun f hf ↦ h.2.2.2.2 _ (fun x ↦ hf x)

end BUFM.InvariantMeans
end

end


-- InvariantProbability
section


/-! # Riesz realization of an invariant probability mean

No countability condition is needed on the compact Hausdorff space. The two
Riesz estimates compare the measure of compact subsets of the inverse image
with that of the original open set. Complements give the reverse inequality.
-/
noncomputable section
namespace BUFM.InvariantMeans
open Set Topology MeasureTheory
open scoped CompactlySupported
universe u v
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

variable (m : C(X, ℝ) → ℝ) (h : m ∈ means X)

def realize := RealRMK.rieszMeasure (pos m h)

theorem regular : (realize m h).Regular := by
  unfold realize RealRMK.rieszMeasure
  infer_instance

theorem probability : IsProbabilityMeasure (realize m h) := by
  let f : C_c(X, ℝ) := ⟨1, HasCompactSupport.of_compactSpace _⟩
  have he : ENNReal.ofReal (lin m h f) = 1 :=
    (congrArg ENNReal.ofReal h.2.1).trans ENNReal.ofReal_one
  constructor
  rw [← he]
  apply le_antisymm
  · exact RealRMK.rieszMeasure_le_of_eq_one (pos m h) (f:=f) (fun _ ↦ zero_le_one)
      isCompact_univ (fun _ _ ↦ rfl)
  exact RealRMK.le_rieszMeasure_tsupport_subset (pos m h) (f:=f)
    (fun _ ↦ ⟨zero_le_one,le_rfl⟩) (subset_univ _)

variable (r : C(X, X)) (hr : m ∘ pull r = m)
include hr

theorem compact_le {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hsub : K ⊆ r ⁻¹' U) :
    realize m h K ≤ realize m h U := by
  obtain ⟨L,_,hc,hi,hs⟩ := exists_compact_closed_between (hK.image r.continuous) hU
    (image_subset_iff.mpr hsub)
  obtain ⟨φ,ho,hz,hφ,hb⟩ := exists_continuous_one_zero_of_isCompact (hK.image r.continuous)
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hi)
  let f : C_c(X, ℝ) := ⟨φ,hφ⟩
  let g : C_c(X, ℝ) := ⟨pull r φ,HasCompactSupport.of_compactSpace _⟩
  have hsupp : tsupport f ⊆ U := by
    refine (closure_minimal ?_ hc).trans hs
    intro x hx
    by_contra h'
    exact hx (hz (show x ∈ (interior L)ᶜ from fun hh ↦ h' (interior_subset hh)))
  have hgf : lin m h g = lin m h f := congrFun hr φ
  apply (RealRMK.rieszMeasure_le_of_eq_one (pos m h) (f:=g)
    (fun x ↦ (hb (r x)).1) hK (fun x hx ↦ ho (mem_image_of_mem r hx))).trans
  rw [hgf]
  exact RealRMK.le_rieszMeasure_tsupport_subset (pos m h) (f:=f) hb hsupp

theorem preimage_le (A : Set X) : realize m h (r ⁻¹' A) ≤ realize m h A := by
  haveI := regular m h
  by_contra! he
  obtain ⟨U,hAU,hU,hlt⟩ := A.exists_isOpen_lt_of_lt _ he
  have hlt' := hlt.trans_le (measure_mono (preimage_mono (f:=r) hAU))
  obtain ⟨K,hK,hc,hgt⟩ := (hU.preimage r.continuous).exists_lt_isCompact hlt'
  exact (not_le.mpr hgt) (compact_le m h r hr hc hU hK)

theorem preserved : (realize m h).map r = realize m h := by
  haveI := probability m h
  ext A hA
  rw [Measure.map_apply r.continuous.measurable hA]
  refine le_antisymm (preimage_le m h r hr A) ?_
  apply (ENNReal.add_le_add_iff_right (measure_ne_top (realize m h) (r ⁻¹' A)ᶜ)).mp
  calc
    _ ≤ realize m h A + realize m h Aᶜ := add_le_add le_rfl (preimage_le m h r hr Aᶜ)
    _ = _ := (measure_add_measure_compl hA).trans
      (measure_add_measure_compl (r.continuous.measurable hA)).symm

end BUFM.InvariantMeans
end

end


-- CentralProbability
section



/-! # Realization of the invariant mean by a regular Borel probability -/
noncomputable section
namespace BUFM.PositiveBG.CentralMeans
open Filter Topology Set
open scoped Classical
universe u v
set_option maxHeartbeats 1600000
variable {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {G : Type v} [Group G] [MulAction G X] [ContinuousConstSMul G X]

open MeasureTheory InvariantMeans
variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {L : Space X}

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem to_mean (h : normalized L) : L ∈ means X :=
  ⟨fun f ↦ abs_le.mpr (h.2.2.2.2 f), h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem exists_probability (T : ℕ → Set G) (hz : T 0 = Set.univ)
    (hs : ∀ n, T (n+1) ⊆ T n) (hc : ∀ n, commutes (T n) (T (n+1)))
    (ht : ∃ m, ∀ g ∈ T m, g = 1) (x : X) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ g : G, MeasurePreserving (fun t : X ↦ g • t) μ μ := by
  obtain ⟨L,hL,he⟩ := CentralMeans.fixed T hz hs hc ht x
  have h := to_mean hL
  refine ⟨realize L h,probability L h,regular L h,fun g ↦ ?_⟩
  let r : C(X,X) := ⟨fun t ↦ g • t,continuous_const_smul g⟩
  exact ⟨r.continuous.measurable,preserved L h r (funext (he g))⟩
end BUFM.PositiveBG.CentralMeans
end

end
