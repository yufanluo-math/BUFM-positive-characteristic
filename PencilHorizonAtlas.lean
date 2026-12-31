import PencilHorizonTag

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

universe w
open Complex
open Real (pi_pos)
open scoped Real
namespace Horizon
variable {m k n : ℕ} [NeZero m] [NeZero n] [NeZero k] {z t w : ℂ}

variable {S : Type w} {σ : ZMod m → Equiv.Perm S} {Y : Type v} [TopologicalSpace Y]
    {U : Set ℂ} {V : ZMod m → Set ℂ} {p : Y → ℂ}

structure Region (U : Set ℂ) (V : ZMod m → Set ℂ) : Prop where
  front : Sectors U (V 0)
  opened : ∀ i, IsOpen (V i)
  connected : ∀ i, PreconnectedSpace (V i)
  stratum : ∀ t : ℂ, ¬axis (t^m) → t ∈ U
  rays : ∀ i (c : ℝ), 1 < c → (c:ℂ) * ray m i ∈ V i

structure Atlas (σ : ZMod m → Equiv.Perm S) (p : Y → ℂ) (U : Set ℂ) (V : ZMod m → Set ℂ) where
  region : Region U V
  start : S → Y
  main : S → C(U,Y)
  side : ∀ i, S → C(V i,Y)
  marked : ∀ x, main x ⟨0,region.front.origin⟩ = start x
  main_proj : ∀ x t, p (main x t) = t.val
  side_proj : ∀ i x t, p (side i x t) = t.val
  main_inj : ∀ t, Injective fun x => main x t
  side_inj : ∀ i t, Injective fun x => side i x t
  below : ∀ i x, ∃ z w, main x z = side i x w
  above : ∀ i x, ∃ z w, main (σ i x) z = side i x w
  meet : ∀ (i : ZMod m) (t : ℂ) (h : t ∈ V i) (x : S),
    ((t / ray m i).im < 0 → ∃ he : t ∈ U, main x ⟨t,he⟩ = side i x ⟨t,h⟩) ∧
    (0 < (t / ray m i).im → ∃ he : t ∈ U, main (σ i x) ⟨t,he⟩ = side i x ⟨t,h⟩)

namespace Atlas

variable (B : Atlas σ p U V)

def atOne : Sheets (σ 0) p U (V 0) where
  sectors := B.region.front
  start := B.start
  main := B.main
  side := B.side 0
  marked := B.marked
  main_proj := B.main_proj
  side_proj := B.side_proj 0
  main_inj := B.main_inj
  side_inj := B.side_inj 0
  below := B.below 0
  above := B.above 0
  meet t h x := by simpa only [ray,ZMod.val_zero,pow_zero,div_one] using B.meet 0 t h x

def middle (t : ℂ) (x : S) := total (B.main x) (B.start x) t
def outer (i : ZMod m) (t : ℂ) (x : S) := total (B.side i x) (B.start x) t

def belowIndex (k : ℕ) [NeZero k] (x : S) (z : ℂ) :=
  locate σ (m*k) z (lower m k z) (x,0)

def aboveIndex (k : ℕ) [NeZero k] (x : S) (z : ℂ) :=
  locate σ (m*k) z (upper m k z) (x,0)

def branch (k : ℕ) [NeZero k] (x : S) (z : ℂ) :=
  if axis (z^(m*k)) then
    B.outer (belowIndex (σ:=σ) k x z).2 (inverse k z) (belowIndex (σ:=σ) k x z).1
  else B.middle (inverse k z) (aboveIndex (σ:=σ) k x z).1

include B in
theorem side_mem (hz : z ≠ 0) (hb : ‖z‖ < 1) (he : axis (z^(m*k))) (x : S) :
    inverse k z ∈ V (belowIndex (σ:=σ) k x z).2 := by
  obtain ⟨c,hc,h⟩ := axis_position σ hz hb he x
  rw [←h]
  exact B.region.rays _ c hc

include B in
omit [NeZero k] in
theorem main_mem (he : ¬axis (z^(m*k))) : inverse k z ∈ U := by
  apply B.region.stratum
  intro h
  apply he
  have h' := axis_inv h
  rwa [inverse,inv_pow,inv_inv,←pow_mul,mul_comm k] at h'

end Atlas


end Horizon
end BUFM.PoleProof.Branch
end


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

universe w
open Complex
open Real (pi_pos)
open scoped Real
namespace Horizon
variable {m k n : ℕ} [NeZero m] [NeZero n] [NeZero k] {z t w : ℂ}

variable {S : Type w} {σ : ZMod m → Equiv.Perm S} {Y : Type v} [TopologicalSpace Y]
    {U : Set ℂ} {V : ZMod m → Set ℂ} {p : Y → ℂ}

namespace Atlas
variable (B : Atlas σ p U V)

theorem boundary_eq (hm : 1 < m) (hσ : turn σ ^ (m*k) = 1) (x : S)
    (hz : z ≠ 0) (hre : 0 < (z^(m*k)).re)
    (hs : inverse k z ∈ V (belowIndex (σ:=σ) k x z).2) :
    B.branch k x z = B.outer (belowIndex (σ:=σ) k x z).2 (inverse k z)
      (belowIndex (σ:=σ) k x z).1 := by
  unfold branch
  split_ifs with h
  · rfl
  have he : (z^(m*k)).im ≠ 0 := fun e => h (axis_iff.mpr ⟨hre,e⟩)
  have hw := B.meet _ _ hs (belowIndex (σ:=σ) k x z).1
  have e := at_axis (k:=k) σ hz x
  change inverse k z / ray m (belowIndex (σ:=σ) k x z).2 = _ at e
  rw [e] at hw
  rcases lt_or_gt_of_ne he with hi|hi
  · obtain ⟨h₁,h₂⟩ := hw.2 (principal_below hi)
    have hu : aboveIndex (σ:=σ) k x z = turn σ (belowIndex (σ:=σ) k x z) := by
      rw [aboveIndex,belowIndex,update_left σ hσ hz hi,Equiv.Perm.mul_apply]
    rw [hu,middle,outer,total_val h₁,total_val hs]
    exact h₂
  obtain ⟨h₁,h₂⟩ := hw.1 (principal_above hm hi)
  have hu : aboveIndex (σ:=σ) k x z = belowIndex (σ:=σ) k x z := by
    rw [aboveIndex,belowIndex,update_right σ hi]
  rw [hu,middle,outer,total_val h₁,total_val hs,h₂]

theorem local_side (hm : 1 < m) (hσ : turn σ ^ (m*k) = 1) (x : S)
    (hz : z ≠ 0) (hb : ‖z‖ < 1) (he : axis (z^(m*k))) :
    ∀ᶠ u in 𝓝 z, B.branch k x u =
      B.outer (belowIndex (σ:=σ) k x z).2 (inverse k u) (belowIndex (σ:=σ) k x z).1 := by
  let i := (belowIndex (σ:=σ) k x z).2
  have hc : ContinuousAt (inverse k) z := (continuousAt_id.pow k).inv₀ (pow_ne_zero _ hz)
  have hu : ∀ᶠ u in 𝓝 z, inverse k u ∈ V i :=
    hc ((B.region.opened _).mem_nhds (B.side_mem hz hb he x))
  have hh : Continuous fun u : ℂ => (u^(m*k)).re :=
    Complex.continuous_re.comp (continuous_id.pow _)
  filter_upwards [hu,lower_const σ hz he,hh.continuousAt.tendsto.eventually
    (lt_mem_nhds (axis_iff.mp he).1),tendsto_id.eventually_ne hz] with u e ec e' hu'
  have h : belowIndex (σ:=σ) k x u = belowIndex (σ:=σ) k x z := by
    rw [belowIndex,belowIndex,ec]
  change u ≠ 0 at hu'
  rw [B.boundary_eq hm hσ x hu' e' (by rw [h];exact e),h]

theorem local_main (x : S) (hz : z ≠ 0) (he : ¬axis (z^(m*k))) :
    ∀ᶠ u in 𝓝 z, B.branch k x u =
      B.middle (inverse k u) (aboveIndex (σ:=σ) k x z).1 := by
  have hc : Continuous fun u : ℂ => -(u^(m*k)) := (continuous_id.pow _).neg
  have h := (slit_iff (pow_ne_zero _ hz)).mpr he
  filter_upwards [hc.continuousAt (isOpen_slitPlane.mem_nhds h),upper_const σ hz he,
    tendsto_id.eventually_ne hz] with u hu e hu'
  have h' : ¬axis (u^(m*k)) := (slit_iff (pow_ne_zero _ hu')).mp hu
  rw [branch,if_neg h',aboveIndex,aboveIndex,e]

end Atlas


end Horizon
end BUFM.PoleProof.Branch
end


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

universe w
open Complex
open Real (pi_pos)
open scoped Real
namespace Horizon
variable {m k n : ℕ} [NeZero m] [NeZero n] [NeZero k] {z t w : ℂ}

variable {S : Type w} {σ : ZMod m → Equiv.Perm S} {Y : Type v} [TopologicalSpace Y]
    {U : Set ℂ} {V : ZMod m → Set ℂ} {p : Y → ℂ}

namespace Atlas
variable (B : Atlas σ p U V)

theorem projected (hz : z ≠ 0) (hb : ‖z‖ < 1) (x : S) :
    p (B.branch k x z) = inverse k z := by
  unfold branch
  split_ifs with h
  · rw [outer,total_val (B.side_mem hz hb h x),B.side_proj]
  rw [middle,total_val (B.main_mem h),B.main_proj]

omit [NeZero m] in
theorem independent (r : ℂ) (x y : S) :
    (locate σ n z r (x,0)).2 = (locate σ n z r (y,0)).2 := by
  rw [locate,tag,turn_snd,turn_snd]

theorem one_to_one (hz : z ≠ 0) (hb : ‖z‖ < 1) :
    Injective (fun x => B.branch k x z) := by
  intro x y h
  dsimp only at h
  unfold branch at h
  split_ifs at h with he
  · have e : (belowIndex (σ:=σ) k x z).2 = (belowIndex (σ:=σ) k y z).2 := independent _ _ _
    rw [e,outer,outer,total_val (B.side_mem hz hb he y),total_val (B.side_mem hz hb he y)] at h
    have h' := B.side_inj _ _ h
    exact congrArg Prod.fst ((locate σ (m*k) z (lower m k z)).injective (Prod.ext h' e))
  · rw [middle,middle,total_val (B.main_mem he),total_val (B.main_mem he)] at h
    have h' := B.main_inj _ h
    exact congrArg Prod.fst ((locate σ (m*k) z (upper m k z)).injective
      (Prod.ext h' (independent _ x y)))

theorem diff (hm : 1 < m) (hσ : turn σ ^ (m*k) = 1)
    {F : Y → ℂ} (h : ∀ t : ℂ, ∀ s : ℂ → Y, ContinuousAt s t →
      (∀ᶠ w in 𝓝 t, p (s w) = w) → DifferentiableAt ℂ (fun w => F (s w)) t)
    (x : S) (hz : z ≠ 0) (hb : ‖z‖ < 1) :
    DifferentiableAt ℂ (fun t => F (B.branch k x t)) z := by
  have hd : DifferentiableAt ℂ (inverse k) z :=
    (differentiableAt_id.pow k).inv (pow_ne_zero _ hz)
  by_cases he : axis (z^(m*k))
  · let r := (belowIndex (σ:=σ) k x z)
    have ht : inverse k z ∈ V r.2 := B.side_mem hz hb he x
    have hv := h _ _ (total_cont ht (B.region.opened _) (B.side r.2 r.1) (B.start r.1))
      (total_over ht (B.region.opened _) _ _ (B.side_proj _ _))
    refine (hv.comp z hd).congr_of_eventuallyEq ?_
    filter_upwards [B.local_side hm hσ x hz hb he] with t e
    exact congrArg F e
  let r := (aboveIndex (σ:=σ) k x z)
  have ht := B.main_mem he
  have hv := h _ _ (total_cont ht B.region.front.cu (B.main r.1) (B.start r.1))
    (total_over ht B.region.front.cu _ _ (B.main_proj _))
  refine (hv.comp z hd).congr_of_eventuallyEq ?_
  filter_upwards [B.local_main x hz he] with t e
  exact congrArg F e

end Atlas


end Horizon
end BUFM.PoleProof.Branch
end


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

universe w
open Complex
open Real (pi_pos)
open scoped Real
namespace Horizon
variable {m k n : ℕ} [NeZero m] [NeZero n] [NeZero k] {z t w : ℂ}

variable {S : Type w} {σ : ZMod m → Equiv.Perm S} {Y : Type v} [TopologicalSpace Y]
    {U : Set ℂ} {V : ZMod m → Set ℂ} {p : Y → ℂ}

open scoped Polynomial
variable {K R A : Type u} [Field K] [CommRing R] [CommRing A]
    [Algebra K[X] R] [Algebra R A] [Algebra K A] {β : K →+* ℂ}
    (B : Atlas σ p U V) (h : Bounds β R A p m)

theorem close :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 ∧ ‖z‖ < 1 ∧ ‖z‖ ≤ (2:ℝ)⁻¹ := by
  have e : ∀ᶠ z in 𝓝 (0:ℂ), ‖z‖ < (2:ℝ)⁻¹ :=
    Metric.eventually_nhds_iff.mpr ⟨(2:ℝ)⁻¹,by norm_num,fun _ ht => by rwa [dist_zero_right] at ht⟩
  filter_upwards [e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz h
  exact ⟨h,hz.trans (by norm_num),hz.le⟩

theorem gauge (hz : z ≠ 0) (hb : ‖z‖ < 1) (hs : ‖z‖ ≤ (2:ℝ)⁻¹) :
    max (max 1 ‖inverse k z‖) ‖(inverse k z ^ m - 1)⁻¹‖ = ‖inverse k z‖ := by
  have hh : 2 ≤ ‖inverse k z‖ := by
    rw [inverse,norm_inv,norm_pow]
    exact (le_inv_comm₀ (by norm_num) (pow_pos (norm_pos_iff.mpr hz) _)).mpr
      ((pow_le_of_le_one (norm_nonneg _) hb.le (NeZero.ne k)).trans hs)
  have he : 1 ≤ ‖inverse k z‖ := by linarith
  have hw : ‖inverse k z‖ ≤ ‖inverse k z‖ ^ m := by
    simpa using pow_le_pow_right₀ he (NeZero.one_le (n:=m))
  rw [max_eq_right he,max_eq_left_iff,norm_inv]
  apply le_trans _ he
  apply inv_le_one_of_one_le₀
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [norm_pow,norm_one];linarith

theorem regular (hm : 1 < m) (hσ : turn σ ^ (m*k) = 1) (x : S) :
    Regular fun z => h.j (B.branch k x z) := by
  intro a
  obtain ⟨r,C,hC,hg⟩ := h.gauge a
  refine growth (k:=r) (H:=fun z => ‖inverse k z‖) (B:=fun _ => 1)
    (D:=fun z => z^k) (analyticAt_id.fun_pow k)
    (close.mono fun _ hz => pow_ne_zero _ hz.1)
    (close.mono fun z hz => B.diff hm hσ (F:=fun y => h.j y a) (h.regular a) x hz.1 hz.2.1)
    hC continuousAt_const ?_
  filter_upwards [close] with z hz
  have hr := hg (B.branch k x z)
  rw [B.projected hz.1 hz.2.1,gauge hz.1 hz.2.1 hz.2.2] at hr
  refine ⟨hr,norm_nonneg _,?_⟩
  rw [inverse,norm_inv,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (pow_ne_zero _ hz.1))]


end Horizon
end BUFM.PoleProof.Branch
end

#print axioms BUFM.PoleProof.Branch.Horizon.regular
