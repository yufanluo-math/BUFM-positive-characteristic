import CoreBatch00610
import DiagonalSpread
import CoreBatch00248
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FieldSimp
import CoreBatch00621


-- RectangularCut
section




/-! # Putting an arbitrary rectangle in standard parabolic position -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Matrix Control Control.Panel
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 430000
set_option linter.unusedSectionVars false
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}

open Parabolic

abbrev Side := ULift.{u} Bool

def color (S : Set ι) (x : ι) : Side.{u} := ⟨if x ∈ S then false else true⟩

theorem ProperSet.onto {S : Set ι} (h : ProperSet S) : Function.Surjective (color S) := by
  rintro ⟨_|_⟩
  · obtain ⟨a,ha⟩ := h.1
    exact ⟨a,by simp [color,ha]⟩
  obtain ⟨b,hb⟩ := h.2
  exact ⟨b,by simp [color,show b ∉ S from hb]⟩

theorem color_lt {S : Set ι} {i j : ι} (h : color S i < color S j) :
    i ∈ S ∧ j ∉ S := by
  change (if i ∈ S then false else true) < (if j ∈ S then false else true) at h
  by_cases e : i ∈ S <;> by_cases f : j ∈ S <;> simp [e,f] at h ⊢
  exact (show ¬true < false by decide) h

theorem sort_color {S : Set ι} (h : ProperSet S) :
    ∃ C : Cut ι, Nontrivial C.I ∧ ∃ e : Equiv.Perm ι,
      ∀ a b, C.d.tag a < C.d.tag b → e a ∈ S ∧ e b ∉ S := by
  let D (b : Side.{u}) := {x : ι // color S x = b}
  letI : ∀ b, Nonempty (D b) := fun b ↦ by
    obtain ⟨a,ha⟩ := h.onto b
    exact ⟨⟨a,ha⟩⟩
  let f : (Σ i, D i) ≃ ι := Equiv.sigmaFiberEquiv (color S)
  let e : ι ≃o (Σₗ i, D i) :=
    (Fintype.orderIsoFinOfCardEq ι (Fintype.card_congr (f.symm.trans toLex))).symm.trans
      (Fintype.orderIsoFinOfCardEq _ rfl)
  let d : Blocks ι D := {
    e := e.toEquiv.trans ofLex
    sorted := by
      intro a b h
      have hc := e.monotone h
      rcases Sigma.Lex.le_def.mp hc with hlt|⟨he,_⟩
      · exact hlt.le
      · exact he.le }
  let C : Cut ι := ⟨Side.{u},D,d⟩
  refine ⟨C,inferInstance,d.e.trans f,fun a b hab ↦ color_lt ?_⟩
  change color S (d.e a).2.val < color S (d.e b).2.val
  rw [(d.e a).2.property,(d.e b).2.property]
  exact hab

def Rectangular (S : Set ι) (x : GL ι P.F) : Prop :=
  (∀ i, x.val i i = 1) ∧ ∀ i j, i ≠ j → x.val i j ≠ 0 → i ∈ S ∧ j ∉ S

theorem permute_unipotent (P : Panel.Place.{u}) {S : Set ι} (h : ProperSet S) :
    ∃ C : Cut ι, Nontrivial C.I ∧ ∃ g : GL ι P.F,
      ∀ x : C.d.unipotentPart P, Rectangular (P:=P) S (g * x.val * g⁻¹) := by
  obtain ⟨C,hC,e,he⟩ := sort_color h
  let g := P.mono (Iwahori.Alcove.constant e)
  refine ⟨C,hC,g,?_⟩
  intro x
  let y := g * x.val * g⁻¹
  have hh : y * g = g * x.val := inv_mul_cancel_right _ _
  have heq (a b : ι) : x.val.val a b = y.val (e a) (e b) := by
    have ht := congrArg (fun z : GL ι P.F ↦ z.val (e a) b) hh.symm
    change (g.val * x.val.val) _ _ = (y.val * g.val) _ _ at ht
    simp only [Matrix.mul_apply,g,Panel.Place.constant_val,Equiv.apply_eq_iff_eq,
      ite_mul,one_mul,zero_mul,mul_ite,mul_one,mul_zero] at ht
    simpa using ht
  have hm := (C.d.entry_rule x.val).mp x.prop
  constructor
  · intro i
    obtain ⟨a,rfl⟩ := e.surjective i
    exact (heq _ _).symm.trans (hm.2 _)
  intro i j hij hn
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  apply he
  apply lt_of_not_ge
  intro ht
  exact hn ((heq a b).symm.trans (hm.1 _ _ ht (fun hh ↦ hij (congrArg e hh.symm))))

end BUFM.Jacquet.Factors
end

end


-- UnitSolutions
section



/-! # Global unit-time solutions for bounded Lipschitz vector fields -/

noncomputable section
namespace BUFM.Transport
open Set Filter Metric Topology Function
open scoped NNReal Classical ContDiff
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 430000
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {f g : ℝ → E} {x y : E} {s : Set E}

abbrev times := Icc (0:ℝ) 1

structure Solves (V : E → E) (x : E) (f : ℝ → E) : Prop where
  init : f 0 = x
  velocity : ∀ t ∈ times, HasDerivWithinAt f (V (f t)) times t

theorem Solves.cont (h : Solves V x f) : ContinuousOn f times :=
  fun t ht ↦ (h.velocity t ht).continuousWithinAt

theorem Solves.right (h : Solves V x f) (t : ℝ) (ht : t ∈ Ico 0 1) :
    HasDerivWithinAt f (V (f t)) (Ici t) t :=
  (h.velocity t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

theorem Solves.move (h : Solves V x f) {W : E → E}
    (e : ∀ t ∈ times, V (f t) = W (f t)) : Solves W x f where
  init := h.init
  velocity t ht := by rw [←e t ht]; exact h.velocity t ht

structure Bounded (V : E → E) : Prop where
  lip : ∃ K : ℝ≥0, LipschitzWith K V
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖V z‖ ≤ C

variable {K : ℝ≥0}
theorem Solves.estimate (h : Solves V x f) (e : Solves V y g)
    (hl : LipschitzWith K V) (t : ℝ) (ht : t ∈ times) :
    dist (f t) (g t) ≤ dist x y * Real.exp K := by
  have hd : dist (f 0) (g 0) ≤ dist x y := by rw [h.init,e.init]
  have h' := dist_le_of_trajectories_ODE (v:=fun _ ↦ V)
    (fun _ ↦ hl) h.cont h.right e.cont e.right hd t ht
  rw [sub_zero] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right K.prop ht.2)) dist_nonneg)

theorem Solves.unique (h : Solves V x f) (e : Solves V x g)
    (hb : Bounded V) : EqOn f g times := by
  intro t ht
  have he := h.estimate e hb.lip.choose_spec t ht
  rw [dist_self,zero_mul] at he
  exact dist_le_zero.mp he

theorem Bounded.exists_solution [CompleteSpace E] (h : Bounded V) (x : E) :
    ∃ f, Solves V x f := by
  obtain ⟨C,hC,hb⟩ := h.bound
  obtain ⟨K,hK⟩ := h.lip
  have hp : IsPicardLindelof (fun _ ↦ V) 0 0 1 x K C C :=
    ⟨⟨le_rfl,zero_le_one⟩,hC,fun _ _ ↦ hK.lipschitzOnWith,fun _ _ ↦ continuousOn_const,
     fun _ _ z _ ↦ hb z, by simp⟩
  obtain ⟨f,hf,hd⟩ := hp.exists_forall_hasDerivWithinAt_Icc_eq x
  exact ⟨f,hf,hd⟩

theorem supported_bound {G : Type v} [NormedAddCommGroup G] {u : E → G}
    (hc : Continuous u) (hk : HasCompactSupport u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖u z‖ ≤ C := by
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport u) from hk).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun z ↦ ?_⟩
  by_cases hz : z ∈ tsupport u
  · exact (hC z hz).trans (le_max_left _ _)
  have hu : u z = 0 := by
    by_contra h
    exact hz (subset_closure (show z ∈ support u from h))
  rw [hu,norm_zero]
  exact le_max_right _ _

theorem of_smooth (hc : ContDiff ℝ 1 V) (hk : HasCompactSupport V) : Bounded V := by
  obtain ⟨C,hC,hb⟩ := supported_bound (hc.continuous_fderiv le_rfl) (hk.fderiv ℝ)
  exact ⟨⟨⟨C,hC⟩,lipschitzWith_of_nnnorm_fderiv_le
    (hc.differentiable le_rfl) (fun z ↦ hb z)⟩,supported_bound hc.continuous hk⟩

end BUFM.Transport
end

end


-- FlowCutoff
section



/-! # Localizing a differential equation near a compact trajectory -/

noncomputable section
namespace BUFM.Transport
open Set Filter Metric Topology Function
open scoped NNReal Classical ContDiff
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 430000
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {f g : ℝ → E} {x y : E} {s : Set E}

def Cutoff (V : E → E) (s : Set E) : Prop :=
  ∃ (χ : E → ℝ) (K : Set E), ContDiff ℝ 1 χ ∧ IsCompact K ∧
    (∀ y ∈ K, ContDiffAt ℝ 1 V y) ∧ (∀ y ∉ K, χ y = 0) ∧
    ∀ x ∈ s, χ =ᶠ[𝓝 x] (fun _ ↦ 1)

theorem cutoff_empty (V : E → E) : Cutoff V ∅ :=
  ⟨fun _ ↦ 0,∅,contDiff_const,isCompact_empty, by simp⟩

theorem Cutoff.sub {a : Set E} (h : Cutoff V s) (ha : a ⊆ s) : Cutoff V a := by
  obtain ⟨f,K,hf,hK,hV,ho,hs⟩ := h
  exact ⟨f,K,hf,hK,hV,ho,fun _ hx ↦ hs _ (ha hx)⟩

theorem Cutoff.union {a : Set E} (h : Cutoff V s) (h' : Cutoff V a) : Cutoff V (s ∪ a) := by
  obtain ⟨f,K,hf,hK,hV,ho,hs⟩ := h
  obtain ⟨g,L,hg,hL,hW,hp,ht⟩ := h'
  refine ⟨fun y ↦ f y + g y - f y * g y,K ∪ L,
    (hf.add hg).sub (hf.mul hg), hK.union hL,fun y hy ↦ hy.elim (hV y) (hW y),?_,?_⟩
  · intro y hy
    change f y + g y - f y * g y = 0
    rw [ho y (fun h ↦ hy (.inl h)),hp y (fun h ↦ hy (.inr h))]
    simp
  rintro x (hx|hx)
  · filter_upwards [hs x hx] with y hy
    simp only [hy,one_mul,add_sub_cancel_right]
  filter_upwards [ht x hx] with y hy
  simp only [hy,mul_one,add_sub_cancel_left]

variable [FiniteDimensional ℝ E]

theorem cutoff_point (hv : ContDiffAt ℝ 1 V x) :
    ∃ a ∈ 𝓝 x, Cutoff V a := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hv.eventually (by simp))
  let χ : ContDiffBump x := ⟨r/4,r/2,by linarith,by linarith⟩
  refine ⟨ball x χ.rIn,ball_mem_nhds _ χ.rIn_pos,χ,closedBall x χ.rOut,
    χ.contDiff,isCompact_closedBall _ _,?_,?_,fun _ hy ↦ χ.eventuallyEq_one_of_mem_ball hy⟩
  · exact fun _ hy ↦ h (closedBall_subset_ball (by change r/2 < r; linarith) hy)
  intro y hy
  by_contra hn
  apply hy
  rw [←χ.tsupport_eq]
  exact subset_closure (show y ∈ support (⇑χ) from hn)

theorem cutoff (hc : IsCompact s) (hv : ∀ y ∈ s, ContDiffAt ℝ 1 V y) : Cutoff V s := by
  refine hc.induction_on (p:=Cutoff V) (cutoff_empty _) (fun _ _ h e ↦ e.sub h)
    (fun _ _ h h' ↦ h.union h') ?_
  intro x hx
  obtain ⟨u,hu,he⟩ := cutoff_point (hv x hx)
  exact ⟨u,mem_nhdsWithin_of_mem_nhds hu,he⟩

theorem localize (hc : IsCompact s) (hv : ∀ y ∈ s, ContDiffAt ℝ 1 V y) :
    ∃ W : E → E, Bounded W ∧ ∀ x ∈ s, W =ᶠ[𝓝 x] V := by
  obtain ⟨χ,K,hχ,hK,hV,h0,hs⟩ := cutoff hc hv
  let W := fun y ↦ χ y • V y
  have he : ∀ y ∉ K, W y = 0 := by intro y hy; simp [W,h0 y hy]
  have hw : HasCompactSupport W := by
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (fun y hy ↦ Classical.byContradiction (fun h ↦ hy (he y h))) hK.isClosed)
  have hd : ContDiff ℝ 1 W := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ K
    · exact hχ.contDiffAt.smul (hV x hx)
    refine (contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact he y hy
  refine ⟨W,of_smooth hd hw,fun x hx ↦ ?_⟩
  filter_upwards [hs x hx] with y hy
  change χ y = 1 at hy
  simp [W,hy]

end BUFM.Transport
end

end


-- FlowDependence
section


/-! # Continuous dependence on initial conditions for a unit interval -/

noncomputable section
namespace BUFM.Transport
open Set Filter Metric Topology Function
open scoped NNReal Classical ContDiff
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 430000
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {f g : ℝ → E} {x y : E} {s : Set E}

namespace Bounded
variable [CompleteSpace E] (h : Bounded V)

def flow (x : E) : ℝ → E := (h.exists_solution x).choose

theorem solves (x : E) : Solves V x (h.flow x) := (h.exists_solution x).choose_spec

theorem time (t : ↥times) : Continuous (fun x ↦ h.flow x t) := by
  have hl : LipschitzWith (Real.exp h.lip.choose).toNNReal (fun x ↦ h.flow x t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le,mul_comm]
    exact (h.solves x).estimate (h.solves y) h.lip.choose_spec _ t.prop
  exact hl.continuous

theorem joint : Continuous (fun p : E × ↥times ↦ h.flow p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  have hc : Continuous (fun q : E × ↥times ↦ h.flow p.1 q.2) :=
    (continuousOn_iff_continuous_restrict.mp (h.solves p.1).cont).comp continuous_snd
  have hd : Continuous (fun q : E × ↥times ↦ dist q.1 p.1 * Real.exp h.lip.choose +
      dist (h.flow p.1 q.2) (h.flow p.1 p.2)) :=
    ((continuous_fst.dist continuous_const).mul continuous_const).add (hc.dist continuous_const)
  have hg := hd.tendsto p
  change Tendsto _ _ (𝓝 (dist p.1 p.1 * Real.exp h.lip.choose +
    dist (h.flow p.1 p.2) (h.flow p.1 p.2))) at hg
  rw [dist_self,dist_self,zero_mul,zero_add] at hg
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) ?_ hg)
  intro q
  exact (dist_triangle _ (h.flow p.1 q.2) _).trans
    (add_le_add_right ((h.solves q.1).estimate (h.solves p.1) h.lip.choose_spec _ q.2.prop) _)

theorem nearby {U : Set E} (ho : IsOpen U) (hf : MapsTo (h.flow x) times U) :
    ∀ᶠ y in 𝓝 x, MapsTo (h.flow y) times U := by
  have h₁ : ({x} : Set E) ×ˢ (univ : Set ↥times) ⊆
      (fun z : E × ↥times ↦ h.flow z.1 z.2) ⁻¹' U := by
    rintro ⟨y,t⟩ ⟨hy,_⟩
    change y = x at hy
    subst y
    exact hf t.prop
  obtain ⟨A,B,hA,_,hx,hB,hAB⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (ho.preimage h.joint) h₁
  filter_upwards [hA.mem_nhds (hx (mem_singleton _))] with y hy
  intro t ht
  exact hAB (show (y,⟨t,ht⟩) ∈ A ×ˢ B from ⟨hy,hB (mem_univ _)⟩)

end Bounded

end BUFM.Transport
end

end


-- RegularEndpoint
section



/-! # Endpoints of regular trajectories vary continuously -/

noncomputable section
namespace BUFM.Transport
open Set Filter Metric Topology Function
open scoped NNReal Classical ContDiff
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 430000
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {f g : ℝ → E} {x y : E} {s : Set E}

structure Regular (V : E → E) (x : E) (f : ℝ → E) : Prop extends Solves V x f where
  smooth : ∀ t ∈ times, ContDiffAt ℝ 1 V (f t)

def Admits (V : E → E) (x : E) : Prop := ∃ f, Regular V x f

def run (V : E → E) (x : E) : ℝ → E :=
  if h : Admits V x then h.choose else fun _ ↦ x

def endpoint (V : E → E) (x : E) := run V x 1

theorem Admits.runs (h : Admits V x) : Regular V x (run V x) := by
  rw [run,dif_pos h]
  exact h.choose_spec

variable [FiniteDimensional ℝ E]

theorem Regular.equal (h : Regular V x f) (e : Regular V x g) : EqOn f g times := by
  have ha := (show IsCompact times from isCompact_Icc).image_of_continuousOn h.cont
  have hb := (show IsCompact times from isCompact_Icc).image_of_continuousOn e.cont
  obtain ⟨W,hw,hW⟩ := localize (V:=V) (ha.union hb) (by
    rintro _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact h.smooth _ ht
    exact e.smooth _ ht)
  exact (h.move (W:=W) (fun t ht ↦ (hW _ (.inl ⟨t,ht,rfl⟩)).self_of_nhds.symm)).unique
    (e.move (W:=W) (fun t ht ↦ (hW _ (.inr ⟨t,ht,rfl⟩)).self_of_nhds.symm)) hw

theorem Regular.endpoint (h : Regular V x f) : endpoint V x = f 1 :=
  (Admits.runs (show Admits V x from ⟨f,h⟩)).equal h (show (1:ℝ) ∈ times from ⟨zero_le_one,le_rfl⟩)

theorem Admits.continuous (h : Admits V x) : ContinuousAt (endpoint V) x := by
  have hc := (show IsCompact times from isCompact_Icc).image_of_continuousOn h.runs.cont
  obtain ⟨W,hw,hW⟩ := localize (V:=V) hc (by
    rintro _ ⟨t,ht,rfl⟩
    exact h.runs.smooth _ ht)
  let U : Set E := {y | ∀ᶠ z in 𝓝 y, W z = V z ∧ ContDiffAt ℝ 1 V z}
  have ho : IsOpen U := isOpen_setOf_eventually_nhds
  have he := h.runs.move (W:=W) (fun t ht ↦ (hW _ ⟨t,ht,rfl⟩).self_of_nhds.symm)
  have hm : MapsTo (hw.flow x) times U := by
    intro t ht
    rw [(hw.solves x).unique he hw ht]
    exact (hW _ ⟨t,ht,rfl⟩).and ((h.runs.smooth _ ht).eventually (by simp))
  refine (hw.time ⟨1,zero_le_one,le_rfl⟩).continuousAt.congr ?_
  filter_upwards [hw.nearby ho hm] with y hy
  have hn (s : ℝ) (hs : s ∈ times) : W (hw.flow y s) = V (hw.flow y s) ∧
      ContDiffAt ℝ 1 V (hw.flow y s) := by
    have H : ∀ᶠ z in 𝓝 (hw.flow y s), W z = V z ∧ ContDiffAt ℝ 1 V z := hy hs
    exact H.self_of_nhds
  have a : Regular V y (hw.flow y) :=
    ⟨(hw.solves y).move (fun s hs ↦ (hn s hs).1),fun s hs ↦ (hn s hs).2⟩
  exact a.endpoint.symm

end BUFM.Transport
end

end


-- CompactTrack
section


/-! # Continuation along a compact set with local first integrals -/

noncomputable section
namespace BUFM.Transport
open Set Filter Metric Topology Function
open scoped NNReal Classical ContDiff
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 430000
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {f g : ℝ → E} {x y : E} {s : Set E}

structure Track (V : E → E) (x : E) (P : Set (ℝ × E)) : Prop where
  compact : IsCompact P
  smooth : ∀ z ∈ P, ContDiffAt ℝ 1 V z.2
  start : (0,x) ∈ P
  propagate : ∀ (g : ℝ → E) (I : Set ℝ), I ⊆ times → Convex ℝ I →
    (∀ r ∈ I, HasDerivWithinAt g (V (g r)) I r) →
    ∀ r ∈ I, (r,g r) ∈ P → ∀ u ∈ I, (u,g u) ∈ P

namespace Track
variable {P : Set (ℝ × E)} (p : Track V x P) {W : E → E}

include p in
theorem stays (h : Solves W x f) (e : ∀ z ∈ P, W =ᶠ[𝓝 z.2] V) :
    ∀ t ∈ times, (t,f t) ∈ P := by
  let T := {t : ↥times | (t.val,f t.val) ∈ P}
  have hc : IsClosed T :=
    p.compact.isClosed.preimage (continuous_subtype_val.prodMk
      (continuousOn_iff_continuous_restrict.mp h.cont))
  have ho : IsOpen T := by
    refine isOpen_iff_mem_nhds.mpr fun r hr ↦ ?_
    have he : {y | W y = V y} ∈ 𝓝 (f r.val) := e (r.val,f r.val) hr
    have hm := (h.cont _ r.prop).preimage_mem_nhdsWithin he
    obtain ⟨ε,hε,hl⟩ := Metric.mem_nhdsWithin_iff.mp hm
    let I := ball r.val ε ∩ times
    have hi : I ⊆ times := inter_subset_right
    have hd : ∀ u ∈ I, HasDerivWithinAt f (V (f u)) I u := by
      intro u hu
      have hx : W (f u) = V (f u) := hl hu
      rw [←hx]
      exact (h.velocity u (hi hu)).mono hi
    have hg := p.propagate f I hi ((convex_ball _ _).inter (convex_Icc _ _))
      hd r.val ⟨mem_ball_self hε,r.prop⟩ hr
    exact mem_of_superset (continuous_subtype_val.continuousAt
      (ball_mem_nhds r.val hε)) (fun y hy ↦ hg y.val ⟨hy,y.prop⟩)
  have h0 : (⟨0,le_rfl,zero_le_one⟩ : ↥times) ∈ T := by
    change ((0:ℝ),f 0) ∈ P
    rw [h.init]
    exact p.start
  have hu : T = univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨_,h0⟩
  exact fun t ht ↦ (show (⟨t,ht⟩ : ↥times) ∈ T from hu.symm ▸ mem_univ _)

variable [FiniteDimensional ℝ E]
include p in
theorem admits : Admits V x ∧ (1,endpoint V x) ∈ P := by
  obtain ⟨U,hU,hu⟩ := localize (V:=V) (p.compact.image continuous_snd)
    (by rintro _ ⟨u,h,rfl⟩; exact p.smooth u h)
  obtain ⟨f,hf⟩ := hU.exists_solution x
  have ht := p.stays hf (fun z hz ↦ hu _ ⟨z,hz,rfl⟩)
  have hr : Regular V x f :=
    ⟨hf.move (fun t h ↦ (hu _ ⟨(t,f t),ht _ h,rfl⟩).self_of_nhds),
      fun t h ↦ p.smooth _ (ht t h)⟩
  exact ⟨⟨f,hr⟩,by rw [hr.endpoint]; exact ht _ ⟨zero_le_one,le_rfl⟩⟩
end Track

end BUFM.Transport
end

end


-- FirstIntegrals
section





/-! # First integrals of the horizontal differential equation -/

noncomputable section
namespace BUFM.Transport
open Set Filter Metric Topology Function
open scoped NNReal Classical ContDiff
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 430000
namespace Hypersurface
open scoped ComplexConjugate
variable {m : ℕ} {J : Type u} [Fintype J] {x : J → ℂ} {z a : ℂ}

variable {I : Set ℝ} {r : ℝ} {u : ℝ → ℂ} {y : ℝ → J → ℂ} {v : J → ℂ}

theorem power_rule (n : ℕ) (h : HasDerivWithinAt u a I r) :
    HasDerivWithinAt (fun s ↦ u s ^ n) ((n:ℂ)*u r^(n-1)*a) I r :=
  (hasDerivAt_pow n (u r)).comp_hasDerivWithinAt r h

theorem derive_form (m : ℕ) (hu : HasDerivWithinAt u a I r) (hy : HasDerivWithinAt y v I r) :
    HasDerivWithinAt (fun s ↦ form m (u s) (y s))
      ((m:ℂ) * ((∑ i, partials m (u r) (y r) i * v i) - a * ∏ j, y r j)) I r := by
  have h := hasDerivWithinAt_pi.mp hy
  have hp := HasDerivWithinAt.sum (u:=Finset.univ) (fun i _ ↦ power_rule m (h i))
  have hq := HasDerivWithinAt.finset_prod (u:=Finset.univ) (f:=fun i s ↦ y s i)
    (f':=v) (fun i _ ↦ h i)
  have hd := hp.sub ((hu.const_mul (m:ℂ)).mul hq)
  have he : (∑ i, (m:ℂ) * y r i ^ (m-1) * v i) -
      ((m:ℂ) * a * (∏ j, y r j) + (m:ℂ) * u r *
        (∑ i, (∏ j ∈ Finset.univ.erase i, y r j) * v i)) =
      (m:ℂ) * ((∑ i, partials m (u r) (y r) i * v i) - a * ∏ j, y r j) := by
    simp only [partials,sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum]
    ring
  rw [←he]
  exact hd

variable [NeZero m]
theorem form_zero (hc : Fintype.card J = m) (hz : u r ^ m ≠ 1)
    (hu : HasDerivWithinAt u a I r)
    (hy : HasDerivWithinAt y (velocity m a (u r) (y r)) I r) :
    HasDerivWithinAt (fun s ↦ form m (u s) (y s)) 0 I r := by
  have he := derive_form m hu hy
  rw [projects_all hc hz,sub_self,mul_zero] at he
  exact he

theorem conjugate (h : HasDerivWithinAt u a I r) :
    HasDerivWithinAt (fun s ↦ conj (u s)) (conj a) I r :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt r h

theorem derive_square (hy : HasDerivWithinAt y v I r)
    (h : (∑ i, conj (y r i) * v i) = 0) : HasDerivWithinAt (fun s ↦ square (y s)) 0 I r := by
  have e := hasDerivWithinAt_pi.mp hy
  have he := HasDerivWithinAt.sum (u:=Finset.univ)
    (fun i _ ↦ (e i).mul (conjugate (e i)))
  have h₁ : (∑ i, v i * conj (y r i)) = 0 := by
    simpa only [mul_comm] using h
  have h₂ : (∑ i, y r i * conj (v i)) = 0 := by
    simpa only [map_sum,map_mul,starRingEnd_self_apply,map_zero] using congrArg (⇑(conj : ℂ →+* ℂ)) h
  rw [Finset.sum_add_distrib,h₁,h₂,zero_add] at he
  exact he

end Hypersurface

end BUFM.Transport
end

end


-- ConeEquation
section



/-! # The regular locus for the autonomous horizontal equation -/

noncomputable section
namespace BUFM.Transport
open Set Filter Metric Topology Function
open scoped NNReal Classical ContDiff
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 430000
namespace Hypersurface
open scoped ComplexConjugate
variable {m : ℕ} {J : Type u} [Fintype J] {x : J → ℂ} {z a : ℂ}

abbrev State (J : Type u) := ℂ × ℂ × (J → ℂ)

def field (m : ℕ) (p : State J) : State J :=
  (0,p.1,velocity m p.1 p.2.1 p.2.2)

def sectionValue (m : ℕ) (p : State J) : ℂ := form m p.2.1 p.2.2

theorem smooth_component (i : J) : ContDiff ℝ 1 (fun p : State J ↦ p.2.2 i) :=
  (contDiff_apply ℝ ℂ i).comp contDiff_snd.snd

theorem smooth_product (S : Finset J) : ContDiff ℝ 1 (fun p : State J ↦ ∏ i ∈ S, p.2.2 i) := by
  apply contDiff_prod
  exact fun i _ ↦ smooth_component i

theorem smooth_section (m : ℕ) : ContDiff ℝ 1 (sectionValue (J:=J) m) := by
  unfold sectionValue form
  refine ContDiff.sub ?_ ((contDiff_const.mul contDiff_snd.fst).mul (smooth_product _))
  apply ContDiff.sum
  exact fun i _ ↦ (smooth_component i).pow _

theorem smooth_square : ContDiff ℝ 1 (square (J:=J)) := by
  change ContDiff ℝ 1 (fun x : J → ℂ ↦ ∑ i, x i * Complex.conjCLE (x i))
  apply ContDiff.sum
  intro i _
  exact (contDiff_apply ℝ ℂ i).mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp
    (contDiff_apply ℝ ℂ i))

theorem smooth_conj : ContDiff ℝ 1 (fun x : ℂ ↦ conj x) :=
  Complex.conjCLE.toContinuousLinearMap.contDiff

theorem smooth_partials (m : ℕ) :
    ContDiff ℝ 1 (fun p : State J ↦ partials m p.2.1 p.2.2) := by
  unfold partials
  refine contDiff_pi.mpr fun i ↦ ?_
  exact ((smooth_component i).pow _).sub (contDiff_snd.fst.mul (smooth_product _))

theorem smooth_field [NeZero m] (hc : Fintype.card J = m) {p : State J}
    (hz : p.2.1 ^ m ≠ 1) (hx : p.2.2 ≠ 0) :
    ContDiffAt ℝ 1 (field m) p := by
  have h : ContDiff ℝ 1 (fun q : State J ↦ square (partials m q.2.1 q.2.2)) :=
    smooth_square.comp (smooth_partials m)
  have hn : square (partials m p.2.1 p.2.2) ≠ 0 := mt square_zero.mp (regular hc hz hx)
  have h₁ : ContDiff ℝ 1 (fun q : State J ↦ q.1 * ∏ j, q.2.2 j) :=
    contDiff_fst.mul (smooth_product _)
  have hd : ContDiffAt ℝ 1 (fun q : State J ↦ q.1 * (∏ j, q.2.2 j) /
      square (partials m q.2.1 q.2.2)) p := by
    simp only [div_eq_mul_inv]
    exact h₁.contDiffAt.mul (h.contDiffAt.inv hn)
  unfold field velocity
  refine contDiffAt_const.prodMk (contDiffAt_fst.prodMk ?_)
  apply contDiffAt_pi.mpr
  intro i
  exact hd.mul (smooth_conj.comp (contDiff_pi.mp (smooth_partials m) i)).contDiffAt

def travel (a z : ℂ) (r : ℝ) : ℂ := z + (r:ℂ)*a

def Avoids (m : ℕ) (a z : ℂ) : Prop := ∀ r ∈ times, travel a z r ^ m ≠ 1

variable {I : Set ℝ} {r : ℝ} {g : ℝ → State J}

theorem parts (h : HasDerivWithinAt g (field m (g r)) I r) :
    HasDerivWithinAt (fun s ↦ (g s).1) 0 I r ∧
    HasDerivWithinAt (fun s ↦ (g s).2.1) (g r).1 I r ∧
    HasDerivWithinAt (fun s ↦ (g s).2.2)
      (velocity m (g r).1 (g r).2.1 (g r).2.2) I r := by
  have h₂ := (ContinuousLinearMap.snd ℝ ℂ (ℂ × (J → ℂ))).hasFDerivAt.comp_hasDerivWithinAt r h
  exact ⟨(ContinuousLinearMap.fst ℝ ℂ (ℂ × (J → ℂ))).hasFDerivAt.comp_hasDerivWithinAt r h,
    (ContinuousLinearMap.fst ℝ ℂ (J → ℂ)).hasFDerivAt.comp_hasDerivWithinAt r h₂,
    (ContinuousLinearMap.snd ℝ ℂ (J → ℂ)).hasFDerivAt.comp_hasDerivWithinAt r h₂⟩

theorem travel_deriv (a z : ℂ) (r : ℝ) (I : Set ℝ) :
    HasDerivWithinAt (travel a z) a I r := by
  have he : HasDerivWithinAt (fun t : ℝ ↦ (t:ℂ)) 1 I r := by
    simpa using (Complex.ofRealCLM.hasDerivWithinAt (s:=I) (x:=r))
  simpa only [one_mul] using (he.mul_const a).const_add z

end Hypersurface

end BUFM.Transport
end

end


-- PreservedCone
section


/-! # Horizontal transport preserves the equation and the length -/

noncomputable section
namespace BUFM.Transport
open Set Filter Metric Topology Function
open scoped NNReal Classical ContDiff
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 430000
namespace Hypersurface
open scoped ComplexConjugate
variable {m : ℕ} {J : Type u} [Fintype J] {x : J → ℂ} {z a : ℂ}

variable {I : Set ℝ} {r : ℝ} {g : ℝ → State J}

theorem unchanged {u : ℝ → ℂ} (hI : Convex ℝ I)
    (hd : ∀ t ∈ I, HasDerivWithinAt u 0 I t) (hr : r ∈ I) (s : ℝ) (hs : s ∈ I) :
    u s = u r := by
  have e := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (f':=fun _ ↦ 0) (C:=0)
    hd (fun _ _ ↦ (norm_zero).le) hr hs
  rw [zero_mul] at e
  exact sub_eq_zero.mp (norm_le_zero_iff.mp e)

def trackSet (m : ℕ) (a z : ℂ) (x : J → ℂ) : Set (ℝ × State J) :=
  {q | q.1 ∈ times ∧ q.2.1 = a ∧ q.2.2.1 = travel a z q.1 ∧
       sectionValue m q.2 = 0 ∧ square q.2.2.2 = square x}

theorem affine (hI : Convex ℝ I)
    (hd : ∀ t ∈ I, HasDerivWithinAt g (field m (g t)) I t)
    (hr : r ∈ I) (ha : (g r).1 = a) (ht : (g r).2.1 = travel a z r) :
    ∀ s ∈ I, (g s).1 = a ∧ (g s).2.1 = travel a z s := by
  have h₀ : ∀ s ∈ I, (g s).1 = a :=
    fun s hs ↦ (unchanged (u:=fun t ↦ (g t).1) hI (fun t h ↦ (parts (hd t h)).1) hr s hs).trans ha
  have h₁ : ∀ s ∈ I, HasDerivWithinAt (fun t ↦ (g t).2.1 - travel a z t) 0 I s := by
    intro s hs
    have e := (parts (hd s hs)).2.1.sub (travel_deriv a z s I)
    rw [h₀ s hs,sub_self] at e
    exact e
  intro s hs
  exact ⟨h₀ s hs,sub_eq_zero.mp ((unchanged hI h₁ hr s hs).trans (sub_eq_zero.mpr ht))⟩

variable [NeZero m]

theorem propagate (hc : Fintype.card J = m) (hz : Avoids m a z)
    (g : ℝ → State J) (I : Set ℝ) (hi : I ⊆ times) (hI : Convex ℝ I)
    (hd : ∀ t ∈ I, HasDerivWithinAt g (field m (g t)) I t)
    (r : ℝ) (hr : r ∈ I) (he : (r,g r) ∈ trackSet m a z x) :
    ∀ s ∈ I, (s,g s) ∈ trackSet m a z x := by
  obtain ⟨_,ha,ht,hf,hn⟩ := he
  have hw := affine hI hd hr ha ht
  have h₁ : ∀ s ∈ I, HasDerivWithinAt (fun t ↦ sectionValue m (g t)) 0 I s := by
    intro s hs
    obtain ⟨_,h,h'⟩ := parts (hd s hs)
    have hy : (g s).2.1 ^ m ≠ 1 := by rw [(hw s hs).2]; exact hz s (hi hs)
    exact form_zero (u:=fun r ↦ (g r).2.1) (y:=fun r ↦ (g r).2.2) hc hy h h'
  have h₂ : ∀ t ∈ I, sectionValue m (g t) = 0 :=
    fun s hs ↦ (unchanged hI h₁ hr s hs).trans hf
  have h₃ : ∀ s ∈ I, HasDerivWithinAt (fun t ↦ square (g t).2.2) 0 I s := by
    intro s hs
    exact derive_square (y:=fun t ↦ (g t).2.2) (parts (hd s hs)).2.2
      (perpendicular hc (h₂ s hs) _)
  exact fun s hs ↦ ⟨hi hs,(hw s hs).1,(hw s hs).2,h₂ s hs,(unchanged hI h₃ hr s hs).trans hn⟩

end Hypersurface

end BUFM.Transport
end

end


-- CompactCone
section


/-! # Compactness and existence of horizontal transport -/

noncomputable section
namespace BUFM.Transport
open Set Filter Metric Topology Function
open scoped NNReal Classical ContDiff
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 430000
namespace Hypersurface
open scoped ComplexConjugate
variable {m : ℕ} {J : Type u} [Fintype J] {x : J → ℂ} {z a : ℂ}

def radiusSet (x : J → ℂ) := {y : J → ℂ | square y = square x}

theorem radius_compact (x : J → ℂ) : IsCompact (radiusSet x) := by
  refine (isCompact_closedBall (0 : J → ℂ) (Real.sqrt (square x).re)).of_isClosed_subset
    (isClosed_eq smooth_square.continuous continuous_const) ?_
  intro y hy
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  apply Real.le_sqrt_of_sq_le
  rw [← show square y = square x from hy]
  exact coord_bound y i

theorem compact (m : ℕ) (a z : ℂ) (x : J → ℂ) : IsCompact (trackSet m a z x) := by
  let f : ℝ × (J → ℂ) → ℝ × State J := fun p ↦ (p.1,a,travel a z p.1,p.2)
  have hf : Continuous f := by unfold f travel; fun_prop
  let S := {p : ℝ × State J | sectionValue m p.2 = 0}
  have hs : IsClosed S := isClosed_eq ((smooth_section m).continuous.comp continuous_snd) continuous_const
  have he : trackSet m a z x = f '' (times ×ˢ radiusSet x) ∩ S := by
    ext ⟨t,d,w,y⟩
    constructor
    · rintro ⟨ht,ha,hw,hf,he⟩
      change d = a at ha
      change w = travel a z t at hw
      subst d; subst w
      exact ⟨⟨(t,y),⟨ht,he⟩,rfl⟩,hf⟩
    rintro ⟨⟨⟨s,v⟩,⟨hs,hv⟩,h⟩,hc⟩
    change (s,a,travel a z s,v) = (t,d,w,y) at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨e₁,e₂,e₃,e₄⟩ := h
    subst t; subst d; subst w; subst y
    exact ⟨hs,rfl,rfl,hc,hv⟩
  rw [he]
  exact (((show IsCompact times from isCompact_Icc).prod (radius_compact x)).image hf).inter_right hs

variable [NeZero m]
theorem track (hc : Fintype.card J = m) (hz : Avoids m a z)
    (hx : x ≠ 0) (he : form m z x = 0) :
    Track (field m) (a,z,x) (trackSet m a z x) where
  compact := compact _ _ _ _
  smooth q h := by
    obtain ⟨ht,_,hw,_,hs⟩ := h
    refine smooth_field hc ?_ ?_
    · rw [hw]
      exact hz _ ht
    intro hq
    exact hx (square_zero.mp (hs.symm.trans (square_zero.mpr hq)))
  start := ⟨⟨le_refl _,zero_le_one⟩,rfl,by simp [travel],he,rfl⟩
  propagate := propagate hc hz

def move (m : ℕ) (a z : ℂ) (x : J → ℂ) := (endpoint (field m) (a,z,x)).2.2

theorem arrives (hc : Fintype.card J = m) (hz : Avoids m a z)
    (hx : x ≠ 0) (he : form m z x = 0) :
    endpoint (field m) (a,z,x) = (a,z+a,move m a z x) ∧
    form m (z+a) (move m a z x) = 0 ∧ move m a z x ≠ 0 := by
  obtain ⟨_,ha,ht,hf,hs⟩ := (track hc hz hx he).admits.2
  have H : (endpoint (field m) (a,z,x)).2.1 = z + a := by
    simpa only [travel,Complex.ofReal_one,one_mul] using ht
  refine ⟨Prod.ext ha (Prod.ext H rfl),?_,fun h ↦ hx (square_zero.mp
    (hs.symm.trans (square_zero.mpr h)))⟩
  rw [←H]
  exact hf

end Hypersurface

end BUFM.Transport
end

end


-- ReverseTransport
section


/-! # Transport along the reversed segment is the inverse -/

noncomputable section
namespace BUFM.Transport
open Set Filter Metric Topology Function
open scoped NNReal Classical ContDiff
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 430000
namespace Hypersurface
open scoped ComplexConjugate
variable {m : ℕ} {J : Type u} [Fintype J] {x : J → ℂ} {z a : ℂ}
variable [NeZero m] (hc : Fintype.card J = m) (hz : Avoids m a z)
    (hx : x ≠ 0) (he : form m z x = 0)

def liftPath (m : ℕ) (a z : ℂ) (x : J → ℂ) := run (field m) (a,z,x)

include hc hz hx he in
theorem lifted : Regular (field m) (a,z,x) (liftPath m a z x) :=
  (track hc hz hx he).admits.1.runs

def safe (m : ℕ) (p : State J) : Prop := p.2.1 ^ m ≠ 1 ∧ p.2.2 ≠ 0

include hc hz hx he in
theorem regular_path (s : ℝ) (hs : s ∈ times) : safe m (liftPath m a z x s) := by
  let p := track hc hz hx he
  have h := lifted hc hz hx he
  have e : ((0:ℝ),liftPath m a z x 0) ∈ trackSet m a z x := by rw [h.init]; exact p.start
  have q := p.propagate _ times subset_rfl (convex_Icc _ _) h.velocity
    _ ⟨le_rfl,zero_le_one⟩ e s hs
  exact ⟨by rw [show (liftPath m a z x s).2.1 = travel a z s from q.2.2.1]; exact hz _ hs,
    fun e ↦ hx (square_zero.mp (q.2.2.2.2.symm.trans (square_zero.mpr e)))⟩

def back (p : State J) : State J := (-p.1,p.2)
def reflect (r : ℝ) : ℝ := 1-r

theorem reflect_in : MapsTo reflect times times := by
  rintro t ⟨hl,hu⟩
  exact ⟨sub_nonneg.mpr hu,sub_le_self _ hl⟩

theorem reflect_deriv (t : ℝ) : HasDerivWithinAt reflect (-1) times t :=
  (hasDerivWithinAt_id t times).const_sub 1

theorem velocity_neg (m : ℕ) (a z : ℂ) (x : J → ℂ) :
    velocity m (-a) z x = -velocity m a z x := by
  ext i
  simp [velocity,neg_div]

omit [NeZero m] in
theorem reverse_deriv {g : ℝ → State J} {t : ℝ}
    (h : HasDerivWithinAt g (field m (g (reflect t))) times (reflect t)) :
    HasDerivWithinAt (fun s ↦ back (g (reflect s)))
      (field m (back (g (reflect t)))) times t := by
  obtain ⟨hd,hz,hx⟩ := parts h
  have h₁ := (hd.scomp t (reflect_deriv t) reflect_in).neg
  have h₂ := hz.scomp t (reflect_deriv t) reflect_in
  have h₃ := hx.scomp t (reflect_deriv t) reflect_in
  simp only [neg_smul,one_smul,neg_zero] at h₁ h₂ h₃
  unfold field back
  rw [velocity_neg]
  exact h₁.prodMk (h₂.prodMk h₃)

include hc hz hx he in
theorem inverse : move m (-a) (z+a) (move m a z x) = x := by
  let g := liftPath m a z x
  have h := lifted hc hz hx he
  have e : Regular (field m) (-a,z+a,move m a z x) (fun s ↦ back (g (reflect s))) := by
    refine ⟨⟨?_,fun t ht ↦ reverse_deriv (h.velocity _ (reflect_in ht))⟩,?_⟩
    · change back (g (1-0)) = _
      rw [sub_zero]
      exact congrArg back (arrives hc hz hx he).1
    intro t ht
    have q := regular_path hc hz hx he _ (reflect_in ht)
    exact smooth_field hc q.1 q.2
  change (endpoint (field m) (-a,z+a,move m a z x)).2.2 = x
  rw [e.endpoint]
  change (g (1-1)).2.2 = x
  rw [sub_self]
  exact congrArg (fun q : State J ↦ q.2.2) h.init

end Hypersurface

end BUFM.Transport
end

end


-- HomogeneousTransport
section



/-! # Equivariance under changes of homogeneous representative -/

noncomputable section
namespace BUFM.Transport
open Set Filter Metric Topology Function
open scoped NNReal Classical ContDiff
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 430000
namespace Hypersurface
open scoped ComplexConjugate
variable {m : ℕ} {J : Type u} [Fintype J] {x : J → ℂ} {z a : ℂ}
variable [NeZero m] (hc : Fintype.card J = m) (hz : Avoids m a z)
    (hx : x ≠ 0) (he : form m z x = 0)

omit [NeZero m] in
theorem partials_homogeneous (hc : Fintype.card J = m) (c z : ℂ) (x : J → ℂ) :
    partials m z (c • x) = c^(m-1) • partials m z x := by
  funext i
  simp only [partials,Pi.smul_apply,smul_eq_mul,mul_pow,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,hc]
  ring

theorem square_homogeneous (c : ℂ) (x : J → ℂ) :
    square (c • x) = c * conj c * square x := by
  unfold square
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply,smul_eq_mul,map_mul]
  ring

theorem cancel_weight (c d q u b : ℂ) (hd : d ≠ 0) :
    u * (c*d) / (d*conj d*q) * (conj d*b) = c * (u / q * b) := by
  have h : conj d ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hd
  simp only [div_eq_mul_inv,mul_inv_rev]
  calc
    _ = (d*d⁻¹) * (conj d * (conj d)⁻¹) * (c * (u * q⁻¹ * b)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hd,mul_inv_cancel₀ h,one_mul,one_mul]

variable {c : ℂ}
include hc in
theorem scales (hn : c ≠ 0) (a z : ℂ) (x : J → ℂ) :
    velocity m a z (c • x) = c • velocity m a z x := by
  have he : (∏ j, (c • x) j) = c ^ m * ∏ j, x j := by
    simp only [Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,hc]
  have hk : c ^ m = c * c ^ (m-1) := by rw [←pow_succ',Nat.sub_add_cancel (NeZero.pos m)]
  funext i
  unfold velocity
  rw [he,hk,partials_homogeneous hc,square_homogeneous]
  simp only [Pi.smul_apply,smul_eq_mul,map_mul]
  rw [mul_left_comm a (c * c ^ (m - 1)),mul_comm (c * c ^ (m - 1))]
  exact cancel_weight _ _ _ _ _ (pow_ne_zero _ hn)

def scale (c : ℂ) (p : State J) : State J := (p.1,p.2.1,c • p.2.2)

include hc in
theorem scales_deriv {g : ℝ → State J} {t : ℝ} (hn : c ≠ 0)
    (h : HasDerivWithinAt g (field m (g t)) times t) :
    HasDerivWithinAt (fun s ↦ scale c (g s)) (field m (scale c (g t))) times t := by
  obtain ⟨hd,ht,hy⟩ := parts h
  unfold field scale
  rw [scales hc hn]
  exact hd.prodMk (ht.prodMk (hy.const_smul c))

include hc hz hx he in
theorem homogeneous (hn : c ≠ 0) : move m a z (c • x) = c • move m a z x := by
  have h := lifted hc hz hx he
  have e : Regular (field m) (a,z,c • x) (fun s ↦ scale c (liftPath m a z x s)) := by
    refine ⟨⟨congrArg (scale c) h.init,fun t ht ↦ scales_deriv hc hn (h.velocity t ht)⟩,?_⟩
    intro t ht
    have q := regular_path hc hz hx he t ht
    exact smooth_field hc q.1 (smul_ne_zero hn q.2)
  exact congrArg (fun q : State J ↦ q.2.2) e.endpoint

end Hypersurface

end BUFM.Transport
end

end


-- StraightTransport
section


/-! # Straight transport between two regular values -/

noncomputable section
namespace BUFM.Transport
open Set Filter Metric Topology Function
open scoped NNReal Classical ContDiff
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 430000
namespace Hypersurface
open scoped ComplexConjugate
variable {m : ℕ} {J : Type u} [Fintype J] {x : J → ℂ} {z a : ℂ}
variable {w : ℂ}

def Edge (m : ℕ) (z w : ℂ) := Avoids m (w-z) z

theorem Edge.reverse (h : Edge m z w) : Edge m w z := by
  intro r hr
  have e : travel (z-w) w r = travel (w-z) z (reflect r) := by
    simp only [travel,reflect,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [e]
  exact h _ (reflect_in hr)

def relay (m : ℕ) (z w : ℂ) (x : J → ℂ) := move m (w-z) z x

variable [NeZero m] (hc : Fintype.card J = m) (h : Edge m z w)
    (hx : x ≠ 0) (he : form m z x = 0)

include hc h hx he in
theorem relay_values : form m w (relay m z w x) = 0 ∧ relay m z w x ≠ 0 := by
  have e := (arrives hc h hx he).2
  rw [add_sub_cancel] at e
  exact e

include hc h hx he in
theorem relay_back : relay m w z (relay m z w x) = x := by
  have e := inverse hc h hx he
  rw [neg_sub,add_sub_cancel] at e
  exact e

include hc h hx he in
theorem relay_continuous :
    ContinuousAt (fun p : State J ↦ relay m p.1 p.2.1 p.2.2) (z,w,x) := by
  let k : State J → State J := fun p ↦ (p.2.1-p.1,p.1,p.2.2)
  have hk : Continuous k :=
    (continuous_snd.fst.sub continuous_fst).prodMk (continuous_fst.prodMk continuous_snd.snd)
  have h' : ContinuousAt (endpoint (field m)) (k (z,w,x)) :=
    (track hc h hx he).admits.1.continuous
  exact (h'.comp (hk.continuousAt (x:=(z,w,x)))).snd.snd

end Hypersurface

end BUFM.Transport
end

end


-- ConstantTransport
section


/-! # The constant path has identity horizontal transport -/

noncomputable section
namespace BUFM.Transport
open Set Filter Metric Topology Function
open scoped NNReal Classical ContDiff
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 430000
namespace Hypersurface
open scoped ComplexConjugate
variable {m : ℕ} {J : Type u} [Fintype J] {x : J → ℂ} {z a : ℂ}

theorem relay_refl [NeZero m] (hc : Fintype.card J = m) (hz : z ^ m ≠ 1) (hx : x ≠ 0) :
    relay m z z x = x := by
  let q : State J := (0,z,x)
  have hv : field m q = 0 := by
    have e : velocity m 0 z x = 0 := by ext i; simp [velocity]
    exact Prod.ext rfl (Prod.ext rfl e)
  have h : Regular (field m) q (fun _ ↦ q) := by
    refine ⟨⟨rfl,fun t _ ↦ ?_⟩,fun _ _ ↦ smooth_field hc hz hx⟩
    rw [hv]
    exact (hasDerivAt_const t q).hasDerivWithinAt
  rw [relay,sub_self]
  exact congrArg (fun p : State J ↦ p.2.2) h.endpoint

end Hypersurface

end BUFM.Transport
end

end


-- MonomialField
section



/-! # The gradient and the horizontal field under monomial symmetries -/

noncomputable section
namespace BUFM.Transport
open Set Filter Metric Topology Function
open scoped NNReal Classical ContDiff
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 430000
namespace Hypersurface
open scoped ComplexConjugate
variable {m : ℕ} {J : Type u} [Fintype J] {x : J → ℂ} {z a : ℂ}
open BUFM.Singular.Fermat Finset
variable [NeZero m] (c : Root m J) (s : Equiv.Perm J) (h : ∏ i, c.val i = 1)

def monomial (c : Root m J) (s : Equiv.Perm J) (x : J → ℂ) : J → ℂ :=
  fun i ↦ c.val i * x (s i)

theorem monomial_ne (hx : x ≠ 0) : monomial c s x ≠ 0 := by
  intro e
  apply hx
  funext j
  obtain ⟨i,rfl⟩ := s.surjective j
  exact (mul_eq_zero.mp (congrFun e i)).resolve_left (c.nonzero i)

omit [NeZero m] in
theorem erase_perm (i : J) (x : J → ℂ) :
    (∏ j ∈ univ.erase i, x (s j)) = ∏ j ∈ univ.erase (s i), x j := by
  refine prod_bij (fun j _ ↦ s j) ?_ (fun _ _ _ _ e ↦ s.injective e) ?_ (fun _ _ ↦ rfl)
  · intro j hj
    exact mem_erase.mpr ⟨fun h ↦ (mem_erase.mp hj).1 (s.injective h),mem_univ _⟩
  intro j hj
  obtain ⟨a,rfl⟩ := s.surjective j
  exact ⟨a,mem_erase.mpr ⟨fun h ↦ (mem_erase.mp hj).1 (congrArg s h),mem_univ _⟩,rfl⟩

omit [Fintype J] in
theorem unit_root (i : J) : c.val i * conj (c.val i) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.norm_eq_one_of_pow_eq_one
    (c.property i) (NeZero.ne _),one_pow,Complex.ofReal_one]

include h in
theorem weighted_partials (z : ℂ) (x : J → ℂ) (i : J) :
    partials m z (monomial c s x) i = conj (c.val i) * partials m z x (s i) := by
  apply mul_left_cancel₀ (c.nonzero i)
  rw [← mul_assoc,unit_root,one_mul]
  simp only [partials,monomial,mul_pow,mul_sub,prod_mul_distrib,erase_perm]
  have hc : c.val i * c.val i^(m-1) = 1 := by
    rw [←pow_succ',Nat.sub_add_cancel (NeZero.pos m),c.property]
  rw [←mul_assoc,hc,one_mul,mul_left_comm (c.val i) z,←mul_assoc (c.val i),
    Finset.mul_prod_erase _ _ (Finset.mem_univ _),h,one_mul]

include h in
theorem same_square (z : ℂ) (x : J → ℂ) :
    square (partials m z (monomial c s x)) = square (partials m z x) := by
  unfold square
  refine Eq.trans ?_ (Equiv.sum_comp s (fun i ↦ partials m z x i * conj (partials m z x i)))
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [weighted_partials c s h,map_mul,starRingEnd_self_apply]
  calc
    _ = c.val i * conj (c.val i) * (partials m z x (s i) * conj (partials m z x (s i))) := by ring
    _ = _ := by rw [unit_root,one_mul]

include h in
theorem diagonal_velocity (a z : ℂ) (x : J → ℂ) :
    velocity m a z (monomial c s x) = monomial c s (velocity m a z x) := by
  have q : ∏ i, monomial c s x i = ∏ i, x i := by
    simp only [monomial,prod_mul_distrib,h,one_mul,Equiv.prod_comp]
  funext i
  simp only [velocity,q,same_square c s h,weighted_partials c s h,map_mul,starRingEnd_self_apply]
  change _ = c.val i * (a * (∏ j, x j) / square (partials m z x) * conj (partials m z x (s i)))
  ring

end Hypersurface

end BUFM.Transport
end

end


-- OpenFlowSet
section


/-! # Openness of trajectories constrained to an open region -/

noncomputable section
namespace BUFM.Transport
open Set Filter Metric Topology Function
open scoped NNReal Classical ContDiff
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 430000
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : E → E} {f g : ℝ → E} {x y : E} {s : Set E}


def Inside (V : E → E) (s : Set E) (x : E) : Prop :=
  ∃ f, Regular V x f ∧ MapsTo f times s

namespace Inside

theorem admits (h : Inside V s x) : Admits V x := ⟨h.choose,h.choose_spec.1⟩

theorem remains (h : Inside V s x) : MapsTo (run V x) times s := by
  intro t ht
  rw [h.admits.runs.equal h.choose_spec.1 ht]
  exact h.choose_spec.2 ht

theorem isOpen (V : E → E) (hs : IsOpen s) : IsOpen {x | Inside V s x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨g,h,k⟩
  have hc := (show IsCompact times from isCompact_Icc).image_of_continuousOn h.cont
  obtain ⟨W,hw,hW⟩ := localize (V:=V) hc (by
    rintro _ ⟨t,ht,rfl⟩
    exact h.smooth _ ht)
  let U : Set E := {y | ∀ᶠ z in 𝓝 y, W z = V z ∧ ContDiffAt ℝ 1 V z}
  have ho : IsOpen U := isOpen_setOf_eventually_nhds
  have he := h.toSolves.move (W:=W) (fun t ht ↦ (hW _ ⟨t,ht,rfl⟩).self_of_nhds.symm)
  have hm : MapsTo (hw.flow x) times (U ∩ s) := by
    intro t ht
    rw [(hw.solves x).unique he hw ht]
    exact ⟨(hW _ ⟨t,ht,rfl⟩).and ((h.smooth _ ht).eventually (by simp)),k ht⟩
  filter_upwards [hw.nearby (ho.inter hs) hm] with y hy
  have hn (t : ℝ) (ht : t ∈ times) : W (hw.flow y t) = V (hw.flow y t) ∧
      ContDiffAt ℝ 1 V (hw.flow y t) := by
    have H : ∀ᶠ z in 𝓝 (hw.flow y t), W z = V z ∧ ContDiffAt ℝ 1 V z := (hy ht).1
    exact H.self_of_nhds
  exact ⟨hw.flow y,⟨(hw.solves y).move (fun t ht ↦ (hn t ht).1),fun t ht ↦ (hn t ht).2⟩,
    fun _ ht ↦ (hy ht).2⟩

end Inside

end BUFM.Transport
end

end
