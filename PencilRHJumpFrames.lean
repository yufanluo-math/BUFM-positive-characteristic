import PencilRHCycle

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
variable {D : Type u} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
open Complex Real MeasureTheory
open scoped Interval
variable {a b r d M : ℝ} {w : ℂ} {f : ℂ → D}

namespace Slit
variable {U V W : Cycle D} {z : ℂ} {F G : ℂ → D}

def up (U : Cycle D) (z : ℂ) : D := if 0 ≤ z.re then 1 else U.T

def down (V : Cycle D) (z : ℂ) : D := up V (-z)

theorem tunit (U : Cycle D) : IsUnit U.T := U.Eturn ▸ U.unit (2*π*I)

theorem up_unit (U : Cycle D) (z : ℂ) : IsUnit (up U z) := by
  unfold up
  split <;> [exact isUnit_one; exact tunit _]

def reset (C F : ℂ → D) := fun z => C z * F z

structure Jump (U V : Cycle D) (F : ℂ → D) (z : ℂ) : Prop where
  regular : z.re ≠ 0 ∨ |z.im| < 1 → DifferentiableAt ℂ F z
  top : z.re = 0 → 1 < z.im → DifferentiableAt ℂ (reset (up U) F) z
  bot : z.re = 0 → z.im < -1 → DifferentiableAt ℂ (reset (down V) F) z

theorem Jump.congr (h : Jump U V F z) (he : G =ᶠ[𝓝 z] F) : Jump U V G z := by
  have H (C : ℂ → D) : reset C G =ᶠ[𝓝 z] reset C F :=
    he.mono fun x hx => congrArg (C x * ·) hx
  exact ⟨fun h' => (h.regular h').congr_of_eventuallyEq he,
    fun h' h'' => (h.top h' h'').congr_of_eventuallyEq (H _),
    fun h' h'' => (h.bot h' h'').congr_of_eventuallyEq (H _)⟩

theorem Jump.mul (h : Jump U V F z) (hg : DifferentiableAt ℂ G z) :
    Jump U V (fun w => F w * G w) z := by
  refine ⟨fun hr => (h.regular hr).mul hg,fun hr hs => ?_,fun hr hs => ?_⟩
  · exact ((h.top hr hs).mul hg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => (mul_assoc _ _ _).symm)
  · exact ((h.bot hr hs).mul hg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => (mul_assoc _ _ _).symm)

theorem Jump.neg (h : Jump U V F (-z)) : Jump V U (fun w => F (-w)) z := by
  have hn : DifferentiableAt ℂ (fun w : ℂ => -w) z := differentiableAt_id.neg
  refine ⟨fun hr => (h.regular (by simpa using hr)).comp _ hn,fun hr ht => ?_,fun hr ht => ?_⟩
  · apply ((h.bot (by simpa using hr) (by simpa using ht)).comp _ hn).congr_of_eventuallyEq
    exact Eventually.of_forall fun _ => by simp [reset,down]
  · exact (h.top (by simpa using hr) (by simp;linarith)).comp _ hn

theorem cancel {a b c : D} (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a*b) * (a*c) = Ring.inverse b * c := by
  apply (ha.mul hb).mul_right_inj.mp
  rw [←mul_assoc,Ring.mul_inverse_cancel _ (ha.mul hb),one_mul,←mul_assoc,
    mul_assoc a b,Ring.mul_inverse_cancel _ hb,mul_one]

def transition (F G : ℂ → D) (w : ℂ) := Ring.inverse (F w) * G w

theorem Jump.transition_diff (h : Jump U V F z) (g : Jump U V G z)
    (hf : ∀ᶠ w in 𝓝 z, IsUnit (F w)) (hz : z ≠ I) (hz' : z ≠ -I) :
    DifferentiableAt ℂ (transition F G) z := by
  have hh (C : ℂ → D) (hc : ∀ w, IsUnit (C w))
      (ha : DifferentiableAt ℂ (reset C F) z) (hb : DifferentiableAt ℂ (reset C G) z) :
      DifferentiableAt ℂ (transition F G) z := by
    apply ((ha.inverse ((hc z).mul hf.self_of_nhds)).mul hb).congr_of_eventuallyEq
    exact hf.mono fun w hw => (cancel (c:=G w) (hc w) hw).symm
  by_cases hd : z.re ≠ 0 ∨ |z.im| < 1
  · exact ((h.regular hd).inverse hf.self_of_nhds).mul (g.regular hd)
  push_neg at hd
  have ht : z.im ≠ 1 := fun e => hz (Complex.ext (by simp [hd.1]) (by simp [e]))
  have hb : z.im ≠ -1 := fun e => hz' (Complex.ext (by simp [hd.1]) (by simp [e]))
  rcases le_abs.mp hd.2 with hp|hp
  · have hu := lt_of_le_of_ne hp ht.symm
    exact hh _ (up_unit U) (h.top hd.1 hu) (g.top hd.1 hu)
  · have hu : z.im < -1 := lt_of_le_of_ne (by linarith) hb
    exact hh _ (fun w => up_unit V (-w)) (h.bot hd.1 hu) (g.bot hd.1 hu)
end Slit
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
variable {D : Type u} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
open Complex Real MeasureTheory
open scoped Interval
variable {a b r d M : ℝ} {w : ℂ} {f : ℂ → D}

namespace Slit
variable {U V W : Cycle D} {z : ℂ} {F G : ℂ → D}

def root (z : ℂ) := 1 + I*z
def model (U : Cycle D) (z : ℂ) := U.principal (root z)

theorem root_re (z : ℂ) : (root z).re = 1-z.im := by simp [root,sub_eq_add_neg]
theorem root_im (z : ℂ) : (root z).im = z.re := by simp [root]

theorem regular_model (U : Cycle D) (h : z.re ≠ 0 ∨ z.im < 1) :
    DifferentiableAt ℂ (model U) z := by
  have hh : root z ∈ slitPlane := by
    rw [mem_slitPlane_iff,root_re,root_im,sub_pos]
    exact h.symm
  exact (U.pdiff hh).comp z (show DifferentiableAt ℂ root z by unfold root;fun_prop)

theorem top_model (U : Cycle D) (h : 1 < z.im) :
    DifferentiableAt ℂ (reset (up U) (model U)) z := by
  have he : (root z).re < 0 := by rw [root_re]; linarith
  apply ((U.rdiff he).comp z (show DifferentiableAt ℂ root z by unfold root;fun_prop)).congr_of_eventuallyEq
  filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds h)] with x hx
  change 1 < x.im at hx
  change up U x * U.principal (root x) = U.raised (root x)
  rw [up];split
  next hp => rw [one_mul,U.raise_upper (by rw [root_re];linarith) (by rwa [root_im])]
  next hp => rw [U.raise_lower (by rw [root_im];linarith)]

theorem model_jump (U V : Cycle D) (h : -1 < z.im) : Jump U V (model U) z := by
  refine ⟨fun hd => regular_model U (hd.imp_right fun h' => (abs_lt.mp h').2),
    fun _ => top_model U,fun _ hb => ?_⟩
  linarith

theorem polar_bound (U : Cycle D) (z : ℂ) : ‖model U z‖ ≤ U.size * (2+‖z‖) := by
  have hh := norm_add_le (1:ℂ) (I*z)
  rw [norm_one,norm_mul,norm_I,one_mul] at hh
  exact (U.principal_bound (root z)).trans
    (mul_le_mul_of_nonneg_left (by unfold root;linarith) U.nonneg)

theorem unit_model (U : Cycle D) (z : ℂ) : IsUnit (model U z) := U.punit _

theorem norm_model (U : Cycle D) : model U 0 = 1 := by simp [model,root,U.normalize]
end Slit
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
variable {D : Type u} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
open Complex Real MeasureTheory
open scoped Interval
variable {a b r d M : ℝ} {w : ℂ} {f : ℂ → D}

namespace Slit
variable {U V W : Cycle D} {z : ℂ} {F G : ℂ → D}

def pivot (V : Cycle D) (z : ℂ) : D :=
  if 0 < z.im then up V z else if 0 < z.re then 1 else V.T

theorem pivot_unit (V : Cycle D) (z : ℂ) : IsUnit (pivot V z) := by
  unfold pivot
  split
  · exact up_unit _ _
  split <;> [exact isUnit_one; exact tunit _]

theorem pivot_diff (V : Cycle D) (hz : z.re ≠ 0) : DifferentiableAt ℂ (pivot V) z := by
  rcases lt_or_gt_of_ne hz with h|h
  · apply (differentiableAt_const V.T).congr_of_eventuallyEq
    filter_upwards [continuous_re.continuousAt.eventually (gt_mem_nhds h)] with x hx
    change x.re < 0 at hx
    simp [pivot,up,not_le.mpr hx,not_lt.mpr hx.le]
  · apply (differentiableAt_const 1).congr_of_eventuallyEq
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds h)] with x hx
    change 0 < x.re at hx
    simp [pivot,up,hx,hx.le]

def exterior (V W : Cycle D) (z : ℂ) := pivot V z * model W z

theorem ext_unit (V W : Cycle D) (z : ℂ) : IsUnit (exterior V W z) :=
  (pivot_unit _ _).mul (unit_model _ _)

theorem exterior_jump (h : W.T = U.T * V.T) (hz : 1 < ‖Joukowski.lift z‖) :
    Jump U V (exterior V W) z := by
  constructor
  · intro hd
    have he : z.re ≠ 0 := fun e => by
      rw [Joukowski.on_segment e ((hd.resolve_left (not_not.mpr e)).le)] at hz
      exact lt_irrefl _ hz
    exact (pivot_diff V he).mul (regular_model W (.inl he))
  · intro _ hs
    apply (top_model W hs).congr_of_eventuallyEq
    filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds (zero_lt_one.trans hs))] with x hx
    change 0 < x.im at hx
    by_cases hp : 0 ≤ x.re
    · simp [reset,up,exterior,pivot,hp,hx]
    · simp [reset,up,exterior,pivot,hp,hx,h,mul_assoc]
  · intro _ hs
    apply ((regular_model W (Or.inr (by linarith : z.im < 1))).const_mul V.T).congr_of_eventuallyEq
    filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds (by linarith : z.im < 0))] with x hx
    change x.im < 0 at hx
    by_cases hp : 0 < x.re
    · simp [reset,down,up,exterior,pivot,hp,not_lt.mpr hx.le,not_le.mpr hp]
    · simp [reset,down,up,exterior,pivot,hp,not_lt.mpr hx.le,not_lt.mp hp]

theorem ext_bound (V W : Cycle D) (z : ℂ) :
    ‖exterior V W z‖ ≤ (1+‖V.T‖) * (W.size * (2+‖z‖)) := by
  have hu : ‖pivot V z‖ ≤ 1 + ‖V.T‖ := by
    unfold pivot up
    split_ifs <;> simp
  exact (norm_mul_le _ _).trans (mul_le_mul hu (polar_bound _ _) (norm_nonneg _) (by positivity))
end Slit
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
variable {D : Type u} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
open Complex Real MeasureTheory
open scoped Interval
variable {a b r d M : ℝ} {w : ℂ} {f : ℂ → D}

namespace Slit
variable {U V W : Cycle D} {z : ℂ} {F G : ℂ → D}

open Lens

theorem t_lower {s : ℝ} (hs : 0 < s) (hs' : s < 1/2) (hz : z ∈ top s s) : -1 < z.im := by
  rcases hz with hz|hz
  · rw [mem_ball,dist_zero_right] at hz
    linarith [abs_im_le_norm z,neg_le_abs z.im]
  · change s/2 < z.im at hz; linarith

theorem b_upper {s : ℝ} (hs : 0 < s) (hs' : s < 1/2) (hz : z ∈ bot s s) : z.im < 1 := by
  rcases hz with hz|hz
  · rw [mem_ball,dist_zero_right] at hz
    linarith [abs_im_le_norm z,le_abs_self z.im]
  · change z.im < -s/2 at hz; linarith

theorem frame_norm {S : Set ℂ} (hf : FrameOn S F) (hz : z ∈ S) : ‖F z‖ ≤ 2 := by
  have h := norm_sub_norm_le (F z) 1
  rw [norm_one] at h
  linarith [(hf _ hz).2.2]

theorem bridge (U V : Cycle D) :
    ∃ s : ℝ, 0 < s ∧ s < 1/2 ∧ ∃ F : ℂ → D, ∀ z ∈ top s s ∪ bot s s,
      Jump U V F z ∧ IsUnit (F z) ∧ ‖F z‖ ≤ (U.size+V.size) * (2+‖z‖) * 2 := by
  let M := model U
  let N := fun z => model V (-z)
  have hm : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ (transition M N) z := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    rw [mem_ball,dist_zero_right] at hz
    have hl : z.im < 1 := (le_abs_self z.im).trans_lt ((abs_im_le_norm z).trans_lt hz)
    have hr : (-z).im < 1 := by rw [neg_im];linarith [abs_im_le_norm z,neg_le_abs z.im]
    exact ((regular_model U (Or.inr hl)).inverse (unit_model _ _)).mul
      ((regular_model V (Or.inr hr)).comp z differentiableAt_id.neg)
  have he : transition M N 0 = 1 := by simp [M,N,transition,norm_model]
  obtain ⟨s,hs,hs',A,B,hA,hB,h⟩ := Lens.factor hm he
  let F := (top s s).piecewise (fun z => M z * A z) (fun z => N z * B z)
  have ht (z : ℂ) (hz : z ∈ top s s) : F z = M z * A z := piecewise_eq_of_mem _ _ _ hz
  have hb (z : ℂ) (hz : z ∈ bot s s) : F z = N z * B z := by
    by_cases hu : z ∈ top s s
    · have h' : z ∈ top s s ∩ bot s s := ⟨hu,hz⟩
      rw [middle hs] at h'
      rw [ht z hu,←h z h',transition,←mul_assoc,←mul_assoc,
        Ring.mul_inverse_cancel _ (unit_model U z),one_mul]
    · simp [F,hu]
  have htop : IsOpen (top s s) := isOpen_ball.union (isOpen_lt continuous_const continuous_im)
  have hbot : IsOpen (bot s s) := isOpen_ball.union (isOpen_lt continuous_im continuous_const)
  refine ⟨s,hs,hs',F,fun z hz => ?_⟩
  rcases hz with hz|hz
  · have hu := model_jump U V (t_lower hs hs' hz)
    have hF : F =ᶠ[𝓝 z] fun w => M w * A w := (htop.eventually_mem hz).mono ht
    refine ⟨(hu.mul (hA z hz).1).congr hF,?_,?_⟩
    · rw [ht _ hz];exact (unit_model U z).mul (hA z hz).2.1
    rw [ht _ hz]
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((polar_bound U z).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right V.nonneg) (by positivity))) (frame_norm hA hz) (norm_nonneg _)
        (by have := V.nonneg; have := U.nonneg; positivity))
  · have hv := (model_jump V U (z := -z) (by rw [neg_im];linarith [b_upper hs hs' hz])).neg
    have hF : F =ᶠ[𝓝 z] fun w => N w * B w := (hbot.eventually_mem hz).mono hb
    refine ⟨(hv.mul (hB z hz).1).congr hF,?_,?_⟩
    · rw [hb _ hz];exact (unit_model V (-z)).mul (hB z hz).2.1
    rw [hb _ hz]
    have h' := polar_bound V (-z)
    rw [norm_neg] at h'
    exact (norm_mul_le _ _).trans (mul_le_mul
      (h'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left U.nonneg) (by positivity)))
      (frame_norm hB hz) (norm_nonneg _)
      (by have := V.nonneg; have := U.nonneg; positivity))
end Slit
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Slit.bridge
#print axioms BUFM.PoleProof.RH.Slit.exterior_jump
