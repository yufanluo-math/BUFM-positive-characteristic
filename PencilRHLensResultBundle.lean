import PencilRHCartan
import Mathlib.Analysis.Calculus.ParametricIntegral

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

def kernel (n : ℕ) (r : ℝ) (f : ℂ → D) (z : ℂ) (t : ℝ) : D :=
  deriv (circleMap 0 r) t • ((circleMap 0 r t-z)^n)⁻¹ • f (circleMap 0 r t)

def arc (a b r : ℝ) (f : ℂ → D) (z : ℂ) : D :=
  (2 * π * I)⁻¹ • ∫ t in a..b, kernel 1 r f z t

theorem kernel_cont (n : ℕ) (hf : ContinuousOn (fun t => f (circleMap 0 r t)) (Icc a b))
    (h : ∀ t ∈ Icc a b, circleMap 0 r t-w ≠ 0) :
    ContinuousOn (kernel n r f w) (Icc a b) := by
  unfold kernel
  simp only [deriv_circleMap]
  exact ((continuous_circleMap 0 r).mul continuous_const).continuousOn.smul
    ((((continuous_circleMap _ _).sub continuous_const).pow n).continuousOn.inv₀
      (fun t ht => pow_ne_zero n (h t ht)) |>.smul hf)

theorem kernel_bound (n : ℕ) (hr : 0 ≤ r) (hd : 0 < d) {t : ℝ}
    (hf : ‖f (circleMap 0 r t)‖ ≤ M) (h : d ≤ ‖circleMap 0 r t - w‖) :
    ‖kernel n r f w t‖ ≤ r * (d^n)⁻¹ * M := by
  rw [kernel,norm_smul,norm_smul,norm_inv,norm_pow,deriv_circleMap,norm_mul,
    norm_circleMap_zero,abs_of_nonneg hr,norm_I,mul_one,←mul_assoc]
  have hu : ‖circleMap 0 r t - w‖^n ≥ d^n := pow_le_pow_left₀ hd.le h _
  have ht : (‖circleMap 0 r t - w‖^n)⁻¹ ≤ (d^n)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hd n) hu
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht hr) hf (norm_nonneg _) (by positivity)

theorem kernel_derivative (r : ℝ) (f : ℂ → D) (t : ℝ) (h : circleMap 0 r t - w ≠ 0) :
    HasDerivAt (fun x : ℂ => kernel 1 r f x t) (kernel 2 r f w t) w := by
  have ht := (((((hasDerivAt_id' w).const_sub (circleMap 0 r t)).inv h).smul_const
    (f (circleMap 0 r t))).const_smul (deriv (circleMap 0 r) t))
  simpa only [neg_neg,one_div,kernel,pow_one] using ht

theorem gap (_hd : 0 < d) {z : ℂ} (h : d ≤ ‖z-w‖)
    {x : ℂ} (hx : x ∈ ball w (d/2)) : d/2 ≤ ‖z-x‖ := by
  have hb := norm_sub_norm_le (z-w) (x-w)
  rw [sub_sub_sub_cancel_right] at hb
  rw [mem_ball,dist_eq_norm] at hx
  linarith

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

theorem arc_diff (hab : a ≤ b) (hr : 0 ≤ r) (hd : 0 < d)
    (hc : ContinuousOn (fun t => f (circleMap 0 r t)) (Icc a b))
    (hf : ∀ t ∈ Icc a b, ‖f (circleMap 0 r t)‖ ≤ M)
    (h : ∀ t ∈ Icc a b, d ≤ ‖circleMap 0 r t - w‖) :
    DifferentiableAt ℂ (arc a b r f) w := by
  let μ := volume.restrict (Ioc a b)
  let A : ℝ → ℝ := fun _ => r * ((d/2)^2)⁻¹ * M
  have H (x : ℂ) (hx : x ∈ ball w (d/2)) (t : ℝ) (ht : t ∈ Icc a b) :
      circleMap 0 r t-x ≠ 0 :=
    norm_pos_iff.mp ((half_pos hd).trans_le (gap hd (h t ht) hx))
  have hmeas (n : ℕ) (x : ℂ) (hx : x ∈ ball w (d/2)) :
      Integrable (kernel n r f x) μ :=
    (kernel_cont n hc (H x hx)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h1 : ∀ᶠ x in 𝓝 w, AEStronglyMeasurable (kernel 1 r f x) μ :=
    Filter.eventually_of_mem (ball_mem_nhds w (half_pos hd)) fun x hx => (hmeas 1 x hx).aestronglyMeasurable
  have h2 : ∀ᵐ t ∂μ, ∀ x ∈ ball w (d/2), ‖kernel 2 r f x t‖ ≤ A t :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht x hx =>
      kernel_bound 2 hr (half_pos hd) (hf _ (Ioc_subset_Icc_self ht))
        (gap hd (h _ (Ioc_subset_Icc_self ht)) hx)
  have h3 : ∀ᵐ t ∂μ, ∀ x ∈ ball w (d/2),
      HasDerivAt (fun z : ℂ => kernel 1 r f z t) (kernel 2 r f x t) x :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht x hx =>
      kernel_derivative _ _ _ (H x hx _ (Ioc_subset_Icc_self ht))
  have h4 : Integrable A μ := (continuous_const.continuousOn.integrableOn_Icc).mono_set
    Ioc_subset_Icc_self
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le (half_pos hd) h1
    (hmeas 1 w (mem_ball_self (half_pos hd)))
    (hmeas 2 w (mem_ball_self (half_pos hd))).aestronglyMeasurable h2 h4 h3
  unfold arc
  simp only [intervalIntegral.integral_of_le hab]
  exact (he.2.const_smul _).differentiableAt

theorem arc_bound (hab : a ≤ b) (hlen : b-a ≤ 2*π) (hr : 0 ≤ r) (hd : 0 < d)
    (hM : 0 ≤ M)
    (hf : ∀ t ∈ Icc a b, ‖f (circleMap 0 r t)‖ ≤ M)
    (h : ∀ t ∈ Icc a b, d ≤ ‖circleMap 0 r t - w‖) :
    ‖arc a b r f w‖ ≤ r / d * M := by
  have hh : ‖∫ t in a..b, kernel 1 r f w t‖ ≤ r * (d^1)⁻¹ * M * |b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hab] at ht
    exact kernel_bound _ hr hd (hf _ (Ioc_subset_Icc_self ht)) (h _ (Ioc_subset_Icc_self ht))
  rw [arc,norm_smul,norm_inv,norm_mul,norm_I,mul_one,norm_mul,Complex.norm_of_nonneg Real.pi_pos.le,Complex.norm_two]
  rw [abs_of_nonneg (sub_nonneg.mpr hab),pow_one] at hh
  have h' := hh.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
  have hp : 0 < 2*π := by positivity
  rw [inv_mul_le_iff₀ hp,div_eq_mul_inv,mul_comm (2*π)]
  exact h'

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

theorem gap_in (hr : 0 < r) (_hw : w ∈ ball 0 r) (t : ℝ) :
    r-‖w‖ ≤ ‖circleMap 0 r t - w‖ := by
  simpa only [norm_circleMap_zero,abs_of_pos hr] using norm_sub_norm_le (circleMap 0 r t) w

theorem arc_add (hr : 0 < r)
    (hf : ContinuousOn f (sphere 0 r)) (hw : w ∈ ball 0 r) :
    arc 0 π r f w + arc π (2*π) r f w = arc 0 (2*π) r f w := by
  have h (a b : ℝ) (hab : a ≤ b) : IntervalIntegrable (kernel 1 r f w) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    apply kernel_cont
    · exact hf.comp (continuous_circleMap _ _).continuousOn (fun t _ => circleMap_mem_sphere _ hr.le t)
    · intro t _
      rw [mem_ball,dist_zero_right] at hw
      exact norm_pos_iff.mp ((sub_pos.mpr hw).trans_le (gap_in hr (by simpa) _))
  simp only [arc,←smul_add]
  rw [intervalIntegral.integral_add_adjacent_intervals (h _ _ pi_pos.le) (h _ _ (by linarith [pi_pos]))]

theorem arc_eq (r : ℝ) (f : ℂ → D) (w : ℂ) : arc 0 (2*π) r f w =
    (2 * π * I)⁻¹ • (∮ z in C(0,r), (z-w)⁻¹ • f z) := by
  simp only [arc,kernel,pow_one,circleIntegral]

theorem cauchy (hf : DifferentiableOn ℂ f (closedBall 0 r)) (hw : w ∈ ball 0 r) :
    arc 0 (2*π) r f w = f w := by
  rw [arc_eq,hf.circleIntegral_sub_inv_smul hw,inv_smul_smul₀ two_pi_I_ne_zero]

theorem imag (r t : ℝ) : (circleMap 0 r t).im = r * Real.sin t := by
  simp [circleMap]

theorem upper_nonneg (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc 0 π) :
    0 ≤ (circleMap 0 r t).im := by
  rw [imag]
  exact mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)

theorem lower_nonpos (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc π (2*π)) :
    (circleMap 0 r t).im ≤ 0 := by
  rw [imag]
  apply mul_nonpos_of_nonneg_of_nonpos hr.le
  obtain ⟨ht,hu⟩ := ht
  have hh := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht) (by linarith : t-π ≤ π)
  rw [Real.sin_sub_pi] at hh
  linarith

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
namespace Lens
variable {s : ℝ}

def radius (s : ℝ) (n : ℕ) := s + s / 2^n
def step (s : ℝ) (n : ℕ) := s / 4 / 2^n
def cut (s : ℝ) (n : ℕ) := radius s (n+1) + step s n

theorem step_pos (hs : 0 < s) (n : ℕ) : 0 < step s n := by unfold step; positivity

theorem cut_pos (hs : 0 < s) (n : ℕ) : 0 < cut s n := by
  unfold cut radius step; positivity

theorem contraction (s : ℝ) (n : ℕ) : radius s n = cut s n + step s n := by
  unfold cut radius step
  rw [pow_succ]
  field_simp
  ring

theorem step_le (hs : 0 < s) (n : ℕ) : step s n ≤ s/2 := by
  apply div_le_of_le_mul₀ (by positivity) (by positivity)
  have h : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  nlinarith

theorem ratio (hs : 0 < s) (n : ℕ) : cut s n / step s n ≤ 8 * 2^n := by
  rw [div_le_iff₀ (step_pos hs n)]
  have h : 8 * 2^n * step s n = 2*s := by unfold step; field_simp; ring
  rw [h]
  have hu : radius s n ≤ 2*s := by
    unfold radius
    have hh : s / 2^n ≤ s := div_le_self hs.le (one_le_pow₀ (by norm_num))
    linarith
  rw [contraction] at hu
  linarith [step_pos hs n]

def top (s r : ℝ) : Set ℂ := ball 0 r ∪ {z | s/2 < z.im}
def bot (s r : ℝ) : Set ℂ := ball 0 r ∪ {z | z.im < -s/2}

theorem middle (hs : 0 < s) (r : ℝ) : top s r ∩ bot s r = ball 0 r := by
  ext z
  constructor
  · rintro ⟨h|h,h'|h'⟩
    · exact h
    · exact h
    · exact h'
    · change s/2 < z.im at h
      change z.im < -s/2 at h'
      linarith
  · intro h
    exact ⟨Or.inl h,Or.inl h⟩

theorem on_top (hs : 0 < s) (n : ℕ) {w : ℂ} (hw : w ∈ top s (radius s (n+1)))
    (t : ℝ) (ht : t ∈ Icc π (2*π)) : step s n ≤ ‖circleMap 0 (cut s n) t - w‖ := by
  rcases hw with hw|hw
  · have hh := norm_sub_norm_le (circleMap 0 (cut s n) t) w
    rw [norm_circleMap_zero,abs_of_pos (cut_pos hs n)] at hh
    rw [mem_ball,dist_zero_right] at hw
    unfold cut at hh ⊢
    linarith
  have hh := (neg_le_abs _).trans (abs_im_le_norm (circleMap 0 (cut s n) t - w))
  rw [sub_im] at hh
  change s/2 < w.im at hw
  linarith [step_le hs n,lower_nonpos (cut_pos hs n) ht]

theorem on_bot (hs : 0 < s) (n : ℕ) {w : ℂ} (hw : w ∈ bot s (radius s (n+1)))
    (t : ℝ) (ht : t ∈ Icc 0 π) : step s n ≤ ‖circleMap 0 (cut s n) t - w‖ := by
  rcases hw with hw|hw
  · have hh := norm_sub_norm_le (circleMap 0 (cut s n) t) w
    rw [norm_circleMap_zero,abs_of_pos (cut_pos hs n)] at hh
    rw [mem_ball,dist_zero_right] at hw
    unfold cut at hh ⊢
    linarith
  have hh := (le_abs_self _).trans (abs_im_le_norm (circleMap 0 (cut s n) t - w))
  rw [sub_im] at hh
  change w.im < -s/2 at hw
  linarith [step_le hs n,upper_nonneg (cut_pos hs n) ht]
end Lens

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
namespace Lens
variable {s : ℝ}

theorem split (hs : 0 < s) (n : ℕ) (f : ℂ → D)
    (hf : Small (top s (radius s n) ∩ bot s (radius s n)) f (ε 8 n)) :
    ∃ a b : ℂ → D, Small (top s (radius s (n+1))) a (δ n) ∧
      Small (bot s (radius s (n+1))) b (δ n) ∧
      ∀ z ∈ top s (radius s (n+1)) ∩ bot s (radius s (n+1)), f z = a z - b z := by
  let r := cut s n
  rw [middle hs] at hf
  have hr := cut_pos hs n
  have hd := step_pos hs n
  have h : closedBall (0:ℂ) r ⊆ ball 0 (radius s n) := by
    apply closedBall_subset_ball
    exact (lt_add_of_pos_right _ hd).trans_eq (contraction s n).symm
  have hF : DifferentiableOn ℂ f (closedBall 0 r) := fun z hz =>
    (hf z (h hz)).1.differentiableWithinAt
  have hh {a b : ℝ} (hab : a ≤ b) (hlen : b-a ≤ 2*π) (W : Set ℂ)
      (hw : ∀ w ∈ W, ∀ t ∈ Icc a b, step s n ≤ ‖circleMap 0 r t - w‖) :
      Small W (arc a b r f) (δ n) := by
    have hc : ContinuousOn (fun t => f (circleMap 0 r t)) (Icc a b) :=
      hF.continuousOn.comp (continuous_circleMap _ _).continuousOn
        (fun _ _ => circleMap_mem_closedBall _ hr.le _)
    have hM (t : ℝ) (_ : t ∈ Icc a b) : ‖f (circleMap 0 r t)‖ ≤ ε 8 n :=
      (hf _ (h (circleMap_mem_closedBall _ hr.le _))).2
    intro z hz
    have hn := (εpos (K:=8) (by norm_num) n).le
    exact ⟨arc_diff hab hr.le hd hc hM (hw z hz),
      (arc_bound hab hlen hr.le hd hn hM (hw z hz)).trans
        ((mul_le_mul_of_nonneg_right (ratio hs n) hn).trans_eq (shrink (by norm_num) _))⟩
  refine ⟨arc π (2*π) r f,fun z => -arc 0 π r f z,?_,?_,?_⟩
  · exact hh (by linarith [pi_pos]) (by linarith [pi_pos]) _ (fun _ => on_top hs n)
  · intro z hz
    obtain ⟨h0,h1⟩ := hh pi_pos.le (by linarith [pi_pos]) _ (fun _ => on_bot hs n) z hz
    exact ⟨h0.neg,by rw [norm_neg]; exact h1⟩
  intro z hz
  rw [middle hs] at hz
  have hz' : z ∈ ball (0:ℂ) r := ball_subset_ball (le_add_of_nonneg_right hd.le) hz
  rw [sub_neg_eq_add,add_comm,arc_add hr (hF.continuousOn.mono sphere_subset_closedBall) hz',
    cauchy hF hz']

def pair (D : Type u) [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
    (s : ℝ) (hs : 0 < s) : Pair D where
  L n := top s (radius s n)
  R n := bot s (radius s n)
  left n := union_subset_union_left _ (ball_subset_ball (by
    have h := step_pos hs n
    rw [contraction s n,cut]
    linarith))
  right n := union_subset_union_left _ (ball_subset_ball (by
    have h := step_pos hs n
    rw [contraction s n,cut]
    linarith))
  K := 8
  positive := by norm_num
  link := (· = ·)
  split n f hf := by
    obtain ⟨a,b,ha,hb,h⟩ := split hs n f hf
    exact ⟨a,b,ha,hb,fun _ _ _ _ e => congrArg a e,h⟩
end Lens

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
namespace Lens
variable {s : ℝ}

theorem factor {H : ℂ → D}
    (hH : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ H z) (h0 : H 0 = 1) :
    ∃ s : ℝ, 0 < s ∧ s < 1/2 ∧ ∃ A B : ℂ → D,
      FrameOn (top s s) A ∧ FrameOn (bot s s) B ∧ ∀ z ∈ ball (0:ℂ) s, H z * B z = A z := by
  have ht := (hH.self_of_nhds.continuousAt.tendsto).sub_const (1:D)
  rw [h0,sub_self] at ht
  have he : ∀ᶠ z in 𝓝 (0:ℂ), ‖H z-1‖ < ε 8 0 :=
    ht.norm.eventually (gt_mem_nhds (show ‖(0:D)‖ < ε 8 0 from by
      rw [norm_zero]; exact εpos (by norm_num) _))
  obtain ⟨t,ht,hm⟩ := Metric.mem_nhds_iff.mp (hH.and he)
  let s := min t 1 / 4
  have hs : 0 < s := by unfold s; positivity
  have hs' : s < 1/2 := by unfold s; linarith [min_le_right t (1:ℝ)]
  have hs'' : radius s 0 ≤ t := by
    simp only [radius,pow_zero,div_one]
    unfold s
    linarith [min_le_left t (1:ℝ)]
  let P := pair D s hs
  have hsmall : Small (P.L 0 ∩ P.R 0) (fun z => H z-1) (ε P.K 0) := by
    change Small (top s (radius s 0) ∩ bot s (radius s 0)) _ _
    rw [middle hs]
    intro z hz
    obtain ⟨h1,h2⟩ := hm (ball_subset_ball hs'' hz)
    exact ⟨h1.sub_const _,h2.le⟩
  have hL : IsOpen (top s s) := isOpen_ball.union (isOpen_lt continuous_const continuous_im)
  have hR : IsOpen (bot s s) := isOpen_ball.union (isOpen_lt continuous_im continuous_const)
  have hr (n : ℕ) : s ≤ radius s n := le_add_of_nonneg_right (by positivity)
  obtain ⟨A,B,hA,hB,_,h⟩ := P.factor hL hR
    (fun n => union_subset_union_left _ (ball_subset_ball (hr n)))
    (fun n => union_subset_union_left _ (ball_subset_ball (hr n))) H hsmall
  rw [middle hs] at h
  exact ⟨s,hs,hs',A,B,hA,hB,h⟩
end Lens

end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Lens.factor
