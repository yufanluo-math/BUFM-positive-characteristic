import PencilRHLensResultBundle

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
variable {R s : ℝ}
namespace Annulus

theorem difference (hr : 0 < r) (hf : ContinuousOn f (sphere 0 r))
    (hw : ‖w‖ ≠ r) :
    (∮ z in C(0,r), dslope f w z) =
      (∮ z in C(0,r), (z-w)⁻¹ • f z) - (∮ z in C(0,r), (z-w)⁻¹ • f w) := by
  have hh (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : z ≠ w := by
    rintro rfl
    exact hw (by simpa using hz)
  have hc : ContinuousOn (fun z : ℂ => (z-w)⁻¹) (sphere 0 r) :=
    (continuous_id.sub continuous_const).continuousOn.inv₀ (fun z hz => sub_ne_zero.mpr (hh z hz))
  rw [← circleIntegral.integral_sub ((hc.smul hf).circleIntegrable hr.le)
    ((hc.smul continuousOn_const).circleIntegrable hr.le)]
  apply circleIntegral.integral_congr hr.le
  intro z hz
  rw [dslope_of_ne _ (hh z hz),slope_def_module,smul_sub]

theorem cauchy_two (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 R \ ball 0 r))
    (h₁ : r < ‖w‖) (h₂ : ‖w‖ < R) :
    f w = arc 0 (2*π) R f w - arc 0 (2*π) r f w := by
  have hle := h₁.trans h₂
  have hw : w ∈ ball 0 R \ closedBall 0 r := by simpa using And.intro h₂ h₁
  have hi : ball (0:ℂ) R \ closedBall 0 r ⊆ closedBall 0 R \ ball 0 r :=
    diff_subset_diff ball_subset_closedBall ball_subset_closedBall
  have hs : IsOpen (ball (0:ℂ) R \ closedBall 0 r) := isOpen_ball.sdiff isClosed_closedBall
  have hd := (Complex.differentiableOn_dslope
    (mem_of_superset (hs.mem_nhds hw) hi)).mpr hf
  have h := circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hle.le
    (Set.countable_empty) hd.continuousOn
    (fun _ hz => hd.differentiableAt (mem_of_superset (hs.mem_nhds hz.1) hi))
  have hR : sphere (0:ℂ) R ⊆ closedBall 0 R \ ball 0 r := by
    intro z hz
    simp only [mem_sphere,dist_zero_right] at hz
    simp [hz,hle.le]
  have hr' : sphere (0:ℂ) r ⊆ closedBall 0 R \ ball 0 r := by
    intro z hz
    simp only [mem_sphere,dist_zero_right] at hz
    simp [hz,hle.le]
  have hu : DifferentiableOn ℂ (fun _ : ℂ => f w) (closedBall 0 R) := differentiableOn_const _
  have hf0 : DifferentiableOn ℂ (fun z : ℂ => (z-w)⁻¹ • f w) (closedBall 0 r) := by
    apply DifferentiableOn.smul _ (differentiableOn_const _)
    refine (differentiableOn_id.sub (differentiableOn_const w)).inv ?_
    intro z hz
    apply sub_ne_zero.mpr
    exact fun e => hw.2 (e ▸ hz)
  have hz := circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
    hf0.continuousOn (fun z hz => hf0.differentiableAt
      (mem_of_superset (isOpen_ball.mem_nhds hz.1) ball_subset_closedBall))
  rw [difference (hr.trans hle) (hf.continuousOn.mono hR) h₂.ne,
      difference hr (hf.continuousOn.mono hr') h₁.ne', hu.circleIntegral_sub_inv_smul hw.1,
      hz,sub_zero] at h
  rw [arc_eq,arc_eq,←smul_sub,←h,sub_sub_cancel,inv_smul_smul₀ two_pi_I_ne_zero]
end Annulus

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
variable {R s : ℝ}
namespace Annulus

open Lens

def chart (r s : ℝ) := ball (0:ℂ) (r+s) ∩ (closedBall 0 (r-s))ᶜ
theorem in_chart (r s : ℝ) (z : ℂ) : z ∈ chart r s ↔ ‖z‖ < r+s ∧ r-s < ‖z‖ := by
  simp [chart]

def control (r s : ℝ) := (r+2*s) * 8 / s

theorem control_pos (hs : 0 < s) (hr : 2*s < r) : 0 < control r s := by
  have : 0 < r := by linarith
  unfold control
  positivity

theorem radii (hs : 0 < s) (hr : 2*s < r) (n : ℕ) :
    0 < r - cut s n ∧ 0 < r + cut s n ∧ r + cut s n ≤ r + 2*s := by
  have h : radius s n ≤ 2*s := by
    unfold radius
    linarith [div_le_self hs.le (one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 2))]
  rw [contraction] at h
  have h1 := step_pos hs n
  have h2 := cut_pos hs n
  constructor <;> [linarith; constructor <;> linarith]

theorem split (hs : 0 < s) (hr : 2*s < r) (n : ℕ) (f : ℂ → D)
    (hf : Small (chart r (radius s n)) f (ε (control r s) n)) :
    ∃ a b : ℂ → D, Small (ball 0 (r + radius s (n+1))) a (δ n / 2) ∧
      Small ((closedBall 0 (r - radius s (n+1)))ᶜ) b (δ n / 2) ∧
      ∀ z ∈ chart r (radius s (n+1)), f z = a z - b z := by
  let u := cut s n
  let t := radius s (n+1)
  have hu : 0 < u := cut_pos hs n
  have hd := step_pos hs n
  have hup : t + step s n = u := rfl
  have hx : u < radius s n := (lt_add_of_pos_right _ hd).trans_eq (contraction s n).symm
  obtain ⟨ha,hb,hc⟩ := radii hs hr n
  change 0 < r-u at ha
  change 0 < r+u at hb
  change r+u ≤ r + 2*s at hc
  have hh : closedBall (0:ℂ) (r+u) \ ball 0 (r-u) ⊆ chart r (radius s n) := by
    intro z hz
    simp at hz
    rw [in_chart]
    constructor <;> linarith
  have hF : DifferentiableOn ℂ f (closedBall 0 (r+u) \ ball 0 (r-u)) :=
    fun z hz => (hf _ (hh hz)).1.differentiableWithinAt
  have haux {a : ℝ} (h₁ : r-u ≤ a) (h₂ : a ≤ r+u) (W : Set ℂ)
      (hw : ∀ w ∈ W, ∀ θ : ℝ, step s n ≤ ‖circleMap 0 a θ - w‖) :
      Small W (arc 0 (2*π) a f) (δ n / 2) := by
    have h₀ : 0 < a := ha.trans_le h₁
    have hθ (θ : ℝ) : circleMap 0 a θ ∈ closedBall (0:ℂ) (r+u) \ ball 0 (r-u) := by
      simp [norm_circleMap_zero,abs_of_pos h₀,h₂,h₁]
    have hct : ContinuousOn (fun θ => f (circleMap 0 a θ)) (Icc 0 (2*π)) :=
      hF.continuousOn.comp (continuous_circleMap _ _).continuousOn (fun θ _ => hθ θ)
    have hM (θ : ℝ) (_ : θ ∈ Icc 0 (2*π)) := (hf _ (hh (hθ θ))).2
    have hK := control_pos hs hr
    intro z hz
    have ht : a / step s n ≤ control r s * 2^n / 2 := by
      rw [div_le_iff₀ hd]
      calc
        _ ≤ _ := h₂.trans hc
        _ = _ := by unfold control step; field_simp; ring
    have hg (θ : ℝ) (_ : θ ∈ Icc 0 (2*π)) := hw z hz θ
    have hn := (εpos hK n).le
    exact ⟨arc_diff (by positivity) h₀.le hd hct hM hg,
      (arc_bound (by positivity) (by simp) h₀.le hd hn hM hg).trans
        ((mul_le_mul_of_nonneg_right ht hn).trans_eq (by
          rw [div_mul_eq_mul_div, shrink hK n]))⟩
  refine ⟨_,_,haux (a:=r+u) (by linarith) le_rfl _ ?_,
    haux (a:=r-u) le_rfl (by linarith) _ ?_,?_⟩
  · intro z hz θ
    change z ∈ ball 0 (r+t) at hz
    rw [mem_ball,dist_zero_right] at hz
    have h := norm_sub_norm_le (circleMap 0 (r+u) θ) z
    rw [norm_circleMap_zero,abs_of_pos hb] at h
    linarith
  · intro z hz θ
    change z ∉ closedBall 0 (r-t) at hz
    rw [mem_closedBall,dist_zero_right,not_le] at hz
    have h := norm_sub_norm_le z (circleMap 0 (r-u) θ)
    rw [norm_circleMap_zero,abs_of_pos ha,norm_sub_rev] at h
    linarith
  intro z hz
  change z ∈ chart r t at hz
  rw [in_chart] at hz
  exact cauchy_two ha hF (by linarith) (by linarith)
end Annulus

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
variable {R s : ℝ}
namespace Annulus

open Lens

def band (d : ℝ) := ball (0:ℂ) d ∩ (closedBall 0 d⁻¹)ᶜ

theorem in_band (d : ℝ) (w : ℂ) : w ∈ band d ↔ ‖w‖ < d ∧ d⁻¹ < ‖w‖ := by
  simp [band]

theorem flip {d : ℝ} (hd : 0 < d) {w : ℂ} (hw : w ∈ band d) :
    w⁻¹ ∈ band d ∧ w ≠ 0 := by
  rw [in_band] at hw ⊢
  have h : 0 < ‖w‖ := (inv_pos.mpr hd).trans hw.2
  rw [norm_inv,inv_lt_comm₀ h hd]
  exact ⟨⟨hw.2, inv_strictAnti₀ h hw.1⟩,norm_pos_iff.mp h⟩

theorem band_mono {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : band a ⊆ band b :=
  inter_subset_inter (ball_subset_ball h)
    (compl_subset_compl.mpr (closedBall_subset_closedBall (by simpa using one_div_le_one_div_of_le ha h)))

theorem overlap (hs : 0 < s) (hr : 1 < r-s) :
    band (r+s) ∩ (closedBall 0 (r-s))ᶜ = chart r s := by
  have h : 1 < r+s := by linarith
  have hu := inv_lt_one_of_one_lt₀ h
  ext z
  rw [mem_inter_iff,in_band,in_chart]
  simp only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le]
  constructor
  · exact fun H => ⟨H.1.1,H.2⟩
  · exact fun H => ⟨⟨H.1,hu.trans (hr.trans H.2)⟩,H.2⟩

theorem rbound (hs : 0 < s) (hr : 1 < r-2*s) (n : ℕ) :
    0 < radius s n ∧ 1 < r-radius s n := by
  unfold radius
  exact ⟨by positivity,by
    linarith [div_le_self hs.le (one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 2))]⟩

theorem sym_split (hs : 0 < s) (hr : 1 < r-2*s) (n : ℕ) (f : ℂ → D)
    (hf : Small (band (r + radius s n) ∩ (closedBall 0 (r-radius s n))ᶜ)
       f (ε (control r s) n)) :
    ∃ a b : ℂ → D, Small (band (r + radius s (n+1))) a (δ n) ∧
      Small ((closedBall 0 (r - radius s (n+1)))ᶜ) b (δ n) ∧
      (∀ x ∈ band (r + radius s (n+1)), ∀ y ∈ band (r + radius s (n+1)), y = x⁻¹ → a x = a y) ∧
      ∀ z ∈ band (r + radius s (n+1)) ∩ (closedBall 0 (r - radius s (n+1)))ᶜ,
        f z = a z - b z := by
  rw [overlap (rbound hs hr n).1 (rbound hs hr n).2] at hf
  obtain ⟨a,b,ha,hb,h⟩ := split hs (by linarith) n f hf
  let t := radius s (n+1)
  obtain ⟨hu,hv⟩ : 0 < t ∧ 1 < r-t := rbound hs hr _
  have hw : 1 < r+t := by linarith
  have hh (z : ℂ) (hz : z ≠ 0) (he : z⁻¹ ∈ ball (0:ℂ) (r+t)) :
      DifferentiableAt ℂ (fun w : ℂ => a w⁻¹) z ∧ ‖a z⁻¹‖ ≤ δ n / 2 :=
    ⟨(ha _ he).1.comp z (differentiableAt_inv hz), (ha _ he).2⟩
  refine ⟨fun z => a z + a z⁻¹,fun z => b z + a z⁻¹,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨he,hz'⟩ := flip (zero_lt_one.trans hw) hz
    obtain ⟨hd,hm⟩ := hh z hz' he.1
    exact ⟨(ha z hz.1).1.add hd,(norm_add_le _ _).trans (by linarith [(ha z hz.1).2])⟩
  · intro z hz
    have hz' : 1 < ‖z‖ := hv.trans (by simpa using hz)
    obtain ⟨hd,hm⟩ := hh z (norm_pos_iff.mp (zero_lt_one.trans hz')) (by
      rw [mem_ball,dist_zero_right,norm_inv]
      exact (inv_lt_one_of_one_lt₀ hz').trans hw)
    exact ⟨(hb z hz).1.add hd,(norm_add_le _ _).trans (by linarith [(hb z hz).2])⟩
  · rintro x _ y _ rfl
    simp [add_comm]
  · intro z hz
    simp only [add_sub_add_right_eq_sub]
    exact h _ ⟨hz.1.1,hz.2⟩
end Annulus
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
variable {R s : ℝ}
namespace Annulus

open Lens

def pair (D : Type u) [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
    (r s : ℝ) (hs : 0 < s) (hr : 1 < r-2*s) : Pair D where
  L n := band (r + radius s n)
  R n := (closedBall 0 (r - radius s n))ᶜ
  left n := band_mono (by linarith [(rbound hs hr (n+1)).1]) (by
    have h := step_pos hs n
    rw [contraction s n,cut]
    linarith)
  right n := compl_subset_compl.mpr (closedBall_subset_closedBall (by
    have h := step_pos hs n
    rw [contraction s n,cut]
    linarith))
  K := control r s
  positive := control_pos hs (by linarith)
  link x y := y = x⁻¹
  split := sym_split hs hr

theorem small_factor (hs : 0 < s) (hr : 1 < r-2*s) (H : ℂ → D)
    (hH : Small (chart r (2*s)) (fun z => H z-1) (ε (control r s) 0)) :
    ∃ A B : ℂ → D, FrameOn (band (r+s)) A ∧ FrameOn (closedBall 0 (r-s))ᶜ B ∧
      (∀ z ∈ band (r+s), A z = A z⁻¹) ∧
      ∀ z ∈ chart r s, H z * B z = A z := by
  let P := pair D r s hs hr
  have h (n : ℕ) : s ≤ radius s n := le_add_of_nonneg_right (by positivity)
  have hl (n : ℕ) : band (r+s) ⊆ P.L n :=
    band_mono (by linarith) (add_le_add_left (h n) r)
  have hb (n : ℕ) : (closedBall (0:ℂ) (r-s))ᶜ ⊆ P.R n :=
    compl_subset_compl.mpr (closedBall_subset_closedBall (by linarith [h n] :
      r-radius s n ≤ r-s))
  have hf : Small (P.L 0 ∩ P.R 0) (fun z => H z-1) (ε P.K 0) := by
    change Small (band (r+radius s 0) ∩ (closedBall 0 (r-radius s 0))ᶜ) _ _
    rw [show radius s 0 = 2*s from by simp [radius,two_mul] ]
    rw [overlap (by positivity) hr]
    exact hH
  obtain ⟨A,B,hA,hB,h₁,h₂⟩ := P.factor (V := band (r+s)) (isOpen_ball.inter isClosed_closedBall.isOpen_compl)
      isClosed_closedBall.isOpen_compl hl hb H hf
  rw [overlap (r:=r) hs (by linarith)] at h₂
  exact ⟨A,B,hA,hB,fun z hz => h₁ z hz z⁻¹ (flip (by linarith) hz).1 rfl,h₂⟩
end Annulus
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Annulus.small_factor
