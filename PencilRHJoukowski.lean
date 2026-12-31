import PencilRHAnnulus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Polynomial.Basic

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
namespace Joukowski
variable {z : ℂ}

def J (w : ℂ) := I * (w+w⁻¹) / 2

theorem reflect (w : ℂ) : J w⁻¹ = J w := by simp [J,add_comm]

theorem root_pair (hw : w ≠ 0) (hz : z ≠ 0) (he : J z = J w) : z = w ∨ z = w⁻¹ := by
  have hh : z + z⁻¹ = w + w⁻¹ :=
    mul_left_cancel₀ I_ne_zero ((div_left_inj' (by norm_num : (2:ℂ) ≠ 0)).mp he)
  have h : (z-w)*(z-w⁻¹) = 0 := by
    have h' : (z-w)*(z-w⁻¹) = z * (z + z⁻¹ - (w+w⁻¹)) := by field_simp; ring
    rw [h',hh,sub_self,mul_zero]
  simpa [sub_eq_zero] using mul_eq_zero.mp h

theorem root_exists (z : ℂ) : ∃ w, J w = z ∧ 1 ≤ ‖w‖ := by
  let a := z / I
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (a^2 - 1) (by decide : 0 < 2)
  have hx' : (a+x)*(a-x) = 1 := by
    rw [←sq_sub_sq,hx];ring
  have hnz : a+x ≠ 0 := left_ne_zero_of_mul_eq_one hx'
  have he : J (a+x) = z := by
    rw [J,inv_eq_of_mul_eq_one_right hx',show a+x+(a-x) = 2*a from by ring]
    rw [mul_left_comm,mul_div_cancel₀ _ I_ne_zero]
    ring
  by_cases h : 1 ≤ ‖a+x‖
  · exact ⟨a+x,he,h⟩
  refine ⟨(a+x)⁻¹,(reflect _).trans he,?_⟩
  rw [norm_inv]
  exact (one_lt_inv₀ (norm_pos_iff.mpr hnz)).mpr (not_le.mp h) |>.le

def lift (z : ℂ) := (root_exists z).choose
theorem project (z : ℂ) : J (lift z) = z := (root_exists z).choose_spec.1
theorem big (z : ℂ) : 1 ≤ ‖lift z‖ := (root_exists z).choose_spec.2
theorem nz (z : ℂ) : lift z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (big z))

theorem lift_of_big (hw : 1 < ‖w‖) : lift (J w) = w := by
  rcases root_pair (norm_pos_iff.mp (zero_lt_one.trans hw)) (nz _) (project (J w)) with h|h
  · exact h
  have hp := big (J w)
  rw [h,norm_inv] at hp
  exact (not_le.mpr (inv_lt_one_of_one_lt₀ hw) hp).elim

theorem strict (hw : w ≠ 0) : HasStrictDerivAt J (I*(1 + -(w^2)⁻¹)/2) w :=
  (((hasStrictDerivAt_id w).add (hasStrictDerivAt_inv hw)).const_mul I).div_const 2

theorem regular (h : J w ≠ I) (h' : J w ≠ -I) : I*(1 + -(w^2)⁻¹)/2 ≠ 0 := by
  apply div_ne_zero _ (by norm_num)
  apply mul_ne_zero I_ne_zero
  intro he
  have hh : w^2 = 1 := inv_eq_one.mp (by linear_combination -he)
  rcases sq_eq_one_iff.mp hh with hw|hw
  · exact h (by rw [hw];simp [J];ring)
  · exact h' (by rw [hw];simp [J];ring)
end Joukowski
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
namespace Joukowski
variable {z : ℂ}

def ellipse (z : ℂ) := ‖z+I‖ + ‖z-I‖

theorem ellipse_proj (hw : w ≠ 0) :
    ellipse (J w) = ‖w‖ + ‖w‖⁻¹ := by
  have h₁ : J w + I = I * (w+1)^2 / (2*w) := by unfold J; field_simp; ring
  have h₂ : J w - I = I * (w-1)^2 / (2*w) := by unfold J; field_simp; ring
  rw [ellipse,h₁,h₂,norm_div,norm_div,norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,
    norm_I,one_mul,one_mul,Complex.norm_two,←add_div,sq,sq,parallelogram_law_with_norm ℂ,
    norm_one]
  have hh := norm_ne_zero_iff.mpr hw
  field_simp
  ring

theorem ellipse_eq (z : ℂ) : ellipse z = ‖lift z‖ + ‖lift z‖⁻¹ := by
  simpa only [project] using ellipse_proj (nz z)

theorem increase {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) : a+a⁻¹ < b+b⁻¹ := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hb' := ha'.trans hab
  have hm : 1 < a*b := (ha.trans_lt hab).trans_le (le_mul_of_one_le_left hb'.le ha)
  have hp := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hm)
  field_simp
  rw [div_lt_div_iff₀ ha' hb']
  nlinarith

theorem small_iff (hr : 1 ≤ r) (z : ℂ) :
    ‖lift z‖ < r ↔ ellipse z < r + r⁻¹ := by
  rw [ellipse_eq]
  refine ⟨increase (big z),fun h => ?_⟩
  by_contra! he
  rcases he.eq_or_lt with he|he
  · rw [he] at h;exact lt_irrefl _ h
  exact lt_asymm h (increase hr he)

theorem large_iff (hr : 1 ≤ r) (z : ℂ) :
    r < ‖lift z‖ ↔ r+r⁻¹ < ellipse z := by
  rw [ellipse_eq]
  refine ⟨increase hr,fun h => ?_⟩
  by_contra! he
  rcases he.eq_or_lt with he|he
  · rw [he] at h;exact lt_irrefl _ h
  exact lt_asymm h (increase (big z) he)

theorem upper_open (hr : 1 ≤ r) : IsOpen {z | ‖lift z‖ < r} := by
  simp only [small_iff hr]
  exact isOpen_lt (by unfold ellipse;fun_prop) continuous_const

theorem lower_open (hr : 1 ≤ r) : IsOpen {z | r < ‖lift z‖} := by
  simp only [large_iff hr]
  exact isOpen_lt continuous_const (by unfold ellipse;fun_prop)

theorem lift_size (z : ℂ) : ‖z‖ ≤ ‖lift z‖ ∧ ‖lift z‖ ≤ 2*‖z‖ + 1 := by
  have h : 2*‖z‖ = ‖lift z + (lift z)⁻¹‖ := by
    have he := congrArg norm (project z)
    rw [J,norm_div,norm_mul,norm_I,Complex.norm_two] at he
    linarith
  have h₁ := norm_add_le (lift z) (lift z)⁻¹
  have h₂ := norm_sub_norm_le (lift z) (-(lift z)⁻¹)
  rw [norm_neg,norm_inv,sub_neg_eq_add] at h₂
  rw [norm_inv] at h₁
  have hu := inv_le_one_of_one_le₀ (big z)
  constructor <;> linarith [big z]
end Joukowski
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
namespace Joukowski
variable {z : ℂ}

theorem width (hw : 1 ≤ ‖w‖) : |(J w).re| ≤ ‖w‖-1 := by
  have hp : 0 < ‖w‖ := zero_lt_one.trans_le hw
  have hw' := norm_pos_iff.mp hp
  have he : ‖w‖ * ‖(starRingEnd ℂ) w - w⁻¹‖ = ‖w‖^2-1 := by
    rw [←norm_mul,mul_sub,mul_inv_cancel₀ hw',mul_conj,←ofReal_one,←ofReal_sub,
      norm_real,Real.norm_eq_abs,normSq_eq_norm_sq,abs_of_nonneg (by nlinarith)]
  have h : ‖(starRingEnd ℂ) w - w⁻¹‖ ≤ 2*(‖w‖-1) := by
    apply le_of_mul_le_mul_left _ hp
    rw [he]
    nlinarith [sq_nonneg (‖w‖-1)]
  have h' : (J w).re = ((starRingEnd ℂ) w - w⁻¹).im / 2 := by
    simp [J]
    ring
  rw [h',abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_im_le_norm ((starRingEnd ℂ) w - w⁻¹)]

theorem near_segment {s : ℝ} (hs : 0 < s) (hw : 1 ≤ ‖w‖) (hw' : ‖w‖ < 1+s/4) :
    J w ∈ Lens.top s s ∪ Lens.bot s s := by
  by_cases h : s/2 < (J w).im
  · exact Or.inl (Or.inr h)
  by_cases h' : (J w).im < -s/2
  · exact Or.inr (Or.inr h')
  have hn : ‖J w‖ ≤ |(J w).re| + |(J w).im| := by
    simpa using norm_add_le ((J w).re : ℂ) ((J w).im * I)
  have hi : |(J w).im| ≤ s/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  exact Or.inl (Or.inl (by rw [mem_ball,dist_zero_right];linarith [width hw]))

theorem on_segment (hz : z.re = 0) (hz' : |z.im| ≤ 1) : ‖lift z‖ = 1 := by
  have h : z = z.im * I := by apply Complex.ext <;> simp [hz]
  have h₁ : z+I = ((z.im+1:ℝ):ℂ)*I := by push_cast; rw [add_mul,one_mul,←h]
  have h₂ : z-I = ((z.im-1:ℝ):ℂ)*I := by push_cast; rw [sub_mul,one_mul,←h]
  have hh : ellipse z = 2 := by
    obtain ⟨ha,hb⟩ := abs_le.mp hz'
    rw [ellipse,h₁,h₂,norm_mul,norm_mul,norm_I,mul_one,mul_one,norm_real,norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith),abs_of_nonpos (by linarith)]
    ring
  exact le_antisymm (not_lt.mp (fun h => by
    have hh' := (large_iff (r:=1) le_rfl z).mp h
    rw [hh] at hh';norm_num at hh')) (big z)
end Joukowski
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
namespace Joukowski
variable {z : ℂ}

theorem outside_diff (hz : 1 < ‖lift z‖) : DifferentiableAt ℂ lift z := by
  have hh : J (lift z) ≠ I := by
    rw [project]
    intro he
    have h : ‖lift I‖ = 1 := on_segment (by simp) (by simp)
    rw [he,h] at hz
    exact lt_irrefl _ hz
  have hh' : J (lift z) ≠ -I := by
    rw [project]
    intro he
    have h : ‖lift (-I)‖ = 1 := on_segment (by simp) (by simp)
    rw [he,h] at hz
    exact lt_irrefl _ hz
  have hh'' : ∀ᶠ w in 𝓝 (lift z), lift (J w) = w :=
    ((continuous_norm.continuousAt).eventually (lt_mem_nhds hz)).mono
      (fun _ h => lift_of_big h)
  simpa only [project] using
    ((strict (nz z)).to_local_left_inverse (regular hh hh') hh'').hasDerivAt.differentiableAt

theorem in_band (hr : 1 < r) (hz : ‖lift z‖ < r) : lift z ∈ Annulus.band r :=
  (Annulus.in_band _ _).mpr ⟨hz,(inv_lt_one_of_one_lt₀ hr).trans_le (big _)⟩

theorem inside_diff (hr : 1 < r) (h : z ≠ I) (h' : z ≠ -I) (hz : ‖lift z‖ < r)
    (hf : FrameOn (Annulus.band r) f) (hf' : ∀ w ∈ Annulus.band r, f w = f w⁻¹) :
    DifferentiableAt ℂ (fun z => f (lift z)) z := by
  have H := strict (nz z)
  have H' := regular (w:=lift z) (by rwa [project]) (by rwa [project])
  let g := H.localInverse J _ _ H'
  have hg : g z = lift z := by
    simpa only [project] using (H.hasStrictFDerivAt_equiv H').localInverse_apply_image
  have hd : DifferentiableAt ℂ g z := by
    simpa only [project] using (H.to_localInverse H').hasDerivAt.differentiableAt
  have hi : ∀ᶠ x in 𝓝 z, J (g x) = x := by
    simpa only [project] using (H.hasStrictFDerivAt_equiv H').eventually_right_inverse
  have ho : IsOpen (Annulus.band r) := isOpen_ball.inter isClosed_closedBall.isOpen_compl
  have hm : g z ∈ Annulus.band r := hg ▸ in_band hr hz
  have he : (fun x => f (lift x)) =ᶠ[𝓝 z] f ∘ g := by
    filter_upwards [hi,hd.continuousAt.eventually (ho.eventually_mem hm)] with x hx hx'
    have hg₀ := (Annulus.flip (zero_lt_one.trans hr) hx').2
    rcases root_pair hg₀ (nz _) ((project x).trans hx.symm) with h|h
    · exact congrArg f h
    · exact (congrArg f h).trans (hf' _ hx').symm
  exact ((hf _ hm).1.comp z hd).congr_of_eventuallyEq he
end Joukowski
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Joukowski.inside_diff
