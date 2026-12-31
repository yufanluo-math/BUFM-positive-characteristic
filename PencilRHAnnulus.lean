import PencilRHAnnSmall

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

def residue (r : ℝ) (f : ℂ → D) : D := (2 * π * I)⁻¹ • (∮ z in C(0,r), f z)

theorem telescope (hr : 0 < r) (hf : ContinuousOn f (sphere 0 r))
    (hw : ‖w‖ ≠ r) :
    arc 0 (2*π) r (fun z => z • f z) w = residue r f + w • arc 0 (2*π) r f w := by
  have hh (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : z-w ≠ 0 := by
    apply sub_ne_zero.mpr
    rintro rfl
    exact hw (by simpa using hz)
  have hc : ContinuousOn (fun z : ℂ => (z-w)⁻¹) (sphere 0 r) :=
    (continuous_id.sub continuous_const).continuousOn.inv₀ hh
  have hc' : ContinuousOn (fun z : ℂ => w • ((z-w)⁻¹ • f z)) (sphere 0 r) :=
    continuousOn_const.smul (hc.smul hf)
  rw [arc_eq,arc_eq,residue,smul_comm w,←smul_add,
    ←circleIntegral.integral_smul w,←circleIntegral.integral_add (hf.circleIntegrable hr.le)
      (hc'.circleIntegrable hr.le)]
  apply congrArg ((2 * π * I)⁻¹ • ·)
  apply circleIntegral.integral_congr hr.le
  intro z hz
  dsimp only
  rw [smul_smul,smul_smul,show (z-w)⁻¹ * z = 1 + w * (z-w)⁻¹ from by
    have h := hh z hz
    field_simp,add_smul,one_smul]

theorem telescope_left (hr : 0 < r) (hf : ContinuousOn f (sphere 0 r))
    (hw : ‖w‖ ≠ r) :
    arc 0 (2*π) r f w = residue r (fun z => z⁻¹ • f z) +
        w • arc 0 (2*π) r (fun z => z⁻¹ • f z) w := by
  have hh (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : z ≠ 0 :=
    norm_pos_iff.mp (by simp only [mem_sphere,dist_zero_right] at hz; exact hr.trans_eq hz.symm)
  have hc : ContinuousOn (fun z : ℂ => z⁻¹ • f z) (sphere 0 r) :=
    (continuousOn_id.inv₀ hh).smul hf
  rw [←telescope hr hc hw,arc_eq,arc_eq]
  apply congrArg ((2 * π * I)⁻¹ • ·)
  apply circleIntegral.integral_congr hr.le
  intro z hz
  simp [smul_inv_smul₀ (hh z hz)]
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

inductive Laurent : (ℂ → D) → Prop where
  | const (x : D) : Laurent (fun _ => x)
  | add {f g : ℂ → D} : Laurent f → Laurent g → Laurent (fun z => f z + g z)
  | sub {f g : ℂ → D} : Laurent f → Laurent g → Laurent (fun z => f z - g z)
  | inc {f : ℂ → D} : Laurent f → Laurent (fun z => z • f z)
  | dec {f : ℂ → D} : Laurent f → Laurent (fun z => z⁻¹ • f z)

theorem Laurent.diff (hf : Laurent f) (hw : w ≠ 0) : DifferentiableAt ℂ f w := by
  induction hf with
  | const => exact differentiableAt_const _
  | add _ _ H J => exact H.add J
  | sub _ _ H J => exact H.sub J
  | inc _ H => exact differentiableAt_id.smul H
  | dec _ H => exact (differentiableAt_inv hw).smul H

def Growth (r : ℝ) (f : ℂ → D) :=
  ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ z : ℂ, r < ‖z‖ → ‖f z‖ ≤ C * ‖z‖^n

theorem Growth.join {F g : ℂ → D} (hf : Growth r f) (hg : Growth r g)
    (hr : 1 ≤ r) (h : ∀ z, ‖F z‖ ≤ ‖f z‖ + ‖g z‖) : Growth r F := by
  obtain ⟨C,n,hC,hn⟩ := hf
  obtain ⟨E,m,hE,hm⟩ := hg
  refine ⟨C+E,n+m,by positivity,fun z hz => ?_⟩
  rw [add_mul]
  exact (h z).trans (add_le_add
    ((hn z hz).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (hr.trans hz.le) (Nat.le_add_right n m)) hC))
    ((hm z hz).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (hr.trans hz.le) (Nat.le_add_left m n)) hE)))

theorem Laurent.growth (hf : Laurent f) (hr : 1 ≤ r) : Growth r f := by
  induction hf with
  | const x => exact ⟨‖x‖,0,norm_nonneg _,by simp⟩
  | add _ _ H J => exact H.join J hr (fun _ => norm_add_le _ _)
  | sub _ _ H J => exact H.join J hr (fun _ => norm_sub_le _ _)
  | inc _ H =>
    obtain ⟨C,n,hC,hn⟩ := H
    refine ⟨C,n+1,hC,fun z hz => ?_⟩
    rw [norm_smul,pow_succ,←mul_assoc,mul_comm _ ‖z‖]
    exact mul_le_mul_of_nonneg_left (hn z hz) (norm_nonneg _)
  | dec _ H =>
    obtain ⟨C,n,hC,hn⟩ := H
    refine ⟨C,n,hC,fun z hz => ?_⟩
    rw [norm_smul,norm_inv]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_lt_one_of_one_lt₀
      (hr.trans_lt hz)).le).trans (hn z hz)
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

theorem outer_approx (hr : 0 < r) (hb : 0 < b) (hb' : b < r) (n : ℕ)
    (hf : ContinuousOn f (sphere 0 r)) (hM : 0 ≤ M)
    (h : ∀ z ∈ sphere 0 r, ‖f z‖ ≤ M) :
    ∃ P : ℂ → D, Laurent P ∧ ∀ w : ℂ, ‖w‖ ≤ b →
      ‖arc 0 (2*π) r f w - P w‖ ≤ r / (r-b) * M * (b/r)^n := by
  induction n generalizing f M with
  | zero =>
    refine ⟨_,Laurent.const 0,fun w hw => ?_⟩
    rw [sub_zero,pow_zero,mul_one]
    exact arc_bound (by positivity) (by simp) hr.le (sub_pos.mpr hb') hM
      (fun t _ => h _ (circleMap_mem_sphere _ hr.le t))
      (fun t _ => (sub_le_sub_left hw _).trans
        (gap_in hr (by simpa using hw.trans_lt hb') t))
  | succ n ih =>
    let g (z : ℂ) := z⁻¹ • f z
    have hh (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : z ≠ 0 :=
      norm_pos_iff.mp (by simp only [mem_sphere,dist_zero_right] at hz; exact hr.trans_eq hz.symm)
    have hc : ContinuousOn g (sphere 0 r) := (continuousOn_id.inv₀ hh).smul hf
    have hm (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : ‖g z‖ ≤ r⁻¹ * M := by
      rw [show g z = z⁻¹ • f z from rfl,norm_smul,norm_inv,show ‖z‖ = r from by simpa using hz]
      exact mul_le_mul_of_nonneg_left (h z hz) (by positivity)
    obtain ⟨P,hP,hp⟩ := ih hc (by positivity : 0 ≤ r⁻¹*M) hm
    refine ⟨_, (Laurent.const (residue r g)).add hP.inc,fun w hw => ?_⟩
    rw [telescope_left hr hf (hw.trans_lt hb').ne]
    change ‖residue r g + w • arc 0 (2*π) r g w - (residue r g + w • P w)‖ ≤ _
    rw [add_sub_add_left_eq_sub,←smul_sub,norm_smul]
    exact (mul_le_mul hw (hp w hw) (norm_nonneg _) hb.le).trans_eq (by
      rw [pow_succ]
      ring)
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

theorem inner_approx (hr : 0 < r) (ha : r < a) (n : ℕ)
    (hf : ContinuousOn f (sphere 0 r)) (hM : 0 ≤ M)
    (h : ∀ z ∈ sphere 0 r, ‖f z‖ ≤ M) :
    ∃ P : ℂ → D, Laurent P ∧ ∀ w : ℂ, a ≤ ‖w‖ →
      ‖arc 0 (2*π) r f w - P w‖ ≤ r / (a-r) * M * (r/a)^n := by
  have ha' : 0 < a := hr.trans ha
  induction n generalizing f M with
  | zero =>
    refine ⟨_,Laurent.const 0,fun w hw => ?_⟩
    rw [sub_zero,pow_zero,mul_one]
    exact arc_bound (by positivity) (by simp) hr.le (sub_pos.mpr ha) hM
      (fun t _ => h _ (circleMap_mem_sphere _ hr.le t))
      (fun t _ => (sub_le_sub_right hw _).trans (by
        simpa only [norm_sub_rev w,norm_circleMap_zero,abs_of_pos hr] using
          norm_sub_norm_le w (circleMap 0 r t)))
  | succ n ih =>
    let g (z : ℂ) := z • f z
    have hc : ContinuousOn g (sphere 0 r) := continuousOn_id.smul hf
    have hm (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : ‖g z‖ ≤ r * M := by
      rw [show g z = z • f z from rfl,norm_smul,show ‖z‖ = r from by simpa using hz]
      exact mul_le_mul_of_nonneg_left (h z hz) hr.le
    obtain ⟨P,hP,hp⟩ := ih hc (by positivity : 0 ≤ r*M) hm
    refine ⟨_, (hP.sub (Laurent.const (residue r f))).dec,fun w hw => ?_⟩
    have hw' := norm_pos_iff.mp (ha'.trans_le hw)
    have hq : arc 0 (2*π) r f w = w⁻¹ • (arc 0 (2*π) r g w - residue r f) := by
      rw [show arc 0 (2*π) r g w = _ from telescope hr hf (ha.trans_le hw).ne',
        add_sub_cancel_left,inv_smul_smul₀ hw']
    rw [hq,←smul_sub,sub_sub_sub_cancel_right,norm_smul,norm_inv]
    exact (mul_le_mul (inv_anti₀ ha' hw) (hp w hw) (norm_nonneg _) (by positivity)).trans_eq
      (by rw [pow_succ];ring)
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

theorem approximate (hr : 0 < r) (ha : r < a) (hab : a ≤ b) (hb : b < R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R \ ball 0 r)) (hd : 0 < d) :
    ∃ P : ℂ → D, Laurent P ∧
      ∀ z : ℂ, a ≤ ‖z‖ → ‖z‖ ≤ b → ‖f z - P z‖ ≤ d := by
  have hle := ha.trans_le hab
  have hR : sphere (0:ℂ) R ⊆ closedBall 0 R \ ball 0 r := by
    intro z hz
    simp only [mem_sphere,dist_zero_right] at hz
    simp [hz,(hle.trans hb).le]
  have hr' : sphere (0:ℂ) r ⊆ closedBall 0 R \ ball 0 r := by
    intro z hz
    simp only [mem_sphere,dist_zero_right] at hz
    simp [hz,(hle.trans hb).le]
  obtain ⟨C,hc⟩ := ((isCompact_closedBall (0:ℂ) R).diff isOpen_ball).exists_bound_of_continuousOn
    hf.continuousOn
  let T := |C|
  have hT : 0 ≤ T := abs_nonneg _
  have hn (z : ℂ) (hz : z ∈ closedBall 0 R \ ball 0 r) := (hc z hz).trans (le_abs_self C)
  have ha' := hr.trans ha
  have hb' := hr.trans hle
  have hR' := hb'.trans hb
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ b/R)
    ((div_lt_one hR').mpr hb)).const_mul (R / (R-b) * T)
  have hv := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ r/a)
    ((div_lt_one ha').mpr ha)).const_mul (r / (a-r) * T)
  obtain ⟨n,hn'⟩ := ((hu.add hv).eventually (gt_mem_nhds
    (show R/(R-b)*T*0 + r/(a-r)*T*0 < d from by simpa using hd))).exists
  obtain ⟨P,hP,hp⟩ := outer_approx hR' hb' hb n (hf.continuousOn.mono hR) hT
    (fun z hz => hn z (hR hz))
  obtain ⟨Q,hQ,hq⟩ := inner_approx hr ha n (hf.continuousOn.mono hr') hT
    (fun z hz => hn z (hr' hz))
  refine ⟨_,hP.sub hQ,fun z hz hz' => ?_⟩
  rw [cauchy_two hr hf (ha.trans_le hz) (hz'.trans_lt hb),sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add (hp z hz') (hq z hz)).trans hn'.le)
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

/-- Multiplicative Cousin factorization on an annular collar. The inner gauge is
invariant under inversion, the outer gauge is holomorphic of polynomial growth.
The latter need only be invertible on the matching collar. -/
theorem factor (hs : 0 < s) (hr : 1 < r - 3*s) (H : ℂ → D)
    (hH : ∀ z : ℂ, r-3*s ≤ ‖z‖ → ‖z‖ ≤ r+3*s →
        DifferentiableAt ℂ H z ∧ IsUnit (H z)) :
    ∃ A B : ℂ → D, FrameOn (band (r+s)) A ∧
      (∀ z ∈ band (r+s), A z = A z⁻¹) ∧
      (∀ z : ℂ, r-s < ‖z‖ → DifferentiableAt ℂ B z) ∧
      Growth (r-s) B ∧ ∀ z ∈ chart r s, H z * B z = A z := by
  let S := closedBall (0:ℂ) (r+3*s) \ ball 0 (r-3*s)
  let G z := Ring.inverse (H z)
  have hu (z : ℂ) (hz : z ∈ S) : DifferentiableAt ℂ H z ∧ IsUnit (H z) := by
    simp [S] at hz
    exact hH z (by linarith) hz.1
  have hf : DifferentiableOn ℂ G S := fun z hz =>
    ((hu z hz).1.inverse (hu z hz).2).differentiableWithinAt
  have hc : ContinuousOn H S := fun z hz => (hu z hz).1.continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:ℂ) _).diff isOpen_ball).exists_bound_of_continuousOn hc
  let M := |C| + 1
  have hM : 0 < M := by unfold M; positivity
  have hr' : 1 < r-2*s := by linarith
  have hε := εpos (control_pos hs (show 2*s < r from by linarith)) 0
  obtain ⟨P,hP,hp⟩ := approximate (a:=r-2*s) (b:=r+2*s)
    (by linarith : 0 < r-3*s) (by linarith) (by linarith) (by linarith : r+2*s < r+3*s)
    hf (div_pos hε hM)
  have hsmall : Small (chart r (2*s)) (fun z => H z * P z - 1) (ε (control r s) 0) := by
    intro z hz
    rw [in_chart] at hz
    have hz' : z ∈ S := by simp [S]; constructor <;> linarith
    have hz₀ : z ≠ 0 := norm_pos_iff.mp (by linarith)
    obtain ⟨hh,hi⟩ := hu z hz'
    have hM' : ‖H z‖ ≤ M := (hC z hz').trans ((le_abs_self C).trans
      (le_add_of_nonneg_right zero_le_one))
    have he : H z * P z - 1 = H z * (P z - G z) := by
      rw [mul_sub,Ring.mul_inverse_cancel _ hi]
    refine ⟨(hh.mul (hP.diff hz₀)).sub_const _,?_⟩
    dsimp only
    rw [he]
    apply (norm_mul_le _ _).trans
    rw [norm_sub_rev]
    exact (mul_le_mul hM' (hp z hz.2.le hz.1.le) (norm_nonneg _) hM.le).trans_eq
      (mul_div_cancel₀ _ hM.ne')
  obtain ⟨A,B,hA,hB,hf',hb⟩ := small_factor hs hr' (fun z => H z * P z) hsmall
  refine ⟨A,fun z => P z * B z,hA,hf',?_,?_,?_⟩
  · intro z hz
    exact (hP.diff (norm_pos_iff.mp (by linarith))).mul (hB z (by simpa using hz)).1
  · obtain ⟨K,n,hK,hk⟩ := hP.growth (by linarith : 1 ≤ r-s)
    refine ⟨2*K,n,by positivity,fun z hz => ?_⟩
    have ht := (hB z (by simpa using hz)).2.2
    have hbn := norm_sub_norm_le (B z) 1
    rw [norm_one] at hbn
    have hbn' : ‖B z‖ ≤ 2 := by linarith
    exact (norm_mul_le _ _).trans ((mul_le_mul (hk z hz) hbn' (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  · intro z hz
    rw [←mul_assoc]
    exact hb _ hz
end Annulus
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Annulus.factor
