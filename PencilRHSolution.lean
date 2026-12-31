import PencilRHJumpFrames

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

def Controlled (F : ℂ → D) : Prop :=
   ∃ C : ℝ, ∃ n : ℕ, 0 ≤ C ∧ ∀ z, ‖F z‖ ≤ C*(1+‖z‖)^n

theorem Controlled.const (x : D) : Controlled (fun _ => x) :=
  ⟨‖x‖,0,norm_nonneg _,by simp⟩

theorem Controlled.add (hf : Controlled F) (hg : Controlled G) :
    Controlled (fun z => F z + G z) := by
  obtain ⟨A,n,hA,hn⟩ := hf
  obtain ⟨B,m,hB,hm⟩ := hg
  refine ⟨A+B,n+m,by positivity,fun z => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((hn z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Nat.le_add_right n m)) hA))
    ((hm z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Nat.le_add_left m n)) hB)))

theorem Controlled.mul (hf : Controlled F) (hg : Controlled G) :
    Controlled (fun z => F z * G z) := by
  obtain ⟨A,n,hA,hn⟩ := hf
  obtain ⟨B,m,hB,hm⟩ := hg
  refine ⟨A*B,n+m,by positivity,fun z => ?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact (norm_mul_le _ _).trans (mul_le_mul (hn z) (hm z) (norm_nonneg _) (by positivity))

theorem Controlled.le_norm {E : Type v} [NormedRing E] {H : ℂ → E} (hf : Controlled F)
    (h : ∀ z, ‖H z‖ ≤ ‖F z‖) : Controlled H := by
  obtain ⟨A,n,hA,hn⟩ := hf
  exact ⟨A,n,hA,fun z => (h z).trans (hn z)⟩

theorem combine_bound (S : Set ℂ) [DecidablePred (· ∈ S)] (hF : ∀ z ∈ S,
      ‖F z‖ ≤ (U.size+V.size) * (2+‖z‖) * 2 * 2)
    (W : Cycle D) (B : ℂ → D) (hB : ∃ C : ℝ, ∃ n : ℕ, 0 ≤ C ∧ ∀ z ∉ S,
      ‖B z‖ ≤ C*(1+‖z‖)^n) :
    Controlled (S.piecewise F (fun z => exterior V W z * B z)) := by
  obtain ⟨C,n,hC,hb⟩ := hB
  have hu := U.nonneg
  have hv := V.nonneg
  have hw := W.nonneg
  refine ⟨(U.size+V.size)*8+(1+‖V.T‖)*W.size*2*C,n+1,by positivity,fun z => ?_⟩
  have hh : 2+‖z‖ ≤ 2*(1+‖z‖) := by linarith [norm_nonneg z]
  rw [add_mul]
  by_cases hz : z ∈ S
  · rw [piecewise_eq_of_mem _ _ _ hz]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply (hF z hz).trans
    calc
      _ ≤ (U.size+V.size)*8*(1+‖z‖) := by nlinarith [mul_le_mul_of_nonneg_left hh (add_nonneg hu hv)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀
          (le_add_of_nonneg_right (norm_nonneg z)) (Nat.succ_ne_zero _)) (by positivity)
  · simp only [piecewise,hz,if_false]
    apply le_add_of_nonneg_of_le (by positivity)
    have he := (ext_bound V W z).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hh hw) (by positivity))
    exact (norm_mul_le _ _).trans ((mul_le_mul he (hb _ hz) (norm_nonneg _)
      (by positivity)).trans_eq (by rw [pow_succ];ring))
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

open Joukowski

theorem construct (h : W.T = U.T * V.T) :
    ∃ H : ℂ → D, Controlled H ∧ IsUnit (H 0) ∧
      ∀ z : ℂ, z ≠ I → z ≠ -I → Jump U V H z := by
  obtain ⟨t,ht,ht',F,hF⟩ := bridge U V
  have hi (z : ℂ) (hz : ‖lift z‖ < 1+t/4) :
      Jump U V F z ∧ IsUnit (F z) ∧ ‖F z‖ ≤ (U.size+V.size) * (2+‖z‖) * 2 :=
    hF z (by simpa only [project] using near_segment ht (big z) hz)
  let G := exterior V W
  have hH (z : ℂ) (hz : 1 < ‖lift z‖) (hz' : ‖lift z‖ < 1+t/4) :
      DifferentiableAt ℂ (transition F G) z ∧ IsUnit (transition F G z) := by
    have hh : ∀ᶠ w in 𝓝 z, IsUnit (F w) :=
      ((upper_open (show 1 ≤ 1+t/4 from by linarith)).eventually_mem hz').mono
        fun w hw => (hi w hw).2.1
    have hp : z ≠ I := by
      intro e
      rw [e,on_segment (by simp) (by simp)] at hz
      exact lt_irrefl _ hz
    have hm : z ≠ -I := by
      intro e
      rw [e,on_segment (by simp) (by simp)] at hz
      exact lt_irrefl _ hz
    exact ⟨(hi z hz').1.transition_diff (exterior_jump h hz) hh hp hm,
      hh.self_of_nhds.ringInverse.mul (ext_unit V W z)⟩
  obtain ⟨a,b,ha,hb,hb',A,B,hA,hB,hB',hAB⟩ := Joukowski.factor ht (transition F G) hH
  let S := {z : ℂ | ‖lift z‖ < b}
  let H := S.piecewise (fun z => F z * A z) (fun z => exterior V W z * B z)
  have he (z : ℂ) (hz : z ∈ S) : H z = F z * A z := piecewise_eq_of_mem _ _ _ hz
  have he' (z : ℂ) (hz : a < ‖lift z‖) : H z = G z * B z := by
    by_cases hu : z ∈ S
    · have hh := hi z (lt_trans hu hb')
      rw [he z hu,←hAB z hz hu,transition,←mul_assoc,←mul_assoc,
        Ring.mul_inverse_cancel _ hh.2.1,one_mul]
    · simp [H,hu,G]
  refine ⟨H,?_,?_,fun z hz hz' => ?_⟩
  · refine combine_bound (U:=U) (V:=V) S ?_ W B ?_
    · intro z hz
      exact (norm_mul_le _ _).trans (mul_le_mul (hi z (lt_trans hz hb')).2.2
        (hA z hz).2.1 (norm_nonneg _) (by
          have := U.nonneg
          have := V.nonneg
          positivity))
    · obtain ⟨C,n,hC,hn⟩ := hB'
      exact ⟨C,n,hC,fun z hz => hn _ (hb.trans_le (not_lt.mp hz))⟩
  · have hz : (0:ℂ) ∈ S := by
      change ‖Joukowski.lift 0‖ < b
      rw [on_segment (by simp) (by simp)]
      exact ha.trans hb
    rw [he 0 hz]
    exact (hi _ (lt_trans hz hb')).2.1.mul (hA 0 hz).1
  by_cases hu : z ∈ S
  · have hs : IsOpen S := upper_open (ha.trans hb).le
    exact ((hi z (lt_trans hu hb')).1.mul ((hA _ hu).2.2 hz hz')).congr
      ((hs.eventually_mem hu).mono he)
  · have hv := hb.trans_le (not_lt.mp hu)
    exact ((exterior_jump h (ha.trans hv)).mul (hB _ hv)).congr
      (((lower_open ha.le).eventually_mem hv).mono he')

theorem solution (h : W.T = U.T * V.T) :
    ∃ H : ℂ → D, Controlled H ∧ H 0 = 1 ∧
      ∀ z : ℂ, z ≠ I → z ≠ -I → Jump U V H z := by
  obtain ⟨H,hH,hi,hj⟩ := construct h
  exact ⟨_,hH.mul (Controlled.const (Ring.inverse (H 0))),Ring.mul_inverse_cancel _ hi,
    fun z hz hz' => (hj z hz hz').mul (differentiableAt_const _)⟩
end Slit
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Slit.solution
