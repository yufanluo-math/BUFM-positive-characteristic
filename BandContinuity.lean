import CoreBatch00667



/-! # Joint continuity of the interpolated frame -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open scoped RealInnerProductSpace
namespace Pair
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Rotation
variable {R k : ℝ} (hR : 0 < R) (hk : |k| ≤ 1)
namespace Band
variable (z : Band E R) (t : ↥disc)

include hR in
theorem step_cont : Continuous fun x : ↥disc × Band E R ↦ x.2.step x.1 := by
  let T := ↥disc × Band E R
  let r : T → ℝ := fun x ↦ ‖x.2.val.2‖
  let t : T → ℝ × ℝ := fun x ↦ (x.2.stop x.1).val
  let u : T → E := fun x ↦ ‖x.2.val.1‖⁻¹ • x.2.val.1
  let v : T → E := fun x ↦ (r x)⁻¹ • x.2.val.2
  have hr : Continuous r := continuous_snd.subtype_val.snd.norm
  have ht : Continuous t := stop_cont.subtype_val
  have hu : Continuous u :=
    (continuous_snd.subtype_val.fst.norm.inv₀ (fun x : T ↦
      (positive x.2.atLevel).ne')).smul continuous_snd.subtype_val.fst
  have hv : Continuous v :=
    (hr.inv₀ (fun x : T ↦ (x.2.nonzero hR).ne')).smul continuous_snd.subtype_val.snd
  have hs : ∀ x, span (r x) (t x) ≠ 0 := fun x ↦ (span_pos _ _).ne'
  have h₁ : Continuous fun x ↦ span (r x) (t x) := by unfold span cutoff;fun_prop
  change Continuous (fun x : T ↦ surround (r x) (t x) (u x) (v x))
  unfold surround aa bb dd combine
  fun_prop (disch:=intros;first | exact hs _ | exact mul_ne_zero (by norm_num) (hs _) | norm_num)

end Band

end Rotation

end Pair

end BUFM.Singular
