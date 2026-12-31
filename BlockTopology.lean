import CoreBatch00638



/-! # Continuity of the transport on the complete local piece -/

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
open scoped unitInterval

theorem phase_continuous :
    Continuous fun t : ℝ × (E × E) ↦ phase (cosine t.1 1) (sineFactor t.1 1) t.2 := by
  unfold phase combine cosine sineFactor
  fun_prop

theorem circle_continuous : Continuous circlePoint := by
  apply Continuous.subtype_mk
  unfold parameter cosine sineFactor
  fun_prop

theorem travel_continuous :
    Continuous fun x : I × Fibre E R ↦ travel hR x.1 x.2 := by
  let e : I × Fibre E R → ℝ × Fibre E R := fun x ↦ (x.1.val,x.2)
  have he : Continuous e := continuous_fst.subtype_val.prodMk continuous_snd
  exact (phase_continuous.comp (continuous_fst.subtype_val.prodMk
    (slide_continuous.comp he))).subtype_mk _

def pointAt (z : Block E R) : ↥disc := ⟨value z.val,z.prop.2⟩

theorem unit_over (z : Fibre E R) : pointAt (unitVector z) = circlePoint 0 := by
  apply Subtype.ext
  change value z.val = parameter 0
  norm_num [value,parameter,cosine,sineFactor,z.prop.1,z.prop.2.1]

theorem travel_over (s : I) (z : Fibre E R) :
    pointAt (travel hR s z) = circlePoint s := Subtype.ext (level hR (time_le s) z)

theorem circle_closed : circlePoint 0 = circlePoint 1 := by
  apply Subtype.ext
  change parameter 0 = parameter 1
  norm_num [parameter,sineFactor,cosine]

theorem boundary_continuous :
    Continuous fun x : (ℝ × ℝ) × Fibre E R ↦ exterior R x.1 x.2 := by
  have hs : ∀ x : (ℝ × ℝ) × Fibre E R, span R x.1 ≠ 0 := fun x ↦ (span_pos _ _).ne'
  have h₁ : Continuous fun x : (ℝ × ℝ) × Fibre E R ↦ span R x.1 := by
    unfold span
    fun_prop
  have h₂ : Continuous fun x : (ℝ × ℝ) × Fibre E R ↦ (axis x.2).val :=
    (axis.continuous.comp continuous_snd).subtype_val
  unfold exterior surround aa bb dd combine
  fun_prop (disch:=intros;first | exact hs _ | exact mul_ne_zero (by norm_num) (hs _) | norm_num)

end Rotation

end Pair

end BUFM.Singular
