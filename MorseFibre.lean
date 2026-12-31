import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Basic




/-! # The real sphere of a truncated complex Morse fibre
Writing z = x + i y, the equations below say z·z = 1. The cutoff
on y is equivalent on this level to a cutoff on the Euclidean norm of z.
The entire contraction stays inside the chosen closed ball. -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
open ContinuousMap unitInterval
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ}
abbrev Sphere (E : Type u) [NormedAddCommGroup E] := ↥(Metric.sphere (0 : E) 1)
abbrev Fibre (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℝ) :=
  {p : E × E // ‖p.1‖ ^ 2 = 1 + ‖p.2‖ ^ 2 ∧ ⟪p.1,p.2⟫ = 0 ∧ ‖p.2‖ ≤ r}

omit [InnerProductSpace ℝ E] in
theorem norm_sphere (s : Sphere E) : ‖s.val‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using s.property

theorem positive (p : Fibre E r) : 0 < ‖p.val.1‖ := by
  nlinarith [p.property.1,sq_nonneg ‖p.val.2‖,norm_nonneg p.val.1]

def axis : C(Fibre E r,Sphere E) where
  toFun p := ⟨‖p.val.1‖⁻¹ • p.val.1,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (positive p)),inv_mul_cancel₀ (positive p).ne']⟩
  continuous_toFun := by
    have h : Continuous (fun p : Fibre E r ↦ p.val.1) := continuous_subtype_val.fst
    exact ((h.norm.inv₀ (fun p ↦ (positive p).ne')).smul h).subtype_mk _

def zeroSection (hr : 0 ≤ r) : C(Sphere E,Fibre E r) := by
  refine ⟨fun s ↦ ⟨(s.val,0),?_⟩,?_⟩
  · simp only [norm_sphere,one_pow,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      add_zero,inner_zero_right,hr,and_self]
  apply Continuous.subtype_mk
  exact continuous_subtype_val.prodMk continuous_const

theorem left_inverse (hr : 0 ≤ r) (s : Sphere E) : axis (zeroSection hr s) = s := by
  apply Subtype.ext
  change ‖s.val‖⁻¹ • s.val = s.val
  rw [norm_sphere,inv_one,one_smul]

def length (y : E) := Real.sqrt (1 + ‖y‖ ^ 2)

omit [InnerProductSpace ℝ E] in
theorem length_sq (y : E) : length y ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)

theorem norm_length (s : Sphere E) (y : E) :
    ‖length y • s.val‖ ^ 2 = 1 + ‖y‖ ^ 2 := by
  rw [norm_smul,norm_sphere,mul_one,Real.norm_eq_abs,sq_abs,length_sq]

omit [InnerProductSpace ℝ E] in
theorem length_zero : length (0 : E) = 1 := by simp [length]

theorem length_value (p : Fibre E r) : length p.val.2 = ‖p.val.1‖ := by
  rw [length,←p.property.1,Real.sqrt_sq (norm_nonneg _)]

def transverse (t : I) (p : Fibre E r) := (1-t.val) • p.val.2

theorem norm_transverse (t : I) (p : Fibre E r) : ‖transverse t p‖ ≤ r := by
  rw [transverse,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.property.2)]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ t.property.1)) p.property.2.2

def deformation (t : I) (p : Fibre E r) : Fibre E r :=
  ⟨(length (transverse t p) • (axis p).val,transverse t p),norm_length (axis p) _,
    by
      change ⟪length (transverse t p) • (‖p.val.1‖⁻¹ • p.val.1),(1-t.val) • p.val.2⟫ = 0
      rw [inner_smul_left,inner_smul_left,inner_smul_right,p.property.2.1,
        mul_zero,mul_zero,mul_zero],
    norm_transverse t p⟩

theorem continuous_deformation :
    Continuous (fun q : I × Fibre E r ↦ deformation q.1 q.2) := by
  have hy : Continuous (fun q : I × Fibre E r ↦ transverse q.1 q.2) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((continuous_subtype_val.comp continuous_snd).snd)
  have hl : Continuous (fun q : I × Fibre E r ↦ length (transverse q.1 q.2)) :=
    (continuous_const.add (hy.norm.pow 2)).sqrt
  exact ((hl.smul (continuous_subtype_val.comp (axis.continuous.comp continuous_snd))).prodMk
    hy).subtype_mk _

theorem deformation_start (p : Fibre E r) : deformation 0 p = p := by
  have he : transverse 0 p = p.val.2 := by simp [transverse]
  apply Subtype.ext
  change (length (transverse 0 p) • (‖p.val.1‖⁻¹ • p.val.1),transverse 0 p) = p.val
  rw [he,length_value,smul_smul,mul_inv_cancel₀ (positive p).ne',one_smul]

theorem deformation_end (hr : 0 ≤ r) (p : Fibre E r) :
    deformation 1 p = zeroSection hr (axis p) := by
  have he : transverse 1 p = 0 := by simp [transverse]
  apply Subtype.ext
  change (length (transverse 1 p) • (axis p).val,transverse 1 p) = ((axis p).val,0)
  rw [he,length_zero,one_smul]

theorem deformation_fixed (hr : 0 ≤ r) (s : Sphere E) (t : I) :
    deformation t (zeroSection hr s) = zeroSection hr s := by
  have he : transverse t (zeroSection hr s) = 0 := smul_zero _
  apply Subtype.ext
  change (length (transverse t (zeroSection hr s)) • (axis (zeroSection hr s)).val,
    transverse t (zeroSection hr s)) = (s.val,0)
  rw [he,length_zero,one_smul,left_inverse]

def contraction (hr : 0 ≤ r) :
    Homotopy (ContinuousMap.id (Fibre E r)) ((zeroSection hr).comp axis) where
  toFun p := deformation p.1 p.2
  continuous_toFun := continuous_deformation
  map_zero_left := deformation_start
  map_one_left := deformation_end hr

end BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
end
