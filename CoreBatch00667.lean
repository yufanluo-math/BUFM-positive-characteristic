import DiskAtOne
import BlockTopology
import Mathlib.Analysis.InnerProductSpace.PiL2
import CoreBatch00619
import Mathlib.NumberTheory.Padics.RingHoms
import CoreBatch00635
import PDLog
import Mathlib.RingTheory.Localization.Away.Basic
import CoreBatch00642


-- QuadraticScale
section



/-! # The quadratic parameter and rescaling to a fixed coordinate ball -/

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

def quad (z : E × E) : ℂ := ⟨(value z).1,(value z).2⟩

omit [InnerProductSpace ℝ E] in
theorem size_cont : Continuous (size (E:=E)) := by unfold size;fun_prop

omit [InnerProductSpace ℝ E] in
theorem size_zero : size (0:E × E) = 0 := by simp [size]

theorem size_smul (a : ℝ) (z : E × E) : size (a • z) = a^2 * size z := by
  simp only [size,Prod.smul_fst,Prod.smul_snd,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_add]

theorem quad_smul (a : ℝ) (z : E × E) : quad (a • z) = (↑(a^2) : ℂ) * quad z := by
  apply Complex.ext
  · simp only [quad,value,Prod.smul_fst,Prod.smul_snd,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  simp only [quad,value,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,real_inner_smul_right,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem quad_one (z : E × E) :
    quad z = 1 ↔ ‖z.1‖^2 = 1 + ‖z.2‖^2 ∧ ⟪z.1,z.2⟫ = 0 := by
  rw [Complex.ext_iff]
  change (‖z.1‖^2 - ‖z.2‖^2 = 1 ∧ 2 * ⟪z.1,z.2⟫ = 0) ↔ _
  exact and_congr (sub_eq_iff_eq_add) (by simp)

theorem unit_quad (z : Fibre E R) : quad z.val = 1 := (quad_one _).mpr ⟨z.prop.1,z.prop.2.1⟩

theorem size_one {z : E × E} (hq : quad z = 1) : size z = cutoff ‖z.2‖ := by
  rw [size,((quad_one z).mp hq).1,cutoff]
  ring

theorem circle_base : (circlePoint 0).val = (1,0) := by
  change parameter 0 = _
  norm_num [parameter,cosine,sineFactor]

theorem disk_base (r : ℝ) : diskAtOne r (circlePoint 0) = 1 - (r:ℂ) := by
  change 1 - (r:ℂ) * asComplex (circlePoint 0) = _
  unfold asComplex
  rw [circle_base]
  change 1 - (r:ℂ) * 1 = _
  rw [mul_one]

theorem scaled_over (a : ℝ) (z : Block E R) :
    1 - quad (a • z.val) = diskAtOne (a^2) (pointAt z) := by
  rw [quad_smul]
  rfl

theorem cutoff_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : cutoff a ≤ cutoff b ↔ a ≤ b := by
  unfold cutoff
  constructor <;> intro h <;> nlinarith

theorem cutoff_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : cutoff a < cutoff b ↔ a < b := by
  exact lt_iff_lt_of_le_iff_le (cutoff_le hb ha)


end Rotation

end Pair

end BUFM.Singular

end
end


-- QuadraticSize
section


/-! # Compact sublevels and the real reference fibre -/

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

open Set Metric Topology

theorem cutoff_pos (r : ℝ) : 0 < cutoff r := by unfold cutoff; positivity

omit [InnerProductSpace ℝ E] in
theorem bounded_size {b : ℝ} {z : E × E} (h : size z ≤ b) :
    z ∈ closedBall 0 (Real.sqrt b) := by
  rw [mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le (Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans h))
    (Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans h))

theorem size_compact [FiniteDimensional ℝ E] (b : ℝ) :
    IsCompact {z : E × E | size z ≤ b} := by
  letI := FiniteDimensional.proper ℝ E
  exact (isCompact_closedBall 0 (Real.sqrt b)).of_isClosed_subset
    (isClosed_le size_cont continuous_const) (fun _ h ↦ bounded_size h)

theorem fibre_size (z : Fibre E R) : size z.val ≤ cutoff R := by
  rw [size_one (unit_quad z)]
  have h := z.prop.2.2
  exact (cutoff_le (norm_nonneg _) ((norm_nonneg _).trans h)).mpr h

theorem fibre_compact [FiniteDimensional ℝ E] : CompactSpace (Fibre E R) := by
  apply isCompact_iff_compactSpace.mp
  refine (size_compact _).of_isClosed_subset ?_ (fun z h ↦ fibre_size (R:=R) (E:=E) ⟨z,h⟩)
  change IsClosed {p : E × E | ‖p.1‖ ^ 2 = 1 + ‖p.2‖ ^ 2 ∧ ⟪p.1,p.2⟫ = 0 ∧ ‖p.2‖ ≤ R}
  simp only [setOf_and]
  refine (isClosed_eq (by fun_prop) (by fun_prop)).inter (?_ : IsClosed _)
  exact (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const).inter
    (isClosed_le continuous_snd.norm continuous_const)

theorem fibre_inside (z : Fibre E R) : size z.val < cutoff R ↔ ‖z.val.2‖ < R := by
  rw [size_one (unit_quad z)]
  exact cutoff_lt (norm_nonneg _) ((norm_nonneg _).trans z.prop.2.2)

include hR in
theorem as_fibre {z : E × E} (hq : quad z = 1) (hs : size z ≤ cutoff R) :
    ∃ x : Fibre E R, x.val = z := by
  rw [size_one hq] at hs
  have e := (quad_one z).mp hq
  exact ⟨⟨z,e.1,e.2,(cutoff_le (norm_nonneg _) hR.le).mp hs⟩,rfl⟩


end Rotation

end Pair

end BUFM.Singular

end
end


-- ParameterBlend
section


/-! # Interpolating on the parameter disk -/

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

def toward (a : ℝ) (t : ℝ × ℝ) := (1-a+a*t.1,a*t.2)

theorem toward_mem {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (t : ↥disc) : toward a t.val ∈ disc := by
  change (1-a+a*t.val.1)^2 + (a*t.val.2)^2 ≤ 1
  have h : t.val.1^2 + t.val.2^2 ≤ 1 := t.prop
  have e : (1-a+a*t.val.1)^2 + (a*t.val.2)^2 =
      1 + a*(t.val.1^2 + t.val.2^2-1) - a*(1-a)*((1-t.val.1)^2+t.val.2^2) := by ring
  rw [e]
  exact (sub_le_self _ (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha'))
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))).trans
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr h)))

theorem toward_one (t : ↥disc) : toward 1 t.val = t.val := by simp [toward]
theorem toward_zero (t : ↥disc) : toward 0 t.val = (circlePoint 0).val := by simp [toward,circle_base]
theorem toward_base (a : ℝ) : toward a (circlePoint 0).val = (circlePoint 0).val := by
  simp [toward,circle_base]


end Rotation

end Pair

end BUFM.Singular

end
end


-- QuadraticRim
section


/-! # Continuing the reference hyperboloid past its rim -/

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

open Filter Topology

def radial (z : Fibre E R) (r : ℝ) : E × E :=
  (length (r • z.val.2) • (axis z).val,r • z.val.2)

theorem radial_cont (z : Fibre E R) : Continuous (radial z) := by
  unfold radial length
  fun_prop

theorem radial_at (z : Fibre E R) : radial z 1 = z.val := by
  rw [radial,one_smul,first]
  
theorem radial_quad (z : Fibre E R) (r : ℝ) : quad (radial z r) = 1 := by
  rw [quad_one]
  refine ⟨norm_length _ _,?_⟩
  change ⟪length (r • z.val.2) • (axis z).val,r • z.val.2⟫ = 0
  rw [real_inner_smul_left,real_inner_smul_right,axial,mul_zero,mul_zero]

include hR in
theorem radial_outward (z : Fibre E R) (hz : ‖z.val.2‖ = R) :
    ∀ᶠ r in 𝓝[>] (1:ℝ), cutoff R < size (radial z r) := by
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  change 1 < r at hr
  rw [size_one (radial_quad z r),cutoff_lt hR.le (norm_nonneg _)]
  change R < ‖r • z.val.2‖
  rw [norm_smul,hz,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hr)]
  exact lt_mul_of_one_lt_left hR hr


end Rotation

end Pair

end BUFM.Singular

end
end


-- QuadraticBand
section



/-! # The closed annulus of the reference hyperboloid -/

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

open Set
abbrev Band (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : ℝ) :=
  {z : E × E // quad z = 1 ∧ cutoff R ≤ size z ∧ size z ≤ 2 * cutoff R}

theorem quad_cont : Continuous (quad (E:=E)) := by
  have h : Continuous (value (E:=E)) := by unfold value;fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp h

theorem band_compact [FiniteDimensional ℝ E] : CompactSpace (Band E R) := by
  apply isCompact_iff_compactSpace.mp
  let S := {z : E × E | quad z = 1 ∧ cutoff R ≤ size z}
  have hs : IsClosed S := (isClosed_eq quad_cont continuous_const).inter
    (isClosed_le continuous_const size_cont)
  exact ((size_compact (2 * cutoff R)).inter_left hs).of_isClosed_subset
    ((isClosed_eq quad_cont continuous_const).inter ((isClosed_le continuous_const size_cont).inter
      (isClosed_le size_cont continuous_const))) (fun _ h ↦ ⟨⟨h.1,h.2.1⟩,h.2.2⟩)

namespace Band
variable (z : Band E R) (t : ↥disc)

def weight := 2 - size z.val / cutoff R

theorem weight_mem : 0 ≤ z.weight ∧ z.weight ≤ 1 := by
  have h₁ : size z.val / cutoff R ≤ 2 := (div_le_iff₀ (cutoff_pos _)).mpr z.prop.2.2
  have h₂ : 1 ≤ size z.val / cutoff R := (one_le_div (cutoff_pos _)).mpr z.prop.2.1
  unfold weight
  exact ⟨sub_nonneg.mpr h₁,by linarith⟩

def stop (t : ↥disc) : ↥disc := ⟨toward z.weight t.val,toward_mem z.weight_mem.1 z.weight_mem.2 t⟩

theorem stop_inner (h : size z.val = cutoff R) : z.stop t = t := by
  have hk : z.weight = 1 := by rw [weight,h,div_self (cutoff_pos _).ne'];norm_num
  exact Subtype.ext ((congrArg (fun a ↦ toward a t.val) hk).trans (toward_one t))

theorem stop_outer (h : size z.val = 2 * cutoff R) : z.stop t = circlePoint 0 := by
  have hk : z.weight = 0 := by rw [weight,h,mul_div_cancel_right₀ _ (cutoff_pos _).ne',sub_self]
  exact Subtype.ext ((congrArg (fun a ↦ toward a t.val) hk).trans (toward_zero t))

theorem stop_base : z.stop (circlePoint 0) = circlePoint 0 := Subtype.ext (toward_base _)

def atLevel : Fibre E ‖z.val.2‖ :=
  ⟨z.val,((quad_one z.val).mp z.prop.1).1,((quad_one z.val).mp z.prop.1).2,le_rfl⟩

include hR in
theorem nonzero : 0 < ‖z.val.2‖ := by
  have hs := z.prop.2.1
  rw [size_one z.prop.1] at hs
  exact hR.trans_le ((cutoff_le hR.le (norm_nonneg _)).mp hs)

theorem stop_cont :
    Continuous fun x : ↥disc × Band E R ↦ x.2.stop x.1 := by
  apply Continuous.subtype_mk
  have h : Continuous fun x : ↥disc × Band E R ↦ x.2.weight :=
    continuous_const.sub ((size_cont.comp continuous_snd.subtype_val).div_const _)
  unfold toward
  fun_prop

end Band

end Rotation

end Pair

end BUFM.Singular

end
end


-- BandMotion
section


/-! # Attenuation of the boundary frame on the exterior annulus -/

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

def swing (t : ↥disc) (u : E × E) :=
  surround ‖u.2‖ t.val (‖u.1‖⁻¹ • u.1) (‖u.2‖⁻¹ • u.2)

namespace Band
variable (z : Band E R) (t : ↥disc)

def step (t : ↥disc) := swing (z.stop t) z.val

include hR in
theorem step_over : size (z.step t) = size z.val ∧
    quad (z.step t) = asComplex (z.stop t) := by
  have H := on_boundary (z.nonzero hR) (z.stop t) z.atLevel rfl
  have h : value (z.step t) = (z.stop t).val := H.2
  refine ⟨H.1.trans (size_one z.prop.1).symm,?_⟩
  rw [quad,h]
  rfl

include hR in
theorem step_fixed (h : z.stop t = circlePoint 0) : z.step t = z.val := by
  rw [step,h]
  have e := (at_rim (z.nonzero hR) 0 z.atLevel rfl).symm.trans (at_start (z.nonzero hR) z.atLevel)
  exact congrArg Subtype.val e

include hR in
theorem step_face (x : Fibre E R) (hx : ‖x.val.2‖ = R) (e : z.val = x.val) :
    z.step t = (faceAt hR t x hx).val := by
  have h : size z.val = cutoff R := by rw [e,size_one (unit_quad x),hx]
  rw [step,z.stop_inner t h,e,swing,hx]
  rfl

end Band

end Rotation

end Pair

end BUFM.Singular

end
end


-- ComplexCoordinates
section



/-! # Euclidean coordinates for the real and imaginary parts of the normal form -/

noncomputable section
namespace BUFM.Singular.Pencil.LogChart
open Filter Set Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 550000
open Pair.Rotation
open scoped RealInnerProductSpace
variable {D : Type u} [Fintype D] {k : ℕ} (e : D ≃ Fin k)
local notation "H" => EuclideanSpace ℝ (Fin k)

def flat (e : D ≃ Fin k) :
    EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ≃ₜ (D → ℂ) where
  toFun z j := ⟨z.1 (e j),z.2 (e j)⟩
  invFun v := ((WithLp.equiv 2 (Fin k → ℝ)).symm fun i ↦ (v (e.symm i)).re,
    (WithLp.equiv 2 (Fin k → ℝ)).symm fun i ↦ (v (e.symm i)).im)
  left_inv := by
    intro z
    apply Prod.ext
    · apply (WithLp.equiv 2 (Fin k → ℝ)).injective
      ext1 i
      change z.1 (e (e.symm i)) = _
      rw [e.apply_symm_apply];rfl
    · apply (WithLp.equiv 2 (Fin k → ℝ)).injective
      ext1 i
      change z.2 (e (e.symm i)) = _
      rw [e.apply_symm_apply];rfl
  right_inv := by
    intro v
    ext1 i
    change v (e.symm (e i)) = v i
    rw [e.symm_apply_apply]
  continuous_toFun := by
    apply continuous_pi
    intro j
    have h : Continuous (fun z : H ↦ z (e j)) :=
      (continuous_apply _).comp (PiLp.continuous_equiv 2 (fun _ : Fin k ↦ ℝ))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((h.comp continuous_fst).prodMk (h.comp continuous_snd))
  continuous_invFun := by
    have h := PiLp.continuous_equiv_symm 2 (fun _ : Fin k ↦ ℝ)
    exact (h.comp (continuous_pi (fun i ↦ Complex.continuous_re.comp (continuous_apply (e.symm i))))).prodMk
      (h.comp (continuous_pi (fun i ↦ Complex.continuous_im.comp (continuous_apply (e.symm i)))))

omit [Fintype D] in
theorem flat_zero : flat e 0 = 0 := rfl

theorem flat_quad (z : H × H) : ∑ i, (flat e z i)^2 = quad z := by
  have h : ∑ i, (flat e z i)^2 = ∑ j, (⟨z.1 j,z.2 j⟩:ℂ)^2 :=
    Equiv.sum_comp e (fun j ↦ (⟨z.1 j,z.2 j⟩:ℂ)^2)
  rw [h]
  apply Complex.ext
  · simp only [Complex.re_sum,quad,value,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,
      pow_two,Complex.mul_re,Finset.sum_sub_distrib]
    simp [← pow_two,PiLp.norm_sq_eq_of_L2]
  simp only [Complex.im_sum,quad,value,PiLp.inner_apply,show ∀ a b : ℝ, ⟪a,b⟫ = b*a from fun _ _ ↦ rfl,pow_two,Complex.mul_im,
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ by ring)

theorem flat_size (z : H × H) :
    ∑ i, ((flat e z i).re^2 + (flat e z i).im^2) = size z := by
  have h : ∑ i, ((flat e z i).re^2 + (flat e z i).im^2) = ∑ j, (z.1 j ^ 2 + z.2 j ^ 2) :=
    Equiv.sum_comp e (fun j ↦ z.1 j ^ 2 + z.2 j ^ 2)
  rw [h,size,Finset.sum_add_distrib]
  simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]


end BUFM.Singular.Pencil.LogChart
end

end


-- CompletedScalars
section




/-! # The rational scalar maps and the fraction field of the completed ring -/
noncomputable section
namespace BUFM.Periods.IntegralDatum
open scoped nonZeroDivisors
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
universe u v w a
variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] {K : Type v} [Field K]
    (B : IntegralDatum p R K) {G : Type w} [Group G]

theorem unique_bounded {E : Type a} [NormedField E] (small : ‖(p:E)‖ < 1)
    (ultra : ∀ x y : E, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (f g : ℤ_[p] →+* E) (hf : ∀ w, ‖f w‖ ≤ 1) (hg : ∀ w, ‖g w‖ ≤ 1) : f = g := by
  refine GhostLifts.unique_of_digits (fun i : ℕ ↦ (i:ℤ_[p])) 0 p ?_ small ultra f g hf hg
    (fun z ↦ by rw [map_natCast,map_natCast]) (map_zero _) (map_zero _)
  intro x
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 x)
  exact ⟨PadicInt.appr x 1,0,b,by rw [mul_zero,sub_zero,hb,pow_one]⟩

variable (ι : ℤ_[p] →+* R)
theorem mapped_unit (y : ℤ_[p]⁰) : IsUnit ((B.embed.comp ι) y.val) := by
  have hy : y.val ≠ 0 := nonZeroDivisors.ne_zero y.property
  rw [PadicInt.unitCoeff_spec hy,map_mul,map_pow,map_natCast]
  exact ((PadicInt.unitCoeff hy).isUnit.map _).mul (B.prime_unit.pow _)

def base : ℚ_[p] →+* B.Plus := IsLocalization.lift (B.mapped_unit ι)

theorem base_integer (x : ℤ_[p]) :
    B.base ι (algebraMap ℤ_[p] ℚ_[p] x) = B.embed (ι x) :=
  IsLocalization.lift_eq (B.mapped_unit ι) x

theorem base_reduction (a : ℚ_[p] →+* K) (h : ∀ x, B.q (ι x) = a (algebraMap ℤ_[p] ℚ_[p] x))
    (x : ℚ_[p]) : B.reduction (B.base ι x) = a x := by
  have e : B.reduction.comp (B.base ι) = a := by
    apply IsFractionRing.ringHom_ext (A:=ℤ_[p])
    intro y
    rw [RingHom.comp_apply,B.base_integer,B.reduction_embed,h]
  exact DFunLike.congr_fun e x

abbrev Frac : Type u := FractionRing B.Plus
def into : B.Plus →+* B.Frac := algebraMap _ _
def rationalBase : ℚ_[p] →+* B.Frac := B.into.comp (B.base ι)

theorem into_inj : Function.Injective B.into := IsFractionRing.injective _ _

namespace Operations
variable {B} (H : B.Operations G)

theorem base_fixed (g : G) (e : ∀ x, H.onR g (ι x) = ι x) (a : ℚ_[p]) :
    H.action g (B.base ι a) = B.base ι a := by
  have h : B.base ι = (H.onPlus g).comp (B.base ι) := by
    apply IsLocalization.lift_unique (B.mapped_unit ι)
    intro x
    rw [RingHom.comp_apply,B.base_integer,H.onPlus_embed,e]
    rfl
  exact DFunLike.congr_fun h.symm a

def onFraction (g : G) : B.Frac ≃+* B.Frac :=
  IsFractionRing.ringEquivOfRingEquiv (H.action g)

theorem onFraction_into (g : G) (a : B.Plus) :
    H.onFraction g (B.into a) = B.into (H.action g a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ a

theorem onFraction_base (g : G) (e : ∀ x, H.onR g (ι x) = ι x) (a : ℚ_[p]) :
    H.onFraction g (B.rationalBase ι a) = B.rationalBase ι a := by
  rw [rationalBase,RingHom.comp_apply,H.onFraction_into,H.base_fixed ι g e]

def fractionAction : G →* RingAut B.Frac where
  toFun := H.onFraction
  map_one' := by
    apply RingEquiv.toRingHom_injective
    apply IsFractionRing.ringHom_ext (A:=B.Plus)
    intro y
    change H.onFraction 1 (B.into y) = B.into y
    rw [H.onFraction_into,map_one]
    rfl
  map_mul' g h := by
    apply RingEquiv.toRingHom_injective
    apply IsFractionRing.ringHom_ext (A:=B.Plus)
    intro y
    change H.onFraction (g*h) (B.into y) = H.onFraction g (H.onFraction h (B.into y))
    rw [H.onFraction_into,H.onFraction_into,H.onFraction_into,map_mul]
    rfl

end Operations
end BUFM.Periods.IntegralDatum

end
end


-- PDLocalization
section



/-! # Inverting the cyclotomic period also inverts the prime -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}

variable {A : Subring E} {t : E}

def away (A : Subring E) (t : E) (ht : t ∈ A) : Subring E where
  carrier := {x | ∃ n : ℕ, t ^ n * x ∈ A}
  zero_mem' := ⟨0,by simp [zero_mem]⟩
  one_mem' := ⟨0,by simp [one_mem]⟩
  neg_mem' := by
    rintro a ⟨n,hn⟩
    exact ⟨n,by rw [mul_neg];exact neg_mem hn⟩
  add_mem' := by
    rintro a b ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨n+m,?_⟩
    rw [mul_add,pow_add,mul_assoc _ _ a, mul_left_comm _ _ a,mul_assoc _ _ b]
    exact add_mem (mul_mem (pow_mem ht m) hn) (mul_mem (pow_mem ht n) hm)
  mul_mem' := by
    rintro a b ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨n+m,by rw [pow_add,mul_mul_mul_comm];exact mul_mem hn hm⟩

theorem into_away (ht : t ∈ A) : A ≤ away A t ht := by
  intro x hx
  exact ⟨0,by simpa using hx⟩

theorem t_unit (ht : t ∈ A) (h : t ≠ 0) : IsUnit (⟨t,into_away ht ht⟩ : away A t ht) := by
  have H : t⁻¹ ∈ away A t ht := ⟨1,by rw [pow_one,mul_inv_cancel₀ h];exact one_mem _⟩
  exact isUnit_of_mul_eq_one _ ⟨t⁻¹,H⟩ (Subtype.ext (mul_inv_cancel₀ h))

theorem p_inv (ht : t ∈ A) (h : Scaled A p (t^p)) (hp : (p:E) ≠ 0) :
    (p:E)⁻¹ ∈ away A t ht := by
  obtain ⟨z,hz,e⟩ := h
  exact ⟨p,by rw [e,mul_comm _ z,mul_assoc,mul_inv_cancel₀ hp,mul_one];exact hz⟩

variable [Fact p.Prime]

theorem p_adic (ι : ℚ_[p] →+* E)
    (hi : ∀ z : ℤ_[p], ι (algebraMap ℤ_[p] ℚ_[p] z) ∈ A)
    (hp : (p:E)⁻¹ ∈ A) (a : ℚ_[p]) : ι a ∈ A := by
  obtain ⟨b,c,hc₀,rfl⟩ := IsFractionRing.div_surjective (A:=ℤ_[p]) a
  have hc := nonZeroDivisors.ne_zero hc₀
  let j := ι.comp (algebraMap ℤ_[p] ℚ_[p])
  have hu : (j (PadicInt.unitCoeff hc).val)⁻¹ ∈ A := by
    let u := PadicInt.unitCoeff hc
    have he : j (u⁻¹).val = (j u.val)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul,Units.inv_mul,map_one]
    rw [← he]
    exact hi _
  rw [map_div₀,div_eq_mul_inv]
  apply mul_mem (hi b)
  change (j c)⁻¹ ∈ A
  rw [PadicInt.unitCoeff_spec hc,map_mul,map_pow,map_natCast,mul_inv,← inv_pow]
  first | exact mul_mem hu (pow_mem hp _) | exact mul_mem (pow_mem hp _) hu

theorem stable (ht : t ∈ A) (r : E →+* E)
    (hr : ∀ a ∈ A, r a ∈ A) (he : ∃ b ∈ A, b * r t = t)
    (hx : x ∈ away A t ht) : r x ∈ away A t ht := by
  obtain ⟨b,hb,e⟩ := he
  obtain ⟨n,hn⟩ := hx
  have h := hr _ hn
  rw [map_mul,map_pow] at h
  refine ⟨n,?_⟩
  simpa only [← mul_assoc,← mul_pow,e] using mul_mem (pow_mem hb n) h

end BUFM.Periods.SeriesRing

end
end


-- PDOperators
section



/-! # Restrictions and changes of universe for the period field action -/
noncomputable section
namespace BUFM.Periods.SeriesRing
universe u v w a
set_option maxHeartbeats 1400000
variable {K : Type u} [Field K] {E : Type v} [Field E]
    {G : Type w} [Group G] (r : G →* RingAut E)

def limitAction (A : Subring E) (h : ∀ g x, x ∈ A → r g x ∈ A) : G →* RingAut A where
  toFun g :=
    { toFun := fun x ↦ ⟨r g x,h g x x.property⟩
      invFun := fun x ↦ ⟨r g⁻¹ x,h g⁻¹ x x.property⟩
      left_inv := fun x ↦ Subtype.ext (by
        change (r g⁻¹ * r g) x.val = _
        rw [← map_mul,inv_mul_cancel,map_one]
        rfl)
      right_inv := fun x ↦ Subtype.ext (by
        change (r g * r g⁻¹) x.val = _
        rw [← map_mul,mul_inv_cancel,map_one]
        rfl)
      map_add' := fun x y ↦ Subtype.ext (map_add (r g) x.val y.val)
      map_mul' := fun x y ↦ Subtype.ext (map_mul (r g) x.val y.val) }
  map_one' := by
    apply RingEquiv.ext
    intro x
    apply Subtype.ext
    change r 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' := by
    intro g k
    apply RingEquiv.ext
    intro x
    apply Subtype.ext
    change r (g*k) x.val = r g (r k x.val)
    rw [map_mul]
    rfl

variable {R : Type a} [CommRing R] [Algebra K R]

def linearAction (s : G →* RingAut R) (h : ∀ g x, s g (algebraMap K R x) = algebraMap K R x) :
    G →* (R ≃ₐ[K] R) where
  toFun g := AlgEquiv.ofRingEquiv (h g)
  map_one' := by
    apply AlgEquiv.ext
    intro x
    change s 1 x = x
    rw [map_one]
    rfl
  map_mul' := by
    intro g k
    apply AlgEquiv.ext
    intro x
    change s (g*k) x = s g (s k x)
    rw [map_mul]
    rfl

def moveAction (e : E ≃+* R) : G →* RingAut R where
  toFun g := (e.symm.trans (r g)).trans e
  map_one' := by
    apply RingEquiv.ext
    intro x
    change e (r 1 (e.symm x)) = x
    rw [map_one]
    exact e.apply_symm_apply _
  map_mul' := by
    intro g k
    apply RingEquiv.ext
    intro x
    change e (r (g*k) (e.symm x)) = e (r g (e.symm (e (r k (e.symm x)))))
    rw [map_mul,e.symm_apply_apply]
    rfl

end BUFM.Periods.SeriesRing

end
end


-- CompletedImage
section


/-! # The integral model inside a chosen copy of the fraction field -/
noncomputable section
namespace BUFM.Periods
open IsLocalRing
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 230000
universe u v w a

namespace LocalTransport

variable {R : Type u} [CommRing R] [IsLocalRing R]
    {S : Type v} [CommRing S] [IsLocalRing S] (e : R ≃+* S)

theorem cong {x y : R} {n : ℕ}
    (h : x ≡ y [SMOD ((maximalIdeal R)^n • ⊤ : Ideal R)]) :
    e x ≡ e y [SMOD ((maximalIdeal S)^n • ⊤ : Ideal S)] := by
  rw [SModEq.sub_mem,show ((maximalIdeal R)^n • ⊤ : Ideal R) = (maximalIdeal R)^n by ext; simp] at h
  rw [SModEq.sub_mem,show ((maximalIdeal S)^n • ⊤ : Ideal S) = (maximalIdeal S)^n by ext; simp,
    ← map_sub]
  have hi : Ideal.map e (maximalIdeal R) ≤ maximalIdeal S := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    change ¬ IsUnit (e z)
    exact fun hu ↦ hz (by simpa using hu.map e.symm)
  have hm := Ideal.mem_map_of_mem e h
  rw [Ideal.map_pow] at hm
  exact (Ideal.pow_right_mono hi n) hm

include e in
theorem complete [IsAdicComplete (maximalIdeal R) R] :
    IsAdicComplete (maximalIdeal S) S where
  haus' x hx := by
    apply e.symm.injective
    rw [map_zero]
    exact IsHausdorff.haus' (I:=maximalIdeal R) _ fun n ↦ by simpa using cong e.symm (hx n)
  prec' f hf := by
    obtain ⟨L,hL⟩ := IsPrecomplete.prec' (I:=maximalIdeal R) (fun n ↦ e.symm (f n))
      (fun h ↦ cong e.symm (hf h))
    exact ⟨e L,fun n ↦ by simpa using cong e (hL n)⟩

end LocalTransport

namespace IntegralDatum

variable {p : ℕ} {R : Type u} [CommRing R] {K : Type v} [Field K]
    {Y : Type w} [Field Y] (B : IntegralDatum p R K)
    (e : B.Frac ≃+* Y)

def incl : B.Plus →+* Y := e.toRingHom.comp B.into

theorem incl_inj : Function.Injective (B.incl e) := e.injective.comp (IsFractionRing.injective _ _)

def plusImage : Subring Y := (B.incl e).range

def imageEquiv : B.Plus ≃+* B.plusImage e :=
  RingEquiv.ofBijective ((B.incl e).codRestrict (B.plusImage e) (fun z ↦ ⟨z,rfl⟩))
    ⟨fun _ _ h ↦ B.incl_inj e (congrArg Subtype.val h), by
      rintro ⟨_,z,rfl⟩
      exact ⟨z,rfl⟩⟩

theorem dvr_image : IsDiscreteValuationRing (B.plusImage e) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (B.imageEquiv e)

attribute [local instance] dvr_image

theorem complete_image :
    IsAdicComplete (maximalIdeal (B.plusImage e)) (B.plusImage e) :=
  LocalTransport.complete (B.imageEquiv e)

theorem fractions_image : IsFractionRing (B.plusImage e) Y := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a,b,_,he⟩ := IsFractionRing.div_surjective (A:=B.Plus) (e.symm z)
  exact ⟨B.imageEquiv e a,B.imageEquiv e b,by
    change z = e (B.into a) / e (B.into b)
    rw [← map_div₀]
    exact (e.apply_symm_apply z).symm.trans (congrArg e he.symm)⟩

def residueOnImage : B.plusImage e →+* K :=
  B.reduction.comp (B.imageEquiv e).symm.toRingHom

theorem residue_image (a : B.Plus) :
    B.residueOnImage e (B.imageEquiv e a) = B.reduction a := by
  change B.reduction ((B.imageEquiv e).symm (B.imageEquiv e a)) = _
  rw [RingEquiv.symm_apply_apply]

theorem residue_onto : Function.Surjective (B.residueOnImage e) :=
  B.onto.comp (B.imageEquiv e).symm.surjective

end IntegralDatum
end BUFM.Periods

end
end


-- ImageAlgebra
section


/-! # Scalar and Galois compatibility of the positive de Rham ring -/

noncomputable section
namespace BUFM.Periods.IntegralDatum
open SeriesRing IsLocalRing
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 340000
universe u v w a
variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] {K : Type v} [Field K]
    {Y : Type w} [Field Y] {B : IntegralDatum p R K}
    (e : B.Frac ≃+* Y) (ι : ℤ_[p] →+* R) [Algebra ℚ_[p] Y]
    (he : ∀ c : ℚ_[p], e (B.rationalBase ι c) = algebraMap ℚ_[p] Y c)

def positive (e : B.Frac ≃+* Y) (ι : ℤ_[p] →+* R)
    (he : ∀ c : ℚ_[p], e (B.rationalBase ι c) = algebraMap ℚ_[p] Y c) : Subalgebra ℚ_[p] Y where
  __ := (B.plusImage e).toSubsemiring
  algebraMap_mem' c := ⟨B.base ι c,he c⟩

theorem dvr_positive : IsDiscreteValuationRing (positive e ι he) := B.dvr_image e

attribute [local instance] dvr_positive

theorem complete_positive : IsAdicComplete (maximalIdeal (positive e ι he)) (positive e ι he) :=
  B.complete_image e

theorem fractions_positive : IsFractionRing (positive e ι he) Y := B.fractions_image e

variable [Algebra ℚ_[p] K]
    (hι : ∀ c, B.reduction (B.base ι c) = algebraMap ℚ_[p] K c)

def evaluation (hι : ∀ c, B.reduction (B.base ι c) = algebraMap ℚ_[p] K c) : positive e ι he →ₐ[ℚ_[p]] K where
  __ := B.residueOnImage e
  commutes' c := by
    have hx : algebraMap ℚ_[p] (positive e ι he) c = (B.imageEquiv e (B.base ι c) : B.plusImage e) :=
      Subtype.ext (he c).symm
    change B.residueOnImage e (algebraMap ℚ_[p] (positive e ι he) c) = _
    rw [hx,B.residue_image,hι]

theorem evaluation_onto : Function.Surjective (evaluation e ι he hι) := B.residue_onto e

theorem eval_embed (a : R) :
    evaluation e ι he hι (B.imageEquiv e (B.embed a)) = B.q a :=
  (B.residue_image e _).trans (B.reduction_embed _)

variable {G : Type a} [Group G] (H : B.Operations G)
    (hfix : ∀ g x, H.onR g (ι x) = ι x)

include he hfix in
theorem fixed (g : G) (c : ℚ_[p]) :
    moveAction H.fractionAction e g (algebraMap ℚ_[p] Y c) = algebraMap ℚ_[p] Y c := by
  rw [← he]
  change e (H.onFraction g (e.symm (e (B.rationalBase ι c)))) = _
  rw [RingEquiv.symm_apply_apply,H.onFraction_base ι g (hfix g)]

def onAmbient : G →* (Y ≃ₐ[ℚ_[p]] Y) :=
  linearAction (moveAction H.fractionAction e) (fixed e ι he H hfix)

theorem on_carried (g : G) (x : B.Frac) :
    onAmbient e ι he H hfix g (e x) = e (H.fractionAction g x) := by
  change e (H.fractionAction g (e.symm (e x))) = _
  rw [RingEquiv.symm_apply_apply]

theorem on_positive (g : G) (x : positive e ι he) :
    ∃ y : positive e ι he, y.val = onAmbient e ι he H hfix g x.val ∧
       H.onK g (evaluation e ι he hι x) = evaluation e ι he hι y := by
  obtain ⟨a,rfl⟩ := (B.imageEquiv e).surjective x
  refine ⟨B.imageEquiv e (H.action g a),?_,?_⟩
  · change e (B.into (H.action g a)) = onAmbient e ι he H hfix g (e (B.into a))
    rw [on_carried]
    exact congrArg e (H.onFraction_into g a).symm
  change H.onK g (B.residueOnImage e (B.imageEquiv e a)) = B.residueOnImage e (B.imageEquiv e _)
  rw [B.residue_image,B.residue_image,H.reduction]

end BUFM.Periods.IntegralDatum

end
end


-- ImageParameter
section


/-! # The rescaled parameter and the two residue kernels -/
noncomputable section
namespace BUFM.Periods.IntegralDatum
open SeriesRing IsLocalRing
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
universe u v w a
variable {p : ℕ} {R : Type u} [CommRing R] {K : Type v} [Field K]
    {Y : Type w} [Field Y] (B : IntegralDatum p R K)
    (e : B.Frac ≃+* Y)

attribute [local instance] dvr_image complete_image

def k : R →+* Y := (B.incl e).comp B.embed
def j : R →+* B.plusImage e := (B.imageEquiv e).toRingHom.comp B.embed

theorem k_mem (a : R) : B.k e a ∈ B.plusImage e := ⟨B.embed a,rfl⟩

theorem residue_j (a : R) : B.residueOnImage e (B.j e a) = B.q a :=
  (B.residue_image e _).trans (B.reduction_embed _)

theorem image_kernel :
    RingHom.ker (B.residueOnImage e) = Ideal.span {B.j e B.s} := by
  ext y
  obtain ⟨a,rfl⟩ := (B.imageEquiv e).surjective y
  rw [RingHom.mem_ker,B.residue_image,← RingHom.mem_ker,B.kernel,
    PrincipalTowers.I,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  constructor
  · exact fun h ↦ map_dvd (B.imageEquiv e) h
  · intro h
    have hh := map_dvd (B.imageEquiv e).symm h
    change (B.imageEquiv e).symm (B.imageEquiv e B.parameter) ∣ _ at hh
    rwa [RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply] at hh

theorem image_maximal :
    RingHom.ker (B.residueOnImage e) = maximalIdeal (B.plusImage e) := by
  have h := RingHom.ker_isMaximal_of_surjective _ (B.residue_onto e)
  exact IsLocalRing.eq_maximalIdeal h

theorem prime_image : IsUnit (p:B.plusImage e) := by
  simpa using B.prime_unit.map (B.imageEquiv e)

theorem prime_inverse : (p:Y)⁻¹ ∈ B.plusImage e := by
  obtain ⟨a,ha⟩ := (B.prime_image e).exists_left_inv
  have he : a.val * (p:Y) = 1 := by
    simpa using congrArg (B.plusImage e).subtype ha
  rw [← eq_inv_of_mul_eq_one_left he]
  exact a.property

def b : B.plusImage e := (⟨(p:Y)⁻¹,B.prime_inverse e⟩ : B.plusImage e) * B.j e B.s

theorem scaled_b : (p:B.plusImage e) * B.b e = B.j e B.s := by
  let a : B.plusImage e := ⟨_,B.prime_inverse e⟩
  have hp : (p:Y) ≠ 0 := by simpa using ((B.prime_image e).map (B.plusImage e).subtype).ne_zero
  have he : (p:B.plusImage e) * a = 1 := Subtype.ext (by simpa [a] using mul_inv_cancel₀ hp)
  exact (mul_assoc _ a _).symm.trans (by rw [he,one_mul])

theorem b_val : (B.b e).val = B.k e B.s / p := by
  change (p:Y)⁻¹ * B.k e B.s = _
  rw [div_eq_mul_inv,mul_comm]

theorem b_kernel : RingHom.ker (B.residueOnImage e) = Ideal.span {B.b e} := by
  rw [B.image_kernel,← B.scaled_b,Ideal.span_singleton_mul_left_unit (B.prime_image e)]

theorem b_irreducible : Irreducible (B.b e) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    ((B.image_maximal e).symm.trans (B.b_kernel e))

theorem b_complete : IsAdicComplete (Ideal.span {B.b e}) (B.plusImage e) := by
  rw [← B.b_kernel,B.image_maximal]
  exact B.complete_image e

theorem j_complete : IsAdicComplete (Ideal.span {B.j e B.s}) (B.plusImage e) := by
  rw [← B.image_kernel,B.image_maximal]
  exact B.complete_image e

variable [Fact p.Prime] {G : Type a} [Group G] (H : B.Operations G)

theorem equivariant_j (g : G) (a : R) :
    H.fractionAction g (B.k (RingEquiv.refl _) a) = B.k (RingEquiv.refl _) (H.onR g a) := by
  change H.onFraction g (B.into (B.embed a)) = B.into (B.embed (H.onR g a))
  rw [H.onFraction_into]
  exact congrArg B.into (H.onPlus_embed g a)

theorem preserved (g : G) (x : B.Frac) (hx : x ∈ B.plusImage (RingEquiv.refl _)) :
    H.fractionAction g x ∈ B.plusImage (RingEquiv.refl _) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨H.action g a,(H.onFraction_into g a).symm⟩

end BUFM.Periods.IntegralDatum

end
end


-- PDMove
section


/-! # Invariance of the logarithms and the divided series under a change of field -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}

variable {L : Type*} [Field L] (e : E ≃+* L) {D' : Subring L}
    (h : ∀ x, e x ∈ D' ↔ x ∈ D)

include h in
theorem change_series (k : W →+* E) (q : W) (f : ℕ → W) (x : E) :
    Expands D k q f x ↔ Expands D' (e.toRingHom.comp k) q f (e x) := by
  have he (n : ℕ) (b : E) :
      x = (∑ i ∈ range n, term k q f i) + k q ^ n * b ↔
      e x = (∑ i ∈ range n, term (e.toRingHom.comp k) q f i) + e (k q) ^ n * e b := by
    rw [← e.injective.eq_iff]
    simp only [map_add,map_mul,map_pow,map_sum,term,map_div₀,map_natCast,RingHom.comp_apply,
      RingEquiv.coe_toRingHom]
    rfl
  constructor
  · intro hx n
    obtain ⟨b,hb,eq⟩ := hx n
    exact ⟨e b,(h _).2 hb,(he _ _).mp eq⟩
  intro hx n
  obtain ⟨b,hb,eq⟩ := hx n
  obtain ⟨a,rfl⟩ := e.surjective b
  exact ⟨a,(h _).1 hb,(he _ _).mpr eq⟩

include h in
theorem change_log (a b x : E)
    (hx : ∀ n : ℕ, ∃ z ∈ D, x + ∑ i ∈ range n, a^i / (i:E) = b^n * z) :
    ∀ n : ℕ, ∃ z ∈ D', e x + ∑ i ∈ range n, (e a)^i / (i:L) = (e b)^n * z := by
  intro n
  obtain ⟨z,hz,eq⟩ := hx n
  exact ⟨e z,(h _).2 hz,by
    simpa only [map_add,map_sum,map_div₀,map_pow,map_natCast,map_mul] using congrArg e eq⟩

end BUFM.Periods.SeriesRing

namespace BUFM.Periods.IntegralDatum
universe u v w
variable {p : ℕ} {R : Type u} [CommRing R] {K : Type v} [Field K] {Y : Type w} [Field Y]
    (B : IntegralDatum p R K) (e : B.Frac ≃+* Y)

theorem mem_plus (x : B.Frac) : e x ∈ B.plusImage e ↔ x ∈ B.plusImage (RingEquiv.refl _) := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,e.injective h⟩
  rintro ⟨a,rfl⟩
  exact ⟨a,rfl⟩

theorem uniformizer (t : B.plusImage (RingEquiv.refl _)) (ht : Irreducible t) :
    ∃ s : B.plusImage e, s.val = e t.val ∧ Irreducible s := by
  let d := ((B.imageEquiv (RingEquiv.refl _)).symm.trans (B.imageEquiv e))
  refine ⟨d t,?_,(MulEquiv.irreducible_iff d).mpr ht⟩
  obtain ⟨a,rfl⟩ := (B.imageEquiv (RingEquiv.refl _)).surjective t
  rw [show d ((B.imageEquiv (RingEquiv.refl _)) a) = B.imageEquiv e a from
    congrArg (B.imageEquiv e) (RingEquiv.symm_apply_apply _ a)]
  rfl

end BUFM.Periods.IntegralDatum

end
end


-- AwayLift
section



/-! # Extension to the localization at a single period -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}


variable {A : Subring E} {t : E}
    {R : Type v} [CommRing R]

theorem away_lift (ht : t ∈ A) (hn : t ≠ 0) (g : A →+* R) (hg : IsUnit (g ⟨t,ht⟩)) :
    ∃ φ : away A t ht →+* R, ∀ a : A, φ (Subring.inclusion (into_away ht) a) = g a := by
  let B := away A t ht
  let f : A →+* B := Subring.inclusion (into_away ht)
  letI : Algebra A B := f.toAlgebra
  let u : A := ⟨t,ht⟩
  haveI : IsLocalization.Away u B := by
    refine IsLocalization.Away.mk u (t_unit ht hn) ?_ ?_
    · intro s
      obtain ⟨n,e⟩ := s.prop
      refine ⟨n,⟨_,e⟩,?_⟩
      apply (show Function.Injective B.subtype from Subtype.val_injective)
      rw [map_mul,map_pow]
      exact mul_comm _ _
    · intro a b h
      have e : a = b := Subtype.ext (congrArg B.subtype h)
      exact ⟨0,by rw [e]⟩
  exact ⟨IsLocalization.Away.lift u hg,fun a ↦ IsLocalization.Away.lift_eq u hg a⟩


end BUFM.Periods.SeriesRing

end
end


-- MonomialTransport
section


/-! # Uniqueness gives equivariance of transport under monomial symmetries -/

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

def symmetry (c : Root m J) (s : Equiv.Perm J) (p : State J) : State J :=
  (p.1,p.2.1,monomial c s p.2.2)

include h in
theorem symmetric_deriv {f : ℝ → State J} {t : ℝ}
    (g : HasDerivWithinAt f (field m (f t)) times t) :
    HasDerivWithinAt (fun a ↦ symmetry c s (f a)) (field m (symmetry c s (f t))) times t := by
  obtain ⟨hd,ht,hy⟩ := parts g
  unfold field symmetry
  rw [diagonal_velocity c s h]
  apply hd.prodMk
  apply ht.prodMk
  apply hasDerivWithinAt_pi.mpr
  intro i
  exact (hasDerivWithinAt_pi.mp hy (s i)).const_smul (c.val i)

variable (hc : Fintype.card J = m)
include h hc in
theorem symmetric_relay {w : ℂ} (hz : Edge m z w) (hx : x ≠ 0) (he : form m z x = 0) :
    relay m z w (monomial c s x) = monomial c s (relay m z w x) := by
  have h₀ := lifted hc hz hx he
  have e : Regular (field m) (w-z,z,monomial c s x)
      (fun t ↦ symmetry c s (liftPath m (w-z) z x t)) := by
    refine ⟨⟨congrArg (symmetry c s) h₀.init,fun t ht ↦ symmetric_deriv c s h (h₀.velocity t ht)⟩,?_⟩
    intro t ht
    have q := regular_path hc hz hx he t ht
    exact smooth_field hc q.1 (monomial_ne c s q.2)
  exact congrArg (fun p : State J ↦ p.2.2) e.endpoint


end Hypersurface

end BUFM.Transport
end

end
