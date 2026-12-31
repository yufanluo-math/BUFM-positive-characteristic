import MorseFibre
import CoreBatch00621
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module


-- SphereSweep
section




/-! # Projection of a transverse disk under the half-turn -/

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

namespace Sweep

theorem chord (s y : Sphere E) :
    2 * ⟪s.val, s.val-y.val⟫ = ‖s.val-y.val‖^2 := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, norm_sphere,norm_sphere]
  ring

theorem normal {s y : Sphere E} (hy : y ≠ s) :
    ∃ u : Sphere E, 0 < ⟪s.val,u.val⟫ ∧
      y.val = s.val - (2 * ⟪s.val,u.val⟫) • u.val := by
  let d := s.val - y.val
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (mt Subtype.ext (Ne.symm hy)))
  let u : Sphere E := ⟨‖d‖⁻¹ • d, by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr hd),inv_mul_cancel₀ hd.ne']⟩
  have e : 2 * ⟪s.val,u.val⟫ = ‖d‖ := by
    change 2 * ⟪s.val,‖d‖⁻¹ • d⟫ = _
    rw [real_inner_smul_right,mul_left_comm]
    have h : 2 * ⟪s.val,d⟫ = ‖d‖^2 := chord _ _
    rw [h,sq,inv_mul_cancel_left₀ hd.ne']
  refine ⟨u,by linarith,?_⟩
  rw [e]
  change y.val = s.val - ‖d‖ • ‖d‖⁻¹ • d
  rw [smul_inv_smul₀ hd.ne']
  exact (sub_sub_cancel _ _).symm

theorem radius {s y u : Sphere E} (hu : 0 ≤ ⟪s.val,u.val⟫)
    (e : y.val = s.val - (2 * ⟪s.val,u.val⟫) • u.val) :
    ‖s.val-y.val‖ = 2 * ⟪s.val,u.val⟫ := by
  rw [e,sub_sub_cancel,norm_smul,norm_sphere,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) hu)]

theorem unique {s y u v : Sphere E} (ne : y ≠ s)
    (hu : 0 ≤ ⟪s.val,u.val⟫) (hv : 0 ≤ ⟪s.val,v.val⟫)
    (eu : y.val = s.val - (2 * ⟪s.val,u.val⟫) • u.val)
    (ev : y.val = s.val - (2 * ⟪s.val,v.val⟫) • v.val) : u = v := by
  have h : 0 < ‖s.val-y.val‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (mt Subtype.ext (Ne.symm ne)))
  have e := eu.symm.trans ev
  rw [←radius hu eu,←radius hv ev] at e
  have ee := congrArg (fun w ↦ s.val - w) e
  simp only [sub_sub_cancel] at ee
  exact Subtype.ext (smul_right_injective _ h.ne' ee)

end Sweep

end Pair

end BUFM.Singular

end
end


-- HalfTurn
section


/-! # A simple normal disk sweeps the entire vanishing sphere once -/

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

structure Hemisphere (s : Sphere E) (n : ℕ) where
  param : C(Simplex (n+1),Sphere E)
  positive : ∀ x, 0 ≤ ⟪s.val,(param x).val⟫
  covers : ∀ u : Sphere E, 0 ≤ ⟪s.val,u.val⟫ → ∃ x, param x = u
  one : Function.Injective param
  rim : ∀ x, Rim x ↔ ⟪s.val,(param x).val⟫ = 0

namespace Hemisphere
variable {n : ℕ} {s : Sphere E} (P : Hemisphere s n)
    {g : C(Simplex (n+1),Sphere E)}

def Sweeps (P : Hemisphere s n) (g : C(Simplex (n+1),Sphere E)) :=
  ∀ x, (g x).val = s.val - (2 * ⟪s.val,(P.param x).val⟫) • (P.param x).val

theorem at_edge (h : P.Sweeps g) (x : Simplex (n+1)) :
    Rim x ↔ g x = s := by
  rw [P.rim x]
  constructor
  · intro e
    apply Subtype.ext
    rw [h x,e,mul_zero,zero_smul,sub_zero]
  intro e
  have v := Sweep.radius (P.positive x) (h x)
  rw [e,sub_self,norm_zero] at v
  linarith

theorem collapses (h : P.Sweeps g) : Collapses g s where
  boundary x := (P.at_edge h x).mp
  onto y := by
    by_cases e : y = s
    · exact ⟨_,((P.at_edge h _).mp (edgePoint_mem n)).trans e.symm⟩
    obtain ⟨u,hu,he⟩ := Sweep.normal e
    obtain ⟨x,hx⟩ := P.covers u hu.le
    exact ⟨x,Subtype.ext (by rw [h x,hx,he])⟩
  separates x y e := by
    by_cases ex : g x = s
    · exact Or.inr ⟨(P.at_edge h x).mpr ex,(P.at_edge h y).mpr (e.symm.trans ex)⟩
    apply Or.inl
    exact P.one (Sweep.unique ex (P.positive x) (P.positive y) (h x) (by rw [e,h y]))

end Hemisphere

end Pair

end BUFM.Singular

end
end


-- NormalDisk
section


/-! # Variation on one transverse disk in a Morse neighbourhood -/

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
variable {X : Type v} [TopologicalSpace X] {U : Set X} {f : C(X,X)}
    {r : C(U,Sphere E)} {n : ℕ}

structure Transverse (U : Set X) (f : C(X,X)) (r : C(U,Sphere E)) (n : ℕ) where
  axis : Sphere E
  direction : Hemisphere axis n
  disk : C(Simplex (n+1),U)
  translate : C(Simplex (n+1),U)
  rim : HasBoundaryIn (interior U)ᶜ ((inclusion U).comp disk)
  fixedAxis : ∀ x, r (disk x) = axis
  moves : f.comp ((inclusion U).comp disk) = (inclusion U).comp translate
  sweep : direction.Sweeps (r.comp translate)

namespace Transverse
variable (D : Transverse U f r n) (h : Fixed (interior U)ᶜ f)

def normal : Relative (interior U)ᶜ n := diskClass _ D.rim

include h in
theorem boundary : SameBoundary D.translate D.disk := by
  intro x hx
  apply Subtype.ext
  change ((inclusion U).comp D.translate) x = ((inclusion U).comp D.disk) x
  rw [←D.moves]
  exact h _ (D.rim x hx)

theorem generator (H₀ : SphereClass n) (ω : ℤ ≃+ H (Sphere E) n)
    {j : C(Sphere E,X)} (hj : (inclusion U).Homotopic (j.comp r)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ h.variation n D.normal = ε • push n j (ω 1) := by
  have e := D.boundary h
  have h' := D.direction.collapses D.sweep
  obtain ⟨ε,he,hv⟩ := h'.sign H₀ ω (e.image r) D.fixedAxis
  refine ⟨ε,he,?_⟩
  rw [normal,h.evaluate e D.moves D.rim,push_homotopic hj,push_comp,push_doublet,hv,map_zsmul]

end Transverse

end Pair

end BUFM.Singular

end
end


-- TangentDisk
section


/-! # The normal disk to the real sphere inside the Morse fibre -/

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
namespace Tangent
variable {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : a^2 = 1)

def ortho (s u : Sphere E) : E := u.val - ⟪s.val,u.val⟫ • s.val

theorem perp (s u : Sphere E) : ⟪s.val,ortho s u⟫ = 0 := by
  rw [ortho,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_sphere]
  ring

theorem square (s u : Sphere E) : ‖ortho s u‖^2 = 1 - ⟪s.val,u.val⟫^2 := by
  rw [ortho,norm_sub_sq_real,real_inner_smul_right,real_inner_comm u.val s.val,
    norm_smul,norm_sphere,norm_sphere,Real.norm_eq_abs,mul_one,sq_abs]
  ring

def tangent (r a : ℝ) (s u : Sphere E) := (-a*r) • ortho s u

include ha in
theorem radius (s u : Sphere E) : ‖tangent r a s u‖ ^ 2 = r^2 * (1 - ⟪s.val,u.val⟫^2) := by
  rw [tangent,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_pow,neg_sq,ha,one_mul,square]

include ha hr in
theorem bound (s u : Sphere E) : ‖tangent r a s u‖ ≤ r := by
  have h := radius (r:=r) ha s u
  nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg ⟪s.val,u.val⟫)]

def atPole (hr : 0 < r) (ha : a^2 = 1) (s : Sphere E) : C(Sphere E,Fibre E r) where
  toFun u :=
    let y := tangent r a s u
    ⟨(length y • s.val,y),norm_length s y,by
      rw [real_inner_smul_left]
      change length y * ⟪s.val,(-a*r) • ortho s u⟫ = 0
      rw [real_inner_smul_right,perp,mul_zero,mul_zero],bound hr ha s u⟩
  continuous_toFun := by
    have ht : Continuous (tangent r a s) :=
      (continuous_subtype_val.sub ((continuous_const.inner continuous_subtype_val).smul
        continuous_const)).const_smul _
    have hl : Continuous (fun u ↦ length (tangent r a s u)) :=
      (continuous_const.add (ht.norm.pow 2)).sqrt
    exact ((hl.smul continuous_const).prodMk ht).subtype_mk _

theorem fixed (s u : Sphere E) : axis (atPole hr ha s u) = s := by
  apply Subtype.ext
  let y := tangent r a s u
  have h : 0 < length y := by unfold length; positivity
  change ‖length y • s.val‖⁻¹ • length y • s.val = s.val
  rw [norm_smul,norm_sphere,mul_one,Real.norm_eq_abs,abs_of_pos h,inv_smul_smul₀ h.ne']

theorem rim (s u : Sphere E) (e : ⟪s.val,u.val⟫ = 0) :
    ‖(atPole hr ha s u).val.2‖ = r := by
  change ‖tangent r a s u‖ = r
  have h := radius (r:=r) ha s u
  rw [e] at h
  nlinarith [norm_nonneg (tangent r a s u)]

end Tangent

end Pair

end BUFM.Singular

end
end


-- GeodesicTurn
section



/-! # The spherical projection of the radial geodesic rotation -/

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
namespace Tangent
variable {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : a^2 = 1)

/-- Cosine and sine in the geodesic rotation of angle
a * 2 arccos (norm y / r), a = ±1, written without singular denominators. -/
def projected (a : ℝ) (z : Fibre E r) : E :=
  let t := (‖z.val.2‖/r)^2
  (2*t-1) • (axis z).val + (a*2*Real.sqrt (1-t)/r) • z.val.2

theorem half_turn (s u : Sphere E) (hu : 0 ≤ ⟪s.val,u.val⟫) :
    projected a (atPole hr ha s u) =
      s.val - (2 * ⟪s.val,u.val⟫) • u.val := by
  let c := ⟪s.val,u.val⟫
  have e : (‖(atPole hr ha s u).val.2‖/r)^2 = 1-c^2 := by
    change (‖tangent r a s u‖ / r) ^ 2 = _
    rw [div_pow,radius ha,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne')]
  have k : (a*2*c/r)*(-a*r) = -(2*c) := by
    rw [div_mul_eq_mul_div,←mul_assoc _ (-a) r, mul_div_cancel_right₀ _ hr.ne']
    calc
      _ = -(2*c)*a^2 := by ring
      _ = _ := by rw [ha,mul_one]
  unfold projected
  rw [e]
  dsimp only
  rw [sub_sub_cancel,Real.sqrt_sq (show 0 ≤ c from hu),fixed]
  change (2 * (1-c^2) - 1) • s.val + (a*2*c/r) • (-a*r) •
    (u.val - c • s.val) = s.val - (2*c) • u.val
  rw [smul_smul,k]
  module

end Tangent

end Pair

end BUFM.Singular

end
end


-- RotationScalars
section


/-! # A path of explicit rotations with no division by the tangent radius -/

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

def cosine (a r : ℝ) := 1-2*(a*r)^2
def sineFactor (a r : ℝ) := 2*a*Real.sqrt (1-(a*r)^2)

theorem circle {a r : ℝ} (h : (a*r)^2 ≤ 1) :
    cosine a r ^ 2 + sineFactor a r ^ 2 * r^2 = 1 := by
  unfold cosine sineFactor
  rw [mul_pow (2*a),Real.sq_sqrt (sub_nonneg.mpr h)]
  ring

theorem sweep_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ R) (hk : |k| ≤ 1)
    (hR : 0 < R) : (k/R*r)^2 ≤ 1 := by
  rw [← sq_abs,abs_mul,abs_div,abs_of_pos hR,abs_of_nonneg hr]
  have h : |k|/R*r ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hR,one_mul]
    exact (mul_le_of_le_one_left hr hk).trans hr'
  exact pow_le_one₀ (by positivity) h

include hR hk in
theorem law (z : Fibre E R) :
    cosine (k/R) ‖z.val.2‖ ^ 2 + sineFactor (k/R) ‖z.val.2‖ ^ 2 * ‖z.val.2‖^2 = 1 :=
  circle (sweep_bound (norm_nonneg _) z.prop.2.2 hk hR)

theorem change_sign (k r : ℝ) :
    cosine (-k/R) r = cosine (k/R) r ∧ sineFactor (-k/R) r = -sineFactor (k/R) r := by
  simp [cosine,sineFactor,neg_div]

theorem scalar_law (hk : |k| ≤ 1) : cosine k 1 ^ 2 + sineFactor k 1 ^ 2 = 1 := by
  have h := circle (r:=1) (a:=k) (by rw [mul_one,←sq_abs]; exact pow_le_one₀ (abs_nonneg _) hk)
  simpa using h

end Rotation

end Pair

end BUFM.Singular

end
end


-- OrthogonalMotion
section


/-! # Two-vector computations in the real quadratic model -/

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

variable {x y : E}

def combine (a b : ℝ) (x y : E) := a • x + b • y

theorem norm_sq (h : ⟪x,y⟫ = 0) (a b : ℝ) :
    ‖combine a b x y‖^2 = a^2 * ‖x‖^2 + b^2 * ‖y‖^2 := by
  rw [combine,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,h,
    mul_zero,mul_zero,mul_zero,add_zero,norm_smul,norm_smul,mul_pow,mul_pow,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]

theorem cross (h : ⟪x,y⟫ = 0) (a b c d : ℝ) :
    ⟪combine a b x y,combine c d x y⟫ = a*c*‖x‖^2 + b*d*‖y‖^2 := by
  simp only [combine,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,h,real_inner_comm x y]
  ring

theorem recover (a b c d : ℝ) (e : a*d-b*c = 1) (x y : E) :
    combine d (-b) (combine a b x y) (combine c d x y) = x ∧
    combine (-c) a (combine a b x y) (combine c d x y) = y := by
  unfold combine
  constructor
  · calc
      _ = (a*d-b*c) • x := by module
      _ = _ := by rw [e,one_smul]
  calc
    _ = (a*d-b*c) • y := by module
    _ = _ := by rw [e,one_smul]

theorem rotated {a b : ℝ} (h : ⟪x,y⟫ = 0) (hx : ‖x‖ = 1)
    (e : a^2 + b^2 * ‖y‖^2 = 1) :
    ‖combine a b x y‖ = 1 ∧ ‖combine (-(b * ‖y‖^2)) a x y‖ = ‖y‖ ∧
    ⟪combine a b x y,combine (-(b * ‖y‖^2)) a x y⟫ = 0 := by
  have u := norm_sq h a b
  rw [hx,one_pow,mul_one,e] at u
  have v : ‖combine (-(b * ‖y‖^2)) a x y‖ ^ 2 = ‖y‖^2 := by
    rw [norm_sq h,hx]
    calc
      _ = (a^2 + b^2 * ‖y‖^2)*‖y‖^2 := by ring
      _ = _ := by rw [e,one_mul]
  refine ⟨?_,?_,?_⟩
  · nlinarith [norm_nonneg (combine a b x y)]
  · nlinarith [norm_nonneg (combine (-(b * ‖y‖^2)) a x y),norm_nonneg y]
  rw [cross h,hx]
  ring

end Rotation

end Pair

end BUFM.Singular

end
end


-- MorseMotion
section


/-! # Rotation in the unit tangent coordinates of the Morse fibre -/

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

theorem axial (z : Fibre E R) : ⟪(axis z).val,z.val.2⟫ = 0 := by
  change ⟪‖z.val.1‖⁻¹ • z.val.1,z.val.2⟫ = 0
  rw [real_inner_smul_left,z.prop.2.1,mul_zero]

theorem first (z : Fibre E R) : length z.val.2 • (axis z).val = z.val.1 := by
  rw [length_value]
  exact smul_inv_smul₀ (positive z).ne' z.val.1

def q (k : ℝ) (z : Fibre E R) :=
  combine (cosine (k/R) ‖z.val.2‖) (sineFactor (k/R) ‖z.val.2‖) (axis z).val z.val.2

def v (k : ℝ) (z : Fibre E R) :=
  combine (-(sineFactor (k/R) ‖z.val.2‖ * ‖z.val.2‖^2))
    (cosine (k/R) ‖z.val.2‖) (axis z).val z.val.2

include hR hk in
theorem is_frame (z : Fibre E R) :
    ‖q k z‖ = 1 ∧ ‖v k z‖ = ‖z.val.2‖ ∧ ⟪q k z,v k z⟫ = 0 :=
  rotated (axial z) (norm_sphere (axis z)) (law hR hk z)

def slide (hR : 0 < R) (hk : |k| ≤ 1) (z : Fibre E R) : Fibre E R := by
  have h := is_frame hR hk z
  let s : Sphere E := ⟨q k z,by rw [Metric.mem_sphere,dist_zero_right,h.1]⟩
  refine ⟨(length (v k z) • q k z,v k z),norm_length s _,?_,h.2.1.trans_le z.prop.2.2⟩
  rw [real_inner_smul_left,h.2.2,mul_zero]

theorem slide_axis (z : Fibre E R) : (axis (slide hR hk z)).val = q k z := by
  change ‖length (v k z) • q k z‖⁻¹ • length (v k z) • q k z = _
  have hl : 0 < length (v k z) := by unfold length;positivity
  rw [norm_smul,(is_frame hR hk z).1,mul_one,Real.norm_eq_abs,abs_of_pos hl,
    inv_smul_smul₀ hl.ne']

theorem slide_v (z : Fibre E R) : (slide hR hk z).val.2 = v k z := rfl

theorem slide_zero (z : Fibre E R) : slide hR (k:=0) (by simp) z = z := by
  apply Subtype.ext
  change (length (v 0 z) • q 0 z,v 0 z) = z.val
  simp [q,v,combine,cosine,sineFactor,first]

theorem slide_continuous :
    Continuous (fun x : ℝ × Fibre E R ↦ (length (v x.1 x.2) • q x.1 x.2,v x.1 x.2)) := by
  have h : Continuous (fun x : ℝ × Fibre E R ↦ (axis x.2).val) :=
    (axis.continuous.comp continuous_snd).subtype_val
  have hl : Continuous (fun x : ℝ × Fibre E R ↦ v x.1 x.2) := by
    unfold v combine sineFactor cosine
    fun_prop
  have hq : Continuous (fun x : ℝ × Fibre E R ↦ q x.1 x.2) := by
    unfold q combine sineFactor cosine
    fun_prop
  unfold length
  exact (((continuous_const.add (hl.norm.pow 2)).sqrt).smul hq).prodMk hl

end Rotation

end Pair

end BUFM.Singular

end
end


-- RotationInverse
section


/-! # Inverting the time slices of the local transport -/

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

theorem back {j : ℝ} (hj : |j| ≤ 1) (he : j = -k) (z : Fibre E R) :
    slide hR hj (slide hR hk z) = z := by
  subst j
  have e := change_sign (R:=R) k ‖z.val.2‖
  let a := cosine (k/R) ‖z.val.2‖
  let b := sineFactor (k/R) ‖z.val.2‖
  have hd : a*a - b * (-(b*‖z.val.2‖^2)) = 1 := by
    rw [mul_neg,sub_neg_eq_add,←mul_assoc b,←sq,←sq]
    exact law hR hk z
  have h := recover _ _ _ _ hd (axis z).val z.val.2
  have eq : q (-k) (slide hR hk z) = (axis z).val := by
    unfold q
    rw [slide_v,slide_axis,(is_frame hR hk z).2.1,e.1,e.2]
    exact h.1
  have ev : v (-k) (slide hR hk z) = z.val.2 := by
    unfold v
    rw [slide_v,slide_axis,(is_frame hR hk z).2.1,e.1,e.2,neg_mul]
    exact h.2
  apply Subtype.ext
  change (length (v (-k) _) • q (-k) _,v (-k) _) = z.val
  rw [eq,ev,first]

theorem fixed_continuous : Continuous (slide (E:=E) hR hk) := by
  exact (slide_continuous.comp ((continuous_const (y:=k)).prodMk continuous_id)).subtype_mk _

def homeo (hR : 0 < R) (hk : |k| ≤ 1) : Fibre E R ≃ₜ Fibre E R where
  toFun := slide hR hk
  invFun := slide hR (k:=-k) (by rwa [abs_neg])
  left_inv := back hR hk _ rfl
  right_inv := back hR _ hk (neg_neg _).symm
  continuous_toFun := fixed_continuous _ _
  continuous_invFun := fixed_continuous _ _

end Rotation

end Pair

end BUFM.Singular

end
end


-- QuadricMotion
section


/-! # A full circuit around the critical value of the quadratic map -/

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

def phase (c d : ℝ) (z : E × E) : E × E :=
  (combine c (-d) z.1 z.2,combine d c z.1 z.2)

def parameter (k : ℝ) :=
  (cosine k 1 ^ 2 - sineFactor k 1 ^ 2,2 * cosine k 1 * sineFactor k 1)

def value (z : E × E) : ℝ × ℝ := (‖z.1‖^2 - ‖z.2‖^2,2 * ⟪z.1,z.2⟫)

def size (z : E × E) : ℝ := ‖z.1‖^2 + ‖z.2‖^2

def motion (hR : 0 < R) (hk : |k| ≤ 1) (z : Fibre E R) : E × E :=
  phase (cosine k 1) (sineFactor k 1) (slide hR hk z).val

theorem level (z : Fibre E R) : value (motion hR hk z) = parameter k := by
  have h (w : Fibre E R) (c d : ℝ) :
      value (phase c d w.val) = (c^2-d^2,2*c*d) := by
    have e := w.prop.2.1
    apply Prod.ext
    · simp only [value,phase,norm_sq e,w.prop.1]
      ring
    simp only [value,phase,cross e,w.prop.1]
    ring
  exact h _ _ _

theorem conserved (z : Fibre E R) : size (motion hR hk z) = 1 + 2 * ‖z.val.2‖^2 := by
  have h (w : Fibre E R) (c d : ℝ) (hc : c^2+d^2=1) :
      size (phase c d w.val) = 1 + 2 * ‖w.val.2‖^2 := by
    simp only [size,phase,norm_sq w.prop.2.1,w.prop.1]
    calc
      _ = (c^2+d^2) * (1+2*‖w.val.2‖^2) := by ring
      _ = _ := by rw [hc,one_mul]
  rw [motion,h _ _ _ (scalar_law hk),slide_v,(is_frame hR hk z).2.1]

theorem closed_parameter (hk : |k| ≤ 1) : (parameter k).1^2 + (parameter k).2^2 = 1 := by
  calc
    _ = (cosine k 1 ^ 2 + sineFactor k 1 ^ 2)^2 := by unfold parameter;ring
    _ = _ := by rw [scalar_law hk,one_pow]

theorem start (z : Fibre E R) :
    motion hR (k:=0) (by simp) z = z.val := by
  rw [motion,slide_zero]
  simp [phase,combine,cosine,sineFactor]

theorem ends (z : Fibre E R) :
    motion hR (k:=1) (by simp) z = (-(slide hR (k:=1) (by simp) z).val.1,
      -(slide hR (k:=1) (by simp) z).val.2) := by
  have h : cosine 1 1 = -1 := by norm_num [cosine]
  simp [motion,h,phase,combine,sineFactor]

end Rotation

end Pair

end BUFM.Singular

end
end


-- QuadricReturn
section


/-! # The local return as a homeomorphism of the truncated smooth fibre -/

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

def minus (z : Fibre E R) : Fibre E R :=
  ⟨(-z.val.1,-z.val.2),by rw [norm_neg,norm_neg,z.prop.1],
    by rw [inner_neg_left,inner_neg_right,z.prop.2.1,neg_zero,neg_zero],
    by rw [norm_neg];exact z.prop.2.2⟩

theorem involutive (z : Fibre E R) : minus (minus z) = z :=
  Subtype.ext (Prod.ext (neg_neg _) (neg_neg _))

def antipode (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : ℝ) :
    Fibre E R ≃ₜ Fibre E R where
  toFun := minus
  invFun := minus
  left_inv := involutive
  right_inv := involutive
  continuous_toFun := (continuous_subtype_val.fst.neg.prodMk
    continuous_subtype_val.snd.neg).subtype_mk _
  continuous_invFun := (continuous_subtype_val.fst.neg.prodMk
    continuous_subtype_val.snd.neg).subtype_mk _

def twist (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hR : 0 < R) :
    Fibre E R ≃ₜ Fibre E R :=
  (homeo hR (k:=1) (by simp)).trans (antipode E R)

theorem arrives (z : Fibre E R) : motion hR (k:=1) (by simp) z = (twist E hR z).val :=
  ends hR z

theorem projection (z : Fibre E R) : (axis (twist E hR z)).val = Tangent.projected (-1) z := by
  have g (w : Fibre E R) : (axis (minus w)).val = -(axis w).val := by
    change ‖-w.val.1‖⁻¹ • -w.val.1 = -(‖w.val.1‖⁻¹ • w.val.1)
    rw [norm_neg,smul_neg]
  change (axis (minus (slide hR (k:=1) (by simp) z))).val = _
  rw [g,slide_axis]
  unfold q combine cosine sineFactor Tangent.projected
  have e : (1:ℝ)/R * ‖z.val.2‖ = ‖z.val.2‖/R := by ring
  rw [e,neg_add,←neg_smul,←neg_smul]
  congr 2 <;> ring

end Rotation

end Pair

end BUFM.Singular

end
end


-- BoundaryFrame
section


/-! # The boundary frame over the whole parameter disk -/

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

def cutoff (R : ℝ) := 1 + 2*R^2

def span (R : ℝ) (t : ℝ × ℝ) :=
  Real.sqrt (cutoff R + Real.sqrt (cutoff R ^ 2 - (t.1^2+t.2^2)))

def aa (R : ℝ) (t : ℝ × ℝ) := (span R t + t.1 / span R t)/2
def bb (R : ℝ) (t : ℝ × ℝ) := t.2 / (2 * span R t)
def dd (R : ℝ) (t : ℝ × ℝ) := (span R t - t.1 / span R t)/2

theorem span_pos (R : ℝ) (t : ℝ × ℝ) : 0 < span R t := by unfold span cutoff;positivity

include hR in
theorem on_circle {t : ℝ × ℝ} (h : t.1^2 + t.2^2 = 1)
    {l : ℝ} (hl : 0 < l) (he : l^2 = 1+R^2) :
    span R t = l+R := by
  have e : cutoff R ^ 2 - (t.1^2+t.2^2) = (2*l*R)^2 := by
    unfold cutoff
    rw [h,mul_pow,mul_pow,he]
    ring
  have e' : cutoff R + 2*l*R = (l+R)^2 := by
    unfold cutoff
    nlinarith
  unfold span
  rw [e,Real.sqrt_sq (by positivity),e',Real.sqrt_sq (by positivity)]

include hR hk in
theorem entries {l : ℝ} (hl : 0 < l) (he : l^2 = 1+R^2) :
    let c := cosine k 1
    let d := sineFactor k 1
    aa R (parameter k) = l*c^2 + R*d^2 ∧
    bb R (parameter k) = (l-R)*c*d ∧
    dd R (parameter k) = l*d^2 + R*c^2 := by
  have de : (l+R)⁻¹ = l-R := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith
  have e (c d : ℝ) (g : c^2+d^2 = 1) :
      (l+R+(c^2-d^2)/(l+R))/2 = l*c^2 + R*d^2 ∧
      2*c*d/(2*(l+R)) = (l-R)*c*d ∧
      (l+R-(c^2-d^2)/(l+R))/2 = l*d^2 + R*c^2 := by
    simp only [div_eq_mul_inv,mul_inv_rev,de]
    constructor
    · linear_combination -(l+R)/2*g
    refine ⟨by ring,?_⟩
    linear_combination -(l+R)/2*g
  unfold aa bb dd
  rw [on_circle hR (closed_parameter hk) hl he]
  exact e _ _ (scalar_law hk)

end Rotation

end Pair

end BUFM.Singular

end
end


-- BoundaryAgreement
section


/-! # Agreement of the local motion with the boundary frame -/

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

def surround (R : ℝ) (t : ℝ × ℝ) (q w : E) : E × E :=
  (combine (aa R t) (bb R t) q w,combine (bb R t) (dd R t) q w)

def exterior (R : ℝ) (t : ℝ × ℝ) (z : Fibre E R) :=
  surround R t (axis z).val (R⁻¹ • z.val.2)

include hR in
theorem slopes (k : ℝ) :
    cosine (k/R) R = cosine k 1 ∧ sineFactor (k/R) R = sineFactor k 1 / R := by
  simp only [cosine,sineFactor,div_mul_cancel₀ _ hR.ne',mul_one]
  exact ⟨trivial,by ring⟩

include hR in
theorem match_axis (z : Fibre E R) (hz : ‖z.val.2‖ = R) :
    q k z = combine (cosine k 1) (sineFactor k 1) (axis z).val (R⁻¹ • z.val.2) ∧
    v k z = R • combine (-(sineFactor k 1)) (cosine k 1) (axis z).val (R⁻¹ • z.val.2) := by
  rw [q,v,hz,(slopes hR k).1,(slopes hR k).2]
  unfold combine
  constructor
  · rw [smul_smul,div_eq_mul_inv]
  rw [smul_add,smul_smul,smul_smul,smul_smul]
  have h : ∀ d : ℝ, -(d/R * R^2) = R * (-d) := by
    intro d
    field_simp
    ring
  rw [h,mul_comm R (cosine k 1),mul_inv_cancel_right₀ hR.ne']

theorem agreement (z : Fibre E R) (hz : ‖z.val.2‖ = R) :
    motion hR hk z = exterior R (parameter k) z := by
  have he : length z.val.2 ^ 2 = 1+R^2 := by rw [length_sq,hz]
  have hl : 0 < length z.val.2 := by unfold length;positivity
  obtain ⟨e,f,g⟩ := entries hR hk hl he
  have h : length (v k z) = length z.val.2 := by
    unfold length
    rw [(is_frame hR hk z).2.1]
  change phase _ _ (length (v k z) • q k z,v k z) = _
  rw [h,(match_axis hR z hz).1,(match_axis hR z hz).2]
  unfold exterior surround
  rw [e,f,g]
  simp only [phase, Prod.mk.injEq, combine]
  constructor <;> module

theorem rim_fixed (z : Fibre E R) (hz : ‖z.val.2‖ = R) : twist E hR z = z := by
  have e : parameter 0 = parameter 1 := by norm_num [parameter,sineFactor,cosine]
  apply Subtype.ext
  rw [← arrives, agreement hR _ _ hz,← e,← agreement hR (k:=0) (by simp) _ hz,start]

end Rotation

end Pair

end BUFM.Singular

end
end


-- BoundaryExtension
section


/-! # No degeneration of the boundary trivialization at the centre -/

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

def disc := {t : ℝ × ℝ | t.1^2+t.2^2 ≤ 1}

include hR in
theorem room {t : ℝ × ℝ} (ht : t ∈ disc) :
    0 < cutoff R ^ 2 - (t.1^2+t.2^2) := by
  have hc : 1 < cutoff R := by unfold cutoff; nlinarith
  change t.1^2 + t.2^2 ≤ 1 at ht
  nlinarith

theorem diagonal (R : ℝ) (t : ℝ × ℝ) :
    span R t ^ 2 = cutoff R + Real.sqrt (cutoff R ^ 2 - (t.1^2+t.2^2)) := by
  unfold span
  exact Real.sq_sqrt (by unfold cutoff; positivity)

include hR in
theorem balance {t : ℝ × ℝ} (ht : t ∈ disc) :
    (span R t ^ 2)^2 + (t.1^2 + t.2^2) = 2 * cutoff R * span R t ^ 2 := by
  rw [diagonal R t]
  have e := Real.sq_sqrt (room hR ht).le
  linear_combination e

include hR in
theorem reduced {t : ℝ × ℝ} (ht : t ∈ disc) :
    (t.1 / span R t)^2 + (t.2 / span R t)^2 = 2*cutoff R - span R t^2 := by
  rw [div_pow,div_pow,←add_div,div_eq_iff (pow_ne_zero _ (span_pos R t).ne')]
  linear_combination balance hR ht

include hR in
theorem frame_invertible {t : ℝ × ℝ} (ht : t ∈ disc) :
    0 < aa R t * dd R t - (bb R t)^2 := by
  have h := reduced hR ht
  have u : aa R t * dd R t - (bb R t)^2 = (span R t^2-cutoff R)/2 := by
    unfold aa dd bb
    linear_combination -h/4
  rw [u,diagonal R t,add_sub_cancel_left]
  exact div_pos (Real.sqrt_pos.mpr (room hR ht)) (by norm_num)

include hR in
theorem frame_size {t : ℝ × ℝ} (ht : t ∈ disc) :
    aa R t ^ 2 + bb R t ^ 2 + (bb R t ^ 2 + dd R t ^ 2) = cutoff R := by
  have h := reduced hR ht
  unfold aa bb dd
  linear_combination h/2

theorem frame_level (R : ℝ) (t : ℝ × ℝ) :
    aa R t^2 + bb R t^2 - (bb R t^2 + dd R t^2) = t.1 ∧
      2 * (aa R t * bb R t + bb R t * dd R t) = t.2 := by
  have hs := span_pos R t
  unfold aa bb dd
  constructor <;> field_simp <;> ring

end Rotation

end Pair

end BUFM.Singular

end
end


-- QuadricBlock
section


/-! # An explicit compact local model over the closed disk -/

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
open scoped unitInterval
section
variable {R k : ℝ} (hR : 0 < R) (hk : |k| ≤ 1)
open scoped unitInterval

abbrev Block (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : ℝ) :=
  {z : E × E // size z ≤ cutoff R ∧ value z ∈ disc}

include hR in
theorem boundary_size {q w : E} {t : ℝ × ℝ}
    (ht : t ∈ disc) (hq : ‖q‖ = 1) (hw : ‖w‖ = 1) (he : ⟪q,w⟫ = 0) :
    size (surround R t q w) = cutoff R := by
  simp only [surround,size,norm_sq he,hq,hw,one_pow,mul_one]
  exact frame_size hR ht

theorem boundary_value {q w : E} (t : ℝ × ℝ)
    (hq : ‖q‖ = 1) (hw : ‖w‖ = 1) (he : ⟪q,w⟫ = 0) :
    value (surround R t q w) = t := by
  apply Prod.ext
  · simp only [surround,value,norm_sq he,hq,hw,one_pow,mul_one]
    exact (frame_level R t).1
  simp only [surround,value,cross he,hq,hw,one_pow,mul_one]
  exact (frame_level R t).2

include hR in
theorem on_boundary (t : ↥disc) (z : Fibre E R) (hz : ‖z.val.2‖ = R) :
    size (exterior R t.val z) = cutoff R ∧ value (exterior R t.val z) = t.val := by
  have h : ‖R⁻¹ • z.val.2‖ = 1 := by
    rw [norm_smul,hz,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),inv_mul_cancel₀ hR.ne']
  have e : ⟪(axis z).val,R⁻¹ • z.val.2⟫ = 0 := by rw [real_inner_smul_right,axial,mul_zero]
  exact ⟨boundary_size hR t.prop (norm_sphere _) h e,boundary_value _ (norm_sphere _) h e⟩

end
variable {R : ℝ}
def faceAt (hR : 0 < R) (t : ↥disc) (z : Fibre E R) (hz : ‖z.val.2‖ = R) :
    Block E R :=
  ⟨exterior R t.val z,(on_boundary hR t z hz).1.le,by rw [(on_boundary hR t z hz).2];exact t.prop⟩

def unitVector (z : Fibre E R) : Block E R := by
  refine ⟨z.val,?_,?_⟩
  · rw [size,z.prop.1,cutoff]
    nlinarith [z.prop.2.2,norm_nonneg z.val.2]
  change (‖z.val.1‖^2 - ‖z.val.2‖^2)^2 + (2 * ⟪z.val.1,z.val.2⟫)^2 ≤ 1
  rw [z.prop.1,z.prop.2.1]
  norm_num

theorem time_le (s : I) : |s.val| ≤ 1 := (abs_of_nonneg s.prop.1).trans_le s.prop.2

def circlePoint (s : I) : ↥disc := ⟨parameter s.val,(closed_parameter (time_le s)).le⟩

def travel (hR : 0 < R) (s : I) (z : Fibre E R) : Block E R := by
  refine ⟨motion hR (time_le s) z,?_,?_⟩
  · rw [conserved,cutoff]
    nlinarith [z.prop.2.2,norm_nonneg z.val.2]
  rw [level]
  exact (circlePoint s).prop

variable (hR : 0 < R)
theorem at_rim (s : I) (z : Fibre E R) (hz : ‖z.val.2‖ = R) :
    travel hR s z = faceAt hR (circlePoint s) z hz := Subtype.ext (agreement hR (time_le s) z hz)

theorem at_start (z : Fibre E R) : travel hR 0 z = unitVector z :=
  Subtype.ext (start hR z)

theorem at_end (z : Fibre E R) : travel hR 1 z = unitVector (twist E hR z) :=
  Subtype.ext (arrives hR z)

end Rotation

end Pair

end BUFM.Singular

end
end


-- NormalChart
section


/-! # Reading the relative normal class directly from Morse coordinates -/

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
variable {X : Type v} [TopologicalSpace X] {U : Set X} {n : ℕ}

structure NormalChart (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Set X) (n : ℕ) where
  radius : ℝ
  pos : 0 < radius
  chart : Fibre E radius ≃ₜ U
  edge : ∀ z, ‖z.val.2‖ = radius → (chart z).val ∉ interior U
  sign : ℝ
  unit : sign ^ 2 = 1
  pole : Sphere E
  patch : Hemisphere pole n

namespace NormalChart
variable (D : NormalChart E U n)

def retract : C(U,Sphere E) := axis.comp ⟨D.chart.symm,D.chart.symm.continuous⟩

def disk : C(Simplex (n+1),U) :=
  (⟨D.chart,D.chart.continuous⟩ : C(Fibre E D.radius,U)).comp
    ((Tangent.atPole D.pos D.unit D.pole).comp D.patch.param)

theorem at_boundary : HasBoundaryIn (interior U)ᶜ ((inclusion U).comp D.disk) := by
  intro x hx
  exact D.edge _ (Tangent.rim D.pos D.unit _ _ ((D.patch.rim x).mp hx))

def normal : Relative (interior U)ᶜ n := diskClass _ D.at_boundary

theorem at_centre (x : Simplex (n+1)) : D.retract (D.disk x) = D.pole := by
  change axis (D.chart.symm (D.chart _)) = D.pole
  rw [D.chart.symm_apply_apply]
  exact Tangent.fixed D.pos D.unit D.pole (D.patch.param x)

/-- Only the first coordinate of the radial geodesic rotation is needed.
It is an identity of points on the unit sphere. -/
def radial (D : NormalChart E U n) (f : C(X,X)) : Prop :=
  ∀ z : Fibre E D.radius, ∃ y : U, y.val = f (D.chart z).val ∧
    (D.retract y).val = Tangent.projected D.sign z

variable {D} {f : C(X,X)}

theorem radial.stays (h : D.radial f) : Set.MapsTo f U U := by
  intro x hx
  obtain ⟨z,e⟩ := D.chart.surjective ⟨x,hx⟩
  obtain ⟨y,hy,_⟩ := h z
  rw [e] at hy
  exact hy ▸ y.prop

def transverse (h : D.radial f) : Transverse U f D.retract n where
  axis := D.pole
  direction := D.patch
  disk := D.disk
  translate := ⟨fun x ↦ ⟨f (D.disk x).val,h.stays (D.disk x).prop⟩,
    (f.continuous.comp D.disk.continuous.subtype_val).subtype_mk _⟩
  rim := D.at_boundary
  fixedAxis := D.at_centre
  moves := rfl
  sweep := by
    intro x
    let z := Tangent.atPole D.pos D.unit D.pole (D.patch.param x)
    obtain ⟨y,hy,hz⟩ := h z
    have he : (⟨f (D.disk x).val,h.stays (D.disk x).prop⟩ : U) = y := Subtype.ext hy.symm
    change (D.retract ⟨f (D.disk x).val,_⟩).val = _
    rw [he,hz]
    exact Tangent.half_turn D.pos D.unit _ _ (D.patch.positive x)

end NormalChart

end Pair

end BUFM.Singular

end
end
