import PencilRHJoukowski
import Mathlib.RingTheory.RootsOfUnity.Complex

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

/-- Gluing through a thin ellipse. The local frame is required only off
    the two foci, with a uniform bound near the foci. -/
theorem factor {t : ℝ} (ht : 0 < t) (H : ℂ → D)
    (hH : ∀ z : ℂ, 1 < ‖lift z‖ → ‖lift z‖ < 1+t/4 →
      DifferentiableAt ℂ H z ∧ IsUnit (H z)) :
    ∃ a b : ℝ, 1 < a ∧ a < b ∧ b < 1+t/4 ∧ ∃ A B : ℂ → D,
      (∀ z, ‖lift z‖ < b → IsUnit (A z) ∧ ‖A z‖ ≤ 2 ∧
          (z ≠ I → z ≠ -I → DifferentiableAt ℂ A z)) ∧
      (∀ z, a < ‖lift z‖ → DifferentiableAt ℂ B z) ∧
      (∃ C : ℝ, ∃ n : ℕ, 0 ≤ C ∧ ∀ z, a < ‖lift z‖ → ‖B z‖ ≤ C * (1+‖z‖)^n) ∧
      ∀ z, a < ‖lift z‖ → ‖lift z‖ < b → H z * B z = A z := by
  let s := t/40
  let r := 1 + 5*s
  have hs : 0 < s := by unfold s; positivity
  have hr : 1 < r-3*s := by unfold r; linarith
  have hr' : r+3*s < 1+t/4 := by unfold r s; linarith
  have hh (w : ℂ) (hw : r-3*s ≤ ‖w‖) (hw' : ‖w‖ ≤ r+3*s) :
      DifferentiableAt ℂ (fun w => H (J w)) w ∧ IsUnit (H (J w)) := by
    have hb := hr.trans_le hw
    have he := lift_of_big hb
    obtain ⟨h,hi⟩ := hH (J w) (by rwa [he]) (by rw [he]; exact hw'.trans_lt hr')
    exact ⟨h.comp w (strict (norm_pos_iff.mp (zero_lt_one.trans hb))).hasDerivAt.differentiableAt,hi⟩
  obtain ⟨A,B,hA,hA',hB,hB',h⟩ := Annulus.factor hs hr (fun w => H (J w)) hh
  have hl : 1 < r-s := by linarith
  have hu : 1 < r+s := by linarith
  refine ⟨r-s,r+s,hl,by linarith,by linarith,fun z => A (lift z),fun z => B (lift z),?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨-,hi,hb⟩ := hA _ (in_band hu hz)
    refine ⟨hi,?_,fun h h' => inside_diff hu h h' hz hA hA'⟩
    have h' := norm_sub_norm_le (A (lift z)) 1
    rw [norm_one] at h'
    linarith
  · intro z hz
    exact (hB _ hz).comp z (outside_diff (hl.trans hz))
  · obtain ⟨C,n,hC,hn⟩ := hB'
    refine ⟨C*3^n,n,by positivity,fun z hz => ?_⟩
    have hm := lift_size z
    have hle : ‖lift z‖ ≤ 3 * (1+‖z‖) := by linarith [hm.2]
    rw [mul_assoc,←mul_pow]
    exact (hn _ hz).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hle _) hC)
  · intro z hz hz'
    simpa only [project] using h (lift z) ((Annulus.in_chart _ _ _).mpr ⟨hz',hz⟩)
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

structure Cycle (D : Type u) [NormedRing D] where
  T : D
  n : ℕ
  hn : n ≠ 0
  period : T^n = 1

namespace Cycle
variable (P : Cycle D)
open Finset

def omega (n : ℕ) := Complex.exp (2*π*I/n)

theorem primitive : IsPrimitiveRoot (omega P.n) P.n := Complex.isPrimitiveRoot_exp _ P.hn

theorem rpow (k : ℕ) : ((omega P.n ^ k)⁻¹)^P.n = 1 := by
  rw [inv_pow,←pow_mul,Nat.mul_comm,pow_mul,P.primitive.pow_eq_one,one_pow,inv_one]

theorem character_sum (k : ℕ) (hk : k < P.n) :
    ∑ j ∈ range P.n, ((omega P.n ^ j)⁻¹)^k = if k = 0 then (P.n : ℂ) else 0 := by
  by_cases hh : k = 0
  · simp [hh]
  have he (j : ℕ) : ((omega P.n ^ j)⁻¹)^k = ((omega P.n ^ k)⁻¹)^j := by
    rw [inv_pow,inv_pow,←pow_mul,Nat.mul_comm,pow_mul]
  have hn : (omega P.n ^ k)⁻¹ ≠ 1 := by
    rw [Ne,inv_eq_one]
    exact P.primitive.pow_ne_one_of_pos_of_lt (Nat.pos_of_ne_zero hh) hk
  simp only [he,geom_sum_eq hn,P.rpow,sub_self,zero_div,if_neg hh]

def projector (j : ℕ) := (P.n : ℂ)⁻¹ •
    ∑ k ∈ range P.n, ((omega P.n ^ j)⁻¹ • P.T)^k

theorem complete : ∑ j ∈ range P.n, P.projector j = 1 := by
  have hn : (P.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hn
  unfold projector
  rw [←Finset.smul_sum,sum_comm]
  simp only [smul_pow,←Finset.sum_smul]
  rw [Finset.sum_congr rfl (fun k hk => congrArg (· • P.T^k)
    (P.character_sum k (mem_range.mp hk)))]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.pos_of_ne_zero P.hn))]
  · simp [inv_smul_smul₀ hn]
  · intro k _ hk
    simp [hk]

theorem right_eigen (j : ℕ) : P.projector j * P.T = omega P.n ^ j • P.projector j := by
  let r := (omega P.n ^ j)⁻¹
  have hr : r ≠ 0 := inv_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _))
  have hh := geom_sum_mul (r • P.T) P.n
  rw [smul_pow,P.period,show r^P.n = 1 from P.rpow j,one_smul,sub_self,mul_sub,
    mul_one,sub_eq_zero] at hh
  have he : P.projector j * (r • P.T) = P.projector j := by
    unfold projector
    rw [smul_mul_assoc,hh]
  rw [mul_smul_comm] at he
  exact (smul_inv_smul₀ (pow_ne_zero j (Complex.exp_ne_zero _)) _).symm.trans (congrArg (omega P.n ^ j • ·) he)
end Cycle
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

namespace Cycle
variable (P : Cycle D)
open Finset


theorem left_eigen (j : ℕ) : P.T * P.projector j = omega P.n ^ j • P.projector j := by
  let r := (omega P.n ^ j)⁻¹
  have hh := mul_geom_sum (r • P.T) P.n
  rw [smul_pow,P.period,show r^P.n = 1 from P.rpow j,one_smul,sub_self,sub_mul,
    one_mul,sub_eq_zero] at hh
  have he : r • P.T * P.projector j = P.projector j := by
    unfold projector
    rw [mul_smul_comm,hh]
  rw [smul_mul_assoc] at he
  exact (smul_inv_smul₀ (pow_ne_zero j (Complex.exp_ne_zero _)) _).symm.trans
    (congrArg (omega P.n ^ j • ·) he)

theorem orthogonal {j k : ℕ} (hj : j < P.n) (hk : k < P.n) (h : j ≠ k) :
    P.projector j * P.projector k = 0 := by
  have he :
      omega P.n ^ j • (P.projector j * P.projector k) =
      omega P.n ^ k • (P.projector j * P.projector k) := by
    rw [←smul_mul_assoc,←P.right_eigen,mul_assoc,P.left_eigen,mul_smul_comm]
  exact (smul_eq_zero.mp (show (omega P.n ^ j - omega P.n ^ k) •
      (P.projector j * P.projector k) = 0 from by rw [sub_smul,he,sub_self])).resolve_left
    (sub_ne_zero.mpr (fun e => h (P.primitive.pow_inj hj hk e)))

theorem idempotent {j : ℕ} (hj : j < P.n) :
    P.projector j * P.projector j = P.projector j := by
  have he := congrArg (P.projector j * ·) P.complete
  dsimp only at he
  rw [mul_sum,sum_eq_single_of_mem j (mem_range.mpr hj)
    (fun i hi h => P.orthogonal hj (mem_range.mp hi) h.symm),mul_one] at he
  exact he

def E (s : ℂ) := ∑ j ∈ range P.n, Complex.exp (j * s / P.n) • P.projector j

theorem Ezero : P.E 0 = 1 := by simp [E,P.complete]

theorem Emul (s t : ℂ) : P.E (s+t) = P.E s * P.E t := by
  unfold E
  rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sum,sum_eq_single_of_mem j hj]
  · rw [smul_mul_assoc,mul_smul_comm,P.idempotent (mem_range.mp hj),
      smul_smul,mul_add,add_div,Complex.exp_add]
  · intro k hk h
    rw [smul_mul_assoc,mul_smul_comm,P.orthogonal (mem_range.mp hj) (mem_range.mp hk) h.symm,
      smul_zero,smul_zero]

theorem unit (s : ℂ) : IsUnit (P.E s) := by
  refine ⟨⟨P.E s,P.E (-s),?_,?_⟩,rfl⟩
  · rw [←P.Emul,add_neg_cancel,P.Ezero]
  · rw [←P.Emul,neg_add_cancel,P.Ezero]

theorem Eturn : P.E (2*π*I) = P.T := by
  have hh : P.E (2*π*I) = P.T * ∑ j ∈ range P.n, P.projector j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [P.left_eigen,omega,mul_div_assoc,Complex.exp_nat_mul]
  rw [hh,P.complete,mul_one]

theorem shift (s : ℂ) : P.E (s+2*π*I) = P.T * P.E s := by rw [add_comm,P.Emul,P.Eturn]

theorem diff (s : ℂ) : DifferentiableAt ℂ P.E s := by
  unfold E
  fun_prop
end Cycle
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

namespace Cycle
variable (P : Cycle D)
open Finset


def principal (z : ℂ) := P.E (Complex.log z)

def raised (z : ℂ) := P.E (Complex.log (-z) + π*I)

theorem punit (z : ℂ) : IsUnit (P.principal z) := P.unit _

theorem pdiff (hz : w ∈ slitPlane) : DifferentiableAt ℂ P.principal w :=
  (P.diff _).comp w (Complex.differentiableAt_log hz)

theorem rdiff (hz : w.re < 0) : DifferentiableAt ℂ P.raised w :=
  (P.diff _).comp w (((Complex.differentiableAt_log
    (z := -w) (Or.inl (by simpa))).comp w differentiableAt_id.neg).add_const _)

theorem normalize : P.principal 1 = 1 := by rw [principal,Complex.log_one,P.Ezero]

theorem raise_upper (hz : w.re < 0) (hi : 0 ≤ w.im) : P.raised w = P.principal w := by
  have hn : w ≠ 0 := fun h => by rw [h] at hz;simp at hz
  have hh : (-w).arg ≤ 0 := by
    rcases hi.eq_or_lt with hi|hi
    · exact (arg_eq_zero_iff.mpr ⟨by simp [hz.le],by simp [←hi]⟩).le
    · exact (arg_neg_iff.mpr (by simpa)).le
  have h := Complex.log_mul (neg_ne_zero.mpr hn) (by norm_num : (-1:ℂ) ≠ 0)
    (by rw [arg_neg_one]; constructor <;> linarith [neg_pi_lt_arg (-w),pi_pos])
  rw [neg_mul_neg,mul_one,log_neg_one] at h
  rw [raised,principal,h]

theorem raise_lower (hi : w.im < 0) : P.raised w = P.T * P.principal w := by
  have hn : w ≠ 0 := fun h => by rw [h] at hi;simp at hi
  have h := Complex.log_mul hn (by norm_num : (-1:ℂ) ≠ 0)
    (by rw [arg_neg_one]; constructor <;> linarith [neg_pi_lt_arg w,arg_neg_iff.mpr hi,pi_pos])
  rw [mul_neg_one,log_neg_one] at h
  rw [raised,h,principal,←P.shift]
  congr 1;ring

def size : ℝ := ∑ j ∈ range P.n, ‖P.projector j‖

theorem nonneg : 0 ≤ P.size := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem principal_bound (z : ℂ) : ‖P.principal z‖ ≤ P.size * (1+‖z‖) := by
  rw [principal,E,size,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  have hn : 0 < (P.n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero P.hn
  have hj' : (j:ℝ) ≤ P.n := by exact_mod_cast (mem_range.mp hj).le
  rw [norm_smul,mul_comm,Complex.norm_exp,←Complex.ofReal_natCast P.n,
    Complex.div_ofReal_re,mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,
    sub_zero,Complex.log_re]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rcases le_total ‖z‖ 1 with h|h
  · have hh := Real.log_nonpos (norm_nonneg _) h
    exact (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh) hn.le)).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  · have hh : j * Real.log ‖z‖ / P.n ≤ Real.log ‖z‖ := by
      rw [div_le_iff₀ hn,mul_comm (Real.log _)]
      exact mul_le_mul_of_nonneg_right hj' (Real.log_nonneg h)
    apply (Real.exp_le_exp.mpr hh).trans
    rw [Real.exp_log (zero_lt_one.trans_le h)]
    exact le_add_of_nonneg_left zero_le_one
end Cycle
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Joukowski.factor
#print axioms BUFM.PoleProof.RH.Cycle.principal_bound
#print axioms BUFM.PoleProof.RH.Cycle.raise_lower
