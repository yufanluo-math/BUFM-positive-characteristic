import PencilRHSolution
import Mathlib.Analysis.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CoreBatch10133
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Field.ULift


-- PencilRHThree
section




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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable (σ τ : Equiv.Perm X)

def matrix : Matrix X X ℂ := (1:Matrix X X ℂ).submatrix σ id

theorem rows (A : Matrix X X ℂ) : matrix σ * A = A.submatrix σ id := by
  simpa only [Matrix.one_mul,Matrix.submatrix_id_id] using
    (Matrix.submatrix_mul (1:Matrix X X ℂ) A σ id id bijective_id).symm

theorem composition : matrix σ * matrix τ = matrix (τ * σ) := by
  rw [rows]; rfl

theorem matrixOne : matrix (1 : Equiv.Perm X) = 1 := rfl

theorem power (n : ℕ) : matrix σ ^ n = matrix (σ^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,matrixOne]
  | succ n ih => rw [pow_succ,ih,composition,pow_succ']

def cycle : Cycle (Matrix X X ℂ) where
  T := matrix σ
  n := orderOf σ
  hn := (orderOf_pos σ).ne'
  period := by rw [power,pow_orderOf_eq_one,matrixOne]

theorem extract {H : ℂ → Matrix X X ℂ} {z : ℂ} (i j : X)
    (h : DifferentiableAt ℂ H z) : DifferentiableAt ℂ (fun w => H w i j) z :=
  ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.differentiableAt.comp z h)

theorem extract_growth {H : ℂ → Matrix X X ℂ} (i j : X) (h : Controlled H) :
    Controlled (fun w => H w i j) := by
  let e : Matrix X X ℂ →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  obtain ⟨C,n,hC,hn⟩ := h
  refine ⟨‖e‖*C,n,by positivity,fun z => ?_⟩
  rw [mul_assoc]
  exact (e.le_opNorm (H z)).trans (mul_le_mul_of_nonneg_left (hn z) (norm_nonneg _))

theorem realize :
    ∃ H : ℂ → Matrix X X ℂ, Controlled H ∧ H 0 = 1 ∧
      ∀ z : ℂ, z ≠ I → z ≠ -I → Jump (cycle σ) (cycle τ) H z := by
  exact solution (W:=cycle (τ * σ)) (composition σ τ).symm
end Cover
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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

variable {z : ℂ} {F : ℂ → D} {U V : Cycle D}

theorem up_smooth (hz : z.re ≠ 0) (U : Cycle D) : DifferentiableAt ℂ (up U) z := by
  rcases lt_or_gt_of_ne hz with h|h
  · apply (differentiableAt_const U.T).congr_of_eventuallyEq
    filter_upwards [continuous_re.continuousAt.eventually (gt_mem_nhds h)] with x hx
    change x.re < 0 at hx
    simp [up,not_le.mpr hx]
  · apply (differentiableAt_const 1).congr_of_eventuallyEq
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds h)] with x hx
    change 0 < x.re at hx
    simp [up,hx.le]

theorem off_smooth (h : ∀ z, z ≠ I → z ≠ -I → Jump U V F z)
    (hz : z.re ≠ 0 ∨ |z.im| < 1) : DifferentiableAt ℂ F z := by
  have hu : z ≠ I := by rintro rfl;simp at hz
  have hv : z ≠ -I := by rintro rfl;simp at hz
  exact (h z hu hv).regular hz

theorem off_analytic (h : ∀ z, z ≠ I → z ≠ -I → Jump U V F z)
    (hz : z.re ≠ 0 ∨ |z.im| < 1) : AnalyticAt ℂ F z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  rcases hz with hz|hz
  · exact (continuous_re.continuousAt.eventually_ne hz).mono fun _ h' => off_smooth h (.inl h')
  · exact (continuous_im.abs.continuousAt.eventually (gt_mem_nhds hz)).mono
      fun _ h' => off_smooth h (.inr h')

theorem up_analytic (h : ∀ z, z ≠ I → z ≠ -I → Jump U V F z)
    (hz : 1 < z.im) : AnalyticAt ℂ (reset (up U) F) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with x hx
  change 1 < x.im at hx
  have hu : x ≠ I := by rintro rfl;norm_num at hx
  have hv : x ≠ -I := by rintro rfl;norm_num at hx
  by_cases hr : x.re = 0
  · exact (h x hu hv).top hr hx
  exact (up_smooth hr U).mul (off_smooth h (.inl hr))

theorem down_analytic (h : ∀ z, z ≠ I → z ≠ -I → Jump U V F z)
    (hz : z.im < -1) : AnalyticAt ℂ (reset (down V) F) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds hz)] with x hx
  change x.im < -1 at hx
  have hu : x ≠ I := by rintro rfl;norm_num at hx
  have hv : x ≠ -I := by rintro rfl;norm_num at hx
  by_cases hr : x.re = 0
  · exact (h x hu hv).bot hr hx
  exact ((up_smooth (z:=-x) (by simpa using hr) V).comp x differentiableAt_id.neg).mul
    (off_smooth h (.inl hr))
end Cover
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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable (σ τ : Equiv.Perm X)

structure Atlas (X : Type u) where
  bad : Finset ℂ
  read : ℂ → ℂ → Equiv.Perm X
  center : ∀ z, read z z = 1

def Good (A : Atlas X) (H : ℂ → Matrix X X ℂ) :=
  (∀ i j, Controlled (fun z => H z i j)) ∧
  ∀ z ∉ A.bad, ∀ i j, AnalyticAt ℂ (fun w => H w (A.read z w i) j) z

def three : Atlas X where
  bad := {I,-I}
  read z w :=
    if 1 < z.im ∧ z.re = 0 ∧ w.re < 0 then σ else
    if z.im < -1 ∧ z.re = 0 ∧ 0 < w.re then τ else 1
  center z := by by_cases h : z.re = 0 <;> simp [h]

theorem realize_three :
    ∃ H : ℂ → Matrix X X ℂ, Good (three σ τ) H ∧ H 0 = 1 := by
  obtain ⟨H,hH,h₀,h⟩ := realize σ τ
  refine ⟨H,⟨fun i j => extract_growth i j hH,?_⟩,h₀⟩
  intro z hz i j
  have he (G : ℂ → Matrix X X ℂ) (hg : AnalyticAt ℂ G z)
      (hi : ∀ w, G w i j = H w ((three σ τ).read z w i) j) :
      AnalyticAt ℂ (fun w => H w ((three σ τ).read z w i) j) z := by
    have gg : AnalyticAt ℂ (fun w => G w i j) z := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt] at hg ⊢
      exact hg.mono fun _ hh => extract i j hh
    exact gg.congr (Eventually.of_forall hi)
  by_cases hr : z.re = 0
  · by_cases hu : 1 < z.im
    · refine he _ (up_analytic h hu) (fun w => ?_)
      have hv : ¬ z.im < -1 := by linarith
      by_cases hw : w.re < 0
      · simp [reset,up,hr,hu,hv,three,hw,not_le.mpr hw,cycle,rows]
      · simp [reset,up,hr,hu,hv,three,hw,not_lt.mp hw]
    by_cases hv : z.im < -1
    · refine he _ (down_analytic h hv) (fun w => ?_)
      by_cases hw : 0 < w.re
      · simp [reset,down,up,hr,hu,hv,three,hw,not_le.mpr hw,cycle,rows]
      · simp [reset,down,up,hr,hu,hv,three,hw,not_lt.mp hw]
    simp [three] at hz
    have h₁ : z.im ≠ 1 := fun e => hz.1 (Complex.ext (by simpa using hr) (by simpa using e))
    have h₂ : z.im ≠ -1 := fun e => hz.2 (Complex.ext (by simpa using hr) (by simpa using e))
    have h₃ : |z.im| < 1 := abs_lt.mpr ⟨lt_of_le_of_ne (not_lt.mp hv) h₂.symm,
      lt_of_le_of_ne (not_lt.mp hu) h₁⟩
    exact he H (off_analytic h (.inr h₃)) (by simp [three,hu,hv])
  exact he H (off_analytic h (.inl hr)) (by simp [three,hr])
end Cover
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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

variable {g : ℂ → ℂ} {z : ℂ}

theorem bounded_on (hg : Controlled g) (r : ℝ) (_hr : 0 ≤ r) :
    ∃ C : ℝ, ∀ w, ‖w‖ ≤ r → ‖g w‖ ≤ C := by
  obtain ⟨C,n,hC,h⟩ := hg
  exact ⟨C*(1+r)^n,fun w hw => (h w).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_left hw 1) n) hC)⟩

theorem update_controlled (hg : Controlled g) (z a : ℂ) :
    Controlled (update g z a) := by
  obtain ⟨C,n,hC,h⟩ := hg
  refine ⟨C+‖a‖,n,by positivity,fun w => ?_⟩
  rw [add_mul]
  by_cases e : w = z
  · rw [e,update_self]
    exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right
      (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))))
  rw [update_of_ne e]
  exact le_add_of_le_of_nonneg (h w) (by positivity)

theorem removable (hg : Controlled g)
    (hd : ∀ᶠ w in 𝓝 z, w ≠ z → DifferentiableAt ℂ g w) :
    ∃ a : ℂ, DifferentiableAt ℂ (update g z a) z := by
  let S := {w : ℂ | w ≠ z → DifferentiableAt ℂ g w} ∩ ball z 1
  have hs : S ∈ 𝓝 z := inter_mem hd (ball_mem_nhds _ zero_lt_one)
  have hf : DifferentiableOn ℂ g (S \ {z}) :=
    fun w hw => (hw.1.1 hw.2).differentiableWithinAt
  obtain ⟨C,hC⟩ := bounded_on hg (1+‖z‖) (by positivity)
  have hb : BddAbove (Norm.norm ∘ g '' (S \ {z})) := by
    refine ⟨C,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    apply hC
    have hh := hw.1.2
    rw [mem_ball,dist_eq_norm] at hh
    linarith [norm_sub_norm_le w z]
  exact ⟨_,(Complex.differentiableOn_update_limUnder_of_bddAbove hs hf hb).differentiableAt hs⟩

theorem extend (S : Finset ℂ) (hg : Controlled g) (hd : ∀ z ∉ S, DifferentiableAt ℂ g z) :
    ∃ f : ℂ → ℂ, Controlled f ∧ Differentiable ℂ f ∧ ∀ z ∉ S, f z = g z := by
  induction S using Finset.induction_on generalizing g with
  | empty => exact ⟨g,hg,fun z => hd z (by simp),fun _ _ => rfl⟩
  | @insert a S ha ih =>
    have hn : {z | z ∉ S} ∈ 𝓝 a := S.finite_toSet.isClosed.isOpen_compl.mem_nhds ha
    obtain ⟨b,hb⟩ := removable (z:=a) hg
      ((eventually_mem_set.mpr hn).mono fun w hw he => hd w (by simp [he,show w ∉ S from hw]))
    have hu (z : ℂ) (hz : z ∉ S) : DifferentiableAt ℂ (update g a b) z := by
      by_cases e : z = a
      · exact e.symm ▸ hb
      exact (hd z (by simp [e,hz])).congr_of_eventuallyEq
        ((eventually_ne_nhds e).mono fun _ ht => update_of_ne ht _ _)
    obtain ⟨f,hf,hf',hf''⟩ := ih (update_controlled hg a b) hu
    refine ⟨f,hf,hf',fun z hz => ?_⟩
    simp only [Finset.mem_insert,not_or] at hz
    rw [hf'' _ hz.2,update_of_ne hz.1]
end Cover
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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

variable {g : ℂ → ℂ} {z : ℂ}

theorem lower_dslope {n : ℕ} (hd : Differentiable ℂ g)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖g z‖ ≤ C*(1+‖z‖)^(n+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖dslope g 0 z‖ ≤ C*(1+‖z‖)^n := by
  obtain ⟨C,hC,hg⟩ := h
  have hf : Differentiable ℂ (dslope g 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hd.differentiableOn)
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  refine ⟨|K| + (2*C+‖g 0‖),by positivity,fun z => ?_⟩
  have hp : 1 ≤ (1+‖z‖)^n := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  rw [add_mul]
  rcases le_total ‖z‖ 1 with hz|hz
  · exact le_add_of_le_of_nonneg ((hK z (by simpa using hz)).trans ((le_abs_self K).trans
      (le_mul_of_one_le_right (abs_nonneg K) hp))) (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  have hz₀ := zero_lt_one.trans_le hz
  rw [dslope_of_ne _ (norm_pos_iff.mp hz₀),slope_def_field,sub_zero,norm_div,div_le_iff₀ hz₀]
  apply (norm_sub_le _ _).trans
  rw [add_mul,add_mul]
  refine add_le_add ((hg z).trans ?_) ?_
  · have h₁ : 1 + ‖z‖ ≤ 2*‖z‖ := by linarith
    rw [pow_succ,←mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by ring)
  · exact (le_mul_of_one_le_right (norm_nonneg _) hp).trans
      (le_mul_of_one_le_right (by positivity) hz)

theorem polynomial_entire (hg : Controlled g) (hd : Differentiable ℂ g) :
    ∃ p : Polynomial ℂ, ∀ z, p.eval z = g z := by
  obtain ⟨C,n,hC,hg⟩ := hg
  induction n generalizing g C with
  | zero =>
    have hb : Bornology.IsBounded (range g) := by
      apply (Metric.isBounded_closedBall (x:=0) (r:=C)).subset
      rintro _ ⟨z,rfl⟩
      simpa using hg z
    obtain ⟨c,hc⟩ := hd.exists_const_forall_eq_of_bounded hb
    exact ⟨Polynomial.C c,fun z => by rw [Polynomial.eval_C,hc]⟩
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := lower_dslope (n:=n) hd ⟨C,hC,hg⟩
    have hf : Differentiable ℂ (dslope g 0) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hd.differentiableOn)
    obtain ⟨p,hp⟩ := ih hf A hA ha
    refine ⟨Polynomial.C (g 0) + Polynomial.X * p,fun z => ?_⟩
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,hp]
    by_cases hz : z = 0
    · simp [hz]
    rw [dslope_of_ne _ hz,slope_def_field,sub_zero,mul_div_cancel₀ _ hz]
    ring

theorem polynomial (S : Finset ℂ) (hg : Controlled g) (hd : ∀ z ∉ S, DifferentiableAt ℂ g z) :
    ∃ p : Polynomial ℂ, ∀ z ∉ S, p.eval z = g z := by
  obtain ⟨f,hf,hf',hf''⟩ := extend _ hg hd
  obtain ⟨p,hp⟩ := polynomial_entire hf hf'
  exact ⟨p,fun z hz => (hp z).trans (hf'' z hz)⟩
end Cover
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Cover.realize_three
#print axioms BUFM.PoleProof.RH.Cover.polynomial

end


-- PencilRHFrame
section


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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

variable {A : Atlas X} {f₁ f₂ : ℂ → X → ℂ} {H : ℂ → Matrix X X ℂ}

structure Section (A : Atlas X) (s : ℂ → X → ℂ) : Prop where
  bound : ∀ i, Controlled (fun z => s z i)
  smooth : ∀ z ∉ A.bad, ∀ i, AnalyticAt ℂ (fun w => s w (A.read z w i)) z

theorem Section.const (A : Atlas X) (c : ℂ) : Section A (fun _ _ => c) :=
  ⟨fun _ => Controlled.const _,fun _ _ _ => analyticAt_const⟩

theorem Section.add (h : Section A f₁) (g : Section A f₂) :
    Section A (fun z i => f₁ z i + f₂ z i) :=
  ⟨fun i => (h.bound i).add (g.bound i),fun z hz i => (h.smooth z hz i).add (g.smooth z hz i)⟩

theorem Section.mul (h : Section A f₁) (g : Section A f₂) :
    Section A (fun z i => f₁ z i * f₂ z i) :=
  ⟨fun i => (h.bound i).mul (g.bound i),fun z hz i => (h.smooth z hz i).mul (g.smooth z hz i)⟩

theorem section_sum {Y : Type v} (s : Finset Y) (f : Y → ℂ → X → ℂ)
    (hf : ∀ y ∈ s, Section A (f y)) :
    Section A (fun z i => ∑ y ∈ s, f y z i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Section.const A 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

theorem Good.col (h : Good A H) (j : X) : Section A (fun z i => H z i j) :=
  ⟨fun i => h.1 i j,fun z hz i => h.2 z hz i j⟩

theorem good_iff : Good A H ↔ ∀ j, Section A (fun z i => H z i j) :=
  ⟨Good.col,fun h => ⟨fun i j => (h j).bound i,fun z hz i j => (h j).smooth z hz i⟩⟩

theorem Good.combo (h : Good A H) (v : X → ℂ) :
    Section A (fun z i => ∑ j, v j * H z i j) :=
  section_sum Finset.univ (fun j z i => v j * H z i j)
    (fun j _ => (Section.const A (v j)).mul (h.col j))

theorem Good.insert (h : Good A H) {s : ℂ → X → ℂ} (hs : Section A s) (j : X) :
    Good A (fun z => (H z).updateCol j (s z)) := by
  refine good_iff.mpr fun k => ?_
  by_cases hk : k = j
  · simpa [hk,updateCol_apply] using hs
  · simpa [hk,updateCol_apply] using h.col k
end Cover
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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

variable {A : Atlas X} {f₁ f₂ : ℂ → X → ℂ} {H : ℂ → Matrix X X ℂ}

theorem trace_growth (s : Finset X) (h : Section A f₁) :
    Controlled (fun z => ∑ i ∈ s, f₁ z i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Controlled.const (0:ℂ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h.bound a).add ih

theorem Section.trace (h : Section A f₁) :
    ∃ p : Polynomial ℂ, ∀ z ∉ A.bad, p.eval z = ∑ i, f₁ z i := by
  apply polynomial A.bad (trace_growth Finset.univ h)
  intro z hz
  have he : (fun w => ∑ i, f₁ w i) = (fun w => ∑ i, f₁ w (A.read z w i)) :=
    funext fun w => (Equiv.sum_comp (A.read z w) (f₁ w)).symm
  rw [he]
  exact DifferentiableAt.sum (A:=fun i w => f₁ w (A.read z w i)) (fun i _ => (h.smooth z hz i).differentiableAt)

def pTrace (h : Section A f₁) := h.trace.choose

theorem pTrace_eval (h : Section A f₁) (z : ℂ) (hz : z ∉ A.bad) :
    (pTrace h).eval z = ∑ i, f₁ z i := h.trace.choose_spec z hz

def gram (h : Good A H) : Matrix X X (Polynomial ℂ) :=
  Matrix.of fun i j => pTrace ((h.col i).mul (h.col j))

theorem eval_gram (h : Good A H) (z : ℂ) (hz : z ∉ A.bad) :
    (Polynomial.evalRingHom z).mapMatrix (gram h) = (H z)ᵀ * H z := by
  apply Matrix.ext
  intro i j
  exact pTrace_eval ((h.col i).mul (h.col j)) z hz

def discr (h : Good A H) := (gram h).det

theorem eval_discr (h : Good A H) (z : ℂ) (hz : z ∉ A.bad) :
    (discr h).eval z = (H z).det ^ 2 := by
  change Polynomial.evalRingHom z (gram h).det = _
  rw [RingHom.map_det,eval_gram h z hz,Matrix.det_mul,det_transpose,sq]
end Cover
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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

variable {A : Atlas X} {f₁ f₂ : ℂ → X → ℂ} {H : ℂ → Matrix X X ℂ}
variable {c : ℂ}

theorem bounded_around (h : ∀ i, AnalyticAt ℂ (fun w => f₁ w (A.read c w i)) c) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ w, ‖w-c‖ < δ → ∀ i, ‖f₁ w i‖ ≤ B := by
  let B := (∑ j, ‖f₁ c j‖) + 1
  have hb : 0 < B := by unfold B;positivity
  have hh : ∀ᶠ z in 𝓝 c, ∀ i, ‖f₁ z (A.read c z i)‖ < B := by
    refine eventually_all.mpr fun i => ?_
    have he : ‖f₁ c (A.read c c i)‖ < B := by
      exact lt_add_of_le_of_pos (Finset.single_le_sum
        (f:=fun j => ‖f₁ c j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)) zero_lt_one
    exact (h i).continuousAt.norm.eventually (gt_mem_nhds he)
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨B,δ,hb,hδ,fun w hw i => ?_⟩
  have hi := h (show w ∈ ball c δ by rwa [mem_ball,dist_eq_norm]) ((A.read c w).symm i)
  simpa using hi.le

theorem division_control (h : Section A f₁)
    (hm : ∀ z, z ≠ c → ∀ i, f₂ z i = f₁ z i / (z-c))
    (ha : ∀ i, AnalyticAt ℂ (fun w => f₂ w (A.read c w i)) c) (i : X) :
    Controlled (fun z => f₂ z i) := by
  obtain ⟨B,δ,hb,hδ,ht⟩ := bounded_around ha
  obtain ⟨C,n,hC,hn⟩ := h.bound i
  refine ⟨B+C/δ,n,by positivity,fun z => ?_⟩
  rw [add_mul]
  rcases lt_or_ge ‖z-c‖ δ with hz|hz
  · exact le_add_of_le_of_nonneg ((ht z hz i).trans (le_mul_of_one_le_right hb.le
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))))) (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  dsimp only
  rw [hm z (sub_ne_zero.mp (norm_pos_iff.mp (hδ.trans_le hz))) i,norm_div,div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (hn z) hδ hz

theorem divide_section (h : Section A f₁) (hc : c ∉ A.bad) (he : ∀ i, f₁ c i = 0) :
    ∃ g : ℂ → X → ℂ, Section A g ∧ ∀ z, z ≠ c → ∀ i, g z i = f₁ z i / (z-c) := by
  let s (i : X) := fun w => f₁ w (A.read c w i)
  let g (z : ℂ) (i : X) := dslope (s ((A.read c z).symm i)) c z
  have hm (z : ℂ) (hz : z ≠ c) (i : X) : g z i = f₁ z i / (z-c) := by
    simp [g,dslope_of_ne _ hz,slope_def_field,s,he]
  have ha (i : X) : AnalyticAt ℂ (fun w => g w (A.read c w i)) c := by
    have hh : AnalyticAt ℂ (s i) c := h.smooth _ hc i
    obtain ⟨S,hS,hf⟩ := hh.exists_mem_nhds_analyticOnNhd
    have ht : DifferentiableOn ℂ (dslope (s i) c) S :=
      (Complex.differentiableOn_dslope hS).mpr hf.differentiableOn
    exact (ht.analyticAt hS).congr (Eventually.of_forall fun w => by simp [g])
  refine ⟨g,⟨division_control h hm ha,?_⟩,hm⟩
  intro z hz i
  by_cases he : z = c
  · exact he.symm ▸ ha i
  have hd : AnalyticAt ℂ (fun w : ℂ => w-c) z := analyticAt_id.sub analyticAt_const
  exact ((h.smooth z hz i).div hd (sub_ne_zero.mpr he)).congr
    ((eventually_ne_nhds he).mono fun w hw => (hm _ hw _).symm)
end Cover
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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

variable {A : Atlas X} {f₁ f₂ : ℂ → X → ℂ} {H : ℂ → Matrix X X ℂ}
variable {c : ℂ}

theorem null_combo {M : Matrix X X ℂ} (h : M.det = 0) :
    ∃ v : X → ℂ, ∃ j : X, v j ≠ 0 ∧ ∀ i, (∑ k, v k * M i k) = 0 := by
  have hi : ¬ Injective M.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,h]
    simp
  unfold Injective at hi
  push_neg at hi
  obtain ⟨x,y,he,hn⟩ := hi
  have hn' : ∃ j, x j ≠ y j := not_forall.mp (fun h => hn (funext h))
  obtain ⟨j,hj⟩ := hn'
  refine ⟨x-y,j,sub_ne_zero.mpr hj,fun i => ?_⟩
  have hx : M.mulVec (x-y) = 0 := by rw [Matrix.mulVec_sub,he,sub_self]
  rw [show (∑ k, (x-y) k * M i k) = M.mulVec (x-y) i from
      Finset.sum_congr rfl fun k _ => mul_comm _ _,hx]
  rfl

theorem polynomial_eq {p q : Polynomial ℂ} (S : Finset ℂ)
    (h : ∀ z ∉ S, p.eval z = q.eval z) : p = q :=
  Polynomial.eq_of_infinite_eval_eq _ _
    (S.finite_toSet.infinite_compl.mono (fun z hz => h z hz))

theorem drop (h : Good A H) (hd : discr h ≠ 0) (hc : c ∉ A.bad) (he : (H c).det = 0) :
    ∃ G, ∃ g : Good A G, discr g ≠ 0 ∧ (discr g).natDegree < (discr h).natDegree := by
  obtain ⟨v,j,hj,hv⟩ := null_combo he
  obtain ⟨s,hs,hs'⟩ := divide_section (h.combo v) hc hv
  let G (z : ℂ) := (H z).updateCol j (s z)
  have g : Good A G := h.insert hs j
  have hx (z : ℂ) (hz : z ≠ c) : (z-c) * (G z).det = v j * (H z).det := by
    have hq : (z-c) • s z = fun i => ∑ k, v k • H z i k := by
      funext i
      rw [Pi.smul_apply,hs' z hz i,smul_eq_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr hz)]
      simp
    unfold G
    rw [←det_updateCol_smul,hq,det_updateCol_sum,smul_eq_mul]
  have hp : (Polynomial.X - Polynomial.C c)^2 * discr g =
      Polynomial.C (v j^2) * discr h := by
    refine polynomial_eq (insert c A.bad) fun z hz => ?_
    simp only [Finset.mem_insert,not_or] at hz
    rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
      Polynomial.eval_mul,Polynomial.eval_C,eval_discr _ _ hz.2,eval_discr _ _ hz.2,
      ←mul_pow,←mul_pow,hx z hz.1]
  have hg : discr g ≠ 0 := by
    intro ha
    rw [ha,mul_zero] at hp
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero _ hj)) hd) hp.symm
  have hdeg := congrArg Polynomial.natDegree hp
  rw [Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)) hg,
    Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,Polynomial.natDegree_C_mul
      (pow_ne_zero _ hj)] at hdeg
  exact ⟨G,g,hg,by omega⟩
end Cover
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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

variable {A : Atlas X} {f₁ f₂ : ℂ → X → ℂ} {H : ℂ → Matrix X X ℂ}
variable {c : ℂ}

structure Frame (A : Atlas X) where
  H : ℂ → Matrix X X ℂ
  good : Good A H
  full : ∀ z ∉ A.bad, (H z).det ≠ 0

theorem saturate (h : Good A H) (hd : discr h ≠ 0) : Nonempty (Frame A) := by
  generalize he : (discr h).natDegree = n
  induction n using Nat.strong_induction_on generalizing H with
  | h n ih =>
    by_cases hf : ∀ z ∉ A.bad, (H z).det ≠ 0
    · exact ⟨⟨H,h,hf⟩⟩
    push_neg at hf
    obtain ⟨c,hc,hz⟩ := hf
    obtain ⟨G,g,hg,hg'⟩ := drop h hd hc hz
    exact ih _ (hg'.trans_eq he) g hg rfl

theorem frame_of (h : Good A H) (hc : c ∉ A.bad) (he : (H c).det ≠ 0) :
    Nonempty (Frame A) := by
  apply saturate h
  intro hx
  have hh := eval_discr h c hc
  rw [hx,Polynomial.eval_zero] at hh
  exact (pow_ne_zero _ he) hh.symm

theorem frame_three (σ τ : Equiv.Perm X) : Nonempty (Frame (three σ τ)) := by
  obtain ⟨H,h,h₀⟩ := realize_three σ τ
  exact frame_of h (c:=0) (by simp [three,Complex.I_ne_zero.symm,Complex.I_ne_zero]) (by simp [h₀])
end Cover
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Cover.frame_three

end


-- PencilRHAlgebra
section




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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

variable {A : Atlas X} {f₁ f₂ : ℂ → X → ℂ} {H : ℂ → Matrix X X ℂ}
variable {c : ℂ}

namespace Atlas
variable (A : Atlas X)

def punctures : Polynomial ℂ := ∏ a ∈ A.bad, (Polynomial.X - Polynomial.C a)

def Open := {z : ℂ // z ∉ A.bad}

theorem root_test (z : ℂ) : A.punctures.eval z ≠ 0 ↔ z ∉ A.bad := by
  rw [punctures,Polynomial.eval_prod,Finset.prod_ne_zero_iff]
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_ne_zero]
  exact ⟨fun h hz => h z hz rfl,fun h a ha e => h (e.symm ▸ ha)⟩

theorem has_open : Nonempty A.Open := A.bad.finite_toSet.infinite_compl.nonempty.to_subtype

variable (R : Type u) [CommRing R] [Algebra (Polynomial ℂ) R]
  [IsLocalization.Away A.punctures R]

def atPoint (z : A.Open) : R →+* ℂ := IsLocalization.Away.lift A.punctures
    (g:=Polynomial.evalRingHom z.1) (isUnit_iff_ne_zero.mpr ((A.root_test z.1).mpr z.2))

theorem evaluate (z : A.Open) (p : Polynomial ℂ) :
    A.atPoint R z (algebraMap (Polynomial ℂ) R p) = p.eval z.1 :=
  IsLocalization.Away.lift_eq _ _ _

theorem numerator (x : R) :
    ∃ (n : ℕ) (p : Polynomial ℂ), ∀ z : A.Open,
        A.punctures.eval z.1 ^ n * A.atPoint R z x = p.eval z.1 := by
  obtain ⟨n,p,h⟩ := IsLocalization.Away.surj A.punctures x
  refine ⟨n,p,fun z => ?_⟩
  rw [mul_comm,←A.evaluate R z,←A.evaluate R z,←map_pow,←map_mul,h]

theorem point_zero (x : R) (h : ∀ z : A.Open, A.atPoint R z x = 0) : x = 0 := by
  obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj A.punctures x
  have he : p = 0 := by
    apply polynomial_eq A.bad
    intro z hz
    rw [←show A.atPoint R ⟨z,hz⟩ (algebraMap _ _ p) = p.eval z from A.evaluate _ _ _,
      ←hp,map_mul,h,zero_mul,Polynomial.eval_zero]
  apply ((IsLocalization.Away.algebraMap_isUnit (S:=R) A.punctures).pow n).mul_left_inj.mp
  rw [hp,he,map_zero,zero_mul]

theorem point_ext {x y : R} (h : ∀ z : A.Open, A.atPoint R z x = A.atPoint R z y) : x = y :=
  sub_eq_zero.mp (A.point_zero R _ (fun z => by rw [map_sub,h,sub_self]))

theorem invert (p : Polynomial ℂ) (hp : ∀ z ∉ A.bad, p.eval z ≠ 0) :
    IsUnit (algebraMap (Polynomial ℂ) R p) := by
  generalize hd : p.natDegree = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have hpn : p ≠ 0 := by
      obtain ⟨z,hz⟩ := Classical.choice A.has_open
      intro he
      exact hp z hz (by simp [he])
    by_cases hc : p.natDegree = 0
    · have he := Polynomial.eq_C_of_natDegree_eq_zero hc
      have h₀ : p.coeff 0 ≠ 0 := fun e => hpn (he.trans (by rw [e,map_zero]))
      rw [he]
      exact ((isUnit_iff_ne_zero.mpr h₀).map Polynomial.C).map _
    have hdeg : p.degree ≠ 0 := by
      intro e
      exact hc (Polynomial.natDegree_eq_of_degree_eq_some e)
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p hdeg
    have hb : a ∈ A.bad := by_contra fun e => hp a e ha
    obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
    have hc' : q ≠ 0 := by rintro rfl; simp at hq;contradiction
    have hd' := hd
    rw [hq,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hc',
      Polynomial.natDegree_X_sub_C] at hd'
    have h₁ : IsUnit (algebraMap (Polynomial ℂ) R (Polynomial.X - Polynomial.C a)) :=
      isUnit_of_dvd_unit (map_dvd _ (Polynomial.dvd_iff_isRoot.mpr
        (not_ne_iff.mp (fun hh => (A.root_test a).mp hh hb))))
        (IsLocalization.Away.algebraMap_isUnit A.punctures)
    rw [hq,map_mul]
    refine h₁.mul (ih q.natDegree (by omega) q (fun z hz => ?_) rfl)
    intro he
    exact hp z hz (by rw [hq,Polynomial.eval_mul,he,mul_zero])
end Atlas
end Cover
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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

variable {A : Atlas X} {f₁ f₂ : ℂ → X → ℂ} {H : ℂ → Matrix X X ℂ}
variable {c : ℂ}

namespace Atlas
variable (A : Atlas X)

variable (R : Type u) [CommRing R] [Algebra (Polynomial ℂ) R]
  [IsLocalization.Away A.punctures R]

theorem scalar (p : Polynomial ℂ) : Section A (fun z _ => p.eval z) := by
  have hX : Section A (fun z _ => z) := by
    refine ⟨fun _ => ⟨1,1,by positivity,fun z => ?_⟩,fun _ _ _ => analyticAt_id⟩
    simp
  induction p using Polynomial.induction_on with
  | C a => simpa using Section.const A a
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a ih =>
    rw [pow_succ,←mul_assoc]
    simp only [Polynomial.eval_mul,Polynomial.eval_X]
    simpa only [Polynomial.eval_mul] using ih.mul hX

def Sheet := A.Open → X → ℂ

instance sheetRing : CommRing A.Sheet := by unfold Sheet;infer_instance

def coord : R →+* A.Sheet where
  toFun := fun x z _ => A.atPoint R z x
  map_zero' := by funext z i;exact map_zero _
  map_one' := by funext z i;exact map_one _
  map_add' := fun _ _ => by funext z i;exact map_add _ _ _
  map_mul' := fun _ _ => by funext z i;exact map_mul _ _ _

instance sheetAlg : Algebra R A.Sheet := (A.coord R).toAlgebra

def cleared (F : A.Sheet) :=
  ∃ (n : ℕ) (s : ℂ → X → ℂ), Section A s ∧
     ∀ (z : A.Open) (i : X), s z.1 i = A.punctures.eval z.1 ^ n * F z i

theorem of_section (s : ℂ → X → ℂ) (h : Section A s) :
    A.cleared (fun z i => s z.1 i) := ⟨0,s,h,by simp⟩

theorem cleared_add {F G : A.Sheet} (hf : A.cleared F) (hg : A.cleared G) :
    A.cleared (F + G) := by
  obtain ⟨m,f,hf,he⟩ := hf
  obtain ⟨n,g,hg,hd⟩ := hg
  refine ⟨m+n,_,((A.scalar (A.punctures^n)).mul hf).add
      ((A.scalar (A.punctures^m)).mul hg),fun z i => ?_⟩
  change (A.punctures^n).eval z.1 * f z.1 i + (A.punctures^m).eval z.1 * g z.1 i =
    A.punctures.eval z.1 ^ (m+n) * (F z i+G z i)
  rw [he z,hd z,Polynomial.eval_pow,Polynomial.eval_pow,pow_add]
  ring

theorem cleared_mul {F G : A.Sheet} (hf : A.cleared F) (hg : A.cleared G) :
    A.cleared (F * G) := by
  obtain ⟨m,f,hf,he⟩ := hf
  obtain ⟨n,g,hg,hd⟩ := hg
  refine ⟨m+n,_,hf.mul hg,fun z i => ?_⟩
  change f z.1 i * g z.1 i = A.punctures.eval z.1 ^ (m+n) * (F z i * G z i)
  rw [he z,hd z,pow_add]
  ring

def sections : Subalgebra R A.Sheet where
  carrier := {F | A.cleared F}
  zero_mem' := A.of_section _ (Section.const A 0)
  one_mem' := A.of_section _ (Section.const A 1)
  add_mem' := A.cleared_add
  mul_mem' := A.cleared_mul
  algebraMap_mem' x := by
    obtain ⟨n,p,hp⟩ := A.numerator R x
    exact ⟨n,_,A.scalar p,fun z _ => (hp z).symm⟩
end Atlas
end Cover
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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

variable {A : Atlas X} {f₁ f₂ : ℂ → X → ℂ} {H : ℂ → Matrix X X ℂ}
variable {c : ℂ}

namespace Atlas
variable (A : Atlas X)

variable (R : Type u) [CommRing R] [Algebra (Polynomial ℂ) R]
  [IsLocalization.Away A.punctures R]

abbrev B := ↥(A.sections R)

def value (z : A.Open) (i : X) : A.B R →+* ℂ where
  toFun F := F.1 z i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem eval_smul (x : R) (F : A.B R) (z : A.Open) (i : X) :
    A.value R z i (x • F) = A.atPoint R z x * A.value R z i F := by
  rw [Algebra.smul_def,map_mul]
  rfl

theorem value_ext {F G : A.B R} (h : ∀ z i, A.value R z i F = A.value R z i G) : F = G :=
  Subtype.ext (funext fun z => funext (h z))

theorem trace_exists (F : A.B R) :
    ∃ x : R, ∀ z : A.Open, A.atPoint R z x = ∑ i, A.value R z i F := by
  obtain ⟨n,s,hs,he⟩ := (show A.cleared F.1 from F.2)
  let d := algebraMap (Polynomial ℂ) R A.punctures ^ n
  have hu : IsUnit d := (IsLocalization.Away.algebraMap_isUnit (S:=R) A.punctures).pow _
  refine ⟨Ring.inverse d * algebraMap (Polynomial ℂ) R (pTrace hs),fun z => ?_⟩
  apply (hu.map (A.atPoint R z)).mul_right_inj.mp
  rw [←map_mul,←mul_assoc,Ring.mul_inverse_cancel _ hu,one_mul,A.evaluate,pTrace_eval _ z.1 z.2]
  unfold d
  rw [map_pow,A.evaluate,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => he z i

def sum : A.B R →ₗ[R] R where
  toFun F := (A.trace_exists R F).choose
  map_add' F G := by
    apply A.point_ext R
    intro z
    rw [map_add,(A.trace_exists R _).choose_spec z,(A.trace_exists R _).choose_spec z,
        (A.trace_exists R _).choose_spec z,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => map_add _ _ _
  map_smul' x F := by
    apply A.point_ext R
    intro z
    rw [RingHom.id_apply,smul_eq_mul,map_mul,(A.trace_exists R _).choose_spec z,
      (A.trace_exists R _).choose_spec z,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => A.eval_smul _ _ _ _ _

theorem eval_sum (F : A.B R) (z : A.Open) :
    A.atPoint R z (A.sum R F) = ∑ i, A.value R z i F := (A.trace_exists R F).choose_spec z

def valueAlg (z : A.Open) (i : X) :
    letI := (A.atPoint R z).toAlgebra
    A.B R →ₐ[R] ℂ :=
  letI := (A.atPoint R z).toAlgebra
  { A.value R z i with commutes' := fun _ => rfl }
end Atlas
end Cover
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Cover.Atlas.eval_sum

end


-- PencilRHGram
section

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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

variable {A : Atlas X} {f₁ f₂ : ℂ → X → ℂ} {H : ℂ → Matrix X X ℂ}
variable {c : ℂ}

namespace Frame
variable (P : Frame A) (R : Type u) [CommRing R] [Algebra (Polynomial ℂ) R]
  [IsLocalization.Away A.punctures R]

def col (j : X) : A.B R := ⟨_,A.of_section _ (P.good.col j)⟩

theorem col_value (z : A.Open) (i j : X) :
    A.value R z i (P.col R j) = P.H z.1 i j := rfl

theorem unit_at (z : A.Open) : IsUnit (P.H z.1)ᵀ := by
  rw [isUnit_iff_isUnit_det,det_transpose,isUnit_iff_ne_zero]
  exact P.full _ z.2

def pairing : Matrix X X R := Matrix.of fun i j => A.sum R (P.col R i * P.col R j)

theorem pairing_eq : P.pairing R = (algebraMap (Polynomial ℂ) R).mapMatrix (gram P.good) := by
  apply Matrix.ext
  intro i j
  apply A.point_ext R
  intro z
  change A.atPoint R z (A.sum R (P.col R i * P.col R j)) =
    A.atPoint R z (algebraMap (Polynomial ℂ) R (gram P.good i j))
  rw [A.eval_sum,A.evaluate]
  simp only [map_mul,col_value]
  exact (pTrace_eval ((P.good.col i).mul (P.good.col j)) _ z.2).symm

theorem pairing_unit : IsUnit (P.pairing R) := by
  rw [isUnit_iff_isUnit_det,P.pairing_eq,←RingHom.map_det]
  apply A.invert R
  intro z hz
  change (discr P.good).eval z ≠ 0
  rw [eval_discr _ _ hz]
  exact pow_ne_zero _ (P.full z hz)

def test (b : A.B R) (i : X) := A.sum R (P.col R i * b)

theorem read_test (b : A.B R) (z : A.Open) :
    (fun i => A.atPoint R z (P.test R b i)) =
      (P.H z.1)ᵀ.mulVec (fun i => A.value R z i b) := by
  funext i
  rw [test,A.eval_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul,col_value];rfl

theorem test_injective : Injective (P.test R) := by
  intro b c h
  apply A.value_ext R
  intro z i
  exact congrFun (mulVec_injective_of_isUnit (P.unit_at z)
    (show (P.H z.1)ᵀ.mulVec (fun i => A.value R z i b) =
       (P.H z.1)ᵀ.mulVec (fun i => A.value R z i c) from by rw [←P.read_test,←P.read_test,h])) i

def assemble := Fintype.linearCombination R (P.col R)

theorem test_assemble (x : X → R) :
    P.test R (P.assemble R x) = (P.pairing R).mulVec x := by
  funext i
  rw [test,assemble,Fintype.linearCombination_apply,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm,map_smul,smul_eq_mul,mul_comm]
  rfl

theorem test_surjective : Surjective (P.test R) := by
  intro x
  obtain ⟨y,hy⟩ := mulVec_surjective_iff_isUnit.mpr (P.pairing_unit R) x
  exact ⟨P.assemble R y,(P.test_assemble R y).trans hy⟩

theorem assembled : Bijective (P.assemble R) := by
  constructor
  · intro x y h
    apply mulVec_injective_of_isUnit (P.pairing_unit R)
    rw [←P.test_assemble,←P.test_assemble,h]
  · intro b
    obtain ⟨x,hx⟩ := mulVec_surjective_iff_isUnit.mpr (P.pairing_unit R) (P.test R b)
    exact ⟨x,P.test_injective R ((P.test_assemble R _).trans hx)⟩
end Frame
end Cover
end RH
end BUFM.PoleProof
end

end


-- PencilRHEtale
section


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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

variable {A : Atlas X} {f₁ f₂ : ℂ → X → ℂ} {H : ℂ → Matrix X X ℂ}
variable {c : ℂ}

namespace Frame
variable (P : Frame A) (R : Type u) [CommRing R] [Algebra (Polynomial ℂ) R]
  [IsLocalization.Away A.punctures R]

open Purity

include P

theorem perfect : Bijective (pair (A.sum R)) := by
  constructor
  · intro x y h
    apply P.test_injective R
    funext i
    have he := DFunLike.congr_fun h (P.col R i)
    rw [pair_apply,pair_apply,mul_comm x,mul_comm y] at he
    exact he
  · intro f
    obtain ⟨x,hx⟩ := P.test_surjective R (fun i => f (P.col R i))
    have he (i : X) : pair (A.sum R) x (P.col R i) = f (P.col R i) := by
      rw [pair_apply,mul_comm]
      exact congrFun hx i
    refine ⟨x,LinearMap.ext fun b => ?_⟩
    obtain ⟨v,rfl⟩ := (P.assembled R).2 b
    simp only [assemble,Fintype.linearCombination_apply,map_sum,map_smul,he]

theorem separate (z : A.Open) : Injective (A.valueAlg R z) := by
  intro i j h
  have he : P.H z.1 i = P.H z.1 j :=
    funext fun k => DFunLike.congr_fun h (P.col R k)
  have hi : (Pi.single i (1:ℂ) : X → ℂ) = Pi.single j 1 := by
    apply mulVec_injective_of_isUnit (P.unit_at z)
    rw [mulVec_single_one,mulVec_single_one,transpose_transpose,he]
  by_contra hn
  have hh := congrFun hi i
  simp [hn] at hh

theorem finite_free : Module.Finite R (A.B R) ∧ Module.Free R (A.B R) :=
  ⟨Module.Finite.of_surjective _ (P.assembled R).2,
    Module.Free.of_equiv (LinearEquiv.ofBijective _ (P.assembled R))⟩

theorem etale [IsNoetherianRing R] : Algebra.Etale R (A.B R) := by
  obtain ⟨hfin,hfree⟩ := P.finite_free R
  obtain ⟨n,x,y,E⟩ := frames_of_perfect (P.perfect R)
  have hu : ∑ i, x i * y i = 1 := by
    apply A.value_ext R
    intro z i
    rw [map_one]
    letI := (A.atPoint R z).toAlgebra
    let e : ℂ →+* ULift.{u} ℂ := ULift.ringEquiv.symm.toRingHom
    letI := (e.comp (A.atPoint R z)).toAlgebra
    let f : X → A.B R →ₐ[R] ULift.{u} ℂ := fun i =>
      { e.comp (A.value R z i) with commutes' := fun _ => rfl }
    have hf : Injective f := by
      intro j k h
      apply P.separate R z
      exact AlgHom.ext fun b => congrArg ULift.down (DFunLike.congr_fun h b)
    have ht (a : A.B R) : algebraMap R (ULift.{u} ℂ) (A.sum R a) = ∑ j, f j a := by
      change e (A.atPoint R z (A.sum R a)) = _
      rw [A.eval_sum,map_sum]
      rfl
    have hx := E.trace_unit (F:=ULift.{u} ℂ) (J:=X) (f:=f) hf ht i
    exact congrArg ULift.down hx
  exact (show Splitting R x y from ⟨hu,fun f g a => E.balance f g a⟩).etale
end Frame
end Cover
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Cover.Frame.etale

end


-- PencilRHRadial
section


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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

namespace Radial
variable {m : ℕ} [NeZero m] {z : ℂ}

abbrev Index (m : ℕ) := ↥(Polynomial.nthRootsFinset m (1:ℂ))

def rootIndex (m : ℕ) [NeZero m] (w : ℂ) (h : w^m = 1) : Index m :=
  ⟨w,(Polynomial.mem_nthRootsFinset (NeZero.pos m) _).mpr h⟩

instance : Nonempty (Index m) := ⟨rootIndex _ 1 (one_pow _)⟩

theorem pow_index (i : Index m) : i.val^m = 1 :=
  (Polynomial.mem_nthRootsFinset (NeZero.pos m) _).mp i.property

def root (m : ℕ) (w : ℂ) := Complex.exp (Complex.log w / m)

theorem root_pow (h : z ≠ 0) : root m z ^ m = z := by
  have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [root,←Complex.exp_nat_mul,mul_div_cancel₀ _ hm,Complex.exp_log h]

theorem sector_pow (m : ℕ) [NeZero m] (h : z ≠ 0) : (z / root m (z^m))^m = 1 := by
  rw [div_pow,root_pow (pow_ne_zero m h),div_self (pow_ne_zero m h)]

def sector (m : ℕ) [NeZero m] (z : ℂ) : Index m :=
  if hz : z = 0 then rootIndex _ 1 (one_pow _) else rootIndex m _ (sector_pow m hz)

theorem sector_val (m : ℕ) [NeZero m] (h : z ≠ 0) :
    (sector m z).val = z / root m (z^m) := by simp [sector,h,rootIndex]

theorem constant_near {g : ℂ → ℂ} (h : ContinuousAt g z)
    (he : ∀ᶠ w in 𝓝 z, g w ^ m = 1) : ∀ᶠ w in 𝓝 z, g w = g z := by
  have hh : g z ∉ (Polynomial.nthRootsFinset m (1:ℂ)).erase (g z) := by simp
  have ho := (((Polynomial.nthRootsFinset m (1:ℂ)).erase (g z)).finite_toSet.isClosed.isOpen_compl)
  filter_upwards [h.eventually (ho.eventually_mem hh),he] with w hw hw'
  by_contra hn
  exact hw (Finset.mem_erase.mpr ⟨hn,(Polynomial.mem_nthRootsFinset (NeZero.pos m) _).mpr hw'⟩)

theorem sector_local (h : z ≠ 0) (ha : z^m ∈ slitPlane) :
    ∀ᶠ w in 𝓝 z, sector m w = sector m z := by
  have hc : ContinuousAt (fun w : ℂ => w/root m (w^m)) z :=
    continuousAt_id.div (((Complex.differentiableAt_log ha).continuousAt.comp (f:=fun w : ℂ => w^m)
      (continuousAt_id.pow m)).div_const _).cexp (Complex.exp_ne_zero _)
  filter_upwards [eventually_ne_nhds h,constant_near hc
    ((eventually_ne_nhds h).mono (fun _ e => sector_pow m e))] with w hw hw'
  apply Subtype.ext
  rw [sector_val m hw,sector_val m h]
  exact hw'

def rotate (m : ℕ) [NeZero m] : Equiv.Perm (Index m) where
  toFun a := rootIndex m (a.val * Cycle.omega m)
    (by rw [mul_pow,pow_index,Cycle.omega,(Complex.isPrimitiveRoot_exp m (NeZero.ne _)).pow_eq_one,mul_one])
  invFun a := rootIndex m (a.val / Cycle.omega m)
    (by rw [div_pow,pow_index,Cycle.omega,(Complex.isPrimitiveRoot_exp m (NeZero.ne _)).pow_eq_one,div_one])
  left_inv a := Subtype.ext (mul_div_cancel_right₀ _ (Complex.exp_ne_zero _))
  right_inv a := Subtype.ext (div_mul_cancel₀ _ (Complex.exp_ne_zero _))
end Radial
end Cover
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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

namespace Radial
variable {m : ℕ} [NeZero m] {z : ℂ}

theorem log_side {x : ℂ} (hx : x.re < 0) :
    Complex.log (-x) + π*I =
      if x.im < 0 then Complex.log x + 2*π*I else Complex.log x := by
  have hn : x ≠ 0 := fun h => by rw [h] at hx;simp at hx
  split
  next hi =>
    have h := Complex.log_mul hn (by norm_num : (-1:ℂ) ≠ 0)
      (by rw [arg_neg_one]; constructor <;> linarith [neg_pi_lt_arg x,arg_neg_iff.mpr hi,pi_pos])
    rw [mul_neg_one,log_neg_one] at h
    rw [h];ring
  next hi =>
    have hh : (-x).arg ≤ 0 := by
      rcases (not_lt.mp hi).eq_or_lt with hi|hi
      · exact (arg_eq_zero_iff.mpr ⟨by simp [hx.le],by simp [←hi]⟩).le
      · exact (arg_neg_iff.mpr (by simpa)).le
    have h := Complex.log_mul (neg_ne_zero.mpr hn) (by norm_num : (-1:ℂ) ≠ 0)
      (by rw [arg_neg_one]; constructor <;> linarith [neg_pi_lt_arg (-x),pi_pos])
    rw [neg_mul_neg,mul_one,log_neg_one] at h
    exact h.symm

def across (m : ℕ) [NeZero m] (w : ℂ) : Index m :=
  if (w^m).im < 0 then (rotate m).symm (sector m w) else sector m w

def left_root (m : ℕ) (w : ℂ) :=
  w / Complex.exp ((Complex.log (-(w^m)) + π*I) / m)

theorem across_val (h : z ≠ 0) (ha : (z^m).re < 0) :
    (across m z).val = left_root m z := by
  rw [left_root,log_side ha,across]
  split
  · change (sector m z).val / Cycle.omega m = _
    rw [sector_val m h,Cycle.omega,add_div,Complex.exp_add,root]
    ring
  · exact sector_val m h

theorem across_local (h : z ≠ 0) (ha : (z^m).re < 0) :
    ∀ᶠ w in 𝓝 z, sector m w =
      if (w^m).im < 0 then rotate m (across m z) else across m z := by
  have hc : -(z^m) ∈ slitPlane := Or.inl (by simpa)
  have he : ContinuousAt (left_root m) z :=
    continuousAt_id.div ((((Complex.differentiableAt_log hc).continuousAt.comp
      (f:=fun w : ℂ => -(w^m)) (continuousAt_id.pow m).neg).add_const _).div_const _).cexp
       (Complex.exp_ne_zero _)
  have hv : ∀ᶠ w in 𝓝 z, (across m w).val = left_root m w := by
    have hd : ContinuousAt (fun w : ℂ => (w^m).re) z := by fun_prop
    filter_upwards [eventually_ne_nhds h,hd.eventually (gt_mem_nhds ha)] with w hw hw'
    exact across_val hw hw'
  have hg : ∀ᶠ w in 𝓝 z, left_root m w ^ m = 1 :=
    hv.mono fun w hw => hw ▸ pow_index (across m w)
  filter_upwards [hv,constant_near he hg] with w hw hw'
  have ht : across m z = across m w := Subtype.ext (by rw [across_val h ha,hw,hw'])
  rw [ht,across]
  split <;> simp
end Radial
end Cover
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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

namespace Radial
variable {m : ℕ} [NeZero m] {z : ℂ}

def base (m : ℕ) (z : ℂ) := I * (2*z^m - 1)

theorem base_re (m : ℕ) (z : ℂ) : (base m z).re = -2 * (z^m).im := by simp [base]
theorem base_im (m : ℕ) (z : ℂ) : (base m z).im = 2 * (z^m).re - 1 := by simp [base]

theorem base_avoid (hz : z ≠ 0) (h : z^m ≠ 1) :
    base m z ≠ I ∧ base m z ≠ -I := by
  constructor
  · intro hh
    apply h
    have he := mul_left_cancel₀ Complex.I_ne_zero
      (show I * (2*z^m-1) = I*1 from by simpa only [mul_one] using hh)
    linear_combination he / 2
  · intro hh
    apply pow_ne_zero m hz
    have he := mul_left_cancel₀ Complex.I_ne_zero
      (show I * (2*z^m-1) = I*(-1) from by simpa using hh)
    linear_combination he / 2

def low (m : ℕ) [NeZero m] : Equiv.Perm (Index m × X) :=
  Equiv.prodCongr (rotate m) (Equiv.refl X)

variable (σ : Index m → Equiv.Perm X)

def high : Equiv.Perm (Index m × X) where
  toFun x := (x.1,σ x.1 x.2)
  invFun x := (x.1,(σ x.1).symm x.2)
  left_inv := by intro x;simp
  right_inv := by intro x;simp

def star : Atlas X where
  bad := Polynomial.nthRootsFinset m 1
  read z w :=
    if 1 < (z^m).re ∧ (z^m).im = 0 ∧ 0 < (w^m).im then σ (sector m z) else 1
  center z := by by_cases h : (z^m).im = 0 <;> simp [h]

def tag (m : ℕ) [NeZero m] (w : ℂ) (i : X) := (sector m w,i)

theorem relabel (hz : z ≠ 0) (i : X) :
    ∀ᶠ w in 𝓝 z,
      (three (high σ) (low m)).read (base m z) (base m w) (tag m z i)
      = tag m w ((star σ).read z w i) := by
  have h₁ : 1 < (base m z).im ↔ 1 < (z^m).re := by rw [base_im]; constructor <;> intro <;> linarith
  have h₂ : (base m z).im < -1 ↔ (z^m).re < 0 := by rw [base_im]; constructor <;> intro <;> linarith
  have h₃ : (base m z).re = 0 ↔ (z^m).im = 0 := by rw [base_re];constructor <;> intro <;> linarith
  have h₄ (w : ℂ) : (base m w).re < 0 ↔ 0 < (w^m).im :=
    by rw [base_re];constructor <;> intro <;> linarith
  have h₅ (w : ℂ) : 0 < (base m w).re ↔ (w^m).im < 0 :=
    by rw [base_re];constructor <;> intro <;> linarith
  simp only [three,star,h₁,h₂,h₃,h₄,h₅,tag]
  by_cases ht : z^m ∈ slitPlane
  · filter_upwards [sector_local hz ht] with w hw
    have h : ¬ ((z^m).re < 0 ∧ (z^m).im = 0 ∧ (w^m).im < 0) := by
      rintro ⟨hr,hi,-⟩
      rcases ht with h|h
      · exact lt_asymm hr h
      · exact h hi
    rw [hw,if_neg h]
    split <;> rfl
  rw [mem_slitPlane_iff,not_or,not_not] at ht
  have hr : (z^m).re < 0 := lt_of_le_of_ne (not_lt.mp ht.1) (fun he =>
    pow_ne_zero m hz (Complex.ext (by simp [he]) (by simp [ht.2])))
  have hlt : ¬ 1 < (z^m).re := by linarith
  filter_upwards [across_local hz hr] with w hw
  rw [hw,across]
  simp only [ht.2,hr,hlt,lt_self_iff_false,if_false,false_and,true_and]
  split <;> rfl
end Radial
end Cover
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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

namespace Radial
variable {m : ℕ} [NeZero m] {z : ℂ}

variable {σ : Index m → Equiv.Perm X}
  {H : ℂ → Matrix (Index m × X) (Index m × X) ℂ}

theorem base_bound (m : ℕ) (z : ℂ) : 1 + ‖base m z‖ ≤ 4 * (1+‖z‖)^m := by
  have hm := one_le_pow₀ (n:=m) (le_add_of_nonneg_right (norm_nonneg z))
  have hn := pow_le_pow_left₀ (norm_nonneg z) (le_add_of_nonneg_left zero_le_one) m
  have he := norm_sub_le (2*z^m) (1:ℂ)
  rw [norm_mul,norm_one,Complex.norm_two,norm_pow] at he
  rw [base,norm_mul,norm_I,one_mul]
  linarith

theorem pull_bound (m : ℕ) {g : ℂ → ℂ} (hg : Controlled g) :
    Controlled (fun z => g (base m z)) := by
  obtain ⟨C,n,hC,hn⟩ := hg
  refine ⟨C*4^n,m*n,by positivity,fun z => ?_⟩
  exact (hn _).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (base_bound m z) n) hC).trans_eq
      (by rw [mul_pow,←pow_mul,mul_assoc]))

theorem finite_bound {Y : Type v} [Fintype Y] {G : Y → ℂ → ℂ}
    (h : ∀ i, Controlled (G i)) (f : ℂ → Y) :
    Controlled (fun w => G (f w) w) := by
  choose C n hC hn using h
  let N := Finset.univ.sup n
  refine ⟨∑ i, C i,N,Finset.sum_nonneg (fun i _ => hC i),fun z => ?_⟩
  rw [Finset.sum_mul]
  apply (hn _ _).trans
  have hh : n (f z) ≤ N := Finset.le_sup (f:=n) (Finset.mem_univ _)
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z)) hh) (hC (f z))).trans
  exact Finset.single_le_sum (f:=fun i => C i * (1+‖z‖)^N)
    (fun i _ => mul_nonneg (hC i) (by positivity)) (Finset.mem_univ _)

def raw (H : ℂ → Matrix (Index m × X) (Index m × X) ℂ) (a : Index m) (z : ℂ) (i j : X) :=
  H (base m z) (tag m z i) (a,j)

theorem raw_bound (h : Good (three (high σ) (low m)) H) (a : Index m) (i j : X) :
    Controlled (fun z => raw H a z i j) :=
  finite_bound (fun k => pull_bound m (h.1 k (a,j))) (fun z => tag m z i)

theorem raw_smooth (h : Good (three (high σ) (low m)) H) (a : Index m)
    (hz : z ≠ 0) (h' : z^m ≠ 1) (i j : X) :
    AnalyticAt ℂ (fun w => raw H a w ((star σ).read z w i) j) z := by
  have hn : base m z ∉ (three (high σ) (low m)).bad := by
    simpa [three] using base_avoid hz h'
  have hd : AnalyticAt ℂ (base m) z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    exact Eventually.of_forall fun w => by unfold base; fun_prop
  apply ((h.2 _ hn (tag m z i) (a,j)).comp hd).congr
  filter_upwards [relabel σ hz i] with w hw
  simp only [Function.comp_apply,hw,raw]
end Radial
end Cover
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

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

namespace Radial
variable {m : ℕ} [NeZero m] {z : ℂ}

variable {σ : Index m → Equiv.Perm X}
  {H : ℂ → Matrix (Index m × X) (Index m × X) ℂ}

theorem complete_column (h : Good (three (high σ) (low m)) H) (a : Index m) (i j : X) :
    ∃ f : ℂ → ℂ, Controlled f ∧ AnalyticAt ℂ f 0 ∧
      ∀ z, z ≠ 0 → f z = raw H a z i j := by
  let g (z : ℂ) := raw H a z i j
  have hh : ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → DifferentiableAt ℂ g z := by
    have hn : (0:ℂ)^m ≠ 1 := by rw [zero_pow (NeZero.ne m)];norm_num
    have hc : ContinuousAt (fun t : ℂ => t^m) 0 := by fun_prop
    have hr : ((0:ℂ)^m).re < 1 := by simp [zero_pow (NeZero.ne m)]
    have hc' : ContinuousAt (fun t : ℂ => (t^m).re) 0 := by fun_prop
    filter_upwards [hc.eventually_ne hn,hc'.eventually (gt_mem_nhds hr)] with z hz hu
    intro hz'
    have h₁ := raw_smooth h a hz' hz i j
    have hi : ¬1 < (z^m).re := not_lt.mpr (le_of_lt hu)
    apply h₁.differentiableAt.congr_of_eventuallyEq
    exact Eventually.of_forall fun w => by simp [g,star,hi]
  obtain ⟨b,hb⟩ := removable (raw_bound h a i j) hh
  refine ⟨update g 0 b,update_controlled (raw_bound h a i j) _ _,?_,
    fun z hz => update_of_ne hz _ _⟩
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [hh] with z hz
  by_cases he : z = 0
  · exact he.symm ▸ hb
  exact (hz he).congr_of_eventuallyEq ((eventually_ne_nhds he).mono fun _ hw => update_of_ne hw _ _)

theorem star_good (h : Good (three (high σ) (low m)) H) (a : Index m) :
    ∃ G, Good (star σ) G ∧ ∀ z, z ≠ 0 → ∀ i j, G z i j = raw H a z i j := by
  choose f hf ha he using complete_column h a
  let G (z : ℂ) := Matrix.of fun i j => f i j z
  refine ⟨G,⟨hf,?_⟩,fun z hz i j => he i j z hz⟩
  intro z hz i j
  by_cases hu : z = 0
  · subst z
    simpa [G,star,zero_pow (NeZero.ne m),show ¬(1:ℝ)<0 from by norm_num] using ha i j
  · have h' : z^m ≠ 1 := fun e => hz ((Polynomial.mem_nthRootsFinset (NeZero.pos m) _).mpr e)
    exact (raw_smooth h a hu h' i j).congr ((eventually_ne_nhds hu).mono
      fun _ hw => (he _ j _ hw).symm)

theorem frame (σ : Index m → Equiv.Perm X) : Nonempty (Frame (star σ)) := by
  obtain ⟨H,hH,h₀⟩ := realize_three (high σ) (low m)
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (1/2:ℂ) (NeZero.pos m)
  have hw₀ : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne m)] at hw
    norm_num at hw
  obtain ⟨G,hG,he⟩ := star_good hH (sector m w)
  have h₁ : base m w = 0 := by rw [base,hw];ring
  have h₂ : w ∉ (star σ).bad := by
    simp only [star,Polynomial.mem_nthRootsFinset (NeZero.pos m),hw]
    norm_num
  have h₃ : G w = 1 := by
    apply Matrix.ext
    intro i j
    rw [he w hw₀,raw,h₁,h₀]
    simp [tag,Matrix.one_apply]
  exact frame_of hG h₂ (by simp [h₃])
end Radial
end Cover
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Cover.Radial.frame

end
