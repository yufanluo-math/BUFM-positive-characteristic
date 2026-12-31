import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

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

/-- Quantitative bounds for the multiplicative Cousin iteration. -/
def δ (n : ℕ) : ℝ := (1/2 : ℝ)^n / 8
def ε (K : ℝ) (n : ℕ) : ℝ := (1/4 : ℝ)^n / (8*K)
def β (n : ℕ) : ℝ := (1-(1/2 : ℝ)^n) / 2

theorem δpos (n : ℕ) : 0 < δ n := by unfold δ; positivity

theorem εpos {K : ℝ} (hK : 0 < K) (n : ℕ) : 0 < ε K n := by unfold ε; positivity

theorem small (n : ℕ) : δ n ≤ 1/8 :=
  div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)

theorem βstep (n : ℕ) : β n + 2 * δ n = β (n+1) := by
  unfold β δ
  rw [pow_succ]
  ring

theorem βsmall (n : ℕ) : β n ≤ 1/2 := by
  unfold β
  have h : 0 < (1/2:ℝ)^n := by positivity
  linarith

theorem shrink {K : ℝ} (hK : 0 < K) (n : ℕ) :
    K * 2^n * ε K n = δ n := by
  unfold ε δ
  rw [mul_div_assoc',mul_assoc,←mul_pow,show (2:ℝ)*(1/4)=1/2 by norm_num]
  field_simp; ring

theorem improve {K : ℝ} (hK : 0 < K) (n : ℕ) :
    2 * ε K n * δ n ≤ ε K (n+1) := by
  have h : ε K (n+1) = ε K n / 4 := by unfold ε; rw [pow_succ]; ring
  rw [h]
  exact (mul_le_mul_of_nonneg_left (small n) (by have := εpos hK n; positivity)).trans
    (le_of_eq (by ring))

theorem near_unit {a : D} (ha : ‖a‖ ≤ 1/2) : IsUnit (1+a) := by
  have h : ‖-a‖ < 1 := by rw [norm_neg]; linarith
  simpa only [Units.val_oneSub,sub_neg_eq_add] using (Units.oneSub _ h).isUnit

theorem inverse_bound {a : D} (ha : ‖a‖ ≤ 1/2) : ‖Ring.inverse (1+a)‖ ≤ 2 := by
  let y := Ring.inverse (1+a)
  have h : y + y*a = 1 := by
    simpa only [mul_add,mul_one] using Ring.inverse_mul_cancel _ (near_unit ha)
  have hh : ‖y‖ ≤ ‖(1:D)‖ + ‖y*a‖ := by
    have e : 1-y*a = y := by rw [← h,add_sub_cancel_right]
    exact (congrArg norm e.symm).le.trans (norm_sub_le _ _)
  rw [norm_one] at hh
  have hb := (norm_mul_le y a).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  change ‖y‖ ≤ _
  linarith

theorem newton_factor {a : D} (ha : ‖a‖ ≤ 1/2) (b t : D) (h : t=a-b) :
    (1+t)*(1+b) = (1+a)*(1+Ring.inverse (1+a)*t*b) := by
  rw [mul_add (1+a),mul_one,←mul_assoc,←mul_assoc,Ring.mul_inverse_cancel _ (near_unit ha),
    one_mul,add_mul,one_mul,mul_add t,mul_one]
  rw [h]
  abel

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

def Small (s : Set ℂ) (f : ℂ → D) (r : ℝ) : Prop :=
  ∀ x ∈ s, DifferentiableAt ℂ f x ∧ ‖f x‖ ≤ r

/-- Two shrinking families of charts with additive Cousin splitting. -/
structure Pair (D : Type u) [NormedRing D] [NormedAlgebra ℂ D] where
  L : ℕ → Set ℂ
  R : ℕ → Set ℂ
  left : ∀ n, L (n+1) ⊆ L n
  right : ∀ n, R (n+1) ⊆ R n
  K : ℝ
  positive : 0 < K
  link : ℂ → ℂ → Prop
  split : ∀ n f, Small (L n ∩ R n) f (ε K n) →
    ∃ a b : ℂ → D, Small (L (n+1)) a (δ n) ∧ Small (R (n+1)) b (δ n) ∧
      (∀ x ∈ L (n+1), ∀ y ∈ L (n+1), link x y → a x = a y) ∧
      ∀ z ∈ L (n+1) ∩ R (n+1), f z = a z - b z

structure Stage (P : Pair D) (H : ℂ → D) (n : ℕ) where
  A : ℂ → D
  B : ℂ → D
  E : ℂ → D
  l : Small (P.L n) (fun z => A z - 1) (β n)
  r : Small (P.R n) (fun z => B z - 1) (β n)
  e : Small (P.L n ∩ P.R n) E (ε P.K n)
  linked : ∀ x ∈ P.L n, ∀ y ∈ P.L n, P.link x y → A x = A y
  factor : ∀ z ∈ P.L n ∩ P.R n, H z * B z = A z * (1 + E z)

theorem near_bound {A : D} (n : ℕ) (h : ‖A - 1‖ ≤ β n) :
    ‖A‖ ≤ 2 ∧ IsUnit A := by
  have hh := h.trans (βsmall _)
  have he : 1 + (A-1) = A := add_sub_cancel _ _
  constructor
  · have ht := norm_add_le (1:D) (A-1)
    rw [he,norm_one] at ht
    linarith
  · exact he ▸ near_unit hh

theorem stage_shift (n : ℕ) {S T : Set ℂ} (h : T ⊆ S) {A a : ℂ → D}
    (hA : Small S (fun z => A z - 1) (β n)) (ha : Small T a (δ n)) :
    Small T (fun z => A z * (1+a z) - 1) (β (n+1)) ∧
      ∀ z ∈ T, ‖A z * (1+a z) - A z‖ ≤ 2 * δ n := by
  have hb (z : ℂ) (hz : z ∈ T) : ‖A z * a z‖ ≤ 2 * δ n :=
    (norm_mul_le _ _).trans (mul_le_mul (near_bound n (hA z (h hz)).2).1 (ha z hz).2
      (norm_nonneg _) (by norm_num))
  constructor
  · intro z hz
    obtain ⟨hd,hn⟩ := hA z (h hz)
    have hd' : DifferentiableAt ℂ A z := by
      simpa only [sub_add_cancel] using hd.add_const (1:D)
    refine ⟨(hd'.mul ((ha z hz).1.const_add 1)).sub_const _,?_⟩
    change ‖A z * (1+a z) - 1‖ ≤ _
    rw [mul_add,mul_one,add_sub_right_comm,←βstep]
    exact (norm_add_le _ _).trans (add_le_add hn (hb z hz))
  intro z hz
  rw [mul_add,mul_one,add_sub_cancel_left]
  exact hb z hz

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

variable {P : Pair D} {H : ℂ → D} {n : ℕ}

theorem newton_error (n : ℕ) {K : ℝ} (hK : 0 < K)
    {s : Set ℂ} {a b f : ℂ → D} (ha : Small s a (δ n)) (hb : Small s b (δ n))
    (hf : Small s f (ε K n)) :
    Small s (fun z => Ring.inverse (1+a z) * f z * b z) (ε K (n+1)) := by
  intro z hz
  obtain ⟨hA,hA'⟩ := ha z hz
  obtain ⟨hB,hB'⟩ := hb z hz
  obtain ⟨hF,hF'⟩ := hf z hz
  have h : ‖a z‖ ≤ 1/2 := hA'.trans ((small n).trans (by norm_num))
  refine ⟨(((hA.const_add 1).inverse (near_unit h)).mul hF).mul hB,?_⟩
  have he := (norm_mul_le (Ring.inverse (1+a z)) (f z)).trans
    (mul_le_mul (inverse_bound h) hF' (norm_nonneg _) (by norm_num))
  exact (norm_mul_le _ _).trans ((mul_le_mul he hB' (norm_nonneg _)
    (by have := εpos hK n; positivity)).trans (improve hK n))

def improves (s : Stage P H n) (t : Stage P H (n+1)) : Prop :=
  (∀ z ∈ P.L (n+1), ‖t.A z - s.A z‖ ≤ 2 * δ n) ∧
  (∀ z ∈ P.R (n+1), ‖t.B z - s.B z‖ ≤ 2 * δ n)

theorem advance (s : Stage P H n) : ∃ t, improves s t := by
  obtain ⟨a,b,ha,hb,hlink,hab⟩ := P.split n s.E s.e
  obtain ⟨hA,hA'⟩ := stage_shift n (P.left n) s.l ha
  obtain ⟨hB,hB'⟩ := stage_shift n (P.right n) s.r hb
  refine ⟨⟨fun z => s.A z * (1+a z),fun z => s.B z * (1+b z),
      fun z => Ring.inverse (1+a z) * s.E z * b z, hA,hB,?_,?_,?_⟩,hA',hB'⟩
  · exact newton_error n P.positive (fun x h => ha x h.1) (fun x h => hb x h.2)
      (fun x h => s.e x ⟨P.left n h.1,P.right n h.2⟩)
  · intro x hx y hy hxy
    dsimp only
    rw [s.linked x (P.left n hx) y (P.left n hy) hxy,hlink x hx y hy hxy]
  intro z hz
  have ht : ‖a z‖ ≤ 1/2 := (ha z hz.1).2.trans ((small n).trans (by norm_num))
  rw [←mul_assoc,s.factor z ⟨P.left n hz.1,P.right n hz.2⟩,mul_assoc,
    newton_factor ht (b z) (s.E z) (hab z hz),←mul_assoc]

def stages (s : Stage P H 0) : ∀ n, Stage P H n
  | 0 => s
  | n+1 => (advance (stages s n)).choose

theorem adjacent (s : Stage P H 0) (n : ℕ) : improves (stages s n) (stages s (n+1)) := by
  rw [stages]
  exact (advance (stages s n)).choose_spec

def start (P : Pair D) (H : ℂ → D) (h : Small (P.L 0 ∩ P.R 0) (fun z => H z-1) (ε P.K 0)) :
    Stage P H 0 :=
  ⟨fun _ => 1,fun _ => 1,fun z => H z - 1,
    fun _ _ => ⟨differentiableAt_const _,by simp [β]⟩,
    fun _ _ => ⟨differentiableAt_const _,by simp [β]⟩,
    h,fun _ _ _ _ _ => rfl,fun z _ => by simp⟩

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

def FrameOn (s : Set ℂ) (A : ℂ → D) : Prop :=
  ∀ z ∈ s, DifferentiableAt ℂ A z ∧ IsUnit (A z) ∧ ‖A z - 1‖ ≤ 1/2

theorem stage_limit {V : Set ℂ} (hV : IsOpen V) (a : ℕ → ℂ → D)
    (ha : ∀ n, Small V (fun z => a n z - 1) (β n))
    (hδ : ∀ n z, z ∈ V → ‖a (n+1) z-a n z‖ ≤ 2 * δ n) :
    ∃ A : ℂ → D, FrameOn V A ∧ ∀ z ∈ V, Tendsto (fun n => a n z) atTop (𝓝 (A z)) := by
  let f (n : ℕ) (z : ℂ) := a (n+1) z - a n z
  let A (z : ℂ) := (∑' n, f n z) + a 0 z
  have hs : Summable (fun n => 2 * δ n) :=
    ((summable_geometric_of_lt_one (r:=1/2) (by norm_num) (by norm_num)).div_const 8).mul_left _
  have hl (z : ℂ) (hz : z ∈ V) : Tendsto (fun n => a n z) atTop (𝓝 (A z)) := by
    have h := (hs.of_norm_bounded (f:=fun n => f n z) _ (fun n => hδ n z hz)).hasSum.tendsto_sum_nat
    have ht := h.add_const (a 0 z)
    have he (n : ℕ) : ∑ i ∈ Finset.range n, f i z = a n z - a 0 z :=
      Finset.sum_range_sub (fun i => a i z) n
    simpa only [he,sub_add_cancel] using ht
  have hd (n : ℕ) (z : ℂ) (hz : z ∈ V) : DifferentiableAt ℂ (a n) z := by
    simpa only [sub_add_cancel] using (ha n z hz).1.add_const (1:D)
  have hF (n : ℕ) : DifferentiableOn ℂ (f n) V :=
    fun z hz => ((hd _ z hz).sub (hd _ z hz)).differentiableWithinAt
  have H := Complex.differentiableOn_tsum_of_summable_norm hs hF hV hδ
  refine ⟨A,fun z hz => ⟨(H.differentiableAt (hV.mem_nhds hz)).add (hd _ z hz),?_⟩,hl⟩
  have hA : ‖A z - 1‖ ≤ 1/2 := le_of_tendsto' ((hl z hz).sub_const (1:D)).norm
    (fun n => (ha n z hz).2.trans (βsmall n))
  exact ⟨by simpa using near_unit hA,hA⟩

theorem Pair.factor (P : Pair D) {V W : Set ℂ} (hV : IsOpen V) (hW : IsOpen W)
    (hl : ∀ n, V ⊆ P.L n) (hr : ∀ n, W ⊆ P.R n)
    (H : ℂ → D) (hH : Small (P.L 0 ∩ P.R 0) (fun z => H z-1) (ε P.K 0)) :
    ∃ A B : ℂ → D, FrameOn V A ∧ FrameOn W B ∧
       (∀ x ∈ V, ∀ y ∈ V, P.link x y → A x = A y) ∧ ∀ z ∈ V ∩ W, H z * B z = A z := by
  let s := start P H hH
  obtain ⟨A,hA,ha⟩ := stage_limit hV (fun n => (stages s n).A)
    (fun n z hz => (stages s n).l z (hl n hz))
    (fun n z hz => (adjacent s n).1 z (hl _ hz))
  obtain ⟨B,hB,hb⟩ := stage_limit hW (fun n => (stages s n).B)
    (fun n z hz => (stages s n).r z (hr n hz))
    (fun n z hz => (adjacent s n).2 z (hr _ hz))
  refine ⟨A,B,hA,hB,?_,fun z hz => ?_⟩
  · intro x hx y hy hxy
    have et : (fun n => (stages s n).A x) = (fun n => (stages s n).A y) := funext
      fun n => (stages s n).linked x (hl n hx) y (hl n hy) hxy
    exact tendsto_nhds_unique (ha x hx) (et.symm ▸ ha y hy)
  have hε : Tendsto (ε P.K) atTop (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/4:ℝ)) (by norm_num)
        (by norm_num)).div_const (8 * P.K)
  have hE : Tendsto (fun n => (stages s n).E z) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => norm_nonneg _)
        (fun n => ((stages s n).e z ⟨hl n hz.1,hr n hz.2⟩).2))
  have h := (ha z hz.1).mul (hE.const_add (1:D))
  rw [add_zero,mul_one] at h
  have eq : (fun n => H z * (stages s n).B z) =
      (fun n => (stages s n).A z * (1+(stages s n).E z)) :=
    funext fun n => (stages s n).factor z ⟨hl n hz.1,hr n hz.2⟩
  exact tendsto_nhds_unique ((hb z hz.2).const_mul (H z)) (eq.symm ▸ h)

end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Pair.factor
