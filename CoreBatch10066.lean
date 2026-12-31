import RedITShift
import CoreBatch10045
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.SmoothTransition


-- RedITScale
section





set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory Asymptotic
variable {C : Chart G E} [MeasurableSpace G] [BorelSpace G]
    {I : Type z} [Fintype I] (μ : Measure G) (X : I → Motion C)

def l1 (p : space C) := ∫ x, ‖p.val x‖ ∂μ

lemma l1_nonneg (p : space C) : 0 ≤ l1 μ p := integral_nonneg fun _ => norm_nonneg _

lemma l1_smul (a : ℂ) (p : space C) : l1 μ (a • p) = ‖a‖ * l1 μ p := by
  change (∫ x, ‖a • p.val x‖ ∂μ) = _
  simp_rw [norm_smul,integral_const_mul]
  rfl

lemma l1_right [μ.IsMulRightInvariant] (a : G) (p : space C) :
    l1 μ (right C a p) = l1 μ p :=
  integral_mul_right_eq_self (fun x => ‖p.val x‖) a

def size : ℕ → space C → ℝ
  | 0,p => l1 μ p
  | k+1,p => size k p + ∑ i, size k ((X i).D p)

lemma size_nonneg (k : ℕ) (p : space C) : 0 ≤ size μ X k p := by
  induction k generalizing p with
  | zero => exact l1_nonneg _ _
  | succ k ih => rw [size];exact add_nonneg (ih _) (Finset.sum_nonneg fun _ _ => ih _)

lemma size_mono (p : space C) : Monotone (fun k => size μ X k p) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [size]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => size_nonneg _ _ _ _)

def scale : Scale (space C) where
  size := size μ X
  nonneg := size_nonneg _ _
  mono h p := size_mono μ X p h

lemma size_smul (k : ℕ) (a : ℂ) (p : space C) :
    size μ X k (a • p) = ‖a‖ * size μ X k p := by
  induction k generalizing p with
  | zero => exact l1_smul _ _ _
  | succ k ih =>
    rw [size,size,ih,mul_add,Finset.mul_sum]
    simp_rw [map_smul,ih]

lemma controlled_D (i : I) : Controlled (scale μ X) (X i).D := by
  intro k
  refine ⟨k+1,1,zero_le_one,fun p => ?_⟩
  simp only [one_mul,scale,size]
  exact (Finset.single_le_sum (s:=Finset.univ)
    (f:=fun j => size μ X k ((X j).D p)) (fun _ _ => size_nonneg _ _ _ _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left (size_nonneg _ _ _ _))

lemma controlled_right [μ.IsMulRightInvariant] (a : G)
    (h : ∀ i, ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ p, (X i).D (right C a p) = z • right C a ((X i).D p)) :
    Controlled (scale μ X) (right C a) := by
  have he : ∀ k p, size μ X k (right C a p) = size μ X k p := by
    intro k
    induction k with
    | zero => exact l1_right μ a
    | succ k ih =>
      intro p
      rw [size,size,ih]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨z,hz,h⟩ := h i
      rw [h,size_smul,hz,one_mul,ih]
  exact fun k => ⟨k,1,zero_le_one,fun p => by simp [scale,he]⟩


end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedITAverage
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory Asymptotic

structure Rep (G : Type u) [Group G] [TopologicalSpace G]
    (Y : Type w) [NormedAddCommGroup Y] [NormedSpace ℂ Y] where
  act : G → Y →L[ℂ] Y
  one : ∀ x, act 1 x = x
  mul : ∀ a b x, act (a*b) x = act a (act b x)
  strong : ∀ x, Continuous (fun g => act g x)
  norm : ∀ g x, ‖act g x‖ = ‖x‖

namespace Rep
variable {C : Chart G E} [MeasurableSpace G] [BorelSpace G]
    (π : Rep G Y) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

def integral (p : space C) (v : Y) := ∫ g, p.val g • π.act g v ∂μ

lemma integrable (p : space C) (v : Y) :
    Integrable (fun g => p.val g • π.act g v) μ :=
  ((continuous p).smul (π.strong v)).integrable_of_hasCompactSupport
    (HasCompactSupport.smul_right (f':=fun g => π.act g v) (compact p))

theorem integral_bound (p : space C) (v : Y) :
    ‖π.integral μ p v‖ ≤ l1 μ p * ‖v‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul,π.norm,integral_mul_const,l1]

def average (p : space C) : Y →L[ℂ] Y := by
  let T : Y →ₗ[ℂ] Y :=
    { toFun := π.integral μ p
      map_add' := by
        intro v w
        simp only [integral,map_add,smul_add]
        exact integral_add (π.integrable _ _ _) (π.integrable _ _ _)
      map_smul' := by
        intro c v
        simp only [integral,map_smul,RingHom.id_apply]
        rw [← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun g => smul_comm _ _ _) }
  exact T.mkContinuous (l1 μ p) (π.integral_bound μ p)

def pair (C : Chart G E) (v : Y) : space C →ₗ[ℂ] Y where
  toFun p := π.integral μ p v
  map_add' p q := by
    change (∫ g, (p.val g + q.val g) • π.act g v ∂μ) = _
    simp_rw [add_smul]
    exact integral_add (π.integrable _ _ _) (π.integrable _ _ _)
  map_smul' c p := by
    change (∫ g, (c * p.val g) • π.act g v ∂μ) = c • _
    simp_rw [← smul_smul]
    exact integral_smul _ _

lemma pair_apply (v : Y) (p : space C) : π.pair μ C v p = π.average μ p v := rfl

lemma average_bound (p : space C) (v : Y) : ‖π.average μ p v‖ ≤ l1 μ p * ‖v‖ :=
  π.integral_bound μ p v

lemma pair_order {I : Type z} [Fintype I] (X : I → Motion C) (v : Y) :
    FiniteOrder (scale μ X) (π.pair μ C v) := by
  refine ⟨0,‖v‖,norm_nonneg _,fun p => ?_⟩
  rw [mul_comm]
  exact π.integral_bound μ p v

lemma average_right [μ.IsMulRightInvariant] (a : G) (p : space C) (v : Y) :
    π.average μ (right C a p) v = π.average μ p (π.act a⁻¹ v) := by
  change (∫ g, p.val (g*a) • π.act g v ∂μ) = ∫ g, p.val g • π.act g (π.act a⁻¹ v) ∂μ
  rw [← integral_mul_right_eq_self (fun g => p.val g • π.act g (π.act a⁻¹ v)) a]
  simp_rw [← π.mul,mul_inv_cancel_right]

lemma average_left [CompleteSpace Y] [μ.IsMulLeftInvariant] (a : G) (p : space C) (v : Y) :
    π.average μ (left C a p) v = π.act a⁻¹ (π.average μ p v) := by
  change (∫ g, p.val (a*g) • π.act g v ∂μ) = π.act a⁻¹ (∫ g, p.val g • π.act g v ∂μ)
  rw [← (π.act a⁻¹).integral_comp_comm (π.integrable μ p v)]
  rw [← integral_mul_left_eq_self (fun g => π.act a⁻¹ (p.val g • π.act g v)) a]
  simp_rw [map_smul,← π.mul,inv_mul_cancel_left]

end Rep


end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedITDilate
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory Asymptotic
variable {C : Chart G E} {f : G → ℂ}

section
variable [MeasurableSpace G] [BorelSpace G] {I : Type z} [Fintype I]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (X : I → Motion C)

lemma l1_add_le (p q : space C) : l1 μ (p+q) ≤ l1 μ p + l1 μ q := by
  have hp := ((continuous p).integrable_of_hasCompactSupport (μ:=μ) (compact p)).norm
  have hq := ((continuous q).integrable_of_hasCompactSupport (μ:=μ) (compact q)).norm
  have h := ((continuous (p+q)).integrable_of_hasCompactSupport (μ:=μ) (compact (p+q))).norm
  unfold l1
  rw [← integral_add hp hq]
  exact integral_mono h (hp.add hq) (fun _ => norm_add_le _ _)

lemma size_add_le (k : ℕ) (p q : space C) :
    size μ X k (p+q) ≤ size μ X k p + size μ X k q := by
  induction k generalizing p q with
  | zero => exact l1_add_le μ p q
  | succ k ih =>
    rw [size,size,size,add_add_add_comm]
    apply add_le_add (ih _ _)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by rw [map_add];exact ih _ _

end

lemma Smooth.comp_re (h : Smooth C f) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) :
    Smooth C (fun x => ψ (f x).re) := by
  obtain ⟨F,hF,h⟩ := h
  exact ⟨_,hψ.comp (Complex.reCLM.contDiff.comp hF),fun x => congrArg (fun z : ℂ => ψ z.re) (h x)⟩

lemma Smooth.re (h : Smooth C f) : Smooth C (fun x => ((f x).re:ℂ)) :=
  h.comp_re Complex.ofRealCLM.contDiff

namespace Cutoff

variable {ψ : ℝ → ℂ}

lemma rescale (hf : Smooth C f) (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) :
    Smooth C (fun x => ψ (t * (f x).re)) :=
  hf.comp_re (hψ.comp (contDiff_const.mul contDiff_id))

lemma differential (D : Motion C) (hf : Smooth C f) (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) :
    D.raw (fun x => ψ (t * (f x).re)) =
      fun x => (t:ℂ) * (deriv ψ (t*(f x).re) * ((D.raw f x).re:ℂ)) := by
  funext x
  have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (D.deriv_zero hf x)).const_mul t
  have ht := (hψ.differentiable (by simp) _).hasDerivAt.scomp 0 h
  change deriv (fun s => ψ (t*(f (D.act s x)).re)) 0 = _
  have ht_deriv : deriv (fun s => ψ (t*(f (D.act s x)).re)) 0 =
      (t * (D.raw f x).re) • deriv ψ (t*(f (D.act 0 x)).re) := ht.deriv
  rw [ht_deriv,D.start,Complex.real_smul,Complex.ofReal_mul]
  ring

lemma rule (D : Motion C) (hf : Smooth C f) (hψ : ContDiff ℝ ∞ ψ)
    (p : space C) (t : ℝ) :
    D.D (multiply (rescale hf hψ t) p) =
      (t:ℂ) • multiply (rescale hf (contDiff_infty_iff_deriv.mp hψ).2 t)
        (multiply (D.smooth_raw hf).re p) +
        multiply (rescale hf hψ t) (D.D p) := by
  rw [D.product_D]
  congr 1
  apply Subtype.ext
  funext x
  rw [multiply_apply,differential D hf hψ t]
  change _ = (t:ℂ) * (deriv ψ (t*(f x).re) * (((D.raw f x).re:ℂ) * p.val x))
  ring

end Cutoff


end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedITGrowth
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory Asymptotic
variable {C : Chart G E} {f : G → ℂ}
    [MeasurableSpace G] [BorelSpace G] {I : Type z} [Fintype I]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (X : I → Motion C)

namespace Cutoff

variable {ψ : ℝ → ℂ}

lemma l1_bound (hf : Smooth C f) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (p : space C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t, l1 μ (multiply (rescale hf hψ t) p) ≤ A := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hψ.continuous
  have hb := (norm_nonneg _).trans (hB 0)
  refine ⟨B * l1 μ p,mul_nonneg hb (l1_nonneg μ p),fun t => ?_⟩
  let q := multiply (rescale hf hψ t) p
  have hp := ((continuous p).integrable_of_hasCompactSupport (μ:=μ) (compact p)).norm
  have hq := ((continuous q).integrable_of_hasCompactSupport (μ:=μ) (compact q)).norm
  unfold l1
  rw [← integral_const_mul]
  apply integral_mono hq (hp.const_mul B)
  intro x
  change ‖ψ (t*(f x).re) * p.val x‖ ≤ B * ‖p.val x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

theorem growth (k : ℕ) (hf : Smooth C f) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (p : space C) : ∃ A : ℝ, 0 ≤ A ∧
      ∀ t : ℝ, 1 ≤ t → size μ X k (multiply (rescale hf hψ t) p) ≤ A * t^k := by
  induction k generalizing ψ p with
  | zero =>
    obtain ⟨A,hA,ha⟩ := l1_bound μ hf hψ hc p
    exact ⟨A,hA,fun t _ => by simpa only [pow_zero,mul_one,size] using ha t⟩
  | succ k ih =>
    obtain ⟨A,hA,ha⟩ := ih hψ hc p
    choose B hB hb using fun i => ih (contDiff_infty_iff_deriv.mp hψ).2 hc.deriv
      (multiply ((X i).smooth_raw hf).re p)
    choose D hD hd using fun i => ih hψ hc ((X i).D p)
    refine ⟨A + ∑ i, (B i + D i),add_nonneg hA
      (Finset.sum_nonneg fun i _ => add_nonneg (hB i) (hD i)),fun t ht => ?_⟩
    have h₀ : 0 ≤ t := zero_le_one.trans ht
    have hp : t^k ≤ t^(k+1) := pow_le_pow_right₀ ht (Nat.le_succ _)
    rw [size,add_mul,Finset.sum_mul]
    apply add_le_add ((ha t ht).trans (mul_le_mul_of_nonneg_left hp hA))
    apply Finset.sum_le_sum
    intro i _
    rw [rule (X i) hf hψ p t,add_mul]
    refine (size_add_le μ X _ _ _).trans (add_le_add ?_
      ((hd i t ht).trans (mul_le_mul_of_nonneg_left hp (hD i))))
    rw [size_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₀]
    exact (mul_le_mul_of_nonneg_left (hb i t ht) h₀).trans_eq
      (by rw [pow_succ];ring)

end Cutoff


end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedITKill
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory Asymptotic
variable {C : Chart G E} {f : G → ℂ}

def Vanishes (L : space C →ₗ[ℂ] Y) (U : Set G) : Prop :=
  ∀ p : space C, tsupport p.val ⊆ U → L p = 0

lemma Smooth.pow (h : Smooth C f) (k : ℕ) : Smooth C (f^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Smooth.const C 1
  | succ k ih => rw [pow_succ]; exact ih.mul h

lemma tsupport_multiply (h : Smooth C f) (p : space C) :
    tsupport (multiply h p).val ⊆ tsupport p.val := tsupport_mul_subset_right

namespace Cutoff

lemma bump (m : ℕ) : ∃ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
    ∀ t, t^2 < 1 → ψ t = (t:ℂ)^m := by
  let ψ := fun t : ℝ => (Real.smoothTransition (2-t^2):ℂ)*(t:ℂ)^m
  have h : ContDiff ℝ ∞ ψ :=
    (Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_id.pow 2)))).mul (Complex.ofRealCLM.contDiff.pow _)
  refine ⟨ψ,h,?_,fun t ht => ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-2:ℝ)) (b:=2))
    intro t ht
    have h' : t^2 < 2 := by
      by_contra! he
      apply ht
      simp only [ψ,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr he),Complex.ofReal_zero,zero_mul]
    constructor <;> nlinarith
  dsimp only [ψ]
  rw [Real.smoothTransition.one_of_one_le (by linarith),Complex.ofReal_one,one_mul]

lemma power_estimate {k : ℕ} {A B : ℝ} (hb : 0 ≤ B)
    (h : ∀ t : ℝ, 1 ≤ t → t^(k+1) * B ≤ A * t^k) : B = 0 := by
  by_contra hn
  have h₀ : 0 < B := lt_of_le_of_ne hb (Ne.symm hn)
  let t := max 1 (A/B+1)
  have ht : 1 ≤ t := le_max_left _ _
  have hh : A < t*B := (div_lt_iff₀ h₀).mp (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
  have hp : 0 < t^k := pow_pos (zero_lt_one.trans_le ht) _
  have he := h t ht
  rw [pow_succ,mul_assoc,mul_comm A] at he
  exact (not_lt.mpr he) (mul_lt_mul_of_pos_left hh hp)

variable [MeasurableSpace G] [BorelSpace G] {I : Type z} [Fintype I]
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {X : I → Motion C}
variable {L : space C →ₗ[ℂ] Y} {U : Set G} {k : ℕ} {B : ℝ}

theorem kill_real (hB : 0 ≤ B) (hk : ∀ p, ‖L p‖ ≤ B * size μ X k p)
    (hU : Vanishes L U) (hf : Smooth C f) (p : space C)
    (hp : ∀ g ∈ tsupport p.val, (f g).re ≠ 0 → g ∈ U) :
    L (multiply (hf.re.pow (k+1)) p) = 0 := by
  obtain ⟨ψ,hψ,hc,hψ₀⟩ := bump (k+1)
  obtain ⟨A,hA,ha⟩ := growth μ X k hf hψ hc p
  let q := multiply (hf.re.pow (k+1)) p
  apply norm_eq_zero.mp
  refine power_estimate (A:=B*A) (k:=k) (norm_nonneg _) (fun t ht => ?_)
  let q' := multiply (rescale hf hψ t) p
  let W := {x : G | 1 ≤ (t * (f x).re)^2}
  have hw : IsClosed W := isClosed_le continuous_const
    ((continuous_const.mul (Complex.continuous_re.comp hf.continuous)).pow 2)
  have hs : tsupport (q' - (t:ℂ)^(k+1) • q).val ⊆ tsupport p.val ∩ W := by
    refine closure_minimal ?_ ((isClosed_tsupport _).inter hw)
    intro g hg
    change ψ (t*(f g).re) * p.val g -
      (t:ℂ)^(k+1) * (((f g).re:ℂ)^(k+1) * p.val g) ≠ 0 at hg
    constructor
    · by_contra hn
      exact hg (by rw [image_eq_zero_of_nmem_tsupport hn,mul_zero,mul_zero,mul_zero,sub_zero])
    · exact le_of_not_gt fun h => hg (by
        rw [hψ₀ _ h,Complex.ofReal_mul,mul_pow,mul_assoc,sub_self])
  have he := hU _ (hs.trans (fun g hg => hp g hg.1 fun hn => by
    have h : 1 ≤ (t*(f g).re)^2 := hg.2
    norm_num [hn] at h))
  rw [map_sub,map_smul,sub_eq_zero] at he
  have hbound := (hk q').trans (mul_le_mul_of_nonneg_left (ha t ht) hB)
  rw [he,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans ht),← mul_assoc] at hbound
  exact hbound

end Cutoff


end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedITDivide
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open scoped ComplexConjugate
variable {C : Chart G E} {f : G → ℂ}

lemma Smooth.post (hf : Smooth C f) {φ : ℂ → ℂ} (h : ContDiff ℝ ∞ φ) :
    Smooth C (fun x => φ (f x)) := by
  obtain ⟨F,hF,hf⟩ := hf
  exact ⟨_,h.comp hF,fun x => congrArg φ (hf x)⟩

lemma Smooth.conjugate (hf : Smooth C f) : Smooth C (fun x => conj (f x)) :=
  hf.post Complex.conjCLE.toContinuousLinearMap.contDiff

lemma Smooth.im (hf : Smooth C f) : Smooth C (fun x => ((f x).im:ℂ)) :=
  hf.post (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff)

lemma Smooth.norm_sq (hf : Smooth C f) : Smooth C (fun x => (‖f x‖^2:ℂ)) := by
  simpa only [← Complex.ofReal_pow,Pi.mul_def,Complex.mul_conj,Complex.normSq_eq_norm_sq] using
    hf.mul hf.conjugate

def denominator (δ x : ℝ) := x + Real.smoothTransition (δ - x)

lemma denom_pos {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 0 ≤ x) :
    0 < denominator δ x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,denominator,zero_add,sub_zero]
    exact lt_of_le_of_ne (Real.smoothTransition.nonneg δ)
      (Ne.symm (mt Real.smoothTransition.zero_iff_nonpos.mp (not_le.mpr hδ)))
  exact add_pos_of_pos_of_nonneg h (Real.smoothTransition.nonneg _)

lemma divide_value {K : Set G} (hK : IsCompact K) (hf : Smooth C f) (hn : ∀ x ∈ K, f x ≠ 0) :
    ∃ u : G → ℂ, Smooth C u ∧ ∀ g ∈ K, f g * u g = 1 := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨_,Smooth.const C 0,fun _ hx => (h ▸ hx : _ ∈ (∅:Set G)).elim⟩
  obtain ⟨x,hx,hle⟩ := hK.exists_isMinOn h (hf.continuous.norm.pow 2).continuousOn
  let δ := ‖f x‖^2
  have hd : 0 < δ := pow_pos (norm_pos_iff.mpr (hn x hx)) _
  let d := fun z : ℂ => (denominator δ (‖z‖^2):ℂ)
  have hnz : ∀ z, d z ≠ 0 := fun _ => Complex.ofReal_ne_zero.mpr
    (denom_pos hd (sq_nonneg _)).ne'
  have hsm : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖^2) := by
    have hh := (Complex.reCLM.contDiff (n:=∞)).comp (contDiff_id.mul Complex.conjCLE.toContinuousLinearMap.contDiff)
    change ContDiff ℝ ∞ (fun z : ℂ => (z * conj z).re) at hh
    simpa only [Function.comp_def,id_eq,Complex.reCLM_apply,Complex.conjCLE_apply,
      Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] using hh
  have hs : ContDiff ℝ ∞ (fun z : ℂ => denominator δ (‖z‖^2)) :=
    hsm.add (Real.smoothTransition.contDiff.comp (contDiff_const.sub hsm))
  let u := fun z : ℂ => conj z / d z
  have hu : ContDiff ℝ ∞ u := by
    have hi := hs.inv (fun z => (denom_pos hd (sq_nonneg ‖z‖)).ne')
    simp only [u,d,div_eq_mul_inv,← Complex.ofReal_inv]
    exact Complex.conjCLE.toContinuousLinearMap.contDiff.mul (Complex.ofRealCLM.contDiff.comp hi)
  refine ⟨_,hf.post hu,fun g hg => ?_⟩
  rw [show u (f g) = conj (f g) / d (f g) from rfl,← mul_div_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,div_eq_iff (hnz _),one_mul]
  dsimp only [d,denominator]
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (hle hg)),add_zero]

lemma divide (hf : Smooth C f) (p : space C) (hn : ∀ x ∈ tsupport p.val, f x ≠ 0) :
    ∃ q : space C, tsupport q.val ⊆ tsupport p.val ∧ multiply hf q = p := by
  obtain ⟨u,hu,he⟩ := divide_value (compact p) hf hn
  refine ⟨_,tsupport_multiply hu p,Subtype.ext (funext fun g => ?_)⟩
  rw [multiply_apply,multiply_apply,← mul_assoc]
  by_cases h : g ∈ tsupport p.val
  · rw [he g h,one_mul]
  rw [image_eq_zero_of_nmem_tsupport h,mul_zero]


end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedITMaximal
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory Asymptotic
variable {C : Chart G E} {f g : G → ℂ} {U V : Set G}
    {L : space C →ₗ[ℂ] Y} {J : Type*}

def Erases (L : space C →ₗ[ℂ] Y) (U : Set G) (f : G → ℂ) : Prop :=
  ∀ hf : Smooth C f, ∀ p : space C, tsupport p.val ⊆ U → L (multiply hf p) = 0

lemma Erases.comp (e : Erases L U f) (hg : Smooth C g) :
    Erases (L.comp (multiply hg)) U f := by
  intro hf p hp
  change L (multiply hg (multiply hf p)) = 0
  have he : multiply hg (multiply hf p) = multiply hf (multiply hg p) := by
    apply Subtype.ext
    funext x
    simp only [multiply_apply,mul_left_comm]
  rw [he]
  exact e hf _ ((tsupport_multiply hg p).trans hp)

lemma Erases.step {k : ℕ} (hf : Smooth C f) (e : Erases L U (f^(k+1))) :
    Erases (L.comp (multiply hf)) U (f^k) := by
  intro hk p hp
  change L (multiply hf (multiply hk p)) = 0
  have he : multiply hf (multiply hk p) = multiply (hf.pow (k+1)) p := by
    apply Subtype.ext
    funext x
    simp only [multiply_apply,Pi.pow_apply,Pi.mul_apply,pow_succ',mul_assoc]
  rw [he]
  exact e _ _ hp

lemma Erases.zero (e : Erases L U (f^0)) : Vanishes L U := by
  rw [pow_zero] at e
  intro p hp
  have h := e (Smooth.const C 1) p hp
  have he : multiply (Smooth.const C 1) p = p := Subtype.ext (one_mul p.val)
  rwa [he] at h

variable {P : (space C →ₗ[ℂ] Y) → Prop}

lemma last_nonzero (hf : Smooth C f)
    (hP : ∀ T, P T → P (T.comp (multiply hf)))
    {k : ℕ} (hL : P L) (hne : ¬ Vanishes L U) (e : Erases L U (f^k)) :
    ∃ T, P T ∧ ¬ Vanishes T U ∧ Erases T U f := by
  induction k generalizing L with
  | zero => exact False.elim (hne e.zero)
  | succ k ih =>
    by_cases he : Erases L U f
    · exact ⟨L,hL,hne,he⟩
    exact ih (hP _ hL) (fun hv => he (fun _ => hv)) (e.step hf)

lemma maximal {w : J → G → ℂ} (hw : ∀ j, Smooth C (w j))
    (hP : ∀ j T, P T → P (T.comp (multiply (hw j))))
    {k : ℕ} (hL : P L) (hne : ¬ Vanishes L U) (e : ∀ j, Erases L U (w j ^ k)) (s : Finset J) :
    ∃ T, P T ∧ ¬ Vanishes T U ∧ (∀ j, Erases T U (w j ^ k)) ∧ ∀ j ∈ s, Erases T U (w j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨L,hL,hne,e,fun _ h => by simp at h⟩
  | @insert j s _ ih =>
    obtain ⟨M,hM,hm,hk,hs⟩ := ih
    let Q := fun T => P T ∧ (∀ a, Erases T U (w a ^ k)) ∧ ∀ a ∈ s, Erases T U (w a)
    have hQ : ∀ T, Q T → Q (T.comp (multiply (hw j))) := fun T h =>
      ⟨hP _ _ h.1,fun a => (h.2.1 a).comp _,fun a ha => (h.2.2 a ha).comp _⟩
    obtain ⟨T,⟨hp,ht,hs⟩,ht',he⟩ := last_nonzero (hw j) hQ ⟨hM,hk,hs⟩ hm (hk j)
    exact ⟨T,hp,ht',ht,fun a ha => (Finset.mem_insert.mp ha).elim
      (fun e => e.symm ▸ he) (hs a)⟩

variable [MeasurableSpace G] [BorelSpace G] {I : Type z} [Fintype I]
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {X : I → Motion C}

theorem restrict_stratum [Fintype J] {w : J → G → ℂ} (hw : ∀ j, Smooth C (w j))
    (hP : ∀ j T, P T → P (T.comp (multiply (hw j).re)))
    (hl : FiniteOrder (scale μ X) L) (hL : P L) (hv : Vanishes L V)
    (hwv : ∀ g ∈ U, ∀ j, (w j g).re ≠ 0 → g ∈ V)
    (hbase : ∀ T, P T → (∀ j, Erases T U (fun g => ((w j g).re:ℂ))) → Vanishes T U) :
    Vanishes L U := by
  by_contra hn
  obtain ⟨k,B,hB,hk⟩ := hl
  have he : ∀ j, Erases L U ((fun g => ((w j g).re:ℂ)) ^ (k+1)) :=
    fun j _ p hp => Cutoff.kill_real (μ:=μ) (X:=X) hB hk hv (hw j) p
      (fun g hg => hwv _ (hp hg) j)
  obtain ⟨T,hT,ht,_,hee⟩ := maximal (fun j => (hw j).re) hP hL hn he Finset.univ
  exact ht (hbase T hT (fun j => hee j (Finset.mem_univ j)))


end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedITIdeal
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open scoped ComplexConjugate
variable {C : Chart G E} {f g : G → ℂ} {U V : Set G}
    {L : space C →ₗ[ℂ] Y} {J : Type*}

lemma Smooth.sum {s : Finset J} {a : J → G → ℂ}
    (ha : ∀ j ∈ s, Smooth C (a j)) :
    Smooth C (fun x => ∑ j ∈ s, a j x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Smooth.const _ _
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (ha _ (Finset.mem_insert_self _ _)).add
      (ih (fun _ h => ha _ (Finset.mem_insert_of_mem h)))

lemma Erases.add (hf : Smooth C f) (hg : Smooth C g)
    (ef : Erases L U f) (eg : Erases L U g) : Erases L U (f+g) := by
  intro h p hp
  have he : multiply h p = multiply hf p + multiply hg p := Subtype.ext (add_mul _ _ _)
  rw [he,map_add,ef _ _ hp,eg _ _ hp,add_zero]

lemma Erases.mul (hf : Smooth C f) (hg : Smooth C g)
    (ef : Erases L U f) : Erases L U (f*g) := by
  intro h p hp
  have he : multiply h p = multiply hf (multiply hg p) := Subtype.ext (mul_assoc _ _ _)
  rw [he]
  exact ef _ _ ((tsupport_multiply _ _).trans hp)

structure Null (L : space C →ₗ[ℂ] Y) (U : Set G) (f : G → ℂ) : Prop where
  smooth : Smooth C f
  kill : Erases L U f
  conjKill : Erases L U (fun x => conj (f x))

namespace Null

lemma zero (L : space C →ₗ[ℂ] Y) (U : Set G) : Null L U (fun _ => 0) := by
  have h : Erases L U (fun _ => 0) := by
    intro hf p _
    have he : multiply hf p = 0 := Subtype.ext (zero_mul p.val)
    rw [he,map_zero]
  exact ⟨Smooth.const C 0,h,by simp only [map_zero];exact h⟩

lemma add (ef : Null L U f) (eg : Null L U g) : Null L U (f+g) := by
  refine ⟨ef.smooth.add eg.smooth,Erases.add ef.smooth eg.smooth ef.kill eg.kill,?_⟩
  simp only [Pi.add_apply,map_add]
  exact Erases.add ef.smooth.conjugate eg.smooth.conjugate ef.conjKill eg.conjKill

lemma mul (ef : Null L U f) (hg : Smooth C g) : Null L U (f*g) := by
  refine ⟨ef.smooth.mul hg,Erases.mul ef.smooth hg ef.kill,?_⟩
  simp only [Pi.mul_apply,map_mul]
  exact Erases.mul ef.smooth.conjugate hg.conjugate ef.conjKill

lemma mul_left (eg : Null L U g) (hf : Smooth C f) : Null L U (f*g) :=
  mul_comm g f ▸ eg.mul hf

lemma smul (ef : Null L U f) (z : ℂ) : Null L U (z • f) := ef.mul_left (Smooth.const C z)

lemma neg (ef : Null L U f) : Null L U (-f) := by simpa using ef.smul (-1)
lemma sub (ef : Null L U f) (eg : Null L U g) : Null L U (f-g) := by
  rw [sub_eq_add_neg]
  exact ef.add eg.neg

lemma conjugate (ef : Null L U f) : Null L U (fun x => starRingEnd ℂ (f x)) :=
  ⟨ef.smooth.conjugate,ef.conjKill,by simp only [starRingEnd_self_apply];exact ef.kill⟩

lemma re (ef : Null L U f) : Null L U (fun x => ((f x).re:ℂ)) := by
  have he : (fun x => ((f x).re:ℂ)) = (2:ℂ)⁻¹ • (f + fun x => starRingEnd ℂ (f x)) := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  rw [he]
  exact (ef.add ef.conjugate).smul _

lemma im (ef : Null L U f) : Null L U (fun x => ((f x).im:ℂ)) := by
  simpa only [Pi.smul_apply,smul_eq_mul,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg] using
    (ef.smul (-Complex.I)).re

lemma of_real (hf : Smooth C f) (hr : ∀ x, (f x).im = 0) (e : Erases L U f) :
    Null L U f := by
  refine ⟨hf,e,?_⟩
  have h : (fun x => starRingEnd ℂ (f x)) = f := by
    funext x
    apply Complex.ext <;> simp [hr]
  rwa [h]

lemma of_components (hf : Smooth C f)
    (e : Erases L U (fun x => ((f x).re:ℂ))) (e' : Erases L U (fun x => ((f x).im:ℂ))) :
    Null L U f := by
  have hr := of_real hf.re (fun _ => Complex.ofReal_im _) e
  have hi := of_real hf.im (fun _ => Complex.ofReal_im _) e'
  have he : (fun x => ((f x).re:ℂ)) + (fun x => ((f x).im:ℂ)) * (fun _ => Complex.I) = f :=
    funext fun x => Complex.re_add_im _
  exact he ▸ hr.add (hi.mul (Smooth.const _ _))

lemma sum {s : Finset J} {a : J → G → ℂ}
    (ha : ∀ j ∈ s, Null L U (a j)) : Null L U (fun x => ∑ j ∈ s, a j x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero _ _
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (ha _ (Finset.mem_insert_self _ _)).add
      (ih (fun _ h => ha _ (Finset.mem_insert_of_mem h)))

lemma apply_test (ef : Null L U f) (p : space C) (hp : tsupport p.val ⊆ U)
    (q : space C) (he : ∀ x, q.val x = f x * p.val x) : L q = 0 := by
  rw [show q = multiply ef.smooth p from Subtype.ext (funext he)]
  exact ef.kill _ _ hp

end Null


end BUFM.Jacquet.Whittaker.Tests
end

end
