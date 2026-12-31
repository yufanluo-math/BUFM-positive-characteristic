import RedITFinite
import RedITJacquet
import Mathlib.MeasureTheory.Integral.PeakFunction
import RedITLinear
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import CoreBatch00340
import BUFM.ContinuousDifferential
import BUFM.AbsoluteCyclotomy
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Order.Zorn
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import CoreBatch10086
import Mathlib.LinearAlgebra.Dual.Lemmas


-- RedITPeak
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
namespace Cone
variable {C : Chart G E} {I : Type z} [Fintype I]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    {Z : Cone C I} {π : Rep G Y} {l : W →ₗ[ℂ] Y} {B : I → W → Y}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulRightInvariant]
    {s : Scale (space C)} {r : ℝ}


structure Peak (Z : Cone C I) (c : G → ℝ) : Prop where
  finite : Z.KFinite (fun x => (c x : ℂ))
  compact : HasCompactSupport c
  nonneg : ∀ x, 0 ≤ c x
  pos : 0 < c 1
  strict : ∀ x, x ≠ 1 → c x < c 1

variable {c : G → ℝ}

lemma Peak.continuous (h : Z.Peak c) : Continuous c := by
  simpa only [Function.comp_def,Complex.ofReal_re] using
    Complex.continuous_re.comp h.finite.smooth.continuous

lemma Peak.power (h : Z.Peak c) (n : ℕ) (hn : n ≠ 0) :
    ∃ p : space C, Z.CompactType p ∧ ∀ x, p.val x = ((c x ^ n:ℝ):ℂ) := by
  let f : G → ℂ := fun x => (c x:ℂ)
  have hs : HasCompactSupport (f^n) := by
    apply h.compact.mono
    intro x hx h0
    apply hx
    simp only [Pi.pow_apply,f,h0,Complex.ofReal_zero,zero_pow hn]
  let p : space C := ⟨f^n,(h.finite.pow n).smooth,hs⟩
  exact ⟨p,KFinite.compact (h.finite.pow n),fun x => (Complex.ofReal_pow _ _).symm⟩

theorem Peak.detect [CompleteSpace Y] (h : Z.Peak c) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (π : Rep G Y) (v : Y) (hv : v ≠ 0) :
    ∃ p, Z.CompactType p ∧ π.average μ p v ≠ 0 := by
  letI := C.closed.isEmbedding.metrizableSpace
  have h₁ : (1:G) ∈ closure (interior (tsupport c)) :=
    subset_closure (mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (h.continuous.continuousAt.eventually
        (eventually_ne_nhds h.pos.ne')) (subset_tsupport c)))
  have ht := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ:=μ) (x₀:=(1:G)) (c:=c) h.compact h.continuous.continuousOn
    (fun x _ => h.strict x) (fun x _ => h.nonneg x) h.pos h₁ (π.strong v).continuousOn
  have ht' := ht.eventually (eventually_ne_nhds (show π.act 1 v ≠ 0 by rw [π.one];exact hv))
  obtain ⟨n,hne,hpos⟩ := (ht'.and (eventually_gt_atTop 0)).exists
  obtain ⟨p,hp,he⟩ := h.power n hpos.ne'
  refine ⟨p,hp,fun hz => hne ?_⟩
  have heq : (∫ x in tsupport c, c x ^ n • π.act x v ∂μ) = π.average μ p v := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_nmem_tsupport hx,zero_pow hpos.ne',zero_smul])]
    change _ = ∫ x, p.val x • π.act x v ∂μ
    simp_rw [he,Complex.coe_smul]
  rw [heq,hz,smul_zero]

theorem Core.from_peak [FiniteDimensional ℂ W] [CompleteSpace Y] [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h : Z.Core π l B) {J K M : Type*} {H : J → Axis C} {a : K → G} [Fintype M]
    {D : M → Motion C} (ha : Z.Adapted (scale μ D)) (d : Z.Diagonals π l B (scale μ D) H a)
    {x : W} (hx : l x ≠ 0) (hp : Z.Peak c) :
    ∃ L, Z.Jacquet π (scale μ D) H a L :=
  h.jacquet ha d hx (hp.detect π)


end Cone

end BUFM.Jacquet.Whittaker.Tests
end
#print axioms BUFM.Jacquet.Whittaker.Tests.Cone.Core.from_peak

end


-- RedITBump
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
namespace Cone
variable {C : Chart G E} {I : Type z} [Fintype I]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    {Z : Cone C I} {π : Rep G Y} {l : W →ₗ[ℂ] Y} {B : I → W → Y}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulRightInvariant]
    {s : Scale (space C)} {r : ℝ}


def radius {J : Type*} [Fintype J] (p : J → E →L[ℝ] ℂ) (x : E) : ℝ :=
  ∑ j, ‖p j x‖ ^ 2

def distanceSq {J : Type*} [Fintype J] (p : J → E →L[ℝ] ℂ) (x y : E) : ℝ :=
  ∑ j, ‖p j x - p j y‖ ^ 2

variable {J : Type*} [Fintype J] {p : J → E →L[ℝ] ℂ}

lemma LinearFields.distance [FiniteDimensional ℝ E] (h : Z.LinearFields)
    (p : J → E →L[ℝ] ℂ) (y : E) :
    Z.KFinite (fun g => (distanceSq p (C.view g) y:ℂ)) := by
  have hs := KFinite.sum Finset.univ (fun j _ => h.square (p j) (p j y))
  convert hs using 1
  funext x
  simp only [Finset.sum_apply,distanceSq,Complex.ofReal_sum]

lemma distanceSq_pos (hp : ∀ x y, (∀ j, p j x = p j y) → x = y)
    {x y : E} (h : x ≠ y) : 0 < distanceSq p x y := by
  obtain ⟨j,hj⟩ := not_forall.mp (mt (hp x y) h)
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hj))).trans_le
    (Finset.single_le_sum (s:=Finset.univ) (f:=fun i => ‖p i x - p i y‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

lemma peak_of_cutoff {u d : G → ℝ} (hu : Z.KFinite (fun g => (u g:ℂ)))
    (hc : HasCompactSupport u) (hu₁ : u 1 = 1) (h₀ : ∀ x, 0 ≤ u x) (h₁ : ∀ x, u x ≤ 1)
    (hd : Z.KFinite (fun g => (d g:ℂ))) (hd₁ : d 1 = 0) (hpos : ∀ x, x ≠ 1 → 0 < d x) :
    ∃ c, Z.Peak c := by
  have hdc : Continuous d := by
    simpa only [Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.comp hd.smooth.continuous
  obtain ⟨M,hM⟩ := (show IsCompact (tsupport u) from hc).exists_bound_of_continuousOn hdc.continuousOn
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 1
    (subset_tsupport u (show u 1 ≠ 0 by simp [hu₁])))
  let c := fun x => u x * (M+1-d x)
  have hc₁ : c 1 = M+1 := by simp [c,hu₁,hd₁]
  have hc₀ (x : G) (hx : u x ≠ 0) : 0 ≤ M+1-d x :=
    sub_nonneg.mpr ((le_abs_self _).trans ((hM x (subset_tsupport u hx)).trans (by linarith)))
  refine ⟨c,?_,?_,?_,hc₁.symm ▸ (show 0 < M+1 by linarith),?_⟩
  · convert hu.mul ((KFinite.const _ ((M+1:ℝ):ℂ)).sub hd) using 1
    funext x
    simp only [c,Pi.mul_apply,Pi.sub_apply,Complex.ofReal_mul,Complex.ofReal_sub]
  · exact HasCompactSupport.mul_right (f':=fun x => M+1-d x) hc
  · intro x
    by_cases hz : u x = 0
    · simp [c,hz]
    exact mul_nonneg (h₀ _) (hc₀ x hz)
  intro x hx
  rw [hc₁]
  by_cases hz : u x = 0
  · simp only [c,hz,zero_mul];linarith
  exact (mul_le_of_le_one_left (hc₀ _ hz) (h₁ x)).trans_lt (sub_lt_self _ (hpos x hx))

lemma invariant_comp {f : G → ℂ} (h : Smooth C f) (hi : ∀ i, Z.deriv i f = 0)
    {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) : Z.KFinite (F ∘ f) := by
  obtain ⟨V,hV,h⟩ := h
  apply KFinite.invariant ⟨_,hF.comp hV,fun x => congrArg F (h x)⟩
  intro i
  funext g
  have hz := congrFun (hi i) g
  rw [Z.deriv_formula i hV h, Pi.zero_apply] at hz
  rw [Z.deriv_formula (f:=fun x => F (f x)) i (hF.comp hV) (fun x => congrArg F (h x)),
    fderiv_comp _ (hF.differentiable (by simp) _) (hV.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply,hz,map_zero]
  rfl

theorem LinearFields.peak [FiniteDimensional ℝ E] (h : Z.LinearFields)
    (hp : ∀ x y, (∀ j, p j x = p j y) → x = y)
    (hr : ∀ x, ‖x‖ ^ 2 ≤ radius p x)
    (hi : ∀ i, Z.deriv i (fun g => (radius p (C.view g):ℂ)) = 0) :
    ∃ c, Z.Peak c := by
  let R := radius p (C.view 1) + 1
  let u := fun g => Real.smoothTransition (R - radius p (C.view g))
  let d := fun g => distanceSq p (C.view g) (C.view 1)
  have hs : Smooth C (fun g => (radius p (C.view g):ℂ)) := by
    simpa only [distanceSq,radius,map_zero,sub_zero] using (h.distance p 0).smooth
  have hu : Z.KFinite (fun g => (u g:ℂ)) := by
    let F := fun z : ℂ => (Real.smoothTransition (R-z.re):ℂ)
    have hF : ContDiff ℝ ∞ F :=
      Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub Complex.reCLM.contDiff))
    simpa only [F,Function.comp_def,Complex.ofReal_re,u] using invariant_comp hs hi hF
  have hC : HasCompactSupport u := by
    letI := FiniteDimensional.proper ℝ E
    apply HasCompactSupport.of_support_subset_isCompact
      (C.closed.isCompact_preimage (isCompact_closedBall (0:E) (Real.sqrt R)))
    intro g hg
    have ht : radius p (C.view g) < R := by
      by_contra! he
      exact hg (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr he))
    rw [mem_preimage,Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le ((hr _).trans ht.le)
  refine peak_of_cutoff hu hC ?_ (fun _ => Real.smoothTransition.nonneg _)
    (fun _ => Real.smoothTransition.le_one _) (h.distance p (C.view 1)) ?_ ?_
  · simp [u,R]
  · simp [distanceSq]
  · intro x hx
    exact distanceSq_pos hp (fun he => hx (C.closed.injective he))


end Cone

end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedGClasses
section



/-! # A bound for continuous second cohomology through a filtration -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LocalRank
open CompactSupport CompactSupport.Segment
open scoped Classical
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}

def Small (A : Action G M) : Prop :=
  Finite (HTwo A) ∧ Nat.card (HTwo A) ≤ Nat.card M

def Equivariant (A : Action G M) (B : Action G N) (f : M →+ N) : Prop :=
  ∀ (g : G) (x : M), f (A g x) = B g (f x)

variable {f : M →+ N} {i : L →+ M}

def push (h : Equivariant A B f) : ZTwo A →+ ZTwo B where
  toFun z := ⟨fun g k ↦ f (z.val g k), z.property.1.comp f, by
    intro g k l
    have hz : d₂ A z.val g k l = 0 := z.property.2 g k l
    change d₂ B (fun g k ↦ f (z.val g k)) g k l = 0
    simpa only [d₂,map_sub,map_add,h _ _,map_zero] using congrArg f hz⟩
  map_zero' := by ext g k; exact map_zero _
  map_add' x y := by ext g k; exact map_add _ _ _

theorem push_null (h : Equivariant A B f) (z : ZTwo A)
    (hz : qTwo _ z = 0) : qTwo _ (push h z) = 0 := by
  obtain ⟨b,hb,he⟩ := (zero_iff _).mp hz
  rw [qTwo,zero_iff]
  refine ⟨f ∘ b,hb.comp f,?_⟩
  funext g k
  change f (z.val g k) = d₁ B (f ∘ b) g k
  simp only [he,d₁,map_sub,map_add,h _ _,Function.comp_apply]

def down (h : Equivariant A B f) : HTwo A →+ HTwo B :=
  descent (qTwo A) (onto _ _) ((qTwo B).comp (push h)) (push_null h)

theorem down_apply (h : Equivariant A B f) (z : ZTwo A) :
    down h (qTwo A z) = qTwo B (push h z) :=
  descent_apply (qTwo A) (onto _ _) ((qTwo B).comp (push h)) (push_null h) z

theorem pull_cycle (hi : Equivariant C A i) (inj : Function.Injective i)
    (z : ZTwo A) (hz : ∀ g k, ∃ x, i x = z.val g k) :
    ∃ a : ZTwo C, push hi a = z := by
  let b := Function.invFun i
  have h (g k) : i (b (z.val g k)) = z.val g k :=
    Function.invFun_eq ⟨_, (hz g k).choose_spec⟩
  have hc (g k l) : d₂ C (fun g k ↦ b (z.val g k)) g k l = 0 := by
    apply inj
    simp only [d₂,map_sub,map_add,hi _ _,h,map_zero]
    exact z.property.2 g k l
  refine ⟨⟨fun g k ↦ b (z.val g k),z.property.1.comp b,hc⟩,?_⟩
  exact Subtype.ext (funext fun g ↦ funext (h g))

theorem right_exact (hA : IsLocallyConstant A)
    (hi : Equivariant C A i) (inj : Function.Injective i)
    (hf : Equivariant A B f) (sur : Function.Surjective f)
    (eq : ∀ x, f x = 0 → ∃ y, i y = x) :
    (down hf).ker ≤ (down hi).range := by
  rintro x hx
  obtain ⟨z,rfl⟩ := onto _ _ x
  have hy : qTwo _ (push hf z) = 0 := (down_apply hf z).symm.trans hx
  obtain ⟨b,hb,hb'⟩ := (zero_iff _).mp hy
  choose s hs using sur
  let b' := s ∘ b
  let c : ZTwo A := ⟨d₁ A b', d_one_lc hA (hb.comp s), d₂_d₁ _ b'⟩
  have hc : qTwo A c = 0 := (zero_iff _).mpr ⟨b',hb.comp s,rfl⟩
  have hh (g k) : ∃ y, i y = (z-c).val g k := by
    apply eq
    change f (z.val g k - d₁ A b' g k) = 0
    rw [map_sub,sub_eq_zero]
    have ht : f (z.val g k) = d₁ B b g k := congrFun (congrFun hb' g) k
    simp only [ht,b',Function.comp_apply,d₁,map_sub,map_add,hf _ _,hs]
  obtain ⟨y,hy⟩ := pull_cycle hi inj (z - c) hh
  refine ⟨qTwo C y,?_⟩
  rw [down_apply, hy,map_sub,hc,sub_zero]

theorem small_ext (hA : IsLocallyConstant A)
    (hi : Equivariant C A i) (inj : Function.Injective i)
    (hf : Equivariant A B f) (sur : Function.Surjective f)
    (eq : ∀ x, f x = 0 → ∃ y, i y = x)
    (hf' : ∀ y, f (i y) = 0)
    (hC : Small C) (hB : Small B) : Small A := by
  have hker := right_exact hA hi inj hf sur eq
  haveI := hC.1
  haveI := hB.1
  haveI : Finite (down hi).range := Finite.of_surjective _ (down hi).rangeRestrict_surjective
  let j := AddSubgroup.inclusion hker
  have hj : Function.Injective j := AddSubgroup.inclusion_injective _
  haveI : Finite (down hf).ker := Finite.of_injective _ hj
  have hker' : Nat.card (down hf).ker ≤ Nat.card L :=
    (Nat.card_le_card_of_injective _ hj).trans ((Nat.card_le_card_of_surjective _
      (down hi).rangeRestrict_surjective).trans hC.2)
  have him : Nat.card (down hf).range ≤ Nat.card N :=
    (Nat.card_le_card_of_injective _ (Subtype.val_injective)).trans hB.2
  have h : Nat.card (HTwo A) = Nat.card (down hf).range * Nat.card (down hf).ker := card_hom _
  have hp : 0 < Nat.card (HTwo A) := h ▸ by exact Nat.mul_pos Nat.card_pos Nat.card_pos
  refine ⟨Nat.finite_of_card_ne_zero hp.ne',?_⟩
  let k := i.codRestrict f.ker hf'
  have hk : Function.Bijective k := by
    refine ⟨fun x y he ↦ inj (congrArg Subtype.val he),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := eq x hx
    exact ⟨y,Subtype.ext hy⟩
  rw [h,card_surj _ sur,← Nat.card_congr (Equiv.ofBijective k hk)]
  exact Nat.mul_le_mul him hker'

end BUFM.PositiveBG.LocalRank
end

end


-- RedGCosets
section


/-! # A finite-coset average for degree-two restriction -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LocalRank
open CompactSupport CompactSupport.Segment
open scoped Classical
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

variable {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] {A : Action G M} {H : Subgroup G}
namespace Cosets

variable (H)
def rep (x : G ⧸ H) : G := Quotient.out x

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem rep_mk (x : G ⧸ H) : (↑(rep H x) : G ⧸ H) = x := Quotient.out_eq x

def factor (g : G) (x : G ⧸ H) : H :=
  ⟨(rep H (g • x))⁻¹ * (g * rep H x), QuotientGroup.eq.mp (by
    rw [rep_mk,← smul_eq_mul,← MulAction.Quotient.smul_mk,rep_mk])⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem factor_eq (g : G) (x : G ⧸ H) :
    rep H (g • x) * (factor H g x).val = g * rep H x :=
  mul_inv_cancel_left _ _

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem factor_mul (g h : G) (x : G ⧸ H) :
    factor H (g*h) x = factor H g (h • x) * factor H h x := by
  apply Subtype.ext
  rw [Subgroup.coe_mul]
  apply mul_left_cancel (a:=rep H ((g*h) • x))
  rw [factor_eq, mul_smul,← mul_assoc,factor_eq,mul_assoc,mul_assoc,factor_eq]

variable {H}
theorem move_lc (ho : IsOpen (H:Set G)) (x : G ⧸ H) :
    IsLocallyConstant (fun g : G ↦ g • x) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro y
  have eq : (fun g : G ↦ g • x) ⁻¹' {y} =
      (fun g : G ↦ (rep H y)⁻¹ * (g * rep H x)) ⁻¹' H := by
    ext g
    change g • x = y ↔ (rep H y)⁻¹ * (g * rep H x) ∈ H
    rw [← QuotientGroup.eq,rep_mk,← smul_eq_mul,← MulAction.Quotient.smul_mk,rep_mk,eq_comm]
  rw [eq]
  exact ho.preimage (continuous_const.mul (continuous_id.mul continuous_const))

theorem factor_cont (ho : IsOpen (H:Set G)) (x : G ⧸ H) :
    Continuous (fun g : G ↦ factor H g x) :=
  Continuous.subtype_mk (((move_lc ho x).comp (rep H)).continuous.inv.mul
    (continuous_id.mul continuous_const)) _

def primitive (z : ZTwo A) (b : H → M) (g : G) (x : G ⧸ H) : M :=
  z.val g (rep H x) - z.val (rep H (g • x)) (factor H g x).val +
    A (rep H (g • x)) (b (factor H g x))

theorem primitive_lc (ho : IsOpen (H:Set G)) (z : ZTwo A)
    {b : H → M} (hb : IsLocallyConstant b) (x : G ⧸ H) :
    IsLocallyConstant (fun g ↦ primitive z b g x) := by
  have hs := (move_lc ho x).comp (rep H)
  have hk := factor_cont ho x
  exact ((z.property.1.comp_continuous (continuous_id.prodMk continuous_const)).sub
    (z.property.1.comp_continuous (hs.continuous.prodMk hk.subtype_val))).add
      (hs.comp₂ (hb.comp_continuous hk) (fun y m ↦ A y m))

omit [IsTopologicalGroup G] in
theorem primitive_diff (z : ZTwo A)
    {b : H → M} (eq : ∀ r s : H, z.val r.val s.val = d₁ (A.comp H.subtype) b r s)
    (g h : G) (x : G ⧸ H) :
    primitive z b g (h • x) + A g (primitive z b h x) - primitive z b (g*h) x =
      z.val g h := by
  let u := factor H g (h • x)
  let v := factor H h x
  let y := rep H (g • (h • x))
  let t := rep H (h • x)
  have hu : y * u.val = g * t := factor_eq H g _
  have hv : t * v.val = h * rep H x := factor_eq H h _
  have e₁ : A g (z.val h (rep H x)) - z.val (g*h) (rep H x) +
      z.val g (h * rep H x) - z.val g h = 0 := z.property.2 g h _
  have e₂ : A g (z.val t v.val) - z.val (g*t) v.val +
      z.val g (t*v.val) - z.val g t = 0 := z.property.2 g t _
  have e₃ : A y (z.val u.val v.val) - z.val (y*u.val) v.val +
      z.val y (u.val * v.val) - z.val y u.val = 0 := z.property.2 y u.val v.val
  rw [hv] at e₂
  rw [hu,eq,d₁,MonoidHom.comp_apply,Subgroup.subtype_apply,map_sub,map_add,← act_mul,hu] at e₃
  unfold primitive
  rw [factor_mul,Subgroup.coe_mul,mul_smul,map_add,map_sub,← act_mul]
  change (z.val g t - z.val y u.val + A y (b u)) +
    (A g (z.val h (rep H x)) - A g (z.val t v.val) + A (g*t) (b v)) -
    (z.val (g*h) (rep H x) - z.val y (u.val*v.val) + A y (b (u*v))) = z.val g h
  have e := congrArg₂ (· + ·) (congrArg₂ (· - ·) e₁ e₂) e₃
  simp only [sub_zero,add_zero] at e
  rw [← sub_eq_zero]
  refine Eq.trans ?_ e
  abel

end Cosets

end BUFM.PositiveBG.LocalRank
end

end


-- RedGRestriction
section


/-! # Prime-to-characteristic restriction is injective on continuous two-classes -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LocalRank
open CompactSupport CompactSupport.Segment
open scoped Classical
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

variable {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] {A : Action G M} {H : Subgroup G}

theorem bounded_by_code {X : Type*} [Finite X] (h : Nat.card X ≤ Nat.card M)
    (c : ZTwo A → X) (inj : ∀ x y, c x = c y → qTwo _ x = qTwo _ y) : Small A := by
  choose s hs using (onto (twoBoundaries A) (ZTwo A))
  have hc : Function.Injective (c ∘ s) := by
    intro x y he
    exact (hs x).symm.trans ((inj _ _ he).trans (hs y))
  exact ⟨Finite.of_injective _ hc,(Nat.card_le_card_of_injective _ hc).trans h⟩

namespace Cosets
variable {p : ℕ}

def restrict (H : Subgroup G) : ZTwo A →+ ZTwo (A.comp H.subtype) where
  toFun z := ⟨fun g h ↦ z.val g.val h.val,
    z.property.1.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)),fun g h k ↦ z.property.2 g.val h.val k.val⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem add_lc {I : Type*} (t : Finset I) {f : I → G → M}
    (h : ∀ j, IsLocallyConstant (f j)) : IsLocallyConstant (fun g ↦ ∑ i ∈ t, f i g) := by
  induction t using Finset.induction_on with
  | empty => simpa using (IsLocallyConstant.const (X:=G) (0:M))
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem killed (ho : IsOpen (H:Set G)) [Finite (G ⧸ H)] (z : ZTwo A)
    (hz : qTwo _ (restrict H z) = 0) : H.index • qTwo _ z = 0 := by
  letI := Fintype.ofFinite (G ⧸ H)
  obtain ⟨b,hb,he⟩ := (zero_iff _).mp hz
  have eq (r s : H) : z.val r.val s.val = d₁ (A.comp H.subtype) b r s :=
    congrFun (congrFun he r) s
  let F := fun x g ↦ primitive z b g x
  rw [← map_nsmul, qTwo,zero_iff]
  refine ⟨_,add_lc (f:=F) Finset.univ (primitive_lc ho z hb),?_⟩
  funext g h
  change H.index • z.val g h = (∑ x, F x g) + A g (∑ x, F x h) - (∑ x, F x (g*h))
  have hr : ∑ x, F (h • x) g = ∑ x, F x g :=
    Equiv.sum_comp (MulAction.toPerm h) (fun x ↦ F x g)
  rw [← hr,map_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  simp only [F,primitive_diff z eq,Finset.sum_const,Finset.card_univ,
    Subgroup.index_eq_card,Nat.card_eq_fintype_card]

theorem restriction (ho : IsOpen (H:Set G)) [Finite (G ⧸ H)] (hp : p.Coprime H.index)
    (hm : ∀ x : M, p • x = 0) (h : Small (A.comp H.subtype)) : Small A := by
  haveI := h.1
  apply bounded_by_code h.2 (fun x ↦ qTwo _ (restrict H x))
  intro x y he
  have hx := killed ho (x-y) (by rw [map_sub,map_sub,he,sub_self])
  have hy : p • qTwo A (x-y) = 0 := by
    rw [← map_nsmul,show p • (x-y) = 0 from Subtype.ext (funext fun g ↦ funext fun k ↦
        hm ((x-y).val g k)),map_zero]
  have hd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hy)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)
  rw [hp.gcd_eq_one] at hd
  have he' := addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
  rwa [one_smul,map_sub,sub_eq_zero] at he'

end Cosets

end BUFM.PositiveBG.LocalRank
end

end


-- RedGFlag
section


/-! # Bounding degree two when the coefficient action factors through a p-group -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LocalRank
open CompactSupport CompactSupport.Segment
open scoped Classical
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

variable {G P M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group P] [AddCommGroup M] {p : ℕ} [Fact p.Prime]

def trivial (G M : Type u) [Group G] [AddCommGroup M] : Action G M := 1

def ScalarBound (G : Type u) [Group G] [TopologicalSpace G] (p : ℕ) : Prop :=
  ∀ (L : Type u) [AddCommGroup L] [Finite L], Nat.card L = p → Small (trivial G L)

omit [Fact p.Prime] in
theorem small_zero [Subsingleton M] (A : Action G M) : Small A := by
  apply bounded_by_code (X:=Unit) (by simp) (fun _ ↦ ())
  exact fun x y _ ↦ congrArg _ (Subsingleton.elim x y)

omit [Fact p.Prime] in
def onQuotient (B : Action P M) (L : AddSubgroup M) (h : ∀ g (x : L), B g x = x) :
    Action P (M ⧸ L) where
  toFun g := QuotientAddGroup.map L L (B g) (fun x hx ↦ by
    show B g x ∈ L
    rw [show B g x = x from h g ⟨x,hx⟩]
    exact hx)
  map_one' := by
    apply AddMonoidHom.ext
    intro q
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective L q
    rw [QuotientAddGroup.map_mk',map_one]
    rfl
  map_mul' g k := by
    apply AddMonoidHom.ext
    intro q
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective L q
    rw [QuotientAddGroup.map_mk',map_mul]
    rfl

omit [Fact p.Prime] in
theorem onQuotient_mk (B : Action P M) (L : AddSubgroup M) (h : ∀ g (x : L), B g x = x)
    (g : P) (x : M) :
    onQuotient B L h g (QuotientAddGroup.mk' L x) = QuotientAddGroup.mk' L (B g x) := rfl

theorem fixed_vector [Finite M] [Nontrivial M] (hp : IsPGroup p P)
    (B : Action P M) (hm : ∀ x : M, p • x = 0) :
    ∃ L : AddSubgroup M, Nat.card L = p ∧ ∀ g (x : L), B g x = x := by
  letI : MulAction P M :=
    { smul := fun g x ↦ B g x
      one_smul := fun x ↦ by change B 1 x = x; rw [map_one];rfl
      mul_smul := fun g h x ↦ act_mul B g h x }
  have hd : p ∣ Nat.card M := by
    obtain ⟨x,hx⟩ := exists_ne (0:M)
    rw [← addOrderOf_eq_prime (hm x) hx]
    exact addOrderOf_dvd_natCard x
  have h0 : (0:M) ∈ MulAction.fixedPoints P M := fun g ↦ map_zero (B g)
  obtain ⟨x,hx,hn⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point M hd h0
  refine ⟨AddSubgroup.zmultiples x, by rw [Nat.card_zmultiples,
    addOrderOf_eq_prime (hm x) hn.symm],?_⟩
  intro g y
  obtain ⟨a,ha⟩ := AddSubgroup.mem_zmultiples_iff.mp y.property
  rw [← ha,map_zsmul,show B g x = x from hx g]

theorem small_flag (h : ScalarBound G p) (hp : IsPGroup p P)
    (π : G →* P) (hc : IsLocallyConstant π) [Finite M] (B : Action P M)
    (hm : ∀ x : M, p • x = 0) : Small (B.comp π) := by
  suffices hr : ∀ n : ℕ, ∀ (X : Type u) [AddCommGroup X] [Finite X], Nat.card X = n →
      ∀ B : Action P X, (∀ x : X, p • x = 0) → Small (B.comp π) from hr _ M rfl B hm
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ hM' B hm
    subst n
    rcases subsingleton_or_nontrivial M with hM|hM
    · exact small_zero _
    obtain ⟨L,hL,hf⟩ := fixed_vector hp B hm
    let f := QuotientAddGroup.mk' L
    let C := onQuotient B L hf
    have hq : Nat.card (M ⧸ L) < Nat.card M := by
      have hc' := L.card_eq_card_quotient_mul_card_addSubgroup
      rw [hL] at hc'
      rw [hc']
      exact lt_mul_of_one_lt_right Nat.card_pos (Fact.out : p.Prime).one_lt
    have hm' : ∀ y : M ⧸ L, p • y = 0 := by
      intro y
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective L y
      rw [← map_nsmul,hm,map_zero]
    have hc' : IsLocallyConstant (B.comp π) := hc.comp B
    have hi : Equivariant (trivial G L) (B.comp π) L.subtype := fun g x ↦ (hf (π g) x).symm
    have ht : Equivariant (B.comp π) (C.comp π) f := fun g x ↦ (onQuotient_mk B L hf _ _).symm
    refine small_ext hc' hi Subtype.val_injective ht (QuotientAddGroup.mk'_surjective L)
      (fun x hx ↦ ?_) (fun y ↦ ?_) (h L hL) (ih _ hq _ rfl C hm')
    · exact ⟨⟨x,(QuotientAddGroup.eq_zero_iff _).mp hx⟩,rfl⟩
    · exact (QuotientAddGroup.eq_zero_iff _).mpr y.property

end BUFM.PositiveBG.LocalRank
end

end


-- RedGSylow
section



/-! # Degree two via a Sylow subgroup of the finite joint action -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LocalRank
open CompactSupport CompactSupport.Segment
open scoped Classical
universe u
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 26000

variable {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] {p : ℕ} [Fact p.Prime]

theorem sylow_bound {Z : Type} [Group Z] [Finite Z] (s : G →* Z)
    (hs : IsLocallyConstant s) (hz : p.Coprime (Nat.card Z))
    (t : ∀ H : Subgroup G, IsOpen (H:Set G) → H ≤ s.ker → ScalarBound H p)
    [Finite M] (A : Action G M) (ha : IsLocallyConstant A) (hm : ∀ x : M, p • x = 0) :
    Small A := by
  let r := A.toHomUnits.prod s
  have hr : IsLocallyConstant r := (Polar.units_constant A ha).prodMk hs
  haveI : Finite (AddMonoid.End M) := Finite.of_injective
    (fun f : AddMonoid.End M ↦ (f : M → M)) DFunLike.coe_injective
  let P : Sylow p r.range := Classical.arbitrary _
  let B : Subgroup r.range := P.toSubgroup
  let H := B.comap r.rangeRestrict
  have he : H.index = B.index := B.index_comap_of_surjective r.rangeRestrict_surjective
  have hq : p.Coprime H.index := by
    rw [he,(Fact.out : p.Prime).coprime_iff_not_dvd]
    exact P.not_dvd_index
  haveI : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by
    rw [← Subgroup.index_eq_card, he,Subgroup.index_eq_card]
    exact Nat.card_pos.ne')
  have hr' : IsLocallyConstant r.rangeRestrict :=
    IsLocallyConstant.desc _ Subtype.val hr Subtype.val_injective
  have ho : IsOpen (H:Set G) := hr' (B:Set r.range)
  let π : H →* B := (r.rangeRestrict.comp H.subtype).codRestrict B (fun x ↦ x.property)
  have hπ : IsLocallyConstant π :=
    IsLocallyConstant.desc _ Subtype.val (hr'.comp_continuous continuous_subtype_val)
      Subtype.val_injective
  let b : B →* Z := (MonoidHom.snd _ _).comp (r.range.subtype.comp B.subtype)
  let V : Action B M :=
    (Units.coeHom _).comp ((MonoidHom.fst _ _).comp (r.range.subtype.comp B.subtype))
  have ht : H ≤ s.ker := by
    intro g hg
    obtain ⟨n,hn⟩ := P.isPGroup' (π ⟨g,hg⟩)
    have a : s g ^ (p^n) = 1 := (map_pow b _ _).symm.trans
      ((congrArg b hn).trans (map_one b))
    have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one a) (orderOf_dvd_natCard (s g))
    rw [(hz.pow_left n).gcd_eq_one] at hd
    exact (pow_one _).symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd)
  apply Cosets.restriction ho hq hm
  have hV : A.comp H.subtype = V.comp π := rfl
  rw [hV]
  exact small_flag (t H ho ht) P.isPGroup' π hπ V hm

end BUFM.PositiveBG.LocalRank
end

end


-- RedGCoefficientFields
section





/-! # Maximal subrings disjoint from the kernel of a square-zero extension -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.CoefficientSubring
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

variable {q : R →+* k} {S : Subring R}

structure Thickening (q : R →+* k) : Prop where
  onto : Function.Surjective q
  square : ∀ x, q x = 0 → x ^ 2 = 0

def DisjointKernel (q : R →+* k) (S : Subring R) : Prop :=
  ∀ x ∈ S, q x = 0 → x = 0

theorem Thickening.unit (h : Thickening q) {x : R} (hx : q x ≠ 0) : IsUnit x := by
  obtain ⟨y,hy⟩ := h.onto (q x)⁻¹
  have hn : IsNilpotent (1-x*y) := ⟨2,h.square _ (by
    rw [map_sub,map_one,map_mul,hy,mul_inv_cancel₀ hx,sub_self])⟩
  have hu := hn.isUnit_one_sub
  rw [sub_sub_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem maximal_subring (h : DisjointKernel q S) :
    ∃ T : Subring R, S ≤ T ∧ Maximal (DisjointKernel q) T := by
  apply zorn_le_nonempty₀ {T | DisjointKernel q T} _ S h
  intro C hc hchain y hy
  refine ⟨sSup C,?_,fun z hz ↦ le_sSup hz⟩
  intro x hx e
  obtain ⟨T,hT,ht⟩ := (Subring.mem_sSup_of_directedOn ⟨y,hy⟩ hchain.directedOn).mp hx
  exact hc hT x ht e

def fractions (S : Subring R) : Subring R where
  carrier := {x | ∃ d ∈ S, IsUnit d ∧ d*x ∈ S}
  zero_mem' := ⟨1,S.one_mem,isUnit_one,by simp [S.zero_mem,S.one_mem]⟩
  one_mem' := ⟨1,S.one_mem,isUnit_one,by simp [S.zero_mem,S.one_mem]⟩
  add_mem' := by
    rintro x y ⟨d,hd,ud,hx⟩ ⟨e,he,ue,hy⟩
    refine ⟨d*e,S.mul_mem hd he,ud.mul ue,?_⟩
    rw [mul_add,mul_assoc,mul_assoc,mul_left_comm d e x]
    exact S.add_mem (S.mul_mem he hx) (S.mul_mem hd hy)
  neg_mem' := by
    rintro x ⟨d,hd,ud,hx⟩
    exact ⟨d,hd,ud,by rw [mul_neg];exact S.neg_mem hx⟩
  mul_mem' := by
    rintro x y ⟨d,hd,ud,hx⟩ ⟨e,he,ue,hy⟩
    exact ⟨d*e,S.mul_mem hd he,ud.mul ue,
      by rw [mul_mul_mul_comm]; exact S.mul_mem hx hy⟩

theorem to_field (hq : Thickening q) (hm : Maximal (DisjointKernel q) S) : IsField S := by
  have hu : DisjointKernel q (fractions S) := by
    rintro x ⟨d,hd,ud,he⟩ hx
    have e : d*x = 0 := hm.1 _ he (by rw [map_mul,hx,mul_zero])
    exact ud.mul_left_cancel (e.trans (mul_zero d).symm)
  have hv : fractions S ≤ S := hm.2 hu (fun x hx ↦ ⟨1,S.one_mem,isUnit_one,by rwa [one_mul]⟩)
  haveI : Nontrivial R := q.domain_nontrivial
  refine ⟨⟨0,1,zero_ne_one⟩, mul_comm, ?_⟩
  intro a ha
  have hn : q a ≠ 0 := fun hh ↦ ha (Subtype.ext (hm.1 _ a.property hh))
  obtain ⟨b,hb⟩ := (hq.unit hn).exists_right_inv
  exact ⟨⟨b,hv ⟨a,a.property,hq.unit hn,hb.symm ▸ S.one_mem⟩⟩,Subtype.ext hb⟩

end BUFM.Geometry.CoefficientSubring
end


end


-- RedGMinpolySection
section

/-! # Extension by one lifted root of its minimal polynomial -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.CoefficientSubring
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

open Polynomial

variable [Algebra K R] [Algebra K k]

theorem root_adjoin (q : R →ₐ[K] k)
    (hm : Maximal (DisjointKernel q.toRingHom) (algebraMap K R).range)
    {x : R} (hx : aeval x (minpoly K (q x)) = 0) :
    x ∈ (algebraMap K R).range := by
  let T : Subring R := (aeval (R:=K) x).toRingHom.range
  have hd : DisjointKernel q.toRingHom T := by
    rintro _ ⟨p,rfl⟩ hp
    have ht : aeval (q x) p = 0 := (aeval_algHom_apply q x p).trans hp
    obtain ⟨s,rfl⟩ := minpoly.dvd K (q x) ht
    change aeval x _ = (0:R)
    rw [map_mul,hx,zero_mul]
  have he : (algebraMap K R).range ≤ T := by
    rintro _ ⟨b,rfl⟩
    exact ⟨C b,aeval_C x b⟩
  exact hm.2 hd he (show x ∈ T from ⟨X,aeval_X x⟩)

theorem correct_one (q : R →ₐ[K] k) (hq : Thickening q.toRingHom) (x : R)
    (P : K[X]) (hp : aeval (q x) P = 0) (hd : aeval (q x) (derivative P) ≠ 0) :
    ∃ y : R, q y = q x ∧ aeval y P = 0 := by
  rw [aeval_algHom_apply] at hp hd
  obtain ⟨z,hz⟩ := (hq.unit hd).exists_right_inv
  let u := -(z * aeval x P)
  have hu : q u = 0 := by simp only [u,map_neg,map_mul,hp,mul_zero,neg_zero]
  have hs := hq.square _ hu
  refine ⟨x+u,by rw [map_add,hu,add_zero],?_⟩
  rw [aeval_def,← eval_map,eval_add_of_sq_eq_zero _ _ _ hs,derivative_map,
    eval_map,eval_map,← aeval_def,← aeval_def]
  unfold u
  rw [mul_neg,← mul_assoc,hz,one_mul,add_neg_cancel]

theorem lift_char_zero [CharZero K] (q : R →ₐ[K] k)
    (hq : Thickening q.toRingHom) (hm : Maximal (DisjointKernel q.toRingHom) (algebraMap K R).range)
    (x : R) : ∃ y ∈ (algebraMap K R).range, q y = q x := by
  by_cases hi : IsIntegral K (q x)
  · have he := minpoly.aeval K (q x)
    obtain ⟨y,hy,he'⟩ := correct_one q hq x _ he
      ((minpoly.irreducible hi).separable.aeval_derivative_ne_zero he)
    exact ⟨y,root_adjoin q hm (by rw [hy];exact he'),hy⟩
  exact ⟨x,root_adjoin q hm (by rw [minpoly.eq_zero hi,map_zero]),rfl⟩

end BUFM.Geometry.CoefficientSubring
end


end


-- RedGFrobeniusSection
section

/-! # Sections in positive characteristic using the Frobenius image -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.CoefficientSubring
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

open Polynomial



theorem frobenius_kernel (p : ℕ) [Fact p.Prime] [CharP R p] {q : R →+* k}
    (hq : Thickening q) : DisjointKernel q (frobenius R p).range := by
  rintro _ ⟨x,rfl⟩ hx
  rw [frobenius_def,map_pow] at hx
  have h : q x = 0 := Classical.byContradiction fun he ↦ (pow_ne_zero p he) hx
  rw [frobenius_def]
  exact pow_eq_zero_of_le (Fact.out : p.Prime).two_le (hq.square x h)

variable [Algebra K R] [Algebra K k]

theorem lift_char_p (p : ℕ) [Fact p.Prime] [CharP R p] [CharP k p] (q : R →ₐ[K] k)
    (hm : Maximal (DisjointKernel q.toRingHom) (algebraMap K R).range)
    (hf : (frobenius R p).range ≤ (algebraMap K R).range)
    (x : R) : ∃ y ∈ (algebraMap K R).range, q y = q x := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨a,ha⟩ := hf (show x^p ∈ (frobenius R p).range from ⟨x,rfl⟩)
  by_cases h : ∃ b : K, b^p = a
  · obtain ⟨b,hb⟩ := h
    refine ⟨algebraMap K R b,⟨b,rfl⟩,frobenius_inj k p ?_⟩
    rw [frobenius_def,frobenius_def,← map_pow,← map_pow,← map_pow,hb,ha]
  push_neg at h
  have hm₁ : (X^p - C a : K[X]) = minpoly K (q x) := by
    refine minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp h) ?_
      (monic_X_pow_sub_C a hp.ne_zero)
    rw [map_sub,map_pow,aeval_X,aeval_C,← map_pow,← ha,q.commutes,sub_self]
  exact ⟨x,root_adjoin q hm (by
    rw [← hm₁,map_sub,map_pow,aeval_X,aeval_C,ha,sub_self]),rfl⟩

end BUFM.Geometry.CoefficientSubring
end


end


-- RedGSquareZeroSection
section

/-! # Splitting an equicharacteristic square-zero thickening of any field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.CoefficientSubring
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

variable {q : R →+* k} {S : Subring R}

theorem cover_zero [CharZero k] (hq : Thickening q) (hm : Maximal (DisjointKernel q) S) :
    ∀ x : R, ∃ y ∈ S, q y = q x := by
  letI := (to_field hq hm).toField
  letI := (q.comp S.subtype).toAlgebra
  let f : R →ₐ[S] k := ⟨q,fun _ ↦ rfl⟩
  haveI : CharZero S := by
    refine ⟨fun x y he ↦ ?_⟩
    have e := congrArg (q.comp S.subtype) he
    rwa [map_natCast,map_natCast,Nat.cast_inj] at e
  have hr : (algebraMap S R).range = S := Subring.range_subtype _
  rw [← hr]
  exact lift_char_zero f hq (by rw [hr];exact hm)

theorem cover_p (p : ℕ) [Fact p.Prime] [CharP k p] [CharP R p]
    (hq : Thickening q) (hm : Maximal (DisjointKernel q) S) (hf : (frobenius R p).range ≤ S) :
    ∀ x : R, ∃ y ∈ S, q y = q x := by
  letI := (to_field hq hm).toField
  letI := (q.comp S.subtype).toAlgebra
  let f : R →ₐ[S] k := ⟨q,fun _ ↦ rfl⟩
  have hr : (algebraMap S R).range = S := Subring.range_subtype _
  rw [← hr]
  exact lift_char_p p f (by rw [hr];exact hm) (by rwa [hr])

theorem Thickening.split (hq : Thickening q) [CharP k p] (hp : (p : R) = 0) :
    ∃ S : Subring R, DisjointKernel q S ∧ ∀ x : R, ∃ y ∈ S, q y = q x := by
  rcases CharP.char_is_prime_or_zero k p with h|rfl
  · haveI : Nontrivial R := q.domain_nontrivial
    haveI : Fact p.Prime := ⟨h⟩
    haveI : CharP R p := (CharP.charP_iff_prime_eq_zero h).mpr hp
    obtain ⟨S,hs,hm⟩ := maximal_subring (frobenius_kernel p hq)
    exact ⟨S,hm.1,cover_p p hq hm hs⟩
  haveI := CharP.charP_to_charZero k
  have h : DisjointKernel q ⊥ := by
    intro x hx he
    obtain ⟨n,rfl⟩ := Subring.mem_bot.mp hx
    rw [map_intCast,Int.cast_eq_zero] at he
    rw [he,Int.cast_zero]
  obtain ⟨S,_,hm⟩ := maximal_subring h
  exact ⟨S,hm.1,cover_zero hq hm⟩

#print axioms Thickening.split

end BUFM.Geometry.CoefficientSubring
end


end


-- RedGSectionModulo
section


/-! # Lifting a field section modulo an intermediate ideal -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.CoefficientSubring
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

theorem section_modulo [CharP k p] (q : R →+* k) (hq : Function.Surjective q) (J : Ideal R)
    (hp : (p : R) ∈ J) (hle : J ≤ RingHom.ker q) (hs : ∀ x, q x = 0 → x ^ 2 ∈ J) :
    ∃ T : Subring R, (∀ x ∈ J, x ∈ T) ∧ (∀ x ∈ T, q x = 0 → x ∈ J) ∧
      ∀ x : R, ∃ y ∈ T, q y = q x := by
  let Q := Ideal.Quotient.mk J
  let f := Ideal.Quotient.lift J q (fun _ hx ↦ hle hx)
  have hf : Thickening f := by
    refine ⟨fun t ↦ ?_,?_⟩
    · obtain ⟨x,rfl⟩ := hq t
      exact ⟨Q x,rfl⟩
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    intro h
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hs y h)
  obtain ⟨S,he,ho⟩ := hf.split (show (p : R ⧸ J) = 0 by
    rw [← map_natCast Q];exact Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  refine ⟨S.comap Q,fun x hx ↦ ?_,fun x hx hz ↦ ?_,fun x ↦ ?_⟩
  · have hh : Q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    exact Subring.mem_comap.mpr (hh.symm ▸ S.zero_mem)
  · exact Ideal.Quotient.eq_zero_iff_mem.mp (he (Q x) hx hz)
  obtain ⟨z,hz,he⟩ := ho (Q x)
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨y,hz,he⟩

variable [IsLocalRing R]

def kernelAt (p n : ℕ) (S : Subring R) : Ideal S :=
  Ideal.span {(p : S)} ⊔ Ideal.comap S.subtype (maximalIdeal R ^ n)

theorem in_kernelAt {S : Subring R} {x : S} :
    x ∈ kernelAt p n S ↔ ∃ y ∈ S, (x : R) - p*y ∈ maximalIdeal R ^ n := by
  constructor
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp ha
    refine ⟨y,y.property,?_⟩
    rw [Subring.coe_add,Subring.coe_mul,Subring.coe_natCast,add_sub_cancel_left]
    exact hb
  rintro ⟨y,hy,he⟩
  let z := (p:S) * ⟨y,hy⟩
  refine Submodule.mem_sup.mpr ⟨z,Ideal.mem_span_singleton.mpr ⟨⟨y,hy⟩,rfl⟩,x-z,?_,add_sub_cancel _ _⟩
  apply Ideal.mem_comap.mpr
  change (x : R) - (z : R) ∈ _
  simpa only [z,Subring.coe_mul,Subring.coe_natCast] using he

end BUFM.Geometry.CoefficientSubring
end


end


-- RedGCoefficientStep
section

/-! # Choosing the next coefficient subring over an arbitrary residue field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.CoefficientSubring
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

variable [IsLocalRing R] {S T : Subring R}

structure Good (p n : ℕ) (S : Subring R) : Prop where
  deep : ∀ x ∈ maximalIdeal R ^ (n+1), x ∈ S
  onto : Function.Surjective ((residue R).comp S.subtype)
  divide : ∀ x ∈ S, x ∈ maximalIdeal R → ∃ y ∈ S, x - p*y ∈ maximalIdeal R ^ (n+1)

theorem start (p : ℕ) : Good p 0 (⊤ : Subring R) := by
  refine ⟨fun _ _ ↦ trivial,?_,?_⟩
  · intro a
    obtain ⟨x,rfl⟩ := residue_surjective a
    exact ⟨⟨x,trivial⟩,rfl⟩
  intro x _ hx
  exact ⟨0,Subring.zero_mem _,by simpa only [mul_zero,sub_zero,Nat.zero_add,pow_one] using hx⟩

theorem p_small [CharP (ResidueField R) p] : (p:R) ∈ maximalIdeal R := by
  rw [← residue_eq_zero_iff,map_natCast]
  exact CharP.cast_eq_zero _ p

theorem step_section [CharP (ResidueField R) p] (h : Good p n S) :
    ∃ T : Subring S, (∀ x ∈ kernelAt p (n+2) S, x ∈ T) ∧
      (∀ x ∈ T, residue R x = 0 → x ∈ kernelAt p (n+2) S) ∧
      ∀ x : S, ∃ y ∈ T, residue R y = residue R x := by
  let q := (residue R).comp S.subtype
  apply section_modulo (p:=p) q h.onto
  · exact (show Ideal.span {(p:S)} ≤ kernelAt p (n+2) S from le_sup_left) (Ideal.subset_span (Set.mem_singleton _))
  · intro x hx
    obtain ⟨y,hy,he⟩ := in_kernelAt.mp hx
    have hs := Ideal.pow_le_self (I:=maximalIdeal R) (Nat.succ_ne_zero _) he
    have hm := (maximalIdeal R).add_mem hs ((maximalIdeal R).mul_mem_right y (p_small (p:=p)))
    rw [sub_add_cancel] at hm
    exact (residue_eq_zero_iff _).mpr hm
  intro x hx
  have hm : (x:R) ∈ maximalIdeal R := (residue_eq_zero_iff _).mp hx
  obtain ⟨y,hy,he⟩ := h.divide x x.property hm
  apply in_kernelAt.mpr
  refine ⟨y*x,S.mul_mem hy x.property,?_⟩
  rw [Subring.coe_pow,pow_two,← mul_assoc,← sub_mul,pow_succ]
  exact Ideal.mul_mem_mul he hm

end BUFM.Geometry.CoefficientSubring
end


end


-- RedGPowerSeriesFibres
section


/-! # Geometric regularity of formal power series over complete finite residue local rings -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.SeriesFibres
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000


open Conormal Fibres RegularAscent Syzygy
variable {A B U T : Type u} [CommRing A] [CommRing B] [CommRing U] [CommRing T]
    {E K L : Type u} [Field E] [Field K] [Field L]
open MvPowerSeries FiniteResidueNormalization
variable [IsNoetherianRing A] [IsLocalRing A] [Finite (ResidueField A)]
    [IsAdicComplete (maximalIdeal A) A] {σ : Type u} [Fintype σ]

theorem domain_fibre [IsDomain A] (k : A →+* E) (hi : Function.Injective k)
    (hk : letI := (IsFractionRing.lift (K:=FractionRing A) hi).toAlgebra
          Module.Finite (FractionRing A) E)
    {j : MvPowerSeries σ A →+* T} {i : E →+* T}
    (h : Pushout (C σ A) k j i) : Everywhere T := by
  obtain ⟨B,_,_,_,_,_,_,g,hr,hg,hf⟩ := has_base (R:=A)
  let K := FractionRing A
  let L := FractionRing B
  letI := g.toAlgebra
  haveI : Module.Finite B A := hf
  haveI : IsScalarTower B A K := inferInstance
  have hj : Function.Injective (algebraMap B K) := (IsFractionRing.injective A K).comp hg
  letI := (IsFractionRing.lift (K:=L) hj).toAlgebra
  haveI : IsScalarTower B L K :=
    IsScalarTower.of_algebraMap_eq (fun b ↦ (IsFractionRing.lift_algebraMap (K:=L) hj b).symm)
  haveI : Module.Finite L K := fraction_finite (A:=B) (R:=A)
  letI := (IsFractionRing.lift (K:=K) hi).toAlgebra
  haveI : Module.Finite K E := hk
  letI := ((algebraMap K E).comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K E := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Module.Finite L E := Module.Finite.trans K E
  have he : k.comp g = (algebraMap L E).comp (algebraMap B L) := by
    refine RingHom.ext fun b ↦ ?_
    change k (g b) = algebraMap K E (algebraMap L K (algebraMap B L b))
    rw [← IsScalarTower.algebraMap_apply B L K b]
    exact (IsFractionRing.lift_algebraMap (K:=K) hi (g b)).symm
  have ht := swap (paste (finite_change hf σ) (swap h))
  rw [he] at ht
  exact generic_fibre hr ht

theorem geometric : Geometric (C σ A) := by
  intro E T _ _ k j i hk h
  haveI := RingHom.ker_isPrime k
  let B := A ⧸ RingHom.ker k
  let q := Ideal.Quotient.mk (RingHom.ker k)
  have hf : q.Finite := RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨hl,hc⟩ := Patch.CompleteAlgebra.complete_finite _ hf
  haveI := Reduction.FiniteDVR.finite_residue hf
  have he : k = (RingHom.kerLift k).comp q :=
    RingHom.ext fun x ↦ (RingHom.kerLift_mk k x).symm
  have hh := swap h
  rw [he] at hh
  obtain ⟨r,hr⟩ := cancel (finite_change hf σ) hh
  exact domain_fibre _ (RingHom.kerLift_injective k) ((Change.finite_iff k).mp hk) (swap hr)

theorem ambient (Q : Ideal (MvPowerSeries σ A)) [Q.IsPrime] : Ambient (C σ A) Q :=
  Fibres.ambient Series.Variables.flat geometric Q

#print axioms geometric
#print axioms ambient

end BUFM.Geometry.SeriesFibres
end

end


-- RedGFrames
section


/-! # Equivariant free covers for two endomorphisms with scalar product -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000


structure Pair {A : Type u} [CommRing A] (s : A) (M : Type u)
    [AddCommGroup M] [Module A M] where
  X : Module.End A M
  U : Module.End A M
  xu : ∀ m, X (U m) = s • m
  ux : ∀ m, U (X m) = s • m

variable {A : Type u} [CommRing A] {M F G : Type u} [AddCommGroup M]
  [AddCommGroup F] [AddCommGroup G] [Module A M] [Module A F] [Module A G]
  {s : A}

structure Intertwines (P : Pair s F) (Q : Pair s M) (f : F →ₗ[A] M) : Prop where
  x : ∀ t, f (P.X t) = Q.X (f t)
  u : ∀ t, f (P.U t) = Q.U (f t)

namespace Pair
open LinearMap
def double (s : A) (Z : Module.End A F) : Pair s (F × F) where
  X := ((Z.comp (LinearMap.fst A F F) + s • LinearMap.snd A F F).prod (LinearMap.fst A F F))
  U := ((s • LinearMap.snd A F F).prod (LinearMap.fst A F F - Z.comp (LinearMap.snd A F F)))
  xu := by
    rintro ⟨a,b⟩
    change (Z (s • b) + s • (a - Z b), s • b) = (s • a,s • b)
    rw [map_smul,smul_sub,add_sub_cancel]
  ux := by
    rintro ⟨a,b⟩
    change (s • a,Z a + s • b - Z a) = (s • a,s • b)
    simp


def quotient (Q : Pair s M) (q : F →ₗ[A] M) : F × F →ₗ[A] M :=
  (q.comp (LinearMap.fst A F F)) + Q.U.comp (q.comp (LinearMap.snd A F F))

theorem quotient_onto (Q : Pair s M) {q : F →ₗ[A] M} (hq : Function.Surjective q) :
    Function.Surjective (Q.quotient q) := by
  intro m
  obtain ⟨x,rfl⟩ := hq m
  exact ⟨(x,0),by change q x + Q.U (q 0) = _;rw [map_zero,map_zero,add_zero]⟩

theorem double_quotient (Q : Pair s M) {q : F →ₗ[A] M} {Z : Module.End A F}
    (hz : q.comp Z = (Q.X - Q.U).comp q) :
    Intertwines (double s Z) Q (Q.quotient q) := by
  have he (a : F) : q (Z a) = Q.X (q a) - Q.U (q a) := LinearMap.congr_fun hz a
  constructor
  · rintro ⟨a,b⟩
    change q (Z a + s • b) + Q.U (q a) = Q.X (q a + Q.U (q b))
    rw [map_add,map_smul,he,map_add,Q.xu]
    abel
  · rintro ⟨a,b⟩
    change q (s • b) + Q.U (q (a - Z b)) = Q.U (q a + Q.U (q b))
    rw [map_smul,map_sub,he,map_sub,map_sub,Q.ux,map_add]
    abel

theorem frame [Module.Finite A M] (Q : Pair s M) :
    ∃ (F : Type u) (_ : AddCommGroup F) (_ : Module A F) (_ : Module.Free A F)
      (_ : Module.Finite A F) (P : Pair s F) (q : F →ₗ[A] M),
      Function.Surjective q ∧ Intertwines P Q q := by
  obtain ⟨n,q,hq⟩ := Module.Finite.exists_fin' A M
  obtain ⟨Z,hz⟩ := projective_lifting_property q ((Q.X - Q.U).comp q) hq
  let F := Fin n → A
  exact ⟨F × F,inferInstance,inferInstance,inferInstance,inferInstance,double s Z,
    Q.quotient q,Q.quotient_onto hq,Q.double_quotient hz⟩

end Pair

end BUFM.Geometry.PrincipalConnected
end

end


-- RedGDualFrames
section



/-! # An equivariant realization of the dual as a kernel between finite free modules -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.PrincipalConnected
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {A : Type u} [CommRing A] {M F G : Type u} [AddCommGroup M]
  [AddCommGroup F] [AddCommGroup G] [Module A M] [Module A F] [Module A G]
  {s : A}

variable {P : Pair s F} {Q : Pair s M} {U : Pair s G} {f : F →ₗ[A] M} {g : G →ₗ[A] F}

def Intertwines.kernel (h : Intertwines P Q f) : Pair s (LinearMap.ker f) where
  X := P.X.restrict fun y hy ↦ by
    rw [LinearMap.mem_ker,h.x,LinearMap.mem_ker.mp hy,map_zero]
  U := P.U.restrict fun y hy ↦ by
    rw [LinearMap.mem_ker,h.u,LinearMap.mem_ker.mp hy,map_zero]
  xu := fun y ↦ Subtype.ext (P.xu y.val)
  ux := fun y ↦ Subtype.ext (P.ux y.val)

theorem Intertwines.include (h : Intertwines P Q f) :
    Intertwines h.kernel P (LinearMap.ker f).subtype := ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩

theorem Intertwines.compose (h : Intertwines P Q f) (k : Intertwines U P g) :
    Intertwines U Q (f.comp g) :=
  ⟨fun z ↦ (congrArg f (k.x z)).trans (h.x (g z)),fun z ↦ (congrArg f (k.u z)).trans (h.u (g z))⟩

def Pair.dual (Q : Pair s M) : Pair s (Dual A M) where
  X := Q.X.dualMap
  U := Q.U.dualMap
  xu := by
    intro φ
    ext m
    change φ (Q.U (Q.X m)) = s • φ m
    rw [Q.ux,map_smul]
  ux := by
    intro φ
    ext m
    change φ (Q.X (Q.U m)) = s • φ m
    rw [Q.xu,map_smul]

theorem Intertwines.dual (h : Intertwines P Q f) :
    Intertwines Q.dual P.dual f.dualMap := by
  constructor
  · intro φ
    ext m
    exact congrArg φ (h.x m).symm
  · intro φ
    ext m
    exact congrArg φ (h.u m).symm

theorem Pair.presentation (Q : Pair s M) [IsNoetherianRing A] [Module.Finite A M] :
    ∃ (F G : Type u) (_ : AddCommGroup F) (_ : AddCommGroup G)
      (_ : Module A F) (_ : Module A G) (_ : Module.Free A F) (_ : Module.Free A G)
      (_ : Module.Finite A F) (_ : Module.Finite A G) (P : Pair s F) (U : Pair s G)
      (α : Dual A M →ₗ[A] F) (β : F →ₗ[A] G),
      Function.Injective α ∧ Function.Exact α β ∧ Intertwines Q.dual P α ∧
        Intertwines P U β := by
  obtain ⟨B,_,_,_,_,S,f,hf,h⟩ := Q.frame
  obtain ⟨C,_,_,_,_,T,g,hg,k⟩ := h.kernel.frame
  refine ⟨Dual A B,Dual A C,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,S.dual,T.dual,f.dualMap,
    ((LinearMap.ker f).subtype.comp g).dualMap,LinearMap.dualMap_injective_of_surjective hf,
    ?_,h.dual,(h.include.compose k).dual⟩
  intro v
  change ((LinearMap.ker f).subtype.comp g).dualMap v = 0 ↔ v ∈ LinearMap.range f.dualMap
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective _ hf,
    Submodule.mem_dualAnnihilator]
  constructor
  · intro hv b hb
    obtain ⟨z,hz⟩ := hg ⟨b,hb⟩
    have he := LinearMap.congr_fun hv z
    change v (g z).val = 0 at he
    rwa [hz] at he
  · intro hv
    ext z
    exact hv (g z).val (g z).property

end BUFM.Geometry.PrincipalConnected
end

end
