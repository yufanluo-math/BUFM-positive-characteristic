import KMRouteProjection


-- KMControl
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

variable {I : Type w} {x h : I → ℝ}
variable (R : Route K n V) (f : I → X.V → Ambient K n → ℂ)
    (a c : I → Ambient K n) (t : I → V)

def normTransform (d : Window V × X.V) (i : I) :=
  ‖transform R d.1 (f i) d.2 (a i) (c i) (t i)‖

lemma norm_step (hf : ∀ i, Transport R (f i)) (d : Window V × X.V) (v : V) (i : I) :
    |⟪t i,v⟫| * normTransform R f a c t d i ≤
      normTransform R f a c t (d.1.slope v,d.2) i +
        ∑ r : Dir K n, ∑ s : Dir K n, ‖entry (c i) r s‖ *
          normTransform R f a c t (d.1.factor R r v,diffOp X (base K n s) d.2) i := by
  have h0 : 1 ≤ ‖(2*Real.pi*Complex.I:ℂ)‖ := by
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
    norm_num;linarith [Real.two_le_pi]
  have hl := congrArg Norm.norm (hf i d.1 d.2 (a i) (c i) v (t i))
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc] at hl
  apply (le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) (norm_nonneg _)) h0).trans
  rw [normTransform,hl]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  exact le_of_eq (norm_mul _ _)

theorem controls (hx : ∀ i, 0 ≤ x i) (hh : ∀ i, 1 ≤ h i)
    (hf : ∀ i, Transport R (f i))
    (ha : Bound 1 h (fun i ↦ ‖((split K n (c i)).1⁻¹).val‖ * ‖(split K n (c i)).1.val‖))
    (hb : ∀ d, Bound x h (normTransform R f a c t d)) :
    Controls t x h (normTransform R f a c t) := by
  refine ⟨fun _ _ ↦ norm_nonneg _,hb,?_⟩
  intro d v w hw H
  have he (r s : Dir K n) : Bound 1 h (fun i ↦ ‖entry (c i) r s‖) :=
    (ha.const_mul _ (mul_nonneg (norm_nonneg (coord s)) (norm_nonneg (base K n r)))).mono
      fun i ↦ entry_bound (c i) r s
  have hf' (r s : Dir K n) := (he r s).mul
    (H (d.1.factor R r v,diffOp X (base K n s) d.2)) (fun _ ↦ norm_nonneg _)
      (fun i ↦ mul_nonneg (hw i) (norm_nonneg _))
  have ht := Bound.sum Finset.univ (fun r ↦ Bound.sum Finset.univ (hf' r) hx hh) hx hh
  apply ((H (d.1.slope v,d.2)).add ht hx hh).mono
  intro i
  refine (mul_le_mul_of_nonneg_left (norm_step R f a c t hf d v i) (hw i)).trans_eq ?_
  simp only [mul_add,Finset.mul_sum,mul_left_comm (w i) (‖entry _ _ _‖)]

theorem controls_of_cap (hx : ∀ i, 0 ≤ x i) (hh : ∀ i, 1 ≤ h i)
    (hf : ∀ i, Transport R (f i))
    (ha : Bound 1 h (fun i ↦ ‖((split K n (c i)).1⁻¹).val‖ * ‖(split K n (c i)).1.val‖))
    (hb : ∀ (y : X.V) (D : Set V), IsCompact D →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ∀ z ∈ D, ‖pathValue R (f i) y (a i) (c i) z‖ ≤ M * x i) :
    Controls t x h (normTransform R f a c t) := by
  apply controls R f a c t hx hh hf ha
  rintro ⟨P,y⟩
  obtain ⟨M,hM,h⟩ := hb y _ P.compact
  let L := ∫ z, ‖P.f z‖
  have hp : 0 ≤ L := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨L * M,0,mul_nonneg hp hM,fun i ↦ ?_⟩
  rw [normTransform,pow_zero,mul_one,transform_eq]
  have hi := (P.smooth.continuous.integrable_of_hasCompactSupport (μ:=volume) P.compact).norm
  refine (norm_integral_le_of_norm_le (hi.mul_const (M*x i)) (Eventually.of_forall fun z ↦ ?_)).trans_eq
    (by rw [integral_mul_const,mul_assoc])
  rw [norm_mul,norm_mul,kernel,Circle.norm_coe,one_mul]
  by_cases hz : P.f z = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (h i z (subset_tsupport P.f hz)) (norm_nonneg _)
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

structure Proper (f : X.V → Ambient K n → ℂ) : Prop where
  meas : ∀ y, Measurable (f y)
  cap : ∀ (y : X.V) (D : Set (Ambient K n)), IsCompact D →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ d ∈ D, ‖f y d‖ ≤ M

structure Observable {A : Type w} [MeasurableSpace A]
    (μ : Measure A) (P : A → ℂ) (b : A → Ambient K n)
    (f : X.V → Ambient K n → ℂ) : Prop where
  coeff : Measurable P
  left : Measurable b
  meas : ∀ y, Measurable (f y)
  integ : ∀ y c, Integrable (fun a ↦ P a * f y (b a*c)) μ
  cap : ∀ (y : X.V) (D : Set (Ambient K n)), IsCompact D →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ d ∈ D, ∫ a, ‖P a * f y (b a*d)‖ ∂μ ≤ M

variable {A : Type w} [MeasurableSpace A] {μ : Measure A} [SFinite μ]
  {P : A → ℂ} {b : A → Ambient K n} {f : X.V → Ambient K n → ℂ}

def observe (μ : Measure A) (P : A → ℂ) (b : A → Ambient K n)
    (f : X.V → Ambient K n → ℂ) (y : X.V) (g : Ambient K n) :=
  ∫ a, P a * f y (b a*g) ∂μ

theorem Observable.proper (h : Observable μ P b f) : Proper (observe μ P b f) := by
  constructor
  · intro y
    have hm : Measurable (fun q : Ambient K n × A ↦ P q.2 * f y (b q.2*q.1)) :=
      (h.coeff.comp measurable_snd).mul ((h.meas y).comp ((h.left.comp measurable_snd).mul
        measurable_fst))
    exact (StronglyMeasurable.integral_prod_right
      (f:=fun g a ↦ P a * f y (b a*g)) (ν:=μ) hm.stronglyMeasurable).measurable
  intro y D hD
  obtain ⟨M,hM,hm⟩ := h.cap y D hD
  exact ⟨M,hM,fun d hd ↦ (norm_integral_le_integral_norm _).trans (hm d hd)⟩

theorem Observable.integrable {W : V → ℂ} {z : V → Ambient K n} (h : Observable μ P b f)
    (hW : Measurable W) (hi : Integrable W) (hc : HasCompactSupport W) (hz : Continuous z)
    (y : X.V) :
    Integrable (fun q : V × A ↦ W q.1 * (P q.2 * f y (b q.2*z q.1))) (volume.prod μ) := by
  have hm : Measurable (fun q : V × A ↦ W q.1 * (P q.2 * f y (b q.2*z q.1))) :=
    (hW.comp measurable_fst).mul ((h.coeff.comp measurable_snd).mul
      ((h.meas y).comp ((h.left.comp measurable_snd).mul (hz.measurable.comp measurable_fst))))
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun x ↦ (h.integ y (z x)).const_mul (W x),?_⟩
  obtain ⟨M,hM,hm'⟩ := h.cap y _ (hc.image hz)
  apply (hi.norm.mul_const M).mono' (StronglyMeasurable.integral_prod_right
    (f:=fun x a ↦ ‖W x * (P a * f y (b a*z x))‖) (ν:=μ) hm.norm.stronglyMeasurable).aestronglyMeasurable
  refine Eventually.of_forall fun x ↦ ?_
  dsimp only
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp only [norm_mul (W x),integral_const_mul]
  by_cases hx : W x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (hm' _ ⟨x,subset_tsupport W hx,rfl⟩) (norm_nonneg _)

lemma Observable.swap {W : V → ℂ} {z : V → Ambient K n} (h : Observable μ P b f)
    (hW : Measurable W) (hi : Integrable W) (hc : HasCompactSupport W) (hz : Continuous z)
    (y : X.V) :
    Integrable (fun a ↦ P a * ∫ x, W x * f y (b a*z x)) μ ∧
    (∫ x, W x * observe μ P b f y (z x)) =
      ∫ a, P a * (∫ x, W x * f y (b a*z x)) ∂μ := by
  have hd := h.integrable hW hi hc hz y
  have he := integral_integral_swap
    (f:=fun x a ↦ W x * (P a * f y (b a*z x))) hd
  have hh := hd.integral_prod_right
  unfold observe
  simp only [mul_left_comm (W _) (P _),integral_const_mul] at hh he
  refine ⟨hh,Eq.trans ?_ he⟩
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp only [←integral_const_mul,mul_left_comm (W x) (P _)])
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
variable {A : Type w} [MeasurableSpace A] {μ : Measure A} [SFinite μ]
  {P : A → ℂ} {b : A → Ambient K n} {f : X.V → Ambient K n → ℂ}
  {R : Route K n V}

lemma route (R : Route K n V) : Continuous (fun x ↦ archPart K n (R.k x)) :=
  (split K n).symm.continuous.comp ((route_continuous R).prodMk continuous_const)

theorem Observable.transform (ha : Observable μ P b f) (R : Route K n V)
    (W : Window V) (y : X.V) (g c : Ambient K n) (t : V) :
    Integrable (fun z ↦ P z * transform R W f y (b z*g) c t) μ ∧
    transform R W (observe μ P b f) y g c t =
      ∫ z, P z * transform R W f y (b z*g) c t ∂μ := by
  have hw := (kernel_continuous t).mul W.smooth.continuous
  have hc : HasCompactSupport (fun x ↦ kernel t x * W.f x) := W.compact.mul_left
  have hz : Continuous (fun x ↦ g * archPart K n (R.k x) * c) :=
    (continuous_const.mul (route R)).mul continuous_const
  have h := ha.swap hw.measurable (hw.integrable_of_hasCompactSupport hc) hc hz y
  simpa only [transform_eq,pathValue,mul_assoc] using h

theorem Transport.paired (h : Transport R f) (ha : Observable μ P b f) :
    Transport R (observe μ P b f) := by
  intro W y g c v t
  simp only [(ha.transform R _ _ g c t).2]
  have hi (W : Window V) (y : X.V) := (ha.transform R W y g c t).1
  have he := integral_series (B:=entry c) (hi (W.slope v) y)
    (fun i j ↦ hi (W.factor R i v) (diffOp X (base K n j) y))
  rw [←he,←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    dsimp only
    rw [mul_left_comm _ (P z), h]
    simp only [mul_add,Finset.mul_sum,mul_left_comm (P z) (entry c _ _)])

theorem Observable.contract (h : Observable μ P b f) {Q : A → ℂ} (hq : Measurable Q)
    (hn : ∀ a, ‖Q a‖ ≤ ‖P a‖) : Observable μ Q b f := by
  have hl (y : X.V) (d : Ambient K n) (a : A) : ‖Q a * f y (b a*d)‖ ≤ ‖P a * f y (b a*d)‖ := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (hn a) (norm_nonneg _)
  have hi (y : X.V) (d : Ambient K n) := (h.integ y d).mono
    (hq.mul ((h.meas y).comp (h.left.mul measurable_const))).aestronglyMeasurable
    (Eventually.of_forall (hl y d))
  refine ⟨hq,h.left,h.meas,hi,?_⟩
  intro y D hD
  obtain ⟨M,hM,hm⟩ := h.cap y _ hD
  exact ⟨M,hM,fun d hd ↦ (integral_mono (hi y d).norm (h.integ y d).norm (hl y d)).trans (hm _ hd)⟩

lemma Observable.scaled (h : Observable μ P b f) (a : ℂ) :
    Observable μ (fun z ↦ a * P z) b f := by
  have hi (y : X.V) (c : Ambient K n) := (h.integ y c).const_mul a
  refine ⟨measurable_const.mul h.coeff,h.left,h.meas,?_,?_⟩
  · intro y c
    simpa only [mul_assoc] using hi y c
  intro y D hD
  obtain ⟨M,hM,hm⟩ := h.cap y _ hD
  refine ⟨‖a‖*M,mul_nonneg (norm_nonneg _) hM,fun d hd ↦ ?_⟩
  simp only [mul_assoc,norm_mul a,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hm d hd) (norm_nonneg _)

lemma Observable.add (h : Observable μ P b f) {Q : A → ℂ} (h' : Observable μ Q b f) :
    Observable μ (fun z ↦ P z + Q z) b f := by
  refine ⟨h.coeff.add h'.coeff,h.left,h.meas,?_,?_⟩
  · intro y c
    simp only [add_mul]
    exact (h.integ y c).add (h'.integ y c)
  intro y D hD
  obtain ⟨M,hM,hm⟩ := h.cap y _ hD
  obtain ⟨N,hN,hn⟩ := h'.cap y _ hD
  refine ⟨M+N,add_nonneg hM hN,fun d hd ↦ ?_⟩
  simp only [add_mul]
  refine (integral_mono ((h.integ y d).add (h'.integ y d)).norm
    ((h.integ y d).norm.add (h'.integ y d).norm) (fun x ↦ norm_add_le _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (h.integ y d).norm (h'.integ y d).norm]
  exact add_le_add (hm d hd) (hn d hd)
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMWindowPi
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
variable {m : ℕ}

def plug {A : Type w} (j : Fin (m+1)) (x : A) (u : Fin m → A) : Fin (m+1) → A :=
  Fin.insertNth (α:=fun _ ↦ A) j x u

@[simp] lemma plug_same {A : Type w} (j : Fin (m+1)) (x : A) (u : Fin m → A) :
    plug j x u j = x := Fin.insertNth_apply_same _ _ _

@[simp] lemma plug_other {A : Type w} (j : Fin (m+1)) (x : A) (u : Fin m → A) (i : Fin m) :
    plug j x u (j.succAbove i) = u i := Fin.insertNth_apply_succAbove _ _ _ _

lemma plug_cont {A : Type w} [TopologicalSpace A] (j : Fin (m+1)) :
    Continuous (fun q : A × (Fin m → A) ↦ plug j q.1 q.2) := by
  apply continuous_pi
  rw [Fin.forall_iff_succAbove j]
  constructor
  · simp only [plug_same];exact continuous_fst
  intro k
  simp only [plug_other]
  exact (continuous_apply k).comp continuous_snd

lemma integral_plug {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin (m+1)) {F : (Fin (m+1) → V) → E} (h : Integrable F) :
    Integrable (fun u : Fin m → V ↦ ∫ x, F (plug j x u)) ∧
    (∫ t, F t) = ∫ u : Fin m → V, ∫ x, F (plug j x u) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) ↦ V) j).symm
  have he : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ ↦ V) j).symm _
  have hp : Integrable (F ∘ e) (volume.prod volume) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr h
  exact ⟨hp.integral_prod_right,(he.integral_comp' F).symm.trans (integral_prod_symm _ hp)⟩

def box (P : Fin m → Window V) := Set.univ.pi (fun i ↦ tsupport (P i).f)

def weight (P : Fin m → Window V) (u : Fin m → V) := ∏ i, (P i).f (u i)

def wave (t u : Fin m → V) := ∏ i, kernel (t i) (u i)

def tensor (P : Fin m → Window V) (t u : Fin m → V) := wave t u * weight P u

lemma box_compact (P : Fin m → Window V) : IsCompact (box P) :=
  isCompact_univ_pi (fun i ↦ (P i).compact)

lemma in_box {P : Fin m → Window V} {u : Fin m → V} (h : weight P u ≠ 0) :
    u ∈ box P := fun i _ ↦ subset_tsupport (P i).f ((Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ _))

lemma weight_cont (P : Fin m → Window V) : Continuous (weight P) :=
  continuous_finset_prod _ (fun i _ ↦ (P i).smooth.continuous.comp (continuous_apply _))

lemma weight_compact (P : Fin m → Window V) : HasCompactSupport (weight P) :=
  HasCompactSupport.of_support_subset_isCompact (box_compact P) (fun _ h ↦ in_box h)

lemma wave_cont : Continuous (fun p : (Fin m → V) × (Fin m → V) ↦ wave p.1 p.2) := by
  apply continuous_finset_prod
  intro i _
  exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    ((((continuous_apply i).comp continuous_snd).inner
      ((continuous_apply i).comp continuous_fst))).neg)

lemma wave_unit (t u : Fin m → V) : ‖wave t u‖ = 1 := by
  simp [wave,kernel,norm_prod]

lemma tensor_cont (P : Fin m → Window V) :
    Continuous (fun p : (Fin m → V) × (Fin m → V) ↦ tensor P p.1 p.2) :=
  wave_cont.mul ((weight_cont P).comp continuous_snd)

lemma tensor_cap (P : Fin m → Window V) (t : Fin m → V) : HasCompactSupport (tensor P t) :=
  (weight_compact P).mul_left

lemma tensor_norm (P : Fin m → Window V) (t u : Fin m → V) :
    ‖tensor P t u‖ = ‖weight P u‖ := by rw [tensor,norm_mul,wave_unit,one_mul]

lemma tensor_plug (P : Fin (m+1) → Window V) (t : Fin (m+1) → V)
    (j : Fin (m+1)) (x : V) (u : Fin m → V) :
    tensor P t (plug j x u) = tensor (P ∘ j.succAbove) (t ∘ j.succAbove) u *
      (kernel (t j) x * (P j).f x) := by
  unfold tensor wave weight
  rw [Fin.prod_univ_succAbove _ j,Fin.prod_univ_succAbove
    (fun i ↦ (P i).f (plug j x u i)) j]
  simp only [plug_same,plug_other,Function.comp_apply]
  ring
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
def scale (a : Ambient K n) := 1 + ‖(split K n a).1.val‖ + ‖((split K n a).1⁻¹).val‖

lemma scale_cont : Continuous (scale (K:=K) (n:=n)) :=
  (continuous_const.add (Units.continuous_val.comp (split K n).continuous.fst).norm).add
    (Units.continuous_val.comp (split K n).continuous.fst.inv).norm

lemma scale_ge (a : Ambient K n) : 1 ≤ scale a := by
  unfold scale; linarith [norm_nonneg (split K n a).1.val,norm_nonneg ((split K n a).1⁻¹).val]

lemma scale_pos (a : Ambient K n) : 0 < scale a := zero_lt_one.trans_le (scale_ge _)

lemma scale_norm (a : Ambient K n) : ‖(split K n a).1.val‖ ≤ scale a := by
  unfold scale;linarith [norm_nonneg ((split K n a).1⁻¹).val]

lemma scale_inv (a : Ambient K n) : ‖((split K n a).1⁻¹).val‖ ≤ scale a := by
  unfold scale;linarith [norm_nonneg (split K n a).1.val]

lemma scale_mul (a b : Ambient K n) : scale (a*b) ≤ scale a * scale b := by
  simp only [scale,map_mul,Prod.fst_mul,_root_.mul_inv_rev,Units.val_mul]
  refine (add_le_add (add_le_add le_rfl (norm_mul_le _ _)) (norm_mul_le _ _)).trans ?_
  rw [mul_comm ‖((split K n b).1⁻¹).val‖]
  have aux (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
      1 + x*z + y*w ≤ (1+x+y)*(1+z+w) := by nlinarith [mul_nonneg hx hw,mul_nonneg hy hz]
  exact aux _ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)

structure Arc (K : Type u) [Field K] [NumberField K] (n : ℕ)
    (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  R : Route K n V
  C : V → Ambient K n
  cont : Continuous C
  growth : Bound 1 radius (fun x ↦ scale (C x))

def Arc.atPoint (L : Arc K n V) (t u : V) := L.C t * archPart K n (L.R.k u)

variable {m : ℕ} (B : Fin m → Arc K n V) (b : Ambient K n)

def chain (t u : Fin m → V) : ℕ → Ambient K n
  | 0 => b
  | k+1 => if hk : k < m then (B ⟨k,hk⟩).atPoint (t ⟨k,hk⟩) (u ⟨k,hk⟩) *
      chain t u k else chain t u k

def run (t u : Fin m → V) := chain B b t u m

lemma chain_cont {A : Type w} [TopologicalSpace A]
    {t u : A → Fin m → V} (ht : Continuous t) (hu : Continuous u) (k : ℕ) :
    Continuous (fun x ↦ chain B b (t x) (u x) k) := by
  induction k with
  | zero => simp only [chain]; exact continuous_const
  | succ k ih =>
    simp only [chain]
    split
    · exact (((B _).cont.comp ((continuous_apply _).comp ht)).mul
        ((route _).comp ((continuous_apply _).comp hu))).mul ih
    exact ih

lemma run_cont : Continuous (fun p : (Fin m → V) × (Fin m → V) ↦ run B b p.1 p.2) :=
  chain_cont _ _ continuous_fst continuous_snd _

lemma chain_congr (t : Fin m → V) {u z : Fin m → V} {k : ℕ}
    (he : ∀ i : Fin m, i.val < k → u i = z i) : chain B b t u k = chain B b t z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [chain,ih (fun i hi ↦ he i (by omega))]
    split
    · rw [he _ (by simp)]
    rfl

lemma chain_later (t : Fin m → V) {u z : Fin m → V} {j k : ℕ}
    (he : ∀ i : Fin m, j ≤ i.val → u i = z i) (hk : j ≤ k) :
    chain B b t u k =
      chain B b t z k * ((chain B b t z j)⁻¹ * chain B b t u j) := by
  induction k, hk using Nat.le_induction with
  | base => rw [mul_inv_cancel_left]
  | succ k hk ih =>
    simp only [chain]
    split
    · rw [ih,he _ hk,mul_assoc]
    exact ih
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
variable {m : ℕ} (B : Fin m → Arc K n V) (b : Ambient K n)
  {I : Type w} (t u : I → Fin m → V)

lemma chain_bound {D : Set (Fin m → V)} (hD : IsCompact D) (hu : ∀ i, u i ∈ D)
    {j k : ℕ} (hk : k ≤ j) :
    Bound 1 (fun i ↦ prefixSize j (t i)) (fun i ↦ scale (chain B b (t i) (u i) k)) := by
  induction k with
  | zero => simp only [chain];exact Bound.const _ (scale_pos b).le
  | succ k ih =>
    simp only [chain]
    by_cases h : k < m
    · simp only [dif_pos h]
      let l : Fin m := ⟨k,h⟩
      let H := fun i ↦ prefixSize j (t i)
      let E := fun w : Fin m → V ↦ archPart K n ((B l).R.k (w l))
      have hC : Bound 1 H (fun i ↦ scale ((B l).C (t i l))) := by
        obtain ⟨M,N,hM,hc⟩ := (B l).growth
        refine ⟨M,N,hM,fun i ↦ (hc (t i l)).trans ?_⟩
        simp only [Pi.one_apply,mul_one]
        apply mul_le_mul_of_nonneg_left _ hM
        have hw : radius (t i l) ≤ H i := by
          simpa only [l,Rankin.Harmonic.weight,dif_pos h] using weight_le (i:=k) (m:=j) hk (t i)
        exact pow_le_pow_left₀ (radius_pos _).le hw _
      have he : Continuous E := (route _).comp (continuous_apply _)
      obtain ⟨M,hM⟩ := hD.exists_bound_of_continuousOn (scale_cont.comp he).continuousOn
      have hb : Bound 1 H (fun i ↦ scale (E (u i))) := by
        exact (Bound.const (max M 0) (le_max_right _ _)).mono fun i ↦
          (le_abs_self _).trans ((hM (u i) (hu i)).trans (le_max_left _ _))
      have hp : Bound 1 H (fun i ↦ scale ((B l).atPoint (t i l) (u i l))) :=
        (hC.mul hb (fun _ ↦ (scale_pos _).le) (fun _ ↦ (scale_pos _).le)).mono
          (fun _ ↦ scale_mul _ _)
      exact (hp.mul (ih (by omega)) (fun _ ↦ (scale_pos _).le)
        (fun _ ↦ (scale_pos _).le)).mono (fun _ ↦ scale_mul _ _)
    simpa only [dif_neg h] using ih (by omega)

lemma run_bound {D : Set (Fin m → V)} (hD : IsCompact D) (hu : ∀ i, u i ∈ D) :
    Bound 1 (fun i ↦ Rankin.Harmonic.size (t i)) (fun i ↦ scale (run B b (t i) (u i))) := by
  simpa only [prefixSize_eq] using chain_bound B b t u hD hu (le_refl m)

section
variable (L : Fin (m+1) → Arc K n V) (j : Fin (m+1)) (p : Fin (m+1) → V) (q : Fin m → V)

def post := chain L b p (plug j 0 q) j.val

def pre := run L b p (plug j 0 q) * ((chain L b p (plug j 0 q) (j.val+1))⁻¹ * (L j).C (p j))

lemma run_plug (x : V) :
    run L b p (plug j x q) = pre b L j p q * archPart K n ((L j).R.k x) * post b L j p q := by
  have ha (i : Fin (m+1)) (hi : i ≠ j) : plug j x q i = plug j 0 q i := by
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
    rw [plug_other,plug_other]
  have hs : chain L b p (plug j x q) j.val = chain L b p (plug j 0 q) j.val :=
    chain_congr _ _ _ fun i hi ↦ ha i (ne_of_lt hi)
  have he := chain_later L b p (u:=plug j x q) (z:=plug j 0 q)
    (j:=j.val+1) (fun i hi ↦ ha i (ne_of_gt hi)) (k:=m+1) j.isLt
  have hstep : chain L b p (plug j x q) (j.val + 1) =
      (L j).C (p j) * archPart K n ((L j).R.k x) * post b L j p q := by
    rw [chain,dif_pos j.isLt,hs,Arc.atPoint]
    simp only [Fin.eta,plug_same,post]
  rw [run,he,hstep]
  simp only [pre,run,mul_assoc]

lemma post_bound {t : I → Fin (m+1) → V} {u : I → Fin m → V}
    {D : Set (Fin m → V)} (hD : IsCompact D) (hu : ∀ i, u i ∈ D) :
    Bound 1 (fun i ↦ prefixSize j.val (t i)) (fun i ↦
      ‖((split K n (post b L j (t i) (u i))).1⁻¹).val‖ *
      ‖(split K n (post b L j (t i) (u i))).1.val‖) := by
  have hc : Continuous (fun u : Fin m → V ↦ plug j 0 u) :=
    (plug_cont j).comp (continuous_const.prodMk continuous_id)
  have hs := chain_bound L b t (fun i ↦ plug j 0 (u i))
    (hD.image hc) (fun i ↦ ⟨_,hu i,rfl⟩) (le_refl j.val)
  exact (hs.mul hs (fun _ ↦ (scale_pos _).le) (fun _ ↦ (scale_pos _).le)).mono
    (fun _ ↦ mul_le_mul (scale_inv _) (scale_norm _) (norm_nonneg _) (scale_pos _).le)
end
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMBlend
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
section
variable {T : Type v} [TopologicalSpace T] [MeasureSpace T] [BorelSpace T] [SFinite (volume : Measure T)]
variable {A : Type w} [MeasurableSpace A] {μ : Measure A} [SFinite μ]
  {P : A → ℂ} {b : A → Ambient K n} {f : X.V → Ambient K n → ℂ}
theorem Observable.integrable_space {W : T → ℂ} {z : T → Ambient K n} (h : Observable μ P b f)
    (hW : Measurable W) (hi : Integrable W) (hc : HasCompactSupport W) (hz : Continuous z)
    (y : X.V) :
    Integrable (fun q : T × A ↦ W q.1 * (P q.2 * f y (b q.2*z q.1))) (volume.prod μ) := by
  have hm : Measurable (fun q : T × A ↦ W q.1 * (P q.2 * f y (b q.2*z q.1))) :=
    (hW.comp measurable_fst).mul ((h.coeff.comp measurable_snd).mul
      ((h.meas y).comp ((h.left.comp measurable_snd).mul (hz.measurable.comp measurable_fst))))
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun x ↦ (h.integ y (z x)).const_mul (W x),?_⟩
  obtain ⟨M,hM,hm'⟩ := h.cap y _ (hc.image hz)
  apply (hi.norm.mul_const M).mono' (StronglyMeasurable.integral_prod_right
    (f:=fun x a ↦ ‖W x * (P a * f y (b a*z x))‖) (ν:=μ) hm.norm.stronglyMeasurable).aestronglyMeasurable
  refine Eventually.of_forall fun x ↦ ?_
  dsimp only
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp only [norm_mul (W x),integral_const_mul]
  by_cases hx : W x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (hm' _ ⟨x,subset_tsupport W hx,rfl⟩) (norm_nonneg _)

lemma Observable.swap_space {W : T → ℂ} {z : T → Ambient K n} (h : Observable μ P b f)
    (hW : Measurable W) (hi : Integrable W) (hc : HasCompactSupport W) (hz : Continuous z)
    (y : X.V) :
    Integrable (fun a ↦ P a * ∫ x, W x * f y (b a*z x)) μ ∧
    (∫ x, W x * observe μ P b f y (z x)) =
      ∫ a, P a * (∫ x, W x * f y (b a*z x)) ∂μ := by
  have hd := h.integrable_space hW hi hc hz y
  have he := integral_integral_swap
    (f:=fun x a ↦ W x * (P a * f y (b a*z x))) hd
  have hh := hd.integral_prod_right
  unfold observe
  simp only [mul_left_comm (W _) (P _),integral_const_mul] at hh he
  refine ⟨hh,Eq.trans ?_ he⟩
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp only [←integral_const_mul,mul_left_comm (W x) (P _)])

end

variable {m : ℕ} (B : Fin m → Arc K n V) (P : Fin m → Window V) (b : Ambient K n)
  (f : X.V → Ambient K n → ℂ) (y : X.V)

def blend (t : Fin m → V) := ∫ u, tensor P t u * f y (run B b t u)

lemma tensor_fixed (t : Fin m → V) : Continuous (tensor P t) := by
  have h := (tensor_cont P).comp (show Continuous (fun u : Fin m → V ↦ (t,u)) from continuous_const.prodMk continuous_id)
  exact h

lemma weight_integ : Integrable (fun u ↦ ‖weight P u‖) :=
  ((weight_cont P).integrable_of_hasCompactSupport (weight_compact P)).norm

def mass (P : Fin m → Window V) : ℝ := ∫ u, ‖weight P u‖

lemma mass_ge : 0 ≤ mass P := integral_nonneg fun _ ↦ norm_nonneg _

lemma blend_bound (t : Fin m → V) {M : ℝ}
    (h : ∀ u ∈ box P, ‖f y (run B b t u)‖ ≤ M) :
    ‖blend B P b f y t‖ ≤ mass P * M := by
  refine (norm_integral_le_of_norm_le ((weight_integ P).mul_const M)
    (Eventually.of_forall fun u ↦ ?_)).trans_eq (integral_mul_const M _)
  rw [norm_mul,tensor_norm]
  by_cases hu : weight P u = 0
  · simp [hu]
  exact mul_le_mul_of_nonneg_left (h _ (in_box hu)) (norm_nonneg _)

lemma blend_integ (hf : Proper f) (t : Fin m → V) :
    Integrable (fun u ↦ tensor P t u * f y (run B b t u)) := by
  have hr : Continuous (run B b t) := (run_cont B b).comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,hM,hm⟩ := hf.cap y _ ((box_compact P).image hr)
  apply ((weight_integ P).mul_const M).mono'
    ((tensor_fixed P t).measurable.mul ((hf.meas y).comp hr.measurable)).aestronglyMeasurable
  refine Eventually.of_forall fun u ↦ ?_
  rw [norm_mul,tensor_norm]
  by_cases hu : weight P u = 0
  · simp [hu]
  exact mul_le_mul_of_nonneg_left (hm _ ⟨u,in_box hu,rfl⟩) (norm_nonneg _)

lemma blend_measurable (hf : Proper f) : Measurable (blend B P b f y) := by
  exact (StronglyMeasurable.integral_prod_right
    (f:=fun t u ↦ tensor P t u * f y (run B b t u)) (ν:=volume)
    (((tensor_cont P).measurable.mul ((hf.meas y).comp (run_cont B b).measurable)).stronglyMeasurable)).measurable

lemma blend_slot (L : Fin (m+1) → Arc K n V) (W : Fin (m+1) → Window V) (hf : Proper f)
    (t : Fin (m+1) → V) (j : Fin (m+1)) :
    blend L W b f y t =
      ∫ u : Fin m → V, tensor (W ∘ j.succAbove) (t ∘ j.succAbove) u *
        transform (L j).R (W j) f y (pre b L j t u) (post b L j t u) (t j) := by
  rw [blend,(integral_plug j (blend_integ L W b f y hf t)).2]
  apply integral_congr_ae
  refine Eventually.of_forall fun u ↦ ?_
  simp only [transform_eq,←integral_const_mul,tensor_plug,pathValue,run_plug,mul_assoc]

lemma Observable.blend {A : Type w} [MeasurableSpace A] {μ : Measure A} [SFinite μ]
    {w : A → ℂ} {z : A → Ambient K n} {f : X.V → Ambient K n → ℂ}
    (h : Observable μ w z f) (t : Fin m → V) :
    Integrable (fun a ↦ w a * blend B P b (fun y c ↦ f y (z a*c)) y t) μ ∧
    blend B P b (observe μ w z f) y t = ∫ a, w a * blend B P b (fun y c ↦ f y (z a*c)) y t ∂μ := by
  have hi := (tensor_fixed P t).integrable_of_hasCompactSupport (μ:=volume) (tensor_cap P t)
  have hz : Continuous (run B b t) := (run_cont B b).comp (continuous_const.prodMk continuous_id)
  exact h.swap_space (tensor_fixed P t).measurable hi (tensor_cap P t) hz y
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
variable {m : ℕ} {I : Type w}

structure Source (B : Fin m → Arc K n V) (b : Ambient K n)
    (f : I → X.V → Ambient K n → ℂ) (t : I → Fin m → V) (x : I → ℝ) : Prop where
  proper : ∀ i, Proper (f i)
  transport : ∀ i j, Transport (B j).R (f i)
  positive : ∀ i, 0 ≤ x i
  cap : ∀ (y : X.V) (D : Set (Fin m → V)), IsCompact D →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ∀ u ∈ D, ‖f i y (run B b (t i) u)‖ ≤ M * x i

variable {B : Fin (m+1) → Arc K n V} {b : Ambient K n}
    {f : I → X.V → Ambient K n → ℂ} {t : I → Fin (m+1) → V} {x : I → ℝ}

lemma Source.slice (h : Source B b f t x) (j : Fin (m+1)) (D : Set (Fin m → V)) (hD : IsCompact D)
    (y : X.V) (W : Window V) (N : ℕ) :
    ∃ C : ℝ, ∃ L : ℕ, 0 ≤ C ∧ ∀ i, ∀ u ∈ D,
      (radius (t i j))^N * ‖transform (B j).R W (f i) y (pre b B j (t i) u)
        (post b B j (t i) u) (t i j)‖ ≤ C * x i * prefixSize j.val (t i)^L := by
  let J := I × D
  let a := fun p : J ↦ pre b B j (t p.1) p.2.val
  let c := fun p : J ↦ post b B j (t p.1) p.2.val
  let z := fun p : J ↦ t p.1 j
  let H := fun p : J ↦ prefixSize j.val (t p.1)
  let X' := fun p : J ↦ x p.1
  let F := fun p : J ↦ f p.1
  have hx : ∀ p : J, 0 ≤ X' p := fun p ↦ h.positive _
  have hh : ∀ p : J, 1 ≤ H p := fun p ↦ prefixSize_ge _ _
  have hh' : Controls z X' H (normTransform (B j).R F a c z) := by
    apply controls_of_cap _ _ _ _ _ hx hh (fun p ↦ h.transport _ _)
    · exact post_bound b B j (t:=fun p : J ↦ t p.1) (u:=fun p : J ↦ p.2.val) hD
        (fun p ↦ p.2.property)
    intro y E hE
    obtain ⟨M,hM,he⟩ := h.cap y _ ((hE.prod hD).image (plug_cont j))
    refine ⟨M,hM,fun p v hv ↦ ?_⟩
    simpa only [pathValue,a,c,F,X',run_plug] using
      he p.1 _ ⟨(v,p.2.val),⟨hv,p.2.property⟩,rfl⟩
  obtain ⟨C,L,hC,hc⟩ := hh'.rapid hx hh N (W,y)
  exact ⟨C,L,hC,fun i u hu ↦ hc ⟨i,⟨u,hu⟩⟩⟩

lemma weighted_average (P : Fin m → Window V) (t : Fin m → V) (f : (Fin m → V) → ℂ)
    {M r : ℝ} (hr : 0 < r) (h : ∀ u ∈ box P, r * ‖f u‖ ≤ M) :
    r * ‖∫ u, tensor P t u * f u‖ ≤ mass P * M := by
  have hl : ‖∫ u, tensor P t u * f u‖ ≤ mass P * (M/r) := by
    refine (norm_integral_le_of_norm_le ((weight_integ P).mul_const (M/r))
      (Eventually.of_forall fun u ↦ ?_)).trans_eq (integral_mul_const (M/r) _)
    rw [norm_mul,tensor_norm]
    by_cases hu : weight P u = 0
    · simp [hu]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [le_div_iff₀ hr,mul_comm]
    exact h u (in_box hu)
  rwa [←mul_div_assoc,le_div_iff₀ hr,mul_comm _ r] at hl

lemma Source.slot (h : Source B b f t x) (j : Fin (m+1)) (P : Fin (m+1) → Window V)
    (y : X.V) (N : ℕ) :
    Bound x (fun i ↦ prefixSize j.val (t i))
      (fun i ↦ (radius (t i j))^N * ‖blend B P b (f i) y (t i)‖) := by
  let W := P ∘ j.succAbove
  obtain ⟨C,L,hC,hc⟩ := h.slice j _ (box_compact W) y (P j) N
  refine ⟨mass W * C,L,mul_nonneg (mass_ge W) hC,fun i ↦ ?_⟩
  dsimp only
  rw [blend_slot _ _ _ _ _ (h.proper i) _ j]
  refine (weighted_average W _ _ (pow_pos (radius_pos _) N) (hc i)).trans_eq ?_
  ring

theorem Source.rapid {d : ℕ} {B : Fin d → Arc K n V}
    {t : I → Fin d → V} (h : Source B b f t x)
    (P : Fin d → Window V) (y : X.V) :
    Decays x (fun i ↦ Rankin.Harmonic.size (t i)) (fun i ↦ ‖blend B P b (f i) y (t i)‖) := by
  let r := fun j i ↦ Rankin.Harmonic.weight (t i) j
  rw [show (fun i ↦ Rankin.Harmonic.size (t i)) = total r d from
    funext fun i ↦ (prefixSize_eq (t i)).symm]
  apply combined (fun j _ i ↦ weight_ge _ _) h.positive (fun _ ↦ norm_nonneg _)
  · obtain ⟨M,hM,hm⟩ := h.cap y _ (box_compact P)
    refine ⟨mass P*M,0,mul_nonneg (mass_ge P) hM,fun i ↦ ?_⟩
    refine (blend_bound _ _ _ _ _ _ (hm i)).trans_eq ?_
    rw [pow_zero,mul_one,mul_assoc]
  intro j hj N
  cases d with
  | zero => omega
  | succ d =>
    simpa only [total,r,Rankin.Harmonic.weight,dif_pos hj,prefixSize] using
      h.slot ⟨j,hj⟩ P y N
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMResponse
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
structure Carrier (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (f : X.V → Ambient K n → ℂ) : Prop where
  cont : ∀ y, Continuous (f y)
  cap : ∀ y, ∃ M : ℝ, 0 ≤ M ∧ ∀ a, ‖f y a‖ ≤ M
  law : ∀ R : Route K n V, Transport R f

variable {f : X.V → Ambient K n → ℂ}

lemma bounded_terminal {r : ℕ} {a : Ambient K n → ℂ} (hr : 0 < r) (hn : r ≤ n)
    (ha : Stage r a) {M : ℝ} (hb : ∀ g, ‖a g‖ ≤ M) (g : Ambient K n) :
    ‖terminal r a g‖ ≤ M := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    by_cases e : r = 1
    · subst r;rw [terminal_one];exact hb _
    let i := Cell.last.{u} hr hn
    have ht : idx i + 1 = r := Cell.last_spec.{u} hr hn
    have hi : 0 < idx i := by omega
    rw [←ht] at ha ⊢
    rw [terminal_step hi]
    apply ih _ (by omega) hi i.down.isLt.le (ha.lower hi)
    intro z
    let Q := (datum K).segment i (idx i)
    have he := flow_int (fund K n) Q (ha.stable.col ha.cont _) z
    refine le_trans (le_of_eq (congrArg Norm.norm he)) ?_
    have hl (v : Row K n) : ‖Q.θ v * a (Q.u v*z)‖ ≤ M := by
      have hq : ‖Q.θ v‖ = 1 := by
        change ‖((datum K).phase (C i v))⁻¹‖ = 1
        rw [norm_inv,show ‖(datum K).phase (C i v)‖ = 1 from (datum K).unit _,inv_one]
      rw [norm_mul,hq,one_mul]
      exact hb _
    simpa using norm_integral_le_of_norm_le_const (μ:=(fund K n).ν) (C:=M)
      (f:=fun v ↦ Q.θ v * a (Q.u v*z)) (Eventually.of_forall hl)

lemma carrier_wh (h : OnUnitarySpectrum X) : Carrier V (wh (X:=X)) := by
  refine ⟨fun y ↦ (wh_stage y).cont,?_,wh_transport⟩
  intro y
  obtain ⟨M,hM,hm⟩ := sample_cap h y
  exact ⟨M,hM,bounded_terminal X.positive le_rfl (sample_stage y) hm⟩

lemma left_proper (h : ∀ y, Continuous (f y)) (a : Ambient K n) :
    Proper (fun y g ↦ f y (a*g)) := by
  refine ⟨fun y ↦ ((h y).comp (continuous_const.mul continuous_id)).measurable,?_⟩
  intro y D hD
  have hc : Continuous (fun g ↦ f y (a*g)) := (h y).comp (continuous_const.mul continuous_id)
  obtain ⟨M,hM⟩ := hD.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max M 0,le_max_right _ _,fun g hg ↦ (hM g hg).trans (le_max_left _ _)⟩

lemma left_law {R : Route K n V} (h : Transport R f) (a : Ambient K n) :
    Transport R (fun y g ↦ f y (a*g)) := by
  intro P y g c v t
  simpa only [transform,pathValue,mul_assoc] using h P y (a*g) c v t

variable {m : ℕ} (B : Fin m → Arc K n V) (P : Fin m → Window V) (b : Ambient K n)
    (f : X.V → Ambient K n → ℂ) (y : X.V)

def spread (a : Ambient K n) (t : Fin m → V) :=
  blend B P b (fun y g ↦ f y (a*g)) y t

lemma spread_cont (hc : Continuous (f y)) :
    Continuous (fun p : Ambient K n × (Fin m → V) ↦ spread B P b f y p.1 p.2) := by
  let F := fun (p : Ambient K n × (Fin m → V)) u ↦ tensor P p.2 u * f y (p.1 * run B b p.2 u)
  have ht : Continuous (Function.uncurry F) :=
    ((tensor_cont P).comp (continuous_fst.snd.prodMk continuous_snd)).mul (hc.comp
      (continuous_fst.fst.mul ((run_cont B b).comp (continuous_fst.snd.prodMk continuous_snd))))
  apply continuous_iff_continuousOn_univ.mpr
  apply continuousOn_integral_of_compact_support (f:=F) (box_compact P) ht.continuousOn
  intro p u _ hu
  have hw : weight P u = 0 := Classical.byContradiction fun h ↦ hu (in_box h)
  simp [F,tensor,hw]
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
variable {m : ℕ} (B : Fin m → Arc K n V) (P : Fin m → Window V) (b : Ambient K n)
    {f : X.V → Ambient K n → ℂ} (y : X.V)

lemma Carrier.spread_bound (h : Carrier V f) :
    ∃ J : (Fin m → V) → ℝ, Integrable J ∧
       ∀ a t, ‖spread B P b f y a t‖ ≤ J t := by
  let A := Ambient K n × (Fin m → V)
  let F := fun (i : A) (x : X.V) g ↦ f x (i.1*g)
  have hs : Source B b F (fun i : A ↦ i.2) 1 := by
    refine ⟨fun i ↦ left_proper h.cont i.1,fun i j ↦ left_law (h.law _) i.1,
      fun _ ↦ zero_le_one,?_⟩
    intro z D hD
    obtain ⟨M,hM,hm⟩ := h.cap z
    exact ⟨M,hM,fun i u _ ↦ by simpa only [Pi.one_apply,mul_one] using hm (i.1*run B b i.2 u)⟩
  let N := Module.finrank ℝ V + 1
  obtain ⟨C,hC,hc⟩ := hs.rapid P y N
  refine ⟨_,(integrable_size (n:=m) N (Nat.lt_succ_self _)).const_mul C,?_⟩
  intro a t
  rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (Rankin.Harmonic.size_pos _) _),mul_comm]
  simpa only [Pi.one_apply,mul_one] using hc (a,t)

lemma Carrier.spread_fixed (h : Carrier V f) (a : Ambient K n) :
    Continuous (spread B P b f y a) := by
  have H := (spread_cont B P b f y (h.cont y)).comp
    (show Continuous (fun t : Fin m → V ↦ (a,t)) from continuous_const.prodMk continuous_id)
  exact H

lemma Carrier.spread_int (h : Carrier V f) (a : Ambient K n) :
    Integrable (spread B P b f y a) := by
  obtain ⟨J,hJ,hj⟩ := h.spread_bound B P b y
  exact hJ.mono' (h.spread_fixed B P b y a).aestronglyMeasurable (Eventually.of_forall (hj a))

def response (f : X.V → Ambient K n → ℂ) (y : X.V) (a : Ambient K n) :=
  ∫ t, spread B P b f y a t

lemma Carrier.response_cont (h : Carrier V f) : Continuous (response B P b f y) := by
  obtain ⟨J,hJ,hj⟩ := h.spread_bound B P b y
  have hc (t : Fin m → V) : Continuous (fun a ↦ spread B P b f y a t) := by
    have H := (spread_cont B P b f y (h.cont y)).comp
      (show Continuous (fun a : Ambient K n ↦ (a,t)) from continuous_id.prodMk continuous_const)
    exact H
  have H := continuous_of_dominated (F:=spread B P b f y) (bound:=J)
    (fun a ↦ (h.spread_fixed B P b y a).aestronglyMeasurable)
    (fun a ↦ Eventually.of_forall (hj a)) hJ (Eventually.of_forall hc)
  exact H
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
variable {m : ℕ}

lemma integral_plug_outer (j : Fin (m+1)) {F : (Fin (m+1) → V) → ℂ} (h : Integrable F) :
    (∀ᵐ u : Fin m → V, Integrable (fun x ↦ F (plug j x u))) ∧
    (∫ t, F t) = ∫ x, ∫ u : Fin m → V, F (plug j x u) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) ↦ V) j).symm
  have he : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ ↦ V) j).symm _
  have hp : Integrable (F ∘ e) (volume.prod volume) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr h
  exact ⟨hp.prod_left_ae,(he.integral_comp' F).symm.trans (integral_prod _ hp)⟩

def modulate (w x : V) : ℂ := (Real.fourierChar ⟪x,w⟫ : ℂ)

lemma mod_cont (w : V) : Continuous (modulate w) :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_id.inner continuous_const))

lemma mod_unit (w x : V) : ‖modulate w x‖ = 1 := Circle.norm_coe _

lemma invert_at {F : V → ℂ} (hc : Continuous F) (hp : HasCompactSupport F)
    (w : V) (hi : Integrable (fun x ↦ modulate w x * 𝓕 F x)) :
    (∫ x, modulate w x * 𝓕 F x) = F w := by
  have hf := hc.integrable_of_hasCompactSupport (μ:=volume) hp
  have hh : Integrable (𝓕 F) := by
    have he : (𝓕 F) = fun x ↦ conj (modulate w x) * (modulate w x * 𝓕 F x) := by
      ext x : 1
      rw [←mul_assoc,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,mod_unit];simp
    rw [he]
    have hb := ((Complex.continuous_conj.comp (mod_cont w)).aestronglyMeasurable.mul
      hi.aestronglyMeasurable)
    exact hi.mono hb (Eventually.of_forall fun x ↦ by rw [norm_mul,Complex.norm_conj,mod_unit,one_mul])
  simpa only [Real.fourierIntegralInv_eq,Circle.smul_def,smul_eq_mul,modulate] using
    congrFun (hc.fourier_inversion hf hh) w

variable (B : Fin (m+1) → Arc K n V) (P : Fin (m+1) → Window V) (b : Ambient K n)

lemma run_last (x y : V) (t u : Fin m → V) :
    run B b (plug (Fin.last m) x t) (plug (Fin.last m) y u) =
      (B (Fin.last m)).atPoint x y * run (B ∘ Fin.castSucc) b t u := by
  let j := Fin.last m
  have h (k : ℕ) (hk : k ≤ m) :
      chain B b (plug j x t) (plug j y u) k = chain (B ∘ Fin.castSucc) b t u k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let i : Fin m := ⟨k,hk⟩
      have he : j.succAbove i = i.castSucc := by rw [Fin.succAbove_last]
      have h₁ : plug j x t i.castSucc = t i := by rw [←he,plug_other]
      have h₂ : plug j y u i.castSucc = u i := by rw [←he,plug_other]
      rw [chain,chain,dif_pos (by omega),dif_pos (show k < m from hk),ih (by omega)]
      exact congrArg (· * chain (B ∘ Fin.castSucc) b t u k)
        (congrArg₂ (B i.castSucc).atPoint h₁ h₂)
  change chain B b (plug j x t) (plug j y u) (m+1) = _
  rw [chain,dif_pos (by omega),h m le_rfl]
  change (B j).atPoint (plug j x t j) (plug j y u j) * _ = _
  rw [plug_same,plug_same]
  rfl

lemma tensor_last (x y : V) (t u : Fin m → V) :
    tensor P (plug (Fin.last m) x t) (plug (Fin.last m) y u) =
      tensor (P ∘ Fin.castSucc) t u * (kernel x y * (P (Fin.last m)).f y) := by
  rw [tensor_plug,plug_same]
  have h : plug (Fin.last m) x t ∘ (Fin.last m).succAbove = t := funext (plug_other _ _ _)
  rw [h,Fin.succAbove_last]
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
variable {m : ℕ} (B : Fin (m+1) → Arc K n V) (P : Fin (m+1) → Window V) (b : Ambient K n)
    {f : X.V → Ambient K n → ℂ} (y : X.V) (a : Ambient K n) (z w : V)

def evalLast (L : Arc K n V) (g : Ambient K n) (v : V) := g * archPart K n (L.R.k v)

def cut (f : X.V → Ambient K n → ℂ) (y : X.V) (a : Ambient K n) (z : V) :=
  ∫ t, modulate z (t (Fin.last m)) * spread B P b f y a t

def Signal (L : Arc K n V) (f : X.V → Ambient K n → ℂ) (y : X.V) (a : Ambient K n)
    (z w : V) := ∀ (t : V) (g : Ambient K n), modulate z t * f y (a * (L.C t * g)) =
      modulate w t * f y (a*g)

def finalKernel (f : X.V → Ambient K n → ℂ) (y : X.V) (a : Ambient K n)
    (t : Fin m → V) (u : V) :=
  (P (Fin.last m)).f u * spread (B ∘ Fin.castSucc) (P ∘ Fin.castSucc) b f y
    (evalLast (B (Fin.last m)) a u) t

lemma finalKernel_cap (h : Carrier V f) (t : Fin m → V) :
    Continuous (finalKernel B P b f y a t) ∧ HasCompactSupport (finalKernel B P b f y a t) := by
  have hc : Continuous (evalLast (B (Fin.last m)) a) := continuous_const.mul (route _)
  refine ⟨?_,(P (Fin.last m)).compact.mul_right⟩
  have hs := (spread_cont (B ∘ Fin.castSucc) (P ∘ Fin.castSucc) b f y (h.cont y)).comp
    (show Continuous (fun u ↦ (evalLast (B (Fin.last m)) a u,t)) from hc.prodMk continuous_const)
  exact (P (Fin.last m)).smooth.continuous.mul hs

lemma spread_signal (h : Carrier V f) (hs : Signal (B (Fin.last m)) f y a z w)
    (t : Fin m → V) (x : V) :
    modulate z x * spread B P b f y a (plug (Fin.last m) x t) =
      modulate w x * 𝓕 (finalKernel B P b f y a t) x := by
  have hi := blend_integ B P b _ y (left_proper h.cont a) (plug (Fin.last m) x t)
  rw [spread,blend,(integral_plug_outer (Fin.last m) hi).2,Real.fourierIntegral_eq]
  simp only [Circle.smul_def,smul_eq_mul,←integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun u ↦ ?_
  simp only [finalKernel,spread,blend,←integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun v ↦ ?_
  simp only [tensor_last,run_last,Arc.atPoint,evalLast,kernel,mul_assoc]
  let g := archPart K n ((B (Fin.last m)).R.k u) *
    run (B ∘ Fin.castSucc) b t v
  have he := hs x g
  dsimp only [g] at he
  rw [mul_left_comm (modulate z x), mul_left_comm (modulate z x), mul_left_comm (modulate z x),he]
  ring

lemma Carrier.cut_int (h : Carrier V f) :
    Integrable (fun t ↦ modulate z (t (Fin.last m)) * spread B P b f y a t) := by
  have hm : Continuous (fun t ↦ modulate z (t (Fin.last m)) * spread B P b f y a t) :=
    ((mod_cont z).comp (continuous_apply _)).mul (h.spread_fixed _ _ _ _ _)
  exact (h.spread_int _ _ _ y a).mono hm.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ by rw [norm_mul,mod_unit,one_mul])

theorem Carrier.invert (h : Carrier V f) (hs : Signal (B (Fin.last m)) f y a z w) :
    cut B P b f y a z = (P (Fin.last m)).f w *
      response (B ∘ Fin.castSucc) (P ∘ Fin.castSucc) b f y (evalLast (B (Fin.last m)) a w) := by
  let j := Fin.last m
  have hi := h.cut_int B P b y a z
  rw [cut,(integral_plug j hi).2,response,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(integral_plug_outer j hi).1] with t ht
  have he (x : V) := spread_signal B P b y a z w h hs t x
  simp only [plug_same,j,he] at ht ⊢
  have hc := finalKernel_cap B P b y a h t
  exact invert_at hc.1 hc.2 w ht

theorem Carrier.invert_raw (h : Carrier V f) (hs : Signal (B (Fin.last m)) f y a 0 w) :
    response B P b f y a = (P (Fin.last m)).f w *
      response (B ∘ Fin.castSucc) (P ∘ Fin.castSucc) b f y (evalLast (B (Fin.last m)) a w) := by
  simpa [cut,response,modulate] using h.invert B P b y a 0 w hs

lemma response_zero (B : Fin 0 → Arc K n V) (P : Fin 0 → Window V) :
    response B P b f y a = f y (a*b) := by
  have he : (volume : Measure (Fin 0 → V)).real Set.univ = 1 := by
    simp [Measure.real,volume_pi,Measure.pi_univ]
  simp [response,spread,blend,run,chain,tensor,wave,weight,he]

lemma Carrier.cut_cont (h : Carrier V f) :
    Continuous (fun p : Ambient K n × V ↦ cut B P b f y p.1 p.2) := by
  obtain ⟨J,hJ,hj⟩ := h.spread_bound B P b y
  let F := fun p : Ambient K n × V ↦ fun t : Fin (m+1) → V ↦
    modulate p.2 (t (Fin.last m)) * spread B P b f y p.1 t
  have hc (t : Fin (m+1) → V) : Continuous (fun p ↦ F p t) := by
    have H := (spread_cont B P b f y (h.cont y)).comp
      (show Continuous (fun p : Ambient K n × V ↦ (p.1,t)) from continuous_fst.prodMk continuous_const)
    exact (continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_const.inner continuous_snd))).mul H
  have H := continuous_of_dominated (F:=F) (bound:=J)
    (fun p ↦ (h.cut_int B P b y p.1 p.2).aestronglyMeasurable)
    (fun p ↦ Eventually.of_forall fun t ↦ by
      dsimp only [F]
      rw [norm_mul,mod_unit,one_mul]
      exact hj p.1 t) hJ (Eventually.of_forall hc)
  exact H
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end
