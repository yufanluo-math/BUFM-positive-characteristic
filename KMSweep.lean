import CoreBatch19304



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

variable {r d : ℕ} (B : Fin r → Arc K n V) (P : Fin r → Window V) (b : Ambient K n)
    {f : X.V → Ambient K n → ℂ} (y : X.V)

lemma response_symmetry (a c : Ambient K n) (s t : ℂ) (g : Ambient K n)
    (he : ∀ z, s * f y (a*z) = t * f y (c*z)) :
    s * response B P b f y (a*g) = t * response B P b f y (c*g) := by
  unfold response spread blend
  simp only [←integral_const_mul]
  exact integral_congr_ae <| Eventually.of_forall fun i ↦ integral_congr_ae <|
    Eventually.of_forall fun u ↦ by
      dsimp only
      rw [mul_assoc a,mul_assoc c,mul_left_comm s,he,mul_left_comm t]

lemma response_right (g k : Ambient K n)
    (he : ∀ t u, f y (g*k*run B b t u) = f y (g*run B b t u)) :
    response B P b f y (g*k) = response B P b f y g := by
  simp only [response,spread,blend,he]

section FlowSwitch
variable {I : Type u} (Q : (datum K).Flow I (Ambient K n))
    (e : I ≃ Ix.{u} d) (D : Cell K d)

def pivotFlow (z : Row K d) := Q.u (z ∘ e)
def phaseFlow (z : Row K d) := Q.θ (z ∘ e)
lemma pivotFlow_cont : Continuous (pivotFlow Q e) :=
  Q.cont.comp (continuous_pi (fun i ↦ continuous_apply (e i)))
lemma phaseFlow_cont : Continuous (phaseFlow Q e) :=
  Q.cθ.comp (continuous_pi (fun i ↦ continuous_apply (e i)))

lemma sweep_int {a : Ambient K n → ℂ} (ha : Q.Allowed a) (g : Ambient K n) :
    Q.apply a g = ∫ z, phaseFlow Q e z * a (pivotFlow Q e z*g) ∂D.ν := by
  let r (z : I → Adeles K) := a (Q.u z*g) * Q.θ z
  have hr : Continuous r := (ha.1.comp (Q.cont.mul continuous_const)).mul Q.cθ
  let p (z : Row K d) := z ∘ e
  have hp : Continuous p := continuous_pi (fun i ↦ continuous_apply (e i))
  have ht : (datum K).Periodic (r ∘ p) := fun t z ↦ ha.period g (t ∘ e) (p z)
  have he := (ha.period g).change hr p hp e.injective.surjective_comp_right
    (fun _ _ ↦ rfl) (fun t ↦ ⟨t ∘ e,rfl⟩)
  exact (he.symm.trans (D.avg ht (hr.comp hp)).symm).trans
    (integral_congr_ae <| Eventually.of_forall fun z ↦ mul_comm _ _)

private lemma prob_sfin {A : Type u} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] : SFinite μ := inferInstance

local instance (priority := 4500) : SFinite D.ν := prob_sfin _

set_option maxHeartbeats 1800000 in
lemma sweep_inner_int (hf : Carrier V f) (g : Ambient K n) (t : Fin r → V) :
    Integrable (Function.uncurry (fun z u ↦ phaseFlow Q e z *
      (tensor P t u * f y (pivotFlow Q e z*g*run B b t u)))) (D.ν.prod volume) := by
  let F := fun z u ↦ phaseFlow Q e z * (tensor P t u * f y (pivotFlow Q e z*g*run B b t u))
  obtain ⟨M,hM,hm⟩ := hf.cap y
  have ht : Continuous (tensor P t) := tensor_fixed P t
  have hr : Continuous (run B b t) := (run_cont B b).comp (continuous_const.prodMk continuous_id)
  have ha' : Continuous (Function.uncurry F) :=
    ((phaseFlow_cont Q e).comp continuous_fst).mul ((ht.comp continuous_snd).mul
      ((hf.cont y).comp ((((pivotFlow_cont Q e).comp continuous_fst).mul continuous_const).mul
        (hr.comp continuous_snd))))
  have hi : Integrable (Function.uncurry F) (D.ν.prod volume) := by
    refine ((D.finite_integral (phaseFlow_cont Q e).norm).mul_prod
      (((ht.integrable_of_hasCompactSupport (tensor_cap P t)).norm).mul_const M)).mono'
      ha'.aestronglyMeasurable ?_
    filter_upwards with z
    dsimp only [Function.uncurry,F]
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hm _) (norm_nonneg _)) (norm_nonneg _)
  exact hi

lemma sweep_inner (hf : Carrier V f) (ha : Q.Allowed (f y))
    (g : Ambient K n) (t : Fin r → V) :
    spread B P b (fun y ↦ Q.apply (f y)) y g t =
      ∫ z, phaseFlow Q e z * spread B P b f y (pivotFlow Q e z*g) t ∂D.ν := by
  let F := fun z u ↦ phaseFlow Q e z * (tensor P t u * f y (pivotFlow Q e z*g*run B b t u))
  have hi := sweep_inner_int B P b y Q e D hf g t
  have he := integral_integral_swap (f:=F) hi
  simp only [F,integral_const_mul] at he
  rw [spread,blend]
  change _ = ∫ z, phaseFlow Q e z * (∫ u, tensor P t u * f y (pivotFlow Q e z*g*run B b t u)) ∂D.ν
  rw [he]
  exact integral_congr_ae <| Eventually.of_forall fun u ↦ by
    dsimp only
    rw [sweep_int Q e D ha,←integral_const_mul]
    exact integral_congr_ae <| Eventually.of_forall fun z ↦ by
      dsimp only
      rw [mul_assoc (pivotFlow Q e z),mul_left_comm]
end FlowSwitch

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

variable {r d : ℕ} (B : Fin r → Arc K n V) (P : Fin r → Window V) (b : Ambient K n)
    {f : X.V → Ambient K n → ℂ} (y : X.V)
    {I : Type u} (Q : (datum K).Flow I (Ambient K n)) (e : I ≃ Ix.{u} d) (D : Cell K d)

private lemma sweep_prod {A : Type u} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [SecondCountableTopology A] (μ : Measure A)
    {G : Type u} [TopologicalSpace G] (a : A → G) (c : A → ℂ) (F : G → (Fin r → V) → ℂ)
    (ha : Continuous a) (hc : Continuous c) (hi : Integrable (fun z ↦ ‖c z‖) μ)
    (hf : Continuous (Function.uncurry F)) (hb : ∃ J : (Fin r → V) → ℝ,
    Integrable J ∧ ∀ x t, ‖F x t‖ ≤ J t) :
    Integrable (Function.uncurry (fun z t ↦ c z * F (a z) t)) (μ.prod volume) := by
  obtain ⟨J,hJ,hj⟩ := hb
  have ht : Continuous (fun p : A × (Fin r → V) ↦ c p.1 * F (a p.1) p.2) :=
    (hc.comp continuous_fst).mul (hf.comp ((ha.comp continuous_fst).prodMk continuous_snd))
  refine (hi.mul_prod hJ).mono' ht.aestronglyMeasurable ?_
  filter_upwards with z
  dsimp only [Function.uncurry]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hj _ _) (norm_nonneg _)

lemma sweep_outer_int (hf : Carrier V f) (g : Ambient K n) :
    Integrable (Function.uncurry (fun z t ↦ phaseFlow Q e z * spread B P b f y (pivotFlow Q e z*g) t))
      (D.ν.prod volume) := by
  exact sweep_prod D.ν (fun z ↦ pivotFlow Q e z*g) (phaseFlow Q e) (spread B P b f y)
    ((pivotFlow_cont Q e).mul continuous_const) (phaseFlow_cont Q e)
    (D.finite_integral (phaseFlow_cont Q e).norm) (spread_cont B P b f y (hf.cont y))
    (hf.spread_bound B P b y)

lemma sweep_allowed (hf : Carrier V f) (ha : Q.Allowed (f y)) :
    Q.Allowed (response B P b f y) := by
  refine ⟨hf.response_cont B P b y,?_⟩
  intro t g
  simpa only [one_mul] using response_symmetry B P b y (Q.u ((datum K).embedded t)) 1 1 1 g
    (fun z ↦ by rw [one_mul,one_mul,one_mul,ha.2 _ _])

lemma sweep [Fintype I] (hf : Carrier V f) (ha : Q.Allowed (f y)) :
    response B P b (fun y ↦ Q.apply (f y)) y = Q.apply (response B P b f y) := by
  let d := Fintype.card I
  let e : I ≃ Ix.{u} d := (Fintype.equivFin I).trans Equiv.ulift.symm
  let D := fund K d
  funext g
  have he := integral_integral_swap (f:=fun z t ↦ phaseFlow Q e z * spread B P b f y (pivotFlow Q e z*g) t)
    (sweep_outer_int B P b y Q e D hf g)
  simp only [integral_const_mul] at he
  rw [sweep_int Q e D (sweep_allowed B P b y Q hf ha)]
  simp only [response,sweep_inner B P b y Q e D hf ha]
  exact he.symm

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

variable {r i : ℕ} (B : Fin r → Arc K n V) (P : Fin r → Window V) (b : Ambient K n)
    {f : X.V → Ambient K n → ℂ} (y : X.V)

theorem Carrier.stage (hf : Carrier V f) (h : Stage i (f y)) : Stage i (response B P b f y) := by
  refine ⟨hf.response_cont B P b y,?_,?_,?_⟩
  · intro a ha g
    simpa only [one_mul] using response_symmetry B P b y ((datum K).rational a) 1 1 1 g
      (fun z ↦ by rw [one_mul,one_mul,one_mul,h.stable _ ha])
  · intro s hs hi
    rw [←sweep B P b y _ hf (h.stable.cut h.cont hi.le)]
    funext g
    simp only [response,spread,blend,h.cusp s hs hi,Pi.zero_apply,mul_zero,integral_zero]
  intro g c d hc hd he
  exact response_symmetry B P b y c d _ _ g (fun z ↦ h.coarse z hc hd he)

lemma Carrier.down (hf : Carrier V f) {j : Ix.{u} n} (h : ∀ y, Stage (idx j+1) (f y))
    (hj : 0 < idx j) : Carrier V (fun y ↦ Ascent.down j (f y)) := by
  refine ⟨fun y ↦ ((h y).lower hj).cont,?_,fun R ↦
    (hf.law R).project ((datum K).segment j (idx j)) (fun y ↦ (h y).stable.col (h y).cont _)⟩
  intro y
  obtain ⟨M,hM,hm⟩ := hf.cap y
  refine ⟨M,hM,fun g ↦ ?_⟩
  let Q := (datum K).segment j (idx j)
  have he := flow_int (fund K n) Q ((h y).stable.col (h y).cont _) g
  refine le_trans (le_of_eq (congrArg Norm.norm he)) ?_
  have hl (v : Row K n) : ‖Q.θ v * f y (Q.u v*g)‖ ≤ M := by
    have hq : ‖Q.θ v‖ = 1 := by
      change ‖((datum K).phase (C j v))⁻¹‖ = 1
      rw [norm_inv,show ‖(datum K).phase (C j v)‖ = 1 from (datum K).unit _,inv_one]
    rw [norm_mul,hq,one_mul]
    exact hm _
  simpa using norm_integral_le_of_norm_le_const (μ:=(fund K n).ν) (C:=M)
    (f:=fun v ↦ Q.θ v * f y (Q.u v*g)) (Eventually.of_forall hl)

theorem Carrier.terminal (hf : Carrier V f) (hi : 0 < i) (hn : i ≤ n) (h : ∀ z, Stage i (f z)) :
    response B P b (fun z ↦ Ascent.terminal i (f z)) y = Ascent.terminal i (response B P b f y) := by
  induction i using Nat.strong_induction_on generalizing f with
  | h i ih =>
    by_cases e : i = 1
    · subst i;simp only [terminal_one]
    let j := Cell.last.{u} hi hn
    have ht : idx j+1 = i := Cell.last_spec.{u} hi hn
    have hj : 0 < idx j := by omega
    rw [←ht] at h ⊢
    simp only [terminal_step hj]
    rw [ih _ (by omega) (hf.down h hj) hj j.down.isLt.le (fun z ↦ (h z).lower hj)]
    exact congrArg (Ascent.terminal (idx j)) (sweep B P b y _ hf ((h y).stable.col (h y).cont _))

end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

