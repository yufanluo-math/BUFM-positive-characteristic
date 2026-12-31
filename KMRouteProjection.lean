import CoreBatch19253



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
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (R : Route K n V)

abbrev Flow (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  (datum K).Flow (Ix.{u} n) (Ambient K n)

variable (F : Cell K n) (Q : Flow K n)

private lemma prob_sf {A : Type u} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] : SFinite μ := inferInstance

private lemma haar_sf {A : Type u} [AddCommGroup A] [TopologicalSpace A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [IsTopologicalAddGroup A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [μ.IsAddHaarMeasure] : SFinite μ := inferInstance

local instance (priority := 4500) : SFinite F.ν := prob_sf _
local instance (priority := 4500) : SFinite F.μ := haar_sf _

lemma flow_int {f : Ambient K n → ℂ} (h : Q.Allowed f) (g : Ambient K n) :
    Q.apply f g = ∫ z, Q.θ z * f (Q.u z * g) ∂F.ν := by
  have hp : (datum K).Periodic (fun z ↦ f (Q.u z * g) * Q.θ z) := by
    intro t z
    dsimp only
    rw [Q.add,mul_assoc,h.2,Q.mult,Q.trivial,one_mul]
  exact (F.avg hp ((h.1.comp (Q.cont.mul continuous_const)).mul Q.cθ)).symm.trans
    (integral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _))

lemma flow_integrable (P : Window V) (f : X.V → Ambient K n → ℂ) (y : X.V) (hf : Continuous (f y))
    (g c : Ambient K n) (t : V) :
    Integrable (fun p : V × Row K n ↦ Q.θ p.2 *
      (kernel t p.1 * (P.f p.1 * pathValue R f y (Q.u p.2*g) c p.1))) (volume.prod F.ν) := by
  let B := fun p : V × Row K n ↦ Q.θ p.2 *
      (kernel t p.1 * (P.f p.1 * pathValue R f y (Q.u p.2*g) c p.1))
  have ha : Continuous (fun x ↦ archPart K n (R.k x)) :=
    (split K n).symm.continuous.comp ((route_continuous R).prodMk continuous_const)
  have hB : Continuous B := (Q.cθ.comp continuous_snd).mul (((kernel_continuous t).comp
    continuous_fst).mul ((P.smooth.continuous.comp continuous_fst).mul (hf.comp
      ((((Q.cont.comp continuous_snd).mul continuous_const).mul (ha.comp continuous_fst)).mul
        continuous_const))))
  have hs : Function.support B ⊆ tsupport P.f ×ˢ Set.univ := by
    rintro ⟨x,z⟩ h
    refine ⟨subset_tsupport P.f (show x ∈ Function.support P.f from ?_), Set.mem_univ _⟩
    rintro (hx : P.f x = 0)
    exact h (by simp [B,hx])
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  unfold IntegrableOn
  haveI hsf : SFinite F.ν := inferInstance
  rw [←Measure.restrict_prod_eq_prod_univ (μ:=volume) (ν:=F.ν),Cell.ν,Measure.prod_restrict]
  exact (hB.continuousOn.integrableOn_compact (P.compact.prod F.compact)).mono_set
    (Set.prod_mono le_rfl subset_closure)

lemma translate_transform (P : Window V) (f : X.V → Ambient K n → ℂ) (y : X.V)
    (hf : Continuous (f y)) (g c : Ambient K n) (t : V) :
    Integrable (fun z ↦ Q.θ z * transform R P f y (Q.u z*g) c t) F.ν := by
  have h := (flow_integrable R F Q P f y hf g c t).integral_prod_right
  simp only [integral_const_mul] at h
  simpa only [transform_eq] using h

lemma flow_transform {f : X.V → Ambient K n → ℂ} (h : ∀ y, Q.Allowed (f y))
    (P : Window V) (y : X.V) (g c : Ambient K n) (t : V) :
    transform R P (fun y ↦ Q.apply (f y)) y g c t =
      ∫ z, Q.θ z * transform R P f y (Q.u z*g) c t ∂F.ν := by
  have H := integral_integral_swap (f:=fun x z ↦ Q.θ z *
    (kernel t x * (P.f x * pathValue R f y (Q.u z*g) c x)))
    (flow_integrable R F Q P f y (h y).1 g c t)
  simp only [integral_const_mul] at H
  simp only [transform_eq]
  rw [←H]
  apply integral_congr_ae
  exact Eventually.of_forall fun x ↦ by
    simp only [pathValue,flow_int F Q (h y),←integral_const_mul,mul_assoc]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring)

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
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {R : Route K n V}

theorem Transport.project {f : X.V → Ambient K n → ℂ} (h : Transport R f) (Q : Flow K n)
    (ha : ∀ y, Q.Allowed (f y)) : Transport R (fun y ↦ Q.apply (f y)) := by
  intro P y g c v t
  let F := fund K n
  simp only [flow_transform R F Q ha]
  let a := (2*Real.pi*Complex.I:ℂ) * (⟪t,v⟫:ℂ)
  let T := fun P y z ↦ transform R P f y (Q.u z*g) c t
  have hi (P : Window V) (y : X.V) := translate_transform R F Q P f y (ha y).1 g c t
  have he := integral_series (B:=entry c) (hi (P.slope v) y)
    (fun i j ↦ hi (P.factor R i v) (diffOp X (base K n j) y))
  rw [←he,←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    dsimp only
    rw [mul_left_comm _ (Q.θ z), h]
    simp only [mul_add,Finset.mul_sum,mul_left_comm (Q.θ z) (entry c _ _)])

theorem Transport.descend {m : ℕ} {f : X.V → Ambient K n → ℂ}
    (h : Transport R f) (hm : 0 < m) (hn : m ≤ n) (hf : ∀ y, Stage m (f y)) :
    Transport R (fun y ↦ terminal m (f y)) := by
  induction m using Nat.strong_induction_on generalizing f with
  | h m ih =>
    by_cases e : m=1
    · subst m;simpa only [terminal_one]
    let i := Cell.last.{u} hm hn
    have ht : idx i + 1 = m := Cell.last_spec.{u} hm hn
    have hi : 0 < idx i := by omega
    rw [←ht] at hf ⊢
    simp only [terminal_step hi]
    have h' : Transport R (fun y ↦ down i (f y)) :=
      h.project ((datum K).segment i (idx i)) fun y ↦ (hf y).stable.col (hf y).cont _
    exact ih _ (by omega) h' hi i.down.isLt.le (fun y ↦ (hf y).lower hi)

theorem wh_transport (R : Route K n V) : Transport R (wh (X:=X)) :=
  (sample_transport R).descend X.positive le_rfl sample_stage

end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

