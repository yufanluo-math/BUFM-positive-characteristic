import CoreBatch19249
import TUnfiltered
import CoreBatch19183
import TCorrect
import CoreBatch19240
import CoreBatch19225
import Mathlib.RingTheory.Norm.Transitivity
import CoreBatch10687
import CoreBatch19271


-- TMovingAt
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental BUFM.Periods.FilteredDescent BUFM.Periods.Specializations
attribute [local instance] perAlg cpBase wint aint
set_option maxRecDepth 8400
set_option maxHeartbeats 6200000
variable [IsDomain B.R]

open BUFM.Periods.Weil.RationalDescent.Trivialization
namespace At
variable (T : At P W)

include T in
theorem onto_theta : Function.Surjective W.θ := by
  intro x
  obtain ⟨n,w,hw⟩ := BUFM.Periods.Specializations.Ray.disk_smaller (image (p:=p)) (small_p p) x
  let u : W.O := ⟨_,T.integral (input p w)⟩
  have hp : (p:(standardCp p).C)≠0 := by
    rw [←map_natCast (algebraMap ℚ_[p] (standardCp p).C)]
    exact (map_ne_zero_iff _ (algebraMap ℚ_[p] (standardCp p).C).injective).mpr
      (Nat.cast_ne_zero.mpr (NeZero.ne _))
  refine ⟨algebraMap ℚ_[p] W.O (((p:ℚ_[p])^n)⁻¹)*u,?_⟩
  rw [map_mul,W.θ.commutes,map_inv₀,map_pow,map_natCast,show W.θ u=theta p w from T.residue w,
    hw,inv_mul_cancel_left₀ (pow_ne_zero n hp)]

include T in
theorem weight_zero {x : W.O} (hx : T.ray.E x) :
    ∃ z : B.R, D.φ z=z ∧ inField P z=W.t⁻¹*x.val := by
  obtain ⟨u,hu,he⟩ := hx
  let z := T.t⁻¹.val*u
  have hz : T.t.val*z=u := by unfold z;rw [←mul_assoc,Units.mul_inv,one_mul]
  have hp : (p:B.R) ≠ 0 := by
    rw [←map_natCast (algebraMap ℚ_[p] B.R)]
    exact (map_ne_zero_iff _ (algebraMap ℚ_[p] B.R).injective).mpr
      (Nat.cast_ne_zero.mpr (NeZero.ne _))
  refine ⟨z,?_,?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero hp T.t.ne_zero)
    rw [←T.eigen,←map_mul,hz,hu,T.eigen,mul_assoc,hz]
  apply mul_left_cancel₀ W.nz
  rw [mul_inv_cancel_left₀ W.nz,←T.tate,←map_mul,hz,he]

theorem moving {j : M →ₐ[ℚ_[p]] ULift.{u} B.R} [Algebra M P.Y]
    (i : letI := (C.comp j.toRingHom).toAlgebra; rawRing.{u} B →ₐ[M] P.Y)
    (hi : ∀ x, i x = P.j x)
    (ha : BUFM.Periods.Specializations.Ray.Alternative.{0,0,u,0} T.ray) :
    letI := (C.comp j.toRingHom).toAlgebra
    Moving ((-Monodromy.derivation ℚ_[p] (ULift.{u} B.R))) (copyOp.{u} (Change.frobenius D))
      i W.O.toSubring W.t T.ray := by
  letI := (C.comp j.toRingHom).toAlgebra
  refine ⟨leibniz,fun c ↦ ?_,rfl,T.onto_theta,T.divides,?_,@ha⟩
  · rw [hi]
    rfl
  intro x hx
  obtain ⟨z,hz,he⟩ := T.weight_zero hx
  refine ⟨inc B z,by rw [phi_inc,hz],?_,(hi _).trans he⟩
  change -derivative (C (ULift.up z : ULift.{u} B.R))=0
  rw [derivative_C,neg_zero]


end At
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- TTransfer
section







set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental BUFM.Periods.FilteredDescent
attribute [local instance] perAlg cpBase wint aint
set_option maxRecDepth 8400
variable [FiniteDimensional ℚ_[p] M]
    {M₀ : Type u} [Field M₀] [Algebra ℚ_[p] M₀] {b : M →ₐ[ℚ_[p]] RootA}
    {e : M₀ →ₐ[ℚ_[p]] M}

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open FilteredTest FilteredTest.Operators
open scoped TensorProduct
attribute [local instance] Canonical.restricted Canonical.tower
variable [FiniteDimensional ℚ_[p] M₀] [IsDomain B.R]
set_option maxHeartbeats 6500000

open AtCoefficient.PrimitiveDescent
theorem adjacent_transfer
    (T : At P W) (hr : basicRatios P) (ht : ∀ g, D.φ (D.c g) = (p:B.R)*D.c g)
    (ha : BUFM.Periods.Specializations.Ray.Alternative.{0,0,u,0} T.ray)
    (b : M →ₐ[ℚ_[p]] RootA) (e : M₀ →ₐ[ℚ_[p]] M) (σ : M₀ ≃ₐ[ℚ_[p]] M₀)
    (he : ∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x = y)
    (j : M₀ →ₐ[ℚ_[p]] ULift.{u} B.R)
    (hσ : ∀ x, copyOp (Change.frobenius D) (C (j x)) = C (j (σ x))) :
    letI := e.toRingHom.toAlgebra
    letI := (C.comp j.toRingHom).toAlgebra
    ∀ [Algebra M₀ P.Y] (i : rawRing.{u} B →ₐ[M₀] P.Y) (l : M →ₐ[M₀] P.Y),
      (∀ a, i a = P.j a) → (∀ y, l y = P.ι (b y)) →
      Transfer (Shared.compatibility j σ hσ) i l W.t W.O.toSubring
        (AtCoefficient.PrimitiveDescent.degree p) (p:M₀) := by
  letI := e.toRingHom.toAlgebra
  letI := (C.comp j.toRingHom).toAlgebra
  intro _ i l hi hl
  haveI : IsDomain (rawRing.{u} B) := P.inclusion.isDomain P.j
  haveI : CharZero M₀ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] M₀).injective
  have hi' : Function.Injective i := by
    intro x y h
    apply P.inclusion
    rwa [←hi,←hi]
  have hl' (a) : l a ∈ W.O := by rw [hl];exact algebraic_integral W _
  have hk (a : M₀) : algebraMap M₀ P.Y a ∈ W.O := by rw [←l.commutes];exact hl' _
  have hr' := fixed_ratio (b:=b) hr (show ∀ y, b y ∈ maximalUnramified p ↔
    ∃ x, algebraMap M₀ M x = y from he) i l hi hl
  have hg := twists T ht i l b hi hl
  have hs := T.lines hσ i hi hk
  obtain ⟨w,hw',hφ⟩ := period_eigen T i hi
  have hne : (p:M₀) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hne' : (p:M₀) ≠ 1 := by exact_mod_cast (Fact.out : p.Prime).ne_one
  have hm := T.moving (j:=j) i hi ha
  have hs' := T.sharper hσ i hi hk
  intro V _ _ _ ψ A f o hg' hb g hg₀ hb₀ hadj hc _
  have hgen := hc.generates hg hi' W.nz W.positive (At.nonunit W) hw' hl' hr'
    hg₀ hφ hne hne' hs hs' At.leibniz o.nil hb₀
  have hf := (descent_from_inequalities T hr ht b e σ he j hσ i l hi hl ψ A f o.nil
    hg'.decreasing hg'.first hg'.last (fun U ↦ hb.2.choose_spec.2 U le_top)).1
  exact hm.transfer hl' W.nz W.positive hg' hg₀ hadj hf hgen hc


end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- IAgreement
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 8400
variable [IsDomain B.R] [FiniteDimensional ℚ_[p] M]

open BUFM.Periods.FilteredDescent
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open Shared.LocalScalars
namespace At

def Consistent (P : ScalarPeriods.{u} D) :=
  ∀ y : maximalUnramified p, inField P (B.j y) = P.ι y.val

theorem unramified_image (hp : Consistent P) (hr : basicRatios P) :
    ∃ τ : maximalUnramified p →ₐ[ℚ_[p]] maximalUnramified p,
      ∀ a, D.φ (B.j a) = B.j (τ a) := by
  let e : B.R →ₐ[ℚ_[p]] P.Y := ⟨inField P,raw_scalar P⟩
  have h (x : maximalUnramified p) : D.φ (B.j x) ∈ B.j.range := by
    have hi : IsIntegral ℚ_[p] (e (D.φ (B.j x))) :=
      (Algebra.IsIntegral.isIntegral x).map (e.comp (D.φ.comp B.j))
    obtain ⟨a,ha⟩ := hi.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits_codomain _) P.ι
    have hn : a ∈ maximalUnramified p := hr a (D.φ (B.j x)) 1
      (by rw [map_one];exact one_ne_zero) (by rw [map_one,mul_one];exact ha)
    refine ⟨⟨a,hn⟩,?_⟩
    have he := (hp ⟨a,hn⟩).trans ha
    have hj : Function.Injective (inField P) :=
      fun _ _ hh ↦ inj_inc.{u} (P.inclusion hh)
    exact hj he
  let q := AlgEquiv.ofInjectiveField B.j
  refine ⟨q.symm.toAlgHom.comp ((D.φ.comp B.j).codRestrict B.j.range h),?_⟩
  intro a
  exact congrArg Subtype.val (q.apply_symm_apply ⟨_,h a⟩).symm

variable {K : Type u} [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] {σ : K ≃ₐ[ℚ_[p]] K}

theorem fixed_q (T : At P W) (hp : Consistent P) (j : K →ₐ[ℚ_[p]] maximalUnramified p)
    (hσ : ∀ x, D.φ (B.j (j x)) = B.j (j (σ x))) :
    ∀ x, σ x=x → ∃ a : ℚ_[p], x=algebraMap ℚ_[p] K a := by
  have hm (x) : inField P ((B.j.comp j) x) ∈ W.O := by
    rw [AlgHom.comp_apply,hp]
    exact algebraic_integral W _
  exact fun _ hx ↦ (T.data (j:=B.j.comp j) (σ:=σ) hσ hm).rational hx

theorem degree_tower [Algebra K M] [IsScalarTower ℚ_[p] K M] (a : K) :
    AtCoefficient.PrimitiveDescent.degree p (algebraMap K M a) =
      AtCoefficient.PrimitiveDescent.degree p a := by
  haveI : FiniteDimensional K M := FiniteDimensional.right ℚ_[p] K M
  unfold AtCoefficient.PrimitiveDescent.degree
  rw [←Algebra.norm_norm (R:=ℚ_[p]) (S:=K),Algebra.norm_algebraMap,map_pow,Padic.valuation_pow,
    ←Module.finrank_mul_finrank ℚ_[p] K M,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  have hn : (finrank K M:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [mul_comm, mul_div_mul_right _ _ hn]



end At
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- KMFixtures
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
variable {m : ℕ} {A : Type w} [MeasurableSpace A] {μ : Measure A} [SFinite μ]
  {z : A → Ambient K n} {f : X.V → Ambient K n → ℂ}
  {B : Fin m → Arc K n V} {b : Ambient K n} {α : A → ℂ}

def sign (x : ℂ) := (‖x‖ : ℂ) / x

lemma sign_abs (x : ℂ) : sign x * x = (‖x‖ : ℂ) := by
  by_cases h : x = 0
  · simp [h]
  exact div_mul_cancel₀ _ h

lemma sign_bound (x : ℂ) : ‖sign x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h,sign]
  rw [sign,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]

lemma sign_meas : Measurable sign := measurable_id.norm.complex_ofReal.div measurable_id

structure Fixture (μ : Measure A) (α : A → ℂ) (z : A → Ambient K n) (f : X.V → Ambient K n → ℂ)
    (B : Fin m → Arc K n V) (b : Ambient K n) : Prop extends Observable μ α z f where
  rate : ∃ N : ℕ, ∀ (y : X.V) (D : Set (Fin m → V)), IsCompact D →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ∀ u ∈ D,
      ∫ a, ‖α a * f y (z a * run B b t u)‖ ∂μ ≤ C * Rankin.Harmonic.size t ^ N

variable {Q : (Fin m → V) → A → ℂ}

lemma Fixture.guarded (h : Fixture μ α z f B b) (hf : Carrier V f)
    (hq : ∀ t, Measurable (Q t)) (hn : ∀ t a, ‖Q t a‖ ≤ ‖α a‖)
    (P : Fin m → Window V) (y : X.V) :
    ∃ J : (Fin m → V) → ℝ, Integrable J ∧
       ∀ t, ‖blend B P b (observe μ (Q t) z f) y t‖ ≤ J t := by
  obtain ⟨N,hN⟩ := h.rate
  let F := fun t ↦ observe μ (Q t) z f
  have hh : ∀ t, Observable μ (Q t) z f := fun t ↦ h.toObservable.contract (hq _) (hn _)
  have hs : Source B b F id (fun t ↦ Rankin.Harmonic.size t ^ N) := by
    refine ⟨fun t ↦ (hh t).proper,fun t j ↦ (hf.law _).paired (hh _),
      fun t ↦ pow_nonneg (Rankin.Harmonic.size_pos _).le _,?_⟩
    intro y D hD
    obtain ⟨C,hC,hc⟩ := hN y _ hD
    refine ⟨C,hC,fun t u hu ↦ ?_⟩
    apply (norm_integral_le_of_norm_le (h.integ y _).norm _).trans (hc t u hu)
    exact Eventually.of_forall fun a ↦ by
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (hn t a) (norm_nonneg _)
  let L := Module.finrank ℝ V + 1
  obtain ⟨C,hC,hc⟩ := hs.rapid P y (N+L)
  refine ⟨_,(integrable_size (n:=m) L (Nat.lt_succ_self _)).const_mul C,fun t ↦ ?_⟩
  have he := hc t
  dsimp only [id_eq] at he
  rw [pow_add,mul_assoc,mul_comm C] at he
  rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (Rankin.Harmonic.size_pos _) _),mul_comm]
  exact le_of_mul_le_mul_left he (pow_pos (Rankin.Harmonic.size_pos _) _)

theorem Fixture.weighted (h : Fixture μ α z f B b) (hf : Carrier V f)
    (hq : Measurable (Function.uncurry Q)) (hn : ∀ t a, ‖Q t a‖ ≤ ‖α a‖)
    (P : Fin m → Window V) (y : X.V) :
    Integrable (fun p : (Fin m → V) × A ↦ Q p.1 p.2 * spread B P b f y (z p.2) p.1)
      (volume.prod μ) := by
  let K := fun t a ↦ Q t a * spread B P b f y (z a) t
  have hm : Measurable (Function.uncurry K) := by
    have ht : Measurable (fun q : (Fin m → V) × A ↦ (z q.2,q.1)) :=
      (h.left.comp measurable_snd).prodMk measurable_fst
    have H := hq.mul ((spread_cont B P b f y (hf.cont y)).measurable.comp ht)
    exact H
  have hk (t : Fin m → V) := hm.comp (measurable_const (a:=t) |>.prodMk measurable_id)
  have hq' (t : Fin m → V) := hq.comp (measurable_const (a:=t) |>.prodMk measurable_id)
  let W := fun t a ↦ sign (K t a) * Q t a
  have hw (t : Fin m → V) : Measurable (W t) := (sign_meas.comp (hk t)).mul (hq' t)
  have hw' (t : Fin m → V) (a : A) : ‖W t a‖ ≤ ‖α a‖ := by
    rw [show W t a = sign (K t a) * Q t a from rfl,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sign_bound _)).trans (hn t a)
  obtain ⟨J,hJ,hj⟩ := h.guarded hf hw hw' P y
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun t ↦
    ((h.toObservable.contract (hq' t) (hn t)).blend B P b y t).1,?_⟩
  have hs := (StronglyMeasurable.integral_prod_right (f:=fun t a ↦ ‖K t a‖) (ν:=μ)
    hm.norm.stronglyMeasurable)
  apply hJ.mono' hs.aestronglyMeasurable
  refine Eventually.of_forall fun t ↦ ?_
  have he := hj t
  rw [((h.toObservable.contract (hw t) (hw' t)).blend B P b y t).2] at he
  have hp (a : A) : W t a * spread B P b f y (z a) t = (‖K t a‖ : ℂ) := by
    rw [show W t a = sign (K t a) * Q t a from rfl,mul_assoc]
    exact sign_abs (K t a)
  change ‖∫ a, W t a * spread B P b f y (z a) t ∂μ‖ ≤ J t at he
  simp only [hp,integral_complex_ofReal,Complex.norm_real] at he
  exact he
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
variable {m : ℕ} {A : Type w} [MeasurableSpace A] {μ : Measure A} [SFinite μ]
  {z : A → Ambient K n} {f : X.V → Ambient K n → ℂ}
  {B : Fin (m+1) → Arc K n V} {b : Ambient K n} {α : A → ℂ} {w : A → V}

def coefficient (α : A → ℂ) (w : A → V) (t : Fin (m+1) → V) (a : A) :=
  α a * modulate (w a) (t (Fin.last m))

lemma coefficient_joint (ha : Measurable α) (hw : Measurable w) :
    Measurable (Function.uncurry (coefficient (m:=m) α w)) := by
  have hi : Measurable (fun p : (Fin (m+1) → V) × A ↦ ⟪p.1 (Fin.last m),w p.2⟫) := by
    have hp : Measurable (fun q : (Fin (m+1) → V) × A ↦ (q.1 (Fin.last m), w q.2)) :=
      ((measurable_pi_apply _).comp measurable_fst).prodMk (hw.comp measurable_snd)
    exact continuous_inner.measurable.comp hp
  exact (ha.comp measurable_snd).mul
    ((continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp hi)

lemma coefficient_bound (α : A → ℂ) (w : A → V) (t : Fin (m+1) → V) (a : A) :
    ‖coefficient α w t a‖ ≤ ‖α a‖ := by
  rw [coefficient,norm_mul,mod_unit,mul_one]

lemma Fixture.modulated (h : Fixture μ α z f B b) (hw : Measurable w) (t : Fin (m+1) → V) :
    Observable μ (coefficient α w t) z f :=
  h.toObservable.contract ((coefficient_joint h.coeff hw).comp
    (measurable_const (a:=t) |>.prodMk measurable_id)) (coefficient_bound _ _ t)

lemma Fixture.exchange (h : Fixture μ α z f B b) (hf : Carrier V f) (hw : Measurable w)
    (P : Fin (m+1) → Window V) (y : X.V) :
    Integrable (fun a ↦ α a * cut B P b f y (z a) (w a)) μ ∧
    (∫ a, α a * cut B P b f y (z a) (w a) ∂μ) =
    ∫ t, blend B P b (observe μ (coefficient α w t) z f) y t := by
  have hi := h.weighted hf (coefficient_joint h.coeff hw) (coefficient_bound _ _) P y
  have he := integral_integral_swap
    (f:=fun t a ↦ coefficient α w t a * spread B P b f y (z a) t) hi
  have hg := hi.integral_prod_right
  have hs (t : Fin (m+1) → V) : (∫ a, coefficient α w t a * spread B P b f y (z a) t ∂μ) =
      blend B P b (observe μ (coefficient α w t) z f) y t :=
    ((h.modulated hw t).blend B P b y t).2.symm
  simp only [hs] at he
  simp only [coefficient,mul_assoc,integral_const_mul] at he hg
  exact ⟨hg,he.symm⟩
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
variable {m : ℕ} {A : Type w} [MeasurableSpace A] {μ : Measure A} [SFinite μ]
  {z : A → Ambient K n} {f : X.V → Ambient K n → ℂ}
  {B : Fin (m+1) → Arc K n V} {b : Ambient K n} {α : A → ℂ} {w : A → V}


def UniformObs {I : Type*} (μ : Measure A) (α : I → A → ℂ) (w : A → V) (z : A → Ambient K n)
    (f : X.V → Ambient K n → ℂ) (B : Fin (m+1) → Arc K n V) (b : Ambient K n) :=
  ∃ N : ℕ, ∀ (y : X.V) (D : Set (Fin (m+1) → V)), IsCompact D →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i t, ∀ u ∈ D,
      ‖observe μ (coefficient (α i) w t) z f y (run B b t u)‖ ≤ C * Rankin.Harmonic.size t ^ N

theorem UniformObs.bound {I : Type*} {α : I → A → ℂ}
    (h : UniformObs μ α w z f B b) (ha : ∀ i, Fixture μ (α i) z f B b)
    (hf : Carrier V f) (hw : Measurable w) (P : Fin (m+1) → Window V) (y : X.V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ‖∫ a, α i a * cut B P b f y (z a) (w a) ∂μ‖ ≤ M := by
  obtain ⟨N,hN⟩ := h
  let F := fun q : I × (Fin (m+1) → V) ↦ observe μ (coefficient (α q.1) w q.2) z f
  have hs : Source B b F (fun q ↦ q.2) (fun q ↦ Rankin.Harmonic.size q.2 ^ N) := by
    refine ⟨fun q ↦ ((ha q.1).modulated hw q.2).proper,
      fun q j ↦ (hf.law _).paired ((ha q.1).modulated hw q.2),
      fun t ↦ pow_nonneg (Rankin.Harmonic.size_pos _).le _,?_⟩
    intro y D hD
    obtain ⟨C,hC,hc⟩ := hN y _ hD
    exact ⟨C,hC,fun i u hu ↦ hc i.1 i.2 _ hu⟩
  let L := Module.finrank ℝ V + 1
  obtain ⟨C,hC,hc⟩ := hs.rapid P y (N+L)
  have hi := (integrable_size (n:=m+1) L (Nat.lt_succ_self _)).const_mul C
  refine ⟨_,integral_nonneg (μ:=volume) (f:=fun t : Fin (m+1) → V ↦
    C * (Rankin.Harmonic.size t ^ L)⁻¹) (fun t ↦ mul_nonneg hC
      (inv_nonneg.mpr (pow_nonneg (Rankin.Harmonic.size_pos _).le _))),fun i ↦ ?_⟩
  rw [((ha i).exchange hf hw P y).2]
  refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun t ↦ ?_)
  have he := hc (i,t)
  dsimp only at he
  rw [pow_add,mul_assoc,mul_comm C] at he
  rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (Rankin.Harmonic.size_pos _) _),mul_comm]
  exact le_of_mul_le_mul_left he (pow_pos (Rankin.Harmonic.size_pos _) _)
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMCancellation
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
def waveRate (φ : ℝ → ℂ) (r : ℝ) := (Real.exp r:ℂ) * φ r
variable {φ : ℝ → ℂ} {P : Prop}

lemma waveRate_norm (h : Phase φ) (r : ℝ) : ‖waveRate φ r‖ = Real.exp r := by
  rw [waveRate,norm_mul,h.unit,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos r).le]

lemma waveRate_ne (h : Phase φ) (r : ℝ) : waveRate φ r ≠ 0 :=
  norm_ne_zero_iff.mp ((waveRate_norm h _).trans_ne (Real.exp_pos r).ne')

structure Trial (P : Prop) (φ : ℝ → ℂ) where
  r : ℝ
  s : ℝ
  z : ℂ
  hr : 0 ≤ r
  hs : 0 ≤ s
  hz : ‖z‖ ≤ 1
  kill : (¬P ∧ ∀ t, φ t = 1) ∨ waveRate φ r + z * waveRate φ s = 0

def Fits (P : Prop) (φ F : ℝ → ℂ) (M : ℝ) :=
  ∃ c : ℂ, (¬P → (∀ t, φ t = 1) → c = 0) ∧
    ∀ r : ℝ, 0 ≤ r → ‖F r - c * Real.exp r * φ r‖ ≤ M

lemma Fits.bound {F : ℝ → ℂ} {M : ℝ} (h : Fits P φ F M) (q : Trial P φ) :
    ‖F q.r + q.z * F q.s‖ ≤ M + M := by
  obtain ⟨c,hc,hb⟩ := h
  have he : c * (waveRate φ q.r + q.z * waveRate φ q.s) = 0 := by
    rcases q.kill with e|e
    · rw [hc e.1 e.2,zero_mul]
    rw [e,mul_zero]
  have hi := (norm_add_le (F q.r-c*Real.exp q.r*φ q.r)
    (q.z*(F q.s-c*Real.exp q.s*φ q.s))).trans
    (add_le_add (hb _ q.hr) ((norm_mul _ _).trans_le
      ((mul_le_of_le_one_left (norm_nonneg _) q.hz).trans (hb _ q.hs))))
  rw [show F q.r + q.z * F q.s = F q.r-c*Real.exp q.r*φ q.r +
    q.z*(F q.s-c*Real.exp q.s*φ q.s) from by
      unfold waveRate at he
      linear_combination he]
  exact hi

theorem fits_of_trials {F : ℝ → ℂ} {M : ℝ} (hφ : Phase φ)
    (h : ∀ q : Trial P φ, ‖F q.r + q.z * F q.s‖ ≤ M) : Fits P φ F M := by
  by_cases hp : ¬P ∧ ∀ t, φ t = 1
  · refine ⟨0,fun _ _ ↦ rfl,fun r hr ↦ ?_⟩
    simpa using h ⟨r,r,0,hr,hr,by simp,Or.inl hp⟩
  let seq := fun n : ℕ ↦ F n / waveRate φ n
  have hb (r : ℝ) (hr : 0 ≤ r) (n : ℕ) (hn : r ≤ n) :
      ‖F r - seq n * Real.exp r * φ r‖ ≤ M := by
    let z := -(waveRate φ r / waveRate φ n)
    have hz : ‖z‖ ≤ 1 := by
      rw [show z = -(waveRate φ r / waveRate φ n) from rfl,norm_neg,norm_div,waveRate_norm hφ,waveRate_norm hφ,
        div_le_one (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr hn
    have he : waveRate φ r + z * waveRate φ n = 0 := by
      dsimp only [z]
      rw [neg_mul,div_mul_cancel₀ _ (waveRate_ne hφ _),add_neg_cancel]
    have hh : F r - seq n * Real.exp r * φ r = F r + z * F n := by
      dsimp only [seq,z,waveRate];ring
    rw [hh]
    exact h ⟨r,n,z,hr,by positivity,hz,Or.inr he⟩
  have h0 : φ 0 = 1 := by
    have hn : φ 0 ≠ 0 := norm_ne_zero_iff.mp ((hφ.unit _).trans_ne one_ne_zero)
    apply mul_left_cancel₀ hn
    rw [←hφ.add,add_zero,mul_one]
  have hi (n : ℕ) : seq n ∈ Metric.closedBall (F 0) M := by
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
    simpa only [h0,Real.exp_zero,Complex.ofReal_one,mul_one] using hb 0 le_rfl n (Nat.cast_nonneg _)
  obtain ⟨c,_,p,hp',hc⟩ := (isCompact_closedBall (F 0) M).tendsto_subseq hi
  refine ⟨c,fun hn he ↦ (hp ⟨hn,he⟩).elim,fun r hr ↦ ?_⟩
  have hl : Tendsto (fun n ↦ (p n:ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hp'.tendsto_atTop
  exact le_of_tendsto (f:=fun n ↦ ‖F r - seq (p n) * Real.exp r * φ r‖)
    (tendsto_const_nhds.sub ((hc.mul_const _).mul_const _)).norm
    ((hl.eventually (eventually_ge_atTop r)).mono fun n hn ↦ hb r hr _ hn)

theorem Fits.oscillatory {F : ℝ → ℂ} {M : ℝ} (h : Fits P φ F M) (hM : 0 ≤ M) :
    ∃ c, Oscillatory F c φ ∧ (¬P → (∀ t, φ t = 1) → c = 0) := by
  obtain ⟨c,hc,hb⟩ := h
  refine ⟨c,fun s hs ↦ ⟨M,fun t ht ↦ ?_⟩,hc⟩
  exact (hb t ht.le).trans (le_mul_of_one_le_right hM
    (Real.one_le_exp (mul_nonneg hs.le ht.le)))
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
variable {m : ℕ} {A : Type w} [MeasurableSpace A] {μ : Measure A} [SFinite μ]
  {z : A → Ambient K n} {f : X.V → Ambient K n → ℂ}
  {B : Fin (m+1) → Arc K n V} {b : Ambient K n} {α : A → ℂ} {w : A → V}


lemma Fixture.scaled (h : Fixture μ α z f B b) (c : ℂ) :
    Fixture μ (fun a ↦ c * α a) z f B b := by
  refine ⟨h.toObservable.scaled _,?_⟩
  obtain ⟨N,hN⟩ := h.rate
  refine ⟨N,fun y D hD ↦ ?_⟩
  obtain ⟨M,hM,hm⟩ := hN y _ hD
  refine ⟨‖c‖*M,mul_nonneg (norm_nonneg _) hM,fun t u hu ↦ ?_⟩
  simp only [mul_assoc,norm_mul c,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hm t u hu) (norm_nonneg _)

lemma Fixture.add {β : A → ℂ} (h : Fixture μ α z f B b) (h' : Fixture μ β z f B b) :
    Fixture μ (fun a ↦ α a + β a) z f B b := by
  refine ⟨h.toObservable.add h'.toObservable,?_⟩
  obtain ⟨N,hN⟩ := h.rate
  obtain ⟨L,hL⟩ := h'.rate
  refine ⟨max N L,fun y D hD ↦ ?_⟩
  obtain ⟨C,hC,hc⟩ := hN y _ hD
  obtain ⟨M,hM,hm⟩ := hL y _ hD
  refine ⟨C+M,add_nonneg hC hM,fun t u hu ↦ ?_⟩
  simp only [add_mul]
  let d := run B b t u
  refine (integral_mono ((h.integ y d).add (h'.integ y d)).norm
    ((h.integ y d).norm.add (h'.integ y d).norm) (fun x ↦ norm_add_le _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (h.integ y d).norm (h'.integ y d).norm]
  exact add_le_add ((hc t u hu).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (Rankin.Harmonic.size_ge t) (le_max_left _ _)) hC))
    ((hm t u hu).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (Rankin.Harmonic.size_ge t) (le_max_right _ _)) hM))

variable {P : Prop} {φ : ℝ → ℂ} {α : ℝ → A → ℂ}

def testPair (α : ℝ → A → ℂ) (q : Trial P φ) (a : A) :=
  α q.r a + conj q.z * α q.s a

lemma test_fixture (ha : ∀ r, Fixture μ (α r) z f B b) (q : Trial P φ) :
    Fixture μ (testPair α q) z f B b := (ha q.r).add ((ha q.s).scaled _)

lemma test_eval (q : Trial P φ) {g : A → ℂ}
    (hi : ∀ r, Integrable (fun a ↦ α r a * g a) μ) :
    conj (∫ a, testPair α q a * g a ∂μ) =
      conj (∫ a, α q.r a * g a ∂μ) + q.z * conj (∫ a, α q.s a * g a ∂μ) := by
  simp only [testPair,add_mul,mul_assoc]
  rw [integral_add (hi q.r) ((hi q.s).const_mul _),integral_const_mul,map_add,map_mul,
    starRingEnd_self_apply]

lemma test_observe (ha : ∀ r, Fixture μ (α r) z f B b) (hw : Measurable w) (q : Trial P φ)
    (t : Fin (m+1) → V) (y : X.V) (c : Ambient K n) :
    conj (observe μ (coefficient (testPair α q) w t) z f y c) =
      conj (observe μ (coefficient (α q.r) w t) z f y c) +
      q.z * conj (observe μ (coefficient (α q.s) w t) z f y c) := by
  simp only [observe,coefficient,testPair,add_mul,mul_assoc]
  have hi (r : ℝ) := ((ha r).modulated hw t).integ y c
  simp only [coefficient,mul_assoc] at hi
  rw [integral_add (hi q.r) ((hi q.s).const_mul _),integral_const_mul,map_add,map_mul,
    starRingEnd_self_apply]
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
variable {m : ℕ} {A : Type w} [MeasurableSpace A] {μ : Measure A} [SFinite μ]
  {z : A → Ambient K n} {f : X.V → Ambient K n → ℂ}
  {B : Fin (m+1) → Arc K n V} {b : Ambient K n} {α : A → ℂ} {w : A → V}


variable {P : Prop} {φ : ℝ → ℂ} {α : ℝ → A → ℂ}

def AdmissibleRates (μ : Measure A) (α : ℝ → A → ℂ) (w : A → V) (z : A → Ambient K n)
    (f : X.V → Ambient K n → ℂ) (B : Fin (m+1) → Arc K n V) (b : Ambient K n)
    (P : Prop) (φ : ℝ → ℂ) :=
  ∃ N : ℕ, ∀ (y : X.V) (D : Set (Fin (m+1) → V)), IsCompact D →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ∀ u ∈ D,
      Fits P φ (fun r ↦ conj (observe μ (coefficient (α r) w t) z f y (run B b t u)))
        (C * Rankin.Harmonic.size t ^ N)

theorem AdmissibleRates.uniform (h : AdmissibleRates μ α w z f B b P φ)
    (ha : ∀ r, Fixture μ (α r) z f B b) (hw : Measurable w) :
    UniformObs μ (testPair (P:=P) (φ:=φ) α) w z f B b := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun y D hD ↦ ?_⟩
  obtain ⟨C,hC,hc⟩ := hN y _ hD
  refine ⟨C+C,add_nonneg hC hC,fun q t u hu ↦ ?_⟩
  rw [←Complex.norm_conj,test_observe ha hw,add_mul]
  exact (hc t u hu).bound q

theorem AdmissibleRates.transfer (h : AdmissibleRates μ α w z f B b P φ)
    (ha : ∀ r, Fixture μ (α r) z f B b) (hw : Measurable w)
    (hf : Carrier V f) (hφ : Phase φ) (W : Fin (m+1) → Window V) (y : X.V) :
    ∃ M : ℝ, 0 ≤ M ∧ Fits P φ
      (fun r ↦ conj (∫ a, α r a * cut B W b f y (z a) (w a) ∂μ)) M := by
  obtain ⟨M,hM,hm⟩ := (h.uniform ha hw).bound (test_fixture ha) hf hw W y
  refine ⟨M,hM,fits_of_trials hφ (fun q ↦ ?_)⟩
  have hi (r : ℝ) := ((ha r).exchange hf hw W y).1
  rw [←test_eval q hi,Complex.norm_conj]
  exact hm q
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMCharacterBound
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
variable {A : Type w} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma exp_slope (x : ℝ) : ‖1 - Complex.exp ((x:ℂ)*Complex.I)‖ ≤ |x| := by
  let f := fun y : ℝ ↦ Complex.exp ((y:ℂ)*Complex.I)
  have hd (z : ℝ) : HasDerivAt f (f z * Complex.I) z := by
    simpa [f] using (((hasDerivAt_id' z).ofReal_comp.mul_const Complex.I).cexp)
  have h (z : ℝ) : ‖deriv f z‖ ≤ 1 := by
    rw [(hd z).deriv,norm_mul,Complex.norm_I,show ‖f z‖ = 1 from Complex.norm_exp_ofReal_mul_I z,
      mul_one]
  have he := (convex_univ).norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ (hd y).differentiableAt) (fun y _ ↦ h y) (Set.mem_univ x) (Set.mem_univ 0)
  simpa [f,Real.norm_eq_abs] using he

variable (L : A →L[ℝ] V) (t : V)
def tone (x : A) := kernel (L x) t

lemma tone_conj (x : A) : tone L t x = conj (modulate (L x) t) := by
  rw [tone,kernel,modulate,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

lemma tone_unit (x : A) : ‖tone L t x‖ = 1 := Circle.norm_coe _

lemma tone_add (x y : A) : tone L t (x+y) = tone L t x * tone L t y := by
  simp only [tone,kernel,map_add,inner_add_right,neg_add,AddChar.map_add_eq_mul,Circle.coe_mul]

lemma tone_smooth : ContDiff ℝ ∞ (tone L t) := by
  have he : tone L t = fun x ↦ Complex.exp
      (Complex.ofRealCLM (2 * Real.pi * -⟪t,L x⟫) * Complex.I) := by
    funext x;rw [tone,kernel,Real.fourierChar_apply];rfl
  rw [he]
  have hs : ContDiff ℝ ∞ (fun x ↦ ⟪t,L x⟫) :=
    (innerSL ℝ t).contDiff.comp L.contDiff
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hs.neg)).mul contDiff_const).cexp

lemma tone_shift {R : ℝ} {x : A} (hx : ‖x‖ ≤ R) :
    ‖1 - tone L t x‖ ≤ (2*Real.pi*‖L‖) * R * radius t := by
  rw [tone,kernel,Real.fourierChar_apply]
  refine (exp_slope _).trans ?_
  rw [abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hh : |⟪t,L x⟫| ≤ radius t * (‖L‖ * R) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (le_add_of_nonneg_left zero_le_one)
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (norm_nonneg _)
      (radius_pos _).le)
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * Real.pi)).trans_eq (by ring)

lemma increment_linear (ts : List A) (c d : ℂ) (f g : A → ℂ) (x : A) :
    increment ts (fun z ↦ c * f z + d * g z) x =
      c * increment ts f x + d * increment ts g x := by
  induction ts generalizing f g with
  | nil => rfl
  | cons y ts ih =>
    have he : delta y (fun z ↦ c * f z + d * g z) =
        fun z ↦ c * delta y f z + d * delta y g z := by
      funext z;unfold delta;ring
    simp only [increment,he,ih]

lemma tone_delta (y : A) (g : A → ℂ) :
    delta y (fun x ↦ tone L t x * g x) = fun x ↦
      (1-tone L t y) * (tone L t x * g x) + tone L t y * (tone L t x * delta y g x) := by
  funext x;simp only [delta,tone_add];ring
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
variable {A : Type w} [NormedAddCommGroup A] [NormedSpace ℝ A] (L : A →L[ℝ] V)

lemma tone_differences {f : A → ℂ} (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f)
    (k l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : V) (R : ℝ), 0 ≤ R → ∀ ts us : List A, ts.length = k →
      us.length = l → (∀ x ∈ ts, ‖x‖ ≤ R) → (∀ x ∈ us, ‖x‖ ≤ R) → ∀ x,
      ‖increment ts (fun z ↦ tone L t z * increment us f z) x‖ ≤
        C * (radius t)^k * R^(k+l) := by
  induction k generalizing l with
  | zero =>
    obtain ⟨C,hC,h⟩ := Lattice.smooth l hc hf
    refine ⟨C,hC,fun t R hR ts us ht hu _ hh x ↦ ?_⟩
    rw [List.length_eq_zero_iff.mp ht]
    simp only [increment,id_eq,norm_mul,tone_unit,one_mul,pow_zero,mul_one,zero_add]
    exact h R hR us hu hh x
  | succ k ih =>
    obtain ⟨M,hM,hm⟩ := ih l
    obtain ⟨N,hN,hn⟩ := ih (l+1)
    let D := 2*Real.pi*‖L‖
    have hD : 0 ≤ D := by dsimp [D];positivity
    refine ⟨D*M+N,by positivity,fun t R hR ts us ht hu hts hus x ↦ ?_⟩
    cases ts with
    | nil => simp at ht
    | cons y ts =>
      rw [List.length_cons,Nat.succ.injEq] at ht
      have hs : ∀ x ∈ ts, ‖x‖ ≤ R := fun x hx ↦ hts _ (List.mem_cons_of_mem _ hx)
      have hy : ‖y‖ ≤ R := hts _ List.mem_cons_self
      have hz : ∀ x ∈ y::us, ‖x‖ ≤ R := by simpa using And.intro hy hus
      have hE : delta y (increment us f) = increment (y::us) f := by
        simp only [increment,increments_commute]
      simp only [increment,tone_delta,increment_linear,hE]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul (tone _ _ _),tone_unit,one_mul]
      have ha := mul_le_mul (tone_shift L t hy) (hm t R hR ts us ht hu hs hus x)
        (norm_nonneg _) (mul_nonneg (mul_nonneg hD hR) (radius_pos t).le)
      have hb := hn t R hR ts (y::us) ht (by simp [hu]) hs hz x
      have hp := pow_le_pow_right₀ (radius_ge t) (Nat.le_succ k)
      refine (add_le_add ha (hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp hN) (pow_nonneg hR _)))).trans_eq ?_
      rw [show k+1+l=k+l+1 by omega,show k+(l+1)=k+l+1 by omega,pow_succ R,pow_succ]
      unfold D;ring

lemma tone_increment {f : A → ℂ} (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : V) (R : ℝ), 0 ≤ R → ∀ ts : List A, ts.length = k →
      (∀ x ∈ ts, ‖x‖ ≤ R) → ∀ x, ‖increment ts (fun z ↦ tone L t z * f z) x‖ ≤
        C * (radius t)^k * R^k := by
  obtain ⟨C,hC,h⟩ := tone_differences L hc hf k 0
  exact ⟨C,hC,fun t R hR ts ht hs x ↦ h t R hR ts [] ht rfl hs (by simp) x⟩

def tilt (T : Test K n) (L : Arch K n →L[ℝ] V) (t : V) : Test K n where
  φ x := tone L t x * T.φ x
  ψ := T.ψ
  smooth := by
    have h := (tone_smooth L t).mul T.smooth
    exact h
  finite := T.finite
  stable := T.stable
  compactA := T.compactA.mul_left
  compactF := T.compactF

lemma tilt_eval (T : Test K n) (L : Arch K n →L[ℝ] V) (t : V) (x : Row K n) :
    (tilt T L t).eval x = conj (modulate (L (arch x)) t) * T.eval x := by
  simp only [Test.eval,tilt,tone_conj,mul_assoc]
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
variable (F : Test K n) (L : Arch K n →L[ℝ] V)

theorem tilt_increments (k : ℕ) :
    ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ ∀ (v : V) (R : ℝ), 0 ≤ R → ∀ ts : List (Row K n),
      ts.length = k → (∀ t ∈ ts, t ∈ F.flat R) →
      ∀ x, ‖increment ts (tilt F L v).eval x‖ ≤ C * (radius v)^k * R^k ∧
        (increment ts (tilt F L v).eval x ≠ 0 → ∀ t ∈ F.flat R, x+t ∈ F.reach (H+(k+1:ℝ)*R)) := by
  obtain ⟨C,hC,h⟩ := tone_increment L F.compactA F.smooth k
  obtain ⟨H,hH⟩ := F.compactA.isCompact.isBounded.exists_norm_le
  obtain ⟨P,hP⟩ := F.compactF.exists_bound_of_continuous F.finite
  refine ⟨C*P,max H 0,mul_nonneg hC ((norm_nonneg _).trans (hP 0)),le_max_right _ _,
    fun v R hR ts hts ht x ↦ ?_⟩
  have ht' : ∀ a ∈ ts.map arch, ‖a‖ ≤ R := by
    intro a ha; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha;exact (ht y hy).1
  have hs : ∀ t ∈ ts, ∀ y, F.ψ (y + ultr t) = F.ψ y := fun t he ↦ (ht _ he).2
  unfold Test.eval
  erw [@increment_split (Arch K n) _ _ (Row K n) (Ultr K n) _ _ arch ultr F.ψ ts hs
    (fun z ↦ tone L v z * F.φ z) x]
  constructor
  · rw [norm_mul]
    refine (mul_le_mul (h v R hR _ (by rw [List.length_map,hts]) ht' _) (hP _)
      (norm_nonneg _) (by have := radius_pos v;positivity)).trans_eq ?_
    ring
  intro hx y hy
  have hn := mul_ne_zero_iff.mp hx
  rw [Test.reach,Set.mem_setOf_eq,map_add,map_add]
  refine ⟨?_,subset_tsupport F.ψ (by change F.ψ (ultr x+ultr y) ≠ 0;rw [hy.2];exact hn.2)⟩
  have h1 := Lattice.nonzero (f:=fun z ↦ tone L v z * F.φ z) hR
    (fun a ha ↦ (hH a (subset_tsupport _ (right_ne_zero_of_mul ha))).trans (le_max_left H 0)) _ ht' _ hn.1
  rw [List.length_map,hts] at h1
  rw [add_mul,one_mul,←add_assoc]
  exact (norm_add_le _ _).trans (add_le_add h1 hy.1)

theorem tilt_theta :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ (v : V) (g : Ambient K n), Reduced (split K n g) → ∀ t, 0 ≤ t →
    ‖d • (tilt F L v).theta (flow K n t * g) -
      Real.exp (dimRow K n * t + level g) • ∫ x, (tilt F L v).eval x ∂Periodic.add K n‖ ≤
    C * (radius v)^(dimRow K n+1) * Real.exp (level g + (2*dimRow K n+1)*logHeight (split K n g)) := by
  obtain ⟨D,hd,hD,h,M,hM,hm⟩ := F.good_domain
  let N := dimRow K n
  let μ := Periodic.add K n
  obtain ⟨C,H,hC,hH,hc⟩ := tilt_increments F L (N+1)
  let P := (((N+1:ℕ):ℝ)+1)*M
  have hp : 0 ≤ P := by dsimp [P];positivity
  have hd' : 0 < μ.real D := ENNReal.toReal_pos (h.measure_ne_zero (NeZero.ne _))
    (ne_of_lt (lt_of_le_of_lt (measure_mono subset_closure) hD.measure_lt_top))
  refine ⟨μ.real D,C * M^(N+1) * μ.real (F.reach (H+P)),hd',by positivity,?_⟩
  intro v g hg t ht
  let G := logHeight (split K n g)
  let R := M*Real.exp (-t+G)
  have hr : 0 ≤ R := by dsimp [R];positivity
  let B := F.reach (H+(((N+1:ℕ):ℝ)+1)*R)
  have hb : IsCompact B := F.compact_reach _
  have hv := radius_pos v
  have ha := quadrature h hd hD (move (flow K n t * g)) N
    (tilt F L v).compact_eval (tilt F L v).continuous_eval hb
    (hm g hg t) (by positivity : 0 ≤ C * (radius v)^(N+1)*R^(N+1)) (hc v _ hr)
  have hq : logShift (move (flow K n t * g)) = N*t+level g :=
    (level_add _ _).trans (by rw [level_flow])
  rw [hq,shift_mass _ _ hb.measurableSet,hq] at ha
  refine ha.trans ?_
  have he : B = F.reach (H+P*Real.exp (-t+G)) := by unfold B P R;rw [mul_assoc]
  rw [he]
  have hh := F.mass_bound ht (show 0 ≤ G from logHeight_nonneg _) hH hp
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    (by positivity)).trans ((Test.triangle N (mul_nonneg hC (pow_nonneg hv.le (N+1))) hM
      measureReal_nonneg ht).trans_eq ?_)
  change C * radius v ^ (N+1) * M ^ (N+1) * μ.real (F.reach (H+P)) * _ =
    C * M ^ (N+1) * μ.real (F.reach (H+P)) * radius v ^ (N+1) * _
  congr 1
  ring
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMTiltGauge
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
variable (F : Test K n) (L : Arch K n →L[ℝ] V)

theorem tilt_spike (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : V, ∃ c : ℂ, ∀ g : Ambient K n,
     Reduced (split K n g) → level g ≤ B → ∀ t, 0 ≤ t →
      ‖(tilt F L v).spike (flow K n t * g) - Real.exp (dimRow K n*t+level g) • c‖ ≤
      C * radius v ^ (dimRow K n+1) * Real.exp (((2*dimRow K n+1:ℕ):ℝ)*logHeight (split K n g)) := by
  obtain ⟨d,C,hd,hC,h⟩ := tilt_theta F L
  refine ⟨d⁻¹*(C*Real.exp B)+‖F.eval 0‖,by positivity,fun v ↦
    ⟨d⁻¹ • (∫ x, (tilt F L v).eval x ∂Periodic.add K n),fun g hg hb t ht ↦ ?_⟩⟩
  have hh := mul_le_mul_of_nonneg_left (h v g hg t ht) (inv_pos.mpr hd).le
  rw [←Real.norm_of_nonneg (inv_pos.mpr hd).le,←norm_smul,smul_sub,
    inv_smul_smul₀ hd.ne',smul_comm d⁻¹,Real.norm_of_nonneg (inv_pos.mpr hd).le] at hh
  unfold Test.spike
  rw [sub_right_comm,add_mul,add_mul,
    show ((2*dimRow K n+1:ℕ):ℝ)=2*dimRow K n+1 by push_cast;rfl]
  refine (norm_sub_le _ _).trans (add_le_add (hh.trans ?_) ?_)
  · rw [Real.exp_add,←mul_assoc (C * _)]
    have hv := radius_pos v
    calc
      _ ≤ d⁻¹ * (C * radius v ^ (dimRow K n+1) * Real.exp B *
          Real.exp ((2*dimRow K n+1)*logHeight (split K n g))) := by gcongr
      _ = _ := by ring
  · rw [tilt_eval,norm_mul,Complex.norm_conj,mod_unit,one_mul]
    exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (radius_ge v))).trans
      (le_mul_of_one_le_right (by have := radius_pos v; positivity)
        (Real.one_le_exp (mul_nonneg (by positivity) (logHeight_nonneg _))))

theorem tilt_gauge (hn : 0 < n) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : V, ∃ c : ℂ, ∀ g : Ambient K n,
      Reduced (split K n g) → level g ≤ B → ∀ t, 0 ≤ t →
      ‖(tilt F L v).spike (g * gauge K n t) - c * Real.exp t * Real.exp (level g)‖ ≤
      C * radius v ^ (dimRow K n+1) * Real.exp (((2*dimRow K n+1:ℕ):ℝ)*logHeight (split K n g)) := by
  obtain ⟨C,hC,h⟩ := tilt_spike F L B
  refine ⟨C,hC,fun v ↦ ?_⟩
  obtain ⟨c,hc⟩ := h v
  refine ⟨c,fun g hg hb t ht ↦ ?_⟩
  have hh := hc g hg hb (t / dimRow K n) (by positivity)
  rw [mul_div_cancel₀ _ (by exact_mod_cast (dimRow_pos K hn).ne'),Real.exp_add,
    Complex.real_smul,Complex.ofReal_mul,mul_comm _ c,←mul_assoc c] at hh
  rw [gauge_central]
  exact hh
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
variable (F : Test K n) (D : Chart K n) {w : ℝ → ℂ} (x : X.V)
open Periodic.Test

theorem gauge_from (B L₀ : ℝ) (hL : 0 ≤ L₀)
    (hl : ∀ b : Ambient K n → ℂ, Continuous b →
      ∀ R : ℝ, 0 ≤ R → (∀ g : Ambient K n, Reduced (split K n g) → |level g| ≤ B →
       ‖b g‖ ≤ R*Real.exp (((2*dimRow K n+1:ℕ):ℝ)*logHeight (split K n g))) →
       Integrable (moment w x b) D.μ ∧ (∫ g, ‖moment w x b g‖ ∂D.μ) ≤ L₀*R)
    (c : ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ g : Ambient K n, Reduced (split K n g) → level g ≤ B →
      ∀ t, 0 ≤ t → ‖F.spike (g * gauge K n t) - c * Real.exp t * Real.exp (level g)‖ ≤
      C * Real.exp (((2*dimRow K n+1:ℕ):ℝ)*logHeight (split K n g))) (hw : Weight w) (hx : OnUnitarySpectrum X) :
    ∀ f : Ambient K n → ℂ, Continuous f →
    ∀ R : ℝ, 0 ≤ R → (∀ g, ‖f g‖ ≤ R) → ∀ t : ℝ, 0 ≤ t →
      Integrable (F.estimate w x f t) D.μ ∧
      ‖(∫ g, F.estimate w x f t g ∂D.μ) -
        (c * ∫ g, Test.residual w x f g ∂D.μ) * Real.exp t‖ ≤ L₀*C*R := by
  let k := 2*dimRow K n+1
  intro f hf R hR hr t ht
  let b (g : Ambient K n) := f g *
    (F.spike (g * gauge K n t) - c * Real.exp t * Real.exp (level g))
  have hb : Continuous b := hf.mul
    ((F.spike_cont.comp (continuous_id.mul continuous_const)).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp level_cont.rexp)))
  have h1 : ∀ g, Reduced (split K n g) → |level g| ≤ B →
      ‖b g‖ ≤ (R*C)*Real.exp (k * logHeight (split K n g)) := by
    intro g hg he
    unfold b
    rw [norm_mul,mul_assoc R]
    exact mul_le_mul (hr g) (h _ hg (le_trans (le_abs_self _) he) _ ht)
      (norm_nonneg _) hR
  obtain ⟨hi,hh⟩ := hl b hb (R*C) (by positivity) h1
  have he : F.estimate w x f t = fun g ↦
      moment w x b g + (c * Real.exp t) * Test.residual w x f g := by
    funext g;unfold estimate Test.residual moment b;ring
  have h2 : Integrable (residual w x f) D.μ :=
    moment_bounded D hw.weighted hx x hf hr
  rw [he]
  refine ⟨hi.add (h2.const_mul _),?_⟩
  rw [integral_add hi (h2.const_mul _),integral_const_mul,mul_right_comm c,
    add_sub_cancel_right,mul_right_comm L₀,mul_assoc L₀]
  exact (norm_integral_le_integral_norm _).trans hh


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
variable (T : Test K n) (L : Arch K n →L[ℝ] V) (D : Chart K n) (W : Periodic.Window)
    (F : Cell K n) {p : Ix.{u} n} (hp : idx p+1=n)
    (U : Rankin.Stages.Window (F.J 1)) {φ ψ : ℝ → ℂ}

include hp in
theorem tilt_chamber (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (hφ : PhaseOf X φ) (hψ : PhaseOf Y ψ) (x : X.V) (y : Y.V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : V, ∃ c : ℂ, ∀ b : Ambient K n, ∀ t : ℝ, 0 ≤ t →
      ‖chamber (tilt T L v) W p (U.base (Periodic.haar K n)) x y b t -
        c * bracket D W.scaled x y b * Real.exp t * quotient φ ψ t‖ ≤
        M * radius v ^ (dimRow K n+1) := by
  obtain ⟨B,A,hA,_,ha⟩ := moment_bound D W.weight hx x (2*dimRow K n+1)
  obtain ⟨C,hC,hg⟩ := tilt_gauge T L X.positive B
  obtain ⟨R,hR,hr⟩ := sample_cap hy y
  refine ⟨A*C*R,by positivity,fun v ↦ ?_⟩
  obtain ⟨c,hc⟩ := hg v
  refine ⟨c,fun b t ht ↦ ?_⟩
  let f := fun g ↦ conj (shifted y b g)
  have hF := bounded_conj hy hψ y b
  have hv := radius_pos v
  let G := tilt T L v
  have H := gauge_from G D x B A hA ha c _ (by positivity) hc W.weight hx f hF.cont R hR
    (fun g ↦ (Complex.norm_conj _).trans_le (hr _)) t ht
  have he : Test.residual W.lifted x f = density W.scaled x y b := by
    funext g; simp only [Test.residual,moment,f,shifted,density,Window.lifted,Window.scaled,Complex.ofReal_mul]
  have hl := G.kernel_gauge W.lifted x hF (hφ.2 x) t
  have hj := G.kernel_auto W.lifted x hF.auto t
  have hk := F.kernel G D hp W.weight hx hy x y b U t
  rw [←show (∫ g, G.kernel W.lifted x f t g ∂D.μ) = chamber G W p
    (U.base (Periodic.haar K n)) x y b t from hk,
    ←D.toDomain.int_shift hj (gauge K n t),hl,integral_const_mul,quotient,
    mul_comm _ (φ t * conj (ψ t)),←mul_sub,norm_mul,norm_mul,hφ.1.unit,
    Complex.norm_conj,hψ.1.unit,one_mul,one_mul]
  rw [he] at H
  exact H.2.trans_eq (by ring)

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
open CyclicForms CyclicForms.Journal PrimeEval.Terminal
variable (T : Test K n) (L : Arch K n →L[ℝ] V) (W : Periodic.Window)

def postLinear (g : Ambient K n) : Arch K n →L[ℝ] Arch K n :=
  ⟨(vecMulLinear (split K n g).1.val).restrictScalars ℝ,(move (split K n g).1).continuous⟩

lemma tilt_post (g : Ambient K n) (v : V) :
    (tilt T L v).post g = tilt (T.post g) (L.comp (postLinear g)) v := rfl

def apex (p : Ix.{u} n) (a b : Ambient K n) (x : X.V) (r : ℝ) (g : Ambient K n) :=
  conj (W.lifted (level a + level g - r) * T.eval (g.val p) * wh x (a*(g*b)))

def center (p : Ix.{u} n) (g : Ambient K n) := L (arch (g.val p))

lemma center_cont (p : Ix.{u} n) : Continuous (center L p) := by
  have h : Continuous (fun g : Ambient K n ↦ g.val p) :=
    continuous_pi fun i ↦ Units.continuous_val.matrix_elem p i
  exact L.continuous.comp (arch_cont.comp h)

lemma apex_cont (p : Ix.{u} n) (a b : Ambient K n) (x : X.V) (r : ℝ) :
    Continuous (apex T W p a b x r) := by
  have h : Continuous (fun g : Ambient K n ↦ g.val p) :=
    continuous_pi fun i ↦ Units.continuous_val.matrix_elem p i
  exact Complex.continuous_conj.comp ((((shifted_weight W r).1.comp
    (continuous_const.add level_cont)).mul (T.continuous_eval.comp h)).mul
    ((wh_stage x).cont.comp (continuous_const.mul (continuous_id.mul continuous_const))))

lemma tilted_observe {m : ℕ} (p : Ix.{u} n) (a b c : Ambient K n)
    (μ : Measure (Ambient K n)) (x : X.V) (y : Y.V) (t : Fin (m+1) → V) (r : ℝ) :
    conj (observe μ (coefficient (apex T W p a b x r) (center L p) t) (fun g ↦ a*g) wh y c) =
      ∫ g, same (tilt T L (t (Fin.last m))) p W a b c x y r g ∂μ := by
  rw [observe,←integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun g ↦ ?_
  simp only [coefficient,apex,center,map_mul,starRingEnd_self_apply,same,densityAt,tilt_eval,
    mul_assoc]
  ring

variable (F : Cell K n) {p : Ix.{u} n} (hp : idx p+1=n) (U : Rankin.Stages.Window (F.Q 1))
    {a b : Ambient K n} (ha : Keeps p a) (hb : level b = 0)

include hp ha hb in
theorem tilt_rates {m : ℕ} (A D : IntegralSpace K n) (hg : growth A = growth D)
    (x : (Estimate.normalize A).V) (B : Fin (m+1) → Arc K n V) (d : Ambient K n) :
    ∃ φ : ℝ → ℂ, Phase φ ∧ AdmissibleRates (U.base (Periodic.haar K n)) (apex T W p a b x)
      (center L p) (fun g ↦ a*g) (wh (X:=Estimate.normalize D)) B d
      (Isomorphic ⟨n,A⟩ ⟨n,D⟩) φ := by
  let hx := Estimate.norm_unitary A
  let hy := Estimate.norm_unitary D
  obtain ⟨φ,hφ,e⟩ := phase_exists hx
  obtain ⟨ψ,hψ,e'⟩ := phase_exists hy
  obtain ⟨r,hr⟩ := ha.1.rescale F
  let z := (Real.exp r:ℂ)⁻¹
  refine ⟨quotient φ ψ,phase_quotient hφ hψ,dimRow K n+1,?_⟩
  intro y S hS
  have h := tilt_chamber (X:=Estimate.normalize A) (Y:=Estimate.normalize D) (T.post b⁻¹) (L.comp (postLinear b⁻¹)) (chart K n) W F hp
  rw [F.J_final] at h
  obtain ⟨M,hM,hm⟩ := h U hx hy (φ:=φ) (ψ:=ψ) ⟨hφ,e⟩ ⟨hψ,e'⟩ x y
  refine ⟨‖z‖*M,mul_nonneg (norm_nonneg _) hM,fun t u _ ↦ ?_⟩
  let v := t (Fin.last m)
  let c := run B d t u
  obtain ⟨C,hc⟩ := hm v
  refine ⟨z*(C*bracket (chart K n) W.scaled x y (b⁻¹*c)),?_,fun r' hr' ↦ ?_⟩
  · intro hn he
    rw [orthogonal_full _ _ A D hg (common_quotient hx hy ⟨hφ,e⟩ ⟨hψ,e'⟩ he) hn,mul_zero,mul_zero]
  have ht := hc (b⁻¹*c) r' hr'
  rw [chamber,←tilt_post,
    (F.density_transfer U (tilt T L v) hp ha hb (shifted_weight W r') hx hy x y c hr).2] at ht
  have hz : z * (Real.exp r:ℂ) = 1 := inv_mul_cancel₀ (by exact_mod_cast (Real.exp_pos r).ne')
  have hl := mul_le_mul_of_nonneg_left ht (norm_nonneg z)
  rw [←norm_mul,mul_sub,←mul_assoc,hz,one_mul,←mul_assoc z,←mul_assoc z] at hl
  dsimp only
  rw [tilted_observe]
  apply hl.trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hstep : radius v ≤ Rankin.Harmonic.size t := by
    simpa only [Rankin.Harmonic.weight,dif_pos (show m < m+1 from Nat.lt_succ_self _),prefixSize_eq]
      using (weight_le (i:=m) (m:=m+1) (Nat.lt_succ_self _) t)
  exact pow_le_pow_left₀ (radius_pos _).le hstep _
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end
