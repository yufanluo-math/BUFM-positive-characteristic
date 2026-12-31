import PencilKDisc

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open IntermediateField 
open scoped IntermediateField

structure Alignment (P : PointedLine L m) where
  D : Type u
  [field : Field D]
  [alg : Algebra Rₘ D]
  j : Sₘ →ₐ[Rₘ] D
  hj : Injective j
  i : Ωₘ →ₐ[Rₘ] D
  pair : ∀ (B : CoverOn U) (x : B.atZero) (a : B.A), i (Tangent.generic P B x a) = j (jet B x a)

attribute [instance] Alignment.field Alignment.alg

def canonical : Alignment P := by
  let D := AlgebraicClosure (FractionRing Sₘ)
  let u := (algebraMap (FractionRing Sₘ) D).comp (algebraMap Sₘ (FractionRing Sₘ))
  letI aRD : Algebra Rₘ D := (u.comp (coord L m)).toAlgebra
  letI : SMul Rₘ D := aRD.toSMul
  have hu : Injective u := (algebraMap (FractionRing Sₘ) D).injective.comp (IsFractionRing.injective _ _)
  haveI : FaithfulSMul Rₘ D := (faithfulSMul_iff_algebraMap_injective Rₘ D).mpr (hu.comp (coord_inj L m))
  haveI := (Orbits.coordinate L U).2.1
  let j : Sₘ →ₐ[Rₘ] D := { u with commutes' := fun _ => rfl }
  let f : Ωₘ →ₐ[Rₘ] D := IsAlgClosed.lift
  exact ⟨D,j,hu,(aligned P j f).choose,(aligned P j f).choose_spec⟩

namespace Alignment
variable {P : PointedLine L m} (e : Alignment P)
theorem scalar (c : K) :
    e.i ((chosen L m).embed c) = e.j (PowerSeries.C K c) := by
  let T := L⟮c⟯
  letI : FiniteDimensional L T := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral c)
  let z : T := ⟨c,mem_adjoin_simple_self L c⟩
  let B := constant U T
  let y := P.paths.zero.atPoint B (chart U T T.val)
  have he : Tangent.generic P B y ((1:Rₘ) ⊗ₜ[L] z) = (chosen L m).embed c := by
    change Equiv.ulift ((P.paths.zero.atPoint B).symm
      (P.paths.zero.atPoint B (chart U T T.val))) ((1:Rₘ) ⊗ₜ[L] z) = _
    rw [Equiv.symm_apply_apply]
    exact common_apply T.val z
  rw [←he,e.pair]
  exact congrArg e.j (jet_chart P T.val z)
theorem parameter : e.i (algebraMap Rₘ Ωₘ (ComplexPoints.parameter U)) = e.j PowerSeries.X := by
  rw [e.i.commutes,←e.j.commutes]
  exact congrArg e.j (coord_X L m)
end Alignment

end BUFM.PoleProof.Fox.Kummer
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg

open PowerSeries
theorem measure (z a : K) : rescale z (C K a) = C K a := by
  apply PowerSeries.ext
  intro n
  rw [coeff_rescale]
  by_cases h : n = 0
  · rw [h,pow_zero,one_mul]
  rw [coeff_C,if_neg h,mul_zero]

theorem measure_zero (z : K) (a : Sₘ) : constantCoeff K (rescale z a) = constantCoeff K a := by
  rw [← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply,
    coeff_rescale,pow_zero,one_mul]

theorem same_strings (f g : A.A →+* Sₘ) (x : A.atZero)
    (hf : ∀ a, constantCoeff K (f a) = x a) (hg : ∀ a, constantCoeff K (g a) = x a)
    (h₀ : ∀ c : L, f (algebraMap L A.A c) = g (algebraMap L A.A c))
    (h₁ : f (algebraMap Rₘ A.A (parameter U)) = g (algebraMap Rₘ A.A (parameter U))) :
    f = g := by
  have he : f.comp (algebraMap Rₘ A.A) = g.comp (algebraMap Rₘ A.A) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers ((Polynomial.X:L[X])^m-1))
    apply Polynomial.ringHom_ext'
    · exact RingHom.ext h₀
    exact h₁
  letI := (f.comp (algebraMap Rₘ A.A)).toAlgebra
  letI := (centre L m).toAlgebra
  let p : Sₘ →ₐ[Rₘ] K := { constantCoeff K with
    commutes' := fun r => (hf (algebraMap Rₘ A.A r)).trans (x.commutes r) }
  let a : A.A →ₐ[Rₘ] Sₘ := { f with commutes' := fun _ => rfl }
  let b : A.A →ₐ[Rₘ] Sₘ := { g with commutes' := DFunLike.congr_fun he.symm }
  exact congrArg AlgHom.toRingHom ((Split.compare Split.disc_split p).injective
    (a₁:=a) (a₂:=b) (AlgHom.ext (fun r => (hf r).trans (hg r).symm)))


end BUFM.PoleProof.Fox.Kummer
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open PowerSeries
variable {E : Type u} [Field E] [Algebra L E] [FiniteDimensional L E]
   (T : Base E m) {z : E} (hz : z^m = 1) (v : E →ₐ[L] AlgebraicClosure L)

theorem jet_const (x : A.atZero) (a : L) :
    jet A x (algebraMap L A.A a) = C K (algebraMap L K a) :=
  (jet_right A x (algebraMap L Rₘ a)).trans (coord_const _ _ _)

theorem jet_X (x : A.atZero) :
    jet A x (algebraMap Rₘ A.A (parameter U)) = X :=
  (jet_right A x _).trans (coord_X L m)

theorem jet_number (x : A.atZero) (a : E) :
    jet (Spin.shifted U T A hz) (Spin.lift U T A v hz x)
      (algebraMap E (Spin.spinCover U T A hz).A a) = C K (v a) := by
  let D := Spin.spinCover U T A hz
  let B := Spin.shifted U T A hz
  let y := Spin.lift U T A v hz x
  let f := (jet B y).toRingHom.comp (algebraMap E D.A)
  have hf (c : L) : f (algebraMap L E c) = C K (algebraMap L K c) := by
    change jet B y (algebraMap E D.A (algebraMap L E c)) = _
    rw [←Restriction.constants U D]
    exact jet_const B y c
  refine (cst_of_algebraic f hf a).trans (congrArg (C K) ?_)
  refine (jet_zero B y _).trans ?_
  exact (Spin.up_left U T hz A v x (algebraMap E T.R a)).trans (Spin.upT_const T v a)

theorem jet_spin (x : A.atZero) (a : A.A) :
    jet (Spin.shifted U T A hz) (Spin.lift U T A v hz x) (Spin.right U T A hz a) =
      rescale (v z) (jet A x a) := by
  let D := Spin.spinCover U T A hz
  let B := Spin.shifted U T A hz
  let y := Spin.lift U T A v hz x
  let f := (jet B y).toRingHom.comp (Spin.right U T A hz)
  let g := (rescale (v z)).comp (jet A x).toRingHom
  refine DFunLike.congr_fun (same_strings A f g x ?_ ?_ ?_ ?_) a
  · intro b
    exact (jet_zero B y _).trans (Spin.up_right U T hz A v x b)
  · intro b
    exact (measure_zero _ _).trans (jet_zero A x b)
  · intro c
    change jet B y (Spin.right U T A hz (algebraMap L A.A c)) = rescale (v z) (jet A x _)
    rw [jet_const,measure,Spin.right_constant]
    exact (jet_number A T hz v x _).trans (congrArg _ (v.commutes c))
  · change jet B y (Spin.right U T A hz (algebraMap Rₘ A.A (parameter U))) =
      rescale (v z) (jet A x (algebraMap Rₘ A.A (parameter U)))
    rw [jet_X,rescale_X,Spin.right_over,Spin.scale_parameter,map_mul,←Restriction.variable_eq U D]
    exact (map_mul (jet B y) _ _).trans (congrArg₂ _ (jet_number A T hz v x z) (jet_X B y))


end BUFM.PoleProof.Fox.Kummer
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg

open PowerSeries
theorem mapped_zero (s : K →+* K) (x : Sₘ) :
    constantCoeff K (PowerSeries.map s x) = s (constantCoeff K x) := by
  rw [← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply,coeff_map]

theorem jet_galois (g : GK L) (x : A.atZero) (a : A.A) :
    jet A (onZero P A (P.sections.zero g) x) a =
      PowerSeries.map (actOn g).toRingEquiv.toRingHom (jet A x a) := by
  let y := onZero P A (P.sections.zero g) x
  let δ := (actOn g).toRingEquiv.toRingHom
  let f := (PowerSeries.map δ).comp (jet A x).toRingHom
  refine DFunLike.congr_fun (same_strings A (jet A y).toRingHom f y (jet_zero A y) ?_ ?_ ?_) a
  · intro b
    refine (mapped_zero δ _).trans ((congrArg δ (jet_zero A x b)).trans ?_)
    exact ((P.equivalence GenericSets.affine_sites).T A).zero g x b
  · intro c
    change jet A y (algebraMap L A.A c) = PowerSeries.map δ (jet A x (algebraMap L A.A c))
    rw [jet_const,jet_const,PowerSeries.map_C]
    exact congrArg _ ((actOn g).commutes c).symm
  · change jet A y (algebraMap Rₘ A.A (parameter U)) = PowerSeries.map δ
      (jet A x (algebraMap Rₘ A.A (parameter U)))
    rw [jet_X,jet_X,PowerSeries.map_X]


end BUFM.PoleProof.Fox.Kummer
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open AdjoinRoot Polynomial
variable {B R : Type u} [CommRing B] [CommRing R]
    {I : Ideal B} (hI : I^2=⊥) {a x y : B} {n : ℕ}

include hI in
theorem sq (hx : x ∈ I) (hy : y ∈ I) : x*y = 0 := by
  have h : x*y ∈ I*I := Ideal.mul_mem_mul hx hy
  rwa [←pow_two,hI,Ideal.mem_bot] at h

include hI in
theorem first_order (n : ℕ) (hx : x ∈ I) : (1+x)^n = 1+n*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    linear_combination (n:B) * sq hI hx hx

include hI in
theorem root_unique (hm : IsUnit (m:B)) (ha : IsUnit a) (hx : x^m=a)
    (hy : y^m=a) (h : Ideal.Quotient.mk I y = Ideal.Quotient.mk I x) : y=x := by
  have hu : IsUnit x := (isUnit_pow_iff (NeZero.ne m)).mp (by rwa [hx])
  obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp hu
  have hd : y*t-1 ∈ I := by
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,h,←map_mul,ht,sub_self]
  have e := first_order hI m hd
  rw [add_sub_cancel,mul_pow,hy,←hx,←mul_pow,ht,one_pow] at e
  have he : y*t = 1 := sub_eq_zero.mp (hm.mul_right_inj.mp (by
    rw [mul_zero]
    exact (add_left_cancel (e.symm.trans (add_zero _).symm))))
  calc
    y = y*(x*t) := by rw [ht,mul_one]
    _ = x := by rw [mul_left_comm,he,mul_one]

include hI in
theorem root_exists (hm : IsUnit (m:B)) (ha : IsUnit a)
    (h : Ideal.Quotient.mk I (x^m) = Ideal.Quotient.mk I a) :
    ∃ y, y^m = a ∧ Ideal.Quotient.mk I y = Ideal.Quotient.mk I x := by
  obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp ha
  obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp hm
  let u := 1 - x^m*t
  have hu : u ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    unfold u
    rw [map_sub,map_mul,h,←map_mul,ht,sub_self]
  have hv : c*u ∈ I := Ideal.mul_mem_left _ _ hu
  refine ⟨x*(1+c*u),?_,?_⟩
  · have e : x^m = a*(1-u) := by
      unfold u
      rw [sub_sub_cancel,mul_left_comm,ht,mul_one]
    rw [mul_pow,first_order hI m hv,←mul_assoc,hc,one_mul,e,mul_assoc,
      mul_comm (1-u),←sq_sub_sq,one_pow,pow_two,sq hI hu hu,sub_zero,mul_one]
  · rw [map_mul,map_add,map_one,Ideal.Quotient.eq_zero_iff_mem.mpr hv,add_zero,mul_one]


end BUFM.PoleProof.Fox.Kummer
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open AdjoinRoot Polynomial
variable {B R : Type u} [CommRing B] [CommRing R]
    {I : Ideal B} (hI : I^2=⊥) {a x y : B} {n : ℕ}
open Specialization.RadicalCover.Generic.Splitting

theorem rad_pow [Algebra R B] {z : R} (f : RootRing m z →ₐ[R] B) :
    f (radical m z)^m = algebraMap R B z := by
  rw [←map_pow,satisfies,f.commutes]

theorem radical_etale {z : R} (hm : IsUnit (m:R)) (hz : IsUnit z) :
    Algebra.FormallyEtale R (RootRing m z) := by
  constructor
  intro T _ _ J hJ
  have ht : IsUnit (m:T) := by simpa only [map_natCast] using hm.map (algebraMap R T)
  constructor
  · intro f g h
    refine AdjoinRoot.algHom_ext ?_
    exact root_unique hJ ht (hz.map (algebraMap R T)) (rad_pow g) (rad_pow f)
      (DFunLike.congr_fun h (radical m z))
  intro f
  obtain ⟨x,hx⟩ := Ideal.Quotient.mkₐ_surjective R J (f (radical m z))
  have he : Ideal.Quotient.mk J (x^m) = Ideal.Quotient.mk J (algebraMap R T z) := by
    change Ideal.Quotient.mkₐ R J _ = Ideal.Quotient.mkₐ R J _
    rw [map_pow,hx,rad_pow,AlgHom.commutes]
  obtain ⟨y,hy,e⟩ := root_exists hJ ht (hz.map (algebraMap R T)) he
  refine ⟨evaluate y hy,AdjoinRoot.algHom_ext ?_⟩
  change Ideal.Quotient.mk J (evaluate y hy (radical m z)) = _
  rw [evaluate_apply,e]
  exact hx

variable (L m)
def discRad := 1-(parameter U)^m

theorem discRad_unit : IsUnit (discRad L m) := by
  have h := (IsLocalization.Away.algebraMap_isUnit (S:=Rₘ) ((X:L[X])^m - 1)).neg
  rw [map_sub,map_pow,map_one,neg_sub] at h
  exact h

theorem discRad_m : IsUnit (m:Rₘ) := by
  have h : IsUnit (m:L) := isUnit_iff_ne_zero.mpr (NeZero.ne _)
  simpa only [map_natCast] using h.map (algebraMap L Rₘ)

def YCover : CoverOn U := by
  haveI : IsNoetherianRing Rₘ := IsLocalization.isNoetherianRing
    (Submonoid.powers ((X:L[X])^m - 1)) Rₘ inferInstance
  have h : (equation m (discRad L m)).Monic := monic_X_pow_sub_C _ (NeZero.pos m).ne'
  haveI := (powerBasis' h).finite
  haveI := Module.Free.of_basis (powerBasis' h).basis
  haveI : Algebra.Etale Rₘ (RootRing m (discRad L m)) :=
    ⟨radical_etale (discRad_m L m) (discRad_unit L m),
       Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  exact ⟨RootRing m (discRad L m)⟩


end BUFM.PoleProof.Fox.Kummer
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open BUFM.PoleProof.Branch

theorem slope {f : ℂ → ℂ}
    (hd : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ f z)
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), f z ^ m = 1 - (1-z^m)^m) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun z => f z / z) (𝓝[≠] 0) (𝓝 c) := by
  let F := fun z => f z / z
  let G := fun z : ℂ => ∑ i ∈ Finset.range m, (1-z^m)^i
  have hg : Continuous G := by unfold G;fun_prop
  have hg' : G 0 = m := by simp [G,zero_pow (NeZero.ne m)]
  have h : Tendsto (fun z => F z ^ m) (𝓝[≠] 0) (𝓝 (m:ℂ)) := by
    rw [←hg']
    refine (hg.continuousAt.continuousWithinAt).tendsto.congr' ?_
    filter_upwards [he,self_mem_nhdsWithin] with z hz hz'
    unfold F G
    rw [div_pow,hz,eq_div_iff (pow_ne_zero _ (show z ≠ 0 from hz'))]
    simpa only [sub_sub_cancel] using geom_sum_mul_neg (1-z^m) m
  have hl : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ F z := by
    filter_upwards [hd,self_mem_nhdsWithin] with z hz he
    exact hz.div differentiableAt_id (show z ≠ 0 from he)
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] 0) (fun z => ‖F z-F 0‖) := by
    refine isBoundedUnder_of_eventually_le (a:=‖(m:ℂ)‖+1) ?_
    filter_upwards [h.norm.eventually (gt_mem_nhds (lt_add_one _))] with z hz
    have hf : F 0 = 0 := div_zero _
    rw [hf,sub_zero]
    change ‖F z^m‖ < _ at hz
    rw [norm_pow] at hz
    rcases le_total 1 ‖F z‖ with h'|h'
    · exact (le_self_pow₀ h' (NeZero.ne m)).trans hz.le
    exact h'.trans (le_add_of_nonneg_left (norm_nonneg _))
  have ht := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hl hb
  refine ⟨_,?_,ht⟩
  intro e
  have h₀ := tendsto_nhds_unique (ht.pow m) h
  rw [e,zero_pow (NeZero.ne m)] at h₀
  exact NeZero.ne (m:ℂ) h₀.symm

theorem spin_leading {f : ℂ → ℂ} {δ : ℂ}
    (hd : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ f z)
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), f z ^ m = 1 - (1-z^m)^m)
    (hδ : ∃ᶠ z in 𝓝[≠] (0:ℂ), f ((root m).val*z) = δ*f z) :
    δ = (root m).val := by
  obtain ⟨c,hc,h⟩ := slope hd he
  apply mul_right_cancel₀ hc
  refine tendsto_nhds_unique_of_frequently_eq (h.const_mul δ)
    ((h.comp (scale_tendsto (root m))).const_mul (root m).val) ?_
  refine hδ.mono fun z hz => ?_
  change δ * (f z / z) = (root m).val * (f _ / ((root m).val*z))
  rw [hz,← mul_div_assoc,← mul_div_assoc]
  exact (mul_div_mul_left _ _ (root m).ne_zero).symm


end BUFM.PoleProof.Fox.Kummer
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open BUFM.PoleProof.Branch
variable {Y : Type v} [TopologicalSpace Y] {S : Type w}
    {V W : Set ℂ} {p : Y → ℂ} {σ : Equiv.Perm S} (B : Sheets σ p V W)
    {F : Y → ℂ} (hF : Continuous F) (hY : ∀ y, F y ^ m = 1-(p y)^m) (h0 : ∀ y, F y ≠ 0)

include hF hY h0 in
theorem sheet_ratio (x : S) (t : V) :
    F (B.main (σ x) t) / F (B.main x t) = F (B.start (σ x)) / F (B.start x) := by
  let f := fun z : V => F (B.main (σ x) z) / F (B.main x z)
  have hc : Continuous f := (hF.comp (B.main _).continuous).div
    (hF.comp (B.main _).continuous) (fun _ => h0 _)
  have hp : (Polynomial.X^m-(1:Polynomial ℂ)) ≠ 0 :=
    by simpa using (Polynomial.monic_X_pow_sub_C (1:ℂ) (NeZero.ne m)).ne_zero
  have ht : (Set.range f).Finite := by
    apply (Polynomial.finite_setOf_isRoot hp).subset
    rintro _ ⟨s,rfl⟩
    rw [Set.mem_setOf,Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_one,sub_eq_zero]
    unfold f
    rw [div_pow,div_eq_iff (pow_ne_zero _ (h0 _)),one_mul,hY,hY,B.main_proj,B.main_proj]
  haveI := B.sectors.pu
  have h := finite_constant hc ht (ContinuousMap.id V) t ⟨0,B.sectors.origin⟩
  change f t = f ⟨0,B.sectors.origin⟩ at h
  unfold f at h
  rwa [B.marked,B.marked] at h

include hF hY h0 in
theorem periphery (s : S) (hσ : σ^m = 1)
    (hd : ∀ t : ℂ, ∀ f : ℂ → Y, ContinuousAt f t → (∀ᶠ z in 𝓝 t, p (f z) = z) →
      DifferentiableAt ℂ (fun z => F (f z)) t) :
    F (B.start (σ s)) / F (B.start s) = (root m).val := by
  have h := route_diff (n:=m) hσ B.matching (B.local_diff hd) s
  refine spin_leading h ?_ ?_
  · filter_upwards [route_proj (n:=m) (σ:=σ) B.proj] with z hz
    rw [hY,hz]
    rfl
  refine (Horizon.frequent_axis.and_eventually
    ((show ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 from self_mem_nhdsWithin).and (((pow_tendsto m).eventually B.sectors.near).filter_mono
      nhdsWithin_le_nhds))).mono ?_
  rintro z ⟨hz,hz',ht⟩
  have he := Complex.mem_slitPlane_iff.mpr (Or.inl (Horizon.axis_iff.mp (Horizon.axis_pow hz m)).1)
  rw [route_turn hσ (show z ≠ 0 from hz'),route,route,if_pos he,if_pos he,
    ←tag_commute (proj:=σ) (τ:=σ) (σ:=σ) (fun _ => rfl)]
  have hj : σ^(Branch.exponent m (1:ℂ)) = 1 := by
    obtain ⟨i,hi⟩ := (Branch.primitive (n:=m)).dvd_of_pow_eq_one
      (Branch.exponent m 1) (Branch.exp_pow (one_pow m : (1:ℂ)^m=1))
    rw [hi,pow_mul,hσ,one_pow]
  rw [Horizon.positive_principal hz,Branch.tag,div_self hz',hj,Equiv.Perm.one_apply,
    Sheets.c,Sheets.c,line,total_val (ht.1 he),total_val (ht.1 he)]
  exact (div_eq_iff (h0 _)).mp (sheet_ratio B hF hY h0 _ _)


end BUFM.PoleProof.Fox.Kummer
end

#print axioms BUFM.PoleProof.Fox.Kummer.periphery
