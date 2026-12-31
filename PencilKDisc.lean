import PencilCurveGalois
import PencilTangentMonodromy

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

open Polynomial
variable (L m)
def centre : Rₘ →+* K := ((chosen L m).evaluate (initial L m)).toRingHom
def poly : L[X] →+* K := (centre L m).comp (algebraMap L[X] Rₘ)

theorem poly_C (a : L) : poly L m (C a) = algebraMap L K a := by
  change centre L m (algebraMap L[X] Rₘ (algebraMap L L[X] a)) = _
  rw [← IsScalarTower.algebraMap_apply L L[X] Rₘ]
  exact ((chosen L m).evaluate (initial L m)).commutes a

theorem poly_X : poly L m X = 0 := by
  exact ((chosen L m).evaluate_X (initial L m)).trans (map_zero _)

theorem at_unit : IsUnit (Split.shift (poly L m) (X^m-1)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,← RingHom.comp_apply,Split.shift_constant]
  exact (IsLocalization.Away.algebraMap_isUnit (S:=Rₘ) ((X:L[X])^m-1)).map (centre L m)

def coord : Rₘ →+* Sₘ := IsLocalization.Away.lift ((X:L[X])^m-1) (at_unit L m)

theorem coord_poly (f : L[X]) : coord L m (algebraMap L[X] Rₘ f) = Split.shift (poly L m) f :=
  IsLocalization.Away.lift_eq _ _ f

theorem coord_const (a : L) :
    coord L m (algebraMap L Rₘ a) = PowerSeries.C K (algebraMap L K a) := by
  rw [IsScalarTower.algebraMap_apply L L[X],coord_poly]
  change ((taylor (poly L m X) (Polynomial.map ((poly L m).comp C) (C a)) : K[X]) : Sₘ) = _
  simp [poly_C]

theorem coord_X : coord L m (ComplexPoints.parameter U) = PowerSeries.X := by
  rw [ComplexPoints.parameter,coord_poly]
  change ((taylor (poly L m X) (Polynomial.map ((poly L m).comp C) X) : K[X]) : Sₘ) = _
  simp [poly_X]

theorem coord_inj : Injective (coord L m) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers ((X:L[X])^m-1))]
  intro x y
  refine ⟨congrArg _,?_⟩
  rw [coord_poly,coord_poly]
  exact fun h => congrArg (algebraMap L[X] Rₘ) (Split.shift_injective _ h)

theorem coord_zero : (PowerSeries.constantCoeff K).comp (coord L m) = centre L m := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ((X:L[X])^m-1))
  apply RingHom.ext
  intro x
  change PowerSeries.constantCoeff K (coord L m (algebraMap L[X] Rₘ x)) = poly L m x
  rw [coord_poly,← RingHom.comp_apply,Split.shift_constant]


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
local instance discAlg : Algebra Rₘ Sₘ := (coord L m).toAlgebra
local instance closedAlg : Algebra Rₘ K := (centre L m).toAlgebra

variable (L m)
def specialize : Sₘ →ₐ[Rₘ] K :=
  { PowerSeries.constantCoeff K with commutes' := fun r => DFunLike.congr_fun (coord_zero L m) r }
variable {L m}
def jet : A.atZero ≃ (A.A →ₐ[Rₘ] Sₘ) :=
  (Split.points Split.disc_split (specialize L m)).symm

theorem jet_zero (x : A.atZero) (a : A.A) :
    PowerSeries.constantCoeff K (jet A x a) = x a :=
  DFunLike.congr_fun ((jet A).symm_apply_apply x) a

theorem jet_unique (x : A.atZero) (f : A.A →ₐ[Rₘ] Sₘ)
    (hf : ∀ a, PowerSeries.constantCoeff K (f a) = x a) : jet A x = f :=
  (jet A).apply_eq_iff_eq_symm_apply.mpr (AlgHom.ext fun a => (hf a).symm)

theorem jet_right (x : A.atZero) (r : Rₘ) :
    jet A x (algebraMap Rₘ A.A r) = coord L m r := (jet A x).commutes r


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

variable {D : Type u} [Field D] [Algebra (chosen L m).R D]
    (j : PowerSeries (AlgebraicClosure L) →ₐ[(chosen L m).R] D) (i : (chosen L m).Ω →ₐ[(chosen L m).R] D)

def cross : (A.A →ₐ[Rₘ] Ωₘ) ≃ A.atZero :=
  Split.through_disc j i (specialize L m) Split.generic_split Split.disc_split

theorem cross_eval (x : A.A →ₐ[Rₘ] Ωₘ) (a : A.A) :
    i (x a) = j (jet A (cross A j i x) a) := by
  let p := Split.points (A:=A.A) Split.disc_split j
  let r := Split.points (A:=A.A) Split.disc_split (specialize L m)
  change i (x a) = j (r.symm (r (p.symm (i.comp x))) a)
  rw [Equiv.symm_apply_apply]
  exact DFunLike.congr_fun (p.apply_symm_apply (i.comp x)).symm a

def toPoint : (fibre U).obj A ≃ A.atZero := Equiv.ulift.trans (cross A j i)

theorem toPoint_natural (B : CoverOn U) (f : A ⟶ B) (x : (fibre U).obj A) :
    toPoint B j i ((fibre U).map f x) = push f (toPoint A j i x) :=
  Split.natural j i (specialize L m) Split.generic_split Split.disc_split
    Split.generic_split Split.disc_split (show B.A →ₐ[Rₘ] A.A from f)
    (show ULift.{u+1} (A.A →ₐ[Rₘ] Ωₘ) from x).down

def adjust : Aut (fibre U) :=
  NatIso.ofComponents (fun B => FintypeCat.equivEquivIso
    ((P.paths.zero.atPoint B).trans (toPoint B j i).symm)) (by
    intro B C f
    apply FintypeCat.hom_ext
    intro x
    apply (toPoint C j i).injective
    change toPoint C j i ((toPoint C j i).symm (P.paths.zero.atPoint C ((fibre U).map f x))) =
      toPoint C j i ((fibre U).map f ((toPoint B j i).symm (P.paths.zero.atPoint B x)))
    rw [Equiv.apply_symm_apply,toPoint_natural,Equiv.apply_symm_apply,P.paths.zero.natural])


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
variable {D : Type u} [Field D] [Algebra (chosen L m).R D]
    (j : PowerSeries (AlgebraicClosure L) →ₐ[(chosen L m).R] D)
    (i : (chosen L m).Ω →ₐ[(chosen L m).R] D)

abbrev quotient : (Ωₘ ≃ₐ[Rₘ] Ωₘ) →* P.Γ :=
  (P.equivalence GenericSets.affine_sites).genericMap

theorem onto : Surjective (quotient P) :=
  (P.equivalence GenericSets.affine_sites).surjection.onto

theorem go (σ : Ωₘ ≃ₐ[Rₘ] Ωₘ) (x : A.atZero) (a : A.A) :
    σ (Tangent.generic P A x a) = Tangent.generic P A (onZero P A (quotient P σ) x) a :=
  (P.equivalence GenericSets.affine_sites).atGeneric σ A x a

theorem from_zero (x : A.atZero) :
    cross A j i (Tangent.generic P A (onZero P A (P.identify.symm (adjust P j i)) x)) = x := by
  change toPoint A j i (P.paths.fromZero A (onZero P A _ x)) = x
  change toPoint A j i (P.paths.fromZero A ((P.paths.fromZero A).symm
    (P.identify (P.identify.symm (adjust P j i)) • P.paths.fromZero A x))) = x
  rw [Equiv.apply_symm_apply,ContinuousMulEquiv.apply_symm_apply]
  change toPoint A j i ((toPoint A j i).symm (P.paths.zero.atPoint A (P.paths.fromZero A x))) = x
  rw [Equiv.apply_symm_apply]
  exact (P.paths.zero.atPoint A).apply_symm_apply x

include i in
theorem aligned : ∃ t : Ωₘ →ₐ[Rₘ] D, ∀ (B : CoverOn U) (x : B.atZero) (a : B.A),
    t (Tangent.generic P B x a) = j (jet B x a) := by
  obtain ⟨σ,hσ⟩ := onto P (P.identify.symm (adjust P j i))
  refine ⟨i.comp σ.toAlgHom,fun B x a => ?_⟩
  change i (σ (Tangent.generic P B x a)) = _
  rw [go,hσ,cross_eval,from_zero]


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

variable {E : Type u} [Field E] [Algebra L E] [FiniteDimensional L E]
theorem cst_of_algebraic (f : E →+* Sₘ)
    (hf : ∀ a, f (algebraMap L E a) = PowerSeries.C K (algebraMap L K a)) (z : E) :
    f z = PowerSeries.C K (PowerSeries.constantCoeff K (f z)) := by
  have h : IsIntegral K (f z) := IsIntegral.map_of_comp_eq (algebraMap L K) f
    (RingHom.ext fun a => (hf a).symm) (Algebra.IsIntegral.isIntegral z)
  let B := Algebra.adjoin K ({f z}:Set Sₘ)
  haveI : Module.Finite K B := Algebra.finite_adjoin_simple_of_isIntegral h
  obtain ⟨a,ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=K) («K»:=B)).surjective
    (⟨f z,Algebra.subset_adjoin (Set.mem_singleton _)⟩ : B)
  have he : PowerSeries.C K a = f z := congrArg Subtype.val ha
  rw [← he,PowerSeries.constantCoeff_C]

theorem jet_chart (v : E →ₐ[L] K) (a : E) :
    jet (constant U E) (P.paths.zero.atPoint _ (chart U E v)) ((1:Rₘ) ⊗ₜ[L] a) =
      PowerSeries.C K (v a) := by
  let x := P.paths.zero.atPoint _ (chart U E v)
  let j := jet (constant U E) x
  let f := j.toRingHom.comp (Algebra.TensorProduct.includeRight :
    E →ₐ[L] Rₘ ⊗[L] E).toRingHom
  have e (c : L) : f (algebraMap L E c) = PowerSeries.C K (algebraMap L K c) := by
    change j ((1:Rₘ) ⊗ₜ[L] algebraMap L E c) = _
    have he : (1:Rₘ) ⊗ₜ[L] (algebraMap L E c) = (algebraMap L Rₘ c) ⊗ₜ[L] (1:E) := by
      rw [Algebra.algebraMap_eq_smul_one,TensorProduct.tmul_smul,TensorProduct.smul_tmul',
        ← Algebra.algebraMap_eq_smul_one]
    rw [he]
    exact (jet_right (constant U E) x (algebraMap L Rₘ c)).trans (coord_const L m c)
  refine (cst_of_algebraic f e a).trans (congrArg _ ?_)
  exact (jet_zero (constant U E) x _).trans
    (P.paths.compatible (selfView L) 0 (initial L m) E v a)


end BUFM.PoleProof.Fox.Kummer
end

#print axioms BUFM.PoleProof.Fox.Kummer.aligned
