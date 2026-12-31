import PencilJSplit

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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open Matrix Module BUFM.PositiveBG
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.Analytic Meridians.ComplexPoints
open scoped ComplexConjugate TensorProduct Polynomial
open Compass Analytic.Radial
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open RH Realization
open Reduction Primes
namespace Spin
variable {m : ℕ} [NeZero m] {L K : Type u} [Field L] [NumberField L]
   [Field K] [Algebra L K] [FiniteDimensional L K] (R : Base L m) (T : Base K m)
   {z : K} (hz : z ^ m = 1)

def scale (h : z^m = 1) : R.R →+* T.R :=
  IsLocalization.Away.lift ((Polynomial.X:L[X])^m-1)
    (g:=Polynomial.eval₂RingHom ((algebraMap K T.R).comp (algebraMap L K))
      (algebraMap K T.R z * ComplexPoints.parameter T)) (by
      rw [map_sub,map_pow,map_one,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
        mul_pow,←map_pow,h,map_one,one_mul]
      simpa only [map_sub,map_pow,map_one,ComplexPoints.parameter] using
        (IsLocalization.Away.algebraMap_isUnit (S:=T.R) ((Polynomial.X:K[X])^m-1)))

theorem scale_poly (f : L[X]) : scale R T hz (algebraMap L[X] R.R f) =
    f.eval₂ ((algebraMap K T.R).comp (algebraMap L K))
      (algebraMap K T.R z * ComplexPoints.parameter T) :=
  IsLocalization.Away.lift_eq _ _ _

theorem scale_constant (a : L) : scale R T hz (algebraMap L R.R a) =
    algebraMap K T.R (algebraMap L K a) := by
  rw [IsScalarTower.algebraMap_apply L L[X] R.R]
  change scale R T hz (algebraMap L[X] R.R (Polynomial.C a)) = _
  rw [scale_poly,Polynomial.eval₂_C]
  rfl

theorem scale_parameter : scale R T hz (ComplexPoints.parameter R) =
    algebraMap K T.R z * ComplexPoints.parameter T := by
  rw [ComplexPoints.parameter,scale_poly,Polynomial.eval₂_X]

local instance scaleAlg (hz : z^m = 1) : Algebra R.R T.R := (scale R T hz).toAlgebra
variable (A : CoverOn R)

def spinCover (h : z^m = 1) : CoverOn T := by
  letI := scaleAlg R T h
  exact ⟨T.R ⊗[R.R] A.A⟩

def shifted (h : z^m = 1) := Restriction.forget R (spinCover R T A h)

end Spin

end General
end Jacobi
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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open Matrix Module BUFM.PositiveBG
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.Analytic Meridians.ComplexPoints
open scoped ComplexConjugate TensorProduct Polynomial
open Compass Analytic.Radial
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open RH Realization
open Reduction Primes
namespace Spin
variable {m : ℕ} [NeZero m] {L K : Type u} [Field L] [NumberField L]
   [Field K] [Algebra L K] [FiniteDimensional L K] (R : Base L m) (T : Base K m)
   {z : K} (hz : z ^ m = 1)

variable (A : CoverOn R) (j : K →ₐ[L] AlgebraicClosure L)

def upT : T.R →+* AlgebraicClosure L := Coords.value m T.R j.toRingHom 0 (Coords.origin m _)

theorem upT_const (u : K) : upT T j (algebraMap K T.R u) = j u := by
  rw [IsScalarTower.algebraMap_apply K K[X] T.R]
  change upT T j (algebraMap K[X] T.R (Polynomial.C u)) = _
  rw [upT,Coords.value_poly,Polynomial.eval₂_C]
  rfl

theorem upT_zero : upT T j (ComplexPoints.parameter T) = 0 := by
  rw [upT,ComplexPoints.parameter,Coords.value_poly,Polynomial.eval₂_X]

theorem upT_map (x : A.atZero) :
    (upT T j).comp (scale R T hz) =
      ((A.coordinate (initial L m) x).val.toRingHom).comp (algebraMap R.R A.A) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ((Polynomial.X:L[X])^m-1))
  apply Polynomial.ringHom_ext
  · intro a
    have he : algebraMap L[X] R.R (Polynomial.C a) = algebraMap L R.R a :=
      (IsScalarTower.algebraMap_apply L L[X] R.R a).symm
    simp only [RingHom.comp_apply,he,scale_constant,upT_const,j.commutes]
    exact ((A.coordinate (initial L m) x).val.commutes a).symm
  · change upT T j (scale R T hz (ComplexPoints.parameter R)) =
      (A.coordinate (initial L m) x).val (algebraMap R.R A.A (ComplexPoints.parameter R))
    rw [scale_parameter,map_mul,upT_zero,mul_zero]
    exact ((A.coordinate (initial L m) x).prop.trans (map_zero _)).symm

def up (h : z^m = 1) (x : A.atZero) : (spinCover R T A h).A →+* AlgebraicClosure L := by
  letI := scaleAlg R T h
  let g := (A.coordinate (initial L m) x).val
  letI := (g.toRingHom.comp (algebraMap R.R A.A)).toAlgebra
  let f : T.R →ₐ[R.R] AlgebraicClosure L :=
    { upT T j with commutes' := fun r => DFunLike.congr_fun (upT_map R T h A j x) r }
  let k : A.A →ₐ[R.R] AlgebraicClosure L := { g.toRingHom with commutes' := fun _ => rfl }
  exact (Algebra.TensorProduct.lift f k (fun _ _ => Commute.all _ _)).toRingHom

theorem up_pure (x : A.atZero) (s : T.R) (a : A.A) :
    letI := scaleAlg R T hz
    up R T A j hz x (s ⊗ₜ[R.R] a) = upT T j s * (A.coordinate (initial L m) x).val a := rfl

theorem up_left (x : A.atZero) (s : T.R) :
    up R T A j hz x (algebraMap T.R _ s) = upT T j s := by
  have h := up_pure R T hz A j x s 1
  rw [map_one,mul_one] at h
  exact h

def lift (h : z^m = 1) (x : A.atZero) : (shifted R T A h).atZero := by
  let y : (shifted R T A h).A →ₐ[L] AlgebraicClosure L :=
    { up R T A j h x with
      commutes' := by
        intro a
        change up R T A j h x (algebraMap L (Restriction.forget R (spinCover R T A h)).A a) = _
        rw [Restriction.constants]
        change up R T A j h x (algebraMap T.R _ (algebraMap K T.R (algebraMap L K a))) = _
        rw [up_left,upT_const,j.commutes] }
  refine ((shifted R T A h).coordinate (initial L m)).symm ⟨y,?_⟩
  change up R T A j h x (algebraMap R.R (Restriction.forget R (spinCover R T A h)).A
    (ComplexPoints.parameter R)) = algebraMap L (AlgebraicClosure L) 0
  rw [Restriction.variable_eq,up_left,upT_zero,map_zero]

end Spin

end General
end Jacobi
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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open Matrix Module BUFM.PositiveBG
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.Analytic Meridians.ComplexPoints
open scoped ComplexConjugate TensorProduct Polynomial
open Compass Analytic.Radial
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open RH Realization
open Reduction Primes
namespace Spin
variable {m : ℕ} [NeZero m] {L K : Type u} [Field L] [NumberField L]
   [Field K] [Algebra L K] [FiniteDimensional L K] (R : Base L m) (T : Base K m)
   {z : K} (hz : z ^ m = 1)

variable (A : CoverOn R) (j : K →ₐ[L] AlgebraicClosure L)

def right (h : z^m = 1) : A.A →+* (spinCover R T A h).A := by
  letI := scaleAlg R T h
  exact Algebra.TensorProduct.includeRight.toRingHom

theorem up_right (x : A.atZero) (a : A.A) :
    up R T A j hz x (right R T A hz a) = (A.coordinate (initial L m) x).val a := by
  have h := up_pure R T hz A j x 1 a
  rw [map_one,one_mul] at h
  exact h

theorem lift_eval (x : A.atZero) (a : (spinCover R T A hz).A) :
    ((shifted R T A hz).coordinate (initial L m) (lift R T A j hz x)).val a =
      up R T A j hz x a := rfl

theorem lift_injective : Injective (lift R T A j hz) := by
  intro x y e
  apply (A.coordinate (initial L m)).injective
  apply Subtype.ext
  apply AlgHom.ext
  intro a
  rw [←up_right R T hz A j,←up_right R T hz A j,←lift_eval,←lift_eval,e]

theorem right_over (r : R.R) :
    right R T A hz (algebraMap R.R A.A r) =
      algebraMap T.R (spinCover R T A hz).A (scale R T hz r) := by
  letI := scaleAlg R T hz
  exact Algebra.TensorProduct.includeRight.commutes r

theorem right_constant (a : L) :
    right R T A hz (algebraMap L A.A a) =
      algebraMap K (spinCover R T A hz).A (algebraMap L K a) := by
  change right R T A hz (algebraMap R.R A.A (algebraMap L R.R a)) = _
  rw [right_over,scale_constant]
  rfl

def down (h : z^m = 1) {b : K →+* ℂ} (x : Point b (spinCover R T A h)) :
    Point (b.comp (algebraMap L K)) A where
  value := x.value.comp (right R T A h)
  over a := by
    rw [RingHom.comp_apply,right_constant,x.over]
    rfl

theorem down_cont (b : K →+* ℂ) : Continuous (down R T A hz (b:=b)) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun y => Point.at_element (B:=spinCover R T A hz) (b:=b) (right R T A hz y)

theorem down_coord {b : K →+* ℂ} (x : Point b (spinCover R T A hz)) :
    (down R T A hz x).coord = b z * x.coord := by
  change x.value (right R T A hz (algebraMap R.R A.A (ComplexPoints.parameter R))) = _
  rw [right_over,scale_parameter,map_mul,map_mul]
  change x.value (algebraMap K _ z) * _ = _
  rw [x.over];rfl

def downZero (h : z^m = 1) (b : K →+* ℂ) :
    Restriction.atComplex T b (spinCover R T A h) →
      Restriction.atComplex R (b.comp (algebraMap L K)) A :=
  fun x => ⟨down R T A h x.val,
    (down_coord R T h A x.val).trans ((congrArg (b z * ·) x.prop).trans (mul_zero _))⟩

end Spin

end General
end Jacobi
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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open Matrix Module BUFM.PositiveBG
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.Analytic Meridians.ComplexPoints
open scoped ComplexConjugate TensorProduct Polynomial
open Compass Analytic.Radial
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open RH Realization
open Reduction Primes
namespace Spin
variable {m : ℕ} [NeZero m] {L K : Type u} [Field L] [NumberField L]
   [Field K] [Algebra L K] [FiniteDimensional L K] (R : Base L m) (T : Base K m)
   {z : K} (hz : z ^ m = 1)

variable (A : CoverOn R) (j : K →ₐ[L] AlgebraicClosure L)

theorem fixed_t (b : K →+* ℂ) (B : CoverOn T) (x : Restriction.atComplex T b B) :
    x.val.value.comp (algebraMap T.R B.A) =
      Coords.value m T.R b 0 (Coords.origin m _) := by
  apply Coords.value_of
  · intro k
    have ht : algebraMap K[X] T.R (Polynomial.C k) = algebraMap K T.R k :=
      (IsScalarTower.algebraMap_apply K K[X] T.R k).symm
    rw [RingHom.comp_apply,ht]
    exact x.val.over k
  · exact x.prop

theorem downZero_injective (b : K →+* ℂ) :
    Injective (downZero R T A hz b) := by
  intro x y he
  apply Subtype.ext
  apply Point.ext
  change ∀ a : (spinCover R T A hz).A, x.val.value a = y.val.value a
  letI := scaleAlg R T hz
  intro a
  change T.R ⊗[R.R] A.A at a
  induction a using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul t a =>
    have ht : x.val.value (algebraMap T.R _ t) = y.val.value (algebraMap T.R _ t) :=
      DFunLike.congr_fun ((fixed_t T b _ x).trans (fixed_t T b _ y).symm) t
    have ha : x.val.value (right R T A hz a) = y.val.value (right R T A hz a) :=
      congrArg (fun z => z.val.value a) he
    have e : t ⊗ₜ[R.R] a = algebraMap T.R (spinCover R T A hz).A t * right R T A hz a := by
      change _ = (t ⊗ₜ[R.R] (1:A.A)) * ((1:T.R) ⊗ₜ[R.R] a)
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [e,map_mul,map_mul,ht,ha]

end Spin

end General
end Jacobi
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Jacobi.General.Spin.downZero_injective
