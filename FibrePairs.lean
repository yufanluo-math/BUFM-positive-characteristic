import CoreBatch10025



/-! # Addition on the fibres of a finite étale group over the punctured line

A natural transformation on fibre functors respects every binary operation
defined on the cover. This uses both projections of the tensor product.
-/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.FibrePairs
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000

variable {K H L : Type u} [Field K] [Field H] [Field L] [Algebra K H] [Algebra K L]
    {m : ℕ} {U : Base K m} {t : H} {s : L} {ht : t^m ≠ 1} {hs : s^m ≠ 1}
    (C : CoverOn U)

def square : CoverOn U where
  A := C.A ⊗[U.R] C.A
  etale := Algebra.Etale.comp U.R C.A _

def fst : square C ⟶ C :=
  Algebra.TensorProduct.includeLeft (R:=U.R) (S:=U.R) (A:=C.A) (B:=C.A)

def snd : square C ⟶ C :=
  Algebra.TensorProduct.includeRight (R:=U.R) (A:=C.A) (B:=C.A)

def pair (x y : C.fibre ht) : (square C).fibre ht := by
  letI := (U.evaluate ht).toRingHom.toAlgebra
  exact Algebra.TensorProduct.lift x y (fun _ _ ↦ Commute.all _ _)

theorem left (x y : C.fibre ht) : push (fst C) (pair C x y) = x := by
  letI := (U.evaluate ht).toRingHom.toAlgebra
  apply points_equal
  intro z
  change (Algebra.TensorProduct.lift x y (fun _ _ ↦ Commute.all _ _))
    (z ⊗ₜ[U.R] (1:C.A)) = x z
  rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one]

theorem right (x y : C.fibre ht) : push (snd C) (pair C x y) = y := by
  letI := (U.evaluate ht).toRingHom.toAlgebra
  apply points_equal
  intro z
  change (Algebra.TensorProduct.lift x y (fun _ _ ↦ Commute.all _ _))
    ((1:C.A) ⊗ₜ[U.R] z) = y z
  rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]

theorem unique {x y : (square C).fibre ht}
    (a : push (fst C) x = push (fst C) y)
    (b : push (snd C) x = push (snd C) y) : x = y := by
  letI := (U.evaluate ht).toRingHom.toAlgebra
  have e (z : C.A) : x (z ⊗ₜ[U.R] (1:C.A)) = y (z ⊗ₜ[U.R] (1:C.A)) :=
    DFunLike.congr_fun a z
  have f (z : C.A) : x ((1:C.A) ⊗ₜ[U.R] z) = y ((1:C.A) ⊗ₜ[U.R] z) :=
    DFunLike.congr_fun b z
  apply points_equal
  intro z
  change C.A ⊗[U.R] C.A at z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x₁ x₂ h k => rw [map_add,map_add,h,k]
  | tmul w v =>
    have h : (w ⊗ₜ[U.R] v) = (w ⊗ₜ[U.R] (1:C.A)) * ((1:C.A) ⊗ₜ[U.R] v) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [h,map_mul,map_mul,e,f]

theorem natural (f : ∀ D : CoverOn U, D.fibre ht → D.fibre hs)
    (h : ∀ {B D : CoverOn U} (j : B ⟶ D) (z : B.fibre ht), f D (push j z) = push j (f B z))
    (δ : square C ⟶ C) (x y : C.fibre ht) :
    f C (push δ (pair C x y)) = push δ (pair C (f C x) (f C y)) := by
  rw [h]
  apply congrArg (push δ)
  apply unique
  · rw [← h,left,left]
  · rw [← h,right,right]

theorem move_add (g : GK H) (δ : square C ⟶ C) (x y : C.fibre ht) :
    move g (push δ (pair C x y)) = push δ (pair C (move g x) (move g y)) :=
  natural C (ht:=ht) (hs:=ht) (fun _ ↦ move g) (fun _ _ ↦ rfl) δ x y

theorem one (x : C.fibre ht) : move 1 x = x := points_equal fun _ ↦ rfl

theorem mul (g h : GK H) (x : C.fibre ht) :
    move (g*h) x = move g (move h x) := points_equal fun _ ↦ rfl

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.FibrePairs
