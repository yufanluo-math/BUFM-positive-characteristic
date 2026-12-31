import CoreBatch10019
import CoreBatch10879
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas





/-! # Assembling the Hodge terms on the Dwork line -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal.Ground.Projective
open Module BUFM.FibreDimension
open scoped TensorProduct
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 450000

structure Piece (A H : Type u) [CommRing A] [CommGroup H] where
  V : Type u
  [add : AddCommGroup V]
  [module : Module A V]
  [finite : Module.Finite A V]
  action : H →* Module.End A V

attribute [instance] Piece.add Piece.module Piece.finite

namespace Piece
variable {A H : Type u} [CommRing A] [CommGroup H] {k : ℕ}
variable (P : Fin k → Piece A H)

abbrev total := (i : Fin k) → (P i).V

def diagonal (g : H) : Module.End A (total P) where
  toFun v i := (P i).action g (v i)
  map_add' x y := funext fun i ↦ map_add ((P i).action g) (x i) (y i)
  map_smul' a x := funext fun i ↦ map_smul ((P i).action g) a (x i)

def representation : H →* Module.End A (total P) where
  toFun := diagonal P
  map_one' := by
    apply LinearMap.ext
    intro x
    funext i
    change (P i).action 1 (x i) = x i
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    funext i
    change (P i).action (g*h) (x i) = (P i).action g ((P i).action h (x i))
    rw [map_mul]
    rfl

def projection (j : ℤ) : Module.End A (total P) where
  toFun v i := if j = (i.val:ℤ) then v i else 0
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp

theorem square (j : ℤ) : projection P j * projection P j = projection P j := by
  apply LinearMap.ext
  intro v
  funext i
  by_cases h : j = (i.val:ℤ) <;> simp [Module.End.mul_apply,projection,h]

theorem orthogonal (j l : ℤ) (h : j ≠ l) : projection P j * projection P l = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  by_cases hj : j = (i.val:ℤ)
  · have hl : l ≠ (i.val:ℤ) := fun he ↦ h (hj.trans he.symm)
    simp [Module.End.mul_apply,projection,hl]
  simp [Module.End.mul_apply,projection,hj]

theorem preserves (j : ℤ) (g : H) :
    projection P j * representation P g = representation P g * projection P j := by
  apply LinearMap.ext
  intro v
  funext i
  by_cases h : j = (i.val:ℤ) <;>
    simp [Module.End.mul_apply,projection,representation,diagonal,h]

variable {N : Type u} [Field N] {m : ℕ} [NeZero m]
variable (Q : Fin (m-1) → Piece (Line N m) H)

def sequence : Prop :=
  letI := lineDomain N m
  FibreSequence (Line N m) (total Q)

theorem free_total (h : sequence Q) : Module.Free (Line N m) (total Q) := by
  letI := lineDomain N m
  letI := pid N m
  exact FibreSequence.free h

def graded (h : sequence Q) : Graded (Line N m) H where
  V := total Q
  proj := by
    haveI := free_total Q h
    infer_instance
  ρ := representation Q
  d := projection Q
  sq := square Q
  disjoint := orthogonal Q
  commute := preserves Q

/-- Once freeness is known, every reduction map satisfying the exactness
condition induces an isomorphism. No flat base change at a closed point
is assumed. -/
theorem specialization [IsDomain A] [IsPrincipalIdealRing A]
    (h : FibreSequence A (total P)) (I : Ideal A) [I.IsMaximal]
    (a : A) (ha : a ∈ I)
    (f : total P →ₗ[A] (Fin (finrank (FractionRing A) (FractionRing A ⊗[A] total P)) → A ⧸ I))
    (he : ∀ x, f x = 0 → ∃ y, a • y = x) :
    Function.Bijective (f.liftBaseChange (A ⧸ I)) := by
  letI : Field (A ⧸ I) := Ideal.Quotient.field I
  haveI := h.free
  haveI := finite_change (R:=A) (M:=total P) (A ⧸ I)
  have hi := lift_injective I f a ha he
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_pi,Fintype.card_fin,Module.finrank_baseChange,Module.finrank_baseChange])).mp hi⟩

end Piece
end BUFM.Dwork.DualPair.Integral.Diagonal.Ground.Projective
end
