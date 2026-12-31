import HighestFlagVector
import Mathlib.Algebra.Field.ULift
import Mathlib.LinearAlgebra.Span.Basic





/-! # Coefficient functions of the highest weight line

We use left translates and test the highest weight on the right.
All factors are indexed by the embeddings of the totally real field. -/
noncomputable section
namespace BUFM.DefiniteWeight
open Matrix
open scoped BigOperators
universe u
set_option maxHeartbeats 1800000
variable {n : ℕ} {T : Type u} [Fintype T]

abbrev Places (T : Type u) (n : ℕ) := T → GL (Fin n) ℂ

def highest (a : T → Fin n → ℤ) (g : Places T n) : ULift.{u} ℂ :=
  ⟨∏ t, vector (a t) (g t)⟩

def character (a : T → Fin n → ℤ) (b : Places T n) : ULift.{u} ℂ :=
  ⟨∏ t, ∏ i, (b t).val i i ^ a t i⟩

theorem highest_one (a : T → Fin n → ℤ) : highest a 1 = 1 := by
  change ULift.up (∏ t, vector (a t) 1) = ULift.up (1 : ℂ)
  simp [unit_value]

theorem highest_zero {a : T → Fin n → ℤ} (ha : ∀ t i, a t i = 0) (g : Places T n) :
    highest a g = 1 := by
  change ULift.up (∏ t, vector (a t) (g t)) = ULift.up (1 : ℂ)
  exact congrArg ULift.up (Finset.prod_eq_one (fun t _ ↦ vector_zero (ha t) _))

def Upper (b : Places T n) : Prop := ∀ t, (b t).val.BlockTriangular id

theorem highest_upper (a : T → Fin n → ℤ) (g b : Places T n) (hb : Upper b) :
    highest a (g*b) = character a b * highest a g := by
  apply ULift.ext
  change ∏ t, vector (a t) (g t * b t) =
    (∏ t, ∏ i, (b t).val i i ^ a t i) * ∏ t, vector (a t) (g t)
  rw [mul_comm,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun t _ ↦ vector_upper _ _ _ (hb t))

def coefficients (a : T → Fin n → ℤ) : Submodule (ULift.{u} ℂ) (Places T n → ULift.{u} ℂ) :=
  Submodule.span _ (Set.range fun x : Places T n ↦ fun g ↦ highest a (x*g))

variable {a : T → Fin n → ℤ} {f : Places T n → ULift.{u} ℂ}

theorem highest_mem (a : T → Fin n → ℤ) : highest a ∈ coefficients a :=
  Submodule.subset_span ⟨1,funext fun g ↦ congrArg (highest a) (one_mul g)⟩

theorem coefficient_upper (hf : f ∈ coefficients a) (g b : Places T n) (hb : Upper b) :
    f (g*b) = character a b * f g := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x,rfl⟩ := hf
    exact (congrArg (highest a) (mul_assoc x g b).symm).trans (highest_upper _ _ _ hb)
  | zero => exact (mul_zero _).symm
  | add x y _ _ h k => exact (congrArg₂ (· + ·) h k).trans (mul_add _ _ _).symm
  | smul r f _ h =>
    change r * f (g*b) = character a b * (r * f g)
    rw [h,mul_left_comm]

theorem coefficient_constant (ha : ∀ t i, a t i = 0) (hf : f ∈ coefficients a)
    (g h : Places T n) : f g = f h := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x,rfl⟩ := hf
    exact (highest_zero ha _).trans (highest_zero ha _).symm
  | zero => rfl
  | add x y _ _ u v => exact congrArg₂ (· + ·) u v
  | smul r f _ e => exact congrArg (r • ·) e

theorem constant_member (ha : ∀ t i, a t i = 0) (c : ULift.{u} ℂ) :
    (fun _ : Places T n ↦ c) ∈ coefficients a := by
  have e : (fun _ : Places T n ↦ c) = c • highest a := by
    funext g
    change c = c * highest a g
    rw [highest_zero ha,mul_one]
  rw [e]
  exact (coefficients a).smul_mem c (highest_mem a)

end BUFM.DefiniteWeight
end
