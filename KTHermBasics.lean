import KTPositiveForm
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Jacquet.Transpose.DefiniteForm
open scoped Classical
open Function
universe u v w

open Module Matrix
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {A X₁ Y₁ : Matrix ι ι K}

open BUFM.PositiveBG.Hermitian BUFM.PositiveBG.Hermitian.Twisted
variable {σ : K ≃+* K} {g : GL ι K}

variable {x y z : ι → K} {i j : ι} {S : Finset ι}

def coord (i : ι) : ι → K := Pi.single i 1

def eval (σ : K ≃+* K) (A : Matrix ι ι K) (x y : ι → K) :=
  (fun i ↦ σ (x i)) ⬝ᵥ (A *ᵥ y)

def Positive (σ : K ≃+* K) (A : Matrix ι ι K) : Prop :=
  adj σ A = A ∧ ∀ x : ι → K, x ≠ 0 → ∀ e : K →+* ℂ, 0 < (e (eval σ A x x)).re

def Binary (σ : K ≃+* K) : Prop :=
  ∀ {a b : K}, σ a = a → σ b = b → (∀ e : K →+* ℂ, 0 < (e a).re) → b ≠ 0 →
    ∃ s t : K, a*(s*σ s) + b*(t*σ t) = 1

def Discriminant (σ : K ≃+* K) (A : Matrix ι ι K) : Prop :=
  ∃ a, A.det = a * σ a

def Outside (S : Finset ι) (A : Matrix ι ι K) : Prop :=
  ∀ i ∉ S, ∀ j, A i j = (1 : Matrix ι ι K) i j

lemma eval_add (x y z : ι → K) :
    eval σ A x (y+z) = eval σ A x y + eval σ A x z := by
  rw [eval,Matrix.mulVec_add,dotProduct_add]; rfl

lemma eval_smul (x y : ι → K) (a : K) :
    eval σ A x (a • y) = a * eval σ A x y := by
  rw [eval,Matrix.mulVec_smul,dotProduct_smul]; rfl

lemma eval_sub (x y z : ι → K) :
    eval σ A x (y-z) = eval σ A x y - eval σ A x z := by
  rw [eval,Matrix.mulVec_sub,dotProduct_sub]; rfl

lemma eval_zero (x : ι → K) : eval σ A x 0 = 0 := by
  simp [eval]

lemma eval_swap (hσ : Function.Involutive σ) (h : adj σ A = A) (x y : ι → K) :
    σ (eval σ A x y) = eval σ A y x := by
  have he (i j) : σ (A i j) = A j i := congrArg (fun M ↦ M j i) h
  simp only [eval,dotProduct,Matrix.mulVec,map_sum,map_mul,he]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hσ]; ring

#print axioms eval_swap
end BUFM.Jacquet.Transpose.DefiniteForm
end
