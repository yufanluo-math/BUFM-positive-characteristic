import KTHermBasics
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

lemma eval_coord (i : ι) : eval σ A (coord i) x = (A *ᵥ x) i := by
  have he : (fun j ↦ σ (coord i j)) = (coord i : ι → K) := funext fun j ↦ by
    by_cases h : j = i
    · subst j; simp [coord]
    simp [coord,h]
  rw [eval,he,coord,single_dotProduct,one_mul]

lemma eval_entry (i j : ι) : eval σ A (coord i) (coord j) = A i j := by
  rw [eval_coord,coord,mulVec_single_one]; rfl

lemma eval_out (h : Outside S A) (hi : i ∉ S) :
    eval σ A (coord i) x = x i := by
  rw [eval_coord]
  have e : A i = (1 : Matrix ι ι K) i := funext (h i hi)
  change A i ⬝ᵥ x = x i
  rw [e]
  exact congrFun (Matrix.one_mulVec x) i

lemma Positive.nz [Nonempty (K →+* ℂ)] (h : Positive σ A) (hx : x ≠ 0) :
    eval σ A x x ≠ 0 := by
  intro he
  have hp := h.2 _ hx (Classical.arbitrary _)
  rw [he,map_zero,Complex.zero_re] at hp
  exact lt_irrefl _ hp

variable (hσ : Function.Involutive σ) (h : adj σ A = A)
include hσ h

lemma eval_scale (a : K) : eval σ A (a • x) y = σ a * eval σ A x y := by
  rw [← eval_swap hσ h,eval_smul,map_mul,eval_swap hσ h]

lemma eval_sum : eval σ A (x+y) z = eval σ A x z + eval σ A y z := by
  rw [← eval_swap hσ h,eval_add,map_add,eval_swap hσ h,eval_swap hσ h]

lemma eval_perp (he : eval σ A x y = 0) (s t : K) :
    eval σ A (s • x + t • y) (s • x + t • y) =
    eval σ A x x * (s*σ s) + eval σ A y y * (t*σ t) := by
  have he' : eval σ A y x = 0 := by rw [← eval_swap hσ h,he,map_zero]
  simp only [eval_add,eval_sum hσ h,eval_smul,eval_scale hσ h,he,he']
  ring

#print axioms eval_perp
end BUFM.Jacquet.Transpose.DefiniteForm
end
