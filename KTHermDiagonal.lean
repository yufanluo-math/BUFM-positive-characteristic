import KTHermGram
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

open scoped ComplexOrder
variable {G H : Matrix ι ι ℂ} {P : GL ι ℂ} {a b : ι → ℂ}

theorem col_nonzero (P : GL ι ℂ) (i : ι) : P.val.col i ≠ 0 := by
  intro he
  have hi : (P⁻¹).val *ᵥ P.val.col i = coord i := by
    funext j
    change ((P⁻¹).val * P.val) j i = _
    rw [← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_apply,coord,Pi.single_apply]
  rw [he,mulVec_zero] at hi
  have e := congrFun hi i
  simp [coord] at e

theorem eigen_column (h : G * P.val = P.val * diagonal a) (i : ι) :
    G *ᵥ P.val.col i = a i • P.val.col i := by
  funext j
  change (G * P.val) j i = a i * P.val j i
  rw [h,Matrix.mul_diagonal,mul_comm]

theorem orthogonal (hu : Gᴴ * G = 1) (h : G * P.val = P.val * diagonal a)
    (ha : Injective a) (hz : ∀ i, star (a i)*a i=1) {i j : ι} (he : i ≠ j) :
    star (P.val.col i) ⬝ᵥ P.val.col j = 0 := by
  have e : star (G *ᵥ P.val.col i) ⬝ᵥ G *ᵥ P.val.col j =
      star (P.val.col i) ⬝ᵥ P.val.col j := by
    rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,hu,one_mulVec]
  rw [eigen_column h,eigen_column h,star_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc] at e
  by_contra hn
  have h₁ := mul_right_cancel₀ hn (e.trans (one_mul _).symm)
  exact he (ha (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (hz i)) ((hz i).trans h₁.symm)))

theorem diagonal_herm (hu : Gᴴ * G = 1) (h : G * P.val = P.val * diagonal a)
    (ha : Injective a) (hz : ∀ i, star (a i)*a i=1)
    (he : ∀ i, H *ᵥ P.val.col i = b i • P.val.col i) :
    P.valᴴ * H * P.val = diagonal (fun i ↦ b i * (star (P.val.col i) ⬝ᵥ P.val.col i)) := by
  rw [mul_assoc]
  ext i j
  change star (P.val.col i) ⬝ᵥ (H *ᵥ P.val.col j) = _
  rw [he,dotProduct_smul,smul_eq_mul,diagonal_apply]
  by_cases e : i = j
  · subst j; simp
  rw [orthogonal hu h ha hz e,mul_zero,if_neg e]

#print axioms diagonal_herm
end BUFM.Jacquet.Transpose.DefiniteForm
end
