import KTHermDiagonal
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

theorem positive_diagonal (hp : ∀ i, 0 < b i) (hx : a ≠ 0) :
    0 < star a ⬝ᵥ (diagonal b) *ᵥ a := by
  have h : star a ⬝ᵥ (diagonal b) *ᵥ a = ∑ i, b i * (star (a i) * a i) := by
    unfold dotProduct
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_diagonal,Pi.star_apply]; ring
  rw [h]
  apply Finset.sum_pos' (fun i _ ↦ mul_nonneg (hp i).le (star_mul_self_nonneg _))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact ⟨i,Finset.mem_univ i,mul_pos (hp i) (star_mul_self_pos (isRegular_iff_ne_zero.mpr hi))⟩

theorem positive_family (hu : Gᴴ * G = 1) (h : G * P.val = P.val * diagonal a)
    (ha : Injective a) (hz : ∀ i, star (a i)*a i=1)
    (he : ∀ i, H *ᵥ P.val.col i = b i • P.val.col i)
    (hp : ∀ i, 0 < b i) (x : ι → ℂ) (hx : x ≠ 0) :
    0 < star x ⬝ᵥ H *ᵥ x := by
  let y := (P⁻¹).val *ᵥ x
  have ey : P.val *ᵥ y = x := by
    unfold y
    rw [mulVec_mulVec,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mulVec]
  have hy : y ≠ 0 := fun h ↦ hx (by rw [← ey,h,mulVec_zero])
  rw [← ey,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,diagonal_herm hu h ha hz he]
  exact positive_diagonal (fun i ↦ mul_pos (hp i)
    (dotProduct_star_self_pos_iff.mpr (col_nonzero P i))) hy

#print axioms positive_family
end BUFM.Jacquet.Transpose.DefiniteForm
end
