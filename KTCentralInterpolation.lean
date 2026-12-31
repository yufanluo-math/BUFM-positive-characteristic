import KTCentralCommuting
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Jacquet.Transpose.Regular
open scoped Classical
open IsLocalRing Polynomial
universe u v w

open Module Matrix
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {A X₁ Y₁ : Matrix ι ι K}


lemma interpolate {a : ι → K} (h : Function.Injective a) (b : ι → K) :
    ∃ p : K[X], ∀ i, p.eval (a i) = b i := by
  let d := fun i ↦ ∏ j ∈ Finset.univ.erase i, (X - C (a j))
  have hd (i) : (d i).eval (a i) ≠ 0 := by
    dsimp [d]
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr (h.ne (Finset.mem_erase.mp hj).1.symm)
  refine ⟨∑ i, C (b i / (d i).eval (a i)) * d i, fun i ↦ ?_⟩
  rw [eval_finset_sum,Finset.sum_eq_single i]
  · rw [eval_mul,eval_C,div_mul_cancel₀ _ (hd i)]
  · intro j _ hji
    rw [eval_mul,show (d j).eval (a i) = 0 from ?_,mul_zero]
    dsimp [d]
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm,Finset.mem_univ i⟩) (by simp)
  · simp

lemma poly_diagonal (p : K[X]) (a : ι → K) :
    aeval (diagonal a) p = diagonal (fun i ↦ p.eval (a i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq,Matrix.diagonal_add,eval_add]
  | monomial n b =>
    rw [aeval_monomial,Matrix.algebraMap_eq_diagonal,Matrix.diagonal_pow,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    rw [eval_monomial]
    rfl

lemma poly_intertwine {B P : Matrix ι ι K} (e : A * P = P * B) (p : K[X]) :
    aeval A p * P = P * aeval B p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,add_mul,mul_add,hp,hq]
  | monomial n b =>
    have h (k : ℕ) : A ^ k * P = P * B ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,mul_assoc,e,← mul_assoc,ih,mul_assoc,← pow_succ]
    rw [aeval_monomial,aeval_monomial,mul_assoc,h,← mul_assoc,
      Algebra.commutes b P,mul_assoc]

theorem polynomial_closed [IsAlgClosed K] (h : A.charpoly.Separable)
    (hx : A * X₁ = X₁ * A) : ∃ p : K[X], aeval A p = X₁ := by
  obtain ⟨a,hi,P,he⟩ := diagonalize h
  obtain ⟨b,hb⟩ := diagonal_conjugate hi he hx
  obtain ⟨p,hp⟩ := interpolate hi b
  refine ⟨p,P.isUnit.mul_left_inj.mp ?_⟩
  rw [poly_intertwine he,poly_diagonal,show (fun i ↦ p.eval (a i)) = b from funext hp,hb]

#print axioms polynomial_closed
end BUFM.Jacquet.Transpose.Regular
end
