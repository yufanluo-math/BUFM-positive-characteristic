import KTDescendMatrix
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

variable {L : Type w} [Field L] [Algebra K L] {B : Matrix ι ι K}


theorem descend_over [Infinite K] [FiniteDimensional K L]
    (P : GL ι L)
    (e : A.map (algebraMap K L) * P.val = P.val * B.map (algebraMap K L)) :
    ∃ Q : GL ι K, A * Q.val = Q.val * B := by
  let b := Module.finBasis K L
  let M := fun j ↦ P.val.map (b.coord j)
  have he (j) : A * M j = M j * B := transfer_coeff (b.coord j) e
  apply descend_nonzero M he (algebraMap K L) b Finset.univ 0 (by rw [mul_zero,zero_mul])
  have h : (0 : Matrix ι ι K).map (algebraMap K L) +
      ∑ j, b j • (M j).map (algebraMap K L) = P.val := by
    ext i j
    rw [Matrix.add_apply,Matrix.map_apply,Matrix.zero_apply,map_zero,zero_add,Matrix.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl (fun k _ ↦ ?_)) (b.sum_repr (P.val i j))
    rw [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,mul_comm,Algebra.smul_def]
    rfl
  rw [h]
  exact Matrix.det_ne_zero_of_left_inverse P.inv_val

lemma closed_basis {a : ι → L} (hi : Function.Injective a)
    (h : ∀ i, (aeval (a i)) A.charpoly = 0) :
    ∃ P : GL ι L, A.map (algebraMap K L) * P.val = P.val * diagonal a := by
  apply eigenbasis hi
  intro i
  rw [Matrix.charpoly_map,eval_map,← aeval_def,h]

theorem similar [Infinite K] (h : A.charpoly.Separable)
    (e : A.charpoly = B.charpoly) : ∃ P : GL ι K, A * P.val = P.val * B := by
  let L := A.charpoly.SplittingField
  let f := algebraMap K L
  have he := (card_rootSet_eq_natDegree_iff_of_splits A.charpoly_monic.ne_zero
    (K:=L) (SplittingField.splits A.charpoly)).mpr h
  rw [Matrix.charpoly_natDegree_eq_dim] at he
  let b := Fintype.equivOfCardEq he.symm
  let a := fun i ↦ (b i).val
  have hi : Function.Injective a := Subtype.val_injective.comp b.injective
  have hp (i) : aeval (a i) A.charpoly = 0 := (mem_rootSet.mp (b i).prop).2
  obtain ⟨P,hP⟩ := closed_basis hi hp
  obtain ⟨Q,hQ⟩ := closed_basis (A:=B) hi (fun i ↦ by rw [← e,hp])
  apply descend_over (P * Q⁻¹)
  rw [Units.val_mul,← mul_assoc,hP,mul_assoc]
  have ht : diagonal a * (Q⁻¹).val = (Q⁻¹).val * B.map f := by
    apply Q.isUnit.mul_right_inj.mp
    rw [← mul_assoc,← hQ,mul_assoc,← Units.val_mul,mul_inv_cancel,
      Units.val_one,mul_one,← mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
  rw [ht,mul_assoc]

#print axioms similar
end BUFM.Jacquet.Transpose.Regular
end
