import KTCentralPolynomial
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


theorem annihilate_closed [IsAlgClosed K] (h : A.charpoly.Separable)
    (p : K[X]) (hp : aeval A p = 0) : A.charpoly ∣ p := by
  obtain ⟨a,hi,P,he⟩ := diagonalize h
  have hd (q : K[X]) (hq : aeval A q = 0) : (∏ i, (X - C (a i))) ∣ q := by
    have ht := poly_intertwine he q
    rw [hq,zero_mul,poly_diagonal] at ht
    have hb : diagonal (fun i ↦ q.eval (a i)) = 0 :=
      P.isUnit.mul_right_inj.mp (ht.symm.trans (mul_zero _).symm)
    refine Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hi) fun i ↦ ?_
    rw [dvd_iff_isRoot,IsRoot,← Matrix.diagonal_apply_eq (fun i ↦ q.eval (a i)) i,hb]
    rfl
  have hχ := eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _)
    A.charpoly_monic (hd _ A.aeval_self_charpoly) (by
      rw [Matrix.charpoly_natDegree_eq_dim,natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
      simp only [natDegree_X_sub_C]
      simp)
  rw [hχ]
  exact hd _ hp

theorem annihilator (h : A.charpoly.Separable) (p : K[X]) :
    aeval A p = 0 ↔ A.charpoly ∣ p := by
  constructor
  · intro hp
    let L := AlgebraicClosure K
    let f := algebraMap K L
    have h' : (A.map f).charpoly.Separable := by
      rw [Matrix.charpoly_map,Polynomial.separable_map]
      exact h
    have he : (algebraMap L (Matrix ι ι L)).comp f =
        (f.mapMatrix).comp (algebraMap K (Matrix ι ι K)) := by
      ext b i j
      by_cases e : i = j
      · subst j
        simp [Matrix.algebraMap_eq_diagonal]
      simp [Matrix.algebraMap_eq_diagonal,e]
    rw [← Polynomial.map_dvd_map' f,← Matrix.charpoly_map]
    apply annihilate_closed h'
    change aeval (f.mapMatrix A) _ = 0
    rw [← Polynomial.map_aeval_eq_aeval_map he,hp,map_zero]
  · rintro ⟨q,rfl⟩
    rw [map_mul,Matrix.aeval_self_charpoly,zero_mul]

#print axioms annihilator
end BUFM.Jacquet.Transpose.Regular
end
