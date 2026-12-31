import FlagDeterminants



/-! # Highest weight transformation law on the general linear group -/
noncomputable section
namespace BUFM.DefiniteWeight
open Matrix
set_option maxHeartbeats 1600000
variable {n : ℕ}

/-- The successive differences occur on the proper leading minors.
Only the exponent of the determinant may be negative for a dominant weight. -/
def vector (a : Fin n → ℤ) (g : GL (Fin n) ℂ) : ℂ :=
  ∏ i, (block i g.val).det ^ gap a i

theorem unit_value (a : Fin n → ℤ) : vector a 1 = 1 := by
  apply Finset.prod_eq_one
  intro i _
  simp only [Units.val_one,block,Matrix.submatrix_one _ (initial_inj i),Matrix.det_one,one_zpow]

theorem vector_zero {a : Fin n → ℤ} (h : ∀ i, a i = 0) (g : GL (Fin n) ℂ) :
    vector a g = 1 := by
  have h' : a = 0 := funext h
  subst a
  simp [vector,gap,height]

theorem diagonal_nonzero (b : GL (Fin n) ℂ) (hb : b.val.BlockTriangular id) :
    ∀ j, b.val j j ≠ 0 := by
  have hd : b.val.det ≠ 0 := (GeneralLinearGroup.det b).ne_zero
  rw [Matrix.det_of_upperTriangular hb,Finset.prod_ne_zero_iff] at hd
  exact fun j ↦ hd j (Finset.mem_univ _)

theorem vector_upper (a : Fin n → ℤ) (g b : GL (Fin n) ℂ)
    (hb : b.val.BlockTriangular id) :
    vector a (g*b) = vector a g * ∏ j, b.val j j ^ a j := by
  rw [← prod_diagonal _ (diagonal_nonzero b hb)]
  unfold vector
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Units.val_mul,block_mul i _ _ hb,Matrix.det_mul,mul_zpow,block_det i _ hb]

theorem vector_unipotent (a : Fin n → ℤ) (g b : GL (Fin n) ℂ)
    (hb : b.val.BlockTriangular id) (hu : ∀ i, b.val i i = 1) :
    vector a (g*b) = vector a g := by
  rw [vector_upper _ _ _ hb]
  simp [hu]

end BUFM.DefiniteWeight
end
