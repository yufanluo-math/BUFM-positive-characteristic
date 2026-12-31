import LChoosingDistinctLastNonzeroEntriesInTheSuccessiveColumns

/-! # The Bruhat decomposition by column operations. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Cells
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

def permutation (σ : Equiv.Perm ι) : Matrix ι ι F :=
  Matrix.of (fun i j ↦ if i = σ j then 1 else 0)

theorem right_permutation (σ : Equiv.Perm ι) (A : Matrix ι ι F) (i j : ι) :
    (A * permutation (F:=F) σ) i j = A i (σ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · simp [permutation]
  · intro k _ hk
    simp [permutation,hk]
  simp

theorem left_permutation (σ : Equiv.Perm ι) (A : Matrix ι ι F) (i j : ι) :
    (permutation (F:=F) σ * A) (σ i) j = A i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [permutation]
  · intro k _ hk
    simp [permutation,Ne.symm hk]
  simp

theorem permutation_inverse (σ : Equiv.Perm ι) :
    permutation (F:=F) σ * permutation (F:=F) σ.symm = 1 := by
  apply Matrix.ext
  intro i j
  rw [right_permutation, permutation, of_apply, σ.apply_symm_apply, Matrix.one_apply]

def weyl (σ : Equiv.Perm ι) : GL ι F :=
  ⟨permutation (F:=F) σ,permutation (F:=F) σ.symm,permutation_inverse σ,permutation_inverse σ.symm⟩

theorem weyl_conjugate (σ : Equiv.Perm ι) (x : GL ι F) (i j : ι) :
    (weyl (F:=F) σ * x * (weyl (F:=F) σ)⁻¹).val (σ i) (σ j) = x.val i j := by
  change (permutation (F:=F) σ * x.val * permutation (F:=F) σ.symm) (σ i) (σ j) = _
  rw [right_permutation,σ.symm_apply_apply,left_permutation]

end BUFM.LLC.Cells

end

set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Cells
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

theorem pivot_basis (g : GL ι F) :
    ∃ (σ : Equiv.Perm ι) (a : GL ι F), a.val.BlockTriangular id ∧
      (∀ j, a.val j j = 1) ∧ ∀ j, leading (σ j) (fun i ↦ (g*a).val i j) := by
  obtain ⟨σ,x,h⟩ := pivot_permutation g
  let A : Matrix ι ι F := Matrix.of (fun i j ↦ x j i)
  have ha : A.BlockTriangular id := by
    intro i j hj
    exact (h j).admissible.2 _ hj
  have hd : ∀ j, A j j = 1 := fun j ↦ (h j).admissible.1
  have hn : A.det ≠ 0 := by
    rw [det_of_upperTriangular ha, Finset.prod_eq_one (fun i _ ↦ hd i)]
    exact one_ne_zero
  exact ⟨σ,GeneralLinearGroup.mkOfDetNeZero A hn,ha,hd,fun j ↦ (h j).last⟩

theorem bruhat (g : GL ι F) :
    ∃ (σ : Equiv.Perm ι) (b a : GL ι F),
      b.val.BlockTriangular id ∧ a.val.BlockTriangular id ∧ (∀ j, a.val j j = 1) ∧
      g = b * weyl σ * a⁻¹ := by
  obtain ⟨σ,a,h,h₁,hp⟩ := pivot_basis g
  refine ⟨σ,g * a * (weyl σ)⁻¹,a,?_,h,h₁,?_⟩
  · intro i j hj
    change ((g*a).val * permutation (F:=F) σ.symm) i j = 0
    rw [right_permutation]
    exact (hp (σ.symm j)).2 i (by rw [σ.apply_symm_apply]; exact hj)
  rw [mul_assoc (g*a), inv_mul_cancel,mul_one,mul_assoc,mul_inv_cancel,mul_one]

end BUFM.LLC.Cells
