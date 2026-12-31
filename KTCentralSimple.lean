import KTStrict
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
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


theorem vector_of_root {a : K} (h : A.charpoly.eval a = 0) :
    ∃ x, Module.End.HasEigenvector A.toLin' a x := by
  have he : ((evalRingHom a).mapMatrix A.charmatrix) = diagonal (fun _ ↦ a) - A := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.map_apply,charmatrix_apply_eq,coe_evalRingHom,eval_sub,eval_X,
        eval_C,Matrix.sub_apply,diagonal_apply_eq]
    · simp [hij]
  rw [Matrix.charpoly,← coe_evalRingHom,RingHom.map_det,he] at h
  obtain ⟨x,hx,hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [Matrix.sub_mulVec,sub_eq_zero] at hy
  refine ⟨x,Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_,hx⟩⟩
  rw [Matrix.toLin'_apply,← hy]
  exact funext (fun i ↦ Matrix.mulVec_diagonal _ _ i)

theorem eigenbasis {a : ι → K} (hi : Function.Injective a)
    (h : ∀ i, A.charpoly.eval (a i) = 0) :
    ∃ p : GL ι K, A * p.val = p.val * diagonal a := by
  choose x hx using fun i ↦ vector_of_root (h i)
  let P := Matrix.of fun i j ↦ x j i
  have hu : IsUnit P := Matrix.linearIndependent_cols_iff_isUnit.mp
    (Module.End.eigenvectors_linearIndependent' A.toLin' a hi x hx)
  refine ⟨hu.unit,?_⟩
  rw [hu.unit_spec]
  ext i j
  rw [Matrix.mul_diagonal,mul_comm]
  exact congrFun (Module.End.mem_eigenspace_iff.mp ((Module.End.hasEigenvector_iff.mp (hx j)).1)) i

theorem diagonalize [IsAlgClosed K] (h : A.charpoly.Separable) :
    ∃ a : ι → K, Function.Injective a ∧ ∃ p : GL ι K, A * p.val = p.val * diagonal a := by
  have he := (card_rootSet_eq_natDegree_iff_of_splits A.charpoly_monic.ne_zero
    (K:=K) (IsAlgClosed.splits A.charpoly)).mpr h
  rw [Matrix.charpoly_natDegree_eq_dim] at he
  let e := Fintype.equivOfCardEq he.symm
  let a := fun i ↦ (e i).val
  have hi : Function.Injective a := Subtype.val_injective.comp e.injective
  refine ⟨a,hi,eigenbasis hi (fun i ↦ ?_)⟩
  have ht := (mem_rootSet.mp (e i).prop).2
  simpa only [coe_aeval_eq_eval] using ht

#print axioms diagonalize
end BUFM.Jacquet.Transpose.Regular
end
