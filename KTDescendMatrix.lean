import KTCentralSimple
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


/-- Perturb an invertible linear combination without leaving a prescribed
infinite coefficient field on the new line. -/
lemma specialize [Infinite K] (f : K →+* L) (M N : Matrix ι ι L)
    (b : L) (h : (M + b • N).det ≠ 0) : ∃ a : K, (M + f a • N).det ≠ 0 := by
  let P : Matrix ι ι L[X] := Matrix.of fun i j ↦ C (M i j) + X * C (N i j)
  have he (z : L) : P.det.eval z = (M + z • N).det := by
    rw [← coe_evalRingHom,RingHom.map_det]
    apply congrArg det
    ext i j
    simp [P]
    exact mul_comm _ _
  have hn : P.det ≠ 0 := fun e ↦ h (by rw [← he,e,eval_zero])
  apply Classical.byContradiction
  intro h'
  apply Set.infinite_range_of_injective f.injective
  apply (finite_setOf_isRoot hn).subset
  rintro _ ⟨a,rfl⟩
  rw [Set.mem_setOf_eq,IsRoot,he]
  exact not_ne_iff.mp (fun e ↦ h' ⟨a,e⟩)

theorem transfer_coeff (ψ : L →ₗ[K] K) {M : Matrix ι ι L}
    (e : A.map (algebraMap K L) * M = M * B.map (algebraMap K L)) :
    A * M.map ψ = M.map ψ * B := by
  ext i j
  have t := congrArg (fun P : Matrix ι ι L ↦ ψ (P i j)) e
  simp only [Matrix.mul_apply,map_sum,Matrix.map_apply] at t ⊢
  simp_rw [← Algebra.smul_def, map_smul, smul_eq_mul] at t
  convert t using 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm (M i k),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

variable [Infinite K]
theorem descend_nonzero {J : Type*} (r : J → Matrix ι ι K)
    (e : ∀ j, A * r j = r j * B) (f : K →+* L)
    (a : J → L) (s : Finset J) (U : Matrix ι ι K) (hU : A * U = U * B)
    (he : (U.map f + ∑ j ∈ s, a j • (r j).map f).det ≠ 0) :
    ∃ P : GL ι K, A * P.val = P.val * B := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    rw [Finset.sum_empty,add_zero] at he
    change (f.mapMatrix U).det ≠ 0 at he
    rw [← RingHom.map_det] at he
    have hdet : U.det ≠ 0 := fun t ↦ he (by rw [t,map_zero])
    exact ⟨GeneralLinearGroup.mkOfDetNeZero U hdet,hU⟩
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,add_comm (a j • _),← add_assoc] at he
    obtain ⟨x,hx⟩ := specialize f _ _ _ he
    refine ih (U + x • r j) ?_ ?_
    · rw [Matrix.mul_add,hU,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,e]
    have hm : (U + x • r j).map f = U.map f + f x • (r j).map f := by
      ext l k
      simp
    rw [hm,add_right_comm]
    exact hx

#print axioms descend_nonzero
end BUFM.Jacquet.Transpose.Regular
end
