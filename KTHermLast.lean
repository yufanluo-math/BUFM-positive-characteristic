import KTHermPivot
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


theorem last_det (h : adj σ A = A) (ho : Outside {i} A) : A.det = A i i := by
  let d := fun j : ι ↦ if j = i then A i i else 1
  have he : A = diagonal d := by
    ext j k
    by_cases e : j = i
    · subst j
      by_cases f : k = i
      · subst k; simp [d]
      have h₁ : A k i = 0 := (ho k (by simpa using f) i).trans (Matrix.one_apply_ne f)
      have h₂ : σ (A k i) = A i k := congrArg (fun M ↦ M i k) h
      rw [← h₂,h₁,map_zero,Matrix.diagonal_apply_ne _ (Ne.symm f)]
    rw [ho j (by simpa using e),Matrix.one_apply,diagonal_apply]
    simp [d,e]
  calc
    A.det = (diagonal d).det := congrArg Matrix.det he
    _ = A i i := by rw [det_diagonal]; simp [d]

theorem last_vector [Nonempty (K →+* ℂ)] (hσ : Involutive σ)
    (h : Positive σ A) (ho : Outside {i} A) (hd : Discriminant σ A) :
    ∃ x : ι → K, eval σ A x x = 1 ∧ (∀ j ∉ ({i} : Finset ι), x j = 0) ∧ x i ≠ 0 := by
  obtain ⟨a,ha⟩ := hd
  rw [last_det h.1 ho] at ha
  have hn := h.nz (basis_ne_zero i)
  rw [eval_entry,ha] at hn
  have ha' : a ≠ 0 := left_ne_zero_of_mul hn
  refine ⟨a⁻¹ • coord i,?_,?_,?_⟩
  · rw [eval_scale hσ h.1,eval_smul,eval_entry,ha,← mul_assoc a⁻¹,inv_mul_cancel₀ ha',
      one_mul,map_inv₀,inv_mul_cancel₀ ((map_ne_zero _).mpr ha')]
  · intro j hj
    have he : j ≠ i := by simpa using hj
    simp [coord,he]
  simp [coord,ha']

#print axioms last_vector
end BUFM.Jacquet.Transpose.DefiniteForm
end
