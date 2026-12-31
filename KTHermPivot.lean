import KTHermGram
import KTHermColumns
import KTHermVector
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

def pivot (σ : K ≃+* K) (A : Matrix ι ι K) (x : ι → K) (i : ι) :=
  update x (fun j ↦ if j = i then 1 else -eval σ A x (coord j)) i

lemma pivot_first : (pivot σ A x i).col i = x :=
  update_first (by simp)

lemma pivot_other (h : j ≠ i) :
    (pivot σ A x i).col j = coord j - eval σ A x (coord j) • x := by
  rw [pivot,update_other h,if_neg h,neg_smul,sub_eq_add_neg]

lemma pivot_new (hx : eval σ A x x = 1) (j : ι) :
    Gram σ (pivot σ A x i) A i j = (1 : Matrix ι ι K) i j := by
  rw [gram_entry,pivot_first]
  by_cases e : j = i
  · subst j; rw [pivot_first,hx,Matrix.one_apply_eq]
  rw [pivot_other e,eval_sub,eval_smul,hx,mul_one,sub_self,Matrix.one_apply_ne (Ne.symm e)]

lemma pivot_old (hσ : Involutive σ) (h : adj σ A = A) (ho : Outside S A)
    (hx : ∀ k ∉ S, x k = 0) (hi : i ∈ S) {k : ι} (hk : k ∉ S) (j : ι) :
    Gram σ (pivot σ A x i) A k j = (1 : Matrix ι ι K) k j := by
  have hki : k ≠ i := fun he ↦ hk (he.symm ▸ hi)
  rw [gram_entry,pivot_other hki,← eval_swap hσ h (coord k) x,eval_out ho hk,
    hx k hk,map_zero,zero_smul,sub_zero,eval_out ho hk]
  by_cases e : j = i
  · subst j
    rw [pivot_first,hx k hk,Matrix.one_apply_ne hki]
  rw [pivot_other e,Pi.sub_apply,Pi.smul_apply,hx k hk,smul_zero,sub_zero,Matrix.one_apply,
    coord,Pi.single_apply]

theorem step [Nonempty (K →+* ℂ)] (hσ : Involutive σ) (hB : Binary σ)
    (h : Positive σ A) (ho : Outside S A) (hS : 1 < S.card) :
    ∃ (P : GL ι K) (i : ι), i ∈ S ∧ Outside (S.erase i) (Gram σ P.val A) := by
  obtain ⟨x,i,ha,hx,hn,hi⟩ := unit_vector hσ hB h hS
  have hp : (pivot σ A x i).det ≠ 0 := update_det hn (by simp)
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hp,i,hi,?_⟩
  intro k hk j
  by_cases e : k = i
  · subst k; exact pivot_new ha _
  exact pivot_old hσ h.1 ho hx hi (fun h₁ ↦ hk (Finset.mem_erase.mpr ⟨e,h₁⟩)) j

#print axioms step
end BUFM.Jacquet.Transpose.DefiniteForm
end
