import KTHermEval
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

theorem basis_ne_zero (i : ι) : (coord i : ι → K) ≠ 0 := by
  intro h
  exact one_ne_zero (show (1:K) = 0 from by simpa [coord] using congrFun h i)

theorem unit_vector [Nonempty (K →+* ℂ)] (hσ : Involutive σ) (hB : Binary σ)
    (h : Positive σ A) (hS : 1 < S.card) :
    ∃ (x : ι → K) (i : ι), eval σ A x x = 1 ∧ (∀ j ∉ S, x j = 0) ∧ x i ≠ 0 ∧ i ∈ S := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hS
  let e : ι → K := coord i
  let r := eval σ A e (coord j) / eval σ A e e
  let f := (coord j : ι → K) - r • e
  have he : e ≠ 0 := basis_ne_zero i
  have hf : f ≠ 0 := by
    intro ht
    have hj' : f j = 1 := by simp [f,e,coord,hij.symm]
    rw [ht,Pi.zero_apply] at hj'
    exact zero_ne_one hj'
  have hp : eval σ A e f = 0 := by
    unfold f r
    rw [eval_sub,eval_smul,div_mul_cancel₀ _ (h.nz he),sub_self]
  obtain ⟨s,t,ht⟩ := hB (eval_swap hσ h.1 e e) (eval_swap hσ h.1 f f) (h.2 e he) (h.nz hf)
  let x := s • e + t • f
  have hx : eval σ A x x = 1 := (eval_perp hσ h.1 hp s t).trans ht
  have ho (k) (hk : k ∉ S) : x k = 0 := by
    have h₁ : k ≠ i := fun e ↦ hk (e.symm ▸ hi)
    have h₂ : k ≠ j := fun e ↦ hk (e.symm ▸ hj)
    simp [x,f,e,coord,h₁,h₂]
  have hn : x ≠ 0 := fun hz ↦ zero_ne_one (by rw [hz,eval_zero] at hx; exact hx)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  exact ⟨x,k,hx,ho,hk,by_contra fun hk' ↦ hk (ho k hk')⟩

#print axioms unit_vector
end BUFM.Jacquet.Transpose.DefiniteForm
end
