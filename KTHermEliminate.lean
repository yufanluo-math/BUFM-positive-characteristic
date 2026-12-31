import KTHermLast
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

theorem reduce [Nonempty (K →+* ℂ)] (hσ : Involutive σ) (hB : Binary σ)
    (h : Positive σ A) (ho : Outside S A) (hd : Discriminant σ A) :
    ∃ P : GL ι K, Gram σ P.val A = 1 := by
  induction S using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    by_cases hs : s = ∅
    · subst s
      have he : A = 1 := Matrix.ext fun i j ↦ ho i (by simp) j
      exact ⟨1,by rw [Units.val_one,Gram,adj_one,one_mul,mul_one,he]⟩
    have hv : ∃ (P : GL ι K) (i : ι), i ∈ s ∧ Outside (s.erase i) (Gram σ P.val A) := by
      by_cases hs' : 1 < s.card
      · exact step hσ hB h ho hs'
      have hc : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
      obtain ⟨x,ha,hx,hn⟩ := last_vector hσ h ho hd
      have hp : (pivot σ A x i).det ≠ 0 := update_det hn (by simp)
      refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hp,i,by simp,?_⟩
      intro k hk j
      by_cases e : k = i
      · subst k; exact pivot_new ha _
      exact pivot_old hσ h.1 ho hx (by simp) (by simpa using e) j
    obtain ⟨P,i,hi,hP⟩ := hv
    obtain ⟨Q,hQ⟩ := ih _ (Finset.erase_ssubset hi) (positive_gram hσ h P) hP
      (discriminant_gram hd _)
    exact ⟨P*Q,by rw [Units.val_mul,gram_comp,hQ]⟩

theorem represent [Nonempty (K →+* ℂ)] (hσ : Involutive σ) (hB : Binary σ)
    (h : Positive σ g.val) (hd : Discriminant σ g.val) :
    ∃ P : GL ι K, g = BUFM.Jacquet.Transpose.Regular.form σ P := by
  obtain ⟨P,hP⟩ := reduce hσ hB h (show Outside Finset.univ g.val from fun _ hi ↦ by simp at hi) hd
  have he : dagger σ P * g * P = 1 := Units.ext hP
  refine ⟨dagger σ P,?_⟩
  rw [BUFM.Jacquet.Transpose.Regular.form,action,mul_one,dagger_inv,dag2 hσ]
  rw [eq_inv_mul_iff_mul_eq]
  exact mul_eq_one_iff_eq_inv.mp he

#print axioms represent
end BUFM.Jacquet.Transpose.DefiniteForm
end
