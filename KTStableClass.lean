import KTSimilarity
import KTRelativeClass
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

open BUFM.PositiveBG.Hermitian BUFM.PositiveBG.Hermitian.Twisted
variable {σ : K ≃+* K} {g : GL ι K}

variable (hσ : Function.Involutive σ) (hg : g ∈ subgroup σ ι) (h : g.val.charpoly.Separable)
    {p : GL ι K} {α : K} {a b : UnitsAt g}

theorem exists_conjugator [Infinite K] {t : GL ι K} (h : g.val.charpoly.Separable)
    (e : t.val.charpoly = g.val.charpoly) : ∃ x : GL ι K, t = x*g*x⁻¹ := by
  obtain ⟨x,hx⟩ := similar h e.symm
  exact ⟨x⁻¹,by symm; rw [inv_inv,mul_assoc,inv_mul_eq_iff_eq_mul]; exact Units.ext hx⟩

theorem stable_unitary [Infinite K] {t : GL ι K} (ht : t ∈ subgroup σ ι)
    (e : t.val.charpoly = g.val.charpoly) :
    ∃ (x : GL ι K) (a : UnitsAt g), bar hσ hg h a = a ∧ unitsAt g a = form σ x ∧
      t = x*g*x⁻¹ := by
  obtain ⟨x,rfl⟩ := exists_conjugator h e
  obtain ⟨a,ha,he⟩ := (spectrum hσ hg h x).mp ht
  exact ⟨x,a,ha,he,rfl⟩

theorem stable_twisted [Infinite K] {d : GL ι K} (hp : pencil σ α g p)
    (e : (Twisted.norm σ d).val.charpoly = g.val.charpoly) :
    ∃ (x : GL ι K) (a : UnitsAt g), bar hσ hg h a = a ∧
      d = action σ x (p * unitsAt g a) := by
  obtain ⟨x,hx⟩ := exists_conjugator h e
  have hv : Twisted.norm σ (action σ x⁻¹ d) = g := by
    rw [norm_action hσ,hx]
    group
  obtain ⟨a,ha,he⟩ := (parameterize hσ hg h hp _).mp hv
  exact ⟨x,a,ha,by rw [← he,← compose_action,mul_inv_cancel,identity_action]⟩

#print axioms stable_twisted
end BUFM.Jacquet.Transpose.Regular
end
