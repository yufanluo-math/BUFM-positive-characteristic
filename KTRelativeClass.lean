import KTClassNorms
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


theorem compose_action (x y d : GL ι K) :
    action σ (x*y) d = action σ x (action σ y d) := by
  simp only [action,dagger_mul,mul_assoc]

lemma identity_action (d : GL ι K) : action σ 1 d = d := by
  rw [action,show dagger σ (1 : GL ι K) = 1 from Units.ext adj_one,one_mul,mul_one]

lemma isometry_iff (x : GL ι K) : x ∈ subgroup σ ι ↔ action σ x 1 = 1 := by
  rw [unitary σ x,action,mul_one,mul_eq_one_iff_eq_inv']

def form (σ : K ≃+* K) (x : GL ι K) := action σ x⁻¹ 1

theorem form_self (hσ : Function.Involutive σ) (x : GL ι K) :
    dagger σ (form σ x) = form σ x := by
  rw [form,action,mul_one,dagger_mul,dag2 hσ]

lemma form_invariant (hσ : Function.Involutive σ) (x : GL ι K) :
    x*g*x⁻¹ ∈ subgroup σ ι ↔ invariant σ g (form σ x) := by
  rw [isometry_iff,invariant,and_iff_right (form_self hσ x),form,
    compose_action,compose_action]
  constructor
  · intro e
    have he := congrArg (action σ x⁻¹) e
    rw [← compose_action,inv_mul_cancel,identity_action] at he
    exact he
  · intro e
    rw [e,← compose_action,mul_inv_cancel,identity_action]

theorem spectrum (x : GL ι K) :
    x*g*x⁻¹ ∈ subgroup σ ι ↔
      ∃ a : UnitsAt g, bar hσ hg h a = a ∧ unitsAt g a = form σ x := by
  rw [form_invariant hσ]
  exact ⟨from_invariant hσ hg h,fun ⟨a,ha,e⟩ ↦ e ▸ (invariant_iff hσ hg h _).mpr ha⟩

lemma translate_equiv {x y : GL ι K} :
    (∃ d : GL ι K, Commute d g ∧ action σ d (form σ x) = form σ y) ↔
    ∃ u ∈ subgroup σ ι, u * (x*g*x⁻¹) * u⁻¹ = y*g*y⁻¹ := by
  constructor
  · rintro ⟨d,hd,he⟩
    refine ⟨y*d*x⁻¹,(isometry_iff _).mpr ?_,?_⟩
    · rw [compose_action,compose_action,show action σ x⁻¹ 1 = form σ x from rfl,
        he,form,← compose_action,mul_inv_cancel,identity_action]
    · have hd' := mul_inv_eq_iff_eq_mul.mpr hd.eq
      rw [show y*d*x⁻¹*(x*g*x⁻¹)*(y*d*x⁻¹)⁻¹ = y*(d*g*d⁻¹)*y⁻¹ by group,hd']
  · rintro ⟨u,hu,he⟩
    refine ⟨y⁻¹*u*x,?_,?_⟩
    · have hc : y⁻¹*u*x*g*(y⁻¹*u*x)⁻¹ = g := by
        rw [show y⁻¹*u*x*g*(y⁻¹*u*x)⁻¹ = y⁻¹*(u*(x*g*x⁻¹)*u⁻¹)*y by group,he]
        group
      exact mul_inv_eq_iff_eq_mul.mp hc
    · rw [compose_action,compose_action,form,← compose_action x x⁻¹,mul_inv_cancel,
        identity_action,(isometry_iff _).mp hu]
      rfl

theorem unitary_equiv {x y : GL ι K}
    (ha : unitsAt g a = form σ x) (hb : unitsAt g b = form σ y) :
    related hσ hg h a b ↔
      ∃ u ∈ subgroup σ ι, u * (x*g*x⁻¹) * u⁻¹ = y*g*y⁻¹ := by
  rw [related_iff,ha,hb,translate_equiv]

#print axioms unitary_equiv
end BUFM.Jacquet.Transpose.Regular
end
