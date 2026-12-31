import KTStableClass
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

lemma pencil_conjugate (hp : pencil σ α g p) (x : GL ι K) :
    pencil σ α (x*g*x⁻¹) (x*p*x⁻¹) := by
  unfold pencil
  rw [Units.val_mul,Units.val_mul,Units.val_mul,Units.val_mul,hp,
    mul_add,add_mul,mul_smul_comm,mul_one,smul_mul_assoc,
    ← Units.val_mul,mul_inv_cancel,Units.val_one,mul_smul_comm,smul_mul_assoc]

def contributes (σ : K ≃+* K) (α : K) (d : GL ι K) : Prop :=
  ∃ (x t : GL ι K), t ∈ subgroup σ ι ∧ pencil σ α t (action σ x d)

lemma contributes_translate (x d : GL ι K) :
    contributes σ α (action σ x d) ↔ contributes σ α d := by
  constructor
  · rintro ⟨y,t,ht,he⟩
    exact ⟨y*x,t,ht,by rw [compose_action]; exact he⟩
  · rintro ⟨y,t,ht,he⟩
    exact ⟨y*x⁻¹,t,ht,by rw [← compose_action,inv_mul_cancel_right]; exact he⟩

theorem contributes_iff (hp : pencil σ α g p) (ha : bar hσ hg h a = a) :
    contributes σ α (p * unitsAt g a) ↔ ∃ x, unitsAt g a = form σ x := by
  constructor
  · rintro ⟨x,t,ht,hp'⟩
    have he := (hp.matching (g:=x) hp' hσ ((invariant_iff hσ hg h _).mpr ha)
      (one_invariant.mpr ht)).mp (mul_one _).symm
    exact ⟨x,by rw [form,← he.2,← compose_action,inv_mul_cancel,identity_action]⟩
  · rintro ⟨x,hx⟩
    refine ⟨x,_,(spectrum hσ hg h x).mpr ⟨a,ha,hx⟩,?_⟩
    have h1 : action σ x (p * unitsAt g a) = x*p*x⁻¹ := by
      rw [hx,form,action,action,mul_one,dagger_inv,mul_assoc,mul_assoc,
        inv_mul_cancel_right,mul_assoc]
    rw [h1]
    exact pencil_conjugate hp x

#print axioms contributes_iff
end BUFM.Jacquet.Transpose.Regular
end
