import KTRegularUnits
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


def related (a b : UnitsAt g) : Prop :=
  ∃ z : UnitsAt g, productNorm hσ hg h z * a = b

theorem related_iff :
    related hσ hg h a b ↔
      ∃ x : GL ι K, Commute x g ∧ action σ x (unitsAt g a) = unitsAt g b := by
  have he (u : UnitsAt g) :
      action σ (unitsAt g u) (unitsAt g a) = unitsAt g b ↔ productNorm hσ hg h u * a = b := by
    rw [action,← bar_apply hσ hg h,← map_mul,← map_mul,(unitsAt_injective h).eq_iff]
    change _ ↔ u * bar hσ hg h u * a = _
    rw [mul_assoc u,mul_comm a,mul_assoc]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨_,unitsAt_commutes u,(he u).mpr hu⟩
  · rintro ⟨x,hx,e⟩
    obtain ⟨u,rfl⟩ := (unitsAt_iff h x).mp hx
    exact ⟨u,(he u).mp e⟩

theorem from_invariant {H : GL ι K} (he : invariant σ g H) :
    ∃ a : UnitsAt g, bar hσ hg h a = a ∧ unitsAt g a = H := by
  have hc := he.2
  rw [action,(unitary σ _).mp hg,mul_inv_eq_iff_eq_mul] at hc
  obtain ⟨a,rfl⟩ := (unitsAt_iff h H).mp hc.symm
  exact ⟨a,(invariant_iff hσ hg h _).mp he,rfl⟩

theorem parameterize (hp : pencil σ α g p) (d : GL ι K) :
    Twisted.norm σ d = g ↔ ∃ a : UnitsAt g,
      bar hσ hg h a = a ∧ d = p * unitsAt g a := by
  constructor
  · intro hd
    obtain ⟨a,ha,he⟩ := from_invariant hσ hg h (hp.to_invariant hσ hd)
    exact ⟨a,ha,by rw [he,mul_inv_cancel_left]⟩
  · rintro ⟨a,ha,rfl⟩
    exact hp.of_invariant hσ ((invariant_iff hσ hg h a).mpr ha)

theorem twist_equiv (hp : pencil σ α g p)
    (ha : bar hσ hg h a = a) (hb : bar hσ hg h b = b) :
    related hσ hg h a b ↔
      ∃ x : GL ι K, action σ x (p * unitsAt g a) = p * unitsAt g b := by
  have h₁ := hp.of_invariant hσ ((invariant_iff hσ hg h a).mpr ha)
  have h₂ := hp.of_invariant hσ ((invariant_iff hσ hg h b).mpr hb)
  rw [related_iff]
  have he (x : GL ι K) (hx : Commute x g) :
      action σ x (p * unitsAt g a) = p * action σ x (unitsAt g a) := by
    rw [action,action,← mul_assoc x,hp.intertwine hp hx.eq]
    simp only [mul_assoc]
  constructor
  · rintro ⟨x,hx,hw⟩
    exact ⟨x,(he _ hx).trans (congrArg (p * ·) hw)⟩
  · rintro ⟨x,hx⟩
    have ht := congrArg (Twisted.norm σ) hx
    rw [norm_action hσ,h₁,h₂,mul_inv_eq_iff_eq_mul] at ht
    exact ⟨x,ht,mul_left_cancel ((he x ht).symm.trans hx)⟩

#print axioms twist_equiv
end BUFM.Jacquet.Transpose.Regular
end
