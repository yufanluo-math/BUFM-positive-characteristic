import KTNormOrbit
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
noncomputable section
open scoped Classical
namespace BUFM.PositiveBG.Hermitian.Twisted
open Matrix
universe u v
variable {F : Type u} [CommRing F] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {σ : F ≃+* F}
variable {γ γ' d p p' H H' g : GL ι F} {a : F}

def pencil (σ : F ≃+* F) (a : F) (γ p : GL ι F) : Prop :=
  p.val = a • (1 : Matrix ι ι F) + σ a • γ.val

section
variable {L : Type u} [Field L] {τ : L ≃+* L}
theorem pencil.family [CharZero L] {b : L} (hb : τ b ≠ b) (S : Finset (GL ι L)) :
    ∃ a : L, ∀ γ ∈ S, ∃ p : GL ι L, pencil τ a γ p := by
  obtain ⟨a,h⟩ := regular_pencil hb (S.image Units.val)
  refine ⟨a,fun γ hγ ↦ ?_⟩
  have H := h γ.val (Finset.mem_image_of_mem _ hγ)
  exact ⟨H.unit,H.unit_spec⟩

theorem pencil.exists [CharZero L] {b : L} (hb : τ b ≠ b) (γ : GL ι L) :
    ∃ a : L, ∃ p : GL ι L, pencil τ a γ p := by
  obtain ⟨a,h⟩ := pencil.family hb {γ}
  exact ⟨a,h _ (Finset.mem_singleton_self γ)⟩

end

theorem pencil.adjoint (hp : pencil σ a γ p) (hσ : Function.Involutive σ) :
    (dagger σ p).val = σ a • (1 : Matrix ι ι F) + a • (dagger σ γ).val := by
  change adj σ p.val = σ a • (1 : Matrix ι ι F) + a • adj σ γ.val
  have he (x y : F) (A B : Matrix ι ι F) :
      adj σ (x • A + y • B) = σ x • adj σ A + σ y • adj σ B := by
    ext i j
    change σ (x * A j i + y * B j i) = σ x * σ (A j i) + σ y * σ (B j i)
    rw [map_add,map_mul,map_mul]
  rw [show p.val = _ from hp,he,adj_one,hσ a]

theorem pencil.intertwine (hp : pencil σ a γ p) (hp' : pencil σ a γ' p')
    (hg : g * γ = γ' * g) : g * p = p' * g := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,show p.val = _ from hp,show p'.val = _ from hp',
    Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_smul,one_mul,mul_one,← Units.val_mul,hg,Units.val_mul]

def invariant (σ : F ≃+* F) (γ H : GL ι F) : Prop :=
  dagger σ H = H ∧ action σ γ H = H

theorem norm_fixed (hσ : Function.Involutive σ) (hd : norm σ d = γ) :
    action σ γ d = d := by
  have he := norm_eq.mp hd
  have ht := congrArg (dagger σ) he
  rw [dagger_mul,dag2 hσ] at ht
  unfold action
  rw [mul_assoc,ht,he]

theorem pencil.to_invariant (hp : pencil σ a γ p) (hσ : Function.Involutive σ)
    (hd : norm σ d = γ) : invariant σ γ (p⁻¹ * d) := by
  have he := norm_eq.mp hd
  have ht := congrArg (dagger σ) he
  rw [dagger_mul,dag2 hσ] at ht
  constructor
  · rw [dagger_mul,dagger_inv,mul_inv_eq_iff_eq_mul,mul_assoc,eq_comm,inv_mul_eq_iff_eq_mul]
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,hp.adjoint hσ,show p.val = _ from hp,
      Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_smul,one_mul,mul_one,← Units.val_mul,ht,← Units.val_mul,he,add_comm]
  · have hc := hp.intertwine hp (show γ * γ = γ * γ from rfl)
    have hc' : γ * p⁻¹ = p⁻¹ * γ := by
      rw [mul_inv_eq_iff_eq_mul,mul_assoc,hc,inv_mul_cancel_left]
    unfold action
    rw [← mul_assoc,hc',mul_assoc,mul_assoc,ht,he]

theorem pencil.of_invariant (hp : pencil σ a γ p) (hσ : Function.Involutive σ)
    (hH : invariant σ γ H) : norm σ (p * H) = γ := by
  rw [norm_eq,dagger_mul,hH.1,← mul_assoc]
  apply Units.ext
  have he : (γ.val * H.val) * (dagger σ γ).val = H.val :=
    congrArg Units.val hH.2
  rw [Units.val_mul,Units.val_mul,Units.val_mul,hp.adjoint hσ,show p.val = _ from hp,
    Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_smul,one_mul,mul_one,he,add_comm]

def pencil.fibre (hp : pencil σ a γ p) (hσ : Function.Involutive σ) :
    {d : GL ι F // norm σ d = γ} ≃ {H : GL ι F // invariant σ γ H} where
  toFun d := ⟨p⁻¹ * d.val,hp.to_invariant hσ d.prop⟩
  invFun H := ⟨p * H.val,hp.of_invariant hσ H.prop⟩
  left_inv _ := Subtype.ext (mul_inv_cancel_left _ _)
  right_inv _ := Subtype.ext (inv_mul_cancel_left _ _)

theorem pencil.matching (hp : pencil σ a γ p) (hp' : pencil σ a γ' p')
    (hσ : Function.Involutive σ) (hH : invariant σ γ H) (hH' : invariant σ γ' H') :
    action σ g (p * H) = p' * H' ↔ g * γ = γ' * g ∧ action σ g H = H' := by
  have he (hg : g * γ = γ' * g) : action σ g (p * H) = p' * action σ g H := by
    unfold action
    rw [← mul_assoc,hp.intertwine hp' hg,mul_assoc,mul_assoc,mul_assoc]
  constructor
  · intro h
    have e := congrArg (norm σ) h
    rw [norm_action hσ,hp.of_invariant hσ hH,hp'.of_invariant hσ hH',
      mul_inv_eq_iff_eq_mul] at e
    exact ⟨e,mul_left_cancel ((he e).symm.trans h)⟩
  · rintro ⟨e,h⟩
    exact (he e).trans (congrArg (p' * ·) h)

#print axioms pencil.fibre
#print axioms pencil.matching

end BUFM.PositiveBG.Hermitian.Twisted
end
