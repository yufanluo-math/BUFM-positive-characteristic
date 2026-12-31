import KTInvariant
import Mathlib.GroupTheory.Subgroup.Centralizer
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

theorem one_invariant {γ : GL ι F} :
    invariant σ γ 1 ↔ γ ∈ subgroup σ ι := by
  have he : dagger σ (1 : GL ι F) = 1 := Units.ext adj_one
  rw [invariant,he,and_iff_right rfl,action,mul_one,mul_eq_one_iff_inv_eq,unitary,eq_comm]

theorem pencil.of_unitary (hp : pencil σ a γ p) (hσ : Function.Involutive σ)
    (h : γ ∈ subgroup σ ι) : norm σ p = γ := by
  simpa only [mul_one] using hp.of_invariant hσ (one_invariant.mpr h)

theorem pencil.translate (hp : pencil σ a γ p) (hp' : pencil σ a γ' p')
    (hσ : Function.Involutive σ) (h : γ ∈ subgroup σ ι) (h' : γ' ∈ subgroup σ ι) :
    action σ g p = p' ↔ g ∈ subgroup σ ι ∧ g * γ = γ' * g := by
  have he := hp.matching (g:=g) hp' hσ (one_invariant.mpr h) (one_invariant.mpr h')
  rw [mul_one,mul_one] at he
  have hg : action σ g 1 = 1 ↔ g ∈ subgroup σ ι := by
    rw [action,mul_one,mul_eq_one_iff_inv_eq,unitary,eq_comm]
  rw [he,hg,and_comm]

def stabilizer (σ : F ≃+* F) (d : GL ι F) : Subgroup (GL ι F) where
  carrier := {g | action σ g d = d}
  one_mem' := by
    have he : dagger σ (1 : GL ι F) = 1 := Units.ext adj_one
    change 1 * d * dagger σ 1 = d
    rw [he,one_mul,mul_one]
  mul_mem' {x y} hx hy := by
    change action σ (x * y) d = d
    change action σ y d = d at hy
    have hs : action σ (x * y) d = action σ x (action σ y d) := by
      unfold action
      rw [dagger_mul]
      simp only [mul_assoc]
    rw [hs,hy]
    exact hx
  inv_mem' {x} hx := by
    change x * d * dagger σ x = d at hx
    change x⁻¹ * d * dagger σ x⁻¹ = d
    rw [dagger_inv,mul_inv_eq_iff_eq_mul,inv_mul_eq_iff_eq_mul,← mul_assoc,hx]

theorem pencil.centralizer (hp : pencil σ a γ p) (hσ : Function.Involutive σ)
    (h : γ ∈ subgroup σ ι) :
    stabilizer σ p = subgroup σ ι ⊓ Subgroup.centralizer {γ} := by
  ext g
  rw [Subgroup.mem_inf,Subgroup.mem_centralizer_singleton_iff]
  exact hp.translate hp hσ h h

section
variable {L : Type*} [CommRing L] {τ : L ≃+* L} {f : F →+* L}

theorem pencil.map (hp : pencil σ a γ p) (hf : ∀ x, f (σ x) = τ (f x)) :
    pencil τ (f a) (GeneralLinearGroup.map f γ) (GeneralLinearGroup.map f p) := by
  unfold pencil
  ext i j
  rw [GeneralLinearGroup.map_apply,show p.val = _ from hp]
  by_cases he : i = j <;> simp [he,Matrix.one_apply,hf,GeneralLinearGroup.map_apply]

theorem pencil.extend (hp : pencil σ a γ p) (hp' : pencil σ a γ' p')
    (hf : ∀ x, f (σ x) = τ (f x)) (hτ : Function.Involutive τ)
    (h : γ ∈ subgroup σ ι) (h' : γ' ∈ subgroup σ ι) (x : GL ι L) :
    action τ x (GeneralLinearGroup.map f p) = GeneralLinearGroup.map f p' ↔
      x ∈ subgroup τ ι ∧ x * GeneralLinearGroup.map f γ = GeneralLinearGroup.map f γ' * x := by
  apply (hp.map hf).translate (hp'.map hf) hτ
  · rw [membership,← map_inv]
    ext i j
    rw [GeneralLinearGroup.map_apply,membership.mp h]
    exact hf _
  · rw [membership,← map_inv]
    ext i j
    rw [GeneralLinearGroup.map_apply,membership.mp h']
    exact hf _
end

#print axioms pencil.extend
#print axioms pencil.centralizer

end BUFM.PositiveBG.Hermitian.Twisted
end
