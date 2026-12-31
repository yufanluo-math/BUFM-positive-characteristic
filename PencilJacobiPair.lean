import PencilJacobiUnit
import Mathlib.NumberTheory.Padics.RingHoms



set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Finset
namespace Jacobi
variable {p : ℕ} [Fact p.Prime]

open PadicInt
variable {F : Type u} [Field F] [Fintype F] {L : Type v} [Field L]
  {f : ℤ_[p] →+* L} {e : F ≃+* ZMod p} {χ φ : MulChar F L} {ψ : AddChar F L}
def lifts (f : ℤ_[p] →+* L) (e : F ≃+* ZMod p) (a : ℕ) (χ : MulChar F L) : Prop :=
  ∀ x : F, ∃ z : ℤ_[p], f z = χ x ∧ toZMod z = e x ^ a

def pairSum (χ φ : MulChar F L) := ∑ x, χ x * φ (1-x)

theorem pair_unit {a b : ℕ} (hχ : lifts f e a χ) (hφ : lifts f e b φ)
    (ha : 0 < a) (ha' : a < p-1) (hb : b < p-1) (h : p-1 ≤ a+b) :
    ∃ z : ℤ_[p]ˣ, pairSum χ φ = f z.val := by
  choose c hc hc' using hχ
  choose d hd hd' using hφ
  let u := ∑ x, c x * d (1-x)
  have h₁ : f u = pairSum χ φ := by
    simp only [u, pairSum, map_sum,_root_.map_mul,hc,hd]
  have h₂ : toZMod u = ∑ x : ZMod p, x^a * (1-x)^b := by
    unfold u
    rw [map_sum]
    apply Fintype.sum_equiv e.toEquiv
    intro x
    rw [_root_.map_mul,hc',hd',map_sub,_root_.map_one]
    rfl
  have hu : IsUnit u := by
    by_contra hn
    have hz := (IsLocalRing.mem_maximalIdeal _).mpr hn
    rw [← PadicInt.ker_toZMod,RingHom.mem_ker,h₂] at hz
    exact jacobi_nonzero ha ha' hb h hz
  exact ⟨hu.unit,h₁.symm⟩

theorem convolution (h : χ * φ ≠ 1) (t : F) :
    (∑ x, χ x * φ (t-x)) = (χ*φ) t * pairSum χ φ := by
  by_cases ht : t = 0
  · subst t
    have he (x : F) : χ x * φ (0-x) = φ (-1) * ((χ*φ) x) := by
      rw [zero_sub,neg_eq_neg_one_mul,_root_.map_mul,MulChar.mul_apply,mul_left_comm]
    simp_rw [he]
    rw [← mul_sum,MulChar.sum_eq_zero_of_ne_one h,MulChar.map_zero,mul_zero,zero_mul]
  rw [pairSum,mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft₀ t ht).symm _ _ fun x ↦ by
    have hx : t * ((Equiv.mulLeft₀ t ht).symm x) = x := (Equiv.mulLeft₀ t ht).apply_symm_apply _
    generalize ((Equiv.mulLeft₀ t ht).symm x) = y at *
    rw [← hx,← mul_one_sub,_root_.map_mul,_root_.map_mul,MulChar.mul_apply,mul_mul_mul_comm]

theorem gauss_pair (h : χ * φ ≠ 1) (ψ : AddChar F L) :
    gaussSum χ ψ * gaussSum φ ψ = gaussSum (χ*φ) ψ * pairSum χ φ := by
  rw [gaussSum_mul, gaussSum, sum_mul]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← sum_mul, convolution h,mul_right_comm]

end Jacobi
end BUFM.PoleProof
end

