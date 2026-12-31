import Mathlib.NumberTheory.GaussSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination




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

theorem factorial_nonzero {n : ℕ} (h : n < p) :
    (n.factorial : ZMod p) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (by
      rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
      exact Nat.not_dvd_of_pos_of_lt (by omega) h) (ih (by omega))

theorem binomial_nonzero {n k : ℕ} (h : n < p) (hk : k ≤ n) :
    (n.choose k : ZMod p) ≠ 0 := by
  intro hz
  apply factorial_nonzero h
  rw [← Nat.choose_mul_factorial_mul_factorial hk,Nat.cast_mul,Nat.cast_mul,hz,zero_mul,zero_mul]

theorem power_sum {k : ℕ} (hk : 0 < k) (h : k < 2*(p-1)) :
    (∑ x : ZMod p, x ^ k) = if k = p-1 then -1 else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  rcases lt_trichotomy k (p-1) with hl|hl|hl
  · rw [if_neg hl.ne]
    exact FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; exact hl)
  · rw [if_pos hl,hl]
    have hs (x : ZMod p) : x^(p-1) = (1 : ZMod p) - (if x = 0 then 1 else 0) := by
      by_cases hx : x = 0
      · rw [hx,if_pos rfl,zero_pow (by omega),sub_self]
      rw [if_neg hx, sub_zero]
      simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one x hx
    simp_rw [hs]
    simp [sum_sub_distrib,ZMod.card]
  rw [if_neg hl.ne']
  have hs (x : ZMod p) : x^k = x^(k-(p-1)) := by
    by_cases hx : x = 0
    · rw [hx,zero_pow hk.ne',zero_pow (by omega)]
    have hv : x^(p-1)=1 := by
      simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one x hx
    conv_lhs => rw [← Nat.sub_add_cancel hl.le, pow_add,hv,mul_one]
  simp_rw [hs]
  exact FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)

theorem jacobi_nonzero {a b : ℕ} (ha : 0 < a) (ha' : a < p-1) (hb : b < p-1)
    (h : p-1 ≤ a+b) : (∑ x : ZMod p, x^a * (1-x)^b) ≠ 0 := by
  have he (x : ZMod p) :
      x^a * (1-x)^b = ∑ k ∈ range (b+1),
        ((-1:ZMod p)^k * (b.choose k : ZMod p)) * x^(a+k) := by
    rw [sub_eq_add_neg,add_comm (1:ZMod p),add_pow,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [one_pow,← neg_one_mul x,mul_pow,pow_add]
    ring
  let f := fun k ↦ (-1:ZMod p)^k * (b.choose k : ZMod p)
  have hz : (∑ x : ZMod p, x^a * (1-x)^b) =
      ∑ k ∈ range (b+1), f k * (∑ x : ZMod p, x^(a+k)) := by
    simp_rw [he]
    rw [sum_comm]
    simp only [f,mul_sum]
  rw [hz,sum_eq_single_of_mem (p-1-a) (mem_range.mpr (by omega))]
  · rw [power_sum (by omega) (by omega),if_pos (by omega)]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (binomial_nonzero (by omega) (by omega))) (neg_ne_zero.mpr one_ne_zero)
  intro k hk hk'
  rw [mem_range] at hk
  rw [power_sum (by omega) (by omega),if_neg (by omega),mul_zero]

end Jacobi
end BUFM.PoleProof
end

