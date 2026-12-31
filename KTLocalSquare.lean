import KTClosedSquare
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx.Quadratic
universe u v
open scoped Classical NumberField
open NumberField Reduction Primes Completions Avoidance
open SinglePlace.Induction FiniteUnits CompletedPoints Approximation
open Module Function Filter Topology
variable {K : Type u} [Field K] [NumberField K] {v : Place K}

variable {F : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]

theorem controls_sum {u : F} (hu : u ≠ 0) (h : ∀ x : F, IsSquare (x^2-u))
    {a b : F} (ha : IsSquare a) (hb : IsSquare b) : IsSquare (a+b) := by
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp (h 0)
  rw [zero_pow (by decide : 2 ≠ 0),zero_sub] at hz
  have hn : z ≠ 0 := fun he ↦ hu (neg_eq_zero.mp (hz.trans (by rw [he]; simp)))
  have h₁ (t : F) : IsSquare (t^2+1) := by
    have he := (h (z*t)).mul (IsSquare.sq z⁻¹)
    rwa [sub_eq_add_neg,hz,mul_pow,← mul_add_one, mul_comm,
      ← mul_assoc, ← mul_pow,inv_mul_cancel₀ hn,one_pow,one_mul] at he
  obtain ⟨x,rfl⟩ := (isSquare_iff_exists_sq _).mp ha
  obtain ⟨y,rfl⟩ := (isSquare_iff_exists_sq _).mp hb
  by_cases he : y = 0
  · simp [he,IsSquare.sq]
  have hh := (h₁ (x/y)).mul (IsSquare.sq y)
  rwa [div_pow,add_mul,div_mul_cancel₀ _ (pow_ne_zero _ he),one_mul] at hh

theorem negative_one {k : ℕ} (hk : 0 < k) (hp : ‖(k:F)‖ < 1)
    (h : ∀ {a b : F}, IsSquare a → IsSquare b → IsSquare (a+b)) : IsSquare (-1:F) := by
  have he (n : ℕ) : IsSquare (n:F) := by
    induction n with
    | zero => exact_mod_cast (IsSquare.zero (α:=F))
    | succ n ih => rw [Nat.cast_succ]; exact h ih IsSquare.one
  have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).sub_const (1:F)
  rw [zero_sub] at ht
  apply (square_closed (F:=F)).mem_of_tendsto ht
  exact Eventually.of_forall fun n ↦ by
    show IsSquare ((k:F)^n - 1)
    rw [← Nat.cast_pow,← Nat.cast_one (R:=F),← Nat.cast_sub (show 1 ≤ k^n from Nat.one_le_pow _ _ hk)]
    exact he _

theorem test_local [CharZero F] {k : ℕ} (hk : 0 < k) (hp : ‖(k:F)‖ < 1)
    {x : F} (hx : ¬ IsSquare x) {u : F} (hu : u ≠ 0) :
    ∃ t : F, ¬ IsSquare (t^2-u) := by
  by_contra! h
  have hi := negative_one hk hp (controls_sum hu h)
  apply hx
  rw [show x = ((x+1)/2)^2 + (-1)*((x-1)/2)^2 by ring]
  exact controls_sum hu h (IsSquare.sq _) (hi.mul (IsSquare.sq _))

#print axioms test_local
end BUFM.PositiveBG.Specialization.Approx.Quadratic
end
