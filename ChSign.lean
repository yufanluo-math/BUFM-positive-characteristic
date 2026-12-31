import ChIdealValue



noncomputable section
namespace BUFM.Cheb
open NumberField Module
open scoped NumberField Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
universe u
variable {K : Type u} [Field K] [NumberField K]

open scoped nonZeroDivisors Topology
open Set Filter
variable {I J : Ideal (𝓞 K)}

variable {S : Finset (Place K)} {M : Ideal (𝓞 K)}

theorem arch_real (τ : K →+* ℝ) (x : 𝓞 K) :
    low x ≤ |τ (x : K)| ∧ |τ (x : K)| ≤ H x := by
  let w := InfinitePlace.mk (Complex.ofRealHom.comp τ)
  have e : w (x : K) = |τ (x : K)| := by
    change ‖((τ (x : K) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [← e]
  exact ⟨low_le x w,arch_le x w⟩

theorem Close.real_pos {x y : 𝓞 K} (h : Close x y) (τ : K →+* ℝ) :
    0 < τ (y : K) / τ (x : K) := by
  have ht := (arch_real τ (x-y)).2.trans_lt (h.lt_low.trans_le (arch_real τ x).1)
  change |τ ((x : K) - (y : K))| < _ at ht
  rw [map_sub] at ht
  rcases le_total 0 (τ (x : K)) with h₁|h₁
  · rw [abs_of_nonneg h₁] at ht
    exact div_pos (by linarith [(abs_lt.mp ht).2]) (by linarith [abs_nonneg (τ (x:K)-τ (y:K))])
  · rw [abs_of_nonpos h₁] at ht
    exact div_pos_of_neg_of_neg (by linarith [(abs_lt.mp ht).1])
      (by linarith [abs_nonneg (τ (x:K)-τ (y:K))])

theorem exists_multiple (S : Finset (Place K)) :
    ∃ b : ℕ, 0 < b ∧ ∀ v ∈ S, Primes.below v ∣ b := by
  have h (v : Place K) : 0 < Primes.below v := by
    haveI := residue_finite (pid_prime v).ne_zero
    haveI : Nontrivial (𝓞 K ⧸ pid v) := Ideal.Quotient.nontrivial v.property.1.ne_top
    exact Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite (𝓞 K ⧸ pid v))
  exact ⟨∏ v ∈ S, Primes.below v,Finset.prod_pos (fun v _ ↦ h v),
    fun v hv ↦ Finset.dvd_prod_of_mem _ hv⟩

def modulus (K : Type u) [Field K] [NumberField K] (m b : ℕ) :=
  Ideal.span {(m:𝓞 K) * b}

theorem modulus_ne {m b : ℕ} (hm : m ≠ 0) (hb : 0 < b) : modulus K m b ≠ 0 :=
  mt Ideal.span_singleton_eq_bot.mp (mul_ne_zero (Nat.cast_ne_zero.mpr hm)
    (Nat.cast_ne_zero.mpr hb.ne'))

theorem modulus_le {m b : ℕ} {v : Place K} (hb : Primes.below v ∣ b) :
    modulus K m b ≤ pid v := by
  have h : (Primes.below v : 𝓞 K) ∈ pid v := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_natCast]
    exact CharP.cast_eq_zero (𝓞 K ⧸ pid v) (ringChar (𝓞 K ⧸ pid v))
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  apply (pid v).mul_mem_left
  obtain ⟨u,rfl⟩ := hb
  rw [Nat.cast_mul]
  exact (pid v).mul_mem_right _ h

theorem regular_element {x : 𝓞 K} (hx : x ∈ J) (he : avoids pid S (idx J x))
    {v : Place K} (hv : v ∈ S) : ∃ b : 𝓞 K, b ∉ pid v ∧ ∀ z ∈ J, x ∣ b*z := by
  have h : ¬ idx J x ≤ pid v := mt Ideal.dvd_iff_le.mpr (he v hv)
  obtain ⟨b,hb,hne⟩ := Set.not_subset.mp h
  refine ⟨b,hne,fun z hz ↦ Ideal.mem_span_singleton.mp ?_⟩
  rw [← idx_product hx]
  exact Ideal.mul_mem_mul hb hz

end BUFM.Cheb
end

