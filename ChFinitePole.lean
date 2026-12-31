import ChPrimes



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

def omitZeta (S : Finset (Place K)) := sift pid_prime S (trivialIdeal K)

def correction (S : Finset (Place K)) (s : ℝ) :=
   ∏ v ∈ S, (1 - ((N (pid v) ^ (-s) : ℝ) : ℂ))

theorem correction_cont (S : Finset (Place K)) : Continuous (correction S) := by
  apply continuous_finset_prod
  intro v _
  have hc : Continuous (fun s : ℝ ↦ N (pid v) ^ s) :=
    continuous_iff_continuousAt.mpr fun _ ↦
      Real.continuousAt_const_rpow (N_pos (pid_prime v).ne_zero).ne'
  exact continuous_const.sub (Complex.continuous_ofReal.comp (hc.comp continuous_neg))

theorem correction_ne (S : Finset (Place K)) : correction S 1 ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro v _
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.ofReal_ne_zero]
  exact (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (N_gt_one (pid_prime v)) (by norm_num))).ne'

theorem omit_decomp (S : Finset (Place K)) {s : ℝ} (hs : 1 < s) :
    Dirichlet (omitZeta S) s = correction S s * Dirichlet (trivialIdeal K) s := by
  rw [omitZeta,(trivial_coef K).sieve pid_prime pid_inj hs]
  simp only [correction,trivial_term hs]

theorem omit_residue (S : Finset (Place K)) :
    NonzeroLimit (polar (Dirichlet (omitZeta S))) := by
  obtain ⟨c,hc,ht⟩ := zeta_residue K
  have h := ((correction_cont S).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  refine ⟨_,mul_ne_zero (correction_ne S) hc,(h.mul ht).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [polar,polar,omit_decomp S (show 1 < s from hs),mul_left_comm]

def EulerFactors (f : Place K → ℂ) (S : Finset (Place K)) (s : ℝ) (v : outside S) :=
  (1 - f v.val * (((Primes.norm v.val : ℝ) ^ (-s) : ℝ) : ℂ))⁻¹

theorem has_euler (S : Finset (Place K)) (a : Ideal (𝓞 K) →*₀ ℂ) (ha : Coef a)
    (f : Place K → ℂ) (hf : ∀ v ∉ S, a (pid v) = f v) {s : ℝ} (hs : 1 < s) :
    HasProd (EulerFactors f S s) (Dirichlet (sift pid_prime S a) s) := by
  have he := (sift_covers S a).euler (ha.sifted _ S) (index_prime S) (index_inj S) hs
  convert he using 1
  funext v
  rw [contribution,indexP,sift_apply,if_pos ((avoids_pid v.val).mpr v.property),
    hf v.val v.property, N_pid]
  rfl

theorem has_omit (S : Finset (Place K)) {s : ℝ} (hs : 1 < s) :
    HasProd (EulerFactors 1 S s) (Dirichlet (omitZeta S) s) :=
  has_euler S (trivialIdeal K) (trivial_coef K) 1
    (fun v _ ↦ trivial_apply (pid_prime v).ne_zero) hs

end BUFM.Cheb
end
