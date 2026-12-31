import ChGeometric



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


def trivialIdeal (K : Type u) [Field K] [NumberField K] : Ideal (𝓞 K) →*₀ ℂ where
  toFun I := if I = 0 then 0 else 1
  map_zero' := if_pos rfl
  map_one' := if_neg one_ne_zero
  map_mul' I J := by
    by_cases hI : I = 0
    · rw [hI,zero_mul,if_pos rfl,zero_mul]
    by_cases hJ : J = 0
    · rw [hJ,mul_zero,if_pos rfl,mul_zero]
    rw [if_neg (mul_ne_zero hI hJ),if_neg hI,if_neg hJ,one_mul]

theorem trivial_apply (h : I ≠ 0) : trivialIdeal K I = 1 := if_neg h

theorem trivial_coef (K : Type u) [Field K] [NumberField K] : Coef (trivialIdeal K) := by
  refine ⟨map_zero _,fun I ↦ ?_⟩
  by_cases h : I = 0
  · rw [h,map_zero,norm_zero]; exact zero_le_one
  · rw [trivial_apply h,norm_one]

theorem trivial_stable (K : Type u) [Field K] [NumberField K] :
    Stable (trivialIdeal K) 1 := by
  intro J _ x hx t ht hc
  rw [trivial_apply (idx_nz hx hc.left),
    trivial_apply (idx_nz (J.add_mem hx (Ideal.mul_le_left ht)) hc.right)]

theorem prime_ex (K : Type u) [Field K] [NumberField K] :
    ∃ P : Ideal (𝓞 K), Prime P := by
  obtain ⟨P,hP⟩ := Ideal.exists_maximal (𝓞 K)
  have hn := Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField K)
  exact ⟨P,(Ideal.prime_iff_isPrime hn).mpr hP.isPrime⟩

theorem N_gt_one (hp : Prime I) : 1 < N I := by
  haveI : Nontrivial (𝓞 K ⧸ I) := Ideal.Quotient.nontrivial
    (fun he ↦ hp.not_unit (Ideal.isUnit_iff.mpr he))
  haveI := residue_finite hp.ne_zero
  rw [N,Ideal.absNorm_apply,Submodule.cardQuot_apply]
  exact_mod_cast (Finite.one_lt_card (α := (𝓞 K ⧸ I)))

theorem trivial_polar (K : Type u) [Field K] [NumberField K] :
    Limit (polar (Dirichlet (trivialIdeal K))) := by
  obtain ⟨P,hP⟩ := prime_ex K
  exact (trivial_stable K).polar (trivial_coef K) hP hP.not_dvd_one (N_gt_one hP)
    (trivial_apply hP.ne_zero)

def zeta (K : Type u) [Field K] [NumberField K] (s : ℝ) := ∑' I : Ideal (𝓞 K), N I ^ (-s)

theorem trivial_term {s : ℝ} (hs : 1 < s) (I : Ideal (𝓞 K)) :
    contribution (trivialIdeal K) s I = ((N I ^ (-s) : ℝ) : ℂ) := by
  by_cases h : I = 0
  · rw [h,contribution_zero,N_zero,Real.zero_rpow (show -s ≠ 0 by linarith),Complex.ofReal_zero]
  · rw [contribution,trivial_apply h,one_mul]

theorem zeta_sum (K : Type u) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable fun I : Ideal (𝓞 K) ↦ N I ^ (-s) := by
  apply Complex.summable_ofReal.mp
  exact ((trivial_coef K).sum hs).congr (fun I ↦ trivial_term hs I)

theorem trivial_dirichlet (K : Type u) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Dirichlet (trivialIdeal K) s = (zeta K s : ℂ) := by
  rw [Dirichlet,zeta, Complex.ofReal_tsum]
  exact tsum_congr (trivial_term hs)

end BUFM.Cheb
end

