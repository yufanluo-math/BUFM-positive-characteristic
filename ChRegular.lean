import ChSign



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
variable {H₀ : Type u} [CommGroup H₀]
variable {ρ : (Ideal (𝓞 K))⁰ →* H₀} {χ : H₀ →* ℂˣ}

def value (ρ : (Ideal (𝓞 K))⁰ →* H₀) (v : Place K) := ρ (nz (pid v) (pid_prime v).ne_zero)

def LSeries (ρ : (Ideal (𝓞 K))⁰ →* H₀) (χ : H₀ →* ℂˣ) (S : Finset (Place K)) :=
  Dirichlet (sift pid_prime S (toChar ρ χ))

theorem LSeries_hasProd (ρ : (Ideal (𝓞 K))⁰ →* H₀) (hχ : bounded χ)
    (S : Finset (Place K)) {s : ℝ} (hs : 1 < s) :
    HasProd (EulerFactors (fun v ↦ χ (value ρ v)) S s) (LSeries ρ χ S s) :=
  has_euler S _ (toChar_coef ρ hχ) _ (fun v _ ↦ toChar_nz ρ χ (pid_prime v).ne_zero) hs

theorem principal_pole (ρ : (Ideal (𝓞 K))⁰ →* H₀) (S : Finset (Place K)) :
    NonzeroLimit (polar (LSeries ρ 1 S)) := by
  rw [LSeries,toChar_triv]
  exact omit_residue _

theorem nontrivial_limit (hχ : bounded χ) (h : Admissible ρ S M) (hm : M ≠ 0)
    (hs : ∀ v ∈ S, M ≤ pid v)
    (hp : ∀ t : Finset (Place K), ∃ v ∉ t, χ (value ρ v) ≠ 1) :
    Limit (LSeries ρ χ S) := by
  obtain ⟨v,hv,he⟩ := hp (S ∪ (finite_dvd hm).toFinset)
  have hvS : v ∉ S := fun e ↦ hv (Finset.mem_union_left _ e)
  have hn : ¬pid v ∣ M := fun hd ↦ hv
    (Finset.mem_union_right _ ((finite_dvd hm).mem_toFinset.mpr hd))
  refine (h.stable hs χ).regular ((toChar_coef ρ hχ).sifted pid_prime S) (pid_prime v) hn ?_
  rw [sift_apply,if_pos ((avoids_pid v).mpr hvS),toChar_nz _ _ (pid_prime v).ne_zero]
  exact fun e ↦ he (Units.ext e)

end BUFM.Cheb
end
