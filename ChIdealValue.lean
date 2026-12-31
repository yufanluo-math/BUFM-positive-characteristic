import ChFinitePole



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

def nz (I : Ideal (𝓞 K)) (h : I ≠ 0) : (Ideal (𝓞 K))⁰ :=
  ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr h⟩

def toChar (ρ : (Ideal (𝓞 K))⁰ →* H₀) (χ : H₀ →* ℂˣ) : Ideal (𝓞 K) →*₀ ℂ where
  toFun I := if h : I ≠ 0 then (χ (ρ (nz I h)) : ℂ) else 0
  map_zero' := dif_neg (not_not.mpr rfl)
  map_one' := by
    rw [dif_pos one_ne_zero,show nz (1 : Ideal (𝓞 K)) one_ne_zero = 1 by rfl,
      map_one,map_one,Units.val_one]
  map_mul' I J := by
    by_cases hi : I = 0
    · rw [hi,zero_mul,dif_neg (not_not.mpr rfl),zero_mul]
    by_cases hj : J = 0
    · rw [hj,mul_zero,dif_neg (not_not.mpr rfl),mul_zero]
    rw [dif_pos (mul_ne_zero hi hj),dif_pos hi,dif_pos hj,
      show nz (I*J) _ = nz I hi * nz J hj by rfl,map_mul,map_mul,Units.val_mul]

theorem toChar_nz (ρ : (Ideal (𝓞 K))⁰ →* H₀) (χ : H₀ →* ℂˣ) (h : I ≠ 0) :
    toChar ρ χ I = χ (ρ (nz I h)) := dif_pos h

theorem toChar_nonzero (ρ : (Ideal (𝓞 K))⁰ →* H₀) (χ : H₀ →* ℂˣ) (h : I ≠ 0) :
    toChar ρ χ I ≠ 0 := by rw [toChar_nz ρ χ h];exact Units.ne_zero _

theorem toChar_triv (ρ : (Ideal (𝓞 K))⁰ →* H₀) : toChar ρ 1 = trivialIdeal K := by
  ext I
  by_cases h : I = 0
  · rw [h,map_zero,map_zero]
  · rw [toChar_nz ρ 1 h,trivial_apply h];rfl

def bounded (χ : H₀ →* ℂˣ) := ∀ x : H₀, ‖(χ x : ℂ)‖ = 1

theorem toChar_coef (ρ : (Ideal (𝓞 K))⁰ →* H₀) (h : bounded χ) : Coef (toChar ρ χ) := by
  refine ⟨map_zero _,fun I ↦ ?_⟩
  by_cases hI : I = 0
  · rw [hI,map_zero,norm_zero]; exact zero_le_one
  · rw [toChar_nz _ _ hI,h]

def principalValue (ρ : (Ideal (𝓞 K))⁰ →* H₀) {x : 𝓞 K} (hx : x ≠ 0) :=
  ρ (nz (Ideal.span {x}) (mt Ideal.span_singleton_eq_bot.mp hx))

def Admissible (ρ : (Ideal (𝓞 K))⁰ →* H₀) (S : Finset (Place K)) (M : Ideal (𝓞 K)) :=
  ∀ (J : Ideal (𝓞 K)), J ≠ 0 → ∀ x ∈ J, avoids pid S (idx J x) →
    ∀ t ∈ M * J, ∀ hc : Close x (x+t),
    principalValue ρ hc.left = principalValue ρ hc.right

theorem Admissible.stable (h : Admissible ρ S M) (hM : ∀ v ∈ S, M ≤ pid v)
    (χ : H₀ →* ℂˣ) : Stable (sift pid_prime S (toChar ρ χ)) M := by
  intro J hJ x hx t ht hc
  rw [sift_apply,sift_apply,shift_avoids hJ hM hx ht]
  by_cases he : avoids pid S (idx J x)
  · rw [if_pos he,if_pos he]
    apply mul_right_cancel₀ (toChar_nonzero ρ χ hJ)
    rw [← map_mul,← map_mul,idx_product hx,idx_product (J.add_mem hx (Ideal.mul_le_left ht)),
      toChar_nz _ _ (mt Ideal.span_singleton_eq_bot.mp hc.left),
      toChar_nz _ _ (mt Ideal.span_singleton_eq_bot.mp hc.right)]
    exact congrArg (fun a ↦ (χ a : ℂ)) (h J hJ x hx he t ht hc)
  · rw [if_neg he,if_neg he]

end BUFM.Cheb
end
