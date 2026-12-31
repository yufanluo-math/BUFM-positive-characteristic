import KTRadicalNorm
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

open Polynomial IntermediateField
variable {R : Type u} [Field R] [Algebra K R] {d : K}

def represents (d c n : K) : Prop :=
  ∃ a b x y : K, (a^2-d*b^2) + c * (x^2-d*y^2) = n

theorem split_representation [CharZero K] {n c p q : K} (hc : c ≠ 0)
    (he : p^2-d*q^2 = -c) : represents d c n := by
  let r := (n-1)/2
  have h : c * ((p*r/c)^2 - d * (q*r/c)^2) = -r^2 := by
    calc
      _ = (p^2-d*q^2)*r^2/c := by field_simp; ring
      _ = _ := by rw [he]; field_simp; ring
  refine ⟨(n+1)/2,0,p*r/c,q*r/c,?_⟩
  rw [h]
  unfold r
  ring

theorem ratio_representation [CharZero K] {t n c p q r s : K} (hc : c ≠ 0)
    (he : (p^2-d*q^2)+(t^2-n)*(r^2-d*s^2) = -c) (ho : p*r - d*q*s = 0) :
    represents d c n := by
  let D := r^2-d*s^2
  by_cases hD : D = 0
  · change _ + _ * D = _ at he
    rw [hD,mul_zero,add_zero] at he
    exact split_representation hc he
  have h : (p^2-d*q^2)*D = -d * (q*r-p*s)^2 := by
    calc
      _ = (p*r - d*q*s)^2 - d * (q*r-p*s)^2 := by unfold D; ring
      _ = _ := by rw [ho]; ring
  refine ⟨t,(q*r-p*s)/D,r/D,s/D,?_⟩
  calc
    _ = t^2 + (-d * (q*r-p*s)^2 + c*D)/D^2 := by
      rw [show c*D = c*(r^2-d*s^2) from rfl]
      field_simp
      ring
    _ = n := by
      rw [← h,← add_mul,pow_two D,mul_div_mul_right _ _ hD]
      rw [← eq_sub_iff_add_eq',div_eq_iff hD]
      change _ + _ * D = _ at he
      linear_combination he

#print axioms ratio_representation
end BUFM.PositiveBG.Specialization.Approx.Quadratic
end
