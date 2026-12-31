import DPeriodValue
import Mathlib.FieldTheory.Galois.Basic



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
open BUFM.Periods.DivisionTower
variable {k : Type v} {K D : Type u} {R : Type w} [Field k] [Field K] [CommRing R] [IsDomain R]
    [Field D] [Algebra k R] [Algebra k K]
    {σ : K ≃ₐ[k] K} {φ : R →ₐ[k] R} {j : K →ₐ[k] R} {r : R →+* D} {H : Subring D}
    {t : D} {a : K} {x : R} {m n : ℕ} {v : K → ℚ}

def orbit (σ : K ≃ₐ[k] K) (a : K) (n : ℕ) := ∏ i ∈ Finset.range n, (σ^i) a

theorem orbit_succ (σ : K ≃ₐ[k] K) (a : K) (n : ℕ) :
    orbit σ a (n+1) = σ (orbit σ a n) * a := by
  unfold orbit
  rw [map_prod,Finset.prod_range_succ',pow_zero,AlgEquiv.one_apply]
  simp only [pow_succ',AlgEquiv.mul_apply]

theorem orbit_fixed (a : K) (hn : n ≠ 0) (hs : σ^n = 1) :
    σ (orbit σ a n) = orbit σ a n := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  unfold orbit
  rw [map_prod,Finset.prod_range_succ,Finset.prod_range_succ' (fun i ↦ (σ^i) a)]
  simp only [pow_zero,AlgEquiv.one_apply]
  exact congrArg₂ (·*·) (Finset.prod_congr rfl fun i _ ↦ by
    rw [pow_succ',AlgEquiv.mul_apply]) (by rw [←AlgEquiv.mul_apply,←pow_succ',hs,AlgEquiv.one_apply])

theorem orbit_ne (σ : K ≃ₐ[k] K) (ha : a ≠ 0) (n : ℕ) : orbit σ a n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ (map_ne_zero_iff _ (σ^i).injective).mpr ha

theorem orbit_degree (ha : a ≠ 0)
    (hm : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (hs : ∀ a, v (σ a) = v a) (n : ℕ) :
    v (orbit σ a n) = (n:ℚ) * v a := by
  induction n with
  | zero =>
    have he := hm 1 1 one_ne_zero one_ne_zero
    simp only [mul_one] at he
    simp [orbit,left_eq_add.mp he]
  | succ l h =>
    rw [orbit_succ,hm _ _ ((map_ne_zero_iff _ σ.injective).mpr (orbit_ne σ ha l)) ha,
      hs,h,Nat.cast_succ,add_mul,one_mul]

theorem orbit_eigen (ha : a ≠ 0) (hσ : ∀ y, φ (j y) = j (σ y))
    (hx : φ x * j a = x) (n : ℕ) :
    ∃ z : K, z ≠ 0 ∧ φ (x^n * j z) * j (orbit σ a n) = x^n * j z := by
  induction n with
  | zero => exact ⟨1,one_ne_zero,by simp [orbit]⟩
  | succ n ih =>
    obtain ⟨z,hz,he⟩ := ih
    let w := (orbit σ a n)⁻¹*z
    have hw : w ≠ 0 := mul_ne_zero (inv_ne_zero (orbit_ne σ ha n)) hz
    have he' : x^(n+1) * j w = x * φ (x^n * j z) := by
      have hu := mul_right_cancel₀ ((map_ne_zero_iff _ j.injective).mpr (orbit_ne σ ha n))
        (show (x^n*j w) * j (orbit σ a n) = φ (x^n*j z) * j (orbit σ a n) by
          rw [he,mul_assoc,←map_mul,show w*orbit σ a n=z by
            unfold w;rw [mul_comm _ z,mul_assoc,inv_mul_cancel₀ (orbit_ne σ ha n),mul_one]])
      rw [pow_succ',mul_assoc,hu]
    refine ⟨w,hw,?_⟩
    rw [he',orbit_succ,map_mul φ x,map_mul j,← hσ,mul_comm (φ (j _)) (j a),
      mul_mul_mul_comm (φ x),hx,←map_mul,he]

#print axioms orbit_eigen
end BUFM.Periods.FilteredDescent
end
