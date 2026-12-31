import CFSharp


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

structure ScalarData (σ : K ≃ₐ[k] K) (φ : R →ₐ[k] R) (j : K →ₐ[k] R)
    (r : R →+* D) (H : Subring D) (t : D) (v : K → ℚ) : Prop where
  comm : ∀ y, φ (j y) = j (σ y)
  mult : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b
  stable : ∀ a, v (σ a) = v a
  mem : ∀ c, r (j c) ∈ H
  fixed : RationalFixed φ r H
  t_ne : t ≠ 0
  positive : t ∈ H
  proper : ¬ Clean H t
  correction : ∀ q : k, q ≠ 0 → ∃ (s : R) (d : ℤ),
    (d:ℚ) = v (algebraMap k K q) ∧ φ s = s * algebraMap k R q ∧ Clean H (t^(-d)*r s)

namespace ScalarData
variable (A : ScalarData σ φ j r H t v)

include A in
theorem rational (h : σ a=a) : ∃ q : k, a = algebraMap k K q := by
  obtain ⟨q,hq⟩ := A.fixed _ (A.mem a) ((A.comm a).trans (congrArg j h))
  exact ⟨q,j.injective (hq.trans (j.commutes q).symm)⟩

include A in
theorem base (q : k) : r (algebraMap k R q)∈H := by
  rw [←j.commutes]
  exact A.mem _

include A in
theorem units (hx : x ≠ 0) (hi : r x∈H) (hf : φ x=x) : IsUnit x ∧ Clean H (r x) := by
  obtain ⟨q,rfl⟩ := A.fixed x hi hf
  have hq : q ≠ 0 := by intro hz; rw [hz,map_zero] at hx; exact hx rfl
  exact ⟨(isUnit_iff_ne_zero.mpr hq).map _,Clean.of_field (r.comp _) A.base hq⟩

include A in
theorem sharp [FiniteDimensional k K] {m : ℤ} (hx : x ≠ 0) (hφ : φ x * j a = x)
    (hm : (m:ℚ) ≤ v a) (ht : t^m * r x∈H) :
    IsUnit x ∧ (m:ℚ) = v a ∧ Clean H (t^m * r x) := by
  let n := orderOf σ
  have hn : 0<n := orderOf_pos σ
  have ha : a≠0 := by intro e; rw [e,map_zero,mul_zero] at hφ; exact hx hφ.symm
  obtain ⟨q,hq⟩ := A.rational (orbit_fixed a hn.ne' (pow_orderOf_eq_one σ))
  have hq' : q≠0 := by intro e; rw [e,map_zero] at hq; exact orbit_ne σ ha n hq
  obtain ⟨s,d,hd,hs,hu⟩ := A.correction q hq'
  rw [←hq,orbit_degree ha A.mult A.stable] at hd
  have hp : 0 < (n:ℚ) := by exact_mod_cast hn
  have hl : m * (n:ℤ) ≤ d := by
    have hh := mul_le_mul_of_nonneg_left hm hp.le
    rw [←hd,mul_comm] at hh
    exact_mod_cast hh
  obtain ⟨z,hz,hf⟩ := orbit_eigen ha A.comm hφ n
  rw [hq,j.commutes] at hf
  obtain ⟨hi,hc⟩ := gap_sharp A.t_ne A.positive A.proper hu ht hn hl
  let Y := s * x^n * j z
  have he : φ Y=Y := by
    unfold Y
    rw [mul_assoc,map_mul,hs,mul_assoc,mul_comm (algebraMap k R q),hf]
  have hs' : s ≠ 0 := by
    intro e
    have h₀ := hu.nz
    rw [e,map_zero,mul_zero] at h₀
    exact h₀ rfl
  have hy : Y ≠ 0 := mul_ne_zero (mul_ne_zero hs' (pow_ne_zero _ hx))
    ((map_ne_zero_iff _ j.injective).mpr hz)
  have hy' : r Y ∈ H := by
    unfold Y
    rw [map_mul,map_mul,map_pow]
    exact H.mul_mem hi (A.mem z)
  obtain ⟨hb,hc'⟩ := A.units hy hy' he
  unfold Y at hb hc'
  rw [map_mul,map_mul,map_pow] at hc'
  obtain ⟨hde,hclean⟩ := hc (hc'.left hi (A.mem z))
  rw [hde,Int.cast_mul,Int.cast_natCast,mul_comm] at hd
  exact ⟨(isUnit_pow_iff hn.ne').mp (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hb).1).2,mul_left_cancel₀ hp.ne' hd,hclean⟩

end ScalarData
#print axioms ScalarData.sharp
end BUFM.Periods.FilteredDescent
end
