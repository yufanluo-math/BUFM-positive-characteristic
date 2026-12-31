import CFOrbit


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

theorem clean_power {x : D} (hx : x ∈ H) (hn : 0<n) (h : Clean H (x^n)) : Clean H x := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ'] at h
  exact h.left hx (H.pow_mem hx _)

theorem gap_sharp {d m : ℤ} {s : D}
    (ht : t ≠ 0) (ht' : t ∈ H) (hu : ¬Clean H t)
    (hs : Clean H (t^(-d)*s)) (hx : t^m * r x∈H) (hn : 0<n) (hle : m*n ≤ d) :
    s * (r x)^n ∈ H ∧ (Clean H (s * (r x)^n) → d = m*n ∧ Clean H (t^m * r x)) := by
  obtain ⟨l,hl⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
  have hd : d = m*n + l := by omega
  have he : s * (r x)^n = t^l * ((t^m * r x)^n * (t^(-d)*s)) := by
    rw [mul_pow,←zpow_natCast t,←zpow_natCast (t^m),←zpow_mul]
    calc
      _ = t^((l:ℤ)+m*n+-d) * s * (r x)^n := by
        rw [show (l:ℤ)+m*n+-d = 0 from by omega,zpow_zero,one_mul]
      _ = _ := by rw [zpow_add₀ ht,zpow_add₀ ht]; ring
  have h₁ := H.pow_mem ht' l
  have h₂ := H.pow_mem hx n
  rw [he]
  refine ⟨H.mul_mem h₁ (H.mul_mem h₂ hs.integral),?_⟩
  intro hh
  have he₀ : l = 0 := by
    apply Classical.byContradiction; intro h
    exact hu (clean_power ht' (Nat.pos_of_ne_zero h) (hh.left h₁ (H.mul_mem h₂ hs.integral)))
  rw [he₀,pow_zero,one_mul] at hh
  exact ⟨by omega,clean_power hx hn (hh.left h₂ hs.integral)⟩

theorem sharp_ratio (h : RationalFixed φ r H)
    {q : R} {m : ℤ} (hx : IsUnit x) (hφ : φ x * q = x) (hu : Clean H (t^m * r x))
    (y : R) (hy : φ y * q = y) (ht : t^m * r y∈H) :
    ∃ c : k, y = x * algebraMap k R c := by
  obtain ⟨u,rfl⟩ := hx
  let z := y * u⁻¹.val
  have hz : z*u.val=y := by simp [z,mul_assoc]
  have he : φ z=z := by
    apply mul_right_cancel₀ u.ne_zero
    calc
      φ z * u.val = φ z * (φ u.val * q) := congrArg (φ z * ·) hφ.symm
      _ = _ := by rw [←mul_assoc,←map_mul,hz,hy]
  have hi : r z ∈ H := by
    have hm : r z * (t^m*r u.val) = t^m * r y := by rw [mul_left_comm,←map_mul,hz]
    have hc := H.mul_mem (show r z * (t^m*r u.val) ∈ H by rwa [hm]) hu.inv
    rwa [mul_assoc,mul_inv_cancel₀ hu.nz,mul_one] at hc
  obtain ⟨c,hc⟩ := h z hi he
  exact ⟨c,by rw [←hc,mul_comm,hz]⟩

#print axioms sharp_ratio
end BUFM.Periods.FilteredDescent
end
