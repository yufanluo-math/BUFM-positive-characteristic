import DPeriodPeriodic


/-! # Units of the positive de Rham lattice -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v w
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 180000
variable {D : Type w} [Field D] {U : Subring D} {x y : D}

structure Clean (U : Subring D) (x : D) : Prop where
  integral : x ∈ U
  inv : x⁻¹ ∈ U
  nz : x≠0

theorem Clean.one (U : Subring D) : Clean U 1 :=
  ⟨U.one_mem,by rw [inv_one]; exact U.one_mem,one_ne_zero⟩

theorem Clean.mul (hx : Clean U x) (hy : Clean U y) : Clean U (x*y) :=
  ⟨U.mul_mem hx.integral hy.integral,by rw [mul_inv_rev]; exact U.mul_mem hy.inv hx.inv,
    mul_ne_zero hx.nz hy.nz⟩

theorem Clean.symm (hx : Clean U x) : Clean U x⁻¹ :=
  ⟨hx.inv,by rw [inv_inv]; exact hx.integral,inv_ne_zero hx.nz⟩

theorem Clean.pow (hx : Clean U x) (n : ℕ) : Clean U (x^n) :=
  ⟨U.pow_mem hx.integral _,by rw [←inv_pow]; exact U.pow_mem hx.inv _,pow_ne_zero n hx.nz⟩

theorem Clean.left (h : Clean U (x*y)) (hx : x∈U) (hy : y∈U) : Clean U x := by
  obtain ⟨hn,hv⟩ := mul_ne_zero_iff.mp h.nz
  refine ⟨hx,?_,hn⟩
  have he : y*(x*y)⁻¹=x⁻¹ := by rw [mul_inv_rev,←mul_assoc,mul_inv_cancel₀ hv,one_mul]
  exact he ▸ U.mul_mem hy h.inv

theorem Clean.factor {I : Type*} {s : Finset I} {v : I → D}
    (h : Clean U (∏ i ∈ s,v i)) (hv : ∀ i, v i∈U) (i : I) (hi : i∈s) : Clean U (v i) := by
  rw [←Finset.mul_prod_erase s v hi] at h
  exact h.left (hv i) (U.prod_mem fun j _ ↦ hv j)

theorem Clean.of_mem (hx : x ∈ U) (hu : IsUnit (⟨x,hx⟩ : U)) : Clean U x := by
  obtain ⟨u,hu⟩ := hu
  have he : x * (u⁻¹).val.val=1 := congrArg Subtype.val
    ((congrArg (· * (u⁻¹).val) hu.symm).trans (Units.mul_inv u))
  exact ⟨hx,by rw [inv_eq_of_mul_eq_one_right he]; exact (u⁻¹).val.property,
    left_ne_zero_of_mul_eq_one he⟩

theorem Clean.isUnit (hx : Clean U x) : IsUnit (⟨x,hx.integral⟩ : U) :=
  isUnit_of_mul_eq_one _ ⟨x⁻¹,hx.inv⟩ (Subtype.ext (mul_inv_cancel₀ hx.nz))

theorem Clean.of_field {F : Type*} [Field F] (j : F →+* D)
    (h : ∀ a, j a∈U) {x : F} (hx : x≠0) : Clean U (j x) :=
  ⟨h _,by rw [←map_inv₀]; exact h _,(map_ne_zero_iff _ j.injective).mpr hx⟩

theorem Clean.of_unit {B : Type*} [CommRing B] (j : B →+* D)
    (h : ∀ a, j a∈U) {x : B} (hx : IsUnit x) : Clean U (j x) :=
  Clean.of_mem (h x) (hx.map (j.codRestrict U h))

variable {K : Type u} {R : Type v} [Field K] [CommRing R] [IsDomain R]
    [Algebra K R] {f : ℕ}
    {φ : R →ₐ[K] R} {r : R →+* D} {z : R}

theorem periodic_clean (h : RationalFixed φ r U)
    (hr : ∀ c, r (algebraMap K R c)∈U) (hf : 0 < f)
    (hx : (φ^f) z=z) (hu : Bounded φ r U z) (hn : z≠0) :
    IsUnit z ∧ Clean U (r z) := by
  have hz := periodic_unit h hf hx hu hn
  refine ⟨hz,?_⟩
  let y := ∏ i ∈ Finset.range f,(φ^i) z
  have hy : r y ∈ U := by
    unfold y
    rw [map_prod]
    exact U.prod_mem fun i _ ↦ hu i
  obtain ⟨c,hc⟩ := h y hy (cyclic_prod φ hf hx)
  have h' : IsUnit y := IsUnit.prod_iff.mpr fun _ _ ↦ hz.map _
  have hv : Clean U (r y) := by
    rw [hc] at h' ⊢
    exact Clean.of_field (r.comp (algebraMap K R)) hr (show c≠0 from
      fun h₀ ↦ h'.ne_zero (by rw [h₀,map_zero]))
  unfold y at hv
  rw [map_prod] at hv
  have hk := hv.factor hu 0 (Finset.mem_range.mpr hf)
  rwa [pow_zero,AlgHom.one_apply] at hk

end BUFM.Periods.DivisionTower
end
