import DPeriodValue


/-! # A simultaneous lower bound on orders and the determinant test for sharpness -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v w z
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 180000
variable {B : Type u} {D : Type w} [CommRing B] [Field D] {I : Type v} {ι : Type z} [Fintype ι]
    {U : Subring D} {t : D} {i : I} {J : I → B →+* D} {x y : B}

def weight (i : I) (t : D) (s : I) := if s=i then t else 1

theorem weight_ne (ht : t≠0) (i s : I) : weight i t s≠0 := by
  unfold weight
  split_ifs <;> simp [ht]

def lead (J : I → B →+* D) (i : I) (t : D) (x : B) (s : I) := J s x / weight i t s

def Simple (J : I → B →+* D) (i : I) (t : D) (U : Subring D) (x : B) : Prop :=
  ∀ s, Clean U (lead J i t x s)

theorem test_order (ht : t≠0) (hi : J i x / t∈U) (h : ∀ s,J s x∈U) :
    ∀ s, lead J i t x s ∈ U := by
  intro s
  by_cases hs : s=i
  · simpa only [lead,weight,hs,if_pos] using hi
  · simpa only [lead,weight,if_neg hs,div_one] using h s

theorem prod_lead (J : I → B →+* D) (i : I) (e : ι ≃ I) (t : D) (x : B) :
    ∏ j, lead J i t x (e j) = (∏ j,J (e j) x)/t := by
  unfold lead
  rw [Finset.prod_div_distrib,Finset.prod_eq_single_of_mem (f:=fun j ↦ weight i t (e j)) (e.symm i)
    (Finset.mem_univ (e.symm i))]
  · rw [e.apply_symm_apply,weight,if_pos rfl]
  · intro j _ h
    exact if_neg (fun he ↦ h (e.eq_symm_apply.mpr he))

theorem sharp (e : ι ≃ I) (h : ∀ s, lead J i t x s∈U)
    (hd : Clean U ((∏ j,J (e j) x)/t)) : Simple J i t U x := by
  rw [←prod_lead J i] at hd
  intro s
  obtain ⟨j,rfl⟩ := e.surjective s
  exact hd.factor (fun k ↦ h (e k)) j (Finset.mem_univ j)

theorem lead_mul (J : I → B →+* D) (i : I) (t : D) (x y : B) (s : I) :
    lead J i t (x*y) s = J s x * lead J i t y s := by
  rw [lead,lead,map_mul,mul_div_assoc]

theorem Simple.ratio (hx : Simple J i t U x) (hy : Simple J i t U y)
    {a : B} (ha : x=a*y) (s : I) : Clean U (J s a) := by
  have hh := (hx s).mul (hy s).symm
  rw [ha,lead_mul,mul_assoc,mul_inv_cancel₀ (hy s).nz,mul_one] at hh
  exact hh

theorem Simple.transport (hx : Simple J i t U x) (g : B →+* B) (G : D →+* D)
    (hG : ∀ z∈U, G z ∈ U)
    (hs : ∀ s, ∃ s', (s=i ↔ s'=i) ∧ J s (g x) = G (J s' x))
    (ht : t ≠ 0) {u : D} (hu : Clean U u) (he : G t = u*t) :
    Simple J i t U (g x) := by
  intro s
  obtain ⟨s',h,hs⟩ := hs s
  have hv : Clean U (G (lead J i t x s')) :=
    ⟨hG _ (hx s').integral,by rw [←map_inv₀];exact hG _ (hx s').inv,
      (map_ne_zero_iff G G.injective).mpr (hx s').nz⟩
  by_cases hi : s=i
  · have hk := hu.mul hv
    rw [lead,weight,if_pos (h.mp hi),map_div₀,he,←mul_div_assoc,
      mul_div_mul_left _ _ hu.nz] at hk
    rw [lead,weight,if_pos hi,hs]
    exact hk
  · rw [lead,weight,if_neg (mt h.mpr hi),div_one] at hv
    rw [lead,weight,if_neg hi,div_one,hs]
    exact hv

end BUFM.Periods.DivisionTower
end
