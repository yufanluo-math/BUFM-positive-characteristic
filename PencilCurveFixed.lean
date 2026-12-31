import PencilCurveFrobenius

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
variable {D : Type w} [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
  (f : S →+* D) (σ : D →+* D) (π : D →+* k) (hn : (n:k) ≠ 0)

include hn in
theorem roots_eq {a b : D} (hab : a^n=b^n) (h : π a = π b) (hb : π b ≠ 0) : a=b := by
  have e := geom_sum₂_mul a b n
  rw [hab,sub_self] at e
  apply sub_eq_zero.mp (Or.resolve_left (mul_eq_zero.mp e) _)
  intro he
  have he' := congrArg π he
  rw [map_sum,map_zero] at he'
  simp only [map_mul,map_pow,h,geom_sum₂_self] at he'
  exact mul_ne_zero hn (pow_ne_zero _ hb) he'

theorem nonzero_factor {z : D} (hz : z ≠ 0) (hn : n ≠ 0) {I : Ideal S}
    (hI : I.map f ^ n = Ideal.span {z ^ n}) :
    ∃ (b : S) (t : D), f b = z*t ∧ π t ≠ 0 := by
  by_contra h
  push_neg at h
  have e : I.map f ≤ Ideal.span {z} * RingHom.ker π := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    have hc := Ideal.pow_mem_pow (Ideal.mem_map_of_mem f hb) n
    rw [hI,Ideal.mem_span_singleton,IsIntegrallyClosed.pow_dvd_pow_iff hn] at hc
    obtain ⟨t,ht⟩ := hc
    exact Ideal.mem_span_singleton_mul.mpr ⟨t,RingHom.mem_ker.mpr (h b t ht),ht.symm⟩
  have e' := pow_le_pow_left' e n
  rw [hI,mul_pow,Ideal.span_singleton_pow] at e'
  obtain ⟨t,ht,he⟩ := Ideal.mem_span_singleton_mul.mp (e' (Ideal.mem_span_singleton_self _))
  have ht' := RingHom.mem_ker.mp (Ideal.pow_le_self hn ht)
  rw [mul_left_cancel₀ (pow_ne_zero n hz) (he.trans (mul_one _).symm),map_one] at ht'
  exact one_ne_zero ht'


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
variable {D : Type w} [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
  (f : S →+* D) (σ : D →+* D) (π : D →+* k) (hn : (n:k) ≠ 0)

include hn in
theorem fixed_root (he : ∀ u, σ (f u) = f u) (hp : ∀ u, π (σ u) = π u)
    {a : S} (ha : Power n a) {z : D} (hz : f a = z^n) : σ z = z := by
  by_cases h : z = 0
  · rw [h,map_zero]
  obtain ⟨I,hI⟩ := ha
  have hi : I.map f ^ n = Ideal.span {z^n} := by
    rw [←Ideal.map_pow,hI,Ideal.map_span,Set.image_singleton,hz]
  obtain ⟨b,t,ht,hπ⟩ := nonzero_factor f π h (fun e => hn (by rw [e,Nat.cast_zero])) hi
  have hz' := he a
  rw [hz,map_pow] at hz'
  have h₁ := he b
  rw [ht,map_mul] at h₁
  have h₂ := congrArg (fun x : D => x ^ n) h₁
  simp only [mul_pow,hz'] at h₂
  have h₃ := roots_eq π hn (mul_left_cancel₀ (pow_ne_zero n h) h₂) (hp t) hπ
  rw [h₃] at h₁
  exact mul_right_cancel₀ (show t ≠ 0 from fun e => hπ ((congrArg π e).trans (map_zero π))) h₁

theorem integral_root {K : Type*} [Field K] [Algebra D K] [IsFractionRing D K]
    (hn : n ≠ 0) {a : D} {z : K} (hz : algebraMap D K a = z^n) :
    ∃ t : D, algebraMap D K t = z ∧ a = t^n := by
  have hi : IsIntegral D (z ^ n) := hz ▸ isIntegral_algebraMap
  obtain ⟨t,ht⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (IsIntegral.of_pow (Nat.pos_of_ne_zero hn) hi)
  exact ⟨t,ht,IsFractionRing.injective D K (by rw [map_pow,ht,hz])⟩


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
variable {A B : k}
variable {r d : ℕ} [NeZero m] [NeZero (m:k)] [NeZero d] [NeZero (d:k)] (hd : r*d=m)

theorem axis_injective (f : RingAt k d →+* S)
    (hf : Injective (f.comp (AdjoinRoot.of (equation k d)))) : Injective f := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  by_contra h
  have he := (Algebra.IsIntegral.isIntegral (R:=k[X]) a).isAlgebraic
  obtain ⟨b,hb,c,e⟩ := he.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero h)
  apply hb
  apply hf
  change f (algebraMap k[X] (RingAt k d) b) = _
  rw [e,map_mul,ha,zero_mul,map_zero]

theorem pull_injective : Injective (pull (RingHom.id k) m r hd) := by
  let f := pull (RingHom.id k) m r hd
  have he : f.comp (AdjoinRoot.of (equation k d)) =
      (AdjoinRoot.of (equation k m)).comp (Polynomial.expand k r).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      change f (base k d c) = AdjoinRoot.of (equation k m) (Polynomial.expand k r (C c))
      rw [expand_C]; dsimp only [f,pull]; rw [point_base]; rfl
    · change f (x k d) = AdjoinRoot.of (equation k m) (Polynomial.expand k r X)
      rw [expand_X,map_pow]; dsimp only [f,pull]; rw [point_x]; rfl
  apply axis_injective
  change Injective (f.comp _)
  rw [he]
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => NeZero.ne m (hd.symm.trans (by rw [h,zero_mul]))
  exact (injection k m).comp (fun _ _ e => (expand_inj hr).mp e)


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.fixed_root
