import PencilCurveVertical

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
open scoped Pointwise
variable [IsDedekindDomain S]
variable [IsDomain R] [IsNoetherianRing R] (ν : R →+* S) (hν : Surjective ν)
  {π : R} (hπ : ∀ a, ν a = 0 ↔ π ∣ a)

theorem ideal_root (hn : n ≠ 0) {I : Ideal S} {g : S} (hg : g ≠ 0)
    (hI : I^n = Ideal.span {g^n}) : I = Ideal.span {g} := by
  have h : I ≤ Ideal.span {g} := by
    intro z hz
    have h₀ := Ideal.pow_mem_pow hz n
    rwa [hI,Ideal.mem_span_singleton,IsIntegrallyClosed.pow_dvd_pow_iff hn,←Ideal.mem_span_singleton] at h₀
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr h
  rw [hJ,mul_pow,Ideal.span_singleton_pow] at hI
  have e : Ideal.span ({g^n} : Set S) ≠ 0 := fun he =>
    pow_ne_zero n hg (Ideal.span_singleton_eq_bot.mp he)
  have he := mul_left_cancel₀ e (hI.trans (mul_one _).symm)
  have h₁ : (⊤:Ideal S) ≤ J := by
    rw [←Ideal.one_eq_top,←he]
    exact Ideal.pow_le_self hn
  rw [hJ,top_unique h₁,←Ideal.one_eq_top,mul_one]

include hν hπ in
theorem initial (hn : n ≠ 0) {a : R} (ha : ν a ≠ 0)
    (h : Power n a) {g : S} (hg : ν a = g^n) :
    ∃ (z b : R), ν z = g ∧ z^n = a * (1+π*b) := by
  obtain ⟨I,hI⟩ := h
  have he : (I.map ν)^n = Ideal.span {g^n} := by
    rw [←Ideal.map_pow,hI,Ideal.map_span,Set.image_singleton,hg]
  have h₁ : g ≠ 0 := by intro e; exact ha (by rw [hg,e,zero_pow hn])
  obtain ⟨z,hz,hz'⟩ := (Ideal.mem_map_iff_of_surjective ν hν).mp
    (show g ∈ I.map ν from (ideal_root hn h₁ he).symm ▸ Ideal.mem_span_singleton_self _)
  have h₂ := Ideal.pow_mem_pow hz n
  rw [hI,Ideal.mem_span_singleton] at h₂
  obtain ⟨w,hw⟩ := h₂
  have h₃ := congrArg ν hw
  rw [map_pow,hz',←hg,map_mul] at h₃
  have h₄ := mul_left_cancel₀ ha (h₃.symm.trans (mul_one _).symm)
  obtain ⟨b,hb⟩ := (hπ (w-1)).mp (by rw [map_sub,map_one,h₄,sub_self])
  exact ⟨z,b,hz',by rw [hw,←hb,add_sub_cancel]⟩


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
open scoped Pointwise
variable [IsDedekindDomain S]
variable [IsDomain R] [IsNoetherianRing R] (ν : R →+* S) (hν : Surjective ν)
  {π : R} (hπ : ∀ a, ν a = 0 ↔ π ∣ a)

include hπ in
theorem lift_power {u b : R} (hu : ν u = 1) (hb : ν b = 1)
    (hc : ∃ c, ν c * (n:S) = 1) (m : ℕ) (hm : m ≠ 0)
    (h : π^m ∣ u^n*b-1) :
    ∃ v : R, ν v = 1 ∧ π^(m+1) ∣ v^n*b-1 := by
  obtain ⟨c,hc⟩ := hc
  obtain ⟨t,ht⟩ := h
  let v := u - π^m*(t*c)
  have h₁ : ν π = 0 := (hπ π).mpr (dvd_refl _)
  have hv : ν v = 1 := by rw [show v = _ from rfl,map_sub,map_mul,map_pow,h₁,
    zero_pow hm,zero_mul,sub_zero,hu]
  let w := ∑ i ∈ Finset.range n, v ^ i * u ^ (n-1-i)
  have hw : ν w = n := by
    simp only [w,map_sum,map_mul,map_pow,hv,hu,one_pow,one_mul,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,mul_one]
  have h₂ : π ∣ t - w*(t*c)*b := by
    rw [← hπ,map_sub,map_mul,map_mul,map_mul,hw,hb,mul_one,mul_comm (n:S),
      mul_assoc,hc,mul_one,sub_self]
  refine ⟨v,hv,?_⟩
  have h₃ : v^n - u^n = -(w * (π^m * (t*c))) := by
    rw [←geom_sum₂_mul v u n,show v-u= -(π^m*(t*c)) by rw [show v = _ from rfl,sub_right_comm,sub_self,zero_sub],
      mul_neg]
  rw [show v^n * b - 1 = (u^n*b-1) + (v^n-u^n)*b by rw [sub_mul,add_comm,sub_add_sub_cancel],ht,h₃,neg_mul,←sub_eq_add_neg,mul_left_comm w, mul_assoc _ _ b,←mul_sub,pow_succ]
  exact mul_dvd_mul_left _ h₂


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
open scoped Pointwise
variable [IsDedekindDomain S]
variable [IsDomain R] [IsNoetherianRing R] (ν : R →+* S) (hν : Surjective ν)
  {π : R} (hπ : ∀ a, ν a = 0 ↔ π ∣ a)

include hν hπ in
theorem lift_unit (hₙ : IsUnit (n:S)) {b : R} (hb : ν b = 1) (m : ℕ) :
    ∃ v : R, ν v = 1 ∧ π^m ∣ v^n*b-1 := by
  obtain ⟨x,hx⟩ := hₙ.exists_left_inv
  obtain ⟨c,rfl⟩ := hν x
  induction m with
  | zero => exact ⟨1,map_one ν,by rw [pow_zero]; exact one_dvd _⟩
  | succ m ih =>
    by_cases hm : m = 0
    · exact ⟨1,map_one ν,by rw [hm,pow_one,←hπ,one_pow,one_mul,map_sub,hb,map_one,sub_self]⟩
    obtain ⟨u,hu,h⟩ := ih
    exact lift_power ν hπ hu hb ⟨c,hx⟩ m hm h

include hν hπ in
theorem approx (hₙ : IsUnit (n:S)) {a : R} (ha : ν a ≠ 0)
    (h : Power n a) {g : S} (hg : ν a = g^n) (m : ℕ) :
    ∃ z : R, ν z = g ∧ π^m ∣ z^n-a := by
  have hn : n ≠ 0 := fun e => hₙ.ne_zero (by rw [e,Nat.cast_zero])
  obtain ⟨u,b,hu,hb⟩ := initial ν hν hπ hn ha h hg
  have he : ν (1+π*b) = 1 := by
    rw [map_add,map_one,map_mul,(hπ _).mpr (dvd_refl _),zero_mul,add_zero]
  obtain ⟨v,hv,hw⟩ := lift_unit ν hν hπ hₙ he m
  refine ⟨v*u,by rw [map_mul,hv,one_mul,hu],?_⟩
  rw [mul_pow,hb,mul_left_comm,←mul_sub_one]
  exact dvd_mul_of_dvd_right hw _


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
open scoped Pointwise
variable [IsDedekindDomain S]
variable [IsDomain R] [IsNoetherianRing R] (ν : R →+* S) (hν : Surjective ν)
  {π : R} (hπ : ∀ a, ν a = 0 ↔ π ∣ a)

include hπ in
theorem approx_unique (hp : Prime π) (hn : (n:S) ≠ 0) {a b : R}
    (he : ν a = ν b) (hb : ν b ≠ 0) (h : π^m ∣ a^n-b^n) :
    π^m ∣ a-b := by
  rw [←geom_sum₂_mul] at h
  apply hp.pow_dvd_of_dvd_mul_left _ _ h
  rw [←hπ,map_sum]
  simp only [map_mul,map_pow,he,geom_sum₂_self]
  exact mul_ne_zero hn (pow_ne_zero _ hb)

include hπ in
theorem approx_pair (hp : Prime π) (hn : (n:S) ≠ 0) {a b f : R}
    (he : ν a = ν b) (hf : ν f ≠ 0) (hg : ν f = ν b ^ n)
    (ha : π^m ∣ a^n-f) (hb : π^m ∣ b^n-f) :
    π^m ∣ a-b := by
  have h₀ : ν b ≠ 0 := by
    intro h
    have h₁ : n ≠ 0 := fun e => hn (by rw [e,Nat.cast_zero])
    exact hf (by rw [hg,h,zero_pow h₁])
  apply approx_unique ν hπ hp hn he h₀
  rw [←sub_sub_sub_cancel_right _ _ f]
  exact dvd_sub ha hb


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.approx
