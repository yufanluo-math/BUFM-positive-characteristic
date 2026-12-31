import PencilCurveBeta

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
variable [Nontrivial R] [NeZero m]
open Finset
variable {ζ : R} {N D : ℕ} {f g f' g' : RingAt R m}

theorem Flip.const_mul (h : Flip ζ N f g) (c : R) :
    Flip ζ N (base R m c * f) (base R m c * g) := by
  intro K _ u v h₁ h₂ h₃
  rw [map_mul,map_mul,h₁,mul_left_comm,h u v h₁ h₂ h₃]

theorem Flip.of_map {D : Type u} [CommRing D] [Nontrivial D] (ν : R →+* D)
    (hν : Injective ν) (hζ : ζ^m = -1)
    (h : Flip (ν ζ) N (coeffMap ν m f) (coeffMap ν m g)) : Flip ζ N f g := by
  obtain ⟨l,w,hw⟩ := flip_exists ζ N f
  have he : Flip (ν ζ) (l+N) (coeffMap ν m f) (x D m^(l+N-N)*coeffMap ν m g) :=
    h.extend (Nat.le_add_left _ _)
  rw [Nat.add_sub_cancel] at he
  have hh : w = x R m^l*g := by
    apply cmap_inj ν m hν
    rw [map_mul,map_pow,coeffMap_x]
    exact Flip.unique (hw.map ν) he (by rw [←map_pow,hζ,map_neg,map_one])
  rw [hh] at hw
  intro K _ u v h₁ h₂ h₃
  exact hw.restrict u v h₁ h₂ h₃

theorem strip (π : R) [IsDomain R] [IsNoetherianRing R] (hp : ¬IsUnit π)
    {a b : R} (ha : a ≠ 0) :
    ∃ l u v, a=π^l*u ∧ b=π^l*v ∧ (¬π∣u ∨ ¬π∣v) := by
  have he : ∃ l, ¬(π^l ∣ a ∧ π^l ∣ b) := by
    by_contra! h
    have hc : a ∈ ⨅ l : ℕ, (Ideal.span {π} : Ideal R)^l := by
      apply Ideal.mem_iInf.mpr
      intro l
      rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      exact (h l).1
    rw [Ideal.iInf_pow_eq_bot_of_isDomain _ (mt Ideal.span_singleton_eq_top.mp hp)] at hc
    exact ha (Ideal.mem_bot.mp hc)
  let l := Nat.find he - 1
  have h₀ : 0 < Nat.find he := by
    apply Nat.pos_of_ne_zero
    intro e
    have h := Nat.find_spec he
    rw [e,pow_zero] at h
    exact h ⟨one_dvd _,one_dvd _⟩
  have hl : l < Nat.find he := by dsimp [l]; omega
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := not_not.mp (Nat.find_min he hl)
  refine ⟨l,u,v,hu,hv,?_⟩
  apply or_iff_not_imp_left.mpr
  intro h h'
  apply Nat.find_spec he
  rw [show Nat.find he = l+1 by dsimp [l]; omega,pow_succ,hu,hv]
  exact ⟨mul_dvd_mul_left _ (not_not.mp h),mul_dvd_mul_left _ h'⟩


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
variable [Nontrivial R] [NeZero m]
open Finset
variable [IsDomain R] [IsNoetherianRing R] {π : R} (hp : ¬ IsUnit π)
variable {D : Type u} [Field D] [NeZero (m:D)] [Algebra R D] [IsLocalization.Away π D]
variable [NeZero (m:k)] [IsDedekindDomain (RingAt k m)] (ν : R →+* k) (hν : Surjective ν)
    (hπ : ∀ t, ν t = 0 ↔ π ∣ t)
variable (h : π ≠ 0) {ζ : R} (hζ : ζ^m = -1)

theorem pair_clear (π : R) [IsLocalization.Away π D] (h : π ≠ 0)
    (f g : RingAt D m) :
    ∃ (c : D) (a b : RingAt R m), c ≠ 0 ∧
      coeffMap (algebraMap R D) m a = base D m c * f ∧
      coeffMap (algebraMap R D) m b = base D m c * g := by
  let ι := algebraMap R D
  let ν := coeffMap ι m
  have hi : Injective ι := IsLocalization.injective D (powers_le_nonZeroDivisors_of_noZeroDivisors h)
  obtain ⟨i,a,ha⟩ := loc_surj π f
  obtain ⟨j,b,hb⟩ := loc_surj π g
  refine ⟨ι π ^ (i+j),a * (base R m π)^j,b * (base R m π)^i,
    pow_ne_zero _ ((map_ne_zero_iff ι hi).mpr h),?_,?_⟩
  · rw [map_mul,←ha,map_pow,coeffMap_base,map_pow,pow_add]
    change f * (base D m (ι π)) ^ i * (base D m (ι π)) ^ j = _
    rw [mul_assoc,mul_comm f]
  · rw [map_mul,←hb,map_pow,coeffMap_base,map_pow,pow_add]
    change g * (base D m (ι π)) ^ j * (base D m (ι π)) ^ i = _
    rw [mul_assoc,mul_comm g,mul_comm (_ ^ j)]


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
variable [Nontrivial R] [NeZero m]
open Finset
variable [IsDomain R] [IsNoetherianRing R] {π : R} (hp : ¬ IsUnit π)
variable {D : Type u} [Field D] [NeZero (m:D)] [Algebra R D] [IsLocalization.Away π D]
variable [NeZero (m:k)] [IsDedekindDomain (RingAt k m)] (ν : R →+* k) (hν : Surjective ν)
    (hπ : ∀ t, ν t = 0 ↔ π ∣ t)
variable (h : π ≠ 0) {ζ : R} (hζ : ζ^m = -1)

include hπ h hζ in
theorem pair_normalize {f g : RingAt D m} {N : ℕ} (hf : f ≠ 0)
    (hF : Flip (algebraMap R D ζ) N f g) :
    ∃ (c : D) (a b : RingAt R m), c ≠ 0 ∧
      coeffMap (algebraMap R D) m a = base D m c * f ∧
      coeffMap (algebraMap R D) m b = base D m c * g ∧
      Flip ζ N a b ∧ coeffMap ν m a ≠ 0 := by
  let ι := algebraMap R D
  let ρ := coeffMap ι m
  have hi : Injective ι := IsLocalization.injective D (powers_le_nonZeroDivisors_of_noZeroDivisors h)
  haveI : IsDomain (RingAt R m) := (cmap_inj ι m hi).isDomain _
  obtain ⟨s,u,v,hs,hu,hv⟩ := pair_clear π h f g
  have he : u ≠ 0 := by
    intro e; rw [e,map_zero] at hu
    exact mul_ne_zero ((map_ne_zero_iff _ (base_inj D m)).mpr hs) hf hu.symm
  have hp := prime_lift (m:=m) ν hπ h
  obtain ⟨l,a,b,ha,hb,h₀⟩ := strip _ hp.not_unit (b:=v) he
  let c := (ι π ^ l)⁻¹ * s
  have hc : c ≠ 0 := mul_ne_zero
    (inv_ne_zero (pow_ne_zero _ ((map_ne_zero_iff ι hi).mpr h))) hs
  have h₁ (x : RingAt R m) (y : RingAt D m)
      (hx : ρ (base R m π ^ l * x) = base D m s * y) :
      ρ x = base D m c * y := by
    rw [map_mul,map_pow,show ρ (base R m π)=_ from coeffMap_base ι π,←map_pow] at hx
    rw [show c = _ from rfl,map_mul,mul_assoc,←hx,←mul_assoc,←map_mul,
      inv_mul_cancel₀ (pow_ne_zero _ ((map_ne_zero_iff ι hi).mpr h)),map_one,one_mul]
  have ha' := h₁ a f (ha ▸ hu)
  have hb' := h₁ b g (hb ▸ hv)
  have hh : Flip ζ N a b := by
    apply Flip.of_map ι hi hζ
    rw [show coeffMap ι m a = _ from ha',show coeffMap ι m b = _ from hb']
    intro K _ u v h₁ h₂ h₃
    exact hF.const_mul c u v h₁ h₂ h₃
  refine ⟨c,a,b,hc,ha',hb',@hh,?_⟩
  intro ha₀
  have h₂ : Flip (ν ζ) N (coeffMap ν m a) (coeffMap ν m b) := hh.map ν
  rw [ha₀] at h₂
  have hz : Flip (ν ζ) N (0:RingAt k m) 0 := by intro K _ u v _ _ _; rw [map_zero,map_zero,mul_zero]
  have hb₀ := h₂.unique hz (by rw [←map_pow,hζ,map_neg,map_one])
  rw [cmap_ker _ hπ] at ha₀ hb₀
  exact h₀.elim (fun e => e ha₀) (fun e => e hb₀)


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
variable [Nontrivial R] [NeZero m]
open Finset
variable [IsDomain R] [IsNoetherianRing R] {π : R} (hp : ¬ IsUnit π)
variable {D : Type u} [Field D] [NeZero (m:D)] [Algebra R D] [IsLocalization.Away π D]
variable [NeZero (m:k)] [IsDedekindDomain (RingAt k m)] (ν : R →+* k) (hν : Surjective ν)
    (hπ : ∀ t, ν t = 0 ↔ π ∣ t)
variable (h : π ≠ 0) {ζ : R} (hζ : ζ^m = -1)

include hπ h hζ hν in
theorem normalize_power {f : RingAt D m} (hf : f ≠ 0) (hn : n ≠ 0)
    (hF : Window (algebraMap R D ζ) n f) :
    ∃ (c : D) (a : RingAt R m), c ≠ 0 ∧
      coeffMap (algebraMap R D) m a = base D m c * f ∧
      Window ζ n a ∧ coeffMap ν m a ≠ 0 := by
  obtain ⟨hf',N,g,hF,hg⟩ := hF
  obtain ⟨c,a,b,hc,ha,hb,h₀,ha'⟩ := pair_normalize ν hπ h hζ hf hF
  have hb' := Flip.nonzero (h₀.map ν) (by rw [←map_pow,hζ,map_neg,map_one]) ha'
  have hu := power_unit ((isUnit_iff_ne_zero.mpr hc).map (base D m)) n
  exact ⟨c,a,hc,ha,⟨extend_chart ν hν hπ h hn ha' (D:=D) (by rw [ha]; exact power_mul hu hf'),
    N,b,@h₀,extend_chart ν hν hπ h hn hb' (D:=D) (by rw [hb]; exact power_mul hu hg)⟩,ha'⟩


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.normalize_power
