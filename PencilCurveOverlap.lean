import PencilCurveFlip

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

theorem flip_exists (ζ : R) (N : ℕ) (f : RingAt R m) :
    ∃ (D : ℕ) (g : RingAt R m), Flip ζ (D+N) f g := by
  obtain ⟨L,hL⟩ := expansion f
  refine ⟨L+m,reverseAt ζ (L+m+N) L (term f),?_⟩
  nth_rw 1 [hL]
  exact reverse_flip ζ _ (Nat.le_add_right _ _)

theorem Flip.restrict (h : Flip ζ (D+N) f (x R m ^ D * g)) : Flip ζ N f g := by
  intro K _ u v h₁ h₂ h₃
  have hu := h u v h₁ h₂ h₃
  rw [pow_add,mul_assoc,map_mul,map_pow] at hu
  exact ((isUnit_iff_exists_inv.mpr ⟨_,h₂⟩).pow D).mul_left_cancel hu

theorem Flip.root [IsDomain R] [IsDomain (RingAt R m)] [IsIntegrallyClosed (RingAt R m)]
    (h : Flip ζ (N*n) (f^n) g) (hζ : ζ^m = -1) (hn : n ≠ 0) :
    ∃ v, Flip ζ N f v ∧ v^n = g := by
  obtain ⟨L,w,hw⟩ := flip_exists ζ N f
  have hh : Flip ζ ((L+N)*n) (f^n) (x R m ^ (L*n) * g) := by
    rw [Nat.add_mul]
    have hx : Flip ζ (L*n+N*n) (f^n) (x R m ^ (L*n+N*n-N*n) * g) := h.extend (Nat.le_add_left _ _)
    rw [Nat.add_sub_cancel] at hx
    exact @hx
  have he := Flip.unique (hw.pow n) hh hζ
  rw [pow_mul] at he
  obtain ⟨v,hv⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff hn).mp
    (show (x R m ^ L)^n ∣ w^n from ⟨g,he⟩)
  rw [hv,mul_pow] at he
  rw [hv] at hw
  exact ⟨v,hw.restrict,mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (x_ne R m))) he⟩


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
variable {ζ : R} {N D : ℕ} {f g f' g' : RingAt R m}

abbrev QuotAt (c : R) := R ⧸ Ideal.span {c}
def down (c : R) : R →+* QuotAt c := Ideal.Quotient.mk _

theorem down_eq (c z : R) : down c z = 0 ↔ c ∣ z :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem congruence (c : R) [Nontrivial (QuotAt c)] :
    coeffMap (down c) m f = coeffMap (down c) m g ↔ base R m c ∣ f-g := by
  rw [←sub_eq_zero,←map_sub,cmap_ker _ (down_eq c)]

theorem Flip.congr (h : Flip ζ N f g) (h' : Flip ζ N f' g')
    (hζ : ζ ^ m = -1) {c : R} (hc : base R m c ∣ f-f') : base R m c ∣ g-g' := by
  by_cases hu : IsUnit c
  · exact (hu.map _).dvd
  haveI : Nontrivial (QuotAt c) :=
    Ideal.Quotient.nontrivial (mt Ideal.span_singleton_eq_top.mp hu)
  have he := (congruence c).mpr hc
  have h₀ : Flip (down c ζ) N (coeffMap (down c) m f) (coeffMap (down c) m g) := h.map (down c)
  rw [he] at h₀
  exact (congruence c).mp (h₀.unique (h'.map (down c)) (by rw [←map_pow,hζ,map_neg,map_one]))

theorem Flip.term_divides (h : Flip ζ (D+N) f g) (hζ : ζ^m = -1)
    {z : RingAt R m} {c : R} (hc : base R m c ∣ g-x R m^D*z)
    (j : Fin m) (i : ℕ) (hi : N < i+j) : c ∣ term f j i := by
  by_cases hu : IsUnit c
  · exact hu.dvd
  haveI : Nontrivial (QuotAt c) :=
    Ideal.Quotient.nontrivial (mt Ideal.span_singleton_eq_top.mp hu)
  have he := (congruence c).mpr hc
  have h₀ : Flip (down c ζ) (D+N) (coeffMap (down c) m f) (coeffMap (down c) m g) := h.map (down c)
  rw [he,map_mul,map_pow,coeffMap_x] at h₀
  rw [←down_eq,←term_map]
  exact Flip.bound h₀.restrict (by rw [←map_pow,hζ,map_neg,map_one]) j i hi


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
variable {ζ : R} {N D : ℕ} {f g f' g' : RingAt R m}

theorem Flip.back {δ : R} (h : Flip ζ N f g) (e : ζ * δ = 1) : Flip δ N g f := by
  intro K _ u v h₁ h₂ h₃
  have hw : v (x R m) * u (y R m) = v (base R m ζ) * v (y R m) := by
    rw [h₁]
    apply (isUnit_iff_exists_inv.mpr ⟨_,h₂⟩).mul_left_cancel
    rw [←mul_assoc,h₂,one_mul,mul_left_comm, h₃,←mul_assoc,←map_mul u,←map_mul (base R m),e,map_one,map_one,one_mul]
  rw [←h v u (fun t => (h₁ t).symm) (mul_comm _ _ |>.trans h₂) hw,←mul_assoc,←mul_pow,h₂,one_pow,one_mul]

theorem Flip.nonzero (h : Flip ζ N f g) (hζ : ζ^m = -1) (hf : f ≠ 0) : g ≠ 0 := by
  obtain ⟨δ,hδ⟩ := ((isUnit_pow_iff (NeZero.ne m)).mp (show IsUnit (ζ ^ m) by rw [hζ]; exact isUnit_one.neg)).exists_right_inv
  have hs : δ ^ m = -1 := by
    have e := congrArg (fun z => z ^ m) hδ
    simp only [mul_pow,hζ,neg_one_mul,one_pow] at e
    exact neg_eq_iff_eq_neg.mp e
  intro hg
  apply hf
  rw [hg] at h
  have hz : Flip δ N (0:RingAt R m) 0 := by intro K _ u v _ _ _; rw [map_zero,map_zero,mul_zero]
  exact Flip.unique (h.back hδ) hz hs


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
variable {ζ : R} {N D : ℕ} {f g f' g' : RingAt R m}
variable [IsDomain R] [IsNoetherianRing R] [IsDomain (RingAt R m)]
   [NeZero (m:k)] [IsDedekindDomain (RingAt k m)]
   (ν : R →+* k) (hν : Surjective ν)
   {π : R} (hπ : ∀ t, ν t = 0 ↔ π ∣ t) (hp : Prime (base R m π)) (hζ : ζ^m = -1)
   (hn : IsUnit (n:RingAt k m)) {l : ℕ}

include hπ hp hζ hn in
theorem pair_bound {a b : RingAt R m}
    (h : Flip ζ (N*n) f g) (ha : base R m π ^ l ∣ a^n-f)
    (hb : base R m π ^ l ∣ b^n-g)
    (h₀ : Flip (ν ζ) N (coeffMap ν m a) (coeffMap ν m b))
    (hg : coeffMap ν m g = coeffMap ν m b ^ n)
    (hg' : coeffMap ν m g ≠ 0) (j : Fin m) (i : ℕ) (hi : N < i+j) :
    π ^ l ∣ term a j i := by
  obtain ⟨D,w,hw⟩ := flip_exists ζ N a
  have h' : Flip ζ (D*n+N*n) f (x R m ^ (D*n) * g) := by
    have hh : Flip ζ (D*n+N*n) f (x R m ^ (D*n+N*n-N*n) * g) := h.extend (Nat.le_add_left _ _)
    rw [Nat.add_sub_cancel] at hh
    exact @hh
  have h₁ : Flip ζ (D*n+N*n) (a^n) (w^n) := by rw [←Nat.add_mul]; exact hw.pow n
  rw [←map_pow] at ha
  have hu := h₁.congr h' hζ ha
  rw [map_pow,pow_mul] at hu
  have h₂ : base R m π ^ l ∣ (x R m^D*b)^n - (x R m ^ D)^n*g := by
    rw [mul_pow,←mul_sub]
    exact dvd_mul_of_dvd_right hb _
  have e : coeffMap ν m w = coeffMap ν m (x R m^D*b) := by
    rw [map_mul,map_pow,coeffMap_x]
    have h₃ : Flip (ν ζ) (D+N) (coeffMap ν m a) (x k m ^ (D+N-N)*coeffMap ν m b) :=
      h₀.extend (Nat.le_add_left _ _)
    rw [Nat.add_sub_cancel] at h₃
    exact Flip.unique (hw.map ν) h₃ (by rw [←map_pow,hζ,map_neg,map_one])
  have he : coeffMap ν m ((x R m^D)^n*g) ≠ 0 := by
    simp only [map_mul,map_pow,coeffMap_x]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (x_ne _ _))) hg'
  have he' : coeffMap ν m ((x R m^D)^n*g) = coeffMap ν m (x R m^D*b)^n := by
    rw [map_mul,hg,map_pow,map_mul,mul_pow]
  have h₄ := approx_pair (coeffMap ν m) (cmap_ker ν hπ) hp hn.ne_zero e he he' hu h₂
  rw [←map_pow] at h₄
  exact hw.term_divides hζ h₄ j i hi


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
variable {ζ : R} {N D : ℕ} {f g f' g' : RingAt R m}
variable [IsDomain R] [IsNoetherianRing R] [IsDomain (RingAt R m)]
   [NeZero (m:k)] [IsDedekindDomain (RingAt k m)]
   (ν : R →+* k) (hν : Surjective ν)
   {π : R} (hπ : ∀ t, ν t = 0 ↔ π ∣ t) (hp : Prime (base R m π)) (hζ : ζ^m = -1)
   (hn : IsUnit (n:RingAt k m)) {l : ℕ}

include hπ hp hζ hn hν in
theorem bounded_lifts (h : Flip ζ (N*n) f g) (hf : Power n f) (hg : Power n g)
    (hf' : coeffMap ν m f ≠ 0) {z : RingAt k m} (hz : coeffMap ν m f = z^n) (l : ℕ) :
    ∃ c : Fin m → ℕ → R, base R m π ^ l ∣ (expandAt c (N+1))^n - f := by
  have h₀ : Flip (ν ζ) (N*n) (coeffMap ν m f) (coeffMap ν m g) := h.map ν
  have he : (ν ζ)^m = -1 := by rw [←map_pow,hζ,map_neg,map_one]
  have hn' : n ≠ 0 := fun e => hn.ne_zero (by rw [e,Nat.cast_zero])
  have hg' := h₀.nonzero he hf'
  rw [hz] at h₀
  obtain ⟨w,hw,hw'⟩ := h₀.root he hn'
  obtain ⟨a,ha,ha'⟩ := approx (coeffMap ν m) (cmap_surj ν m hν) (cmap_ker ν hπ)
    hn hf' hf hz l
  obtain ⟨b,hb,hb'⟩ := approx (coeffMap ν m) (cmap_surj ν m hν) (cmap_ker ν hπ)
    hn hg' hg hw'.symm l
  rw [←ha,←hb] at hw
  rw [←hb] at hw'
  have h₁ : base R m π ^ l ∣ expandAt (term a) (N+1)-a := by
    rw [←map_pow]
    apply dvd_base
    intro j i
    change π^l ∣ entries j i (expandAt (term a) (N+1)-a)
    rw [map_sub]
    change π ^ l ∣ term (expandAt (term a) (N+1)) j i - term a j i
    rw [term_expand]
    split
    · rw [sub_self]; exact dvd_zero _
    · rw [zero_sub,dvd_neg]
      exact pair_bound ν hπ hp hζ hn h ha' hb' hw hw'.symm hg' j i (by omega)
  refine ⟨term a,?_⟩
  rw [←sub_add_sub_cancel _ (a^n) f]
  exact dvd_add (h₁.trans (sub_dvd_pow_sub_pow _ _ _)) ha'


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.bounded_lifts
