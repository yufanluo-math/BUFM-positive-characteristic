import PencilCurveScale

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
variable {ζ : k} (hu : IsPrimitiveRoot ζ r)
open Finset

theorem avg_range (z : RingAt k m) :
    ∃ a, pull (RingHom.id k) m r hd a = avg hd hu z := by
  induction z using plane_induction with
  | add z t hz ht =>
    obtain ⟨x,hx⟩ := hz
    obtain ⟨y,hy⟩ := ht
    exact ⟨x+y,by rw [map_add,hx,hy]; simp only [avg,map_add,sum_add_distrib]⟩
  | mon c i j =>
    rw [avg_mono]
    by_cases hi : r ∣ i
    · by_cases hj : r ∣ j
      · obtain ⟨u,rfl⟩ := hi
        obtain ⟨v,rfl⟩ := hj
        exact ⟨base k d (c * (∑ l ∈ range r, (ζ ^ (r*u)) ^ l) * (∑ q ∈ range r, (ζ ^ (r*v)) ^ q)) *
          x k d ^ u * y k d ^ v,by simp only [pull,map_mul,point_base,point_x,point_y,map_pow,pow_mul]; rfl⟩
      exact ⟨0,by rw [geom_zero hu hj,mul_zero,map_zero,map_zero,zero_mul,zero_mul]⟩
    exact ⟨0,by rw [geom_zero hu hi,mul_zero,zero_mul,map_zero,map_zero,zero_mul,zero_mul]⟩

include hd in
theorem factor_ne : (r:k) ≠ 0 := by
  intro e
  apply NeZero.ne (m:k)
  rw [←hd,Nat.cast_mul,e,zero_mul]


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
variable {ζ : k} (hu : IsPrimitiveRoot ζ r)
open Finset
variable [IsIntegrallyClosed (RingAt k m)] (hn : (n:k) ≠ 0)

include hu hn in
theorem in_range {a : RingAt k d} (ha : Power n a) {z : RingAt k m}
    (hz : pull (RingHom.id k) m r hd a = z^n) :
    ∃ t, a = t^n := by
  have e (i : ℕ) : (ζ^i)^r=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hu.pow_eq_one,one_pow]
  have hh : avg hd hu z = base k m (r:k) * (base k m (r:k) * z) := by
    have he (l q : ℕ) := root_scale hd (scale_m hu.pow_eq_one hd l)
      (scale_m hu.pow_eq_one hd q) (e l) (e q) hn ha hz
    simp only [avg,he,sum_const,card_range,nsmul_eq_mul,map_natCast]
  obtain ⟨t,ht⟩ := avg_range hd hu z
  let v := base k d (r:k)⁻¹ * (base k d (r:k)⁻¹ * t)
  have h₁ : pull (RingHom.id k) m r hd v = z := by
    have hc (c : k) : pull (RingHom.id k) m r hd (base k d c) = base k m c := by simp [pull]
    rw [show v = _ from rfl,map_mul,map_mul,hc,ht,hh,fact' _ (factor_ne hd),fact' _ (factor_ne hd)]
  exact ⟨v,pull_injective hd (by rw [map_pow,h₁,hz])⟩

theorem Power.pow {a : S} (ha : Power n a) (l : ℕ) : Power n (a ^ l) := by
  obtain ⟨I,hI⟩ := ha
  exact ⟨I^l,by rw [←pow_mul,Nat.mul_comm,pow_mul,hI,Ideal.span_singleton_pow]⟩

theorem Power.prod {I : Type*} {s : Finset I} {f : I → S}
    (h : ∀ i ∈ s, Power n (f i)) : Power n (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by rw [one_pow,prod_empty,Ideal.span_singleton_one,Ideal.one_eq_top]⟩
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact power_mul (h _ (mem_insert_self ..)) (ih (fun j hj => h j (mem_insert_of_mem hj)))


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 175000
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
variable {ζ : k} (hu : IsPrimitiveRoot ζ r)
open Finset
variable [IsIntegrallyClosed (RingAt k m)] (hn : (n:k) ≠ 0)

abbrev Fld (k : Type u) [Field k] (m : ℕ) [NeZero m] [NeZero (m:k)] :=
  FractionRing (RingAt k m)

def inc (k : Type u) [Field k] (m : ℕ) [NeZero m] [NeZero (m:k)] :
    RingAt k m →+* Fld k m := algebraMap _ _

theorem inc_inj (k : Type u) [Field k] (m : ℕ) [NeZero m] [NeZero (m:k)] :
    Injective (inc k m) := IsFractionRing.injective _ _

def ratioPower (n : ℕ) (a b : S) := ∃ t : S, a * b^(n-1) = t^n


theorem integral_ratio {D K : Type*} [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [Field K] [Algebra D K] [IsFractionRing D K]
    (hpos : n ≠ 0) (f : S →+* D) (hf : Injective f) {a b : S} (h : b ≠ 0)
    {z : K} (hz : algebraMap D K (f a) / algebraMap D K (f b) = z^n) :
    ∃ t : D, f (a*b^(n-1)) = t^n := by
  have hg : algebraMap D K (f b) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr ((map_ne_zero_iff _ hf).mpr h)
  have he : algebraMap D K (f (a*b^(n-1))) = (z*algebraMap D K (f b))^n := by
    rw [map_mul,map_mul,map_pow,map_pow,(div_eq_iff hg).mp hz,mul_assoc,←pow_succ',
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos),mul_pow]
  obtain ⟨t,_,ht⟩ := integral_root hpos he
  exact ⟨t,ht⟩


include hu hn in
theorem descend {a b : RingAt k d} (ha : Power n a) (hb : Power n b) (h : b ≠ 0)
    {z : Fld k m} (hz : inc k m (pull (RingHom.id k) m r hd a) /
      inc k m (pull (RingHom.id k) m r hd b) = z^n) : ratioPower n a b := by
  have hpos : n ≠ 0 := fun e => hn (by rw [e,Nat.cast_zero])
  obtain ⟨t,ht⟩ := integral_ratio hpos (pull (RingHom.id k) m r hd) (pull_injective hd) (K:=Fld k m)
    (a:=a) (z:=z) h hz
  exact in_range hd hu hn (power_mul ha (hb.pow _)) ht

end BUFM.PoleProof.Fox.Plane
end
#print axioms BUFM.PoleProof.Fox.Plane.descend
