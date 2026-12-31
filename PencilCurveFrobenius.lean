import PencilCurveChart
import Mathlib.FieldTheory.Finite.Basic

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
variable {F : Type w} [Field F] [Fintype F] [DecidableEq F] (j : F →+* k) (hc : Fintype.card Fˣ = m)

include hc in
theorem card_eq : Fintype.card F = m+1 := by
  rw [←hc,Fintype.card_units,Nat.sub_add_cancel Fintype.card_pos]

include hc j in
theorem unit_exp (u : F) (hu : u ≠ 0) : j u ^ m = 1 := by
  rw [←hc,Fintype.card_units,←map_pow,FiniteField.pow_card_sub_one_eq_one u hu,map_one]

include hc j in
theorem m_nz : (m:k) ≠ 0 := by
  have h := congrArg j (FiniteField.cast_card_eq_zero F)
  rw [card_eq hc,map_natCast,Nat.cast_succ,map_zero] at h
  intro e
  rw [e,zero_add] at h
  exact one_ne_zero h

include hc j in
theorem exp_neg : (-1:k) ^ m = 1 := by
  simpa only [map_neg,map_one] using unit_exp j hc (-1) (neg_ne_zero.mpr one_ne_zero)

include hc j in
theorem curve_Frob (h : A^m+B^m=1) : (A^(m+1))^m+(B^(m+1))^m=1 := by
  obtain ⟨r,hp,he⟩ := FiniteField.card F (ringChar F)
  letI : Fact (Nat.Prime (ringChar F)) := ⟨hp⟩
  haveI := CharP.of_ringHom_of_ne_zero j (ringChar F) hp.ne_zero
  rw [←card_eq hc,he,←pow_mul,←pow_mul,Nat.mul_comm _ m,pow_mul,pow_mul,
    ← add_pow_char_pow,h,one_pow]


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
variable {F : Type w} [Field F] [Fintype F] [DecidableEq F] (j : F →+* k) (hc : Fintype.card Fˣ = m)

def pivot (A : k) (m : ℕ) (u : Fˣ) : k := if u = 1 then A^m else j u

theorem pivot_inj (hm : ∀ u, A^m ≠ j u) : Injective (pivot j A m) := by
  intro i l
  by_cases hi : i = 1
  · subst i
    by_cases hl : l = 1
    · exact fun _ => hl.symm
    rw [pivot,pivot,if_pos rfl,if_neg hl]
    exact fun e => (hm l e).elim
  by_cases hl : l = 1
  · subst l
    rw [pivot,pivot,if_neg hi,if_pos rfl]
    intro e
    exact (hm i e.symm).elim
  rw [pivot,pivot,if_neg hi,if_neg hl]
  exact fun e => Units.ext (j.injective e)

include hc in
theorem zero_card (h : A^m+B^m=1) (u : Fˣ) :
    (A*j u)^m + ((-B)*(j u-0))^m = 1 := by
  rw [sub_zero,mul_pow,mul_pow,unit_exp j hc u (Units.ne_zero u),mul_one,mul_one,
    show -B = (-1:k)*B by rw [neg_one_mul],mul_pow,exp_neg j hc,one_mul,h]

include hc in
theorem pivot_card (h : A^m+B^m=1) (u : Fˣ) :
    (A*pivot j A m u)^m + ((-B)*(pivot j A m u-1))^m = 1 := by
  by_cases hu : u = 1
  · rw [pivot,if_pos hu,show A^m-1 = -(B^m) by rw [←h,sub_add_cancel_left],
      neg_mul_neg,←pow_succ',←pow_succ']
    exact curve_Frob j hc h
  have he : (u:F) - 1 ≠ 0 := sub_ne_zero.mpr (fun e => hu (Units.ext e))
  rw [pivot,if_neg hu,mul_pow,mul_pow,unit_exp j hc u (Units.ne_zero u),
    show j u - 1 = j ((u:F)-1) by rw [map_sub,map_one],unit_exp j hc _ he,
    mul_one,mul_one, show -B = (-1:k)*B by rw [neg_one_mul],mul_pow,exp_neg j hc,one_mul,h]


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
variable {F : Type w} [Field F] [Fintype F] [DecidableEq F] (j : F →+* k) (hc : Fintype.card Fˣ = m)

variable {d r : ℕ} (j₀ : S →+* k)

def pull (m : ℕ) (r : ℕ) (hd : r*d=m) : RingAt S d →+* RingAt k m :=
  point ((base k m).comp j₀) (x k m ^ r) (y k m ^ r)
    (by rw [←pow_mul,←pow_mul,hd,curve])

def valAt (z t : k) (a : RingAt S d) : k := if h : z ^ d+t ^ d=1 then point j₀ z t h a else 0

theorem valAt_point (z t : k) (h : z ^ d+t ^ d=1) (a : RingAt S d) :
    valAt j₀ z t a = point j₀ z t h a := dif_pos h

theorem valAt_pull (hd : r*d=m) (z t : k) (h : z^m+t^m=1) (a : RingAt S d) :
    point (RingHom.id k) z t h (pull j₀ m r hd a) = valAt j₀ (z^r) (t^r) a := by
  have e : (z^r)^d+(t^r)^d=1 := by rw [←pow_mul,←pow_mul,hd,h]
  have he : (point (RingHom.id k) z t h).comp (pull j₀ m r hd) = point j₀ (z^r) (t^r) e :=
    plane_ext (fun u => by simp [pull]) (by simp [pull]) (by simp [pull])
  exact (DFunLike.congr_fun he a).trans (valAt_point j₀ _ _ e a).symm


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
variable {F : Type w} [Field F] [Fintype F] [DecidableEq F] (j : F →+* k) (hc : Fintype.card Fˣ = m)
variable [NeZero m] [IsDedekindDomain (RingAt k m)] {d r : ℕ} (j₀ : S →+* k)
    (h : A^m+B^m=1) (hm : ∀ u, A^m ≠ j u)
open Finset

include hc h hm in
theorem jacobi_power (hd : r*d=m) {a : RingAt S d} (ha : Power n a) :
    ∃ w : k,
     (valAt j₀ ((A^(m+1))^r) ((B^(m+1))^r) a *
       ∏ u ∈ (univ : Finset Fˣ).erase 1, valAt j₀ ((A*j u)^r) ((B*j (1-(u:F)))^r) a) /
       (∏ u : Fˣ, valAt j₀ ((A*j u)^r) ((-B*j u)^r) a) = w ^ n := by
  haveI : NeZero (m:k) := ⟨m_nz j hc⟩
  have h' : A^m+(-B)^m=1 := by
    rw [show -B = (-1:k)*B by rw [neg_one_mul],mul_pow,exp_neg j hc,one_mul,h]
  have hA : A ≠ 0 := by
    intro e; apply hm 0; rw [e,zero_pow (NeZero.ne m),map_zero]
  have hB : B ≠ 0 := by
    intro e; apply hm 1; rw [e,zero_pow (NeZero.ne m),add_zero] at h; rw [h,map_one]
  obtain ⟨w,hw⟩ := line_norm h' hA (neg_ne_zero.mpr hB) hc hc 1 0
    (pivot j A m) (fun u : Fˣ => j u) (pivot_inj j hm) (fun i l e => Units.ext (j.injective e))
    (pivot_card j hc h) (zero_card j hc h) (ha.map (pull j₀ m r hd))
  refine ⟨w,?_⟩
  rw [←hw,←mul_prod_erase _ (fun i => sectionAt A (-B) 1 (pivot j A m i)
    (pivot_card j hc h i) (pull j₀ m r hd a)) (mem_univ 1)]
  simp only [sectionAt,valAt_pull,sub_zero]
  congr 2
  · rw [pivot,if_pos rfl,show A^m-1 = -(B^m) by rw [←h,sub_add_cancel_left],
      neg_mul_neg,←pow_succ',←pow_succ']
  · apply prod_congr rfl
    intro u hu
    rw [pivot,if_neg (mem_erase.mp hu).1,map_sub,map_one,neg_mul,←mul_neg,neg_sub]


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.jacobi_power
