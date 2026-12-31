import BUFM.AvoidingCurve
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# Separating matrix entries by one-dimensional quotients

The quotient used below need not be reduced. Keeping its infinitesimal
structure allows the argument to apply to arbitrary complete local rings.
-/

set_option autoImplicit false
noncomputable section
namespace BUFM.Full
open IsLocalRing
universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- The annihilator of one element, written in a form convenient for powers. -/
def kill (y : R) : Ideal R where
  carrier := {r | r * y = 0}
  zero_mem' := zero_mul y
  add_mem' := by
    intro a b ha hb
    change a * y = 0 at ha
    change b * y = 0 at hb
    change (a + b) * y = 0
    rw [add_mul, ha, hb, add_zero]
  smul_mem' := by
    intro a b h
    change b * y = 0 at h
    change a * b * y = 0
    rw [mul_assoc, h, mul_zero]

omit [IsNoetherianRing R] in
theorem mem_kill {x y : R} : x ∈ kill y ↔ x * y = 0 := Iff.rfl

theorem stable_kill (a : R) (b : ℕ) :
    ∃ m : ℕ, b ≤ m ∧ ∀ (n : ℕ) (x : R), x * a^(m+n) = 0 → x * a^m = 0 := by
  let S := {I : Ideal R | ∃ m : ℕ, b ≤ m ∧ I = kill (a^m)}
  obtain ⟨I,⟨m,hm,rfl⟩,h⟩ := wellFounded_gt.has_min S ⟨kill (a^b), b, le_rfl, rfl⟩
  refine ⟨m,hm,?_⟩
  intro n
  have hl : kill (a^m) ≤ kill (a^(m+n)) := by
    intro x hx
    rw [mem_kill, pow_add, ← mul_assoc, mem_kill.mp hx, zero_mul]
  have he := eq_of_le_of_not_lt hl (h _ ⟨m+n,hm.trans (Nat.le_add_right _ _),rfl⟩)
  intro x hx
  exact mem_kill.mp (he.symm ▸ (show x ∈ kill (a^(m+n)) from hx))

/-- Above the torsion exponent, no nonzero multiple of a power of a
is killed by a further power. -/
theorem free_tail (a : R) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ d : R, a^m ∣ d → d ≠ 0 → ∀ j : ℕ, a^j * d ≠ 0 := by
  obtain ⟨m,hm,hs⟩ := stable_kill a 2
  refine ⟨m,hm,?_⟩
  rintro _ ⟨x,rfl⟩ hx j e
  exact hx (by rw [mul_comm]; exact hs j x (by rw [pow_add]; convert e using 1; ac_rfl))

/-- Every nonzero principal ideal contains a member of the sequence a^j d. -/
structure Detects (a d : R) : Prop where
  survives : ∀ j : ℕ, a^j * d ≠ 0
  detects : ∀ y : R, y ≠ 0 → ∃ j : ℕ, y ∣ a^j * d

theorem separating_quotient {a d : R} (hd : ∀ j : ℕ, a^j * d ≠ 0) :
    ∃ I : Ideal R, I ≠ ⊤ ∧ Detects (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I d) := by
  let S := {I : Ideal R | ∀ j : ℕ, a^j * d ∉ I}
  obtain ⟨I,hi,hmax⟩ := wellFounded_gt.has_min S ⟨⊥,fun j ↦ hd j⟩
  let f := Ideal.Quotient.mk I
  have hs (j : ℕ) : f a ^ j * f d ≠ 0 := by
    rw [← map_pow, ← map_mul]
    exact fun h ↦ hi j (Ideal.Quotient.eq_zero_iff_mem.mp h)
  refine ⟨I, fun e ↦ hi 0 (by rw [e]; trivial), hs, ?_⟩
  intro y hy
  let J := (Ideal.span {y}).comap f
  have hl : I ≤ J := by
    intro x hx
    change f x ∈ Ideal.span {y}
    rw [show f x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Ideal.zero_mem _
  obtain ⟨x,hx⟩ := (Ideal.Quotient.mk_surjective (I:=I)) y
  have hlt : I < J := lt_of_le_of_ne hl (by
    intro he
    have hmem : x ∈ J := by
      change Ideal.Quotient.mk I x ∈ Ideal.span {y}
      rw [hx]
      exact Ideal.subset_span rfl
    exact hy (hx.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (he.symm ▸ hmem))))
  by_contra! hn
  apply hmax J _ hlt
  intro j hj
  apply hn j
  apply Ideal.mem_span_singleton.mp
  change f (a^j*d) ∈ Ideal.span {y} at hj
  rwa [map_mul, map_pow] at hj

namespace Detects
variable {a d : R} (h : Detects a d)
include h

omit [IsNoetherianRing R] in
theorem ne : d ≠ 0 := by simpa using h.survives 0

omit [IsNoetherianRing R] in
theorem regular (x : R) (hx : a * x = 0) : x = 0 := by
  by_contra hn
  obtain ⟨j,b,hb⟩ := h.detects x hn
  exact h.survives (j+1) (by rw [pow_succ',mul_assoc,hb,← mul_assoc,hx,zero_mul])

omit [IsNoetherianRing R] in
theorem associated : (kill d).IsPrime := by
  refine ⟨fun e ↦ h.ne (by simpa [mem_kill] using (show (1:R) ∈ kill d by rw [e]; trivial)), ?_⟩
  intro x y he
  rw [mem_kill,mul_assoc] at he
  by_cases hy : y * d = 0
  · exact Or.inr hy
  left
  obtain ⟨j,b,hb⟩ := h.detects (y*d) hy
  apply mem_kill.mpr
  by_contra hn
  obtain ⟨k,c,hc⟩ := h.detects (x*d) hn
  apply h.survives (j+k)
  rw [pow_add, mul_assoc, hc, ← mul_assoc, show a^j * (x*d) = x*(a^j*d) by ac_rfl,
    hb, ← mul_assoc, he, zero_mul, zero_mul]

theorem nil {x : R} (hx : x ∈ kill d) : IsNilpotent x := by
  obtain ⟨m,_,hs⟩ := stable_kill x 0
  refine ⟨m,?_⟩
  by_contra hn
  obtain ⟨j,b,hb⟩ := h.detects (x^m) hn
  apply h.survives j
  rw [hb, mul_comm]
  apply hs 1 b
  rw [pow_succ, ← mul_assoc, mul_comm b, ← hb, mul_assoc, mul_comm d, mem_kill.mp hx, mul_zero]

omit [IsNoetherianRing R] in
theorem avoids : a ∉ kill d := by simpa [mem_kill] using h.survives 1

omit [IsNoetherianRing R] in
theorem maximal {Q : Ideal R} (hQ : Q.IsPrime) (hle : kill d ≤ Q) (ha : a ∉ Q) :
    Q ≤ kill d := by
  intro x hx
  by_contra hn
  obtain ⟨j,b,hb⟩ := h.detects (x*d) hn
  have hm : a^j - x*b ∈ kill d := by
    rw [mem_kill,sub_mul,hb,show x*d*b = x*b*d by ac_rfl,sub_self]
  exact ha (hQ.mem_of_pow_mem (n:=j) (by
    simpa using Q.add_mem (hle hm) (Q.mul_mem_right b hx)))

theorem radical [IsLocalRing R] (pit : Curves.PIT R) :
    maximalIdeal R ≤ (Ideal.span {a}).radical := by
  obtain ⟨Q,hQ,hPQ,ha,hD⟩ := Curves.specialize pit h.associated h.avoids
  have he := le_antisymm (h.maximal hQ hPQ ha) hPQ
  rw [he] at hD
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  rintro J ⟨hj, hp⟩
  apply hD _ hp
  have hle : kill d ≤ J := by
    intro x hx
    obtain ⟨n,hn⟩ := h.nil hx
    exact hp.mem_of_pow_mem (n:=n) (hn.symm ▸ J.zero_mem)
  exact lt_of_le_of_ne hle (fun e ↦ ha (by rw [he,e]; exact hj (Ideal.subset_span rfl)))

end Detects
end BUFM.Full
end

