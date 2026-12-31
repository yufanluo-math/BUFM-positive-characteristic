import CoreBatch00619



/-! # Integral coefficients of the cyclotomic logarithm -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}

def logarithm (a : W) : ℕ → W
  | 0 => 0
  | i+1 => -(i.factorial:W) * a^(i+1)

theorem logarithm_null (hp : 0 < p) (a : W) : Null p (logarithm a) := by
  intro d
  refine ⟨p^d+1,?_⟩
  rintro (_|i) h
  · omega
  rw [logarithm]
  refine dvd_mul_of_dvd_left (dvd_neg.mpr ?_) _
  rw [← Nat.cast_pow]
  exact Nat.cast_dvd_cast (Nat.dvd_factorial (pow_pos hp _) (by omega))

variable [CharZero E]

theorem jet (k : W →+* E) (q a : W) (i : ℕ) :
    term k q (logarithm a) i = -((k q * k a)^i / (i:E)) := by
  cases i with
  | zero => simp [term,logarithm]
  | succ i =>
    have hn : (i.factorial:E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    have hi : ((i.succ:ℕ):E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [term,logarithm,map_mul,map_neg,map_natCast,map_pow,Nat.factorial_succ,Nat.cast_mul,mul_pow]
    have h1 : ((↑i:E)+1) ≠ 0 := by simpa using hi
    simp only [Nat.cast_succ,Nat.cast_add,Nat.cast_one]
    field_simp [h1,hn]
    ring

theorem expand_log (B : Base k D) (p : ℕ) (a : W) {u t : E} (hu : 1-u = k q * k a)
    (h : ∀ n : ℕ, ∃ z ∈ D, t + ∑ i ∈ range n, (1-u)^i / (i:E) = (k q / p)^n * z) :
    Expands D k q (logarithm a) t := by
  intro n
  obtain ⟨z,hz,e⟩ := h n
  refine ⟨(p:E)⁻¹^n * z,mul_mem (pow_mem (B.denom _) _) hz,?_⟩
  simp_rw [jet,← hu]
  rw [sum_neg_distrib,← mul_assoc,← mul_pow,← div_eq_mul_inv,← e]
  ring

theorem scaled_of_tail (hp : p.Prime) (B : Base k D) (q : W)
    (h : f 0 = 0) (n : ℕ) (t : E)
    (e : ∃ z ∈ ring p q B, t = (∑ i ∈ range n, term k q f i) + (p:E) * z) :
    Scaled (ring p q B) p (t^p) := by
  obtain ⟨z,hz,rfl⟩ := e
  have a := partial_scaled hp B q h n
  have b : Scaled (ring p q B) p ((p:E)*z) := ⟨z,hz,rfl⟩
  exact Scaled.add_pow hp
    (Subring.sum_mem _ fun i _ ↦ mul_mem (coefficient _ B _ _) (gamma _ B _ _))
    b.mem a (b.pow hp.pos)

end BUFM.Periods.SeriesRing
