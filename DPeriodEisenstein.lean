import Mathlib.RingTheory.DedekindDomain.Basic
import CoreBatch10532
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field








/-! # The polynomial cutting out points of exact division level -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
open Polynomial IsLocalRing
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]
variable {q : ℕ} {a : R}

def primitive (a : R) (q n : ℕ) : R[X] :=
  ((step (C a) q)^[n] X)^(q-1) + C a

theorem primitive.eval (a : R) (q n : ℕ) (j : R →+* S) (x : S) :
    eval₂ j x (primitive a q n) = ((step (j a) q)^[n] x)^(q-1) + j a := by
  unfold primitive
  change (eval₂RingHom j x) _ = _
  rw [map_add,map_pow,step.iterate_map]
  simp

theorem step.zero (a : R) (hq : 0 < q) (n : ℕ) :
    (step a q)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,step,mul_zero,zero_pow hq.ne',add_zero]

theorem primitive.start (a : R) (hq : 2 ≤ q) (n : ℕ) :
    (primitive a q n).coeff 0 = a := by
  rw [coeff_zero_eq_eval_zero,Polynomial.eval,eval, RingHom.id_apply,
    step.zero _ (by omega : 0 < q),zero_pow (by omega : q-1 ≠ 0),zero_add]

theorem primitive.reduce (a : R) (q n : ℕ) (j : R →+* S) (h : j a = 0) :
    Polynomial.map j (primitive a q n) = X^((q-1)*q^n) := by
  have hs (n : ℕ) : (step (0:S[X]) q)^[n] X = X^(q^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,step,zero_mul,zero_add,pow_succ,pow_mul]
  unfold primitive
  change (mapRingHom j) _ = _
  rw [map_add,map_pow,step.iterate_map]
  simp only [coe_mapRingHom,map_C,map_X,h,map_zero,hs,add_zero,←pow_mul,mul_comm (q-1)]

variable [IsDomain R]
theorem polynomial_order (a : R) (hq : 2 ≤ q) {P : R[X]} (h : P.Monic)
    (hp : 0 < P.natDegree) : (step (C a) q P).Monic ∧
    (step (C a) q P).natDegree = q * P.natDegree := by
  have hd : (C a * P).natDegree < (P^q).natDegree := by
    rw [natDegree_pow]
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_C,zero_add]
    exact (show P.natDegree < 2 * P.natDegree by omega).trans_le
      (Nat.mul_le_mul_right _ hq)
  unfold step
  rw [add_comm]
  exact ⟨(h.pow _).add_of_left (degree_lt_degree hd),
    (natDegree_add_eq_left_of_natDegree_lt hd).trans (natDegree_pow _ _)⟩

theorem primitive.order (a : R) (hq : 2 ≤ q) (n : ℕ) :
    (primitive a q n).Monic ∧ (primitive a q n).natDegree = (q-1)*q^n := by
  have h : ∀ k : ℕ, ((step (C a) q)^[k] X).Monic ∧
      ((step (C a) q)^[k] X).natDegree = q^k := by
    intro k
    induction k with
    | zero => exact ⟨monic_X,by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply',pow_succ']
      obtain ⟨hm,hd⟩ := polynomial_order a hq ih.1
        (ih.2.symm ▸ pow_pos (show 0 < q by omega) k)
      exact ⟨hm,hd.trans (by rw [ih.2])⟩
  have hd : (C a).natDegree < (((step (C a) q)^[n] X)^(q-1)).natDegree := by
    rw [natDegree_C,natDegree_pow,(h n).2]
    exact Nat.mul_pos (by omega) (pow_pos (by omega) _)
  exact ⟨((h n).1.pow _).add_of_left (degree_lt_degree hd),
    (natDegree_add_eq_left_of_natDegree_lt hd).trans (by rw [natDegree_pow,(h n).2])⟩

variable [IsDiscreteValuationRing R]
theorem primitive.irred (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (ha : Irreducible a) (hq : 2 ≤ q) (n : ℕ) :
    Irreducible ((primitive a q n).map (algebraMap R K)) := by
  obtain ⟨hm,hd⟩ := order a hq n
  apply (hm.irreducible_iff_irreducible_map_fraction_map).mp
  have h : (primitive a q n).IsEisensteinAt (maximalIdeal R) := by
    have he := (IsDiscreteValuationRing.irreducible_iff_uniformizer a).mp ha
    constructor
    · rw [hm.leadingCoeff]
      exact fun h ↦ (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h)
    · intro k hk
      rw [hd] at hk
      apply (residue_eq_zero_iff _).mp
      rw [←coeff_map,reduce a q n _ (by rw [residue_eq_zero_iff,he];
                                         exact Ideal.subset_span (Set.mem_singleton a)),
        coeff_X_pow,if_neg hk.ne]
    · rw [start a hq,he,Ideal.span_singleton_pow,Ideal.mem_span_singleton,pow_two]
      rintro ⟨c,hc⟩
      apply ha.not_isUnit
      apply isUnit_of_mul_eq_one a c
      apply mul_left_cancel₀ ha.ne_zero
      rw [←mul_assoc,←hc,mul_one]
  exact h.irreducible inferInstance hm.isPrimitive
    (by rw [hd]; exact Nat.mul_pos (by omega) (pow_pos (by omega) _))

end BUFM.Periods.DivisionTower
end
