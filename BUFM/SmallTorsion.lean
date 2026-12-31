module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Choose
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-! # A uniform torsion-free congruence subgroup, including p = 2 -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Proof
open Matrix IsLocalRing
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} {X : Matrix ι ι R}

theorem powers_close {b : R} (h : ∃ Y, X - 1 = b • Y) (k : ℕ) :
    ∃ Y, X^k - 1 = b • Y := by
  obtain ⟨Y,hY⟩ := h
  rw [← geom_sum_mul, hY, mul_smul_comm]
  exact ⟨_,rfl⟩

theorem close_sum {b : R} (h : ∃ Y, X - 1 = b • Y) (q : ℕ) :
    ∃ Y, (∑ i ∈ Finset.range q, X^i) = (q:R) • (1 : Matrix ι ι R) + b • Y := by
  choose Y hY using powers_close h
  refine ⟨∑ i ∈ Finset.range q, Y i, ?_⟩
  rw [Finset.smul_sum]
  simp_rw [← hY]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul,
    add_sub_cancel]

variable [IsLocalRing R] [CharP (ResidueField R) p]

theorem invertible_close {c b : R} (hc : residue R c ≠ 0) (hb : residue R b = 0)
    (Y : Matrix ι ι R) : IsUnit (c • (1 : Matrix ι ι R) + b • Y) := by
  have h : (residue R).mapMatrix (c • (1 : Matrix ι ι R) + b • Y) =
      residue R c • (1 : Matrix ι ι (ResidueField R)) := by
    rw [map_add]
    have hsm (a : R) (Z : Matrix ι ι R) : (residue R).mapMatrix (a • Z) =
        residue R a • (residue R).mapMatrix Z := by
      ext i j
      exact map_mul (residue R) a (Z i j)
    rw [hsm, hsm, map_one, hb, zero_smul, add_zero]
  rw [Matrix.isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit,
    RingHom.map_det, h, Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ hc

theorem torsion_step (reg : ∀ x : R, (p:R)*x = 0 → x = 0)
    (h : ∃ Y, X - 1 = (p:R)^2 • Y) {q : ℕ} (eq : X^q = 1)
    (hq : q = p ∨ ¬ p ∣ q) : X = 1 := by
  have hp : residue R p = 0 := by rw [map_natCast, CharP.cast_eq_zero]
  obtain ⟨Y,hY⟩ := close_sum h q
  have he := geom_sum_mul X q
  rw [hY, eq, sub_self] at he
  apply sub_eq_zero.mp
  rcases hq with rfl | hn
  · have hu : IsUnit ((1 : Matrix ι ι R) + (q:R) • Y) := by
      simpa only [one_smul] using invertible_close (c:=1) (by simp) hp Y
    apply hu.mul_right_eq_zero.mp
    rw [pow_two, mul_smul, ← smul_add, smul_mul_assoc] at he
    ext i j
    apply reg
    exact congrArg (fun Z : Matrix ι ι R ↦ Z i j) he
  · exact (invertible_close (by rw [map_natCast]; exact mt (CharP.cast_eq_zero_iff (ResidueField R) p q).mp hn)
      (by rw [map_pow, hp, zero_pow (by decide : 2 ≠ 0)]) Y).mul_right_eq_zero.mp he

/-- The principal subgroup modulo p² has no torsion when multiplication by p
is injective. No hypothesis of reducedness or of integrality is required. -/
theorem torsion_free [Fact p.Prime] (reg : ∀ x : R, (p:R)*x = 0 → x = 0)
    (h : ∃ Y, X - 1 = (p:R)^2 • Y) (ht : IsOfFinOrder X) : X = 1 := by
  obtain ⟨q,hq,eq⟩ := ht.exists_pow_eq_one
  clear ht
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hd : p ∣ q
    · obtain ⟨k,rfl⟩ := hd
      have hkp := Nat.pos_of_mul_pos_left hq
      have hl : k < p*k := by
        simpa using Nat.mul_lt_mul_of_pos_right (Fact.out : p.Prime).one_lt hkp
      rw [Nat.mul_comm, pow_mul] at eq
      exact ih k hl hkp (torsion_step reg (powers_close h k) eq (Or.inl rfl))
    · exact torsion_step reg h eq (Or.inr hd)

end BUFM.Proof
end
