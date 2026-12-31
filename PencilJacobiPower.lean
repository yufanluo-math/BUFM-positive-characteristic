import PencilJacobiGauss
import CoreBatch10112



set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Finset
namespace Jacobi
variable {p : ℕ} [Fact p.Prime]

open BUFM.Dwork.Fermat
variable {F L : Type v} [Field F] [Fintype F] [Field L]
    {f : ℤ_[p] →+* L} {e : F ≃+* ZMod p}
    {m : ℕ} [NeZero m] {χ : AddChar (ZMod m) (MulChar F L)} {ψ : AddChar F L}
    {u : (ZMod m)ˣ}
def rotation (f : ℤ_[p] →+* L) (e : F ≃+* ZMod p)
    (χ : AddChar (ZMod m) (MulChar F L)) (u : (ZMod m)ˣ) : Prop :=
  ∀ k : ℕ, 0 < k → k < m → lifts f e (p-1-k*((p-1)/m)) (χ (u.val*k))

theorem unit_mul (x : (ZMod m)ˣ) {z : ZMod m} (h : z ≠ 0) : x.val*z ≠ 0 := by
  intro e
  exact h ((Units.mul_right_inj x).mp (e.trans (mul_zero _).symm))

theorem digit_nonzero {k : ℕ} (hk : 0 < k) (hl : k < m) : (k : ZMod m) ≠ 0 := by
  intro e
  have h := ZMod.val_natCast_of_lt hl
  rw [e,ZMod.val_zero] at h
  omega

theorem rotation.step (h : rotation f e χ u) (hc : Injective χ) (hm : m ∣ p-1) (ψ : AddChar F L) :
    noCarry (fun z ↦ gauss χ ψ (u.val*z)) f := by
  intro k hk hl
  have h1 : 1 < m := by omega
  have h10 : (1:ZMod m) ≠ 0 := by simpa only [Nat.cast_one] using digit_nonzero Nat.one_pos h1
  have h2 : (k:ZMod m)+1 ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using digit_nonzero (by omega) hl
  have h0 := digit_nonzero hk (show k < m by omega)
  have hn : χ (u.val*k) * χ (u.val*1) ≠ 1 := by
    rw [← χ.map_add_eq_mul,← mul_add]
    exact character_nontrivial hc (unit_mul _ h2)
  have hp : 0 < p-1 := by have := (Fact.out : p.Prime).two_le; omega
  have hd : 0 < (p-1)/m := Nat.div_pos (Nat.le_of_dvd hp hm) (NeZero.pos _)
  have hd' : k*((p-1)/m) + (p-1)/m < p-1 := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_lt_mul_of_pos_right hl hd).trans_eq (Nat.mul_div_cancel' hm)
  have hq : 0 < k*((p-1)/m) := Nat.mul_pos hk hd
  have h₁ := h 1 Nat.one_pos h1
  rw [Nat.cast_one,one_mul] at h₁
  obtain ⟨z,hz⟩ := pair_unit (h k hk (by omega)) h₁ (by omega) (by omega) (by omega) (by omega)
  refine ⟨-z,?_⟩
  dsimp only
  rw [gauss, if_neg (unit_mul _ h0), gauss, if_neg (unit_mul _ h10),gauss,if_neg (unit_mul _ h2),
    neg_mul_neg, gauss_pair hn,hz,← χ.map_add_eq_mul, ← mul_add,Units.val_neg,map_neg,neg_mul_neg]

theorem rotation.weight (h : rotation f e χ u) (hc : Injective χ) (hm : m ∣ p-1)
    (h₂ : 1 < m) (ho : Odd m) (hψ : ψ.IsPrimitive)
    {J : Type u} [Fintype J] {s : J → ZMod m} (hs : ∀ i, s i ≠ 0)
    {a : ℕ} (he : ∑ i, ((u⁻¹).val * s i).val = m*a) :
    ∃ z : ℤ_[p]ˣ, (∏ i, gauss χ ψ (s i)) = (p:L)^a * f z.val := by
  have h₀ : (1:ZMod m) ≠ 0 := by simpa only [Nat.cast_one] using digit_nonzero Nat.one_pos h₂
  have h₁ : gauss χ ψ (u.val * (-1)) * gauss χ ψ (u.val * 1) = (p:L) := by
    rw [mul_neg,mul_comm (gauss _ _ _),opposite hc ho hψ _ (unit_mul _ h₀),
      Fintype.card_congr e.toEquiv,ZMod.card]
  simpa only [← mul_assoc,Units.mul_inv,one_mul] using
    (h.step hc hm ψ).product h₂ h₁ (s:=fun i ↦ (u⁻¹).val*s i) (fun i ↦ unit_mul _ (hs i)) he

end Jacobi
end BUFM.PoleProof
end

