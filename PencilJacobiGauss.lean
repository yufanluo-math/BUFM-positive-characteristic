import PencilJacobiPair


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

variable {L : Type v} [Field L] {m : ℕ} [NeZero m] {f : ℤ_[p] →+* L}
  {g : ZMod m → L}

def noCarry (g : ZMod m → L) (f : ℤ_[p] →+* L) : Prop :=
  ∀ k : ℕ, 0 < k → k+1 < m → ∃ u : ℤ_[p]ˣ, g k * g 1 = g (k+1) * f u.val

theorem noCarry.power (h : noCarry g f) {k : ℕ} (hk : 0 < k) (hl : k < m) :
    ∃ u : ℤ_[p]ˣ, g 1 ^ k = g k * f u.val := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk₀ : k = 0
    · subst k
      exact ⟨1,by simp⟩
    obtain ⟨u,hu⟩ := ih (by omega) (by omega)
    obtain ⟨v,hv⟩ := h k (by omega) hl
    refine ⟨v*u,?_⟩
    rw [pow_succ,hu, mul_right_comm,hv,mul_assoc,Units.val_mul,_root_.map_mul,
      Nat.cast_add,Nat.cast_one]

theorem noCarry.complete (h : noCarry g f) (hm : 1 < m)
    (ho : g (-1) * g 1 = (p:L)) :
    ∃ u : ℤ_[p]ˣ, g 1 ^ m = (p:L) * f u.val := by
  obtain ⟨u,hu⟩ := h.power (k:=m-1) (by omega) (by omega)
  have he : ((m-1:ℕ) : ZMod m) = -1 := by
    rw [Nat.cast_sub hm.le,ZMod.natCast_self,Nat.cast_one,zero_sub]
  rw [he] at hu
  refine ⟨u,?_⟩
  calc
    g 1 ^ m = g 1 ^ (m-1) * g 1 := by rw [← pow_succ,Nat.sub_add_cancel hm.le]
    _ = _ := by rw [hu,mul_right_comm,ho]

theorem noCarry.product (h : noCarry g f) (hm : 1 < m) (ho : g (-1) * g 1 = (p:L))
    {J : Type u} [Fintype J] {s : J → ZMod m} (hs : ∀ i, s i ≠ 0)
    {a : ℕ} (he : ∑ i, (s i).val = m*a) :
    ∃ u : ℤ_[p]ˣ, (∏ i, g (s i)) = (p:L)^a * f u.val := by
  obtain ⟨u,hu⟩ := h.complete hm ho
  have hw (i : J) : ∃ v : ℤ_[p]ˣ, g 1 ^ (s i).val = g (s i) * f v.val := by
    have hz : 0 < (s i).val := by
      by_contra! h₀
      exact hs i (ZMod.val_injective m ((Nat.eq_zero_of_le_zero h₀).trans ZMod.val_zero.symm))
    simpa only [ZMod.natCast_zmod_val] using h.power hz (ZMod.val_lt _)
  choose v hv using hw
  have hy := Finset.prod_congr (s₁:=univ) rfl (fun i _ ↦ hv i)
  let w := ∏ i, v i
  have hw' : ∏ i, (v i).val = w.val := by
    exact (map_prod (Units.coeHom ℤ_[p]) v univ).symm
  rw [Finset.prod_pow_eq_pow_sum, he,pow_mul, hu, mul_pow,prod_mul_distrib,
    ← map_prod,hw'] at hy
  refine ⟨u^a * w⁻¹,?_⟩
  apply mul_right_cancel₀ (show f w.val ≠ 0 from (w.isUnit.map f).ne_zero)
  rw [← hy,mul_assoc,← _root_.map_mul,Units.val_mul,mul_assoc,Units.inv_mul,mul_one,
    Units.val_pow_eq_pow_val,_root_.map_pow]

end Jacobi
end BUFM.PoleProof
end

