import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card





/-! # A finite box modulo constant vectors unless a rectangular gap occurs -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Finset
open scoped Classical
set_option maxHeartbeats 1450000
set_option linter.unusedSectionVars false
universe u
variable {ι : Type u} [Fintype ι]

def Gap (a : ι → ℤ) (S : Set ι) (n : ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, (n:ℤ) ≤ a i - a j

theorem Gap.weaken {a : ι → ℤ} {S : Set ι} {n m : ℕ} (h : Gap a S n)
    (he : m ≤ n) : Gap a S m :=
  fun i hi j hj ↦ (Int.ofNat_le.mpr he).trans (h i hi j hj)

def ProperSet (S : Set ι) := S.Nonempty ∧ Sᶜ.Nonempty

theorem spread {a : ι → ℤ} {m : ℕ}
    (h : ∀ S : Set ι, ProperSet S → ¬ Gap a S m) (i j : ι) :
    a i - a j ≤ (Fintype.card ι : ℤ) * m := by
  let L (n : ℕ) := univ.filter (fun k ↦ a k ≤ a j + (n : ℤ)*m)
  have mem (n : ℕ) (k : ι) : k ∈ L n ↔ a k ≤ a j + (n : ℤ)*m := by simp [L]
  have step (n : ℕ) (hi : i ∉ L n) : (L n).card < (L (n+1)).card := by
    let S := (↑(L n) : Set ι)ᶜ
    have hp : ProperSet S := ⟨⟨i,hi⟩,⟨j,by
      change ¬ j ∉ L n
      exact not_not.mpr ((mem n j).mpr (by simp [mul_nonneg]))⟩⟩
    have hn := h S hp
    unfold Gap at hn
    push_neg at hn
    obtain ⟨k,hk,l,hl,hkl⟩ := hn
    have hu : l ∈ L n := not_not.mp hl
    have hv := (mem _ l).mp hu
    apply card_lt_card
    constructor
    · intro z hz
      have h₀ := (mem n z).mp hz
      rw [mem, Nat.cast_add, Nat.cast_one,add_mul,one_mul]
      omega
    intro hem
    apply hk
    apply hem
    rw [mem,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    omega
  by_contra hbig
  have out (n : ℕ) (hn : n ≤ Fintype.card ι) : i ∉ L n := by
    rw [mem]
    have hle := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hn) (Int.ofNat_nonneg m)
    omega
  have gt (n : ℕ) (hn : n ≤ Fintype.card ι) : n < (L n).card := by
    induction n with
    | zero => exact card_pos.mpr ⟨j,(mem _ j).mpr (by simp)⟩
    | succ n ih =>
      have he := Nat.le_of_succ_le hn
      exact Nat.succ_lt_succ (ih he) |>.trans_le (step n (out n he))
  exact (not_lt_of_ge (card_le_univ _)) (gt _ le_rfl)

theorem boxes [Nonempty ι] (m : ℕ) :
    ∃ S : Set (ι → ℤ), S.Finite ∧ ∀ a : ι → ℤ,
      (∀ A : Set ι, ProperSet A → ¬ Gap a A m) →
        ∃ b ∈ S, ∃ c : ℤ, ∀ i, a i = b i + c := by
  let N := (Fintype.card ι : ℤ)*m
  refine ⟨{b | ∀ i, b i ∈ Set.Icc (-N) N},Set.Finite.pi' (fun _ ↦ Set.finite_Icc _ _),?_⟩
  intro a h
  obtain ⟨j⟩ := (inferInstance : Nonempty ι)
  refine ⟨fun i ↦ a i - a j,fun i ↦ ⟨?_,spread h i j⟩,a j,fun i ↦ (sub_add_cancel _ _).symm⟩
  change -N ≤ a i - a j
  have hh : a j - a i ≤ N := spread h j i
  omega

end BUFM.Jacquet.Factors
end
