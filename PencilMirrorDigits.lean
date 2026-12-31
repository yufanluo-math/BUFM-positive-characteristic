import CoreBatch10711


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
open Finset BUFM.Dwork.Fermat BUFM.PositiveBG
open RealCohomology.IntegralPencil
namespace MirrorArithmetic
variable {m n : ℕ} [NeZero m] (ho : Odd m) (he : Even n) (hd : n+2 < m)
include ho he hd
variable (u : (ZMod m)ˣ)

theorem carry_half :
    2 * carry u (RealLabels.shift m (n:=n)) = (n:ℤ) := by
  let s := RealLabels.shift m (n:=n)
  have e : ∑ i : Fin n, digit u (s i.rev) = ∑ i : Fin n, digit u (s i) :=
    Equiv.sum_comp Fin.revPerm (digit u ∘ s)
  have hh : carry u s = carry (-u) s := by
    conv_lhs => rw [carry,← e]
    simp only [s,shift_rev ho he hd,carry,digit,Units.val_neg,neg_mul,mul_neg]
  have h := carry_pair u (shift_sum ho he hd) (shift_nonzero ho he hd)
  rw [Fintype.card_fin,← hh,← two_mul] at h
  exact h

theorem lower_width : lowerEnd u (RealLabels.shift m (n:=n)) = (Mirror.width m n:ℤ) := by
  rw [lowerEnd,Fintype.card_fin]
  have := carry_half ho he hd u
  obtain ⟨a,ha⟩ := ho
  obtain ⟨b,hb⟩ := he
  unfold Mirror.width
  omega

theorem ordered :
    ∃ e : Equiv.Perm (Fin n), ∀ i, hodgeAt u (RealLabels.shift m (n:=n)) i =
      (Mirror.width m n:ℤ) + (e i).val := by
  obtain ⟨e,he'⟩ := full_interval u (shift_sum ho he hd) (shift_injective ho he hd) ho
  refine ⟨e.trans (finCongr (Fintype.card_fin n)),fun i ↦ ?_⟩
  rw [he',lower_width ho he hd]
  rfl

theorem digit_total (i : Fin n) :
    (∑ l : Fin m, digit u (RealLabels.exponents n l + RealLabels.shift m i)) =
      (hodgeAt u (RealLabels.shift m) i + 1) * m := by
  rw [hodge_exact u (shift_sum ho he hd) (shift_injective ho he hd) ho i]
  refine Fintype.sum_equiv (slots ho he hd) _ _ fun l ↦ ?_
  change _ = digit u (exponentAt _ (slot ho he hd l) + _)
  rw [slot_formula ho he hd]

theorem sequence :
    ∃ e : Equiv.Perm (Fin n), ∀ i : Fin n,
      (∑ l : Fin m, (u.val * (RealLabels.exponents n l + RealLabels.shift m i)).val) =
        m*(Mirror.width m n + (e i).val + 1) := by
  obtain ⟨e,he'⟩ := ordered ho he hd u
  refine ⟨e,fun i ↦ ?_⟩
  have h := digit_total ho he hd u i
  rw [he',mul_comm] at h
  simp only [digit] at h
  exact_mod_cast h

def mirrorTuple (ho : Odd m) (he : Even n) (hd : n+2 < m) (i : Fin n) :
    Characters (Fin m) m :=
  ⟨fun l ↦ RealLabels.exponents n l + RealLabels.shift m i,
    survives ho he hd i,RealLabels.total n _⟩

end MirrorArithmetic
end BUFM.PoleProof
end

