import CoreBatch10190



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}

lemma count (h : IsLocallyConstant A) :
    Nat.card (cocycles A) * h₀ A = h₁ A * Nat.card M :=
  count_invariants (A:=A) (C:=cocycles A) (by rintro _ ⟨x,rfl⟩; exact coboundary h x)

lemma Bounded.h₁_pos (a : Bounded A) : 0 < h₁ A := by
  haveI := a.one
  haveI : Finite (Segment.HOne A) := classes_finite _ _
  exact Nat.card_pos

lemma Bounded.h₂_pos (a : Bounded A) : 0 < h₂ A := by
  haveI := a.two
  rw [← two_order]
  exact Nat.card_pos

lemma of_orders [Finite M] (h : IsLocallyConstant A) (a : 0 < h₁ A) (b : 0 < h₂ A) :
    Bounded A := by
  have h' : 0 < Nat.card (cocycles A) * h₀ A := by
    rw [count h]
    exact Nat.mul_pos a Nat.card_pos
  rw [← two_order] at b
  exact ⟨Nat.finite_of_card_ne_zero (Nat.pos_of_mul_pos_right h').ne',
    Nat.finite_of_card_ne_zero b.ne'⟩

private lemma count_rat {z m x y t : ℕ} (h : z*x = y*m) (hy : 0 < y) (hz : 0 < z) :
    (m:ℚ) * t / z = (x:ℚ) * t / y := by
  apply (div_eq_div_iff (by exact_mod_cast hz.ne') (by exact_mod_cast hy.ne')).mpr
  exact_mod_cast (show m*t*y = x*t*z from by
    calc
      _ = y*m*t := by ac_rfl
      _ = _ := by rw [← h]; ac_rfl)

lemma ratio_eq (h : IsLocallyConstant A) (a : Bounded A) :
    ratio A = (h₀ A:ℚ) * h₂ A / h₁ A := by
  haveI := a.one
  rw [← two_order]
  exact count_rat (count h) a.h₁_pos Nat.card_pos

lemma ratio_test (h : IsLocallyConstant A) (a : Bounded A) (n d : ℕ) (hd : 0 < d) :
    ratio A = (n:ℚ) / d ↔ h₀ A * h₂ A * d = h₁ A * n := by
  rw [ratio_eq h a,div_eq_div_iff (by exact_mod_cast a.h₁_pos.ne') (by exact_mod_cast hd.ne'),
    mul_comm (n:ℚ)]
  norm_cast

namespace Vector
variable {H : Subgroup G} [Finite (X₀ H)]

lemma orders (ho : IsOpen (H:Set G)) (D : Action H M) :
    h₀ (act D) = h₀ D ∧ h₁ (act D) = h₁ D ∧ h₂ (act D) = h₂ D := by
  refine ⟨Nat.card_congr (fixedEquiv D),Nat.card_congr (shapiro₁ ho D).toEquiv,?_⟩
  rw [← two_order,← two_order]
  exact Nat.card_congr (shapiro₂ ho D).toEquiv

lemma transfer [Finite M] (ho : IsOpen (H:Set G)) {D : Action H M}
    (hD : IsLocallyConstant D) (a : Bounded D) :
    Bounded (act D) ∧ ratio (act D) = ratio D := by
  obtain ⟨e₀,e₁,e₂⟩ := orders ho D
  have ha := act_lc D ho hD
  have b := of_orders ha (e₁.symm ▸ a.h₁_pos) (e₂.symm ▸ a.h₂_pos)
  exact ⟨b,by rw [ratio_eq ha b,ratio_eq hD a,e₀,e₁,e₂]⟩

end Vector
end BUFM.PositiveBG.Signed
end
