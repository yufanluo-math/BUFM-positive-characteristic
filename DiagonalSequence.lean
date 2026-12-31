import CoreBatch00595
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Matrix





/-! # The entrywise effect of iterated conjugation by a diagonal matrix -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Matrix Topology Filter
universe u v w
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {E : Type v} [NormedField E] {J : Type w} [Fintype J] [DecidableEq J]

variable {ρ : G →* Matrix J J E} {d : J → E} {a : G}

theorem diag_sequence (ha : ρ a = diagonal d) (hd : ∀ i, d i ≠ 0)
    (g : G) (i j : J) (k : ℕ) :
    ρ (MulAut.conj (a^k) g) i j = (d i / d j)^k * ρ g i j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : MulAut.conj (a^(k+1)) g * a = a * MulAut.conj (a^k) g := by
      rw [pow_succ',map_mul,MulAut.mul_apply,MulAut.conj_apply,mul_assoc,inv_mul_cancel,mul_one]
    have h := congrArg (fun m ↦ ρ m i j) e
    simp only [map_mul,ha,diagonal_mul,mul_diagonal,ih] at h
    rw [pow_succ' (d i / d j),mul_assoc,div_mul_eq_mul_div]
    exact (eq_div_iff (hd j)).mpr h

theorem geom_limit {r x y : E} (h : Tendsto (fun k : ℕ ↦ r^k*x) atTop (𝓝 y)) :
    y = 0 ∨ (r = 1 ∧ y = x) := by
  have hm : r * y = y := by
    have e : Tendsto (fun k : ℕ ↦ r^(k+1)*x) atTop (𝓝 y) :=
      h.comp (tendsto_add_atTop_nat 1)
    simp only [pow_succ',mul_assoc] at e
    exact tendsto_nhds_unique (tendsto_const_nhds.mul h) e
  by_cases hy : y = 0
  · exact .inl hy
  have hr : r = 1 := mul_right_cancel₀ hy (hm.trans (one_mul y).symm)
  subst r
  simp only [one_pow,one_mul] at h
  exact .inr ⟨rfl,tendsto_nhds_unique h tendsto_const_nhds⟩

theorem geom_reflect {r x : E} (h : Tendsto (fun k : ℕ ↦ r^k*x) atTop (𝓝 0))
    (hr : 1 ≤ ‖r‖) : x = 0 := by
  have hb (k : ℕ) : ‖x‖ ≤ ‖r^k*x‖ := by
    rw [norm_mul,norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hr)
  have ht := le_of_tendsto_of_tendsto' tendsto_const_nhds h.norm hb
  rw [norm_zero] at ht
  exact norm_eq_zero.mp (le_antisymm ht (norm_nonneg x))

theorem diag_tendsto (ha : ρ a = diagonal d) (hd : ∀ i, d i ≠ 0)
    (hc : Continuous ρ) {g b : G}
    (ht : Tendsto (fun k : ℕ ↦ MulAut.conj (a^k) g) atTop (𝓝 b)) (i j : J) :
    Tendsto (fun k : ℕ ↦ (d i / d j)^k * ρ g i j) atTop (𝓝 (ρ b i j)) := by
  simp only [← diag_sequence ha hd]
  exact (hc.matrix_elem i j).continuousAt.tendsto.comp ht

theorem diag_integral (ha : ρ a = diagonal d) (hd : ∀ i, d i ≠ 0)
    (hc : Continuous ρ) {g b : G}
    (ht : Tendsto (fun k : ℕ ↦ MulAut.conj (a^k) g) atTop (𝓝 b))
    (hg : HalfCuts.integral (ρ g)) : HalfCuts.integral (ρ b) := by
  intro i j
  rcases geom_limit (diag_tendsto ha hd hc ht i j) with h|⟨_,h⟩
  · simp [h]
  rw [h]
  exact hg i j

end BUFM.PositiveBG.SignedSatake.Reflection
end
