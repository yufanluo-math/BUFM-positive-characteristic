import ChTrivial



noncomputable section
namespace BUFM.Cheb
open NumberField Module
open scoped NumberField Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
universe u
variable {K : Type u} [Field K] [NumberField K]

open scoped nonZeroDivisors Topology
open Set Filter
variable {I J : Ideal (𝓞 K)}


theorem idx_one (x : 𝓞 K) : idx 1 x = Ideal.span {x} :=
  idx_eq one_ne_zero (mul_one _)

theorem principal_bound (I : Ideal (𝓞 K)) (s : ℝ) :
    ∑' y : Fiber 1 I, term y.val s ≤ N I ^ (-s) := by
  by_cases he : ∃ x, idx 1 x = I
  · obtain ⟨x,hx⟩ := he
    by_cases hI : I = 0
    · have h (y : Fiber 1 I) : y.val = 0 :=
        Ideal.span_singleton_eq_bot.mp
          ((idx_one _).symm.trans ((show idx 1 y.val = I from y.property).trans hI))
      simp only [h, term_zero,tsum_zero]
      exact Real.rpow_nonneg (N_nn _) _
    have hx' : x ≠ 0 := by
      rintro rfl
      exact hI (hx.symm.trans (idx_zero one_ne_zero))
    let e := Equiv.ofBijective _ (fiber_bij one_ne_zero hx hI)
    have hN := ((idx_one x).symm.trans hx)
    have hm : N I = mass x := by rw [← hN,N_span]
    rw [hm,← e.tsum_eq (fun y : Fiber 1 I ↦ term y.val s)]
    exact (term_unit_sum hx' s).tsum_eq.le
  · haveI : IsEmpty (Fiber 1 I) := ⟨fun y ↦ he ⟨y.val,y.property⟩⟩
    rw [tsum_empty]
    exact Real.rpow_nonneg (N_nn _) _

theorem massSeries_le (K : Type u) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    massSeries K s ≤ zeta K s := by
  have h := (term_sum K hs).hasSum.tsum_fiberwise (idx (1 : Ideal (𝓞 K)))
  exact h.tsum_eq.symm.le.trans
    (h.summable.tsum_le_tsum (fun I ↦ principal_bound I s) (zeta_sum K hs))

def NonzeroLimit (L : ℝ → ℂ) : Prop := ∃ c, c ≠ 0 ∧ Tendsto L (𝓝[>] 1) (𝓝 c)

theorem zeta_residue (K : Type u) [Field K] [NumberField K] :
    NonzeroLimit (polar (Dirichlet (trivialIdeal K))) := by
  obtain ⟨c,hc⟩ := trivial_polar K
  refine ⟨c,?_,hc⟩
  obtain ⟨δ,hδ,he⟩ := lower_residue K
  apply norm_pos_iff.mp
  apply hδ.trans_le
  apply ge_of_tendsto hc.norm
  filter_upwards [he, self_mem_nhdsWithin] with s h hs
  change 1 < s at hs
  refine (h.trans (mul_le_mul_of_nonneg_left (massSeries_le K hs) (sub_nonneg.mpr hs.le))).trans ?_
  rw [polar,trivial_dirichlet K hs,← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    Complex.norm_real,Real.norm_eq_abs]
  exact le_abs_self _

end BUFM.Cheb
end
