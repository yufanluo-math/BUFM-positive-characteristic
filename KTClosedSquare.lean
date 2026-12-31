import CoreBatch10683
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx.Quadratic
universe u v
open scoped Classical NumberField
open NumberField Reduction Primes Completions Avoidance
open SinglePlace.Induction FiniteUnits CompletedPoints Approximation
open Module Function Filter Topology
variable {K : Type u} [Field K] [NumberField K] {v : Place K}

variable {F : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]

theorem square_closed : IsClosed {x : F | IsSquare x} := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨S,hS,h0⟩ := exists_compact_mem_nhds (0 : F)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h0
  have h₂ : 0 < ‖x‖ + 2 := by positivity
  obtain ⟨c,hc,hc'⟩ := NormedField.exists_norm_lt F (div_pos hε h₂)
  let g : F → F := fun z ↦ (z/c)^2
  have hsmall : ∀ᶠ y in 𝓝 x, ‖y‖ < ‖x‖ + 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  have hfr : ∃ᶠ y in 𝓝 x, y ∈ g '' S := by
    apply ((mem_closure_iff_frequently.mp hx).and_eventually hsmall).mono
    rintro y ⟨hy,h⟩
    obtain ⟨z,rfl⟩ := (isSquare_iff_exists_sq _).mp hy
    refine ⟨z*c,he ?_,?_⟩
    · rw [Metric.mem_ball,dist_zero_right,norm_mul]
      rw [norm_pow] at h
      have hz : ‖z‖ ≤ ‖x‖+2 := by nlinarith [sq_nonneg (‖z‖-1/2)]
      exact (mul_le_mul_of_nonneg_right hz hc.le).trans_lt
        (by rw [mul_comm]; exact (lt_div_iff₀ h₂).mp hc')
    unfold g
    rw [mul_div_cancel_right₀ _ (norm_pos_iff.mp hc)]
  have ht : Continuous g := by unfold g; fun_prop
  obtain ⟨z,_,rfl⟩ := (hS.image ht).isClosed.mem_of_frequently_of_tendsto hfr tendsto_id
  exact (isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩

#print axioms square_closed
end BUFM.PositiveBG.Specialization.Approx.Quadratic
end
