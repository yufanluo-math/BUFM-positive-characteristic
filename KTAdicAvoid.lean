import KTSquareNeighbourhood
import KTWeakUnion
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
theorem simultaneous (S : Finset (Place K)) {u : K} (hu : u ≠ 0)
    (hp : ∀ σ : K →+* ℝ, 0 < σ u) :
    ∃ t : K, (∀ v ∈ S, ¬ IsSquare (intoField v (t^2-u))) ∧
      ∀ σ : K →+* ℝ, σ (t^2-u) < 0 := by
  let V := fun σ : K →+* ℝ ↦ {x : (Approximation.arch σ).F | ‖x‖^2 < σ u}
  have hV (σ) : IsOpen (V σ) ∧ (V σ).Nonempty := by
    refine ⟨isOpen_lt (continuous_norm.pow 2) continuous_const,0,?_⟩
    simpa [V] using hp σ
  obtain ⟨t,ht,hT⟩ := joined (fun v : ↥S ↦ finiteTarget v.val) Approximation.arch
    (fun _ _ hn ↦ adic_distinct (fun e ↦ hn (Subtype.ext e))) arch_distinct
    (fun v σ ↦ across v.val σ) (fun v ↦ avoids v.val u) V
    (fun v ↦ ⟨avoids_open _ _,avoids_nonempty _ hu⟩) hV
  refine ⟨t,?_,?_⟩
  · intro v hv
    rw [map_sub,map_pow]
    exact ht ⟨v,hv⟩
  intro σ
  have h : ‖(Approximation.arch σ).into t‖^2 < σ u := hT σ
  rw [arch_norm,sq_abs] at h
  rwa [map_sub,map_pow,sub_neg]

#print axioms simultaneous
end BUFM.PositiveBG.Specialization.Approx.Quadratic
end
