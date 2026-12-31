import CoreBatch10683
import CoreBatch10626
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

theorem joined {I J : Type u} [Fintype I] [Fintype J]
    (X : I → Target K) (Y : J → Target K)
    (hX : Pairwise fun i j ↦ (X i).separates (X j))
    (hY : Pairwise fun i j ↦ (Y i).separates (Y j))
    (h : ∀ i j, (X i).separates (Y j))
    (U : ∀ i, Set (X i).F) (V : ∀ j, Set (Y j).F)
    (hU : ∀ i, IsOpen (U i) ∧ (U i).Nonempty)
    (hV : ∀ j, IsOpen (V j) ∧ (V j).Nonempty) :
    ∃ t : K, (∀ i, (X i).into t ∈ U i) ∧ (∀ j, (Y j).into t ∈ V j) := by
  let Z := Sum.elim X Y
  let W : ∀ i, Set (Z i).F := Sum.rec U V
  have a : Independent (fun i ↦ (Z i).into) := by
    rintro (i|i) (j|j) e
    · exact hX (fun f ↦ e (congrArg Sum.inl f))
    · exact h i j
    · exact (h j i).symm
    · exact hY (fun f ↦ e (congrArg Sum.inr f))
  let P := fun i ↦ (fun x : Unit → (Z i).F ↦ x ()) ⁻¹' (W i)
  have hh (i) : IsOpen (W i) ∧ (W i).Nonempty := by
    rcases i with i|j
    · exact hU i
    exact hV j
  have ho (i) : IsOpen (P i) := (hh i).1.preimage (continuous_apply ())
  have he (i) : (P i).Nonempty := by
    obtain ⟨x,hx⟩ := (hh i).2
    exact ⟨fun _ ↦ x,hx⟩
  obtain ⟨t,ht⟩ := a.weak (fun i ↦ (Z i).dense) P ho he
  exact ⟨t (),fun i ↦ ht (.inl i),fun j ↦ ht (.inr j)⟩
#print axioms joined
end BUFM.PositiveBG.Specialization.Approx.Quadratic
end
