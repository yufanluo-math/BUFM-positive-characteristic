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

open Polynomial IntermediateField
variable {R : Type u} [Field R] [Algebra K R] {d : K}


structure Radical (d : K) (R : Type u) [Field R] [Algebra K R] where
  val : R
  sq : val^2 = algebraMap K R d
  proper : ¬ IsSquare d

namespace Radical
variable (z : Radical d R)

theorem nonbase (t : K) : algebraMap K R t ≠ z.val := by
  intro he
  apply z.proper
  exact (isSquare_iff_exists_sq _).mpr ⟨t,(algebraMap K R).injective
    (by rw [map_pow,he,z.sq])⟩

theorem nonzero : z.val ≠ 0 := fun he ↦ z.nonbase _ ((map_zero _).trans he.symm)

theorem free : LinearIndependent K ![z.val,1] := by
  rw [linearIndependent_fin2]
  refine ⟨one_ne_zero,fun a ↦ ?_⟩
  change a • (1:R) ≠ _
  rw [Algebra.smul_def,mul_one]
  exact z.nonbase a

theorem produce (hd : ¬ IsSquare d) :
    ∃ R : IntermediateField K (AlgebraicClosure K),
      finrank K R = 2 ∧ Nonempty (Radical d R) := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) d)
    (by decide : 0 < (2:ℕ))
  let R := K⟮x⟯
  let z : Radical d R := ⟨⟨x,mem_adjoin_simple_self K x⟩,Subtype.ext hx,hd⟩
  have hI : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  letI : FiniteDimensional K R := adjoin.finiteDimensional hI
  have hE : aeval x (X^2 - C d) = 0 := by rw [map_sub,map_pow,aeval_X,aeval_C,hx,sub_self]
  refine ⟨R,le_antisymm ?_ ?_,⟨z⟩⟩
  · rw [adjoin.finrank hI]
    exact (natDegree_le_natDegree (minpoly.min K x (monic_X_pow_sub_C d (by decide)) hE)).trans
      natDegree_X_pow_sub_C.le
  simpa only [Fintype.card_fin] using z.free.fintype_card_le_finrank

theorem expand [Algebra.IsQuadraticExtension K R] (x : R) :
    ∃ a b : K, x = algebraMap K R a + algebraMap K R b * z.val := by
  have he := z.free.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin,Algebra.IsQuadraticExtension.finrank_eq_two])
  rw [Matrix.range_cons_cons_empty] at he
  obtain ⟨b,a,h⟩ := Submodule.mem_span_pair.mp (show x ∈ Submodule.span K {z.val,1} from
    he.symm ▸ Submodule.mem_top)
  rw [Algebra.smul_def,Algebra.smul_def,mul_one,add_comm] at h
  exact ⟨a,b,h.symm⟩

#print axioms produce
#print axioms expand
end Radical
end BUFM.PositiveBG.Specialization.Approx.Quadratic
end
