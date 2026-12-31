import KTRadicalBasis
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

namespace Radical
variable (z : Radical d R)

variable [Algebra.IsQuadraticExtension K R]
theorem exists_nontrivial : ∃ s : R ≃ₐ[K] R, s ≠ 1 := by
  have h : 1 < Fintype.card (R ≃ₐ[K] R) := by
    rw [IsGalois.card_aut_eq_finrank,Algebra.IsQuadraticExtension.finrank_eq_two]
    decide
  haveI := Fintype.one_lt_card_iff_nontrivial.mp h
  exact exists_ne 1

theorem product (x : R) {s : R ≃ₐ[K] R} (hs : s ≠ 1) :
    algebraMap K R (Algebra.norm K x) = x * s x := by
  have he : (Finset.univ : Finset (R ≃ₐ[K] R)) = {1,s} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,IsGalois.card_aut_eq_finrank,Algebra.IsQuadraticExtension.finrank_eq_two,
      Finset.card_pair hs.symm]
  rw [Algebra.norm_eq_prod_automorphisms,he,Finset.prod_insert (by simp [hs.symm]),
    Finset.prod_singleton]; rfl

theorem norm_pair (a b : K) : Algebra.norm K (z.pair a b) = a^2 - d*b^2 := by
  obtain ⟨s,hs⟩ := exists_nontrivial (K:=K) (R:=R)
  apply (algebraMap K R).injective
  rw [product _ hs,pair,map_add,map_mul,s.commutes,s.commutes,z.acts hs,map_sub,
    map_mul,map_pow,map_pow,← z.sq]
  ring

include z in
theorem norm_equation {x : K} :
    (∃ y : R, Algebra.norm K y = x) ↔ ∃ a b : K, a^2-d*b^2=x := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨a,b,e⟩ := z.expand y
    exact ⟨a,b,by rw [e]; exact (z.norm_pair a b).symm⟩
  rintro ⟨a,b,rfl⟩
  exact ⟨z.pair a b,z.norm_pair a b⟩

#print axioms norm_equation
end Radical
end BUFM.PositiveBG.Specialization.Approx.Quadratic
end
