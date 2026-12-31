import KTRadicalAlgebra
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

variable [CharZero K] [Algebra.IsQuadraticExtension K R] {t u c : K}

theorem split_quadratic {d : K} (hd : d ≠ 0) (hs : IsSquare d) (x : K) :
    ∃ a b : K, a^2 - d*b^2 = x := by
  obtain ⟨z,rfl⟩ := (isSquare_iff_exists_sq _).mp hs
  have hz : z ≠ 0 := fun e ↦ hd (by rw [e]; simp)
  refine ⟨(x+1)/2,(x-1)/2/z,?_⟩
  field_simp; ring

theorem descend_representation (z : Radical (t^2-u) R) (hc : c ≠ 0)
    (he : ∃ a b : R, a^2 - algebraMap K R d * b^2 = -algebraMap K R c) :
    represents d c u := by
  obtain ⟨a,b,h⟩ := he
  obtain ⟨p,r,hp⟩ := z.expand a
  obtain ⟨q,s,hq⟩ := z.expand b
  rw [show a = z.pair p r from hp,show b = z.pair q s from hq,z.square,z.square,← z.base d,
    z.mul,z.sub,← map_neg,z.pair_base] at h
  apply ratio_representation (t:=t) (p:=p) (q:=q) (r:=r) (s:=s) hc
  · linear_combination h.1
  apply (mul_left_cancel₀ (two_ne_zero : (2:K) ≠ 0))
  linear_combination h.2

#print axioms descend_representation
end BUFM.PositiveBG.Specialization.Approx.Quadratic
end
