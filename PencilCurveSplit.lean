import PencilCurveNorm

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
open Matrix Finset
variable [Algebra R S] {I : Type w} [Fintype I] [DecidableEq I]
  (b : Basis I R S) (u : R →+* k) (v : I → S →+* k)
  (hc : ∀ i z, v i (algebraMap R S z) = u z) (hv : Injective v)

def sheets := Matrix.of fun i j => v i (b j)

include hc in
theorem resolution (i : I) (a : S) : ∑ j, u (b.repr a j) * v i (b j) = v i a := by
  have h := congrArg (v i) (b.sum_repr a)
  simp only [map_sum,Algebra.smul_def,map_mul,hc] at h
  exact h

include hc hv in
theorem sheets_unit : IsUnit (sheets b v) := by
  rw [← linearIndependent_rows_iff_isUnit,Fintype.linearIndependent_iff]
  intro g hg
  have hi := (linearIndependent_monoidHom S k).comp (fun i => (v i).toMonoidHom)
    (fun i j h => hv (RingHom.ext (fun x => DFunLike.congr_fun h x)))
  apply Fintype.linearIndependent_iff.mp hi g
  ext y
  change (∑ i, g i • ((v i : S →+* k) : S → k)) y = 0
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul]
  have hy (i : I) : g i * v i y = ∑ j, u (b.repr y j) * (g i * v i (b j)) := by
    rw [←resolution b u v hc i y,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => mul_left_comm _ _ _)
  simp only [hy]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [←Finset.mul_sum]
  have ht := congrFun hg j
  rw [Finset.sum_apply] at ht
  exact mul_eq_zero_of_right _ ht


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
open Matrix Finset
variable [Algebra R S] {I : Type w} [Fintype I] [DecidableEq I]
  (b : Basis I R S) (u : R →+* k) (v : I → S →+* k)
  (hc : ∀ i z, v i (algebraMap R S z) = u z) (hv : Injective v)

include b hc hv in
theorem norm_prod (a : S) : u (Algebra.norm R a) = ∏ i, v i a := by
  have e : sheets b v * u.mapMatrix (Algebra.leftMulMatrix b a) =
      diagonal (fun i => v i a) * sheets b v := by
    ext i j
    rw [Matrix.mul_apply,Matrix.diagonal_mul,Algebra.leftMulMatrix_apply]
    simp only [sheets,Matrix.of_apply,RingHom.mapMatrix_apply,Matrix.map_apply,
      LinearMap.toMatrix_apply]
    rw [←map_mul,←resolution b u v hc i (a * b j)]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (sheets_unit b u v hc hv)
  have H := congrArg Matrix.det e
  rw [det_mul,det_mul,det_diagonal, mul_comm (∏ i, v i a)] at H
  rw [Algebra.norm_eq_matrix_det b,u.map_det]
  exact hu.mul_left_cancel H


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.norm_prod
