import CoreBatch00494
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Algebraic closedness of a complete nonarchimedean field with a dense algebraically closed subfield -/

set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Dense
open BUFM.PositiveBG.Specialization
open scoped Classical
open Filter Topology Polynomial
universe u v w
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] {E : Type v} [Field E] [IsAlgClosed E]
    {L : Type w} [NormedField L]

theorem lower (i : E →+* L) {x : L} {r : ℝ} (hr : 0 ≤ r) (h : ∀ y, r ≤ ‖x - i y‖)
    (P : Polynomial E) (hm : P.Monic) : r^P.natDegree ≤ ‖P.eval₂ i x‖ := by
  have s := IsAlgClosed.splits P
  have eq : P = (P.roots.map (fun a ↦ X - C a)).prod := by
    simpa only [hm.leadingCoeff,map_one,one_mul] using eq_prod_roots_of_splits_id s
  conv_rhs => rw [eq]
  rw [← splits_iff_card_roots.mp s]
  generalize P.roots = t
  induction t using Multiset.induction_on with
  | empty => simp
  | cons y t ih =>
      rw [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,eval₂_mul,
        eval₂_sub,eval₂_C,eval₂_X,norm_mul,pow_succ']
      exact mul_le_mul (h y) ih (pow_nonneg hr _) (norm_nonneg _)

theorem lower_sum (i : E →+* L) {x : L} {r : ℝ} (hr : 0 ≤ r) (h : ∀ y, r ≤ ‖x - i y‖)
    (n : ℕ) (a : ℕ → E) :
    r^n ≤ ‖x^n + ∑ j ∈ Finset.range n, i (a j) * x^j‖ := by
  let p := ∑ j ∈ Finset.range n, C (a j) * X^j
  have hd : p.degree < n := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_)
    intro j hj
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.mp hj)
  have hd' : (X^n + p).natDegree = n :=
    natDegree_eq_of_degree_eq_some ((degree_add_eq_left_of_degree_lt (hd.trans_eq (degree_X_pow _).symm)).trans (degree_X_pow _))
  have e := lower i hr h _ (monic_X_pow_add hd)
  rw [hd',eval₂_add,eval₂_pow,eval₂_X] at e
  unfold p at e
  simp only [eval₂_finset_sum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X] at e
  exact e

end BUFM.Motion.Dense
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Dense
open BUFM.PositiveBG.Specialization
open scoped Classical
open Filter Topology Polynomial
universe u v w
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] {E : Type v} [Field E] [IsAlgClosed E]
    {L : Type w} [NormedField L]

theorem no_gap (i : E →+* K) (hi : DenseRange i) (j : K →+* L) (hj : Continuous j)
    {x : L} {r : ℝ} (hr : 0 < r) (h : ∀ y, r ≤ ‖x - j y‖)
    (P : Polynomial K) (hm : P.Monic) (hx : P.eval₂ j x = 0) : False := by
  let n := P.natDegree
  have hd : DenseRange (Pi.map (fun _ : ℕ ↦ i)) := DenseRange.piMap (fun _ ↦ hi)
  have he (a : ℕ → K) : r^n ≤ ‖x^n + ∑ m ∈ Finset.range n, j (a m) * x^m‖ := by
    apply hd.induction_on (p:=fun a ↦ r^n ≤ ‖x^n + ∑ m ∈ Finset.range n, j (a m) * x^m‖) a
    · apply isClosed_le continuous_const
      exact (continuous_const.add (continuous_finset_sum _ (fun m _ ↦
        (hj.comp (continuous_apply m)).mul continuous_const))).norm
    intro f
    exact lower_sum (j.comp i) hr.le (fun y ↦ h (i y)) n f
  have hl := he P.coeff
  rw [eval₂_eq_sum_range,Finset.sum_range_succ,add_comm,show P.coeff P.natDegree = 1 from hm,
    map_one,one_mul] at hx
  rw [show n = P.natDegree from rfl,hx,norm_zero] at hl
  exact not_le_of_gt (pow_pos hr _) hl

theorem inside [CompleteSpace K] (i : E →+* K) (hi : DenseRange i)
    (j : K →+* L) (hj : Isometry j)
    (P : Polynomial K) (hm : P.Monic) {x : L} (hx : P.eval₂ j x = 0) :
    x ∈ Set.range j := by
  rw [← hj.isClosedEmbedding.isClosed_range.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro r hr
  by_contra h
  apply no_gap i hi j hj.continuous hr _ P hm hx
  intro y
  rw [← dist_eq_norm]
  exact le_of_not_gt (fun h' ↦ h ⟨_,⟨y,rfl⟩,h'⟩)

end BUFM.Motion.Dense
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Dense
open BUFM.PositiveBG.Specialization
open scoped Classical
open Filter Topology Polynomial
universe u v w
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] {E : Type v} [Field E] [IsAlgClosed E]
    {L : Type w} [NormedField L]

theorem algebraically_closed [IsUltrametricDist K] [CompleteSpace K] (i : E →+* K)
    (hi : DenseRange i) : IsAlgClosed K := by
  let L := AlgebraicClosure K
  let D : NormExtension.Compatible K L := Classical.choice NormExtension.Compatible.exists_ring
  letI := D.absolute.toNormedField
  let j := algebraMap K L
  have hj : Isometry j := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact D.isometry _
  apply IsAlgClosed.of_exists_root
  intro P hm hp
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (P.map j)
    (by rw [degree_map]; exact (degree_pos_of_irreducible hp).ne')
  change (P.map j).eval x = 0 at hx
  rw [eval_map] at hx
  obtain ⟨z,rfl⟩ := inside i hi j hj P hm hx
  rw [eval₂_at_apply] at hx
  exact ⟨z,j.injective (hx.trans (map_zero _).symm)⟩

end BUFM.Motion.Dense
end



#print axioms BUFM.Motion.Dense.algebraically_closed

