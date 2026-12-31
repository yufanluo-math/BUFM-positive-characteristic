import CoreBatch00711



/-! # The lower coefficients of the orbit polynomial of a uniformizer -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable [CompleteSpace C] (S : Sheet U W)

open Polynomial

def poly (U : OpenSubgroup G) (s : Finset G) : Polynomial C :=
  ∏ g ∈ s, (X - Polynomial.C (A.act g (A.pi U)))

def low (U : OpenSubgroup G) (s : Finset G) := A.poly U s - X ^ s.card

theorem low_coeff (U : OpenSubgroup G) (s : Finset G) (i : ℕ) :
    Deep (A.step U) ((A.low U s).coeff i) := by
  induction s using Finset.induction_on generalizing i with
  | empty =>
    simp only [low,poly,Finset.prod_empty,Finset.card_empty,pow_zero,sub_self,coeff_zero]
    exact Deep.zero _
  | @insert g s hg ih =>
    have eq : A.low U (insert g s) =
        X * A.low U s - Polynomial.C (A.act g (A.pi U)) * A.poly U s := by
      unfold low poly
      rw [Finset.prod_insert hg,Finset.card_insert_of_not_mem hg,pow_succ']
      ring
    rw [eq,coeff_sub,coeff_C_mul]
    apply Deep.sub
    · cases i with
      | zero => rw [coeff_X_mul_zero]; exact Deep.zero _
      | succ i => rw [coeff_X_mul];exact ih _
    have hc : Deep 0 ((A.poly U s).coeff i) := by
      have h := (ih i).mono (A.step_pos U).le
      rw [low,coeff_sub] at h
      have h' : Deep 0 ((X^s.card : Polynomial C).coeff i) := by
        rw [coeff_X_pow];split
        · simpa using Deep.self (1:C)
        · exact Deep.zero _
      simpa only [sub_add_cancel] using h.add h'
    have ht := (Deep.self (A.act g (A.pi U))).mul hc
    rw [A.eq_depth,add_zero] at ht;exact ht

theorem poly_fixed (hh : h ∈ W) :
    (A.poly U S.pts).map (A.act h).toRingHom = A.poly U S.pts := by
  rw [poly,Polynomial.map_prod]
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom,← A.comp]
  refine S.prod_translate hh (fun i ↦ (X - Polynomial.C (A.act i (A.pi U)))) ?_
  intro i j he
  dsimp only
  rw [A.same_act (A.pi_mem U) he]

theorem low_fixed (i : ℕ) : (A.low U S.pts).coeff i ∈ A.K W := by
  intro h hh
  change (A.act h).toRingHom ((A.low U S.pts).coeff i) = _
  rw [← Polynomial.coeff_map,low,Polynomial.map_sub,A.poly_fixed S hh,
    Polynomial.map_pow,Polynomial.map_X]

theorem low_deep (i : ℕ) : Deep (A.step W) ((A.low U S.pts).coeff i) := by
  by_cases h : (A.low U S.pts).coeff i = 0
  · rw [h];exact Deep.zero _
  exact (Deep.iff h).mpr (A.minimal (A.low_fixed S i) h
    ((A.step_pos U).trans_le ((A.low_coeff U S.pts i).le h)))

theorem low_zero :
    (A.low U S.pts).coeff 0 = ∏ g ∈ S.pts, - A.act g (A.pi U) := by
  rw [low,coeff_sub,coeff_X_pow,if_neg S.pos.ne,sub_zero,
    coeff_zero_eq_eval_zero,poly,Polynomial.eval_prod]
  simp only [eval_sub,eval_X,eval_C,zero_sub]

theorem low_parameter : (A.low U S.pts).coeff 0 ≠ 0 ∧
    depth ((A.low U S.pts).coeff 0) = A.step W := by
  have h : ∀ g ∈ S.pts, - A.act g (A.pi U) ≠ 0 :=
    fun g _ ↦ neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr (A.pi_ne _))
  rw [A.low_zero S]
  refine ⟨Finset.prod_ne_zero_iff.mpr h,?_⟩
  rw [depth_prod _ h,A.index S]
  simp [depth,step,A.norm]

theorem eval_poly (x : C) :
    (A.poly U S.pts).eval x = ∏ i ∈ S.pts, (x - A.act i (A.pi U)) := by
  rw [poly,Polynomial.eval_prod]
  simp only [eval_sub,eval_X,eval_C]

theorem eval_pi : (A.poly U S.pts).eval (A.pi U) = 0 := by
  rw [A.eval_poly S]
  obtain ⟨i,hi,he⟩ := S.hit 1 (one_mem W)
  exact Finset.prod_eq_zero hi (sub_eq_zero.mpr (A.fix (A.pi_mem U) (q1.mp he)).symm)

end BUFM.Sen.Action
end
