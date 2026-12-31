import CoreBatch18135



/-! # Coefficients of an integral minimal polynomial from its conjugates -/

open Polynomial
namespace PadicField
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra.IsAlgebraic ℚ_[p] K]

private theorem coeff_product (s : Multiset K) (hs : ∀ a ∈ s, nrm p K a ≤ 1) (n : ℕ) :
    nrm p K (((s.map fun a => X - C a).prod : K[X]).coeff n) ≤ 1 := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    cases n <;> simp [coeff_one]
  | @cons a s ih =>
    have ha := hs a (by simp)
    have ht := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub, coeff_C_mul]
    apply (nrm_sub_le_max _ _).trans
    refine max_le ?_ ?_
    · cases n with
      | zero => simp
      | succ k => rw [coeff_X_mul]; exact ht k
    · rw [nrm_mul]
      exact mul_le_one₀ ha (nrm_nonneg _) (ht n)

theorem nrm_le_coeff {x : K} (hx : nrm p K x ≤ 1) (i : ℕ) :
    ‖(minpoly ℚ_[p] x).coeff i‖ ≤ 1 := by
  let P := (minpoly ℚ_[p] x).map (algebraMap ℚ_[p] (A p))
  have hm : P.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
  have he := eq_prod_roots_of_monic_of_splits_id hm (IsAlgClosed.splits P)
  rw [←nrm_algebraMap (K:=A p), ← coeff_map]
  change nrm p (A p) (P.coeff i) ≤ 1
  rw [he]
  apply coeff_product
  intro a ha
  have hr : aeval a (minpoly ℚ_[p] (inc p K x)) = 0 := by
    rw [minpoly.algHom_eq _ (inc p K).injective, aeval_def, ←eval_map]
    exact (mem_roots hm.ne_zero).mp ha
  obtain ⟨g,hg⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic _) hr
  rw [←nrm_algEquiv g, hg, nrm_map]
  exact hx

end PadicField


