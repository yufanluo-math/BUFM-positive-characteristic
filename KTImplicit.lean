import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Jacquet.Transpose.Regular
open scoped Classical
open IsLocalRing Polynomial
universe u v w

variable {R : Type u} [CommRing R] [IsLocalRing R]

private theorem taylor_order_two (f : R[X]) (a d : R) :
    ∃ r : R, f.eval (d + a) = f.eval a + d * f.derivative.eval a + d^2 * r := by
  let h := taylor a f
  refine ⟨h.divX.divX.eval d,?_⟩
  have he : h = X * (X * h.divX.divX + C (h.coeff 1)) + C (h.coeff 0) := by
    rw [← show h.divX.coeff 0 = h.coeff 1 from coeff_divX, X_mul_divX_add, X_mul_divX_add]
  rw [← taylor_eval,show taylor a f = h from rfl]
  conv => lhs; rw [he]
  simp only [eval_add,eval_mul,eval_X,eval_C,show h.coeff 0 = f.eval a from taylor_coeff_zero _ _,
    show h.coeff 1 = f.derivative.eval a from taylor_coeff_one _ _]
  ring

private theorem update (f : R[X]) (x : R) (hu : IsUnit (f.derivative.eval x))
    {I : Ideal R} {m : ℕ} (hx : f.eval x ∈ I ^ (m+1)) :
    f.eval (-(f.eval x * Ring.inverse (f.derivative.eval x)) + x) ∈ I ^ (m + 2) := by
  let d := -(f.eval x * Ring.inverse (f.derivative.eval x))
  obtain ⟨r,h⟩ := taylor_order_two f x d
  have he : f.eval x + d * f.derivative.eval x = 0 := by
    rw [show d = _ from rfl,neg_mul,mul_assoc,Ring.inverse_mul_cancel _ hu,mul_one,add_neg_cancel]
  rw [h,he,zero_add]
  apply Ideal.mul_mem_right
  have hd : d ∈ I ^ (m+1) := (Ideal.neg_mem_iff _).mpr (Ideal.mul_mem_right _ _ hx)
  refine Ideal.pow_le_pow_right (show m + 2 ≤ 2 * (m + 1) by omega) ?_
  rw [pow_mul']
  exact Ideal.pow_mem_pow hd _

/-- The scaled determinant is not monic. We use completeness and Newton's
method directly, with a unit derivative at the residual root. -/
theorem implicit [IsAdicComplete (maximalIdeal R) R] (f : R[X]) (a : R)
    (h : f.eval a ∈ maximalIdeal R) (hu : IsUnit (f.derivative.eval a)) :
    ∃ z : R, f.eval z = 0 ∧ residue R z = residue R a := by
  let I := maximalIdeal R
  let step := fun x ↦ -(f.eval x * Ring.inverse (f.derivative.eval x))
  let z : ℕ → R := fun m ↦ Nat.recOn m a (fun _ x ↦ step x + x)
  have hz (m) : z (m+1) = step (z m) + z m := rfl
  have hb (m) : z m ≡ a [SMOD I] ∧ f.eval (z m) ∈ I ^ (m+1) := by
    induction m with
    | zero => exact ⟨SModEq.rfl,by rw [zero_add,pow_one]; exact h⟩
    | succ m ih =>
      rw [hz]
      constructor
      · apply SModEq.trans _ ih.1
        rw [SModEq.sub_mem,add_sub_cancel_right]
        exact (Ideal.neg_mem_iff _).mpr (Ideal.mul_mem_right _ _
          (Ideal.pow_le_self (by omega) ih.2))
      · apply update _ _ _ ih.2
        rw [← residue_ne_zero_iff_isUnit]
        have e : residue R (f.derivative.eval (z m)) = residue R (f.derivative.eval a) :=
          SModEq.def.mp (ih.1.eval _)
        rw [e,residue_ne_zero_iff_isUnit]
        exact hu
  have hc {m n : ℕ} (hmn : m ≤ n) : z m ≡ z n [SMOD (I ^ m • ⊤ : Ideal R)] := by
    rw [← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one]
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      refine ih.trans ?_
      symm
      rw [hz,SModEq.sub_mem,add_sub_cancel_right]
      exact (Ideal.neg_mem_iff _).mpr (Ideal.mul_mem_right _ _
        (Ideal.pow_le_pow_right (by omega : m ≤ k+1) (hb k).2))
  obtain ⟨x,hx⟩ := IsPrecomplete.prec' z hc
  have hxe (m) : x ≡ z m [SMOD I ^ m] := by
    specialize hx m
    rw [← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one] at hx
    exact hx.symm
  refine ⟨x,IsHausdorff.haus' (I:=I) _ ?_,?_⟩
  · intro m
    rw [← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one]
    exact ((hxe m).eval f).trans (SModEq.zero.mpr (Ideal.pow_le_pow_right (by omega : m ≤ m+1) (hb m).2))
  · have he := hxe 1
    rw [pow_one] at he
    exact SModEq.def.mp (he.trans (hb 1).1)

#print axioms implicit
end BUFM.Jacquet.Transpose.Regular
end
