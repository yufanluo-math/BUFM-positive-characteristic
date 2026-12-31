import CoreBatch19239



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
open scoped Classical
open Finset Module Equiv Equiv.Perm
namespace BUFM.Capelli
variable {n : ℕ} {k E : Type*} [Field k] [CharZero k] [Ring E] [Algebra k E]


set_option linter.unusedSectionVars false
open Function
open Polynomial

def symbolWord (D : Action k E n) (c : k) (x y : Frame k n) (l : List (Fin n))
    (f : E →ₗ[k] k) :=
  (l.map fun i ↦ C (x i ⬝ᵥ y i) * X + C (f (cell D (c-i.val) (x i) (y i)))).prod

theorem symbol_high (D : Action k E n) (c : k) (x y : Frame k n) (l : List (Fin n))
    (f : E →ₗ[k] k) (h : f 1 = 1) (p : k[X])
    (hp : ∀ t, f ((l.map (fun i ↦ cell D (t+c-i.val) (x i) (y i))).prod) = p.eval t) :
    ∀ j : ℕ, l.length ≤ j + 1 → p.coeff j = (symbolWord D c x y l f).coeff j := by
  induction l generalizing p with
  | nil =>
    have he : p = 1 := Polynomial.funext (fun t ↦ by rw [←hp]; simp [h])
    simp [he,symbolWord]
  | cons i l ih =>
    let g := f.comp (LinearMap.mul k E (cell D (c-i.val) (x i) (y i)))
    obtain ⟨a,ha,ba,ea⟩ := list_polynomial D c x y l f
    obtain ⟨b,hb,bb,eb⟩ := list_polynomial D c x y l g
    have he : p = C (x i ⬝ᵥ y i) * (X * a) + b := by
      apply Polynomial.funext
      intro t
      rw [← hp, List.map_cons,List.prod_cons,cell_add,eval_add,eval_mul,eval_C,eval_mul,
        eval_X,← ha t,← hb t,mul_assoc]
      rfl
    intro j hj
    replace hj : l.length ≤ j := by simpa using hj
    have hb' : b.coeff j = f (cell D (c-i.val) (x i) (y i)) * a.coeff j := by
      rcases hj.eq_or_lt with hj|hj
      · subst j
        rw [ea,eb,h,mul_one,mul_comm]
        simp [g]
      · rw [ba _ hj,bb _ hj,mul_zero]
    have hx : (X * a).coeff j = (X * symbolWord D c x y l f).coeff j := by
      cases j with
      | zero => simp
      | succ j => rw [coeff_X_mul,coeff_X_mul, ih a ha j hj]
    rw [he,symbolWord,List.map_cons,List.prod_cons,add_mul,mul_assoc,coeff_add,coeff_add,
      coeff_C_mul,coeff_C_mul,coeff_C_mul,hb',hx,ih a ha j (by omega)]
    rfl

set_option linter.unusedSectionVars false
open Function
open Polynomial

def symbolMatrix (D : Action k E n) (c : k) (f : E →ₗ[k] k) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun j i ↦ - f (cell D (c-i.val) (standard k n i) (standard k n j))

theorem symbol_product (D : Action k E n) (c : k) (f : E →ₗ[k] k) (σ : Perm (Fin n)) :
    symbolWord D c (standard k n) (standard k n ∘ σ) (List.finRange n) f =
      ∏ i, (symbolMatrix D c f).charmatrix (σ i) i := by
  rw [symbolWord,← List.ofFn_eq_map,List.prod_ofFn]
  refine Finset.prod_congr rfl (fun i _ ↦ ?_)
  rw [Function.comp_apply,standard_pair,Matrix.charmatrix_apply,Matrix.diagonal_apply,Matrix.one_apply,
    symbolMatrix,Matrix.of_apply,map_neg,sub_neg_eq_add]
  split <;> simp

theorem symbol_control (D : Action k E n) (c : k) (f : E →ₗ[k] k) (h : f 1 = 1)
    (p : k[X]) (hp : ∀ t, f (operator D (t+c)) = p.eval t) :
    p.coeff (n-1) = (symbolMatrix D c f).charpoly.coeff (n-1) := by
  choose a ha ba ea using (fun σ : Perm (Fin n) ↦
    list_polynomial D c (standard k n) (standard k n ∘ σ) (List.finRange n) f)
  have he : p = ∑ σ, C ((sign σ : ℤ):k) * a σ := by
    apply Polynomial.funext
    intro t
    rw [←hp,operator,quantity,map_sum,eval_finset_sum]
    refine sum_congr rfl (fun σ _ ↦ ?_)
    rw [Units.smul_def,←Int.cast_smul_eq_zsmul k,map_smul,eval_mul,eval_C,←ha σ,smul_eq_mul]
    rfl
  rw [he,Matrix.charpoly,Matrix.det_apply',finset_sum_coeff,finset_sum_coeff]
  refine sum_congr rfl (fun σ _ ↦ ?_)
  have hx := symbol_high D c (standard k n) (standard k n ∘ σ) (List.finRange n) f h (a σ)
    (ha σ) (n-1) (by rw [List.length_finRange]; omega)
  rw [← map_intCast (C : k →+* k[X]),coeff_C_mul,coeff_C_mul,hx,symbol_product]

set_option linter.unusedSectionVars false
open Function
open Polynomial

theorem sum_shift (k : Type*) [Field k] [CharZero k] (n : ℕ) :
    ∑ i : Fin n, (((n:k)-1)/2 - i.val) = 0 := by
  let w : Fin n → k := fun i ↦ ((n:k)-1)/2 - i.val
  have he : ∀ i : Fin n, w (Fin.revPerm i) = -w i := by
    intro i
    have hi : (((Fin.rev i).val:k) + (i.val:k) + 1) = n := by
      exact_mod_cast (show (Fin.rev i).val + i.val + 1 = n by simp [Fin.rev]; omega)
    dsimp only [w,Fin.revPerm_apply]
    linear_combination -hi
  have ht := Equiv.sum_comp Fin.revPerm w
  simp only [he,sum_neg_distrib] at ht
  change (∑ i, w i) = 0
  linear_combination -ht/2

theorem symbol_trace (D : Action k E n)
    (ht : ∑ i, D (standard k n i) (standard k n i) = 0)
    (f : E →ₗ[k] k) (h : f 1 = 1) :
    (symbolMatrix D (((n:k)-1)/2) f).trace = 0 := by
  simp only [Matrix.trace,Matrix.diag_apply,symbolMatrix,Matrix.of_apply,cell_apply,
    entry,standard_pair,Matrix.one_apply_eq,one_smul,map_sub,map_smul,h,smul_eq_mul,mul_one,one_mul,
    sum_neg_distrib,sum_sub_distrib,←map_sum,ht,map_zero,sub_zero]
  rw [←sum_sub_distrib,sum_shift,neg_zero]

theorem trace_free [NeZero n] (D : Action k E n)
    (ht : ∑ i, D (standard k n i) (standard k n i) = 0)
    (f : E →ₗ[k] k) (h : f 1 = 1) (p : k[X])
    (hp : ∀ t, f (operator D (t+((n:k)-1)/2)) = p.eval t) :
    p.coeff (n-1) = 0 := by
  have he := symbol_trace D ht f h
  rw [Matrix.trace_eq_neg_charpoly_coeff,Fintype.card_fin,neg_eq_zero] at he
  rw [symbol_control _ _ _ h p hp,he]

set_option linter.unusedSectionVars false
open Function
namespace RankOne

theorem sum_standard_outer (k : Type*) [Field k] (n : ℕ) :
    ∑ i, outer (standard k n i) (standard k n i) = (1 : Sq k n) := by
  ext i j
  rw [Matrix.sum_apply,Finset.sum_eq_single i]
  · simp [outer,standard,Matrix.vecMulVec_apply,Pi.single_apply,Matrix.one_apply,eq_comm]
  · intro b _ hb
    simp [outer,standard,Matrix.vecMulVec_apply,Pi.single_apply,Ne.symm hb]
  · simp

theorem sum_traceless (k : Type*) [Field k] [CharZero k] (n : ℕ) [NeZero n] :
    ∑ i, traceless (standard k n i) (standard k n i) = 0 := by
  have hn : (n:k) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [traceless,standard_pair,Matrix.one_apply_eq,sum_sub_distrib,sum_standard_outer,
    ← Finset.sum_smul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one_div,
    mul_inv_cancel₀ hn,one_smul,sub_self]

theorem sum_project {ι : Type*} [DecidableEq ι] [NeZero n]
    (D : (ι → Sq k n) →ₗ[k] E) (s : ι) :
    ∑ i, project D s (standard k n i) (standard k n i) = 0 := by
  simp only [project_apply,← map_sum]
  have he : (∑ i, Pi.single (f:=fun _ : ι ↦ Sq k n) s
      (traceless (standard k n i) (standard k n i))) = 0 := by
    funext t
    by_cases ht : t = s
    · subst t
      simp only [sum_apply,Pi.single_eq_same,sum_traceless,Pi.zero_apply]
    · simp only [sum_apply,Pi.single_eq_of_ne ht,sum_const_zero,Pi.zero_apply]
  rw [he, map_zero]

end RankOne





end BUFM.Capelli
end
