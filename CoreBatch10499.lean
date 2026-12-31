import BlkJet
import Mathlib.LinearAlgebra.Lagrange


-- BlkLeading
section


/-! # The leading coefficients of congruences -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
namespace Jet
open Matrix PowerSeries
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B C D : GL ι (PS k)} {H : Subgroup (GL ι k)}
    {n m : ℕ}

theorem leading {x y : PS k} (h : proj k n x = proj k n y) (z : PS k) :
    coeff k n ((x-y)*z) = (coeff k n x - coeff k n y) * zeroAt k z := by
  rw [← map_sub]
  rw [Ideal.Quotient.eq,layer,Ideal.mem_span_singleton] at h
  obtain ⟨p,hp⟩ := h
  rw [hp,mul_assoc,coeff_X_pow_mul',coeff_X_pow_mul',if_pos le_rfl,if_pos le_rfl,tsub_self,
    coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,map_mul]
  rfl

theorem sub_right (h : q n A = q n B) (C : GL ι (PS k)) :
    term n (A*C) - term n (B*C) = (term n A - term n B) * (red C).val := by
  ext i j
  rw [Matrix.sub_apply,term_ij,term_ij,Units.val_mul,Units.val_mul,← map_sub,
    ← Matrix.sub_apply,← Matrix.sub_mul,Matrix.mul_apply,map_sum,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  exact leading (congrArg (fun X ↦ X.val i l) h) _

theorem sub_left (h : q n A = q n B) (C : GL ι (PS k)) :
    term n (C*A) - term n (C*B) = (red C).val * (term n A - term n B) := by
  ext i j
  rw [Matrix.sub_apply,term_ij,term_ij,Units.val_mul,Units.val_mul,← map_sub,
    ← Matrix.sub_apply,← Matrix.mul_sub,Matrix.mul_apply,map_sum,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm,Matrix.sub_apply,leading (congrArg (fun X ↦ X.val l j) h),mul_comm]
  rfl

end Jet


end BUFM.SingleBlock.Direct
end

end


-- BlkCorrection
section


/-! # Scaling and conjugation of leading terms -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
namespace Jet
open Matrix PowerSeries
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B C D : GL ι (PS k)} {H : Subgroup (GL ι k)}
    {n m : ℕ}

theorem term_one (hn : 0 < n) : term n (1 : GL ι (PS k)) = 0 := by
  ext i j
  rw [term_ij,Units.val_one,Matrix.one_apply]
  split <;> simp [PowerSeries.coeff_one,hn.ne']

def scaled (c : k) : PS k →ₐ[k] PS k :=
  { rescale c with
    commutes' := by
      intro x
      apply PowerSeries.ext
      intro m
      change coeff k m (rescale c (PowerSeries.C k x)) = coeff k m (PowerSeries.C k x)
      rw [coeff_rescale,coeff_C]
      split <;> simp_all }

theorem scale_term (c : k) (A : GL ι (PS k)) (m : ℕ) :
    term m (gl (scaled c).toRingHom A) = c^m • term m A := by
  ext i j
  exact coeff_rescale _ _ _

theorem scale_q (c : k) (h : q n A = q n B) :
    q n (gl (scaled c).toRingHom A) = q n (gl (scaled c).toRingHom B) :=
  q_eq.mpr fun m hm ↦ by rw [scale_term,scale_term,q_eq.mp h m hm]

theorem term_mul (hn : 0 < n) (ha : q n A = 1) (hb : q n B = 1) :
    term n (A*B) = term n A + term n B := by
  have h := sub_right (ha.trans (map_one _).symm) B
  have e := red_eq hn (hb.trans (map_one _).symm)
  rw [map_one] at e
  rw [one_mul,e,Units.val_one,term_one hn,sub_zero,Matrix.mul_one] at h
  exact sub_eq_iff_eq_add.mp h

theorem near_conj (h : q n C = 1) (A : GL ι (PS k)) : q n (C*A*C⁻¹) = q n A := by
  rw [map_mul,map_mul,map_inv,h,one_mul,inv_one,mul_one]

theorem term_conj (hn : 0 < n) (h : q n C = 1) (A : GL ι (PS k)) :
    term n (C*A*C⁻¹) - term n A =
      term n C * (red A).val - (red A).val * term n C := by
  have hh : q n C = q n 1 := h.trans (map_one _).symm
  have he := red_eq hn hh
  have ha : q n (C*A) = q n (A*C) := by rw [map_mul,map_mul,h,one_mul,mul_one]
  have e := sub_right ha C⁻¹
  rw [mul_inv_cancel_right,map_inv,he,map_one,inv_one,Units.val_one,Matrix.mul_one] at e
  have hs := sub_right hh A
  have ht := sub_left hh A
  rw [one_mul,term_one hn,sub_zero] at hs
  rw [mul_one,term_one hn,sub_zero] at ht
  rw [e,← hs,← ht]
  abel

theorem term_by (P : GL ι (PS k)) (hn : 0 < n) (h : q n C = 1) :
    term n (P*C*P⁻¹) = (red P).val * term n C * (red P⁻¹).val := by
  have hh : q n C = q n 1 := h.trans (map_one _).symm
  have ha : q n (P*C) = q n P := by rw [map_mul,h,mul_one]
  have e := sub_right ha P⁻¹
  have hs := sub_left hh P
  rw [mul_one,term_one hn,sub_zero] at hs
  rwa [mul_inv_cancel,term_one hn,sub_zero,hs] at e

end Jet


end BUFM.SingleBlock.Direct
end

end


-- BlkRealized
section


/-! # Interpolation in a layer of the congruence filtration -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
namespace Jet
open Matrix PowerSeries
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B C D : GL ι (PS k)} {H : Subgroup (GL ι k)}
    {n m : ℕ}

variable {L M : Matrix ι ι k}

/-- A leading matrix of an arc based at the identity. -/
def Realized (H : Subgroup (GL ι k)) (n : ℕ) (L : Matrix ι ι k) : Prop :=
  ∃ P : GL ι (PS k), Over H P ∧ q n P = 1 ∧ term n P = L

theorem realize_zero (hn : 0 < n) : Realized H n 0 :=
  ⟨1,overOne H,map_one _,term_one hn⟩

theorem Realized.sum [IsAlgClosed k] (h : Realized H n L) (g : Realized H n M)
    (hH : hull H = H) (hn : 0 < n) : Realized H n (L + M) := by
  obtain ⟨P,hp,e,rfl⟩ := h
  obtain ⟨Q,hq,f,rfl⟩ := g
  exact ⟨P*Q,hp.mul hH hq,by rw [map_mul,e,f,one_mul],term_mul hn e f⟩

theorem Realized.smul [IsAlgClosed k] (h : Realized H n L) (hn : 0 < n) (a : k) :
    Realized H n (a • L) := by
  obtain ⟨P,hp,e,rfl⟩ := h
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq a hn
  have hh := scale_q c (show q n P = q n 1 by rw [e,map_one])
  rw [map_one,map_one] at hh
  exact ⟨_,hp.map (scaled c),hh,by rw [scale_term,hc]⟩

def ratio (a : ι → kˣ) (i j : ι) : k := (a i).val / (a j).val

theorem term_ratio (a : ι → kˣ) (M : Matrix ι ι k) (i j : ι) :
    ((dia a).val * M * ((dia a)⁻¹).val) i j = ratio a i j * M i j := by
  rw [← dia_inv,dia_val,dia_val,Matrix.mul_diagonal,diagonal_mul,ratio,
    Units.val_inv_eq_inv_val,div_eq_mul_inv]
  ring

theorem Realized.multiply [IsAlgClosed k] (h : Realized H n L)
    (hH : hull H = H) (hn : 0 < n) {a : ι → kˣ} (ha : dia a ∈ H) :
    Realized H n (Matrix.of fun i j ↦ ratio a i j * L i j) := by
  obtain ⟨P,hp,e,rfl⟩ := h
  let A := base (PS k) (dia a)
  have hA := overBase (PS k) ha
  refine ⟨A*P*A⁻¹,(hA.mul hH hp).mul hH (hA.inv hH),?_,?_⟩
  · rw [map_mul,map_mul,e,mul_one,map_inv,mul_inv_cancel]
  · rw [term_by A hn e,map_inv]
    unfold A
    rw [red_base]
    exact Matrix.ext fun i j ↦ term_ratio a _ i j

end Jet


end BUFM.SingleBlock.Direct
end

end


-- BlkInterpolate
section



/-! # Arbitrary functions of the adjoint eigenvalues -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
namespace Jet
open Matrix PowerSeries
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B C D : GL ι (PS k)} {H : Subgroup (GL ι k)}
    {n m : ℕ}

variable [IsAlgClosed k] {a : ι → kˣ} {L : Matrix ι ι k}

theorem Realized.poly (h : Realized H n L)
    (hH : hull H = H) (hn : 0 < n) (ha : dia a ∈ H) (p : Polynomial k) :
    Realized H n (Matrix.of fun i j ↦ p.eval (ratio a i j) * L i j) := by
  induction p using Polynomial.induction_on with
  | C x =>
    convert h.smul hn x using 1
    ext; simp
  | add p q i j =>
    convert i.sum j hH hn using 1
    ext; simp [add_mul]
  | monomial m z ih =>
    convert ih.multiply hH hn ha using 1
    ext; simp [pow_succ]; ring

theorem Realized.functions (h : Realized H n L)
    (hH : hull H = H) (hn : 0 < n) (ha : dia a ∈ H) (f : k → k) :
    Realized H n (Matrix.of fun i j ↦ f (ratio a i j) * L i j) := by
  let s := Finset.univ.image (fun ij : ι × ι ↦ ratio a ij.1 ij.2)
  let p := Lagrange.interpolate s id f
  convert h.poly hH hn ha p using 1
  ext i j
  have hm : ratio a i j ∈ s := Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
  have he : p.eval (ratio a i j) = f (ratio a i j) :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hm
  simp only [of_apply,he]

end Jet


end BUFM.SingleBlock.Direct
end

end


-- BlkDiag
section


/-! # Leading term of the commutator with the constant diagonal -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
namespace Jet
open Matrix PowerSeries
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B C D : GL ι (PS k)} {H : Subgroup (GL ι k)}
    {n m : ℕ}

def DiagTo (n : ℕ) (A : GL ι (PS k)) : Prop :=
  ∀ m < n, ∀ i j, i ≠ j → term m A i j = 0

variable {a : ι → kˣ}

abbrev fixed (a : ι → kˣ) := base (PS k) (dia a)

theorem onTerms (a : ι → kˣ) (A : GL ι (PS k)) (m : ℕ) (i j : ι) :
    term m (fixed a * A * (fixed a)⁻¹) i j = ratio a i j * term m A i j := by
  rw [term_ij,fixed,base,dia_gl,← dia_inv,Units.val_mul,Units.val_mul,
    dia_val,dia_val,Matrix.mul_diagonal,diagonal_mul]
  change coeff k m (PowerSeries.C k (a i).val * A.val i j *
    PowerSeries.C k (a j).inv) = _
  rw [coeff_mul_C,coeff_C_mul,term_ij,ratio]
  change _ * (↑((a j)⁻¹) : k) = _
  rw [Units.val_inv_eq_inv_val,div_eq_mul_inv]
  ring

theorem diag_q (h : DiagTo n A) (a : ι → kˣ) :
    q n (fixed a * A * (fixed a)⁻¹) = q n A := by
  refine q_eq.mpr fun m hm ↦ Matrix.ext fun i j ↦ ?_
  rw [onTerms]
  by_cases e : i = j
  · subst j
    rw [ratio,div_self (a i).ne_zero,one_mul]
  rw [h m hm i j e,mul_zero]

theorem firstBracket (hn : 0 < n) (h : DiagTo n A) (e : red A = dia a) (i j : ι) :
    term n ⁅fixed a,A⁆ i j =
      (ratio a i j - 1) * term n A i j / (a j).val := by
  have hh := sub_right (diag_q h a) A⁻¹
  rw [mul_inv_cancel,term_one hn,sub_zero,map_inv,e,← dia_inv,dia_val] at hh
  rw [commutatorElement_def,hh,Matrix.mul_diagonal,Matrix.sub_apply,onTerms]
  rw [Units.val_inv_eq_inv_val,div_eq_mul_inv]
  ring

theorem bracket_real [IsAlgClosed k] (hn : 0 < n) (h : DiagTo n A)
    (e : red A = dia a) (hH : hull H = H) (ha : dia a ∈ H) (hA : Over H A) :
    Realized H n (Matrix.of fun i j ↦ (ratio a i j - 1) * term n A i j / (a j).val) := by
  have hd := overBase (PS k) ha
  refine ⟨⁅fixed a,A⁆,?_,?_,Matrix.ext (firstBracket hn h e)⟩
  · rw [commutatorElement_def]
    exact ((hd.mul hH hA).mul hH (hd.inv hH)).mul hH (hA.inv hH)
  rw [commutatorElement_def,map_mul,diag_q h a,map_inv,mul_inv_cancel]

end Jet


end BUFM.SingleBlock.Direct
end

end


-- BlkImprove
section


/-! # Diagonalization one order further -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
namespace Jet
open Matrix PowerSeries
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B C D : GL ι (PS k)} {H : Subgroup (GL ι k)}
    {n m : ℕ}

variable {a : ι → kˣ}

theorem solveScalar (x y t : k) (hy : y ≠ 0) (h : x ≠ y) :
    ((x / y - 1)^2)⁻¹ * ((x / y - 1) * t / y) * y -
      x * (((x / y - 1)^2)⁻¹ * ((x / y - 1) * t / y)) = -t := by
  rw [show x / y - 1 = (x - y)/y by rw [sub_div,div_self hy]]
  have he := sub_ne_zero.mpr h
  field_simp
  <;> ring

theorem improve [IsAlgClosed k] (hn : 0 < n) (h : DiagTo n A)
    (e : red A = dia a) (hH : hull H = H) (ha : dia a ∈ H) (hA : Over H A)
    (sep : Injective a) :
    ∃ P : GL ι (PS k), Over H P ∧ q n P = 1 ∧ DiagTo (n+1) (P*A*P⁻¹) := by
  obtain ⟨P,hp,hq,t⟩ := (bracket_real hn h e hH ha hA).functions hH hn ha
    (fun u ↦ ((u-1)^2)⁻¹)
  refine ⟨P,hp,hq,?_⟩
  intro m hm i j hij
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hh|hh
  · rw [q_eq.mp (near_conj hq A) _ hh]
    exact h _ hh _ _ hij
  subst m
  have u := congrArg (fun M : Matrix ι ι k ↦ M i j) (term_conj hn hq A)
  dsimp only at u
  rw [Matrix.sub_apply,Matrix.sub_apply,e,dia_val,Matrix.mul_diagonal,diagonal_mul,t] at u
  have hxy : (a i).val ≠ (a j).val := fun e ↦ hij (sep (Units.ext e))
  simp only [Matrix.of_apply,ratio] at u
  rw [solveScalar _ _ _ (a j).ne_zero hxy] at u
  rw [sub_eq_iff_eq_add.mp u,neg_add_cancel]

end Jet


end BUFM.SingleBlock.Direct
end

end


-- BlkStages
section


/-! # A compatible system of conjugators -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
namespace Jet
open Matrix PowerSeries
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B C D : GL ι (PS k)} {H : Subgroup (GL ι k)}
    {n m : ℕ}

variable {a : ι → kˣ}

def Stage (H : Subgroup (GL ι k)) (A : GL ι (PS k)) (n : ℕ) (P : GL ι (PS k)) : Prop :=
  Over H P ∧ red P = 1 ∧ DiagTo (n+1) (P*A*P⁻¹)

theorem initial (H : Subgroup (GL ι k)) (e : red A = dia a) : Stage H A 0 1 := by
  refine ⟨overOne _,map_one _,?_⟩
  intro m hm i j hij
  rw [one_mul,inv_one,mul_one,show m = 0 by omega,term_zero,e,dia_val,diagonal_apply_ne _ hij]

theorem stage_step [IsAlgClosed k] (e : red A = dia a) (hH : hull H = H)
    (ha : dia a ∈ H) (hA : Over H A) (sep : Injective a)
    (n : ℕ) (P : {P // Stage H A n P}) :
    ∃ Q : {P // Stage H A (n+1) P}, q (n+1) Q.val = q (n+1) P.val := by
  obtain ⟨P,hp,hp₀,hp'⟩ := P
  have ho : Over H (P*A*P⁻¹) := (hp.mul hH hA).mul hH (hp.inv hH)
  have hi : red (P*A*P⁻¹) = dia a := by rw [map_mul,map_mul,map_inv,hp₀,one_mul,inv_one,mul_one,e]
  obtain ⟨C,hc,he,hD⟩ := improve (Nat.succ_pos n) hp' hi hH ha ho sep
  have e' : red C = 1 :=
    (red_eq (Nat.succ_pos n) (he.trans (map_one _).symm)).trans (map_one _)
  have hx : Stage H A (n+1) (C*P) := by
    refine ⟨hc.mul hH hp,by rw [map_mul,e',hp₀,one_mul],?_⟩
    simpa only [_root_.mul_inv_rev,mul_assoc] using hD
  exact ⟨⟨_,hx⟩,show q (n+1) (C*P) = q (n+1) P by rw [map_mul,he,one_mul]⟩

theorem stages [IsAlgClosed k] (e : red A = dia a) (hH : hull H = H)
    (ha : dia a ∈ H) (hA : Over H A) (sep : Injective a) :
    ∃ P : ℕ → GL ι (PS k), (∀ n, Stage H A n (P n)) ∧
      ∀ n, q (n+1) (P (n+1)) = q (n+1) (P n) := by
  let s := stage_step e hH ha hA sep
  let P : ∀ n, {Q // Stage H A n Q} :=
    Nat.rec (motive:=fun n ↦ {Q // Stage H A n Q}) ⟨1,initial H e⟩
      (fun n Y ↦ (s n Y).choose)
  exact ⟨fun n ↦ (P n).val,fun n ↦ (P n).property, fun n ↦ (s n (P n)).choose_spec⟩

end Jet


end BUFM.SingleBlock.Direct
end

end


-- BlkComplete
section


/-! # Completion of a compatible matrix system -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
namespace Jet
open Matrix PowerSeries
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B C D : GL ι (PS k)} {H : Subgroup (GL ι k)}
    {n m : ℕ}

variable {P : ℕ → GL ι (PS k)}

def Compatible (P : ℕ → GL ι (PS k)) : Prop :=
  ∀ n, q (n+1) (P (n+1)) = q (n+1) (P n)

theorem Compatible.inverse (h : Compatible P) : Compatible (fun n ↦ (P n)⁻¹) := by
  intro n
  rw [map_inv,map_inv,h n]

theorem Compatible.stable (h : Compatible P) (e : m ≤ n) :
    term m (P n) = term m (P m) := by
  induction n, e using Nat.le_induction with
  | base => rfl
  | succ n e ih => exact (q_eq.mp (h _) m (Nat.lt_succ_of_le e)).trans ih

def full (P : ℕ → GL ι (PS k)) : Matrix ι ι (PS k) :=
  Matrix.of fun i j ↦ PowerSeries.mk fun n ↦ term n (P n) i j

theorem Compatible.project (h : Compatible P) (n : ℕ) :
    (proj k (n+1)).mapMatrix (full P) = (q (n+1) (P n)).val := by
  ext i j
  apply proj_eq.mpr
  intro m hm
  change coeff k m (PowerSeries.mk fun n ↦ term n (P n) i j) = coeff k m ((P n).val i j)
  rw [coeff_mk,← h.stable (Nat.le_of_lt_succ hm)]
  rfl

theorem coeff_ext {f g : PS k} (h : ∀ n, proj k (n+1) f = proj k (n+1) g) :
    f = g := by
  ext n
  exact proj_eq.mp (h n) n (Nat.lt_succ_self _)

theorem matrix_ext {X Y : Matrix ι ι (PS k)}
    (h : ∀ n, (proj k (n+1)).mapMatrix X = (proj k (n+1)).mapMatrix Y) : X = Y :=
  Matrix.ext fun i j ↦ coeff_ext (fun n ↦ congrArg (fun M ↦ M i j) (h n))

def Compatible.limit (h : Compatible P) : GL ι (PS k) :=
  ⟨full P, full (fun n ↦ (P n)⁻¹),by
    apply matrix_ext
    intro n
    rw [map_mul,map_one,h.project,h.inverse.project,map_inv]
    exact Units.val_inv _,by
    apply matrix_ext
    intro n
    rw [map_mul,map_one,h.project,h.inverse.project,map_inv]
    exact Units.inv_val _⟩

theorem Compatible.limit_eq (h : Compatible P) (n : ℕ) :
    q (n+1) h.limit = q (n+1) (P n) := Units.ext (h.project n)

theorem Compatible.limit_over (h : Compatible P) (ho : ∀ n, Over H (P n)) :
    Over H h.limit := by
  intro p hp
  apply coeff_ext
  intro n
  let f := Ideal.Quotient.mkₐ k (layer k (n+1))
  have he : gl f.toRingHom h.limit = gl f.toRingHom (P n) := h.limit_eq n
  change f (evalGL _ p) = f 0
  rw [comp_eval,he,← comp_eval,ho n p hp]

end Jet


end BUFM.SingleBlock.Direct
end

end


-- BlkDiagonalize
section


/-! # Diagonalizing an arc by an element of its own matrix group -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
namespace Jet
open Matrix PowerSeries
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {A B C D : GL ι (PS k)} {H : Subgroup (GL ι k)}
    {n m : ℕ}

def RegularDiag {R : Type u} [CommRing R] (P : GL ι R) : Prop :=
  (∀ i j, i ≠ j → P.val i j = 0) ∧ Injective (fun i ↦ P.val i i)

/-- A congruence-to-identity conjugator, including positive characteristics
dividing the dimension or the degrees of intermediate corrections. -/
theorem diagonalize [IsAlgClosed k] {a : ι → kˣ} (hH : hull H = H)
    (hA : Over H A) (e : red A = dia a) (sep : Injective a) :
    ∃ Q : GL ι (PS k), Over H Q ∧ red Q = 1 ∧ RegularDiag (Q*A*Q⁻¹) := by
  have ha : dia a ∈ H := e ▸ (le_of_eq hH) (hA.point (zeroAt k))
  obtain ⟨P,hP,h⟩ := stages e hH ha hA sep
  change Compatible P at h
  have he := (q_one.mp (h.limit_eq 0)).trans (hP 0).2.1
  refine ⟨_,h.limit_over (fun n ↦ (hP n).1),he,fun i j hij ↦ ?_,?_⟩
  · apply PowerSeries.ext
    intro n
    have hn : q (n+1) (h.limit*A*h.limit⁻¹) = q (n+1) (P n*A*(P n)⁻¹) := by
      rw [map_mul,map_mul,map_inv,h.limit_eq,map_mul,map_mul,map_inv]
    rw [map_zero]
    change term n (h.limit*A*h.limit⁻¹) i j = 0
    rw [q_eq.mp hn n n.lt_succ_self]
    exact (hP n).2.2 n n.lt_succ_self i j hij
  · intro i j hh
    apply sep
    apply Units.ext
    have eq : red (h.limit*A*h.limit⁻¹) = dia a := by
      rw [map_mul,map_mul,map_inv,he,inv_one,mul_one,one_mul,e]
    have h' : (red (h.limit*A*h.limit⁻¹)).val i i =
        (red (h.limit*A*h.limit⁻¹)).val j j := congrArg (zeroAt k) hh
    rwa [eq,dia_val,diagonal_apply_eq,diagonal_apply_eq] at h'

end Jet


end BUFM.SingleBlock.Direct
end

end


-- BlkArc
section


/-! # A two-factor curve in a line stabilizer -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix MvPolynomial
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {F : Type u} [Field F] [Algebra k F] {U : Subalgebra k F}
    {H T : Subgroup (GL ι k)} {A B M P x y : GL ι k}
open Jet
variable {w : ι → ℤ} {i j : ι}

def arc (w : ι → ℤ) (A : GL ι k) (x y : Rˣ) : GL ι R :=
  ray w x * (base R A * ray w y * (base R A)⁻¹)

theorem arc_map (w : ι → ℤ) (A : GL ι k) (x y : Rˣ) (f : R →ₐ[k] S) :
    gl f.toRingHom (arc w A x y) =
      arc w A (Units.map f.toMonoidHom x) (Units.map f.toMonoidHom y) := by
  simp only [arc,map_mul,map_inv,gl_base,ray_gl]
 

theorem fixedLine (hH : hull H = H) (j : ι) :
    hull (H ⊓ line k j) = H ⊓ line k j := by
  refine le_antisymm (le_inf ?_ ?_) (le_hull _)
  · exact (hull_mono inf_le_left).trans (le_of_eq hH)
  · exact (hull_mono inf_le_right).trans (le_of_eq (par_closed k (code j)))

theorem ray_fixes (w : ι → ℤ) (x : kˣ) (j : ι) : Carries (ray w x) j j :=
  fun _ h ↦ diagonal_apply_ne _ h

theorem conjSeries [IsAlgClosed k]
    (h : Supported H w) (ha : A ∈ H) (hc : Carries A i j) (z : (PS k)ˣ) :
    Over (H ⊓ line k j) (base (PS k) A * ray w z * (base (PS k) A)⁻¹) := by
  apply Over.of_map (IsScalarTower.toAlgHom k (PS k) (FF k)) (IsFractionRing.injective _ _)
  rw [map_mul,map_mul,map_inv,gl_base,ray_gl]
  refine extendWord (H:=H ⊓ line k j) (F:=FF k)
    (Units.map (emb k).toMonoidHom z)
    (fun R _ _ (u : Rˣ) ↦ base R A * ray w u * (base R A)⁻¹) ?_ ?_
  · intro R S _ _ _ _ f x
    rw [map_mul,map_mul,ray_gl,map_inv,gl_base]
  · intro x
    have he : base k A = A := by apply Units.ext; ext; rfl
    change base k A * ray w x * (base k A)⁻¹ ∈ H ⊓ line k j
    rw [he]
    exact ⟨H.mul_mem (H.mul_mem ha (h x)) (H.inv_mem ha),
      (inLine j).mpr ((hc.mul (ray_fixes w x i)).mul hc.inv)⟩

theorem arc_over [IsAlgClosed k] (hH : hull H = H)
    (h : Supported H w) (ha : A ∈ H) (hc : Carries A i j) (x y : (PS k)ˣ) :
    Over (H ⊓ line k j) (arc w A x y) := by
  have h' : Supported (H ⊓ line k j) w :=
    fun z ↦ ⟨h z,(inLine j).mpr (ray_fixes _ _ _)⟩
  exact (h'.overSeries x).mul (fixedLine hH j) (conjSeries h ha hc y)


end BUFM.SingleBlock.Direct
end

end


-- BlkParameter
section


/-! # Opposite parametrizations of one affine line -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix MvPolynomial
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {F : Type u} [Field F] [Algebra k F] {U : Subalgebra k F}
    {H T : Subgroup (GL ι k)} {A B M P x y : GL ι k}
open Jet
variable {w : ι → ℤ} {i j : ι}

theorem trans_X : Transcendental k (PowerSeries.X : PS k) := by
  have e : Polynomial.aeval (R:=k) (PowerSeries.X : PS k) =
      Polynomial.coeToPowerSeries.algHom k := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X,Polynomial.coeToPowerSeries.algHom_apply,Polynomial.coe_X,
      PowerSeries.map_X]
  rw [transcendental_iff_injective,e]
  intro p q h
  rw [Polynomial.coeToPowerSeries.algHom_apply,Polynomial.coeToPowerSeries.algHom_apply] at h
  exact Polynomial.coe_injective k (PowerSeries.map_injective _ (fun _ _ h ↦ h) h)

theorem trans_one_X : Transcendental k (1 - PowerSeries.X : PS k) := by
  intro h
  apply trans_X (k:=k)
  have h1 : IsAlgebraic k (1 : PS k) := isAlgebraic_one
  simpa only [sub_sub_cancel] using h1.sub h

def join (s t : kˣ) (r : R) := algebraMap k R s.val +
  (algebraMap k R t.val - algebraMap k R s.val) * r

theorem join_map (s t : kˣ) (r : R) (φ : R →ₐ[k] S) :
    φ (join s t r) = join s t (φ r) := by
  simp only [join,map_add,map_mul,map_sub,φ.commutes]

theorem join_flip (s t : kˣ) (r : R) : join s t (1-r) = join t s r := by
  unfold join
  ring

theorem join_zero (s t : kˣ) :
    zeroAt k (join s t PowerSeries.X) = s.val := by
  rw [join_map,zeroAt_X,join,mul_zero,add_zero]
  rfl

theorem join_unit (s t : kˣ) :
    ∃ x : (PS k)ˣ, x.val = join s t PowerSeries.X ∧ Units.map (zeroAt k).toMonoidHom x = s := by
  have h : IsUnit (join s t (PowerSeries.X : PS k)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr
      (show IsUnit (zeroAt k (join s t PowerSeries.X)) by rw [join_zero];exact s.isUnit)
  obtain ⟨x,hx⟩ := h
  refine ⟨x,hx,Units.ext ?_⟩
  change zeroAt k x.val = s.val
  rw [hx,join_zero]

theorem arc_jet [IsAlgClosed k] (hH : hull H = H) (h : Supported H w)
    (ha : A ∈ H) (hc : Carries A i j) (s : kˣ) (sep : Injective fun i ↦ s ^ w i) :
    ∃ (x y : (PS k)ˣ) (Q : GL ι (PS k)),
      x.val = join s 1 PowerSeries.X ∧ y.val = join 1 s PowerSeries.X ∧
      Over (H ⊓ line k j) Q ∧ RegularDiag (Q * arc w A x y * Q⁻¹) := by
  obtain ⟨x,hx,ex⟩ := join_unit s 1
  obtain ⟨y,hy,ey⟩ := join_unit 1 s
  have he : red (arc w A x y) = dia (fun i ↦ s ^ w i) := by
    unfold red
    rw [arc_map,ex,ey,arc,ray_one,mul_one,mul_inv_cancel,mul_one]
    rfl
  obtain ⟨Q,hQ,_,he'⟩ := Jet.diagonalize (fixedLine hH j) (arc_over hH h ha hc x y) he sep
  exact ⟨x,y,Q,hx,hy,hQ,he'⟩


end BUFM.SingleBlock.Direct
end

end


-- BlkSpecialize
section


/-! # Spreading out a regular diagonal conjugate -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix MvPolynomial
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {F : Type u} [Field F] [Algebra k F] {U : Subalgebra k F}
    {H T : Subgroup (GL ι k)} {A B M P x y : GL ι k}
open Jet
variable {w : ι → ℤ} {i j : ι}

theorem regular_map {D : GL ι R} (f : R →+* S) (hf : Injective f) (hd : RegularDiag D) :
    RegularDiag (gl f D) := by
  constructor
  · intro i j h
    change f (D.val i j) = 0
    rw [hd.1 i j h,map_zero]
  · intro i j h
    exact hd.2 (hf h)

def reciprocals (D : GL ι F) : Set F :=
  Set.range fun ij : ι × ι ↦ (D.val ij.1 ij.1 - D.val ij.2 ij.2)⁻¹

theorem reg_point {D : GL ι F} {Q : GL ι U} (hd : RegularDiag D) (h : reciprocals D ⊆ U)
    (e : gl U.val.toRingHom Q = D) (φ : U →ₐ[k] k) : RegularDiag (gl φ.toRingHom Q) := by
  have he (i j : ι) : U.val (Q.val i j) = D.val i j :=
    congrArg (fun X : GL ι F ↦ X.val i j) e
  constructor
  · intro i j hij
    have ha : Q.val i j = 0 := Subtype.ext ((he i j).trans (hd.1 i j hij))
    exact (congrArg φ ha).trans (map_zero φ)
  · intro i j hij
    by_contra hne
    have hz : D.val i i - D.val j j ≠ 0 := sub_ne_zero.mpr (mt (@hd.2 i j) hne)
    let y : U := ⟨(D.val i i - D.val j j)⁻¹,h ⟨(i,j),rfl⟩⟩
    have hy : (Q.val i i - Q.val j j) * y = 1 := by
      apply Subtype.ext
      change U.val (_*_) = U.val 1
      rw [map_mul,map_sub,he,he,map_one]
      exact mul_inv_cancel₀ hz
    have ht := congrArg φ hy
    change φ (Q.val i i) = φ (Q.val j j) at hij
    rw [map_mul,map_sub,hij,sub_self,zero_mul,map_one] at ht
    exact zero_ne_one ht

def Good (H : Subgroup (GL ι k)) (w : ι → ℤ) (A : GL ι k) (s : kˣ) (r : k) : Prop :=
  ∃ (x y : kˣ) (Q : GL ι k), x.val = join s 1 r ∧ y.val = join 1 s r ∧
    Q ∈ H ∧ RegularDiag (Q * arc w A x y * Q⁻¹)

def Generic (p : k → Prop) : Prop :=
  ∃ U : Subalgebra k (FF k), Algebra.FiniteType k U ∧
    ∃ r : U, Transcendental k r ∧ ∀ φ : U →ₐ[k] k, p (φ r)

theorem Generic.pair [IsAlgClosed k] {p q : k → Prop} (hp : Generic p) (hq : Generic q) :
    ∃ t, p t ∧ q (1-t) := by
  obtain ⟨B,hB,b,hb,e⟩ := hp
  obtain ⟨C,hC,c,hc,f⟩ := hq
  have hd : Transcendental k (1-c) := by
    intro a
    apply hc
    have a1 : IsAlgebraic k (1 : C) := isAlgebraic_one
    simpa only [sub_sub_cancel] using a1.sub a
  obtain ⟨φ,ψ,u⟩ := commonDomain _ _ (transcendental_iff_injective.mp hb)
    (transcendental_iff_injective.mp hd)
  specialize u Polynomial.X
  rw [Polynomial.aeval_X,Polynomial.aeval_X,map_sub,map_one] at u
  exact ⟨φ b,e φ,by rw [u,sub_sub_cancel];exact f ψ⟩


end BUFM.SingleBlock.Direct
end

end


-- BlkSpread
section


/-! # A finite-type model for all matrix entries and all separation inequalities -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix MvPolynomial
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {F : Type u} [Field F] [Algebra k F] {U : Subalgebra k F}
    {H T : Subgroup (GL ι k)} {A B M P x y : GL ι k}
open Jet
variable {w : ι → ℤ} {i j : ι}

theorem spread {s : kˣ} {t : FF k}
    {x y : (FF k)ˣ} {Q : GL ι (FF k)} (hH : hull H = H)
    (ht : Transcendental k t)
    (hx : x.val = join s 1 t) (hy : y.val = join 1 s t)
    (hQ : Over H Q) (hd : RegularDiag (Q * arc w A x y * Q⁻¹)) :
    Generic (Good H w A s) := by
  let D := Q * arc w A x y * Q⁻¹
  have hr : (reciprocals D).Finite := Set.finite_range _
  obtain ⟨U,hU,g⟩ := finiteModel k ((((((finEntries Q).union hr).insert t).insert
    x.val).insert x.inv).insert y.val |>.insert y.inv)
  let r : U := ⟨t,g (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
  obtain ⟨u,eu⟩ := liftUnit (U:=U) x (g (.inr (.inr (.inr (.inl rfl)))))
    (g (.inr (.inr (.inl rfl))))
  obtain ⟨v,ev⟩ := liftUnit (U:=U) y (g (.inr (.inl rfl))) (g (.inl rfl))
  have g' : entries Q ∪ reciprocals D ⊆ U := fun z hz ↦
    g (.inr (.inr (.inr (.inr (.inr hz)))))
  obtain ⟨P,eP⟩ := liftMatrix (U:=U) (A:=Q) (Set.subset_union_left.trans g')
  have et : Transcendental k r := fun h ↦ ht (IsAlgebraic.algHom U.val h)
  refine ⟨U,hU,r,et,fun φ ↦ ⟨Units.map φ.toMonoidHom u,Units.map φ.toMonoidHom v,
    gl φ.toRingHom P,?_,?_,?_,?_⟩⟩
  · have a : u.val = join s 1 r := by
      apply Subtype.ext
      change U.val u.val = U.val (join s 1 r)
      rw [join_map]
      exact (congrArg Units.val eu).trans hx
    rw [← join_map,← a]
    rfl
  · have a : v.val = join 1 s r := by
      apply Subtype.ext
      change U.val v.val = U.val (join 1 s r)
      rw [join_map]
      exact (congrArg Units.val ev).trans hy
    rw [← join_map,← a]
    rfl
  · exact le_of_eq hH ((hQ.descend eP).point φ)
  · have e : gl U.val.toRingHom (P * arc w A u v * P⁻¹) = D := by
      rw [map_mul,map_mul,map_inv,arc_map,eu,ev,eP]
    have hd' := reg_point hd (Set.subset_union_right.trans g') e φ
    rwa [map_mul,map_mul,map_inv,arc_map] at hd'


end BUFM.SingleBlock.Direct
end

end


-- BlkJoin
section


/-! # Joining the two formal branches at a closed point -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix MvPolynomial
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {F : Type u} [Field F] [Algebra k F] {U : Subalgebra k F}
    {H T : Subgroup (GL ι k)} {A B M P x y : GL ι k}
open Jet
variable {w : ι → ℤ} {i j : ι}

theorem good [IsAlgClosed k] (hH : hull H = H) (h : Supported H w)
    (ha : A ∈ H) (hc : Carries A i j) (s : kˣ) (sep : Injective fun i ↦ s ^ w i) :
    Generic (Good (H ⊓ line k j) w A s) := by
  obtain ⟨x,y,Q,hx,hy,hQ,hd⟩ := arc_jet hH h ha hc s sep
  let f := IsScalarTower.toAlgHom k (PS k) (FF k)
  have hf : Injective f := IsFractionRing.injective _ _
  have ht : Transcendental k (f PowerSeries.X) := by
    rw [transcendental_iff_injective]
    intro p q e
    rw [Polynomial.aeval_algHom_apply,Polynomial.aeval_algHom_apply] at e
    exact (transcendental_iff_injective.mp trans_X) (hf e)
  have hm := regular_map f.toRingHom hf hd
  rw [map_mul,map_mul,map_inv,arc_map] at hm
  refine spread (fixedLine hH j) ht ?_ ?_ (hQ.map f) hm
  · rw [← join_map,← hx]
    rfl
  · rw [← join_map,← hy]
    rfl

theorem arc_key (w : ι → ℤ) (A : GL ι k) (x y : kˣ) :
    arc w A x y * (ray w x * A) = ray w x * A * arc w A⁻¹ y x := by
  have he (B : GL ι k) : base k B = B := by apply Units.ext; ext; rfl
  simp only [arc,he]
  group


end BUFM.SingleBlock.Direct
end

end


-- BlkMonomial
section


/-! # A regular diagonal intertwiner permutes coordinate lines -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix MvPolynomial
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {F : Type u} [Field F] [Algebra k F] {U : Subalgebra k F}
    {H T : Subgroup (GL ι k)} {A B M P x y : GL ι k}
open Jet
variable {w : ι → ℤ} {i j : ι}

theorem Carries.target {r : ι} (h : Carries A i j) (h' : Carries A i r) : j = r := by
  by_contra hh
  exact h.nonzero (h' _ hh)

theorem mult_side {D E : GL ι k} (hd : RegularDiag D) (he : RegularDiag E)
    (u : D*A = A*E) (i j : ι) (ha : A.val j i ≠ 0) : D.val j j = E.val i i := by
  have e := congrArg (fun P : GL ι k ↦ P.val j i) u
  dsimp only [Units.val_mul] at e
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.sum_eq_single j,
    Finset.sum_eq_single i,mul_comm (A.val _ _)] at e
  · exact mul_right_cancel₀ ha e
  · intro r _ h
    rw [he.1 _ _ h,mul_zero]
  · simp
  · intro r _ h
    rw [hd.1 _ _ (Ne.symm h),zero_mul]
  · simp

theorem permuted {D E : GL ι k} (hd : RegularDiag D) (he : RegularDiag E)
    (u : D*A = A*E) : ∃ σ : Equiv.Perm ι, ∀ i, Carries A i (σ i) := by
  choose f hf using colNonzero A
  have h (i : ι) : Carries A i (f i) := by
    intro j hne
    by_contra hh
    exact hne (hd.2 ((mult_side hd he u i j hh).trans (mult_side hd he u i _ (hf _)).symm))
  have fi : Injective f := by
    intro i j eq
    have e := (h i).inv
    rw [eq] at e
    exact e.target (h j).inv
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi),h⟩

def perms (H : Subgroup (GL ι k)) : Subgroup (Equiv.Perm ι) where
  carrier := {σ | ∃ X ∈ H, ∀ i, Carries X i (σ i)}
  one_mem' := ⟨1,H.one_mem,fun _ _ h ↦ Matrix.one_apply_ne h⟩
  mul_mem' := by
    rintro _ _ ⟨X,hX,a⟩ ⟨Y,hY,b⟩
    exact ⟨X*Y,H.mul_mem hX hY,fun i ↦ (a _).mul (b i)⟩
  inv_mem' := by
    rintro σ ⟨X,hX,a⟩
    refine ⟨X⁻¹,H.inv_mem hX,fun i ↦ ?_⟩
    simpa using (a (σ.symm i)).inv


end BUFM.SingleBlock.Direct
end

end


-- BlkRefine
section


/-! # A monomial representative for any transported coordinate line -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix MvPolynomial
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {F : Type u} [Field F] [Algebra k F] {U : Subalgebra k F}
    {H T : Subgroup (GL ι k)} {A B M P x y : GL ι k}
open Jet
variable {w : ι → ℤ} {i j : ι}

theorem monomial [IsAlgClosed k] (hH : hull H = H) (h : Supported H w)
    (ha : A ∈ H) (hc : Carries A i j) (s : kˣ) (sep : Injective fun i ↦ s ^ w i) :
    ∃ σ : perms H, σ.val i = j := by
  obtain ⟨t,⟨x,y,P,hx,hy,hP,d⟩,⟨y',x',Q,hy',hx',hQ,e⟩⟩ :=
    (good hH h ha hc s sep).pair (good hH h (H.inv_mem ha) hc.inv s sep)
  rw [join_flip,← hy] at hy'
  rw [join_flip,← hx] at hx'
  have a : x' = x := Units.ext hx'
  have b : y' = y := Units.ext hy'
  subst x' y'
  let B := ray w x * A
  have hB : B ∈ H := H.mul_mem (h x) ha
  have hB' : Carries B i j := (ray_fixes w x j).mul hc
  have u : P * arc w A x y * P⁻¹ * (P * B * Q⁻¹) =
      P * B * Q⁻¹ * (Q * arc w A⁻¹ y x * Q⁻¹) := by
    have v : arc w A x y * B = B * arc w A⁻¹ y x := arc_key _ _ _ _
    calc
      _ = P * (arc w A x y * B) * Q⁻¹ := by group
      _ = _ := by rw [v]; group
  obtain ⟨σ,v⟩ := permuted d e u
  have m : Carries P j j := (inLine j).mp hP.2
  have n : Carries Q i i := (inLine i).mp hQ.2
  have hh : P * B * Q⁻¹ ∈ H :=
    H.mul_mem (H.mul_mem hP.1 hB) (H.inv_mem hQ.1)
  exact ⟨⟨σ,_,hh,v⟩,(v i).target ((m.mul hB').mul n.inv)⟩


end BUFM.SingleBlock.Direct
end

end
