import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Subring.Basic
import CoreBatch00683
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import CoreBatch00699


-- HZDigits
section






/-! # The coefficient calculation at a multiple of p -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}


def trunc (j : ℕ) (f : ℕ → R) : R[X] :=
  ∑ i ∈ range (j+1), C (f i) * X^i

theorem trunc_coeff (f : ℕ → R) {i : ℕ} (hi : i ≤ j) :
    (trunc j f).coeff i = f i := by
  simp [trunc,finset_sum_coeff,coeff_C_mul_X_pow, Nat.lt_succ_iff, hi]

theorem trunc_deg (j : ℕ) (f : ℕ → R) :
    (trunc j f).natDegree ≤ j := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [trunc,finset_sum_coeff,coeff_C_mul_X_pow, Nat.lt_succ_iff, not_le.mpr hi]

theorem trunc_match (j : ℕ) (P : R[X]) :
    (X : R[X])^(j+1) ∣ P - trunc j P.coeff := by
  rw [X_pow_dvd_iff]
  exact fun i hi ↦ by rw [coeff_sub,trunc_coeff _ (by omega),sub_self]

theorem trunc_eq {P : R[X]} (h : P.natDegree ≤ j) : trunc j P.coeff = P := by
  ext k
  by_cases hk : k ≤ j
  · exact trunc_coeff _ hk
  rw [coeff_eq_zero_of_natDegree_lt ((trunc_deg j P.coeff).trans_lt (lt_of_not_ge hk)),
      coeff_eq_zero_of_natDegree_lt (h.trans_lt (lt_of_not_ge hk))]

theorem vanish {P : R[X]} (h : P.natDegree ≤ j) (he : (X : R[X])^(j+1) ∣ P) : P = 0 := by
  ext k
  rw [coeff_zero]
  by_cases hk : k ≤ j
  · exact X_pow_dvd_iff.mp he k (by omega)
  exact coeff_eq_zero_of_natDegree_lt (h.trans_lt (lt_of_not_ge hk))

theorem coeff_pred [CharP R p] (hj : 0 < j) (h : p ∣ j) :
    ((X - 1 : R[X])^j).coeff (j-1) = 0 := by
  rw [show (X - 1 : R[X]) = X + C (-1) by simp [sub_eq_add_neg],
    coeff_X_add_C_pow,Nat.choose_symm_of_eq_add (show j = j-1+1 by omega),Nat.choose_one_right,
    (CharP.cast_eq_zero_iff R p _).mpr h, mul_zero]



variable [Nontrivial R]

def feedback (j : ℕ) (a b : R) : R[X] :=
  C a * (X-1)^(j-1) + C b * (X-1)^j

theorem feedback_deg (j : ℕ) (a b : R) : (feedback j a b).natDegree ≤ j := by
  have h (i : ℕ) : ((X-1 : R[X])^i).natDegree ≤ i := by
    have he : (X - 1 : R[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:R)
    exact natDegree_pow_le.trans (by rw [he,mul_one])
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le a _).trans
    ((h _).trans (Nat.sub_le j 1))) ((natDegree_C_mul_le b _).trans (h j)))

theorem feedback_top [CharP R p] (hj : 0 < j) (hd : p ∣ j) (a b : R) :
    (feedback j a b).coeff j = b ∧ (feedback j a b).coeff (j-1) = a := by
  have hs (i : ℕ) : ((X-1 : R[X])^i).coeff i = 1 := by
    rw [show (X - 1 : R[X]) = X + C (-1) by simp [sub_eq_add_neg],
      coeff_X_add_C_pow]
    simp
  have hx : ((X-1 : R[X])^(j-1)).coeff j = 0 := by
    rw [show (X - 1 : R[X]) = X + C (-1) by simp [sub_eq_add_neg],
      coeff_X_add_C_pow,Nat.choose_eq_zero_of_lt (by omega)]
    simp
  simp [feedback,coeff_C_mul,hs,hx,coeff_pred hj hd]

end BUFM.Periods.FiniteFiltration
end

end


-- HZResidue
section


/-! # The residual additive map and its small kernel -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}


variable [Nontrivial R] [CharP R p]

def residual (p j : ℕ) (a : R) (y : ℕ → R) : R[X] :=
  trunc j (fun i ↦ y i ^ p) - feedback j (a * y (j-1)) (y j)

theorem residual_le (p j : ℕ) (a : R) (y : ℕ → R) : (residual p j a y).natDegree ≤ j :=
  (natDegree_sub_le _ _).trans (max_le (trunc_deg _ _) (feedback_deg _ _ _))

/-- The two top coefficients solve independent additive equations. -/
theorem residual_onto (hj : 0 < j) (hd : p ∣ j) (a : R)
    (sur : ∀ b c : R, ∃ z : R, z^p - b*z = c)
    (P : R[X]) (hP : P.natDegree ≤ j) :
    ∃ y : ℕ → R, residual p j a y = P := by
  obtain ⟨s,hs⟩ := sur 1 (P.coeff j)
  obtain ⟨t,ht⟩ := sur a (P.coeff (j-1))
  let Q := P + feedback j (a*t) s
  have hQ : Q.natDegree ≤ j := (natDegree_add_le _ _).trans
    (max_le hP (feedback_deg _ _ _))
  obtain ⟨h,hh⟩ := feedback_top hj hd (a*t) s
  have hroot (i : ℕ) : ∃ z : R, z ^ p = Q.coeff i := by simpa using sur 0 (Q.coeff i)
  choose f hf using hroot
  let y (i : ℕ) := if i = j then s else if i = j-1 then t else f i
  have hne : j-1 ≠ j := by omega
  have hys : y j = s := by simp [y]
  have hyt : y (j-1) = t := by simp [y,hne]
  have hy : (fun i ↦ y i ^ p) = Q.coeff := by
    funext i
    by_cases hi : i = j
    · rw [hi,hys,show Q = P + feedback j (a*t) s from rfl,coeff_add,h]
      rw [one_mul] at hs
      exact sub_eq_iff_eq_add.mp hs
    by_cases h' : i = j-1
    · rw [h',hyt,show Q = P + feedback j (a*t) s from rfl,coeff_add,hh]
      exact sub_eq_iff_eq_add.mp ht
    simpa only [y,if_neg hi,if_neg h'] using hf i
  refine ⟨y,?_⟩
  rw [residual,hy,hyt,hys,trunc_eq hQ]
  exact add_sub_cancel_right _ _

theorem residual_zero (hj : 0 < j) (hd : p ∣ j) (a : R)
    {y : ℕ → R} (h : residual p j a y = 0) :
    y j ^ p = y j ∧ (y j = 0 → (∀ b : R, b^p = a*b → a*b = 0) →
      ∀ i ≤ j, y i ^ p = 0) := by
  have h' := sub_eq_zero.mp h
  obtain ⟨hs,ht⟩ := feedback_top hj hd (a*y (j-1)) (y j)
  have eq (i) (hi : i ≤ j) : y i ^ p =
      (feedback j (a*y (j-1)) (y j)).coeff i := by rw [← h',trunc_coeff _ hi]
  refine ⟨(eq _ le_rfl).trans hs,?_⟩
  intro hzero ha i hi
  have hz := ha _ ((eq _ (Nat.sub_le j 1)).trans ht)
  rw [eq _ hi,hzero,hz]
  simp [feedback]


end BUFM.Periods.FiniteFiltration
end

end


-- HZUnit
section


/-! # A change of coordinates for truncated expansion -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}


theorem lift_inverse (r j : ℕ) : ∃ V : R[X], (X : R[X])^(j+1) ∣ (X+1)^r * V - 1 := by
  have h : (X+1 : R[X]) ∣ X^(j+1) - (-1)^(j+1) := by
    simpa only [sub_neg_eq_add] using sub_dvd_pow_sub_pow (X : R[X]) (-1) (j+1)
  obtain ⟨Q,hQ⟩ := h
  let W := (-1 : R[X])^(j+1)
  have hw : W * W = 1 := by rw [← mul_pow];simp
  let U := -Q * W
  have he : (X : R[X])^(j+1) ∣ (X+1) * U - 1 := by
    refine ⟨-W,?_⟩
    unfold U
    rw [← mul_assoc,mul_neg,← hQ,neg_mul,sub_mul]
    change -(X ^ (j+1) * W - W * W) - 1 = _
    rw [hw]; ring
  refine ⟨U^r,?_⟩
  rw [← mul_pow]
  simpa only [one_pow] using he.trans (sub_dvd_pow_sub_pow _ _ r)

theorem clear_unit {P : R[X]} (h : X^(j+1) ∣ (X+1)^r * P) :
    (X : R[X])^(j+1) ∣ P := by
  obtain ⟨V,hV⟩ := lift_inverse (R := R) r j
  convert dvd_sub (dvd_mul_of_dvd_right h V) (dvd_mul_of_dvd_left hV P) using 1
  ring

variable [Nontrivial R]
theorem shift_le {P : R[X]} (h : P.natDegree ≤ j) (a : R) :
    (P.comp (X + C a)).natDegree ≤ j :=
  natDegree_comp_le.trans (by rw [natDegree_X_add_C,mul_one]; exact h)

theorem shift_zero {P : R[X]} (h : P.natDegree ≤ j)
    (he : X^(j+1) ∣ (X+1)^r * P.comp (X+1)) : P = 0 := by
  have hd := shift_le h (1:R)
  rw [map_one] at hd
  have hx := vanish hd (clear_unit he)
  have hy := congrArg (fun q : R[X] ↦ q.comp (X-1)) hx
  simpa [Polynomial.comp_assoc,add_comp] using hy

theorem shift_onto (r j : ℕ) (P : R[X]) :
    ∃ Q : R[X], Q.natDegree ≤ j ∧ X^(j+1) ∣ (X+1)^r * Q.comp (X+1) - P := by
  obtain ⟨V,hV⟩ := lift_inverse (R := R) r j
  let Q := trunc j (V*P).coeff
  have hd := shift_le (trunc_deg j (V*P).coeff) (-1:R)
  rw [map_neg,map_one,← sub_eq_add_neg] at hd
  refine ⟨Q.comp (X-1),hd,?_⟩
  rw [Polynomial.comp_assoc,sub_comp,X_comp,one_comp,add_sub_cancel_right,comp_X]
  have ha := dvd_mul_of_dvd_left hV P
  have hb := dvd_mul_of_dvd_right (trunc_match j (V*P)) ((X+1)^r)
  change X^(j+1) ∣ (X+1)^r * (V*P-Q) at hb
  convert dvd_sub ha hb using 1
  ring


end BUFM.Periods.FiniteFiltration
end

end


-- HZValue
section



/-! # The two leading terms in the filtration calculation -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}


def value (j r : ℕ) (f : ℕ → R) (a b : R) : R[X] :=
  (X+1)^r * (trunc j f).comp (X+1) - (C a * X^(j-1) + C b * X^j)

theorem edge [Fact p.Prime] [CharP R p] (hr : p ∣ r) :
    (X : R[X])^2 ∣ (X+1)^r - 1 := by
  obtain ⟨m,rfl⟩ := hr
  rw [pow_mul,add_pow_char _ _ p,one_pow]
  have h := sub_dvd_pow_sub_pow ((X : R[X])^p+1) 1 m
  rw [add_sub_cancel_right,one_pow] at h
  exact (pow_dvd_pow X (Fact.out : p.Prime).two_le).trans h

theorem transform [Fact p.Prime] [CharP R p] (hj : 0 < j) (hr : p ∣ r)
    (a : R) (y : ℕ → R) :
    X^(j+1) ∣ value j r (fun i ↦ y i ^ p) (a*y (j-1)) (y j) -
      (X+1)^r * (residual p j a y).comp (X+1) := by
  have h (b c : R) : (feedback j b c).comp (X+1) =
      C b * X^(j-1) + C c * X^j := by
    simp only [feedback,add_comp,mul_comp,C_comp,pow_comp,sub_comp,
      X_comp,one_comp,add_sub_cancel_right]
  rw [value,residual,sub_comp,h]
  have hq : X^(j-1) ∣ C (a*y (j-1))*X^(j-1)+C (y j)*X^j :=
    dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right (pow_dvd_pow X (Nat.sub_le j 1)) _)
  have h' := mul_dvd_mul (edge hr) hq
  rw [← pow_add, show 2+(j-1) = j+1 by omega] at h'
  convert h' using 1
  ring

variable [Nontrivial R] [Fact p.Prime] [CharP R p]

theorem lifted (hj : 0 < j) (hd : p ∣ j) (hr : p ∣ r) (a : R)
    (sur : ∀ b c : R, ∃ z : R, z^p - b*z = c) (P : R[X]) :
    ∃ y : ℕ → R, X^(j+1) ∣ value j r (fun i ↦ y i ^ p) (a*y (j-1)) (y j) - P := by
  obtain ⟨Q,hQ,he⟩ := shift_onto r j P
  obtain ⟨y,hy⟩ := residual_onto hj hd a sur Q hQ
  refine ⟨y,?_⟩
  have h := transform hj hr a y
  rw [hy] at h
  simpa only [sub_add_sub_cancel] using dvd_add h he


end BUFM.Periods.FiniteFiltration
end

end


-- HZResidueMap
section


/-! # Transport to arbitrary lifts of the coefficients -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}


theorem lifted_zero [Nontrivial R] [Fact p.Prime] [CharP R p] (hj : 0 < j) (hd : p ∣ j) (hr : p ∣ r)
    (a : R) (ha : ∀ b : R, b^p = a*b → a*b = 0) {y : ℕ → R}
    (h : X^(j+1) ∣ value j r (fun i ↦ y i ^ p) (a*y (j-1)) (y j)) :
    y j ^ p = y j ∧ (y j = 0 → ∀ i ≤ j, y i ^ p = 0) := by
  have he := dvd_sub h (transform hj hr a y)
  rw [sub_sub_cancel] at he
  have hk := residual_zero hj hd a (shift_zero (residual_le _ _ _ _) he)
  exact ⟨hk.1,fun hy ↦ hk.2 hy ha⟩

variable {W : Type v} [CommRing W]

theorem value_map (η : W →+* R) (j r : ℕ) (f : ℕ → W) (a b : W) :
    (value j r f a b).map η = value j r (η ∘ f) (η a) (η b) := by
  simp [value,trunc,Polynomial.map_comp,Polynomial.map_sum]

def boundary (p j r : ℕ) (σ : W →+* W) (q : W) (f : ℕ → W) : W[X] :=
  value j r (σ ∘ f) (q^(p-1)*f (j-1)) (f j)

theorem boundary_map (σ : W →+* W) (η : W →+* R) (hσ : ∀ a, η (σ a) = η a ^ p)
    (j r : ℕ) (q : W) (f : ℕ → W) :
    (boundary p j r σ q f).map η =
    value j r (fun i ↦ η (f i)^p) (η q^(p-1) * η (f (j-1))) (η (f j)) := by
  rw [boundary,value_map,map_mul,map_pow]
  congr 1
  exact funext fun i ↦ hσ _



/-- The residue map at the first shifted coordinate of the tilt. -/
structure Digits (p : ℕ) (q : W) (σ : W →+* W) (η : W →+* R) : Prop where
  onto : Function.Surjective η
  frob : ∀ a : W, η (σ a) = η a ^ p
  kernel : ∀ a : W, η a = 0 ↔ ∃ b c : W, a = p*b + q^p*c
  lower : ∀ a : W, (η a)^p = 0 → ∃ b c : W, a = p*b + q*c
  artin : ∀ b c : R, ∃ z : R, z^p - b*z = c
  eqn : ∀ b : R, b^p = (η q)^(p-1)*b → (η q)^(p-1)*b = 0
  scalar : ∀ b : R, b^p = b → ∃ z : ℕ, b = z

namespace Digits
variable {σ : W →+* W} {η : W →+* R} {q : W} (d : Digits p q σ η)
variable [Nontrivial R] [Fact p.Prime] [CharP R p]
include d

theorem solve (hj : 0 < j) (hd : p ∣ j) (hr : p ∣ r) (P : W[X]) :
    ∃ f : ℕ → W, X^(j+1) ∣ (boundary p j r σ q f - P).map η := by
  obtain ⟨y,hy⟩ := lifted hj hd hr ((η q)^(p-1)) d.artin (P.map η)
  choose f hf using fun i ↦ d.onto (y i)
  refine ⟨f,?_⟩
  simpa only [Polynomial.map_sub,boundary_map σ η d.frob,hf] using hy

theorem nullity (hj : 0 < j) (hd : p ∣ j) (hr : p ∣ r) {f : ℕ → W}
    (h : X^(j+1) ∣ (boundary p j r σ q f).map η) :
    (∃ z : ℕ, η (f j) = z) ∧
    (η (f j) = 0 → ∀ i ≤ j, ∃ b c : W, f i = p*b + q*c) := by
  rw [boundary_map σ η d.frob] at h
  obtain ⟨hs,hk⟩ := lifted_zero hj hd hr _ d.eqn (y := η ∘ f) h
  exact ⟨d.scalar _ hs,fun he i hi ↦ d.lower _ (hk he i hi)⟩

end Digits

end BUFM.Periods.FiniteFiltration
end

end


-- HZBox
section



/-! # Integral polynomials with a prescribed tail -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}


def ev (i : W →+* A) (u : A) := eval₂RingHom i u

@[simp] theorem ev_C (x : W) : ev i u (C x) = i x := by simp [ev]
@[simp] theorem ev_X : ev i u X = u := by simp [ev]

def box (i : W →+* A) (u : A) (n : ℕ) : Subring A where
  carrier := {x | ∃ (P : W[X]) (a : A), x = ev i u P + u^n*a}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨1,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨P,a,rfl⟩ ⟨Q,b,rfl⟩
    exact ⟨P+Q,a+b,by rw [map_add]; ring⟩
  neg_mem' := by
    rintro _ ⟨P,a,rfl⟩
    exact ⟨-P,-a,by rw [map_neg];ring⟩
  mul_mem' := by
    rintro _ _ ⟨P,a,rfl⟩ ⟨Q,b,rfl⟩
    exact ⟨P*Q,ev i u P*b + a*ev i u Q + u^n*a*b,by rw [map_mul]; ring⟩

theorem eval_mem (P : W[X]) : ev i u P ∈ box i u n := ⟨P,0,by simp⟩
theorem coeff_mem (w : W) : i w ∈ box i u n := by
  simpa using (eval_mem (i := i) (u := u) (n := n) (C w))
theorem param_mem : u ∈ box i u n := by simpa using (eval_mem (i := i) (u := u) (n := n) X)

theorem higher (a : A) : u^n*a ∈ box i u n := ⟨0,a,by simp⟩

theorem ev_trunc (j : ℕ) (f : ℕ → W) :
    ev i u (trunc j f) = ∑ t ∈ range (j+1), i (f t) * u^t := by
  simp [trunc]

theorem box_normal {y : A} (h : y ∈ box i u (j+1)) :
    ∃ (f : ℕ → W) (a : A), y = (∑ t ∈ range (j+1), i (f t) * u^t) + u^(j+1)*a := by
  obtain ⟨P,a,rfl⟩ := h
  obtain ⟨Q,hQ⟩ := trunc_match j P
  refine ⟨P.coeff,ev i u Q+a,?_⟩
  rw [← ev_trunc]
  have he := congrArg (ev i u) hQ
  rw [map_sub,map_mul,map_pow,ev_X] at he
  rw [sub_eq_iff_eq_add.mp he]
  ring



structure Setup (p : ℕ) (W : Type v) (A : Type w) [CommRing W] [CommRing A] where
  i : W →+* A
  q : W
  u : A
  φ : A →+* A
  σ : W →+* W
  f : A
  ne : u ≠ 0
  rel : i q ^ p = p*u
  reflects : ∀ (k : ℕ) (a : W) (b : A), (p:A)^k*i a = u*b → ∃ c : W, a = q^p*c
  move : ∀ a, φ (i a) = i (σ a)
  image : φ (i q) = p*f
  nearby : ∃ a b : W, f = (u+1) + p*(i a+i b*u)

namespace Setup
variable (d : Setup p W A)

abbrev T (j : ℕ) := box d.i d.u (j+1)

theorem f_mem (j : ℕ) : d.f ∈ d.T j := by
  obtain ⟨a,b,h⟩ := d.nearby
  rw [h]
  exact add_mem (add_mem param_mem (one_mem _))
    (mul_mem (natCast_mem _ _) (add_mem (coeff_mem a) (mul_mem (coeff_mem b) param_mem)))

theorem move_u [IsDomain A] [CharZero A] [Fact p.Prime] :
    d.φ d.u = (p:A)^(p-1)*d.f^p := by
  have hu := congrArg d.φ d.rel
  rw [map_pow,map_mul,d.image,mul_pow,map_natCast] at hu
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p:A) ≠ 0)
  rw [← hu,← mul_assoc,← pow_succ',Nat.sub_add_cancel (Fact.out : p.Prime).pos]
end Setup

end BUFM.Periods.FiniteFiltration
end

end


-- HZStep
section


/-! # Uniqueness of digits and divisibility in the tail -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}

namespace Setup
variable (d : Setup p W A)


abbrev eval := ev d.i d.u

variable {η : W →+* R} [IsDomain A]

theorem step (D : Digits p d.q d.σ η)
    {a : A} {P : W[X]} {k : ℕ} (he : d.u^(n+1)*a = (p:A)^k*d.eval P) :
    ∃ Q : W[X], d.u^n*a = (p:A)^k*d.eval Q ∧ P.map η = X * Q.map η := by
  have h₀ := congrArg d.eval (X_mul_divX_add P)
  rw [map_add,map_mul,show d.eval X = _ from ev_X,show d.eval (C _) = _ from ev_C _] at h₀
  have hc : (p:A)^k * d.i (P.coeff 0) = d.u * (d.u^n*a - (p:A)^k*d.eval P.divX) := by
    rw [mul_sub,← mul_assoc d.u,← pow_succ',he,← h₀]
    ring
  obtain ⟨c,hc⟩ := d.reflects k _ _ hc
  let Q := P.divX + C (p*c)
  have hz : η (P.coeff 0) = 0 := (D.kernel _).mpr ⟨0,c,by simp [hc]⟩
  have hp : η (p:W) = 0 := (D.kernel _).mpr ⟨1,0,by simp⟩
  refine ⟨Q,?_,?_⟩
  · apply mul_left_cancel₀ d.ne
    rw [← mul_assoc,← pow_succ',he,← h₀]
    simp only [Q,Setup.eval,map_add,ev_C,hc,map_mul,map_natCast,map_pow,d.rel]
    ring
  have h := congrArg (fun B : W[X] ↦ B.map η) (X_mul_divX_add P)
  simp only [Polynomial.map_add,Polynomial.map_mul,map_X,map_C,hz,map_zero,add_zero] at h
  unfold Q
  rw [Polynomial.map_add,map_C,map_mul,hp,zero_mul,map_zero,add_zero]
  exact h.symm

theorem tail_div (D : Digits p d.q d.σ η) {a : A} {P : W[X]} {k : ℕ}
    (he : d.u^n*a = (p:A)^k*d.eval P) :
    (p:A)^k ∣ a ∧ X^n ∣ P.map η := by
  induction n generalizing P with
  | zero =>
    rw [pow_zero,one_mul] at he
    exact ⟨⟨_,he⟩,by simp⟩
  | succ n ih =>
    obtain ⟨Q,hQ,h⟩ := d.step D he
    obtain ⟨ha,hq⟩ := ih hQ
    exact ⟨ha,by rw [h,pow_succ'];exact mul_dvd_mul_left _ hq⟩


theorem tail_p (D : Digits p d.q d.σ η) {a t : A}
    (ht : t ∈ d.T j) (he : d.u^(j+1)*a = (p:A)*t) : (p:A) ∣ a := by
  obtain ⟨P,b,rfl⟩ := ht
  have hs : d.u^(j+1)*(a-p*b) = (p:A)^1*d.eval P := by
    rw [mul_sub,he,pow_one]
    unfold Setup.eval
    ring
  have hh := (d.tail_div D hs).1
  rw [pow_one] at hh
  simpa using dvd_add hh (dvd_mul_right (p:A) b)

theorem eval_zero (D : Digits p d.q d.σ η) {a t : A} {P : W[X]}
    (ht : t ∈ d.T j) (he : d.eval P + d.u^(j+1)*a = (p:A)*t) :
    X^(j+1) ∣ P.map η := by
  obtain ⟨Q,b,rfl⟩ := ht
  have hs : d.u^(j+1)*(p*b-a) = (p:A)^0*d.eval (P-C (p:W)*Q) := by
    rw [pow_zero,one_mul,map_sub,map_mul]
    have he' : d.eval P = _ := eq_sub_of_add_eq he
    rw [he']
    simp only [Setup.eval,ev_C,map_natCast]
    ring
  have hd := (d.tail_div D hs).2
  have hp : η (p:W) = 0 := (D.kernel _).mpr ⟨1,0,by simp⟩
  rwa [Polynomial.map_sub,Polynomial.map_mul,map_C,hp,map_zero,zero_mul,sub_zero] at hd

end Setup


end BUFM.Periods.FiniteFiltration
end

end


-- HZScaled
section


/-! # The image of integral digits at precision one -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}


def scaled (B : AddSubgroup A) (p : ℕ) : AddSubgroup A where
  carrier := {x | ∃ b ∈ B, x = p*b}
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,add_mem ha hb,(mul_add _ _ _).symm⟩
  neg_mem' := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨-a,neg_mem ha,(mul_neg _ _).symm⟩
  zero_mem' := ⟨0,zero_mem _,(mul_zero _).symm⟩

namespace Setup
variable (d : Setup p W A)
abbrev M (j : ℕ) := scaled (d.T j).toAddSubgroup p

variable {d} {x y : A}
theorem times (h : x ∈ d.T j) : (p:A)*x ∈ d.M j := ⟨x,h,rfl⟩

theorem mtimes (h : x ∈ d.M j) (hy : y ∈ d.T j) : x*y ∈ d.M j := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t*y,show t*y ∈ d.T j from mul_mem (show t ∈ d.T j from ht) hy,mul_assoc _ _ _⟩

theorem ttimes (h : x ∈ d.T j) (hy : y ∈ d.M j) : x*y ∈ d.M j :=
  (mul_comm x y).symm ▸ mtimes hy h

theorem lift_coeff {η : W →+* R} (D : Digits p d.q d.σ η)
    {a : W} (ha : η a = 0) : d.i a ∈ d.M j := by
  obtain ⟨b,c,rfl⟩ := (D.kernel _).mp ha
  rw [map_add,map_mul,map_natCast,map_mul,map_pow,d.rel,mul_assoc]
  exact add_mem (times (coeff_mem _)) (times (mul_mem param_mem (coeff_mem _)))

theorem eval_div {η : W →+* R} (D : Digits p d.q d.σ η)
    {P : W[X]} (h : X^(j+1) ∣ P.map η) :
    ∃ b : A, d.eval P - d.u^(j+1)*b ∈ d.M j := by
  obtain ⟨Q,hQ⟩ := trunc_match j P
  refine ⟨d.eval Q,?_⟩
  have hh := congrArg d.eval hQ
  simp only [map_sub,map_mul,map_pow,Setup.eval,ev_X] at hh
  unfold Setup.eval
  rw [← hh,sub_sub_cancel,ev_trunc]
  apply sum_mem
  intro t ht
  refine mtimes (d := d) (j := j) ?_ (pow_mem (show d.u ∈ d.T j from param_mem) t)
  exact lift_coeff D (by rw [← coeff_map];exact X_pow_dvd_iff.mp h t (mem_range.mp ht))

end Setup


end BUFM.Periods.FiniteFiltration
end

end


-- HZWindow
section


/-! # Integral lattice in filtration degree (p−1)j -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}

namespace Setup
variable (d : Setup p W A)


def v (j t : ℕ) := d.i d.q ^ ((p-1)*(j-t)) * d.u^t

theorem v_mem (j t : ℕ) : d.v j t ∈ d.T j :=
  mul_mem (pow_mem (coeff_mem _) _) (pow_mem param_mem _)

@[simp] theorem last (j : ℕ) : d.v j j = d.u^j := by simp [v]

theorem advance [Fact p.Prime] {t : ℕ} (h : t < j) :
    d.i d.q * d.v j t = p * d.v j (t+1) := by
  have he : (p-1)*(j-t)+1 = (p-1)*(j-(t+1))+p := by
    rw [show j-t = j-(t+1)+1 by omega,Nat.mul_succ]
    have := (Fact.out : p.Prime).pos
    omega
  rw [v,v,← mul_assoc,← pow_succ',he,pow_add,d.rel,pow_succ]
  ring

def total (j : ℕ) (g : ℕ → W) := ∑ t ∈ range (j+1), d.i (g t) * d.v j t

def L (j : ℕ) : AddSubgroup A where
  carrier := {x | ∃ (g : ℕ → W) (a : A), x = d.total j g + d.u^(j+1)*a}
  zero_mem' := ⟨fun _ ↦ 0,0,by simp [total]⟩
  neg_mem' := by
    rintro _ ⟨g,a,rfl⟩
    exact ⟨fun t ↦ -g t,-a,by simp [total,Finset.sum_neg_distrib, add_comm]⟩
  add_mem' := by
    rintro _ _ ⟨g,a,rfl⟩ ⟨h,b,rfl⟩
    refine ⟨fun t ↦ g t + h t,a+b,?_⟩
    simp only [total,map_add,add_mul,mul_add,sum_add_distrib]
    ring

theorem tail_mem (j : ℕ) (a : A) : d.u^(j+1)*a ∈ d.L j :=
  ⟨fun _ ↦ 0,a,by simp [total]⟩

theorem total_mem (j : ℕ) (g : ℕ → W) : d.total j g ∈ d.L j :=
  ⟨g,0,by simp⟩

theorem piece_mem {t : ℕ} (h : t ≤ j) (w : W) : d.i w * d.v j t ∈ d.L j := by
  refine ⟨fun i ↦ if i = t then w else 0,0,?_⟩
  rw [total,mul_zero,add_zero,Finset.sum_eq_single_of_mem t (mem_range.mpr (by omega))]
  · simp
  intro k _ hkt
  simp [hkt]

theorem sub (j : ℕ) : d.L j ≤ (d.T j).toAddSubgroup := by
  rintro _ ⟨g,a,rfl⟩
  change d.total j g + d.u^(j+1)*a ∈ d.T j
  exact add_mem (sum_mem fun i _ ↦ mul_mem (coeff_mem _) (d.v_mem _ _)) (higher a)

end Setup


end BUFM.Periods.FiniteFiltration
end

end


-- HZTails
section



/-! # Completeness of the two finite lattices -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}

open SeriesRing


def HasTails (p : ℕ) (M : AddSubgroup A) : Prop :=
  ∀ x : ℕ → A, (∀ i, x i ∈ M) →
    ∃ b : ℕ → A, (∀ i, b i ∈ M) ∧ ∀ i, b i = x i + p*b (i+1)

theorem coordinate_sums (hW : Tails p W) (hA : Tails p A)
    (M : AddSubgroup A) (f : W →+* A) (t : ℕ → A) (a : A)
    (hM : ∀ y, y ∈ M ↔ ∃ (g : ℕ → W) (b : A),
      y = (∑ i ∈ range n, f (g i)*t i) + a*b) : HasTails p M := by
  intro x hx
  choose g u he using fun i ↦ (hM _).mp (hx i)
  choose G hg using fun i ↦ hW (fun k ↦ g k i)
  obtain ⟨U,hu⟩ := hA u
  refine ⟨fun k ↦ (∑ i ∈ range n, f (G i k)*t i)+a*U k,
    fun k ↦ (hM _).mpr ⟨fun i ↦ G i k,U k,rfl⟩,fun k ↦ ?_⟩
  have hs : (∑ i ∈ range n, f (G i k)*t i) =
      (∑ i ∈ range n, f (g k i)*t i) + p*(∑ i ∈ range n, f (G i (k+1))*t i) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [hg i k,map_add,map_mul,map_natCast]
    ring
  dsimp only
  rw [hs,hu k,he k]
  ring

theorem converges_zero (hA : Separated p A) (b : ℕ → A)
    (h : ∀ i, b i = p*b (i+1)) : b 0 = 0 := by
  apply hA
  intro n
  have hh (i) : b i = (0:A) + p*b (i+1) := by simpa using h i
  exact ⟨b n,by simpa using tails_sum (a := fun _ ↦ 0) hh n⟩

namespace Setup
variable (d : Setup p W A)

theorem lattice_tails (hW : Tails p W) (hA : Tails p A) (j : ℕ) : HasTails p (d.L j) :=
  coordinate_sums (n := j+1) hW hA _ d.i (d.v j) (d.u^(j+1)) (fun _ ↦ Iff.rfl)

theorem ring_tails (hW : Tails p W) (hA : Tails p A) (j : ℕ) : Tails p (d.T j) := by
  have ht := coordinate_sums (n := j+1) hW hA (d.T j).toAddSubgroup d.i
    (fun i ↦ d.u^i) (d.u^(j+1)) (by
      intro y
      refine ⟨fun hy ↦ box_normal hy,?_⟩
      rintro ⟨g,b,rfl⟩
      change _ ∈ d.T j
      exact add_mem (sum_mem fun _ _ ↦ mul_mem (coeff_mem _) (pow_mem param_mem _))
        (higher b))
  intro x
  obtain ⟨b,hb,he⟩ := ht (fun i ↦ x i) (fun i ↦ (x i).property)
  exact ⟨fun i ↦ ⟨b i,hb i⟩,fun i ↦ Subtype.ext (he i)⟩
end Setup


end BUFM.Periods.FiniteFiltration
end

end


-- HZBinomial
section




/-! # The divided image of Fontaine's parameter -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}


theorem linear_term (a b : W) (n : ℕ) :
    ∃ c : W, (a+b)^(n+1) = b^(n+1) + a*(n+1:W)*b^n + a^2*c := by
  induction n with
  | zero => exact ⟨0,by simp [add_comm]⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨(n+1:W)*b^n + c*(a+b),?_⟩
    rw [pow_succ (a+b),hc,Nat.cast_succ,pow_succ b (n+1),pow_succ b n]
    ring

variable [Fact p.Prime]

theorem shift_power (b : W) : ∃ c : W, ((p:W)+b)^p = b^p + (p:W)^2*c := by
  obtain ⟨c,hc⟩ := linear_term (p:W) b (p-1)
  have hp : p-1+1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).pos
  rw [hp,← Nat.cast_succ,Nat.succ_eq_add_one,hp] at hc
  exact ⟨b^(p-1)+c,by rw [hc];ring⟩

theorem sign_diff (p : ℕ) [Fact p.Prime] :
    ∃ c : W, (-1:W)^p = (p:W)*c-1 := by
  by_cases h : p = 2
  · exact ⟨1,by rw [h];simp;ring⟩
  have hh : Odd p := (Fact.out : p.Prime).odd_of_ne_two h
  exact ⟨0,by rw [hh.neg_one_pow];ring⟩

theorem divided_power (q : W) (σ : W →+* W) (h : σ q = p - ((p:W)-q)^p)
    (he : i q ^ p = (p:A)*u) :
    ∃ f : A, i (σ q) = p*f ∧ ∃ a b : W, f = (u+1)+p*(i a+i b*u) := by
  obtain ⟨c,hc⟩ := shift_power (p:=p) (-q)
  obtain ⟨t,ht⟩ := sign_diff (W:=W) p
  refine ⟨_,?_, -c,-t,rfl⟩
  rw [h,sub_eq_add_neg (p:W) q,hc,neg_eq_neg_one_mul q,mul_pow,ht]
  simp only [map_sub,map_mul,map_add,map_pow,map_natCast,map_one,map_neg,he]
  ring


end BUFM.Periods.FiniteFiltration
end

end


-- HZImage
section




/-! # Image of a divided-power series in an integral subring -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}


open SeriesRing

theorem conv_map {a : ℕ → W} {v : W} (h : Converges p a v)
    (g : W →+* A) : Converges p (fun i ↦ g (a i)) (g v) := by
  intro d
  obtain ⟨n,hn⟩ := h d
  refine ⟨n,fun t ht ↦ ?_⟩
  have e := map_dvd g (hn t ht)
  rwa [map_sub,map_sum,map_pow,map_natCast] at e

namespace Setup
variable (d : Setup p W A) [Fact p.Prime] [IsDomain A] [CharZero A]

theorem gamma_image (l : ℤ_[p] →+* W) (j n : ℕ) {g : A}
    (hg : (n.factorial:A)*g = d.i d.q ^ n) : d.φ g ∈ d.T j := by
  obtain ⟨u,hu⟩ := factorial_scalar p n
  have h := congrArg (d.i.comp l) hu
  rw [map_pow,map_natCast,map_mul,map_natCast,RingHom.comp_apply] at h
  have h' := congrArg d.φ hg
  rw [map_mul,map_natCast,map_pow,d.image,mul_pow,h,mul_assoc] at h'
  rw [mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) h']
  exact mul_mem (coeff_mem _) (pow_mem (d.f_mem j) _)

theorem applied (l : ℤ_[p] →+* W) (j : ℕ)
    (hW : Tails p W) (hA : Tails p A) (hs : Separated p A)
    (g : ℕ → A) (hg : ∀ n : ℕ, (n.factorial:A)*g n = d.i d.q ^ n)
    (f : ℕ → W) (hf : Null p f) (v : A)
    (hv : Converges p (fun n ↦ d.i (f n) * g n) v) : d.φ v ∈ d.T j := by

  let k := (d.i.comp d.σ).codRestrict (d.T j) (fun a ↦ coeff_mem _)
  let a : ℕ → d.T j := fun n ↦ k (f n) * ⟨d.φ (g n),d.gamma_image l j n (hg n)⟩
  have ha : Null p a := by
    intro r
    obtain ⟨n,hn⟩ := hf r
    refine ⟨n,fun m hm ↦ dvd_mul_of_dvd_left ?_ _⟩
    simpa only [map_pow,map_natCast] using map_dvd k (hn _ hm)
  obtain ⟨y,hy⟩ := ha.summable (d.ring_tails hW hA j)
  have ht := conv_map hv d.φ
  simp only [map_mul,d.move] at ht
  have e : d.φ v = y.val := Converges.unique hs ht (conv_map hy (d.T j).subtype)
  exact e.symm ▸ y.property

end Setup


end BUFM.Periods.FiniteFiltration
end

end


-- HZVanishing
section


/-! # Divisibility of the coefficients in the filtered lattice -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}

namespace Setup
variable (d : Setup p W A)


variable [Fact p.Prime]
theorem early {t : ℕ} (h : t < j) {a : W}
    (ha : ∃ b c : W, a = p*b+d.q*c) :
    d.i a * d.v j t ∈ scaled (d.L j) p := by
  obtain ⟨b,c,rfl⟩ := ha
  refine ⟨d.i b*d.v j t + d.i c*d.v j (t+1),
    add_mem (d.piece_mem h.le b) (d.piece_mem h c),?_⟩
  rw [map_add,map_mul,map_natCast,map_mul,mul_add,show (p:A)*(d.i c*d.v j (t+1)) = d.i c * (p*d.v j (t+1)) by ring,← d.advance h]
  ring

theorem end_piece (j : ℕ) {a : W}
    (ha : ∃ b c : W, a = p*b+d.q^p*c) :
    d.i a * d.v j j ∈ scaled (d.L j) p := by
  obtain ⟨b,c,rfl⟩ := ha
  refine ⟨d.i b*d.v j j + d.u^(j+1)*d.i c,
    add_mem (d.piece_mem le_rfl b) (d.tail_mem j _),?_⟩
  rw [map_add,map_mul,map_natCast,map_mul,map_pow,d.rel,d.last,pow_succ]
  ring

variable {η : W →+* R}
variable (D : Digits p d.q d.σ η) [Nontrivial R] [CharP R p]
include D

theorem coefficients (hj : 0 < j) (hd : p ∣ j) {g : ℕ → W}
    (h : X^(j+1) ∣ (boundary p j ((p-1)*j) d.σ d.q g).map η) :
    (∃ z : ℕ, η (g j) = z) ∧ (η (g j) = 0 → d.total j g ∈ scaled (d.L j) p) := by
  obtain ⟨hs,hk⟩ := D.nullity hj hd (dvd_mul_of_dvd_right hd (p-1)) h
  refine ⟨hs,fun he ↦ ?_⟩
  apply sum_mem
  intro t ht
  rcases (Nat.le_of_lt_succ (mem_range.mp ht)).eq_or_lt with rfl|h'
  · exact d.end_piece _ ((D.kernel _).mp he)
  exact d.early h' (hk he t h'.le)

end Setup


end BUFM.Periods.FiniteFiltration
end

end


-- HZMove
section


/-! # The divided Frobenius and the last summand -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}

namespace Setup
variable (d : Setup p W A)


def weight (p j : ℕ) := (p-1)*j

theorem move_v [IsDomain A] [CharZero A] [Fact p.Prime] {t : ℕ} (h : t ≤ j) :
    d.φ (d.v j t) = (p:A)^(weight p j)*d.f^(weight p j+t) := by
  have h₁ : (p-1)*(j-t)+(p-1)*t = weight p j := by
    rw [← Nat.mul_add,Nat.sub_add_cancel h]; rfl
  have h₂ : (p-1)*(j-t)+p*t = weight p j+t := by
    have h' : p*t = (p-1)*t + t := by
      conv => lhs; rw [← Nat.sub_add_cancel (Fact.out : p.Prime).pos,Nat.succ_mul]
    rw [h',← add_assoc,h₁]
  rw [v,map_mul,map_pow,d.image,map_pow,d.move_u,mul_pow,mul_pow,← pow_mul,← pow_mul,
    mul_mul_mul_comm,← pow_add,← pow_add,h₁,h₂]

def divided (j : ℕ) (g : ℕ → W) :=
  ∑ t ∈ range (j+1), d.i (d.σ (g t)) * d.f^(weight p j+t)

theorem divided_mem (j : ℕ) (g : ℕ → W) : d.divided j g ∈ d.T j :=
  sum_mem fun _ _ ↦ mul_mem (coeff_mem _) (pow_mem (d.f_mem j) _)

theorem divide [IsDomain A] [CharZero A] [Fact p.Prime] (j : ℕ) (g : ℕ → W) :
    d.φ (d.total j g) = p ^ weight p j * d.divided j g := by
  rw [total,map_sum,divided,mul_sum]
  refine sum_congr rfl ?_
  intro t ht
  rw [map_mul,d.move,d.move_v (Nat.le_of_lt_succ (mem_range.mp ht))]
  ring

def lastDiv (j : ℕ) (a : A) :=
  (p:A)^((p-1)-1) * d.f^(p*(j+1)) * d.φ a

theorem tail_image [IsDomain A] [CharZero A] [Fact p.Prime] (j : ℕ) (a : A) :
    d.φ (d.u^(j+1)*a) = p ^ weight p j * (p*d.lastDiv j a) := by
  have hp : 1 ≤ p-1 := by have := (Fact.out : p.Prime).two_le;omega
  have he : (p-1)*(j+1) = weight p j + (((p-1)-1)+1) := by
    rw [Nat.mul_succ,Nat.sub_add_cancel hp];rfl
  rw [map_mul,map_pow,d.move_u,mul_pow,← pow_mul,← pow_mul,he,
    pow_add (p:A),pow_succ,lastDiv]
  ring

end Setup


end BUFM.Periods.FiniteFiltration
end

end


-- HZFront
section


/-! # Computation of the two visible digits of the inclusion -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}

namespace Setup
variable (d : Setup p W A)


theorem small_v [Fact p.Prime] {t : ℕ} (h : t+2 ≤ j) :
    d.v j t ∈ d.M j := by
  have he : p ≤ (p-1)*(j-t) := by
    have := Nat.mul_le_mul_left (p-1) (show 2 ≤ j-t by omega)
    have := (Fact.out : p.Prime).two_le
    omega
  have hx : d.i d.q ^ p ∈ d.M j := by rw [d.rel]; exact times param_mem
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le he
  rw [v,hb,pow_add]
  exact mtimes (mtimes hx (pow_mem (coeff_mem _) _)) (pow_mem param_mem _)

def visible (j : ℕ) (g : ℕ → W) :=
  d.i (d.q^(p-1)*g (j-1)) * d.u^(j-1) + d.i (g j) * d.u^j

theorem visible_mod [Fact p.Prime] (hj : 0 < j) (g : ℕ → W) :
    d.total j g - d.visible j g ∈ d.M j := by
  cases j with
  | zero => omega
  | succ j =>
    have h : (∑ t ∈ range j, d.i (g t) * d.v (j+1) t) ∈ d.M (j+1) :=
      sum_mem fun t ht ↦ ttimes (coeff_mem _) (d.small_v (by have := mem_range.mp ht;omega))
    rw [total,sum_range_succ,sum_range_succ,visible,d.last]
    have h' : d.v (j+1) j = (d.i d.q)^(p-1)*d.u^j := by simp [v]
    rw [h',map_mul,map_pow,Nat.add_sub_cancel]
    convert h using 1
    ring

theorem f_mod (j m : ℕ) :
    d.f^m - (d.u+1)^m ∈ d.M j := by
  have hu : d.u+1 ∈ d.T j := add_mem param_mem (one_mem _)
  have he : d.f-(d.u+1) ∈ d.M j := by
    obtain ⟨a,b,h⟩ := d.nearby
    rw [h,add_sub_cancel_left]
    exact times (add_mem (coeff_mem a) (mul_mem (coeff_mem b) param_mem))
  induction m with
  | zero => simp; exact zero_mem _
  | succ m ih =>
    have hh := add_mem (mtimes ih (d.f_mem j)) (ttimes (pow_mem hu m) he)
    convert hh using 1
    ring

def predicted (j : ℕ) (g : ℕ → W) :=
  ∑ t ∈ range (j+1), d.i (d.σ (g t)) * (d.u+1)^(weight p j+t)

theorem predicted_mod (j : ℕ) (g : ℕ → W) :
    d.divided j g - d.predicted j g ∈ d.M j := by
  rw [divided,predicted,← sum_sub_distrib]
  refine sum_mem fun t ht ↦ ?_
  rw [← mul_sub]
  exact ttimes (coeff_mem _) (d.f_mod _ _)


abbrev model (j : ℕ) (g : ℕ → W) := boundary p j (weight p j) d.σ d.q g

theorem evaluate (j : ℕ) (g : ℕ → W) :
    d.eval (d.model j g) = d.predicted j g - d.visible j g := by
  simp only [Setup.eval,model,boundary,value,trunc,Polynomial.sum_comp,mul_comp,C_comp,pow_comp,
    X_comp,map_sub,map_mul,map_add,map_sum,ev_X,ev_C,map_pow,map_one,Function.comp_apply,
    predicted,visible,mul_sum]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [pow_add]
  ring

theorem model_mod [Fact p.Prime] (hj : 0 < j) (g : ℕ → W) :
    d.divided j g - d.total j g - d.eval (d.model j g) ∈ d.M j := by
  rw [d.evaluate]
  convert sub_mem (d.predicted_mod j g) (d.visible_mod hj g) using 1
  ring

end Setup


end BUFM.Periods.FiniteFiltration
end

end


-- HZPrecision
section


/-! # Solving one step of the integral equation -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}

namespace Setup
variable (d : Setup p W A)


variable [IsDomain A] [CharZero A] [Fact p.Prime]
variable {η : W →+* R} (D : Digits p d.q d.σ η)
  [Nontrivial R] [CharP R p]
variable (hφ : ∀ a, d.φ a ∈ d.T j)

include hφ in
theorem tail_term (a : A) : d.lastDiv j a ∈ d.T j :=
  mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (d.f_mem _) _)) (hφ _)

theorem linear (j : ℕ) (g : ℕ → W) (a : A) :
    d.φ (d.total j g + d.u^(j+1)*a) =
    (p:A) ^ weight p j * (d.divided j g + (p:A)*d.lastDiv j a) := by
  rw [map_add,d.divide,d.tail_image,mul_add]

include hφ D
theorem solve_mod (hj : 0 < j) (hd : p ∣ j) {z : A} (hz : z ∈ d.T j) :
    ∃ y ∈ d.L j, ∃ b ∈ d.T j,
      d.φ y = (p:A) ^ weight p j * (y + z - p*b) := by
  obtain ⟨P,a,rfl⟩ := hz
  obtain ⟨g,hg⟩ := D.solve hj hd (dvd_mul_of_dvd_right hd (p-1)) P
  obtain ⟨c,hc⟩ := eval_div (d := d) D hg
  change d.eval (d.model j g - P) - d.u^(j+1)*c ∈ d.M j at hc
  rw [map_sub] at hc
  let l := c-a
  have hm : d.total j g + d.u^(j+1)*l + (d.eval P + d.u^(j+1)*a) -
      (d.divided j g + (p:A)*d.lastDiv j l) ∈ d.M j := by
    have H := neg_mem (add_mem (add_mem (d.model_mod hj g) hc)
      (times (d.tail_term hφ l)))
    convert H using 1
    unfold l
    ring
  obtain ⟨b,hb,he⟩ := hm
  refine ⟨_,add_mem (d.total_mem j g) (d.tail_mem j l),b,hb,?_⟩
  rw [d.linear,← he,sub_sub_cancel]

end Setup


end BUFM.Periods.FiniteFiltration
end

end
