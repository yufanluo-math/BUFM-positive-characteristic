import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.Positivity
import CoreBatch00619
import Mathlib.Algebra.Module.Torsion
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.Basic


-- FermatJacobian
section





/-! # The homogeneous numerator and its Jacobian obstruction at the Fermat fibre -/

noncomputable section
namespace BUFM.Singular.Central.Fourier.Residue
open MvPolynomial Finset
open scoped Classical
universe u v
set_option maxHeartbeats 2100000
variable {J : Type u} {E : Type v} [Fintype J] [Field E]
    {m : ℕ}


def poly (J : Type u) [Fintype J] (E : Type v) [Field E] (m : ℕ) : MvPolynomial J E :=
  ∑ i : J, X i ^ m

def jac (J : Type u) [Fintype J] (E : Type v) [Field E] (m : ℕ) : Ideal (MvPolynomial J E) :=
  Ideal.span (Set.range fun i ↦ pderiv i (poly J E m))

theorem partial_at (i : J) :
    pderiv i (poly J E m) = (m : MvPolynomial J E) * X i ^ (m-1) := by
  rw [poly,map_sum,Finset.sum_eq_single i]
  · rw [pderiv_pow,pderiv_X_self,mul_one]
  · intro j _ hj
    rw [pderiv_pow,pderiv_X_of_ne hj,mul_zero]
  · simp

theorem vanish (b : J →₀ ℕ) (hb : ∀ i, b i + 1 < m)
    {P : MvPolynomial J E} (h : P ∈ jac J E m) : coeff b P = 0 := by
  obtain ⟨g,hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  rw [← hg,coeff_sum]
  refine sum_eq_zero fun i _ ↦ ?_
  have hn : ¬ Finsupp.single i (m-1) ≤ b := by
    intro e
    have hi := e i
    rw [Finsupp.single_eq_same] at hi
    have := hb i
    omega
  rw [partial_at,← mul_assoc,X_pow_eq_monomial,coeff_mul_monomial',if_neg hn]

theorem survives (b : J →₀ ℕ) (hb : ∀ i, b i + 1 < m) :
    monomial b (1:E) ∉ jac J E m := by
  intro h
  have he := vanish b hb h
  rw [coeff_monomial,if_pos rfl] at he
  exact one_ne_zero he

abbrev indices (b : J → ℕ) := Finsupp.equivFunOnFinite.symm b

theorem numerator (b : J → ℕ) {n : ℕ} (hd : ∑ i, b i = n) :
    monomial (indices b) (1:E) ∈ homogeneousSubmodule J E n := by
  apply isHomogeneous_monomial
  exact (Finsupp.sum_fintype (indices b) (fun _ k ↦ k) (fun _ ↦ rfl)).trans hd

theorem product_eq (b : J → ℕ) :
    (∏ i, X i ^ b i : MvPolynomial J E) = monomial (indices b) 1 := by
  rw [← prod_X_pow_eq_monomial]
  exact (Finsupp.prod_fintype (indices b) (fun i k ↦ (X i : MvPolynomial J E)^k)
    (fun _ ↦ pow_zero _)).symm

end BUFM.Singular.Central.Fourier.Residue
end

end


-- FermatDifferentials
section


/-! # Pullback of homogeneous rational forms on the Fermat hypersurface -/

noncomputable section
namespace BUFM.Singular.Central.Fourier.Residue
open MvPolynomial Finset
open scoped Classical
universe u v
set_option maxHeartbeats 2300000
variable {J : Type u} {E : Type v} [Fintype J] [Field E] {m : ℕ}

def substitute (a : J → E) : MvPolynomial J E →ₐ[E] MvPolynomial J E :=
  aeval (fun i ↦ C (a i) * X i)

omit [Fintype J] in
theorem variable_pull (a : J → E) (i : J) : substitute a (X i) = C (a i) * X i :=
  aeval_X _ _

theorem denominator (a : J → E) (h : ∀ i, a i ^ m = 1) :
    substitute a (poly J E m) = poly J E m := by
  simp only [poly,map_sum,map_pow,variable_pull,mul_pow,← map_pow (C : E →+* MvPolynomial J E),
    h,map_one,one_mul]

theorem monomial_pull (a : J → E) (b : J → ℕ) :
    substitute a (monomial (indices b) 1) =
      C (∏ i, a i ^ b i) * monomial (indices b) 1 := by
  rw [← product_eq,map_prod,map_prod]
  simp only [map_pow,variable_pull,mul_pow,Finset.prod_mul_distrib]

/-- In component i the differential of every coordinate except i occurs.
The alternating sign is the same on both sides. -/
def coefficient (a : J → E) (P : MvPolynomial J E) (i : J) : MvPolynomial J E :=
  substitute a (P * X i) * C (∏ j ∈ univ.erase i, a j)

theorem volume (a : J → E) (P : MvPolynomial J E) (i : J) :
    coefficient a P i = C (Matrix.diagonal a).det * substitute a P * X i := by
  rw [coefficient,map_mul,variable_pull,Matrix.det_diagonal,
    ← mul_prod_erase _ a (mem_univ i),map_mul]
  ring

theorem eigen (a : J → E) (b : J → ℕ) (i : J) :
    coefficient a (monomial (indices b) 1) i =
    ((∏ j, a j ^ (b j + 1)) • monomial (indices b) (1:E)) * X i := by
  rw [volume,monomial_pull,smul_eq_C_mul,Matrix.det_diagonal]
  have h : (∏ j, a j ^ (b j+1)) = (∏ j, a j) * ∏ j, a j ^ b j := by
    simp only [pow_succ',prod_mul_distrib]
  simp only [h,map_mul,mul_assoc]

end BUFM.Singular.Central.Fourier.Residue
end

end


-- DividedParameter
section




/-! # Series in the divided parameter and their polynomial reductions -/

noncomputable section
namespace BUFM.Periods.ResidueIndex
open Polynomial Finset
open scoped Classical
set_option maxHeartbeats 1700000
universe u v w t
variable {W : Type u} [CommRing W] {D : Type v} [CommRing D]
    {p : ℕ} {j : W →+* D} {x : D} {q : W}

/-- In the crystalline application W is the Witt ring, D the de Rham valuation ring,
q generates the kernel of theta and x is q divided by p. -/
structure Coordinates (j : W →+* D) (q : W) (p : ℕ) (x : D) : Prop where
  nz : x ≠ 0
  reg : (p : D) ≠ 0
  scale : j q = p * x
  divide : ∀ w, x ∣ j w → q ∣ w

def ev (j : W →+* D) (x : D) := eval₂RingHom j x

@[simp] theorem evX : ev j x X = x := eval₂_X _ _
@[simp] theorem evC (w : W) : ev j x (C w) = j w := eval₂_C _ _

theorem split (f : W[X]) : ev j x f = x * ev j x f.divX + j (f.coeff 0) := by
  have he := congrArg (ev j x) (X_mul_divX_add f)
  rw [map_add,map_mul,evX,evC] at he
  exact he.symm

/-- The x-adic closure inside D of the polynomials over W. -/
def series (j : W →+* D) (x : D) : Subring D where
  carrier := {a | ∀ n : ℕ, ∃ f : W[X], x^n ∣ a - ev j x f}
  zero_mem' := fun n ↦ ⟨0,by simp⟩
  one_mem' := fun n ↦ ⟨1,by simp⟩
  add_mem' := by
    intro a b ha hb n
    obtain ⟨f,hf⟩ := ha n
    obtain ⟨g,hg⟩ := hb n
    exact ⟨f+g,by rw [map_add,add_sub_add_comm];exact dvd_add hf hg⟩
  neg_mem' := by
    intro a ha n
    obtain ⟨f,hf⟩ := ha n
    exact ⟨-f,by rw [map_neg,←neg_sub',dvd_neg];exact hf⟩
  mul_mem' := by
    intro a b ha hb n
    obtain ⟨f,hf⟩ := ha n
    obtain ⟨g,hg⟩ := hb n
    refine ⟨f*g,?_⟩
    rw [map_mul,show a*b-ev j x f*ev j x g =
      (a-ev j x f)*b+ev j x f*(b-ev j x g) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right hg _)

theorem ev_mem (f : W[X]) : ev j x f ∈ series j x :=
  fun _ ↦ ⟨f,by simp⟩
theorem x_mem : x ∈ series j x := by simpa only [evX] using (ev_mem (j:=j) (x:=x) X)
theorem j_mem (w : W) : j w ∈ series j x := by simpa only [evC] using (ev_mem (j:=j) (x:=x) (C w))

theorem Coordinates.shift (h : Coordinates j q p x) {f : W[X]} (hf : x ∣ ev j x f) :
    ∃ a : W, f.coeff 0 = q*a ∧ ev j x f = x * ev j x (f.divX + C (p*a)) := by
  have hw : x ∣ j (f.coeff 0) := by
    rw [split f] at hf
    exact (dvd_add_right (dvd_mul_right _ _)).mp hf
  obtain ⟨a,ha⟩ := h.divide _ hw
  refine ⟨a,ha,?_⟩
  rw [split f,ha,map_mul,h.scale,map_add,evC,map_mul,map_natCast]
  ring

theorem Coordinates.by_x [IsDomain D] (h : Coordinates j q p x) {a : D}
    (ha : x * a ∈ series j x) : a ∈ series j x := by
  intro n
  obtain ⟨f,hf⟩ := ha (n+1)
  have he : x ∣ ev j x f :=
    (dvd_sub_right (dvd_mul_right x a)).mp ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans hf)
  obtain ⟨w,_,hw⟩ := h.shift he
  rw [hw,←mul_sub,pow_succ',mul_dvd_mul_iff_left h.nz] at hf
  exact ⟨_,hf⟩

end BUFM.Periods.ResidueIndex
end

end


-- PolynomialResidue
section


/-! # Reduction at the origin of the divided parameter -/

noncomputable section
namespace BUFM.Periods.ResidueIndex
open Polynomial Finset
open scoped Classical
set_option maxHeartbeats 1700000
universe u v w t
variable {W : Type u} [CommRing W] {D : Type v} [CommRing D]
    {p : ℕ} {j : W →+* D} {x : D} {q : W}

variable {R : Type w} [CommRing R] {r : W →+* R}
structure Reduction (p : ℕ) (q : W) (r : W →+* R) : Prop where
  kill : r q = 0
  prime : (p : R) = 0

/-- A polynomial relation of order n reduces to a multiple of X^n. -/
theorem Coordinates.truncate [IsDomain D] (H : Coordinates j q p x)
    (h : Reduction p q r) {f : W[X]} {n : ℕ} (hf : x ^ n ∣ ev j x f) :
    X ^ n ∣ f.map r := by
  induction n generalizing f with
  | zero => rw [pow_zero];exact one_dvd _
  | succ n ih =>
    obtain ⟨a,ha,he⟩ := H.shift ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans hf)
    rw [he,pow_succ',mul_dvd_mul_iff_left H.nz] at hf
    have k := ih hf
    rw [Polynomial.map_add,map_C,map_mul,map_natCast,h.prime,zero_mul,map_zero,add_zero] at k
    have t := congrArg (Polynomial.map r) (X_mul_divX_add f).symm
    rw [Polynomial.map_add,Polynomial.map_mul,map_X,map_C,ha,map_mul,h.kill,zero_mul,
      map_zero,add_zero] at t
    rw [t,pow_succ']
    exact mul_dvd_mul_left _ k

theorem zero_of_dvd {P : R[X]} (h : ∀ n : ℕ, X ^ n ∣ P) : P = 0 := by
  ext i
  exact (X_pow_dvd_iff.mp (h (i+1)) i (by omega)).trans (coeff_zero _).symm

/-- A polynomial is the residue of a series when their truncations agree
to every order after reduction of the coefficients. -/
def Residual (j : W →+* D) (x : D) (r : W →+* R) (u : D) (P : R[X]) : Prop :=
  ∀ n : ℕ, ∃ f : W[X], x ^ n ∣ u - ev j x f ∧ X ^ n ∣ P - f.map r

namespace Residual
variable {a b : D} {P Q : R[X]}

theorem unique [IsDomain D] (H : Coordinates j q p x) (h : Reduction p q r)
    (ha : Residual j x r a P) (hb : Residual j x r a Q) : P = Q := by
  apply sub_eq_zero.mp
  apply zero_of_dvd
  intro n
  obtain ⟨f,hf,he⟩ := ha n
  obtain ⟨g,hg,hk⟩ := hb n
  have hv : x^n ∣ ev j x (f-g) := by rw [map_sub];simpa using dvd_sub hg hf
  have ht := H.truncate h hv
  rw [Polynomial.map_sub] at ht
  have hw := dvd_add (dvd_sub he hk) ht
  convert hw using 1
  ring

theorem exact_eval (f : W[X]) : Residual j x r (ev j x f) (f.map r) :=
  fun n ↦ ⟨f,by simp⟩

theorem add (ha : Residual j x r a P) (hb : Residual j x r b Q) :
    Residual j x r (a+b) (P+Q) := by
  intro n
  obtain ⟨f,hf,he⟩ := ha n
  obtain ⟨g,hg,hk⟩ := hb n
  exact ⟨f+g,by rw [map_add,add_sub_add_comm];exact dvd_add hf hg,
    by rw [Polynomial.map_add,add_sub_add_comm];exact dvd_add he hk⟩

theorem mul_diffs {A : Type*} [CommRing A] {a b c d t : A} (ha : t ∣ a-c) (hb : t ∣ b-d) :
    t ∣ a*b-c*d := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

theorem mul (ha : Residual j x r a P) (hb : Residual j x r b Q) :
    Residual j x r (a*b) (P*Q) := by
  intro n
  obtain ⟨f,hf,he⟩ := ha n
  obtain ⟨g,hg,hk⟩ := hb n
  exact ⟨f*g,by rw [map_mul];exact mul_diffs hf hg,
    by rw [Polynomial.map_mul];exact mul_diffs he hk⟩

theorem kills {w : W} (hw : r w = 0) (ha : a ∈ series j x) :
    Residual j x r (j w * a) 0 := by
  intro n
  obtain ⟨f,hf⟩ := ha n
  refine ⟨C w * f,?_,?_⟩
  · rw [map_mul,evC,←mul_sub]
    exact dvd_mul_of_dvd_right hf _
  · simp [hw]

theorem scalar (w : W) : Residual j x r (j w) (C (r w)) := by
  simpa only [evC,map_C] using exact_eval (j:=j) (x:=x) (r:=r) (C w)

theorem one : Residual j x r 1 1 := by simpa using scalar (j:=j) (x:=x) (r:=r) 1

theorem pow (ha : Residual j x r a P) (n : ℕ) : Residual j x r (a^n) (P^n) := by
  induction n with
  | zero => simpa using (one (j:=j) (x:=x) (r:=r))
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul ha

theorem complement : Residual j x r (1-x) (1-X) := by
  have h := exact_eval (j:=j) (x:=x) (r:=r) (1-X)
  rw [map_sub,map_one,evX,Polynomial.map_sub,Polynomial.map_one,map_X] at h
  exact h

end Residual

end BUFM.Periods.ResidueIndex
end

end


-- PolynomialSaturation
section


/-! # Cancellation of powers of p in polynomial approximations -/

noncomputable section
namespace BUFM.Periods.ResidueIndex
open Polynomial Finset
open scoped Classical
set_option maxHeartbeats 1700000
universe u v w t
variable {W : Type u} [CommRing W] {D : Type v} [CommRing D]
    {p : ℕ} {j : W →+* D} {x : D} {q : W}

variable {R : Type w} [CommRing R] {r : W →+* R}

theorem Reduction.p_zero (h : Reduction p q r) {a : D} (ha : a ∈ series j x) :
    Residual j x r ((p:D) * a) 0 := by
  rw [← map_natCast j]
  exact Residual.kills (by rw [map_natCast,h.prime]) ha

/-- The reduction W to R is the quotient by (p,q). -/
def JointKernel (r : W →+* R) (q : W) (p : ℕ) : Prop :=
  ∀ w, r w = 0 → ∃ a b : W, w = p*a + q*b

theorem JointKernel.lift (h : JointKernel r q p) (H : Coordinates j q p x)
    (w : W) (hw : r w = 0) : ∃ f : W[X], j w = (p:D)*ev j x f := by
  obtain ⟨a,b,he⟩ := h w hw
  refine ⟨C a + X * C b,?_⟩
  rw [he,map_add,map_mul,map_natCast,map_mul,H.scale,map_add,map_mul,evX,evC,evC]
  ring

theorem JointKernel.polynomial (h : JointKernel r q p) (H : Coordinates j q p x)
    {f : W[X]} (hf : f.map r = 0) : ∃ g : W[X], ev j x f = (p:D) * ev j x g := by
  have hs (i : ℕ) : r (f.coeff i) = 0 := by rw [←coeff_map,hf,coeff_zero]
  choose a ha using fun i ↦ h.lift H (f.coeff i) (hs i)
  refine ⟨∑ i ∈ range (f.natDegree+1), a i * X^i,?_⟩
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
  rw [map_sum,map_sum,mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_mul,evC,ha,mul_assoc]

variable [IsDomain D]

theorem JointKernel.cancel (h : JointKernel r q p) (H : Coordinates j q p x)
    (hr : Reduction p q r) {f : W[X]} {u : D} (hu : u ∈ series j x)
    (he : ev j x f = (p:D)*u) : ∃ g : W[X], u = ev j x g := by
  have hres := hr.p_zero hu
  rw [←he] at hres
  obtain ⟨g,hg⟩ := h.polynomial H (Residual.unique H hr (Residual.exact_eval f) hres)
  exact ⟨g,mul_left_cancel₀ H.reg (he.symm.trans hg)⟩

theorem JointKernel.cancel_pow (h : JointKernel r q p) (H : Coordinates j q p x)
    (hr : Reduction p q r) {f : W[X]} {u : D} (hu : u ∈ series j x) {n : ℕ}
    (he : ev j x f = (p:D)^n*u) : ∃ g : W[X], u = ev j x g := by
  induction n generalizing f with
  | zero => exact ⟨f,by simpa using he.symm⟩
  | succ n ih =>
    rw [pow_succ',mul_assoc] at he
    obtain ⟨g,hg⟩ := h.cancel H hr (mul_mem (pow_mem (natCast_mem _ _) _) hu) he
    exact ih hg.symm

/-- p-adic approximation by finite polynomials inside the larger series ring. -/
def Restricted (j : W →+* D) (p : ℕ) (x a : D) : Prop :=
  ∀ d : ℕ, ∃ (f : W[X]) (b : D), b ∈ series j x ∧ a = ev j x f + p^d*b

theorem Restricted.mem {a : D} (ha : Restricted j p x a) : a ∈ series j x := by
  obtain ⟨f,b,hb,he⟩ := ha 0
  rw [he,pow_zero,one_mul]
  exact add_mem (ev_mem _) hb

theorem JointKernel.first (h : JointKernel r q p) (H : Coordinates j q p x)
    (hr : Reduction p q r) {a : D} (ha : Restricted j p x a)
    {u : D} (hu : u ∈ series j x) {n : ℕ} (he : a = p^n*u) :
    ∃ (g : W[X]) (b : D), b ∈ series j x ∧ u = ev j x g + p*b := by
  obtain ⟨f,b,hb,hf⟩ := ha (n+1)
  have ht : ev j x f = (p:D)^n*(u-p*b) := by
    rw [he,pow_succ,mul_assoc] at hf
    rw [mul_sub]
    exact (sub_eq_iff_eq_add.mpr hf).symm
  obtain ⟨g,hg⟩ := h.cancel_pow H hr (sub_mem hu (mul_mem (natCast_mem _ _) hb)) ht
  exact ⟨g,b,hb,sub_eq_iff_eq_add.mp hg⟩

end BUFM.Periods.ResidueIndex
end

end


-- SeriesSeparation
section


/-! # Separatedness for the p-adic filtration on all divided series -/

noncomputable section
namespace BUFM.Periods.ResidueIndex
open Polynomial Finset
open scoped Classical
set_option maxHeartbeats 1700000
universe u v w t
variable {W : Type u} [CommRing W] {D : Type v} [CommRing D]
    {p : ℕ} {j : W →+* D} {x : D} {q : W}

/-- The test in degree zero takes place on the quotient of W by q. -/
def AtOrigin (j : W →+* D) (p : ℕ) (x : D) : Prop :=
  ∀ a : W, (∀ n : ℕ, ∃ b : W, x ∣ j a - p^n*j b) → x ∣ j a

def Deep (j : W →+* D) (p : ℕ) (x a : D) : Prop :=
  ∀ n : ℕ, ∃ b ∈ series j x, a = p^n*b

theorem constant_term {a : D} (ha : a ∈ series j x) :
    ∃ w : W, x ∣ a - j w := by
  obtain ⟨f,hf⟩ := ha 1
  rw [pow_one,split f] at hf
  refine ⟨f.coeff 0,?_⟩
  convert dvd_add hf (dvd_mul_right x (ev j x f.divX)) using 1
  ring

theorem Deep.first {a : D} (ha : Deep j p x a) (hs : AtOrigin j p x) :
    x ∣ a := by
  obtain ⟨b,hb,e⟩ := ha 0
  rw [pow_zero,one_mul] at e
  obtain ⟨w,hw⟩ := constant_term (e.symm ▸ hb : a ∈ series j x)
  refine (dvd_sub_left ?_).mp hw
  apply hs
  intro n
  obtain ⟨c,hc,h⟩ := ha n
  obtain ⟨t,ht⟩ := constant_term hc
  refine ⟨t,?_⟩
  rw [h] at hw
  convert dvd_sub (dvd_mul_of_dvd_right ht ((p:D)^n)) hw using 1
  ring

variable [IsDomain D]

theorem Deep.shift (H : Coordinates j q p x) (hp : IsUnit (p:D))
    {a : D} (ha : Deep j p x (x*a)) : Deep j p x a := by
  intro n
  obtain ⟨b,hb,h⟩ := ha n
  have he : x ∣ b := by
    have h' : x ∣ (p:D)^n * b := ⟨a,h.symm⟩
    exact ((hp.pow n).dvd_mul_left).mp h'
  obtain ⟨c,rfl⟩ := he
  rw [mul_left_comm ((p:D)^n), mul_right_inj' H.nz] at h
  exact ⟨c,H.by_x hb,h⟩

theorem Deep.separated (H : Coordinates j q p x) (hp : IsUnit (p:D))
    (hs : AtOrigin j p x) (hx : ∀ a : D, (∀ n : ℕ, x^n ∣ a) → a = 0)
    {a : D} (ha : Deep j p x a) : a = 0 := by
  apply hx
  intro n
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    obtain ⟨b,rfl⟩ := ha.first hs
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih (ha.shift H hp))

omit [IsDomain D] in
theorem largest {a : D} (ha : a ∈ series j x) (hs : ¬Deep j p x a) :
    ∃ (n : ℕ) (u : D), u ∈ series j x ∧ a = p^n*u ∧
      ¬∃ b ∈ series j x, u = p*b := by
  let F : ℕ → Prop := fun n ↦ ¬ ∃ b ∈ series j x, a = p^n*b
  have ht : ∃ n, F n := not_forall.mp hs
  have hpos : Nat.find ht ≠ 0 := by
    intro h
    have e := Nat.find_spec ht
    rw [h] at e
    exact e ⟨a,ha,by simp⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hb : ¬ F m := Nat.find_min ht (by omega)
  obtain ⟨u,hu,he⟩ := not_not.mp hb
  refine ⟨m,u,hu,he,?_⟩
  rintro ⟨b,hb,rfl⟩
  have h := Nat.find_spec ht
  rw [hm] at h
  exact h ⟨b,hb,by rw [pow_succ,mul_assoc];exact he⟩

end BUFM.Periods.ResidueIndex
end

end


-- DominantDigit
section


/-! # Factoring a polynomial by a dominant multiplicative digit -/

noncomputable section
namespace BUFM.Periods.ResidueIndex
open Polynomial Finset
open scoped Classical
set_option maxHeartbeats 1700000
universe u v w t
variable {W : Type u} [CommRing W] {D : Type v} [CommRing D]
    {p : ℕ} {j : W →+* D} {x : D} {q : W}

variable {R : Type w} [CommRing R] {r : W →+* R}
variable {k : Type t} [Field k] {s : W →+* k} {S : Submonoid W} {π : W}

/-- The nonzero multiplicative digits in W are totally ordered by division.
The distinguished digit π divides to zero at the first reduction. -/
structure Digits (S : Submonoid W) (π : W) (j : W →+* D) (r : W →+* R) (s : W →+* k) : Prop where
  special : π ∈ S
  regular : ∀ b ∈ S, j b ≠ 0
  chain : ∀ a ∈ S, ∀ b ∈ S, ∃ c ∈ S, a = b*c ∨ b = a*c
  lift : ∀ w, r w ≠ 0 → ∃ b ∈ S, r w = r b ∧ ∃ c, π = b*c ∧ s c = 0

namespace Digits

theorem first (d : Digits S π j r s) (f : W[X]) (F : Finset ℕ) (h : F.Nonempty)
    (hf : ∀ i ∈ F, r (f.coeff i) ≠ 0) :
    ∃ (i : ℕ) (_ : i ∈ F) (a : W), a ∈ S ∧ r (f.coeff i) = r a ∧
      (∃ c, π = a*c ∧ s c = 0) ∧ ∀ e ∈ F, ∃ b, r (f.coeff e) = r (a*b) := by
  induction F using Finset.induction_on with
  | empty => simp at h
  | @insert i F hi ih =>
    obtain ⟨a,ha,he,hu⟩ := d.lift _ (hf i (mem_insert_self _ _))
    by_cases ht : F.Nonempty
    · obtain ⟨l,hl,b,hb,hg,hv,hk⟩ := ih ht (fun e h ↦ hf e (mem_insert_of_mem h))
      obtain ⟨c,_,hc|hc⟩ := d.chain a ha b hb
      · refine ⟨l,mem_insert_of_mem hl,b,hb,hg,hv,fun e h ↦ ?_⟩
        rcases mem_insert.mp h with rfl | h
        · exact ⟨c,by rw [he,hc]⟩
        · exact hk e h
      · refine ⟨i,mem_insert_self _ _,a,ha,he,hu,fun e h ↦ ?_⟩
        rcases mem_insert.mp h with rfl | h
        · exact ⟨1,by simpa using he⟩
        · obtain ⟨u,hu⟩ := hk e h
          exact ⟨c*u,by rw [hu,hc,mul_assoc]⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht,insert_empty_eq]
      refine ⟨i,mem_singleton_self i,a,ha,he,hu,fun e h ↦ ?_⟩
      rw [mem_singleton.mp h]
      exact ⟨1,by simpa using he⟩

def fromCoefficients (F : Finset ℕ) (f : ℕ → W) : W[X] :=
  ∑ i ∈ F, C (f i) * X^i

theorem fromCoefficients_coeff (F : Finset ℕ) (f : ℕ → W) (i : ℕ) :
    (fromCoefficients F f).coeff i = if i ∈ F then f i else 0 := by
  simp [fromCoefficients,finset_sum_coeff,coeff_C_mul_X_pow]

theorem factor (d : Digits S π j r s) {f : W[X]} (hf : f.map r ≠ 0) :
    ∃ a ∈ S, (∃ c, π = a*c ∧ s c = 0) ∧
      ∃ g : W[X], (f - C a*g).map r = 0 ∧ g.map s ≠ 0 := by
  let F := (f.map r).support
  have h (i : ℕ) : i ∈ F ↔ r (f.coeff i) ≠ 0 := by
    simp only [F,mem_support_iff,coeff_map]
  obtain ⟨l,hl,a,ha,he,hc,hb⟩ := d.first f F (support_nonempty.mpr hf)
    (fun i hi ↦ (h i).mp hi)
  have H (i : ℕ) : ∃ b, (i = l → b = 1) ∧ (i ∈ F → r (f.coeff i) = r (a*b)) := by
    by_cases e : i = l
    · exact ⟨1,fun _ ↦ rfl,fun _ ↦ by simpa [e] using he⟩
    by_cases e' : i ∈ F
    · obtain ⟨b,he'⟩ := hb i e'
      exact ⟨b,fun h ↦ (e h).elim,fun _ ↦ he'⟩
    · exact ⟨0,fun h ↦ (e h).elim,fun h ↦ (e' h).elim⟩
  choose b he' hb' using H
  refine ⟨a,ha,hc,fromCoefficients F b,?_,?_⟩
  · ext i
    rw [coeff_map,coeff_sub,coeff_C_mul,fromCoefficients_coeff,map_sub,coeff_zero,sub_eq_zero]
    by_cases hi : i ∈ F
    · rw [if_pos hi,hb' _ hi]
    · rw [if_neg hi, mul_zero,map_zero]
      exact not_ne_iff.mp (mt (h i).mpr hi)
  · intro hg
    have hl' := congrArg (fun P : k[X] ↦ P.coeff l) hg
    dsimp only at hl'
    rw [coeff_map,fromCoefficients_coeff,if_pos hl,he' _ rfl,map_one,coeff_zero] at hl'
    exact one_ne_zero hl'

end Digits

end BUFM.Periods.ResidueIndex
end

end


-- ExtractDigit
section


/-! # Removal of all powers of p and reduction to a nonzero residue polynomial -/

noncomputable section
namespace BUFM.Periods.ResidueIndex
open Polynomial Finset
open scoped Classical
set_option maxHeartbeats 1700000
universe u v w t
variable {W : Type u} [CommRing W] {D : Type v} [CommRing D]
    {p : ℕ} {j : W →+* D} {x : D} {q : W}

variable {R : Type w} [CommRing R] {r : W →+* R}
variable {k : Type t} [Field k] {s : W →+* k} {S : Submonoid W} {π : W}
variable [IsDomain D]

structure Setup (S : Submonoid W) (π : W) (j : W →+* D) (r : W →+* R) (s : W →+* k)
    (p : ℕ) (q : W) (x : D) : Prop where
  coordinates : Coordinates j q p x
  digits : Digits S π j r s
  reduction : Reduction p q r
  kernel : JointKernel r q p
  residue : Reduction p q s
  relation : j π = p * (1-x)
  unit : IsUnit (p:D)
  origin : AtOrigin j p x
  separated : ∀ a : D, (∀ n : ℕ, x^n ∣ a) → a = 0

/-- Multiplying by a power of 1-x clears the denominators introduced
by extracting the digit z. The polynomial retains the order at 1. -/
structure Factor (S : Submonoid W) (j : W →+* D) (s : W →+* k) (x a : D) where
  n : ℕ
  z : W
  hz : z ∈ S
  b : D
  P : k[X]
  identity : a * (1-x)^n = j z * b
  residue : Residual j x s b P
  ne : P ≠ 0

theorem poly_ne : (1-X : k[X]) ≠ 0 := by
  intro h
  have he := congrArg (fun P : k[X] ↦ P.coeff 0) h
  simp at he

namespace Setup
variable (M : Setup S π j r s p q x)

include M

theorem primitive {u : D} (f : W[X]) (b : D) (hb : b ∈ series j x)
    (he : u = ev j x f + p*b) (hu : ¬∃ t ∈ series j x, u = p*t) :
    Nonempty (Factor S j s x u) := by
  have hn : f.map r ≠ 0 := by
    intro h
    obtain ⟨g,hg⟩ := M.kernel.polynomial M.coordinates h
    exact hu ⟨ev j x g+b,add_mem (ev_mem _) hb,by rw [he,hg,mul_add]⟩
  obtain ⟨a,ha,⟨c,hc,hs⟩,g,hg,hg'⟩ := M.digits.factor hn
  obtain ⟨t,ht⟩ := M.kernel.polynomial M.coordinates hg
  rw [map_sub,map_mul,evC,sub_eq_iff_eq_add] at ht
  have h₁ : (p:D)*(1-x) = j a*j c := by rw [←M.relation,hc,map_mul]
  have h₂ : Residual j x s (j c*(ev j x t+b)) 0 :=
    Residual.kills hs (add_mem (ev_mem _) hb)
  refine ⟨⟨1,a,ha,ev j x g*(1-x)+j c*(ev j x t+b),g.map s*(1-X),?_,?_,
    mul_ne_zero hg' poly_ne⟩⟩
  · rw [he,ht,pow_one]
    calc
      _ = j a * (ev j x g * (1-x)) + ↑p*(1-x)*(ev j x t+b) := by ring
      _ = _ := by rw [h₁];ring
  · simpa only [add_zero] using ((Residual.exact_eval g).mul Residual.complement).add h₂

theorem factor {a : D} (ha : Restricted j p x a) (hne : a ≠ 0) :
    Nonempty (Factor S j s x a) := by
  have hd : ¬Deep j p x a :=
    fun h ↦ hne (h.separated M.coordinates M.unit M.origin M.separated)
  obtain ⟨n,u,hu,he,hp⟩ := largest ha.mem hd
  obtain ⟨g,b,hb,hg⟩ := M.kernel.first M.coordinates M.reduction ha hu he
  obtain ⟨f⟩ := M.primitive g b hb hg hp
  refine ⟨⟨n+f.n,π^n*f.z,mul_mem (pow_mem M.digits.special _) f.hz,f.b,f.P,
    ?_,f.residue,f.ne⟩⟩
  rw [he,pow_add,map_mul,map_pow,M.relation,mul_pow, mul_assoc _ (j f.z),←f.identity]
  ring

end Setup

end BUFM.Periods.ResidueIndex
end

end


-- IntegerIndex
section


/-! # The order of the reduced polynomial at one -/

noncomputable section
namespace BUFM.Periods.ResidueIndex
open Polynomial Finset
open scoped Classical
set_option maxHeartbeats 1700000
universe u v w t
variable {W : Type u} [CommRing W] {D : Type v} [CommRing D]
    {p : ℕ} {j : W →+* D} {x : D} {q : W}

variable {R : Type w} [CommRing R] {r : W →+* R}
variable {k : Type t} [Field k] {s : W →+* k} {S : Submonoid W} {π : W}
variable {a b : D}

theorem multiplicity_one : rootMultiplicity (1:k) (1-X) = 1 := by
  have e : (1-X : k[X]) = C (-1) * (X-C 1) := by simp [neg_sub]
  have h := poly_ne (k:=k)
  rw [e] at h ⊢
  rw [rootMultiplicity_mul h,rootMultiplicity_C,rootMultiplicity_X_sub_C_self,zero_add]

theorem multiplicity_power (n : ℕ) :
    rootMultiplicity (1:k) ((1-X)^n) = n := by
  induction n with
  | zero => rw [pow_zero,←map_one (C (R:=k)),rootMultiplicity_C]
  | succ n ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ poly_ne) poly_ne),
      ih,multiplicity_one]

namespace Factor

def index (f : Factor S j s x a) : ℤ := f.n - (rootMultiplicity 1 f.P : ℤ)

def product (f : Factor S j s x a) (g : Factor S j s x b) : Factor S j s x (a*b) where
  n := f.n + g.n
  z := f.z * g.z
  hz := mul_mem f.hz g.hz
  b := f.b * g.b
  P := f.P * g.P
  identity := by
    rw [pow_add,mul_mul_mul_comm a b,f.identity,g.identity,map_mul,mul_mul_mul_comm]
  residue := f.residue.mul g.residue
  ne := mul_ne_zero f.ne g.ne

theorem product_index (f : Factor S j s x a) (g : Factor S j s x b) :
    (f.product g).index = f.index + g.index := by
  simp only [index,product,rootMultiplicity_mul (mul_ne_zero f.ne g.ne),Nat.cast_add]
  ring

def atPrime (H : Setup S π j r s p q x) : Factor S j s x p :=
  ⟨1,π,H.digits.special,1,1,by rw [pow_one,H.relation,mul_one],Residual.one,one_ne_zero⟩

theorem prime_index (H : Setup S π j r s p q x) : (atPrime H).index = 1 := by
  change (1:ℕ) - (rootMultiplicity (1:k) (1:k[X]) : ℤ) = (1:ℤ)
  rw [← map_one (C (R:=k)),rootMultiplicity_C]
  simp

variable [IsDomain D] (M : Setup S π j r s p q x)
include M

theorem compare (f g : Factor S j s x a) (c : W) (he : f.z = g.z*c) :
    f.index = g.index := by
  have h : j c * (f.b * (1-x)^g.n) = g.b * (1-x)^f.n := by
    apply mul_left_cancel₀ (M.digits.regular _ g.hz)
    rw [←mul_assoc,←map_mul,←he,←mul_assoc,←mul_assoc (j g.z),←f.identity,←g.identity]
    ring
  have hf := (Residual.scalar (j:=j) (x:=x) (r:=s) c).mul
    (f.residue.mul (Residual.complement.pow g.n))
  have hg := g.residue.mul (Residual.complement.pow f.n)
  rw [h] at hf
  have e := Residual.unique M.coordinates M.residue hf hg
  have hn : C (s c)*(f.P*(1-X)^g.n) ≠ 0 := by
    rw [e]
    exact mul_ne_zero g.ne (pow_ne_zero _ poly_ne)
  have ht := congrArg (rootMultiplicity 1) e
  rw [rootMultiplicity_mul hn,rootMultiplicity_C,zero_add,
      rootMultiplicity_mul (mul_ne_zero f.ne (pow_ne_zero _ poly_ne)),
      rootMultiplicity_mul (mul_ne_zero g.ne (pow_ne_zero _ poly_ne)),
      multiplicity_power,multiplicity_power] at ht
  unfold index
  omega

theorem unique (f g : Factor S j s x a) : f.index = g.index := by
  obtain ⟨c,_,h|h⟩ := M.digits.chain _ f.hz _ g.hz
  · exact compare M f g c h
  · exact (compare M g f c h).symm

end Factor

end BUFM.Periods.ResidueIndex
end

end


-- FractionIndex
section



/-! # A normalized integer homomorphism on the group of nonzero fractions -/

noncomputable section
namespace BUFM.Periods.ResidueIndex
open Polynomial Finset
open scoped Classical
set_option maxHeartbeats 1700000
universe u v w t
variable {W : Type u} [CommRing W] {D : Type v} [CommRing D]
    {p : ℕ} {j : W →+* D} {x : D} {q : W}

variable {R : Type w} [CommRing R] {r : W →+* R}
variable {k : Type t} [Field k] {s : W →+* k} {S : Submonoid W} {π : W}
variable [IsDomain D]

variable {Y : Type*} [Field Y] {i : D →+* Y} {a b : Y} {n m : ℤ}

/-- A multiplicative integer invariant, no condition on addition. -/
structure IntegerOrder (F : Subfield Y) (p : ℕ) where
  value : Y → ℤ
  product : ∀ {a b : Y}, a ∈ F → b ∈ F → a ≠ 0 → b ≠ 0 →
    value (a*b) = value a + value b
  prime : value p = 1

def Measured (S : Submonoid W) (j : W →+* D) (s : W →+* k)
    (x : D) (i : D →+* Y) (a : Y) (n : ℤ) : Prop :=
  ∃ (u v : D) (f : Factor S j s x u) (g : Factor S j s x v),
    a * i v = i u ∧ n = f.index - g.index

namespace Measured

theorem product (ha : Measured S j s x i a n) (hb : Measured S j s x i b m) :
    Measured S j s x i (a*b) (n+m) := by
  obtain ⟨u,v,f,g,ha,rfl⟩ := ha
  obtain ⟨t,w,c,d,hb,rfl⟩ := hb
  refine ⟨_,_,f.product c,g.product d,?_,?_⟩
  · rw [map_mul,map_mul,mul_mul_mul_comm a b,ha,hb]
  · rw [Factor.product_index,Factor.product_index]
    ring

theorem unique (H : Setup S π j r s p q x) (hi : Function.Injective i)
    (ha : Measured S j s x i a n) (hb : Measured S j s x i a m) : n = m := by
  obtain ⟨u,v,f,g,ha,rfl⟩ := ha
  obtain ⟨t,w,c,d,hb,rfl⟩ := hb
  have h : u*w = t*v := by
    apply hi
    rw [map_mul,map_mul,←ha,←hb]
    ring
  have same {a b : D} (A : Factor S j s x a) (B : Factor S j s x b) (he : a=b) :
      A.index = B.index := by subst b;exact A.unique H B
  have he := same (f.product d) (c.product g) h
  rw [Factor.product_index,Factor.product_index] at he
  omega

theorem atPrime (H : Setup S π j r s p q x) : Measured S j s x i p 1 := by
  let f : Factor S j s x 1 := ⟨0,1,S.one_mem,1,1,by simp,Residual.one,one_ne_zero⟩
  have h : f.index = 0 := by
    change ((0:ℕ):ℤ) - (rootMultiplicity (1:k) (1:k[X]) : ℤ) = 0
    rw [←map_one (C (R:=k)),rootMultiplicity_C]
    simp
  exact ⟨_,_,Factor.atPrime H,f,by rw [map_one,map_natCast,mul_one],
    by rw [Factor.prime_index,h,sub_zero]⟩

theorem exists_measure (H : Setup S π j r s p q x) (F : Subring Y)
    (hf : ∀ u ∈ F, ∃ t, i t = u ∧ Restricted j p x t)
    (ha : a ∈ Subfield.closure (F : Set Y)) (hna : a ≠ 0) :
    ∃ n, Measured S j s x i a n := by
  rw [Subfield.mem_closure_iff,Subring.closure_eq] at ha
  obtain ⟨a,ha,b,hb,rfl⟩ := ha
  obtain ⟨u,rfl,hu⟩ := hf a ha
  obtain ⟨v,rfl,hv⟩ := hf b hb
  have hv' : i v ≠ 0 := fun h ↦ hna (by rw [h,div_zero])
  obtain ⟨f⟩ := H.factor hu (fun h ↦ hna (by rw [h,map_zero,zero_div]))
  obtain ⟨g⟩ := H.factor hv (fun h ↦ hv' (by rw [h,map_zero]))
  exact ⟨_,_,_,f,g,div_mul_cancel₀ _ hv',rfl⟩

end Measured

def Setup.order (H : Setup S π j r s p q x) (hi : Function.Injective i)
    (F : Subring Y) (hf : ∀ u ∈ F, ∃ t, i t = u ∧ Restricted j p x t) :
    IntegerOrder (Subfield.closure (F : Set Y)) p := by
  let v (a : Y) := if h : ∃ n, Measured S j s x i a n then h.choose else (0:ℤ)
  have spec (a : Y) (h : ∃ n, Measured S j s x i a n) : Measured S j s x i a (v a) := by
    dsimp only [v]
    rw [dif_pos h]
    exact h.choose_spec
  refine ⟨v,?_,Measured.unique H hi (spec p ⟨1,Measured.atPrime H⟩) (Measured.atPrime H)⟩
  intro a b ha hb hna hnb
  have e := (spec _ (Measured.exists_measure H F hf ha hna)).product
    (spec _ (Measured.exists_measure H F hf hb hnb))
  exact Measured.unique H hi (spec _ ⟨_,e⟩) e

end BUFM.Periods.ResidueIndex
end

end


-- DivisibleUnits
section



/-! # Divisible principal units have integer order zero -/

noncomputable section
namespace BUFM.Periods.ResidueIndex
open Polynomial Finset
open scoped Classical
set_option maxHeartbeats 1700000
universe u v w t
variable {W : Type u} [CommRing W] {D : Type v} [CommRing D]
    {p : ℕ} {j : W →+* D} {x : D} {q : W}

variable {Y Z : Type*} [Field Y] [Field Z] {F : Subfield Y}
namespace IntegerOrder
variable (v : IntegerOrder F p)

def comap (f : Z →+* Y) : IntegerOrder (F.comap f) p where
  value a := v.value (f a)
  product ha hb hna hnb := by
    rw [map_mul]
    exact v.product ha hb ((map_ne_zero_iff f f.injective).mpr hna)
      ((map_ne_zero_iff f f.injective).mpr hnb)
  prime := by rw [map_natCast,v.prime]

theorem one : v.value 1 = 0 := by
  have h := v.product F.one_mem F.one_mem one_ne_zero one_ne_zero
  rw [mul_one] at h
  omega

theorem pow {a : Y} (ha : a ∈ F) (hn : a ≠ 0) (d : ℕ) :
    v.value (a^d) = d * v.value a := by
  induction d with
  | zero => simp only [pow_zero,v.one,Nat.cast_zero,zero_mul]
  | succ d ih =>
    rw [pow_succ,v.product (pow_mem ha d) ha (pow_ne_zero _ hn) hn,ih,Nat.cast_succ]
    ring

theorem kills {a : Y} (ha : a ≠ 0)
    (h : ∀ t : ℕ, ∃ u ∈ F, u^(p*t+1) = a) (hp : 0 < p) :
    v.value a = 0 := by
  by_contra he
  let t := (v.value a).natAbs
  obtain ⟨u,hu,hz⟩ := h t
  have hn : u ≠ 0 := by
    intro e
    rw [e,zero_pow (Nat.succ_ne_zero _)] at hz
    exact ha hz.symm
  have hf := v.pow hu hn (p*t+1)
  rw [hz] at hf
  have hd : ((p*t+1:ℕ):ℤ) ∣ v.value a := ⟨_,hf⟩
  have hb := Int.natAbs_le_of_dvd_ne_zero hd he
  rw [Int.natAbs_natCast] at hb
  have hle := Nat.le_mul_of_pos_left t hp
  exact (Nat.not_succ_le_self _) (hb.trans hle)

end IntegerOrder

end BUFM.Periods.ResidueIndex
end

end


-- RestrictedSeries
section


/-! # Restricted series from compatible polynomial prefixes -/

noncomputable section
namespace BUFM.Periods.ResidueIndex
open Polynomial Finset
open scoped Classical
set_option maxHeartbeats 1700000
universe u v w t
variable {W : Type u} [CommRing W] {D : Type v} [CommRing D]
    {p : ℕ} {j : W →+* D} {x : D} {q : W}

def prefixSum (b : ℕ → W) (n : ℕ) : W[X] := ∑ i ∈ range n, C (b i) * X^i

theorem tail_dvd {b : ℕ → W} {d N m : ℕ} (h : ∀ i ≥ N, (p:W)^d ∣ b i) (hm : N ≤ m) :
    (p:W[X])^d ∣ prefixSum b m - prefixSum b N := by
  rw [prefixSum,prefixSum, ← Finset.sum_sdiff_eq_sub (range_mono hm)]
  apply Finset.dvd_sum
  intro i hi
  have hh := map_dvd C (h i (le_of_not_gt (fun e ↦ (mem_sdiff.mp hi).2 (mem_range.mpr e))))
  rw [map_pow,map_natCast] at hh
  exact dvd_mul_of_dvd_left hh _

theorem of_prefixes {b : ℕ → W} (hp : IsUnit (p:D))
    (hb : ∀ d : ℕ, ∃ N : ℕ, ∀ i ≥ N, (p:W)^d ∣ b i)
    {a : D} (ha : ∀ n : ℕ, x^n ∣ a - ev j x (prefixSum b n)) :
    Restricted j p x a := by
  intro d
  obtain ⟨N,hN⟩ := hb d
  obtain ⟨u,hu⟩ := (show (p:D)^d ∣ a - ev j x (prefixSum b N) from (hp.pow d).dvd)
  refine ⟨prefixSum b N,u,?_,(sub_eq_iff_eq_add'.mp hu)⟩
  intro n
  let m := max N n
  obtain ⟨f,hf⟩ := tail_dvd hN (show N ≤ m from le_max_left _ _)
  have hn := (pow_dvd_pow x (show n ≤ m from le_max_right _ _)).trans (ha m)
  refine ⟨f,((hp.pow d).dvd_mul_left).mp ?_⟩
  rw [mul_sub,← hu,← map_natCast (ev j x),← map_pow,← map_mul,←hf,map_sub]
  simpa using hn

end BUFM.Periods.ResidueIndex
end

end


-- DividedExpansion
section



/-! # Convergent divided powers have restricted coefficients in the divided parameter -/

noncomputable section
namespace BUFM.Periods.ResidueIndex
open Polynomial Finset
open scoped Classical
set_option maxHeartbeats 1700000
universe u v w t
variable {W : Type u} [CommRing W] {D : Type v} [CommRing D]
    {p : ℕ} {j : W →+* D} {x : D} {q : W}

variable {E : Type w} [Field E] [CharZero E] {O : Subring E}
    {ι : W →+* E} {j₀ : W →+* O} {u : O} {a : E} {f : ℕ → W}

theorem expanded (hp : IsUnit (p:O)) (he : ∀ b, (j₀ b).val = ι b)
    (hq : ι q = p * u.val)
    (ht : ∀ i : ℕ, (p:E)^i / (i.factorial:E) ∈ ι.range)
    (hf : SeriesRing.Null p f) (ha : SeriesRing.Expands O ι q f a) :
    Restricted j₀ p u ⟨a,ha.mem⟩ := by
  choose t h using ht
  apply of_prefixes (b:=fun i ↦ f i * t i) hp
  · intro d
    obtain ⟨N,hN⟩ := hf d
    exact ⟨N,fun i hi ↦ dvd_mul_of_dvd_left (hN i hi) _⟩
  intro n
  obtain ⟨z,hz,hz'⟩ := ha n
  refine ⟨(p:O)^n * ⟨z,hz⟩,?_⟩
  apply (show Function.Injective O.subtype from Subtype.val_injective)
  rw [map_sub,map_mul,map_mul,map_pow,map_pow,map_natCast]
  have hs : O.subtype (ev j₀ u (prefixSum (fun i ↦ f i * t i) n)) =
      ∑ i ∈ range n, SeriesRing.term ι q f i := by
    rw [prefixSum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,evC,map_pow,evX,map_mul,map_pow]
    change (j₀ (f i * t i)).val * u.val ^ i = _
    rw [he,map_mul,h,SeriesRing.term,hq,mul_pow]
    ring
  rw [hs]
  change a - _ = u.val ^ n * (_ * z)
  rw [hz',add_sub_cancel_left,hq,mul_pow]
  ring

end BUFM.Periods.ResidueIndex
end

end


-- ResidueTorsion
section









/-! # Detecting torsion of finite modules by fibre dimensions -/
noncomputable section
namespace BUFM.FibreDimension
open Module Submodule TensorProduct
open scoped TensorProduct nonZeroDivisors
universe u v w
set_option maxHeartbeats 950000
variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

theorem zero_of_residues [Module.Finite R M]
    (h : ∀ I : Ideal R, ∀ _ : I.IsMaximal,
      Subsingleton ((R ⧸ I) ⊗[R] M)) : Subsingleton M := by
  have ht : Module.annihilator R M = ⊤ := by
    by_contra hnt
    obtain ⟨I,hI,he⟩ := Ideal.exists_le_maximal _ hnt
    have hq : Subsingleton (M ⧸ (I • (⊤ : Submodule R M))) :=
      (quotTensorEquivQuotSMul M I).toEquiv.subsingleton_congr.mp (h I hI)
    have hs := (Submodule.Quotient.subsingleton_iff _).mp hq
    obtain ⟨r,hr,hh⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I
      (⊤ : Submodule R M) Module.Finite.fg_top (fun x _ ↦ hs x)
    have hir := he (Module.mem_annihilator.mpr fun x ↦ hh x mem_top)
    have ho : 1 ∈ I := by simpa only [sub_sub_cancel] using I.sub_mem hir hr
    exact hI.ne_top ((Ideal.eq_top_iff_one I).mpr ho)
  have ho := Module.mem_annihilator.mp (show (1:R) ∈ Module.annihilator R M by rw [ht]; exact mem_top)
  have hz (x : M) : x = 0 := (one_smul R x).symm.trans (ho x)
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

variable [IsDomain R]

theorem generic_zero (T : Type v) [AddCommGroup T] [Module R T] (ht : IsTorsion R T)
    (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K] :
    Subsingleton (K ⊗[R] T) := by
  have hz (z : K ⊗[R] T) : z = 0 := by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | add x y hx hy => rw [hx,hy,add_zero]
    | tmul x y =>
      obtain ⟨a,ha⟩ := @ht y
      have he : a.val • (x ⊗ₜ[R] y) = 0 := by
        rw [← TensorProduct.tmul_smul]
        change x ⊗ₜ[R] (a • y) = 0
        rw [ha,tmul_zero]
      rw [← IsScalarTower.algebraMap_smul K a.val] at he
      exact (smul_eq_zero.mp he).resolve_left
        (map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R K) a.property)
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

omit [IsDomain R] in
theorem split (L : Submodule R M) [Module.Projective R (M ⧸ L)] :
    Nonempty (M ≃ₗ[R] L × (M ⧸ L)) := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property _ LinearMap.id L.mkQ_surjective
  have sec (y : M ⧸ L) : L.mkQ (s y) = y := DFunLike.congr_fun hs y
  let f := L.subtype.coprod s
  have eq (x : L × (M ⧸ L)) : L.mkQ (f x) = x.2 := by
    rw [show f x = x.1.val + s x.2 from rfl,map_add,sec]
    have hx : L.mkQ x.1.val = 0 := (Submodule.Quotient.mk_eq_zero _).mpr x.1.property
    rw [hx,zero_add]
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x,y⟩ ⟨x',y'⟩ h
      have e : y = y' := (eq (x,y)).symm.trans ((congrArg L.mkQ h).trans (eq (x',y')))
      subst y'
      exact Prod.ext (Subtype.ext (add_right_cancel (show x.val + s y = x'.val + s y from h))) rfl
    intro z
    have hz : z - s (L.mkQ z) ∈ L := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change L.mkQ (z - s (L.mkQ z)) = 0
      rw [map_sub,sec,sub_self]
    exact ⟨(⟨_,hz⟩,L.mkQ z),sub_add_cancel _ _⟩
  exact ⟨(LinearEquiv.ofBijective f hf).symm⟩

end BUFM.FibreDimension
end

end


-- ConstantFibres
section




/-! # Finite modules with constant fibre dimension on a principal ideal domain -/
noncomputable section
namespace BUFM.FibreDimension
open Module Submodule TensorProduct
open scoped TensorProduct
universe u v w
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 380000
variable {R : Type u} [CommRing R] [IsDomain R]
  {M : Type v} [AddCommGroup M] [Module R M]

omit [IsDomain R] in
theorem finite_change [Module.Finite R M] (K : Type w) [Field K] [Algebra R K] :
    Module.Finite K (K ⊗[R] M) := by
  classical
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R:=R) (M:=M)
  exact ⟨⟨s.image (TensorProduct.mk R K M 1),by
    rw [Finset.coe_image,← Submodule.baseChange_span,hs,Submodule.baseChange_top]⟩⟩

theorem rank_sum [IsPrincipalIdealRing R] {T Q : Type v} [AddCommGroup T] [Module R T] [Module.Finite R T]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Free R Q]
    (e : M ≃ₗ[R] T × Q) (K : Type w) [Field K] [Algebra R K] :
    finrank K (K ⊗[R] M) = finrank K (K ⊗[R] T) + finrank R Q := by
  haveI := finite_change (M:=T) (R:=R) K
  haveI := finite_change (M:=Q) (R:=R) K
  let j := (AlgebraTensorModule.congr (LinearEquiv.refl K K) e).trans (prodRight R K K T Q)
  rw [j.finrank_eq,Module.finrank_prod,Module.finrank_baseChange (M':=Q)]

/-- It suffices to have an upper bound, only on the total dimension. -/
def Bound (R : Type u) [CommRing R] [IsDomain R] (M : Type v) [AddCommGroup M] [Module R M] :
    Prop :=
  ∀ (I : Ideal R) [I.IsMaximal], finrank (R ⧸ I) ((R ⧸ I) ⊗[R] M) ≤
    finrank (FractionRing R) (FractionRing R ⊗[R] M)

theorem Bound.free [IsPrincipalIdealRing R] [Module.Finite R M] (h : Bound R M) :
    Module.Free R M := by
  let L := torsion R M
  haveI := isNoetherian_submodule' L
  haveI : Module.Finite R L := inferInstance
  haveI : Module.Finite R (M ⧸ L) := Module.Finite.of_surjective _ L.mkQ_surjective
  haveI : NoZeroSMulDivisors R (M ⧸ L) := by unfold L; infer_instance
  haveI : Module.Free R (M ⧸ L) := Module.free_of_finite_type_torsion_free'
  obtain ⟨e⟩ := split L
  haveI : Subsingleton (FractionRing R ⊗[R] L) :=
    generic_zero L (torsion_isTorsion) _
  have hs : Subsingleton L := by
    apply zero_of_residues (R:=R)
    intro I hI
    letI : Field (R ⧸ I) := Ideal.Quotient.field _
    haveI := finite_change (M:=L) (R:=R) (R ⧸ I)
    have hh := h I
    have hz : finrank (FractionRing R) (FractionRing R ⊗[R] L) = 0 :=
      Module.finrank_zero_iff.mpr inferInstance
    rw [rank_sum e (R ⧸ I),rank_sum e (FractionRing R),hz,zero_add] at hh
    exact Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero
      (Nat.le_of_add_le_add_right (hh.trans_eq (Nat.zero_add _).symm)))
  have hzero : L = ⊥ := by
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    exact congrArg Subtype.val (hs.elim (⟨x,hx⟩ : L) 0)
  haveI : NoZeroSMulDivisors R M := noZeroSMulDivisors_iff_torsion_eq_bot.mpr hzero
  exact Module.free_of_finite_type_torsion_free'

end BUFM.FibreDimension
end

end


-- PrincipalFibre
section



/-! # From the exact sequence for a principal fibre to freeness

A map into a vector space of the generic dimension suffices. We do not
need surjectivity on a special fibre, or any semicontinuity input.
-/
noncomputable section
namespace BUFM.FibreDimension
open Module Submodule TensorProduct
open scoped TensorProduct
universe u v
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

theorem lift_injective (I : Ideal R) {b : ℕ} (f : M →ₗ[R] (Fin b → R ⧸ I))
    (a : R) (ha : a ∈ I) (he : ∀ x, f x = 0 → ∃ y : M, a • y = x) :
    Function.Injective (f.liftBaseChange (R ⧸ I)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  let e := quotTensorEquivQuotSMul M I
  obtain ⟨v,hv⟩ := e.symm.surjective z
  obtain ⟨x,hx⟩ := (I • (⊤ : Submodule R M)).mkQ_surjective v
  have eq : z = (1:R ⧸ I) ⊗ₜ[R] x := hv.symm.trans (congrArg e.symm hx.symm)
  rw [eq,LinearMap.liftBaseChange_one_tmul] at hz
  obtain ⟨y,rfl⟩ := he x hz
  have hq : Submodule.Quotient.mk (p:=I • (⊤ : Submodule R M)) (a • y) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ha mem_top)
  exact (hv.symm.trans (congrArg e.symm hx.symm)).trans ((congrArg e.symm hq).trans (map_zero _))

variable [IsDomain R]

/-- On every closed fibre use the middle exactness for multiplication by
a local equation, in coordinates on the total geometric cohomology. -/
def FibreSequence (R : Type u) [CommRing R] [IsDomain R] (M : Type v) [AddCommGroup M]
    [Module R M] : Prop :=
  let b := finrank (FractionRing R) (FractionRing R ⊗[R] M)
  ∀ (I : Ideal R) [I.IsMaximal], ∃ (a : R) (_ : a ∈ I) (f : M →ₗ[R] (Fin b → R ⧸ I)),
    ∀ x, f x = 0 → ∃ y : M, a • y = x

theorem FibreSequence.bound (h : FibreSequence R M) : Bound R M := by
  intro I hI
  letI : Field (R ⧸ I) := Ideal.Quotient.field _
  obtain ⟨a,ha,f,hf⟩ := h I
  have he := LinearMap.finrank_le_finrank_of_injective (lift_injective I f a ha hf)
  simpa only [Module.finrank_pi,Fintype.card_fin] using he

theorem FibreSequence.free [IsPrincipalIdealRing R] [Module.Finite R M] (h : FibreSequence R M) :
    Module.Free R M := h.bound.free

end BUFM.FibreDimension
end

end
