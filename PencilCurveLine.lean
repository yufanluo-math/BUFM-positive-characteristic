import PencilCurveSplit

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
variable {A B : k}
variable [NeZero m] (h : A^m+B^m=1) (ha : A ≠ 0) (hb : B ≠ 0)

def lineEq (A B : k) (m : ℕ) : k[X][X] := C (C (A^m))*X^m+C (C (B^m))*(X-C X)^m-1

theorem line_le (A B : k) : (lineEq A B m).natDegree ≤ m := by
  apply (natDegree_sub_le _ _).trans
  apply max_le ((natDegree_add_le _ _).trans (max_le _ _))
  · simp
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow,natDegree_X_sub_C,mul_one])

include h in
theorem line_top : (lineEq A B m).coeff m = 1 := by
  have hp := ((monic_X_sub_C (X:k[X])).pow m).coeff_natDegree
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hp
  rw [lineEq,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,hp,coeff_X_pow,if_pos rfl,
    mul_one,mul_one,←map_add,h,map_one,coeff_one,if_neg (NeZero.ne m),sub_zero]

include h in
theorem line_monic : (lineEq A B m).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one m (line_le A B) (line_top h)

include h in
theorem line_degree : (lineEq A B m).natDegree = m :=
  natDegree_eq_of_le_of_coeff_ne_zero (line_le A B) (by rw [line_top h]; exact one_ne_zero)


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
variable {A B : k}
variable [NeZero m] (h : A^m+B^m=1) (ha : A ≠ 0) (hb : B ≠ 0)

abbrev LineAt (A B : k) (m : ℕ) := AdjoinRoot (lineEq A B m)
def constL (A B : k) (m : ℕ) : k →+* LineAt A B m := (AdjoinRoot.of (lineEq A B m)).comp C
def rootL (A B : k) (m : ℕ) : LineAt A B m := root (lineEq A B m)
def timeL (A B : k) (m : ℕ) : LineAt A B m := AdjoinRoot.of (lineEq A B m) X

def fromRing (A B : k) (m : ℕ) : RingAt k m →+* LineAt A B m :=
  point (constL A B m) (constL A B m A * rootL A B m)
    (constL A B m B * (rootL A B m - timeL A B m)) (by
      have e := eval₂_root (lineEq A B m)
      conv at e => lhs; arg 3; unfold lineEq
      rw [eval₂_sub,eval₂_add, eval₂_mul,eval₂_mul,eval₂_C,eval₂_C,eval₂_pow,eval₂_pow,
        eval₂_sub,eval₂_X,eval₂_C,eval₂_one,sub_eq_zero] at e
      rw [mul_pow,mul_pow,←map_pow,←map_pow]
      exact e)

def axis (A : k) (m : ℕ) : RingAt k m := base k m A⁻¹ * x k m
def path (A B : k) (m : ℕ) : RingAt k m := axis A m - base k m B⁻¹ * y k m

theorem fact {E : Type*} [CommRing E] (j : k →+* E) {c : k} (hc : c ≠ 0) (z : E) :
    j c * (j c⁻¹ * z) = z := by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc,map_one,one_mul]

def toRing (ha : A ≠ 0) (hb : B ≠ 0) : LineAt A B m →+* RingAt k m :=
  AdjoinRoot.lift (f:=lineEq A B m) (eval₂RingHom (base k m) (path A B m)) (axis A m)
  (by
    rw [lineEq,eval₂_sub,eval₂_add, eval₂_mul,eval₂_mul,eval₂_C,eval₂_C,eval₂_pow,eval₂_pow,
      eval₂_sub,eval₂_X,eval₂_C,eval₂_one,sub_eq_zero]
    have c (u : k) : eval₂RingHom (base k m) (path A B m) (C u) = base k m u := eval₂_C _ _
    have d : eval₂RingHom (base k m) (path A B m) X = path A B m := eval₂_X _ _
    simp only [c,d]
    simp only [path,sub_sub_cancel,axis,map_pow,←mul_pow,
      fact _ ha,fact _ hb,curve])


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.line_degree
