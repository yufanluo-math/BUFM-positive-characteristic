import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Ideal.Norm.RelNorm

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

def equation (R : Type u) [CommRing R] (m : ℕ) : R[X][X] := X^m - C (1-X^m)

abbrev RingAt (R : Type u) [CommRing R] (m : ℕ) := AdjoinRoot (equation R m)

variable (R m)
def x : RingAt R m := AdjoinRoot.of (equation R m) X
def y : RingAt R m := root (equation R m)

theorem curve : x R m ^ m + y R m ^ m = 1 := by
  have h := eval₂_root (equation R m)
  change eval₂ (AdjoinRoot.of (equation R m)) (y R m) (X^m-C (1-X^m)) = 0 at h
  rw [eval₂_sub,eval₂_X_pow,eval₂_C,map_sub,map_one,map_pow,sub_eq_zero] at h
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp h.symm).symm

theorem monic [NeZero m] : (equation R m).Monic :=
  monic_X_pow_sub_C _ (NeZero.ne _)

theorem degree [Nontrivial R] : (equation R m).natDegree = m :=
  natDegree_X_pow_sub_C

def base : R →+* RingAt R m := (AdjoinRoot.of (equation R m)).comp C

theorem base_eq : base R m = algebraMap R (RingAt R m) := by
  rw [AdjoinRoot.algebraMap_eq']
  rfl

variable {R m}

def point (j : R →+* S) (a b : S) (h : a^m + b^m = 1) :
    RingAt R m →+* S :=
  AdjoinRoot.lift (f:=equation R m) (eval₂RingHom j a) b (by
    rw [equation,eval₂_sub,eval₂_X_pow,eval₂_C,map_sub,map_one,map_pow,show eval₂RingHom j a X = a from eval₂_X _ _,
      sub_eq_zero]
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h))

variable (j : R →+* S) (a b : S) (h : a^m+b^m=1)

@[simp] theorem point_x : point j a b h (x R m) = a := by
  rw [point,x,lift_of,show eval₂RingHom j a X = a from eval₂_X _ _]

@[simp] theorem point_y : point j a b h (y R m) = b := lift_root _

@[simp] theorem point_base (r : R) : point j a b h (base R m r) = j r := by
  rw [base,RingHom.comp_apply,point,lift_of]
  exact eval₂_C _ _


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

theorem root_ext {f : R[X]} {u v : AdjoinRoot f →+* S}
    (ha : ∀ r, u (AdjoinRoot.of f r) = v (AdjoinRoot.of f r)) (hb : u (root f) = v (root f)) : u=v := by
  have h : u.comp (AdjoinRoot.mk f) = v.comp (AdjoinRoot.mk f) := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,RingHom.comp_apply,AdjoinRoot.mk_C]
      exact ha r
    exact hb
  ext x
  exact AdjoinRoot.induction_on f x fun p => DFunLike.congr_fun h p

theorem plane_ext {u v : RingAt R m →+* S}
    (hc : ∀ r, u (base R m r) = v (base R m r))
    (ha : u (x R m) = v (x R m)) (hb : u (y R m) = v (y R m)) : u=v := by
  have h : u.comp (AdjoinRoot.of (equation R m)) = v.comp (AdjoinRoot.of (equation R m)) :=
    Polynomial.ringHom_ext hc ha
  exact root_ext (fun r => DFunLike.congr_fun h r) hb

def swap (R : Type u) [CommRing R] (m : ℕ) : RingAt R m ≃+* RingAt R m := by
  let f := point (base R m) (y R m) (x R m) ((add_comm _ _).trans (curve R m))
  have h : f.comp f = RingHom.id _ :=
    plane_ext (by intro r; simp [f]) (by simp [f]) (by simp [f])
  exact RingEquiv.ofHomInv f f h h

variable (k m)
@[simp] theorem swap_x : swap k m (x k m) = y k m := point_x _ _ _ ((add_comm _ _).trans (curve k m))
@[simp] theorem swap_y : swap k m (y k m) = x k m := point_y _ _ _ ((add_comm _ _).trans (curve k m))

theorem compose {f : R[X]} {u : AdjoinRoot f →+* S} (p : R[X]) :
    u (AdjoinRoot.mk f p) =
      p.eval₂ (u.comp (AdjoinRoot.of f)) (u (root f)) := by
  have h : u.comp (AdjoinRoot.mk f) =
      eval₂RingHom (u.comp (AdjoinRoot.of f)) (u (root f)) :=
    Polynomial.ringHom_ext (fun r => (eval₂_C (a:=r) (u.comp (AdjoinRoot.of f)) (u (root f))).symm) (eval₂_X (u.comp (AdjoinRoot.of f)) (u (root f))).symm
  exact DFunLike.congr_fun h p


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

variable (k m) [NeZero m] [NeZero (m:k)]

theorem square : ¬(X - C (1:k))^2 ∣ (1-X^m) := by
  rintro ⟨p,hp⟩
  have e := congrArg (Polynomial.eval (1:k)) (congrArg (fun f:k[X] => derivative f) hp)
  simp [derivative_mul,derivative_pow,derivative_X_pow] at e
  exact NeZero.ne (m:k) e

theorem irreducible : Irreducible (equation k m) := by
  let P : Ideal k[X] := Ideal.span {X - C (1:k)}
  have hp : P.IsPrime := Ideal.span_singleton_prime (prime_X_sub_C 1).ne_zero |>.mpr (prime_X_sub_C 1)
  have he : (equation k m).degree = (m:WithBot ℕ) := by
    rw [degree_eq_natDegree (monic k m).ne_zero,Plane.degree]
  have h : (0:WithBot ℕ) < ↑m := by exact WithBot.coe_pos.mpr (NeZero.pos m)
  have ho : (equation k m).coeff 0 = -(1-X^m) := by
    rw [equation,coeff_sub,coeff_C_zero]
    simp [coeff_X_pow,(NeZero.ne m).symm,NeZero.ne m]
  refine Polynomial.irreducible_of_eisenstein_criterion hp
    (by rw [(monic k m).leadingCoeff]; exact fun hu => hp.ne_top ((Ideal.eq_top_iff_one _).mpr hu))
    ?_ (he.symm ▸ h) ?_ (monic k m).isPrimitive
  · intro n hn
    rw [he] at hn
    have hnm : m ≠ n := fun H => (ne_of_lt hn) (by rw [H])
    by_cases hn' : n=0
    · rw [hn',ho,neg_mem_iff,Ideal.mem_span_singleton]
      exact dvd_iff_isRoot.mpr (by simp [IsRoot])
    rw [equation,coeff_sub,coeff_C,coeff_X_pow]
    simp [hnm,hnm.symm,hn']
  rw [ho,neg_mem_iff,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  exact square k m

instance : IsDomain (RingAt k m) := isDomain_of_prime (irreducible k m).prime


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

variable (R m) [NeZero m]

def canonicalBasis : PowerBasis R[X] (RingAt R m) := powerBasis' (monic R m)

instance : Module.Free R[X] (RingAt R m) :=
  Module.Free.of_basis (canonicalBasis R m).basis

instance : Module.Finite R[X] (RingAt R m) :=
  Module.Finite.of_basis (canonicalBasis R m).basis

instance [IsNoetherianRing R] : IsNoetherianRing (RingAt R m) :=
  IsNoetherianRing.of_finite R[X] _

theorem injection [IsDomain R] : Injective (AdjoinRoot.of (equation R m)) := by
  apply AdjoinRoot.of.injective_of_degree_ne_zero
  rw [degree_eq_natDegree (monic R m).ne_zero,degree]
  exact WithBot.coe_injective.ne (NeZero.ne _)

theorem x_ne [IsDomain R] : x R m ≠ 0 :=
  map_ne_zero_of_mem_nonZeroDivisors _ (injection R m) (mem_nonZeroDivisors_of_ne_zero X_ne_zero)

variable (k)
theorem y_ne : y k m ≠ 0 := by
  rw [←swap_x]
  exact (map_ne_zero_iff _ (swap k m).injective).mpr (x_ne _ _)

theorem free_x (p : R[X]) :
    eval₂ (base R m) (x R m) p = (of (equation R m)) p := by
  have e : eval₂RingHom (base R m) (x R m) = of (equation R m) :=
    Polynomial.ringHom_ext (fun r => eval₂_C (a:=r) (base R m) (x R m)) (eval₂_X _ _)
  exact DFunLike.congr_fun e p


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.irreducible
