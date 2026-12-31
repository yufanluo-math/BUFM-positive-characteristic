import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.MvPolynomial.Basic
import CoreBatch10235
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import CoreBatch10565
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.Algebra.Equiv


-- RedQTranspose
section





/-! # Interchange of the line variable and the independent slopes -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function
open scoped TensorProduct Polynomial
namespace Lines

variable {σ k R S A B : Type u} [Field k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {F H M E D L : Type u} [Field F] [Field H] [Field M] [Field E] [Field D] [Field L]

open MvPolynomial

abbrev univ (a : R →+* S) (x : S) := Polynomial.eval₂RingHom a x

theorem basis_change (j : R →+* S) (hj : Injective j) (a : S →+* A) (t : A)
    (h : Injective (univ a t)) : Injective (univ (a.comp j) t) := by
  have eq : univ (a.comp j) t = (univ a t).comp (Polynomial.mapRingHom j) :=
    RingHom.ext fun _ ↦ (Polynomial.eval₂_map _ _ _).symm
  rw [eq]
  exact h.comp (Polynomial.map_injective j hj)

theorem across (σ : Type u) (a : R →+* S) (t : S)
    (h : Injective (univ a t)) :
    Injective (univ (R:=MvPolynomial σ R) (S:=MvPolynomial σ S) (map a) (C t : MvPolynomial σ S)) := by
  let g := univ (R:=MvPolynomial σ R) (S:=MvPolynomial σ S) (map a) (C t : MvPolynomial σ S)
  let e := optionEquivLeft R σ
  let d := optionEquivRight R σ
  have he : g.comp e.toAlgHom.toRingHom = (map (univ a t)).comp d.toAlgHom.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change g (optionEquivLeft R σ (C r)) = map (univ a t) (optionEquivRight R σ (C r))
      rw [optionEquivLeft_C,optionEquivRight_C,map_C]
      simp [g,univ]
    · intro i
      change g (optionEquivLeft R σ (X i)) = map (univ a t) (optionEquivRight R σ (X i))
      cases i with
      | none => rw [optionEquivLeft_X_none,optionEquivRight_X_none,map_C]; simp [g,univ]
      | some j => rw [optionEquivLeft_X_some,optionEquivRight_X_some]; simp [g,univ]
  have hc : Injective (g.comp e.toAlgHom.toRingHom) := by
    rw [he]
    exact (map_injective _ h).comp d.injective
  intro x y hxy
  obtain ⟨p,rfl⟩ := e.surjective x
  obtain ⟨q,rfl⟩ := e.surjective y
  exact congrArg e (hc hxy)

end Lines

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedQTrans
section


/-! # Polynomial evaluation at an indeterminate over the fraction field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function
open scoped TensorProduct Polynomial
namespace Lines

variable {σ k R S A B : Type u} [Field k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {F H M E D L : Type u} [Field F] [Field H] [Field M] [Field E] [Field D] [Field L]

open MvPolynomial

open scoped nonZeroDivisors

theorem target (a : R →+* S) (t : S) (h : Injective (univ a t)) (j : S →+* A) (hj : Injective j) :
    Injective (univ (j.comp a) (j t)) := by
  have e : univ (j.comp a) (j t) = j.comp (univ a t) :=
    RingHom.ext fun p ↦ (Polynomial.hom_eval₂ p a j t).symm
  rw [e]
  exact hj.comp h

theorem frac_trans [IsDomain R] [Algebra R F] [IsFractionRing R F]
    (j : F →+* E) (t : E) (h : Injective (univ (j.comp (algebraMap R F)) t)) :
    Injective (univ j t) := by
  let i := algebraMap R F
  letI := (Polynomial.mapRingHom i).toAlgebra
  haveI := Polynomial.isLocalization (R⁰) F
  rw [injective_iff_map_eq_zero]
  intro p hp
  obtain ⟨⟨q,d⟩,hd⟩ := IsLocalization.surj ((R⁰).map Polynomial.C) p
  obtain ⟨r,hr,he⟩ := d.property
  change p * Polynomial.mapRingHom i d.val = Polynomial.mapRingHom i q at hd
  rw [← he,Polynomial.coe_mapRingHom,Polynomial.map_C] at hd
  have z : q = 0 := by
    apply h
    rw [map_zero]
    change Polynomial.eval₂ (j.comp i) t q = 0
    rw [← Polynomial.eval₂_map,← hd]
    change univ j t (p * Polynomial.C (i r)) = 0
    rw [map_mul,hp,zero_mul]
  rw [z,Polynomial.map_zero] at hd
  exact (mul_eq_zero.mp hd).resolve_right ((map_ne_zero_iff _ Polynomial.C_injective).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (nonZeroDivisors.ne_zero hr)))

end Lines

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedQShear
section



/-! # Changing from the intercept to the generic point on the line -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function
open scoped TensorProduct Polynomial
namespace Lines

variable {σ k R S A B : Type u} [Field k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {F H M E D L : Type u} [Field F] [Field H] [Field M] [Field E] [Field D] [Field L]

open MvPolynomial

abbrev Params (σ k : Type u) [Field k] := MvPolynomial (σ ⊕ σ) k

abbrev sl (i : σ) : Params σ k := X (Sum.inl i)
abbrev st (i : σ) : Params σ k := X (Sum.inr i)

def shear (σ : Type u) (c : k) : (Params σ k)[X] →+* (Params σ k)[X] :=
  univ (eval₂Hom (Polynomial.C.comp C)
    (Sum.elim (fun i ↦ Polynomial.C (sl i))
     (fun i ↦ Polynomial.C (st i) + Polynomial.C (C c) * Polynomial.C (sl i) * Polynomial.X)))
    Polynomial.X

@[simp] theorem shear_T (c : k) : shear σ c Polynomial.X = Polynomial.X :=
  Polynomial.eval₂_X _ _
@[simp] theorem shear_r (c r : k) :
    shear σ c (Polynomial.C (C r)) = Polynomial.C (C r) := by
  simp [shear,univ]
@[simp] theorem shear_sl (c : k) (i : σ) :
    shear σ c (Polynomial.C (sl i)) = Polynomial.C (sl i) := by
  simp [shear,univ,sl]
@[simp] theorem shear_st (c : k) (i : σ) :
    shear σ c (Polynomial.C (st i)) =
      Polynomial.C (st i) + Polynomial.C (C c) * Polynomial.C (sl i) * Polynomial.X := by
  simp [shear,univ,sl,st]

theorem poly_ext (p q : (Params σ k)[X] →+* S)
    (hr : ∀ r : k, p (Polynomial.C (C r)) = q (Polynomial.C (C r)))
    (hl : ∀ i : σ, p (Polynomial.C (sl i)) = q (Polynomial.C (sl i)))
    (ht : ∀ i : σ, p (Polynomial.C (st i)) = q (Polynomial.C (st i)))
    (hT : p Polynomial.X = q Polynomial.X) : p = q := by
  apply Polynomial.ringHom_ext _ hT
  have eq : p.comp Polynomial.C = q.comp Polynomial.C :=
    MvPolynomial.ringHom_ext hr (fun i ↦ by cases i with
      | inl i => exact hl i
      | inr i => exact ht i)
  exact DFunLike.congr_fun eq

theorem shear_inj (σ : Type u) (c : k) : Injective (shear σ c) := by
  have h : (shear σ (-c)).comp (shear σ c) = RingHom.id _ := by
    apply poly_ext
    · intro r; simp
    · intro i; simp
    · intro i; simp; ring
    · simp
  exact LeftInverse.injective (g:=shear σ (-c)) fun x ↦ DFunLike.congr_fun h x

end Lines

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedQIntercept
section


/-! # Independence of the intercept and slope parameters from the moving coordinate -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function
open scoped TensorProduct Polynomial
namespace Lines

variable {σ k R S A B : Type u} [Field k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {F H M E D L : Type u} [Field F] [Field H] [Field M] [Field E] [Field D] [Field L]

open MvPolynomial

variable [IsDomain R] [Algebra R F] [IsFractionRing R F]

theorem intercept (o : Params σ k →+* E) (r : E) (h : Injective (univ o r)) :
    ∃ i : Params σ k →+* E, Injective (univ i r) ∧
      (∀ z : k, i (C z) = o (C z)) ∧ (∀ j : σ, i (sl j) = o (sl j)) ∧
      (∀ j : σ, i (st j) = o (st j) - o (sl j) * r) := by
  let q := (univ o r).comp (shear σ (-1 : k))
  let i := q.comp Polynomial.C
  have eq : univ i r = q := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [univ,i]
    · simp [q,univ]
  refine ⟨i,eq.symm ▸ (show Injective q from h.comp (shear_inj _ _)),?_,?_,?_⟩
  · intro z; simp [i,q,univ]
  · intro j; simp [i,q,univ]
  · intro j; simp [i,q,univ,sub_eq_add_neg]

theorem base_inj (o : R →+* E) (t : E) (h : Injective (univ o t)) : Injective o := by
  have e : o = (univ o t).comp Polynomial.C :=
    RingHom.ext fun _ ↦ (Polynomial.eval₂_C _ _).symm
  rw [e]
  exact h.comp Polynomial.C_injective

end Lines

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedQNext
section



/-! # A second independent running parameter over the field of slopes -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function
open scoped TensorProduct Polynomial
namespace Lines

variable {σ k R S A B : Type u} [Field k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {F H M E D L : Type u} [Field F] [Field H] [Field M] [Field E] [Field D] [Field L]

open MvPolynomial

theorem parameter (F : Type u) [Field F] :
    ∃ (H : Type u) (_ : Field H) (i : F →+* H) (t : H), Injective (univ i t) := by
  let H := FractionRing F[X]
  let j := algebraMap F[X] H
  refine ⟨H,inferInstance,j.comp Polynomial.C,j Polynomial.X,?_⟩
  have eq : univ (j.comp Polynomial.C) (j Polynomial.X) = j :=
    Polynomial.ringHom_ext (fun _ ↦ Polynomial.eval₂_C _ _) (Polynomial.eval₂_X _ _)
  rw [eq]
  exact IsFractionRing.injective _ _

abbrev slope (σ : Type u) (H E : Type u) [Field H] [Field E] [Algebra (MvPolynomial σ H) E] :=
  algebraMap (MvPolynomial σ H) E

theorem extension (E D : Type u) [Field E] [Field D] (a : R →+* S)
    (ha : Injective a) (u : S) (hu : Injective (univ a u))
    [IsDomain R] [Algebra R E] [IsFractionRing R E]
    (i : S →+* D) (hi : Injective i) :
    ∃ j : E →+* D, j.comp (algebraMap R E) = i.comp a ∧
      Injective (univ j (i u)) := by
  let s := i.comp a
  have hs : Injective s := hi.comp ha
  let j : E →+* D := IsFractionRing.lift hs
  have e : j.comp (algebraMap R E) = s := RingHom.ext (IsFractionRing.lift_algebraMap hs)
  refine ⟨j,e,frac_trans (R:=R) j (i u) ?_⟩
  rw [e]
  exact target a u hu i hi

theorem second (σ : Type u) (E D : Type u) [Field E] [Field D] (a : H →+* M)
    (u : M) (hu : Injective (univ a u))
    [Algebra (MvPolynomial σ H) E] [IsFractionRing (MvPolynomial σ H) E]
    [Algebra (MvPolynomial σ M) D] [IsFractionRing (MvPolynomial σ M) D] :
    ∃ j : E →+* D, j.comp (slope σ H E) = (slope σ M D).comp (map a) ∧
      Injective (univ j (slope σ M D (C u))) :=
  extension E D (map a) (map_injective a a.injective) (C u) (across σ a u hu)
    (slope σ M D) (IsFractionRing.injective (MvPolynomial σ M) D)

end Lines

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedQOrigin
section



/-! # Independent intercepts through a generic point of the original variety -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function
open scoped TensorProduct Polynomial
namespace Lines

variable {σ k R S A B : Type u} [Field k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {F H M E D L : Type u} [Field F] [Field H] [Field M] [Field E] [Field D] [Field L]

open MvPolynomial

variable (x : MvPolynomial σ k →+* F) (a : F →+* H) (t : H) (E : Type u) [Field E]
    [Algebra (MvPolynomial σ H) E] [IsFractionRing (MvPolynomial σ H) E]

abbrev unshift : Params σ k →+* MvPolynomial σ F :=
  (map x).comp (sumRingEquiv k σ σ).toRingHom

theorem first (hx : Injective x) (ht : Injective (univ a t)) :
    ∃ i : Params σ k →+* E, Injective (univ i (slope σ H E (C t))) ∧
      (∀ z : k, i (C z) = slope σ H E (C (a (x (C z))))) ∧
      (∀ j : σ, i (sl j) = slope σ H E (X j)) ∧
      (∀ j : σ, i (st j) = slope σ H E (C (a (x (X j)))) -
        slope σ H E (X j) * slope σ H E (C t)) := by
  let l := slope σ H E
  let j := (map a : MvPolynomial σ F →+* MvPolynomial σ H).comp (unshift x)
  have h : Injective (univ j (C t)) :=
    basis_change (unshift x) ((map_injective x hx).comp (sumRingEquiv k σ σ).injective)
      (map a) (C t) (across σ a t ht)
  have hl : Injective l := IsFractionRing.injective (MvPolynomial σ H) E
  obtain ⟨i,hi,r,b,c⟩ := intercept (l.comp j) _ (target _ _ h l hl)
  refine ⟨i,hi,fun z ↦ (r z).trans ?_,fun u ↦ (b u).trans ?_,fun u ↦ (c u).trans ?_⟩
  · change l (map a (map x (sumToIter k σ σ (C z)))) = _
    rw [sumToIter_C,map_C,map_C]
  · change l (map a (map x (sumToIter k σ σ (X (Sum.inl u))))) = _
    rw [sumToIter_Xl,map_X,map_X]
  · change l (map a (map x (sumToIter k σ σ (X (Sum.inr u))))) -
      l (map a (map x (sumToIter k σ σ (X (Sum.inl u))))) * l (C t) = _
    rw [sumToIter_Xr,sumToIter_Xl,map_C,map_C,map_X,map_X]

end Lines

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedQAffine
section






/-! # Irreducibility under affine change of the independent slope variables -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function
open scoped TensorProduct Polynomial
namespace Lines

variable {σ k R S A B : Type u} [Field k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {F H M E D L : Type u} [Field F] [Field H] [Field M] [Field E] [Field D] [Field L]

open MvPolynomial

def affine (x : σ → M) (d : M) (hd : d ≠ 0) :
    MvPolynomial σ M ≃+* MvPolynomial σ M :=
  let i : MvPolynomial σ M →+* MvPolynomial σ M :=
    eval₂Hom C (fun r ↦ C (x r) + X r * C d)
  let j : MvPolynomial σ M →+* MvPolynomial σ M :=
    eval₂Hom C (fun r ↦ (X r - C (x r)) * C d⁻¹)
  have h₁ : j.comp i = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [i,j]
    · intro r
      simp only [RingHom.comp_apply,i,j,eval₂Hom_X',map_add,map_mul,eval₂Hom_C,RingHom.id_apply]
      rw [mul_assoc,← map_mul,inv_mul_cancel₀ hd,map_one,mul_one,add_sub_cancel]
  have h₂ : i.comp j = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [i,j]
    · intro r
      simp only [RingHom.comp_apply,i,j,eval₂Hom_X',map_sub,map_mul,eval₂Hom_C,RingHom.id_apply]
      rw [add_sub_cancel_left,mul_assoc,← map_mul,mul_inv_cancel₀ hd,map_one,mul_one]
  RingEquiv.ofRingHom i j h₂ h₁

theorem affine_C (x : σ → M) (d : M) (hd : d ≠ 0) (r : M) :
    affine x d hd (C r) = C r := eval₂Hom_C _ _ _

theorem affine_X (x : σ → M) (d : M) (hd : d ≠ 0) (r : σ) :
    affine x d hd (X r) = C (x r) + X r * C d := eval₂Hom_X' _ _ _

theorem affine_irred (f : R[X]) (s : R →+* MvPolynomial σ M)
    (h : Irreducible (f.map s)) (x : σ → M) (d : M) (hd : d ≠ 0) :
    Irreducible (f.map ((affine x d hd).toRingHom.comp s)) := by
  rw [← Polynomial.map_map]
  exact (Polynomial.mapEquiv (affine x d hd)).toMulEquiv.irreducible_iff.mpr h

theorem over_frac [Algebra (MvPolynomial σ M) D] [IsFractionRing (MvPolynomial σ M) D]
    (f : R[X]) (hm : f.Monic) (s : R →+* MvPolynomial σ M)
    (h : Irreducible (f.map s)) (x : σ → M) (d : M) (hd : d ≠ 0) :
    Irreducible (f.map ((slope σ M D).comp ((affine x d hd).toRingHom.comp s))) := by
  rw [← Polynomial.map_map]
  exact (hm.map _).irreducible_iff_irreducible_map_fraction_map.mp
    (affine_irred f s h x d hd)

end Lines

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedQLine
section


/-! # The universal affine line and its first point -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function
open scoped TensorProduct Polynomial
namespace Lines

variable {σ k R S A B : Type u} [Field k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {F H M E D L : Type u} [Field F] [Field H] [Field M] [Field E] [Field D] [Field L]

open MvPolynomial

def line : MvPolynomial σ k →+* (Params σ k)[X] :=
  eval₂Hom (Polynomial.C.comp C) (fun i ↦ Polynomial.C (st i) + Polynomial.C (sl i) * Polynomial.X)

abbrev running (i : Params σ k →+* S) (r : S) := (univ i r).comp line

theorem running_c (i : Params σ k →+* S) (r : S) (z : k) :
    running i r (C z) = i (C z) := by simp [running,line,univ]

theorem running_x (i : Params σ k →+* S) (r : S) (j : σ) :
    running i r (X j) = i (st j) + i (sl j) * r := by simp [running,line,univ]

theorem running_comp (i : Params σ k →+* S) (r : S) (p : S →+* A) :
    p.comp (running i r) = running (p.comp i) (p r) := by
  apply MvPolynomial.ringHom_ext
  · intro z
    rw [RingHom.comp_apply,running_c,running_c,RingHom.comp_apply]
  · intro j
    rw [RingHom.comp_apply,running_x,running_x,map_add,map_mul,RingHom.comp_apply,RingHom.comp_apply]

theorem at_first (x : MvPolynomial σ k →+* F) (a : F →+* H) (t : H) (E : Type u) [Field E]
    [Algebra (MvPolynomial σ H) E] [IsFractionRing (MvPolynomial σ H) E]
    (hx : Injective x) (ht : Injective (univ a t)) :
    ∃ i : Params σ k →+* E, Injective (univ i (slope σ H E (C t))) ∧
      running i (slope σ H E (C t)) = ((slope σ H E).comp C).comp (a.comp x) ∧
      (∀ j : σ, i (sl j) = slope σ H E (X j)) := by
  obtain ⟨i,hi,c,l,s⟩ := first x a t E hx ht
  refine ⟨i,hi,?_,l⟩
  apply MvPolynomial.ringHom_ext
  · intro z
    rw [running_c,c]; rfl
  · intro j
    rw [running_x,s,l,sub_add_cancel]; rfl

end Lines

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedQPair
section



/-! # The second point on the universal line recovers independent affine coordinates -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function
open scoped TensorProduct Polynomial
namespace Lines

variable {σ k R S A B : Type u} [Field k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {F H M E D L : Type u} [Field F] [Field H] [Field M] [Field E] [Field D] [Field L]

open MvPolynomial

theorem differs {b : H →+* M} {u : M} (h : Injective (univ b u)) (t : H) : u - b t ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  have c : univ b u Polynomial.X = univ b u (Polynomial.C t) := by simp [univ,e]
  exact Polynomial.X_ne_C t (h c)

theorem at_second (z : Params σ k →+* D) (q : MvPolynomial σ M →+* D)
    (p : MvPolynomial σ k →+* M) (v u : M) (hu : u - v ≠ 0)
    (h : running z (q (C v)) = (q.comp C).comp p)
    (hsl : ∀ i : σ, z (sl i) = q (X i)) :
    running z (q (C u)) = q.comp
      ((affine (fun i ↦ p (X i)) (u-v) hu).toRingHom.comp (map (p.comp C))) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    have h' := DFunLike.congr_fun h (C r)
    rw [running_c] at h'
    rw [running_c,h',RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,
      map_C,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,affine_C]
    rfl
  · intro j
    have h' : z (st j) + z (sl j) * q (C v) = q (C (p (X j))) :=
      (running_x z _ _).symm.trans (DFunLike.congr_fun h _)
    rw [running_x,RingHom.comp_apply,RingHom.comp_apply,map_X,
      RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,affine_X,map_add,map_mul,
      ← h',hsl,map_sub,map_sub]
    ring

theorem to_second {x : MvPolynomial σ k →+* H} {t : H}
    [Algebra (MvPolynomial σ H) E] [Algebra (MvPolynomial σ M) D]
    {i : Params σ k →+* E}
    (h : running i (slope σ H E (C t)) = ((slope σ H E).comp C).comp x)
    (hl : ∀ s : σ, i (sl s) = slope σ H E (X s))
    {j : E →+* D} {b : H →+* M}
    (hj : j.comp (slope σ H E) = (slope σ M D).comp (map b)) :
    running (j.comp i) (slope σ M D (C (b t))) =
      ((slope σ M D).comp C).comp (b.comp x) ∧
    (∀ r : σ, j.comp i (sl r) = slope σ M D (X r)) := by
  have q (u : MvPolynomial σ H) : j (slope σ H E u) = slope σ M D (map b u) :=
    DFunLike.congr_fun hj _
  constructor
  · rw [← map_C,← q,← running_comp,h]
    exact RingHom.ext fun r ↦ (q _).trans (congrArg _ (map_C _ _))
  · intro r
    rw [RingHom.comp_apply,hl,q,map_X]

end Lines

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedEMoment
section




/-! # The second moment of an interval centered at zero modulo a prime -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

namespace Spectral
variable {k : Type u} [Field k] {m n : ℕ}

theorem moment (R : Type u) [CommRing R] (a : R) (n : ℕ) :
    12 * (∑ i : Fin n, (a+i.val)^2) =
      (n:R)*((n:R)^2 - 1 + 3*(2*a+n-1)^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,mul_add]
    simp only [Fin.coe_castSucc,Fin.val_last,Nat.cast_succ]
    rw [ih]
    ring

variable [Fact m.Prime]

theorem cast_nonzero {x : ℕ} (hx : 0 < x) (hl : x < m) : (x:ZMod m) ≠ 0 := by
  rw [Ne,CharP.cast_eq_zero_iff _ m]
  exact Nat.not_dvd_of_pos_of_lt hx hl

theorem nonzero_moment {a : ℕ} (ha : 2*a+n = m+1) (hn : 1 < n) (hd : n+2 < m) :
    (∑ i : Fin n, ((a:ZMod m) + i.val)^2) ≠ 0 := by
  have hg : 2*(a:ZMod m)+n-1 = 0 := by
    have hh := congrArg (fun i : ℕ ↦ (i:ZMod m)) ha
    push_cast at hh
    rw [hh,CharP.cast_eq_zero _ m,zero_add,sub_self]
  have h₁ : (n:ZMod m) ≠ 0 := cast_nonzero (by omega) (by omega)
  have h₂ : (n:ZMod m) - 1 ≠ 0 := by
    have h := cast_nonzero (m:=m) (x:=n-1) (by omega) (by omega)
    rwa [Nat.cast_sub (by omega),Nat.cast_one] at h
  have h₃ : (n:ZMod m) + 1 ≠ 0 := by
    have h := cast_nonzero (m:=m) (x:=n+1) (by omega) (by omega)
    rwa [Nat.cast_add,Nat.cast_one] at h
  have he := moment (ZMod m) a n
  rw [hg,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,
    show (n:ZMod m)^2-1 = ((n:ZMod m)-1)*(n+1) by ring] at he
  intro h
  rw [h,mul_zero] at he
  exact mul_ne_zero h₁ (mul_ne_zero h₂ h₃) he.symm

end Spectral

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedMEquivariant
section



/-! # Equivariant coordinates for a free restricted action -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function
theorem orbit_labels {G H : Type u} [Group G] [Group H] (ρ : H →* G) (hρ : Injective ρ) :
    ∃ c : G → H, ∀ τ σ, c (ρ τ * σ) = τ * c σ := by
  let S (σ : G) : Set G := {g | ∃ t, ρ t * g = σ}
  have hs (σ : G) : (S σ).Nonempty := ⟨σ,1,by rw [map_one,one_mul]⟩
  have he (τ : H) (σ : G) : S (ρ τ * σ) = S σ := by
    ext g
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨τ⁻¹*t,by rw [map_mul,map_inv,mul_assoc,ht,inv_mul_cancel_left]⟩
    · rintro ⟨t,ht⟩
      exact ⟨τ*t,by rw [map_mul,mul_assoc,ht]⟩
  let r (σ : G) := (hs σ).some
  have hr (τ : H) (σ : G) : r (ρ τ * σ) = r σ := by
    unfold r
    exact congrArg (fun Z : {s : Set G // s.Nonempty} ↦ Z.property.some)
      (show (⟨S (ρ τ * σ),hs _⟩ : {s : Set G // s.Nonempty}) = ⟨S σ,hs σ⟩ from Subtype.ext (he τ σ))
  have ex (σ : G) : ∃ t, ρ t * r σ = σ := (hs σ).some_mem
  choose c hc using ex
  refine ⟨c,fun τ σ ↦ hρ (mul_right_cancel (b:=r σ) ?_)⟩
  have t := hc (ρ τ * σ)
  rw [hr] at t
  rw [t,map_mul,mul_assoc,hc]

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMDescend
section


/-! # Lifting field embeddings and descent of affine points -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Module Function
open scoped TensorProduct
variable {K E A B F D : Type u} [Field K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [Field F] [Algebra K F] [Field D] [Algebra K D] [Algebra F D] [IsScalarTower K F D]

theorem change_range (f : A →ₐ[K] D) (j : F →ₐ[K] D) (h : ∀ x, ∃ y, j y = f x) :
    ∃ g : A →ₐ[K] F, j.comp g = f := by
  choose g hg using h
  have hj : Injective j := j.injective
  let u : A →ₐ[K] F :=
    { toFun := g
      map_zero' := hj (by rw [hg,map_zero,map_zero])
      map_one' := hj (by rw [hg,map_one,map_one])
      map_add' := fun a b ↦ hj (by rw [hg,map_add,map_add,hg,hg])
      map_mul' := fun a b ↦ hj (by rw [hg,map_mul,map_mul,hg,hg])
      commutes' := fun x ↦ hj (by rw [hg,f.commutes,j.commutes]) }
  exact ⟨u,AlgHom.ext hg⟩

theorem galois_descent [FiniteDimensional F D] [IsGalois F D] (f : A →ₐ[K] D)
    (h : ∀ (τ : D ≃ₐ[F] D) (x : A), τ (f x) = f x) :
    ∃ g : A →ₐ[K] F, (IsScalarTower.toAlgHom K F D).comp g = f := by
  apply change_range
  intro x
  change f x ∈ (⊥ : IntermediateField F D)
  rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField F D),IntermediateField.mem_fixedField_iff]
  exact fun τ _ ↦ h τ x

theorem transport_normal {T : Type u} [Field T] [Algebra K T] [Normal K E] (j k : E →ₐ[K] T) :
    ∃ σ : E ≃ₐ[K] E, ∀ x, j (σ x) = k x := by
  letI := j.toRingHom.toAlgebra
  haveI : IsScalarTower K E T := IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
  exact ⟨k.restrictNormal' E, fun x ↦ k.restrictNormal_commutes E x⟩

theorem subgroup_labels [Normal K E] (j : E →ₐ[K] D)
    (h : ∀ τ υ : D ≃ₐ[F] D, (∀ x, τ (j x) = υ (j x)) → τ = υ) :
    ∃ ρ : (D ≃ₐ[F] D) →* (E ≃ₐ[K] E), Injective ρ ∧ ∀ τ x, j (ρ τ x) = τ (j x) := by
  choose r hr using fun τ : D ≃ₐ[F] D ↦ transport_normal j ((τ.restrictScalars K).toAlgHom.comp j)
  change ∀ τ x, j (r τ x) = τ (j x) at hr
  let ρ : (D ≃ₐ[F] D) →* (E ≃ₐ[K] E) :=
    { toFun := r
      map_one' := AlgEquiv.ext fun x ↦ j.injective (hr 1 x)
      map_mul' := fun τ υ ↦ AlgEquiv.ext fun x ↦ j.injective (by
        change j (r (τ * υ) x) = j (r τ (r υ x))
        rw [hr,hr,hr]; rfl) }
  refine ⟨ρ,fun τ υ e ↦ h τ υ (fun x ↦ ?_),hr⟩
  rw [← hr,← hr]
  exact congrArg (fun g : E ≃ₐ[K] E ↦ j (g x)) e

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMFamily
section


/-! # Descending a tuple of conjugate local points through restriction of scalars -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Module Function
open scoped TensorProduct
variable {K E A B F D : Type u} [Field K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [Field F] [Algebra K F] [Field D] [Algebra K D] [Algebra F D] [IsScalarTower K F D]

namespace Weil
variable (W : Weil K E A B)

theorem permute (j : E →ₐ[K] D) (f : B →ₐ[K] D) (τ : D ≃ₐ[F] D)
    (σ δ : E ≃ₐ[K] E) (h : ∀ x, j (δ x) = τ (j (σ x))) (a : A) :
    W.apart j (((τ.restrictScalars K).toAlgHom).comp f) δ a = τ (W.apart j f σ a) := by
  rw [apart_apply,apart_apply,extend_comp,AlgHom.comp_apply]
  generalize extend E f (W.origin a) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul r e =>
    rw [extend_tmul,branch_tmul,branch_tmul,h,map_mul]
    rfl

variable [FiniteDimensional K E] [IsGalois K E] [FiniteDimensional F D] [IsGalois F D]

include W in
theorem family (j : E →ₐ[K] D)
    (h : ∀ τ υ : D ≃ₐ[F] D, (∀ x, τ (j x) = υ (j x)) → τ = υ)
    (P : A →ₐ[K] D) :
    ∃ g : B →ₐ[K] F, ∀ σ : E ≃ₐ[K] E, ∃ τ : D ≃ₐ[F] D,
      ∀ a : A, W.apart j ((IsScalarTower.toAlgHom K F D).comp g) σ a = τ (P a) := by
  obtain ⟨ρ,hρ,e⟩ := subgroup_labels j h
  obtain ⟨c,hc⟩ := orbit_labels ρ hρ
  obtain ⟨f,hf⟩ := W.apart_surjective j (fun σ ↦ ((c σ).restrictScalars K).toAlgHom.comp P)
  have key (τ : D ≃ₐ[F] D) : (τ.restrictScalars K).toAlgHom.comp f = f := by
    apply W.apart_injective j
    funext δ
    let σ := (ρ τ)⁻¹ * δ
    have hd : ρ τ * σ = δ := mul_inv_cancel_left _ _
    refine AlgHom.ext fun a ↦ ?_
    rw [W.permute j f τ σ δ (fun x ↦ by rw [← hd]; exact e τ (σ x)),hf]
    change τ (c σ (P a)) = c δ (P a)
    rw [← hd,hc]
    rfl
  obtain ⟨g,hg⟩ := galois_descent f (fun τ a ↦ DFunLike.congr_fun (key τ) a)
  refine ⟨g,fun σ ↦ ⟨c σ,fun a ↦ ?_⟩⟩
  rw [hg,hf]
  rfl

end Weil

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMCoordinates
section


/-! # Evaluating the universal restriction point using finitely many regular functions -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Module Function
open scoped TensorProduct
variable {K E A B F D : Type u} [Field K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [Field F] [Algebra K F] [Field D] [Algebra K D] [Algebra F D] [IsScalarTower K F D]

namespace Weil
variable {κ ι : Type u} [Fintype κ] (W : Weil K E A B)
    (b : Basis κ K E) (x : ι → A)

def sample (p : ι × κ) : B := coord b (W.origin (x p.1)) p.2

def test (j : E →ₐ[K] D) (σ : E ≃ₐ[K] E) (q : ι × κ → F) (i : ι) : D :=
  ∑ k, algebraMap F D (q (i,k)) * j (σ (b k))

def good (j : E →ₐ[K] D) (V : Set (ι → D)) : Set (ι × κ → F) :=
  {q | ∀ σ, test b j σ q ∈ V}

theorem test_eq (j : E →ₐ[K] D) (σ : E ≃ₐ[K] E) (f : B →ₐ[K] F) (i : ι) :
    test b j σ (f ∘ W.sample b x) i =
      W.apart j ((IsScalarTower.toAlgHom K F D).comp f) σ (x i) := by
  rw [apart_apply]
  conv_rhs => rw [← sum_coord b (W.origin (x i))]
  rw [map_sum,map_sum]
  rfl

theorem good_iff (j : E →ₐ[K] D) (V : Set (ι → D)) (f : B →ₐ[K] F) :
    f ∘ W.sample b x ∈ good b j V ↔
      ∀ σ, (fun i ↦ W.apart j ((IsScalarTower.toAlgHom K F D).comp f) σ (x i)) ∈ V := by
  exact forall_congr' fun σ ↦ by rw [show test b j σ (f ∘ W.sample b x) =
    (fun i ↦ W.apart j ((IsScalarTower.toAlgHom K F D).comp f) σ (x i))
      from funext (W.test_eq b x j σ f)]

variable [FiniteDimensional K E] [IsGalois K E] [FiniteDimensional F D] [IsGalois F D]

theorem good_point (j : E →ₐ[K] D)
    (h : ∀ τ υ : D ≃ₐ[F] D, (∀ x, τ (j x) = υ (j x)) → τ = υ)
    (V : Set (ι → D)) (P : A →ₐ[K] D)
    (hP : ∀ τ : D ≃ₐ[F] D, (fun i ↦ τ (P (x i))) ∈ V) :
    ∃ f : B →ₐ[K] F, f ∘ W.sample b x ∈ good b j V := by
  obtain ⟨f,hf⟩ := W.family j h P
  refine ⟨f,(W.good_iff b x j V f).mpr fun σ ↦ ?_⟩
  obtain ⟨τ,hτ⟩ := hf σ
  simp only [hτ]
  exact hP τ

end Weil

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMTransfer
section


/-! # Evaluation on global conjugates and on real fibres -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Module Function
open scoped TensorProduct
variable {K E A B F D : Type u} [Field K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [Field F] [Algebra K F] [Field D] [Algebra K D] [Algebra F D] [IsScalarTower K F D]

namespace Weil
variable (W : Weil K E A B)

theorem project_comp {L : Type u} [Field L] [Algebra K L]
    (e : E →ₐ[K] L) (f : B →ₐ[K] L) (k : L →ₐ[K] D) (a : A) :
    k (W.project e f a) = W.project (k.comp e) (k.comp f) a := by
  rw [project_apply,project_apply,extend_comp,AlgHom.comp_apply,eval_change]

theorem descend_condition {κ ι : Type u} [Fintype κ] (b : Basis κ K E) (x : ι → A)
    {L N : Type u} [Field L] [Algebra K L] [Field N] [Algebra K N] [Normal K E] [Normal K N]
    (e : E →ₐ[K] L) (d : N →ₐ[K] L) (j : E →ₐ[K] D) (a : N →ₐ[K] F)
    (Q : B →ₐ[K] N) (V : Set (ι → D))
    (h : ∀ τ : N ≃ₐ[K] N, (fun i ↦ a (τ (Q (W.sample b x i)))) ∈ good b j V)
    (k : L →ₐ[K] D) :
    (fun i ↦ k (W.project e (d.comp Q) (x i))) ∈ V := by
  obtain ⟨σ,hσ⟩ := transport_normal j (k.comp e)
  let t := IsScalarTower.toAlgHom K F D
  obtain ⟨τ,hτ⟩ := transport_normal (t.comp a) (k.comp d)
  let f := a.comp (τ.toAlgHom.comp Q)
  have hq := (W.good_iff b x j V f).mp (h τ) σ
  have he : k.comp e = j.comp σ.toAlgHom := AlgHom.ext fun z ↦ (hσ z).symm
  have hd : k.comp (d.comp Q) = t.comp f := AlgHom.ext fun u ↦ (hτ (Q u)).symm
  simp only [project_comp,he,hd]
  exact hq

include W in
theorem small_point {R : Type} [CommRing R] (s : K →+* R) (p : A →+* R)
    (h : p.comp (algebraMap K A) = s) : ∃ q : B →+* R, q.comp (algebraMap K B) = s := by
  let u : R ≃+* ULift.{u} R := ULift.ringEquiv.symm
  letI := (u.toRingHom.comp s).toAlgebra
  let p' : A →ₐ[K] ULift.{u} R :=
    { (u.toRingHom.comp p) with
      commutes' := fun x ↦ congrArg u (DFunLike.congr_fun h x) }
  obtain ⟨g,_,_⟩ := W.unique (ULift.{u} R) (Algebra.TensorProduct.includeLeft.comp p')
  refine ⟨u.symm.toRingHom.comp g.toRingHom,RingHom.ext fun x ↦ ?_⟩
  change u.symm (g (algebraMap K B x)) = s x
  rw [g.commutes]
  exact u.symm_apply_apply (s x)

end Weil

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMOpen
section




/-! # Open conditions on the Weil restriction -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Module Function
open scoped TensorProduct
variable {K E A B F D : Type u} [Field K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [Field F] [Algebra K F] [Field D] [Algebra K D] [Algebra F D] [IsScalarTower K F D]

namespace Weil

theorem good_open {κ ι : Type u} [Fintype κ] [FiniteDimensional K E]
    [TopologicalSpace F] [TopologicalSpace D] [IsTopologicalRing D]
    (h : Continuous (algebraMap F D)) (b : Basis κ K E) (j : E →ₐ[K] D)
    {V : Set (ι → D)} (ho : IsOpen V) : IsOpen (good (F:=F) b j V) := by
  have hc (σ : E ≃ₐ[K] E) : Continuous (test (F:=F) (ι:=ι) b j σ) := by
    refine continuous_pi fun i ↦ ?_
    exact continuous_finset_sum _ fun k _ ↦
      (h.comp (continuous_apply (i,k))).mul continuous_const
  rw [good,Set.setOf_forall]
  exact isOpen_iInter_of_finite fun σ ↦ ho.preimage (hc σ)

end Weil

theorem dense_separates {X : Type u} [NontriviallyNormedField X] [CompleteSpace X]
    [Algebra X D] [TopologicalSpace D] [IsTopologicalRing D] [T2Space D]
    [ContinuousSMul X D] [FiniteDimensional X D]
    (j : E →ₐ[K] D) (h : DenseRange j) :
    ∀ τ υ : D ≃ₐ[X] D, (∀ x, τ (j x) = υ (j x)) → τ = υ := by
  intro τ υ e
  have hτ : Continuous τ := τ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hυ : Continuous υ := υ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  exact DFunLike.coe_injective (h.equalizer hτ hυ (funext e))

end BUFM.PositiveBG.Specialization.Approx
end

end
