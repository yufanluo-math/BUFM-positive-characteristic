import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Polynomial.ScaleRoots
import CoreBatch10541


-- RedPEval
section


/-! # Evaluation and change of coefficients for plane polynomials -/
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

open Function Module Polynomial IsLocalRing
open scoped Polynomial
variable {R T K F : Type u} [CommRing R] [CommRing T] [Field K] [Field F]

namespace Plane
variable {S D : Type u} [CommRing S] [CommRing D]

abbrev change (a : R →+* S) (f : R[X][X]) : S[X][X] := f.map (mapRingHom a)

abbrev atPt (a : R →+* S) (x y : S) (f : R[X][X]) : S :=
  f.eval₂ (eval₂RingHom a x) y

theorem eval_change (a : R →+* S) (b : S →+* T) (x : T) :
    (eval₂RingHom b x).comp (mapRingHom a) = eval₂RingHom (b.comp a) x :=
  RingHom.ext fun _ ↦ eval₂_map _ _ _

theorem at_change (a : R →+* S) (b : S →+* T) (x y : T) (f : R[X][X]) :
    atPt b x y (change a f) = atPt (b.comp a) x y f := by
  rw [atPt,change,eval₂_map,eval_change]

theorem eval_comp (a : R →+* S) (b : S →+* T) (x : S) :
    b.comp (eval₂RingHom a x) = eval₂RingHom (b.comp a) (b x) :=
  RingHom.ext fun p ↦ hom_eval₂ p a b x

theorem hom_at (a : R →+* S) (b : S →+* T) (x y : S) (f : R[X][X]) :
    b (atPt a x y f) = atPt (b.comp a) (b x) (b y) f := by
  rw [atPt,hom_eval₂,eval_comp]

theorem eval_ext (i : R[X] →+* T) (a : R →+* T) (h : ∀ r, i (C r) = a r) :
    i = eval₂RingHom a (i X) := by
  apply Polynomial.ringHom_ext
  · intro r
    rw [h,coe_eval₂RingHom,eval₂_C]
  · rw [coe_eval₂RingHom,eval₂_X]

abbrev cx (f : R[X][X]) := AdjoinRoot.of f X
abbrev cy (f : R[X][X]) := AdjoinRoot.root f

theorem of_eq (f : R[X][X]) : AdjoinRoot.of f =
    eval₂RingHom (algebraMap R (AdjoinRoot f)) (cx f) :=
  eval_ext _ _ fun _ ↦ rfl

theorem rel (f : R[X][X]) : atPt (algebraMap R (AdjoinRoot f)) (cx f) (cy f) f = 0 := by
  rw [atPt,← of_eq]
  exact AdjoinRoot.eval₂_root f

end Plane

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPSwap
section


/-! # Uniform degree bounds for both coordinates of factors of a plane equation -/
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

open Function Module Polynomial IsLocalRing
open scoped Polynomial
variable {R T K F : Type u} [CommRing R] [CommRing T] [Field K] [Field F]

namespace Plane
variable {S D : Type u} [CommRing S] [CommRing D]

def swapPoly : R[X][X] →+* R[X][X] :=
  eval₂RingHom (mapRingHom (C : R →+* R[X])) (C X)

theorem swap_monomial (i j : ℕ) (r : R) :
    swapPoly (monomial i (monomial j r)) = monomial j (monomial i r) := by
  rw [swapPoly,coe_eval₂RingHom,eval₂_monomial,coe_mapRingHom,map_monomial]
  rw [← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial]
  simp only [map_mul,map_pow]
  ring

theorem swap_coeff (p : R[X][X]) (i j : ℕ) :
    ((swapPoly p).coeff j).coeff i = (p.coeff i).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,coeff_add,coeff_add,coeff_add,coeff_add,hp,hq]
  | monomial a r =>
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add,coeff_add,coeff_add,coeff_add,coeff_add,hp,hq]
    | monomial b s =>
      rw [swap_monomial]
      by_cases bi : a = i <;> by_cases bj : b = j <;>
        simp [coeff_monomial,bi,bj]

theorem swap_change (a : R →+* S) (f : R[X][X]) :
    swapPoly (change a f) = change a (swapPoly f) := by
  ext i j
  simp only [swap_coeff,change,coeff_map,coe_mapRingHom]

theorem bound_swap (p : R[X][X]) (i : ℕ) :
    (p.coeff i).natDegree ≤ (swapPoly p).natDegree := by
  by_contra! h
  have e := coeff_eq_zero_of_natDegree_lt h
  have z : p.coeff i = 0 := by
    apply leadingCoeff_eq_zero.mp
    rw [leadingCoeff,← swap_coeff,e,coeff_zero]
  rw [z,natDegree_zero] at h
  exact Nat.not_lt_zero _ h

end Plane

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPFactor
section


/-! # Degree bounds and a nonconstant coefficient for every proper plane factor -/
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

open Function Module Polynomial IsLocalRing
open scoped Polynomial
variable {R T K F : Type u} [CommRing R] [CommRing T] [Field K] [Field F]

namespace Plane
variable {S D : Type u} [CommRing S] [CommRing D]

variable {f g : K[X][X]}

theorem proper_factor (hm : f.Monic) (hg : g ∣ f) (hn : ¬ IsUnit g) :
    ∃ i : ℕ, 0 < i ∧ i ≤ f.natDegree ∧ ((g.coeff i).coeff 0) ≠ 0 := by
  have u : IsUnit g.leadingCoeff := by
    obtain ⟨h,hf⟩ := hg
    suffices h : IsUnit (g.leadingCoeff * h.leadingCoeff) from isUnit_of_mul_isUnit_left h
    rw [← leadingCoeff_mul,← hf,hm.leadingCoeff]
    exact isUnit_one
  have d : g.natDegree ≠ 0 := by
    intro h
    apply hn
    rw [eq_C_of_natDegree_eq_zero h]
    have hu := u.map (C : K[X] →+* K[X][X])
    rwa [leadingCoeff,h] at hu
  refine ⟨g.natDegree,Nat.pos_of_ne_zero d,natDegree_le_of_dvd hg hm.ne_zero,?_⟩
  change g.leadingCoeff.coeff 0 ≠ 0
  have h := natDegree_eq_zero_of_isUnit u
  exact fun e ↦ u.ne_zero (by rw [eq_C_of_natDegree_eq_zero h,e,map_zero])

theorem swap_injective : Injective (swapPoly (R:=R)) := by
  intro f g e
  ext i j
  rw [← swap_coeff,e,swap_coeff]

theorem bounds (a : R →+* K) {f : R[X][X]} (hm : f.Monic) (hg : g ∣ change a f) :
    g.natDegree ≤ f.natDegree ∧ ∀ i, (g.coeff i).natDegree ≤ (swapPoly f).natDegree := by
  have h := (hm.map (mapRingHom a)).ne_zero
  refine ⟨(natDegree_le_of_dvd hg h).trans natDegree_map_le,fun i ↦ (bound_swap g i).trans ?_⟩
  have t : swapPoly g ∣ change a (swapPoly f) := by
    rw [← swap_change]
    exact map_dvd swapPoly hg
  have z : change a (swapPoly f) ≠ 0 := by
    rw [← swap_change]
    exact (map_ne_zero_iff _ swap_injective).mpr h
  exact (natDegree_le_of_dvd t z).trans natDegree_map_le

end Plane

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPPi
section


/-! # Plane equations of bounded bidegree over products of fields -/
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

open Function Module Polynomial IsLocalRing
open scoped Polynomial
variable {R T K F : Type u} [CommRing R] [CommRing T] [Field K] [Field F]

namespace Plane
variable {S D : Type u} [CommRing S] [CommRing D]

variable {ι : Type u} {E : ι → Type u} [∀ i, Field (E i)]

abbrev proj (E : ι → Type u) [∀ i, Field (E i)] (i : ι) : (∀ j, E j) →+* E i :=
  Pi.evalRingHom E i

theorem reconstruct {b c : ℕ} (g : ∀ i, (E i)[X][X])
    (h : ∀ i, (g i).natDegree ≤ b ∧ ∀ j, ((g i).coeff j).natDegree ≤ c) :
    ∃ u : (∀ i, E i)[X][X], ∀ i, change (proj E i) u = g i := by
  let t (r s : ℕ) (i : ι) := (((g i).coeff r).coeff s)
  let q (r : ℕ) : (∀ i, E i)[X] := ∑ s ∈ range (c+1), monomial s (t r s)
  let u : (∀ i, E i)[X][X] := ∑ r ∈ range (b+1), monomial r (q r)
  refine ⟨u,fun i ↦ ?_⟩
  have eq (r : ℕ) : (q r).map (proj E i) = (g i).coeff r := by
    refine Eq.trans ?_ (((g i).coeff r).as_sum_range' (c+1) (Nat.lt_succ_of_le ((h i).2 r))).symm
    change mapRingHom (proj E i) (∑ s ∈ range (c+1), monomial s (t r s)) = _
    simp only [map_sum,coe_mapRingHom,map_monomial]
    rfl
  refine Eq.trans ?_ ((g i).as_sum_range' (b+1) (Nat.lt_succ_of_le (h i).1)).symm
  change mapRingHom (mapRingHom (proj E i)) (∑ r ∈ range (b+1), monomial r (q r)) = _
  rw [map_sum]
  apply sum_congr rfl
  intro r _
  rw [coe_mapRingHom,map_monomial,coe_mapRingHom,eq]

theorem pi_ext {u w : (∀ i, E i)[X][X]}
    (h : ∀ i, change (proj E i) u = change (proj E i) w) : u = w := by
  ext r s i
  have e := congrArg (fun p : (E i)[X][X] ↦ (p.coeff r).coeff s) (h i)
  simp only [change,coeff_map,coe_mapRingHom] at e
  exact e

theorem change_comp (a : R →+* S) (b : S →+* T) (f : R[X][X]) :
    change b (change a f) = change (b.comp a) f := by
  ext i j
  simp only [change,coeff_map,coe_mapRingHom,RingHom.comp_apply]

end Plane

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPPiUnit
section


/-! # Proper factors remain proper in a field quotient of the product -/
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

open Function Module Polynomial IsLocalRing
open scoped Polynomial
variable {R T K F : Type u} [CommRing R] [CommRing T] [Field K] [Field F]

namespace Plane
variable {S D : Type u} [CommRing S] [CommRing D]

variable {ι : Type u} {E : ι → Type u} [∀ i, Field (E i)]

theorem finite_detection (b : (∀ i, E i) →+* K) (S : Finset ℕ) (w : ℕ → (∀ i, E i))
    (ok : ∀ i, ∃ j ∈ S, w j i ≠ 0) : ∃ j ∈ S, b (w j) ≠ 0 := by
  choose j hj hn using ok
  let a (r : ℕ) (i : ι) := if r = j i then (w r i)⁻¹ else 0
  have e : ∑ r ∈ S, a r * w r = 1 := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem _ (hj i)]
    · simp [a,hn i]
    · intro r _ h
      simp [a,h]
  by_contra! h
  have hz : b (∑ r ∈ S, a r * w r) = 0 := by
    rw [map_sum]
    exact sum_eq_zero fun r hr ↦ by rw [map_mul,h r hr,mul_zero]
  rw [e,map_one] at hz
  exact one_ne_zero hz

theorem pi_nonunit (b : (∀ i, E i) →+* K) (n : ℕ) (g : (∀ i, E i)[X][X])
    (h : ∀ i, ∃ r : ℕ, 0 < r ∧ r ≤ n ∧ (((change (proj E i) g).coeff r).coeff 0) ≠ 0) :
    ¬ IsUnit (change b g) := by
  let w (r : ℕ) := (g.coeff r).coeff 0
  have t : ∀ i, ∃ r ∈ Icc 1 n, w r i ≠ 0 := by
    intro i
    obtain ⟨r,p,q,s⟩ := h i
    refine ⟨r,mem_Icc.mpr ⟨p,q⟩,?_⟩
    simp only [change,coeff_map,coe_mapRingHom] at s
    exact s
  obtain ⟨r,hr,ne⟩ := finite_detection b (Icc 1 n) w t
  intro u
  have z := coeff_eq_zero_of_natDegree_lt
    (show (change b g).natDegree < r by rw [natDegree_eq_zero_of_isUnit u]; exact (mem_Icc.mp hr).1)
  apply ne
  change b ((g.coeff r).coeff 0) = 0
  have e := congrArg (fun p : K[X] ↦ p.coeff 0) z
  simp only [change,coeff_map,coe_mapRingHom,coeff_zero] at e
  exact e

end Plane

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPAt
section


/-! # Maps from a plane coordinate ring are pairs of coordinates obeying one equation -/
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

open Function Module Polynomial IsLocalRing
open scoped Polynomial
variable {R T K F : Type u} [CommRing R] [CommRing T] [Field K] [Field F]

namespace Plane
variable {S D : Type u} [CommRing S] [CommRing D]

variable {f : R[X][X]} {a : R →+* T} {x y : T}

def lift (h : atPt a x y f = 0) : AdjoinRoot f →+* T :=
  AdjoinRoot.lift (eval₂RingHom a x) y h

theorem lift_cx (h : atPt a x y f = 0) : lift h (cx f) = x := by
  change AdjoinRoot.lift _ _ h (AdjoinRoot.of f X) = x
  rw [AdjoinRoot.lift_of,coe_eval₂RingHom,eval₂_X]

theorem lift_cy (h : atPt a x y f = 0) : lift h (cy f) = y :=
  AdjoinRoot.lift_root h

theorem lift_c (h : atPt a x y f = 0) (r : R) : lift h (algebraMap R (AdjoinRoot f) r) = a r := by
  change AdjoinRoot.lift _ _ h (AdjoinRoot.of f (C r)) = a r
  rw [AdjoinRoot.lift_of,coe_eval₂RingHom,eval₂_C]

theorem ext (p q : AdjoinRoot f →+* T)
    (h : ∀ r, p (algebraMap R (AdjoinRoot f) r) = q (algebraMap R (AdjoinRoot f) r))
    (h₁ : p (cx f) = q (cx f)) (h₂ : p (cy f) = q (cy f)) : p = q := by
  have coe : p.comp (AdjoinRoot.of f) = q.comp (AdjoinRoot.of f) :=
    Polynomial.ringHom_ext h h₁
  have eq : p.comp (AdjoinRoot.mk f) = q.comp (AdjoinRoot.mk f) :=
    Polynomial.ringHom_ext (fun t ↦ DFunLike.congr_fun coe t) h₂
  exact RingHom.ext fun t ↦ by
    obtain ⟨r,rfl⟩ := AdjoinRoot.mk_surjective t
    exact DFunLike.congr_fun eq r

theorem rel_hom (p : AdjoinRoot f →+* T) :
    atPt (p.comp (algebraMap R (AdjoinRoot f))) (p (cx f)) (p (cy f)) f = 0 := by
  rw [← hom_at,rel,map_zero]

end Plane

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPChooseField
section





/-! # Realizing an injected domain in a field over an arbitrary ambient ring -/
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

open Function Module Polynomial IsLocalRing
open scoped Polynomial
variable {R T K F : Type u} [CommRing R] [CommRing T] [Field K] [Field F]

namespace Plane
variable {S D : Type u} [CommRing S] [CommRing D]

open scoped nonZeroDivisors

theorem choose_field [IsDomain R] (f : R →+* S) (hi : Injective f) :
    ∃ (T : Type u) (_ : Field T) (b : S →+* T), Injective (b.comp f) := by
  let U := (R⁰).map f
  have h : Disjoint ((⊥ : Ideal S) : Set S) U := by
    rw [Set.disjoint_left]
    rintro _ h ⟨x,hx,rfl⟩
    exact (map_ne_zero_iff f hi).mpr (nonZeroDivisors.ne_zero hx)
      (Ideal.mem_bot.mp h)
  obtain ⟨P,hP,_,hp⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal S) U h
  let q := Ideal.Quotient.mk P
  let k := algebraMap (S ⧸ P) (FractionRing (S ⧸ P))
  refine ⟨FractionRing (S ⧸ P),inferInstance,k.comp q,?_⟩
  rw [RingHom.comp_assoc]
  suffices h : Injective (q.comp f) from (IsFractionRing.injective (S ⧸ P) (FractionRing (S ⧸ P))).comp h
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hn
  exact (Set.disjoint_left.mp hp) (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    ⟨x,mem_nonZeroDivisors_of_ne_zero hn,rfl⟩

end Plane

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPPiFactor
section


/-! # Proper plane factors lift simultaneously to the product ring -/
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

open Function Module Polynomial IsLocalRing
open scoped Polynomial
variable {R T K F : Type u} [CommRing R] [CommRing T] [Field K] [Field F]

namespace Plane
variable {S D : Type u} [CommRing S] [CommRing D]

variable {ι : Type u} {E : ι → Type u} [∀ i, Field (E i)]

theorem pi_factor {f : R[X][X]} (hm : f.Monic) (a : ∀ i, R →+* E i)
    (g : ∀ i, (E i)[X][X]) (h : ∀ i, g i ∣ change (a i) f) (p : ∀ i, ¬ IsUnit (g i)) :
    ∃ u : (∀ i, E i)[X][X], (∀ i, change (proj E i) u = g i) ∧
      ∀ (L : Type u) [Field L] (b : (∀ i, E i) →+* L), ¬ IsUnit (change b u) := by
  obtain ⟨u,hu⟩ := reconstruct g fun i ↦ bounds (a i) hm (h i)
  refine ⟨u,hu,fun L _ b ↦ pi_nonunit b f.natDegree u ?_⟩
  intro i
  rw [hu]
  obtain ⟨r,hr,le,ne⟩ := proper_factor (hm.map (mapRingHom (a i))) (h i) (p i)
  exact ⟨r,hr,le.trans natDegree_map_le,ne⟩

theorem pi_obstruction {f : R[X][X]} (hm : f.Monic) (a : ∀ i, R →+* E i)
    (h : ∀ i, ∃ g t, change (a i) f = g * t ∧ ¬ IsUnit g ∧ ¬ IsUnit t)
    (b : (∀ i, E i) →+* K) :
    ¬ Irreducible (change (b.comp (Pi.ringHom a)) f) := by
  choose g t he hg ht using h
  obtain ⟨u,hu,nu⟩ := pi_factor hm a g (fun i ↦ ⟨t i,he i⟩) hg
  obtain ⟨v,hv,nv⟩ := pi_factor hm a t (fun i ↦ ⟨g i,(he i).trans (mul_comm _ _)⟩) ht
  have e : change (Pi.ringHom a) f = u * v := by
    apply pi_ext
    intro i
    rw [change_comp,show (proj E i).comp (Pi.ringHom a) = a i from rfl,he]
    rw [show change (proj E i) (u * v) = change (proj E i) u * change (proj E i) v from
      Polynomial.map_mul _,hu,hv]
  intro hi
  apply (hi.isUnit_or_isUnit (a:=change b u) (b:=change b v) ?_).elim (nu K b) (nv K b)
  rw [← change_comp,e]
  exact Polynomial.map_mul _

end Plane

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPSpread
section



/-! # Generic absolute irreducibility spreads to an explicit nonempty open set -/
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

open Function Module Polynomial IsLocalRing
open scoped Polynomial
variable {R T K F : Type u} [CommRing R] [CommRing T] [Field K] [Field F]

namespace Plane
variable {S D : Type u} [CommRing S] [CommRing D]

def Absolute (f : R[X][X]) : Prop :=
  ∀ (L : Type u) [Field L] (a : R →+* L), Injective a → Irreducible (change a f)

theorem bad_factor {f : R[X][X]} (hm : f.Monic) (hd : 0 < f.natDegree) (a : R →+* K)
    (h : ¬ Irreducible (change a f)) :
    ∃ g t, change a f = g * t ∧ ¬ IsUnit g ∧ ¬ IsUnit t := by
  by_contra! H
  apply h
  constructor
  · intro u
    have e := natDegree_eq_zero_of_isUnit u
    rw [change,hm.natDegree_map] at e
    exact hd.ne' e
  · intro g t he
    exact or_iff_not_imp_left.mpr (H g t he)

theorem spread [IsDomain R] {f : R[X][X]} (hm : f.Monic) (hd : 0 < f.natDegree)
    (hg : Absolute f) :
    ∃ x : R, x ≠ 0 ∧ ∀ (L : Type u) [Field L] (a : R →+* L), a x ≠ 0 → Irreducible (change a f) := by
  by_contra! h
  let I := {x : R // x ≠ 0}
  choose E l a ha hb using fun i : I ↦ h i.val i.property
  have hi : Injective (Pi.ringHom a) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hn
    exact ha ⟨x,hn⟩ (congrFun hx ⟨x,hn⟩)
  obtain ⟨L,m,b,hb'⟩ := choose_field _ hi
  exact pi_obstruction hm a (fun i ↦ bad_factor hm hd (a i) (hb i)) b (hg L _ hb')

#print axioms spread

end Plane

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPBase
section



/-! # Monogenic base change for a plane coordinate ring -/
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

open Function Module Polynomial IsLocalRing
open scoped Polynomial
variable {R T K F : Type u} [CommRing R] [CommRing T] [Field K] [Field F]

namespace Plane
variable {S D : Type u} [CommRing S] [CommRing D]

open scoped TensorProduct
open Algebra.TensorProduct

theorem geom [Algebra R S] (f : R[X][X]) [IsDomain (AdjoinRoot (change (algebraMap R S) f))] :
    IsDomain ((AdjoinRoot f) ⊗[R] S) := by
  let a := algebraMap R S
  let g := change a f
  let b := algebraMap S (AdjoinRoot g)
  let u := (algebraMap S (AdjoinRoot g)).comp a
  have h : atPt u (cx g) (cy g) f = 0 := by
    change atPt (b.comp a) _ _ _ = 0
    rw [← at_change]
    exact rel g
  let e : AdjoinRoot f →ₐ[R] AdjoinRoot g := ⟨lift h, lift_c h⟩
  let c : S →ₐ[R] AdjoinRoot g := IsScalarTower.toAlgHom R S (AdjoinRoot g)
  let p := Algebra.TensorProduct.lift e c (fun x y ↦ Commute.all _ _)
  let i : AdjoinRoot f →ₐ[R] ((AdjoinRoot f) ⊗[R] S) := includeLeft
  let j : S →ₐ[R] ((AdjoinRoot f) ⊗[R] S) := includeRight
  have he : j.toRingHom.comp a = i.toRingHom.comp (algebraMap R (AdjoinRoot f)) :=
    RingHom.ext fun r ↦ (j.commutes r).trans (i.commutes r).symm
  have h' : atPt j.toRingHom (i (cx f)) (i (cy f)) g = 0 := by
    rw [show g = change a f from rfl,at_change,he]
    exact rel_hom i.toRingHom
  let q := lift h'
  have hi : q.comp e.toRingHom = i.toRingHom := by
    apply ext
    · intro r
      change q (lift h _) = _
      rw [lift_c]
      exact (lift_c h' (a r)).trans (DFunLike.congr_fun he r)
    · change q (lift h _) = _
      rw [lift_cx]
      exact lift_cx h'
    · change q (lift h _) = _
      rw [lift_cy]
      exact lift_cy h'
  have left : LeftInverse q p := by
    intro t
    induction t with
    | zero => rw [map_zero,map_zero]
    | tmul x y =>
      rw [show p (x ⊗ₜ[R] y) = e x * c y from rfl,map_mul]
      rw [show q (e x) = i x from DFunLike.congr_fun hi x,
        show q (c y) = j y from lift_c h' y]
      change (x ⊗ₜ[R] (1 : S)) * ((1 : AdjoinRoot f) ⊗ₜ[R] y) = _
      rw [tmul_mul_tmul,mul_one,one_mul]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  exact Injective.isDomain p left.injective

end Plane

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPScaled
section





/-! # Moving monic plane models to the ring of integers by scaling the second coordinate -/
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

open Function Module Polynomial IsLocalRing
open scoped Polynomial
variable {R T K F : Type u} [CommRing R] [CommRing T] [Field K] [Field F]

namespace Plane
variable {S D : Type u} [CommRing S] [CommRing D]

open scoped nonZeroDivisors

def scaleEquiv [IsDomain R] (c : Rˣ) : R[X] ≃* R[X] where
  toFun p := p.scaleRoots (c : R)
  invFun p := p.scaleRoots ((c⁻¹ : Rˣ) : R)
  left_inv p := by dsimp; rw [← scaleRoots_mul,Units.mul_inv,scaleRoots_one]
  right_inv p := by dsimp; rw [← scaleRoots_mul,Units.inv_mul,scaleRoots_one]
  map_mul' p q := mul_scaleRoots_of_noZeroDivisors p q _

theorem scale_absolute {f : K[X][X]} (hm : f.Monic) (h : Absolute f) {c : K} (hc : c ≠ 0) :
    Absolute (f.scaleRoots (C c)) := by
  intro L _ a ha
  rw [change,map_scaleRoots _ _ _ (by rw [hm.leadingCoeff,map_one]; exact one_ne_zero),
    coe_mapRingHom,map_C]
  have u := (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff a ha).mpr hc)).map (C : L →+* L[X])
  exact (scaleEquiv u.unit).irreducible_iff.mpr (h L a ha)

theorem unscale {f : K[X][X]} (a : K →+* F) {c : K} (hc : c ≠ 0) {x y : F}
    (h : atPt a x y (f.scaleRoots (C c)) = 0) :
    atPt a x (y / a c) f = 0 := by
  have ne := (map_ne_zero_iff a a.injective).mpr hc
  have z := scaleRoots_eval₂_mul (p:=f) (eval₂RingHom a x) (y / a c) (C c)
  rw [coe_eval₂RingHom,eval₂_C,mul_div_cancel₀ _ ne] at z
  exact (mul_eq_zero.mp (z.symm.trans h)).resolve_left (pow_ne_zero _ ne)

variable [IsDomain R] [Algebra R K] [IsFractionRing R K]

theorem integral_f {f : K[X][X]} (hm : f.Monic) :
    ∃ (g : R[X][X]) (c : K), c ≠ 0 ∧ g.Monic ∧
      change (algebraMap R K) g = f.scaleRoots (C c) := by
  let i := algebraMap R K
  letI := (mapRingHom i).toAlgebra
  haveI := Polynomial.isLocalization (R⁰) K
  let U : Submonoid R[X] := (R⁰).map C
  have e := IsLocalization.scaleRoots_commonDenom_mem_lifts U f
    (by rw [hm.leadingCoeff]; exact one_mem _)
  let d : U := IsLocalization.commonDenom U f.support f.coeff
  obtain ⟨g,hg,_,m⟩ := lifts_and_natDegree_eq_and_monic e ((monic_scaleRoots_iff _).mpr hm)
  obtain ⟨a,ha,he⟩ := d.property
  refine ⟨g,i a,(map_ne_zero_iff i (IsFractionRing.injective R K)).mpr
    (nonZeroDivisors.ne_zero ha),m,?_⟩
  change change i g = f.scaleRoots (mapRingHom i d.val) at hg
  rw [← he,coe_mapRingHom,map_C] at hg
  exact hg

theorem integral_δ {δ : K[X]} (hd : δ ≠ 0) :
    ∃ (e : R[X]) (c : K), e ≠ 0 ∧ e.map (algebraMap R K) = δ * C c := by
  let i := algebraMap R K
  letI := (mapRingHom i).toAlgebra
  haveI := Polynomial.isLocalization (R⁰) K
  obtain ⟨⟨e,d⟩,h⟩ := IsLocalization.surj ((R⁰).map C) δ
  obtain ⟨a,ha,he⟩ := d.property
  change δ * mapRingHom i d.val = mapRingHom i e at h
  rw [← he,coe_mapRingHom,map_C] at h
  refine ⟨e,i a,?_,h.symm⟩
  intro z
  rw [z,Polynomial.map_zero] at h
  exact mul_ne_zero hd ((map_ne_zero_iff _ C_injective).mpr
    ((map_ne_zero_iff i (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero ha))) h

theorem absolute_of_generic {g : R[X][X]} (h : Absolute (change (algebraMap R K) g)) :
    Absolute g := by
  intro L _ a ha
  let b : K →+* L := IsFractionRing.lift ha
  have e : b.comp (algebraMap R K) = a := RingHom.ext (IsFractionRing.lift_algebraMap ha)
  have q := h L b b.injective
  rwa [change_comp,e] at q

end Plane

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPRegular
section


/-! # The principal open of geometrically integral, generically separable reductions -/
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

open Function Module Polynomial IsLocalRing
open scoped Polynomial
variable {R T K F : Type u} [CommRing R] [CommRing T] [Field K] [Field F]

namespace Plane
variable {S D : Type u} [CommRing S] [CommRing D]

theorem opens [IsDomain R] [CharZero R] {f : R[X][X]} (hm : f.Monic) (hd : 0 < f.natDegree)
    (hg : Absolute f) {δ : R[X]} (hδ : δ ≠ 0) :
    ∃ x : R, x ≠ 0 ∧ ∀ (L : Type u) [Field L] (a : R →+* L), a x ≠ 0 →
      Absolute (change a f) ∧ derivative (change a f) ≠ 0 ∧ δ.map a ≠ 0 := by
  have d : derivative f ≠ 0 := fun h ↦ hd.ne' (natDegree_eq_zero_of_derivative_eq_zero h)
  let i := (derivative f).natDegree
  let j := ((derivative f).coeff i).natDegree
  let k := δ.natDegree
  have hj : (((derivative f).coeff i).coeff j) ≠ 0 :=
    leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr d)
  have hk : δ.coeff k ≠ 0 := leadingCoeff_ne_zero.mpr hδ
  obtain ⟨r,hr,c⟩ := spread hm hd hg
  refine ⟨r * ((derivative f).coeff i).coeff j * δ.coeff k,mul_ne_zero (mul_ne_zero hr hj) hk,
    fun L _ a h ↦ ?_⟩
  rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at h
  refine ⟨fun E _ b ib ↦ ?_,fun e ↦ h.1.2 ?_,fun e ↦ h.2 ?_⟩
  · rw [change_comp]
    exact c E _ ((map_ne_zero_iff _ ib).mpr h.1.1)
  · rw [change,derivative_map] at e
    have r := congrArg (fun t : L[X][X] ↦ (t.coeff i).coeff j) e
    simpa only [coeff_map,coe_mapRingHom,coeff_zero] using r
  · rw [← coeff_map,e,coeff_zero]

end Plane

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMPowerDomain
section



/-! # Integral tensor powers over algebraically closed fields -/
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
variable {F A B : Type u} [Field F] [IsAlgClosed F]
    [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]

namespace Power
variable {ι : Type u}

theorem embedding (P : Power F A ι B) {C : Type u} [CommRing C] [Algebra F C]
    (Q : Power F A ι C) : ∃ f : B →ₐ[F] C, Injective f := by
  obtain ⟨f,hf,_⟩ := P.covers C Q.node
  obtain ⟨g,hg,_⟩ := Q.covers B P.node
  have e : g.comp f = AlgHom.id F B := (P.covers B P.node).unique
    (fun i ↦ by rw [AlgHom.comp_assoc,hf,hg]) (fun _ ↦ rfl)
  exact ⟨f, (show LeftInverse g f from fun x ↦ DFunLike.congr_fun e x).injective⟩

variable [Algebra.FiniteType F A] [IsDomain A]

theorem exists_domain (ι : Type u) [Finite ι] :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra F R), IsDomain R ∧ Nonempty (Power F A ι R) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨R,r,a,d,⟨P⟩⟩ := ih
    exact ⟨R,r,a,d,⟨P.reindex e⟩⟩
  | h_empty => exact ⟨F,inferInstance,inferInstance,inferInstance,⟨empty F A⟩⟩
  | h_option ih =>
    obtain ⟨R,r,a,d,⟨P⟩⟩ := ih
    exact ⟨_,inferInstance,inferInstance,tensor_domain,⟨P.step⟩⟩

theorem domain [Finite ι] (P : Power F A ι B) : IsDomain B := by
  obtain ⟨R,r,a,d,⟨Q⟩⟩ := exists_domain (F:=F) (A:=A) ι
  obtain ⟨f,hf⟩ := P.embedding Q
  exact Function.Injective.isDomain f hf

end Power

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMProlong
section



/-! # Extending points to scalar extensions -/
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
variable {K E A B F R T : Type u} [Field K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [Field F] [Algebra K F] [CommRing R] [Algebra K R] [Algebra F R] [IsScalarTower K F R]
    [CommRing T] [Algebra K T] [Algebra F T] [IsScalarTower K F T]

variable (F)
def scalar (f : A →ₐ[K] T) : F ⊗[K] A →ₐ[F] T :=
  Algebra.TensorProduct.lift (Algebra.ofId F T) f (fun _ _ ↦ Commute.all _ _)

@[simp] theorem scalar_tmul (f : A →ₐ[K] T) (x : F) (a : A) :
    scalar F f (x ⊗ₜ[K] a) = algebraMap F T x * f a := rfl

variable {F}

def source (f : F ⊗[K] A →ₐ[F] T) : A →ₐ[K] T :=
  (f.restrictScalars K).comp Algebra.TensorProduct.includeRight

@[simp] theorem source_apply (f : F ⊗[K] A →ₐ[F] T) (a : A) :
    source f a = f ((1:F) ⊗ₜ[K] a) := rfl

@[simp] theorem source_scalar (f : A →ₐ[K] T) : source (scalar F f) = f :=
  AlgHom.ext fun a ↦ by simp

@[simp] theorem scalar_source (f : F ⊗[K] A →ₐ[F] T) : scalar F (source f) = f := by
  refine AlgHom.ext fun z ↦ ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x a =>
    rw [scalar_tmul,source_apply,← Algebra.smul_def,← map_smul,TensorProduct.smul_tmul',
      smul_eq_mul,mul_one]

theorem source_injective : Injective (source (F:=F) (K:=K) (A:=A) (T:=T)) :=
  (show LeftInverse (scalar F) source from scalar_source).injective

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMBranches
section


/-! # Coordinates of the universal point on each Galois branch -/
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
variable {K E A B F R T : Type u} [Field K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [Field F] [Algebra K F] [CommRing R] [Algebra K R] [Algebra F R] [IsScalarTower K F R]
    [CommRing T] [Algebra K T] [Algebra F T] [IsScalarTower K F T]

namespace Weil
variable (W : Weil K E A B) (j : E →ₐ[K] F)

def value (f : B →ₐ[K] R) : A →ₐ[K] R ⊗[K] E := (extend E f).comp W.origin

def project (u : E →ₐ[K] R) (f : B →ₐ[K] R) : A →ₐ[K] R :=
  ((evaluate u).restrictScalars K).comp (W.value f)

@[simp] theorem project_apply (u : E →ₐ[K] R) (f : B →ₐ[K] R) (a : A) :
    W.project u f a = evaluate u (extend E f (W.origin a)) := rfl

def apart (f : B →ₐ[K] R) (σ : E ≃ₐ[K] E) : A →ₐ[K] R :=
  ((branch R j σ).restrictScalars K).comp (W.value f)

@[simp] theorem apart_apply (f : B →ₐ[K] R) (σ : E ≃ₐ[K] E) (a : A) :
    W.apart j f σ a = branch R j σ (extend E f (W.origin a)) := rfl

variable [FiniteDimensional K E] [IsGalois K E]

theorem apart_injective :
    Injective (W.apart j (R:=R)) := by
  intro f g h
  refine W.inject _ _ (AlgHom.ext fun a ↦ ?_)
  apply (branches_bijective R j).injective
  exact funext fun σ ↦ DFunLike.congr_fun (congrFun h σ) a

theorem apart_surjective :
    Surjective (W.apart j (R:=R)) := by
  intro q
  let p := (((branchEquiv R j).symm.toAlgHom).restrictScalars K).comp
    (Pi.algHom K (fun _ ↦ R) q)
  obtain ⟨f,hf,_⟩ := W.unique R p
  refine ⟨f,funext fun σ ↦ AlgHom.ext fun a ↦ ?_⟩
  have h : W.value f a = p a := DFunLike.congr_fun hf a
  change branch R j σ (W.value f a) = _
  rw [h]
  exact congrFun ((branchEquiv R j).apply_symm_apply
    ((Pi.algHom K (fun _ ↦ R) q) a)) σ

def factor (σ : E ≃ₐ[K] E) : F ⊗[K] A →ₐ[F] F ⊗[K] B :=
  scalar F (W.apart j Algebra.TensorProduct.includeRight σ)

theorem source_comp_factor (f : F ⊗[K] B →ₐ[F] R) (σ : E ≃ₐ[K] E) :
    source (f.comp (W.factor j σ)) = W.apart j (source f) σ := by
  refine AlgHom.ext fun a ↦ ?_
  rw [source_apply,AlgHom.comp_apply,factor,scalar_tmul,map_one,one_mul,apart_apply,
    apart_apply,source,extend_comp,AlgHom.comp_apply,branch_extend]

end Weil

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMGeometric
section


/-! # Weil restriction preserves geometric integrality under a finite Galois extension -/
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
variable {K E A B F R T : Type u} [Field K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [Field F] [Algebra K F] [CommRing R] [Algebra K R] [Algebra F R] [IsScalarTower K F R]
    [CommRing T] [Algebra K T] [Algebra F T] [IsScalarTower K F T]

namespace Weil
variable (W : Weil K E A B) (j : E →ₐ[K] F) [FiniteDimensional K E] [IsGalois K E]

def overClosure : Power F (F ⊗[K] A) (E ≃ₐ[K] E) (F ⊗[K] B) where
  node := W.factor j
  covers R _ _ q := by
    letI := Algebra.compHom R (algebraMap K F)
    haveI : IsScalarTower K F R := IsScalarTower.of_algebraMap_eq' rfl
    obtain ⟨f,hf⟩ := W.apart_surjective j (fun σ ↦ source (q σ))
    refine ⟨scalar F f,fun σ ↦ ?_,fun g hg ↦ ?_⟩
    · apply source_injective
      rw [source_comp_factor,source_scalar,hf]
    apply source_injective (K:=K)
    rw [source_scalar]
    apply W.apart_injective j
    funext σ
    rw [← W.source_comp_factor,hg,hf]

include W j in
theorem geometric [IsAlgClosed F] [Algebra.Smooth K A]
    (h : IsDomain (A ⊗[K] F)) : IsDomain (B ⊗[K] F) := by
  haveI : IsDomain (F ⊗[K] A) :=
    Function.Injective.isDomain (Algebra.TensorProduct.comm K F A).toRingEquiv.toRingHom
      (Algebra.TensorProduct.comm K F A).injective
  haveI : IsDomain (F ⊗[K] B) := (W.overClosure j).domain
  exact Function.Injective.isDomain (Algebra.TensorProduct.comm K B F).toRingEquiv.toRingHom
    (Algebra.TensorProduct.comm K B F).injective

end Weil

end BUFM.PositiveBG.Specialization.Approx
end

end
