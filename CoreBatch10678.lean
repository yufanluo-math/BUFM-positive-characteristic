import CoreBatch10565
import RedNPoint
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import CoreBatch10613
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic.LinearCombination
import CoreBatch10601
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import CoreBatch10653
import BUFM.EigenFamily
import CoreBatch10549
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Finiteness.Cardinality


-- RedPResidue
section





/-! # Regular closed points of varying residue degrees on plane curves -/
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
variable {k : Type u} [Field k]

theorem has_point [Finite k] {f : k[X][X]} (hm : f.Monic)
    (hg : Irreducible (change (algebraMap k (AlgebraicClosure k)) f))
    (hd : derivative f ≠ 0) {δ : k[X]} (hδ : δ ≠ 0) {n : ℕ} (hn : 1 < n) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (_ : Finite F) (x y : F),
      atPt (algebraMap k F) x y f = 0 ∧ atPt (algebraMap k F) x y (derivative f) ≠ 0 ∧
      δ.eval₂ (algebraMap k F) x ≠ 0 ∧ ¬ n ∣ finrank k F := by
  let a := algebraMap k (AlgebraicClosure k)
  haveI : IsDomain (AdjoinRoot (change a f)) := AdjoinRoot.isDomain_of_prime hg.prime
  haveI := geom (S:=AlgebraicClosure k) f
  have hi := Monic.irreducible_of_irreducible_map (mapRingHom a) f hm hg
  haveI : IsDomain (AdjoinRoot f) := AdjoinRoot.isDomain_of_prime hi.prime
  have hp : 0 < f.natDegree := Nat.pos_of_ne_zero fun h ↦ hd (by
    rw [eq_C_of_natDegree_eq_zero h,derivative_C])
  have ne : AdjoinRoot.of f δ ≠ 0 :=
    (map_ne_zero_iff _ (AdjoinRoot.of.injective_of_degree_ne_zero
      (natDegree_pos_iff_degree_pos.mp hp).ne')).mpr hδ
  have d : AdjoinRoot.mk f (derivative f) ≠ 0 :=
    AdjoinRoot.mk_ne_zero_of_degree_lt hm hd (degree_derivative_lt hm.ne_zero)
  let b := (AdjoinRoot.powerBasis' hm).basis.reindex (Equiv.ulift.{u}.symm)
  obtain ⟨F,m,w,_,π,t,r⟩ := Residue.point b (mul_ne_zero d ne) hn
  rw [map_mul,mul_ne_zero_iff] at t
  have he : π.toRingHom.comp (algebraMap k (AdjoinRoot f)) = algebraMap k F :=
    RingHom.ext π.commutes
  refine ⟨F,m,w,‹Finite F›,π.toRingHom (cx f),π.toRingHom (cy f),?_,?_,?_,r⟩
  · rw [← he]
    exact rel_hom π.toRingHom
  · rw [← he,← hom_at,atPt,← of_eq]
    change π (aeval (cy f) (derivative f)) ≠ 0
    rw [cy,AdjoinRoot.aeval_eq]
    exact t.1
  · rw [← he,← hom_eval₂]
    change π ((eval₂RingHom (algebraMap k (AdjoinRoot f)) (cx f)) δ) ≠ 0
    rw [← of_eq]
    exact t.2

end Plane

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedQNormalize
section




/-! # Finite coordinates for an affine domain -/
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

open Function Module Polynomial
open scoped Polynomial nonZeroDivisors TensorProduct
namespace Chart
variable {k A E : Type u} [Field k] [CommRing A] [Algebra k A] [Field E]
    {σ : Type u}

theorem normalization (k A : Type u) [Field k] [CommRing A] [Nontrivial A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ (σ : Type u) (_ : Fintype σ) (x : MvPolynomial σ k →ₐ[k] A), Injective x ∧ x.Finite := by
  obtain ⟨n,g,hg,h⟩ := exists_finite_inj_algHom_of_fg k A
  let e := MvPolynomial.renameEquiv k (Equiv.ulift.{u} : ULift.{u} (Fin n) ≃ Fin n)
  exact ⟨ULift.{u} (Fin n),inferInstance,g.comp e.toAlgHom,hg.comp e.injective,
    h.comp (AlgHom.Finite.of_surjective _ e.surjective)⟩

end Chart

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedSAverage
section



/-! # Linear lifts and separability averaging across a square-zero ideal -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Module Matrix
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {ι : Type v} [Fintype ι] {b : Basis ι R A} {c : ι → A}

namespace Dual
variable {B : Type u} [CommRing B] [Algebra R B]
  {I : Ideal B} {φ : A →ₐ[R] B ⧸ I}
  {f : A →ₗ[R] B}

def Lifts (φ : A →ₐ[R] B ⧸ I) (f : A →ₗ[R] B) : Prop :=
  ∀ x, Ideal.Quotient.mk I (f x) = φ x

theorem choose (b : Basis ι R A) (φ : A →ₐ[R] B ⧸ I) : ∃ f, Lifts φ f := by
  choose z hz using fun i ↦ Ideal.Quotient.mk_surjective (φ (b i))
  let f := b.constr R z
  have h : (Ideal.Quotient.mkₐ R I).toLinearMap.comp f = φ.toLinearMap := by
    apply b.ext
    intro i
    change Ideal.Quotient.mk I (f (b i)) = φ (b i)
    rw [show f (b i) = z i from b.constr_basis R z i,hz]
  exact ⟨f,fun x ↦ DFunLike.congr_fun h x⟩

theorem nil (hI : I^2 = ⊥) {x y : B} (hx : Ideal.Quotient.mk I x = 0)
    (hy : Ideal.Quotient.mk I y = 0) : x*y=0 := by
  have h : x*y ∈ I^2 := by
    rw [_root_.sq]
    exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp hx)
      (Ideal.Quotient.eq_zero_iff_mem.mp hy)
  rw [hI] at h
  exact h

def avg (b : Basis ι R A) (c : ι → A) (f : A →ₗ[R] B) : A →ₗ[R] B where
  toFun x := ∑ i, f (x*b i) * f (c i)
  map_add' := by
    intro a b
    simp only [add_mul,map_add,sum_add_distrib]
  map_smul' := by
    intro a b
    simp only [smul_mul_assoc,map_smul,RingHom.id_apply,Finset.smul_sum]

theorem avg_eval (b : Basis ι R A) (c : ι → A) (f : A →ₗ[R] B) (x : A) :
    avg b c f x = ∑ i, f (x*b i) * f (c i) := rfl

variable (h : Dual b c)
include h
theorem avg_lifts (hf : Lifts φ f) : Lifts φ (avg b c f) := by
  intro x
  rw [avg_eval,map_sum]
  simp only [map_mul,hf _]
  have he := congrArg φ h.total
  rw [map_sum,map_one] at he
  simp only [map_mul] at he
  simp only [mul_assoc,← Finset.mul_sum,he,mul_one]

end Dual

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSMixed
section


/-! # A multiplication identity for the averaged lift -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Module Matrix
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {ι : Type v} [Fintype ι] {b : Basis ι R A} {c : ι → A}

namespace Dual
variable {B : Type u} [CommRing B] [Algebra R B]
  {I : Ideal B} {φ : A →ₐ[R] B ⧸ I}
  {f : A →ₗ[R] B}


variable (h : Dual b c)
include h

theorem pair (f : A →ₗ[R] B) (x y : A) :
    avg b c f (x*y) = ∑ i, f (x*b i)*f (y*c i) := by
  have e := h.slide (f.comp (Algebra.lmul R A x)) f y
  simpa only [LinearMap.comp_apply,Algebra.coe_lmul_eq_mul,avg_eval, mul_assoc] using e

theorem left (f : A →ₗ[R] B) (x : A) :
    avg b c f x = ∑ i, f (b i)*f (x*c i) := h.slide f f x

theorem mixed (hI : I^2 = ⊥) (hf : Lifts φ f) (x y : A) :
    avg b c f (x*y) = f x * avg b c f y + f y * avg b c f x -
      f x * f y * avg b c f 1 := by
  rw [h.pair f x y,h.left f y,avg_eval,avg_eval]
  simp only [Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib, one_mul]
  apply sum_congr rfl
  intro i _
  have e (a z : A) : Ideal.Quotient.mk I (f (a*z)-f a*f z) = 0 := by
    rw [map_sub,map_mul (Ideal.Quotient.mk I),hf _,hf _,hf _,map_mul,sub_self]
  linear_combination nil hI (e x (b i)) (e y (c i))

end Dual

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSExistence
section


/-! # The unique transport of a homomorphism across a square-zero ideal -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Module Matrix
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {ι : Type v} [Fintype ι] {b : Basis ι R A} {c : ι → A}

namespace Dual
variable {B : Type u} [CommRing B] [Algebra R B]
  {I : Ideal B} {φ : A →ₐ[R] B ⧸ I}
  {f : A →ₗ[R] B}


variable (h : Dual b c)
include h

theorem surjective (hI : I^2 = ⊥) (φ : A →ₐ[R] B ⧸ I) :
    ∃ q : A →ₐ[R] B, (Ideal.Quotient.mkₐ R I).comp q = φ := by
  obtain ⟨f,hf⟩ := choose b φ
  let ℓ := avg b c f
  have hh : Lifts φ ℓ := h.avg_lifts hf
  let u := 2-ℓ 1
  have hu : Ideal.Quotient.mk I u = 1 := by
    dsimp only [u]
    rw [map_sub,map_ofNat,hh _,map_one]
    ring
  have hv : u * ℓ 1 = 1 := by
    have e : Ideal.Quotient.mk I (ℓ 1-1) = 0 := by rw [map_sub,hh _,map_one,map_one,sub_self]
    dsimp only [u]
    linear_combination - (nil hI e e)
  let g : A →ₗ[R] B := u • ℓ
  have eg (x : A) : g x = u*ℓ x := rfl
  have hg : Lifts φ g := by
    intro x
    rw [eg,map_mul,hu,one_mul,hh _]
  have ht (x : A) : Ideal.Quotient.mk I (g x-f x) = 0 := by
    rw [map_sub,hg _,hf _,sub_self]
  have hone : g 1 = 1 := hv
  have hm (x y : A) : g (x*y) = g x * g y := by
    have e := nil hI (ht x) (ht y)
    have hs : ℓ (x*y) = f x * ℓ y + f y * ℓ x - f x * f y * ℓ 1 := h.mixed hI hf x y
    rw [eg,eg] at e
    rw [eg,eg,eg]
    linear_combination u * hs - f x * f y * hv - e
  let q : A →ₐ[R] B :=
    { toFun := g
      map_zero' := map_zero g
      map_one' := hone
      map_add' := map_add g
      map_mul' := hm
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one,map_smul,hone,Algebra.algebraMap_eq_smul_one] }
  exact ⟨q,AlgHom.ext hg⟩

end Dual

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSUniqueness
section


/-! # Uniqueness of a homomorphism lift via trace duality -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Module Matrix
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {ι : Type v} [Fintype ι] {b : Basis ι R A} {c : ι → A}

namespace Dual
variable {B : Type u} [CommRing B] [Algebra R B]
  {I : Ideal B} {φ : A →ₐ[R] B ⧸ I}
  {f : A →ₗ[R] B}


variable (h : Dual b c)
include h

theorem unique (hI : I^2 = ⊥) (p q : A →ₐ[R] B)
    (e : (Ideal.Quotient.mkₐ R I).comp p = (Ideal.Quotient.mkₐ R I).comp q) :
    p = q := by
  have eh (x : A) : Ideal.Quotient.mk I (p x) = Ideal.Quotient.mk I (q x) :=
    DFunLike.congr_fun e x
  let u := ∑ i, p (b i) * q (c i)
  have hu : Ideal.Quotient.mk I u = 1 := by
    have hh := congrArg ((Ideal.Quotient.mk I).comp q.toRingHom) h.total
    simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      map_sum,map_mul,map_one] at hh
    simp only [u,map_sum,map_mul,eh]
    exact hh
  have hm (x : A) : p x * u = q x * u := by
    have hh := h.slide p.toLinearMap q.toLinearMap x
    simp only [AlgHom.toLinearMap_apply,map_mul,mul_assoc] at hh
    unfold u
    simp only [Finset.mul_sum]
    exact hh.trans (sum_congr rfl (fun i _ ↦ mul_left_comm _ _ _))
  ext x
  have hq := nil hI
    (show Ideal.Quotient.mk I (p x-q x) = 0 by rw [map_sub,eh,sub_self])
    (show Ideal.Quotient.mk I (u-1) = 0 by rw [map_sub,hu,map_one,sub_self])
  linear_combination hm x - hq

end Dual

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSEtale
section




/-! # A finite free algebra with unimodular trace pairing is etale -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Module Matrix
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {ι : Type v} [Fintype ι] {b : Basis ι R A} {c : ι → A}

theorem Dual.formallyEtale (h : Dual b c) : Algebra.FormallyEtale R A := by
  constructor
  intro B _ _ I hI
  exact ⟨fun {p q} e ↦ h.unique hI p q e, h.surjective hI⟩

theorem etale_of_gram [IsNoetherianRing R] (h : IsUnit (gram b).det) : Algebra.Etale R A := by
  obtain ⟨c,hc⟩ := dual_of_gram h
  haveI : Module.Finite R A := Module.Finite.of_basis b
  exact ⟨hc.formallyEtale, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSLocal
section




/-! # The root extension is local with the same residue field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open IsLocalRing
variable {R : Type u} [CommRing R] [IsLocalRing R] {d : ℕ} [NeZero d] {x : R}

def closedPoint (d : ℕ) [NeZero d] {x : R} (hx : x ∈ maximalIdeal R) :
    Root d x →+* ResidueField R :=
  vanish d x (residue R) ((residue_eq_zero_iff x).mpr hx)

theorem closedPoint_rad (d : ℕ) [NeZero d] {x : R} (hx : x ∈ maximalIdeal R) :
    closedPoint d hx (rad d x) = 0 := vanish_rad _

theorem closedPoint_apply (hx : x ∈ maximalIdeal R) (a : Root d x) :
    closedPoint d hx a = residue R (coord d x 0 a) := vanish_apply _ _

theorem unit_iff_point (hx : x ∈ maximalIdeal R) (a : Root d x) :
    IsUnit a ↔ closedPoint d hx a ≠ 0 := by
  constructor
  · exact fun h ↦ (h.map _).ne_zero
  · intro h
    by_contra ha
    obtain ⟨m,hm,hma⟩ := exists_max_ideal_of_mem_nonunits (a:=a) ha
    haveI := root_finite d x
    have e : m.comap (algebraMap R (Root d x)) = maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal m)
    have ht : rad d x ∈ m := by
      apply hm.isPrime.mem_of_pow_mem d
      rw [rad_pow]
      exact (show x ∈ m.comap (algebraMap R (Root d x)) by rwa [e])
    obtain ⟨w,hw⟩ := const_remainder a
    have hb := m.sub_mem hma (m.mul_mem_right w ht)
    rw [← hw,sub_sub_cancel] at hb
    apply h
    rw [closedPoint_apply,residue_eq_zero_iff,← e]
    exact hb

theorem root_local (d : ℕ) [NeZero d] {x : R} (hx : x ∈ maximalIdeal R) :
    IsLocalRing (Root d x) := by
  haveI := root_nontrivial d x
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  rw [unit_iff_point hx,unit_iff_point hx,map_sub,map_one]
  by_cases e : closedPoint d hx a = 0
  · right; rw [e,sub_zero]; exact one_ne_zero
  · exact Or.inl e

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSRegular
section


/-! # The root parameter is regular and detects units in divisors of its powers -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

variable {R : Type u} [CommRing R] [IsDomain R] {x : R} {d : ℕ} [NeZero d]

theorem rad_regular (d : ℕ) [NeZero d] (hx : x≠0) : IsLeftRegular (rad d x) := by
  rw [← IsLeftRegular.pow_iff (NeZero.pos d),rad_pow]
  intro a b h
  change algebraMap R (Root d x) x * a = algebraMap R (Root d x) x * b at h
  rw [← Algebra.smul_def,← Algebra.smul_def] at h
  apply (basis d x).repr.injective
  ext i
  have e := congrArg (fun z ↦ (basis d x).repr z i) h
  simp only [map_smul,Finsupp.smul_apply,smul_eq_mul] at e
  exact mul_left_cancel₀ hx e

theorem unit_from_power [hp : (Ideal.span ({x} : Set R)).IsPrime] (hx : x≠0)
    {a : Root d x} (ha : reduce d x a ≠ 0) (n : ℕ) (h : a ∣ rad d x ^ n) : IsUnit a := by
  induction n with
  | zero => rwa [pow_zero,← isUnit_iff_dvd_one] at h
  | succ n ih =>
    obtain ⟨b,hb⟩ := h
    rw [pow_succ'] at hb
    have e := congrArg (reduce d x) hb
    rw [map_mul,reduce_rad,zero_mul,map_mul] at e
    obtain ⟨c,rfl⟩ := (reduce_zero b).mp ((mul_eq_zero.mp e.symm).resolve_left ha)
    rw [mul_left_comm a] at hb
    exact ih ⟨c,rad_regular d hx hb⟩

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSDownUnit
section



/-! # The power inclusion of root rings reflects units -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {e q : ℕ} [NeZero e] [NeZero q]

theorem magnify_const (h : d=e*q) (z : Root e x) :
    coord d x 0 (magnify h x z) = coord e x 0 z := by
  have he := magnify_cut h 0 z
  have h0 : stretch h 0 = 0 := by simp [stretch]
  rw [h0,cut_apply] at he
  have h' := congrArg (coord d x 0) he
  rwa [coord_self,coord_self] at h'

open IsLocalRing
theorem magnify_unit [IsLocalRing R] (hx : x ∈ maximalIdeal R) (h : d=e*q)
    (z : Root e x) : IsUnit (magnify h x z) ↔ IsUnit z := by
  rw [unit_iff_point hx,unit_iff_point hx,closedPoint_apply,closedPoint_apply,magnify_const]

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedPBlocks
section


/-! # Many disjoint occurrences of a prescribed length block in a long word -/
noncomputable section
namespace BUFM.Patch.Shirshov
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 330000
universe u
variable {α : Type u}

open List

def join {m : ℕ} (g : Fin m → List α) : List α := (List.ofFn g).flatten

@[simp] theorem join_zero (g : Fin 0 → List α) : join g = [] := by simp [join]

theorem join_succ {m : ℕ} (g : Fin (m+1) → List α) :
    join g = g 0 ++ join (fun i ↦ g i.succ) := by
  simp only [join,List.ofFn_succ,flatten_cons]

def block (α : Type u) (k : ℕ) := {w : List α // w.length = k}

theorem words_finite (α : Type u) [Finite α] (k : ℕ) :
    Set.Finite {w : List α | w.length ≤ k} := by
  have hs : Set.Finite (⋃ i : Fin (k+1), Set.range (@List.ofFn α i.val)) :=
    Set.finite_iUnion fun _ ↦ Set.finite_range _
  apply hs.subset
  intro w hw
  exact Set.mem_iUnion.mpr ⟨⟨w.length,Nat.lt_succ_of_le hw⟩, w.get,List.ofFn_get w⟩

instance block_finite [Finite α] (k : ℕ) : Finite (block α k) := by
  exact ((words_finite α k).subset (t:={w : List α | w.length = k})
    (fun _ h ↦ le_of_eq h)).to_subtype

theorem divide {k n : ℕ} (w : List α) (h : n*k ≤ w.length) :
    ∃ (z : List (block α k)) (b : List α), z.length = n ∧
      w = (z.map Subtype.val).flatten ++ b := by
  induction n generalizing w with
  | zero => exact ⟨[],w,rfl,rfl⟩
  | succ n ih =>
    rw [Nat.succ_mul] at h
    have hw : (w.take k).length = k := by rw [length_take, min_eq_left]; omega
    obtain ⟨z,b,hz,he⟩ := ih (w.drop k) (by rw [length_drop]; omega)
    refine ⟨⟨w.take k,hw⟩ :: z,b,by rw [length_cons,hz],?_⟩
    simp only [map_cons,flatten_cons,append_assoc,← he]
    exact (take_append_drop k w).symm

theorem pigeonhole {β : Type u} [Finite β] [DecidableEq β] (z : List β) (m : ℕ)
    (hz : Nat.card β * m < z.length) : ∃ a : β, m < z.count a := by
  letI := Fintype.ofFinite β
  have count_all : ∀ x : List β, ∑ a : β, x.count a = x.length := by
    intro x
    induction x with
    | nil => simp
    | cons a x ih =>
      simp only [count_cons,beq_iff_eq,Finset.sum_add_distrib,ih,length_cons]
      simp
  by_contra! hb
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun a _ ↦ hb a)
  rw [count_all,Finset.sum_const,Finset.card_univ,smul_eq_mul] at sum
  rw [Nat.card_eq_fintype_card] at hz
  exact Nat.not_le_of_gt hz sum

theorem extract {k : ℕ} [DecidableEq (block α k)]
    (a : block α k) (m : ℕ) (z : List (block α k)) (t : List α)
    (h : m ≤ z.count a) :
    ∃ (p : Fin m → List α) (b : List α),
      t ++ (z.map Subtype.val).flatten = join (fun i ↦ p i ++ a.val) ++ b := by
  induction z generalizing m t with
  | nil =>
    have hm : m = 0 := by simpa using h
    subst m
    exact ⟨Fin.elim0,t,by simp⟩
  | cons x z ih =>
    cases m with
    | zero => exact ⟨Fin.elim0,_,(nil_append _).symm⟩
    | succ m =>
      by_cases eq : x = a
      · subst x
        rw [count_cons_self] at h
        obtain ⟨p,b,hp⟩ := ih m [] (Nat.le_of_succ_le_succ h)
        refine ⟨Fin.cons t p,b,?_⟩
        simp only [nil_append] at hp
        rw [join_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, map_cons,flatten_cons,append_assoc,hp]
      · rw [count_cons_of_ne eq] at h
        obtain ⟨p,b,hp⟩ := ih (m+1) (t++x.val) h
        exact ⟨p,b,by simpa only [map_cons,flatten_cons,append_assoc] using hp⟩

def cutoff (α : Type u) (k m : ℕ) := (Nat.card (block α k)*m+1)*k

theorem many [Finite α] {k m : ℕ} (w : List α) (h : cutoff α k m ≤ w.length) :
    ∃ (a b : List α) (p : Fin m → List α), a.length = k ∧
      w = join (fun i ↦ p i ++ a) ++ b := by
  classical
  obtain ⟨z,b,hz,hw⟩ := divide (k:=k) (n:=Nat.card (block α k)*m+1) w h
  obtain ⟨a,ha⟩ := pigeonhole z m (by rw [hz]; exact Nat.lt_succ_self _)
  obtain ⟨p,t,hp⟩ := extract a m z [] ha.le
  simp only [nil_append] at hp
  exact ⟨a.val,t++b,p,a.property,by rw [hw,hp,append_assoc]⟩

end BUFM.Patch.Shirshov
end

end


-- RedPOrder
section


/-! # Strict decrease of the nonidentity terms of an alternating identity -/
noncomputable section
namespace BUFM.Patch.Shirshov
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 330000
universe u
variable {α : Type u}

variable {m : ℕ}

theorem append_different [LinearOrder α] {x y : List α} (h : x < y) (hl : x.length = y.length)
    (b c : List α) : x ++ b < y ++ c := by
  change List.Lex (· < ·) x y at h
  change List.Lex (· < ·) (x ++ b) (y ++ c)
  induction h with
  | nil => simp at hl
  | rel hh => exact List.Lex.rel hh
  | cons _ ih => exact List.Lex.cons (ih (by simpa using hl))

def slot (p x r : Fin m → List α) (b : List α) : List α :=
  join (fun i ↦ p i ++ x i ++ r i) ++ b

@[simp] theorem slot_zero (p x r : Fin 0 → List α) (b : List α) :
    slot p x r b = b := by simp [slot]

theorem slot_succ (p x r : Fin (m+1) → List α) (b : List α) :
    slot p x r b = p 0 ++ (x 0 ++ (r 0 ++
      slot (fun i ↦ p i.succ) (fun i ↦ x i.succ) (fun i ↦ r i.succ) b)) := by
  unfold slot
  rw [join_succ]
  simp only [List.append_assoc]

theorem slot_length (p x y r : Fin m → List α) (b : List α)
    (hl : ∀ i, (x i).length = (y i).length) :
    (slot p x r b).length = (slot p y r b).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [slot_succ,slot_succ p y]
    simp only [List.length_append,hl, ih (fun i ↦ p i.succ) (fun i ↦ x i.succ)
      (fun i ↦ y i.succ) (fun i ↦ r i.succ) (fun i ↦ hl i.succ)]

variable [LinearOrder α]

theorem slot_decreases (p x y r : Fin m → List α) (b : List α)
    (j : Fin m) (hp : ∀ i, i < j → x i = y i)
    (hl : (x j).length = (y j).length) (hj : x j < y j) :
    slot p x r b < slot p y r b := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [slot_succ,slot_succ p y]
    apply List.Lex.append_left
    cases j using Fin.cases with
    | zero => exact append_different hj hl _ _
    | succ j =>
      rw [hp _ (Fin.succ_pos _)]
      apply List.Lex.append_left
      apply List.Lex.append_left
      exact ih _ (fun i ↦ x i.succ) (fun i ↦ y i.succ) _ j
        (fun i l ↦ hp i.succ (Fin.succ_lt_succ_iff.mpr l)) hl hj

theorem first_motion (σ : Equiv.Perm (Fin m)) (hne : σ ≠ 1) :
    ∃ i : Fin m, i < σ i ∧ ∀ j, j < i → σ j = j := by
  let s := Finset.univ.filter (fun i ↦ σ i ≠ i)
  have h : s.Nonempty := by
    by_contra hs
    apply hne
    apply Equiv.ext
    intro i
    exact by_contra fun hi ↦ hs ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let i := s.min' h
  have hi : σ i ≠ i := (Finset.mem_filter.mp (s.min'_mem h)).2
  have hp (j : Fin m) (hj : j < i) : σ j = j := by
    apply Classical.byContradiction
    intro he
    have hjm : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    exact (not_le_of_gt hj) (s.min'_le j hjm)
  refine ⟨i,?_,hp⟩
  rcases lt_or_gt_of_ne hi with hx|hx
  · exact (hi (σ.injective (hp _ hx))).elim
  exact hx

theorem ordered_slots (p x r : Fin m → List α) (b : List α)
    (hl : ∀ i j, (x i).length = (x j).length) (hx : StrictAnti x)
    (σ : Equiv.Perm (Fin m)) (hne : σ ≠ 1) :
    (slot p (x ∘ σ) r b).length = (slot p x r b).length ∧
    slot p (x ∘ σ) r b < slot p x r b := by
  obtain ⟨i,hi,hp⟩ := first_motion σ hne
  exact ⟨slot_length _ _ _ _ _ fun j ↦ hl _ _,slot_decreases _ _ _ _ _ i
    (fun j hj ↦ congrArg x (hp j hj)) (hl _ _) (hx hi)⟩

theorem order_shifts {f : Fin m → List α} (hf : Function.Injective f) :
    ∃ x : Fin m → List α, StrictAnti x ∧ ∀ i, ∃ j, f j = x i := by
  let s := Finset.univ.image f
  have h : s.card = m := by rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]
  refine ⟨fun i ↦ s.orderEmbOfFin h i.rev, fun i j hij ↦
    (s.orderEmbOfFin h).strictMono (Fin.rev_lt_rev.mpr hij),fun i ↦ ?_⟩
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem h i.rev)
  exact ⟨j,hj⟩

end BUFM.Patch.Shirshov
end

end


-- RedPShifts
section


/-! # A short power or a lexicographically maximal alternating arrangement

Among sufficiently many disjoint equal blocks choose m shifted subwords
of length n*m. Equal shifts a positive distance d apart force an n-th
power of the intervening d letters. Otherwise the shifts can be ordered
decreasingly and sampled in successive copies of the block. -/
noncomputable section
namespace BUFM.Patch.Shirshov
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 330000
universe u
variable {α : Type u}

open List
variable {k d m n : ℕ}

def copies (a : List α) (n : ℕ) := (List.replicate n a).flatten

theorem copies_length (a : List α) (n : ℕ) : (copies a n).length = n * a.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies,replicate_succ,flatten_cons,length_append,← copies,ih,Nat.succ_mul,Nat.add_comm]

theorem prefix_of_shift (w : List α) (h : w.take k = (w.drop d).take k)
    (hn : n*d ≤ k) : w.take (n*d) = copies (w.take d) n := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [Nat.succ_mul] at hn
    have h₁ : n*d ≤ k := by omega
    have h₂ := congrArg (List.take (n*d)) h
    simp only [take_take,min_eq_left h₁] at h₂
    rw [Nat.succ_mul,Nat.add_comm, take_add,← h₂,ih h₁,copies,copies,replicate_succ,flatten_cons]

def shifts (a : List α) (n m : ℕ) (i : Fin m) := (a.drop i.val).take (n*m)

theorem shifts_length (a : List α) (ha : a.length = m + n*m) (i : Fin m) :
    (shifts a n m i).length = n*m := by
  apply List.length_take_of_le
  rw [List.length_drop]
  omega

theorem equal_shifts (a : List α) (ha : a.length = m + n*m)
    (i j : Fin m) (hij : i < j) (he : shifts a n m i = shifts a n m j) :
    ∃ t x b : List α, 0 < x.length ∧ x.length ≤ m ∧ a = t ++ copies x n ++ b := by
  let d := j.val-i.val
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  have hd' : d ≤ m := Nat.le_trans (Nat.sub_le _ _) j.isLt.le
  have h : (a.drop i.val).take (n*m) = ((a.drop i.val).drop d).take (n*m) := by
    rw [drop_drop,show i.val+d = j.val from Nat.add_sub_of_le hij.le]
    exact he
  have hl : ((a.drop i.val).take d).length = d := by
    rw [length_take,length_drop,min_eq_left]; omega
  refine ⟨a.take i.val,(a.drop i.val).take d,(a.drop i.val).drop (n*d),
    hl.symm ▸ hd,hl.symm ▸ hd',?_⟩
  rw [append_assoc,← prefix_of_shift _ h (Nat.mul_le_mul_left n hd'),
      take_append_drop,take_append_drop]

theorem split_alphabet [LinearOrder α] [Finite α] (n m : ℕ) (hm : 0 < m)
    (w : List α) (hw : cutoff α (m+n*m) m ≤ w.length) :
    (∃ t x b : List α, 0 < x.length ∧ x.length ≤ m ∧ w = t ++ copies x n ++ b) ∨
    (∃ (l x r : Fin m → List α) (b : List α), w = slot l x r b ∧
      (∀ i j, (x i).length = (x j).length) ∧ StrictAnti x) := by
  obtain ⟨a,b,p,ha,hw⟩ := many (k:=m+n*m) (m:=m) w hw
  by_cases hi : Function.Injective (shifts a n m)
  · right
    obtain ⟨x,hx,hw'⟩ := order_shifts hi
    choose j hj using hw'
    refine ⟨fun i ↦ p i ++ a.take (j i).val,x,fun i ↦ (a.drop (j i).val).drop (n*m),
      b,?_,fun i k ↦ ?_,hx⟩
    · have hh (i : Fin m) : p i ++ a.take (j i).val ++ x i ++ (a.drop (j i).val).drop (n*m) =
          p i ++ a := by
        rw [← hj i, shifts,append_assoc,append_assoc,take_append_drop,take_append_drop]
      rw [slot,hw]
      simp only [hh]
    rw [← hj i,← hj k,shifts_length a ha,shifts_length a ha]
  left
  have H : ∃ i j : Fin m, i < j ∧ shifts a n m i = shifts a n m j := by
    unfold Function.Injective at hi
    push_neg at hi
    obtain ⟨i,j,he,hn⟩ := hi
    rcases lt_or_gt_of_ne hn with hl|hl
    · exact ⟨i,j,hl,he⟩
    exact ⟨j,i,hl,he.symm⟩
  obtain ⟨i,j,hij,he⟩ := H
  obtain ⟨t,x,c,hx,hx',h⟩ := equal_shifts a ha i j hij he
  cases m with
  | zero => omega
  | succ m =>
    rw [join_succ] at hw
    refine ⟨p 0 ++ t,x,c ++ join (fun i ↦ p i.succ ++ a) ++ b,hx,hx',?_⟩
    simp only [hw,h,append_assoc]
end BUFM.Patch.Shirshov
end

end


-- RedPComparison
section



/-! # A uniform finite test set for recurrent alternating traces

The exponent from the finite-window argument serves in arbitrary context
by conjugating with the suffix. Alternation then eliminates a lexicographically
least word of least length on which the two functions disagree. -/
noncomputable section
namespace BUFM.Patch.Shirshov
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 330000
universe u
variable {α : Type u}

variable {G B : Type u} [Group G] [Ring B] {n m : ℕ} {f g : G → B}

def reading (a : α → G) (w : List α) := (w.map a).prod

theorem reading_append (a : α → G) (v w : List α) :
    reading a (v ++ w) = reading a v * reading a w := by
  rw [reading,List.map_append,List.prod_append]; rfl

theorem reading_copies (a : α → G) (v : List α) (n : ℕ) :
    reading a (copies v n) = reading a v ^ n := by
  induction n with
  | zero => simp [copies,reading]
  | succ n ih =>
    rw [copies,List.replicate_succ,List.flatten_cons,← copies,reading_append,ih,pow_succ']

theorem reading_join (a : α → G) (l : Fin m → List α) :
    reading a (join l) = (List.ofFn fun i ↦ reading a (l i)).prod := by
  induction m with
  | zero => simp [reading]
  | succ m ih =>
    rw [join_succ,reading_append,ih,List.ofFn_succ,List.prod_cons]

theorem reading_slots (a : α → G) (l x r : Fin m → List α) (b : List α)
    (σ : Equiv.Perm (Fin m)) :
    reading a (slot l (x ∘ σ) r b) =
      slotted (reading a ∘ l) (reading a ∘ x) (reading a ∘ r) (reading a b) σ := by
  rw [slot,reading_append,reading_join,slotted]
  simp only [reading_append,Function.comp_apply]

theorem alternating_eq (hf : Alternates f n) (hg : Alternates g n)
    (a : α → G) (l x r : Fin (rowSize n) → List α) (b : List α)
    (h : ∀ σ : Equiv.Perm (Fin (rowSize n)), σ ≠ 1 →
      f (reading a (slot l (x ∘ σ) r b)) = g (reading a (slot l (x ∘ σ) r b))) :
    f (reading a (slot l x r b)) = g (reading a (slot l x r b)) := by
  let y := fun σ : Equiv.Perm (Fin (rowSize n)) ↦ reading a (slot l (x ∘ σ) r b)
  have he : ∑ σ : Equiv.Perm (Fin (rowSize n)), (Equiv.Perm.sign σ : ℤ) •
      (f (y σ) - g (y σ)) = 0 := by
    simp only [y,reading_slots,smul_sub,Finset.sum_sub_distrib,hf _ _ _ _,hg _ _ _ _,sub_self]
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)] at he
  · simpa [y,Function.comp_def,sub_eq_zero] using he
  intro σ _ hσ
  change (Equiv.Perm.sign σ : ℤ) • (f (y σ) - g (y σ)) = 0
  rw [show f (y σ) = g (y σ) from h σ hσ,sub_self,zsmul_zero]

variable [Finite B]

omit [Ring B] in
theorem erase_copies (hf : Recurs f n) (a : α → G) (t x b : List α) :
    f (reading a (t ++ copies x (period B n) ++ b)) = f (reading a (t ++ b)) := by
  have hp := hf.periodic ((reading a b)⁻¹ * reading a x * (reading a b)⁻¹⁻¹)
    (reading a t * reading a b)
  rw [conj_pow,inv_inv,← mul_assoc,← mul_assoc,
      mul_inv_cancel_right] at hp
  rw [reading_append,reading_append,reading_append,reading_copies]
  exact hp

def testBound (α B : Type u) (n : ℕ) : ℕ :=
  cutoff α (rowSize n + period B n * rowSize n) (rowSize n)

theorem words_equal [Finite α] [LinearOrder α] (a : α → G)
    (hf : Recurs f n) (hg : Recurs g n) (hf' : Alternates f n) (hg' : Alternates g n)
    (h : ∀ w : List α, w.length ≤ testBound α B n → f (reading a w) = g (reading a w)) :
    ∀ w : List α, f (reading a w) = g (reading a w) := by
  classical
  by_contra! hne
  obtain ⟨z,hz⟩ := hne
  let P : ℕ → Prop := fun i ↦ ∃ w : List α, w.length = i ∧ f (reading a w) ≠ g (reading a w)
  have hh : ∃ i, P i := ⟨_,z,rfl,hz⟩
  let k := Nat.find hh
  let C := {w : List α | w.length = k ∧ f (reading a w) ≠ g (reading a w)}
  have hC : C.Finite := (words_finite α k).subset (fun _ hv ↦ le_of_eq hv.1)
  obtain ⟨w,⟨hw,hx⟩,hmin⟩ := Set.exists_min_image C id hC (Nat.find_spec hh)
  have hl : testBound α B n ≤ w.length := (lt_of_not_ge (fun he ↦ hx (h w he))).le
  rcases split_alphabet (period B n) (rowSize n) (Nat.succ_pos _) w hl with
    ⟨t,x,b,hp,_,he⟩|⟨l,x,r,b,he,ha,hb⟩
  · have less : (t++b).length < k := by
      rw [← hw,he,List.length_append,List.length_append,List.length_append,copies_length]
      have hpos : 0 < period B n * x.length := Nat.mul_pos (Nat.factorial_pos _) hp
      omega
    rw [he,erase_copies hf,erase_copies hg] at hx
    exact Nat.find_min hh less ⟨_,rfl,hx⟩
  apply hx
  rw [he]
  apply alternating_eq hf' hg'
  intro σ hσ
  obtain ⟨h₁,h₂⟩ := ordered_slots l x r b ha hb σ hσ
  rw [← he] at h₁ h₂
  by_contra bad
  exact (not_le_of_gt h₂) (hmin _ ⟨h₁.trans hw,bad⟩)
end BUFM.Patch.Shirshov
end
#print axioms BUFM.Patch.Shirshov.words_equal

end


-- RedPComplete
section



/-! # Uniform constancy of the finite specializations of the trace

The joint evaluation on all admissible functions is a locally constant
map to a finite product. This only needs topological finite generation
of the source. The bounded-exponent theorem is not used.
-/
noncomputable section
namespace BUFM.Patch.Shirshov
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 330000
universe u
variable {α : Type u}

open Marked Filter

variable {G I B : Type u} [Group G] [Ring B]
def letters (s : I → G) : I ⊕ I → G := Sum.elim s (fun i ↦ (s i)⁻¹)

theorem represents (s : I → G) {x : G} (hx : x ∈ Subgroup.closure (Set.range s)) :
    ∃ w, reading (letters s) w = x := by
  change x ∈ (Subgroup.closure (Set.range s)).toSubmonoid at hx
  rw [Subgroup.closure_toSubmonoid] at hx
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨i,rfl⟩|h
    · exact ⟨[.inl i],by simp [reading,letters]⟩
    have hy : y⁻¹ ∈ Set.range s := h
    obtain ⟨i,hi⟩ := hy
    exact ⟨[.inr i],by simp [reading,letters,hi]⟩
  | one => exact ⟨[],by simp [reading]⟩
  | mul x y _ _ ha hb =>
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact ⟨a ++ b,reading_append _ _ _⟩

variable [TopologicalSpace G] [Finite I] [Finite B] {s : I → G} {n : ℕ}

def candidates (G B : Type u) [Group G] [TopologicalSpace G] [Ring B] (n : ℕ) :=
  {f : G → B // IsLocallyConstant f ∧ Recurs f n ∧ Alternates f n}

theorem finite_candidates (hs : Generates s) (B : Type u) [Ring B] [Finite B] (n : ℕ) :
    Finite (candidates G B n) := by
  classical
  letI := Fintype.ofFinite (I ⊕ I)
  letI : LinearOrder (I ⊕ I) := LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  let W := {w : List (I ⊕ I) | w.length ≤ testBound (I ⊕ I) B n}
  haveI : Finite W := (words_finite _ _).to_subtype
  let e : candidates G B n → W → B := fun f w ↦ f.val (reading (letters s) w.val)
  apply Finite.of_injective e
  intro f g he
  have h := words_equal (letters s) f.property.2.1 g.property.2.1
    f.property.2.2 g.property.2.2 (fun w hw ↦ congrFun he ⟨w,hw⟩)
  apply Subtype.ext
  funext x
  obtain ⟨y,hy,h₁,h₂⟩ := hs.exists_mem_open
    ((f.property.1.isOpen_fiber (f.val x)).inter
      (g.property.1.isOpen_fiber (g.val x))) ⟨x,rfl,rfl⟩
  obtain ⟨w,rfl⟩ := represents s hy
  exact (show f.val (reading (letters s) w) = f.val x from h₁).symm.trans
    ((h _).trans h₂)

end BUFM.Patch.Shirshov

namespace BUFM.Patch
open Shirshov Filter
universe u

theorem redAll_proof : RedAll.{u} := by
  intro G I B _ _ _ _ _ _ _ _ s hs n
  haveI := finite_candidates hs B n
  let Y : G → candidates G B n → B := fun x f ↦ f.val x
  refine ⟨_,Y,?_,?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h : ∀ᶠ y in nhds x, ∀ f : candidates G B n, f.val y = f.val x :=
      eventually_all.mpr fun f ↦ f.property.1.eventually_eq x
    exact h.mono fun _ hy ↦ funext hy
  rintro f hl ⟨c,h⟩ ha x y he
  exact congrFun he ⟨f,hl,h.recurs,ha⟩

end BUFM.Patch
end
#print axioms BUFM.Patch.redAll_proof

end


-- RedSForms
section



/-! # A finite separating family for a finite flat algebra -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

variable {S V : Type u} [CommRing S] [CommRing V] [Algebra S V]

theorem separating_forms (S V : Type u) [CommRing S] [CommRing V] [Algebra S V]
    [IsNoetherianRing S] [Module.Finite S V] [Module.Flat S V] :
    ∃ (n : ℕ) (f : Fin n → V →ₗ[S] S), ∀ v : V, (∀ i, f i v=0) → v=0 := by
  haveI : Module.FinitePresentation S V := Module.finitePresentation_of_finite S V
  haveI : Module.Projective S V := Module.Flat.projective_of_finitePresentation
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin' S V
  obtain ⟨f,hf⟩ := Module.projective_lifting_property g (LinearMap.id : V →ₗ[S] V) hg
  refine ⟨n,fun i ↦ (LinearMap.proj i).comp f,fun v hv ↦ ?_⟩
  have e : f v = 0 := funext hv
  have h : g (f v) = v := DFunLike.congr_fun hf v
  rw [← h,e,map_zero]

end BUFM.PositiveBG.Specialization.Surface
end

end
