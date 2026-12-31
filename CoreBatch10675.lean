import CoreBatch10475
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Defs
import CoreBatch10623
import CoreBatch10626
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Galois.Basic
import CoreBatch10607
import Mathlib.LinearAlgebra.TensorProduct.Basis
import CoreBatch10565
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Algebraic.Integral
import CoreBatch10617


-- GConstruct
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type v} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]

theorem dominate {A : Type u} [CommRing A] {Ω : Type v} [Field Ω]
    (j : A →+* Ω) (hj : Function.Injective j)
    (P : Ideal A) [P.IsPrime] :
    ∃ (B : ValuationSubring Ω) (i : A →+* B),
      B.subtype.comp i=j ∧ ∀ a, IsUnit (i a) ↔ a∉P := by
  let L := Localization.AtPrime P
  have h : ∀ a : P.primeCompl, IsUnit (j a) := by
    intro a
    apply isUnit_iff_ne_zero.mpr
    intro e
    have h₀ := hj (e.trans (map_zero _).symm)
    exact a.property (h₀ ▸ Ideal.zero_mem _)
  let f : L →+* Ω := IsLocalization.lift h
  obtain ⟨B,hB,hg⟩ := IsLocalRing.exists_factor_valuationRing f
  let g : L →+* B := f.codRestrict B.toSubring hB
  haveI : IsLocalHom g := hg
  refine ⟨B,g.comp (algebraMap A L),RingHom.ext fun a ↦ IsLocalization.lift_eq h a,?_⟩
  intro a
  rw [RingHom.comp_apply,isUnit_map_iff,IsLocalization.AtPrime.isUnit_to_map_iff L P]
  rfl

theorem from_field (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsAlgClosed (FractionRing R)] [IsAlgClosed (ResidueField R)]
    (Ω : Type v) [Field Ω] [IsAlgClosed Ω] [Algebra R[X] Ω]
    (hi : Function.Injective (algebraMap R[X] Ω))
    (ha : ∀ x : Ω, IsAlgebraic R[X] x) :
    ∃ (B : ValuationSubring Ω) (i : Algebra R B), @Curve R _ _ _ B _ _ i := by
  haveI := RingHom.ker_isPrime (reduce R)
  obtain ⟨B,j,hj,hg⟩ := dominate (algebraMap R[X] Ω) hi (RingHom.ker (reduce R))
  letI : Algebra R B := (j.comp C).toAlgebra
  have he : (aeval (R:=R) (j X)).toRingHom = j := by
    apply Polynomial.ringHom_ext
    · intro a
      change aeval (j X) (C a)=_
      rw [aeval_C]
      rfl
    exact aeval_X _
  have hi' : Function.Injective j := fun _ _ e ↦ hi (by rw [←hj];exact congrArg B.subtype e)
  refine ⟨B,inferInstance,⟨(faithfulSMul_iff_algebraMap_injective _ _).mpr
    (hi'.comp C_injective),inferInstance,inferInstance,closed_fractions B Ω,j X,?_,?_⟩⟩
  · intro P
    change IsUnit ((aeval (j X)).toRingHom P) ↔ _
    rw [he]
    exact hg P
  intro z
  obtain ⟨P,hP,h⟩ := ha z.val
  refine ⟨P,hP,?_⟩
  apply B.subtype_injective
  rw [he,map_zero,eval₂_eq_eval_map,←eval₂_at_apply,eval₂_map,hj]
  exact h

abbrev GenericField (R : Type u) [CommRing R] [IsDomain R] :=
  AlgebraicClosure (FractionRing R[X])

theorem construct (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsAlgClosed (FractionRing R)] [IsAlgClosed (ResidueField R)] :
    ∃ (B : ValuationSubring (GenericField R)) (i : Algebra R B), @Curve R _ _ _ B _ _ i := by
  apply from_field R
  · rw [IsScalarTower.algebraMap_eq R[X] (FractionRing R[X]) (GenericField R)]
    exact (algebraMap (FractionRing R[X]) (GenericField R)).injective.comp (IsFractionRing.injective _ _)
  exact fun x ↦ (IsFractionRing.isAlgebraic_iff _ (FractionRing R[X]) _).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)

#print axioms construct
end BUFM.Periods.Specializations
end

end


-- RedMPlane
section



/-! # Splitting off a prescribed symplectic plane -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Module
variable {K : Type v} {V I : Type u} [Field K] [AddCommGroup V] [Module K V]
    {c : K} {x y : V}

structure Paired (K : Type v) (V : Type u) [Field K] [AddCommGroup V] [Module K V] where
  B : V →ₗ[K] V →ₗ[K] K
  alt : ∀ v, B v v = 0
  sep : ∀ v, (∀ w, B v w = 0) → v = 0

namespace Paired
variable (P : Paired K V)

theorem skew (x y : V) : P.B y x = -P.B x y := by
  have h := P.alt (x+y)
  rw [map_add P.B,LinearMap.add_apply,map_add,map_add,P.alt,P.alt,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

theorem pair {c : K} (hd : 0 < finrank K V) : ∃ x y, P.B x y = c := by
  haveI := Module.nontrivial_of_finrank_pos hd
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  obtain ⟨y,hy⟩ := not_forall.mp (mt (P.sep x) hx)
  refine ⟨x,(c/P.B x y) • y,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hy]

def cut (x y : V) := (P.B x).prod (P.B y)
abbrev ortho (x y : V) := LinearMap.ker (P.cut x y)

theorem ortho_iff (z : V) : z ∈ P.ortho x y ↔ P.B x z = 0 ∧ P.B y z = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h ↦ ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h ↦ Prod.ext h.1 h.2⟩

theorem project (h : P.B x y ≠ 0) (z : V) :
    z - (P.B x z / P.B x y) • y + (P.B y z / P.B x y) • x ∈ P.ortho x y := by
  rw [P.ortho_iff]
  constructor
  · rw [map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,P.alt,mul_zero,
      div_mul_cancel₀ _ h,sub_self,add_zero]
  rw [map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,P.alt,mul_zero,
    P.skew x y,mul_neg,div_mul_cancel₀ _ h,sub_zero,add_neg_cancel]

def rest (h : P.B x y ≠ 0) : Paired K (P.ortho x y) where
  B := (P.B.comp (P.ortho x y).subtype).compl₂ (P.ortho x y).subtype
  alt := fun v ↦ P.alt v
  sep := by
    intro v hv
    have hv' (z : V) (hz : z ∈ P.ortho x y) : P.B v.val z = 0 := hv ⟨z,hz⟩
    refine Subtype.ext (P.sep v.val ?_)
    intro z
    obtain ⟨hx,hy⟩ := (P.ortho_iff _).mp v.property
    have he := hv' _ (P.project h z)
    rwa [map_add,map_sub,map_smul,map_smul,P.skew x v.val,P.skew y v.val,hx,hy,
      neg_zero,smul_zero,smul_zero,sub_zero,add_zero] at he

theorem dimension [FiniteDimensional K V] (x y : V) :
    finrank K V ≤ finrank K (P.ortho x y) + 2 := by
  have hm := (P.cut x y).range.finrank_le
  rw [Module.finrank_prod,Module.finrank_self] at hm
  rw [←(P.cut x y).finrank_range_add_finrank_ker,add_comm]
  exact Nat.add_le_add_left hm _
end Paired

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMGrow
section

/-! # Symplectic frames with an arbitrary finite label type -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Module
variable {K : Type v} {V I : Type u} [Field K] [AddCommGroup V] [Module K V]
    {c : K} {x y : V}

namespace Paired
variable (P : Paired K V)

def System (c : K) (f : I → Bool → V) : Prop :=
  ∀ i j, P.B (f i false) (f j false) = 0 ∧ P.B (f i true) (f j true) = 0 ∧
    P.B (f i false) (f j true) = if i = j then c else 0

def join (x y : V) (f : I → Bool → P.ortho x y) : Option I → Bool → V
  | none, false => x
  | none, true => y
  | some i, b => f i b

theorem extend (h : P.B x y ≠ 0) {f : I → Bool → P.ortho x y}
    (hf : (P.rest h).System (P.B x y) f) :
    P.System (P.B x y) (P.join x y f) := by
  have hx (i : I) (b) := ((P.ortho_iff _).mp (f i b).property).1
  have hy (i : I) (b) := ((P.ortho_iff _).mp (f i b).property).2
  intro i j
  cases i with
  | none =>
    cases j with
    | none => exact ⟨P.alt x,P.alt y,(if_pos rfl).symm⟩
    | some j => exact ⟨hx j false,hy j true,(hx j true).trans (if_neg (by simp)).symm⟩
  | some i =>
    cases j with
    | none =>
      simp only [join]
      rw [P.skew x,P.skew y,P.skew y (f i false),hx,hy,hy,neg_zero,if_neg (by simp)]
      exact ⟨rfl,rfl,rfl⟩
    | some j =>
      have he := hf i j
      exact ⟨he.1,he.2.1,he.2.2.trans (by simp)⟩

theorem family [FiniteDimensional K V] [Fintype I] (hc : c ≠ 0)
    (hd : Fintype.card I * 2 ≤ finrank K V) : ∃ f : I → Bool → V, P.System c f := by
  generalize he : Fintype.card I = n at hd
  induction n generalizing V I with
  | zero =>
    haveI := Fintype.card_eq_zero_iff.mp he
    exact ⟨fun _ _ ↦ 0,fun i ↦ isEmptyElim i⟩
  | succ n ih =>
    obtain ⟨x,y,hxy⟩ := P.pair (c:=c) (by omega)
    have h : P.B x y ≠ 0 := fun e ↦ hc (hxy.symm.trans e)
    let J := ULift.{u} (Fin n)
    have hj : Fintype.card J = n := by simp [J]
    have hd' : n*2 ≤ finrank K (P.ortho x y) := by have := P.dimension x y;omega
    obtain ⟨g,hg⟩ := ih (P.rest h) hj hd'
    have hf := P.extend h (f:=g) (by rw [hxy];exact hg)
    let e : I ≃ Option J := Fintype.equivOfCardEq (by rw [Fintype.card_option,hj,he])
    refine ⟨fun i ↦ P.join x y g (e i),?_⟩
    intro i j
    have ha := hf (e i) (e j)
    exact ⟨ha.1,ha.2.1,ha.2.2.trans (by rw [hxy];simp)⟩
end Paired

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMIndependent
section

/-! # A symplectic basis beginning with a prescribed ordered pair -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Module
variable {K : Type v} {V I : Type u} [Field K] [AddCommGroup V] [Module K V]
    {c : K} {x y : V}

namespace Paired
variable {P : Paired K V} {f : I → Bool → V}

theorem System.independent [Fintype I] (h : P.System c f) (hc : c ≠ 0) :
    LinearIndependent K (fun i : I × Bool ↦ f i.1 i.2) := by
  apply Fintype.linearIndependent_iff.mpr
  intro r hr
  have he (z : V) : ∑ i : I × Bool, r i * P.B z (f i.1 i.2) = 0 := by
    have hh := congrArg (P.B z) hr
    simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using hh
  rintro ⟨i,b⟩
  cases b
  · have hh := he (f i true)
    have h₁ (j : I) := (h i j).2.1
    have h₂ (j : I) : P.B (f i true) (f j false) = -(if j = i then c else 0) := by
      rw [P.skew _ (f i true),(h j i).2.2]
    simp [Fintype.sum_prod_type,Fintype.sum_bool,h₁,h₂,mul_ite,hc] at hh
    exact hh
  have hh := he (f i false)
  have h₁ (j : I) := (h i j).1
  have h₂ (j : I) := (h i j).2.2
  simp [Fintype.sum_prod_type,Fintype.sum_bool,h₁,h₂,mul_ite,hc] at hh
  exact hh

theorem prescribed [FiniteDimensional K V] [Fintype I]
    (hc : P.B x y ≠ 0) (hd : Fintype.card I * 2 + 2 = finrank K V) :
    ∃ A : Basis (Option I × Bool) K V, A (none,false) = x ∧ A (none,true) = y ∧
      P.System (P.B x y) (fun i b ↦ A (i,b)) := by
  have hd' : Fintype.card I * 2 ≤ finrank K (P.ortho x y) := by
    have := P.dimension x y
    omega
  obtain ⟨g,hg⟩ := (P.rest hc).family hc hd'
  have h := P.extend hc hg
  have he : Fintype.card (Option I × Bool) = finrank K V := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_option]
    omega
  refine ⟨basisOfLinearIndependentOfCardEqFinrank (h.independent hc) he,?_⟩
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact ⟨rfl,rfl,h⟩
end Paired

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMOrientation
section


/-! # Orienting the first symplectic plane by a functional -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Module
variable {K : Type v} {V I : Type u} [Field K] [AddCommGroup V] [Module K V]
    {c : K} {x y : V}

namespace Paired
variable (P : Paired K V)

theorem oriented [FiniteDimensional K V] [Fintype I] (hy : y ≠ 0)
    {η : Dual K V} (he : ∀ z, P.B z y = η z * c)
    (hd : Fintype.card I * 2 + 2 = finrank K V) :
    c ≠ 0 ∧ ∃ A : Basis (Option I × Bool) K V, A (none,true) = y ∧
      (∀ i : Option I × Bool, η (A i) = if i = (none,false) then 1 else 0) ∧
      P.System c (fun i b ↦ A (i,b)) := by
  obtain ⟨v,hv⟩ := not_forall.mp (mt (P.sep y) hy)
  have hv' : P.B v y ≠ 0 := by rw [P.skew y v];exact neg_ne_zero.mpr hv
  have hc : c ≠ 0 := by
    intro hz
    exact hv' (by rw [he,hz,mul_zero])
  let x := (c/P.B v y) • v
  have hxy : P.B x y = c := by
    unfold x
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hv']
  obtain ⟨A,hx,hY,hA⟩ := prescribed (hxy.trans_ne hc) hd
  rw [hxy] at hA
  refine ⟨hc,A,hY,?_,hA⟩
  rintro ⟨i,b⟩
  apply mul_right_cancel₀ hc
  rw [←he,←hY]
  cases b
  · exact (hA i none).2.2.trans (by simp [ite_mul])
  exact (hA i none).2.1.trans (by simp)
end Paired

end BUFM.PositiveBG.ProPresentation
end

end


-- PointGlobal
section



noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
namespace Series
variable (D : Series k A) {s n m q b r : ℕ}

abbrev vectors (D : Series k A) (n : ℕ) (j : Fin (D.size n)) : A :=
  (finBasis k (D.V n)) j

section Family
variable {I : Type v} [Fintype I] [Nonempty I]
    {F : I → Type u} [∀ i, NontriviallyNormedField (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, LocallyCompactSpace (F i)] [∀ i, Algebra k (F i)]
    {B : I → Type u} [∀ i, CommRing (B i)] [∀ i, IsDedekindDomain (B i)]
    [∀ i, Algebra k (B i)] [∀ i, Algebra (F i) (B i)] [∀ i, IsScalarTower k (F i) (B i)]

open Filter Topology

theorem global_section (D : Series k A) (j : ∀ i, A →ₐ[k] B i)
    (E : ∀ i, Series (F i) (B i)) (R : ∀ i, (E i).Path)
    (span : ∀ i n, (E i).V n = Submodule.span (F i) (Set.range fun t ↦ j i (D.vectors n t)))
    (pole : ∀ i, (E i).PoleSaturated)
    (h : Approximation.Independent (fun i ↦ algebraMap k (F i)))
    (d : ∀ i, DenseRange (algebraMap k (F i))) :
    ∃ a : A, ∀ i, (R i).fully (j i a) := by
  have e := eventually_all.mpr fun i ↦ (R i).local_split (pole i)
  obtain ⟨L,hL,l⟩ := (e.and (eventually_gt_atTop 0)).exists
  have e' := eventually_all.mpr hL
  obtain ⟨z,hz,t⟩ := (e'.and lag_lt).exists
  let n := (z.2-z.1)*L
  have hn : 0 < n := Nat.mul_pos (Nat.sub_pos_of_lt t) l
  let U (i : I) := {c : Fin (D.size n) → F i |
    (R i).fully (∑ t, c t • j i (D.vectors n t))}
  have hp (i : I) : (interior (U i)).Nonempty :=
    (R i).open_split (fun t ↦ j i (D.vectors n t)) hn (span i n) (hz i)
  obtain ⟨c,hc⟩ := h.weak d (fun i ↦ interior (U i)) (fun _ ↦ isOpen_interior) hp
  refine ⟨∑ t, c t • D.vectors n t,fun i ↦ ?_⟩
  have s : algebraMap k (F i) ∘ c ∈ U i := interior_subset (hc i)
  simp only [map_sum,map_smul]
  simpa [U,Function.comp,algebraMap_smul] using s

end Family

#print axioms global_section
end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointEmbed
section




noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
namespace Series
variable (D : Series k A) {s n m q b r : ℕ}

theorem product_kernel {L : Type u} [Field L] [Algebra k L] {a : A}
    {S : Finset (A →ₐ[k] k)} (h : principal a = points S)
    (q : A →ₐ[k] L) (e : q a = 0) :
    ∃ P ∈ S, ∀ x : A, q x = algebraMap k L (P x) := by
  have t : points S ≤ RingHom.ker q :=
    h ▸ (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr e)
  have m : ∃ P ∈ S, functional P ≤ RingHom.ker q := by
    clear h
    induction S using Finset.induction_on with
    | empty => exact ((RingHom.ker_isPrime q).ne_top (eq_top_iff.mpr (by
        simpa [points,Ideal.one_eq_top] using t))).elim
    | @insert P S hn ih =>
      rw [points,prod_insert hn,(RingHom.ker_isPrime q).mul_le] at t
      rcases t with u | v
      · exact ⟨_,mem_insert_self _ _,u⟩
      obtain ⟨Q,hQ,eQ⟩ := ih v
      exact ⟨_,mem_insert_of_mem hQ,eQ⟩
  obtain ⟨P,hP,f⟩ := m
  refine ⟨P,hP,fun x ↦ ?_⟩
  have u : x - algebraMap k A (P x) ∈ functional P := RingHom.mem_ker.mpr (by simp)
  simpa [sub_eq_zero] using RingHom.mem_ker.mp (f u)

open IntermediateField

theorem closure_embed {E F L : Type u} [Field E] [Field F] [Field L]
    [Algebra k E] [Algebra k F] [Algebra k L] [IsAlgClosed L] (i : F →ₐ[k] L)
    (h : ∀ v : E →ₐ[k] L, ∀ x, v x ∈ i.range) :
    Nonempty (↥(normalClosure k E (AlgebraicClosure k)) →ₐ[k] F) := by
  let f := (IsAlgClosed.lift : AlgebraicClosure k →ₐ[k] L)
  let N := normalClosure k E (AlgebraicClosure k)
  have e : N ≤ IntermediateField.comap f i.fieldRange := by
    apply normalClosure_le_iff.mpr
    intro u z hz
    obtain ⟨a,rfl⟩ := hz
    exact h (f.comp u) a
  let g : N →ₐ[k] L := f.comp N.val
  have m (x : N) : g x ∈ i.range := e x.property
  exact ⟨(AlgEquiv.ofInjectiveField i).symm.toAlgHom.comp (g.codRestrict i.range m)⟩

theorem closure_point {E : Type u} [Field E] [Algebra k E] [FiniteDimensional k E] :
    Nonempty (E →ₐ[k] ↥(normalClosure k E (AlgebraicClosure k))) := by
  let i := (IsAlgClosed.lift : E →ₐ[k] AlgebraicClosure k)
  exact ⟨i.codRestrict _ (fun x ↦ i.fieldRange_le_normalClosure ⟨x,rfl⟩)⟩

#print axioms closure_embed

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointAtlas
section



noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
namespace Series
variable (D : Series k A) {s n m q b r : ℕ}

open IntermediateField

structure Atlas (D : Series k A) (F : Type u) [NontriviallyNormedField F]
    [CompleteSpace F] [LocallyCompactSpace F] [Algebra k F] where
  B : Type u
  [ring : CommRing B]
  [ded : IsDedekindDomain B]
  [base : Algebra k B]
  [ext : Algebra F B]
  [tower : IsScalarTower k F B]
  j : A →ₐ[k] B
  E : Series F B
  R : E.Path
  pole : E.PoleSaturated
  span : ∀ n, E.V n = Submodule.span F (Set.range fun t ↦ j (D.vectors n t))
  extend : ∀ (L : Type u) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    (v : A →ₐ[k] L), ∃ w : B →ₐ[F] L, ∀ x, w (j x) = v x

attribute [instance] Atlas.ring Atlas.ded Atlas.base Atlas.ext Atlas.tower

namespace Atlas
variable {F : Type u} [NontriviallyNormedField F] [CompleteSpace F] [LocallyCompactSpace F]
    [Algebra k F] {D} (M : D.Atlas F) {a : A}

theorem proper (ha : M.R.fully (M.j a)) : principal a ≠ ⊤ := by
  obtain ⟨S,⟨P,hp⟩,_,e⟩ := ha
  have hz : P (M.j a) = 0 :=
    mem_points.mp (e ▸ (Ideal.mem_span_singleton.mpr dvd_rfl)) P hp
  intro h
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one _).mp h)
  have t := congrArg (fun x ↦ P (M.j x)) hb
  simp [hz] at t

theorem factor (ha : M.R.fully (M.j a)) {L : Type u} [Field L] [Algebra k L]
    [Algebra F L] [IsScalarTower k F L] (v : A →ₐ[k] L) (hv : v a = 0) :
    ∃ P ∈ M.R.image, ∀ x : A, v x = algebraMap F L (P (M.j x)) := by
  obtain ⟨S,_,im,e⟩ := ha
  obtain ⟨w,hw⟩ := M.extend L v
  obtain ⟨P,hP,g⟩ := product_kernel e w ((hw a).trans hv)
  exact ⟨P,im _ hP,fun x ↦ (hw x).symm.trans (g _)⟩

theorem split (ha : M.R.fully (M.j a)) {E : Type u} [Field E] [Algebra k E]
    (q : A →ₐ[k] E) (sur : Surjective q) (zero : q a = 0) :
    Nonempty (↥(normalClosure k E (AlgebraicClosure k)) →ₐ[k] F) := by
  let L := AlgebraicClosure F
  apply closure_embed (IsScalarTower.toAlgHom k F L)
  intro u x
  obtain ⟨x,rfl⟩ := sur x
  obtain ⟨P,_,h⟩ := M.factor ha (u.comp q) (by simp [zero])
  exact ⟨_,(h x).symm⟩

theorem eval (ha : M.R.fully (M.j a)) (v : A →ₐ[k] F) (hv : v a = 0) :
    ∃ P ∈ M.R.image, ∀ x, v x = P (M.j x) := by
  obtain ⟨P,hp,h⟩ := M.factor ha v hv
  exact ⟨_,hp,fun x ↦ by simpa using h x⟩

end Atlas

#print axioms Atlas.split

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointPair
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
open Polynomial
variable {k K E A B : Type u} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

variable {D : Type u} [CommRing D] [Algebra k D]

structure Pair (k A B D : Type u) [Field k] [CommRing A] [CommRing B] [CommRing D]
    [Algebra k A] [Algebra k B] [Algebra k D] where
  t : A
  u : B
  i : A →ₐ[k] D
  j : B →ₐ[k] D
  tu : i t * j u = 1
  sep : ∀ a : A, (∃ b, j b = i (t*a)) → a = 0
  full : ∀ a : A, ∃ n : ℕ, ∃ b, j b = i a * (j u)^n
  rank : FiniteDimensional k (A ⧸ principal t)

namespace Pair
variable (M : Pair k A B D)

def space (n : ℕ) : Submodule k A where
  carrier := {a | ∃ b, M.j b = M.i a * (M.j M.u)^n}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun {a b} ⟨c,hc⟩ ⟨d,hd⟩ ↦ ⟨c+d,by rw [map_add,hc,hd,map_add,add_mul]⟩
  smul_mem' := fun s a ⟨b,hb⟩ ↦ ⟨s • b,by rw [map_smul,hb,map_smul,smul_mul_assoc]⟩

theorem sep_zero {a : A} (h : M.t*a ∈ M.space 0) : a = 0 := by
  obtain ⟨b,hb⟩ := h
  exact M.sep a ⟨b,by simpa using hb⟩

theorem sat {a : A} {n : ℕ} (h : M.t*a ∈ M.space (n+1)) : a ∈ M.space n := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,?_⟩
  rw [hb,map_mul,pow_succ',mul_mul_mul_comm,M.tu,one_mul]

def series : Series k A where
  t := M.t
  V := M.space
  one := ⟨1,by simp⟩
  param := ⟨1,by rw [map_one,pow_one,M.tu]⟩
  mono := by
    intro m n h a ha
    obtain ⟨b,hb⟩ := ha
    refine ⟨b*M.u^(n-m),?_⟩
    rw [map_mul,hb,map_pow,mul_assoc,← pow_add,Nat.add_sub_of_le h]
  prod := by
    intro a b m n ha hb
    obtain ⟨c,hc⟩ := ha
    obtain ⟨d,hd⟩ := hb
    exact ⟨c*d, by rw [map_mul,hc,hd,map_mul,pow_add,mul_mul_mul_comm]⟩
  sat := M.sat
  sep := M.sep_zero
  full := M.full
  slices := by
    haveI := M.rank
    exact slices_finite _ _ M.sat M.sep_zero
  rank := M.rank

theorem mem {a : A} {n : ℕ} :
    a ∈ M.series.V n ↔ ∃ b, M.j b = M.i a * (M.j M.u)^n := Iff.rfl

end Pair

variable [Algebra K E] [FiniteDimensional K E]
    {t u : K} (M : Model k K E A t) (N : Model k K E B u)
namespace Model

include M in
theorem injective : Injective (aeval (R:=k) t) := by
  letI := (aeval (R:=k) t).toRingHom.toAlgebra
  haveI := M.fracBase
  exact IsFractionRing.injective k[X] K

def pair (tu : t*u = 1) : Pair k A B E where
  t := M.T
  u := N.T
  i := M.i
  j := N.i
  tu := by rw [M.coord,N.coord,← map_mul,tu,map_one]
  sep := by
    rintro a ⟨b,hb⟩
    obtain ⟨P,hP⟩ := M.norm a
    obtain ⟨Q,hQ⟩ := N.norm b
    have h : t ^ finrank K E * aeval t P = aeval u Q := by
      rw [hQ,hb,map_mul,M.coord,map_mul,Algebra.norm_algebraMap,hP]
    have hp := disjoint_polynomial tu M.injective (Module.finrank_pos (R:=K) (M:=E)) h
    rw [hp,map_zero,eq_comm,Algebra.norm_eq_zero_iff] at hP
    exact M.inj (hP.trans (map_zero _).symm)
  full := by
    intro a
    have tu' : algebraMap K E t * algebraMap K E u = 1 := by rw [← map_mul,tu,map_one]
    obtain ⟨n,hn⟩ := reciprocal_integral tu' ((M.mem _).mp ⟨a,rfl⟩)
    exact ⟨n,by rw [N.coord]; exact (N.mem _).mpr hn⟩
  rank := M.quot

end Model

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointCoords
section



noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
variable {k F A B D : Type u} [Field k] [Field F] [Algebra k F]
    [CommRing A] [CommRing B] [CommRing D] [Algebra k A] [Algebra k B] [Algebra k D]
open Algebra.TensorProduct

abbrev up (F : Type u) [Field F] [Algebra k F] : A →ₐ[k] F ⊗[k] A := includeRight
abbrev ex (F : Type u) [Field F] [Algebra k F] (g : A →ₐ[k] B) :
    F ⊗[k] A →ₐ[F] F ⊗[k] B := Algebra.TensorProduct.map (AlgHom.id F F) g

@[simp] theorem ex_up (g : A →ₐ[k] B) (a : A) :
    ex F g (up F a) = up F (g a) := rfl

theorem pure (r : F) (a : A) : r ⊗ₜ[k] a = r • (up F a : F ⊗[k] A) := by
  change _ = r • ((1:F) ⊗ₜ[k] a)
  rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]

theorem tensor_extend (F : Type u) [Field F] [Algebra k F] (L : Type u)
    [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L] (v : A →ₐ[k] L) :
    ∃ w : F ⊗[k] A →ₐ[F] L, ∀ a, w (up F a) = v a := by
  let w := Algebra.TensorProduct.lift (Algebra.ofId F L) v (fun _ _ ↦ Commute.all _ _)
  refine ⟨w,fun a ↦ ?_⟩
  change (algebraMap F L 1) * v a = v a
  rw [map_one,one_mul]

variable {ι : Type v} (b : Basis ι k F)

def component (z : F ⊗[k] A) (i : ι) : A :=
  (b.baseChange A).repr (TensorProduct.comm k F A z) i

@[simp] theorem component_tensor (r : F) (a : A) (i : ι) :
    component b (r ⊗ₜ[k] a) i = b.repr r i • a := Basis.baseChange_repr_tmul _ _ _ _ _

@[simp] theorem component_zero (i : ι) : component b (0 : F ⊗[k] A) i = 0 := by
  simp [component]

theorem component_ex (g : A →ₐ[k] B) (z : F ⊗[k] A) (i : ι) :
    component b (ex F g z) i = g (component b z i) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r a =>
    rw [show ex F g (r ⊗ₜ[k] a) = r ⊗ₜ[k] g a from rfl,
      component_tensor,component_tensor,map_smul]
  | add x y hx hy =>
    simp only [component,map_add,Finsupp.add_apply] at *
    rw [hx,hy]

theorem component_mul_up (z : F ⊗[k] A) (a : A) (i : ι) :
    component b (z * up F a) i = component b z i * a := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r c =>
    change component b (r ⊗ₜ[k] c * (1:F) ⊗ₜ[k] a) i = _
    rw [tmul_mul_tmul,mul_one,component_tensor,component_tensor,smul_mul_assoc]
  | add x y hx hy =>
    simp only [component,map_add,Finsupp.add_apply,add_mul] at *
    rw [hx,hy]

theorem reconstruct (z : F ⊗[k] A) :
    ∃ S : Finset ι, ∑ i ∈ S, b i • up F (component b z i) = z := by
  let u := TensorProduct.comm k F A
  let w := (b.baseChange A).repr (u z)
  refine ⟨w.support,u.injective ?_⟩
  simp only [← pure,map_sum,u,TensorProduct.comm_tmul]
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Basis.baseChange_apply,
    TensorProduct.smul_tmul',smul_eq_mul,mul_one,w,u,component] using
      (b.baseChange A).linearCombination_repr (u z)

theorem ex_inj (F : Type u) [Field F] [Algebra k F] {g : A →ₐ[k] B}
    (h : Injective g) : Injective (ex F g) := by
  intro x y e
  let b := Free.chooseBasis k F
  apply (TensorProduct.comm k F A).injective
  apply (b.baseChange A).repr.injective
  apply Finsupp.ext
  intro i
  apply h
  exact ((component_ex b g x i).symm.trans (congrArg (fun z ↦ component b z i) e)).trans
    (component_ex b g y i)

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointRank
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
variable {k F A B D : Type u} [Field k] [Field F] [Algebra k F]
    [CommRing A] [CommRing B] [CommRing D] [Algebra k A] [Algebra k B] [Algebra k D]
open Algebra.TensorProduct

theorem tensor_rank (F : Type u) [Field F] [Algebra k F] (t : A)
    [FiniteDimensional k (A ⧸ principal t)] :
    FiniteDimensional F ((F ⊗[k] A) ⧸ principal (up F t)) := by
  let I := principal t
  let J := principal (up (k:=k) F t)
  let h := (Ideal.Quotient.mkₐ k J).comp (up F)
  have hz : ∀ x ∈ I, h x = 0 := by
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [map_mul]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  let w := Ideal.Quotient.liftₐ I h hz
  let f := Algebra.TensorProduct.lift (Algebra.ofId F ((F ⊗[k] A) ⧸ J)) w
    (fun _ _ ↦ Commute.all _ _)
  let q := Ideal.Quotient.mkₐ F J
  have he (a : A) : f (up F (Ideal.Quotient.mkₐ k I a)) = q (up F a) := by
    change algebraMap F ((F ⊗[k] A) ⧸ J) 1 * h a = _
    rw [map_one,one_mul]
    rfl
  apply Module.Finite.of_surjective f.toLinearMap
  intro z
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective F J z
  change ∃ x, f x = q z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,by simp⟩
  | tmul r a =>
    refine ⟨r • up F (Ideal.Quotient.mkₐ k I a),?_⟩
    rw [map_smul,he,pure,map_smul]
  | add x y hx hy =>
    obtain ⟨x',ex⟩ := hx
    obtain ⟨y',ey⟩ := hy
    exact ⟨x'+y',by rw [map_add,ex,ey,map_add]⟩

namespace Pair
variable (M : Pair k A B D)

theorem full_ex (x : F ⊗[k] A) :
    ∃ n : ℕ, ∃ y, ex F M.j y = ex F M.i x * (up F (M.j M.u))^n := by
  let v := (up (k:=k) F (M.j M.u))
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0,0,by simp⟩
  | tmul r a =>
    obtain ⟨n,b,hb⟩ := M.full a
    refine ⟨n,r • up F b,?_⟩
    rw [pure,map_smul,map_smul,ex_up,ex_up,hb,map_mul,map_pow,smul_mul_assoc]
  | add x y hx hy =>
    obtain ⟨m,a,ha⟩ := hx
    obtain ⟨n,b,hb⟩ := hy
    refine ⟨m+n,a*(up F M.u)^n+b*(up F M.u)^m,?_⟩
    rw [map_add,map_mul,map_mul,ha,hb,map_pow,map_pow,ex_up,map_add,
      add_mul,pow_add,mul_assoc,mul_assoc,mul_comm (_^n)]

theorem sep_ex (x : F ⊗[k] A) (h : ∃ y, ex F M.j y = ex F M.i (up F M.t*x)) :
    x = 0 := by
  obtain ⟨y,hy⟩ := h
  let b := Free.chooseBasis k F
  obtain ⟨S,hS⟩ := reconstruct b x
  have zero (i) : component b x i = 0 := by
    apply M.sep
    refine ⟨component b y i,?_⟩
    rw [← component_ex,hy,component_ex,mul_comm (up _ _),component_mul_up,mul_comm]
  rw [← hS]
  simp [zero]

def base (F : Type u) [Field F] [Algebra k F] : Pair F (F ⊗[k] A) (F ⊗[k] B) (F ⊗[k] D) where
  t := up F M.t
  u := up F M.u
  i := ex F M.i
  j := ex F M.j
  tu := by rw [ex_up,ex_up,← map_mul,M.tu,map_one]
  sep := M.sep_ex
  full := M.full_ex
  rank := by
    haveI := M.rank
    exact tensor_rank _ _

end Pair

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointField
section





noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
variable {k F A B D : Type u} [Field k] [Field F] [Algebra k F]
    [CommRing A] [CommRing B] [CommRing D] [Algebra k A] [Algebra k B] [Algebra k D]
open Algebra.TensorProduct

variable {E : Type u} [Field E] [Algebra k E]

theorem tensor_clear {p : A →ₐ[k] E}
    (hs : ∀ x : E, ∃ a b : A, p b ≠ 0 ∧ p a = p b * x)
    (z : F ⊗[k] E) :
    ∃ x : F ⊗[k] A, ∃ b : A, p b ≠ 0 ∧ ex F p x = up F (p b) * z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,1,by simp,by simp⟩
  | tmul r x =>
    obtain ⟨a,b,hb,ha⟩ := hs x
    refine ⟨r • up F a,b,hb,?_⟩
    rw [map_smul,ex_up,ha,map_mul,pure,mul_smul_comm]
  | add x y hx hy =>
    obtain ⟨a,b,hb,ha⟩ := hx
    obtain ⟨c,d,hd,hc⟩ := hy
    refine ⟨up F d*a + up F b*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_⟩
    rw [map_add,map_mul,map_mul,ex_up,ex_up,ha,hc,map_mul,map_mul,mul_add]
    rw [← mul_assoc,← mul_assoc, mul_comm (up _ (p d)) (up _ (p b))]

theorem tensor_domain (F : Type u) [Field F] [Algebra k F] [IsDomain (F ⊗[k] A)]
    (p : A →ₐ[k] E) (hp : Injective p)
    (hs : ∀ x : E, ∃ a b : A, p b ≠ 0 ∧ p a = p b * x) :
    IsDomain (F ⊗[k] E) := by
  haveI := (ex_inj F hp).nontrivial
  haveI : NoZeroDivisors (F ⊗[k] E) := by
    constructor
    intro x y h
    obtain ⟨a,b,hb,ha⟩ := tensor_clear hs x
    obtain ⟨c,d,hd,hc⟩ := tensor_clear hs y
    have e : a*c = 0 := by
      apply ex_inj F hp
      rw [map_mul,ha,hc,mul_mul_mul_comm,h,mul_zero,map_zero]
    rcases mul_eq_zero.mp e with rfl|rfl
    · left
      exact (isUnit_iff_ne_zero.mpr hb |>.map (up (k:=k) F)).mul_left_cancel
        (by rw [← ha,map_zero,mul_zero])
    · right
      exact (isUnit_iff_ne_zero.mpr hd |>.map (up (k:=k) F)).mul_left_cancel
        (by rw [← hc,map_zero,mul_zero])
  exact NoZeroDivisors.to_isDomain _

open Plane Polynomial

theorem plane_tensor {f : k[X][X]} (ha : Absolute f)
    (F : Type u) [Field F] [Algebra k F] : IsDomain (F ⊗[k] AdjoinRoot f) := by
  have hi := ha F _ (algebraMap k F).injective
  haveI := AdjoinRoot.isDomain_of_prime hi.prime
  haveI := geom (S:=F) f
  exact Injective.isDomain (Algebra.TensorProduct.comm k F (AdjoinRoot f))
    (Algebra.TensorProduct.comm k F (AdjoinRoot f)).injective

theorem plane_frac_tensor {f : k[X][X]} (ha : Absolute f)
    [IsDomain (AdjoinRoot f)] [Algebra (AdjoinRoot f) E] [IsFractionRing (AdjoinRoot f) E]
    [IsScalarTower k (AdjoinRoot f) E]
    (F : Type u) [Field F] [Algebra k F] : IsDomain (F ⊗[k] E) := by
  haveI := plane_tensor ha F
  have hp := IsFractionRing.injective (AdjoinRoot f) E
  apply tensor_domain F (IsScalarTower.toAlgHom k (AdjoinRoot f) E) hp
  intro x
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A:=AdjoinRoot f) x
  have ne := (map_ne_zero_iff _ hp).mpr (nonZeroDivisors.ne_zero hb)
  exact ⟨a,b,ne,(mul_div_cancel₀ _ ne).symm⟩

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointSpan
section



noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
variable {k F A B D : Type u} [Field k] [Field F] [Algebra k F]
    [CommRing A] [CommRing B] [CommRing D] [Algebra k A] [Algebra k B] [Algebra k D]
open Algebra.TensorProduct

namespace Pair
variable (M : Pair k A B D)

theorem extend_mem (F : Type u) [Field F] [Algebra k F] {x n} (hx : x ∈ M.series.V n) :
    up F x ∈ (M.base F).series.V n := by
  obtain ⟨y,hy⟩ := M.mem.mp hx
  refine (M.base F).mem.mpr ⟨up F y,?_⟩
  change ex F M.j (up F y) = ex F M.i (up F x) * (ex F M.j (up F M.u))^n
  rw [ex_up,ex_up,ex_up,hy,map_mul,map_pow]

theorem descend_mem {ι : Type v} (b : Basis ι k F) {x n}
    (hx : x ∈ (M.base F).series.V n) (l : ι) : component b x l ∈ M.series.V n := by
  obtain ⟨y,hy⟩ := (M.base F).mem.mp hx
  change ex F M.j y = ex F M.i x * (ex F M.j (up F M.u))^n at hy
  refine M.mem.mpr ⟨component b y l,?_⟩
  rw [← component_ex,hy,ex_up,← map_pow,component_mul_up,component_ex]

theorem base_span (F : Type u) [Field F] [Algebra k F] (n : ℕ) :
    (M.base F).series.V n = Submodule.span F
      (Set.range fun t ↦ up F (M.series.vectors n t)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · let b := Free.chooseBasis k F
    intro x hx
    obtain ⟨S,hS⟩ := reconstruct b x
    rw [← hS]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    let c : M.series.V n := ⟨_, M.descend_mem b hx i⟩
    let e := finBasis k (M.series.V n)
    have h : component b x i = ∑ j, e.repr c j • M.series.vectors n j := by
      exact (congrArg (M.series.V n).subtype (e.sum_repr c)).symm.trans
        (by simp only [map_sum,map_smul];rfl)
    rw [h,map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul,← IsScalarTower.algebraMap_smul F]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  · rintro _ ⟨i,rfl⟩
    exact M.extend_mem F ((finBasis k (M.series.V n)) i).property

theorem base_pole (F : Type u) [Field F] [Algebra k F] [IsDomain (F ⊗[k] D)]
    [IsDedekindDomain (F ⊗[k] B)] (hi : Injective M.i) (hj : Injective M.j) :
    (M.base F).series.PoleSaturated := by
  let L := FractionRing (F ⊗[k] D)
  let f := algebraMap (F ⊗[k] D) L
  have hf : Injective f := IsFractionRing.injective _ _
  let P := M.base F
  let u := f (P.j P.u)
  have hu : u ≠ 0 := by
    apply right_ne_zero_of_mul_eq_one (a:=f (P.i P.t))
    rw [← map_mul,P.tu,map_one]
  apply Series.pole_of_chart (f.comp P.i.toRingHom) (hf.comp (ex_inj F hi))
    (f.comp P.j.toRingHom) (hf.comp (ex_inj F hj)) hu
  intro a n
  rw [P.mem]
  change _ ↔ ∃ b, f (P.j b) = f (P.i a) * (f (P.j P.u))^n
  simp only [← map_pow,← map_mul, hf.eq_iff]

end Pair

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- CFPoly
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open Polynomial
open scoped Polynomial
variable {k : Type v} {R D : Type u} [Field k] [CommRing R] [IsDomain R] [Field D]
    [Algebra k R] [Algebra k D] {f : R[X] →ₐ[k] D}

theorem algebraic_ratio (hi : Function.Injective f) {a b : R[X]} {x : D}
    (hb : f b ≠ 0) (he : x * f b = f a) (hx : IsAlgebraic k x) :
    ∃ c d : R, f (C d) ≠ 0 ∧ x * f (C d) = f (C c) := by
  let j := f.toRingHom.comp (C : R →+* R[X])
  letI := j.toAlgebra
  haveI : IsScalarTower k R D := IsScalarTower.of_algebraMap_eq fun c ↦
    (f.commutes c).symm.trans (congrArg f (Polynomial.algebraMap_apply c))
  have ht : Transcendental R (f X) := by
    have he' : (aeval (f X) : R[X] →ₐ[R] D).toRingHom = f.toRingHom := by
      apply Polynomial.ringHom_ext
      · intro y
        exact aeval_C (f X) y
      exact aeval_X (f X)
    exact transcendental_iff_injective.mpr (show Function.Injective
      (aeval (f X) : R[X] →ₐ[R] D).toRingHom by rw [he'];exact hi)
  let S := Subalgebra.algebraicClosure R D
  let y : S := ⟨x,hx.extendScalars (algebraMap k R).injective⟩
  have h (p : R[X]) : aeval (f X) (p.map (algebraMap R S)) = f p := by
    rw [aeval_map_algebraMap]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,hp,hq,map_add]
    | monomial n z =>
      rw [aeval_monomial,←C_mul_X_pow_eq_monomial,map_mul,map_pow]
      rfl
  have hh : C y * (b.map (algebraMap R S)) = a.map (algebraMap R S) := by
    apply transcendental_iff_injective.mp ht.subalgebraAlgebraicClosure
    rw [map_mul,aeval_C,h,h]
    exact he
  have hn : b ≠ 0 := by intro e; rw [e,map_zero] at hb; exact hb rfl
  have hc := congrArg (fun p ↦ Polynomial.coeff p b.natDegree) hh
  simp only [coeff_C_mul,coeff_map] at hc
  exact ⟨a.coeff b.natDegree,b.coeff b.natDegree,
    (map_ne_zero_iff _ hi).mpr ((map_ne_zero_iff _ C_injective).mpr
      (leadingCoeff_ne_zero.mpr hn)),congrArg Subtype.val hc⟩

#print axioms algebraic_ratio
end BUFM.Periods.FilteredDescent
end

end


-- RedMTuple
section

/-! # From cyclotomic eigensystems to the skew relation criterion -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ} [Fact p.Prime]

open Ordinary Ordinary.Relation AtCoefficient.Demushkin.Primary
variable [Fintype H] {k m : ℕ} {U : Subgroup G} {y : G} {a : Ch p G}

def Eigensystem (q : ℕ) (a : Ch p G) (η : Module.Dual (ZMod p) (Ch p G)) : Prop :=
  ∀ m : ℕ, ∃ k ≥ m, ∃ U : Subgroup G, ∃ y, Rung k a U y ∧
    ∃ z ∈ U, Ch.eval z = η ∧ ∀ s : Test p G,
      s.f (z^q * bracket z y) ∈ ⁅U.map s.f,U.map s.f⁆

namespace Coordinates
variable (A : Coordinates p H G)

theorem tuple (h : Rung k (A (none,true)) U y) (z : G)
    (hz : ∀ i, (A i).val z = delta p i (none,false)) :
    ∃ x : Letters H → G, Marked A.χ x ∧ x (none,false) = z ∧
      (∀ i : H, ∀ b, x (some i,b) ∈ U) ∧ ∃ w ∈ U, x (none,true) = w*y := by
  obtain ⟨v,hv⟩ := A.has_marked
  have h₀ : (A (none,true)).val (v (none,true)) = (A (none,true)).val y :=
    (hv _ _).trans ((if_pos rfl).trans h.first.symm)
  obtain ⟨w,hw,he⟩ := h.adjust _ _ h₀
  have h₁ (i : H) (b : Bool) : (A (none,true)).val (v (some i,b)) = (A (none,true)).val 1 :=
    (hv _ _).trans ((if_neg (by simp)).trans (Ch.one _).symm)
  choose f hf he' using fun i b ↦ h.adjust _ _ (h₁ i b)
  let x : Letters H → G
    | (none,false) => z
    | (none,true) => w*y
    | (some i,b) => f i b
  refine ⟨x,?_,rfl,hf,w,hw,rfl⟩
  rintro i ⟨_|j,b⟩
  · cases b
    · exact hz i
    · exact (he (A i)).trans (hv _ _)
  exact (congrArg (A i).val (mul_one (f j b)).symm).trans ((he' j b (A i)).trans (hv _ _))

theorem skew [CompactSpace G] [IsTopologicalGroup G]
    {η : Module.Dual (ZMod p) (Ch p G)}
    (hη : ∀ i, η (A i) = delta p i (none,false)) (h : Eigensystem q (A (none,true)) η) :
    Skew q A.χ := by
  intro t
  obtain ⟨m,hm⟩ := uniform_bound t
  obtain ⟨k,hk,U,y,hy,z,hz,he,hr⟩ := h m
  obtain ⟨s,hs,hf,hker,hpow⟩ := hy.refinement t (hm k hk)
  haveI : (U.map s.f).Normal := hy.normal.map s.f hs
  obtain ⟨x,hx,hx₀,hxt,w,hw,hx₁⟩ := A.tuple hy z (fun i ↦
    (congrArg (fun c : Module.Dual (ZMod p) (Ch p G) ↦ c (A i)) he).trans (hη i))
  have h₀ : s.f (x (none,false)) ∈ U.map s.f := ⟨z,hz,congrArg s.f hx₀.symm⟩
  have ht (i : H) (b) : s.f (x (some i,b)) ∈ U.map s.f := ⟨_,hxt i b,rfl⟩
  have hw' : s.f w ∈ U.map s.f := ⟨_,hw,rfl⟩
  refine ⟨s,hs,hf,_,inferInstance,x,hx,h₀,ht,?_,?_⟩
  · intro v hv n
    rw [hx₁,map_mul,←mul_assoc]
    exact hy.disjoint hker hpow _ ((U.map s.f).mul_mem hv hw') n
  rw [word_map]
  refine derived_word (x:=s.f ∘ x) (z:=s.f y) h₀ ht hw' ?_ ?_
  · rw [Function.comp_apply,hx₁,map_mul]
  have hr' := hr s
  simp only [map_mul,map_pow,bracket,map_inv] at hr'
  rw [Function.comp_apply,hx₀]
  exact hr'
end Coordinates

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMCriterion
section


/-! # The oriented one-relator presentation theorem -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ} [Fact p.Prime]

open Ordinary Ordinary.Relation AtCoefficient.Demushkin.Primary
variable [Fintype H] {k m : ℕ} {U : Subgroup G} {y : G} {a : Ch p G}

theorem system_value {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
    (P : Paired (ZMod p) V) (f : Letters H → V) {c : ZMod p}
    (h : P.System c (fun a b ↦ f (a,b))) (i j : Letters H) :
    P.B (f i) (f j) = eps p i j * c := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨d,e⟩
  cases b <;> cases e
  · exact (h a d).1.trans (by simp [eps,atom,delta])
  · exact (h a d).2.2.trans (by simp [eps,atom,delta,mul_ite,ite_mul,eq_comm])
  · rw [P.skew]
    have hh : P.B (f (d,false)) (f (a,true)) = if d = a then c else 0 :=
      (h d a).2.2.trans (by by_cases he : d = a <;>simp [he])
    rw [hh]
    simp [eps,atom,delta,mul_ite,ite_mul,eq_comm]
  exact (h a d).2.1.trans (by simp [eps,atom,delta])

structure CupData (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [TopologicalSpace G] where
  P : Paired (ZMod p) (Ch p G)
  exactClass : ∀ a b x y : Ch p G, ∀ c : ZMod p, P.B a b = c * P.B x y →
    Primitive fun g h ↦ a.val g * b.val h - c * x.val g * y.val h
  spans : ∀ a b : Ch p G, P.B a b ≠ 0 → SpansSecond a b

theorem criterion [CompactSpace G] [IsTopologicalGroup G] [FiniteDimensional (ZMod p) (Ch p G)]
    (D : CupData p G) (hq : p ∣ q) (ha : a ≠ 0)
    {η : Module.Dual (ZMod p) (Ch p G)} {c : ZMod p}
    (he : ∀ z, D.P.B z a = η z * c) (ho : Eigensystem q a η)
    (hd : Fintype.card H * 2 + 2 = Module.finrank (ZMod p) (Ch p G)) :
    ∃ x : Letters H → Q p G, Presented p (relation H q) x := by
  obtain ⟨hc,A,hA,hη,hf⟩ := D.P.oriented ha he hd
  have hh : D.P.B (A (none,false)) (A (none,true)) = c := (hf none none).2.2.trans (if_pos rfl)
  refine Coordinates.presentation A hq ?_ (D.spans _ _ (hh.trans_ne hc)) ?_
  · intro i j
    exact D.exactClass _ _ _ _ _ ((system_value D.P A hf i j).trans (congrArg _ hh.symm))
  apply Coordinates.skew A hη
  rw [hA]
  exact ho

#print axioms BUFM.PositiveBG.ProPresentation.criterion

end BUFM.PositiveBG.ProPresentation
end

end
