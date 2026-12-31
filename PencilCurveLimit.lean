import PencilCurveOverlap
import Mathlib.RingTheory.Nullstellensatz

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
variable [Nontrivial R] [NeZero m]
open Finset
variable [IsDomain R] [IsNoetherianRing R] {π : R} (hp : ¬ IsUnit π)

def tiny (π : R) : Ideal (ℕ → R) where
  carrier := {v | ∀ l, π^l ∣ v l}
  zero_mem' := fun _ => dvd_zero _
  add_mem' := fun h h' l => dvd_add (h l) (h' l)
  smul_mem' := fun x _ h l => dvd_mul_of_dvd_right (h l) (x l)

include hp in
theorem apart : Disjoint (tiny π : Set (ℕ → R)) (R⁰.map (Pi.constRingHom ℕ R) : Set (ℕ → R)) := by
  rw [Set.disjoint_left]
  intro a ha h
  obtain ⟨x,hx,rfl⟩ := h
  have he : x ∈ ⨅ l : ℕ, (Ideal.span {π} : Ideal R)^l := by
    apply Ideal.mem_iInf.mpr
    intro l
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact ha l
  rw [Ideal.iInf_pow_eq_bot_of_isDomain _ (mt Ideal.span_singleton_eq_top.mp hp)] at he
  exact nonZeroDivisors.ne_zero hx (Ideal.mem_bot.mp he)

include hp in
theorem residual : ∃ (K : Type u) (_ : Field K) (u : (ℕ → R) →+* K),
    Injective (u.comp (Pi.constRingHom ℕ R)) ∧ ∀ z ∈ tiny π, u z = 0 := by
  obtain ⟨P,hP,h₁,h₂⟩ := (tiny π).exists_le_prime_disjoint _ (apart hp)
  let K := FractionRing ((ℕ → R) ⧸ P)
  let u := (algebraMap _ K).comp (Ideal.Quotient.mk P)
  have he (z) : u z = 0 ↔ z ∈ P := by
    rw [show u = _ from rfl,RingHom.comp_apply,
      map_eq_zero_iff _ (IsFractionRing.injective _ K),Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨K,inferInstance,u,(injective_iff_map_eq_zero _).mpr ?_,fun z hz => (he z).mpr (h₁ hz)⟩
  intro x hx
  by_contra h
  exact Set.disjoint_left.mp h₂ ((he _).mp hx) ⟨x,mem_nonZeroDivisors_of_ne_zero h,rfl⟩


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
variable [Nontrivial R] [NeZero m]
open Finset
variable [IsDomain R] [IsNoetherianRing R] {π : R} (hp : ¬ IsUnit π)

omit [IsNoetherianRing R] [IsDomain R] in
theorem cmap_comp [Nontrivial S] {D : Type*} [CommRing D]
    (ν : R →+* S) (j : S →+* D) (f : RingAt R m) :
    coeffMap j m (coeffMap ν m f) = coeffMap (j.comp ν) m f := by
  have e : (coeffMap j m).comp (coeffMap ν m) = coeffMap (j.comp ν) m :=
    plane_ext (by intro; simp) (by simp) (by simp)
  exact DFunLike.congr_fun e f

theorem cmap_const (l : ℕ) (f : RingAt R m) :
    coeffMap (Pi.evalRingHom (fun _ => R) l) m (coeffMap (Pi.constRingHom ℕ R) m f) = f := by
  let j := Pi.evalRingHom (fun _ : ℕ => R) l
  have e : (coeffMap j m).comp (coeffMap (Pi.constRingHom ℕ R) m) = RingHom.id _ :=
    plane_ext (by intro; simp [j]) (by simp) (by simp)
  exact DFunLike.congr_fun e f

include hp in
theorem formal_root (f : RingAt R m) {N : ℕ}
    (h : ∀ l, ∃ c : Fin m → ℕ → R, base R m π ^ l ∣ (expandAt c N)^n-f) :
    ∃ (K : Type u) (_ : Field K) (j : R →+* K) (_ : Injective j) (y : RingAt K m),
      y^n = coeffMap j m f := by
  choose c hc using h
  let c' := fun (j : Fin m) (i l : ℕ) => c l j i
  let y := expandAt c' N
  let a := y^n - coeffMap (Pi.constRingHom ℕ R) m f
  have h₁ (j : Fin m) (i : ℕ) : term a j i ∈ tiny π := by
    intro l
    let j₀ := Pi.evalRingHom (fun _ : ℕ => R) l
    have e : coeffMap j₀ m a = (expandAt (c l) N)^n - f := by
      rw [show a = _ from rfl,map_sub,map_pow,show y = _ from rfl,coeffMap_expand,cmap_const]
      rfl
    change π^l ∣ j₀ (term a j i)
    rw [←term_map,e]
    obtain ⟨w,hw⟩ := hc l
    rw [hw,←map_pow,term_base_mul]
    exact dvd_mul_right _ _
  obtain ⟨K,hK,j,hj,hj'⟩ := residual hp
  refine ⟨K,hK,_,hj,coeffMap j m y,?_⟩
  have ha : coeffMap j m a = 0 := by
    apply entries_eq
    intro i l
    rw [term_map,hj' _ (h₁ i l)]
    simp [term,row]
  rw [show a = _ from rfl,map_sub,map_pow,cmap_comp,sub_eq_zero] at ha
  exact ha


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
variable [NeZero m] [Nontrivial S] [Algebra k S] [IsAlgClosed k]
open Finset

theorem finite_point (k : Type u) [Field k] [IsAlgClosed k] (S : Type v)
    [CommRing S] [Nontrivial S] [Algebra k S] [Algebra.FiniteType k S] :
    Nonempty (S →ₐ[k] k) := by
  obtain ⟨M,hM⟩ := Ideal.exists_maximal S
  letI := Ideal.Quotient.field M
  haveI := Algebra.FiniteType.quotient k M
  haveI := finite_of_finite_type_of_isJacobsonRing k (S ⧸ M)
  exact ⟨(IsAlgClosed.lift (M:=k)).comp (Ideal.Quotient.mkₐ k M)⟩

theorem generated (k : Type u) [Field k] [Algebra k S] (f : RingAt S m) :
    ∃ T : Subalgebra k S, Algebra.FiniteType k T ∧
      ∃ z : RingAt T m, coeffMap T.val.toRingHom m z = f := by
  obtain ⟨N,hN⟩ := expansion f
  let s := ((univ : Finset (Fin m)) ×ˢ range N).image (fun z => term f z.1 z.2)
  let T := Algebra.adjoin k (s:Set S)
  have ht (j : Fin m) (i : ℕ) (hi : i<N) : term f j i ∈ T :=
    Algebra.subset_adjoin (show term f j i ∈ s from mem_image.mpr
      ⟨(j,i),mem_product.mpr ⟨mem_univ _,mem_range.mpr hi⟩,rfl⟩)
  let c := fun j i => if h : i<N then (⟨term f j i,ht j i h⟩ : T) else 0
  refine ⟨T,T.fg_iff_finiteType.mp (Subalgebra.fg_adjoin_finset _),expandAt c N,?_⟩
  rw [coeffMap_expand]
  exact (show expandAt _ N = expandAt (term f) N from sum_congr rfl
    (fun j _ => sum_congr rfl (fun i hi => by simp [c,mem_range.mp hi]))).trans hN.symm


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.formal_root
