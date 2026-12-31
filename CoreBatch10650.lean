import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Projection
import CoreBatch10564
import CoreBatch10566
import DPeriodWindow


-- IMaximal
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

namespace SemiLinear
variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] [FiniteDimensional k A]

theorem choose_rank {T : Type w} (r : T → ℕ) (N : ℕ) (h : ∀ t, r t ≤ N)
    (P : T → Prop) (hp : ∃ t, P t) : ∃ t, P t ∧ ∀ u, P u → r u ≤ r t := by
  let q (n : ℕ) := ∃ t, P t ∧ r t=n
  obtain ⟨u,hu⟩ := hp
  obtain ⟨t,ht,he⟩ := Nat.findGreatest_spec (P:=q) (h u) ⟨u,hu,rfl⟩
  exact ⟨t,ht,fun w hw ↦ he.symm ▸ le_of_not_gt fun h' ↦
    Nat.findGreatest_is_greatest h' (h w) (show q (r w) from ⟨w,hw,rfl⟩)⟩

def commutative (E : Subalgebra k A) := ∀ a ∈ E, ∀ b ∈ E, a*b=b*a

theorem choose_commutative (Z : Subalgebra k A) : ∃ E : Subalgebra k A,
    E ≤ Z ∧ commutative E ∧ ∀ a ∈ Z, (∀ b ∈ E, a*b=b*a) → a ∈ E := by
  let r := fun E : Subalgebra k A ↦ finrank k E.toSubmodule
  have h₀ : commutative (⊥ : Subalgebra k A) := by
    rintro a ⟨x,rfl⟩ b _
    exact Algebra.commutes _ _
  obtain ⟨E,⟨he,hc⟩,hm⟩ := choose_rank r (finrank k A) (fun E ↦ E.toSubmodule.finrank_le)
    (fun E ↦ E ≤ Z ∧ commutative E) ⟨⊥,bot_le,h₀⟩
  refine ⟨E,he,hc,?_⟩
  intro a ha hac
  let S := insert a (E : Set A)
  have hs : ∀ x ∈ S, ∀ y ∈ S, x*y=y*x := by
    rintro x (rfl|hx) y (rfl|hy)
    · rfl
    · exact hac y hy
    · exact (hac x hx).symm
    exact hc _ hx _ hy
  let B := Algebra.adjoin k S
  have hb : commutative B := by
    intro x hx y hy
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy
      (fun a ha ↦ (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx
        (fun b hb ↦ hs a ha b hb)).symm)).eq
  have hiz : B ≤ Z := Algebra.adjoin_le (Set.insert_subset ha he)
  have hi : E ≤ B := fun {_} hx ↦ Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  rcases hi.eq_or_lt with e|e
  · rw [e]
    exact Algebra.subset_adjoin (Set.mem_insert _ _)
  exact False.elim (not_lt_of_ge (hm B ⟨hiz,hb⟩)
    (Submodule.finrank_lt_finrank_of_lt (Subalgebra.toSubmodule.strictMono e)))

theorem field_in_commutant [Nontrivial A] (Z : Subalgebra k A)
    (hz : ∀ x ∈ Z, x≠0 → ∀ y : A, x*y=0 → y=0) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : FiniteDimensional k E)
      (j : E →ₐ[k] A), (∀ e, j e∈Z) ∧
      ∀ a∈Z, (∀ e, a*j e=j e*a) → ∃ e, j e=a := by
  obtain ⟨E,he,hc,hm⟩ := choose_commutative Z
  letI : CommRing E := { E.toRing with
    mul_comm := fun x y ↦ Subtype.ext (hc _ x.property _ y.property) }
  letI : NoZeroDivisors E := ⟨by
    intro x y h
    by_cases hx : x=0
    · exact Or.inl hx
    exact Or.inr (Subtype.ext (hz _ (he x.property) (fun e ↦ hx (Subtype.ext e)) _
      (congrArg Subtype.val h)))⟩
  letI : IsDomain E := NoZeroDivisors.to_isDomain E
  letI : Field E := fieldOfFiniteDimensional k E
  refine ⟨E,inferInstance,inferInstance,inferInstance,E.val,fun e ↦ he e.property,?_⟩
  intro a ha h
  exact ⟨⟨a,hm a ha (fun x hx ↦ h ⟨x,hx⟩)⟩,rfl⟩

#print axioms field_in_commutant
end SemiLinear
end BUFM.Periods.FilteredDescent
end

end


-- IExtract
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

namespace SemiLinear
open Finset
variable {k : Type v} {K V : Type u} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[k] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}

/-- Independence of distinct multiplicative characters, with values in a quotient space. -/
theorem extract {A : Type w} [CommRing A] {ι : Type x}
    (ρ : A →+* K) (τ : ι → A →+* K) (s : Finset ι)
    (W : Submodule K V) (hne : ∀ i ∈ s, ∃ a, τ i a ≠ ρ a)
    (x : V) (y : ι → V)
    (h : ∀ a, ρ a • x + ∑ i∈s, τ i a • y i ∈ W) : x ∈ W := by
  induction s using Finset.induction_on generalizing x y with
  | empty => simpa only [map_one,one_smul,sum_empty,add_zero] using h 1
  | @insert i s hi ih =>
    obtain ⟨a,ha⟩ := hne i (mem_insert_self _ _)
    have h₀ : (ρ a - τ i a) • x ∈ W := by
      apply ih (fun j hj ↦ hne j (mem_insert_of_mem hj)) _
        (fun j ↦ (τ j a-τ i a) • y j)
      intro b
      have hh := W.sub_mem (h (b*a)) (W.smul_mem (τ i a) (h b))
      simp only [sum_insert hi,map_mul,smul_add,Finset.smul_sum,add_sub_add_comm,
        ←sum_sub_distrib,smul_smul,←_root_.sub_smul,mul_comm (τ i a),sub_self,
        zero_smul,zero_add,←mul_sub] at hh
      simpa only [smul_smul] using hh
    have hh := W.smul_mem (ρ a-τ i a)⁻¹ h₀
    rwa [inv_smul_smul₀ (sub_ne_zero.mpr ha.symm)] at hh

theorem iterate_scale (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (a : K) (x : V) (n : ℕ) :
    ψ^[n] (a • x) = (σ^n) a • ψ^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,map_smulₛₗ,pow_succ']
    rfl

def average (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (x : V) (n : ℕ) :=
  ∑ j ∈ range n, ψ^[j] x

theorem average_fixed {x : V} {n : ℕ} (hn : 0<n) (he : ψ^[n] x=x) :
    ψ (average ψ x n)=average ψ x n := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [average,map_sum,Finset.sum_range_succ,sum_range_succ' (fun j ↦ ψ^[j] x)]
  simp only [Function.iterate_succ_apply']
  rw [Function.iterate_succ_apply'] at he
  exact congrArg (fun y ↦ ∑ j ∈ range r, ψ (ψ^[j] x) + y) he

theorem average_span [FiniteDimensional k K]
    (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V)
    (W : Submodule K V) (x : V) (h : ∀ a : K, average ψ (a • x) (orderOf σ) ∈ W) : x ∈ W := by
  let τ (n : ℕ) := (σ^n).toAlgHom.toRingHom
  let s := range (orderOf σ)
  have hz : 0∈s := mem_range.mpr (orderOf_pos σ)
  apply extract (RingHom.id K) τ (s.erase 0) W _ x (fun j ↦ ψ^[j] x)
  · intro a
    have hh := h a
    unfold average at hh
    rw [←add_sum_erase _ _ hz] at hh
    simp only [iterate_scale] at hh
    exact hh
  intro j hj
  have he : σ^j ≠ 1 := fun e ↦ not_le_of_gt (mem_range.mp (mem_of_mem_erase hj))
    (orderOf_le_of_pow_eq_one (Nat.pos_of_ne_zero (ne_of_mem_erase hj)) e)
  by_contra! hh
  exact he (AlgEquiv.ext hh)

#print axioms average_span
end SemiLinear
end BUFM.Periods.FilteredDescent
end

end


-- IConjugate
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

namespace SemiLinear
open Finset
variable {k : Type v} {K V : Type u} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[k] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}


def twistEnd (h : Function.Bijective ψ) (F : End K V) : End K V where
  toFun x := ψ (F (Function.surjInv h.2 x))
  map_add' x y := by
    have e : Function.surjInv h.2 (x+y) = Function.surjInv h.2 x + Function.surjInv h.2 y := by
      apply h.1
      rw [Function.surjInv_eq h.2,map_add,Function.surjInv_eq h.2,Function.surjInv_eq h.2]
    rw [e,map_add,map_add]
  map_smul' a x := by
    have e : Function.surjInv h.2 (a • x) = σ.symm a • Function.surjInv h.2 x := by
      apply h.1
      rw [Function.surjInv_eq h.2,map_smulₛₗ,Function.surjInv_eq h.2]
      exact congrArg (· • x) (σ.apply_symm_apply a).symm
    rw [e,map_smul,map_smulₛₗ]
    exact congrArg (· • ψ (F (Function.surjInv h.2 x))) (σ.apply_symm_apply a)

def turn (h : Function.Bijective ψ) :
    End K V →ₛₗ[σ.toRingEquiv.toRingHom] End K V where
  toFun := twistEnd h
  map_add' F G := LinearMap.ext (fun x ↦ map_add ψ _ _)
  map_smul' a F := LinearMap.ext (fun x ↦ map_smulₛₗ ψ a _)

theorem turn_apply (h : Function.Bijective ψ) (F : End K V) (x : V) :
    turn h F (ψ x) = ψ (F x) := by
  change ψ (F (Function.surjInv h.2 (ψ x))) = _
  rw [show Function.surjInv h.2 (ψ x)=x from h.1 (Function.surjInv_eq _ _)]

theorem turn_iff (h : Function.Bijective ψ) (F : End K V) :
    turn h F=F ↔ ∀ x, F (ψ x)=ψ (F x) := by
  constructor
  · intro e x
    exact (LinearMap.congr_fun e (ψ x)).symm.trans (turn_apply h F x)
  intro e
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := h.2 y
  rw [turn_apply,e]

theorem turn_mul (h : Function.Bijective ψ) (F G : End K V) :
    turn h (F*G)=turn h F*turn h G := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := h.2 y
  rw [turn_apply,End.mul_apply,End.mul_apply,turn_apply,turn_apply]

variable [FiniteDimensional k K]

def cycle (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) : End K V where
  toFun := ψ^[orderOf σ]
  map_add' x y := by
    suffices ∀ n : ℕ, ψ^[n] (x+y) = ψ^[n] x + ψ^[n] y from this _
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]
  map_smul' a x := by rw [iterate_scale,pow_orderOf_eq_one];rfl

theorem turn_periodic (h : Function.Bijective ψ) {F : End K V}
    (hc : F*cycle ψ=cycle ψ*F) : (turn h)^[orderOf σ] F=F := by
  have e (n : ℕ) (x : V) : (turn h)^[n] F (ψ^[n] x) = ψ^[n] (F x) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',turn_apply,ih]
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := h.2.iterate (orderOf σ) y
  exact (e _ x).trans (LinearMap.congr_fun hc x).symm

#print axioms turn_periodic
end SemiLinear
end BUFM.Periods.FilteredDescent
end

end


-- ICentralizer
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

namespace SemiLinear
open Finset
variable {k : Type v} {K V : Type u} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[k] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}

variable [Module k V] [IsScalarTower k K V] [FiniteDimensional k K]

def Simple (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) : Prop :=
  ∀ U : Submodule K V, (∀ x∈U, ψ x∈U) → U=⊥ ∨ U=⊤

def commutant (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) : Subalgebra k (End K V) where
  carrier := {F | ∀ x, F (ψ x)=ψ (F x)}
  one_mem' _ := rfl
  zero_mem' _ := (map_zero ψ).symm
  add_mem' {F G} hf hg x := by
    change F (ψ x)+G (ψ x) = ψ (F x+G x)
    rw [hf,hg,map_add]
  mul_mem' {F G} hf hg x := by
    change F (G (ψ x))=ψ (F (G x))
    rw [hg,hf]
  algebraMap_mem' a x := by
    change a • ψ x = ψ (a • x)
    rw [←IsScalarTower.algebraMap_smul K a,←IsScalarTower.algebraMap_smul K a x,map_smulₛₗ]
    exact congrArg (· • ψ x) (σ.commutes a).symm

theorem faithful (h : Simple ψ) (F : End K V) (hf : F∈commutant ψ) (hn : F≠0)
    (G : End K V) (hg : F*G=0) : G=0 := by
  have he := h (LinearMap.ker F) (by
    intro x hx
    rw [LinearMap.mem_ker,hf x,show F x=0 from hx,map_zero])
  have hi := LinearMap.ker_eq_bot.mp (he.resolve_right fun e ↦ hn (LinearMap.ker_eq_top.mp e))
  exact LinearMap.ext fun x ↦ hi ((LinearMap.congr_fun hg x).trans (map_zero F).symm)

theorem cycle_central (F : End K V) (hf : F∈commutant ψ) :
    F*cycle ψ=cycle ψ*F := by
  apply LinearMap.ext
  intro x
  suffices ∀ n : ℕ, F (ψ^[n] x) = ψ^[n] (F x) from this _
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hf _,ih]

theorem in_commutant (hψ : Function.Bijective ψ) {F : End K V} (hf : F*cycle ψ=cycle ψ*F)
    (a : K) : average (turn hψ) (a • F) (orderOf σ)∈commutant ψ := by
  apply (turn_iff hψ _).mp
  apply average_fixed (orderOf_pos σ)
  rw [iterate_scale,turn_periodic hψ hf,pow_orderOf_eq_one]
  rfl

theorem in_center (hψ : Function.Bijective ψ) {F G : End K V}
    (hg : G∈commutant ψ) (hc : F*G=G*F) (a : K) :
    average (turn hψ) (a • F) (orderOf σ) * G =
    G * average (turn hψ) (a • F) (orderOf σ) := by
  have hg' := (turn_iff hψ G).mpr hg
  rw [average,sum_mul,mul_sum]
  apply sum_congr rfl
  intro n _
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply,smul_mul_assoc,mul_smul_comm,hc]
  | succ n ih =>
    have h := congrArg (turn hψ) (ih (mem_range.mpr (Nat.lt_of_succ_lt (mem_range.mp ‹_›))))
    rw [turn_mul,turn_mul,hg'] at h
    rw [Function.iterate_succ_apply']
    exact h

structure CommutativeModel {E : Type u} [Field E] [Algebra k E]
    (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (j : E →ₐ[k] End K V) : Prop where
  stable : ∀ e, j e ∈ commutant ψ
  center : ∀ F, (∀ e, F*j e=j e*F) → F ∈ Submodule.span K (Set.range j)
  base : ∃ a₀, j a₀=cycle ψ

theorem model_exists [FiniteDimensional K V] [Nontrivial V]
    (hψ : Function.Bijective ψ) (h : Simple ψ) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : FiniteDimensional k E)
      (j : E →ₐ[k] End K V), CommutativeModel ψ j := by
  haveI : FiniteDimensional k (End K V) := Module.Finite.trans K (End K V)
  obtain ⟨E,hE,iE,hf,j,hj,he⟩ := field_in_commutant (commutant ψ) (faithful h)
  have h₀ : cycle ψ ∈ commutant ψ := fun x ↦ Function.iterate_succ_apply' ψ _ _
    |>.symm.trans (Function.iterate_succ_apply ψ _ _) |>.symm
  obtain ⟨e₀,he₀⟩ := he _ h₀ (fun e ↦ (cycle_central _ (hj e)).symm)
  refine ⟨E,hE,iE,hf,j,hj,?_,e₀,he₀⟩
  intro F hc
  apply average_span (turn hψ)
  intro a
  have hh := hc e₀
  rw [he₀] at hh
  exact Submodule.subset_span (he _ (in_commutant hψ hh a)
    (fun e ↦ in_center hψ (hj e) (hc e) a))

#print axioms model_exists
end SemiLinear
end BUFM.Periods.FilteredDescent
end

end


-- ICyclic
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

namespace SemiLinear
open Finset
variable {k : Type v} {K V : Type u} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[k] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}

theorem split_tensor (k : Type v) [Field k] (K E : Type u) [Field K] [Field E]
    [Algebra k K] [Algebra k E] [FiniteDimensional k E] [Algebra.IsSeparable k E] :
    IsSemisimpleRing (K ⊗[k] E) := by
  haveI : Algebra.FormallyUnramified k E := Algebra.FormallyUnramified.of_isSeparable _ _
  haveI : IsReduced (K ⊗[k] E) := Algebra.FormallyUnramified.isReduced_of_field K _
  haveI : IsArtinianRing (K ⊗[k] E) := isArtinian_of_tower K inferInstance
  exact IsArtinianRing.isSemisimpleRing_of_isReduced _

theorem cyclic (T : Type w) [CommRing T] [IsSemisimpleRing T] [Algebra K T]
    [Module T V] [IsScalarTower K T V] [FiniteDimensional K V]
    (h : ∀ F : End T V, ∃ t : T, ∀ x, F x=t • x) :
    ∃ x : V, ∀ y : V, ∃ t : T, t • x=y := by
  let U (x : V) := Submodule.span T {x}
  let W (x : V) := (U x).restrictScalars K
  obtain ⟨x,_,hx⟩ := choose_rank (fun x ↦ finrank K (W x)) (finrank K V)
    (fun x ↦ (W x).finrank_le) (fun _ ↦ True) ⟨0,trivial⟩
  obtain ⟨Q,hq⟩ := exists_isCompl (U x)
  let p := (U x).subtype.comp ((U x).linearProjOfIsCompl Q hq)
  have hp (v : V) (hv : v∈U x) : p v=v :=
    congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hq ⟨v,hv⟩)
  have hp' (v) : p v∈U x := ((U x).linearProjOfIsCompl Q hq v).property
  obtain ⟨a,ha⟩ := h p
  have hmem : x∈U x := Submodule.mem_span_singleton.mpr ⟨1,one_smul _ _⟩
  refine ⟨x,fun y ↦ Submodule.mem_span_singleton.mp ?_⟩
  let v := x+y-p y
  have hv : a • v=x := by
    rw [←ha]
    unfold v
    rw [map_sub,map_add,hp _ hmem,hp _ (hp' _),add_sub_cancel_right]
  have hle : U x ≤ U v := (Submodule.span_singleton_le_iff_mem _ _).mpr
    (Submodule.mem_span_singleton.mpr ⟨a,hv⟩)
  have eq : W x=W v := Submodule.eq_of_le_of_finrank_le hle (hx v trivial)
  have hm : v∈W x := by
    rw [eq]
    exact Submodule.mem_span_singleton.mpr ⟨1,one_smul _ _⟩
  have hy := (U x).sub_mem ((U x).add_mem hm (hp' y)) hmem
  unfold v at hy
  rwa [sub_add_cancel,add_sub_cancel_left] at hy

#print axioms cyclic
#print axioms split_tensor
end SemiLinear
end BUFM.Periods.FilteredDescent
end

end


-- IAction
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

namespace SemiLinear
open Finset
variable {k : Type v} {K V : Type u} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[k] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}

variable [Module k V] [IsScalarTower k K V] [FiniteDimensional k K]

variable {E : Type u} [Field E] [Algebra k E] [FiniteDimensional k E]
    {j : E →ₐ[k] End K V}
namespace CommutativeModel

def action (j : E →ₐ[k] End K V) : K ⊗[k] E →ₐ[K] End K V :=
  Algebra.TensorProduct.lift (Algebra.ofId K _) j (fun a b ↦ Algebra.commutes a (j b))

theorem act (j : E →ₐ[k] End K V) (a : K) (b : E) :
    action j (a ⊗ₜ[k] b) = a • j b := by
  rw [action,Algebra.TensorProduct.lift_tmul,Algebra.smul_def]
  rfl

theorem act_one (j : E →ₐ[k] End K V) (b : E) :
    action j (1 ⊗ₜ[k] b)=j b := by rw [act,one_smul]

theorem present (h : CommutativeModel ψ j) (F : End K V) (hc : ∀ e, F*j e=j e*F) :
    ∃ t, action j t=F := by
  have he : Submodule.span K (Set.range j) ≤ LinearMap.range (action j).toLinearMap :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨e,rfl⟩
      exact ⟨1 ⊗ₜ[k] e,act_one j _⟩
  exact he (h.center F hc)

theorem cyclic_vector [Algebra.IsSeparable k E] [FiniteDimensional K V]
    (h : CommutativeModel ψ j) :
    ∃ x : V, ∀ y : V, ∃ t, action j t x=y := by
  letI : Module (K ⊗[k] E) V := Module.compHom V (action j).toRingHom
  haveI : IsScalarTower K (K ⊗[k] E) V := by
    refine ⟨fun a z v ↦ ?_⟩
    change action j (a • z) v = a • action j z v
    rw [map_smul]
    rfl
  haveI := split_tensor k K E
  apply cyclic (K:=K) (K ⊗[k] E)
  intro F
  have hc (e : E) : F.restrictScalars K * j e = j e * F.restrictScalars K := by
    apply LinearMap.ext
    intro v
    change F (j e v) = j e (F v)
    rw [←act_one]
    exact map_smul F _ _
  obtain ⟨t,ht⟩ := h.present _ hc
  exact ⟨t,fun x ↦ (LinearMap.congr_fun ht x).symm⟩

#print axioms cyclic_vector
end CommutativeModel
end SemiLinear
end BUFM.Periods.FilteredDescent
end

end


-- IIndependent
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

namespace SemiLinear
open Finset
variable {k : Type v} {K V : Type u} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[k] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}

variable [Module k V] [IsScalarTower k K V] [FiniteDimensional k K]

variable {I : Type w} [Fintype I] {x : I → V}

def sigma (σ : K ≃ₐ[k] K) : K →ₛₗ[σ.toRingEquiv.toRingHom] K where
  toFun := σ
  map_add' := map_add σ
  map_smul' c b := map_mul σ c b

theorem sigma_iterate (σ : K ≃ₐ[k] K) (x : K) (n : ℕ) :
    (sigma σ)^[n] x = (σ^n) x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ'];rfl

theorem averaged_relation (hx : ∀ i, ψ (x i)=x i) (c : I → K) (h : ∑ i, c i • x i = 0) :
    ∑ i, average (sigma σ) (c i) (orderOf σ) • x i=0 := by
  have hn (n : ℕ) : ∑ i, (σ^n) (c i) • x i=0 := by
    induction n with
    | zero => simpa only [pow_zero,AlgEquiv.one_apply] using h
    | succ n ih =>
      have e := congrArg ψ ih
      rw [map_sum,map_zero] at e
      simp only [map_smulₛₗ,hx] at e
      rw [pow_succ']
      exact e
  simp only [average,sum_smul,sigma_iterate]
  rw [sum_comm]
  exact sum_eq_zero fun n _ ↦ hn n

theorem independent (hσ : ∀ x, σ x=x → ∃ a : k, x=algebraMap k K a)
    (hx : ∀ i, ψ (x i)=x i) (hi : LinearIndependent k x) : LinearIndependent K x := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have h₀ (a : K) : ∑ i, (a • c i) • x i=0 := by
    simp only [smul_eq_mul,←smul_smul,←Finset.smul_sum,hc,smul_zero]
  have h₁ (a : K) (i : I) :
      σ (average (sigma σ) (a • c i) (orderOf σ)) =
      average (sigma σ) (a • c i) (orderOf σ) :=
    average_fixed (ψ:=sigma σ) (orderOf_pos σ) (by
      rw [sigma_iterate,pow_orderOf_eq_one];rfl)
  suffices c i ∈ (⊥ : Submodule K K) from this
  apply average_span (sigma σ)
  intro a
  choose b hb using fun i ↦ hσ _ (h₁ a i)
  have h₂ := averaged_relation hx _ (h₀ a)
  simp only [hb,IsScalarTower.algebraMap_smul] at h₂
  rw [hb,Fintype.linearIndependent_iff.mp hi b h₂ i,map_zero]
  exact Submodule.zero_mem _

#print axioms independent
end SemiLinear
end BUFM.Periods.FilteredDescent
end

end


-- IIsomorphism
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

namespace SemiLinear
open Finset
variable {k : Type v} {K V : Type u} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[k] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}

variable [Module k V] [IsScalarTower k K V] [FiniteDimensional k K]

variable {E : Type u} [Field E] [Algebra k E] [FiniteDimensional k E]
    {j : E →ₐ[k] End K V}
namespace CommutativeModel

open BUFM.Periods.DivisionTower
variable [Nontrivial V]
variable (h : CommutativeModel ψ j) (hψ : Function.Bijective ψ)
    (hσ : ∀ x, σ x=x → ∃ a : k, x=algebraMap k K a)

include h hψ hσ in
theorem action_injective : Function.Injective (action j) := by
  let b := finBasis k E
  have hi : LinearIndependent k (fun a ↦ j (b a)) :=
    b.linearIndependent.map' j.toLinearMap (LinearMap.ker_eq_bot.mpr j.injective)
  have hc := independent (ψ:=turn hψ) hσ (fun i ↦ (turn_iff hψ _).mpr (h.stable (b i))) hi
  apply (injective_iff_map_eq_zero (action j)).mpr
  intro x hx
  have he := congrArg (action j) ((b.baseChange K).sum_repr x)
  simp only [map_sum,map_smul,Basis.baseChange_apply,act_one,hx] at he
  rw [←(b.baseChange K).sum_repr x]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [Fintype.linearIndependent_iff.mp hc _ he,zero_smul]

def via (j : E →ₐ[k] End K V) (x : V) : K ⊗[k] E →ₗ[K] V :=
  (LinearMap.applyₗ x).comp (action j).toLinearMap

theorem via_apply (t : K ⊗[k] E) (x : V) : via j x t=action j t x := rfl

include h hψ hσ in
theorem via_equiv [Algebra.IsSeparable k E] [FiniteDimensional K V] :
    ∃ x : V, Function.Bijective (via j x) := by
  obtain ⟨x,hx⟩ := h.cyclic_vector
  refine ⟨x,?_,hx⟩
  intro t s e
  apply h.action_injective hψ hσ
  apply LinearMap.ext
  intro y
  obtain ⟨w,rfl⟩ := hx y
  rw [←End.mul_apply,←End.mul_apply,←map_mul,←map_mul,mul_comm t,mul_comm s,
    map_mul,map_mul,End.mul_apply,End.mul_apply]
  exact congrArg (action j w) e

include h in
theorem via_sigma (x : V) (s : K ⊗[k] E) :
    ψ (action j s x)=action j (Ext.op E σ.toAlgHom s) (ψ x) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add,LinearMap.add_apply,hs,ht]
  | tmul a e =>
    rw [act,Ext.op_tmul,act,LinearMap.smul_apply,LinearMap.smul_apply,map_smulₛₗ,h.stable e x]
    rfl

include h in
theorem multiplier {x : V} (hx : Function.Bijective (via j x))
    (hψ : Function.Bijective ψ) :
    ∃ m : K ⊗[k] E, IsUnit m ∧ ∀ s, ψ (via j x s) = via j x (m*Ext.op E σ.toAlgHom s) := by
  obtain ⟨m,hm⟩ := hx.2 (ψ x)
  have ht (s) : ψ (via j x s)=via j x (m*Ext.op E σ.toAlgHom s) := by
    rw [via_apply,h.via_sigma,←hm,via_apply,via_apply,mul_comm,map_mul,End.mul_apply]
  refine ⟨m,?_,ht⟩
  obtain ⟨y,hy⟩ := hψ.2 (via j x 1)
  obtain ⟨s,rfl⟩ := hx.2 y
  rw [ht] at hy
  exact isUnit_of_mul_eq_one _ _ (hx.1 hy)

#print axioms action_injective
#print axioms via_equiv
#print axioms multiplier
end CommutativeModel
end SemiLinear
end BUFM.Periods.FilteredDescent
end

end


-- IModel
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

namespace SemiLinear
open Finset
variable {k : Type v} {K V : Type u} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[k] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}

open BUFM.Periods.DivisionTower
variable [FiniteDimensional k K] {E : Type u} [Field E] [Algebra k E]

/-- A cyclic presentation over a finite commutative field of endomorphisms. -/
structure Model (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (E : Type u) [Field E] [Algebra k E] where
  e : K ⊗[k] E ≃ₗ[K] V
  a : Eˣ
  m : (K ⊗[k] E)ˣ
  semilinear : ∀ s, ψ (e s) = e (m.val*Ext.op E σ.toAlgHom s)
  power : ∀ s, ψ^[orderOf σ] (e s) = e (Ext.right k K E a.val*s)

variable [FiniteDimensional K V] [Nontrivial V]

theorem realizes [CharZero k] (hψ : Function.Bijective ψ) (h : Simple ψ)
    (hσ : ∀ x, σ x=x → ∃ a : k, x=algebraMap k K a) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : FiniteDimensional k E),
      Nonempty (Model ψ E) := by
  letI : Module k V := Module.compHom V (algebraMap k K)
  haveI : IsScalarTower k K V := by
    refine ⟨fun a b v ↦ ?_⟩
    change (a • b) • v = algebraMap k K a • b • v
    rw [Algebra.smul_def,smul_smul]
  obtain ⟨E,hE,iE,hf,j,hj⟩ := model_exists hψ h
  obtain ⟨x,hx⟩ := hj.via_equiv hψ hσ
  obtain ⟨m,hm,he⟩ := hj.multiplier hx hψ
  obtain ⟨a,ha⟩ := hj.base
  have hn : a≠0 := by
    intro e
    rw [e,map_zero] at ha
    obtain ⟨w,hw⟩ := exists_ne (0:V)
    apply hw
    apply hψ.1.iterate (orderOf σ)
    change cycle ψ w = cycle ψ 0
    rw [←ha,LinearMap.zero_apply,LinearMap.zero_apply]
  let e := LinearEquiv.ofBijective _ hx
  refine ⟨E,hE,iE,hf,⟨e,Units.mk0 a hn,hm.unit,he,?_⟩⟩
  intro s
  change cycle ψ (CommutativeModel.action j s x)=
    CommutativeModel.action j ((1 ⊗ₜ[k] a)*s) x
  rw [map_mul,End.mul_apply,CommutativeModel.act_one,ha]

theorem Model.rank [FiniteDimensional k E] (M : Model ψ E) : finrank k E = finrank K V := by
  let b := finBasis k E
  rw [←M.e.finrank_eq,finrank_eq_card_basis (b.baseChange K),Fintype.card_fin]

#print axioms realizes
end SemiLinear
end BUFM.Periods.FilteredDescent
end

end


-- IConj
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
namespace Enlargement
open TensorProduct
variable {K B V : Type u} [Field K] [Field B] [Algebra K B]
    [AddCommGroup V] [Module K V] {U : Submodule B (B ⊗[K] V)}
    {I : Type v} [Fintype I]

def change (γ : B ≃ₐ[K] B) (V : Type u) [AddCommGroup V] [Module K V] :
    B ⊗[K] V →ₗ[K] B ⊗[K] V := TensorProduct.map γ.toLinearMap LinearMap.id

theorem change_tmul (γ : B ≃ₐ[K] B) (a : B) (x : V) :
    change γ V (a ⊗ₜ[K] x) = γ a ⊗ₜ[K] x := by
  rw [change,TensorProduct.map_tmul]
  rfl

theorem change_mul (γ η : B ≃ₐ[K] B) (z : B ⊗[K] V) :
    change γ V (change η V z)=change (γ*η) V z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add,hz,hw]
  | tmul a x => rw [change_tmul,change_tmul,change_tmul];rfl

theorem change_one (z : B ⊗[K] V) : change (1:B ≃ₐ[K] B) V z=z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add,hz,hw]
  | tmul a x => rw [change_tmul];rfl

theorem change_smul (γ : B ≃ₐ[K] B) (b : B) (z : B ⊗[K] V) :
    change γ V (b • z) = γ b • change γ V z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add,smul_add,hz,hw]
  | tmul a x => rw [smul_tmul',change_tmul,change_tmul,smul_tmul',smul_eq_mul,map_mul,smul_eq_mul]

def semiChange (γ : B ≃ₐ[K] B) (V : Type u) [AddCommGroup V] [Module K V] :
    B ⊗[K] V →ₛₗ[γ.toRingEquiv.toRingHom] B ⊗[K] V where
  toAddHom := (change γ V).toAddHom
  map_smul' := change_smul γ

theorem change_bij (γ : B ≃ₐ[K] B) :
    Function.Bijective (semiChange γ V) :=
  Function.bijective_iff_has_inverse.mpr ⟨change γ⁻¹ V,fun z ↦ by
    change change γ⁻¹ V (change γ V z)=z
    rw [change_mul,inv_mul_cancel,change_one],fun z ↦ by
    change change γ V (change γ⁻¹ V z)=z
    rw [change_mul,mul_inv_cancel,change_one]⟩

theorem change_coord (γ : B ≃ₐ[K] B) (b : Basis I K V) (z : B ⊗[K] V) (i : I) :
    (b.baseChange B).coord i (change γ V z) = γ ((b.baseChange B).coord i z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add,hz,hw]
  | tmul a x =>
    rw [change_tmul,Basis.coord_apply,Basis.coord_apply,Basis.baseChange_repr_tmul,
      Basis.baseChange_repr_tmul,Algebra.smul_def,Algebra.smul_def,map_mul,γ.commutes]

#print axioms change_coord
end Enlargement
end BUFM.Periods.FilteredDescent
end

end


-- INewton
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

namespace SemiLinear
open Finset
variable {k : Type v} {K V : Type u} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[k] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}

open BUFM.Periods.DivisionTower
variable [FiniteDimensional k K] {E : Type u} [Field E] [Algebra k E]

variable {I : Type w} [Fintype I] [DecidableEq I] {v : K → ℚ}

theorem semilinear_order (b : Basis I K V) (hv : InvariantOrder v σ.toRingEquiv)
    (hi : Function.Injective ψ) (n : ℕ) :
    b.det (ψ^[n] ∘ b)≠0 ∧ v (b.det (ψ^[n] ∘ b))=n*v (b.det (ψ ∘ b)) := by
  induction n with
  | zero =>
    have h := hv.mul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    change b.det b ≠ 0 ∧ v (b.det b) = _
    rw [b.det_self,Nat.cast_zero,zero_mul]
    exact ⟨one_ne_zero,by linarith⟩
  | succ n ih =>
    have he : b.det (ψ^[n+1] ∘ b) =
        b.det (ψ ∘ b) * σ (b.det (ψ^[n] ∘ b)) := by
      rw [Basis.det_apply,Basis.det_apply,Basis.det_apply]
      change _=_ * σ.toRingEquiv.toRingHom _
      rw [RingHom.map_det,←det_mul,semilin_matrix]
      congr 2
      apply congrArg b.toMatrix; funext i
      exact (Function.iterate_succ_apply' ψ n (b i))
    have hn := (map_ne_zero_iff _ σ.injective).mpr ih.1
    rw [he,hv.mul _ _ (semilin_ne b hi) hn,show v (σ _) = _ from hv.fixed _,ih.2]
    exact ⟨mul_ne_zero (semilin_ne b hi) hn,by rw [Nat.cast_succ,add_mul,one_mul,add_comm]⟩

theorem Model.det [FiniteDimensional k E] (M : Model ψ E) (b : Basis I K V) :
    b.det (ψ^[orderOf σ] ∘ b)=algebraMap k K (Algebra.norm k M.a.val) := by
  let c := b.map M.e.symm
  rw [←Ext.change K (finBasis k E),Algebra.norm_eq_matrix_det c,Basis.det_apply]
  congr 1
  ext i j
  rw [Basis.toMatrix_apply,Function.comp_apply,Algebra.leftMulMatrix_eq_repr_mul]
  have h : M.e.symm (ψ^[orderOf σ] (b j)) =
      Ext.right k K E M.a.val * M.e.symm (b j) := by
    apply M.e.injective
    rw [LinearEquiv.apply_symm_apply,←M.power,LinearEquiv.apply_symm_apply]
  simpa only [c,Basis.map_repr,Basis.map_apply,LinearEquiv.trans_apply,LinearEquiv.symm_symm,LinearEquiv.apply_symm_apply] using
    congrArg (fun y ↦ c.repr y i) h

theorem Model.order [FiniteDimensional k E] (M : Model ψ E) (b : Basis I K V)
    (hv : InvariantOrder v σ.toRingEquiv) (hi : Function.Injective ψ) :
    v (algebraMap k K (Algebra.norm k M.a.val))=orderOf σ*v (b.det (ψ ∘ b)) := by
  rw [←M.det b]
  exact (semilinear_order b hv hi _).2

#print axioms Model.order
end SemiLinear
end BUFM.Periods.FilteredDescent
end

end


-- IOrbit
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

namespace SemiLinear
open Finset
variable {k : Type v} {K V : Type u} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[k] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}

open BUFM.Periods.DivisionTower
variable [FiniteDimensional k K] {E : Type u} [Field E] [Algebra k E]

variable {S : Type w} [CommRing S] [Algebra k S]
    {D : Type x} [Field D] {A : Type y} [Field A] [Algebra k A]
    {j : K →ₐ[k] S} {n : ℕ} {φ : S →ₐ[k] S}
    {P : Window k E A S D} {i : E →ₐ[k] A} {d : ℤ}
local notation "R₀" => Ext.right k K E
local notation "R₁" => Ext.right k S E
local notation "L₁" => Ext.left k S E
local notation "Ring₁" => S ⊗[k] E

namespace Model

def coeff (M : Model ψ E) (n : ℕ) := M.e.symm (ψ^[n] (M.e 1))

variable (M : Model ψ E)

theorem coeff_base : M.coeff 0=1 := M.e.symm_apply_apply _

theorem coeff_step (n : ℕ) :
    M.coeff (n+1) = M.m.val*Ext.op E σ.toAlgHom (M.coeff n) := by
  apply M.e.injective
  rw [←M.semilinear,coeff,coeff,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
    Function.iterate_succ_apply']

theorem coeff_power (n : ℕ) : M.coeff (orderOf σ*n)=R₀ (M.a.val^n) := by
  induction n with
  | zero => rw [Nat.mul_zero,M.coeff_base,pow_zero,map_one]
  | succ n ih =>
    have he : ψ^[orderOf σ*n] (M.e 1) = M.e (R₀ (M.a.val^n)) := by
      rw [←ih,coeff,LinearEquiv.apply_symm_apply]
    rw [Nat.mul_succ,add_comm,coeff,Function.iterate_add_apply,he,M.power,
      LinearEquiv.symm_apply_apply,pow_succ',map_mul]

def term (M : Model ψ E) (j : K →ₐ[k] S) (φ : S →ₐ[k] S) (t : Ring₁) (n : ℕ) :=
  Ext.op E j (M.coeff n) * Ext.orbit φ t n

theorem term_base (j : K →ₐ[k] S) (φ : S →ₐ[k] S) (t : Ring₁) : M.term j φ t 0 = t := by
  rw [term,M.coeff_base,map_one,one_mul,Ext.orbit_zero]

theorem term_step (hj : ∀ a, φ (j a)=j (σ a)) (t : Ring₁) (n : ℕ) :
    Ext.op E j M.m.val * Ext.op E φ (M.term j φ t n) = M.term j φ t (n+1) := by
  rw [term,term,M.coeff_step,map_mul,map_mul,Ext.orbit_step,Ext.op_commute j σ.toAlgHom φ hj,
    mul_assoc]

theorem term_period (j : K →ₐ[k] S) {t : Ring₁}
    (he : Ext.orbit φ t (orderOf σ*n)*R₁ (M.a.val^n)=t) :
    M.term j φ t (orderOf σ*n)=t := by
  rw [term,M.coeff_power,Ext.op_right,mul_comm,he]

end Model
end SemiLinear
end BUFM.Periods.FilteredDescent
end

end


-- ITrace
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
namespace Enlargement
open TensorProduct
variable {K B V : Type u} [Field K] [Field B] [Algebra K B]
    [AddCommGroup V] [Module K V] {U : Submodule B (B ⊗[K] V)}
    {I : Type v} [Fintype I]

variable {G : Type w} [Group G] [Fintype G] [CharZero B]
    [FiniteDimensional K V] {ρ : G →* (B ≃ₐ[K] B)}

theorem invariant_nonzero (hρ : ∀ x : B, (∀ γ, ρ γ x = x) → ∃ c : K, x=algebraMap K B c)
    (hm : ∀ γ z, z ∈ U → change (ρ γ) V z ∈ U)
    (hU : U ≠ ⊥) : ∃ v : V, v≠0 ∧ (1:B) ⊗ₜ[K] v ∈ U := by
  obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  let b := finBasis K V
  let c := b.baseChange B
  have h : ∃ i, c.coord i z ≠ 0 := by
    by_contra! h
    exact hn (c.ext_elem fun i ↦ by rw [map_zero,Finsupp.zero_apply];exact h i)
  obtain ⟨i,hi⟩ := h
  let x := (c.coord i z)⁻¹ • z
  have hx : x∈U := U.smul_mem _ hz
  have hx' : c.coord i x=1 := by unfold x;rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hi]
  let y := ∑ γ : G, change (ρ γ) V x
  have hy : y ∈ U := U.sum_mem (fun γ _ ↦ hm γ x hx)
  have hy' : y ≠ 0 := by
    have he : c.coord i y=(Fintype.card G:B) := by
      unfold y
      rw [map_sum]
      have h₀ (γ : G) : c.coord i (change (ρ γ) V x)=1 := by
        rw [change_coord _ b,hx',map_one]
      simp only [h₀,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    intro e
    rw [e,map_zero] at he
    exact (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α:=G))) he.symm
  have hf (γ : G) : change (ρ γ) V y=y := by
    unfold y
    rw [map_sum]
    simp only [change_mul,←map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft γ) (fun η ↦ change (ρ η) V x)
  have hd (j) : ∃ a : K, c.coord j y=algebraMap K B a := by
    apply hρ
    intro γ
    rw [←change_coord _ b,hf]
  choose a ha using hd
  let v := ∑ j, a j • b j
  have hv : (1:B) ⊗ₜ[K] v = y := by
    unfold v
    conv_rhs => rw [←c.sum_repr y]
    rw [TensorProduct.tmul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change _ = c.coord j y • (b.baseChange B) j
    rw [ha,Basis.baseChange_apply,←smul_tmul,Algebra.smul_def,smul_tmul',smul_eq_mul]
  exact ⟨v,fun e ↦ hy' (by rw [←hv,e,tmul_zero]),hv ▸ hy⟩

#print axioms invariant_nonzero
end Enlargement
end BUFM.Periods.FilteredDescent
end

end


-- IMean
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

namespace SemiLinear
open Finset
variable {k : Type v} {K V : Type u} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[k] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}

open BUFM.Periods.DivisionTower
variable [FiniteDimensional k K] {E : Type u} [Field E] [Algebra k E]

variable {S : Type w} [CommRing S] [Algebra k S]
    {D : Type x} [Field D] {A : Type y} [Field A] [Algebra k A]
    {j : K →ₐ[k] S} {n : ℕ} {φ : S →ₐ[k] S}
    {P : Window k E A S D} {i : E →ₐ[k] A} {d : ℤ}
local notation "R₀" => Ext.right k K E
local notation "R₁" => Ext.right k S E
local notation "L₁" => Ext.left k S E
local notation "Ring₁" => S ⊗[k] E

def mean (φ : S →ₐ[k] S) (v : ℕ → Ring₁) (w : S) (n l : ℕ) :=
  ∑ r ∈ range n, v r * L₁ (((φ^r) w)^l)

variable {v : ℕ → S ⊗[k] E} {w : S}

theorem mean_fixed {c : Ring₁} (hn : 0 < n) (hw : (φ^n) w=w)
    (he : v n=v 0) (hs : ∀ r, c*Ext.op E φ (v r)=v (r+1)) (l : ℕ) :
    c * Ext.op E φ (mean φ v w n l) = mean φ v w n l := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hg (r : ℕ) : c * Ext.op E φ (v r * L₁ (((φ^r) w)^l)) =
      v (r+1)*L₁ (((φ^(r+1)) w)^l) := by
    rw [map_mul,←mul_assoc,hs,Ext.op_left,map_pow,pow_succ',AlgHom.mul_apply]
  rw [mean,map_sum,Finset.mul_sum]
  simp only [hg]
  conv_lhs => rw [sum_range_succ,he,hw]
  conv_rhs => rw [sum_range_succ',pow_zero,AlgHom.one_apply]

theorem mean_nonzero [IsDomain S] (hw : (P.φ^n) w = w) (hb : Bounded P.φ P.r P.U w) (hn : 0 < n) (hi : Function.Injective (fun r : Fin n ↦ (P.φ^r.val) w))
    (hne : P.J i (v 0) ≠ 0) :
    ∃ l : ℕ, P.J i (mean P.φ v w n l) ≠ 0 := by
  have h : Function.Injective (fun r : Fin n ↦ P.r ((P.φ^r.val) w)) := by
    intro r s e
    apply hi
    by_contra he
    refine (periodic_clean P.fundamental P.base hn ?_ ?_ (sub_ne_zero.mpr he)).2.nz ?_
    · dsimp only
      rw [map_sub,←AlgHom.mul_apply,←pow_add,add_comm n,pow_add,AlgHom.mul_apply,hw,
        ←AlgHom.mul_apply,←pow_add,add_comm n,pow_add,AlgHom.mul_apply,hw]
    · intro l
      dsimp only
      rw [map_sub,map_sub,←AlgHom.mul_apply,←pow_add,←AlgHom.mul_apply,←pow_add]
      exact P.U.sub_mem (hb _) (hb _)
    · rw [map_sub]; exact sub_eq_zero.mpr e
  by_contra! he
  have hh : (fun r : Fin n ↦ P.J i (v r.val))=0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero h
    intro l
    have hh := he l.val
    rw [mean,← Fin.sum_univ_eq_sum_range,map_sum] at hh
    simpa only [map_mul,P.left,map_pow,Function.comp_apply] using hh
  exact hne (congrFun hh ⟨0,hn⟩)

theorem mean_weight (hw : Bounded P.φ P.r P.U w) (l : ℕ)
    (hv : ∀ r s, weight i (P.r P.t.val) s ^ d * P.J s (v r) ∈ P.U)
    (s : E →ₐ[k] A) :
    weight i (P.r P.t.val) s ^ d * P.J s (mean P.φ v w n l) ∈ P.U := by
  rw [mean,map_sum,mul_sum]
  apply P.U.sum_mem
  intro r _
  rw [map_mul,P.left,map_pow,←mul_assoc]
  exact P.U.mul_mem (hv r s) (P.U.pow_mem (hw r) _)

end SemiLinear
end BUFM.Periods.FilteredDescent
end

end


-- ICyclicField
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

namespace SemiLinear
open Finset
variable {k : Type v} {K V : Type u} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[k] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}


variable [FiniteDimensional k K] {A : Type w} [Field A] [Algebra k A]

theorem orbit_sum (σ : K ≃ₐ[k] K) (x : K) :
    σ (∑ j ∈ range (orderOf σ), (σ^j) x) = ∑ j ∈ range (orderOf σ), (σ^j) x := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos σ).ne'
  have e : σ^(n+1)=1 := by simpa only [hn] using pow_orderOf_eq_one σ
  rw [hn,map_sum]
  have h (j : ℕ) : σ ((σ^j) x)=(σ^(j+1)) x := by rw [pow_succ'];rfl
  simp only [h]
  conv_lhs => rw [sum_range_succ,e]
  conv_rhs => rw [sum_range_succ',pow_zero]

theorem orbit_embeddings (h : ∀ x, σ x=x → ∃ a : k, x=algebraMap k K a)
    (ξ η : K →ₐ[k] A) : ∃ n : ℕ, ξ = η.comp (σ^n).toAlgHom := by
  by_contra! hn
  let s := range (orderOf σ)
  let u (f : K →ₐ[k] A) (j : ℕ) := (f.comp (σ^j).toAlgHom).toRingHom
  let τ := Sum.elim (u ξ) (u η)
  let v := Sum.elim (fun _ : ℕ ↦ (1:A)) (fun _ : ℕ ↦ (-1:A))
  have hh : ∀ i∈(s.erase 0).disjSum s, ∃ x, τ i x ≠ ξ.toRingHom x := by
    intro i hi
    cases i with
    | inl j =>
      have hj := inl_mem_disjSum.mp hi
      by_contra! e
      have he : σ^j=1 := AlgEquiv.ext (fun x ↦ ξ.injective (e x))
      exact not_le_of_gt (mem_range.mp (mem_of_mem_erase hj))
        (orderOf_le_of_pow_eq_one (Nat.pos_of_ne_zero (ne_of_mem_erase hj)) he)
    | inr j =>
      by_contra! e
      exact hn j (AlgHom.ext (fun x ↦ (e x).symm))
  suffices (1:A) ∈ (⊥ : Submodule A A) from one_ne_zero this
  apply extract ξ.toRingHom τ _ ⊥ hh 1 v
  intro a
  have ht : ξ (∑ j∈s, (σ^j) a) = η (∑ j∈s, (σ^j) a) := by
    obtain ⟨b,hb⟩ := h _ (orbit_sum σ a)
    unfold s
    rw [hb,ξ.commutes,η.commutes]
  rw [map_sum,map_sum] at ht
  have hz : 0 ∈ s := mem_range.mpr (orderOf_pos σ)
  conv_lhs at ht => rw [←add_sum_erase _ _ hz,pow_zero]
  rw [sum_disj_sum]
  change ξ a • (1:A) + ((∑ j∈s.erase 0, ξ ((σ^j) a) • (1:A)) +
    ∑ j∈s, η ((σ^j) a) • (-1:A)) = (0:A)
  simp only [smul_eq_mul,mul_one,mul_neg,Finset.sum_neg_distrib,←add_assoc,←sub_eq_add_neg]
  rw [←add_sub_assoc]
  exact sub_eq_zero.mpr ht

#print axioms orbit_embeddings
end SemiLinear
end BUFM.Periods.FilteredDescent
end

end


-- IFixed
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

namespace SemiLinear
open Finset
variable {k : Type v} {K V : Type u} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[k] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}

open BUFM.Periods.DivisionTower
variable [FiniteDimensional k K] {E : Type u} [Field E] [Algebra k E]

variable {S : Type w} [CommRing S] [Algebra k S]
    {D : Type x} [Field D] {A : Type y} [Field A] [Algebra k A]
    {j : K →ₐ[k] S} {n : ℕ} {φ : S →ₐ[k] S}
    {P : Window k E A S D} {i : E →ₐ[k] A} {d : ℤ}
local notation "R₀" => Ext.right k K E
local notation "R₁" => Ext.right k S E
local notation "L₁" => Ext.left k S E
local notation "Ring₁" => S ⊗[k] E

theorem tensor_weight (h : ∀ a, P.r (j a) ∈ P.U) (s : E →ₐ[k] A)
    (x : K ⊗[k] E) : P.J s (Ext.op E j x) ∈ P.U := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]; exact P.U.zero_mem
  | add x y hx hy => rw [map_add,map_add]; exact P.U.add_mem hx hy
  | tmul a b =>
    rw [Ext.op_tmul,←Ext.pure,map_mul,P.left,P.right]
    exact P.U.mul_mem (h a) (P.closure _)

theorem Model.weighted_fixed [IsDomain S] (M : Model ψ E)
    (hj : ∀ a, P.φ (j a)=j (σ a)) (h : ∀ a, P.r (j a) ∈ P.U)
    (hn : 0 < n) {t : Ring₁} (ht : IsUnit t)
    (he : Ext.orbit P.φ t (orderOf σ*n) * R₁ (M.a.val^n)=t)
    (hc : ∀ r s, weight i (P.r P.t.val) s ^ d * P.J s (Ext.orbit P.φ t r) ∈ P.U)
    {w : S} (hw : (P.φ^(orderOf σ*n)) w = w) (hb : Bounded P.φ P.r P.U w)
    (hi : Function.Injective (fun r : Fin (orderOf σ*n) ↦ (P.φ^r.val) w)) :
    ∃ y : Ring₁, P.J i y ≠ 0 ∧ Ext.op E j M.m.val * Ext.op E P.φ y = y ∧
      ∀ s, weight i (P.r P.t.val) s ^ d * P.J s y ∈ P.U := by
  have hn' := Nat.mul_pos (orderOf_pos σ) hn
  let v := M.term j P.φ t
  have h₀ : v 0=t := M.term_base _ _ _
  have h₁ : v (orderOf σ*n)=v 0 := (M.term_period j he).trans h₀.symm
  have h₂ : P.J i (v 0) ≠ 0 := h₀.symm ▸ (ht.map (P.J i)).ne_zero
  obtain ⟨l,hl⟩ := mean_nonzero hw hb hn' hi h₂
  refine ⟨_,hl,mean_fixed hn' hw h₁ (M.term_step hj t) l,mean_weight hb l ?_⟩
  intro r s
  unfold v Model.term
  rw [map_mul,mul_left_comm]
  exact P.U.mul_mem (tensor_weight h s _) (hc r s)

#print axioms Model.weighted_fixed
end SemiLinear
end BUFM.Periods.FilteredDescent
end

end
