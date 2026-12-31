import CoreBatch10566
import CoreBatch10650
import CoreBatch10663
import CoreBatch10563
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import DPeriodWindow
import CoreBatch10112
import CoreBatch10479
import CoreBatch00128
import CoreBatch00134
import BUFM.DvrOrder
import Mathlib.NumberTheory.RamificationInertia.Basic
import CoreBatch10414
import Lean
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import CoreBatch10623
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots


-- IShape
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
variable {B V Y : Type u} [Field B] [AddCommGroup V] [Module B V]
    [AddCommGroup Y] [Module B Y] {γ τ : B ≃+* B}
    {I : Type v} [Fintype I] [DecidableEq I] {F : V →ₛₗ[γ.toRingHom] Y}

theorem twist_independent (h : Function.Injective F) (b : Basis I B V) :
    LinearIndependent B (F ∘ b) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro g e i
  have hh : ∑ j, γ.symm (g j) • b j = 0 := by
    apply h
    rw [map_sum,map_zero]
    simp only [map_smulₛₗ,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]
    exact e
  exact (map_eq_zero_iff _ γ.symm.injective).mp
    (Fintype.linearIndependent_iff.mp b.linearIndependent _ hh i)

def twist (h : Function.Bijective F) (b : Basis I B V) : Basis I B Y :=
  Basis.mk (twist_independent h.1 b) (by
    intro z _
    obtain ⟨x,rfl⟩ := h.2 z
    rw [←b.sum_repr x,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))

theorem twist_repr (h : Function.Bijective F) (b : Basis I B V) (x : V) (i : I) :
    (twist h b).repr (F x) i = γ (b.repr x i) := by
  have he := congrArg F (b.sum_repr x)
  simp only [map_sum,map_smulₛₗ] at he
  have hz (j : I) : F (b j) = twist h b j := by simp only [twist,Basis.mk_apply,Function.comp_apply]
  rw [←he]
  simp only [hz,Basis.repr_sum_self]
  rfl

theorem twist_det (h : Function.Bijective F) (b : Basis I B V)
    {ψ : V → V} {η : Y → Y} (e : ∀ x, F (ψ x) = η (F x)) :
    (twist h b).det (η ∘ twist h b) = γ (b.det (ψ ∘ b)) := by
  simp only [Basis.det_apply]
  change _ = γ.toRingHom _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change (twist h b).repr (η (twist h b j)) i = γ (b.repr (ψ (b j)) i)
  rw [←twist_repr h b,show twist h b j = F (b j) by simp only [twist,Basis.mk_apply,Function.comp_apply],e]


variable [FiniteDimensional B V] [FiniteDimensional B Y]
local instance surj (γ : B ≃+* B) : RingHomSurjective γ.toRingHom := ⟨γ.surjective⟩

def part (F : V →ₛₗ[γ.toRingHom] Y) (U : Submodule B V) : U →ₛₗ[γ.toRingHom] U.map F :=
  (F.domRestrict U).codRestrict _ (fun x ↦ ⟨x,x.property,rfl⟩)

theorem part_bij (h : Function.Injective F) (U : Submodule B V) :
    Function.Bijective (part F U) := by
  refine ⟨fun _ _ e ↦ Subtype.ext (h (congrArg Subtype.val e)),?_⟩
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

theorem part_rank (h : Function.Injective F) (U : Submodule B V) :
    finrank B (U.map F) = finrank B U := by
  rw [finrank_eq_card_basis (twist (part_bij h U) (finBasis B U)),Fintype.card_fin]

theorem part_inf (h : Function.Injective F) (U W : Submodule B V) :
    (U ⊓ W : Submodule B V).map F = U.map F ⊓ W.map F := by
  apply le_antisymm (le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right))
  rintro _ ⟨⟨x,hx,rfl⟩,y,hy,e⟩
  exact ⟨x,⟨hx,h e ▸ hy⟩,rfl⟩

#print axioms part_inf
#print axioms twist_det
end Enlargement
end BUFM.Periods.FilteredDescent
end

end


-- IOrbitalAction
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
variable {K B L V : Type u} [Field K] [Field B] [Field L] [Algebra K B]
    [Algebra B L] [Algebra K L] [IsScalarTower K B L]
    [AddCommGroup V] [Module K V]

attribute [local instance] surj

def conjugate (γ : B ≃ₐ[K] B) (U : Submodule B (B ⊗[K] V)) :=
  U.map (semiChange γ V)

theorem conjugate_mul (γ η : B ≃ₐ[K] B) (U : Submodule B (B ⊗[K] V)) :
    conjugate γ (conjugate η U) = conjugate (γ*η) U := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(change_mul γ η x).symm⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,⟨_,hx,rfl⟩,change_mul γ η x⟩

theorem conjugate_one (U : Submodule B (B ⊗[K] V)) :
    conjugate 1 U = U := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (change_one x).symm ▸ hx
  exact fun x hx ↦ ⟨_,hx,change_one x⟩

theorem conjugate_fix (γ : B ≃ₐ[K] B) (U : Submodule B (B ⊗[K] V))
    (h : ∀ x∈U, change γ V x ∈ U) (h' : ∀ x∈U, change γ⁻¹ V x ∈ U) :
    conjugate γ U = U := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  intro x hx
  exact ⟨_,h' x hx,(change_mul γ γ⁻¹ x).trans (by rw [mul_inv_cancel,change_one])⟩

theorem prolong_mem (U : Submodule B (B ⊗[K] V)) {x : B ⊗[K] V} (hx : x∈U) :
    shrink K B L V ((1:L) ⊗ₜ[B] x) ∈ prolong L U :=
  ⟨_,Submodule.tmul_mem_baseChange_of_mem _ hx,rfl⟩

theorem prolong_le (U : Submodule B (B ⊗[K] V)) (Z : Submodule L (L ⊗[K] V))
    (h : ∀ x∈U, shrink K B L V ((1:L) ⊗ₜ[B] x) ∈ Z) : prolong L U ≤ Z := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

variable {γ : B ≃ₐ[K] B} {ξ : L ≃ₐ[K] L}

theorem shrink_conjugate (he : ∀ a, ξ (algebraMap B L a) = algebraMap B L (γ a))
    (x : B ⊗[K] V) : change ξ V (shrink K B L V ((1:L) ⊗ₜ[B] x)) =
      shrink K B L V ((1:L) ⊗ₜ[B] change γ V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [tmul_add,map_add,hz,hw]
  | tmul a x =>
    rw [shrink_pure,change_tmul,change_tmul,shrink_pure,Algebra.smul_def,
      Algebra.smul_def,mul_one,mul_one,he]

theorem conjugate_prolong_le (he : ∀ a, ξ (algebraMap B L a) = algebraMap B L (γ a))
    (U : Submodule B (B ⊗[K] V)) :
    prolong L (conjugate γ U) ≤ conjugate ξ (prolong L U) := by
  apply prolong_le
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,prolong_mem U hx,shrink_conjugate he x⟩

variable [FiniteDimensional K V]
theorem conjugate_rank (γ : B ≃ₐ[K] B) (U : Submodule B (B ⊗[K] V)) :
    finrank B (conjugate γ U) = finrank B U :=
  part_rank (change_bij γ).1 U

theorem conjugate_prolong (he : ∀ a, ξ (algebraMap B L a) = algebraMap B L (γ a))
    (U : Submodule B (B ⊗[K] V)) :
    conjugate ξ (prolong L U) = prolong L (conjugate γ U) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (conjugate_prolong_le he U)
  rw [conjugate_rank,prolong_rank,prolong_rank,conjugate_rank]

theorem conjugate_degree (ξ : L ≃ₐ[K] L) (U : Submodule L (L ⊗[K] V))
    (f : ℤ → Submodule L (L ⊗[K] V)) :
    degree (conjugate ξ U) (fun n ↦ conjugate ξ (f n)) = degree U f := by
  have h (W : Submodule L (L ⊗[K] V)) :
      finrank L ↥(conjugate ξ U ⊓ conjugate ξ W : Submodule L (L ⊗[K] V)) =
      finrank L ↥(U ⊓ W : Submodule L (L ⊗[K] V)) := by
    unfold conjugate
    rw [←part_inf (change_bij ξ).1,part_rank (change_bij ξ).1]
  simp only [degree,count,h]

#print axioms conjugate_degree
end Enlargement
end BUFM.Periods.FilteredDescent
end

end


-- IAscend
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
variable {K B L C V : Type u} [Field K] [Field B] [Field L] [Field C] [Algebra K B]
    [Algebra K L] [Algebra K C] [Algebra B C] [IsScalarTower K B C]
    [Algebra L C] [IsScalarTower K L C] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : ℤ → Submodule L (L ⊗[K] V)}
    {U : Submodule B (B ⊗[K] V)}

def ascend (B C : Type u) [Field B] [Field C] [Algebra K B] [Algebra K C] [Algebra B C]
    [IsScalarTower K B C] [Algebra L C] [IsScalarTower K L C]
    (f : ℤ → Submodule L (L ⊗[K] V)) : ℤ → Submodule C (C ⊗[B] (B ⊗[K] V)) :=
  fun n ↦ expand B (prolong C (f n))

theorem ascend_good (hf : Good f) : Good (L:=C) (V:=C ⊗[B] (B ⊗[K] V)) (ascend B C f) :=
  expand_good (B:=B) (prolong_good (L:=C) hf)

theorem ascend_degree (f : ℤ → Submodule L (L ⊗[K] V)) :
    degree (L:=C) (V:=C ⊗[B] (B ⊗[K] V)) ⊤ (ascend B C f) = degree ⊤ f :=
  (expand_degree (B:=B) (fun n ↦ prolong C (f n))).trans (prolong_degree (L:=C) f)

theorem expand_pull (U : Submodule C (C ⊗[K] V)) :
    expand B U = U.comap (shrink K B C V).toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    change shrink K B C V ((shrink K B C V).symm x) ∈ U
    rwa [LinearEquiv.apply_symm_apply]
  intro x hx
  exact ⟨_,hx,(shrink K B C V).symm_apply_apply x⟩

theorem ascend_at (f : ℤ → Submodule L (L ⊗[K] V)) (U : Submodule B (B ⊗[K] V)) :
    degree (L:=C) (V:=C ⊗[B] (B ⊗[K] V)) (U.baseChange C) (ascend B C f) = degree (prolong C U) (fun n ↦ prolong C (f n)) := by
  unfold ascend; simp only [expand_pull]
  exact degree_pull (shrink K B C V).injective _ _

variable {γ : B ≃ₐ[K] B} {ξ : C ≃ₐ[K] C}
theorem ascend_conjugate (he : ∀ a, ξ (algebraMap B C a) = algebraMap B C (γ a))
    (hl : ∀ a, ξ (algebraMap L C a) = algebraMap L C a)
    (f : ℤ → Submodule L (L ⊗[K] V)) (U : Submodule B (B ⊗[K] V)) :
    degree (L:=C) (V:=C ⊗[B] (B ⊗[K] V)) ((conjugate γ U).baseChange C) (ascend B C f) =
      degree (L:=C) (V:=C ⊗[B] (B ⊗[K] V)) (U.baseChange C) (ascend B C f) := by
  have eq (n : ℤ) : conjugate ξ (prolong C (f n)) = prolong C (f n) :=
    (conjugate_prolong (γ:=1) hl (f n)).trans (by rw [conjugate_one])
  rw [ascend_at,ascend_at,←conjugate_prolong he,←conjugate_degree ξ (prolong C U)]
  simp only [eq]

#print axioms ascend_conjugate
end Enlargement
end BUFM.Periods.FilteredDescent
end

end


-- IGrade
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
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {I : Type v} [Fintype I]

def graded (b : Basis I L V) (w : I → ℤ) (n : ℤ) : Submodule L V :=
  Submodule.span L (Set.range (fun j : {i // n ≤ w i} ↦ b j.val))

variable (b : Basis I L V) (w : I → ℤ)

theorem graded_mem (i : I) (n : ℤ) (h : n ≤ w i) : b i ∈ graded b w n :=
  Submodule.subset_span ⟨⟨i,h⟩,rfl⟩

theorem graded_rank (n : ℤ) :
    finrank L (graded b w n) = ∑ j, if n ≤ w j then 1 else 0 := by
  have h : LinearIndependent L (fun j : {i // n ≤ w i} ↦ b j.val) :=
    b.linearIndependent.comp _ Subtype.val_injective
  rw [graded,finrank_span_eq_card h,
    Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]

theorem graded_good : Good (graded b w) := by
  refine ⟨?_,?_,?_⟩
  · intro m n h
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact graded_mem _ _ _ _ (h.trans j.property)
  · obtain ⟨m,hm⟩ := (Set.finite_range w).bddBelow
    refine ⟨m,eq_top_iff.mpr ?_⟩
    rw [←b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact graded_mem _ _ _ _ (hm (Set.mem_range_self j))
  obtain ⟨m,hm⟩ := (Set.finite_range w).bddAbove
  refine ⟨m+1,eq_bot_iff.mpr (Submodule.span_le.mpr ?_)⟩
  rintro _ ⟨j,rfl⟩
  exact (not_le_of_gt (lt_of_le_of_lt (hm (Set.mem_range_self j.val)) (lt_add_one m))
    j.property).elim

theorem graded_adapted : ∃ T : Adapted ⊤ (graded b w) I, T.wt = w := by
  refine ⟨⟨b.coord,w,?_,?_,?_,?_⟩,rfl⟩
  · intro i x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      have h : j.val≠i := fun e ↦ not_le_of_gt (lt_add_one (w i)) (j.property.trans (le_of_eq (congrArg w e)))
      simp [h,Ne.symm h]
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add,hx,hy,zero_add]
    | smul a x _ hx => rw [map_smul,hx,smul_zero]
  · intro x _ hx
    apply b.ext_elem
    intro i
    rw [map_zero,Finsupp.zero_apply]
    exact hx i
  · rw [finrank_top,finrank_eq_card_basis b]
  intro n
  rw [count,top_inf_eq,top_inf_eq,graded_rank,graded_rank]
  suffices (∑ j, if w j = n then 1 else 0 : ℕ) + (∑ j, if n+1 ≤ w j then 1 else 0 : ℕ)
      = ∑ j, if n ≤ w j then 1 else 0 by omega
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> omega

end BUFM.Periods.FilteredDescent
end

end


-- ILabelBasis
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
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {I : Type v} [Fintype I]

theorem labelled {E : Type*} [Field E] (ξ : I → E →+* L) (hi : Function.Injective ξ)
    (hcard : finrank L V = Fintype.card I) (g : E → V) (u : I → V →ₗ[L] L)
    (hu : ∀ i x, u i (g x) = ξ i x) :
    ∃ b : Basis I L V, ∀ i x, b.coord i (g x)=ξ i x := by
  let e : V →ₗ[L] (I → L) := LinearMap.pi u
  have hl : LinearIndependent L (fun i : I ↦ fun x : E ↦ ξ i x) := by
    refine (linearIndependent_monoidHom E L).comp (fun i ↦ (ξ i).toMonoidHom) ?_
    intro i j h
    exact hi (RingHom.ext (fun x ↦ DFunLike.congr_fun h x))
  have hs : Function.Surjective e := by
    rw [←LinearMap.range_eq_top]
    apply eq_top_iff.mpr
    rw [←rows_span (fun x i ↦ ξ i x) hl]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨g x,funext fun i ↦ hu i x⟩
  have h : Function.Bijective e :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hcard.trans (finrank_pi (ι:=I) L).symm)).mpr hs,hs⟩
  let s := LinearEquiv.ofBijective e h
  refine ⟨(Pi.basisFun L I).map s.symm,?_⟩
  intro i x
  rw [Basis.coord_apply,Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_symm,Pi.basisFun_repr]
  exact hu i x

#print axioms labelled
end BUFM.Periods.FilteredDescent
end

end


-- IReal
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

open TensorProduct
variable {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    {I : Type w} [Fintype I] {ξ : I → E →ₐ[k] L}
    {R : Type x} [CommRing R] [Algebra K R] [Algebra k R] [IsScalarTower k K R]

namespace Model
def real (M : Model ψ E) (R : Type x) [CommRing R]
    [Algebra K R] [Algebra k R] [IsScalarTower k K R] : R ⊗[k] E ≃ₗ[R] R ⊗[K] V :=
  (AlgebraTensorModule.cancelBaseChange k K R R E).symm ≪≫ₗ
    AlgebraTensorModule.congr (LinearEquiv.refl R R) M.e

theorem real_tmul (M : Model ψ E) (x : R) (a : E) :
    M.real R (x ⊗ₜ[k] a) = x ⊗ₜ[K] M.e (1 ⊗ₜ[k] a) := by
  rw [real,LinearEquiv.trans_apply,AlgebraTensorModule.cancelBaseChange_symm_tmul,
    AlgebraTensorModule.congr_tmul]
  rfl

theorem real_algebraic (M : Model ψ E) (u : K →ₐ[k] R)
    (hu : ∀ a, u a=algebraMap K R a) (x : R) (a : K ⊗[k] E) :
    M.real R (Ext.op E u a * Ext.left k R E x) = x ⊗ₜ[K] M.e a := by
  induction a using TensorProduct.induction_on with
  | zero => rw [map_zero,zero_mul,map_zero,map_zero,tmul_zero]
  | add a b ha hb => rw [map_add,add_mul,map_add,map_add,tmul_add,ha,hb]
  | tmul a b =>
    change M.real R (Ext.op E u (a ⊗ₜ[k] b) * (x ⊗ₜ[k] (1:E))) = _
    rw [Ext.op_tmul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,real_tmul,hu,←Algebra.smul_def,
      smul_tmul,←map_smul,smul_tmul',smul_eq_mul,mul_one]

theorem coordinates [FiniteDimensional k E] [FiniteDimensional K V] [Nontrivial V]
    (M : Model ψ E) (hξ : Function.Injective ξ) (hcard : finrank k E = Fintype.card I) :
    ∃ b : Basis I L (L ⊗[K] V), ∀ i x, b.coord i (1 ⊗ₜ[K] M.e (1 ⊗ₜ[k] x)) = ξ i x := by
  let e := M.real L
  let f (i : I) := Algebra.TensorProduct.productMap (AlgHom.id k L) (ξ i)
  let u (i : I) : (L ⊗[k] E) →ₗ[L] L :=
    { toFun := f i
      map_add' := map_add _
      map_smul' := by
        intro a x
        rw [Algebra.smul_def,map_mul]
        change (a * ξ i 1)*_ = a * _
        simp }
  have h : Function.Injective (fun i ↦ (ξ i).toRingHom) :=
    fun i j h ↦ hξ (AlgHom.ext (fun x ↦ DFunLike.congr_fun h x))
  have hd : finrank L (L ⊗[k] E) = Fintype.card I := by
    rw [finrank_eq_card_basis ((finBasis k E).baseChange L),Fintype.card_fin,hcard]
  obtain ⟨b,hb⟩ := labelled _ h hd (fun a ↦ 1 ⊗ₜ[k] a) u (by
    intro i x
    change 1 * ξ i x = _
    rw [one_mul]; rfl)
  refine ⟨b.map e,?_⟩
  intro i x
  rw [←real_tmul,Basis.coord_apply,Basis.map_repr,LinearEquiv.trans_apply,
    show e.symm (M.real L _) = _ from e.symm_apply_apply _]
  exact hb i x

end Model
end SemiLinear
end BUFM.Periods.FilteredDescent
end

end


-- IRender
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

open TensorProduct
variable {K V D L : Type u} [Field K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {l : L →ₐ[K] D} {t : D} {H : Subring D}

theorem graded_push_smul (a : L) (x : L ⊗[K] V) :
    push l (a • x)=l a • push l x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add,map_add,hx,hy]
  | tmul b v => rw [smul_tmul',push_tmul,push_tmul,smul_tmul',smul_eq_mul,map_mul,smul_eq_mul]

theorem graded_expansion (l : L →ₐ[K] D) (b : Basis I L (L ⊗[K] V)) (x : D ⊗[K] V) :
    (∑ j, contract l (b.coord j) x • push l (b j)) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero,zero_smul,Finset.sum_const_zero]
  | add x y hx hy => simp only [map_add,add_smul,Finset.sum_add_distrib,hx,hy]
  | tmul a v =>
    have e := congrArg (fun z : L ⊗[K] V ↦ a • push l z) (b.sum_repr (1 ⊗ₜ[K] v))
    simp only [map_sum,Finset.smul_sum,graded_push_smul,smul_smul,push_tmul,
      map_one,smul_tmul',smul_eq_mul,mul_one] at e
    simpa only [contract_tmul,Basis.coord_apply] using e

theorem graded_filtered [FiniteDimensional K V] (b : Basis I L (L ⊗[K] V)) (w : I → ℤ)
    (x : D ⊗[K] V) (h : ∀ j, t^(w j) * contract l (b.coord j) x ∈ H) :
    Filtered l t H (graded b w) x := by
  unfold Filtered
  rw [←graded_expansion l b x]
  apply Submodule.sum_mem
  intro j _
  exact Submodule.subset_span ⟨w j,_,h j,b j,graded_mem b w j _ le_rfl,rfl⟩

theorem graded_degree (b : Basis I L (L ⊗[K] V)) (w : I → ℤ) [FiniteDimensional K V] :
    (∑ᶠ n : ℤ, (n:ℚ)*(count ⊤ (graded b w) n:ℚ)) = ∑ i, (w i:ℚ) := by
  obtain ⟨a,ha⟩ := graded_adapted b w
  rw [a.sum,ha]

#print axioms graded_filtered
end BUFM.Periods.FilteredDescent
end

end


-- IProject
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

open TensorProduct
variable {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    {I : Type w} [Fintype I] {ξ : I → E →ₐ[k] L}
    {R : Type u} [CommRing R] [Algebra K R] [Algebra k R] [IsScalarTower k K R]

variable {D : Type u} [Field D] [Algebra K D] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {S : Type x} [CommRing S] [Algebra k S] {inc : S →ₐ[k] R} {j : K →ₐ[k] S}
    {A : Type y} [Field A] [Algebra k A] {P : Window k E A S D}
    {q : E →ₐ[k] A} {d : ℤ} {H : Subring D} {t : D}
namespace Model

theorem evaluation (M : Model ψ E) {b : Basis I L (L ⊗[K] V)} (r : I)
    (hi : ∀ x, i (inc x) = P.r x)
    (hb : ∀ x, l (b.coord r (1 ⊗ₜ[K] M.e (1 ⊗ₜ[k] x))) = P.s (q x))
    (y : S ⊗[k] E) :
    contract l (b.coord r) (push i (M.real R (Ext.op E inc y))) = P.J q y := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add,hy,hz]
  | tmul a x =>
    rw [Ext.op_tmul,real_tmul,push_tmul,contract_tmul,hi,hb,←Ext.pure,map_mul,P.left,P.right]

variable [FiniteDimensional K V] [FiniteDimensional k E] [Nontrivial V]
    [IsAlgClosed A] [Algebra.IsSeparable k E]

theorem projected (M : Model ψ E) (hi : ∀ x, i (inc x) = P.r x)
    (ρ : (E →ₐ[k] A) → E →ₐ[k] L) (hρ : ∀ s x, l (ρ s x) = P.s (s x))
    {y : S ⊗[k] E} (hne : P.J q y ≠ 0)
    (hy : ∀ s, weight q t s ^ d * P.J s y ∈ H) :
    M.real R (Ext.op E inc y) ≠ 0 ∧ ∃ f : ℤ → Submodule L (L ⊗[K] V),
      Good f ∧ (∑ᶠ n : ℤ, (n:ℚ)*(count ⊤ f n:ℚ)) = (d:ℚ) ∧
      Filtered l t H f (push i (M.real R (Ext.op E inc y))) := by
  have hξ : Function.Injective ρ := by
    intro s r e
    ext x
    apply P.s.injective
    rw [←hρ,←hρ,e]
  obtain ⟨b,hb⟩ := M.coordinates hξ (AlgHom.card k E A).symm
  have he (s : E →ₐ[k] A) :=
    M.evaluation (b:=b) s hi (fun x ↦ (congrArg l (hb s x)).trans (hρ s x)) y
  let w := fun s : E →ₐ[k] A ↦ if s=q then d else 0
  refine ⟨?_,graded b w,graded_good _ _,?_,graded_filtered _ _ _ ?_⟩
  · intro e
    apply hne
    rw [←he,e,map_zero,map_zero]
  · rw [graded_degree]
    simp [w]
  intro s
  rw [he]
  by_cases hs : s=q <;> simpa [w,weight,hs] using hy s

#print axioms projected
end Model
end SemiLinear
end BUFM.Periods.FilteredDescent
end

end


-- DualFraction
section


/-! # Splitting the degree-one count into its valuation and unit factors -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation.Deep
open scoped Classical
open IsLocalRing PlaceRing PlaceRing.DirectArtin
universe u v
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

theorem int_index (p : ℕ) [NeZero p] : (power p (Multiplicative ℤ)).range.index = p := by
  let f : Multiplicative ℤ →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun n ↦ .ofAdd (n.toAdd : ZMod p))
      (fun a b ↦ by simp only [toAdd_mul,Int.cast_add,ofAdd_add])
  have h : Function.Surjective f := by
    intro y
    obtain ⟨n,hn⟩ := ZMod.intCast_surjective y.toAdd
    exact ⟨.ofAdd n,congrArg Multiplicative.ofAdd hn⟩
  have he : (power p (Multiplicative ℤ)).range = f.ker := by
    ext y
    change (∃ z : Multiplicative ℤ, z^p = y) ↔ Multiplicative.ofAdd (y.toAdd : ZMod p) = 1
    rw [←Multiplicative.toAdd.injective.eq_iff,toAdd_ofAdd,toAdd_one,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.toAdd,by rw [toAdd_pow,nsmul_eq_mul]⟩
    rintro ⟨k,hk⟩
    exact ⟨.ofAdd k, Multiplicative.toAdd.injective
      (by rw [toAdd_pow,toAdd_ofAdd,nsmul_eq_mul,hk])⟩
  rw [he,Subgroup.index_eq_card,Nat.card_congr
    (QuotientGroup.quotientKerEquivOfSurjective f h).toEquiv,Nat.card_eq_fintype_card,
    Fintype.card_multiplicative,ZMod.card]

theorem prod_index (p : ℕ) (G : Type u) (H : Type v) [CommGroup G] [CommGroup H] :
    (power p (G × H)).range.index = (power p G).range.index * (power p H).range.index := by
  have h : (power p (G × H)).range = (power p G).range.prod (power p H).range := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨a,b⟩,he⟩
      exact ⟨⟨a,congrArg Prod.fst he⟩,⟨b,congrArg Prod.snd he⟩⟩
    rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    exact ⟨(a,b),rfl⟩
  rw [h,Subgroup.index_prod]

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}

def prodMap (hπ : Irreducible π) : Multiplicative ℤ × Rˣ →* (FractionRing R)ˣ :=
  MonoidHom.mk' (fun t ↦ parameterUnit π hπ ^ t.1.toAdd * unitsInto R t.2)
    (fun s t ↦ by simp only [Prod.fst_mul,Prod.snd_mul,toAdd_mul,zpow_add,map_mul]
                  exact mul_mul_mul_comm _ _ _ _)

theorem prodKer (hπ : Irreducible π) : (prodMap hπ).ker = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨a,x⟩ hx
  change parameterUnit π hπ ^ a.toAdd * unitsInto R x = 1 at hx
  have hu : x = 1 :=
    UnitProjection.unique (i:=a.toAdd) (j:=0) hπ (by rw [hx,zpow_zero,map_one,mul_one])
  subst x
  rw [map_one,mul_one] at hx
  have hz : a.toAdd = 0 := by
    rcases le_total 0 a.toAdd with hn | hn
    · have h0 := UnitProjection.positive hπ a.toAdd.toNat 1
        (by rw [← zpow_natCast,Int.toNat_of_nonneg hn,hx,map_one])
      omega
    have h0 := UnitProjection.positive hπ (-a.toAdd).toNat 1
      (by rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_neg,hx,inv_one,map_one])
    omega
  exact Prod.ext (Multiplicative.toAdd.injective hz) rfl

variable [Finite (ResidueField R)]
theorem prodOnto (hπ : Irreducible π) : Function.Surjective (prodMap hπ) := by
  intro x
  obtain ⟨n,u,he⟩ := UnitProjection.factor hπ x
  exact ⟨(.ofAdd n,u),he.symm⟩

theorem split_index (p : ℕ) [NeZero p] :
    (power p (FractionRing R)ˣ).range.index = p * (power p Rˣ).range.index := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have he := index_pow p (prodMap hπ) (prodOnto hπ) (by rw [prodKer hπ]; exact bot_le)
  rw [←he,prod_index,int_index]

theorem roots_equal (p : ℕ) [NeZero p] :
    Nat.card (rootsOfUnity p R) = Nat.card (rootsOfUnity p (FractionRing R)) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨f,hf,hπ'⟩ := UnitProjection.split hπ
  let e : rootsOfUnity p R → rootsOfUnity p (FractionRing R) := fun x ↦
    ⟨unitsInto R x.val,(mem_rootsOfUnity _ _).mpr
      (by rw [←map_pow,(mem_rootsOfUnity _ _).mp x.prop,map_one])⟩
  have hi : Function.Injective e := by
    intro x y h
    exact Subtype.ext ((hf x.val).symm.trans ((congrArg f (congrArg Subtype.val h)).trans (hf y.val)))
  have ho : Function.Surjective e := by
    intro z
    obtain ⟨w,hw⟩ := prodOnto hπ z.val
    have hz : w^p = 1 := by
      apply ((MonoidHom.ker_eq_bot_iff _).mp (prodKer hπ))
      rw [map_pow,hw,(mem_rootsOfUnity _ _).mp z.prop,map_one]
    have he : w.1.toAdd = 0 := by
      have hh := congrArg (fun s : Multiplicative ℤ × Rˣ ↦ s.1.toAdd) hz
      change (w.1^p).toAdd = 0 at hh
      rw [toAdd_pow,nsmul_eq_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left (Int.ofNat_ne_zero.mpr (NeZero.ne p))
    refine ⟨⟨w.2,(mem_rootsOfUnity _ _).mpr (congrArg Prod.snd hz)⟩,Subtype.ext ?_⟩
    change parameterUnit π hπ ^ w.1.toAdd * unitsInto R w.2 = z.val at hw
    rw [he,zpow_zero,one_mul] at hw
    exact hw
  exact Nat.card_congr (Equiv.ofBijective e ⟨hi,ho⟩)

end BUFM.PositiveBG.ProPresentation.Deep
end

end


-- DualInteger
section





/-! # The integer ring and its mod-p cardinality over an arbitrary finite p-adic field -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation.Integers
open IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 285000

/- Adic completeness is invariant under change of universe.
   These four lemmas adapt RedGCompleteTransport. -/
section
universe v
variable {A : Type u} {R : Type v} [CommRing A] [CommRing R] [IsLocalRing A] [IsLocalRing R]

theorem maximal (e : A ≃+* R) :
    Ideal.map e.toRingHom (maximalIdeal A) = maximalIdeal R := by
  rw [← eq_maximalIdeal
      (Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective (K:=maximalIdeal R)),
    Ideal.map_comap_of_surjective e.toRingHom e.surjective]

theorem powers (e : A ≃+* R) {x y : A} {n : ℕ} :
    x ≡ y [SMOD maximalIdeal A ^ n • (⊤ : Submodule A A)] ↔
      e x ≡ e y [SMOD maximalIdeal R ^ n • (⊤ : Submodule R R)] := by
  rw [SModEq.sub_mem,SModEq.sub_mem,← map_sub]
  change x - y ∈ (maximalIdeal A)^n • (⊤ : Ideal A) ↔
    e (x-y) ∈ (maximalIdeal R)^n • (⊤ : Ideal R)
  rw [Ideal.smul_eq_mul,Ideal.smul_eq_mul,Ideal.mul_top,Ideal.mul_top,
    ← maximal e,← Ideal.map_pow,Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  exact ⟨fun h ↦ ⟨_,h,rfl⟩,fun ⟨z,hz,h⟩ ↦ e.injective h ▸ hz⟩

theorem complete [IsNoetherianRing A] (e : A ≃+* R)
    [IsAdicComplete (maximalIdeal R) R] : IsAdicComplete (maximalIdeal A) A := by
  haveI := IsHausdorff.of_isLocalRing (maximalIdeal A) A (maximalIdeal.isMaximal A).ne_top
  haveI : IsPrecomplete (maximalIdeal A) A := by
    constructor
    intro f hf
    obtain ⟨z,hz⟩ := IsPrecomplete.prec (I:=maximalIdeal R) (M:=R) inferInstance
      (f:=e ∘ f) (fun h ↦ (powers e).mp (hf h))
    exact ⟨e.symm z,fun n ↦ (powers e).mpr (by rw [e.apply_symm_apply];exact hz n)⟩
  exact IsAdicComplete.mk

theorem residue_finite [Finite (ResidueField R)] (e : A ≃+* R) :
    Finite (ResidueField A) := by
  haveI := IsLocalHom.of_surjective e.toRingHom e.surjective
  exact Finite.of_injective (ResidueField.map e.toRingHom) (ResidueField.map e.toRingHom).injective

end

theorem integral_info (p : ℕ) [Fact p.Prime] {S : Type u} [CommRing S] [IsDomain S]
    (f : ℤ_[p] →+* S) (hf : f.Finite) :
    ∃ _ : IsLocalRing S, IsAdicComplete (maximalIdeal S) S ∧
    Finite (ResidueField S) ∧ (p:S) ∈ maximalIdeal S := by
  let A := ULift.{u} ℤ_[p]
  let e : A ≃+* ℤ_[p] := ULift.ringEquiv
  haveI := IsLocalRing.of_surjective' e.symm.toRingHom e.symm.surjective
  haveI := isNoetherianRing_of_surjective _ _ e.symm.toRingHom e.symm.surjective
  haveI := Function.Injective.isDomain e.toRingHom e.injective
  haveI := complete e
  haveI : Finite (ResidueField ℤ_[p]) := Finite.of_injective
    (PadicInt.residueField (p:=p)) PadicInt.residueField.injective
  haveI := residue_finite e
  have hm : maximalIdeal A = Ideal.span {(p : A)} := by
    rw [← maximal e.symm,PadicInt.maximalIdeal_eq_span_p,Ideal.map_span,
      Set.image_singleton,map_natCast]
  let j := f.comp e.toRingHom
  have hj : j.Finite := hf.comp (RingHom.Finite.of_surjective _ e.surjective)
  obtain ⟨hl,hc⟩ := Patch.CompleteAlgebra.complete_finite _ hj
  haveI := FiniteDVR.finite_residue hj
  haveI := FiniteDVR.is_local hj.to_isIntegral
  refine ⟨hl,hc,inferInstance,?_⟩
  rw [← map_natCast j]
  have h : (p:A) ∈ maximalIdeal A := by
    rw [hm]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact fun hu ↦ (show ¬ IsUnit (p:A) from h) (IsLocalHom.map_nonunit (f:=j) _ hu)

variable (p : ℕ) [Fact p.Prime] (F : Type u) [Field F]
    [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]

theorem card_p (S : Type u) [CommRing S] [IsDomain S] [CharZero S]
    [IsDiscreteValuationRing S] [Finite (ResidueField S)] [Algebra ℤ_[p] S]
    [Module.Finite ℤ_[p] S] [Algebra S F] [IsFractionRing S F] [Algebra ℤ_[p] F]
    [IsScalarTower ℤ_[p] ℚ_[p] F] [IsScalarTower ℤ_[p] S F] :
    Nat.card (S ⧸ Ideal.span {(p:S)}) = p ^ Module.finrank ℚ_[p] F := by
  let m := maximalIdeal ℤ_[p]
  let Q := m.map (algebraMap ℤ_[p] S)
  have he : Q = Ideal.span {(p:S)} := by
    unfold Q m
    rw [PadicInt.maximalIdeal_eq_span_p,Ideal.map_span,Set.image_singleton,map_natCast]
  have hd := Ideal.finrank_quotient_map (S:=S) m ℚ_[p] F
  letI := Ideal.Quotient.field m
  have hs : Nat.card (ℤ_[p] ⧸ m) = p :=
    (Nat.card_congr (PadicInt.residueField (p:=p)).toEquiv).trans
      (Nat.card_eq_fintype_card.trans (ZMod.card p))
  haveI : Finite (S ⧸ Q) := by
    rw [he]
    exact BUFM.KernelSize.index_finite (Nat.cast_ne_zero.mpr (NeZero.ne _))
  haveI : Module.Finite (ℤ_[p] ⧸ m) (S ⧸ Q) := Module.Finite.of_finite
  rw [←he,Module.natCard_eq_pow_finrank (K:=ℤ_[p] ⧸ m),hs,hd]

theorem integer_model :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : IsDiscreteValuationRing S)
      (_ : IsAdicComplete (maximalIdeal S) S) (_ : Finite (ResidueField S)) (_ : CharZero S),
      Nonempty (FractionRing S ≃+* F) ∧ (p:S) ∈ maximalIdeal S ∧
        Nat.card (S ⧸ Ideal.span {(p:S)}) = p ^ Module.finrank ℚ_[p] F := by
  letI : Algebra ℤ_[p] F := ((algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  haveI : IsScalarTower ℤ_[p] ℚ_[p] F := IsScalarTower.of_algebraMap_eq' rfl
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
  let S := integralClosure ℤ_[p] F
  haveI : Module.Finite ℤ_[p] S := IsIntegralClosure.finite ℤ_[p] ℚ_[p] F S
  have hf : (algebraMap ℤ_[p] S).Finite := by
    have he : (algebraMap ℤ_[p] S).toAlgebra = (inferInstance : Algebra ℤ_[p] S) :=
      Algebra.algebra_ext _ _ (fun _ ↦ rfl)
    unfold RingHom.Finite
    rw [he]
    exact inferInstanceAs (Module.Finite ℤ_[p] S)
  obtain ⟨hl,hc,hr,hp⟩ := integral_info p _ hf
  haveI : IsDedekindDomain S := integralClosure.isDedekindDomain ℤ_[p] ℚ_[p] F
  have hi : Function.Injective (algebraMap ℤ_[p] S) := by
    intro x y h
    have hx := congrArg (algebraMap S F) h
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] F] at hx
    exact ((algebraMap ℚ_[p] F).injective.comp (IsFractionRing.injective ℤ_[p] ℚ_[p])) hx
  have hn : ¬IsField S := fun h ↦ IsDiscreteValuationRing.not_isField ℤ_[p]
    (isField_of_isIntegral_of_isField hi h)
  haveI : IsDiscreteValuationRing S :=
    ((IsDiscreteValuationRing.TFAE S hn).out 0 2).mpr (inferInstance : IsDedekindDomain S)
  haveI : CharZero S := inferInstanceAs (CharZero (integralClosure ℤ_[p] F))
  haveI : IsFractionRing S F :=
    IsIntegralClosure.isFractionRing_of_finite_extension ℤ_[p] ℚ_[p] F S
  let b := IsLocalization.algEquiv (nonZeroDivisors S) (FractionRing S) F
  exact ⟨S,inferInstance,inferInstance,inferInstance,hc,hr,inferInstance,
      ⟨b.toRingEquiv⟩,hp,card_p p F S⟩

#print axioms integer_model
end BUFM.PositiveBG.ProPresentation.Integers
end

end


-- DworkPassCore
section


/-!
Transfer the Dwork geometric-image input through the dependency graph.
Only the characteristic-two input and its laws are replaced at the leaves. Every dependent
declaration is checked again by the Lean kernel.
-/

open Lean
namespace DworkPass
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536

def src := `BUFM.PositiveBG.Period.away_from_all_depths
def dst := `BUFM.PositiveBG.DyadPeriod.away_from_all_depths
def oldT := `BUFM.Dwork.Pencils.Dyadic
def newT := `BUFM.Dwork.Pencils.Dyad.Direct
def solutions : Array (Name × Name) := #[
  (oldT,newT),
  (`BUFM.Dwork.Pencils.Dyadic.laws,`BUFM.Dwork.Pencils.Dyad.Direct.laws),
  (`BUFM.Dwork.Kantor,`BUFM.Dwork.Pencils.Dyad.Required),
  (`BUFM.Dwork.Numbers.even_image,`BUFM.Dwork.Pencils.Dyad.even_image),
  (`BUFM.Dwork.TransvectionLaws,`BUFM.Dwork.Pencils.Dyad.Laws),
  (`BUFM.Dwork.TransvectionLaws.mk,`BUFM.Dwork.Pencils.Dyad.Laws.mk),
  (`BUFM.Dwork.TransvectionLaws.dyadic,`BUFM.Dwork.Pencils.Dyad.Laws.dyadic),
  (`BUFM.Dwork.TransvectionLaws.prime,`BUFM.Dwork.Pencils.Dyad.Laws.prime),
  (`BUFM.FrameAll.BUFM.Dwork.dyadic_kernel,`BUFM.Dwork.Pencils.Dyad.dyadic_kernel),
  (`BUFM.FrameAll.BUFM.Dwork.joint_kernel,`BUFM.Dwork.Pencils.Dyad.joint_kernel)]

structure Scan where
  seen : Std.HashSet Name := {}
  used : Std.HashSet Name := {}
  pending : Array Name := #[]
  deriving Inhabited

partial def visit (env : Environment) (n : Name) : StateM Scan Unit := do
  if (← get).seen.contains n then return
  modify fun s ↦ {s with seen := s.seen.insert n}
  if solutions.any (fun e ↦ e.1 == n) then
    modify fun s ↦ {s with used := s.used.insert n}
    return
  let some c := env.toKernelEnv.find? n | return
  let deps := c.getUsedConstantsAsSet
  let mut change := false
  for k in deps do
    visit env k
    if (← get).used.contains k then change := true
  if change then
    modify fun s ↦ {s with used := s.used.insert n, pending := s.pending.push n}

def getC (env : Environment) (n : Name) : CoreM ConstantInfo := do
  let some c := env.toKernelEnv.find? n | throwError "Missing source {n}"
  if c.isUnsafe || c.isPartial then throwError "Unsafe source {n}"
  return c

def target (n : Name) := if n == src then dst else `BUFM.DyadTransfer ++ n
partial def sub (m : Std.HashMap Name Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (m[n]?).map fun k ↦ mkConst k us
    | .proj n i b => (m[n]?).map fun k ↦ .proj k i (sub m b)
    | _ => none

def rebuild : CoreM Unit := do
  let origin ← getEnv
  let s := ((visit origin src).run {}).2
  let stdout ← IO.getStdout
  stdout.putStrLn s!"Visited {s.seen.size}, rewriting {s.pending.size} declarations"
  let mut m : Std.HashMap Name Name := {}
  for (u,v) in solutions do
    unless s.used.contains u do
      stdout.putStrLn s!"Source not reached {u}"
      continue
    let _ ← getC origin u
    let _ ← getC origin v
    m := m.insert u v
  let mut count := 0
  for n in s.pending do
    if (n.toString.splitOn "Dwork").length > 1 then
      stdout.putStrLn s!"Dwork dependency {n}"
    let c ← getC origin n
    unless c.isTheorem || c matches .defnInfo _ do
      throwError "Unsupported declaration {n}"
    m := m.insert n (target n)
  stdout.flush
  for n in s.pending do
    let c ← getC origin n
    let name := target n
    let type := sub m c.type
    let allNames := fun (l : List Name) ↦ l.map fun j ↦ (m[j]?).getD j
    let d ← match c with
      | .thmInfo v => pure (Declaration.thmDecl {v with
          name, type, value := sub m v.value, all := allNames v.all})
      | .defnInfo v => pure (Declaration.defnDecl {v with
          name, type, value := sub m v.value, all := allNames v.all})
      | _ => throwError "Unexpected declaration {n}"
    if d.hasSorry then throwError "Incomplete proof at {n}"
    try
      addDecl d
    catch err =>
      throwError "Failed after {count} at {n}\n{err.toMessageData}"
    let v ← getC (← getEnv) name
    unless v.type == type && v.levelParams == c.levelParams do
      throwError "Unexpected theorem type at {name}"
    count := count + 1
    if count % 500 == 0 then
      stdout.putStrLn s!"Rechecked {count} through {n}"
      stdout.flush
  let c ← getC origin src
  let d ← getC (← getEnv) dst
  unless d.type == sub (({} : Std.HashMap Name Name).insert oldT newT) c.type do
    throwError "A premise other than the dyadic transvection input has changed"
  logInfo m!"Rechecked {count} declarations. Exact targeted substitution at {dst}."

end DworkPass

end


-- Propagate
section


/-! Reconstruct a finite list of declarations with specified checked replacements. -/

open Lean
namespace Propagate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536

abbrev Map := Std.HashMap Name Name

def rewriteDecl (env : Environment) (dst : Name → Name) (h : Map) (c : ConstantInfo) :
    CoreM (Declaration × Map) := do
  let n := c.name
  let name := dst n
  let mut h := h.insert n name
  if let .inductInfo v := c then
    unless v.all == [n] do throwError "mutual inductive {n}"
    for k in v.ctors do h := h.insert k (dst k)
    h := h.insert (n ++ `rec) (name ++ `rec)
  let type := DworkPass.sub h c.type
  let names := fun (l : List Name) ↦ l.map fun k ↦ (h[k]?).getD k
  let d ← match c with
    | .thmInfo v => pure (.thmDecl {v with name, type, value := DworkPass.sub h v.value, all := names v.all} : Declaration)
    | .defnInfo v => pure (.defnDecl {v with name, type, value := DworkPass.sub h v.value, all := names v.all})
    | .inductInfo v => do
      let ctors ← v.ctors.mapM fun k => do
        let a ← DworkPass.getC env k
        pure ({name := dst k, type := DworkPass.sub h a.type} : Constructor)
      let info : InductiveType := {name, type, ctors}
      pure (.inductDecl v.levelParams v.numParams [info] false)
    | _ => throwError "unexpected kind {n}"
  return (d,h)

def build (dst : Name → Name) (fix : Array (Name × Name)) (todo : Array Name) :
    CoreM Map := do
  let env ← getEnv
  let mut h : Map := {}
  for (u,v) in fix do
    let _ ← DworkPass.getC env u
    let _ ← DworkPass.getC env v
    h := h.insert u v
  let mut pending : Array Name := #[]
  let mut count := 0
  for k in todo do
    if h.contains k then continue
    let c ← DworkPass.getC env k
    if c matches .ctorInfo _ | .recInfo _ then
      pending := pending.push k
      continue
    let (d,h') ← rewriteDecl env dst h c
    if d.hasSorry then throwError "incomplete term {k}"
    try
      addDecl d
    catch err =>
      throwError "failure at index {count} on {k}\n{err.toMessageData}"
    let v ← DworkPass.getC (← getEnv) (dst k)
    unless v.type == DworkPass.sub h' c.type && v.levelParams == c.levelParams do
      throwError "type mismatch for {v.name}"
    h := h'
    count := count+1
  for k in pending do
    unless h.contains k do throwError "orphan {k}"
  logInfo m!"Checked {count} declarations, using {fix.size} replacements"
  return h
end Propagate


end


-- INormal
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
open IntermediateField
variable {k : Type v} [Field k] {A : Type} [Field A] [Algebra k A]
    {L E C B K : Type u} [Field L] [Field E] [Field C] [Field B] [Field K]
    [Algebra k L] [Algebra k E] [Algebra k C] [Algebra k B] [Algebra k K]

theorem factor {X : Type x} {Y : Type y} [Field X] [Field Y] [Algebra k X] [Algebra k Y]
    (b : Y →ₐ[k] A) (j : X →ₐ[k] A) (hj : ∀ x, j x ∈ b.range) :
    ∃ d : X →ₐ[k] Y, ∀ x, b (d x) = j x := by
  let i := AlgEquiv.ofInjectiveField b
  refine ⟨i.symm.toAlgHom.comp (j.codRestrict b.range hj),?_⟩
  intro x
  exact congrArg Subtype.val (i.apply_symm_apply ⟨j x,hj x⟩)

theorem through_normal [Normal k C] [FiniteDimensional k B] (e : B →ₐ[k] C) (m : C →ₐ[k] A)
    (g : B →ₐ[k] A) : ∃ d : B →ₐ[k] C, ∀ a, m (d a)=g a := by
  apply factor
  intro a
  have h : IsIntegral k (g a) := by
    have hi : IsIntegral k a := Algebra.IsIntegral.isIntegral a
    exact hi.map g
  apply h.mem_range_algHom_of_minpoly_splits _ m
  rw [minpoly.algHom_eq _ g.injective,←minpoly.algHom_eq _ e.injective]
  exact Normal.splits inferInstance _

theorem elevate (F : IntermediateField k A) [FiniteDimensional k F] [Normal k F]
    (b : L →ₐ[k] A) (E : Type u) [Field E] [Algebra k E]
    (hb : ∀ a, b a ∈ F) (hz : ∀ s : E →ₐ[k] A, ∀ a, s a ∈ F) :
    ∃ (C : Type u) (_ : Field C) (_ : Algebra k C) (_ : FiniteDimensional k C)
      (_ : Normal k C) (m : C →ₐ[k] A) (d : L →ₐ[k] C)
      (z : (E →ₐ[k] A) → E →ₐ[k] C), (∀ a, m (d a)=b a) ∧ ∀ s a, m (z s a) = s a := by
  let i : ULift.{u} F ≃ₐ[k] F := { ULift.ringEquiv with commutes' := fun _ ↦ rfl }
  let m := F.val.comp i.toAlgHom
  let d := i.symm.toAlgHom.comp (b.codRestrict F.toSubalgebra hb)
  let z (s : E →ₐ[k] A) := i.symm.toAlgHom.comp (s.codRestrict F.toSubalgebra (hz s))
  have hf : FiniteDimensional k (ULift.{u} F) := i.symm.toLinearEquiv.finiteDimensional
  have hn : Normal k (ULift.{u} F) := Normal.of_algEquiv i.symm
  exact ⟨ULift.{u} F,inferInstance,inferInstance,hf,hn,m,d,z,fun _ ↦ rfl,fun _ _ ↦ rfl⟩

theorem large [Normal k A] [FiniteDimensional k L] (b : L →ₐ[k] A)
    (E : Type u) [Field E] [Algebra k E] [FiniteDimensional k E] :
    ∃ (C : Type u) (_ : Field C) (_ : Algebra k C) (_ : FiniteDimensional k C)
      (_ : Normal k C) (m : C →ₐ[k] A) (d : L →ₐ[k] C)
      (z : (E →ₐ[k] A) → E →ₐ[k] C), (∀ a, m (d a)=b a) ∧ ∀ s a, m (z s a) = s a := by
  let F := normalClosure k L A ⊔ normalClosure k E A
  apply elevate F b E
  · exact fun a ↦ (show normalClosure k L A ≤ F from le_sup_left)
      (b.fieldRange_le_normalClosure ⟨a,rfl⟩)
  exact fun s a ↦ (show normalClosure k E A ≤ F from le_sup_right)
    (s.fieldRange_le_normalClosure ⟨a,rfl⟩)

#print axioms large
#print axioms through_normal
end Enlargement
end BUFM.Periods.FilteredDescent
end

end


-- IIntercept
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
open IntermediateField
variable {k : Type v} [Field k] {A : Type} [Field A] [Algebra k A]
    {L E C B K : Type u} [Field L] [Field E] [Field C] [Field B] [Field K]
    [Algebra k L] [Algebra k E] [Algebra k C] [Algebra k B] [Algebra k K]

variable [FiniteDimensional k C]

theorem middle (U : IntermediateField k A) (b : L →ₐ[k] A) (e : K →ₐ[k] L)
    (he : ∀ y, b y ∈ U ↔ ∃ x, e x=y) (m : C →ₐ[k] A) (d : L →ₐ[k] C)
    (hd : ∀ a, m (d a)=b a) :
    ∃ (B : Type u) (_ : Field B) (_ : Algebra k B) (_ : FiniteDimensional k B)
      (r : B →ₐ[k] C) (j : K →ₐ[k] B),
      (∀ y, m y ∈ U ↔ ∃ x, r x=y) ∧ ∀ a, r (j a)=d (e a) := by
  let F := U.comap m
  have h (a) : d (e a)∈F := by
    change m (d (e a)) ∈ U
    rw [hd]
    exact (he _).mpr ⟨a,rfl⟩
  let j : K →ₐ[k] F := (d.comp e).codRestrict F.toSubalgebra h
  exact ⟨F,inferInstance,inferInstance,inferInstance,F.val,j,
    fun y ↦ ⟨fun hy ↦ ⟨⟨y,hy⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.property⟩,fun _ ↦ rfl⟩

theorem right_action [Normal k C] [FiniteDimensional k B]
    (U : IntermediateField k A) (m : C →ₐ[k] A) (r : B →ₐ[k] C)
    (hr : ∀ y, m y ∈ U ↔ ∃ x, r x=y)
    (j : B →ₐ[k] U) (hj : ∀ a, (j a).val=m (r a)) (φ : U →ₐ[k] U) :
    ∃ τ : B ≃ₐ[k] B, ∀ a, φ (j a)=j (τ a) := by
  obtain ⟨d,hd⟩ := through_normal r m (U.val.comp (φ.comp j))
  have h (a) : d a ∈ r.range :=
    (hr _).mp (by rw [hd]; exact (φ (j a)).property)
  let i := AlgEquiv.ofInjectiveField r
  let z := i.symm.toAlgHom.comp (d.codRestrict r.range h)
  have hs : Function.Surjective z :=
    LinearMap.surjective_of_injective (f:=z.toLinearMap) z.injective
  refine ⟨AlgEquiv.ofBijective z ⟨z.injective,hs⟩,?_⟩
  intro a
  apply Subtype.ext
  change (φ (j a)).val = (j (z a)).val
  rw [hj,show r (z a)=d a from congrArg Subtype.val (i.apply_symm_apply ⟨d a,h a⟩),hd]
  rfl

theorem all_fixed [Algebra L C] [FiniteDimensional L C] [IsGalois L C] {x : C}
    (h : ∀ g : C ≃ₐ[L] C, g x=x) : ∃ a : L, algebraMap L C a=x := by
  have hx : x ∈ fixedField (fixingSubgroup (⊥ : IntermediateField L C)) :=
    (mem_fixedField_iff _ _).mpr fun g _ ↦ h g
  rw [IsGalois.fixedField_fixingSubgroup] at hx
  exact hx

#print axioms right_action
#print axioms all_fixed
end Enlargement
end BUFM.Periods.FilteredDescent
end

end


-- IRestriction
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
open IntermediateField
variable {k : Type v} [Field k] {A : Type} [Field A] [Algebra k A]
    {L E C B K : Type u} [Field L] [Field E] [Field C] [Field B] [Field K]
    [Algebra k L] [Algebra k E] [Algebra k C] [Algebra k B] [Algebra k K]

variable [FiniteDimensional k C] [FiniteDimensional k B] [CharZero k]
    [Algebra K L] [Algebra K B] [Algebra K C] [Algebra B C] [Algebra L C]
    [IsScalarTower k K C] [IsScalarTower k B C] [IsScalarTower k L C]
    [IsScalarTower K B C] [IsScalarTower K L C]

theorem restriction (τ : B ≃ₐ[k] B)
    (hτ : ∀ x, τ x=x → ∃ a : k, x=algebraMap k B a) (γ : C ≃ₐ[L] C) :
    ∃ η : B ≃ₐ[K] B, (∀ a, γ (algebraMap B C a)=algebraMap B C (η a)) ∧
      ∀ a, η (τ a)=τ (η a) := by
  let b := IsScalarTower.toAlgHom k B C
  obtain ⟨n,hn⟩ := SemiLinear.orbit_embeddings hτ ((γ.restrictScalars k).toAlgHom.comp b) b
  have he (a) : γ (algebraMap B C a)=algebraMap B C ((τ^n) a) := DFunLike.congr_fun hn a
  have hk (a) : (τ^n) (algebraMap K B a)=algebraMap K B a := by
    apply (algebraMap B C).injective
    rw [←he,←IsScalarTower.algebraMap_apply K B C,IsScalarTower.algebraMap_apply K L C,γ.commutes]
  let η : B ≃ₐ[K] B := { (τ^n).toRingEquiv with commutes' := hk }
  refine ⟨η,he,?_⟩
  intro a
  exact DFunLike.congr_fun ((pow_succ τ n).symm.trans (pow_succ' τ n)) a

theorem action [Normal k C] (τ : B ≃ₐ[k] B)
    (hτ : ∀ x, τ x=x → ∃ a : k, x=algebraMap k B a)
    (hBL : ∀ x : B, (∃ y : L, algebraMap L C y = algebraMap B C x) →
      ∃ a : K, x=algebraMap K B a) :
    ∃ ρ : (C ≃ₐ[L] C) →* (B ≃ₐ[K] B),
      (∀ x, (∀ g, ρ g x=x) → ∃ a : K, x=algebraMap K B a) ∧
      (∀ g a, ρ g (τ a)=τ (ρ g a)) ∧
      ∀ g, ∃ ξ : C ≃ₐ[K] C, (∀ a, ξ (algebraMap B C a) = algebraMap B C (ρ g a)) ∧
        ∀ a, ξ (algebraMap L C a) = algebraMap L C a := by
  haveI : IsGalois k C := {}
  haveI : IsGalois L C := IsGalois.tower_top_of_isGalois k L C
  haveI : FiniteDimensional L C := FiniteDimensional.right k L C
  choose η hη hc using restriction (K:=K) (C:=C) (L:=L) τ hτ
  let ρ : (C ≃ₐ[L] C) →* (B ≃ₐ[K] B) :=
    { toFun := η
      map_one' := by
        ext a
        apply (algebraMap B C).injective
        rw [←hη]
        rfl
      map_mul' := by
        intro g g'
        ext a
        apply (algebraMap B C).injective
        change algebraMap B C (η (g*g') a) = algebraMap B C (η g (η g' a))
        rw [←hη,←hη,←hη]
        rfl }
  refine ⟨ρ,?_,hc,fun g ↦ ⟨g.restrictScalars K,hη g,g.commutes⟩⟩
  intro x h
  apply hBL
  apply all_fixed
  intro g
  rw [hη,show η g x=x from h g]

#print axioms action
end Enlargement
end BUFM.Periods.FilteredDescent
end

end


-- IOrbitRoot
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical TensorProduct
open Module IsLocalRing IsDiscreteValuationRing
universe u v w
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

open Polynomial

theorem periodic_root {p f : ℕ} [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [IsAlgClosed k] (hf : 0 < f) :
    ∃ x : k, IsPrimitiveRoot x (p ^ f - 1) := by
  have hm := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
  haveI : NeZero (((p^f-1 : ℕ)) : k) := ⟨by
    rw [Nat.cast_sub hm.le,Nat.cast_one,Nat.cast_pow,CharP.cast_eq_zero,zero_pow hf.ne',
      zero_sub]
    exact neg_ne_zero.mpr one_ne_zero⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_aeval_eq_zero k _
    (degree_cyclotomic_pos (p^f-1) k (Nat.sub_pos_of_lt hm)).ne'
  refine ⟨r, ?_⟩
  rwa [coe_aeval_eq_eval, ← IsRoot.def, isRoot_cyclotomic_iff] at hr

#print axioms periodic_root
end BUFM.Periods.DivisionTower
end

end
