import CoreBatch19183



set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

variable {R : Type u} [CommRing R]
def Head (R : Type u) [CommRing R] (j : Ix.{u} n) : AddSubgroup (Ix.{u} n → R) where
  carrier := {x | ∀ i, idx j ≤ idx i → x i=0}
  add_mem' := fun hx hy i hi ↦ by rw [Pi.add_apply,hx i hi,hy i hi,add_zero]
  neg_mem' := fun hx i hi ↦ by rw [Pi.neg_apply,hx i hi,neg_zero]
  zero_mem' := fun _ _ ↦ rfl

def Tail (R : Type u) [CommRing R] (j : Ix.{u} n) : AddSubgroup (Ix.{u} n → R) where
  carrier := {x | ∀ i, idx i < idx j → x i=0}
  add_mem' := fun hx hy i hi ↦ by rw [Pi.add_apply,hx i hi,hy i hi,add_zero]
  neg_mem' := fun hx i hi ↦ by rw [Pi.neg_apply,hx i hi,neg_zero]
  zero_mem' := fun _ _ ↦ rfl

variable (j : Ix.{u} n)
def front (x : Ix.{u} n → R) : Head R j :=
  ⟨fun i ↦ if idx i < idx j then x i else 0,fun i hi ↦ if_neg (not_lt.mpr hi)⟩

def back (x : Ix.{u} n → R) : Tail R j :=
  ⟨fun i ↦ if idx i < idx j then 0 else x i,fun i hi ↦ if_pos hi⟩

def splice : (Tail R j × Head R j) ≃ (Ix.{u} n → R) where
  toFun p := p.1.val + -p.2.val
  invFun x := (back j x,front j (-x))
  left_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · by_cases hi : idx i < idx j
      · simp only [if_true,if_false,not_false_eq_true,zero_add,add_zero,neg_neg,neg_zero,Pi.add_apply,Pi.neg_apply,back,hi,p.1.property i hi]
      simp only [if_true,if_false,not_false_eq_true,zero_add,add_zero,neg_neg,neg_zero,Pi.add_apply,Pi.neg_apply,back,hi,p.2.property i (le_of_not_gt hi)]
    by_cases hi : idx i < idx j
    · simp only [if_true,if_false,not_false_eq_true,zero_add,add_zero,neg_neg,neg_zero,Pi.add_apply,Pi.neg_apply,Pi.zero_apply,front,hi,p.1.property i hi]
    simp only [if_true,if_false,not_false_eq_true,zero_add,add_zero,neg_neg,neg_zero,Pi.add_apply,Pi.neg_apply,Pi.zero_apply,front,hi,p.2.property i (le_of_not_gt hi)]
  right_inv x := by
    funext i;by_cases hi : idx i < idx j <;> simp only [if_true,if_false,not_false_eq_true,zero_add,add_zero,neg_neg,neg_zero,Pi.add_apply,Pi.neg_apply,Pi.zero_apply,front,back,hi]

def C (x : Ix.{u} n → R) := column j (idx j) x

lemma C_add (x y : Ix.{u} n → R) : C j (x+y) = C j x*C j y := col_sum _ _ _ _
lemma C_zero : C j (0 : Ix.{u} n → R) = 1 := col_zero _ _
lemma C_front (x : Ix.{u} n → R) : C j (front j x).val = C j x :=
  col_extend _ (le_refl _) _
lemma C_tail (x : Tail R j) : C j x.val = 1 := by
  rw [←C_front]
  have he : (front j x.val).val = 0 := by
    funext i;by_cases hi : idx i < idx j
    · simp only [if_true,if_false,not_false_eq_true,zero_add,add_zero,neg_neg,neg_zero,Pi.add_apply,Pi.neg_apply,Pi.zero_apply,front,hi,x.property i hi]
    simp only [if_true,if_false,not_false_eq_true,zero_add,add_zero,neg_neg,neg_zero,Pi.add_apply,Pi.neg_apply,Pi.zero_apply,front,hi]
  rw [he,C_zero]

lemma C_injective : Function.Injective (fun x : Head R j ↦ C j x.val) := by
  intro x y h
  apply Subtype.ext;funext i
  by_cases hi : idx i < idx j
  · have e := congrArg (fun g : GL (Ix.{u} n) R ↦ g.val i j) h
    simp only [C,col_entry,hi,eq_self_iff_true,and_self,if_true,add_right_inj] at e
    exact e
  rw [x.property _ (le_of_not_gt hi),y.property _ (le_of_not_gt hi)]

lemma C_exchange {g : GL (Ix.{u} n) R} (hg : Active (idx j) g) (x : Ix.{u} n → R) :
    g * C j x = C j (g.val *ᵥ x) * g := hg.exchange _ _ _

lemma tail_fixed {g : GL (Ix.{u} n) R} (hg : Active (idx j) g) (x : Tail R j) :
    g.val *ᵥ x.val = x.val := by
  funext i
  refine Eq.trans ?_ (congrFun (one_mulVec x.val) i)
  rw [mulVec,mulVec,dotProduct,dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : idx k < idx j
  · simp [x.property k h]
  rw [hg i k (Or.inr (le_of_not_gt h))]

end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

scoped instance arith_countable (K : Type u) [Field K] [NumberField K] : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

def rats (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    (Ix.{u} n → K) →+ Row K n where
  toFun x := (entire K) ∘ x
  map_zero' := by funext i; simp
  map_add' _ _ := by funext i; simp

def principals (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    (Ix.{u} n → K) ≃ principal K n := by
  let p := fun x : Ix.{u} n → K ↦ (⟨rats K n x,(principal_iff _).mpr ⟨x,rfl⟩⟩ : principal K n)
  apply Equiv.ofBijective p
  refine ⟨fun x y h ↦ ?_,fun a ↦ ?_⟩
  · funext i
    exact (entire K).injective (congrFun (congrArg Subtype.val h) i)
  obtain ⟨x,hx⟩ := (principal_iff _).mp a.property
  exact ⟨x,Subtype.ext hx⟩

variable (F : Cell K n) (j : Ix.{u} n)

def heads (j : Ix.{u} n) (x : Head K j) := rats K n x.val
def tails (K : Type u) [Field K] [NumberField K] (j : Ix.{u} n) :
    Tail K j →+ Row K n := (rats K n).comp (Tail K j).subtype

lemma tail_adele (x : Tail K j) : tails K j x ∈ Tail (Adeles K) j := by
  intro i hi
  change entire K (x.val i) = 0
  rw [x.property i hi,map_zero]

theorem Cell.tile : Tile.Partial (tails K j) (heads j) F.D (C j) := by
  refine ⟨F.meas,fun x ↦ ?_,(col_cont _ _).measurable,C_add _,fun i ↦ C_tail j ⟨_,tail_adele _ i⟩⟩
  let e := (splice (R:=K) j).trans (principals K n)
  have hm (p : Tail K j × Head K j) :
      tails K j p.1 + -heads j p.2 = (e p).val := by
    change rats K n p.1.val + -rats K n p.2.val = rats K n (p.1.val + -p.2.val)
    rw [map_add,map_neg]
  obtain ⟨a,ha,hu⟩ := F.tiles x
  refine ⟨e.symm a,by dsimp only;rw [hm,e.apply_symm_apply];exact ha,fun p hp ↦ ?_⟩
  dsimp only at hp
  rw [hm] at hp
  exact e.apply_eq_iff_eq_symm_apply.mp (hu _ hp)

def Cell.unipotent := Tile.column (heads j) F.D (C j) F.μ

private theorem haar_neg {A : Type u} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsAddHaarMeasure] :
    μ.IsNegInvariant ∧ SFinite μ := ⟨inferInstance,inferInstance⟩

scoped instance : F.μ.IsNegInvariant := (haar_neg F.μ).1
scoped instance : SFinite F.μ := (haar_neg F.μ).2

theorem Cell.law : Law (F.unipotent j) := (F.tile j).law (show F.ν ≠ 0 from NeZero.ne _)

instance : SFinite (F.unipotent j) := (F.law j).finite

lemma Cell.stable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {f : Ambient K n → E} (hf : Measurable f) (H : ∀ x g, f (C j x*g) = f g) :
    Rankin.Stages.Stable (F.unipotent j) f :=
  (F.tile j).stable hf H

lemma Cell.factor : F.unipotent j =
    atoms (fun x : Head K j ↦ diagonalEmbedding K n (C j x.val)) ⋆ₘ F.ν.map (C j) := by
  have he : C j ∘ (heads j (K:=K)) =
      fun x : Head K j ↦ diagonalEmbedding K n (C j x.val) := by
    funext x; exact (col_map j (entire K) _ x.val).symm
  rw [unipotent,Tile.column,he]
  rfl

end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

def Special (g : Ambient K n) : Prop := ∃ r : Ambient K n, r.val = g.valᵀ ∧ level r = 0

theorem special_rational (g : GL (Ix.{u} n) K) : Special (diagonalEmbedding K n g) := by
  let r : GL (Ix.{u} n) K := ⟨g.valᵀ,(g⁻¹).valᵀ,by
    rw [←transpose_mul, show (g⁻¹).val * g.val = 1 from g.inv_val,transpose_one],by
    rw [←transpose_mul, show g.val * (g⁻¹).val = 1 from g.val_inv,transpose_one]⟩
  exact ⟨diagonalEmbedding K n r,rfl,level_rational r⟩

theorem special_column (j : Ix.{u} n) (x : Row K n) : Special (C j x) := by
  have hx := (front j x).property j (le_refl _)
  have hc : Rankin.Pivot.Character (level (K:=K) (n:=n)) := ⟨level_add⟩
  refine ⟨Rankin.Pivot.upper j hx,?_,hc.upper _ hx⟩
  change 1 + Rankin.Pivot.spike j (front j x).val = _
  apply Matrix.ext;intro a b
  rw [Matrix.add_apply,transpose_apply,C,col_entry]
  have h : (1:Matrix (Ix.{u} n) (Ix.{u} n) (Adeles K)) a b = (1:Matrix (Ix.{u} n) (Ix.{u} n) (Adeles K)) b a := by
    simp only [Matrix.one_apply,eq_comm]
  rw [h]
  by_cases ha : a = j <;> simp only [ha,front,Rankin.Pivot.spike,Matrix.of_apply,eq_self_iff_true,
    and_self,and_true,and_false,if_true,if_false]

lemma Special.preserve {g : Ambient K n} (h : Special g)
    (μ : Measure (Row K n)) [μ.IsAddHaarMeasure] :
    MeasurePreserving (fun x ↦ g.val *ᵥ x) μ μ := by
  obtain ⟨r,hr,h0⟩ := h
  have he : (fun x ↦ g.val *ᵥ x) = ⇑(move r) := by
    funext x
    change g.val *ᵥ x = x ᵥ* r.val
    rw [hr,vecMul_transpose]
  rw [he]
  refine ⟨(move r).continuous.measurable,?_⟩
  have ht : Rankin.Scale.stretch (move r) = 1 := by
    apply NNReal.eq
    rw [←exp_shift,←show level r = logShift (move r) from rfl,h0,Real.exp_zero]
    rfl
  rw [stretch_general,ht,one_smul]

lemma Cell.normal (F : Cell K n) (j : Ix.{u} n) {g : Ambient K n}
    (hg : Active (idx j) g) (h : Special g) : Normal (F.unipotent j) g := by
  refine (F.tile j).normal g (h.preserve _) (Equiv.refl _) ?_ (fun x ↦ (C_exchange _ hg x).symm)
  intro a x
  simp only [mulVec_add,Equiv.refl_apply]
  rw [show g.val *ᵥ tails K j a = tails K j a from tail_fixed j hg ⟨_,tail_adele _ a⟩]

end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

