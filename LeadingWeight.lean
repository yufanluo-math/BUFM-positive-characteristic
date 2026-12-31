import CoreBatch10430
import CoreBatch10310

/-! # A multiplicity bound by the largest nonzero weight -/


set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false

namespace Leading
open Matrix Module
open SinglePlace.Hodge SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
universe u₁
variable {ℓ : ℕ} [Fact ℓ.Prime]
    (D : Cp.{0} ℓ)
    {I : Type u₁} [Fintype I] (n : I → ℕ)
    (R : SinglePlace.Hodge.TateFixed.G ℓ → Matrix I I D.C)
    (d : ℤ)


def Fixes (g : G ℓ) (S : Finset (A ℓ)) : Prop := ∀ z ∈ S, g z = z

def rational (g : G ℓ) (d : ℤ) := emb D (TateFixed.base ℓ ((χ g)^d).val)

theorem rational_unit (g : G ℓ) (d : ℤ) : rational D g d ≠ 0 :=
  (((χ g)^d).isUnit.map (TateFixed.base ℓ)).map (emb D) |>.ne_zero

theorem rational_add (g : G ℓ) (d e : ℤ) :
    rational D g (d+e) = rational D g d * rational D g e := by
  simp only [rational,_root_.zpow_add,Units.val_mul,map_mul]

def triangular : Prop := ∃ S : Finset (A ℓ), ∀ g : G ℓ, Fixes g S →
  (∀ i j, i ≠ j → n j ≤ n i → R g i j = 0) ∧
  (Inertia g → ∀ i, rational D g (n i) * R g i i = 1)

def Line (x : I → D.C) : Prop := ∃ S : Finset (A ℓ), ∀ g : G ℓ, Fixes g S →
  R g *ᵥ (fun i ↦ operation D g (x i)) = rational D g (-d) • x

def Fixed : Prop :=
  ∀ (L : IntermediateField ℚ_[ℓ] (A ℓ)) [FiniteDimensional ℚ_[ℓ] L],
    ∀ x : D.C, (∀ g ∈ L.fixingSubgroup, operation D g x = x) →
      ∃ z : L, emb D z.val = x

end Leading

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false

namespace Leading
open Matrix Module
open SinglePlace.Hodge SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
universe u₁
variable {ℓ : ℕ} [Fact ℓ.Prime]
    (D : Cp.{0} ℓ)
    {I : Type u₁} [Fintype I] (n : I → ℕ)
    (R : SinglePlace.Hodge.TateFixed.G ℓ → Matrix I I D.C)
    (d : ℤ)


def Germ (P : G ℓ → Prop) : Prop := ∃ S : Finset (A ℓ), ∀ g, Fixes g S → P g

theorem Germ.imp {P Q : G ℓ → Prop} (h : Germ P) (h₁ : ∀ g, P g → Q g) : Germ Q := by
  obtain ⟨S,hS⟩ := h
  exact ⟨S,fun g hg ↦ h₁ _ (hS g hg)⟩

theorem Germ.combine {P Q U : G ℓ → Prop} (h : Germ P) (h' : Germ Q)
    (h₁ : ∀ g, P g → Q g → U g) : Germ U := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨T,hT⟩ := h'
  refine ⟨S ∪ T,fun g hg ↦ h₁ g (hS g ?_) (hT g ?_)⟩
  · exact fun _ h ↦ hg _ (Finset.mem_union_left _ h)
  · exact fun _ h ↦ hg _ (Finset.mem_union_right _ h)

theorem Germ.field {P : G ℓ → Prop} (h : Germ P) :
    ∃ L : IntermediateField ℚ_[ℓ] (A ℓ), FiniteDimensional ℚ_[ℓ] L ∧
      ∀ g ∈ L.fixingSubgroup, P g := by
  obtain ⟨S,hS⟩ := h
  let L := IntermediateField.adjoin ℚ_[ℓ] (S : Set (A ℓ))
  refine ⟨L,IntermediateField.finiteDimensional_adjoin
    (fun z _ ↦ (Algebra.IsAlgebraic.isAlgebraic z).isIntegral),fun g hg ↦ hS g ?_⟩
  exact fun z hz ↦ (IntermediateField.mem_fixingSubgroup_iff L g).mp hg z
    (IntermediateField.subset_adjoin _ _ hz)

theorem algebraic (hf : Fixed D) {x : D.C} (h : Germ fun g ↦ operation D g x = x) :
    ∃ c, emb D c = x := by
  obtain ⟨L,hL,he⟩ := h.field
  obtain ⟨a,ha⟩ := hf L x he
  exact ⟨a.val,ha⟩

end Leading

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false

namespace Leading
open Matrix Module
open SinglePlace.Hodge SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
universe u₁
variable {ℓ : ℕ} [Fact ℓ.Prime]
    (D : Cp.{0} ℓ)
    {I : Type u₁} [Fintype I] (n : I → ℕ)
    (R : SinglePlace.Hodge.TateFixed.G ℓ → Matrix I I D.C)
    (d : ℤ)


def last (x : I → D.C) (i : I) : Prop :=
  x i ≠ 0 ∧ ∀ j, x j ≠ 0 → n j ≤ n i

theorem last_exists {x : I → D.C} (h : x ≠ 0) : ∃ i, last D n x i := by
  have hn : (Finset.univ.filter (fun i ↦ x i ≠ 0)).Nonempty := by
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h'
      exact h (funext h')
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image _ n hn
  exact ⟨i,(Finset.mem_filter.mp hi).2,fun j hj ↦ hm j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

variable {D n R d}

theorem lead_row {x : I → D.C} {i : I} (h : last D n x i) {g : G ℓ}
    (ht : ∀ i j, i ≠ j → n j ≤ n i → R g i j = 0) :
    (R g *ᵥ fun j ↦ operation D g (x j)) i = R g i i * operation D g (x i) := by
  rw [Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro j _ he
  by_cases hy : x j = 0
  · rw [hy,map_zero,mul_zero]
  · rw [ht i j he.symm (h.2 j hy),zero_mul]

theorem lead_action {x : I → D.C} {i : I} (ht : triangular D n R)
    (hx : Line D R d x) (h : last D n x i) :
    Germ fun g ↦ R g i i * operation D g (x i) = rational D g (-d) * x i ∧
      (Inertia g → rational D g (n i) * R g i i = 1) := by
  obtain ⟨S,hS⟩ := ht
  obtain ⟨T,hT⟩ := hx
  refine ⟨S ∪ T,fun g hg ↦ ?_⟩
  have u := hS g fun _ hz ↦ hg _ (Finset.mem_union_left _ hz)
  have v := hT g fun _ hz ↦ hg _ (Finset.mem_union_right _ hz)
  exact ⟨(lead_row h (R:=R) (g:=g) u.1).symm.trans (congrFun v i),fun h₀ ↦ u.2 h₀ i⟩

end Leading

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false

namespace Leading
open Matrix Module
open SinglePlace.Hodge SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
universe u₁
variable {ℓ : ℕ} [Fact ℓ.Prime]
    (D : Cp.{0} ℓ)
    {I : Type u₁} [Fintype I] (n : I → ℕ)
    (R : SinglePlace.Hodge.TateFixed.G ℓ → Matrix I I D.C)
    (d : ℤ)


variable {D n R d}
theorem lead_weight (ht : triangular D n R) (hv : Vanishing D)
    {x : I → D.C} (hx : Line D R d x) {i : I} (h : last D n x i) :
    (n i:ℤ) = d := by
  obtain ⟨L,hL,he⟩ := (lead_action ht hx h).field
  by_contra hne
  apply h.1
  apply hv L hL ((n i : ℤ)+ -d) (by omega)
  intro g hg hi
  have hmem := (IntermediateField.mem_fixingSubgroup_iff L g).mpr (fun x hx ↦ hg ⟨x,hx⟩)
  obtain ⟨h₁,h₂⟩ := he g hmem
  change operation D g (x i) = rational D g ((n i : ℤ)+ -d) * x i
  rw [rational_add,mul_assoc,← h₁,← mul_assoc,h₂ hi,one_mul]

theorem lead_ratio (ht : triangular D n R) (hf : Fixed D)
    {x y : I → D.C} (hx : Line D R d x) (hy : Line D R d y) {i : I}
    (h : last D n x i) (h' : last D n y i) :
    ∃ c, emb D c = x i / y i := by
  apply algebraic D hf
  apply (lead_action ht hx h).combine (lead_action ht hy h')
  intro g u v
  rw [map_div₀]
  have hr : R g i i ≠ 0 := by
    intro hz
    exact mul_ne_zero (rational_unit D g (-d)) h'.1 (v.1.symm.trans (by rw [hz,zero_mul]))
  rw [← mul_div_mul_left _ _ hr,u.1,v.1,mul_div_mul_left _ _ (rational_unit D g _)]

end Leading

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false

namespace Leading
open Matrix Module
open SinglePlace.Hodge SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
universe u₁
variable {ℓ : ℕ} [Fact ℓ.Prime]
    (D : Cp.{0} ℓ)
    {I : Type u₁} [Fintype I] (n : I → ℕ)
    (R : SinglePlace.Hodge.TateFixed.G ℓ → Matrix I I D.C)
    (d : ℤ)


variable {D n R d}
theorem Line.correct {x y : I → D.C} (hx : Line D R d x) (hy : Line D R d y)
    (c : A ℓ) : Line D R d (x - emb D c • y) := by
  obtain ⟨S,hS⟩ := hx
  obtain ⟨T,hT⟩ := hy
  refine ⟨insert c (S ∪ T),fun g hg ↦ ?_⟩
  have hc : operation D g (emb D c) = emb D c := (on_base D g c).trans
    (congrArg (emb D) (hg c (Finset.mem_insert_self _ _)))
  have hs := hS g fun _ hz ↦ hg _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz))
  have ht := hT g fun _ hz ↦ hg _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz))
  have hh : (fun i ↦ operation D g ((x - emb D c • y) i)) =
      (fun i ↦ operation D g (x i)) - emb D c • fun i ↦ operation D g (y i) := by
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,hc]
  rw [hh,mulVec_sub,mulVec_smul,hs,ht,smul_sub,smul_comm (emb D c)]

theorem proportional (ht : triangular D n R) (hv : Vanishing D) (hf : Fixed D)
    (hi : Function.Injective n) {x y : I → D.C} (hx : Line D R d x)
    (hy : Line D R d y) (hn : y ≠ 0) :
    ∃ c, x = emb D c • y := by
  by_cases h : x = 0
  · exact ⟨0,by rw [h,map_zero,zero_smul]⟩
  obtain ⟨i,hy'⟩ := last_exists D n hn
  have same {z : I → D.C} (hz : Line D R d z) (hne : z ≠ 0) : last D n z i := by
    obtain ⟨j,hj⟩ := last_exists D n hne
    have h₁ := (lead_weight ht hv hz hj).trans (lead_weight ht hv hy hy').symm
    have hji : j = i := hi (by exact_mod_cast h₁)
    exact hji ▸ hj
  obtain ⟨c,hc⟩ := lead_ratio ht hf hx hy (same hx h) hy'
  refine ⟨c,sub_eq_zero.mp ?_⟩
  by_contra hne
  exact (same (hx.correct hy c) hne).1 (by
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hc,div_mul_cancel₀ _ hy'.1,sub_self])

end Leading

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.Leading.lead_weight

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.Leading.proportional


