import CoreBatch00425
import Mathlib.Data.Sigma.Order
import CoreBatch00504
import BUFM.UnipotentExhaustion
import CoreBatch00248
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Covering
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.FiniteStability


-- SortedRefinement
section



/-! # A sorted refinement even for unsorted labels within each row -/

noncomputable section
namespace BUFM.Jacquet.Parabolic.Blocks.Nested
open Matrix Module Control
open scoped Classical TensorProduct Multiplicative
universe u
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {I : Type u} [LinearOrder I] [Fintype I] {J : I → Type u}
    [∀ i, LinearOrder (J i)] [∀ i, Fintype (J i)]
variable {ι : Type u} [LinearOrder ι] [Fintype ι]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    {A : ∀ i, J i → Type u} [∀ i j, LinearOrder (A i j)] [∀ i j, Fintype (A i j)]
    (d : Blocks ι D) (b : ∀ i, Blocks (D i) (A i))
abbrev tail (A : ∀ i, J i → Type u) (t : Σₗ i, J i) := A t.1 t.2

def nestedIndex : ι ≃ (Σ t : (Σₗ i, J i), tail A t) :=
  (d.e.trans (Equiv.sigmaCongrRight fun i ↦ (b i).e)).trans (Equiv.sigmaAssoc A).symm

def ordered : ι ≃o (Σₗ t : (Σₗ i, J i), tail A t) :=
  (Fintype.orderIsoFinOfCardEq ι
    (Fintype.card_congr ((nestedIndex d b).trans toLex))).symm.trans
    (Fintype.orderIsoFinOfCardEq _ rfl)

def refineBlocks : Blocks ι (tail A) where
  e := (ordered d b).toEquiv.trans ofLex
  sorted := by
    intro x y h
    have hc := (ordered d b).monotone h
    rcases Sigma.Lex.le_def.mp hc with hlt|⟨he,_⟩
    · exact hlt.le
    · exact he.le

def restore : Equiv.Perm ι := (refineBlocks d b).e.trans (nestedIndex d b).symm

theorem restore_row (i : I) (j : J i) (x : A i j) :
    restore d b ((refineBlocks d b).row ⟨i,j⟩ x) = d.row i ((b i).row j x) := by
  change (nestedIndex d b).symm
    ((refineBlocks d b).e ((refineBlocks d b).e.symm ⟨⟨i,j⟩,x⟩)) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem row_exists (x : ι) : ∃ (i : I) (j : J i) (u : A i j),
    d.row i ((b i).row j u) = x := by
  obtain ⟨⟨⟨i,j⟩,u⟩,h⟩ := (nestedIndex d b).symm.surjective x
  exact ⟨i,j,u,h⟩

theorem row_exists_inner (i : I) (x : D i) : ∃ (j : J i) (u : A i j), (b i).row j u = x := by
  obtain ⟨⟨j,u⟩,h⟩ := (b i).e.symm.surjective x
  exact ⟨j,u,h⟩

end BUFM.Jacquet.Parabolic.Blocks.Nested
end

end


-- StandardCuts
section




/-! # Maximal ordered block lists with nonzero unipotent coinvariants -/

noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
open scoped Classical TensorProduct Multiplicative
universe u
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
open Blocks Blocks.Nested
variable {ι : Type u} [LinearOrder ι] [Fintype ι] {P : Panel.Place.{u}}

structure Cut (ι : Type u) [LinearOrder ι] where
  I : Type u
  [ord : LinearOrder I]
  [fin : Fintype I]
  D : I → Type u
  [lin : ∀ i, LinearOrder (D i)]
  [finite : ∀ i, Fintype (D i)]
  [pos : ∀ i, Nonempty (D i)]
  d : Blocks ι D

attribute [instance] Cut.ord Cut.fin Cut.lin Cut.finite Cut.pos

namespace Cut

def single (ι : Type u) [LinearOrder ι] [Fintype ι] [Nonempty ι] : Cut ι where
  I := PUnit.{u+1}
  D := fun _ ↦ ι
  d := {
    e := ⟨fun x ↦ ⟨PUnit.unit,x⟩, fun a ↦ a.2, fun _ ↦ rfl, fun ⟨_,_⟩ ↦ rfl⟩
    sorted := fun _ _ _ ↦ le_rfl }

theorem single_radical [Nonempty ι] {g : GL ι P.F}
    (h : g ∈ (single ι).d.unipotentPart P) : g = 1 := by
  have ha := ((single ι).d.entry_rule g).mp h
  apply Units.ext
  ext a b
  change g.val a b = (1 : Matrix ι ι P.F) a b
  rw [Matrix.one_apply]
  by_cases he : a = b
  · subst b; exact (ha.2 a).trans (if_pos rfl).symm
  exact (ha.1 a b le_rfl (Ne.symm he)).trans (if_neg he).symm

def size (C : Cut ι) := Fintype.card C.I

theorem bound (C : Cut ι) : C.size ≤ Fintype.card ι := by
  have hs : Function.Surjective C.d.tag := by
    intro i
    obtain ⟨a⟩ := C.pos i
    exact ⟨C.d.row i a,C.d.tag_row _ _⟩
  exact Fintype.card_le_of_surjective _ hs

variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    {r : GL ι P.F →* End F V}

def survives (P : Panel.Place.{u}) (r : GL ι P.F →* End F V) (C : Cut ι) : Prop :=
  coinvKer r (C.d.unipotentPart P) ≠ ⊤

theorem single_survives [Nonempty ι] [Nontrivial V] (r : GL ι P.F →* End F V) :
    survives P r (single ι) := by
  have he : coinvKer r ((single ι).d.unipotentPart P) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,x,rfl⟩
    change r g.val x - x ∈ (⊥ : Submodule F V)
    rw [single_radical g.prop,map_one,End.one_apply,sub_self]
    exact Submodule.zero_mem _
  intro ht
  rw [ht] at he
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  exact hx ((Submodule.mem_bot F).mp (he (show x ∈ (⊤ : Submodule F V) from trivial)))

theorem longest [Nonempty ι] [Nontrivial V] (r : GL ι P.F →* End F V) :
    ∃ C : Cut ι, survives P r C ∧ ∀ D : Cut ι, survives P r D → D.size ≤ C.size := by
  let Q (n : ℕ) := ∃ D : Cut ι, survives P r D ∧ D.size = n
  obtain ⟨C,hC,he⟩ := Nat.findGreatest_spec (P:=Q) (single ι).bound
    ⟨_,single_survives (P:=P) r,rfl⟩
  exact ⟨C,hC,fun D hD ↦ (Nat.le_findGreatest (P:=Q) D.bound ⟨D,hD,rfl⟩).trans he.ge⟩

end Cut

end BUFM.Jacquet.Parabolic
end

end


-- RefinementEntries
section




/-! # The permutation comparing the refined blocks with the projected blocks -/

noncomputable section
namespace BUFM.Jacquet.Parabolic.Blocks.Nested
open Matrix Module Control
open scoped Classical TensorProduct Multiplicative
universe u
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {I : Type u} [LinearOrder I] [Fintype I] {J : I → Type u}
    [∀ i, LinearOrder (J i)] [∀ i, Fintype (J i)]
variable {ι : Type u} [LinearOrder ι] [Fintype ι]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    {A : ∀ i, J i → Type u} [∀ i j, LinearOrder (A i j)] [∀ i j, Fintype (A i j)]
    (d : Blocks ι D) (b : ∀ i, Blocks (D i) (A i))
    (P : Panel.Place.{u})
def changeMatrix : GL ι P.F := P.mono (Iwahori.Alcove.constant (restore d b))

theorem entries {p q : GL ι P.F} (h : p * changeMatrix d b P = changeMatrix d b P * q)
    (x y : ι) : q.val x y = p.val (restore d b x) (restore d b y) := by
  have he := congrArg (fun z : GL ι P.F ↦ z.val (restore d b x) y) h.symm
  change ((changeMatrix d b P).val * q.val) _ _ =
    (p.val * (changeMatrix d b P).val) _ _ at he
  simp only [Matrix.mul_apply,changeMatrix,Panel.Place.constant_val,Equiv.apply_eq_iff_eq,
    ite_mul,one_mul,zero_mul,mul_ite,mul_one,mul_zero] at he
  simpa using he

theorem aligned {p q : GL ι P.F} (h : p * changeMatrix d b P = changeMatrix d b P * q)
    (i k : I) (j : J i) (l : J k) (x : A i j) (y : A k l) :
    q.val ((refineBlocks d b).row ⟨i,j⟩ x) ((refineBlocks d b).row ⟨k,l⟩ y) =
    p.val (d.row i ((b i).row j x)) (d.row k ((b k).row l y)) := by
  rw [entries d b P h,restore_row,restore_row]

theorem projects {p : d.group P} {q : (refineBlocks d b).group P}
    (s : ∀ i, (b i).group P)
    (h : p.val * changeMatrix d b P = changeMatrix d b P * q.val)
    (hs : ∀ i, d.project P i p = (s i).val) (i : I) (j : J i) :
    (refineBlocks d b).project P ⟨i,j⟩ q = (b i).project P j (s i) := by
  apply Units.ext
  ext x y
  change q.val.val ((refineBlocks d b).row ⟨i,j⟩ x) ((refineBlocks d b).row ⟨i,j⟩ y) =
    (s i).val.val ((b i).row j x) ((b i).row j y)
  rw [aligned d b P h,← hs i]
  rfl

end BUFM.Jacquet.Parabolic.Blocks.Nested
end

end


-- ParabolicRefinement
section


/-! # A fine parabolic is the inverse image of the block parabolics -/

noncomputable section
namespace BUFM.Jacquet.Parabolic.Blocks.Nested
open Matrix Module Control
open scoped Classical TensorProduct Multiplicative
universe u
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {I : Type u} [LinearOrder I] [Fintype I] {J : I → Type u}
    [∀ i, LinearOrder (J i)] [∀ i, Fintype (J i)]
variable {ι : Type u} [LinearOrder ι] [Fintype ι]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    {A : ∀ i, J i → Type u} [∀ i j, LinearOrder (A i j)] [∀ i j, Fintype (A i j)]
    (d : Blocks ι D) (b : ∀ i, Blocks (D i) (A i))
    (P : Panel.Place.{u})
theorem coarse {p : GL ι P.F} (q : (refineBlocks d b).group P)
    (h : p * changeMatrix d b P = changeMatrix d b P * q.val) :
    p ∈ d.group P := by
  intro x y hlt
  obtain ⟨i,j,u,rfl⟩ := row_exists d b x
  obtain ⟨k,l,v,rfl⟩ := row_exists d b y
  rw [d.tag_row,d.tag_row] at hlt
  rw [← aligned d b P h]
  apply q.prop
  rw [tag_row,tag_row]
  exact Sigma.Lex.lt_def.mpr (Or.inl hlt)

theorem inner (p : d.group P) (q : (refineBlocks d b).group P)
    (h : p.val * changeMatrix d b P = changeMatrix d b P * q.val)
    (i : I) : d.project P i p ∈ (b i).group P := by
  intro x y hlt
  obtain ⟨j,u,rfl⟩ := row_exists_inner b i x
  obtain ⟨l,v,rfl⟩ := row_exists_inner b i y
  rw [tag_row,tag_row] at hlt
  change p.val.val (d.row i ((b i).row j u)) (d.row i ((b i).row l v)) = 0
  rw [← aligned d b P h]
  apply q.prop
  rw [tag_row,tag_row]
  exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl,hlt⟩)

theorem fine (p : d.group P) {q : GL ι P.F}
    (h : p.val * changeMatrix d b P = changeMatrix d b P * q)
    (hs : ∀ i, d.project P i p ∈ (b i).group P) :
    q ∈ (refineBlocks d b).group P := by
  intro x y hlt
  obtain ⟨⟨⟨i,j⟩,u⟩,hx⟩ := (refineBlocks d b).e.symm.surjective x
  obtain ⟨⟨⟨k,l⟩,v⟩,hy⟩ := (refineBlocks d b).e.symm.surjective y
  change (refineBlocks d b).row ⟨i,j⟩ u = x at hx
  change (refineBlocks d b).row ⟨k,l⟩ v = y at hy
  subst x
  subst y
  rw [tag_row,tag_row] at hlt
  rw [aligned d b P h]
  rcases Sigma.Lex.lt_def.mp hlt with e|⟨e,he⟩
  · apply p.prop
    rw [tag_row,tag_row]
    exact e
  · change k = i at e
    subst k
    apply hs i
    rw [tag_row,tag_row]
    exact he

theorem towards (q : (refineBlocks d b).group P) :
    ∃ p : d.group P, ∃ s : ∀ i, (b i).group P,
      p.val * changeMatrix d b P = changeMatrix d b P * q.val ∧
      (fun i ↦ d.project P i p) = (fun i ↦ (s i).val) := by
  let a := changeMatrix d b P
  let x := a*q.val*a⁻¹
  have e : x*a = a*q.val := inv_mul_cancel_right _ _
  let p : d.group P := ⟨x,coarse d b P q e⟩
  exact ⟨p,fun i ↦ ⟨d.project P i p,inner d b P p q e i⟩,e,rfl⟩

theorem backwards (p : d.group P) (s : ∀ i, (b i).group P)
    (hs : (fun i ↦ d.project P i p) = (fun i ↦ (s i).val)) :
    ∃ q : (refineBlocks d b).group P,
      p.val * changeMatrix d b P = changeMatrix d b P * q.val := by
  let a := changeMatrix d b P
  let x := a⁻¹*(p.val*a)
  have e : p.val*a = a*x := (mul_inv_cancel_left _ _).symm
  refine ⟨⟨x,fine d b P p e (fun i ↦ ?_)⟩,e⟩
  rw [show d.project P i p = (s i).val from congrFun hs i]
  exact (s i).prop

end BUFM.Jacquet.Parabolic.Blocks.Nested
end

end


-- RefineCut
section



/-! # Strict increase under refinement and the refined unipotent radical -/

noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
open scoped Classical TensorProduct Multiplicative
universe u
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
open Blocks Blocks.Nested
variable {ι : Type u} [LinearOrder ι] [Fintype ι] {P : Panel.Place.{u}}

namespace Cut

theorem inhabited [Nonempty ι] (C : Cut ι) : Nonempty C.I :=
  Nonempty.map C.d.tag inferInstance

def refine (C : Cut ι) (B : ∀ i, Cut (C.D i)) : Cut ι where
  I := Σₗ i, (B i).I
  D := tail (fun i ↦ (B i).D)
  d := refineBlocks C.d (fun i ↦ (B i).d)

theorem larger (C : Cut ι) (B : ∀ i, Cut (C.D i)) (k : C.I)
    (hk : Nontrivial (B k).I) : C.size < (C.refine B).size := by
  let a (i : C.I) := Classical.choice (B i).inhabited
  let f (i : C.I) : (Σₗ j, (B j).I) := ⟨i,a i⟩
  have hi : Function.Injective f := fun i j he ↦ congrArg (fun z ↦ z.1) he
  obtain ⟨x,hx⟩ := exists_ne (a k)
  apply Fintype.card_lt_of_injective_of_not_mem f hi (b:=⟨k,x⟩)
  rintro ⟨i,hi⟩
  have e : i = k := congrArg (fun z : (Σₗ j, (B j).I) ↦ z.1) hi
  subst i
  have he : (⟨k,x⟩ : Σ i, (B i).I) = ⟨k,a k⟩ := hi.symm
  exact hx (eq_of_heq (Sigma.mk.inj he).2)

def perm (C : Cut ι) (B : ∀ i, Cut (C.D i)) (P : Panel.Place.{u}) : GL ι P.F :=
  changeMatrix C.d (fun i ↦ (B i).d) P

theorem moves_radical (C : Cut ι) (B : ∀ i, Cut (C.D i)) (P : Panel.Place.{u})
    (g : (C.refine B).d.unipotentPart P) :
    ∃ p : C.d.group P, p.val * C.perm B P = C.perm B P * g.val ∧
      ∀ i, C.d.project P i p ∈ (B i).d.unipotentPart P := by
  let b := fun i ↦ (B i).d
  let q : (refineBlocks C.d b).group P :=
    ⟨g.val, (C.refine B).d.contained P g.prop⟩
  obtain ⟨p,s,h,hs⟩ := towards C.d b P q
  refine ⟨p,h,fun i ↦ ?_⟩
  have eq : ∀ i, C.d.project P i p = (s i).val := fun i ↦ congrFun hs i
  rw [eq i,(B i).d.mem_unipotentPart]
  refine ⟨(s i).prop,fun j ↦ ?_⟩
  exact (projects C.d b P s h eq i j).symm.trans ((C.refine B).d.identity_blocks g ⟨i,j⟩)

end Cut

end BUFM.Jacquet.Parabolic
end

end


-- HorizontalVector
section



/-! # The horizontal lift of the parameter velocity on the cone -/

noncomputable section
namespace BUFM.Transport
open Set Filter Metric Topology Function
open scoped NNReal Classical
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 430000
namespace Hypersurface
open scoped ComplexConjugate
variable {m : ℕ} {J : Type u} [Fintype J] {x : J → ℂ} {z a : ℂ}

def form (m : ℕ) (z : ℂ) (x : J → ℂ) : ℂ :=
  (∑ i, x i ^ m) - (m:ℂ) * z * ∏ i, x i

def partials (m : ℕ) (z : ℂ) (x : J → ℂ) : J → ℂ :=
  fun i ↦ x i ^ (m-1) - z * ∏ j ∈ Finset.univ.erase i, x j

def square (x : J → ℂ) : ℂ := ∑ i, x i * conj (x i)

theorem square_real (x : J → ℂ) :
    square x = (↑(∑ i, ‖x i‖ ^ 2) : ℂ) := by
  simp [square, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem square_zero : square x = 0 ↔ x = 0 := by
  rw [square_real,Complex.ofReal_eq_zero,Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ sq_nonneg ‖x i‖)]
  simp [funext_iff]

theorem coord_bound (x : J → ℂ) (i : J) : ‖x i‖ ^ 2 ≤ (square x).re := by
  rw [square_real,Complex.ofReal_re]
  exact Finset.single_le_sum (f:=fun j ↦ ‖x j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)

variable [NeZero m]

theorem euler_coordinate (m : ℕ) [NeZero m] (z : ℂ) (x : J → ℂ) (i : J) :
    x i * partials m z x i = x i ^ m - z * ∏ j, x j := by
  unfold partials
  have he : x i * x i ^ (m-1) = x i ^ m := by
    rw [←pow_succ',Nat.sub_add_cancel (NeZero.pos m)]
  rw [mul_sub,he,mul_left_comm (x i) z,Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

theorem euler (hc : Fintype.card J = m) (z : ℂ) (x : J → ℂ) :
    (∑ i, x i * partials m z x i) = form m z x := by
  simp only [euler_coordinate,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    hc,nsmul_eq_mul,form,mul_assoc]

theorem regular (hc : Fintype.card J = m) (hz : z ^ m ≠ 1) (hx : x ≠ 0) :
    partials m z x ≠ 0 := by
  intro h
  have hi (i : J) : x i ^ m = z * ∏ j, x j := by
    apply sub_eq_zero.mp
    rw [← euler_coordinate,h,Pi.zero_apply,mul_zero]
  have hn : (∏ j, x j) ≠ 0 := by
    intro he
    apply hx
    funext i
    change x i = 0
    by_contra hne
    apply pow_ne_zero m hne
    rw [hi,he,mul_zero]
  have ht : (∏ j, x j) ^ m = z ^ m * (∏ j, x j) ^ m := by
    calc
      _ = ∏ j, x j ^ m := (Finset.prod_pow _ _ _).symm
      _ = ∏ _ : J, z * ∏ j, x j := Finset.prod_congr rfl (fun j _ ↦ hi j)
      _ = _ := by rw [Finset.prod_const,Finset.card_univ,hc,mul_pow]
  exact hz (mul_right_cancel₀ (pow_ne_zero m hn) (ht.symm.trans (one_mul _).symm))

def velocity (m : ℕ) (a z : ℂ) (x : J → ℂ) : J → ℂ :=
  fun i ↦ (a * (∏ j, x j) / square (partials m z x)) * conj (partials m z x i)

theorem projects (hc : Fintype.card J = m) (hz : z ^ m ≠ 1) (hx : x ≠ 0) (a : ℂ) :
    (∑ i, partials m z x i * velocity m a z x i) = a * ∏ j, x j := by
  let k := a * (∏ j, x j) / square (partials m z x)
  have he (i : J) : partials m z x i * velocity m a z x i =
      k * (partials m z x i * conj (partials m z x i)) := mul_left_comm _ _ _
  simp_rw [he]
  rw [← Finset.mul_sum]
  exact div_mul_cancel₀ _ (mt square_zero.mp (regular hc hz hx))

theorem projects_all (hc : Fintype.card J = m) (hz : z ^ m ≠ 1) (x : J → ℂ) (a : ℂ) :
    (∑ i, partials m z x i * velocity m a z x i) = a * ∏ j, x j := by
  by_cases hx : x = 0
  · subst x
    haveI : Nonempty J := Fintype.card_pos_iff.mp (hc.symm ▸ NeZero.pos m)
    simp [velocity]
  exact projects hc hz hx a

theorem perpendicular (hc : Fintype.card J = m) (h : form m z x = 0) (a : ℂ) :
    (∑ i, conj (x i) * velocity m a z x i) = 0 := by
  let k := a * (∏ j, x j) / square (partials m z x)
  have he (i : J) : conj (x i) * velocity m a z x i = k * conj (x i * partials m z x i) := by
    rw [map_mul]
    exact mul_left_comm _ _ _
  simp_rw [he]
  rw [← Finset.mul_sum,← map_sum,euler hc,h,map_zero,mul_zero]

end Hypersurface

end BUFM.Transport
end

end


-- IntegralGauge
section


/-! # Growth control through monic equations -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000

structure Gauge (X : Type u) where
  w : X → ℝ
  one : ∀ x, 1 ≤ w x

namespace Gauge
variable {X : Type u} {Y : Type v} (H : Gauge X)

def controls (f : X → ℂ) : Prop :=
  ∃ n : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖f x‖ ≤ A * H.w x ^ n

theorem pos (x : X) : 0 < H.w x := zero_lt_one.trans_le (H.one x)

theorem below {f : X → ℂ} (h : ∀ x, ‖f x‖ ≤ H.w x) : H.controls f :=
  ⟨1,1,zero_le_one,fun x ↦ by rw [pow_one,one_mul];exact h x⟩

theorem const (c : ℂ) : H.controls fun _ ↦ c :=
  ⟨0,‖c‖,norm_nonneg _,fun x ↦ by rw [pow_zero,mul_one]⟩

variable {H} {f g : X → ℂ}

theorem controls.widen (h : H.controls f) (hg : ∀ x, ‖g x‖ ≤ ‖f x‖) : H.controls g := by
  obtain ⟨n,C,hC,k⟩ := h
  exact ⟨n,C,hC,fun x ↦ (hg x).trans (k x)⟩

theorem controls.sum_bound (h : H.controls f) (k : H.controls g) :
    ∃ n : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖f x‖ + ‖g x‖ ≤ A * H.w x ^ n := by
  obtain ⟨m,B,hB,q⟩ := h
  obtain ⟨n,C,hC,r⟩ := k
  refine ⟨m+n,B+C,add_nonneg hB hC,fun x ↦ ?_⟩
  rw [add_mul]
  exact add_le_add ((q x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (H.one _) (Nat.le_add_right _ _)) hB))
    ((r x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (H.one _) (Nat.le_add_left _ _)) hC))

theorem controls.add (h : H.controls f) (k : H.controls g) :
    H.controls (fun x ↦ f x + g x) := by
  obtain ⟨n,A,hA,r⟩ := h.sum_bound k
  exact ⟨n,A,hA,fun x ↦ (norm_add_le _ _).trans (r x)⟩

theorem controls.mul (h : H.controls f) (k : H.controls g) :
    H.controls (fun x ↦ f x * g x) := by
  obtain ⟨m,B,hB,q⟩ := h
  obtain ⟨n,C,hC,r⟩ := k
  refine ⟨m+n,B*C,mul_nonneg hB hC,fun x ↦ ?_⟩
  rw [norm_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (q x) (r x) (norm_nonneg _) ((norm_nonneg _).trans (q x))

theorem controls.pow (h : H.controls f) (n : ℕ) :
    H.controls (fun x ↦ f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using H.const 1
  | succ m ih => simpa only [pow_succ] using ih.mul h

theorem sum_norm (H : Gauge X) {ι : Type v} (s : Finset ι) (f : ι → X → ℂ)
    (h : ∀ i, H.controls (f i)) :
    ∃ n : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ∑ i ∈ s, ‖f i x‖ ≤ A * H.w x ^ n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,le_rfl,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨n,A,hA,k⟩ := ih
    have t : H.controls fun x ↦ ((∑ i ∈ s, ‖f i x‖ : ℝ) : ℂ) := by
      refine ⟨n,A,hA,fun x ↦ ?_⟩
      rw [Complex.norm_real,Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]
        <;> apply k
    obtain ⟨m,B,hB,q⟩ := (h a).sum_bound t
    refine ⟨m,B,hB,fun x ↦ ?_⟩
    rw [Finset.sum_insert ha]
    simpa only [Complex.norm_real,Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]
      using q x
end Gauge

end BUFM.OpenLine
end

end


-- MonicGauge
section


/-! # An integral coordinate has polynomial growth in the same gauge -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

namespace Gauge

theorem rootBound {b : ℂ} (n : ℕ) (a : ℕ → ℂ)
    (h : (∑ i ∈ Finset.range n, a i * b ^ i) + b ^ n = 0) :
    ‖b‖ ≤ 1 + ∑ i ∈ Finset.range n, ‖a i‖ := by
  by_cases hb : ‖b‖ ≤ 1
  · exact hb.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have h₁ := le_of_not_ge hb
  have hp := zero_lt_one.trans_le h₁
  have hv : ‖b‖ ^ n = ‖∑ i ∈ Finset.range n, a i * b ^ i‖ := by
    rw [eq_neg_of_add_eq_zero_left h,norm_neg,norm_pow]
  refine le_add_of_nonneg_of_le zero_le_one ((mul_le_mul_iff_of_pos_right (pow_pos hp n)).mp ?_)
  calc
    ‖b‖ * ‖b‖ ^ n ≤ ‖b‖ * ∑ i ∈ Finset.range n, ‖a i * b ^ i‖ := by
      rw [hv]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hp.le
    _ ≤ _ := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul,norm_pow,←mul_assoc,mul_comm ‖b‖,mul_assoc,←pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁
        (Finset.mem_range.mp hi)) (norm_nonneg _)

variable {X : Type w} (H : Gauge X) (f : X → A →+* ℂ)

theorem integral (hf : ∀ r : R, H.controls fun x ↦ f x (algebraMap R A r))
    (a : A) (ha : IsIntegral R a) : H.controls fun x ↦ f x a := by
  obtain ⟨P,hP,he⟩ := ha
  obtain ⟨n,C,hC,hg⟩ := H.sum_norm (Finset.range P.natDegree)
    (fun i x ↦ f x (algebraMap R A (P.coeff i))) (fun i ↦ hf _)
  refine ⟨n,1+C,add_nonneg zero_le_one hC,fun x ↦ ?_⟩
  change aeval a P = 0 at he
  have Hx := congrArg (f x) he
  rw [aeval_eq_sum_range,Finset.sum_range_succ,show P.coeff P.natDegree = 1 from hP,one_smul,
    map_add,map_sum,map_pow,map_zero] at Hx
  simp only [Algebra.smul_def,map_mul,map_pow] at Hx
  refine (rootBound P.natDegree (fun i ↦ f x (algebraMap R A (P.coeff i))) Hx).trans ?_
  rw [add_mul,one_mul]
  exact add_le_add (one_le_pow₀ (H.one _)) (hg x)

end Gauge

end BUFM.OpenLine
end

end


-- ProperSheets
section



/-! # Recognizing a cover of constant degree -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter 
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} {b : Y}

abbrev Over (p : X → Y) (b : Y) := ↥(p ⁻¹' {b})

structure ProperSheets (p : X → Y) : Prop where
  continuous : Continuous p
  closed : IsClosedMap p
  injective : ∀ x, ∃ U ∈ 𝓝 x, InjOn p U
  finite : ∀ b, Finite (Over p b)
  cardinal : ∀ a b, Nat.card (Over p a) = Nat.card (Over p b)

structure Windows (p : X → Y) (b : Y) where
  U : Over p b → Set X
  face : ∀ x, x.val ∈ U x
  opens : ∀ x, IsOpen (U x)
  separate : ∀ x y, x ≠ y → Disjoint (U x) (U y)
  simple : ∀ x, InjOn p (U x)

theorem ProperSheets.windows [T2Space X] (h : ProperSheets p) (b : Y) :
    Nonempty (Windows p b) := by
  have hf : (p ⁻¹' {b}).Finite := h.finite b
  obtain ⟨U,hU,hP⟩ := hf.t2_separation
  have hh (x : X) : ∃ V : Set X, x ∈ V ∧ IsOpen V ∧ InjOn p V := by
    obtain ⟨W,hW,hp⟩ := h.injective x
    obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp hW
    exact ⟨V,hx,ho,hp.mono hV⟩
  choose V hV ho hp using hh
  exact ⟨fun x ↦ U x.val ∩ V x.val,fun x ↦ ⟨(hU _).1,hV _⟩,
    fun x ↦ (hU _).2.inter (ho _),
    fun x y he ↦ (hP x.property y.property (mt Subtype.ext he)).mono
      inter_subset_left inter_subset_left,fun x ↦ (hp _).mono inter_subset_right⟩

namespace Windows
variable (D : Windows p b) (h : ProperSheets p)

def domain := (p '' (⋃ i, D.U i)ᶜ)ᶜ

theorem around : b ∈ D.domain := by
  rintro ⟨x,hx,e⟩
  exact hx (mem_iUnion.mpr ⟨⟨x,e⟩,D.face _⟩)

include h in
theorem open_domain : IsOpen D.domain :=
  (h.closed _ (isOpen_iUnion D.opens).isClosed_compl).isOpen_compl

theorem hit (x : X) (hx : p x ∈ D.domain) : ∃ i, x ∈ D.U i := by
  apply mem_iUnion.mp
  by_contra hn
  exact hx ⟨x,hn,rfl⟩

def number (x : X) : Over p b :=
  if hx : p x ∈ D.domain then (D.hit x hx).choose
  else (Classical.choice (show Nonempty (Over p b) from by
    haveI := h.finite (p x)
    haveI : Nonempty (Over p (p x)) := ⟨⟨x,rfl⟩⟩
    exact (Nat.card_pos_iff.mp (by rw [← h.cardinal (p x) b];exact Nat.card_pos)).1))

theorem into {x : X} (hx : p x ∈ D.domain) : x ∈ D.U (D.number h x) := by
  rw [number,dif_pos hx]
  exact (D.hit x hx).choose_spec

theorem index {x : X} (hx : p x ∈ D.domain) {i} (hi : x ∈ D.U i) : D.number h x = i := by
  by_contra hn
  exact disjoint_left.mp (D.separate _ _ hn) (D.into h hx) hi

theorem unique {x y : X} (hx : p x ∈ D.domain) (he : p x = p y)
    (hi : D.number h x = D.number h y) : x = y := by
  have hm := D.into h hx
  rw [hi] at hm
  exact D.simple _ hm (D.into h (he ▸ hx)) he

def bij {z : Y} (hz : z ∈ D.domain) : Over p z ≃ Over p b :=
  Equiv.ofBijective (fun x ↦ D.number h x.val) (by
    haveI := h.finite b
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_,h.cardinal z b⟩
    rintro ⟨x,(h₁ : p x = z)⟩ ⟨y,(h₂ : p y = z)⟩ e
    exact Subtype.ext (D.unique h (h₁.symm ▸ hz) (h₁.trans h₂.symm) e))

def branch (i : Over p b) (z : Y) : X :=
  if hz : z ∈ D.domain then ((D.bij h hz).symm i).val else i.val

theorem right (i : Over p b) {z : Y} (hz : z ∈ D.domain) :
    p (D.branch h i z) = z ∧ D.number h (D.branch h i z) = i := by
  rw [branch,dif_pos hz]
  exact ⟨((D.bij h hz).symm i).property,(D.bij h hz).apply_symm_apply i⟩

theorem left {x : X} (hx : p x ∈ D.domain) :
    D.branch h (D.number h x) (p x) = x :=
  D.unique h ((D.right h _ hx).1.symm ▸ hx) (D.right h _ hx).1 (D.right h _ hx).2
end Windows

end BUFM.OpenLine
end

end


-- SheetBundle
section


/-! # Local analytic branches as the inverse of a trivialization -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter 
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} {b : Y}

namespace Windows
variable (D : Windows p b) (h : ProperSheets p)

theorem label {x : X} (hx : p x ∈ D.domain) :
    ContinuousAt (D.number h) x := by
  apply continuousAt_const.congr
  filter_upwards [(D.open_domain h).preimage h.continuous |>.mem_nhds hx,
    (D.opens _).mem_nhds (D.into h hx)] with y hy h₁
  exact (D.index h hy h₁).symm

theorem continuous (i : Over p b) {z : Y} (hz : z ∈ D.domain) :
    ContinuousAt (D.branch h i) z := by
  refine tendsto_def.mpr fun S hS ↦ ?_
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp hS
  let T := V ∪ ⋃ j, ⋃ (_ : j ≠ i), D.U j
  have hT : IsOpen T := ho.union (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ D.opens j)
  have hnot : z ∉ p '' Tᶜ := by
    rintro ⟨x,hc,rfl⟩
    apply hc
    by_cases he : D.number h x = i
    · rw [←he,D.left h hz] at hx
      exact Or.inl hx
    exact Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨he,D.into h hz⟩⟩)
  filter_upwards [(D.open_domain h).mem_nhds hz,
    (h.closed _ hT.isClosed_compl).isOpen_compl.mem_nhds hnot] with w hw hs
  have ht : D.branch h i w ∈ T := by
    by_contra hn
    exact hs ⟨_,hn,(D.right h i hw).1⟩
  rcases ht with ht|ht
  · exact hV ht
  obtain ⟨j,hj⟩ := mem_iUnion.mp ht
  obtain ⟨hne,hu⟩ := mem_iUnion.mp hj
  exact (hne ((D.index h ((D.right h i hw).1.symm ▸ hw) hu).symm.trans (D.right h i hw).2)).elim

def bundle [T2Space X] [Finite (Over p b)] : Trivialization (Over p b) p where
  toFun x := (p x,D.number h x)
  invFun z := D.branch h z.2 z.1
  source := p ⁻¹' D.domain
  target := D.domain ×ˢ univ
  map_source' _ hx := ⟨hx,mem_univ _⟩
  map_target' z hz := by
    change p (D.branch h z.2 z.1) ∈ D.domain
    rw [(D.right h z.2 hz.1).1]
    exact hz.1
  left_inv' _ hx := D.left h hx
  right_inv' z hz := Prod.ext (D.right h z.2 hz.1).1 (D.right h z.2 hz.1).2
  open_source := (D.open_domain h).preimage h.continuous
  open_target := (D.open_domain h).prod isOpen_univ
  continuousOn_toFun x hx := ContinuousAt.continuousWithinAt
    (h.continuous.continuousAt.prodMk_nhds (D.label h hx))
  continuousOn_invFun z hz := by
    haveI : DiscreteTopology (Over p b) := inferInstance
    apply ContinuousAt.continuousWithinAt
    apply ((D.continuous h z.2 hz.1).comp continuousAt_fst).congr
    have ht : Prod.snd ⁻¹' {z.2} ∈ 𝓝 z := continuous_snd.continuousAt (mem_nhds_discrete.mpr rfl)
    filter_upwards [ht]
      with w hw
    change w.2 = z.2 at hw
    exact congrArg (fun i ↦ D.branch h i w.1) hw.symm
  baseSet := D.domain
  open_baseSet := D.open_domain h
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

end Windows

theorem ProperSheets.cover [T2Space X] (h : ProperSheets p) : IsCoveringMap p := by
  intro b
  haveI := h.finite b
  let D := (h.windows b).some
  exact ⟨inferInstance,D.bundle h,D.around⟩

end BUFM.OpenLine
end

end


-- EntirePolynomial
section




/-! # Polynomial growth and the degree of an entire function -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000

def height (z : ℂ) := max 1 ‖z‖

theorem h_one (z : ℂ) : 1 ≤ height z := le_max_left _ _
theorem h_norm (z : ℂ) : ‖z‖ ≤ height z := le_max_right _ _
theorem h_nonneg (z : ℂ) : 0 ≤ height z := zero_le_one.trans (h_one _)

theorem slope_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {n : ℕ} {C : ℝ}
    (hg : ∀ z, ‖f z‖ ≤ C * height z ^ (n+1)) :
    ∃ B : ℝ, ∀ z, ‖dslope f 0 z‖ ≤ B * height z ^ n := by
  have ht : Differentiable ℂ (dslope f 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn)
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image ht.continuous.norm.continuousOn
  refine ⟨max A (C + ‖f 0‖),fun z ↦ ?_⟩
  by_cases hz : ‖z‖ ≤ 1
  · simpa [height,max_eq_left hz] using
      (show ‖dslope f 0 z‖ ≤ max A (C+‖f 0‖) from
        le_trans (hA ⟨z,Metric.mem_closedBall.mpr (by simpa),rfl⟩) (le_max_left _ _))
  have h₁ := le_of_not_ge hz
  have hp : 0 < ‖z‖ := zero_lt_one.trans_le h₁
  have hn := hg z
  rw [height,max_eq_right h₁] at hn
  rw [dslope_of_ne _ (norm_pos_iff.mp hp),slope_def_field,sub_zero,norm_div,
    div_le_iff₀ hp,mul_assoc,height,max_eq_right h₁,←pow_succ]
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ C * ‖z‖ ^ (n+1) + ‖f 0‖ * ‖z‖ ^ (n+1) :=
      add_le_add hn (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ h₁))
    _ = (C + ‖f 0‖) * ‖z‖ ^ (n+1) := (add_mul _ _ _).symm
    _ ≤ max A (C+‖f 0‖) * ‖z‖ ^ (n+1) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem polynomial_of_growth (n : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {B : ℝ} (hg : ∀ z, ‖f z‖ ≤ B * height z ^ n) :
    ∃ P : ℂ[X], ∀ z, P.eval z = f z := by
  induction n generalizing f B with
  | zero =>
    have hb : Bornology.IsBounded (range f) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨B,?_⟩
      rintro _ ⟨z,rfl⟩
      simpa only [pow_zero,mul_one] using hg z
    exact ⟨C (f 0),fun z ↦ eval_C.trans (hf.apply_eq_apply_of_bounded hb 0 z)⟩
  | succ n ih =>
    have ht : Differentiable ℂ (dslope f 0) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn)
    obtain ⟨A,hA⟩ := slope_bound hf hg
    obtain ⟨P,hP⟩ := ih ht hA
    refine ⟨C (f 0) + X * P,fun z ↦ ?_⟩
    rw [eval_add,eval_C,eval_mul,eval_X,hP]
    by_cases hz : z = 0
    · rw [hz,zero_mul,add_zero]
    rw [dslope_of_ne _ hz,slope_def_field,sub_zero,mul_div_cancel₀ _ hz]
    abel

end BUFM.OpenLine
end

end


-- LineWeight
section



/-! # A uniform gauge for the affine line with roots of unity removed -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000

def divisor (m : ℕ) (z : ℂ) := z ^ m - 1
def weight (m : ℕ) (z : ℂ) : ℝ := max (height z) ‖(divisor m z)⁻¹‖

variable {m : ℕ} {z : ℂ}

theorem h_cont : Continuous height := continuous_const.max continuous_id.norm

theorem d_cont (m : ℕ) : Continuous (divisor m) :=
  (continuous_id.pow _).sub continuous_const

theorem w_cont (h : divisor m z ≠ 0) : ContinuousAt (weight m) z :=
  h_cont.continuousAt.max (((d_cont m).continuousAt.inv₀ h).norm)

def Gauge.line {X : Type*} (m : ℕ) (p : X → ℂ) : Gauge X where
  w x := weight m (p x)
  one _ := (h_one _).trans (le_max_left _ _)

theorem d_bound (m : ℕ) (z : ℂ) : ‖divisor m z‖ ≤ 2 * height z ^ m := by
  unfold divisor
  apply (norm_sub_le _ _).trans
  rw [norm_pow,norm_one,two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg z) (h_norm _) m) (one_le_pow₀ (h_one _))

theorem w_cancel (m : ℕ) (z : ℂ) :
    ‖divisor m z‖ * weight m z ≤ 2 * height z ^ (m+1) := by
  unfold weight
  rw [mul_max_of_nonneg _ _ (norm_nonneg _)]
  refine max_le ?_ ?_
  · rw [pow_succ,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (d_bound _ _) (h_nonneg _)
  rw [←norm_mul]
  by_cases h : divisor m z = 0
  · rw [h,zero_mul,norm_zero]
    exact mul_nonneg (by norm_num) (pow_nonneg (h_nonneg _) _)
  rw [mul_inv_cancel₀ h,norm_one]
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (h_one _))

theorem scaled_bound {n : ℕ} {A : ℝ} {f : ℂ → ℂ} (hA : 0 ≤ A)
    (h : ∀ z, divisor m z ≠ 0 → ‖f z‖ ≤ A * weight m z ^ n) (z : ℂ) :
    ‖divisor m z ^ (n+1) * f z‖ ≤ ‖divisor m z‖ *
      (A * (2 * height z ^ (m+1)) ^ n) := by
  by_cases hd : divisor m z = 0
  · simp [hd]
  rw [norm_mul,norm_pow,pow_succ',mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc
    _ ≤ ‖divisor m z‖ ^ n * (A * weight m z ^ n) :=
      mul_le_mul_of_nonneg_left (h z hd) (by positivity)
    _ = A * (‖divisor m z‖ * weight m z) ^ n := by rw [mul_pow,mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (norm_nonneg _) ((h_nonneg _).trans (le_max_left _ _))) (w_cancel m z) n) hA

end BUFM.OpenLine
end

end


-- AnalyticRational
section


/-! # Holomorphic functions of controlled growth on a punctured affine line -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000

variable {m : ℕ} {f : ℂ → ℂ} {z : ℂ}

theorem diff_times_zero (P g : ℂ → ℂ) (hp : DifferentiableAt ℂ P z) (hz : P z = 0)
    (hg : Tendsto g (𝓝 z) (𝓝 0)) : DifferentiableAt ℂ (fun w ↦ P w * g w) z := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp hp.hasDerivAt).mul
    (hg.mono_left (nhdsWithin_le_nhds (s:={z}ᶜ)))
  refine (show HasDerivAt (fun w ↦ P w * g w) (deriv P z * 0) z from ?_).differentiableAt
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine Tendsto.congr' (Eventually.of_forall fun w ↦ ?_) ht
  simp [slope_def_field,hz,div_mul_eq_mul_div]

theorem clears {n : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ z, divisor m z ≠ 0 → ‖f z‖ ≤ A * weight m z ^ n)
    (hd : ∀ z, divisor m z ≠ 0 → DifferentiableAt ℂ f z) :
    Differentiable ℂ (fun z ↦ divisor m z * (divisor m z ^ (n+1) * f z)) := by
  have hp : Differentiable ℂ (divisor m) :=
    (differentiable_id.pow _).sub (differentiable_const _)
  intro z
  by_cases hz : divisor m z = 0
  · apply diff_times_zero (divisor m) (fun w ↦ divisor m w ^ (n+1) * f w) (hp z) hz
    have hc : Continuous (fun w ↦ ‖divisor m w‖ * (A * (2 * height w ^ (m+1)) ^ n)) :=
      (d_cont m).norm.mul (continuous_const.mul ((continuous_const.mul (h_cont.pow _)).pow _))
    apply squeeze_zero_norm (scaled_bound hA hg)
    simpa only [hz,norm_zero,zero_mul] using (hc.tendsto z)
  exact (hp z).mul (((hp z).pow _).mul (hd z hz))

theorem rational {n : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ z, divisor m z ≠ 0 → ‖f z‖ ≤ A * weight m z ^ n)
    (hd : ∀ z, divisor m z ≠ 0 → DifferentiableAt ℂ f z) :
    ∃ P : ℂ[X], ∀ z, divisor m z ≠ 0 → f z = P.eval z * (divisor m z)⁻¹ ^ (n+2) := by
  let g := fun z ↦ divisor m z * (divisor m z ^ (n+1) * f z)
  have hb (z : ℂ) : ‖g z‖ ≤ 2 * (2 * (A * 2^n)) * height z ^ (m+(m+(m+1)*n)) := by
    have hn := h_nonneg z
    unfold g
    rw [norm_mul]
    calc
      _ ≤ (2 * height z ^ m) * (‖divisor m z‖ * (A * (2 * height z ^ (m+1)) ^ n)) :=
        mul_le_mul (d_bound m z) (scaled_bound hA hg z) (norm_nonneg _) (by positivity)
      _ ≤ (2 * height z ^ m) * ((2 * height z ^ m) * (A * (2 * height z ^ (m+1)) ^ n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (d_bound _ _) (by positivity))
          (by positivity)
      _ = _ := by rw [pow_add _ m (m+(m+1)*n),pow_add _ m ((m+1)*n),pow_mul _ (m+1) n,mul_pow];ring
  obtain ⟨P,hP⟩ := polynomial_of_growth _ (clears hA hg hd) hb
  refine ⟨P,fun z hz ↦ ?_⟩
  rw [hP,←mul_assoc,←pow_succ',mul_comm (_ ^ _) (f z),mul_assoc,←mul_pow,
    mul_inv_cancel₀ hz,one_pow,mul_one]

end BUFM.OpenLine
end

end


-- Puncture
section




/-! # The coordinate ring of the punctured line -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000
variable {K R A : Type u} [Field K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K[X] R] [IsScalarTower K K[X] R]
    [Algebra R A] [Algebra K A] [IsScalarTower K R A]
    {m : ℕ} [IsLocalization.Away ((X : K[X]) ^ m - 1) R]
namespace Param

abbrev t (K R A : Type u) [Field K] [CommRing R] [CommRing A]
    [Algebra K[X] R] [Algebra R A] : A := algebraMap R A (algebraMap K[X] R X)

include m in
theorem agree {B : Type v} [CommRing B] (f g : A →+* B)
    (hc : ∀ c : K, f (algebraMap K A c) = g (algebraMap K A c))
    (ht : f (t K R A) = g (t K R A)) (r : R) :
    f (algebraMap R A r) = g (algebraMap R A r) := by
  have e : f.comp (algebraMap R A) = g.comp (algebraMap R A) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers ((X : K[X]) ^ m - 1))
    apply Polynomial.ringHom_ext
    · intro a
      have h : algebraMap K[X] R (C a) = algebraMap K R a :=
        (IsScalarTower.algebraMap_apply K K[X] R a).symm
      simp only [RingHom.comp_apply,h,← IsScalarTower.algebraMap_apply K R A]
      exact hc a
    exact ht
  exact DFunLike.congr_fun e r

theorem unit (K R A : Type u) [Field K] [CommRing R] [CommRing A]
    [Algebra K[X] R] [Algebra R A] (m : ℕ)
    [IsLocalization.Away ((X : K[X]) ^ m - 1) R] :
    IsUnit (t K R A ^ m - 1) := by
  have h : IsUnit (algebraMap K[X] R (X ^ m - 1)) :=
    IsLocalization.Away.algebraMap_isUnit _
  simpa only [map_sub,map_one,map_pow] using h.map (algebraMap R A)

variable [Algebra K ℂ] {Y : Type v}

theorem inv (K R A : Type u) [Field K] [CommRing R] [CommRing A]
    [Algebra K[X] R] [Algebra R A] (m : ℕ)
    [IsLocalization.Away ((X : K[X]) ^ m - 1) R] :
    ∃ a : A, ∀ f : A →+* ℂ, f a = (divisor m (f (t K R A)))⁻¹ := by
  obtain ⟨a,ha⟩ := (unit K R A m).exists_right_inv
  refine ⟨a,fun f ↦ ?_⟩
  have hh := congrArg f ha
  rw [map_mul,map_sub,map_pow,map_one] at hh
  exact (inv_eq_of_mul_eq_one_right hh).symm

omit [IsLocalization.Away ((X : K[X]) ^ m - 1) R] in
theorem pol (f : Y → A →ₐ[K] ℂ) (H : Gauge Y)
    (ht : H.controls (fun y ↦ f y (t K R A))) (a : K[X]) :
    H.controls (fun y ↦ f y (algebraMap R A (algebraMap K[X] R a))) := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simpa only [map_add] using ha.add hb
  | monomial n c =>
    have h : algebraMap K[X] R (C c) = algebraMap K R c :=
      (IsScalarTower.algebraMap_apply K K[X] R c).symm
    rw [←C_mul_X_pow_eq_monomial]
    simp only [map_mul,map_pow,h,←IsScalarTower.algebraMap_apply K R A,AlgHom.commutes]
    exact (H.const _).mul (ht.pow n)

theorem control (f : Y → A →ₐ[K] ℂ) (p : Y → ℂ)
    (ht : ∀ y, f y (t K R A) = p y) (r : R) :
    (Gauge.line m p).controls (fun y ↦ f y (algebraMap R A r)) := by
  obtain ⟨k,a,ha⟩ := IsLocalization.Away.surj ((X : K[X]) ^ m - 1) r
  let H := Gauge.line m p
  have hw : H.controls (fun y ↦ f y (t K R A)) := H.below fun y ↦ by
    rw [ht];exact (h_norm _).trans (le_max_left _ _)
  have hi : H.controls (fun y ↦ (divisor m (p y))⁻¹) := H.below fun _ ↦ le_max_right _ _
  apply ((pol f H hw a).mul (hi.pow k)).widen
  intro y
  have hn : divisor m (p y) ≠ 0 := by
    have h := ((unit K R A m).map (f y)).ne_zero
    simpa only [divisor,←ht,map_pow,map_sub,map_one] using h
  have eq := congrArg (fun z ↦ f y (algebraMap R A z)) ha
  simp only [map_mul,map_sub,map_pow,map_one,t] at eq
  rw [←eq,←ht y]
  unfold divisor
  rw [mul_assoc,←mul_pow,mul_inv_cancel₀ (by rwa [ht y]),one_pow,mul_one]
end Param

end BUFM.OpenLine
end

end


-- ProperProjection
section


/-! # Closedness of the projection by compact control of every coordinate -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter 
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000

variable {X : Type u} [TopologicalSpace X] {A : Type v} {S : Set ℂ} {p : X → S}
    {m : ℕ} {e : X → A → ℂ}

theorem bounded_image (p : X → S) (h : ∀ a, (Gauge.line m (fun x ↦ (p x).val)).controls
    (fun x ↦ e x a)) (B : ℝ) :
    ∃ K : Set (A → ℂ), IsCompact K ∧ ∀ x : X, weight m (p x).val ≤ B → e x ∈ K := by
  choose n C hc hw using h
  refine ⟨Set.pi univ (fun a ↦ Metric.closedBall 0 (C a * B ^ n a)),
    isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _,?_⟩
  intro x hx a _
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (hw a x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((h_nonneg _).trans (le_max_left _ _)) hx _) (hc a))

theorem closed_projection (he : IsClosedMap e) (a : A) (ep : ∀ x, (p x).val = e x a)
    (hs : ∀ z ∈ S, divisor m z ≠ 0)
    (h : ∀ a, (Gauge.line m (fun x ↦ (p x).val)).controls (fun x ↦ e x a)) : IsClosedMap p := by
  intro T ht
  rw [←isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro z hz
  let B := weight m z.val + 1
  obtain ⟨K,hK,hb⟩ := bounded_image p h B
  let U := (fun f : A → ℂ ↦ f a) '' (K ∩ e '' T)
  have hc : IsClosed U := ((hK.inter_right (he T ht)).image (continuous_apply a)).isClosed
  have ha : z.val ∉ U := by
    rintro ⟨f,⟨_,x,hx,rfl⟩,eq⟩
    exact hz ⟨x,hx,Subtype.ext ((ep x).trans eq)⟩
  have hw : ContinuousAt (fun w : S ↦ weight m w.val) z :=
    (w_cont (hs _ z.property)).comp continuous_subtype_val.continuousAt
  filter_upwards [continuous_subtype_val.continuousAt (hc.isOpen_compl.mem_nhds ha),
    hw (gt_mem_nhds (show weight m z.val < B from lt_add_one _))] with w ho hw'
  rintro ⟨x,hx,rfl⟩
  have hle : weight m (p x).val < B := hw'
  exact ho ⟨e x,⟨hb x hle.le,x,hx,rfl⟩,(ep x).symm⟩

end BUFM.OpenLine
end

end


-- PunctureFree
section







/-! # The finite locally free algebra on the punctured affine line -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000
open scoped TensorProduct
theorem from_flat (R A : Type u) [CommRing R] [CommRing A] [IsDomain R] [Algebra R A]
    [Module.Flat R A] : NoZeroSMulDivisors R A := by
  constructor
  intro r a e
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  let f := LinearMap.mul R R r
  have hf : Function.Injective f := fun x y h ↦ mul_left_cancel₀ hr h
  have h : (1 : R) ⊗ₜ[R] a = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M:=A) f hf
    rw [LinearMap.rTensor_tmul,map_zero]
    change (r * 1) ⊗ₜ[R] a = 0
    rw [←smul_eq_mul,TensorProduct.smul_tmul,e,TensorProduct.tmul_zero]
  simpa only [TensorProduct.lid_tmul,one_smul,map_zero] using congrArg (TensorProduct.lid R A) h

theorem localization_pid {R : Type u} [CommRing R] [IsPrincipalIdealRing R]
    (S : Submonoid R) (A : Type v) [CommRing A] [Algebra R A] [IsLocalization S A] :
    IsPrincipalIdealRing A where
  principal I := by
    rw [←IsLocalization.map_comap S A I]
    exact Submodule.IsPrincipal.map_ringHom _ (inferInstanceAs
      (Ideal.comap (algebraMap R A) I).IsPrincipal)

variable {K R A : Type u} [Field K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K[X] R] [IsScalarTower K K[X] R]
    [Algebra R A] [Algebra K A] [IsScalarTower K R A]
    {m : ℕ} [IsLocalization.Away ((X : K[X]) ^ m - 1) R]
namespace Param

include K m in
theorem free [IsDomain R] [Module.Finite R A] [Module.Flat R A] : Module.Free R A := by
  haveI := localization_pid (Submonoid.powers ((X : K[X]) ^ m - 1)) R
  haveI := from_flat R A
  infer_instance

include R m in
theorem of_finite_type [Module.Finite R A] : Algebra.FiniteType K A := by
  haveI : Algebra.FinitePresentation K[X] R :=
    IsLocalization.Away.finitePresentation ((X : K[X]) ^ m - 1)
  haveI : Algebra.FiniteType K R := Algebra.FiniteType.trans (R:=K) (S:=K[X]) (A:=R) inferInstance inferInstance
  exact Algebra.FiniteType.trans (R:=K) (S:=R) (A:=A) inferInstance inferInstance

end Param

end BUFM.OpenLine
end

end
