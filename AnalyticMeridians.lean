import Lean
import Verify
import CoreBatch10924






/-! # Geometric generators from the analytic covering spaces of the punctured plane -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology
universe u
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
namespace Meridians
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

omit [NeZero m] in
theorem constant_fixed (g : Aut (fibre U)) (hg : projection U g = 1)
    (i : E →ₐ[K] AlgebraicClosure K) : g • chart U E i = chart U E i := by
  have h : onField g i = i := by
    ext a
    rw [← projection_on,hg]
    rfl
  rw [← chart_action,h]

omit [NumberField K] [NeZero m] in
theorem pair_action (g : Aut (fibre U))
    (x : (fibre U).obj B) (y : (fibre U).obj D) :
    g • paired x y = paired (g • x) (g • y) := by
  have h₁ : (fibre U).map (first B D) (g • paired x y) = (g • x) :=
    (FunctorToFintypeCat.naturality _ _ g.hom (first B D) (paired x y)).symm.trans
      (congrArg (fun t ↦ g • t) (pair_first x y))
  have h₂ : (fibre U).map (second B D) (g • paired x y) = (g • y) :=
    (FunctorToFintypeCat.naturality _ _ g.hom (second B D) (paired x y)).symm.trans
      (congrArg (fun t ↦ g • t) (pair_second x y))
  apply ULift.ext
  apply Algebra.TensorProduct.ext
  · exact congrArg ULift.down (h₁.trans (pair_first (g • x) (g • y)).symm)
  · exact congrArg ULift.down (h₂.trans (pair_second (g • x) (g • y)).symm)

theorem idempotent_fixed (P : PointedLine K m) (g : P.Γ)
    {B : CoverOn (chosen K m)} (x : (fibre (chosen K m)).obj B)
    (e : B.A) (he : IsIdempotentElem e) :
    (P.identify g • x).down e = x.down e := by
  let z := (P.paths.fromZero B).symm x
  have h := (P.equivalence GenericSets.affine_sites).stable (C:=B) e he z g
  change Equiv.ulift (P.paths.fromZero B
    (pullback (fibre (chosen K m)) P.identify (P.paths.fromZero B) g z)) e =
    Equiv.ulift (P.paths.fromZero B z) e at h
  rw [transform,show P.paths.fromZero B z = x from (P.paths.fromZero B).apply_symm_apply x] at h
  exact h

/-- Idempotents after finite extension of the constants cannot separate
two geometric generic points related by the geometric fundamental group. -/
theorem geometric_fixed (P : PointedLine K m) (g : P.pr.ker)
    {B : CoverOn (chosen K m)} (x : (fibre (chosen K m)).obj B)
    (i : E →ₐ[K] AlgebraicClosure K)
    (e : (productCover B (constant (chosen K m) E)).A) (he : IsIdempotentElem e) :
    (paired (P.identify g.val • x) (chart (chosen K m) E i)).down e =
      (paired x (chart (chosen K m) E i)).down e := by
  have h := idempotent_fixed P g.val (paired x (chart (chosen K m) E i)) e he
  rw [pair_action,constant_fixed (P.identify g.val) g.property i] at h
  exact h

variable {P : PointedLine K m} {I : Type u} {c : I → P.pr.ker}
    {B : CoverOn (chosen K m)}

def SameComponent (x y : (fibre (chosen K m)).obj B) : Prop :=
  ∀ (E : Type u) [Field E] [Algebra K E] [FiniteDimensional K E]
    (i : E →ₐ[K] AlgebraicClosure K) (e : (productCover B (constant (chosen K m) E)).A),
    IsIdempotentElem e →
    (paired y (chart (chosen K m) E i)).down e = (paired x (chart (chosen K m) E i)).down e

def Step (P : PointedLine K m) (c : I → P.pr.ker) (x y : (fibre (chosen K m)).obj B) : Prop :=
  ∃ i, P.identify (c i).val • x = y

def Connects (P : PointedLine K m) (c : I → P.pr.ker) : Prop :=
  ∀ {B : CoverOn (chosen K m)} (x y : (fibre (chosen K m)).obj B),
    SameComponent x y → Relation.EqvGen (Step P c) x y

theorem walk {x y : (fibre (chosen K m)).obj B} (h : Relation.EqvGen (Step P c) x y) :
    ∃ z ∈ Subgroup.closure (Set.range c), P.identify z.val • x = y := by
  induction h with
  | rel x y h =>
    obtain ⟨i,hi⟩ := h
    exact ⟨c i,Subgroup.subset_closure ⟨i,rfl⟩,hi⟩
  | refl x => exact ⟨1,Subgroup.one_mem _,by rw [Subgroup.coe_one,map_one,one_smul]⟩
  | symm x y _ ih =>
    obtain ⟨z,hz,rfl⟩ := ih
    exact ⟨z⁻¹,Subgroup.inv_mem _ hz,by rw [Subgroup.coe_inv,map_inv,inv_smul_smul]⟩
  | trans x y w _ _ ih hj =>
    obtain ⟨z,hz,rfl⟩ := ih
    obtain ⟨a,ha,rfl⟩ := hj
    exact ⟨a*z,Subgroup.mul_mem _ ha hz,by rw [Subgroup.coe_mul,map_mul,mul_smul]⟩

theorem Connects.dense (h : Connects P c) :
    DenseRange (Subgroup.closure (Set.range c)).subtype := by
  let U := chosen K m
  letI := (GenericSets.affine_sites K m).category
  letI : FiberFunctor (fibre U) := (GenericSets.affine_sites K m).geometric
  intro g
  apply mem_closure_iff.mpr
  intro o ho hgo
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp ho
  let q := fun a : Aut (fibre U) ↦ g.val * P.identify.symm a
  have hq : Continuous q := continuous_const.mul P.identify.symm.continuous
  have hone : (1 : Aut (fibre U)) ∈ q ⁻¹' V := by
    change g.val * P.identify.symm 1 ∈ V
    rw [map_one,mul_one]
    exact hgo
  obtain ⟨X,_,hX⟩ := ((nhds_one_has_basis_stabilizers (fibre U)).mem_iff' _).mp
    ((hV.preimage hq).mem_nhds hone)
  have eq := h X.pt (P.identify g.val • X.pt)
    (fun E _ _ _ i e he ↦ geometric_fixed P g X.pt i e he)
  obtain ⟨z,hz,he⟩ := walk eq
  have hv := hX (show (P.identify g.val)⁻¹ * P.identify z.val ∈
      MulAction.stabilizer (Aut (fibre U)) X.pt from by
    rw [MulAction.mem_stabilizer_iff,mul_smul,he,inv_smul_smul])
  change g.val * P.identify.symm ((P.identify g.val)⁻¹ * P.identify z.val) ∈ V at hv
  rw [map_mul,map_inv,P.identify.symm_apply_apply,P.identify.symm_apply_apply,
    mul_inv_cancel_left] at hv
  exact ⟨z,hv,⟨⟨z,hz⟩,rfl⟩⟩

end Meridians
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
open scoped Classical
open Topology Set
universe u v w
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
variable {Y : Type u} [TopologicalSpace Y] {S A B : Set ℂ} {p : Y → S}

structure Patch (S A : Set ℂ) : Prop where
  inside : A ⊆ S
  opened : IsOpen A
  star : ∃ a ∈ A, StarConvex ℝ a A

structure Sheet (p : Y → S) (A : Set ℂ) where
  f : C(A,Y)
  over : ∀ x, (p (f x)).val = x.val

variable (hp : IsCoveringMap p)
theorem Patch.simply (h : Patch S A) : SimplyConnectedSpace A := by
  obtain ⟨c,hc,hA⟩ := h.star
  haveI := hA.contractibleSpace ⟨c,hc⟩
  infer_instance

include hp in
theorem Patch.through (h : Patch S A) {x : Y} (hx : (p x).val ∈ A) :
    ∃ s : Sheet p A, s.f ⟨(p x).val,hx⟩ = x := by
  haveI := h.simply
  haveI := h.opened.locPathConnectedSpace
  let b : C(A,S) := ⟨Set.inclusion h.inside,continuous_inclusion _⟩
  obtain ⟨f,⟨hf,ho⟩,_⟩ := hp.existsUnique_continuousMap_lifts b
    ⟨(p x).val,hx⟩ x (Subtype.ext rfl)
  exact ⟨⟨f,fun a ↦ congrArg Subtype.val (congrFun ho a)⟩,hf⟩

include hp in
theorem Sheet.open_range (hS : IsOpen S) (hA : IsOpen A) (s : Sheet p A) :
    IsOpen (Set.range s.f) := by
  have he : IsLocalHomeomorph ((Subtype.val ∘ p) ∘ s.f) := by
    rw [show (Subtype.val ∘ p) ∘ s.f = (Subtype.val : A → ℂ) from funext s.over]
    exact hA.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  exact (he.of_comp (hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
    hp.isLocalHomeomorph) s.f.continuous).isOpenMap.isOpen_range

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
open scoped Classical
open Topology Set
universe u v w
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
variable {Y : Type u} [TopologicalSpace Y] {S A B : Set ℂ} {p : Y → S}

variable {I : Type v} {X : Type w}

/-- The central chart meets each outer chart on two connected strips. -/
structure Cuts (S : Set ℂ) (I : Type v) where
  central : Set ℂ
  outer : I → Set ℂ
  lower : I → Set ℂ
  upper : I → Set ℂ
  opened : IsOpen S
  main : Patch S central
  side : ∀ i, Patch S (outer i)
  base : (0:ℂ) ∈ central
  cover : ∀ z ∈ S, z ∈ central ∨ ∃ i, z ∈ outer i
  unique : ∀ i j z, z ∈ outer i → z ∈ outer j → i = j
  split : ∀ i, central ∩ outer i = lower i ∪ upper i
  below : ∀ i, IsConnected (lower i)
  above : ∀ i, IsConnected (upper i)

def Meet (s : Sheet p A) (t : Sheet p B) (L : Set ℂ) : Prop :=
  ∃ (a : A) (b : B), a.val ∈ L ∧ s.f a = t.f b

variable (hp : IsCoveringMap p)
include hp in
theorem Sheet.unique (h : Patch S A) (s t : Sheet p A)
    {a b : A} (he : s.f a = t.f b) : s = t := by
  haveI := h.simply
  have he₀ : a = b := Subtype.ext ((s.over a).symm.trans
    ((congrArg (fun q ↦ (p q).val) he).trans (t.over b)))
  subst b
  have hf := hp.eq_of_comp_eq s.f.continuous t.f.continuous
    (funext fun x ↦ Subtype.ext ((s.over x).trans (t.over x).symm)) a he
  have hq := ContinuousMap.coe_injective hf
  cases s; cases t
  cases hq
  rfl

include hp in
theorem Meet.everywhere {L : Set ℂ} {s : Sheet p A} {t : Sheet p B}
    (hL : IsPreconnected L) (hs : L ⊆ A ∩ B) (h : Meet s t L) (z : L) :
    s.f ⟨z.val,(hs z.prop).1⟩ = t.f ⟨z.val,(hs z.prop).2⟩ := by
  haveI := isPreconnected_iff_preconnectedSpace.mp hL
  let a := Set.inclusion (hs.trans Set.inter_subset_left)
  let b := Set.inclusion (hs.trans Set.inter_subset_right)
  obtain ⟨x,y,hx,hxy⟩ := h
  have e : x.val = y.val := (s.over x).symm.trans
    ((congrArg (fun q ↦ (p q).val) hxy).trans (t.over y))
  have he : s.f (a ⟨x.val,hx⟩) = t.f (b ⟨x.val,hx⟩) :=
    hxy.trans (congrArg t.f (Subtype.ext e.symm))
  have he' : p ∘ (s.f ∘ a) = p ∘ (t.f ∘ b) :=
    funext fun q ↦ Subtype.ext ((s.over (a q)).trans (t.over (b q)).symm)
  exact congrFun (hp.eq_of_comp_eq (s.f.continuous.comp (continuous_inclusion _))
    (t.f.continuous.comp (continuous_inclusion _)) he' _ he) z

namespace Cuts
variable {D : Cuts S I} {η : X ≃ Sheet p D.central}

theorem lower_subset (D : Cuts S I) (i : I) : D.lower i ⊆ D.central ∩ D.outer i := by
  rw [D.split]
  exact Set.subset_union_left

theorem upper_subset (D : Cuts S I) (i : I) : D.upper i ⊆ D.central ∩ D.outer i := by
  rw [D.split]
  exact Set.subset_union_right

variable (hp : IsCoveringMap p)
include hp in
theorem lower_unique {i : I} {x y : X} {t : Sheet p (D.outer i)}
    (h : Meet (η x) t (D.lower i)) (h' : Meet (η y) t (D.lower i)) : x = y := by
  obtain ⟨a,ha⟩ := (D.below i).nonempty
  have e := h.everywhere hp (D.below i).isPreconnected (D.lower_subset i) ⟨a,ha⟩
  have e' := h'.everywhere hp (D.below i).isPreconnected (D.lower_subset i) ⟨a,ha⟩
  exact η.injective (Sheet.unique hp D.main _ _ (e.trans e'.symm))

include hp in
theorem lower_exists (η : X ≃ Sheet p D.central) {i : I} (t : Sheet p (D.outer i)) :
    ∃ x, Meet (η x) t (D.lower i) := by
  obtain ⟨a,ha⟩ := (D.below i).nonempty
  let b : D.outer i := ⟨a,(D.lower_subset i ha).2⟩
  have h : (p (t.f b)).val ∈ D.lower i := by rw [t.over]; exact ha
  obtain ⟨s,hs⟩ := D.main.through hp (D.lower_subset i h).1
  refine ⟨η.symm s,⟨_,(D.lower_subset i h).1⟩,b,h,?_⟩
  rw [η.apply_symm_apply]
  exact hs

end Cuts

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
open scoped Classical
open Topology Set
universe u v w
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
variable {Y : Type u} [TopologicalSpace Y] {S A B : Set ℂ} {p : Y → S}
variable {I : Type v} {X : Type w}
namespace Cuts
variable {D : Cuts S I} {η : X ≃ Sheet p D.central}
    {R : X → X → Prop}

def Turns (D : Cuts S I) (η : X ≃ Sheet p D.central) (R : X → X → Prop) : Prop :=
  ∀ (i : I) (t : Sheet p (D.outer i)) (x y : X),
    Meet (η x) t (D.lower i) → Meet (η y) t (D.upper i) → R x y

def sector (D : Cuts S I) (η : X ≃ Sheet p D.central) (x : X) : Set Y :=
  Set.range (η x).f ∪ {z | ∃ (i : I) (t : Sheet p (D.outer i)),
    Meet (η x) t (D.lower i) ∧ z ∈ Set.range t.f}

variable (hp : IsCoveringMap p)
include hp in
theorem sector_open (D : Cuts S I) (η : X ≃ Sheet p D.central) (x : X) :
    IsOpen (sector D η x) := by
  apply ((η x).open_range hp D.opened D.main.opened).union
  apply isOpen_iff_forall_mem_open.mpr
  rintro z ⟨i,t,h,ht⟩
  exact ⟨Set.range t.f,fun y hy ↦ ⟨i,t,h,hy⟩,
    t.open_range hp D.opened (D.side i).opened,ht⟩

include hp in
theorem sector_cover (D : Cuts S I) (η : X ≃ Sheet p D.central) (z : Y) :
    ∃ x, z ∈ sector D η x := by
  rcases D.cover (p z).val (p z).prop with h|⟨i,h⟩
  · obtain ⟨s,hs⟩ := D.main.through hp h
    refine ⟨η.symm s,Or.inl ?_⟩
    rw [η.apply_symm_apply]
    exact ⟨_,hs⟩
  · obtain ⟨t,ht⟩ := (D.side i).through hp h
    obtain ⟨x,hx⟩ := lower_exists hp η t
    exact ⟨x,Or.inr ⟨i,t,hx,_,ht⟩⟩

include hp in
theorem mixed {i : I} {t : Sheet p (D.outer i)} (H : D.Turns η R)
    {x y : X} (ht : Meet (η x) t (D.lower i))
    {a : D.central} {b : D.outer i} (e : (η y).f a = t.f b) :
    Relation.EqvGen R x y := by
  have he : a.val = b.val := ((η y).over a).symm.trans
    ((congrArg (fun q ↦ (p q).val) e).trans (t.over b))
  have h : a.val ∈ D.central ∩ D.outer i := ⟨a.prop,he.symm ▸ b.prop⟩
  rw [D.split] at h
  rcases h with hlo|hhi
  · have eq := lower_unique hp ht (show Meet (η y) t (D.lower i) from ⟨a,b,hlo,e⟩)
    subst y
    exact .refl _
  · exact .rel _ _ (H i t x y ht ⟨a,b,hhi,e⟩)

end Cuts
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
open scoped Classical
open Topology Set
universe u v w
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
variable {Y : Type u} [TopologicalSpace Y] {S A B : Set ℂ} {p : Y → S}
variable {I : Type v} {X : Type w}
namespace Cuts
variable {D : Cuts S I} {η : X ≃ Sheet p D.central}
    {R : X → X → Prop}

variable (hp : IsCoveringMap p)
include hp in
theorem overlap (H : D.Turns η R) {z : Y} {x y : X}
    (hx : z ∈ D.sector η x) (hy : z ∈ D.sector η y) : Relation.EqvGen R x y := by
  rcases hx with ⟨a,rfl⟩|⟨i,t,hx,a,rfl⟩
  · rcases hy with ⟨b,hb⟩|⟨j,s,hy,b,hb⟩
    · have he := η.injective (Sheet.unique hp D.main _ _ hb)
      subst y
      exact .refl _
    · exact .symm _ _ (mixed hp H hy hb.symm)
  · rcases hy with ⟨b,hb⟩|⟨j,s,hy,b,hb⟩
    · exact mixed hp H hx hb
    · have e : b.val = a.val := (s.over b).symm.trans
        ((congrArg (fun q ↦ (p q).val) hb).trans (t.over a))
      have eq := D.unique i j a.val a.prop (e ▸ b.prop)
      subst j
      have hst := Sheet.unique hp (D.side i) s t hb
      subst s
      have he := lower_unique hp hx hy
      subst y
      exact .refl _

theorem joins (hp : IsCoveringMap p) (H : D.Turns η R) {x y : X}
    {C : Set Y} (hc : IsPreconnected C) (hx : (η x).f ⟨0,D.base⟩ ∈ C)
    (hy : (η y).f ⟨0,D.base⟩ ∈ C) : Relation.EqvGen R x y := by
  let O (T : X → Prop) := {z | ∃ a : X, T a ∧ z ∈ D.sector η a}
  have ho (T) : IsOpen (O T) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro z ⟨a,ha,he⟩
    exact ⟨D.sector η a,fun v hv ↦ ⟨a,ha,hv⟩,sector_open hp D η a,he⟩
  let T := Relation.EqvGen R x
  let F := fun a ↦ ¬ T a
  have h : C ⊆ O T ∪ O F := by
    intro z _
    obtain ⟨a,ha⟩ := sector_cover hp D η z
    by_cases h : T a
    · exact Or.inl ⟨a,h,ha⟩
    · exact Or.inr ⟨a,h,ha⟩
  by_contra hn
  obtain ⟨z,_,⟨a,ha,h₁⟩,⟨b,hb,h₂⟩⟩ := hc (O T) (O F) (ho T) (ho F) h
    ⟨_,hx,x,.refl _,Or.inl ⟨_,rfl⟩⟩ ⟨_,hy,y,hn,Or.inl ⟨_,rfl⟩⟩
  exact hb (.trans _ _ _ ha (overlap hp H h₁ h₂))

end Cuts
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
open scoped Classical
open Topology Set
universe u v w
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
variable {Y : Type u} [TopologicalSpace Y] {S A B : Set ℂ} {p : Y → S}
namespace Radial
variable {I : Type v} [Finite I] {ζ : I → ℂ}

def slit (ζ : I → ℂ) : Set ℂ :=
  {z | ∀ i, (z / ζ i).re < 1 ∨ (z / ζ i).im ≠ 0}

def cone (ζ : I → ℂ) (i : I) : Set ℂ :=
  {z | 1 < (z / ζ i).re ∧ ∀ j : {j // i ≠ j}, (z / ζ j.val).re < (z / ζ i).re}

theorem slit_open (ζ : I → ℂ) : IsOpen (slit ζ) := by
  unfold slit
  rw [Set.setOf_forall]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hc : Continuous fun z : ℂ ↦ z / ζ i := continuous_id.div_const _
  exact (isOpen_lt (Complex.continuous_re.comp hc) continuous_const).union
    (isOpen_ne_fun (Complex.continuous_im.comp hc) continuous_const)

theorem cone_open (ζ : I → ℂ) (i : I) : IsOpen (cone ζ i) := by
  have hc (j : I) : Continuous fun z : ℂ ↦ (z / ζ j).re :=
    Complex.continuous_re.comp (continuous_id.div_const _)
  unfold cone
  rw [Set.setOf_and,Set.setOf_forall]
  exact (isOpen_lt continuous_const (hc i)).inter
    (isOpen_iInter_of_finite fun j ↦ isOpen_lt (hc j.val) (hc i))

omit [Finite I] in
theorem slit_star (ζ : I → ℂ) : StarConvex ℝ 0 (slit ζ) := by
  intro y hy a b ha hb hab i
  rw [smul_zero,zero_add,smul_div_assoc,Complex.smul_re,Complex.smul_im,
    smul_eq_mul,smul_eq_mul]
  rcases hb.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact Or.inl zero_lt_one
  rcases hy i with hy|hy
  · exact Or.inl ((mul_lt_mul_of_pos_left hy h).trans_le
      (by rw [mul_one]; exact (le_add_of_nonneg_left ha).trans_eq hab))
  · exact Or.inr (mul_ne_zero h.ne' hy)

end Radial
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
open scoped Classical
open Topology Set
universe u v w
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
variable {Y : Type u} [TopologicalSpace Y] {S A B : Set ℂ} {p : Y → S}
namespace Radial
variable {I : Type v} [Finite I] {ζ : I → ℂ}

omit [Finite I] in
theorem cone_convex (ζ : I → ℂ) (i : I) : Convex ℝ (cone ζ i) := by
  have hc (i : I) : IsLinearMap ℝ fun z : ℂ ↦ (z / ζ i).re :=
    ⟨fun _ _ ↦ by rw [add_div,Complex.add_re],
      fun _ _ ↦ by rw [smul_div_assoc,Complex.smul_re]⟩
  unfold cone
  rw [Set.setOf_and,Set.setOf_forall]
  apply (convex_halfSpace_gt (hc i) 1).inter
  refine convex_iInter fun j ↦ ?_
  have hd : IsLinearMap ℝ fun z : ℂ ↦ (z / ζ i).re - (z / ζ j.val).re := by
    constructor
    · intro a b
      rw [add_div,add_div,Complex.add_re,Complex.add_re,add_sub_add_comm]
    · intro t a
      rw [smul_div_assoc,smul_div_assoc,Complex.smul_re,Complex.smul_re,smul_sub]
  simpa only [sub_pos] using convex_halfSpace_gt hd 0

theorem linear_im (a : ℂ) : IsLinearMap ℝ fun z : ℂ ↦ (z / a).im :=
  ⟨fun _ _ ↦ by rw [add_div,Complex.add_im],
    fun _ _ ↦ by rw [smul_div_assoc,Complex.smul_im]⟩

def Points (ζ : I → ℂ) := Function.Injective ζ ∧ ∀ i, ‖ζ i‖ = 1
variable {i j : I}
omit [Finite I] in
theorem Points.nz (h : Points ζ) (i) : ζ i ≠ 0 := norm_ne_zero_iff.mp
  (by rw [h.2 i]; exact one_ne_zero)

omit [Finite I] in
theorem Points.strict (h : Points ζ) (hij : i ≠ j) : (ζ i / ζ j).re < 1 := by
  have hn : ‖ζ i / ζ j‖ = 1 := by rw [norm_div,h.2,h.2,div_one]
  refine ((Complex.re_le_norm _).trans_eq hn).lt_of_ne ?_
  intro h₁
  have hs := Complex.sq_norm_sub_sq_re (ζ i / ζ j)
  rw [h₁,hn,sub_self] at hs
  have hz : ζ i / ζ j = 1 := Complex.ext h₁ (sq_eq_zero_iff.mp hs.symm)
  exact hij (h.1 ((div_eq_one_iff_eq (h.nz j)).mp hz))

omit [Finite I] in
theorem Points.axis (h : Points ζ) {r : ℝ} (hr : 1 < r) (i : I) :
    (r : ℂ) * ζ i ∈ cone ζ i := by
  have he : (r : ℂ) * ζ i / ζ i = r := mul_div_cancel_right₀ _ (h.nz i)
  refine ⟨by rw [he,Complex.ofReal_re]; exact hr,?_⟩
  intro j
  rw [he,Complex.ofReal_re,mul_div_assoc,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,sub_zero]
  exact (mul_lt_mul_of_pos_left (h.strict j.prop) (zero_lt_one.trans hr)).trans_eq (mul_one _)

end Radial
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
open scoped Classical
open Topology Set
universe u v w
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
variable {Y : Type u} [TopologicalSpace Y] {S A B : Set ℂ} {p : Y → S}
namespace Radial
variable {I : Type v} [Finite I] {ζ : I → ℂ}

omit [Finite I] in
theorem unique_cone {i j : I} {z : ℂ} (hi : z ∈ cone ζ i) (hj : z ∈ cone ζ j) :
    i = j := by
  by_contra h
  exact lt_asymm (hi.2 ⟨j,h⟩) (hj.2 ⟨i,Ne.symm h⟩)

omit [Finite I] in
theorem Points.axis_of_im (h : Points ζ) {z : ℂ} {i : I} (hi : (z / ζ i).im = 0) :
    z = ((z / ζ i).re : ℂ) * ζ i := by
  have e : z / ζ i = ((z / ζ i).re : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
    · rw [Complex.ofReal_im,hi]
  exact (div_eq_iff (h.nz i)).mp e

omit [Finite I] in
theorem Points.escape (h : Points ζ) {z : ℂ} (hz : z ∈ (Set.range ζ)ᶜ)
    (hc : z ∉ slit ζ) : ∃ i, z ∈ cone ζ i ∧ (z / ζ i).im = 0 := by
  change ¬ ∀ i, (z / ζ i).re < 1 ∨ (z / ζ i).im ≠ 0 at hc
  push_neg at hc
  obtain ⟨i,hi,he⟩ := hc
  have e := h.axis_of_im he
  have hi' : 1 < (z / ζ i).re := hi.lt_of_ne (by
    intro heq
    apply hz
    refine ⟨i,?_⟩
    rw [← heq,Complex.ofReal_one,one_mul] at e
    exact e.symm)
  exact ⟨i,e.symm ▸ h.axis hi' i,he⟩

omit [Finite I] in
theorem Points.inside (h : Points ζ) (i : I) : cone ζ i ⊆ (Set.range ζ)ᶜ := by
  rintro _ hx ⟨j,rfl⟩
  have he := Complex.re_le_norm (ζ j / ζ i)
  rw [norm_div,h.2,h.2,div_one] at he
  exact (not_lt_of_ge he) hx.1

omit [Finite I] in
theorem Points.split (h : Points ζ) (i : I) :
    slit ζ ∩ cone ζ i =
      (cone ζ i ∩ {z | (z / ζ i).im < 0}) ∪ (cone ζ i ∩ {z | 0 < (z / ζ i).im}) := by
  ext z
  constructor
  · rintro ⟨hz,hi⟩
    rcases lt_or_gt_of_ne ((hz i).resolve_left (not_lt_of_ge hi.1.le)) with hl|hr
    · exact Or.inl ⟨hi,hl⟩
    · exact Or.inr ⟨hi,hr⟩
  · intro hz
    have hc := hz.elim And.left And.left
    refine ⟨?_,hc⟩
    by_contra hn
    obtain ⟨j,hj,he⟩ := h.escape (h.inside i hc) hn
    have e := unique_cone hc hj
    subst j
    exact hz.elim (fun h ↦ (show (z / ζ i).im < 0 from h.2).ne he)
      (fun h ↦ (show 0 < (z / ζ i).im from h.2).ne' he)

end Radial
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
open scoped Classical
open Topology Set
universe u v w
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
variable {Y : Type u} [TopologicalSpace Y] {S A B : Set ℂ} {p : Y → S}
namespace Radial
variable {I : Type v} [Finite I] {ζ : I → ℂ}

theorem Points.sides (h : Points ζ) (i : I) :
    IsConnected (cone ζ i ∩ {z | (z / ζ i).im < 0}) ∧
    IsConnected (cone ζ i ∩ {z | 0 < (z / ζ i).im}) := by
  let f (t : ℝ) := ((2:ℂ) + (t:ℂ) * Complex.I) * ζ i
  have hf : Continuous f :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
  have hin : f 0 ∈ cone ζ i := by
    simpa [f] using h.axis (r:=2) one_lt_two i
  have he : ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ cone ζ i := hf.continuousAt ((cone_open _ _).mem_nhds hin)
  have hi (t : ℝ) : (f t / ζ i).im = t := by
    unfold f
    rw [mul_div_cancel_right₀ _ (h.nz i)]
    simp
  obtain ⟨x,hx,hx'⟩ := he.exists_lt
  obtain ⟨y,hy,hy'⟩ := he.exists_gt
  refine ⟨⟨⟨f x,hx',?_⟩,((cone_convex ζ i).inter (convex_halfSpace_lt
    (linear_im (ζ i)) 0)).isPreconnected⟩,
    ⟨⟨f y,hy',?_⟩,((cone_convex ζ i).inter (convex_halfSpace_gt
    (linear_im (ζ i)) 0)).isPreconnected⟩⟩
  · exact (hi x).trans_lt hx
  · exact hy.trans_eq (hi y).symm

def Points.cuts (h : Points ζ) : Cuts (Set.range ζ)ᶜ I where
  central := slit ζ
  outer := cone ζ
  lower i := cone ζ i ∩ {z | (z / ζ i).im < 0}
  upper i := cone ζ i ∩ {z | 0 < (z / ζ i).im}
  opened := (Set.finite_range ζ).isClosed.isOpen_compl
  main := by
    refine ⟨?_,slit_open _,0,fun i ↦ Or.inl (by simp),slit_star ζ⟩
    rintro _ hx ⟨i,rfl⟩
    have h₀ := hx i
    rw [div_self (h.nz i),Complex.one_re,Complex.one_im] at h₀
    exact h₀.elim (lt_irrefl _) (fun e ↦ e rfl)
  side i := by
    have ht := h.axis (r:=2) one_lt_two i
    exact ⟨h.inside i,cone_open _ _,_,ht,(cone_convex _ _).starConvex ht⟩
  base := fun i ↦ Or.inl (by simp)
  cover z hz := by
    by_cases hc : z ∈ slit ζ
    · exact Or.inl hc
    obtain ⟨i,hi,-⟩ := h.escape hz hc
    exact Or.inr ⟨i,hi⟩
  unique _ _ _ := unique_cone
  split := h.split
  below i := (h.sides i).1
  above i := (h.sides i).2

end Radial
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
open scoped Classical
open Topology Set
universe u v w
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
variable {Y : Type u} [TopologicalSpace Y] {S A B : Set ℂ} {p : Y → S}
variable {I : Type v} {X : Type w}
namespace Cuts
variable {D : Cuts S I} {η : X ≃ Sheet p D.central}
    {R : X → X → Prop}

abbrev Fibre (p : Y → S) (z : ℂ) := {y : Y // (p y).val = z}

def evaluate (hp : IsCoveringMap p) (h : Patch S A) {z : ℂ} (hz : z ∈ A) :
    Sheet p A ≃ Fibre p z :=
  Equiv.ofBijective (fun s ↦ ⟨s.f ⟨z,hz⟩,s.over _⟩) (by
    constructor
    · exact fun s t he ↦ Sheet.unique hp h s t (a:=⟨z,hz⟩) (b:=⟨z,hz⟩)
        (congrArg Subtype.val he)
    · rintro ⟨y,hy⟩
      subst z
      obtain ⟨s,hs⟩ := h.through hp (x:=y) hz
      exact ⟨s,Subtype.ext hs⟩)

theorem evaluate_apply (hp : IsCoveringMap p) (h : Patch S A) {z : ℂ} (hz : z ∈ A)
    (s : Sheet p A) : (evaluate hp h hz s).val = s.f ⟨z,hz⟩ := rfl

def crossing (hp : IsCoveringMap p) (h : Patch S A) (h' : Patch S B)
    {L : Set ℂ} (hL : IsConnected L) (hs : L ⊆ A ∩ B) : Sheet p A ≃ Sheet p B :=
  (evaluate hp h (hs hL.nonempty.choose_spec).1).trans
    (evaluate hp h' (hs hL.nonempty.choose_spec).2).symm

theorem crossing_iff (hp : IsCoveringMap p) (h : Patch S A) (h' : Patch S B)
    {L : Set ℂ} (hL : IsConnected L) (hs : L ⊆ A ∩ B)
    (s : Sheet p A) (t : Sheet p B) :
    crossing hp h h' hL hs s = t ↔ Meet s t L := by
  rw [crossing,Equiv.trans_apply,Equiv.symm_apply_eq]
  let z := hL.nonempty.choose
  have hz : z ∈ L := hL.nonempty.choose_spec
  constructor
  · exact fun e ↦ ⟨⟨z,(hs hz).1⟩,⟨z,(hs hz).2⟩,hz,congrArg Subtype.val e⟩
  · exact fun hm ↦ Subtype.ext (hm.everywhere hp hL.isPreconnected hs ⟨z,hz⟩)

end Cuts
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
open scoped Classical
open Topology Set
universe u v w
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
variable {Y : Type u} [TopologicalSpace Y] {S A B : Set ℂ} {p : Y → S}
variable {I : Type v} {X : Type w}
namespace Cuts
variable {D : Cuts S I} {η : X ≃ Sheet p D.central}
    {R : X → X → Prop}

variable (D : Cuts S I) (hp : IsCoveringMap p) (b : X ≃ Fibre p 0)
def mark : X ≃ Sheet p D.central := b.trans (evaluate hp D.main D.base).symm

theorem at_origin (x : X) : (mark D hp b x).f ⟨0,D.base⟩ = (b x).val :=
  congrArg Subtype.val ((evaluate hp D.main D.base).apply_symm_apply (b x))

def lowerBridge (i : I) := crossing hp D.main (D.side i) (D.below i) (D.lower_subset i)
def upperBridge (i : I) := crossing hp D.main (D.side i) (D.above i) (D.upper_subset i)

def meridian (i : I) : Equiv.Perm X :=
  (((mark D hp b).trans (lowerBridge D hp i)).trans
    (upperBridge D hp i).symm).trans (mark D hp b).symm

theorem meridian_iff (i : I) (x y : X) :
    D.meridian hp b i x = y ↔ ∃ t : Sheet p (D.outer i),
      Meet (D.mark hp b x) t (D.lower i) ∧ Meet (D.mark hp b y) t (D.upper i) := by
  simp only [meridian,Equiv.trans_apply,Equiv.symm_apply_eq]
  simp only [← crossing_iff hp D.main (D.side i) (D.below i) (D.lower_subset i),
    ← crossing_iff hp D.main (D.side i) (D.above i) (D.upper_subset i)]
  constructor
  · exact fun h ↦ ⟨_,rfl,h.symm⟩
  · rintro ⟨t,ht,ht'⟩
    exact ht.trans ht'.symm

theorem turn_component (D : Cuts S I) (hp : IsCoveringMap p)
    (b : X ≃ Fibre p 0) (i : I) (x : X) :
    ∃ C : Set Y, IsPreconnected C ∧ (b x).val ∈ C ∧ (b (D.meridian hp b i x)).val ∈ C := by
  obtain ⟨t,⟨a,c,_,hac⟩,⟨d,e,_,hde⟩⟩ := (D.meridian_iff hp b i x _).mp rfl
  let s := D.mark hp b x
  let s' := D.mark hp b (D.meridian hp b i x)
  haveI := D.main.simply
  haveI := (D.side i).simply
  have hc := IsPreconnected.union (s:=Set.range s.f) (t:=Set.range t.f) (t.f c) ⟨a,hac⟩ ⟨c,rfl⟩
    (isPreconnected_range s.f.continuous) (isPreconnected_range t.f.continuous)
  have hu := IsPreconnected.union (s:=Set.range s.f ∪ Set.range t.f) (t:=Set.range s'.f) (t.f e) (Or.inr ⟨e,rfl⟩) ⟨d,hde⟩
    hc (isPreconnected_range s'.f.continuous)
  exact ⟨_,hu,Or.inl (Or.inl ⟨_,D.at_origin hp b _⟩),Or.inr ⟨_,D.at_origin hp b _⟩⟩

theorem reachable (D : Cuts S I) (hp : IsCoveringMap p) (b : X ≃ Fibre p 0)
    (h : ∀ i x, R x (D.meridian hp b i x)) {x y : X}
    (hc : ∃ C : Set Y, IsPreconnected C ∧ (b x).val ∈ C ∧ (b y).val ∈ C) :
    Relation.EqvGen R x y := by
  have ht : D.Turns (D.mark hp b) R := by
    intro i t a d e e'
    have he := (D.meridian_iff hp b i a d).mpr ⟨t,e,e'⟩
    rw [← he]
    exact h _ _
  obtain ⟨C,hC,hx,hy⟩ := hc
  exact joins (η:=D.mark hp b) hp ht (x:=x) (y:=y) hC
    (by rw [at_origin]; exact hx) (by rw [at_origin]; exact hy)

end Cuts
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
open scoped Classical
open Topology Set
universe u v w
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
variable {Y : Type u} [TopologicalSpace Y] {S A B : Set ℂ} {p : Y → S}
variable {I : Type v} {X : Type w}
namespace Cuts
variable {D : Cuts S I} {η : X ≃ Sheet p D.central}
    {R : X → X → Prop}

variable {Z : Type u} [TopologicalSpace Z] {q : Z → S} {X' : Type w}

def push (f : Y → Z) (hf : Continuous f) (e : ∀ y, q (f y) = p y) (s : Sheet p A) :
    Sheet q A :=
  ⟨⟨f ∘ s.f,hf.comp s.f.continuous⟩,fun a ↦
    (congrArg Subtype.val (e (s.f a))).trans (s.over a)⟩

theorem push_meet (f : Y → Z) (hf : Continuous f) (e : ∀ y, q (f y) = p y)
    {s : Sheet p A} {t : Sheet p B} {L : Set ℂ} (h : Meet s t L) :
    Meet (push f hf e s) (push f hf e t) L := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨a,b,ha,congrArg f hb⟩

theorem transport (D : Cuts S I) (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (b : X ≃ Fibre p 0) (b' : X' ≃ Fibre q 0)
    (f : Y → Z) (hf : Continuous f) (e : ∀ y, q (f y) = p y)
    (a : X → X') (ha : ∀ x, f (b x).val = (b' (a x)).val)
    (i : I) (x : X) : D.meridian hq b' i (a x) = a (D.meridian hp b i x) := by
  have side (x : X) : D.mark hq b' (a x) = push f hf e (D.mark hp b x) := by
    apply Sheet.unique hq D.main (a:=⟨0,D.base⟩) (b:=⟨0,D.base⟩)
    change (D.mark hq b' (a x)).f _ = f ((D.mark hp b x).f _)
    rw [at_origin,at_origin,ha]
  obtain ⟨t,hl,hu⟩ := (D.meridian_iff hp b i x _).mp rfl
  rw [D.meridian_iff,side,side]
  exact ⟨push f hf e t,push_meet f hf e hl,push_meet f hf e hu⟩

end Cuts
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology
universe u
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
namespace Meridians
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

theorem diagonal_idem (B : CoverOn U) :
    ∃ d : (productCover B B).A, IsIdempotentElem d ∧
      ∀ x y : B.A →ₐ[U.R] U.Ω, Orbits.atPair x y d = if x = y then 1 else 0 := by
  obtain ⟨d,hd⟩ := Orbits.diagonal (A:=B.A) (R:=U.R) (Ω:=U.Ω)
  refine ⟨d,?_,hd⟩
  letI := (Orbits.coordinate K U).2.1
  apply Orbits.detect (R:=U.R) (Ω:=U.Ω) (A:=(productCover B B).A)
  intro z
  let f := z.comp (show B.A →ₐ[U.R] (productCover B B).A from Algebra.TensorProduct.includeLeft)
  let g := z.comp (show B.A →ₐ[U.R] (productCover B B).A from Algebra.TensorProduct.includeRight)
  have he : z = Orbits.atPair f g := by
    apply Algebra.TensorProduct.ext
    · exact (Algebra.TensorProduct.lift_comp_includeLeft f g (fun _ _ ↦ Commute.all _ _)).symm
    · exact (Algebra.TensorProduct.lift_comp_includeRight f g (fun _ _ ↦ Commute.all _ _)).symm
  change z (d*d) = z d
  rw [map_mul,he]
  erw [hd f g]
  split <;> simp

theorem same_constant (i : E →ₐ[K] AlgebraicClosure K)
    {y : (fibre (chosen K m)).obj (constant (chosen K m) E)}
    (h : SameComponent (chart (chosen K m) E i) y) : y = chart (chosen K m) E i := by
  obtain ⟨d,hd,e⟩ := diagonal_idem (constant (chosen K m) E)
  let x := chart (chosen K m) E i
  have he := h E i d hd
  change Orbits.atPair y.down x.down d = Orbits.atPair x.down x.down d at he
  rw [e,e,if_pos rfl] at he
  split at he
  · exact ULift.ext _ _ (by assumption)
  · exact (zero_ne_one he).elim

open Analytic
abbrev RootIndex (m : ℕ) := ULift.{u} (ZMod m)

structure AnalyticCover (ζ : RootIndex.{u} m → ℂ) (B : CoverOn (chosen K m)) where
  Y : Type u
  [space : TopologicalSpace Y]
  p : Y → ↥((Set.range ζ)ᶜ)
  cover : IsCoveringMap p
  b : ((fibre (chosen K m)).obj B) ≃ Cuts.Fibre p 0
  components : ∀ x y, SameComponent x y ↔
    ∃ C : Set Y, IsPreconnected C ∧ (b x).val ∈ C ∧ (b y).val ∈ C

attribute [instance] AnalyticCover.space

structure Analytification (K : Type u) [Field K] [NumberField K] (m : ℕ) [NeZero m] where
  ζ : RootIndex.{u} m → ℂ
  separated : Radial.Points ζ
  roots : ∀ i, ζ i ^ m = 1
  model : ∀ B : CoverOn (chosen K m), AnalyticCover ζ B
  functorial : ∀ {B C : CoverOn (chosen K m)} (f : B ⟶ C),
    ∃ F : (model B).Y → (model C).Y, Continuous F ∧
      (∀ y, (model C).p (F y) = (model B).p y) ∧
      ∀ x, F ((model B).b x).val = ((model C).b ((fibre (chosen K m)).map f x)).val

end Meridians
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology
universe u
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
namespace Meridians
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

open Analytic IntermediateField
open scoped IntermediateField
attribute [local instance] generatorFinite
namespace Analytification
variable (H : Analytification K m) (i : RootIndex.{u} m)
    {B C : CoverOn (chosen K m)}

def act (B : CoverOn (chosen K m)) : Equiv.Perm ((fibre (chosen K m)).obj B) :=
  H.separated.cuts.meridian (H.model B).cover (H.model B).b i

theorem natural (f : B ⟶ C) (x : (fibre (chosen K m)).obj B) :
    H.act i C ((fibre (chosen K m)).map f x) =
      (fibre (chosen K m)).map f (H.act i B x) := by
  obtain ⟨F,hf,he,ha⟩ := H.functorial f
  exact H.separated.cuts.transport (H.model B).cover (H.model C).cover (H.model B).b
    (H.model C).b F hf he ((fibre (chosen K m)).map f) ha i x

def loop : Aut (fibre (chosen K m)) :=
  NatIso.ofComponents (fun B ↦ FintypeCat.equivEquivIso (H.act i B)) (by
    intro B C f
    exact funext (H.natural i f))

theorem same (x : (fibre (chosen K m)).obj B) :
    SameComponent x (H.loop i • x) :=
  ((H.model B).components x _).mpr
    (H.separated.cuts.turn_component (H.model B).cover (H.model B).b i x)

theorem geometric : projection (chosen K m) (H.loop i) = 1 := by
  apply AlgEquiv.ext
  intro x
  let T := K⟮x⟯
  let z : T := ⟨x,mem_adjoin_simple_self K x⟩
  have he : onField (H.loop i) T.val = T.val := by
    apply (chart (chosen K m) T).injective
    rw [chart_action]
    exact same_constant _ (H.same i _)
  change actOn (projection (chosen K m) (H.loop i)) (T.val z) = T.val z
  rw [projection_on,he]

def global (P : PointedLine K m) (i : RootIndex.{u} m) : P.pr.ker :=
  ⟨P.identify.symm (H.loop i),by
    change projection (chosen K m) (P.identify (P.identify.symm (H.loop i))) = 1
    rw [P.identify.apply_symm_apply,H.geometric]⟩

theorem connects (P : PointedLine K m) : Connects P (H.global P) := by
  intro B x y e
  refine H.separated.cuts.reachable (H.model B).cover (H.model B).b
    ?_ (((H.model B).components x y).mp e)
  intro i a
  refine ⟨i,?_⟩
  change P.identify (P.identify.symm (H.loop i)) • a = H.act i B a
  rw [P.identify.apply_symm_apply]
  rfl

def circles (P : PointedLine K m) (i : ZMod m) : P.pr.ker := H.global P ⟨i⟩

theorem dense (P : PointedLine K m) :
    DenseRange (Subgroup.closure (Set.range (H.circles P))).subtype := by
  have hr : Set.range (H.circles P) = Set.range (H.global P) := by
    ext x
    exact ⟨fun ⟨i,hi⟩ ↦ ⟨⟨i⟩,hi⟩,fun ⟨i,hi⟩ ↦ ⟨i.down,hi⟩⟩
  rw [hr]
  exact Connects.dense (P:=P) (c:=H.global P) (H.connects P)

end Analytification
end Meridians
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

namespace Circles
open RealOrder RealOrder.ReductionMap RealOrder.ReductionMap.Residual
open Based Nodal
variable [CharZero K]

structure BettiTurns (X : RealLabels.RankedFermat C) (U : Circles C π) : Prop where
  symmetry : DiagonalSymmetry X
  conjugation : ∃ z, orbit X U z
  variation : WithReversal (Nodal.coordinates m) (std.symm.toRingHom.comp X.j)
    (Diamond.extendedCup Cplx.{u} C.Q.val)
    ((linear (C.stalk Cplx.{u}).ρ).comp (Nodal.relabel (Nodal.coordinates m)))
    (Diamond.extendedMap Cplx.{u} C.J) (complex_turn U)

end Circles

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

def alongCuts [NumberField K] (P : PointedLine K m) (H : Analytification K m)
    (C : Betti m K) (b : ZMod m → GL C.W ℤ) : Circles C P.pr :=
  ⟨b,H.circles P⟩
inductive EvenAnalytic (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K) (H : Analytification K m) (b : ZMod m → GL Y.betti.W ℤ)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hd : Circles.BettiTurns (Y.ranked hω) (alongCuts (s₀.line K m) H Y.betti b))
    (s : Circles.full_prime_images hω (Y.ranked hω) (Fintype.card ι) (alongCuts (s₀.line K m) H Y.betti b))
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ Z : EvenValues Y.betti,
        EvenObservedFibre (s₀.line K m) (alongCuts (s₀.line K m) H Y.betti b) p (Y.entire hω) Z ∧
        EvenObservedMoving (s₀.line K m) (alongCuts (s₀.line K m) H Y.betti b) p (Y.entire hω) Z hω ∧
        EvenPointPeriods (s₀.line K m) (alongCuts (s₀.line K m) H Y.betti b) p (Y.entire hω) Z P M hω (Fintype.card ι))

theorem EvenAnalytic.pointwise (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u})
    (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) :
    EvenAnalytic P s₀ M m K ι ht dim ho he → EvenPointwise P s₀ M m K ι ht dim ho he := by
  rintro ⟨Y,H,b,hω,hd,h,H'⟩
  exact .sheaves Y (alongCuts (s₀.line K m) H Y.betti b) hω
    ⟨H.dense _,hd.symmetry,hd.conjugation,hd.variation⟩ h H'

def EvenFromAnalytic (s₀ : AllPoints.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenAnalytic Q.family.inertiaSystem s₀ M m K ι ht dim ho he

theorem EvenFromAnalytic.pointwise {s₀ : AllPoints.{u}} {M : Rational.Models}
    (e : EvenFromAnalytic s₀ M) : EvenFromPointwise s₀ M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ.1,EvenAnalytic.pointwise _ _ _ _ _ _ _ _ _ _ hQ.2⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

def alongCuts {m : ℕ} [NeZero m] (P : PointedLine L m) (H : Analytification L m) :
    RootLoops P.pr m :=
  ⟨H.circles P,H.dense P⟩
inductive OddAnalytic (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves (H : Analytification L D.m) (Y : OnProjective e N) (hb : (Y.ops hz).boundaryInvariants)
    (hp : (Y.ops hz).LocalVariation)
    (hi : oneBasedCircuit Q d (s₀.line L D.m) (alongCuts (s₀.line L D.m) H))
    (atTwo : ∃ Z : OddValues L (Y.ops hz),
        OddObservedFibre (s₀.line L D.m) (alongCuts (s₀.line L D.m) H) (Y.ops hz) Q 2 Z ∧
        OddObservedZero (s₀.line L D.m) (alongCuts (s₀.line L D.m) H) (Y.ops hz) Q 2 Z ∧
        OddObservedMoving (s₀.line L D.m) (alongCuts (s₀.line L D.m) H) (Y.ops hz) Q 2 Z hn d)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ Z : OddValues L (Y.ops hz),
        OddObservedFibre (s₀.line L D.m) (alongCuts (s₀.line L D.m) H) (Y.ops hz) Q ℓ Z ∧
        OddObservedZero (s₀.line L D.m) (alongCuts (s₀.line L D.m) H) (Y.ops hz) Q ℓ Z ∧
        OddObservedMoving (s₀.line L D.m) (alongCuts (s₀.line L D.m) H) (Y.ops hz) Q ℓ Z hn d ∧
        OddPointPeriods (s₀.line L D.m) (alongCuts (s₀.line L D.m) H) (Y.ops hz) Q ℓ Z R₀ H₀ h₀ P₀ hn d D₀)

theorem OddAnalytic.pointwise (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddAnalytic R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e →
    OddPointwise R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e := by
  rintro ⟨H,Y,hb,hp,hi,h₂,h⟩
  exact .sheaves (alongCuts (s₀.line L D.m) H) Y hb hp hi h₂ h

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromAnalytic (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ s₀ : AllPoints.{u},
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddAnalytic F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) s₀ Q hr hn d hz e

theorem OddFromAnalytic.pointwise {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromAnalytic T H) : OddFromPointwise T H := by
  intro H₀ h₀ m hs i c d₀ s₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddAnalytic.pointwise _ _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ s₀ Q hr hn d D ζ hz e)

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.GlobalForms.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.realizations Z.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromAnalytic (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (e : RealCohomology.IntegralPencil.EvenFromAnalytic.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_analytic_meridians : Boston.Inertial.{u,u} :=
  torsion_from_compact_lattices d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromAnalytic.pointwise g.2⟩ c' a₀ r e.pointwise M

theorem away_from_analytic_meridians : Boston.FiniteImage.{u,u} :=
  away_from_compact_lattices d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromAnalytic.pointwise g.2⟩ c' a₀ r e.pointwise M

theorem statements_from_analytic_meridians : Boston.FullResults.{u} :=
  statements_from_compact_lattices d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromAnalytic.pointwise g.2⟩ c' a₀ r e.pointwise M

theorem witt_from_analytic_meridians : Deformation.FullWittCorollary.{u} :=
  witt_from_compact_lattices d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromAnalytic.pointwise g.2⟩ c' a₀ r e.pointwise M
end BUFM.PositiveBG

end


