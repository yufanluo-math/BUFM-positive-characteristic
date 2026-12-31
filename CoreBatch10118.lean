import CoreBatch10099
import CoreBatch10102
import CoreBatch00256
import Mathlib.Data.Finset.NoncommProd
import CoreBatch10005


-- JSection
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

abbrev overlap (P : Panel.Place.{u}) := cross (b.group P) (c.group P) (Cells.weyl σ)
abbrev lattice (P : Panel.Place.{u}) :=
  radicalIn c P ⊓ (P.hyp ι).subgroupOf (c.group P)

theorem integral_chunk (T : PanelTopology P) :
    letI := T.top
    letI := T.ring
    Chunk (radicalIn c P) (lattice c P) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  refine ⟨inf_le_left,?_,?_⟩
  · apply Topology.IsInducing.subtypeVal.isCompact_iff.mpr
    have he : (Subtype.val : c.group P → GL ι P.F) '' (lattice c P : Set (c.group P)) =
        (c.unipotentPart P : Set (GL ι P.F)) ∩ P.hyp ι := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      exact fun h ↦ ⟨⟨x,c.contained P h.1⟩,h,rfl⟩
    have hh := (T.compact_gl ι).inter_left (unipotent_closed c T)
    exact he.symm ▸ hh
  let f : radicalIn c P → GL ι P.F := fun x ↦ x.val.val
  have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  have he : ((lattice c P).subgroupOf (radicalIn c P) : Set (radicalIn c P)) =
      f ⁻¹' (P.hyp ι : Set (GL ι P.F)) := by
    ext x
    exact ⟨fun h ↦ h.2,fun h ↦ ⟨x.prop,h⟩⟩
  rw [he]
  exact (T.open_gl ι).isOpen_range.preimage hf

variable {b c σ} (m : Reorders b c σ)

theorem Reorders.tag (x : ι) : b.tag (σ x) = m.perm (c.tag x) := by
  obtain ⟨a,ha⟩ := c.exists_row (a:=x) rfl
  rw [← ha,← m.row,b.tag_row,c.tag_row]

include m in
theorem Reorders.in_overlap (g : c.group P) :
    clipping c P g ∈ overlap b c σ P := by
  change Cells.weyl σ * (clipping c P g).val * (Cells.weyl σ)⁻¹ ∈ b.group P
  intro x y h
  obtain ⟨x,rfl⟩ := σ.surjective x
  obtain ⟨y,rfl⟩ := σ.surjective y
  have he : c.tag x ≠ c.tag y := by
    intro he
    rw [m.tag,m.tag,he] at h
    exact lt_irrefl _ h
  rw [Cells.weyl_conjugate,clipping_val,if_neg he]

include m in
theorem Reorders.factor (g : c.group P) :
    ∃ y ∈ overlap b c σ P, ∃ u ∈ radicalIn c P, g = y*u := by
  let y := clipping c P g
  refine ⟨y,m.in_overlap g,y⁻¹*g,?_,(mul_inv_cancel_left _ _).symm⟩
  apply (c.mem_unipotentPart (P:=P) _).mpr
  refine ⟨(y⁻¹*g).prop,fun j ↦ ?_⟩
  change c.project P j (y⁻¹*g) = 1
  rw [map_mul,map_inv,show c.project P j y = _ from clipping_corner c g j,inv_mul_cancel]

def Reorders.sectionLevi (m : Reorders b c σ) (P : Panel.Place.{u}) :
    c.group P →* overlap b c σ P :=
  (clipping c P).codRestrict _ m.in_overlap

end BUFM.LLC
end

end


-- JCrossed
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

variable [CharZero K]

def ratio (K : Type u) [Field K] [CharZero K] (T : PanelTopology P) :
    overlap b c σ P →* K := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI := normal_unipotent (P:=P) c
  exact transfer (cross_closed (block_closed T b) _ _) (integral_chunk c T)

theorem ratio_apply (T : PanelTopology P) (g : overlap b c σ P) :
    ratio b c σ K T g = mass (overlap b c σ P) K
      (carry g.val (lattice c P)) (lattice c P) := rfl

def reweight (T : PanelTopology P) (m : Reorders b c σ)
    (r : b.group P →* End K V) : c.group P →* End K V :=
  (weighted (ratio b c σ K T) (r.comp (twistCross b c σ P))).comp (m.sectionLevi P)

theorem reweight_apply (T : PanelTopology P) (m : Reorders b c σ)
    (r : b.group P →* End K V) (g : c.group P) :
    reweight b c σ T m r g =
      ratio b c σ K T (m.sectionLevi P g) • r (twistCross b c σ P (m.sectionLevi P g)) := rfl

theorem reordered_member (T : PanelTopology P) (l : Local.Factors P)
    (m : Reorders b c σ) {τ : c.group P →* End K V}
    (hu : ∀ x ∈ radicalIn c P, τ x = 1) :
    letI := T.top
    letI := T.ring
    let t := b.tensor L s (b.normalize P d a) μ
    Member (translate (t.comp (twistCross b c σ P))) τ
      (fun x ↦ Bounded (overlap b c σ P) x.val) →
    Nonempty (Member (reweight b c σ T m t) τ) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI := normal_unipotent (P:=P) c
  intro t M
  have halign : Aligns b c σ.symm := by
    intro i y z
    apply m.perm.injective
    rw [← m.tag,← m.tag,σ.apply_symm_apply,σ.apply_symm_apply,b.tag_row,b.tag_row]
  have F : Geometry (t.comp (twistCross b c σ P)) (radicalIn c P) (lattice c P) :=
    ⟨cross_closed (block_closed T b) _ _,
      inside_bound (unipotent_bounded c T l) (c.contained P),integral_chunk c T,
      left_trivial b L s d a μ c σ halign⟩
  have h := transport F (clippingProj b c σ P) m.factor hu M
  have he : (τ.comp (overlap b c σ P).subtype).comp (m.sectionLevi P) = τ := by
    apply MonoidHom.ext
    intro g
    have hh : (clipping c P g)⁻¹*g ∈ radicalIn c P := by
      apply (c.mem_unipotentPart (P:=P) _).mpr
      refine ⟨((clipping c P g)⁻¹*g).prop,fun j ↦ ?_⟩
      change c.project P j ((clipping c P g)⁻¹*g) = 1
      rw [map_mul,map_inv,clipping_corner,inv_mul_cancel]
    change τ (clipping c P g) = τ g
    simpa only [← map_mul,mul_inv_cancel_left,mul_one] using
      (congrArg (τ (clipping c P g) * ·) (hu _ hh)).symm
  have hy := h.restrict (m.sectionLevi P)
  rw [he] at hy
  exact ⟨hy⟩

end BUFM.LLC
end

end


-- JCounting
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

namespace Census
variable {G : Type u} [Group G] {L M : Subgroup G}
  {F : Type u} [Field F] {i : ι} {S : Set ι}

theorem relindex_of_fibres {X : Type u} (f : L → X)
    (ho : Function.Surjective f) (he : ∀ g h : L, g.val⁻¹*h.val ∈ M ↔ f g = f h) :
    M.relindex L = Nat.card X := by
  let φ (a : L ⧸ M.subgroupOf L) := f a.out
  have hf (g : L) : φ ↑g = f g := (he _ _).mp
    (show (↑(Quotient.out (↑g : L ⧸ M.subgroupOf L)) : G)⁻¹ * g.val ∈ M from
      by exact ((QuotientGroup.eq (s:=M.subgroupOf L)).mp (QuotientGroup.out_eq' _)))
  have hb : Function.Bijective φ := by
    constructor
    · intro x y h
      have hh : (↑x.out : L ⧸ M.subgroupOf L) = ↑y.out :=
        QuotientGroup.eq.mpr ((he _ _).mpr h)
      simpa only [QuotientGroup.out_eq'] using hh
    intro x
    obtain ⟨y,rfl⟩ := ho x
    exact ⟨↑y,hf y⟩
  exact Nat.card_congr (Equiv.ofBijective φ hb)

theorem column_eq (g h : GL ι F) (i : ι) :
    (∀ a, (g⁻¹*h).val a i = (1 : Matrix ι ι F) a i) ↔
      ∀ a, g.val a i = h.val a i := by
  have move (x m n : GL ι F) (hm : ∀ a, m.val a i = n.val a i) (a : ι) :
      (x*m).val a i = (x*n).val a i := by
    simp only [Units.val_mul,Matrix.mul_apply,hm]
  constructor
  · intro hh a
    simpa only [mul_one,mul_inv_cancel_left] using (move g (g⁻¹*h) 1 hh a).symm
  intro hh a
  simpa only [inv_mul_cancel,Units.val_one] using (move g⁻¹ g h hh a).symm

theorem row_eq (g h : GL ι F) (i : ι) :
    (∀ a, (g⁻¹*h).val i a = (1 : Matrix ι ι F) i a) ↔
      ∀ a, g⁻¹.val i a = h⁻¹.val i a := by
  have move (x m n : GL ι F) (hm : ∀ a, m.val i a = n.val i a) (a : ι) :
      (m*x).val i a = (n*x).val i a := by
    simp only [Units.val_mul,Matrix.mul_apply,hm]
  constructor
  · intro hh a
    simpa only [one_mul,mul_inv_cancel_right] using move h⁻¹ (g⁻¹*h) 1 hh a
  intro hh a
  simpa only [inv_mul_cancel,Units.val_one] using move h g⁻¹ h⁻¹ hh a

end Census

end BUFM.LLC
end

end


-- JRows
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic Mackey Isobaric.Chamber
namespace Census
variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    {c : Blocks ι E}
    {L M : Subgroup (c.group P)}
    {R : ι → ι → Prop} {i : ι}

structure Pattern (c : Blocks ι E) (L : Subgroup (c.group P)) (R : ι → ι → Prop) : Prop where
  strict : ∀ i j, R i j → c.tag i < c.tag j
  rule : ∀ g : c.group P, g ∈ L ↔
    g.val ∈ P.hyp ι ∧ ∀ i j, ¬R i j → g.val.val i j = (1 : Matrix ι ι P.F) i j

variable (H : Pattern c L R)

def liftHyp (H : Pattern c L R) : L →* P.hyp ι :=
  ((c.group P).subtype.comp L.subtype).codRestrict _ fun g ↦ ((H.rule _).mp g.prop).1

def reduce (H : Pattern c L R) : L →* GL ι P.K := P.reduction.comp (liftHyp H)

theorem Pattern.off (g : L) (i j : ι) (h : ¬R i j) :
    (reduce H g).val i j = (1 : Matrix ι ι P.K) i j := by
  have hh := ((H.rule _).mp g.prop).2 i j h
  by_cases he : i=j
  · subst j
    rw [Matrix.one_apply_eq] at hh ⊢
    exact (Panel.Place.reduction_entry (liftHyp H g) i i 1 hh).trans (map_one _)
  rw [Matrix.one_apply_ne he] at hh ⊢
  exact (Panel.Place.reduction_entry (liftHyp H g) i j 0 hh).trans (map_zero _)

theorem Pattern.diagonal (g : L) (i : ι) : (reduce H g).val i i = 1 :=
  (H.off g i i (fun h ↦ lt_irrefl _ (H.strict _ _ h))).trans (Matrix.one_apply_eq i)

theorem Pattern.of_entries (X : Matrix ι ι P.O)
    (h : ∀ i j, ¬R i j → X i j = 0) (hh : X*X = 0) :
    ∃ g : L, (reduce H g).val = 1 + P.red.mapMatrix X := by
  let a : GL ι P.O := ⟨1+X,1-X,by
    rw [add_mul,one_mul,mul_sub,mul_one,hh,sub_zero,sub_add_cancel],by
    rw [sub_mul,one_mul,mul_add,mul_one,hh,add_zero,add_sub_cancel_right]⟩
  have hf (i j : ι) (hij : ¬R i j) :
      (P.embedGL a).val i j = (1 : Matrix ι ι P.F) i j := by
    change P.O.subtype.mapMatrix (1+X) i j = _
    rw [map_add,map_one,Matrix.add_apply]
    change _ + P.O.subtype (X i j) = _
    rw [h _ _ hij,map_zero,add_zero]
  have hg : P.embedGL a ∈ c.group P := by
    intro i j he
    rw [hf _ _ (fun hh ↦ (H.strict _ _ hh).asymm he),Matrix.one_apply_ne
      (ne_of_apply_ne _ he.ne')]
  let g : c.group P := ⟨_,hg⟩
  have hl : g ∈ L := (H.rule _).mpr ⟨⟨a,rfl⟩,hf⟩
  refine ⟨⟨g,hl⟩,?_⟩
  change (P.reduction (P.integralEquiv a)).val = _
  rw [Panel.Place.reduction,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]
  change P.red.mapMatrix (1+X) = _
  rw [map_add,map_one]

end Census

end BUFM.LLC
end

end


-- JDigitLift
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic Mackey Isobaric.Chamber
namespace Census
variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    {c : Blocks ι E}
    {L M : Subgroup (c.group P)}
    {R : ι → ι → Prop} {i : ι}

variable (H : Pattern c L R) (i : ι)

theorem Pattern.row_onto :
    Function.Surjective (fun g : L ↦ fun j : {j // R i j} ↦
      (reduce H g⁻¹).val i j.val) := by
  intro x
  choose v hv using fun j ↦ P.onto (x j)
  let X : Matrix ι ι P.O := Matrix.of fun a b ↦
    if a=i then if h : R i b then v ⟨b,h⟩ else 0 else 0
  have hx (a b : ι) (h : ¬R a b) : X a b = 0 := by
    by_cases ha : a=i
    · subst a; simp [X,h]
    simp [X,ha]
  have hh : X*X = 0 := by
    apply Matrix.ext
    intro a b
    rw [Matrix.mul_apply,Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k=i
    · subst k
      by_cases ha : a=i
      · subst a
        rw [hx _ _ (fun h ↦ lt_irrefl _ (H.strict _ _ h)),zero_mul]
      simp [X,ha]
    simp [X,hk]
  obtain ⟨g,hg⟩ := H.of_entries X hx hh
  refine ⟨g⁻¹,?_⟩
  funext j
  dsimp only
  have he : i ≠ j.val := ne_of_apply_ne c.tag (H.strict _ _ j.prop).ne
  rw [inv_inv,hg,Matrix.add_apply,Matrix.one_apply_ne he,zero_add]
  change P.red (X _ _) = _
  simp [X,j.prop,hv]

theorem Pattern.col_onto :
    Function.Surjective (fun g : L ↦ fun j : {j // R j i} ↦
      (reduce H g).val j.val i) := by
  intro x
  choose v hv using fun j ↦ P.onto (x j)
  let X : Matrix ι ι P.O := Matrix.of fun a b ↦
    if b=i then if h : R a i then v ⟨a,h⟩ else 0 else 0
  have hx (a b : ι) (h : ¬R a b) : X a b = 0 := by
    by_cases hb : b=i
    · subst b; simp [X,h]
    simp [X,hb]
  have hh : X*X = 0 := by
    apply Matrix.ext
    intro a b
    rw [Matrix.mul_apply,Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k=i
    · subst k
      by_cases hb : b=i
      · subst b
        rw [hx i i (fun h ↦ lt_irrefl _ (H.strict _ _ h)),mul_zero]
      simp [X,hb]
    simp [X,hk]
  obtain ⟨g,hg⟩ := H.of_entries X hx hh
  refine ⟨g,?_⟩
  funext j
  dsimp only
  have he : j.val ≠ i := ne_of_apply_ne c.tag (H.strict _ _ j.prop).ne
  rw [hg,Matrix.add_apply,Matrix.one_apply_ne he,zero_add]
  change P.red (X _ _) = _
  simp [X,j.prop,hv]

end Census

end BUFM.LLC
end

end


-- JFlagIndex
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic Mackey Isobaric.Chamber
namespace Census
variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    {c : Blocks ι E}
    {L M : Subgroup (c.group P)}
    {R : ι → ι → Prop} {i : ι}

variable (H : Pattern c L R) (i : ι)

theorem Pattern.row_index
    (he : ∀ g : L, g.val ∈ M ↔ ∀ a, (reduce H g).val i a = (1 : Matrix ι ι P.K) i a) :
    M.relindex L = Fintype.card P.K ^ Fintype.card {j // R i j} := by
  have hf (g h : L) : g.val⁻¹ * h.val ∈ M ↔
      (fun j : {j // R i j} ↦ (reduce H g⁻¹).val i j.val) =
      (fun j : {j // R i j} ↦ (reduce H h⁻¹).val i j.val) := by
    change (g⁻¹*h).val ∈ M ↔ _
    rw [he,map_mul,map_inv,row_eq]
    simp only [← map_inv]
    constructor
    · exact fun hh ↦ funext fun j ↦ hh _
    intro hh a
    by_cases ha : R i a
    · exact congrFun hh ⟨a,ha⟩
    rw [H.off _ _ _ ha,H.off _ _ _ ha]
  rw [relindex_of_fibres _ (H.row_onto i) hf, Nat.card_eq_fintype_card,Fintype.card_fun]

theorem Pattern.col_index
    (he : ∀ g : L, g.val ∈ M ↔ ∀ a, (reduce H g).val a i = (1 : Matrix ι ι P.K) a i) :
    M.relindex L = Fintype.card P.K ^ Fintype.card {j // R j i} := by
  have hf (g h : L) : g.val⁻¹ * h.val ∈ M ↔
      (fun j : {j // R j i} ↦ (reduce H g).val j.val i) =
      (fun j : {j // R j i} ↦ (reduce H h).val j.val i) := by
    change (g⁻¹*h).val ∈ M ↔ _
    rw [he,map_mul,map_inv,column_eq]
    constructor
    · exact fun hh ↦ funext fun j ↦ hh _
    intro hh a
    by_cases ha : R a i
    · exact congrFun hh ⟨a,ha⟩
    rw [H.off _ _ _ ha,H.off _ _ _ ha]
  rw [relindex_of_fibres _ (H.col_onto i) hf,Nat.card_eq_fintype_card,Fintype.card_fun]

end Census

end BUFM.LLC
end

end


-- JAxis
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic Mackey Isobaric.Chamber
namespace Census
variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    {c : Blocks ι E}
    {L M : Subgroup (c.group P)}
    {R : ι → ι → Prop} {i : ι}

theorem step_complement (P : Panel.Place.{u}) (I : Finset ι) :
    step P Iᶜ = scalarElement ι P.F P.uniformizer * (step P I)⁻¹ := by
  apply mul_right_cancel (b:=step P I)
  rw [inv_mul_cancel_right,step,step,← map_mul]
  have hh : vector P Iᶜ * vector P I = fun _ ↦ P.uniformizer := by
    funext j
    by_cases hj : j ∈ I <;> simp [vector,hj]
  rw [hh]
  exact Units.ext rfl

theorem inverse_step (g : GL ι P.F) (I : Finset ι) :
    step P I * g * (step P I)⁻¹ =
      (step P Iᶜ)⁻¹ * g * step P Iᶜ := by
  rw [step_complement,_root_.mul_inv_rev,inv_inv,mul_assoc (step P I) _ g]
  simp only [mul_assoc]
  have hh : scalarElement ι P.F P.uniformizer * g = g * scalarElement ι P.F P.uniformizer :=
    Units.ext (Matrix.scalar_commute P.π (fun _ ↦ Commute.all _ _) g.val).eq
  rw [← mul_assoc g,← hh]
  group

theorem step_test (g : P.hyp ι) (I : Finset ι) :
    (step P I)⁻¹ * g.val * step P I ∈ P.hyp ι ↔
    ∀ i ∈ I, ∀ j ∉ I, (P.reduction g).val i j = 0 := by
  rw [same_step,← move_le]
  exact ⟨fun h ↦ h.le,fun h ↦ Submodule.eq_of_le_of_finrank_eq h (move_dim _ _)⟩

variable (H : Pattern c L R) {x : c.group P} (i : ι)

theorem Pattern.test (g : L) (I : Finset ι)
    (he : (x.val⁻¹*g.val.val*x.val) = (step P I)⁻¹*g.val.val*step P I) :
    g.val ∈ carry x L ↔ ∀ a ∈ I, ∀ j ∉ I, (reduce H g).val a j = 0 := by
  change x⁻¹*g.val*(x⁻¹)⁻¹ ∈ L ↔ _
  rw [inv_inv,H.rule, and_iff_left,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,he]
  · exact step_test (liftHyp H g) I
  intro a j h
  rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,he,coordinate,
    ((H.rule _).mp g.prop).2 a j h]
  by_cases ha : a=j
  · subst a
    rw [Matrix.one_apply_eq,mul_one,inv_mul_cancel₀ (vector P I _).ne_zero]
  rw [Matrix.one_apply_ne ha,mul_zero,zero_mul]

theorem Pattern.test_row (g : L) (he : x.val = step P {i}) :
    g.val ∈ carry x L ↔ ∀ a, (reduce H g).val i a = (1 : Matrix ι ι P.K) i a := by
  rw [H.test _ {i} (by rw [he])]
  simp only [Finset.mem_singleton,forall_eq]
  constructor
  · intro h a
    by_cases ha : a=i
    · subst a; rw [H.diagonal,Matrix.one_apply_eq]
    rw [h _ ha,Matrix.one_apply_ne (Ne.symm ha)]
  intro h a ha
  rw [h,Matrix.one_apply_ne (Ne.symm ha)]

theorem Pattern.test_col (g : L) (he : x.val = step P {i}) :
    g.val ∈ carry x⁻¹ L ↔ ∀ a, (reduce H g).val a i = (1 : Matrix ι ι P.K) a i := by
  rw [H.test _ ({i}ᶜ) (by rw [Subgroup.coe_inv,inv_inv,he,inverse_step])]
  simp only [Finset.mem_compl,Finset.mem_singleton,not_not,forall_eq]
  constructor
  · intro h a
    by_cases ha : a=i
    · subst a; rw [H.diagonal,Matrix.one_apply_eq]
    rw [h _ ha,Matrix.one_apply_ne ha]
  intro h a ha
  rw [h,Matrix.one_apply_ne ha]

end Census

end BUFM.LLC
end

end


-- JAxisMass
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic Mackey Isobaric.Chamber
namespace Census
variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    {c : Blocks ι E}
    {L M : Subgroup (c.group P)}
    {R : ι → ι → Prop} {i : ι}

variable [CharZero K] (H : Pattern c L R)

def weight (R : ι → ι → Prop) (i : ι) : ℤ :=
  (Fintype.card {j // R j i} : ℤ) - (Fintype.card {j // R i j} : ℤ)

include H in
theorem Pattern.axis (T : PanelTopology P) {x : c.group P} (he : x.val = step P {i}) :
    volume K (carry x L) L = (Fintype.card P.K : K) ^ (weight R i) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  have hh : L.relindex (carry x L) = (carry x⁻¹ L).relindex L := by
    rw [← carry_relindex (L:=L) (M:=carry x L) x⁻¹,← carry_mul,inv_mul_cancel,carry_one]
  rw [volume,hh,H.col_index i (fun g ↦ H.test_col i g he),
    H.row_index i (fun g ↦ H.test_row i g he),
    Nat.cast_pow,Nat.cast_pow,weight,zpow_sub₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'),
    zpow_natCast,zpow_natCast]

theorem full_pattern (c : Blocks ι E) (P : Panel.Place.{u}) :
    Pattern c (lattice c P) (fun x y ↦ c.tag x < c.tag y) := by
  refine ⟨fun _ _ ↦ id,fun g ↦ ?_⟩
  constructor
  · rintro ⟨hg,h⟩
    obtain ⟨ho,hd⟩ := (c.entry_rule g.val).mp hg
    refine ⟨h,fun x y he ↦ ?_⟩
    by_cases hxy : x=y
    · subst y
      rw [hd,Matrix.one_apply_eq]
    rw [ho _ _ (le_of_not_gt he) (Ne.symm hxy),Matrix.one_apply_ne hxy]
  rintro ⟨h,hg⟩
  refine ⟨(c.entry_rule _).mpr ⟨?_,?_⟩,h⟩
  · exact fun x y he hy ↦ (hg _ _ (not_lt.mpr he)).trans (Matrix.one_apply_ne hy.symm)
  exact fun x ↦ (hg x x (lt_irrefl _)).trans (Matrix.one_apply_eq _)

end Census

end BUFM.LLC
end

end


-- JIntersection
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

open Census Isobaric.Chamber

def compatible (x y : ι) :=
  c.tag x < c.tag y ∧ b.tag (σ x) ≤ b.tag (σ y)

theorem smaller_pattern (P : Panel.Place.{u}) :
    Pattern c (overlap b c σ P ⊓ lattice c P) (compatible b c σ) := by
  refine ⟨fun _ _ h ↦ h.1,fun g ↦ ?_⟩
  constructor
  · rintro ⟨hg,h⟩
    obtain ⟨hi,hs⟩ := ((full_pattern c P).rule g).mp h
    refine ⟨hi,fun x y he ↦ ?_⟩
    by_cases hl : c.tag x < c.tag y
    · have hh := lt_of_not_ge fun hh ↦ he ⟨hl,hh⟩
      change Cells.weyl σ * g.val * (Cells.weyl σ)⁻¹ ∈ b.group P at hg
      rw [← Cells.weyl_conjugate σ _ x y,hg hh,Matrix.one_apply_ne (ne_of_apply_ne c.tag hl.ne)]
    exact hs x y hl
  rintro ⟨hi,h⟩
  refine ⟨?_,((full_pattern c P).rule g).mpr ⟨hi,fun x y hh ↦ h x y
    (fun hh' ↦ hh hh'.1)⟩⟩
  change Cells.weyl σ * g.val * (Cells.weyl σ)⁻¹ ∈ b.group P
  intro x y he
  obtain ⟨x,rfl⟩ := σ.surjective x
  obtain ⟨y,rfl⟩ := σ.surjective y
  rw [Cells.weyl_conjugate,h x y (fun hh ↦ (not_le.mpr he) hh.2),
    Matrix.one_apply_ne (ne_of_apply_ne (fun a ↦ b.tag (σ a)) he.ne')]

theorem ratio_axis [CharZero K] (T : PanelTopology P) {x : overlap b c σ P} {i : ι}
    (he : x.val.val = step P {i}) :
    ratio b c σ K T x = (Fintype.card P.K : K) ^
      (weight (fun x y ↦ c.tag x < c.tag y) i - weight (compatible b c σ) i) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  rw [ratio_apply,mass,← carry_inf x,(full_pattern c P).axis T he,
    (smaller_pattern b c σ P).axis T he,zpow_sub₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

#print axioms ratio_axis

end BUFM.LLC
end

end


-- JBalance
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

open Census Isobaric.Chamber

def direction (R : ι → ι → Prop) (x y : ι) : ℤ :=
  (if R y x then 1 else 0) - (if R x y then 1 else 0)

theorem weight_sum (R : ι → ι → Prop) (x : ι) : weight R x = ∑ y, direction R x y := by
  simp only [direction,weight,Fintype.card_subtype,Finset.sum_sub_distrib,Finset.sum_boole]

def ahead (c : Blocks ι E) (x y : ι) := c.tag x < c.tag y

theorem direction_balance (m : Reorders b c σ) (x y : ι) :
    direction (ahead c) x y + direction (ahead b) (σ x) (σ y) =
      2 * direction (compatible b c σ) x y := by
  have ht : c.tag x = c.tag y ↔ b.tag (σ x) = b.tag (σ y) := by
    rw [m.tag,m.tag,m.perm.apply_eq_iff_eq]
  unfold direction ahead compatible
  by_cases he : c.tag x = c.tag y
  · simp [he,ht.mp he]
  rcases lt_or_gt_of_ne he with hx|hx <;> rcases lt_or_gt_of_ne (mt ht.mpr he) with hy|hy <;>
    simp [hx,hy,hx.le,hy.le,not_le.mpr hx,not_le.mpr hy,not_lt.mpr hx.le,not_lt.mpr hy.le] <;>
    norm_num

theorem balance (m : Reorders b c σ) (x : ι) :
    weight (ahead c) x + weight (ahead b) (σ x) =
      2 * weight (compatible b c σ) x := by
  rw [weight_sum,weight_sum,weight_sum,← Equiv.sum_comp σ (direction (ahead b) (σ x)),
    ← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ direction_balance b c σ m x y

theorem weight_blocks (x : ι) :
    weight (ahead c) x = ∑ j, ((if j < c.tag x then (Fintype.card (E j) : ℤ) else 0) -
      (if c.tag x < j then (Fintype.card (E j) : ℤ) else 0)) := by
  rw [weight_sum,← Equiv.sum_comp c.e.symm,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he (y : E j) : c.tag (c.e.symm ⟨j,y⟩) = j := c.tag_row _ _
  simp only [direction,ahead,he,Finset.sum_const,Finset.card_univ]
  split_ifs <;> simp

end BUFM.LLC
end

end


-- JDegreeAxis
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

open Census Isobaric.Chamber

theorem at_one_index (r : J → ℕ) (k : J) :
    modulusDegree r (fun j ↦ if j=k then 1 else 0) =
      ∑ j, ((if j < k then (r j : ℤ) else 0) - (if k < j then (r j : ℤ) else 0)) := by
  have h (i j : J) :
      (if i < j then (r i:ℤ) * (if j=k then 1 else 0) - (r j:ℤ)*(if i=k then 1 else 0)
        else 0) =
        (if j=k then if i < k then (r i:ℤ) else 0 else 0) -
        (if i=k then if k < j then (r j:ℤ) else 0 else 0) := by
    by_cases hi : i=k <;> by_cases hj : j=k
    · subst i; subst j; simp
    · subst i; by_cases h : k<j <;> simp [hj,h]
    · subst j; simp [hi]
    simp [hi,hj]
  simp only [modulusDegree,h,Finset.sum_sub_distrib]
  congr 1
  · simp
  rw [Finset.sum_comm]
  simp

theorem val_step {x : c.group P} {v : ι} (he : x.val = step P {v}) :
    c.valDet P d x = fun j ↦ if j = c.tag v then 1 else 0 := by
  have hm (j : J) : (c.project P j x).val =
      diagonal (fun y ↦ (vector P {v} (c.row j y)).val) := by
    ext y z
    change x.val.val (c.row j y) (c.row j z) = _
    rw [he,step,Panel.Place.torus_matrix]
    by_cases hyz : y=z
    · subst y; simp
    rw [diagonal_apply_ne _ hyz,diagonal_apply_ne _ ((c.row j).injective.ne hyz)]
  have hh (j : J) : GeneralLinearGroup.det (c.project P j x) =
      if j = c.tag v then P.uniformizer else 1 := by
    apply Units.ext
    change (c.project P j x).val.det = _
    rw [hm,Matrix.det_diagonal]
    by_cases hj : j = c.tag v
    · obtain ⟨y,hy⟩ := c.exists_row hj.symm
      rw [if_pos hj,Fintype.prod_eq_single y]
      · simp [vector,hy]
      intro z hz
      have hn : c.row j z ≠ v := fun h ↦ hz ((c.row j).injective (h.trans hy.symm))
      simp [vector,hn]
    rw [if_neg hj,Units.val_one]
    apply Finset.prod_eq_one
    intro y _
    have hn : c.row j y ≠ v := fun h ↦ hj ((c.tag_row _ _).symm.trans (congrArg c.tag h))
    simp [vector,hn]
  funext j
  rw [valDet,hh]
  split <;> simp [d.uniformizer,d.toDiscrete.one]

theorem normalized_step {x : c.group P} {v : ι} (he : x.val = step P {v}) (a : J → ℤ) :
    c.normalize P d a x = Multiplicative.ofAdd (weight (ahead c) v + a (c.tag v)) := by
  change Multiplicative.ofAdd (normalizedDegree _ a (c.valDet P d x)) = _
  rw [val_step d c he,normalizedDegree,at_one_index,weight_blocks]
  simp [mul_ite]

end BUFM.LLC
end

end


-- JGenerate
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

open Census Isobaric.Chamber

include d in
theorem chars_equal (f g : GL ι P.F →* K)
    (h : ∀ x ∈ P.hyp ι, f x = g x) (h' : ∀ i : ι, f (step P {i}) = g (step P {i})) :
    ∀ x, f x = g x := by
  intro x
  obtain ⟨k,l,r,rfl⟩ := cartan d x
  rw [map_mul,map_mul,map_mul,map_mul,h _ k.prop,h _ l.prop]
  have hm : f (diagPower P r) = g (diagPower P r) := by
    let a := f.toHomUnits.comp (P.fullTorus ι)
    let b := g.toHomUnits.comp (P.fullTorus ι)
    apply congrArg (fun v : Kˣ ↦ v.val) (show a (fun i ↦ P.uniformizer ^ r i) =
      b (fun i ↦ P.uniformizer ^ r i) from ?_)
    rw [← Finset.univ_prod_mulSingle (fun i ↦ P.uniformizer ^ r i),map_prod,map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have he : Pi.mulSingle (f:=fun _ : ι ↦ P.Fˣ) i (P.uniformizer ^ r i) =
        (vector P {i}) ^ r i := by
      funext j
      by_cases hj : j=i
      · subst j
        simp [vector]
      simp [vector,hj,Pi.mulSingle_eq_of_ne hj]
    have hv : a (vector P {i}) = b (vector P {i}) := Units.ext (h' i)
    rw [he,map_zpow,map_zpow,hv]
  rw [hm]

theorem step_insert (P : Panel.Place.{u}) (j : J) (i : E j) :
    (c.insert P j (step P {i})).val = step P {c.row j i} := by
  apply Units.ext
  ext x y
  by_cases he : c.tag x = c.tag y
  · generalize hk : c.tag y = k
    obtain ⟨v,rfl⟩ := c.exists_row (he.trans hk)
    obtain ⟨z,rfl⟩ := c.exists_row hk
    change (c.project P k (c.insert P j (step P {i}))).val v z = _
    by_cases hj : k=j
    · subst k
      rw [c.at_insert]
      simp only [step,Panel.Place.torus_matrix,diagonal_apply,vector,Finset.mem_singleton,
        EmbeddingLike.apply_eq_iff_eq]
    have hn : c.row k v ≠ c.row j i := fun h ↦ hj (by simpa using congrArg c.tag h)
    rw [c.off_insert _ _ _ _ hj]
    simp only [Units.val_one,Matrix.one_apply,step,Panel.Place.torus_matrix,diagonal_apply,vector,
      Finset.mem_singleton,if_neg hn,EmbeddingLike.apply_eq_iff_eq]
  conv_rhs => rw [step,Panel.Place.torus_matrix,diagonal_apply_ne _ (ne_of_apply_ne c.tag he)]
  change blockDiagonal' (fun k ↦ (Pi.mulSingle (f:=fun k ↦ GL (E k) P.F)
    j (step P {i}) k).val) (c.e x) (c.e y) = 0
  rw [blockDiagonal'_apply]
  exact dif_neg he

include d in
theorem parabolic_chars (f g : c.group P →* K)
    (hu : ∀ x ∈ radicalIn c P, f x = g x)
    (hk : ∀ x : c.group P, x.val ∈ P.hyp ι → f x = g x)
    (hs : ∀ (v : ι) (x : c.group P), x.val = step P {v} → f x = g x) : f = g := by
  have h : f.comp (c.put P) = g.comp (c.put P) := by
    apply MonoidHom.pi_ext
    intro j x
    apply chars_equal d (f.comp (c.insert P j)) (g.comp (c.insert P j))
    · exact fun x hx ↦ hk _ (c.inside P j ⟨x,hx⟩)
    exact fun i ↦ hs _ _ (step_insert c P j i)
  apply MonoidHom.ext
  intro x
  let y := clipping c P x
  have he : f y = g y := DFunLike.congr_fun h (fun j ↦ c.project P j x)
  have hh : y⁻¹*x ∈ radicalIn c P := by
    apply (c.mem_unipotentPart (P:=P) _).mpr
    refine ⟨(y⁻¹*x).prop,fun j ↦ ?_⟩
    change c.project P j (y⁻¹*x) = 1
    rw [map_mul,map_inv,show c.project P j y = _ from clipping_corner c x j,inv_mul_cancel]
  simpa only [← map_mul,mul_inv_cancel_left] using
    (congrArg₂ (· * ·) he (hu _ hh))

end BUFM.LLC
end

end


-- JPermute
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

open Census Isobaric.Chamber

abbrev byBlocks (P : Panel.Place.{u}) (m : Reorders b c σ) :=
  (twistCross b c σ P).comp (m.sectionLevi P)

theorem byBlocks_val (m : Reorders b c σ) (g : c.group P) (x y : ι) :
    (byBlocks b c σ P m g).val.val (σ x) (σ y) =
      (clipping c P g).val.val x y := Cells.weyl_conjugate σ _ x y

theorem byBlocks_hyp (m : Reorders b c σ)
    {g : c.group P} (hg : g.val ∈ P.hyp ι) :
    (byBlocks b c σ P m g).val ∈ P.hyp ι := by
  have h (g : c.group P) (hg : g.val ∈ P.hyp ι) :
      integral P (byBlocks b c σ P m g).val := by
    intro u v
    obtain ⟨x,rfl⟩ := σ.surjective u
    obtain ⟨y,rfl⟩ := σ.surjective v
    rw [byBlocks_val,clipping_val]
    split
    · exact Panel.Place.hyp_entry hg _ _
    exact P.O.zero_mem
  apply hyp_iff.mpr
  refine ⟨h g hg,?_⟩
  rw [← Subgroup.coe_inv,← map_inv]
  exact h _ ((P.hyp ι).inv_mem hg)

theorem clip_hyp {g : c.group P} (hg : g.val ∈ P.hyp ι) :
    (clipping c P g).val ∈ P.hyp ι := by
  have h (g : c.group P) (hg : g.val ∈ P.hyp ι) :
      integral P (clipping c P g).val := by
    intro x y
    rw [clipping_val]
    split
    · exact Panel.Place.hyp_entry hg _ _
    exact P.O.zero_mem
  apply hyp_iff.mpr
  refine ⟨h g hg,?_⟩
  rw [← Subgroup.coe_inv,← map_inv]
  exact h _ ((P.hyp ι).inv_mem hg)

theorem clip_step {g : c.group P} {v : ι} (he : g.val = step P {v}) :
    (clipping c P g).val = step P {v} := by
  apply Units.ext
  ext x y
  rw [clipping_val,he]
  split
  · rfl
  next h =>
    rw [step,Panel.Place.torus_matrix,diagonal_apply_ne _ (ne_of_apply_ne c.tag h)]

theorem byBlocks_step (m : Reorders b c σ)
    {g : c.group P} {v : ι} (he : g.val = step P {v}) :
    (byBlocks b c σ P m g).val = step P {σ v} := by
  apply Units.ext
  ext u w
  obtain ⟨x,rfl⟩ := σ.surjective u
  obtain ⟨y,rfl⟩ := σ.surjective w
  rw [byBlocks_val,clip_step c he]
  simp only [step,Panel.Place.torus_matrix,diagonal_apply,vector,
    Finset.mem_singleton,Equiv.apply_eq_iff_eq]

theorem clip_trivial {g : c.group P} (hg : g ∈ radicalIn c P) :
    clipping c P g = 1 := by
  change c.put P (fun i ↦ c.project P i g) = _
  have he : (fun i ↦ c.project P i g) = 1 :=
    funext (fun i ↦ c.identity_blocks (P:=P) ⟨g.val,hg⟩ i)
  rw [he,map_one]

end BUFM.LLC
end

end


-- JScalar
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

open Census Isobaric.Chamber

variable [CharZero K] (T : PanelTopology P) (m : Reorders b c σ)

theorem ratio_hyp {x : overlap b c σ P} (hx : x.val.val ∈ P.hyp ι) :
    ratio b c σ K T x = 1 := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  have h (g u : c.group P) (hg : g.val ∈ P.hyp ι) (hu : u ∈ lattice c P) :
      g*u*g⁻¹ ∈ lattice c P :=
    ⟨(normal_unipotent c).conj_mem _ hu.1 g,
      (P.hyp ι).mul_mem ((P.hyp ι).mul_mem hg hu.2) ((P.hyp ι).inv_mem hg)⟩
  have he : carry x.val (lattice c P) = lattice c P := by
    ext y
    rw [carry_iff]
    constructor
    · intro hh
      simpa [mul_assoc] using h x.val _ hx hh
    intro hh
    simpa only [inv_inv] using h x.val⁻¹ y ((P.hyp ι).inv_mem hx) hh
  rw [ratio_apply,he,mass_self]

theorem normalize_hyp {x : b.group P} (hx : x.val ∈ P.hyp ι) :
    b.normalize P d a x = 1 := by
  change Multiplicative.ofAdd (normalizedDegree _ a (b.valDet P d x)) = 1
  rw [b.valDet_hyp _ _ _ hx,normalized_zero]
  rfl

theorem root_power (hμ : (μ (Multiplicative.ofAdd 2)).val = (Fintype.card P.K : K)) (z : ℤ) :
    (Fintype.card P.K : K) ^ z = (μ (Multiplicative.ofAdd (2*z))).val := by
  have he : (Multiplicative.ofAdd (2*z)) = (Multiplicative.ofAdd (2 : ℤ)) ^ z := by
    apply Multiplicative.toAdd.injective
    simp [smul_eq_mul,mul_comm]
  rw [he,map_zpow,Units.val_zpow_eq_zpow_val,hμ]

def normChar (P : Panel.Place.{u}) (d : P.Valuation) (a : I → ℤ) :
    b.group P →* K := (Units.coeHom K).comp (μ.comp (b.normalize P d a))

theorem scalar_equality (hμ : (μ (Multiplicative.ofAdd 2)).val = (Fintype.card P.K : K)) :
    (ratio b c σ K T).comp (m.sectionLevi P) *
      (normChar b μ P d a).comp (byBlocks b c σ P m) =
      normChar c μ P d (a ∘ m.perm) := by
  apply parabolic_chars d c
  · intro x hx
    have he : m.sectionLevi P x = 1 := Subtype.ext (clip_trivial c hx)
    change ratio b c σ K T (m.sectionLevi P x) *
      (μ (b.normalize P d a (twistCross b c σ P (m.sectionLevi P x)))).val =
      (μ (c.normalize P d (a ∘ m.perm) x)).val
    rw [he,norm_on_radical c d (a ∘ m.perm) ⟨x.val,hx⟩]
    simp
  · intro x hx
    change ratio b c σ K T (m.sectionLevi P x) *
      (μ (b.normalize P d a (byBlocks b c σ P m x))).val =
      (μ (c.normalize P d (a ∘ m.perm) x)).val
    rw [ratio_hyp b c σ T (x:=m.sectionLevi P x) (clip_hyp c hx),
      normalize_hyp b d a (byBlocks_hyp b c σ m hx),normalize_hyp c d _ hx]
    simp
  intro v x hx
  change ratio b c σ K T (m.sectionLevi P x) *
    (μ (b.normalize P d a (byBlocks b c σ P m x))).val =
    (μ (c.normalize P d (a ∘ m.perm) x)).val
  rw [ratio_axis b c σ T (x:=m.sectionLevi P x) (i:=v) (clip_step c hx),
    root_power μ hμ,normalized_step d b (byBlocks_step b c σ m hx),
    normalized_step d c hx,← Units.val_mul,← map_mul,m.tag]
  have he := balance b c σ m v
  change (μ (Multiplicative.ofAdd (2 * (weight (ahead c) v - weight (compatible b c σ) v) +
    (weight (ahead b) (σ v) + a (m.perm (c.tag v)))))).val = _
  congr 3
  dsimp only [Function.comp_apply]
  omega

#print axioms scalar_equality

end BUFM.LLC
end

end


-- PDiagonal
section




set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey


open PositiveBG.Hermitian Census Isobaric.Chamber
namespace Moduli

theorem dual_hyp (g : GL ι P.F) :
    PositiveBG.Hermitian.dual g ∈ P.hyp ι ↔ g ∈ P.hyp ι := dual_range _ _

theorem dual_axis {v : ι} :
    PositiveBG.Hermitian.dual (step P {v}) = (step P {v})⁻¹ := by
  apply inv_injective
  rw [inv_inv]
  apply Units.ext
  change (step P {v}).valᵀ = (step P {v}).val
  rw [step,Panel.Place.torus_matrix,Matrix.diagonal_transpose]

def parahoric (P : Panel.Place.{u}) := (P.hyp ι).subgroupOf (c.group P)

def levi (P : Panel.Place.{u}) :=
  ((parahoric c P).map (clipping c P)).map (c.group P).subtype

theorem levi_iff (x : GL ι P.F) : x ∈ levi c P ↔
    x ∈ P.hyp ι ∧ ∀ i j, c.tag i ≠ c.tag j → x.val i j = 0 := by
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    refine ⟨clip_hyp c hz,fun i j he ↦ ?_⟩
    change (clipping c P z).val.val i j = 0
    rw [clipping_val,if_neg he]
  rintro ⟨hx,he⟩
  let y : c.group P := ⟨x,fun _ _ h ↦ he _ _ h.ne'⟩
  refine ⟨y,⟨y,hx,?_⟩,rfl⟩
  apply Subtype.ext
  apply Units.ext
  ext i j
  rw [clipping_val]
  split
  · rfl
  exact (he _ _ (by assumption)).symm

theorem dual_levi (x : GL ι P.F) :
    PositiveBG.Hermitian.dual x ∈ levi c P ↔ x ∈ levi c P := by
  have h (x : GL ι P.F) (hx : x ∈ levi c P) : PositiveBG.Hermitian.dual x ∈ levi c P := by
    have hi := (levi_iff c x⁻¹).mp ((levi c P).inv_mem hx)
    exact (levi_iff c _).mpr ⟨(dual_hyp _).mpr ((levi_iff c _).mp hx).1,fun i j h ↦ hi.2 j i h.symm⟩
  exact ⟨fun hh ↦ (show PositiveBG.Hermitian.dual (PositiveBG.Hermitian.dual x) = x from
    flip_twice x) ▸ h _ hh,h x⟩

end Moduli

end BUFM.LLC
end

end


-- PReverse
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey


open PositiveBG.Hermitian Census Isobaric.Chamber
namespace Moduli

def rev : Blocks ιᵒᵈ (fun j : Jᵒᵈ ↦ E (OrderDual.ofDual j)) :=
  ⟨c.e,fun _ _ h ↦ c.sorted h⟩

theorem rev_mem (g : GL ι P.F) :
    PositiveBG.Hermitian.dual g ∈ (rev c).group P ↔ g ∈ c.group P := by
  constructor
  · intro hg
    have hi := ((rev c).group P).inv_mem hg
    intro i j h
    exact hi (i:=j) (j:=i) h
  intro hg
  have hi := (c.group P).inv_mem hg
  intro i j h
  exact hi (i:=j) (j:=i) h

def rev_map (P : Panel.Place.{u}) : c.group P →* (rev c).group P :=
  (PositiveBG.Hermitian.dual.toMonoidHom.comp (c.group P).subtype).codRestrict _
    (fun g ↦ (rev_mem c g.val).mpr g.prop)

theorem rev_proj (x : c.group P) (j : J) :
    (rev c).project P (OrderDual.toDual j) (rev_map c P x) =
    PositiveBG.Hermitian.dual (c.project P j x) := by
  apply Units.ext
  ext i k
  change (x.val⁻¹).val (c.row j k) (c.row j i) = ((c.project P j x)⁻¹).val k i
  rw [← map_inv]
  rfl

theorem rev_det (x : c.group P) (j : J) :
    (rev c).valDet P d (rev_map c P x) (OrderDual.toDual j) = -c.valDet P d x j := by
  have h : GeneralLinearGroup.det ((rev c).project P (OrderDual.toDual j) (rev_map c P x)) =
      GeneralLinearGroup.det (c.project P j x⁻¹) := by
    rw [rev_proj,map_inv (c.project P j)]
    exact Units.ext (Matrix.det_transpose _)
  rw [valDet,h,← valDet]
  have he := c.valDet_mul P d x x⁻¹ j
  rw [mul_inv_cancel,c.valDet_one] at he
  omega

theorem rev_degree (x : c.group P) :
    (rev c).normalize P d 0 (rev_map c P x) = c.normalize P d 0 x := by
  change Multiplicative.ofAdd (normalizedDegree _ _ _) = Multiplicative.ofAdd (normalizedDegree _ _ _)
  apply congrArg
  simp only [normalizedDegree,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,modulusDegree]
  rw [Finset.sum_comm]
  apply Fintype.sum_equiv (OrderDual.ofDual : Jᵒᵈ ≃ J)
  intro i
  apply Fintype.sum_equiv (OrderDual.ofDual : Jᵒᵈ ≃ J)
  intro j
  change (if OrderDual.ofDual i < OrderDual.ofDual j then _ else _) = _
  split
  · have hh (k : Jᵒᵈ) : (rev c).valDet P d (rev_map c P x) k = -c.valDet P d x (OrderDual.ofDual k) :=
      rev_det d c x _
    rw [hh,hh]
    ring
  rfl

end Moduli

end BUFM.LLC
end

end
