import CoreBatch10079
import LargeGaps
import CoreBatch10083
import CoreBatch10007
import CoreBatch00464


-- JQuotient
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


section
variable {K G V W : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {r : G →* End K V} {s : G →* End K W}
    {H : Subgroup G} {A : Submodule K V}

def subker (p : A →ₗ[K] W) : Submodule K V := (LinearMap.ker p).map A.subtype

theorem subker_mem (p : A →ₗ[K] W) (x : A) : x.val ∈ subker p ↔ p x = 0 := by
  constructor
  · rintro ⟨y,hy,h⟩
    rw [← show y = x from Subtype.ext h]
    exact hy
  exact fun h ↦ ⟨x,h,rfl⟩

variable {p : A →ₗ[K] W}

theorem subker_lt [Nontrivial W] (hp : Function.Surjective p) : subker p < A := by
  refine lt_of_le_of_ne ?_ ?_
  · rintro _ ⟨x,_,rfl⟩
    exact x.prop
  intro he
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  obtain ⟨x,rfl⟩ := hp w
  exact hw ((subker_mem _ _).mp (by rw [he]; exact x.prop))

theorem subker_stable (hA : Stable r A)
    (he : ∀ g x, p ⟨r g x.val,hA g _ x.prop⟩ = s g (p x)) :
    Stable r (subker p) := by
  rintro g _ ⟨x,hx,rfl⟩
  refine (subker_mem p ⟨_,hA g _ x.prop⟩).mpr ?_
  rw [he,LinearMap.mem_ker.mp hx,map_zero]

theorem delta_pull (hA : Stable r A) (hp : Function.Surjective p)
    (he : ∀ g x, p ⟨r g x.val,hA g _ x.prop⟩ = s g (p x))
    (hd : Delta s H = ⊤) : A ≤ subker p ⊔ Delta r H := by
  let B := (Delta r H).comap A.subtype
  have ha : Delta s H ≤ B.map p := by
    apply delta_le
    intro g hg x
    obtain ⟨y,rfl⟩ := hp x
    refine ⟨⟨r g y.val,hA g _ y.prop⟩-y,?_,?_⟩
    · exact diff r hg _
    · rw [map_sub,he]
  rw [hd,top_le_iff] at ha
  intro x hx
  let u : A := ⟨x,hx⟩
  obtain ⟨y,hy,he⟩ := show p u ∈ B.map p by rw [ha]; trivial
  exact Submodule.mem_sup.mpr ⟨_,(subker_mem p (u-y)).mpr (by rw [map_sub,he,sub_self]),
    y.val,hy,sub_add_cancel x y.val⟩

end

open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

theorem rad_of_rect {S : Set ι} {x : GL ι P.F} (h : Rectangular (P:=P) S x) :
    x ∈ radical S P.F := by
  apply radical_iff.mpr
  intro i j hij
  by_cases he : i=j
  · subst j
    rw [h.1 i,Matrix.one_apply_eq]
  rw [Matrix.one_apply_ne he]
  by_contra hn
  exact hij.elim (fun t ↦ t (h.2 _ _ he hn).1) (h.2 _ _ he hn).2

theorem cusp_radical (h : Factors.Cuspidal P r) {S : Set ι} (hs : ProperSet S) :
    Delta r (radical S P.F) = ⊤ := by
  obtain ⟨D,hD,g,hg⟩ := permute_unipotent P hs
  apply eq_top_iff.mpr
  intro x _
  have hz : r g⁻¹ x ∈ Delta r (D.d.unipotentPart P) :=
    (Submodule.Quotient.mk_eq_zero _).mp ((h D hD).elim _ _)
  have he := delta_norm (g:=g) (J:=radical S P.F)
    (fun a ha ↦ rad_of_rect (P:=P) (hg ⟨a,ha⟩)) hz
  rwa [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply] at he

end BUFM.LLC
end

end


-- JMember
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


variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z} {H : Subgroup G}

/-- A nonzero equivariant map on an invariant subspace. The last parameter permits
one to prescribe support or vanishing locally on the source of the map. -/
structure Member (r : G →* End K V) (t : G →* End K Z) (D : V → Prop := fun _ ↦ True) where
  A : Submodule K V
  stable : Stable r A
  p : V →ₗ[K] Z
  law : ∀ g x, x ∈ A → p (r g x) = t g (p x)
  ne : ∃ x ∈ A, p x ≠ 0
  prop : ∀ x ∈ A, D x

theorem through_map (L : V →ₗ[K] W) (p : V →ₗ[K] Z)
    (A : Submodule K V) (h : ∀ x ∈ A, L x = 0 → p x = 0) :
    ∃ q : W →ₗ[K] Z, ∀ x ∈ A, q (L x) = p x := by
  let a := L.comp A.subtype
  have hs : Function.Surjective a.rangeRestrict := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨b,hb⟩ := a.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  obtain ⟨q,hq⟩ := ((p.comp A.subtype).comp b).exists_extend
  refine ⟨q,fun x hx ↦ ?_⟩
  let v : A := ⟨x,hx⟩
  let y := a.rangeRestrict v
  have hy : L (b y).val = L x :=
    congrArg Subtype.val (LinearMap.congr_fun hb y)
  have hz := h ((b y).val-x) (A.sub_mem (b y).prop hx) (by rw [map_sub,hy,sub_self])
  rw [map_sub,sub_eq_zero] at hz
  exact (LinearMap.congr_fun hq y).trans hz

namespace Member
variable {D : V → Prop} {E : W → Prop} (M : Member r t D)

def pass (L : V →ₗ[K] W) (hl : ∀ g x, x ∈ M.A → L (r g x) = s g (L x))
    (hs : ∀ x ∈ M.A, E (L x)) (h : ∀ x ∈ M.A, L x = 0 → M.p x = 0) : Member s t E := by
  let q := (through_map L M.p M.A h).choose
  have he : ∀ x ∈ M.A, q (L x) = M.p x := (through_map L M.p M.A h).choose_spec
  refine ⟨M.A.map L,?_,q,?_,?_,?_⟩
  · rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_,M.stable g x hx,hl g x hx⟩
  · rintro g _ ⟨x,hx,rfl⟩
    rw [← hl g x hx,he _ (M.stable g x hx),he _ hx,M.law g x hx]
  · obtain ⟨x,hx,hn⟩ := M.ne
    exact ⟨L x,⟨x,hx,rfl⟩,by rwa [he _ hx]⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hs x hx

def narrow (B : Submodule K V) (hb : Stable r B) (hne : ∃ x ∈ M.A ⊓ B, M.p x ≠ 0) :
    Member r t D :=
  ⟨M.A ⊓ B,fun g x hx ↦ ⟨M.stable _ _ hx.1,hb g x hx.2⟩,M.p,
    fun g x hx ↦ M.law _ _ hx.1,hne, fun _ h ↦ M.prop _ h.1⟩

def restrict {U : Type u} [Group U] (u : U →* G) : Member (r.comp u) (t.comp u) D :=
  ⟨M.A,fun g ↦ M.stable (u g),M.p,fun g ↦ M.law (u g),M.ne,M.prop⟩

end Member

end BUFM.LLC
end

end


-- JRestriction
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


open Jacquet Jacquet.Parabolic Filter Topology
namespace Mackey
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {B N : Subgroup G} {w : G} {t : B →* End K V}

def Bounded (H : Subgroup G) (f : G → V) : Prop :=
  ∃ D : Set G, IsCompact D ∧ ∀ g, f g ≠ 0 → ∃ h ∈ H, ∃ x ∈ D, g = h*x

def cross (B N : Subgroup G) (w : G) : Subgroup N :=
  B.comap ((MulAut.conj w).toMonoidHom.comp N.subtype)

def move (B N : Subgroup G) (w : G) : cross B N w →* B :=
  (((MulAut.conj w).toMonoidHom.comp N.subtype).comp (cross B N w).subtype).codRestrict
    B fun x ↦ x.prop

def restrictAt (N : Subgroup G) (w : G) (t : B →* End K V) :
    smoothVectors t →ₗ[K] smoothVectors (t.comp (move B N w)) where
  toFun f := ⟨fun q ↦ f.val (w*q.val),by
    constructor
    · intro p g
      change f.val (w*(p.val.val*g.val)) = t (move B N w p) (f.val (w*g.val))
      rw [← f.prop.1]
      change _ = f.val (w*p.val.val*w⁻¹*(w*g.val))
      rw [mul_assoc _ w⁻¹,inv_mul_cancel_left,mul_assoc]
    · have ht : Tendsto (Subtype.val : N → G) (𝓝 1) (𝓝 1) := continuous_subtype_val.tendsto _
      filter_upwards [ht.eventually f.prop.2] with x hx
      intro q
      change f.val (w*(q.val*x.val)) = f.val (w*q.val)
      rw [← mul_assoc,hx]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_action (w : G) (t : B →* End K V) (q : N) (x : smoothVectors t) :
    restrictAt N w t (translate t q.val x) =
      translate (t.comp (move B N w)) q (restrictAt N w t x) := by
  apply Subtype.ext
  funext g
  exact congrArg x.val (mul_assoc w g.val q.val)

theorem restrict_zero (w : G) (t : B →* End K V) (x : smoothVectors t)
    (h : restrictAt N w t x = 0) (g : G)
    (hg : ∃ b ∈ B, ∃ n ∈ N, g = b * w * n) : x.val g = 0 := by
  obtain ⟨b,hb,n,hn,rfl⟩ := hg
  have hz : x.val (w*n) = 0 :=
    congrArg (fun f : smoothVectors (t.comp (move B N w)) ↦ f.val ⟨n,hn⟩) h
  rw [mul_assoc,x.prop.1 ⟨b,hb⟩,hz,map_zero]

def away (t : B →* End K V) (R : Set G) : Submodule K (smoothVectors t) :=
  ⨅ g : R, LinearMap.ker ((LinearMap.proj g.val).comp (smoothVectors t).subtype)

theorem away_iff {f : smoothVectors t} {R : Set G} :
    f ∈ away t R ↔ ∀ g ∈ R, f.val g = 0 :=
  (Submodule.mem_iInf _).trans ⟨fun h g hg ↦ h ⟨g,hg⟩,fun h g ↦ h _ g.prop⟩

theorem away_stable {R : Set G} (hr : ∀ g ∈ R, ∀ n ∈ N, g*n ∈ R) :
    Stable ((translate t).comp N.subtype) (away t R) :=
  fun n f hf ↦ away_iff.mpr fun g hg ↦ away_iff.mp hf _ (hr _ hg _ n.prop)

theorem induction_lc (f : smoothVectors t) : IsLocallyConstant f.val := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have ht : Tendsto (fun a : G ↦ g⁻¹*a) (𝓝 g) (𝓝 1) := by
    simpa using (continuous_const.mul continuous_id' : Continuous (fun a : G ↦ g⁻¹*a)).tendsto g
  filter_upwards [ht.eventually f.prop.2] with a ha
  simpa using ha g

end Mackey

end BUFM.LLC
end

end


-- JLayer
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


open Jacquet Jacquet.Parabolic Filter Topology
namespace Mackey
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {B N : Subgroup G} {w : G} {t : B →* End K V}

theorem bounded_restrict {D : Set G} (hD : IsCompact D) (hd : D ⊆ N)
    (x : smoothVectors t) (h : ∀ q : N, x.val (w*q.val) ≠ 0 →
      ∃ b ∈ B, ∃ n ∈ D, w*q.val = b*w*n) :
    Bounded (cross B N w) (restrictAt N w t x).val := by
  let E := (Subtype.val : N → G) ⁻¹' D
  have he : IsCompact E := by
    apply IsInducing.subtypeVal.isCompact_iff.mpr
    have hp : (Subtype.val : N → G) '' E = D := by
      ext g
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hx
      exact fun hg ↦ ⟨⟨g,hd hg⟩,hg,rfl⟩
    exact hp.symm ▸ hD
  refine ⟨E,he,?_⟩
  intro q hq
  obtain ⟨b,hb,n,hn,h'⟩ := h q hq
  let y : N := ⟨n,hd hn⟩
  refine ⟨q*y⁻¹,?_,y,hn,(inv_mul_cancel_right _ _).symm⟩
  change w*(q.val*n⁻¹)*w⁻¹ ∈ B
  rw [← mul_assoc,h',mul_inv_cancel_right,mul_inv_cancel_right]
  exact hb

namespace Cells

variable (C : Cells G I) {R : Set G} {i : I} {σ : C.B →* End K V}

theorem bounded (hB : Rect.CompactMod C.B) (hr : IsClosed R) (hs : C.stable R)
    (h : C.boundedAt R i) (x : smoothVectors σ)
    (hx : x ∈ away σ (R \ C.orbit i)) (hi : C.orbit i ⊆ R) :
    Bounded (cross C.B C.N (C.w i)) (restrictAt C.N (C.w i) σ x).val := by
  obtain ⟨M,hM,hp⟩ := hB
  let A := Function.support x.val
  have hc : IsClosed A := ((induction_lc x).isOpen_fiber 0).isClosed_compl
  have hn (b) (hb : b ∈ C.B) (g : G) (hg : b*g ∈ A) : g ∈ A := by
    intro hz
    apply hg
    rw [x.prop.1 ⟨b,hb⟩,hz,map_zero]
  have hA : R ∩ A ⊆ C.orbit i :=
    fun g hg ↦ Classical.byContradiction fun ht ↦ hg.2 (away_iff.mp hx g ⟨hg.1,ht⟩)
  obtain ⟨k,hk⟩ := C.compact_representatives h hr hs hM
    (fun g ↦ by
      obtain ⟨b,m,hm,hg⟩ := hp g
      exact ⟨_,b.prop,m,hm,hg⟩) hc hn hA
  apply bounded_restrict (C.compact k) (C.inside k)
  intro q hq
  exact hk ⟨hi ⟨1,C.B.one_mem,_,q.prop,by rw [one_mul]⟩,hq⟩

theorem stable_away (hs : C.stable R) :
    Stable ((translate σ).comp C.N.subtype) (away σ R) :=
  away_stable fun g hg n hn ↦ by simpa only [one_mul] using hs 1 C.B.one_mem n hn g hg

variable {ρ : C.N →* End K Z}

theorem orbit_layer (hB : Rect.CompactMod C.B) (hr : IsClosed R) (hs : C.stable R)
    (h : C.boundedAt R i)
    (M : Member ((translate σ).comp C.N.subtype) ρ)
    (hz : ∀ x ∈ M.A, x ∈ away σ R → M.p x = 0)
    (hn : ∃ x ∈ M.A ⊓ away σ (R \ C.orbit i), M.p x ≠ 0) :
    Nonempty (Member (translate (σ.comp (move C.B C.N (C.w i)))) ρ
      (fun x ↦ Bounded (cross C.B C.N (C.w i)) x.val)) := by
  let A := M.narrow _ (C.stable_away (C.remove hs i)) hn
  have hi : C.orbit i ⊆ R := by
    obtain ⟨x,hx,hx'⟩ := hn
    have he : x ∉ away σ R := fun hx'' ↦ hx' (hz x hx.1 hx'')
    rw [away_iff] at he
    push_neg at he
    obtain ⟨g,hg,hg'⟩ := he
    have hm : g ∈ C.orbit i := by
      by_contra hh
      exact hg' (away_iff.mp hx.2 g ⟨hg,hh⟩)
    intro y hy
    obtain ⟨b,hb,n,hn,rfl⟩ := C.transitive hm hy
    exact hs _ hb _ hn g hg
  refine ⟨A.pass (restrictAt C.N (C.w i) σ)
    (fun q x _ ↦ restrict_action _ _ _ _) (fun x hx ↦ C.bounded hB hr hs h x hx.2 hi) ?_⟩
  intro x hx hzero
  apply hz x hx.1
  apply away_iff.mpr
  intro g hg
  by_cases hg' : g ∈ C.orbit i
  · exact restrict_zero _ _ x hzero _ hg'
  exact away_iff.mp hx.2 _ ⟨hg,hg'⟩

theorem layer [T2Space G] [LocallyCompactSpace G] [Fintype I]
    (hB : Rect.CompactMod C.B)
    (M : Member ((translate σ).comp C.N.subtype) ρ) :
    ∃ i, Nonempty (Member (translate (σ.comp (move C.B C.N (C.w i)))) ρ
      (fun x ↦ Bounded (cross C.B C.N (C.w i)) x.val)) := by
  by_contra! h
  have he := C.reduce_by_orbits
    (fun R _ ↦ (∀ x ∈ M.A, x ∈ away σ R → M.p x = 0) → False)
    (fun _ hz ↦ by
      obtain ⟨x,hx,hx'⟩ := M.ne
      exact hx' (hz x hx (away_iff.mpr (by simp))))
    (fun R _ i _ hr hs hb ih hz ↦ by
      apply ih
      intro x hx ha
      by_contra hn
      exact h i (C.orbit_layer hB hr hs hb M hz ⟨x,⟨hx,ha⟩,hn⟩))
  apply he
  intro x _ hx
  have hz : x = 0 := Subtype.ext (funext fun g ↦ away_iff.mp hx g (Set.mem_univ _))
  rw [hz,map_zero]

end Cells

end Mackey

end BUFM.LLC
end

end


-- JUniform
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


open Jacquet Jacquet.Parabolic Filter Topology
namespace Mackey
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {B N : Subgroup G} {w : G} {t : B →* End K V}

def LocallyBounded (U : Subgroup G) : Prop :=
  ∀ D : Set G, IsCompact D → D ⊆ U → ∃ L : Subgroup G, L ≤ U ∧ IsCompact (L : Set G) ∧ D ⊆ L

theorem loc_elliptic {U : Subgroup G} (h : LocallyBounded U) : Elliptic U := by
  intro F hF
  obtain ⟨L,hl,hc,he⟩ := h F F.finite_toSet.isCompact hF
  exact ⟨L,hl,hc,fun _ ↦ @he _⟩

def slice (B L : Subgroup G) (g : G) : Subgroup B :=
  L.comap ((MulAut.conj g⁻¹).toMonoidHom.comp B.subtype)

theorem slice_iff {L : Subgroup G} {g : G} {u : B} :
    u ∈ slice B L g ↔ g⁻¹ * u.val * g ∈ L := by
  change g⁻¹ * u.val * g⁻¹⁻¹ ∈ L ↔ _
  rw [inv_inv]

theorem slice_compact {L : Subgroup G} (hB : IsClosed (B : Set G))
    (hL : IsCompact (L : Set G)) (g : G) :
    IsCompact (slice B L g : Set B) := by
  apply IsInducing.subtypeVal.isCompact_iff.mpr
  have he : (Subtype.val : B → G) '' (slice B L g : Set B) =
      (fun z ↦ g*z*g⁻¹) '' (L : Set G) ∩ B := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨_,slice_iff.mp hu,by group⟩,u.prop⟩
    rintro ⟨⟨z,hz,rfl⟩,hy⟩
    exact ⟨⟨_,hy⟩,slice_iff.mpr (by dsimp; simpa only [inv_mul_cancel_left,mul_assoc,
      inv_mul_cancel,mul_one] using hz),rfl⟩
  have hp : IsCompact ((Subtype.val : B → G) '' (slice B L g : Set B)) := by
    rw [he]
    exact (hL.image ((continuous_const.mul continuous_id).mul continuous_const)).inter_right hB
  exact hp

variable {U : Subgroup G}

theorem small_witness (hU : LocallyBounded U) [U.Normal]
    (D : Set G) (hc : IsCompact D) (f : smoothVectors t)
    (he : ∀ x, x ∈ Delta t (U.subgroupOf B)) :
    ∃ L : Subgroup G, L ≤ U ∧ IsCompact (L : Set G) ∧
      ∀ x ∈ D, f.val x ∈ Delta t (slice B L x) := by
  choose F hF hE using fun x ↦ finite_differences (he x)
  haveI := isCompact_iff_compactSpace.mp hc
  let A := Set.range (fun x : D ↦ f.val x)
  have ha : A.Finite := ((induction_lc f).comp_continuous
    (continuous_subtype_val (p:=fun x ↦ x ∈ D))).range_finite
  let E := ⋃ a ∈ A, (F a : Set B)
  have hf : E.Finite := ha.biUnion fun _ _ ↦ Finset.finite_toSet _
  let ϕ (z : G × B) := z.1⁻¹ * z.2.val * z.1
  have hϕ : Continuous ϕ := (continuous_fst.inv.mul
    (continuous_subtype_val.comp continuous_snd)).mul continuous_fst
  have hm : ϕ '' (D ×ˢ E) ⊆ U := by
    rintro _ ⟨⟨x,u⟩,⟨_,hu⟩,rfl⟩
    obtain ⟨a,_,ha⟩ := Set.mem_iUnion₂.mp hu
    have hk : u.val ∈ U := hF a _ ha
    simpa [ϕ] using Subgroup.Normal.conj_mem (inferInstance : U.Normal) _ hk x⁻¹
  obtain ⟨L,hl,hl',hL⟩ := hU _ ((hc.prod hf.isCompact).image hϕ) hm
  refine ⟨L,hl,hl',fun x hx ↦ hE _ _ ?_⟩
  intro y hy
  exact slice_iff.mpr (hL ⟨(x,y),⟨hx,Set.mem_iUnion₂.mpr
    ⟨f.val x,⟨⟨x,hx⟩,rfl⟩,hy⟩⟩,rfl⟩)

end Mackey

end BUFM.LLC
end

end


-- JKill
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


open Jacquet Jacquet.Parabolic Filter Topology
namespace Mackey
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {B N : Subgroup G} {w : G} {t : B →* End K V}

open Jacquet.Factors

variable {L U : Subgroup G}

theorem slice_transfer {x y : G} {b : B} {l : G} (hl : l ∈ L)
    (he : y*l = b.val*x) {v : V} (hv : v ∈ Delta t (slice B L x)) :
    t b v ∈ Delta t (slice B L y) := by
  apply delta_norm _ hv
  intro a ha
  rw [slice_iff] at ha ⊢
  have he' : y⁻¹*b.val = l*x⁻¹ := by
    apply mul_right_cancel (b:=x)
    rw [mul_assoc,← he, inv_mul_cancel_left,inv_mul_cancel_right]
  change y⁻¹*(b.val*a.val*b.val⁻¹)*y ∈ L
  convert L.mul_mem (L.mul_mem hl ha) (L.inv_mem hl) using 1
  calc
    _ = (y⁻¹*b.val)*a.val*(y⁻¹*b.val)⁻¹ := by group
    _ = _ := by rw [he']; group

theorem slice_all (f : smoothVectors t) {D : Set G}
    (hb : ∀ g, f.val g ≠ 0 → ∃ b ∈ B, ∃ x ∈ D, g = b*x)
    (hd : ∀ x ∈ D, f.val x ∈ Delta t (slice B L x))
    (g : G) {l : G} (hl : l ∈ L) : f.val (g*l) ∈ Delta t (slice B L g) := by
  by_cases h : f.val (g*l) = 0
  · rw [h]
    exact zero_mem _
  obtain ⟨b,hb,x,hx,he⟩ := hb _ h
  rw [he,f.prop.1 ⟨b,hb⟩]
  exact slice_transfer (b:=⟨b,hb⟩) hl he (hd _ hx)

variable [CharZero K]

theorem pointwise_zero (ht : LocallyFixed t) (hB : IsClosed (B : Set G))
    (hl : IsCompact (L : Set G)) (f : smoothVectors t)
    (hf : ∀ g, ∀ l ∈ L, f.val (g*l) ∈ Delta t (slice B L g)) :
    f ∈ Delta (translate t) L := by
  let r := (translate t).comp L.subtype
  obtain ⟨J,_,hJ⟩ := (induction_fixed t).compact _ hl f
  let M := J.normalCore
  letI := Fintype.ofFinite (L ⧸ M)
  let c := (Fintype.card (L ⧸ M) : K)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let a := total r M f
  have ha : a ∈ FixSpace r := average_fixed M fun g hg ↦ hJ _ (J.normalCore_le hg)
  have hz : a = 0 := by
    apply Subtype.ext
    funext g
    let U := slice B L g
    have hy : a.val g ∈ Delta t U := by
      change (total r M f).val g ∈ _
      rw [total,LinearMap.sum_apply,Submodule.coe_sum,Finset.sum_apply]
      exact Submodule.sum_mem _ (fun i _ ↦ hf g _ i.out.prop)
    apply fixed_injective (ht.compact _ (slice_compact hB hl g)) hy
    intro u
    let l : L := ⟨g⁻¹*u.val.val*g,slice_iff.mp u.prop⟩
    have hh : a.val (g*l.val) = a.val g :=
      congrArg (fun x : smoothVectors t ↦ x.val g) (ha l)
    change t u.val (a.val g) = a.val g
    rw [← a.prop.1]
    simpa only [l,mul_assoc,mul_inv_cancel_left] using hh
  have hd : a - c • f ∈ Delta (translate t) L := by
    have he : c • f = ∑ _ : L ⧸ M, f := by
      rw [Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
    unfold a
    rw [total,LinearMap.sum_apply,he,← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun i _ ↦ diff _ i.out.prop f
  rw [hz,zero_sub,Submodule.neg_mem_iff,Submodule.smul_mem_iff _ hc] at hd
  exact hd

end Mackey

end BUFM.LLC
end

end


-- JFibre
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


open Jacquet Jacquet.Parabolic Filter Topology
namespace Mackey
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {B N : Subgroup G} {w : G} {t : B →* End K V}

open Jacquet.Factors
variable {U : Subgroup G}

theorem blocked [CharZero K] [U.Normal]
    (hU : LocallyBounded U) (ht : LocallyFixed t) (hB : IsClosed (B : Set G))
    (hf : Delta t (U.subgroupOf B) = ⊤)
    (x : smoothVectors t) (hx : Bounded B x.val) :
    x ∈ Delta (translate t) U := by
  obtain ⟨D,hD,hd⟩ := hx
  obtain ⟨L,hL,hc,he⟩ := small_witness (B:=B) hU D hD x
    (fun _ ↦ by rw [hf]; exact Submodule.mem_top)
  exact delta_mono _ hL (pointwise_zero ht hB hc x (fun g _ ↦ slice_all _ hd he g))

variable {r : G →* End K V} {ρ : G →* End K W} {E : V → Prop}

theorem member_vanish [CharZero K]
    (hU : Elliptic U) (hr : LocallyFixed r) (hs : ∀ u ∈ U, ρ u = 1)
    (M : Member r ρ E) (x : V) (hx : x ∈ M.A)
    (hd : x ∈ Delta r U) : M.p x = 0 := by
  have hh : DeltaIn r U M.A ≤ LinearMap.ker M.p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,z,hz,rfl⟩
    change M.p (r u z-z) = 0
    rw [map_sub,M.law _ _ hz,hs _ hu,End.one_apply,sub_self]
  exact hh (hU.exact hr hx hd)

theorem fibre_not_zero [CharZero K] [U.Normal]
    (hU : LocallyBounded U) (ht : LocallyFixed t) (hB : IsClosed (B : Set G))
    (hs : ∀ u ∈ U, ρ u = 1)
    (M : Member (translate t) ρ (fun x ↦ Bounded B x.val)) :
    Delta t (U.subgroupOf B) ≠ ⊤ := by
  intro h
  obtain ⟨x,hx,hn⟩ := M.ne
  exact hn (member_vanish (loc_elliptic hU) (induction_fixed _) hs M x hx
    (blocked hU ht hB h _ (M.prop _ hx)))

theorem cross_closed (hB : IsClosed (B : Set G)) (N : Subgroup G) (w : G) :
    IsClosed (cross B N w : Set N) := by
  exact hB.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const :
    Continuous (fun g : N ↦ w*g.val*w⁻¹))

theorem move_continuous (B N : Subgroup G) (w : G) : Continuous (move B N w) :=
  Continuous.subtype_mk ((continuous_const.mul (continuous_subtype_val.comp
    continuous_subtype_val)).mul continuous_const) _

theorem move_fixed (N : Subgroup G) (w : G) (ht : LocallyFixed t) :
    LocallyFixed (t.comp (move B N w)) := by
  intro x
  exact ((move_continuous B N w).tendsto 1).eventually (by rw [map_one]; exact ht x)

theorem Cells.necessary [Fintype I] [T2Space G] [LocallyCompactSpace G]
    [CharZero K] (C : Cells G I) {σ : C.B →* End K V} {s : C.N →* End K W}
    {L : Subgroup C.N} [L.Normal] (hB : Rect.CompactMod C.B)
    (hL : LocallyBounded L) (hσ : LocallyFixed σ) (hs : ∀ u ∈ L, s u = 1)
    (M : Member ((translate σ).comp C.N.subtype) s) :
    ∃ i, Delta (σ.comp (move C.B C.N (C.w i)))
      (L.subgroupOf (cross C.B C.N (C.w i))) ≠ ⊤ := by
  obtain ⟨i,⟨m⟩⟩ := C.layer hB M
  exact ⟨i,fibre_not_zero hL (move_fixed _ _ hσ) (cross_closed C.closed _ _) hs m⟩

#print axioms Cells.necessary

end Mackey

end BUFM.LLC
end

end


-- JMemberDelta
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


variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z} {H : Subgroup G}

open Jacquet Jacquet.Factors
namespace Member
variable {E : V → Prop} (M : Member r s E)

def kernel := M.A ⊓ LinearMap.ker M.p

theorem kernel_lt : M.kernel < M.A := by
  obtain ⟨x,hx,hp⟩ := M.ne
  exact lt_of_le_of_ne inf_le_left fun he ↦ hp ((show x ∈ M.kernel by rw [he]; exact hx).2)

theorem kernel_stable : Stable r M.kernel := by
  intro g x hx
  refine ⟨M.stable g _ hx.1,?_⟩
  change M.p (r g x) = 0
  rw [M.law _ _ hx.1,LinearMap.mem_ker.mp hx.2,map_zero]

theorem pull_delta [TopologicalSpace G] [IsTopologicalGroup G] [CharZero K]
    (he : Elliptic H) (hs : LocallyFixed s) (hd : Delta s H = ⊤) :
    M.A ≤ M.kernel ⊔ Delta r H := by
  let C := M.A.map M.p
  let D := DeltaIn r H M.A
  have hm : DeltaIn s H C ≤ D.map M.p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,diffIn r hg hx,by rw [map_sub,M.law _ _ hx]⟩
  have hh : D ≤ M.A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,_,x,hx,rfl⟩
    exact M.A.sub_mem (M.stable _ _ hx) hx
  intro x hx
  obtain ⟨y,hy,he'⟩ := hm (he.exact hs (show M.p x ∈ C from ⟨x,hx,rfl⟩)
    (by rw [hd]; trivial))
  exact Submodule.mem_sup.mpr ⟨x-y,⟨M.A.sub_mem hx (hh hy),by
    change M.p (x-y) = 0
    rw [map_sub,he',sub_self]⟩,y,deltaIn_le hy,sub_add_cancel _ _⟩

end Member

theorem conjugate_delta (L : Subgroup G) (U : Subgroup G)
    {D : Submodule K V} (hv : ∀ g : G, ∀ x ∈ D, r g x ∈ D)
    (g a b : G) (h : g*a*(b*g)⁻¹ ∈ U) (hb : b ∈ L) {x : V} (hx : x ∈ D) :
    r g (r a x) - r g x ∈ Delta r U ⊔ DeltaIn r L D := by
  have he : r g (r a x) - r b (r g x) ∈ Delta r U := by
    simpa only [← End.mul_apply,← map_mul,inv_mul_cancel_right] using
      diff r h (r (b*g) x)
  exact Submodule.mem_sup.mpr ⟨_,he,_,diffIn r hb (hv _ _ hx),sub_add_sub_cancel ..⟩

end BUFM.LLC
end

end


-- JShift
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

variable {G W : Type u} [Group G] [AddCommGroup W] [Module K W]
  {ρ : G →* End K V} {τ : G →* End K W} {U : Subgroup G}
  {E : V → Prop} (M : Member ρ τ E) (f : GL ι P.F →* G)
  [Nonempty ι] [CharZero K] (e : K ≃+* ℂ) (T : PanelTopology P) (d : P.Valuation)
  (hρ : letI := T.top; letI := T.ring; LocallyFixed (ρ.comp f))
  (hτ : letI := T.top; letI := T.ring; LocallyFixed (τ.comp f))
  (hδ : ∀ S : Set ι, ProperSet S → Delta (τ.comp f) (radical S P.F) = ⊤)
  (hU : ∀ x ∈ M.A, x ∈ Delta ρ U → M.p x = 0)
  (hc : ∀ g : G, ∃ k : GL ι P.F, ∀ a : GL ι P.F, g * f (k⁻¹*a*k) * (f a * g)⁻¹ ∈ U)
include e d hρ hτ hδ hU hc

theorem shifting {S : Set ι} (hS : ProperSet S) :
    ∃ x ∈ M.A, x ∉ Delta ρ U ∧
      ∀ g : G, ρ g x ∈ Delta ρ U ⊔ DeltaIn ρ ((radical S P.F).map f) M.A := by
  letI := T.top
  letI := T.ring
  let r := ρ.comp f
  let N := M.restrict f
  have hv : Vanish P r M.kernel M.A :=
    fun S hS ↦ N.pull_delta (elliptic_radical T d S) hτ (hδ S hS)
  have hC : Stable r M.A := N.stable
  obtain ⟨L,hL,hz,hk,x,hx⟩ := hv.lift e N.kernel_stable hC M.kernel_lt T d hρ
  refine ⟨L x,hL x,fun he ↦ hx ⟨hL x,hU _ (hL x) he⟩,fun g ↦ ?_⟩
  obtain ⟨k,he⟩ := hc g
  let D := Delta ρ U ⊔ DeltaIn ρ ((radical S P.F).map f) M.A
  let p := (D.mkQ.comp (ρ g)).comp L
  let q := p.comp ((r k⁻¹).restrict (hC k⁻¹))
  have hu := (elliptic_radical T d S).restrict hρ M.kernel_lt.le (hv S hS)
  have hq (y : M.A) (hy : y.val ∈ M.kernel) : q y = 0 := by
    change D.mkQ (ρ g (L _)) = 0
    rw [hz _ (N.kernel_stable _ _ hy),map_zero,map_zero]
  have hf (u) (hu : u ∈ radical S P.F) (y : M.A) :
      q ⟨r u y.val,hC u _ y.prop⟩ = q y := by
    let z := (r k⁻¹).restrict (hC k⁻¹) y
    let a := k⁻¹*u*k
    have hj : a ∈ (height d ι).ker := by
      have hm := MonoidHom.mem_ker.mp (height_radical d S hu)
      unfold a
      rw [MonoidHom.mem_ker,map_mul,map_mul,hm,mul_one,map_inv,inv_mul_cancel]
    have hp : (r k⁻¹).restrict (hC k⁻¹) ⟨r u y.val,hC u _ y.prop⟩ =
        (⟨r a z.val,hC a _ z.prop⟩ : M.A) := by
      apply Subtype.ext
      change r k⁻¹ (r u y.val) = r (k⁻¹*u*k) (r k⁻¹ y.val)
      rw [← End.mul_apply,← End.mul_apply,← map_mul,← map_mul,mul_inv_cancel_right]
    dsimp only [q,p,LinearMap.comp_apply]
    rw [hp,← hk a hj]
    apply sub_eq_zero.mp
    rw [← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    refine (show _ ≤ D from le_rfl) ?_
    exact conjugate_delta ((radical S P.F).map f) U M.stable g (f a) (f u)
      (he u) ⟨_,hu,rfl⟩ (hL z)
  let y : M.A := ⟨r k x.val,hC k _ x.prop⟩
  have hy : (r k⁻¹).restrict (hC k⁻¹) y = x := by
    apply Subtype.ext
    change r k⁻¹ (r k x.val) = x.val
    rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
  have hr := delta_class_zero hC M.kernel_lt.le hu q hq hf y
  dsimp only [q,p,LinearMap.comp_apply] at hr
  rw [hy,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hr
  exact hr

end BUFM.LLC
end

end


-- JProjecting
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


open Jacquet Jacquet.Parabolic Filter Topology
namespace Mackey
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {B N : Subgroup G} {w : G} {t : B →* End K V}

open Jacquet.Factors
variable {U L R : Subgroup G}

def zeroBy (t : B →* End K V) (U : Subgroup G) (g : G) : Submodule K (smoothVectors t) where
  carrier := {f | ∀ u ∈ U, f.val (u*g) = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := by
    intro x y hx hy u hu
    change x.val _ + y.val _ = 0
    rw [hx u hu,hy u hu,add_zero]
  smul_mem' := by
    intro a x hx u hu
    change a • x.val _ = 0
    rw [hx u hu,smul_zero]

theorem zeroBy_iff {x : smoothVectors t} {g : G} :
    x ∈ zeroBy t U g ↔ ∀ u ∈ U, x.val (u*g) = 0 := Iff.rfl

theorem zeroBy_stable [U.Normal] {x : smoothVectors t} {g l : G} (hl : l ∈ U)
    (h : x ∈ zeroBy t U g) : translate t l x ∈ zeroBy t U g := by
  intro u hu
  change x.val (u*g*l) = 0
  have hm := U.mul_mem hu (Subgroup.Normal.conj_mem (inferInstance : U.Normal) _ hl g)
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using zeroBy_iff.mp h _ hm

variable [CharZero K]

theorem projected (hL : IsCompact (L : Set G)) (x : smoothVectors t) :
    ∃ y : smoothVectors t, y - x ∈ Delta (translate t) L ∧
      (∀ l ∈ L, translate t l y = y) ∧
      (∀ g, y.val g ≠ 0 → ∃ l ∈ L, x.val (g*l) ≠ 0) := by
  let r := (translate t).comp L.subtype
  obtain ⟨J,_,hJ⟩ := (induction_fixed t).compact _ hL x
  let M := J.normalCore
  letI := Fintype.ofFinite (L ⧸ M)
  let c := (Fintype.card (L ⧸ M) : K)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let a := total r M x
  have ha : a ∈ FixSpace r := average_fixed M fun g hg ↦ hJ _ (J.normalCore_le hg)
  have hd : a - c • x ∈ Delta (translate t) L := by
    have he : c • x = ∑ _ : L ⧸ M, x := by
      rw [Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
    unfold a
    rw [total,LinearMap.sum_apply,he,← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun i _ ↦ diff _ i.out.prop x
  refine ⟨c⁻¹ • a,?_,fun l hl ↦ ?_,fun g hg ↦ ?_⟩
  · have hh := (Delta (translate t) L).smul_mem c⁻¹ hd
    rwa [smul_sub,inv_smul_smul₀ hc] at hh
  · rw [map_smul,show translate t l a = a from ha ⟨l,hl⟩]
  by_contra! hz
  apply hg
  change c⁻¹ • (total r M x).val g = 0
  rw [total,LinearMap.sum_apply,Submodule.coe_sum,Finset.sum_apply]
  exact (congrArg (c⁻¹ • ·) (Finset.sum_eq_zero (fun i _ ↦ hz _ i.out.prop))).trans
    (smul_zero _)

end Mackey

end BUFM.LLC
end

end


-- JProper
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

theorem shorter_subgroup [∀ i, Nonempty (D i)] [Nontrivial I] :
    ∃ S : Set ι, ProperCut S ∧ radical S P.F ≤ b.unipotentPart P := by
  obtain ⟨i,j,h⟩ := exists_pair_lt I
  let x : D i := Classical.arbitrary _
  let y : D j := Classical.arbitrary _
  let S : Set ι := {c | b.tag c ≤ i}
  have hx : b.row i x ∈ S := by simp [S]
  have hy : b.row j y ∉ S := by simp [S,not_le.mpr h]
  refine ⟨S,⟨⟨⟨_,hx⟩,⟨_,hy⟩⟩,fun _ _ h₁ h₂ ↦ (b.sorted h₁).trans h₂⟩,?_⟩
  intro g hg
  apply (b.entry_rule _).mpr
  refine ⟨?_,(rectangular (P:=P) hg).1⟩
  intro c e hce hne
  have hz : c ∉ S ∨ e ∈ S := or_iff_not_imp_left.mpr fun hc ↦ hce.trans (not_not.mp hc)
  rw [radical_iff.mp hg _ _ hz,Matrix.one_apply_ne hne.symm]

theorem norm_on_radical (g : b.unipotentPart P) :
    b.normalize P d a ⟨g.val,b.contained P g.prop⟩ = 1 := by
  have he : b.valDet P d ⟨g.val,b.contained P g.prop⟩ = 0 := by
    funext i
    rw [valDet,b.identity_blocks g i,map_one,d.toDiscrete.one]
    rfl
  change Multiplicative.ofAdd (normalizedDegree _ a (b.valDet P d _)) = 1
  rw [he,normalized_zero]
  rfl

theorem tensor_on_radical (g : b.unipotentPart P) :
    b.tensor L s (b.normalize P d a) μ ⟨g.val,b.contained P g.prop⟩ = 1 := by
  change (μ (b.normalize P d a _)).val • PiTensorProduct.map (fun i ↦ s i (b.project P i _)) = _
  simp only [norm_on_radical b d a g,b.identity_blocks g,map_one,Units.val_one,one_smul,
    PiTensorProduct.map_one]

variable [∀ i, Nonempty (D i)] [Nontrivial I] [Nonempty ι] [CharZero K]

theorem normalized_jacquet (e : K ≃+* ℂ) (T : PanelTopology P) :
    letI := T.top
    letI := T.ring
    let t := b.tensor L s (b.normalize P d a) μ
    ∀ A C : Submodule K (smoothVectors t), Stable (translate t) A →
      Stable (translate t) C → A < C → ∃ S : Set ι, ProperCut S ∧
      ¬ C ≤ A ⊔ Delta (translate t) (radical S P.F) := by
  obtain ⟨S,hS,hs⟩ := shorter_subgroup (P:=P) b
  apply induced_jacquet e T d _ hS.1 (hs.trans (b.contained P))
  intro g hg x
  exact LinearMap.congr_fun (tensor_on_radical b L s d a μ ⟨g,hs hg⟩) x

theorem normalized_excludes (e : K ≃+* ℂ) (T : PanelTopology P) [Nontrivial V] :
    letI := T.top
    letI := T.ring
    let t := b.tensor L s (b.normalize P d a) μ
    ∀ A : Submodule K (smoothVectors t), ∀ hA : Stable (translate t) A,
      ∀ p : A →ₗ[K] V, Function.Surjective p →
      (∀ g (x : A), p ⟨translate t g x.val,hA g _ x.prop⟩ = r g (p x)) →
      ¬ Factors.Cuspidal P r := by
  letI := T.top
  letI := T.ring
  dsimp only
  intro A hA p hp he hc
  obtain ⟨S,hS,hs⟩ := normalized_jacquet b L s d a μ e T _ _ (subker_stable hA he) hA
    (subker_lt hp)
  exact hs (delta_pull hA hp he (cusp_radical hc hS.1))

#print axioms normalized_excludes

end BUFM.LLC
end

end


-- JStableCompact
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


open Jacquet Jacquet.Parabolic Filter Topology
namespace Mackey
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {B N : Subgroup G} {w : G} {t : B →* End K V}

open Jacquet.Factors
variable {U L R : Subgroup G}

variable [T2Space G] [U.Normal]

theorem compact_invariant (hU : LocallyBounded U) (hR : Elliptic R)
    {r : G} (hr : r ∈ R)
    {D : Set G} (hd : IsCompact D) (hD : D ⊆ U) :
    ∃ L : Subgroup G, L ≤ U ∧ IsCompact (L : Set G) ∧ D ⊆ L ∧
      ∀ x, r⁻¹*x*r ∈ L ↔ x ∈ L := by
  obtain ⟨C,hC,hc,h⟩ := hR {r} (by simpa using hr)
  have hh : r ∈ C := h _ (Finset.mem_singleton_self _)
  let f (a : G × G) := a.1*a.2*a.1⁻¹
  have hf : Continuous f := (continuous_fst.mul continuous_snd).mul continuous_fst.inv
  have hu : f '' ((C : Set G) ×ˢ D) ⊆ U := by
    rintro _ ⟨⟨c,d⟩,⟨_,hd⟩,rfl⟩
    exact Subgroup.Normal.conj_mem (inferInstance : U.Normal) _ (hD hd) c
  obtain ⟨L,hL,hl,h'⟩ := hU _ ((hc.prod hd).image hf) hu
  let M : Subgroup G := ⨅ c : C, L.comap (MulAut.conj c.val).toMonoidHom
  have hm (x : G) : x ∈ M ↔ ∀ c : C, c.val*x*c.val⁻¹ ∈ L := Subgroup.mem_iInf
  have he : M ≤ L := fun x hx ↦ by simpa using (hm x).mp hx 1
  have hclosed : IsClosed (M : Set G) := by
    change IsClosed {x : G | x ∈ M}
    simp only [hm,Set.setOf_forall]
    exact isClosed_iInter fun c ↦ hl.isClosed.preimage
      ((continuous_const.mul continuous_id).mul continuous_const)
  refine ⟨M,he.trans hL,hl.of_isClosed_subset hclosed he,fun x hx ↦ ?_,fun x ↦ ?_⟩
  · exact (hm x).mpr fun c ↦ h' ⟨(c.val,x),⟨c.prop,hx⟩,rfl⟩
  rw [hm,hm]
  constructor
  · intro hx c
    have hp := hx (c*⟨r,hh⟩)
    change c.val*r*(r⁻¹*x*r)*(c.val*r)⁻¹ ∈ L at hp
    convert hp using 1
    group
  intro hx c
  have hp := hx (c*⟨r,hh⟩⁻¹)
  change c.val*r⁻¹*x*(c.val*r⁻¹)⁻¹ ∈ L at hp
  convert hp using 1
  group

end Mackey

end BUFM.LLC
end

end


-- JSupport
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


open Jacquet Jacquet.Parabolic Filter Topology
namespace Mackey
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {B N : Subgroup G} {w : G} {t : B →* End K V}

open Jacquet.Factors
variable {U L R : Subgroup G}

/-- A continuous retraction with prescribed kernel preserving B. -/
structure Projection (B U : Subgroup G) where
  p : G →* G
  cont : Continuous p
  mem : ∀ x ∈ B, p x ∈ B
  kern : ∀ x, x ∈ U ↔ p x = 1
  idem : ∀ x, p (p x) = p x

theorem Projection.support (p : Projection B U)
    {x : smoothVectors t} (hb : Bounded B x.val) :
    ∃ D : Set G, IsCompact D ∧ D ⊆ U ∧
      ∀ g ∈ U, x.val g ≠ 0 → ∃ b ∈ B, ∃ d ∈ D, g = b*d := by
  obtain ⟨M,hM,hm⟩ := hb
  let f (d : G) := (p.p d)⁻¹*d
  refine ⟨f '' M,hM.image (p.cont.inv.mul continuous_id),?_,?_⟩
  · rintro _ ⟨d,_,rfl⟩
    apply (p.kern _).mpr
    simp [f,p.idem]
  intro g hg hh
  obtain ⟨b,hb,d,hd,rfl⟩ := hm _ hh
  have he := (p.kern _).mp hg
  rw [map_mul] at he
  have hh' : p.p d = (p.p b)⁻¹ := eq_inv_of_mul_eq_one_right he
  exact ⟨b*p.p d,B.mul_mem hb (hh'.symm ▸ B.inv_mem (p.mem _ hb)),f d,⟨d,hd,rfl⟩,
    by simp [f,mul_assoc]⟩

theorem fixed_eval {x : smoothVectors t} (hf : ∀ l ∈ L, translate t l x = x)
    {g : G} (h : ∀ z ∈ U, x.val z ≠ 0 → ∃ b ∈ B, ∃ d ∈ L, z = b*d)
    (hg : g ∈ U) (hx : x.val g ≠ 0)
    {r : B} (hr : t r = 1) (hl : ∀ y ∈ L, r.val⁻¹*y*r.val ∈ L) :
    x.val (g*r.val) = x.val g := by
  have he (l) (hl : l ∈ L) (a) : x.val (a*l) = x.val a :=
    congrArg (fun z : smoothVectors t ↦ z.val a) (hf _ hl)
  obtain ⟨b,hb,d,hd,rfl⟩ := h _ hg hx
  rw [show b*d*r.val = b*r.val*(r.val⁻¹*d*r.val) by group,he _ (hl _ hd),he _ hd,
    x.prop.1 ⟨b,hb⟩,eval_rule x r,hr,End.one_apply,eval_rule x ⟨b,hb⟩]

theorem fixed_sides [U.Normal] {x : smoothVectors t}
    (hf : ∀ l ∈ L, translate t l x = x)
    (h : ∀ z ∈ U, x.val z ≠ 0 → ∃ b ∈ B, ∃ d ∈ L, z = b*d)
    {r : B} (hr : t r = 1) (hl : ∀ y, r.val⁻¹*y*r.val ∈ L ↔ y ∈ L) :
    translate t r.val x - x ∈ zeroBy t U 1 := by
  intro g hg
  change x.val (g*1*r.val) - x.val (g*1) = 0
  rw [mul_one, sub_eq_zero]
  by_cases hx : x.val g ≠ 0
  · exact fixed_eval hf h hg hx hr (fun y ↦ (hl y).mpr)
  by_cases hy : x.val (g*r.val) ≠ 0
  · have hp : r.val⁻¹*g*r.val ∈ U := by
      simpa using Subgroup.Normal.conj_mem (inferInstance : U.Normal) _ hg r.val⁻¹
    have hh : x.val (g*r.val) = x.val (r.val⁻¹*g*r.val) := by
      have he := x.prop.1 r (r.val⁻¹*g*r.val)
      rw [hr,End.one_apply] at he
      simpa [mul_assoc] using he
    rw [hh] at hy ⊢
    have hi : t r⁻¹ = 1 := by rw [← one_mul (t _),← hr,← map_mul,mul_inv_cancel,map_one,hr]
    have hm : x.val (r.val⁻¹*g) = x.val g := by
      change x.val (r⁻¹.val*g) = _
      rw [x.prop.1,hi,End.one_apply]
    have he := fixed_eval hf h hp hy hi fun y hy ↦ by
      apply (hl _).mp
      simpa [mul_assoc] using hy
    change x.val (r.val⁻¹*g*r.val*r.val⁻¹) = _ at he
    rw [mul_inv_cancel_right,hm] at he
    exact he.symm
  rw [not_not.mp hx,not_not.mp hy]

end Mackey

end BUFM.LLC
end

end


-- JGlobalize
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


open Jacquet Jacquet.Parabolic Filter Topology
namespace Mackey
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {B N : Subgroup G} {w : G} {t : B →* End K V}

open Jacquet.Factors
variable {U L R : Subgroup G}

theorem local_enlarge (hU : Elliptic U) {x : smoothVectors t} {D : Set G} (hD : IsCompact D)
    (hx : ∀ g, x ∈ zeroBy t U g ⊔ Delta (translate t) U) :
    ∃ L : Subgroup G, L ≤ U ∧ IsCompact (L : Set G) ∧
      ∀ g ∈ D, x ∈ zeroBy t U g ⊔ Delta (translate t) L := by
  choose y hy z hz he using fun g ↦ Submodule.mem_sup.mp (hx g)
  let S (g : G) := {a | y g ∈ zeroBy t U a}
  have hs (g : G) : S g ∈ 𝓝 g := by
    have ht : Tendsto (fun a ↦ g⁻¹*a) (𝓝 g) (𝓝 1) :=
      by simpa using ((continuous_const (y:=g⁻¹)).mul continuous_id).tendsto g
    filter_upwards [ht.eventually (y g).prop.2] with a ha u hu
    simpa only [mul_assoc,mul_inv_cancel_left] using
      (ha (u*g)).trans (zeroBy_iff.mp (hy g) _ hu)
  obtain ⟨F,_,hf⟩ := hD.elim_nhds_subcover S fun g _ ↦ hs g
  choose E he' hk using fun g ↦ finite_differences (hz g)
  obtain ⟨L,hL,hc,hF⟩ := hU (F.biUnion E) fun i hi ↦ by
    obtain ⟨g,_,hi⟩ := Finset.mem_biUnion.mp hi
    exact he' g _ hi
  refine ⟨L,hL,hc,fun g hg ↦ ?_⟩
  obtain ⟨a,ha,hh⟩ := Set.mem_iUnion₂.mp (hf hg)
  exact Submodule.mem_sup.mpr ⟨_,hh,_,hk a L
    (fun i hi ↦ hF i (Finset.mem_biUnion.mpr ⟨a,ha,hi⟩)),he a⟩

theorem local_global [CharZero K] [U.Normal] (hU : Elliptic U)
    {x : smoothVectors t} (hb : Bounded B x.val)
    (hx : ∀ g, translate t g x ∈ zeroBy t U 1 ⊔ Delta (translate t) U) :
    x ∈ Delta (translate t) U := by
  obtain ⟨D,hD,hd⟩ := hb
  have hu (g : G) : x ∈ zeroBy t U g ⊔ Delta (translate t) U := by
    obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (hx g)
    refine Submodule.mem_sup.mpr ⟨translate t g⁻¹ y,?_,_,delta_norm (g:=g⁻¹)
      (fun a ha ↦ Subgroup.Normal.conj_mem (inferInstance : U.Normal) _ ha _) hz,?_⟩
    · intro u hu
      change y.val (u*g*g⁻¹) = 0
      simpa using zeroBy_iff.mp hy _ hu
    rw [← map_add,he,← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
  obtain ⟨L,hL,hc,hg⟩ := local_enlarge hU hD hu
  obtain ⟨y,hy,hf,hs⟩ := projected hc x
  have hm : y = 0 := by
    apply Subtype.ext
    funext a
    change y.val a = 0
    by_contra hn
    obtain ⟨l,hl,hl'⟩ := hs _ hn
    obtain ⟨b,hb,g,hg',he⟩ := hd _ hl'
    have hv : y ∈ zeroBy t U g := by
      by_contra hh
      apply fixed_separate ((induction_fixed t).compact L hc) (fun l hl _ hy ↦
        zeroBy_stable (hL hl) hy) hh hf
      rw [← sub_add_cancel y x]
      exact Submodule.add_mem _ (Submodule.mem_sup_right hy) (hg _ hg')
    have ha : y.val (a*l) = y.val a :=
      congrArg (fun z : smoothVectors t ↦ z.val a) (hf l hl)
    apply hn
    rw [← ha,he,y.prop.1 ⟨b,hb⟩,show y.val g = 0 from
      by simpa using zeroBy_iff.mp hv _ U.one_mem,map_zero]
  rw [hm,zero_sub,Submodule.neg_mem_iff] at hy
  exact delta_mono _ hL hy

end Mackey

end BUFM.LLC
end

end


-- JMask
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


open Jacquet Jacquet.Parabolic Filter Topology
namespace Mackey
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {B N : Subgroup G} {w : G} {t : B →* End K V}

open Jacquet.Factors
variable {U L R : Subgroup G}

variable [CharZero K] [T2Space G] [U.Normal]

theorem local_difference (hU : LocallyBounded U) (hR : Elliptic R)
    (p : Projection B U)
    {x : smoothVectors t} (hb : Bounded B x.val)
    {r : B} (hr : r.val ∈ R) (ht : t r = 1) :
    translate t r.val x - x ∈ zeroBy t U 1 ⊔ Delta (translate t) U := by
  obtain ⟨D,hd,hD,hs⟩ := p.support hb
  obtain ⟨L,hL,hc,he,hl⟩ := compact_invariant hU hR hr hd hD
  obtain ⟨y,hy,hf,h⟩ := projected hc x
  have hs' (z : G) (hz : z ∈ U) (hh : y.val z ≠ 0) :
      ∃ b ∈ B, ∃ d ∈ L, z = b*d := by
    obtain ⟨l,hm,h'⟩ := h z hh
    obtain ⟨b,hb,d,hd,hz⟩ := hs _ (U.mul_mem hz (hL hm)) h'
    exact ⟨b,hb,d*l⁻¹,L.mul_mem (he hd) (L.inv_mem hm),by rw [← mul_assoc,← hz,mul_inv_cancel_right]⟩
  have hv := fixed_sides hf hs' ht hl
  have hu := delta_mono _ hL hy
  have hy' := delta_norm (g:=r.val) (J:=U)
    (fun _ hm ↦ Subgroup.Normal.conj_mem (inferInstance : U.Normal) _ hm _) hu
  refine Submodule.mem_sup.mpr ⟨_,hv,_,(Delta (translate t) U).sub_mem hu hy',?_⟩
  rw [map_sub]
  abel

theorem second_forbidden (hU : LocallyBounded U) (hR : Elliptic R)
    (p : Projection B U) (hB : R ≤ B) (ht : ∀ r (hr : r ∈ R), t ⟨r,hB hr⟩ = 1)
    {A : Submodule K (smoothVectors t)} (hA : ∀ x ∈ A, Bounded B x.val)
    {x : smoothVectors t} (hx : x ∈ A)
    (h : ∀ g, translate t g x ∈ Delta (translate t) U ⊔ DeltaIn (translate t) R A) :
    x ∈ Delta (translate t) U := by
  apply local_global (loc_elliptic hU) (hA _ hx)
  have hh : DeltaIn (translate t) R A ≤ zeroBy t U 1 ⊔ Delta (translate t) U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,hr,z,hz,rfl⟩
    exact local_difference hU hR p (hA _ hz) hr (ht _ hr)
  exact fun g ↦ (sup_le le_sup_right hh) (h g)

#print axioms second_forbidden

end Mackey

end BUFM.LLC
end

end


-- JVolume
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


open Topology
namespace Mackey
variable {G K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [Field K] [CharZero K]
  {U B L M N R : Subgroup G}

structure Chunk (U L : Subgroup G) : Prop where
  le : L ≤ U
  compact : IsCompact (L : Set G)
  isOpen : IsOpen (L.subgroupOf U : Set U)

theorem Chunk.subopen (h : Chunk U L) (hm : M ≤ U) :
    IsOpen (L.subgroupOf M : Set M) :=
  h.isOpen.preimage (show Continuous (Subgroup.inclusion hm) from
    continuous_subtype_val.subtype_mk _)

theorem Chunk.inf (hl : Chunk U L) (hm : Chunk U M) : Chunk U (L ⊓ M) :=
  ⟨inf_le_of_left_le hl.le,hl.compact.inter_right hm.compact.isClosed,
    hl.isOpen.inter hm.isOpen⟩

theorem Chunk.cut (hl : Chunk U L) (hb : IsClosed (B : Set G)) : Chunk (B ⊓ U) (B ⊓ L) := by
  have he : (B ⊓ L).subgroupOf (B ⊓ U) = L.subgroupOf (B ⊓ U) := by
    ext x
    exact ⟨fun h ↦ h.2,fun h ↦ ⟨x.prop.1,h⟩⟩
  exact ⟨inf_le_inf_left _ hl.le,hl.compact.inter_left hb,by rw [he]; exact hl.subopen inf_le_right⟩

theorem Chunk.finite (hl : Chunk U L) (hm : Chunk U M) :
    Finite (M ⧸ L.subgroupOf M) := by
  letI := isCompact_iff_compactSpace.mp hm.compact
  exact Subgroup.quotient_finite_of_isOpen _ (hl.subopen hm.le)

theorem Chunk.ne (hl : Chunk U L) (hm : Chunk U M) : (L.relindex M : K) ≠ 0 := by
  letI := hl.finite hm
  exact Nat.cast_ne_zero.mpr (show 0 < Nat.card (M ⧸ L.subgroupOf M) from Nat.card_pos).ne'

def volume (K : Type u) [Field K] (L M : Subgroup G) : K :=
  (M.relindex L : K) / (L.relindex M : K)

theorem Chunk.volume_ne (hl : Chunk U L) (hm : Chunk U M) : volume K L M ≠ 0 :=
  div_ne_zero (hm.ne hl) (hl.ne hm)

theorem volume_self : volume K L L = 1 := by
  simp [volume]

theorem volume_mono (h : M ≤ L) : volume K L M = M.relindex L := by
  have he : L.relindex M = 1 := by
    rw [← Subgroup.inf_relindex_right,inf_eq_right.mpr h,Subgroup.relindex_self]
  simp [volume,he]

theorem volume_compare (hl : Chunk U L) (hm : Chunk U M) (hn : Chunk U N)
    (h₁ : N ≤ L) (h₂ : N ≤ M) :
    volume K L M = (N.relindex L : K) / (N.relindex M : K) := by
  rw [volume,← Subgroup.relindex_mul_relindex N (L ⊓ M) L (le_inf h₁ h₂) inf_le_left,
    ← Subgroup.relindex_mul_relindex N (L ⊓ M) M (le_inf h₁ h₂) inf_le_right,
    Subgroup.inf_relindex_left,Subgroup.inf_relindex_right,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_left _ _ (hn.ne (hl.inf hm))]

theorem Chunk.cocycle (hl : Chunk U L) (hm : Chunk U M) (hn : Chunk U N) :
    volume K L M * volume K M N = volume K L N := by
  have ht := (hl.inf hm).inf hn
  rw [volume_compare hl hm ht (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right),
    volume_compare hm hn ht (inf_le_left.trans inf_le_right) inf_le_right,
    volume_compare hl hn ht (inf_le_left.trans inf_le_left) inf_le_right,
    div_mul_div_cancel₀ (ht.ne hm)]

end Mackey

end BUFM.LLC
end

end
