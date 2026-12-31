import LRoot
import CoreBatch10093
import CoreBatch00278
import CoreBatch10079
import CoreBatch10099
import CoreBatch10102
import CoreBatch10105
import Mathlib.Data.Multiset.Count


-- LWall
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

open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG PositiveBG.PlaceRing
open Control.Steinberg
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.Journal.PartialFlags
variable {ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F] {P : Panel.Place.{u}}
    {i j : ι} {σ : Equiv.Perm ι}

open Filter Topology
variable (T : PanelTopology P) (l : Local.Factors P) {R : Set (GL ι P.F)}

theorem near_root (d : P.Valuation) (h : i ⋖ j) (w : GL ι P.F) {U : Set (GL ι P.F)}
    (ho : letI := T.top; IsOpen U) (hw : w ∈ U) :
    ∃ c : P.F, c ≠ 0 ∧ root h c * w ∈ U := by
  letI := T.top
  letI := T.ring
  letI := T.nonarch_gl ι
  have h₁ : (fun x ↦ x*w) ⁻¹' U ∈ 𝓝 (1 : GL ι P.F) :=
    (ho.preimage (continuous_id.mul continuous_const)).mem_nhds (by simpa)
  obtain ⟨V,hV⟩ := NonarchimedeanGroup.is_nonarchimedean _ h₁
  obtain ⟨m,hm⟩ := T.cofinal d V
  refine ⟨P.π^m,pow_ne_zero _ P.nonzero,hV (hm _ ?_)⟩
  intro a b
  rw [root_val,add_sub_cancel_left]
  split
  · exact ⟨1,P.O.one_mem,(mul_one _).symm⟩
  exact ⟨0,P.O.zero_mem,(mul_zero _).symm⟩

theorem relative_slide (h : i ⋖ j) (hd : σ.symm j < σ.symm i)
    (hr : letI := T.top; (chamber T l ι).stable R)
    {g : GL ι P.F} (hg : g ∈ parabolic P.F (erase i j)) (hn : g ∉ lower ι P.F)
    (hy : g * weyl ι P.F σ ∈ R) {c : P.F} (hc : c ≠ 0) :
    root h c * weyl ι P.F σ ∈ R := by
  let w := weyl ι P.F σ
  obtain ⟨t,ht⟩ := slide h hg hn hc
  let b := g * clearColumn h t * root h (-c)
  have he : b * root h c = g * clearColumn h t := by
    unfold b
    rw [mul_assoc,root_neg,mul_one]
  have hh := hr b⁻¹ ((lower _ _).inv_mem ht) _ (lower_after_w h hd t) _ hy
  change b⁻¹ * (g * w) * (w⁻¹ * clearColumn h t * w) ∈ R at hh
  have eq : b⁻¹ * (g*w) * (w⁻¹ * clearColumn h t * w) = root h c * w := by
    calc
      _ = b⁻¹ * (g * clearColumn h t) * w := by group
      _ = _ := by rw [← he,inv_mul_cancel_left]
  rwa [eq] at hh

theorem wall_at_rep (h : i ⋖ j) (hd : σ.symm j < σ.symm i)
    (hr : letI := T.top; (chamber T l ι).stable R)
    (hp : letI := T.top; (chamber T l ι).boundedAt R σ)
    {g : GL ι P.F} (hg : g ∈ parabolic P.F (erase i j))
    (hy : g * weyl ι P.F σ ∈ R) : g ∈ lower ι P.F := by
  letI := T.top
  let C := chamber T l ι
  let w := weyl ι P.F σ
  by_contra hn
  have hm : w ∈ C.orbit σ := ⟨1,C.B.one_mem,1,C.N.one_mem,by rw [one_mul,mul_one];rfl⟩
  obtain ⟨k,hk⟩ := hp w hm
  obtain ⟨c,hc,hc'⟩ := near_root T (Local.order l) h w isOpen_interior hk
  have hx := relative_slide T l h hd hr hg hn hy hc
  have ho := C.part σ k ((interior_subset hc').resolve_left (not_not.mpr hx))
  obtain ⟨b,hb,n,hn,he⟩ := ho
  exact root_not_orbit h hd hc hb hn he

theorem wall_injective (h : i ⋖ j) (hd : σ.symm j < σ.symm i)
    (hr : letI := T.top; (chamber T l ι).stable R)
    (hp : letI := T.top; (chamber T l ι).boundedAt R σ)
    {y : GL ι P.F} (hy : letI := T.top; y ∈ (chamber T l ι).orbit σ)
    {g : GL ι P.F} (hg : g ∈ parabolic P.F (erase i j)) (hgy : g * y ∈ R) :
    g ∈ lower ι P.F := by
  letI := T.top
  let C := chamber T l ι
  obtain ⟨b,hb,n,hn,rfl⟩ := hy
  have hgb : g*b ∈ parabolic P.F (erase i j) :=
    (parabolic P.F _).mul_mem hg (contains (erase_mono h) hb)
  have h' := hr 1 C.B.one_mem n⁻¹ (C.N.inv_mem hn) _ hgy
  rw [one_mul,← mul_assoc, mul_inv_cancel_right,← mul_assoc] at h'
  have hgb' := wall_at_rep T l h hd hr hp hgb h'
  simpa only [mul_inv_cancel_right] using
    (lower ι P.F).mul_mem hgb' ((lower ι P.F).inv_mem hb)

end BUFM.LLC
end

end


-- LBig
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

open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG PositiveBG.PlaceRing
open Control.Steinberg
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.Journal.PartialFlags
variable {ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F] {P : Panel.Place.{u}}
    {i j : ι} {σ : Equiv.Perm ι}

open Filter Topology
variable (T : PanelTopology P) (l : Local.Factors P) {R : Set (GL ι P.F)}
    {K : Type u} [Field K]

def Big (ι F : Type u) [Fintype ι] [LinearOrder ι] [Field F] : Set (GL ι F) :=
  {x | ∃ b ∈ lower ι F, ∃ n ∈ Nplus ι F, x = b*n}

theorem big_cell :
    letI := T.top
    (chamber T l ι).orbit 1 = Big ι P.F := by
  letI := T.top
  ext x
  change (∃ b ∈ lower ι P.F, ∃ n ∈ Nplus ι P.F, x = b * weyl ι P.F 1 * n) ↔ _
  simp only [map_one,mul_one]
  rfl

theorem big_bound :
    letI := T.top
    (chamber T l ι).boundedAt Set.univ 1 := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI := matrix_local_compact T ι
  let C := chamber T l ι
  have hc : C.captured Set.univ Finset.univ := by
    intro x _
    obtain ⟨σ,hσ⟩ := C.cover x
    exact ⟨_,Finset.mem_univ σ,hσ⟩
  obtain ⟨σ,_,k,x,hx,hp⟩ := C.find_piece isClosed_univ Set.univ_nonempty hc
  have hs : C.stable Set.univ := fun _ _ _ _ _ _ ↦ trivial
  have hb := C.across_orbit hs hx hp
  by_cases h : σ = 1
  · exact h ▸ hb
  obtain ⟨i,j,hij,hd⟩ := left_descent h
  have hm := wall_at_rep T l hij hd hs hb (root_step hij (1:P.F)) (Set.mem_univ _)
  have he := lower_iff.mp hm i j hij.lt
  rw [root_val,Matrix.one_apply_ne hij.lt.ne,zero_add,if_pos ⟨rfl,rfl⟩] at he
  exact (one_ne_zero he).elim

include l in
theorem big_open :
    letI := T.top
    IsOpen (Big ι P.F) := by
  letI := T.top
  letI := T.ring
  have h := (chamber T l ι).closed_complement isClosed_univ (big_bound T l)
  rw [big_cell,← Set.compl_eq_univ_diff] at h
  exact isClosed_compl_iff.mp h

theorem eliminate_one (h : i ⋖ j) (hd : σ.symm j < σ.symm i)
    (hR : letI := T.top; IsClosed R)
    (hr : letI := T.top; (chamber T l ι).stable R)
    (hp : letI := T.top; (chamber T l ι).boundedAt R σ) :
    letI := T.top
    ∀ f : Fl ι P.F K, (∀ y ∈ R \ (chamber T l ι).orbit σ, y ∉ Big ι P.F → f.val y = 0) →
      ∃ g : Fl ι P.F K, g ∈ Drop ι P.F K ∧ ∀ y ∈ R, y ∉ Big ι P.F → g.val y = f.val y := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI := T.nonarch_gl ι
  intro f hf
  let C := chamber T l ι
  let Q := parabolic P.F (erase i j)
  have hs : C.stable (R \ Big ι P.F) := by rw [← big_cell T l]; exact C.remove hr 1
  have h₁ : ∀ b ∈ lower ι P.F, ∀ y ∈ R \ Big ι P.F, b*y ∈ R \ Big ι P.F := by
    intro b hb y hy
    simpa only [mul_one] using hs b hb 1 C.N.one_mem y hy
  have h₂ (x y : GL ι P.F) (hx : x ∈ R) (hy : y ∈ C.orbit σ) (he : x*y⁻¹ ∈ Q) :
      f.val x = f.val y := by
    have hm := wall_injective T l h hd hr hp hy he (by rwa [inv_mul_cancel_right])
    simpa only [inv_mul_cancel_right] using lower_invariant f hm y
  have ht : ∀ x ∈ R \ Big ι P.F, ∀ y ∈ R \ Big ι P.F, x*y⁻¹ ∈ Q →
      f.val x = f.val y := by
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ he
    by_cases hxy : y ∈ C.orbit σ
    · exact h₂ x y hx hxy he
    by_cases hyx : x ∈ C.orbit σ
    · exact (h₂ y x hy hyx (by simpa using Q.inv_mem he)).symm
    rw [hf x ⟨hx,hyx⟩ hx',hf y ⟨hy,hxy⟩ hy']
  obtain ⟨g,hg,hv⟩ := extend_relative (Rect.lower_compact T (Local.order l) ι)
    (contains (erase_mono h)) (parabolic_closed _) (hR.inter (big_open T l).isClosed_compl) h₁ f ht
  obtain ⟨s,hs,hq⟩ := contains_step (E:=P.F) (erase_mono h) (erase_proper h)
  exact ⟨g,Submodule.subset_span ⟨s,hs,hg s hq⟩,fun y hy hn ↦ hv y ⟨hy,hn⟩⟩

def OnCell [TopologicalSpace F] (f : Fl ι F K) : Prop :=
  ∀ y, y ∉ Big ι F → f.val y = 0

include l in
theorem big_representative :
    letI := T.top
    ∀ f : Fl ι P.F K, ∃ g : Fl ι P.F K, f-g ∈ Drop ι P.F K ∧ OnCell g := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI := matrix_local_compact T ι
  intro f
  let C := chamber T l ι
  let Q (R : Set (GL ι P.F)) (_ : Finset (Equiv.Perm ι)) :=
    ∃ g : Fl ι P.F K, f-g ∈ Drop ι P.F K ∧ ∀ y ∈ R, y ∉ Big ι P.F → g.val y = 0
  suffices Q Set.univ Finset.univ by
    obtain ⟨g,hg,hy⟩ := this
    exact ⟨g,hg,fun y ↦ hy y (Set.mem_univ _)⟩
  apply C.reduce_by_orbits Q
  · exact fun _ ↦ ⟨f,by rw [sub_self]; exact Submodule.zero_mem _,by simp⟩
  rintro R s σ _ hR hr hp ⟨g,hg,hy⟩
  by_cases h : σ = 1
  · refine ⟨g,hg,fun y hv hn ↦ hy y ⟨hv,?_⟩ hn⟩
    rw [h,big_cell]
    exact hn
  obtain ⟨i,j,hij,hd⟩ := left_descent h
  obtain ⟨v,hv,he⟩ := eliminate_one T l hij hd hR hr hp g hy
  refine ⟨g-v,?_,fun y h hr ↦ ?_⟩
  · rw [sub_sub_eq_add_sub,add_sub_right_comm]
    exact Submodule.add_mem _ hg hv
  change g.val y - v.val y = 0
  rw [he y h hr,sub_self]

end BUFM.LLC
end

end


-- LLevels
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


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG PositiveBG.PlaceRing
open Control.Steinberg Filter Topology

section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R J N : Subgroup G}

theorem Level.near_all (hj : Level N J) {x : G} (hx : x ∈ J) :
    ∀ᶠ y in 𝓝 x, y ∈ N → y ∈ J := by
  have ht : Tendsto (fun y ↦ x⁻¹*y) (𝓝 x) (𝓝 1) := by
    simpa using (continuous_const.mul continuous_id : Continuous (fun y ↦ x⁻¹*y)).tendsto x
  filter_upwards [ht.eventually hj.near] with y hy
  exact fun hn ↦ by simpa using J.mul_mem hx (hy (N.mul_mem (N.inv_mem (hj.inside hx)) hn))

theorem Level.cut (hj : Level N J) (hr : R ≤ N) (hc : IsClosed (R : Set G)) :
    Level R (J ⊓ R) := by
  refine ⟨inf_le_right,hj.compact.inter_right hc,?_⟩
  filter_upwards [hj.near] with x hx
  exact fun h ↦ ⟨hx (hr h),h⟩

theorem Ample.cut (h : Ample N) (hr : R ≤ N) (hc : IsClosed (R : Set G)) : Ample R := by
  intro A ha hA
  obtain ⟨J,hJ,hj⟩ := h A ha (hA.trans hr)
  exact ⟨_,hJ.cut hr hc,fun x hx ↦ ⟨hj hx,hA hx⟩⟩

theorem Ample.raises (h : Ample N) (hr : R ≤ N) (hc : IsClosed (R : Set G)) {g : G}
    (hg : g ∈ N) (hn : g ∈ R.normalizer) : Raises R g := by
  intro U hu
  obtain ⟨J,hJ,hj⟩ := h (insert g (U : Set G)) (hu.compact.insert g)
    (Set.insert_subset hg (hu.inside.trans hr))
  have hg' : g ∈ J := hj (Set.mem_insert g _)
  refine ⟨_,hJ.cut hr hc,fun u h ↦ ⟨hj (Set.mem_insert_of_mem _ h),hu.inside h⟩,?_⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  exact and_congr (Subgroup.mem_normalizer_iff.mp (J.le_normalizer hg') x)
    (Subgroup.mem_normalizer_iff.mp hn x)

theorem ample_exhaustion (U : ℕ → Subgroup G) (h : ∀ n, Level N (U n))
    (hm : Monotone U) (he : ∀ x ∈ N, ∃ n, x ∈ U n) : Ample N := by
  intro A hA ha
  let V (n : ℕ) := interior ((N : Set G)ᶜ ∪ (U n : Set G))
  have hv : Monotone V := fun _ _ h ↦ interior_mono
    (Set.union_subset_union (Set.Subset.refl _) (hm h))
  have h₁ : A ⊆ ⋃ n, V n := by
    intro x hx
    obtain ⟨n,hn⟩ := he x (ha hx)
    refine Set.mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [(h n).near_all hn] with y hy
    exact or_iff_not_imp_left.mpr (fun hn ↦ hy (not_not.mp hn))
  obtain ⟨n,hn⟩ := hA.elim_directed_cover V (fun _ ↦ isOpen_interior) h₁ hv.directed_le
  exact ⟨_,h n,fun x hx ↦ (interior_subset (hn hx)).resolve_left (not_not.mpr (ha hx))⟩
end

variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    (T : PanelTopology P) (l : Local.Factors P)

theorem upper_level (k : ℕ) :
    letI := T.top
    Level (Nplus ι P.F) ((chamber T l ι).U k) := by
  letI := T.top
  letI := T.ring
  let C := chamber T l ι
  refine ⟨C.inside k,C.compact k,?_⟩
  have ho : IsOpen (P.hyp ι : Set (GL ι P.F)) := (T.open_gl ι).isOpen_range
  filter_upwards [ho.mem_nhds (P.hyp ι).one_mem] with x hx
  intro hn
  have h₀ : x ∈ UpperPoints.group P.O ι := ⟨Place.hyp_entry hx,(nplus_iff.mp hn)⟩
  exact C.mono (Nat.zero_le k) h₀

include l in
theorem ample_upper :
    letI := T.top
    Ample (Nplus ι P.F) := by
  letI := T.top
  letI := T.ring
  let C := chamber T l ι
  exact ample_exhaustion C.U (upper_level T l) C.mono C.exhaust

include l in
theorem ample_radical {S : Set ι} (hs : IsLowerSet S) :
    letI := T.top
    Ample (radical S P.F) := by
  letI := T.top
  letI := T.ring
  exact (ample_upper T l).cut (radical_upper hs) (closed_radical T _)

end BUFM.LLC
end

end


-- LFront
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


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG PositiveBG.PlaceRing
open Control.Steinberg Filter Topology
open scoped Pointwise
variable {ι K : Type u} [Fintype ι] [LinearOrder ι] [Field K] {P : Panel.Place.{u}}
    (T : PanelTopology P) (l : Local.Factors P)

include l in
theorem small_front (V : Set (GL ι P.F)) (hv : letI := T.top; V ∈ 𝓝 (1 : GL ι P.F)) :
    letI := T.top
    ∀ᶠ y in 𝓝 (1 : GL ι P.F), ∃ b ∈ lower ι P.F, ∃ n ∈ Nplus ι P.F, n ∈ V ∧ y = b*n := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  let C := chamber T l ι
  have hh : (1 : GL ι P.F) ∈ C.orbit 1 := by
    rw [big_cell]
    exact ⟨1,(lower _ _).one_mem,1,(Nplus _ _).one_mem,(one_mul _).symm⟩
  obtain ⟨k,hk⟩ := (big_bound T l) _ hh
  let W := (C.U k : Set (GL ι P.F)) \ interior V
  have hw : IsCompact W := (C.compact _).diff isOpen_interior
  let E := (lower ι P.F : Set (GL ι P.F)) * W
  have he : IsClosed E := lower_closed.mul_right_of_isCompact hw
  have hn : (1 : GL ι P.F) ∉ E := by
    rintro ⟨b,hb,n,⟨hn,hv'⟩,h⟩
    have h₂ : n ∈ lower ι P.F := by
      have heq : b = n⁻¹ := eq_inv_of_mul_eq_one_left h
      simpa [heq] using (lower _ _).inv_mem hb
    exact hv' ((opposite_disjoint h₂ (C.inside k hn)).symm ▸ mem_interior_iff_mem_nhds.mpr hv)
  filter_upwards [he.isOpen_compl.mem_nhds hn,mem_interior_iff_mem_nhds.mp hk] with y hy hu
  obtain ⟨b,hb,n,hn,h⟩ := hu.resolve_left (not_not.mpr (Set.mem_univ _))
  change y = b * weyl ι P.F 1 * n at h
  rw [map_one,mul_one] at h
  refine ⟨b,hb,n,C.inside k hn,?_,h⟩
  exact interior_subset (Classical.byContradiction fun hv ↦ hy ⟨_,hb,_,⟨hn,hv⟩,h.symm⟩)

include l in
theorem front_bounded :
    letI := T.top
    ∀ f : Fl ι P.F K, OnCell f →
    ∃ A : Set (GL ι P.F), IsCompact A ∧ A ⊆ Nplus ι P.F ∧
      ∀ x, x ∉ (lower ι P.F : Set (GL ι P.F)) * A → f.val x = 0 := by
  letI := T.top
  letI := T.ring
  intro f hf
  let C := chamber T l ι
  have hs : C.stable Set.univ := fun _ _ _ _ _ _ ↦ trivial
  obtain ⟨M,hM,hm⟩ := Rect.lower_compact T (Local.order l) ι
  have h₁ : IsClosed (Function.support f.val) := (flags_lc f).isOpen_fiber 0 |>.isClosed_compl
  have h₂ : ∀ b ∈ C.B, ∀ y, b*y ∈ Function.support f.val → y ∈ Function.support f.val :=
    fun _ hb y hy hn ↦ hy ((lower_invariant f hb y).trans hn)
  have h₃ : Set.univ ∩ Function.support f.val ⊆ C.orbit 1 := by
    rw [big_cell]
    exact fun x hx ↦ Classical.byContradiction fun h ↦ hx.2 (hf x h)
  obtain ⟨k,hk⟩ := C.compact_representatives (big_bound T l) isClosed_univ hs hM (by
    intro x
    obtain ⟨b,y,hy,h⟩ := hm x
    exact ⟨_,b.prop,_,hy,h⟩) h₁ h₂ h₃
  refine ⟨_,C.compact k,C.inside k,fun x hx ↦ ?_⟩
  by_contra h
  obtain ⟨b,hb,n,hn,he⟩ := hk ⟨Set.mem_univ x,h⟩
  change x = b * weyl ι P.F 1 * n at he
  rw [map_one,mul_one] at he
  exact hx ⟨_,hb,_,hn,he.symm⟩

end BUFM.LLC
end

end


-- SCorner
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

open Matrix Jacquet Jacquet.Factors Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace LocalJacquet
variable {ι F K : Type u} [Fintype ι] [LinearOrder ι] [Field F] [Field K]
    {P : Panel.Place.{u}} {j p i a b : ι}

open Control.Steinberg
variable {S : Set ι} (T : PanelTopology P) (d : P.Valuation) (l : Local.Factors P)

theorem diagonal_cont [TopologicalSpace F] [IsTopologicalRing F] (hs : ProperCut S) :
    Continuous (fun g : {g : GL ι F // Tri S g} ↦ corner hs g.prop) := by
  apply Continuous.prodMk
  · apply Units.continuous_iff.mpr
    constructor <;> apply continuous_matrix <;> intro i j
    · exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem i.val j.val
    exact (Units.continuous_val.comp continuous_subtype_val.inv).matrix_elem i.val j.val
  apply Units.continuous_iff.mpr
  constructor <;> apply continuous_matrix <;> intro i j
  · exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem i.val j.val
  exact (Units.continuous_val.comp continuous_subtype_val.inv).matrix_elem i.val j.val

theorem near_diagonal (hs : ProperCut S) {J : Subgroup (Grp S P.F)}
    (hj : letI := T.top; IsOpen (J : Set (Grp S P.F))) :
    letI := T.top
    ∀ᶠ g in 𝓝 (1:GL ι P.F), ∀ hg : Tri S g, corner hs hg ∈ J ∧
      g * (block S P.F (corner hs hg))⁻¹ ∈ P.hyp ι := by
  letI := T.top
  letI := T.ring
  let C (g : {g : GL ι P.F // Tri S g}) := corner hs g.prop
  let E (g : {g : GL ι P.F // Tri S g}) := g.val * (block S P.F (C g))⁻¹
  have hc : Continuous C := diagonal_cont hs
  have he : Continuous E := continuous_subtype_val.mul (block_cont.comp hc).inv
  have ho : IsOpen {g | C g ∈ J ∧ E g ∈ P.hyp ι} :=
    (hj.preimage hc).inter ((T.open_gl ι).isOpen_range.preimage he)
  obtain ⟨U,hu,hU⟩ := isOpen_induced_iff.mp ho
  let a : {g : GL ι P.F // Tri S g} := ⟨1,.inr (Nplus _ _).one_mem⟩
  have hc' : C a = 1 := project_one hs
  have he' : E a = 1 := by unfold E; rw [hc',map_one,inv_one,mul_one]
  have hu' : (1 : GL ι P.F) ∈ U := by
    change a ∈ (Subtype.val ⁻¹' U : Set {g : GL ι P.F // Tri S g})
    rw [hU]
    exact ⟨by rw [hc']; exact J.one_mem,by rw [he']; exact (P.hyp ι).one_mem⟩
  filter_upwards [hu.mem_nhds hu'] with g hg ht
  change (⟨g,ht⟩ : {g : GL ι P.F // Tri S g}) ∈ {g | C g ∈ J ∧ E g ∈ P.hyp ι}
  rwa [← hU]

theorem minus_factor (hs : ProperCut S) {x : GL ι F} (hx : x ∈ lower ι F) :
    x * (block S F (corner hs (x:=x) (.inl hx)))⁻¹ ∈ radical Sᶜ F := by
  let g := corner hs (x:=x) (.inl hx)
  change x * (block S F g)⁻¹ ∈ radical Sᶜ F
  apply cut_neg.mpr
  refine ⟨(cut S x.val).toBlocks₂₁ * g.1⁻¹.val,?_⟩
  have h : cut S x.val = fromBlocks g.1.val 0 (cut S x.val).toBlocks₂₁ g.2.val := by
    conv => rhs; arg 2; rw [← ll_lower hs hx]
    exact (Matrix.fromBlocks_toBlocks _).symm
  rw [← map_inv,Units.val_mul,cut_mul,h,cut_block,Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,Prod.fst_inv,Prod.snd_inv,
    gl_valinv,Matrix.toBlocks_fromBlocks₂₁]

end LocalJacquet
end BUFM.LLC
end

end


-- SSmall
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

open Matrix Jacquet Jacquet.Factors Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace LocalJacquet
variable {ι F K : Type u} [Fintype ι] [LinearOrder ι] [Field F] [Field K]
    {P : Panel.Place.{u}} {j p i a b : ι}

open Control.Steinberg
variable {S : Set ι} (T : PanelTopology P) (d : P.Valuation) (l : Local.Factors P)

theorem smaller {U : Set (GL ι P.F)} (hu : letI := T.top; U ∈ 𝓝 (1:GL ι P.F)) :
    letI := T.top
    ∃ H : Subgroup (GL ι P.F), IsOpen (H : Set (GL ι P.F)) ∧
      IsCompact (H : Set (GL ι P.F)) ∧ (H : Set (GL ι P.F)) ⊆ U := by
  letI := T.top
  letI := T.ring
  letI := T.nonarch_gl ι
  obtain ⟨J,hJ⟩ := NonarchimedeanGroup.is_nonarchimedean _ hu
  exact ⟨P.hyp ι ⊓ J.toSubgroup,(T.open_gl ι).isOpen_range.inter J.isOpen,
    (T.compact_gl ι).inter_right J.isClosed,fun g h ↦ hJ h.2⟩

include l in
theorem split_near (hs : ProperCut S) {J : Subgroup (Grp S P.F)}
    (hj : letI := T.top; IsOpen (J : Set (Grp S P.F))) :
    letI := T.top
    ∃ H : Subgroup (GL ι P.F), IsOpen (H : Set (GL ι P.F)) ∧
      IsCompact (H : Set (GL ι P.F)) ∧ ∀ g ∈ H, ∃ u ∈ radical S P.F,
      ∃ m ∈ J, ∃ v ∈ radical Sᶜ P.F, v ∈ P.hyp ι ∧ g = u * block S P.F m * v := by
  letI := T.top
  letI := T.ring
  obtain ⟨U,hu,_,he⟩ := smaller T (near_diagonal T hs hj)
  have hh := small_front T l (U : Set (GL ι P.F)) (hu.mem_nhds U.one_mem)
  obtain ⟨H,hH,hc,hh'⟩ := smaller T (inter_mem (hu.mem_nhds U.one_mem) hh)
  refine ⟨H,hH,hc,fun g hg ↦ ?_⟩
  obtain ⟨hg',b,hb,n,hn,hn',hg''⟩ := hh' (H.inv_mem hg)
  have hb' : b ∈ U := by simpa [hg''] using U.mul_mem hg' (U.inv_mem hn')
  let m := corner hs (x:=b) (.inl hb)
  let a := corner hs (x:=n) (.inr hn)
  have hm := he hb' (.inl hb)
  have ha := he hn' (.inr hn)
  refine ⟨_,(radical S P.F).inv_mem (upper_split hs hn),
    (m*a)⁻¹,J.inv_mem (J.mul_mem hm.1 ha.1),_,(radical Sᶜ P.F).inv_mem (minus_factor hs hb),
    (P.hyp ι).inv_mem hm.2,?_⟩
  rw [map_inv,map_mul,← _root_.inv_inj,hg'']
  unfold a m
  group

end LocalJacquet
end BUFM.LLC
end

end


-- SShrink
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

open Matrix Jacquet Jacquet.Factors Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace LocalJacquet
variable {ι F K : Type u} [Fintype ι] [LinearOrder ι] [Field F] [Field K]
    {P : Panel.Place.{u}} {j p i a b : ι}

open Control.Steinberg
variable {S : Set ι} (T : PanelTopology P) (d : P.Valuation) (l : Local.Factors P)

open Adeles.IwahoriFixed Parabolic.Blocks

def scale (S : Set ι) (P : Panel.Place.{u}) (n : ℕ) : Grp S P.F :=
  (1,scalarElement _ P.F (P.uniformizer^n))

theorem scale_central (n : ℕ) (m : Grp S P.F) : Commute (scale S P n) m :=
  Prod.ext ((one_mul _).trans (mul_one _).symm) (Units.ext (Matrix.scalar_commute _ (fun _ ↦ Commute.all _ _) m.2.val).eq)

theorem scale_power (n : ℕ) :
    block S P.F (scale S P n) = diagPower P (fun i ↦ if i ∈ S then 0 else n) := by
  apply Units.ext
  apply Matrix.ext
  rw [diagPower,Panel.Place.torus_matrix]
  refine split_index (S:=S) ?_ ?_
  · intro i
    refine split_index (S:=S) ?_ ?_
    · intro j
      rw [valLL]
      change (1:Matrix ↥S ↥S P.F) i j = _
      simp [Matrix.one_apply,diagonal_apply,i.prop,Subtype.ext_iff]
    intro j
    rw [valLR,diagonal_apply_ne _ (show i.val ≠ j.val from fun he ↦ j.prop (he ▸ i.prop))]
  intro i
  refine split_index (S:=S) ?_ ?_
  · intro j
    rw [valRL,diagonal_apply_ne _ (show i.val ≠ j.val from fun he ↦ i.prop (he.symm ▸ j.prop))]
  intro j
  rw [valRR]
  change Matrix.scalar _ (P.uniformizer^n).val i j = _
  simp [Matrix.scalar_apply,diagonal_apply,show i.val ∉ S from i.prop,Subtype.ext_iff]

theorem shrink (n : ℕ) {v : GL ι P.F}
    (hv : v ∈ radical Sᶜ P.F) (hi : v ∈ P.hyp ι) :
    NearOne P.O P.π n (block S P.F (scale S P n) * v * (block S P.F (scale S P n))⁻¹) := by
  intro a b
  rw [scale_power,diagPower_conj]
  by_cases h : a=b
  · subst b
    rw [(rectangular hv).1 a,sub_self,zpow_zero,Units.val_one,mul_one,Matrix.one_apply_eq,sub_self]
    exact ⟨0,P.O.zero_mem,(mul_zero _).symm⟩
  rw [Matrix.one_apply_ne h,sub_zero]
  by_cases he : v.val a b = 0
  · rw [he,mul_zero]
    exact ⟨0,P.O.zero_mem,(mul_zero _).symm⟩
  obtain ⟨ha,hb⟩ := (rectangular hv).2 a b h he
  rw [if_neg (show a ∉ S from ha),if_pos (show b ∈ S from not_not.mp hb),sub_zero,
      zpow_natCast,Units.val_pow_eq_pow_val]
  exact ⟨_,Place.hyp_entry hi a b,rfl⟩

include d in
theorem scale_exists (S : Set ι) {U : Subgroup (GL ι P.F)}
    (hu : letI := T.top; IsOpen (U : Set (GL ι P.F))) :
    ∃ n, ∀ m ≥ n, let z := scale S P m
    ∀ v ∈ radical Sᶜ P.F, v ∈ P.hyp ι → block S P.F z * v * (block S P.F z)⁻¹ ∈ U := by
  letI := T.top
  obtain ⟨n,h⟩ := T.cofinal d ⟨U,hu⟩
  exact ⟨n,fun m hm _ hv hi ↦ h _ (PanelTopology.weaker hm (shrink m hv hi))⟩

end LocalJacquet
end BUFM.LLC
end

end


-- LAtlas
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

open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG PositiveBG.PlaceRing
open Control.Steinberg Filter Topology
variable {ι K : Type u} [Fintype ι] [LinearOrder ι] [Field K] {P : Panel.Place.{u}}
    (T : PanelTopology P) (l : Local.Factors P) {S : Set ι}

theorem compact_product {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {A : Subgroup G} {B : Subgroup H} (ha : Rect.CompactMod A) (hb : Rect.CompactMod B) :
    Rect.CompactMod (A.prod B) := by
  obtain ⟨X,hX,hx⟩ := ha
  obtain ⟨Y,hY,hy⟩ := hb
  refine ⟨X ×ˢ Y,hX.prod hY,?_⟩
  rintro ⟨x,y⟩
  obtain ⟨a,x,hx',rfl⟩ := hx x
  obtain ⟨b,y,hy',rfl⟩ := hy y
  exact ⟨⟨(a,b),a.prop,b.prop⟩,(x,y),⟨hx',hy'⟩,rfl⟩

include l in
theorem block_profile (hs : ProperCut S) :
    letI := T.top
    letI := T.ring
    Profile (lower ι P.F) (radical S P.F) (DB S P.F) (block S P.F) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  refine ⟨block_chart hs,Rect.lower_compact T (Local.order l) _,
    compact_product (Rect.lower_compact T (Local.order l) _)
      (Rect.lower_compact T (Local.order l) _),lower_closed,block_cont,?_⟩
  intro X Y hX hY
  have h : ∀ᶠ n in 𝓝 (1 : Nplus ι P.F), project hs n ∈ X ∧ residual hs n ∈ Y :=
    Filter.Eventually.and ((project_cont hs).tendsto 1 (by rwa [project_one] :
      X ∈ 𝓝 (project hs (1 : Nplus ι P.F))))
      ((residual_cont hs).tendsto 1 (by rwa [residual_one] : Y ∈ 𝓝 (residual hs (1 : Nplus ι P.F))))
  rw [nhds_subtype,eventually_comap] at h
  filter_upwards [small_front T l _ h] with g hg
  obtain ⟨b,hb,n,hn,hh,rfl⟩ := hg
  let u : Nplus ι P.F := ⟨n,hn⟩
  exact ⟨_,hb,_,(hh u rfl).1,_,residual_mem hs u,(hh u rfl).2,by
    rw [mul_assoc,project_mul]⟩

include l in
theorem block_reps (hs : ProperCut S) :
    letI := T.top
    ∀ f : Fl ι P.F K, ∃ g : Fl ι P.F K, f-g ∈ Drop ι P.F K ∧
      ∃ A : Set (GL ι P.F), IsCompact A ∧ A ⊆ radical S P.F ∧
        ∀ x, x ∉ Patch (lower ι P.F) (block S P.F) A → g.val x = 0 := by
  letI := T.top
  letI := T.ring
  intro f
  obtain ⟨g,hg,hg'⟩ := big_representative T l f
  obtain ⟨A,hA,ha,h⟩ := front_bounded T l g hg'
  let M := (Subtype.val : Nplus ι P.F → GL ι P.F) ⁻¹' A
  have hM : IsCompact M := by
    rw [IsInducing.subtypeVal.isCompact_iff]
    unfold M
    have hk : A ⊆ Set.range (Subtype.val : Nplus ι P.F → GL ι P.F) :=
      fun x hx ↦ ⟨⟨x,ha hx⟩,rfl⟩
    exact (congrArg IsCompact (Set.image_preimage_eq_of_subset hk)).mpr hA
  refine ⟨g,hg,_,hM.image (residual_cont hs),?_,?_⟩
  · rintro _ ⟨n,_,rfl⟩
    exact residual_mem hs n
  intro x hx
  apply h
  rintro ⟨b,hb,n,hn,rfl⟩
  let u : Nplus ι P.F := ⟨n,ha hn⟩
  exact hx ⟨_,hb,project hs u,_,⟨u,hn,rfl⟩,by rw [mul_assoc,project_mul]⟩

end BUFM.LLC
end

end


-- LLine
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


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG PositiveBG.PlaceRing
open Control.Steinberg Filter Topology
open scoped Pointwise

section
variable {G K : Type u} [Group G] [Field K] [TopologicalSpace G] [IsTopologicalGroup G]
    {B M U : Subgroup G}

def RankOne (B M : Subgroup G) (f : Rect.flags B K) : Prop :=
  Invariant (rightAction B K) M f ∧
  (∀ x, x ∉ (B : Set G) * (M : Set G) → f.val x = 0)

theorem RankOne.eval {f : Rect.flags B K} (h : RankOne B M f)
    {b m : G} (hb : b ∈ B) (hm : m ∈ M) : f.val (b*m) = f.val 1 := by
  rw [← right_val,h.1 _ hm]
  simpa only [mul_one,MonoidHom.one_apply,one_mul] using f.property.1 ⟨b,hb⟩ 1

theorem RankOne.prop {f g : Rect.flags B K} (hf : RankOne B M f) (hg : RankOne B M g)
    (h : f ≠ 0) : ∃ c : K, g = c • f := by
  have he : f.val 1 ≠ 0 := by
    intro h₀
    apply h
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ (B : Set G) * (M : Set G)
    · obtain ⟨b,hb,m,hm,rfl⟩ := hx
      exact (hf.eval hb hm).trans h₀
    exact hf.2 x hx
  refine ⟨g.val 1 / f.val 1,?_⟩
  apply Subtype.ext
  funext x
  change g.val x = g.val 1 / f.val 1 * f.val x
  by_cases hx : x ∈ (B : Set G) * (M : Set G)
  · obtain ⟨b,hb,m,hm,rfl⟩ := hx
    rw [hf.eval hb hm,hg.eval hb hm,div_mul_cancel₀ _ he]
  rw [hf.2 x hx,hg.2 x hx,mul_zero]

theorem rank_average [CharZero K] {S : Set G}
    (hM : Level U M) (h : S ⊆ M) (f : Rect.flags B K)
    (hf : ∀ x, x ∉ (B : Set G) * S → f.val x = 0) :
    ∃ g : Rect.flags B K, RankOne B M g ∧ f-g ∈ Delta (rightAction B K) U := by
  have hs : ∀ m ∈ M, ∀ x : G, x*m ∈ (B : Set G) * (M : Set G) →
      x ∈ (B : Set G) * (M : Set G) := by
    rintro m hm x ⟨b,hb,n,hn,he⟩
    exact ⟨b,hb,_,M.mul_mem hn (M.inv_mem hm),by
      change b*n = x*m at he
      change b*(n*m⁻¹) = x
      rw [← mul_assoc,he,mul_inv_cancel_right]⟩
  have hx : ∀ x, x ∉ (B : Set G) * (M : Set G) → f.val x = 0 := by
    intro x hn
    apply hf
    rintro ⟨b,hb,n,hn',he⟩
    exact hn ⟨b,hb,n,h hn',he⟩
  obtain ⟨g,hg,hg',hd⟩ := project_support hM.compact _ hs hx
  exact ⟨_,⟨hg,hg'⟩,delta_mono _ hM.inside hd⟩
end

variable {ι K : Type u} [Fintype ι] [LinearOrder ι] [Field K] {P : Panel.Place.{u}}
    (T : PanelTopology P) (l : Local.Factors P)

include l in
theorem principal_line [CharZero K] :
    letI := T.top
    letI := T.ring
    ∀ f g : Fl ι P.F K, f ∉ Drop ι P.F K ⊔ Delta (tr ι P.F K) (Nplus ι P.F) →
      ∃ c : K, g-c • f ∈ Drop ι P.F K ⊔ Delta (tr ι P.F K) (Nplus ι P.F) := by
  letI := T.top
  letI := T.ring
  intro f g hf
  let X := Drop ι P.F K ⊔ Delta (tr ι P.F K) (Nplus ι P.F)
  obtain ⟨a,ha,ha'⟩ := big_representative T l f
  obtain ⟨b,hb,hb'⟩ := big_representative T l g
  obtain ⟨A,hA,hA',hu⟩ := front_bounded T l a ha'
  obtain ⟨B,hB,hB',hv⟩ := front_bounded T l b hb'
  obtain ⟨M,hM,hp⟩ := ample_upper T l _ (hA.union hB) (Set.union_subset hA' hB')
  have h₁ : A ⊆ M := fun _ h ↦ hp (.inl h)
  have h₂ : B ⊆ M := fun _ h ↦ hp (.inr h)
  obtain ⟨x,hx,hx'⟩ := rank_average hM h₁ a hu
  obtain ⟨y,hy,hy'⟩ := rank_average hM h₂ b hv
  have hr : f-x ∈ X := by
    rw [← sub_add_sub_cancel f a x]
    exact Submodule.mem_sup.mpr ⟨_,ha,_,hx',rfl⟩
  have hs : g-y ∈ X := by
    rw [← sub_add_sub_cancel g b y]
    exact Submodule.mem_sup.mpr ⟨_,hb,_,hy',rfl⟩
  have hn : x ≠ 0 := fun h ↦ hf (by simpa [h] using hr)
  obtain ⟨c,rfl⟩ := hx.prop hy hn
  refine ⟨c,?_⟩
  have hu := X.sub_mem hs (X.smul_mem c hr)
  rwa [smul_sub,sub_sub_sub_cancel_right] at hu

include l in
theorem simple_mod [CharZero K] :
    letI := T.top
    letI := T.ring
    Survive (tr ι P.F K) (Nplus ι P.F) (Drop ι P.F K) →
    ∀ A : Submodule K (Fl ι P.F K), Stable (tr ι P.F K) A →
      Drop ι P.F K ≤ A → A = Drop ι P.F K ∨ A = ⊤ := by
  letI := T.top
  letI := T.ring
  intro hs A ha hd
  by_cases h : A ≤ Drop ι P.F K
  · exact .inl (le_antisymm h hd)
  have hz : ¬ A ≤ Drop ι P.F K ⊔ Delta (tr ι P.F K) (Nplus ι P.F) :=
    fun he ↦ h (hs _ _ drop_stable ha le_rfl hd he)
  obtain ⟨f,hf,hf'⟩ := SetLike.not_le_iff_exists.mp hz
  right
  apply top_unique
  apply hs A ⊤ ha (fun _ _ _ ↦ Submodule.mem_top) hd le_top
  intro g _
  obtain ⟨c,hc⟩ := principal_line T l f g hf'
  have h₁ : Drop ι P.F K ⊔ Delta (tr ι P.F K) (Nplus ι P.F) ≤
      A ⊔ Delta (tr ι P.F K) (Nplus ι P.F) := sup_le_sup hd le_rfl
  have he := (A ⊔ Delta (tr ι P.F K) (Nplus ι P.F)).add_mem (h₁ hc)
    (Submodule.mem_sup_left (A.smul_mem c hf))
  rwa [sub_add_cancel] at he

end BUFM.LLC
end

end


-- LNonzero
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


open Matrix Jacquet Control Control.Panel PositiveBG PositiveBG.PlaceRing
open Control.Steinberg Filter Topology
open scoped Pointwise
variable {ι K : Type u} [Fintype ι] [LinearOrder ι] [Field K] {P : Panel.Place.{u}}
    (T : PanelTopology P) (l : Local.Factors P)

include l in
theorem compact_cell_open :
    letI := T.top
    IsOpen {x : GL ι P.F | Control.Steinberg.Cell (lower ι P.F) (UpperPoints.group P.O ι) x} := by
  letI := T.top
  letI := T.ring
  let J := UpperPoints.group P.O ι
  let B := lower ι P.F
  let A := {x : GL ι P.F | Control.Steinberg.Cell B J x}
  have ho : IsOpen (P.hyp ι : Set (GL ι P.F)) := (T.open_gl ι).isOpen_range
  have hh : A ∈ 𝓝 (1 : GL ι P.F) := by
    filter_upwards [small_front T l _ (ho.mem_nhds (P.hyp ι).one_mem)] with x hx
    obtain ⟨b,hb,n,hn,h,rfl⟩ := hx
    have hj : n ∈ J := ⟨Place.hyp_entry h,(nplus_iff.mp hn)⟩
    exact ⟨⟨_,J.inv_mem hj⟩,by change b*n*n⁻¹ ∈ B; rwa [mul_inv_cancel_right]⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨a,ha⟩
  have ht : Tendsto (fun y ↦ (x*a.val)⁻¹ * y * a.val) (𝓝 x) (𝓝 1) := by
    simpa [mul_assoc] using ((continuous_const.mul continuous_id).mul continuous_const :
      Continuous (fun y ↦ (x*a.val)⁻¹ * y * a.val)).tendsto x
  filter_upwards [ht.eventually hh] with y hy
  obtain ⟨b,hb⟩ := hy
  refine ⟨a*b,?_⟩
  simpa only [← mul_assoc, mul_inv_cancel,one_mul,Subgroup.coe_mul] using B.mul_mem ha hb

theorem compact_cell_closed :
    letI := T.top
    IsClosed {x : GL ι P.F | Control.Steinberg.Cell (lower ι P.F) (UpperPoints.group P.O ι) x} := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  let J := UpperPoints.group P.O ι
  let B := lower ι P.F
  have he : {x : GL ι P.F | Control.Steinberg.Cell B J x} = (B : Set (GL ι P.F)) * (J : Set (GL ι P.F)) := by
    ext x
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨_,ha,_,J.inv_mem a.prop,mul_inv_cancel_right _ _⟩
    rintro ⟨b,hb,a,ha,rfl⟩
    exact ⟨⟨_,J.inv_mem ha⟩,by change b*a*a⁻¹ ∈ B; rwa [mul_inv_cancel_right]⟩
  rw [he]
  exact lower_closed.mul_right_of_isCompact (T.upper_compact ι)

include l in
theorem flag_smooth :
    letI := T.top
    flag (lower ι P.F) (UpperPoints.group P.O ι) K ∈ Rect.flags (lower ι P.F) K := by
  letI := T.top
  letI := T.ring
  let J := UpperPoints.group P.O ι
  let B := lower ι P.F
  let f := flag B J K
  have hf (b : GL ι P.F) (hb : b ∈ B) (x : GL ι P.F) : f (b*x) = f x := by
    simp only [f,flag,Control.Steinberg.left hb]
  refine ⟨fun b x ↦ by simpa using hf b b.prop x,
    smooth_from_compact (Rect.lower_compact T (Local.order l) ι) ?_ hf⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases h : Control.Steinberg.Cell B J x
  · filter_upwards [(compact_cell_open (ι:=ι) T l).mem_nhds h] with y hy
    change flag B J K y = flag B J K x
    rw [flag,flag,if_pos (show Control.Steinberg.Cell B J y from hy),if_pos h]
  filter_upwards [(compact_cell_closed (ι:=ι) T).isOpen_compl.mem_nhds h] with y hy
  change flag B J K y = flag B J K x
  rw [flag,flag,if_neg (show ¬ Control.Steinberg.Cell B J y from hy),if_neg h]

include l in
theorem drop_proper [CharZero K] :
    letI := T.top
    Drop ι P.F K ≠ ⊤ := by
  letI := T.top
  let f : Fl ι P.F K := ⟨_,flag_smooth T l⟩
  have hm : Drop ι P.F K ≤
      (relations K (weyl ι P.F) Equiv.Perm.sign).comap (Rect.flags (lower ι P.F) K).subtype := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨_,⟨i,j,hij,rfl⟩,hv⟩
    exact Submodule.subset_span ⟨Equiv.swap i j,Equiv.Perm.sign_swap hij.lt.ne,hv⟩
  intro he
  have hs := hm (show f ∈ Drop ι P.F K from he.symm ▸ Submodule.mem_top)
  exact survives (B:=lower ι P.F) (ε:=Equiv.Perm.sign) (F:=K)
    (only_identity (UpperPoints.small (O:=P.O) (ι:=ι))) hs

end BUFM.LLC
end

end


-- PDetect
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

namespace Patches
variable {H J M : Subgroup G} {a g : G} {x y z : smoothVectors t}

variable [CharZero K] [T2Space G]

variable {s : B →* End K W} {χ : B →* K} (A : V →ₗ[K] W →ₗ[K] K)
  (ha : ∀ b v w, A (t b v) (s b w) = χ b * A v w)
  (hL : Chunk ⊤ L)

variable (hb : IsClosed (B : Set G)) (h : Jacquet.Series.FactorsThrough B L)
    (hχ : transfer (K:=K) hb hL * χ = 1)

theorem common_small [NonarchimedeanGroup G] (hL : Chunk ⊤ L)
    (hs : LocallyFixed s) (w : W) (x : smoothVectors t) :
    ∃ H : Subgroup G, Chunk ⊤ H ∧ H ≤ L ∧ Fixed H x ∧
      ∀ b : B, b.val ∈ H → s b w = w := by
  have he := hs w
  rw [nhds_subtype,eventually_comap] at he
  have hm : ∀ᶠ g in 𝓝 (1:G), (∀ b : B, b.val = g → s b w = w) ∧
      translate t g x = x ∧ g ∈ L := he.and ((induction_fixed t x).and ((global_open hL).mem_nhds L.one_mem))
  obtain ⟨D,hD⟩ := NonarchimedeanGroup.is_nonarchimedean _ hm
  have hd : D.toSubgroup ≤ L := fun _ h ↦ (hD h).2.2
  exact ⟨D.toSubgroup,⟨le_top,hL.compact.of_isClosed_subset D.isClosed hd,
    D.isOpen.preimage continuous_subtype_val⟩,hd,fun _ h ↦ (hD h).2.1,fun b hh ↦ (hD hh).1 b rfl⟩

include ha hχ in
theorem detect_one [NonarchimedeanGroup G] (hs : LocallyFixed s)
    (x : smoothVectors t) (w : W) (hw : A (x.val 1) w ≠ 0) :
    ∃ y : smoothVectors s, form A ha hL x y ≠ 0 := by
  obtain ⟨H,hH,hle,hx,hfix⟩ := common_small hL hs w x
  obtain ⟨y,hy,hf,hp⟩ := has_tile (a:=1) (v:=w) (t:=s) (global_open hH)
    (fun b h ↦ hfix b (by simpa using h))
  have hi : Fixed H (point A ha x y) := by
    intro j hj
    apply Subtype.ext
    funext g
    exact congrArg₂ (fun x : smoothVectors t ↦ fun y : smoothVectors s ↦ A (x.val g) (y.val g))
      (hx j hj) (hf j hj)
  have hc : confined L H (point A ha x y) := by
    intro g _ hn
    obtain ⟨b,k,he⟩ := hp g (fun h ↦ hn (by change A (x.val g) (y.val g) = 0; rw [h,map_zero]))
    exact ⟨b.val,b.prop,k.val,k.prop,by simpa using he⟩
  refine ⟨y,?_⟩
  change mean _ hL (point A ha x y) ≠ 0
  rw [mean_local hL hb (scalar_small hL hb hχ) hH hle hi hc]
  exact mul_ne_zero (hH.mass_ne hb hL) (show A (x.val 1) (y.val 1) ≠ 0 by rwa [hy])

include ha hχ h in
theorem detect_left [NonarchimedeanGroup G] (hs : LocallyFixed s)
    (hA : ∀ v : V, v ≠ 0 → ∃ w, A v w ≠ 0) (x : smoothVectors t) (hx : x ≠ 0) :
    ∃ y : smoothVectors s, form A ha hL x y ≠ 0 := by
  obtain ⟨g,hg⟩ : ∃ g : G, x.val g ≠ 0 := by
    by_contra! hh
    exact hx (Subtype.ext (funext hh))
  obtain ⟨w,hw⟩ := hA _ hg
  obtain ⟨y,hy⟩ := detect_one A ha hL hb hχ hs (translate t g x) w (by
    change A (x.val (1*g)) w ≠ 0; rwa [one_mul])
  refine ⟨translate s g⁻¹ y,?_⟩
  rw [← invariant A ha hL hb h hχ g,← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
  exact hy

include ha hχ h in
theorem detect_right [NonarchimedeanGroup G] (ht : LocallyFixed t)
    (hA : ∀ w : W, w ≠ 0 → ∃ v, A v w ≠ 0) (y : smoothVectors s) (hy : y ≠ 0) :
    ∃ x : smoothVectors t, form A ha hL x y ≠ 0 :=
  detect_left A.flip (fun b w v ↦ ha b v w) hL hb h hχ ht hA y hy

end Patches
end Mackey

end BUFM.LLC
end

end


-- PVolume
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


namespace Mackey
variable {G K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Field K]
    {H L M U B : Subgroup G}

theorem carry_ker (p : G →* G) (x : G) :
    carry x (p.ker ⊓ L) = p.ker ⊓ carry x L := by
  ext y
  rw [carry_iff,Subgroup.mem_inf,Subgroup.mem_inf,carry_iff,MonoidHom.mem_ker,
    MonoidHom.mem_ker,map_mul,map_mul,map_inv]
  refine and_congr_left' ⟨fun h ↦ ?_,fun h ↦ by rw [h,mul_one,inv_mul_cancel]⟩
  simpa [mul_assoc] using congrArg (fun z ↦ p x * z * (p x)⁻¹) h

theorem carry_map (p : G →* G) {x : G} (hx : p x = x) :
    (carry x L).map p = carry x (L.map p) := by
  ext z
  rw [carry_iff]
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨_,carry_iff.mp h,by rw [map_mul,map_mul,map_inv,hx]⟩
  rintro ⟨y,hy,he⟩
  refine ⟨x*y*x⁻¹,carry_iff.mpr (by simpa [mul_assoc] using hy),?_⟩
  simp only [map_mul,map_inv,hx,he]
  group

theorem volume_ker (p : G →* G) {x : G} (hx : p x = x)
    (hp : ∀ x, p (p x) = p x) (hL : ∀ x ∈ L, p x ∈ L)
    (hm : (L.map p).relindex (carry x (L.map p)) =
      (carry x (L.map p)).relindex (L.map p))
    (hn : volume K (carry x L) L ≠ 0) :
    volume K (carry x L) L = volume K (carry x (p.ker ⊓ L)) (p.ker ⊓ L) := by
  have hc : ∀ z ∈ carry x L, p z ∈ carry x L := by
    intro z hz
    apply carry_iff.mpr
    simpa only [map_mul,map_inv,hx] using hL _ (carry_iff.mp hz)
  have he := volume_by_kernel (K:=K) p hp hc hL
  rw [← carry_ker,carry_map p hx] at he
  have ha := right_ne_zero_of_mul (he ▸ hn :
    volume K (carry x (p.ker ⊓ L)) (p.ker ⊓ L) * volume K (carry x (L.map p)) (L.map p) ≠ 0)
  have hb : volume K (carry x (L.map p)) (L.map p) = 1 := by
    rw [volume,hm] at ha ⊢
    exact div_self (fun h ↦ ha (by rw [h,zero_div]))
  rw [he,hb,mul_one]

theorem volume_to_subgroup (x : B) :
    volume K (B ⊓ carry x.val L) (B ⊓ L) =
      volume K (carry x (L.subgroupOf B)) (L.subgroupOf B) := by
  have hm : (B ⊓ L).subgroupOf B = L.subgroupOf B :=
    Subgroup.ext (fun z ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨z.prop,h⟩⟩)
  rw [← carry_inf x,← hm,volume,volume,index_over x inf_le_left,index_under x inf_le_left]

end Mackey

end BUFM.LLC
end

end


-- VTensor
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



theorem tensor_small (M : Submodule K (⨂[K] i, (L i).space))
    (h : ∀ i, ∃ B : Submodule K (L i).space, Small B ∧ ∀ v, B ≤ M.comap (onAxis L v i)) :
    Small M := by
  choose B hb he using h
  choose x hx using fun i ↦ (hb i).generator
  let p := PiTensorProduct.tprod K x
  have aux (S : Finset I) (v : ∀ i, (L i).space) (hv : ∀ i ∉ S, v i = x i) :
      ∃ a : K, PiTensorProduct.tprod K v - a • p ∈ M := by
    induction S using Finset.induction_on generalizing v with
    | empty =>
      have e : v = x := funext fun i ↦ hv i (by simp)
      exact ⟨1,by rw [e,one_smul,show p = _ from rfl,sub_self]; exact M.zero_mem⟩
    | @insert i S _ ih =>
      let w := Function.update v i (x i)
      have hw (j) (hj : j ∉ S) : w j = x j := by
        by_cases e : j = i
        · subst j; exact Function.update_self ..
        unfold w
        rw [Function.update_of_ne e]
        exact hv j (by simp [e,hj])
      obtain ⟨a,ha⟩ := ih w hw
      obtain ⟨c,hc⟩ := hx i (v i)
      have hh : onAxis L v i (v i - c • x i) ∈ M := he i v hc
      rw [map_sub,map_smul,onAxis,MultilinearMap.toLinearMap_apply,Function.update_eq_self,
        MultilinearMap.toLinearMap_apply] at hh
      have hm := M.add_mem hh (M.smul_mem c ha)
      rw [smul_sub,smul_smul,sub_add_sub_cancel] at hm
      exact ⟨c*a,hm⟩
  apply Small.from_generator (x:=p)
  intro y
  induction y using PiTensorProduct.induction_on with
  | smul_tprod k v =>
    obtain ⟨a,ha⟩ := aux Finset.univ v (by simp)
    exact ⟨k*a,by rw [← smul_smul,← smul_sub]; exact M.smul_mem k ha⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [add_smul,add_sub_add_comm]; exact M.add_mem ha hb⟩

end BUFM.LLC
end

end


-- VReduction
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

variable [CharZero K] [T2Space G]
namespace Cells
open Twisted
variable (C : Cells G I) {R : Set G} {i : I} {σ : C.B →* End K V}
    {χ : C.N →* Kˣ}

theorem small [LocallyCompactSpace G] [Fintype I]
    (hU : LocallyBounded (⊤:Subgroup C.N))
    (hχ : ∀ᶠ x in 𝓝 (1:C.N), χ x = 1)
    (hB : Rect.CompactMod C.B) (ht : LocallyFixed σ)
    (hl : ∀ i, C.localRel σ χ i ≠ ⊤ → Small (C.localRel σ χ i))
    (he : ∀ i j, C.localRel σ χ i ≠ ⊤ → C.localRel σ χ j ≠ ⊤ → C.orbit i = C.orbit j) :
    Small (C.globalRel σ χ) := by
  let D := C.globalRel σ χ
  let Q (R : Set G) := away σ R ⊔ D
  let P (R : Set G) (_ : Finset I) := Small (Q R) ∧
    (Q R ≠ ⊤ → ∃ i, C.localRel σ χ i ≠ ⊤ ∧ C.orbit i ⊆ R)
  have h₁ (s) : P ∅ s := by
    have hz : Q ∅ = ⊤ := top_unique (fun x _ ↦ Submodule.mem_sup_left
      (away_iff.mpr (by simp)))
    exact ⟨fun x y ↦ ⟨1,0,.inl one_ne_zero,by rw [hz]; trivial⟩,fun h ↦ (h hz).elim⟩
  have h₂ (R : Set G) (s : Finset I) (i) (_ : i ∈ s)
      (hr : IsClosed R) (hs : C.stable R) (h : C.boundedAt R i)
      (ih : P (R \ C.orbit i) (s.erase i)) : P R s := by
    have hw : Q (R \ C.orbit i) ≤ Q R → P R s := by
      intro hle
      refine ⟨ih.1.mono hle,fun hn ↦ ?_⟩
      obtain ⟨j,hj,ht⟩ := ih.2 (fun hh ↦ hn (top_unique (hh ▸ hle)))
      exact ⟨_,hj,ht.trans Set.diff_subset⟩
    by_cases hi : C.orbit i ⊆ R
    · by_cases hz : C.localRel σ χ i = ⊤
      · exact hw (sup_le (C.lift_zero hU hχ hB ht hr hs h hi hz) le_sup_right)
      have hh : Q (R \ C.orbit i) = ⊤ := by
        by_contra hh
        obtain ⟨j,hj,hj'⟩ := ih.2 hh
        rw [he j i hj hz] at hj'
        have hin : C.w i ∈ C.orbit i := ⟨1,C.B.one_mem,1,C.N.one_mem,by simp⟩
        exact (hj' hin).2 hin
      exact ⟨C.lift_small hU hχ hB ht hr hs h hi (hl i hz) hh,fun _ ↦ ⟨i,hz,hi⟩⟩
    apply hw
    apply sup_le _ le_sup_right
    intro x hx
    apply Submodule.mem_sup_left
    apply away_iff.mpr
    intro g hg
    refine away_iff.mp hx _ ⟨hg,fun hw ↦ hi (fun y hy ↦ ?_)⟩
    obtain ⟨b,hb,n,hn,rfl⟩ := C.transitive hw hy
    exact hs _ hb _ hn _ hg
  have hf := (C.reduce_by_orbits P h₁ h₂).1
  exact hf.mono (sup_le (fun x hx ↦ by
    have hx' : x = 0 := Subtype.ext (funext fun a ↦ away_iff.mp hx a (Set.mem_univ _))
    rw [hx']
    exact zero_mem _) le_rfl)

end Cells

end Mackey
end BUFM.LLC
end

end


-- WHom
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

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}
namespace Rep
variable {A B C : Rep G}

structure Simple (A : Rep G) : Prop where
  nonzero : Nontrivial A.E
  all : ∀ U : Submodule ℂ A.E, stable A.r U → U = ⊥ ∨ U = ⊤

def arrows (A B : Rep G) : Submodule ℂ (A.E →ₗ[ℂ] B.E) where
  carrier := {u | ∀ g x, u (A.r g x) = B.r g (u x)}
  zero_mem' := by intro g x; simp
  add_mem' := by
    intro a b ha hb g x
    rw [LinearMap.add_apply,ha,hb,LinearMap.add_apply,map_add]
  smul_mem' := by
    intro c a ha g x
    rw [LinearMap.smul_apply,ha,LinearMap.smul_apply,map_smul]

def post (A : Rep G) (h : Iso B C) : ↥(arrows A B) →ₗ[ℂ] ↥(arrows A C) where
  toFun u := ⟨h.e.toLinearMap.comp u.val,fun g x ↦ by
    change h.e (u.val (A.r g x)) = C.r g (h.e (u.val x))
    rw [u.prop,h.law]⟩
  map_add' x y := Subtype.ext (LinearMap.ext fun _ ↦ map_add h.e _ _)
  map_smul' c x := Subtype.ext (LinearMap.ext fun _ ↦ map_smul h.e c _)

def postIso (A : Rep G) (h : Iso B C) : ↥(arrows A B) ≃ₗ[ℂ] ↥(arrows A C) :=
  { post A h with
    invFun := post A h.symm
    left_inv _ := Subtype.ext (LinearMap.ext fun _ ↦ h.e.symm_apply_apply _)
    right_inv _ := Subtype.ext (LinearMap.ext fun _ ↦ h.e.apply_symm_apply _) }

def prodOut (A B C : Rep G) :
    ↥(arrows A (B.plus C)) ≃ₗ[ℂ] ↥(arrows A B) × ↥(arrows A C) where
  toFun u :=
    (⟨(LinearMap.fst _ _ _).comp u.val,fun g x ↦ congrArg Prod.fst (u.prop g x)⟩,
     ⟨(LinearMap.snd _ _ _).comp u.val,fun g x ↦ congrArg Prod.snd (u.prop g x)⟩)
  invFun v := ⟨v.1.val.prod v.2.val,fun g x ↦ Prod.ext (v.1.prop g x) (v.2.prop g x)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def multiplicity (A : Rep G) : Code G →+ ℕ where
  toFun := Quotient.lift (fun B ↦ finrank ℂ (arrows A B))
    (fun _ _ h ↦ (postIso A h.some).finrank_eq)
  map_zero' := by
    change finrank ℂ (arrows A (zeroRep G)) = 0
    exact Module.finrank_zero_iff.mpr inferInstance
  map_add' a b := Quotient.inductionOn₂ a b (fun B C ↦
    (prodOut A B C).finrank_eq.trans Module.finrank_prod)

theorem schur (ha : Simple A) (hb : Simple B) (u : arrows A B) (hu : u ≠ 0) :
    A.code = B.code := by
  have hinj : Function.Injective u.val := by
    apply LinearMap.ker_eq_bot.mp
    apply (ha.all _ ?_).resolve_right
    · exact fun h ↦ hu (Subtype.ext (LinearMap.ker_eq_top.mp h))
    intro g x hx
    rw [LinearMap.mem_ker,u.prop,LinearMap.mem_ker.mp hx,map_zero]
  have hsur : Function.Surjective u.val := by
    apply LinearMap.range_eq_top.mp
    apply (hb.all _ ?_).resolve_left
    · exact fun h ↦ hu (Subtype.ext (LinearMap.range_eq_bot.mp h))
    rintro g _ ⟨x,rfl⟩
    exact ⟨_,u.prop g x⟩
  exact code_iff.mpr ⟨⟨LinearEquiv.ofBijective u.val ⟨hinj,hsur⟩,u.prop⟩⟩

theorem multiplicity_zero (ha : Simple A) (hb : Simple B) (h : A.code ≠ B.code) :
    multiplicity A B.code = 0 := by
  change finrank ℂ (arrows A B) = 0
  apply Module.finrank_zero_iff.mpr
  have hz : ∀ u : arrows A B, u = 0 := fun u ↦ Classical.byContradiction
    (fun hn ↦ h (schur ha hb u hn))
  exact ⟨fun u v ↦ (hz u).trans (hz v).symm⟩

theorem multiplicity_pos (ha : Simple A) : 0 < multiplicity A A.code := by
  change 0 < finrank ℂ (arrows A A)
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  letI := ha.nonzero
  obtain ⟨x,hx⟩ := exists_ne (0:A.E)
  exact ⟨⟨LinearMap.id,fun _ _ ↦ rfl⟩,fun he ↦ hx (congrArg
    (fun u : arrows A A ↦ u.val x) he)⟩

end Rep

end WD

end BUFM.LLC
end

end


-- WAtoms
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

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}
variable {I : Type u} [Group I] [TopologicalSpace I] {i : I →* G} {f : G}
namespace Rep
variable {A B C : Rep G}

abbrev Class (i : I →* G) (f : G) := {c : Code G // ∃ A : Rep G, A.code = c ∧ Good i f A}

abbrev Atom (i : I →* G) (f : G) :=
  {c : Code G // ∃ A : Rep G, A.code = c ∧ Good i f A ∧ A.Simple}

def rep (a : Atom i f) : Rep G := a.prop.choose
theorem rep_code (a : Atom i f) : (rep a).code = a.val := a.prop.choose_spec.1
theorem rep_good (a : Atom i f) : Good i f (rep a) := a.prop.choose_spec.2.1
theorem rep_simple (a : Atom i f) : (rep a).Simple := a.prop.choose_spec.2.2

theorem rep_pos (a : Atom i f) : 0 < degree a.val := by
  rw [← rep_code a]
  exact Module.finrank_pos_iff.mpr (rep_simple a).nonzero

def formal (s : Multiset (Atom i f)) : Code G := (s.map Subtype.val).sum
@[simp] theorem formal_empty : formal (0:Multiset (Atom i f)) = 0 := rfl
@[simp] theorem formal_cons (a : Atom i f) (s : Multiset (Atom i f)) :
    formal (a ::ₘ s) = a.val + formal s := by simp [formal]

@[simp] theorem formal_add (s t : Multiset (Atom i f)) :
    formal (s+t) = formal s + formal t := by simp [formal]

theorem mult_formal (a : Atom i f) (s : Multiset (Atom i f)) :
    multiplicity (rep a) (formal s) = s.count a * multiplicity (rep a) a.val := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b t ih =>
    rw [formal_cons,map_add,ih]
    by_cases h : a = b
    · subst b
      rw [Multiset.count_cons_self,Nat.add_mul,one_mul,add_comm]
    have hn : (rep a).code ≠ (rep b).code := by
      rw [rep_code,rep_code]
      exact mt Subtype.ext h
    have hz := multiplicity_zero (rep_simple a) (rep_simple b) hn
    rw [rep_code b] at hz
    rw [hz,zero_add,Multiset.count_cons_of_ne h]

theorem formal_inj : Function.Injective (formal (i:=i) (f:=f)) := by
  intro s t h
  apply Multiset.ext.mpr
  intro a
  apply Nat.eq_of_mul_eq_mul_right (show 0 < multiplicity (rep a) a.val from by
    have hz := multiplicity_pos (rep_simple a)
    rwa [rep_code a] at hz)
  rw [← mult_formal,← mult_formal,h]

theorem formal_good (s : Multiset (Atom i f)) :
    ∃ A : Rep G, A.code = formal s ∧ Good i f A := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨_,rfl,zero_good⟩
  | cons a t ih =>
    obtain ⟨B,hb,hB⟩ := ih
    exact ⟨_,by rw [code_plus,hb,rep_code,formal_cons],plus_good (rep_good a) hB⟩

theorem factorization (hs : ∀ {A : Rep G}, Good i f A → split A.r)
    (h : Good i f A) : ∃ s : Multiset (Atom i f), formal s = A.code := by
  suffices ∀ m : ℕ, A.dim = m → ∃ s : Multiset (Atom i f), formal s = A.code from this _ rfl
  intro m hm
  induction m using Nat.strong_induction_on generalizing A with
  | h m ih =>
    by_cases hz : A.dim = 0
    · exact ⟨0,(zero_dim hz).symm⟩
    have h₁ := Module.finrank_pos_iff.mp (show 0 < A.dim from Nat.pos_of_ne_zero hz)
    by_cases ha : Simple A
    · exact ⟨⟨_,A,rfl,h,ha⟩ ::ₘ 0, by rw [formal_cons,formal_empty,add_zero]⟩
    have hex : ∃ U : Submodule ℂ A.E, stable A.r U ∧ U ≠ ⊥ ∧ U ≠ ⊤ := by
      by_contra! hf
      exact ha ⟨h₁,fun U hu ↦ or_iff_not_imp_left.mpr (hf U hu)⟩
    obtain ⟨U,hu,hn,ht⟩ := hex
    obtain ⟨V,hv,hc⟩ := hs h U hu
    have hn' : V ≠ ⊤ := fun h ↦ hn (by simpa [h] using hc.disjoint.eq_bot)
    have lu : (sub (A:=A) hu).dim < m := by
      rw [← hm]
      simpa only [finrank_top] using
        Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
    have lv : (sub (A:=A) hv).dim < m := by
      rw [← hm]
      simpa only [finrank_top] using
        Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn')
    obtain ⟨s,he⟩ := ih _ lu (h.sub hu) rfl
    obtain ⟨t,he'⟩ := ih _ lv (h.sub hv) rfl
    exact ⟨s+t, by rw [formal_add,he,he']; exact compl_code (A:=A) hu hv hc⟩

def toClass (s : Multiset (Atom i f)) : Class i f := ⟨formal s,formal_good s⟩

def classes (hs : ∀ {A : Rep G}, Good i f A → split A.r) :
    Multiset (Atom i f) ≃ Class i f := Equiv.ofBijective toClass (by
  constructor
  · exact fun s t h ↦ formal_inj (congrArg Subtype.val h)
  intro c
  obtain ⟨A,ha,h⟩ := c.prop
  obtain ⟨s,h'⟩ := factorization hs h
  exact ⟨s,Subtype.ext (h'.trans ha)⟩)

end Rep

end WD

end BUFM.LLC
end

end
