import CoreBatch10075


-- RedIJPair
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
namespace Orbit
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory
open scoped ComplexConjugate

abbrev Pair := ℂ × ℂ
def wedge (x y : Pair) := x.1*y.2-y.1*x.2

def in_first (a : ℂ) (y : Pair) : Pair →L[ℂ] ℂ :=
  (a*y.2) • (ContinuousLinearMap.fst ℂ ℂ ℂ) - (a*y.1) • (ContinuousLinearMap.snd ℂ ℂ ℂ)

def in_second (a : ℂ) (x : Pair) : Pair →L[ℂ] ℂ :=
  (a*x.1) • (ContinuousLinearMap.snd ℂ ℂ ℂ) - (a*x.2) • (ContinuousLinearMap.fst ℂ ℂ ℂ)

lemma in_first_apply (a : ℂ) (x y : Pair) : in_first a y x = a * wedge x y := by
  change a*y.2*x.1-a*y.1*x.2 = _
  rw [wedge];ring

lemma in_second_apply (a : ℂ) (x y : Pair) : in_second a x y = a * wedge x y := by
  change a*x.1*y.2-a*x.2*y.1 = _
  rw [wedge];ring

lemma wedge_smul (a b : ℂ) (x y : Pair) : wedge (a • x) (b • y) = (a*b) * wedge x y := by
  simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma positive_box {Z : G → Pair} (hZ : Continuous Z) {x y : G}
    (h : wedge (Z x) (Z y) ≠ 0) :
    ∃ a : ℂ, ∃ V ∈ 𝓝 x, ∃ W ∈ 𝓝 y, ∀ s ∈ V, ∀ t ∈ W, 0 < (a * wedge (Z s) (Z t)).re := by
  let a := (wedge (Z x) (Z y))⁻¹
  let f : G × G → ℝ := fun p => (a * wedge (Z p.1) (Z p.2)).re
  have hc : Continuous f :=
    Complex.continuous_re.comp (continuous_const.mul
      (((hZ.comp continuous_fst).fst.mul (hZ.comp continuous_snd).snd).sub
        ((hZ.comp continuous_snd).fst.mul (hZ.comp continuous_fst).snd)))
  have hp : 0 < f (x,y) := by simp only [f,a,inv_mul_cancel₀ h,Complex.one_re,zero_lt_one]
  have he : f ⁻¹' Ioi 0 ∈ 𝓝 x ×ˢ 𝓝 y := by
    rw [← nhds_prod_eq]
    exact hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp)
  obtain ⟨V,hV,W,hW,hw⟩ := Filter.mem_prod_iff.mp he
  exact ⟨a,V,hV,W,hW,fun s hs t ht => hw (show (s,t) ∈ V ×ˢ W from ⟨hs,ht⟩)⟩

variable {C : Chart G E} {U K : Set G} {A : Cell C U}
    {F : space C →ₗ[ℂ] Pair} [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [μ.IsHaarMeasure] [LocallyCompactSpace G] {c : ℂ} {Z : G → Pair}

namespace Density

lemma evaluate (d : Density A μ F K c Z) (hk : K ⊆ U) (hZ : Continuous Z) (L : Pair →L[ℂ] ℂ)
    {p : space C} (hp : tsupport p.val ⊆ K) :
    L (c • F p) = ∫ y, A.reverse p y * L (Z y) ∂μ := by
  have h := hp.trans hk
  have hi : Integrable (fun y => A.reverse p y • Z y) μ :=
    ((A.reverse_cont h).smul hZ).integrable_of_hasCompactSupport
      ((A.reverse_compact h).smul_right (f':=Z))
  rw [d _ hp,← L.integral_comp_comm hi]
  simp only [map_smul,smul_eq_mul]

lemma positive (d : Density A μ F K c Z) (hk : K ⊆ U) (hZ : Continuous Z) (L : Pair →L[ℂ] ℂ)
    {p : space C} (hp : tsupport p.val ⊆ K) {x : G} (hx : Bump (A.reverse p) x)
    (h : ∀ y, A.reverse p y ≠ 0 → 0 < (L (Z y)).re) : 0 < (L (c • F p)).re := by
  rw [d.evaluate hk hZ L hp]
  exact bump_positive μ hx (A.reverse_cont (hp.trans hk)) (A.reverse_compact (hp.trans hk))
    (L.continuous.comp hZ) h

lemma killed (d : Density A μ F K c Z) (hk : K ⊆ U) (hZ : Continuous Z) (L : Pair →L[ℂ] ℂ)
    {p : space C} (hp : tsupport p.val ⊆ K)
    (h : ∀ y, A.reverse p y ≠ 0 → L (Z y) = 0) : L (c • F p) = 0 := by
  rw [d.evaluate hk hZ L hp]
  have he : (fun y => A.reverse p y * L (Z y)) = fun _ => 0 :=
    funext fun y => (eq_or_ne (A.reverse p y) 0).elim (fun e => by rw [e,zero_mul])
      (fun e => by rw [h y e,mul_zero])
  rw [he,integral_zero]

end Density


end Orbit
end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedIJLocal
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
namespace Orbit
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory
variable {C : Chart G E} {U K V W : Set G} {A : Cell C U}
    {F : space C →ₗ[ℂ] Pair} {x y : G}

namespace Cell

lemma reverse_nonzero (A : Cell C U) {p : space C} (he : A.reverse p x ≠ 0) :
    x ∈ U ∧ A.turn x ∈ tsupport p.val := by
  have hx : x ∈ U := Classical.byContradiction fun h => he (A.reverse_out p h)
  exact ⟨hx,subset_tsupport _ (fun h => he ((A.reverse_of_mem _ hx).trans h))⟩

variable [LocallyCompactSpace G]

lemma window (hx : x ∈ U) (ht : A.turn x ∈ interior K) (hV : V ∈ 𝓝 x) :
    interior K ∩ A.turn ⁻¹' V ∈ 𝓝 (A.turn x) := by
  apply inter_mem (isOpen_interior.mem_nhds ht)
  apply (A.at_turn (A.turn_mem hx)).preimage_mem_nhds
  rwa [A.turn_turn hx]

lemma reverse_window {p : space C} (hp : tsupport p.val ⊆ interior K ∩ A.turn ⁻¹' V)
    (he : A.reverse p x ≠ 0) : x ∈ V := by
  obtain ⟨hx,ht⟩ := A.reverse_nonzero he
  have h : A.turn (A.turn x) ∈ V := (hp ht).2
  rwa [A.turn_turn hx] at h

lemma aligned [FiniteDimensional ℝ E] (h : EigenLine A F) (hx : x ∈ U) (hy : y ∈ U)
    (ht : A.turn x ∈ interior K) (hu : A.turn y ∈ interior K) (hV : V ∈ 𝓝 x) (hW : W ∈ 𝓝 y) :
    ∃ p q : space C, tsupport p.val ⊆ K ∧ tsupport q.val ⊆ K ∧
      Bump (A.reverse p) x ∧ Bump (A.reverse q) y ∧
      (∀ s, A.reverse p s ≠ 0 → s ∈ V) ∧ (∀ t, A.reverse q t ≠ 0 → t ∈ W) ∧
      ∃ z : ℂ, F q = z • F p := by
  obtain ⟨a,ha,he⟩ := A.transitive (A.turn_mem hx) (A.turn_mem hy)
  have hd : A.move a ⁻¹' (interior K ∩ A.turn ⁻¹' W) ∈ 𝓝 (A.turn x) := by
    apply (A.cont_move a).continuousAt.preimage_mem_nhds
    rw [he]
    exact window hy hu hW
  obtain ⟨p,hp,hs⟩ := exists_bump C (inter_mem (window hx ht hV) hd)
  let q := A.pull a p
  have hq : Bump q.val (A.turn y) := he ▸ A.pull_bump hp a
  have hp' : tsupport p.val ⊆ interior K ∩ A.turn ⁻¹' V := fun _ h => (hs h).1
  have hq' : tsupport q.val ⊆ interior K ∩ A.turn ⁻¹' W := by
    apply (A.pull_support a p).trans
    rintro _ ⟨b,hb,rfl⟩
    exact (hs hb).2
  obtain ⟨z,hz⟩ := h a ha
  exact ⟨p,q,fun _ h => interior_subset (hp' h).1,fun _ h => interior_subset (hq' h).1,
    A.reverse_bump hx hp,A.reverse_bump hy hq,fun _ => reverse_window hp',
    fun _ => reverse_window hq',z,hz p⟩

end Cell

variable [LocallyCompactSpace G] [FiniteDimensional ℝ E]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [μ.IsHaarMeasure] {c : ℂ} {Z : G → Pair}

lemma Density.wedge_eq (d : Density A μ F K c Z) (hk : K ⊆ U) (hZ : Continuous Z)
    (h : EigenLine A F) (hx : x ∈ U) (hy : y ∈ U)
    (ht : A.turn x ∈ interior K) (hu : A.turn y ∈ interior K) :
    wedge (Z x) (Z y) = 0 := by
  by_contra hn
  obtain ⟨a,V,hV,W,hW,hpos⟩ := positive_box hZ hn
  obtain ⟨p,q,hp,hq,hp',hq',h₁,h₂,z,hz⟩ := Cell.aligned h hx hy ht hu hV hW
  have ha : 0 < (in_second a (c • F p) (c • F q)).re := by
    apply d.positive hk hZ _ hq hq'
    intro t h'
    rw [in_second_apply,← in_first_apply]
    apply d.positive hk hZ _ hp hp'
    intro s h''
    rw [in_first_apply]
    exact hpos s (h₁ s h'') t (h₂ t h')
  rw [in_second_apply,hz,smul_smul,wedge_smul] at ha
  simp only [wedge,sub_self,mul_zero,Complex.zero_re,lt_self_iff_false] at ha


end Orbit
end BUFM.Jacquet.Whittaker.Tests
end

end


-- RedIJRank
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Tests

open Filter Topology Set Module
open scoped Classical ContDiff
universe u v w z
namespace Orbit
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y]


open MeasureTheory Asymptotic
variable {C : Chart G E} {U K : Set G} {A : Cell C U}
    {F : space C →ₗ[ℂ] Pair} [LocallyCompactSpace G] [FiniteDimensional ℝ E]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [μ.IsHaarMeasure] {c : ℂ} {Z : G → Pair}

lemma Density.rank (d : Density A μ F K c Z) (hk : K ⊆ U) (hZ : Continuous Z)
    (hc : c ≠ 0) (h : EigenLine A F) (p q : space C)
    (hp : tsupport p.val ⊆ interior K) (hq : tsupport q.val ⊆ interior K) :
    wedge (F p) (F q) = 0 := by
  have he : in_first 1 (c • F q) (c • F p) = 0 := by
    apply d.killed hk hZ _ (hp.trans interior_subset)
    intro x hx
    obtain ⟨hx,hx'⟩ := A.reverse_nonzero hx
    rw [in_first_apply,← in_second_apply]
    apply d.killed hk hZ _ (hq.trans interior_subset)
    intro y hy
    obtain ⟨hy,hy'⟩ := A.reverse_nonzero hy
    rw [in_second_apply,d.wedge_eq hk hZ h hx hy (hp hx') (hq hy'),mul_zero]
  rw [in_first_apply,wedge_smul,one_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hc hc)

theorem Cell.rank [μ.IsMulRightInvariant] {I : Type z} [Fintype I] {D : I → Motion C}
    (h : EigenLine A F) (ho : FiniteOrder (scale μ D) F)
    (p q : space C) (hp : tsupport p.val ⊆ U) (hq : tsupport q.val ⊆ U) :
    wedge (F p) (F q) = 0 := by
  by_cases hn : F p = 0
  · simp [wedge,hn]
  have hK : IsCompact (tsupport p.val ∪ tsupport q.val) := (Tests.compact p).union (Tests.compact q)
  obtain ⟨K,hK,hsub,hk⟩ := exists_compact_between hK A.open_ (union_subset hp hq)
  obtain ⟨hp',hq'⟩ := union_subset_iff.mp hsub
  obtain ⟨c,hc,Z,hZ,d⟩ := Cell.density h ho hK hk (hp'.trans interior_subset) hn
  exact d.rank hk hZ hc h p q hp' hq'


end Orbit
end BUFM.Jacquet.Whittaker.Tests
end

end
