import GKCoefficients
import CoreBatch10897


-- GKContragradient
section



set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
open MeasureTheory 
open scoped ENNReal NNReal
variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
variable {V : Type u} [AddCommGroup V] [Module F V]
variable {r : G →* Module.End F V} {j : F ≃+* ℂ} {T P : Module.End F V}
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.SmoothDual
variable [T2Space G] [NonarchimedeanGroup G]
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands
theorem dual_separates (hs : simpleRep r) {N : Submodule F (vectors r)}
    (hm : Preserved (F:=F) (W:=↥(vectors r)) (SmoothDual.action r) N) (hn : N ≠ ⊥) (x : V)
    (hx : ∀ l ∈ N, l.val x = 0) : x = 0 := by
  let H : Submodule F V := {
    carrier := {y | ∀ l ∈ N, l.val y = 0}
    zero_mem' := fun _ _ ↦ map_zero _
    add_mem' := fun {u v} hu hv l hl ↦ by rw [map_add,hu l hl,hv l hl,zero_add]
    smul_mem' := fun c y hy l hl ↦ by rw [map_smul,hy l hl,smul_zero] }
  have hH : Preserved r H := by
    intro g y hy l hl
    have hh := hy _ (hm g⁻¹ _ hl)
    change l.val (r (g⁻¹)⁻¹ y) = 0 at hh
    rwa [inv_inv] at hh
  rcases hs H hH with h|h
  · have hh : x ∈ H := hx
    rwa [h,Submodule.mem_bot] at hh
  obtain ⟨l,hl,hne⟩ := (Submodule.ne_bot_iff _).mp hn
  exact (hne (Subtype.ext (LinearMap.ext fun v ↦
    (show v ∈ H by rw [h]; exact Submodule.mem_top) l hl))).elim

theorem dual_matches (hs : simpleRep r) {N : Submodule F (vectors r)}
    (hm : Preserved (F:=F) (W:=↥(vectors r)) (SmoothDual.action r) N) (hn : N ≠ ⊥)
    (A : Submodule F V) [FiniteDimensional F A] (z : vectors r) :
    ∃ l ∈ N, ∀ x ∈ A, l.val x = z.val x := by
  let t : vectors r →ₗ[F] Module.Dual F A := A.subtype.dualMap.comp (vectors r).subtype
  have hz : t z ∈ N.map t := by
    by_contra h
    obtain ⟨b,hb,he⟩ := Submodule.exists_dual_map_eq_bot_of_nmem h inferInstance
    obtain ⟨y,rfl⟩ := (Module.evalEquiv F A).surjective b
    have cz : y.val = 0 := by
      apply dual_separates hs hm hn
      intro l hl
      have q : Module.evalEquiv F A y (t l) ∈ (N.map t).map (Module.evalEquiv F A y) :=
        ⟨_,⟨_,hl,rfl⟩,rfl⟩
      rw [he,Submodule.mem_bot] at q
      exact q
    apply hb
    change z.val y.val = 0
    rw [cz,map_zero]
  obtain ⟨l,hl,hlz⟩ := hz
  exact ⟨l,hl,fun x hx ↦ LinearMap.congr_fun hlz ⟨x,hx⟩⟩

end BUFM.Jacquet.Transpose
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
open MeasureTheory 
open scoped ENNReal NNReal
variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
variable {V : Type u} [AddCommGroup V] [Module F V]
variable {r : G →* Module.End F V} {j : F ≃+* ℂ} {T P : Module.End F V}
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.SmoothDual
variable [T2Space G] [NonarchimedeanGroup G]
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands
theorem level_average {W : Type u} [AddCommGroup W] [Module F W]
    {s : G →* End F W} (hs : smooth s) (K : CompactLevel G) (w : W) :
    ∃ y, Average (s.comp K.sub.subtype) w y := by
  letI : CompactSpace K.sub := isCompact_iff_compactSpace.mp K.compact
  apply average_exists
  apply smooth_vector
  exact (continuous_subtype_val.tendsto (1 : K.sub)).eventually (hs w)

theorem dual_smooth (r : G →* End F V) :
    smooth (F:=F) (V:=↥(vectors r)) (SmoothDual.action r) := by
  intro w
  have h : ∀ᶠ g in 𝓝 (1:G), SmoothDual.full r g w.val = w.val := w.property
  exact h.mono fun g hg ↦ Subtype.ext hg

theorem dual_average (K : CompactLevel G) {N : Submodule F (vectors r)}
    (hm : Preserved (F:=F) (W:=↥(vectors r)) (SmoothDual.action r) N)
    {l : vectors r} (hl : l ∈ N) : ∃ y ∈ N,
    Average (F:=F) (V:=↥(vectors r)) ((SmoothDual.action r).comp K.sub.subtype) l y := by
  obtain ⟨y,hy⟩ := level_average (dual_smooth r) K l
  refine ⟨y,?_,hy⟩
  by_contra h
  obtain ⟨b,hb,he⟩ := Submodule.exists_dual_map_eq_bot_of_nmem (R:=F) (M:=↥(vectors r)) (p:=N) h inferInstance
  apply hb
  apply hy.mix b 0
  intro g
  have hh : b (SmoothDual.action r g.val l) ∈ N.map b :=
    ⟨_,hm g.val l hl,rfl⟩
  rw [he, Submodule.mem_bot] at hh
  exact hh

end BUFM.Jacquet.Transpose
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
open MeasureTheory 
open scoped ENNReal NNReal
variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
variable {V : Type u} [AddCommGroup V] [Module F V]
variable {r : G →* Module.End F V} {j : F ≃+* ℂ} {T P : Module.End F V}
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.SmoothDual
variable [T2Space G] [NonarchimedeanGroup G]
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands
theorem dual_from_fixed (K : CompactLevel G) (hr : smooth r)
    {l z : vectors r}
    (hw : ∀ k : K.sub, SmoothDual.action r k.val l = l)
    (hz : ∀ k : K.sub, SmoothDual.action r k.val z = z)
    (he : ∀ v ∈ fixed r K.sub, l.val v = z.val v) : l = z := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  obtain ⟨v,hv⟩ := level_average hr K x
  have hh (b : vectors r) (hb : ∀ k : K.sub, SmoothDual.action r k.val b = b) :
      b.val v = b.val x := by
    apply hv.mix b.val (b.val x)
    intro g
    have eq := LinearMap.congr_fun (congrArg Subtype.val (hb g⁻¹)) x
    change b.val (r (g.val⁻¹)⁻¹ x) = b.val x at eq
    rw [inv_inv] at eq
    exact eq
  exact (hh l hw).symm.trans ((he v hv.fixed).trans (hh z hz))

theorem dual_fixed_in (hr : smooth r) (ha : admissible r) (hs : simpleRep r)
    {N : Submodule F (vectors r)}
    (hm : Preserved (F:=F) (W:=↥(vectors r)) (SmoothDual.action r) N)
    (hn : N ≠ ⊥) (K : CompactLevel G) (z : vectors r)
    (hz : ∀ k : K.sub, SmoothDual.action r k.val z = z) : z ∈ N := by
  letI := ha K
  obtain ⟨l,hl,he⟩ := dual_matches hs hm hn (fixed r K.sub) z
  obtain ⟨w,hw,hw'⟩ := dual_average K hm hl
  suffices w = z from this ▸ hw
  apply dual_from_fixed K hr hw'.fixed hz
  intro v hv
  rw [← he v hv]
  let t := ((Module.Dual.eval F V) v).comp (vectors r).subtype
  apply hw'.mix t (l.val v)
  intro k
  change l.val (r k.val⁻¹ v) = l.val v
  exact congrArg l.val (hv k⁻¹)

end BUFM.Jacquet.Transpose
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
open MeasureTheory 
open scoped ENNReal NNReal
variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
variable {V : Type u} [AddCommGroup V] [Module F V]
variable {r : G →* Module.End F V} {j : F ≃+* ℂ} {T P : Module.End F V}
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.SmoothDual
variable [T2Space G] [NonarchimedeanGroup G]
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands
theorem simple_dual_twist (R : Ranked σ) (L : CompactLevel G)
    (hr : smooth r) (ha : admissible r) (hs : simpleRep r) :
    simpleRep (F:=F) (V:=↥(vectors r)) ((SmoothDual.action r).comp σ.toMonoidHom) := by
  intro N hN
  by_cases hn : N = ⊥
  · exact Or.inl hn
  right
  rw [eq_top_iff]
  intro z _
  obtain ⟨K,hk,hK⟩ := R.flip.basis R.cont.inv L.compact L.opened _ (dual_smooth r z)
  have hm : Preserved (F:=F) (W:=↥(vectors r)) (SmoothDual.action r) N := by
    intro g w hw
    obtain ⟨a,rfl⟩ := σ.surjective g
    exact hN a w hw
  exact dual_fixed_in hr ha hs hm hn ⟨K,hK.compact,hK.opened⟩ z (fun k ↦ hk k.property)

end BUFM.Jacquet.Transpose
end


end


-- GKGeneric
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
open MeasureTheory 
open scoped ENNReal NNReal
variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
variable {V : Type u} [AddCommGroup V] [Module F V]
variable {r : G →* Module.End F V} {j : F ≃+* ℂ} {T P : Module.End F V}
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.SmoothDual
variable [T2Space G] [NonarchimedeanGroup G]
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands
theorem trace_nonzero (K : CompactLevel G) (ha : admissible r)
    (h : acts μ j r (marker F K.sub) P) (hn : fixed r K.sub ≠ ⊥) :
    finiteTrace (P * r 1) ≠ 0 := by
  letI := ha K
  letI : Nontrivial (fixed r K.sub) := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨c,hc,he⟩ := marker_scale K h
  have eq : (P.codRestrict _ (marker_range h)).comp (fixed r K.sub).subtype =
      c • (LinearMap.id : End F (fixed r K.sub)) :=
    LinearMap.ext fun v ↦ Subtype.ext (he v.val v.property)
  rw [map_one,mul_one,trace_on (marker_range h),eq,map_smul,LinearMap.trace_id,
    smul_eq_mul]
  exact mul_ne_zero hc (Nat.cast_ne_zero.mpr (Module.finrank_pos.ne'))

theorem trace_expansion (R : Ranked σ) (K : CompactLevel G)
    (h : acts μ j r (marker F K.sub) P)
    {ι : Type u} [Fintype ι] (b : _root_.Basis ι F (fixed r K.sub)) :
    ∃ l : ι → vectors r, ∀ g, finiteTrace (P * r g) = ∑ i, (l i).val (r g (b i).val) := by
  let Q := P.codRestrict _ (marker_range h)
  let l : ι → Module.Dual F V := fun i ↦ (b.coord i).comp Q
  have hl (i : ι) : l i ∈ vectors r := by
    change ∀ᶠ g in 𝓝 (1:G), SmoothDual.full r g (l i) = l i
    filter_upwards [K.opened.mem_nhds K.sub.one_mem] with g hg
    apply LinearMap.ext
    intro x
    change b.coord i (Q (r g⁻¹ x)) = b.coord i (Q x)
    exact congrArg (b.coord i) (Subtype.ext (marker_right K R h _ (K.sub.inv_mem hg) _))
  refine ⟨fun i ↦ ⟨l i,hl i⟩,fun g ↦ ?_⟩
  letI : FiniteDimensional F (fixed r K.sub) := Module.Finite.of_basis b
  have hm : ∀ x, (P * r g) x ∈ fixed r K.sub := fun x ↦ marker_range h (r g x)
  rw [trace_on hm,LinearMap.trace_eq_matrix_trace F b,Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.diag_apply,LinearMap.toMatrix_apply]; rfl

end BUFM.Jacquet.Transpose
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
open MeasureTheory 
open scoped ENNReal NNReal
variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
variable {V : Type u} [AddCommGroup V] [Module F V]
variable {r : G →* Module.End F V} {j : F ≃+* ℂ} {T P : Module.End F V}
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.SmoothDual
variable [T2Space G] [NonarchimedeanGroup G]
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands
theorem twist_iso (R : Ranked σ) (K : CompactLevel G) (hk : Level K.sub (anti σ))
    (hr : smooth r) (ha : admissible r) (hs : simpleRep r)
    (h : acts μ j r (marker F K.sub) P) (hn : fixed r K.sub ≠ ⊥) :
    ∃ e : V ≃ₗ[F] (vectors r), ∀ g v, e (r (σ g) v) = SmoothDual.action r g (e v) := by
  letI := ha K
  let ι := ULift.{u} (Fin (Module.finrank F (fixed r K.sub)))
  let b : _root_.Basis ι F (fixed r K.sub) :=
    (Module.finBasis F (fixed r K.sub)).reindex Equiv.ulift.symm
  obtain ⟨l,hl⟩ := trace_expansion R K h b
  let v := fun i : ι ↦ (b i).val
  let m : ι → Module.Dual F (vectors r) :=
    fun i ↦ (Module.Dual.eval F V (v i)).comp (vectors r).subtype
  let C := fun g ↦ finiteTrace (P * r g)
  have hc : ∀ g, C g =
      ∑ i, m i (SmoothDual.action r (σ g) (l i)) := fun g ↦
    (marker_trace R K hk hr ha h g).trans (hl (anti σ g))
  obtain ⟨e,he⟩ := character_overlap hs (simple_dual_twist R K hr ha hs)
    (fun i ↦ (l i).val) v m l C (trace_nonzero K ha h hn) hl hc
  refine ⟨e, fun g x ↦ ?_⟩
  have eq := he (σ g) x
  change e _ = SmoothDual.action r (σ (σ g)) (e x) at eq
  rwa [R.involutive] at eq

theorem generic_gk (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (j : F ≃+* ℂ) (R : Ranked σ) (L : CompactLevel G)
    (hr : smooth r) (ha : admissible r) (hs : simpleRep r) [Nontrivial V] :
    ∃ e : V ≃ₗ[F] (vectors r), ∀ g v, e (r (σ g) v) = SmoothDual.action r g (e v) := by
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  obtain ⟨K,hk,hK⟩ := R.flip.basis R.cont.inv L.compact L.opened _ (hr x)
  let A : CompactLevel G := ⟨K,hK.compact,hK.opened⟩
  obtain ⟨P,hP⟩ := operator_exists μ j (marker_basic F A) hr
  exact twist_iso R A hK hr ha hs hP ((Submodule.ne_bot_iff _).mpr
    ⟨x,fun k ↦ hk k.property,hx⟩)

end BUFM.Jacquet.Transpose
end


end
