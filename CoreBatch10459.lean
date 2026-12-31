import CoreBatch00575
import CoreBatch10353
import Mathlib.Topology.Compactness.SigmaCompact
import CoreBatch00576
import CoreBatch00604
import CoreBatch00615
import CoreBatch00414
import CoreBatch00744
import CoreBatch00425
import CoreBatch10017
import CartanSupport
import FiniteProductClasses
import CoreBatch00639
import CoreBatch00464
import CoreBatch10348
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Trace.Basic


-- CountableMoves
section




/-! # Countability of the finite translates of a single smooth vector -/
noncomputable section
namespace BUFM.PositiveBG.FormTests
open Topology Filter Matrix NumberField IsDedekindDomain
open scoped Classical NumberField
universe u
set_option synthInstance.maxHeartbeats 560000
set_option maxHeartbeats 3200000

theorem locally_constant_countable {X Y : Type*} [TopologicalSpace X] [SigmaCompactSpace X]
    {f : X → Y} (h : IsLocallyConstant f) : (Set.range f).Countable := by
  obtain ⟨s,hs,e⟩ := countable_cover_nhds_of_sigmaCompact
    (f:=fun x ↦ {y | f y = f x}) (fun x ↦ (IsLocallyConstant.iff_eventually_eq f).mp h x)
  apply (hs.image f).mono
  rintro _ ⟨x,rfl⟩
  have hx : x ∈ ⋃ z ∈ s, {y | f y = f z} := by rw [e]; exact Set.mem_univ _
  obtain ⟨z,hz,hf⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨z,hz,Eq.symm hf⟩

theorem units_sigma (R : Type u) [Monoid R] [TopologicalSpace R] [T1Space R]
    [ContinuousMul R] [SigmaCompactSpace R] : SigmaCompactSpace Rˣ := by
  let Z : Set (R × R) := {p | p.1 * p.2 = 1 ∧ p.2 * p.1 = 1}
  have hz : IsClosed Z :=
    ((isClosed_singleton (x:=(1:R))).preimage (continuous_fst.mul continuous_snd)).inter
      ((isClosed_singleton (x:=(1:R))).preimage (continuous_snd.mul continuous_fst))
  letI := hz.sigmaCompactSpace
  let f : Z → Rˣ := fun p ↦ ⟨p.val.1,p.val.2,p.property.1,p.property.2⟩
  have hc : Continuous f :=
    Units.continuous_iff.mpr ⟨continuous_subtype_val.fst,continuous_subtype_val.snd⟩
  have ho : Function.Surjective f := fun b ↦ ⟨⟨(b.val,b.inv),b.val_inv,b.inv_val⟩,Units.ext rfl⟩
  rw [← isSigmaCompact_univ_iff,← Set.range_eq_univ.mpr ho]
  exact isSigmaCompact_range hc

theorem gl_sigma {R ι : Type u} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] [SigmaCompactSpace R] [Fintype ι] [DecidableEq ι] :
    SigmaCompactSpace (GL ι R) := by
  haveI : SigmaCompactSpace (Matrix ι ι R) :=
    inferInstanceAs (SigmaCompactSpace (ι → ι → R))
  exact units_sigma _

open SinglePlace.Induction
abbrev FinRing (K : Type u) [Field K] [NumberField K] := FiniteAdeleRing (𝓞 K) K

theorem finite_adele_sigma (K : Type u) [Field K] [NumberField K]
    (ha : ∀ y : FinRing K, ∃ x : K,
      y - algebraMap K (FinRing K) x ∈ Set.range (FiniteUnits.inclusion K)) :
    SigmaCompactSpace (FinRing K) := by
  haveI : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  haveI := fun v : Place K ↦ FiniteUnits.compact_ring v
  have hi : IsCompact (Set.range (FiniteUnits.inclusion K)) :=
    isCompact_range (FiniteUnits.inclusion_open K).continuous
  let S (x : K) := (fun u ↦ u + algebraMap K (FinRing K) x) '' Set.range (FiniteUnits.inclusion K)
  have he : (⋃ x, S x) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x,hx⟩ := ha y
    exact Set.mem_iUnion.mpr ⟨x,_,hx,sub_add_cancel _ _⟩
  apply isSigmaCompact_univ_iff.mp
  rw [←he]
  exact isSigmaCompact_iUnion S fun x ↦
    (hi.image (continuous_id.add continuous_const)).isSigmaCompact

theorem countable_moves {A K ι : Type u} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
    (ha : ∀ y : FinRing K, ∃ x : K,
      y - algebraMap K (FinRing K) x ∈ Set.range (FiniteUnits.inclusion K))
    {x : Fn A (GL ι (FinRing K))} (h : IsLocallyConstant (fun g ↦ move g x)) :
    (Set.range fun g ↦ move g x).Countable := by
  haveI := finite_adele_sigma K ha
  haveI := gl_sigma (R:=FinRing K) (ι:=ι)
  exact locally_constant_countable h

end BUFM.PositiveBG.FormTests
end

end


-- FinitePivots
section



/-! # Stable range one for finite adeles -/
noncomputable section
namespace BUFM.PositiveBG.FormTests
open Topology Filter Matrix NumberField IsDedekindDomain
open scoped Classical NumberField
universe u
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 1400000
namespace Pivot

theorem local_inverse {R : Type*} [CommRing R] [IsLocalRing R] (a b : R) :
    ∃ t y : R, (a + t * (1 - b * a)) * y = 1 := by
  have h : (b - 1)*a + (a + 1 * (1 - b * a)) = 1 := by ring
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h with ha|ha
  · have h' := isUnit_of_mul_isUnit_right ha
    refine ⟨0,h'.unit.inv,?_⟩
    rw [zero_mul,add_zero]
    exact h'.unit.val_inv
  exact ⟨1,ha.unit.inv,ha.unit.val_inv⟩

theorem integral_inverse {E : Type*} [Field E] (O : ValuationSubring E) (a b : E) :
    ∃ t y : E, (a + t * (1 - b * a)) * y = 1 ∧
      (a ∈ O → b ∈ O → t ∈ O ∧ y ∈ O) := by
  by_cases h : a ∈ O ∧ b ∈ O
  · obtain ⟨t,y,he⟩ := local_inverse (⟨a,h.1⟩ : O) ⟨b,h.2⟩
    exact ⟨t.val,y.val,congrArg Subtype.val he,fun _ _ ↦ ⟨t.prop,y.prop⟩⟩
  obtain ⟨t,y,he⟩ := local_inverse a b
  exact ⟨t,y,he,fun ha hb ↦ False.elim (h ⟨ha,hb⟩)⟩

theorem finite (K : Type u) [Field K] [NumberField K] : Stable (FinRing K) := by
  intro a b
  choose t y ht hy using fun v : HeightOneSpectrum (𝓞 K) ↦
    integral_inverse (v.adicCompletionIntegers K) (a v) (b v)
  let u : FinRing K := ⟨t,(a.property.and b.property).mono fun v hv ↦ (hy v hv.1 hv.2).1⟩
  let w : FinRing K := ⟨y,(a.property.and b.property).mono fun v hv ↦ (hy v hv.1 hv.2).2⟩
  exact ⟨u,(Units.mkOfMulEqOne (a + u * (1 - b * a)) w
    (FiniteAdeleRing.ext K ht)).isUnit⟩

end Pivot
end BUFM.PositiveBG.FormTests
end

end


-- CentralOnProduct
section








/-! # Scalar action of the centre before proving admissibility -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Module
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
  {r : H →* End F V} {x y : V}
variable {I : Type u} [DecidableEq I] {G : I → Type u} [∀ i, Group (G i)]
    {R : (∀ i, G i) →* End F V}

open Matrix Control PositiveBG FormTests
open Parabolic.Blocks

theorem field_sigma {P : Panel.Place.{u}} (T : PlaceRing.PanelTopology P)
    (d : P.Valuation) : letI := T.top
    SigmaCompactSpace P.F := by
  letI := T.top
  letI := T.ring
  let S (z : ℤ) := (fun a : P.F ↦ (P.uniformizer^z).val * a) '' (P.O : Set P.F)
  have he : (⋃ z, S z) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x = 0
    · exact Set.mem_iUnion.mpr ⟨0,0,P.O.zero_mem,(mul_zero _).trans hx.symm⟩
    obtain ⟨y,hy,z,hz⟩ := d.toDiscrete.decompose (Units.mk0 x hx)
    exact Set.mem_iUnion.mpr ⟨z,y.val,(d.integral_iff y).mpr hy.ge,
      congrArg Units.val hz.symm⟩
  apply isSigmaCompact_univ_iff.mp
  rw [← he]
  exact isSigmaCompact_iUnion S fun z ↦
    (T.cp.image (continuous_const.mul continuous_id)).isSigmaCompact

theorem Simple.scalar [IsAlgClosed F] [Uncountable F] [TopologicalSpace H]
    [IsTopologicalGroup H] [SigmaCompactSpace H] (hs : Simple r)
    (hr : LocallyFixed r) (hx : x ≠ 0) (a : H) (ha : ∀ g, Commute a g) :
    ∃ c : F, ∀ y, r a y = c • y := by
  have hm := CountableSchur.small_of_countable (F:=F) _
    (locally_constant_countable (hr.constant x)) (hs.cyclic hx)
  obtain ⟨c,hc⟩ := CountableSchur.scalar (r a) hm (fun U h ↦ hs U
    (fun g ↦ h (r g) ((ha g).map r)))
  exact ⟨c,fun y ↦ by rw [hc]; rfl⟩

variable {P : Panel.Place.{u}} [Fintype I] (D : I → Type u)
    [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

theorem scalar_slot [IsAlgClosed F] [Uncountable F] (T : PlaceRing.PanelTopology P)
    (d : P.Valuation) (R : (∀ i, GL (D i) P.F) →* End F V)
    (h : Simple R) (hr : letI := T.top
                         letI := T.ring
                         LocallyFixed R)
    (hx : x ≠ 0) (i : I) (z : P.Fˣ) :
    ∃ c : F, ∀ y, slot R i (scalarElement (D i) P.F z) y = c • y := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  haveI := field_sigma T d
  haveI : ∀ j, SigmaCompactSpace (GL (D j) P.F) := fun j ↦ gl_sigma
  apply h.scalar hr hx (Pi.mulSingle i (scalarElement (D i) P.F z))
  intro g
  let t : ∀ j, GL (D j) P.F := Pi.mulSingle i (scalarElement (D i) P.F z)
  show t * g = g * t
  funext j
  change t j * g j = g j * t j
  unfold t
  by_cases e : j = i
  · subst j
    rw [Pi.mulSingle_eq_same]
    exact Units.ext (Matrix.scalar_commute z.val (fun _ ↦ Commute.all _ _) (g i).val).eq
  rw [Pi.mulSingle_eq_of_ne e,one_mul,mul_one]

end BUFM.Jacquet.Factors
end

end


-- CuspidalProductBound
section





/-! # Finite-dimensional fixed vectors for a cuspidal representation of a product -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Matrix Control Control.Panel
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 430000
set_option linter.unusedSectionVars false
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}

open Parabolic
variable {I : Type u} [LinearOrder I] [Fintype I] {D : I → Type u}
    [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    {F V : Type u} [Field F] [IsAlgClosed F] [CharZero F] [Uncountable F]
    [AddCommGroup V] [Module F V]
    {R : (∀ i, GL (D i) P.F) →* Module.End F V} {x : V}

theorem Simple.invariants (hs : Simple R) (T : PositiveBG.PlaceRing.PanelTopology P)
    (d : P.Valuation)
    (hr : letI := T.top
          letI := T.ring
          LocallyFixed R)
    (hc : ∀ i, Cuspidal P (slot R i))
    (hx : x ≠ 0) :
    ∃ K : ∀ i, Subgroup (GL (D i) P.F), x ∈ fixed R K ∧
      (∀ i, Smooth ((slot R i).comp (K i).subtype)) ∧ FiniteDimensional F (fixed R K) := by
  letI := T.top
  letI := T.ring
  have hl (i : I) : LocallyFixed (slot R i) := Slot.local_action (D:=D) (P:=P) T hr i
  choose K ho hk he using fun i ↦ Slot.compact_open (P:=P) T (hl i) x
  refine ⟨K,he,fun i ↦ (hl i).compact _ (hk i),finite_fixed hr hs hx hk ?_⟩
  intro i
  exact (hc i).finite T d _ (ho i) (hl i) (scalar_slot D T d _ hs hr hx i) x

end BUFM.Jacquet.Factors
end

end


-- CuspInducingData
section







/-! # Constructing the inducing list on the simple Jacquet quotient -/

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
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    {r : GL ι P.F →* End F V}

open Factors
namespace Cut
variable {C : Cut ι} {v : P.Valuation} {μ : Multiplicative ℤ →* Fˣ}

structure Inducing (C : Cut ι) (P : Panel.Place.{u}) (T : PositiveBG.PlaceRing.PanelTopology P)
    (v : P.Valuation) (μ : Multiplicative ℤ →* Fˣ) (r : GL ι P.F →* End F V) where
  W : ∀ i, CompactModule F (P.hyp (C.D i))
  s : ∀ i, GL (C.D i) P.F →* End F (W i).space
  smooth : letI := T.top
           letI := T.ring
           ∀ i, Panel.Frame.IrreducibleSmooth (P:=P) (s i)
  cusp : ∀ i, Factors.Cuspidal P (s i)
  central : ∀ i, ∃ a : P.Fˣ →* F, ∀ z x, s i (scalarElement (C.D i) P.F z) x = a z • x
  coeff : V →ₗ[F] (⨂[F] i, (W i).space)
  nonzero : ∃ x, coeff x ≠ 0
  law : ∀ p : C.d.group P, ∀ x, coeff (r p.val x) =
    C.d.tensor W s (C.d.normalize P v 0) μ p (coeff x)

theorem Piece.inducing [IsAlgClosed F] [Uncountable F] [CharZero F] (Y : Piece C P v μ r)
    (T : PositiveBG.PlaceRing.PanelTopology P)
    (h : letI := T.top
         letI := T.ring
         Panel.Frame.IrreducibleSmooth (P:=P) r)
    (hl : Longest P r C) : Nonempty (Inducing C P T v μ r) := by
  letI := T.top
  letI := T.ring
  obtain ⟨x,hx⟩ := exists_ne (0:Y.W)
  have hr := Y.smooth T h
  obtain ⟨K,hk,hs,hf⟩ := Factors.Simple.invariants (D:=C.D) Y.simple T v hr
    (fun i ↦ Y.cuspidal hl i) hx
  obtain ⟨y,hy,ha,⟨f,hi,he⟩,hc⟩ := Y.simple.decompose hs hf hk hx
  let s := fun i ↦ (inSlot Y.R y i).subaction
  let W := fun i ↦ (⟨↥(orbit (slot Y.R i) y), (s i).comp (P.hyp _).subtype⟩ :
    CompactModule F (P.hyp (C.D i)))
  refine ⟨⟨W,s,?_,?_,?_,f.comp Y.A,?_,?_⟩⟩
  · intro i
    exact restricted_smooth (inSlot Y.R y i)
      (Slot.local_action (D:=C.D) (P:=P) T hr i) (ha i)
  · intro i D hD
    exact hc i _ (Y.cuspidal hl i D hD)
  · intro i
    exact character (P:=P) (ι:=C.D i) (ha i)
  · obtain ⟨z,hz⟩ := Y.onto y
    refine ⟨z,fun hz' ↦ hy ?_⟩
    apply hi
    rw [map_zero]
    exact (congrArg f hz.symm).trans hz'
  intro p z
  change f (Y.A (r p.val z)) = _
  rw [Y.acts,map_smul,he]
  rfl

end Cut

end BUFM.Jacquet.Parabolic
end

end


-- ParabolicEmbedding
section


/-! # Cuspidal induction by a maximal nonzero Jacquet module -/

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
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    {r : GL ι P.F →* End F V}

open Filter Topology
namespace Cut
variable {v : P.Valuation} {μ : Multiplicative ℤ →* Fˣ}
    {C : Cut ι} {T : PositiveBG.PlaceRing.PanelTopology P}

theorem Inducing.embed (D : Inducing C P T v μ r)
    (h : letI := T.top
         letI := T.ring
         Panel.Frame.IrreducibleSmooth (P:=P) r) :
    letI := T.top
    letI := T.ring
    let t := C.d.tensor D.W D.s (C.d.normalize P v 0) μ
    ∃ f : V →ₗ[F] smoothVectors t, Function.Injective f ∧
      ∀ g x, f (r g x) = Parabolic.translate t g (f x) := by
  letI := T.top
  letI := T.ring
  have hr : Factors.LocallyFixed r := by
    intro x
    obtain ⟨U,hU⟩ := h.smooth x
    filter_upwards [U.isOpen.mem_nhds U.one_mem] with g hg using hU g hg
  exact Factors.Simple.embed h.simple hr D.coeff D.nonzero D.law

theorem exists_inducing [IsAlgClosed F] [Uncountable F] [CharZero F] [Nonempty ι]
    (T : PositiveBG.PlaceRing.PanelTopology P) (v : P.Valuation)
    (μ : Multiplicative ℤ →* Fˣ)
    (h : letI := T.top
         letI := T.ring
         Panel.Frame.IrreducibleSmooth (P:=P) r) :
    ∃ C : Cut ι, Nonempty (Inducing C P T v μ r) := by
  letI := T.top
  letI := T.ring
  haveI := h.nonzero
  obtain ⟨C,hC,hl⟩ := longest (P:=P) r
  obtain ⟨Y⟩ := C.piece v T μ h hC
  exact ⟨C,Y.inducing T h hl⟩

end Cut

end BUFM.Jacquet.Parabolic
end

end


-- WhittakerTrace
section





/-! # The trace character on the two factors
The archimedean exponential carries a minus sign, since the finite
character here has the positive sign on diagonal rational points.
-/
noncomputable section
namespace BUFM.PositiveBG.FormTests
open SinglePlace.Induction NumberField IsDedekindDomain Topology Filter
open scoped Classical NumberField
universe u
variable {K R : Type u} [Field K] [NumberField K] [CommRing R] [TopologicalSpace R]
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 480000

namespace TracePhase
abbrev F (K : Type u) [Field K] [NumberField K] := FiniteAdeleRing (𝓞 K) K

theorem continuous_finite (ψ : F K → ℂ) (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (h : ∀ z, ψ (FiniteUnits.inclusion K z) = 1) : Continuous ψ := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h0 : (0 : F K) ∈ Set.range (FiniteUnits.inclusion K) :=
    ⟨0,FiniteAdeleRing.ext K fun _ ↦ rfl⟩
  have hopen := (FiniteUnits.inclusion_open K).isOpen_range
  have hc : ContinuousAt (fun y : F K ↦ y + -x) x :=
    continuousAt_id.add continuousAt_const
  have hn : ∀ᶠ y in 𝓝 x, y + -x ∈ Set.range (FiniteUnits.inclusion K) :=
    hc.eventually (hopen.mem_nhds (by simpa only [add_neg_cancel] using h0))
  apply (continuousAt_const (y := ψ x)).congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  obtain ⟨z,hz⟩ := hy
  have e := add (FiniteUnits.inclusion K z) x
  rw [h,one_mul,hz,← sub_eq_add_neg,sub_add_cancel] at e
  exact e

def infinite (E : (K →ₐ[ℚ] ℂ) → R →+* ℂ) (z : R) :=
  Complex.exp (-((∑ s, E s z) * (2 * Real.pi * Complex.I)))

omit [TopologicalSpace R] in
theorem principal (E : (K →ₐ[ℚ] ℂ) → R →+* ℂ) (i : K →+* R)
    (hi : ∀ s x, E s (i x) = s x) (x : K) :
    infinite E (i x) * Complex.exp ((Algebra.trace ℚ K x : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
  have he : ∑ s : K →ₐ[ℚ] ℂ, s x = (Algebra.trace ℚ K x : ℂ) := by
    exact (trace_eq_sum_embeddings ℂ (K:=ℚ) (x:=x)).symm
  unfold infinite
  simp only [hi,he,← Complex.exp_add,neg_add_cancel,Complex.exp_zero]

def tracePair (E : (K →ₐ[ℚ] ℂ) → R →+* ℂ) (i : K →+* R)
    (hi : ∀ s x, E s (i x) = s x) (he : ∀ s, Continuous (E s))
    (ψ : F K → ℂ) (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (h : ∀ z, ψ (FiniteUnits.inclusion K z) = 1) (nz : ∀ x, ψ x ≠ 0)
    (hp : ∀ x : K, ψ (algebraMap K (F K) x) =
      Complex.exp ((Algebra.trace ℚ K x : ℂ) * (2 * Real.pi * Complex.I))) :
    SplitPhase K R (F K) where
  left := i
  right := algebraMap K (F K)
  ρ := infinite E
  ψ := ψ
  contR := Complex.continuous_exp.comp
    (((continuous_finset_sum _ (fun s _ ↦ he s)).mul continuous_const).neg)
  contS := continuous_finite ψ add h
  nzR _ := Complex.exp_ne_zero _
  nzS := nz
  sumR x y := by
    simp only [infinite,map_add,Finset.sum_add_distrib,add_mul,neg_add,Complex.exp_add]
  sumS := add
  zeroR := by simp [infinite]
  diagonal_one x := by rw [hp]; exact principal E i hi x

end TracePhase
end BUFM.PositiveBG.FormTests
end

end
