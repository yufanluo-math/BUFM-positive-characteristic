import CoreBatch19182
import DPeriodWitt
import CFScalar
import CoreBatch18210
import CoreBatch18211
import CoreBatch18101
import CoreBatch00474
import CoreBatch18200
import CoreBatch10617
import CoreBatch10663
import CoreBatch19180
import CoreBatch10650
import CoreBatch10687
import IExtend


-- KMTiling
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 70000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Stages
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate ENNReal
universe u v w
variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {X : Type v} [MeasurableSpace X] {Y : Type w} [MeasurableSpace Y]
  {p q r : Measure G}

namespace Tile
variable {A : Type u} [AddCommGroup A] [MeasurableSpace A] [MeasurableAdd₂ A]
    {T : Type v} [AddCommGroup T] [Countable T]
    {t : T →+ A} {μ : Measure A} [μ.IsAddLeftInvariant]

structure Weight (t : T →+ A) (w : A → ℝ≥0∞) : Prop where
  meas : Measurable w
  total : ∀ x, ∑' a, w (t a+x) = 1

variable {w z : A → ℝ≥0∞}
lemma Weight.decompose (hw : Weight t w) {f : A → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) = ∑' a, ∫⁻ x, w (t a+x) * f x ∂μ := by
  have hm := hw.meas
  rw [←lintegral_tsum (f:=fun a x ↦ w (t a+x)*f x) (fun a ↦ (by fun_prop : Measurable _).aemeasurable)]
  simp only [ENNReal.tsum_mul_right, hw.total, one_mul]

lemma Weight.change (hw : Weight t w) (hz : Weight t z)
    {f : A → ℝ≥0∞} (hf : Measurable f) (h : ∀ a x, f (t a+x) = f x) :
    (∫⁻ x, w x * f x ∂μ) = ∫⁻ x, z x * f x ∂μ := by
  rw [hz.decompose (hw.meas.mul hf), hw.decompose (hz.meas.mul hf),
    ←(Equiv.neg T).tsum_eq (fun a ↦ ∫⁻ x, w (t a+x)*(z x*f x) ∂μ)]
  apply tsum_congr
  intro a
  rw [←lintegral_add_left_eq_self (μ:=μ) (fun x ↦ w (t ((Equiv.neg T) a) + x)*(z x*f x)) (t a)]
  simp only [h, Equiv.neg_apply, map_neg,neg_add_cancel_left,mul_left_comm]

lemma Weight.invariant (hw : Weight t w)
    {f : A → ℝ≥0∞} (hf : Measurable f) (h : ∀ a x, f (t a+x) = f x)
    {L : A → A} (hL : MeasurePreserving L μ μ) (σ : Equiv.Perm T)
    (he : ∀ a x, L (t a+x) = t (σ a)+L x) :
    (∫⁻ x, w x * f (L x) ∂μ) = ∫⁻ x, w x * f x ∂μ := by
  have hz : Weight t (w ∘ L) := by
    refine ⟨hw.meas.comp hL.measurable,fun x ↦ ?_⟩
    simp only [Function.comp_apply,he]
    exact (σ.tsum_eq fun a ↦ w (t a+L x)).trans (hw.total _)
  exact (hw.change (μ:=μ) hz (hf.comp hL.measurable) (by simp [he,h])).trans
    (hL.lintegral_comp (hw.meas.mul hf))

lemma Weight.translate (hw : Weight t w)
    {f : A → ℝ≥0∞} (hf : Measurable f) (h : ∀ a x, f (t a+x) = f x) (y : A) :
    (∫⁻ x, w x * f (y+x) ∂μ) = ∫⁻ x, w x * f x ∂μ :=
  hw.invariant hf h (measurePreserving_add_left μ y) (Equiv.refl _) (by simp [add_left_comm])

lemma Weight.neg [MeasurableNeg A] [μ.IsNegInvariant] (hw : Weight t w)
    {f : A → ℝ≥0∞} (hf : Measurable f) (h : ∀ a x, f (t a+x) = f x) :
    (∫⁻ x, w x * f (-x) ∂μ) = ∫⁻ x, w x * f x ∂μ :=
  hw.invariant hf h (Measure.measurePreserving_neg μ) (Equiv.neg T) (by simp [neg_add,add_comm])

lemma of_domain {D : Set A} (hD : MeasurableSet D) (h : ∀ x, ∃! a, t a+x ∈ D) :
    Weight t (D.indicator (fun _ ↦ 1)) := by
  refine ⟨measurable_const.indicator hD,fun x ↦ ?_⟩
  obtain ⟨a,ha,hu⟩ := h x
  rw [tsum_eq_single a fun b hb ↦ Set.indicator_of_not_mem (fun H ↦ hb (hu b H)) _,
    Set.indicator_of_mem ha]

end Tile
end BUFM.PositiveBG.Rankin.Stages
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 70000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Stages
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate ENNReal
universe u v w
variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {X : Type v} [MeasurableSpace X] {Y : Type w} [MeasurableSpace Y]
  {p q r : Measure G}
namespace Tile
variable {A : Type u} [AddCommGroup A] [MeasurableSpace A] [MeasurableAdd₂ A]
    {T : Type v} [AddCommGroup T] [Countable T]
    {B : Type w} [Countable B]
    {t : T →+ A} {μ : Measure A} [μ.IsAddLeftInvariant]
    {D : Set A} {s : B → A} {C : A → G}

structure Partial (t : T →+ A) (s : B → A) (D : Set A) (C : A → G) : Prop where
  meas : MeasurableSet D
  total : ∀ x, ∃! p : T × B, t p.1 + -s p.2 + x ∈ D
  cm : Measurable C
  add : ∀ x y, C (x+y) = C x * C y
  zero : ∀ i, C (t i) = 1

def cut (s : B → A) (D : Set A) (x : A) : ℝ≥0∞ :=
  ∑' b, D.indicator (fun _ ↦ 1) (-s b+x)

lemma Partial.weight (h : Partial t s D C) : Weight t (cut s D) := by
  have hm : Measurable (D.indicator (fun _ ↦ (1 : ℝ≥0∞))) := measurable_const.indicator h.meas
  refine ⟨Measurable.ennreal_tsum (fun b ↦ hm.comp (measurable_const.add measurable_id)),fun x ↦ ?_⟩
  obtain ⟨p,hp,hu⟩ := h.total x
  unfold cut
  rw [←ENNReal.tsum_prod (f:=fun a b ↦ D.indicator (fun _ ↦ 1) (-s b + (t a+x)))]
  have he (q : T × B) : -s q.2 + (t q.1+x) = t q.1 + -s q.2 + x := by abel
  simp only [he]
  rw [tsum_eq_single p fun b hb ↦ Set.indicator_of_not_mem (fun H ↦ hb (hu b H)) _,
    Set.indicator_of_mem hp]

def column (s : B → A) (D : Set A) (C : A → G) (μ : Measure A) :=
  atoms (C ∘ s) ⋆ₘ (μ.restrict D).map C

instance [SFinite μ] : SFinite (column s D C μ) := by unfold column;infer_instance

lemma Partial.integrate [SFinite μ] (h : Partial t s D C) {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ g, f g ∂column s D C μ) = ∫⁻ x, cut s D x * f (C x) ∂μ := by
  have hm : Measurable (D.indicator (fun _ ↦ (1 : ℝ≥0∞))) := measurable_const.indicator h.meas
  have hc := h.cm
  rw [column,mix_int hf,atoms_int _ (Measurable.lintegral_prod_right (by fun_prop))]
  simp only [cut,←ENNReal.tsum_mul_right]
  rw [lintegral_tsum (f:=fun b x ↦ D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (-s b+x)*f (C x))
    fun b ↦ (by fun_prop : Measurable _).aemeasurable]
  apply tsum_congr;intro b
  rw [lintegral_map (f:=fun g ↦ f ((C ∘ s) b * g)) (by fun_prop) hc,
    ←lintegral_indicator h.meas,
    ←lintegral_add_left_eq_self (μ:=μ) (fun x ↦ D.indicator (fun _ ↦ (1:ℝ≥0∞)) (-s b+x)*f (C x)) (s b)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ D <;> simp [hx,h.add]

lemma Partial.periodic (h : Partial t s D C) (f : G → ℝ≥0∞) (a : T) (x : A) :
    f (C (t a+x)) = f (C x) := by rw [h.add,h.zero,one_mul]

lemma Partial.normal [SFinite μ] (h : Partial t s D C) (g : G)
    {L : A → A} (hL : MeasurePreserving L μ μ) (σ : Equiv.Perm T)
    (he : ∀ a x, L (t a+x) = t (σ a)+L x)
    (hC : ∀ x, C (L x)*g=g*C x) : Normal (column s D C μ) g := by
  intro f hf
  have hc := h.cm
  rw [h.integrate (f:=fun u ↦ f (u*g)) (by fun_prop),
      h.integrate (f:=fun u ↦ f (g*u)) (by fun_prop),
    ←h.weight.invariant (f:=fun x ↦ f (C x*g)) (by fun_prop) (h.periodic (fun u ↦ f (u*g))) hL σ he]
  simp only [hC]

lemma Partial.symmetric [MeasurableNeg A] [μ.IsNegInvariant] [SFinite μ]
    (h : Partial t s D C) : (column s D C μ).inv = column s D C μ := by
  have h0 : C 0 = 1 := by simpa using h.zero 0
  have hn (x : A) : C (-x) = (C x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [←h.add,add_neg_cancel,h0]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Measure.inv_def,lintegral_map hf measurable_inv,h.integrate (f:=fun g ↦ f g⁻¹) (hf.comp measurable_inv),
    h.integrate hf,←h.weight.neg (μ:=μ) (f:=fun x ↦ f (C x)) (hf.comp h.cm) (h.periodic f)]
  simp only [hn,Function.comp_apply]


lemma Partial.shift [SFinite μ] (h : Partial t s D C) {f : G → ℝ≥0∞} (hf : Measurable f)
    (x : A) (g : G) :
    act (column s D C μ) f (C x*g) = act (column s D C μ) f g := by
  have hc := h.cm
  rw [act,act,h.integrate (f:=fun u ↦ f (u*(C x*g))) (by fun_prop),
    h.integrate (f:=fun u ↦ f (u*g)) (by fun_prop),
    ←h.weight.translate (μ:=μ) (f:=fun y ↦ f (C y*g)) (by fun_prop)
      (h.periodic (fun u ↦ f (u*g))) x]
  exact lintegral_congr fun y ↦ by rw [add_comm x,h.add,mul_assoc]

lemma Partial.stable [SFinite μ] [MeasurableSingletonClass G] (h : Partial t s D C)
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {f : G → E} (hf : Measurable f) (H : ∀ x g, f (C x*g) = f g) :
    Stable (column s D C μ) f := by
  apply Stable.mix hf (Stable.atoms fun b g ↦ H (s b) g)
  intro g
  apply (ae_map_iff h.cm.aemeasurable
    (show MeasurableSet {u | f (u*g) = f g} from
      (show Measurable (fun u ↦ f (u*g)) by fun_prop) (measurableSet_singleton _))).mpr
  exact Eventually.of_forall fun x ↦ H x g

theorem Partial.law [SFinite μ] [MeasurableNeg A] [μ.IsNegInvariant] [MeasurableSingletonClass G]
    [Nonempty B] (h : Partial t s D C) (hn : μ.restrict D ≠ 0) :
    Law (column s D C μ) := by
  refine ⟨inferInstance,mix_ne_zero ?_ (mt (Measure.map_eq_zero_iff h.cm.aemeasurable).mp hn),
    h.symmetric,fun f hf ↦ h.stable (act_meas hf) (h.shift hf)⟩
  rw [←Measure.measure_univ_ne_zero,atoms,Measure.sum_apply _ MeasurableSet.univ]
  intro hz
  have he := ENNReal.tsum_eq_zero.mp hz (Classical.arbitrary B)
  simp at he

end Tile
end BUFM.PositiveBG.Rankin.Stages
end


end


-- KMCell
section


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

structure Cell (K : Type u) [Field K] [NumberField K] (n : ℕ) where
  D : Set (Row K n)
  μ : Measure (Row K n)
  haar : μ.IsAddHaarMeasure
  meas : MeasurableSet D
  compact : IsCompact (closure D)
  tiles : ∀ x, ∃! a : principal K n, a.val+x ∈ D
  mass : μ D = 1

def fund (K : Type u) [Field K] [NumberField K] (n : ℕ) : Cell K n := by
  apply Classical.choice
  have hc := isCompact_univ_pi fun _ : Ix.{u} n ↦ compact_box K
  obtain ⟨D,hD,hd,h⟩ := additive_domain (principal K n) hc.measurableSet principal_cover
  have ht : IsAddFundamentalDomain (principal K n) D (add K n) :=
    IsAddFundamentalDomain.mk' hd.nullMeasurableSet h
  have hp := ht.measure_ne_zero (NeZero.ne _)
  have hf : add K n D ≠ ⊤ := (lt_of_le_of_lt (measure_mono hD) hc.measure_lt_top).ne
  refine ⟨⟨D,(add K n D)⁻¹ • add K n,Measure.IsAddHaarMeasure.smul _
    (ENNReal.inv_ne_zero.mpr hf) (ENNReal.inv_ne_top.mpr hp),hd,
    hc.of_isClosed_subset isClosed_closure (closure_minimal hD hc.isClosed),h,?_⟩⟩
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hp hf]

namespace Cell
variable (F : Cell K n)

attribute [instance] haar

def ν := F.μ.restrict F.D

instance : IsProbabilityMeasure F.ν := by
  constructor
  rw [ν,Measure.restrict_apply_univ,F.mass]

theorem invariant {f : Row K n → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ a : principal K n, ∀ x, f (a.val+x) = f x) (y : Row K n) :
    (∫⁻ x, f (y+x) ∂F.ν) = ∫⁻ x, f x ∂F.ν := by
  have hw := Tile.of_domain (t:=(principal K n).subtype) F.meas F.tiles
  rw [ν,←lintegral_indicator F.meas,←lintegral_indicator F.meas]
  have hi := hw.translate (μ:=F.μ) hf h y
  have H (f : Row K n → ℝ≥0∞) (x : Row K n) : F.D.indicator f x =
      F.D.indicator (fun _ ↦ 1) x * f x := by by_cases h : x ∈ F.D <;> simp [h]
  rw [show F.D.indicator (fun x ↦ f (y+x)) =
     (fun x ↦ F.D.indicator (fun _ ↦ 1) x * f (y+x)) from funext (H _),
    show F.D.indicator f = (fun x ↦ F.D.indicator (fun _ ↦ 1) x * f x) from funext (H _)]
  exact hi

theorem normalized {G : Type v} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompactSpace G]
    (σ : Measure G) [IsProbabilityMeasure σ] [σ.IsAddLeftInvariant]
    (B : PositiveCompacts G) (hB : (B : Set G) = Set.univ) :
    σ = Measure.addHaarMeasure B := by
  have h := Measure.addHaarMeasure_unique σ B
  rw [hB,measure_univ,one_smul] at h
  exact h

theorem on_torus : F.ν.map (datum K).q = (datum K).mass (Ix.{u} n) := by
  let D := datum K
  let I := Ix.{u} n
  have hq := (D.qcont I).measurable
  let σ := F.ν.map (D.q (I:=I))
  haveI : IsProbabilityMeasure σ := isProbabilityMeasure_map hq.aemeasurable
  haveI : σ.IsAddLeftInvariant := by
    constructor
    intro u
    obtain ⟨y,rfl⟩ := D.qonto I u
    apply Measure.ext_of_lintegral; intro f hf
    rw [lintegral_map hf (show Measurable (fun x ↦ D.q y + x) by fun_prop),
      show σ = F.ν.map D.q by rfl,
      lintegral_map (f:=fun a ↦ f (D.q y+a)) (by fun_prop) hq,lintegral_map hf hq]
    simp only [←D.qadd]
    apply F.invariant (f:=fun x ↦ f (D.q x)) (hf.comp hq)
    intro a x
    obtain ⟨b,hb⟩ := (principal_iff _).mp a.property
    exact congrArg f ((D.qeq x _).mpr ⟨b,congrArg (·+x) hb⟩).symm
  let B : PositiveCompacts (D.Torus I) := ⟨⟨Set.univ,isCompact_univ⟩,by
    rw [interior_univ]; exact Set.univ_nonempty⟩
  exact normalized σ B rfl

theorem avg {f : Row K n → ℂ} (hp : (datum K).Periodic f) (hc : Continuous f) :
    (∫ x, f x ∂F.ν) = (datum K).avg f := by
  let D := datum K
  change _ = ∫ x, f (D.rep x) ∂D.mass _
  rw [show D.mass (Ix.{u} n) = F.ν.map D.q from F.on_torus.symm,
      integral_map (D.qcont _).measurable.aemeasurable (hp.descend hc).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (hp.eval x).symm)

end Cell
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- DPeriodCrisMaps
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 290000
variable {p : ℕ} [Fact p.Prime]
open BUFM.Periods.Truncated
namespace Radicals.Tilt
open IsLocalRing
attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants
namespace Division.Fontaine.LT
open BUFM.PositiveBG.Specialization.NormExtension UniformSpace
open BUFM.Periods.DivisionTower
open Fundamental BUFM.Periods
attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image

attribute [local instance] wint aint
variable {a : Inertial.O p} {f e : ℕ} {z : ℕ → Inertial.O p}

open scoped TensorProduct
variable {V : Type u} [CommRing V] [Algebra ℤ_[p] V] {ι : Type v} [Fintype ι] {π : V}

attribute [local instance] crystallineAlg

abbrev intoB (p : ℕ) [Fact p.Prime] : Acris p →+* Bcris p :=
  Subring.inclusion (integral_le p)

theorem actB (g : G p) (x : Acris p) :
    onCrystal p g (intoB p x) = intoB p (autoA g x) := rfl

theorem frobB (F : Fontaine.Frobenius p) (x : Acris p) :
    F.φ (intoB p x) = intoB p (frobA p x) := by
  have hφ : F.φ = (constructed p).φ :=
    Lifted.unique ⟨F.φ,F.witt,F.integral⟩ (constructed p)
  rw [hφ]
  rfl

theorem eigenB (F : Fontaine.Frobenius p) : F.φ (tUnit p).val = (p:Bcris p)*(tUnit p).val := by
  change F.φ (intoB p (integralT p)) = (p:Bcris p) * intoB p (integralT p)
  rw [frobB]
  have h : frobA p (integralT p)=(p:Acris p)*integralT p := integral_eigen (Fundamental.restriction p) follows
  rw [h,map_mul,map_natCast]

theorem commuteB (F : Fontaine.Frobenius p) (g : G p) (x : Bcris p) :
    onCrystal p g (F.φ x) = F.φ (onCrystal p g x) := by
  let s := (onCrystal p g).toRingEquiv.toRingHom
  have hd : ∀ z : Bcris p, z.val ∈ Acris p → (s z).val ∈ Acris p :=
    fun z h ↦ action_on_A g _ h
  have he (w : Witt p) :
      (s.comp F.φ.toRingHom) (wittMap p w) = (F.φ.toRingHom.comp s) (wittMap p w) := by
    have hj (z : Witt p) : s (wittMap p z) = wittMap p (Tilt.action g z) :=
      Subtype.ext ((datum p).equivariant_j (operations p) g z)
    change s (F.φ (wittMap p w)) = F.φ (s (wittMap p w))
    rw [F.witt,hj,hj,F.witt,Tilt.action_commutes]
  exact (presentation p).on_fraction_ring Subtype.val_injective
    (s.comp F.φ.toRingHom) (F.φ.toRingHom.comp s)
    (fun z hz ↦ hd _ (F.integral z hz)) (fun z hz ↦ F.integral _ (hd z hz)) he
    (tUnit p) (tate_in_A p) (fun x ↦ x.property) x



end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- CFScalarRing
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
open BUFM.Periods.DivisionTower
variable {k : Type v} {K D : Type u} {R : Type w} [Field k] [Field K] [CommRing R] [IsDomain R]
    [Field D] [Algebra k R] [Algebra k K]
    {σ : K ≃ₐ[k] K} {φ : R →ₐ[k] R} {j : K →ₐ[k] R} {r : R →+* D} {H : Subring D}
    {t : D} {a : K} {x : R} {m n : ℕ} {v : K → ℚ}

theorem ScalarData.lines [FiniteDimensional k K]
    {S : Type u} [CommRing S] [Algebra K S] [Algebra k S] [Algebra K D]
    (A : ScalarData σ φ j r H t v) (δ : S →ₗ[k] S) (Φ : S →ₐ[k] S)
    (i : S →ₐ[K] D) (e : R →ₐ[k] S) (he : Function.Injective e)
    (hmon : ∀ x, δ x = 0 → ∃ y, x = e y) (hφ : ∀ y, Φ (e y) = e (φ y))
    (hi : ∀ y, i (e y) = r y) (hj : ∀ a, e (j a) = algebraMap K S a) :
    Lines δ Φ i t H v := by
  intro a m x hx h₀ h₁ hm ht
  have lift (b : R) (h : Φ (e b) * algebraMap K S a = e b) :
      φ b * j a = b := by
    apply he
    rw [map_mul,hj,←hφ,h]
  obtain ⟨b,rfl⟩ := hmon x h₀
  rw [hi] at ht
  have hb := lift b h₁
  obtain ⟨hu,hh,hc⟩ := A.sharp ((map_ne_zero_iff _ he).mp hx) hb hm ht
  refine ⟨hu.map _,hh,?_⟩
  intro y h₂ h₃ hy
  obtain ⟨z,rfl⟩ := hmon y h₂
  rw [hi] at hy
  obtain ⟨c,hc'⟩ := sharp_ratio A.fixed hu hb hc z (lift z h₃) hy
  exact ⟨c,by rw [hc',map_mul,e.commutes]⟩


end BUFM.Periods.FilteredDescent
end

end


-- RedKCup
section

/-! # The bilinear invariant and the universal second class -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

namespace Root
variable (Z : Root p K) (φ : Br K →+ CompactSupport.Circle)

theorem index_ext {f g : GK K → GK K → ZMod p}
    (hf : Cocy f) (hg : Cocy g) (h : ∀ s t, f s t = g s t) :
    Z.index φ hf = Z.index φ hg := by
  obtain rfl := funext fun s ↦ funext (h s)
  rfl

def cup : Ch p (GK K) →ₗ[ZMod p] Ch p (GK K) →ₗ[ZMod p] ZMod p where
  toFun a :=
    { toFun := fun b ↦ Z.index φ (Cocy.cup a b)
      map_add' b c := by
        rw [←Z.index_add]
        exact Z.index_ext φ _ _ (fun g h ↦ mul_add _ _ _)
      map_smul' c b := by
        change Z.index φ (Cocy.cup a (c • b)) = c * Z.index φ (Cocy.cup a b)
        rw [←Z.index_mul]
        exact Z.index_ext φ _ _ (fun g h ↦ mul_left_comm _ _ _) }
  map_add' a b := by
    apply LinearMap.ext
    intro c
    change Z.index φ (Cocy.cup (a+b) c) = Z.index φ (Cocy.cup a c) + Z.index φ (Cocy.cup b c)
    rw [←Z.index_add]
    exact Z.index_ext φ _ _ (fun g h ↦ add_mul _ _ _)
  map_smul' c a := by
    apply LinearMap.ext
    intro b
    change Z.index φ (Cocy.cup (c • a) b) = c * Z.index φ (Cocy.cup a b)
    rw [←Z.index_mul]
    exact Z.index_ext φ _ _ (fun g h ↦ mul_assoc _ _ _)

theorem classPrimitive [CharZero K] (hi : Function.Injective φ)
    {f : GK K → GK K → ZMod p} (hf : Cocy f) (a b : Ch p (GK K)) (c : ZMod p)
    (he : Z.index φ hf = c * Z.cup φ a b) :
    Primitive (fun g h ↦ f g h - c * a.val g * b.val h) := by
  have h := Z.primitive_of_index φ hi (hf.sub ((Cocy.cup a b).mul c)) (by
    rw [Z.index_sub,Z.index_mul,he]
    exact sub_self _)
  simpa only [mul_assoc] using h

theorem spans [CharZero K] (hi : Function.Injective φ)
    (a b : Ch p (GK K)) (h : Z.cup φ a b ≠ 0) : SpansSecond a b := by
  intro f hf
  let c := Z.index φ hf / Z.cup φ a b
  exact ⟨c,Z.classPrimitive φ hi hf a b c (div_mul_cancel₀ _ h).symm⟩
end Root

end BUFM.PositiveBG.ProPresentation
end

end


-- RedKSymbol
section

/-! # Evaluating the Kummer cup as the unshifted cyclic class -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

namespace Root
variable (Z : Root n K)

theorem radical_transform {x : Kˣ} {b : Scalars K} (hb : n • b = pointUnit x) (g : GK K) :
    actOn g (valSc b) = valSc (Z.coeff ((Z.κ x).val g)) * valSc b := by
  rw [Z.κ_at _ hb,d₀,valSc_sub,div_mul_cancel₀ _ (sc_ne _)]
  rfl

theorem cyclic_symbol (χ : Ch n (GK K)) (x : Kˣ) :
    Z.symbol (Cocy.cup χ (Z.κ x)) =
      qTwo (Sc K) (cyclic (MonoidHom.id (GK K)) (scalar x)
        (fun g ↦ (actOn g).commutes x.val) χ.val (Ch.lc χ) (Ch.mul χ)) := by
  let b := radical (n:=n) x
  have hb : n • b = pointUnit x := radical_spec _
  let r := fun g ↦ valSc (Z.coeff ((Z.κ x).val g))
  have hu : valSc b ^ n = (scalar x).val := by rw [←sc_smul,hb];rfl
  symm
  apply brauer_cup (l:=MonoidHom.id (GK K)) (r:=r) (u:=scalar x) (β:=valSc b) (χ:=χ.val) (z:=Z.encode (Cocy.cup χ (Z.κ x))) continuous_id
    (fun g ↦ (actOn g).commutes x.val) (Ch.lc χ) (Ch.mul χ) hu (Z.radical_transform hb)
  intro g h
  change valSc (Z.coeff (χ.val g * (Z.κ x).val h)) =
    valSc (Sc K g (Z.coeff ((Z.κ x).val h))) ^ (χ.val g).val
  rw [Z.smul,sc_smul,Z.fixed]
end Root

end BUFM.PositiveBG.ProPresentation
end

end


-- RedKEvaluation
section



/-! # The local invariant of the Kummer cup, with geometric reciprocity -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Carry
open IntegralBoundary

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)


def factorChar (χ : Ch p (GK K)) :
    TopologicalAbelianization (GK K) →* Multiplicative (ZMod p) :=
  QuotientGroup.lift (commutator (GK K)).topologicalClosure (Ch.hom χ)
    (Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker (Ch.hom χ))
      (((Ch.lc χ).comp Multiplicative.ofAdd).isClosed_fiber 1))

theorem factorChar_lc (χ : Ch p (GK K)) : IsLocallyConstant (factorChar χ) := by
  apply IsLocallyConstant.iff_isOpen_fiber.mpr
  intro y
  apply (QuotientGroup.isQuotientMap_mk (commutator (GK K)).topologicalClosure).isOpen_preimage.mp
  exact ((Ch.lc χ).comp Multiplicative.ofAdd).isOpen_fiber y

theorem Root.artin_cup (Z : Root p K) {s : Kˣ →* TopologicalAbelianization (GK K)}
    (I : ClassPair s⁻¹) (χ : Ch p (GK K)) (x : Kˣ) :
    Z.cup I.inv χ (Z.κ x) = -(factorChar χ (s x)).toAdd := by
  apply Primes.Catalogue.CompactSecond.FiniteRing.fraction_injective p
  change fraction p (Z.index I.inv (Cocy.cup χ (Z.κ x))) = _
  rw [Z.index_spec,Z.cyclic_symbol,map_neg]
  exact evaluation_geometric I x χ.val (Ch.lc _) (Ch.mul _) (factorChar χ) (fun _ ↦ rfl)

open PlaceRing.DirectArtin.FiniteComparison in
theorem test_full (D : BareSymbols (R:=R)) (χ : Ch p G₀) (g : G₀) :
    ∃ x, (factorChar χ (D.finiteLaws.symbol.art x)).toAdd = χ.val g := by
  let e : ULift.{u} (Multiplicative (ZMod p)) ≃* Multiplicative (ZMod p) := MulEquiv.ulift
  let t : Test (Target R) :=
    { H := ULift.{u} (Multiplicative (ZMod p))
      χ := e.symm.toMonoidHom.comp (factorChar χ)
      locally := (factorChar_lc χ).comp e.symm }
  have ht : t.χ (projection _ g) ∈ (D.finiteLaws.localData.atTest t).range := by
    rw [D.finiteLaws.localData.toReciprocity.image t]
    exact ⟨_,rfl⟩
  obtain ⟨x,hx⟩ := ht
  have h : t.χ (D.finiteLaws.symbol.art x) = t.χ (projection _ g) :=
    (DFunLike.congr_fun (D.finiteLaws.evaluations t) x).trans hx
  exact ⟨x,congrArg Multiplicative.toAdd (e.symm.injective h)⟩

end BUFM.PositiveBG.ProPresentation
end

end


-- RedQPowers
section

/-! # The exact period on the upper primitive root -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

open Polynomial IntermediateField
variable {m k : ℕ}

namespace Apex
variable {A : Orientation p m K} (E : Apex A k)

theorem motion_pow (n : ℕ) :
    actOn ((E.y⁻¹)^n) E.t = E.t^((1 - ((p^m:ℕ):ℤ))^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,zpow_one];rfl
  | succ n ih =>
    rw [pow_succ]
    change actOn (E.y⁻¹^n) (actOn E.y⁻¹ E.t) = _
    rw [E.motion,map_div₀,map_pow,ih,pow_succ,zpow_mul,zpow_sub₀ (zpow_ne_zero _ E.ne),
      zpow_one,zpow_natCast]

theorem order (n : ℕ) : E.y^n ∈ E.U ↔ p^k ∣ n := by
  have he (r : ℤ) : E.t ^ r / E.t = E.t^(r-1) := by rw [zpow_sub₀ E.ne,zpow_one]
  rw [←Subgroup.inv_mem_iff,←inv_pow,E.mem,E.motion_pow,←div_eq_one_iff_eq E.ne,
    he,E.prim.zpow_eq_one_iff_dvd]
  exact A.depth.divisor n

theorem eq_of_action {g f : GK K} (h : actOn g E.t = actOn f E.t) : g*f⁻¹ ∈ E.U := by
  have he : f⁻¹*g ∈ E.U := (E.mem _).mpr (by
    change actOn f⁻¹ (actOn g E.t) = _
    rw [h]
    exact (actOn f).symm_apply_apply _)
  have hf := E.normal.conj_mem _ he f
  rwa [←mul_assoc,mul_inv_cancel,one_mul] at hf

end Apex

end BUFM.PositiveBG.ProPresentation
end

end


-- RedQFull
section

/-! # All conjugates are represented by powers of the chosen element -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

open Polynomial IntermediateField
variable {m k : ℕ}

namespace Apex
variable {A : Orientation p m K} (E : Apex A k)

def orbit (g : GK K) : rootsOfUnity (p^k) (AlgebraicClosure K) :=
  ⟨Units.mk0 (actOn g E.t / E.t) (div_ne_zero ((_root_.map_ne_zero _).mpr E.ne) E.ne),
    by
      rw [mem_rootsOfUnity]
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,Units.val_mk0,div_pow,←map_pow,E.root,AlgEquiv.commutes]
      exact div_self ((_root_.map_ne_zero _).mpr A.ζ.ne_zero)⟩

theorem orbit_eq {g f : GK K} (h : E.orbit g = E.orbit f) :
    g * f⁻¹ ∈ E.U := by
  apply E.eq_of_action
  have he : actOn g E.t / E.t = actOn f E.t / E.t :=
    congrArg (fun x : rootsOfUnity (p^k) (AlgebraicClosure K) ↦ x.val.val) h
  exact (div_left_inj' E.ne).mp he

theorem lt_absurd {i j : ℕ} (hi : i < j) (hj : j < p^k)
    (h : E.orbit (E.y^j) = E.orbit (E.y^i)) : False := by
  have he := E.orbit_eq h
  rw [←pow_sub _ hi.le] at he
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((E.order _).mp he)

theorem full (g : GK K) : ∃ n : ℕ, g * (E.y^n)⁻¹ ∈ E.U := by
  let f := fun j : Fin (p^k) ↦ E.orbit (E.y^j.val)
  have hi : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (E.lt_absurd h j.isLt e.symm).elim
    · exact Fin.ext h
    exact (E.lt_absurd h i.isLt e).elim
  have hc : Fintype.card (Fin (p^k)) = Fintype.card (rootsOfUnity (p^k) (AlgebraicClosure K)) := by
    have hζ := E.prim.pow (NeZero.pos _) (pow_add p m k)
    rw [Fintype.card_fin,hζ.card_rootsOfUnity]
  obtain ⟨j,hj⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩).2 (E.orbit g)
  exact ⟨j.val,E.orbit_eq hj.symm⟩
end Apex

end BUFM.PositiveBG.ProPresentation
end

end


-- RedQKummer
section


/-! # The specified cyclic motion has Kummer coordinate one -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

open Polynomial IntermediateField
variable {m k : ℕ}

namespace Apex
variable {A : Orientation p m K} (E : Apex A k)

theorem first_level (hk : 0 < k) (g : GK K) :
    valSc (A.Z.coeff (A.a.val g)) = (actOn g E.t / E.t)^(p^(k-1)) := by
  let b : Scalars K := Additive.ofMul (Units.mk0 (E.t^(p^(k-1))) (pow_ne_zero _ E.ne))
  have hb : p • b = pointUnit A.ζ := by
    apply sc_injective
    rw [sc_smul]
    change (E.t^(p^(k-1)))^p = algebraMap K _ A.ζ.val
    rw [←pow_mul,←pow_succ,Nat.sub_add_cancel hk,E.root]
  change valSc (A.Z.coeff ((A.Z.κ A.ζ).val g)) = _
  rw [A.Z.κ_at _ hb,d₀,valSc_sub,div_pow,←map_pow]
  rfl

theorem invisible (hk : 0 < k) (z : GK K) (hz : z ∈ E.U) : A.a.val z = 0 := by
  apply A.Z.injective
  apply sc_injective
  rw [E.first_level hk,(E.mem z).mp hz,div_self E.ne,one_pow,map_zero]
  rfl

theorem first (hk : 0 < k) : A.a.val E.y = 1 := by
  have ht : A.Z.value = (E.t^(p^m))^(p^(k-1)) := by
    change algebraMap K _ (A.ζ.val ^ (p^(m-1))) = _
    rw [map_pow,←E.root,←pow_mul,←pow_mul,←pow_add,←pow_add,
      show k+(m-1) = m+(k-1) by have := A.depth.positive;omega]
  apply neg_injective
  rw [←Ch.inv]
  apply A.Z.injective
  apply sc_injective
  have hv (v : Scalars K) : valSc (-v) = (valSc v)⁻¹ := by
    rw [←zero_sub,valSc_sub,show valSc (0 : Scalars K) = 1 from rfl,one_div]
  have h₁ : (1 : ZMod p).val = 1 := by
    haveI : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    exact ZMod.val_one p
  rw [E.first_level hk,E.motion,map_neg,hv,A.Z.val,h₁,pow_one,ht,←inv_pow]
  congr 1
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_comm,←mul_assoc,inv_mul_cancel₀ E.ne,one_mul]

theorem rung (hk : 0 < k) : Rung k A.a E.U E.y :=
  ⟨E.normal,E.opened,E.full,E.order,E.invisible hk,E.first hk⟩
end Apex

end BUFM.PositiveBG.ProPresentation
end

end


-- CFSimple
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

theorem adjacent_equal (hf : Good f) (hg : Good g) (ha : Adjacent f g) :
    hodge f (⊤ : Submodule K V) = hodge g (⊤ : Submodule K V) := by
  rw [hodge_degree hf.decreasing,hodge_degree hg.decreasing,Submodule.baseChange_top]
  exact ha.total hf hg

theorem adjacent_balanced (h₀ : v 1=0) (hv : ∀ a, ∃ n : ℤ, v a = (n:ℚ))
    (hf : Good f) (hg : Good g) (ha : Adjacent f g)
    (hb : Balanced v ψ A f ⊤)
    (hs : ∀ U, U ≠ ⊥ → U ≠ ⊤ → ¬ Balanced v ψ A f U) :
    Balanced v ψ A g ⊤ := by
  obtain ⟨hq,hp,he,hm⟩ := hb
  have he' := (adjacent_equal hf hg ha).symm.trans he
  refine ⟨hq,hp,he',?_⟩
  intro U hu hp' hq'
  by_cases hu₀ : U = ⊥
  · subst U
    exact zero_subspace h₀ hg.decreasing hp'
  by_cases hu₁ : U = ⊤
  · subst U
    exact he'.le
  have h : hodge f U < Trivialization.newton v ψ U hp' :=
    lt_of_le_of_ne (hm U hu hp' hq') (fun e ↦ hs U hu₀ hu₁
      ⟨hq',hp',e,fun W _ ↦ hm W le_top⟩)
  rw [hodge_degree hf.decreasing] at h
  rw [hodge_degree hg.decreasing]
  apply le_trans (ha.bound hf hg _)
  obtain ⟨m,hm'⟩ := total_int (U.baseChange L) hf.decreasing hf.first hf.last
  obtain ⟨n,hn⟩ := (show ∃ n : ℤ, Trivialization.newton v ψ U hp'=(n:ℚ) from hv _)
  rw [hm',hn] at h ⊢
  have h' : m<n := by exact_mod_cast h
  exact_mod_cast (show m+1 ≤ n by omega)

theorem by_neighbours (h₀ : v 1=0) (hv : ∀ a, ∃ n : ℤ, v a = (n:ℚ))
    (hf : Good f) (hb : Balanced v ψ A f ⊤)
    {P : (ℤ → Submodule L (L ⊗[K] V)) → Prop}
    (start : ∃ g, Good g ∧ hodge g (⊤ : Submodule K V) = hodge f (⊤ : Submodule K V) ∧ (Balanced v ψ A g ⊤ → P g))
    (extension : ∀ g, Good g → Balanced v ψ A g ⊤ →
      ∀ U, U ≠ ⊥ → U ≠ ⊤ → Balanced v ψ A g U → P g)
    (change : ∀ g f, Good g → Good f → Balanced v ψ A g ⊤ → Balanced v ψ A f ⊤ →
      Adjacent f g → P g → P f) : P f := by
  obtain ⟨g,hg,he,hbase⟩ := start
  rw [hodge_degree hf.decreasing,hodge_degree hg.decreasing,Submodule.baseChange_top] at he
  refine connected hf hg he.symm (P:=fun F ↦ Balanced v ψ A F ⊤ → P F)
    hbase ?_ hb
  rintro F hF _ ⟨T,hT,ha,hi⟩ h
  by_cases hs : ∀ U, U ≠ ⊥ → U ≠ ⊤ → ¬ Balanced v ψ A F U
  · have h' := adjacent_balanced h₀ hv hF hT ha h hs
    exact change T F hT hF h' h ha (hi h')
  push_neg at hs
  obtain ⟨U,hu,hu',hu''⟩ := hs
  exact extension F hF h U hu hu' hu''


end BUFM.Periods.FilteredDescent
end

end


-- CFInduct
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

def IrreducibleObject (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V) : Prop :=
  ∀ U : Submodule K V, preserved ψ U → preserved A U → U=⊥ ∨ U=⊤

theorem force_equal (hv : ∀ a, ∃ n : ℤ, v a = (n:ℚ))
    (hf : Good f) (hb : Balanced v ψ A f ⊤)
    (hp : preserved ψ U) (ha : preserved A U) (hn : U ≠ ⊥) (hn' : U ≠ ⊤) :
    ∃ g : ℤ → Submodule L (L ⊗[K] V), Good g ∧
      hodge g (⊤ : Submodule K V) = hodge f (⊤ : Submodule K V) ∧
      (Balanced v ψ A g ⊤ → Balanced v ψ A g U) := by
  obtain ⟨_,_,_,hm⟩ := hb
  have h := hm U le_top hp ha
  rw [hodge_degree hf.decreasing] at h
  obtain ⟨m,h₁⟩ := total_int (U.baseChange L) hf.decreasing hf.first hf.last
  obtain ⟨n,h₂⟩ := (show ∃ n : ℤ, Trivialization.newton v ψ U hp=(n:ℚ) from hv _)
  rw [h₁,h₂] at h
  have hmn : 0 ≤ n-m := sub_nonneg.mpr (by exact_mod_cast h)
  have hu : U.baseChange L ≠ ⊥ := by
    intro e
    have h' : finrank L (U.baseChange L) = finrank K U := by rw [extension_rank]
    rw [e,finrank_bot] at h'
    exact hn (Submodule.finrank_eq_zero.mp h'.symm)
  have hu' : U.baseChange L ≠ ⊤ := by
    intro e
    have h' : finrank L (U.baseChange L) =
        finrank L ((⊤ : Submodule K V).baseChange L) := by rw [e,Submodule.baseChange_top]
    rw [extension_rank,extension_rank,finrank_top] at h'
    exact hn' (Submodule.eq_top_of_finrank_eq h')
  obtain ⟨g,hg,he,hs⟩ := adjust hf hu hu' (n-m).toNat
  refine ⟨g,hg,?_,?_⟩
  · rw [hodge_degree hg.decreasing,hodge_degree hf.decreasing,Submodule.baseChange_top]
    exact he
  rintro ⟨_,_,_,hh⟩
  refine ⟨ha,hp,?_,fun W _ ↦ hh W le_top⟩
  rw [hodge_degree hg.decreasing,hs,h₁,h₂,←Int.cast_natCast,Int.toNat_of_nonneg hmn,
    Int.cast_sub,add_sub_cancel]

theorem by_simple_cases (hv₀ : v 1 = 0) (hv : ∀ a, ∃ n : ℤ, v a = (n:ℚ))
    (hf : Good f) (hb : Balanced v ψ A f ⊤)
    {P : (ℤ → Submodule L (L ⊗[K] V)) → Prop}
    (seed : IrreducibleObject ψ A → ∃ g, Good g ∧
      hodge g (⊤ : Submodule K V) = hodge f (⊤ : Submodule K V) ∧ P g)
    (extension : ∀ g, Good g → Balanced v ψ A g ⊤ →
      ∀ U, U ≠ ⊥ → U ≠ ⊤ → Balanced v ψ A g U → P g)
    (change : ∀ g f, Good g → Good f → Balanced v ψ A g ⊤ → Balanced v ψ A f ⊤ →
      Adjacent f g → P g → P f) : P f := by
  refine by_neighbours hv₀ hv hf hb ?_ extension change
  by_cases h : IrreducibleObject ψ A
  · obtain ⟨g,hg,he,hp⟩ := seed h
    exact ⟨g,hg,he,fun _ ↦ hp⟩
  unfold IrreducibleObject at h
  push_neg at h
  obtain ⟨U,hp,ha,hn,hn'⟩ := h
  obtain ⟨g,hg,he,hs⟩ := force_equal hv hf hb hp ha hn hn'
  exact ⟨g,hg,he,fun h ↦ extension _ hg h U hn hn' (hs h)⟩


end BUFM.Periods.FilteredDescent
end

end


-- CFStage
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

section

variable (h : Compatible δ φ σ) (i : R →ₐ[K] D) (l : L →ₐ[K] D) (t : D)
    (H : Subring D) (v : K → ℚ) (c : K)

def Initial : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V} {A : V →ₗ[K] V}
    {f : ℤ → Submodule L (L ⊗[K] V)}, Object ψ A c → Good f → Balanced v ψ A f ⊤ →
    0 < finrank K V → IrreducibleObject ψ A →
    ∃ g, Good g ∧ hodge g (⊤ : Submodule K V) = hodge f (⊤ : Submodule K V) ∧
      Cover h ψ A i l t H g ⊤

def Transfer : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V} {A : V →ₗ[K] V}
    {f : ℤ → Submodule L (L ⊗[K] V)}, Object ψ A c → Good f → Balanced v ψ A f ⊤ →
    ∀ g, Good g → Balanced v ψ A g ⊤ → Adjacent f g →
    Cover h ψ A i l t H g ⊤ → Framed h ψ A i l t H g → Cover h ψ A i l t H f ⊤

structure Stage : Prop where
  order : InvariantOrder v σ.toRingEquiv
  integral : ∀ a, ∃ n : ℤ, v a = (n:ℚ)
  soluble : Soluble δ φ c
  frame : ∀ {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V} {A : V →ₗ[K] V}
      {f : ℤ → Submodule L (L ⊗[K] V)}, Object ψ A c → Good f → Balanced v ψ A f ⊤ →
      Cover h ψ A i l t H f ⊤ → Framed h ψ A i l t H f

end
variable {c : K}

theorem Stage.zero (s : Stage h i l t H v c) : v 1=0 := by
  have e := s.order.mul _ _ one_ne_zero one_ne_zero
  rw [one_mul] at e
  linarith

def Smaller (h : Compatible δ φ σ) (i : R →ₐ[K] D) (l : L →ₐ[K] D) (t : D)
    (H : Subring D) (v : K → ℚ) (c : K) (n : ℕ) : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V} {A : V →ₗ[K] V}
    {f : ℤ → Submodule L (L ⊗[K] V)}, Object ψ A c → Good f → Balanced v ψ A f ⊤ →
    finrank K V < n → Cover h ψ A i l t H f ⊤

theorem Stage.extension (s : Stage h i l t H v c) (o : Object ψ A c)
    (hf : Good f) (hb : Balanced v ψ A f ⊤)
    (ih : Smaller h i l t H v c (finrank K V))
    (hn : U ≠ ⊥) (hn' : U ≠ ⊤) (hu : Balanced v ψ A f U) :
    Cover h ψ A i l t H f ⊤ := by
  obtain ⟨ha,hp,_⟩ := id hu
  let α := subSemilinear ψ U hp
  let β := A.restrict ha
  have ho : Object α β c := o.sub hp ha
  have hg := hf.pull (tensor_inj L U.subtype_injective)
  have he : Balanced v α β (pull U.subtype f) ⊤ :=
    balanced_pull (f:=U.subtype) s.order U.subtype_injective o.bij.1
      (fun _ ↦ rfl) (fun _ ↦ rfl) hf (by rw [Submodule.range_subtype];exact hu)
  have hr : finrank K U < finrank K V :=
    (Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn')).trans_eq (finrank_top K V)
  have h₁ := ih ho hg he hr
  have h₂ := s.frame ho hg he h₁
  let η := quoSemilinear ψ U hp
  let B := U.mapQ U A (show U ≤ U.comap A from ha)
  have ho' : Object η B c := o.quot hp ha
  have e₁ : ∀ x, U.mkQ (ψ x) = η (U.mkQ x) := fun _ ↦ rfl
  have e₂ : ∀ x, U.mkQ (A x) = B (U.mkQ x) := fun _ ↦ rfl
  have hg' := hf.proj (tensor_surj L U.mkQ_surjective)
  have he' := balanced_proj s.order U.mkQ_surjective o.bij.1 e₁ e₂ hf hb
    (by rw [Submodule.ker_mkQ];exact hu)
  have hr' : finrank K (V ⧸ U) < finrank K V := by
    have h₃ := U.finrank_quotient_add_finrank
    have h₄ : 0 < finrank K U := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hn)
    omega
  have h₃ := ih ho' hg' he' hr'
  exact Cover.glue s.soluble o U.mkQ_surjective (Submodule.ker_mkQ U) e₁ e₂ hp ha h₂
    (Cover.inclusion hp ha h₁) h₃


end BUFM.Periods.FilteredDescent
end

end


-- CFPropagation
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

variable {c : K}

theorem cover_zero (hz : ¬0 < finrank K V) : Cover h ψ A i l t H f ⊤ := by
  have hv (x : V) : x=0 := by
    by_contra e
    exact hz (Module.finrank_pos_iff.mpr ⟨x,0,e⟩)
  have hd (x : D ⊗[K] V) : x=0 := by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul a v => rw [hv v,tmul_zero]
    | add x y hx hy => rw [hx,hy,zero_add]
  intro y _
  exact ⟨0,Submodule.zero_mem _,map_zero _,map_zero _,by
    rw [hd y,map_zero,sub_zero];exact Submodule.zero_mem _⟩

theorem Stage.cover (s : Stage h i l t H v c) (i₀ : Initial h i l t H v c)
    (h₁ : Transfer h i l t H v c) (o : Object ψ A c)
    (hf : Good f) (hb : Balanced v ψ A f ⊤) : Cover h ψ A i l t H f ⊤ := by
  suffices ∀ n, Smaller h i l t H v c n from this _ o hf hb (Nat.lt_succ_self _)
  clear o hf hb
  intro n
  induction n with
  | zero =>
    intro V _ _ _ _ _ _ _ _ _ h
    exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro V _ _ _ ψ A f o hf hb hr
    by_cases hz : 0 < finrank K V
    · have ih' : Smaller h i l t H v c (finrank K V) := by
        intro W _ _ _ η B g o' hg hb' hr'
        exact ih o' hg hb' (hr'.trans_le (Nat.le_of_lt_succ hr))
      refine by_simple_cases s.zero s.integral hf hb
        (P:=fun g ↦ Cover h ψ A i l t H g ⊤) (i₀ o hf hb hz) ?_ ?_
      · exact fun F hF hF' U ↦ s.extension o hF hF' ih'
      exact fun G F hG hF hG' hF' ha hc ↦ h₁ o hF hF' G hG hG' ha hc (s.frame o hG hG' hc)
    exact cover_zero hz

theorem Stage.covers (s : Stage h i l t H v c) (i₀ : Initial h i l t H v c)
    (h₁ : Transfer h i l t H v c) (o : Object ψ A c) : Covers h ψ A i l t H v := by
  intro U g hg hu
  obtain ⟨ha,hp,_⟩ := id hu
  apply Cover.inclusion hp ha
  apply s.cover i₀ h₁ (o.sub hp ha) (hg.pull (tensor_inj L U.subtype_injective))
  exact balanced_pull (f:=U.subtype) s.order U.subtype_injective o.bij.1
    (fun _ ↦ rfl) (fun _ ↦ rfl) hg (by rw [Submodule.range_subtype];exact hu)


end BUFM.Periods.FilteredDescent
end

end


-- ISeed
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

attribute [local instance] Canonical.restricted Canonical.tower
variable {c : K}

theorem nil_of_simple [Nontrivial V] (o : Object ψ A c) (hs : IrreducibleObject ψ A) :
    A=0 := by
  have hp : preserved ψ (LinearMap.ker A) := by
    intro x hx
    rw [LinearMap.mem_ker,o.rel,show A x=0 from hx,map_zero,smul_zero]
  have ha : preserved A (LinearMap.ker A) := by
    intro x hx
    rw [show A x=0 from hx]
    exact Submodule.zero_mem _
  rcases hs _ hp ha with h|h
  · have hi := LinearMap.ker_eq_bot.mp h
    obtain ⟨n,hn⟩ := o.nil
    obtain ⟨x,hx⟩ := exists_ne (0:V)
    refine False.elim (hx ?_)
    apply hi.iterate n
    rw [←Module.End.pow_apply,←Module.End.pow_apply]
    rw [hn,LinearMap.zero_apply,LinearMap.zero_apply]
  exact LinearMap.ker_eq_top.mp h

theorem top_newton_basis (v : K → ℚ) (ψ : V → V) (hp : preserved ψ ⊤) :
    ∃ b : Basis (Fin (finrank K (⊤ : Submodule K V))) K V,
      Trivialization.newton v ψ ⊤ hp = v (b.det (ψ ∘ b)) := by
  let e := Submodule.topEquiv (R:=K) (M:=V)
  let b := finBasis K (⊤ : Submodule K V)
  refine ⟨b.map e,?_⟩
  rw [Basis.det_map]
  rfl

theorem Stage.inductive_step (s : Stage h i l t H v c) (tr : Transfer h i l t H v c)
    (ih : Smaller h i l t H v c (finrank K V)) (o : Object ψ A c)
    (hf : Good f) (hb : Balanced v ψ A f ⊤)
    (step : 0 < finrank K V → IrreducibleObject ψ A → ∃ g, Good g ∧
      hodge g (⊤ : Submodule K V) = hodge f (⊤ : Submodule K V) ∧
      Cover h ψ A i l t H g ⊤) :
    Cover h ψ A i l t H f ⊤ := by
  by_cases hz : 0 < finrank K V
  · refine by_simple_cases s.zero s.integral hf hb
      (P:=fun g ↦ Cover h ψ A i l t H g ⊤) (step hz) ?_ ?_
    · exact fun F hF hF' U ↦ s.extension o hF hF' ih
    exact fun G F hG hF hG' hF' ha hc ↦ tr o hF hF' G hG hG' ha hc (s.frame o hG hG' hc)
  exact cover_zero hz

theorem balanced_other (hz : v 1=0) (hs : IrreducibleObject ψ A)
    (hb : Balanced v ψ A f ⊤) (hg : Good g)
    (he : hodge g (⊤ : Submodule K V) = hodge f (⊤ : Submodule K V)) :
    Balanced v ψ A g ⊤ := by
  obtain ⟨ha,hp,ht,_⟩ := hb
  have h' := he.trans ht
  refine ⟨ha,hp,h',?_⟩
  intro U _ hU hA
  rcases hs _ hU hA with rfl|rfl
  · exact zero_subspace hz hg.decreasing hU
  exact h'.le



end BUFM.Periods.FilteredDescent
end

end


-- IConjNewton
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
namespace Enlargement
open TensorProduct
variable {K B V : Type u} [Field K] [Field B] [Algebra K B]
    [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} {τ : B ≃+* B} {ψ : V →ₛₗ[σ.toRingHom] V}
    {U : Submodule K V} {W : Submodule B (B ⊗[K] V)}

open BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.RationalDescent
attribute [local instance] surj

variable {γ : B ≃ₐ[K] B} {w : B → ℚ} {v : K → ℚ}
    {e : ∀ a, τ (algebraMap K B a) = algebraMap K B (σ a)}
    [FiniteDimensional K V]

theorem conjugate_comm (hc : ∀ a, γ (τ a)=τ (γ a)) (z : B ⊗[K] V) :
    semiChange γ V (extend e ψ z) = extend e ψ (semiChange γ V z) := by
  change change γ V (extend e ψ z) = extend e ψ (change γ V z)
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z y hz hy => simp only [map_add,hz,hy]
  | tmul a x => rw [extend_tmul,change_tmul,change_tmul,extend_tmul,hc]

theorem conjugate_stable (hc : ∀ a, γ (τ a)=τ (γ a)) (h : preserved (extend e ψ) W) :
    preserved (extend e ψ) (conjugate γ W) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,h _ hx,conjugate_comm hc x⟩

theorem twisted_newton {M : Type u} [AddCommGroup M] [Module B M] [FiniteDimensional B M]
    {χ : B ≃+* B} {F : M →ₛₗ[χ.toRingHom] M} {η : M →ₛₗ[τ.toRingHom] M}
    {Z : Submodule B M} (hw : InvariantOrder w τ) (hη : Function.Injective η)
    (hF : Function.Injective F) (hc : ∀ a, F (η a)=η (F a)) (hi : ∀ a, w (χ a)=w a)
    (h : preserved η Z) (h' : preserved η (Z.map F)) :
    Trivialization.newton w η (Z.map F) h' = Trivialization.newton w η Z h := by
  let b := finBasis B Z
  let c := finBasis B (Z.map F)
  let a := part F Z
  have hb : Function.Bijective a := part_bij hF Z
  let α := subSemilinear η (Z.map F) h'
  let β := subSemilinear η Z h
  have he (x) : a (β x) = α (a x) := Subtype.ext (hc x.val)
  have hα : Function.Injective α := subSemilinear.inj hη _
  change w (c.det (α ∘ c)) = w (b.det (β ∘ b))
  rw [order_basis hw c (twist hb b) hα,twist_det hb b he]
  exact hi _

theorem conjugate_newton (hw : InvariantOrder w τ) (hψ : Function.Bijective ψ)
    (hc : ∀ a, γ (τ a)=τ (γ a)) (hi : ∀ a, w (γ a)=w a) (h : preserved (extend e ψ) W) :
    Trivialization.newton w (extend e ψ) (conjugate γ W) (conjugate_stable hc h) =
      Trivialization.newton w (extend e ψ) W h := by
  exact twisted_newton hw (extend_bijective e hψ).1 (change_bij γ).1
    (conjugate_comm (e:=e) hc) hi h (conjugate_stable hc h)

theorem enlarge_rank : finrank B (B ⊗[K] V) = finrank K V := by
  rw [finrank_eq_card_basis ((finBasis K V).baseChange B),Fintype.card_fin]

theorem extend_newton (hw : InvariantOrder w τ) (hψ : Function.Bijective ψ)
    (hi : ∀ a, w (algebraMap K B a)=v a) (h : preserved (extend e ψ) ⊤) (h' : preserved ψ ⊤) :
    Trivialization.newton w (extend e ψ) ⊤ h = Trivialization.newton v ψ ⊤ h' := by
  obtain ⟨b,hb⟩ := top_newton_basis v ψ h'
  obtain ⟨c,hc⟩ := top_newton_basis w (extend e ψ) h
  rw [hc,hb,order_basis hw c (b.baseChange B) (extend_bijective e hψ).1,←hi]
  apply congrArg w
  simp only [Basis.det_apply]
  rw [RingHom.map_det]
  congr 1
  ext i j
  rw [Basis.toMatrix_apply,Function.comp_apply,Basis.baseChange_apply,extend_tmul,
    map_one,Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]
  rfl



end Enlargement
end BUFM.Periods.FilteredDescent
end

end
