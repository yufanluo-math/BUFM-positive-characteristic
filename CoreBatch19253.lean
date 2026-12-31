import KMSameFiber
import CoreBatch19250


-- KMPositiveOrbit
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

namespace Window
variable {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant] [SFinite p]

lemma support_ne (D : Window p) (h : p.inv=p)
    {f : G → ℝ} (hf : Measurable f) (hs : Stable p f)
    (hpos : 0 < μ (Function.support f)) : 0 < D.base μ (Function.support f) := by
  let w := (Function.support f).indicator (1:G → ℝ≥0∞)
  have hm := measurableSet_support hf
  have hw : Measurable w := measurable_one.indicator hm
  have ht : Stable p w := by
    intro g
    filter_upwards [hs g] with a ha
    simp only [w,Set.indicator,Function.mem_support,ha,Pi.one_apply]
  have he (g : G) : act p w g = 0 ∨ w g ≠ 0 := by
    by_cases hg : w g = 0
    · left
      unfold act
      apply (lintegral_eq_zero_iff (show Measurable (fun a ↦ w (a*g)) by fun_prop)).mpr
      exact (ht g).mono fun a ha ↦ ha.trans hg
    exact Or.inr hg
  by_contra! hzero
  have hz : w =ᶠ[ae (D.base μ)] 0 :=
    (lintegral_eq_zero_iff hw).mp ((lintegral_indicator_one hm).trans (nonpos_iff_eq_zero.mp hzero))
  apply hpos.ne'
  rw [←lintegral_indicator_one hm,←D.project h hw]
  apply (lintegral_eq_zero_iff (act_meas hw)).mpr
  exact hz.mono fun g hg ↦ (he g).resolve_right (not_not.mpr hg)

lemma positive [TopologicalSpace G] [μ.IsOpenPosMeasure] (D : Window p) (h : p.inv=p)
    {f : G → ℝ} (hf : Measurable f) (hs : Stable p f)
    (hi : Integrable f (D.base μ)) (hp : 0 ≤ f) (ho : IsOpen (Function.support f))
    {g : G} (hn : f g ≠ 0) : 0 < ∫ x, f x ∂D.base μ :=
  (integral_pos_iff_support_of_nonneg hp hi).mpr
    (D.support_ne h hf hs (ho.measure_pos _ ⟨_,hn⟩))

end Window
end BUFM.PositiveBG.Rankin.Stages
end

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
open BUFM.Fourier

namespace Profile
variable {G : Type u} [TopologicalSpace G] [MeasurableSpace G]
    {μ : Measure G} {W : Periodic.Window} {z : G → ℝ} {y : G → ℂ} {f : ℝ → G → ℂ}
    {B : Set ℝ}

lemma cover (W : Periodic.Window) (hB : IsCompact B) :
    ∃ s : Finset ℝ, ∀ b ∈ B, W.w 0 / 2 ≤ ∑ t ∈ s, W.w (b-t) := by
  let U (t : ℝ) := {b : ℝ | W.w 0 / 2 < W.w (b-t)}
  have ho (t : ℝ) : IsOpen (U t) :=
    isOpen_lt continuous_const (W.cont.comp (continuous_id.sub continuous_const))
  obtain ⟨s,hs⟩ := hB.elim_finite_subcover U ho fun x _ ↦ Set.mem_iUnion.mpr
    ⟨x,by change W.w 0 / 2 < W.w (x-x); rw [sub_self];exact half_lt_self W.positive⟩
  refine ⟨s,fun b hb ↦ ?_⟩
  obtain ⟨t,ht⟩ := Set.mem_iUnion.mp (hs hb)
  obtain ⟨hs,he⟩ := Set.mem_iUnion.mp ht
  exact le_trans (le_of_lt (show W.w 0/2 < W.w (b-t) from he))
    (Finset.single_le_sum (f:=fun t ↦ W.w (b-t)) (fun _ _ ↦ W.nonneg _) hs)

lemma integrability (hB : IsCompact B) (he : ∀ g, y g ≠ 0 → z g ∈ B)
    (hg : AEStronglyMeasurable y μ) (hf : ∀ t, Integrable (f t) μ)
    (h : ∀ t, ∀ᵐ g ∂μ, f t g = W.lifted (z g-t) * y g) : Integrable y μ := by
  obtain ⟨s,hs⟩ := cover W hB
  let D := W.w 0 / 2
  have hd : 0 < D := half_pos W.positive
  have hi : Integrable (fun g ↦ ∑ t ∈ s, ‖f t g‖) μ :=
    integrable_finset_sum s fun t _ ↦ (hf t).norm
  apply (hi.const_mul D⁻¹).mono' hg
  have ha : ∀ᵐ g ∂μ, ∀ t ∈ s, f t g = W.lifted (z g-t) * y g :=
    (ae_ball_iff s.countable_toSet).mpr (fun t _ ↦ h t)
  filter_upwards [ha] with g hg'
  rw [le_inv_mul_iff₀ hd]
  by_cases h0 : y g = 0
  · rw [h0,norm_zero,mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine (mul_le_mul_of_nonneg_right (hs _ (he _ h0)) (norm_nonneg _)).trans_eq ?_
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  rw [hg' _ ht,norm_mul,Window.lifted,Complex.norm_real,Real.norm_of_nonneg (W.nonneg _)]

lemma cont (hf : ∀ t, Integrable (f t) μ) (hy : Integrable y μ)
    (h : ∀ᵐ g ∂μ, ∀ t, f t g = W.lifted (z g-t) * y g) : Continuous (fun t ↦ ∫ g, f t g ∂μ) := by
  obtain ⟨C,hC⟩ := W.weight.2.exists_bound_of_continuous W.weight.1
  apply continuous_iff_continuousAt.mpr
  intro t
  apply continuousAt_of_dominated (Eventually.of_forall fun s ↦ (hf s).aestronglyMeasurable) _
    (hy.norm.const_mul C)
  · filter_upwards [h] with g hg
    simp only [hg]
    exact (((W.weight.1.comp (continuous_const.sub continuous_id)).mul continuous_const)).continuousAt
  apply Eventually.of_forall
  intro s
  filter_upwards [h] with g hg
  rw [hg,norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

lemma compact (hB : IsCompact B) (he : ∀ g, y g ≠ 0 → z g ∈ B)
    (h : ∀ᵐ g ∂μ, ∀ t, f t g = W.lifted (z g-t) * y g) :
    HasCompactSupport (fun t ↦ ∫ g, f t g ∂μ) := by
  apply HasCompactSupport.intro ((hB.prod W.weight.2.isCompact).image (continuous_fst.sub continuous_snd))
  intro t ht
  apply integral_eq_zero_of_ae
  filter_upwards [h] with g hg
  rw [hg]
  by_cases hn : y g = 0
  · rw [hn,mul_zero];rfl
  have hz : W.lifted (z g-t) = 0 := by
    by_contra hh
    exact ht ⟨(z g,z g - t),⟨he g hn,subset_tsupport _ hh⟩,sub_sub_cancel _ _⟩
  rw [hz,zero_mul];rfl

end Profile
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal
open Jacquet.Parabolic.Blocks
open Rankin.Chamber
variable {P : Panel.Place.{u}} {D : P.Valuation} {g : GL (Ix.{u} n) P.F}
  {α β : Ix.{u} n → ℤ}

open Rankin.Stages Rankin.Tests.Line
variable {S : Set (Place K)} {a b : Ambient K n} {m : ℕ} {Y : ClassicalSpace K m}
    {f : ℝ → Ambient K n → ℂ} {A : Seed X S} {B : Seed Y S}
    {μ : Measure (Ambient K n)}

structure Localized (S : Set (Place K)) (f : ℝ → Ambient K n → ℂ)
    (W : Periodic.Window) (z : ℝ) : Prop where
  joint : Continuous (Function.uncurry f)
  radial : ∃ R : Set ℝ, IsCompact R ∧ ∀ k : Ambient K n, Standard S k →
    ∃ y : ℂ, 0 ≤ y.re ∧ (y ≠ 0 → z + Periodic.level k ∈ R) ∧
      ∀ t : ℝ, f t k = W.lifted (z + Periodic.level k-t) * y
  positive : 0 < (f z 1).re

variable {W : Periodic.Window} {z : ℝ}

lemma Localized.cont (h : Localized S f W z) (t : ℝ) : Continuous (f t) :=
  h.joint.comp (continuous_const.prodMk continuous_id)

def atLevel (W : Periodic.Window) (z : ℝ) (f : ℝ → Ambient K n → ℂ) (g : Ambient K n) :=
  f (z + Periodic.level g) g / W.lifted 0

lemma Localized.components (h : Localized S f W z) (hf : ∀ t, Invariant (f t)) :
    ∃ R : Set ℝ, IsCompact R ∧ ∀ g ∈ Sector (0:Exponents S n),
      0 ≤ (atLevel W z f g).re ∧ (atLevel W z f g ≠ 0 → z + Periodic.level g ∈ R) ∧
      ∀ t, f t g = W.lifted (z + Periodic.level g-t) * atLevel W z f g := by
  obtain ⟨R,hR,hk⟩ := h.radial
  refine ⟨R,hR,fun g hg ↦ ?_⟩
  obtain ⟨u,k,hu,hk',rfl⟩ := (sector_zero S).mp hg
  obtain ⟨y,hy,he,hv⟩ := hk k hk'
  have hw : W.lifted 0 ≠ 0 := Complex.ofReal_ne_zero.mpr W.positive.ne'
  have h' : atLevel W z f (u*k) = y := by
    rw [atLevel,level_add,level_upper hu,zero_add,hf _ u hu,hv,sub_self,mul_div_cancel_left₀ _ hw]
  rw [h',level_add,level_upper hu,zero_add]
  exact ⟨hy,he,fun t ↦ (hf _ _ hu _).trans (hv t)⟩

lemma Localized.real_nonneg (h : Localized S f W z) (hf : ∀ t, Invariant (f t)) (t : ℝ)
    (g : Ambient K n) : 0 ≤ ((Sector (0:Exponents S n)).indicator (f t) g).re := by
  by_cases hg : g ∈ Sector (0:Exponents S n)
  · obtain ⟨_,_,hk⟩ := h.components hf
    rw [Set.indicator_of_mem hg,(hk g hg).2.2,Periodic.Window.lifted,Complex.re_ofReal_mul]
    exact mul_nonneg (W.nonneg _) (hk g hg).1
  rw [Set.indicator_of_not_mem hg,Complex.zero_re]

lemma Localized.regular (h : Localized S f W z)
    (hf : ∀ t, Invariant (f t)) (hi : ∀ t, Integrable (f t) μ) :
    Continuous (MainComponent S μ f) ∧ HasCompactSupport (MainComponent S μ f) := by
  obtain ⟨R,hR,hk⟩ := h.components hf
  let U := Sector (0:Exponents S n)
  let y := U.indicator (atLevel W z f)
  have hm := (sector_open (0:Exponents S n)).measurableSet
  have hy : Continuous (atLevel W z f) :=
    (h.joint.comp ((continuous_const.add level_cont).prodMk continuous_id)).div_const _
  have he (g : Ambient K n) (hg : y g ≠ 0) : z + Periodic.level g ∈ R := by
    have hg' : g ∈ U := Classical.byContradiction fun e ↦ hg (Set.indicator_of_not_mem e _)
    exact (hk g hg').2.1 (fun e ↦ hg ((Set.indicator_of_mem hg' _).trans e))
  have ha : ∀ᵐ g ∂μ.restrict U, ∀ t, f t g = W.lifted (z + Periodic.level g-t) * y g := by
    filter_upwards [ae_restrict_mem hm] with g hg t
    exact ((hk g hg).2.2 t).trans (by rw [show y g = _ from Set.indicator_of_mem hg _])
  have ht (t : ℝ) : Integrable (f t) (μ.restrict U) := (hi t).integrableOn
  exact ⟨Profile.cont ht (Profile.integrability hR he (hy.measurable.indicator hm).aestronglyMeasurable
      ht (fun t ↦ ha.mono fun g h ↦ h t)) ha,Profile.compact hR he ha⟩

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal
open Jacquet.Parabolic.Blocks
open Rankin.Chamber
variable {P : Panel.Place.{u}} {D : P.Valuation} {g : GL (Ix.{u} n) P.F}
  {α β : Ix.{u} n → ℤ}

open Rankin.Stages Rankin.Tests.Line
variable {S : Set (Place K)} {m : ℕ} {Y : ClassicalSpace K m}
    {f : ℝ → Ambient K n → ℂ} {A : Seed X S} {B : Seed Y S}
    {W : Periodic.Window} {z : ℝ}

variable (F : Ascent.Cell K n) (U : Rankin.Stages.Window (F.Q 1))

theorem Localized.kernel (h : Localized S f W z)
    (hf : ∀ t, Invariant (f t)) (hi : ∀ t, Integrable (f t) (U.base (Periodic.haar K n))) :
    CompactKernel (MainComponent S (U.base (Periodic.haar K n)) f) := by
  obtain ⟨hc,hc'⟩ := h.regular hf hi
  let D := Sector (0:Exponents S n)
  have ho := sector_open (0:Exponents S n)
  have hm := ho.measurableSet
  have he (t : ℝ) : (MainComponent S (U.base (Periodic.haar K n)) f t).re =
      ∫ g, (D.indicator (f t) g).re ∂U.base (Periodic.haar K n) := by
    rw [MainComponent,←integral_indicator hm]
    exact (integral_re ((hi t).indicator hm)).symm
  refine ⟨hc,hc',fun t ↦ ?_,z,?_⟩
  · rw [he]; exact integral_nonneg (h.real_nonneg hf t)
  let w := fun g ↦ (D.indicator (f z) g).re
  have hw : Measurable w := Complex.measurable_re.comp ((h.cont z).measurable.indicator hm)
  have inv : Rankin.Stages.Stable (F.Q 1) w :=
    (((hf z).restrict (0:Exponents S n)).stable F ((h.cont z).measurable.indicator hm)).comp Complex.re
  have hi' : Integrable w (U.base (Periodic.haar K n)) := ((hi z).indicator hm).re
  have hopen : IsOpen (Function.support w) := by
    have hw' : w = D.indicator (fun g ↦ (f z g).re) := by
      funext g;by_cases hg : g ∈ D <;> simp only [w,Set.indicator,hg,if_true,if_false,Complex.zero_re]
    rw [hw',Set.support_indicator]
    exact ho.inter (isOpen_ne_fun (Complex.continuous_re.comp (h.cont z)) continuous_const)
  have h1 : (1 : Ambient K n) ∈ D := sector_of_standard (Standard.pure (by simp [Pure]))
  rw [he]
  apply U.positive (F.Q_laws 1).1.symmetric hw inv hi' (h.real_nonneg hf z) hopen (g:=1)
  exact (show w 1 = _ from congrArg Complex.re (Set.indicator_of_mem h1 (f z))).trans_ne h.positive.ne'

theorem Localized.packet (h : Localized S f W z)
    (hf : Fiber A B (U.base (Periodic.haar K n)) f) (hn : n ≤ m)
    {φ : ℝ → ℂ} (hφ : Phase φ) {c : ℂ}
    (hc : Oscillatory (fun t ↦ ∫ g, f t g ∂U.base (Periodic.haar K n)) c φ)
    {P : Prop} (he : ¬P → (∀ t, φ t = 1) → c = 0) : Packet X Y S P :=
  hf.packet F U hn (h.kernel F U hf.inv hf.int) hφ hc he

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- KMEuclidean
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
open BUFM.Fourier

namespace Angular

def traceR : realRing K →ₗ[ℝ] ℝ where
  toFun x := (∑ s : Emb K, x.val s).re
  map_add' x y := by
    change (∑ s : Emb K, (x.val s+y.val s)).re = _
    rw [Finset.sum_add_distrib,Complex.add_re]
  map_smul' r x := by
    change (∑ s : Emb K, ((r:ℂ)*x.val s)).re = r * _
    rw [←Finset.mul_sum,Complex.re_ofReal_mul]

lemma trace_apply (x : realRing K) : (traceR (K:=K) x : ℂ) = ∑ s : Emb K, x.val s := by
  apply Complex.conj_eq_iff_re.mp
  rw [map_sum]
  refine Fintype.sum_equiv (⟨mate,mate,twice,twice⟩:Equiv.Perm (Emb K)) _ _ fun i ↦ ?_
  exact (x.property i).symm

lemma trace_wave (x : realRing K) :
    (traceCharacter K).ρ x = (Real.fourierChar (-traceR (K:=K) x) : ℂ) := by
  change Complex.exp (-((∑ s : Emb K, x.val s)*(2*Real.pi*Complex.I))) = _
  rw [Real.fourierChar_apply,Complex.ofReal_mul,Complex.ofReal_neg,trace_apply]
  push_cast
  congr 1
  ring

lemma trace_positive (x : realRing K) :
    traceR (K:=K) (x*flipRing x) = ∑ s : Emb K, Complex.normSq (x.val s) := by
  apply Complex.ofReal_injective
  rw [trace_apply,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change x.val i * x.val (mate i) = _
  rw [show x.val (mate i) = conj (x.val i) from x.property i,Complex.mul_conj]

def pairing : Arch K n →ₗ[ℝ] Module.Dual ℝ (Arch K n) :=
  LinearMap.mk₂ ℝ (fun x y ↦ traceR (K:=K) (∑ i, y i * x i))
    (by intros; simp [mul_add,Finset.sum_add_distrib])
    (by intros; simp [mul_smul_comm,←Finset.smul_sum,Finset.mul_sum])
    (by intros; simp [add_mul,Finset.sum_add_distrib])
    (by intros; simp [smul_mul_assoc,←Finset.smul_sum,Finset.mul_sum])

lemma pairing_eq (x y : Arch K n) :
    pairing x y = traceR (K:=K) (∑ i, y i*x i) := rfl

lemma pairing_injective : Function.Injective (pairing (K:=K) (n:=n)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  have he : pairing x (fun i ↦ flipRing (x i)) = 0 := by rw [h];rfl
  rw [pairing_eq,map_sum] at he
  simp only [mul_comm (flipRing _),trace_positive] at he
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg
    (fun s _ ↦ Complex.normSq_nonneg ((x i).val s)))).mp he
  funext i;apply Subtype.ext;funext s
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun s _ ↦ Complex.normSq_nonneg ((x i).val s))).mp (hi i (Finset.mem_univ _)) s
      (Finset.mem_univ _))

def duality (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    Arch K n ≃ₗ[ℝ] Module.Dual ℝ (Arch K n) :=
  LinearEquiv.ofBijective pairing ⟨pairing_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((Module.finBasis ℝ (Arch K n)).toDualEquiv.finrank_eq)).mp pairing_injective⟩

abbrev Variables (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ (Arch K n)))

def frame (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    Arch K n ≃L[ℝ] Variables K n :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace,Fintype.card_fin])

def frequency (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    Variables K n →L[ℝ] Arch K n :=
  LinearMap.toContinuousLinearMap (((duality K n).symm.toLinearMap.comp
    (frame K n).toLinearEquiv.toLinearMap.dualMap).comp (innerₗ _))

lemma frequency_pair (x : Arch K n) (t : Variables K n) :
    traceR (K:=K) (∑ i, x i * frequency K n t i) = @inner ℝ _ _ (frame K n x) t := by
  rw [←pairing_eq]
  change duality K n ((duality K n).symm _) x = _
  rw [LinearEquiv.apply_symm_apply,real_inner_comm]
  rfl

end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMHarmonic
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 45000
set_option maxRecDepth 4200
noncomputable section
namespace BUFM.PositiveBG.Rankin.Harmonic
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate ContDiff FourierTransform RealInnerProductSpace ENNReal
universe u v z
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {I : Type v}

def radius (x : V) := 1 + ‖x‖

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in

lemma radius_ge (x : V) : 1 ≤ radius x := le_add_of_nonneg_right (norm_nonneg x)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma radius_pos (x : V) : 0 < radius x := zero_lt_one.trans_le (radius_ge x)

omit [MeasurableSpace V] [BorelSpace V] in
lemma basis_norm (x : V) :
    ‖x‖ ≤ ∑ i, |⟪x,stdOrthonormalBasis ℝ V i⟫| := by
  let b := stdOrthonormalBasis ℝ V
  have h : ‖x‖ ≤ ∑ i, ‖b.repr x i • b i‖ :=
    by simpa only [b.sum_repr] using (norm_sum_le Finset.univ (fun i ↦ b.repr x i • b i))
  refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [norm_smul,OrthonormalBasis.norm_eq_one,mul_one,Real.norm_eq_abs,
    OrthonormalBasis.repr_apply_apply,real_inner_comm]

variable {f : V → ℂ}

lemma derivative (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v t : V) :
    𝓕 (fun x ↦ fderiv ℝ f x v) t = (2*Real.pi*Complex.I:ℂ) * (⟪t,v⟫:ℂ) * 𝓕 f t := by
  have h₀ := hf.continuous.integrable_of_hasCompactSupport (μ:=volume) hc
  have h₁ := (hf.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (μ:=volume) (hc.fderiv ℝ)
  rw [←Real.fourierIntegral_continuousLinearMap_apply h₁,Real.fourierIntegral_fderiv h₀
    (hf.differentiable (by simp)) h₁,VectorFourier.fourierSMulRight_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,innerSL_apply]
  rw [neg_smul,neg_smul,smul_neg,neg_neg,Complex.real_smul,smul_eq_mul];simp only [mul_assoc]

lemma derivative_norm (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v t : V) :
    |⟪t,v⟫| * ‖𝓕 f t‖ ≤ ‖𝓕 (fun x ↦ fderiv ℝ f x v) t‖ := by
  rw [derivative hf hc,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h : 1 ≤ ‖(2*Real.pi*Complex.I:ℂ)‖ := by
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
    linarith [Real.two_le_pi]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _) h) (norm_nonneg _)
end BUFM.PositiveBG.Rankin.Harmonic
end
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 45000
set_option maxRecDepth 4200
noncomputable section
namespace BUFM.PositiveBG.Rankin.Harmonic
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate ContDiff FourierTransform RealInnerProductSpace ENNReal
universe u v z
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {I : Type v}

def Bound (x h g : I → ℝ) := ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ i, g i ≤ C * x i * (h i)^N
variable {x h f g : I → ℝ}

lemma Bound.zero : Bound x h 0 := ⟨0,0,le_rfl,fun i ↦ by simp⟩

lemma Bound.mono (hg : Bound x h g) (he : ∀ i, f i ≤ g i) : Bound x h f := by
  obtain ⟨C,N,hC,hg⟩ := hg
  exact ⟨_,_,hC,fun i ↦ (he i).trans (hg i)⟩

lemma Bound.add (hf : Bound x h f) (hg : Bound x h g) (hx : ∀ i, 0 ≤ x i)
    (hh : ∀ i, 1 ≤ h i) : Bound x h (fun i ↦ f i+g i) := by
  obtain ⟨C,N,hC,hf⟩ := hf
  obtain ⟨D,M,hD,hg⟩ := hg
  refine ⟨C+D,max N M,add_nonneg hC hD,fun i ↦ ?_⟩
  rw [add_mul,add_mul]
  exact add_le_add ((hf i).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (hh i) (le_max_left _ _)) (mul_nonneg hC (hx i))))
    ((hg i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hh i)
      (le_max_right _ _)) (mul_nonneg hD (hx i))))

lemma Bound.sum {J : Type*} (s : Finset J) {a : J → I → ℝ} (ha : ∀ j, Bound x h (a j))
    (hx : ∀ i, 0 ≤ x i) (hh : ∀ i, 1 ≤ h i) : Bound x h (fun i ↦ ∑ j ∈ s, a j i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact Bound.zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (ha j).add ih hx hh

lemma Bound.mul (hf : Bound 1 h f) (hg : Bound x h g)
    (hf' : ∀ i, 0 ≤ f i) (hg' : ∀ i, 0 ≤ g i) :
    Bound x h (fun i ↦ f i * g i) := by
  obtain ⟨C,N,hC,hf⟩ := hf
  obtain ⟨D,M,hD,hg⟩ := hg
  refine ⟨C*D,N+M,mul_nonneg hC hD,fun i ↦ ?_⟩
  refine (mul_le_mul (hf i) (hg i) (hg' _) ((hf' i).trans (hf _))).trans_eq ?_
  rw [Pi.one_apply,mul_one,pow_add];ring

lemma Bound.const_mul (C : ℝ) (hc : 0 ≤ C) (hf : Bound x h f) :
    Bound x h (fun i ↦ C * f i) := by
  obtain ⟨D,N,hD,hf⟩ := hf
  exact ⟨C*D,N,mul_nonneg hc hD,fun i ↦ by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hf i) hc⟩

lemma Bound.const (C : ℝ) (hc : 0 ≤ C) : Bound (1:I → ℝ) h (fun _ ↦ C) :=
  ⟨C,0,hc,fun i ↦ by simp⟩

def Controls (t : I → V) (x h : I → ℝ) {D : Type z} (F : D → I → ℝ) : Prop :=
  (∀ d i, 0 ≤ F d i) ∧ (∀ d, Bound x h (F d)) ∧
    ∀ (d : D) (v : V) (w : I → ℝ), (∀ i, 0 ≤ w i) →
      (∀ e, Bound x h (fun i ↦ w i * F e i)) →
        Bound x h (fun i ↦ w i * (|⟪t i,v⟫| * F d i))

theorem Controls.rapid {t : I → V} {D : Type z} {F : D → I → ℝ}
    (hF : Controls t x h F) (hx : ∀ i, 0 ≤ x i) (hh : ∀ i, 1 ≤ h i)
    (N : ℕ) (d : D) : Bound x h (fun i ↦ radius (t i)^N * F d i) := by
  induction N generalizing d with
  | zero => simpa using hF.2.1 d
  | succ N ih =>
    let b := stdOrthonormalBasis ℝ V
    let w := fun i ↦ radius (t i)^N
    have hw : ∀ i, 0 ≤ w i := fun i ↦ pow_nonneg (radius_pos _).le _
    have hd := Bound.sum Finset.univ (fun j ↦ hF.2.2 d (b j) w hw ih) hx hh
    apply ((ih d).add hd hx hh).mono
    intro i
    rw [pow_succ,mul_assoc,radius,add_mul,one_mul,mul_add,←Finset.mul_sum,←Finset.sum_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (basis_norm _) (hF.1 _ _)) (hw _))
end BUFM.PositiveBG.Rankin.Harmonic
end
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 45000
set_option maxRecDepth 4200
noncomputable section
namespace BUFM.PositiveBG.Rankin.Harmonic
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate ContDiff FourierTransform RealInnerProductSpace ENNReal
universe u v z
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {I : Type v}

variable {x h f g : I → ℝ}

def Decays (x h f : I → ℝ) :=
  ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (h i)^N * f i ≤ C * x i

lemma Decays.one (hf : Bound x 1 f) : Decays x 1 f := by
  obtain ⟨C,N,hC,hf⟩ := hf
  exact fun _ ↦ ⟨_,hC,fun i ↦ by simpa using hf i⟩

lemma Decays.next {z : I → ℝ} (hf : Decays x h f)
    (hx : ∀ i, 0 ≤ x i) (hh : ∀ i, 1 ≤ h i) (hz : ∀ i, 1 ≤ z i) (hg : ∀ i, 0 ≤ f i)
    (hnext : ∀ N : ℕ, Bound x h (fun i ↦ z i ^ N * f i)) :
    Decays x (fun i ↦ h i * z i) f := by
  intro N
  obtain ⟨A,M,hA,ha⟩ := hnext (N+N)
  obtain ⟨B,hB,hb⟩ := hf (N+(M+N))
  refine ⟨max A B,le_trans hA (le_max_left _ _),fun i ↦ ?_⟩
  have hi := zero_lt_one.trans_le (hh i)
  have hj := zero_lt_one.trans_le (hz i)
  rw [mul_pow]
  rcases le_total (h i^(M+N)) (z i^N) with he|he
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (hx i))
    apply le_of_mul_le_mul_right _ (pow_pos hi M)
    refine le_trans ?_ (ha i)
    rw [pow_add] at he
    calc
      _ = h i^M * h i^N * (z i^N * f i) := by ring
      _ ≤ z i^N * (z i^N * f i) := mul_le_mul_of_nonneg_right he
        (mul_nonneg (pow_nonneg hj.le _) (hg _))
      _ = _ := by dsimp only;rw [pow_add,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (hx i))
  refine le_trans ?_ (hb i)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (pow_nonneg hi.le _)) (hg i)

def total (r : ℕ → I → ℝ) (n : ℕ) (i : I) := ∏ j ∈ Finset.range n, r j i

lemma total_ge {r : ℕ → I → ℝ} {n : ℕ} (hr : ∀ j < n, ∀ i, 1 ≤ r j i) (i : I) :
    1 ≤ total r n i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,Finset.prod_range_succ]
    exact one_le_mul_of_one_le_of_one_le (ih fun j hj ↦ hr _ (Nat.lt_succ_of_lt hj))
      (hr n (Nat.lt_succ_self n) i)

theorem combined {r : ℕ → I → ℝ} {n : ℕ} (hr : ∀ j < n, ∀ i, 1 ≤ r j i)
    (hx : ∀ i, 0 ≤ x i) (hg : ∀ i, 0 ≤ f i) (hb : Bound x 1 f)
    (h : ∀ j < n, ∀ N : ℕ, Bound x (total r j) (fun i ↦ r j i ^ N * f i)) :
    Decays x (total r n) f := by
  induction n with
  | zero =>
    rw [show total r 0 = 1 from funext fun i ↦ by simp [total]]
    exact Decays.one hb
  | succ n ih =>
    have hr' := fun j (hj : j < n) ↦ hr j (Nat.lt_succ_of_lt hj)
    have hd := ih hr' fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    rw [show total r (n+1) = fun i ↦ total r n i * r n i from funext fun i ↦
      Finset.prod_range_succ _ _]
    exact hd.next hx (total_ge hr') (hr n (Nat.lt_succ_self n)) hg (h _ (Nat.lt_succ_self _))

end BUFM.PositiveBG.Rankin.Harmonic
end



end


-- KMDecayIntegral
section

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 45000
set_option maxRecDepth 4200
noncomputable section
namespace BUFM.PositiveBG.Rankin.Harmonic
open MeasureTheory Topology Filter
open scoped Classical ComplexConjugate ContDiff FourierTransform RealInnerProductSpace ENNReal
universe u v z
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {I : Type v}

variable {n : ℕ}

def size (t : Fin n → V) := ∏ i, radius (t i)

def weight (t : Fin n → V) (m : ℕ) := if h : m < n then radius (t ⟨m,h⟩) else 1

def prefixSize (m : ℕ) (t : Fin n → V) := ∏ j ∈ Finset.range m, weight t j

lemma weight_ge (t : Fin n → V) (m : ℕ) : 1 ≤ weight t m := by
  unfold weight
  split
  · exact radius_ge _
  exact le_rfl

lemma prefixSize_ge (m : ℕ) (t : Fin n → V) : 1 ≤ prefixSize m t :=
  total_ge (r:=fun j s : _ ↦ weight s j) (fun j _ s ↦ weight_ge s j) t

lemma prefixSize_eq (t : Fin n → V) : prefixSize n t = size t := by
  rw [size,prefixSize,Finset.prod_fin_eq_prod_range];rfl

lemma size_ge (t : Fin n → V) : 1 ≤ size t := by rw [←prefixSize_eq];exact prefixSize_ge _ _

lemma size_pos (t : Fin n → V) : 0 < size t := zero_lt_one.trans_le (size_ge _)

lemma prefixSize_step (m : ℕ) (t : Fin n → V) :
    prefixSize (m+1) t = prefixSize m t * weight t m := Finset.prod_range_succ _ _

lemma prefixSize_mono (t : Fin n → V) : Monotone (fun m ↦ prefixSize m t) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [prefixSize_step]
  exact le_mul_of_one_le_right (zero_le_one.trans (prefixSize_ge _ _)) (weight_ge _ _)

lemma weight_le {i m : ℕ} (hi : i < m) (t : Fin n → V) :
    weight t i ≤ prefixSize m t := by
  refine le_trans ?_ (prefixSize_mono t hi)
  change weight t i ≤ prefixSize (i+1) t
  rw [prefixSize_step]
  exact le_mul_of_one_le_left (zero_le_one.trans (weight_ge _ _)) (prefixSize_ge _ _)

lemma integrable_size (N : ℕ) (hN : Module.finrank ℝ V < N) :
    Integrable (fun t : Fin n → V ↦ (size t ^ N)⁻¹) := by
  have h : Integrable (fun v : V ↦ (radius v ^ N)⁻¹) := by
    have hi := integrable_one_add_norm (E:=V) (μ:=volume) (r:=(N:ℝ)) (by exact_mod_cast hN)
    convert hi using 1
    funext v
    rw [radius, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖v‖),Real.rpow_natCast]
  have he := Integrable.fintype_prod (f:=fun _ : Fin n ↦ fun v : V ↦ (radius v ^ N)⁻¹)
    (fun _ ↦ h)
  simpa only [size,Finset.prod_pow,Finset.prod_inv_distrib] using he

lemma integrate_decay {E : Type z} [NormedAddCommGroup E] {f : (Fin n → V) → E}
    (hf : AEStronglyMeasurable f volume) {M : ℕ}
    (h : Decays (fun t ↦ size t ^ M) size (fun t ↦ ‖f t‖)) : Integrable f := by
  let N := Module.finrank ℝ V + 1
  obtain ⟨C,hC,he⟩ := h (M+N)
  refine ((integrable_size N (Nat.lt_succ_self _)).const_mul C).mono' hf
    (Eventually.of_forall fun t ↦ ?_)
  have hp := size_pos t
  have H := he t
  dsimp only at H
  rw [pow_add,mul_assoc,mul_comm C] at H
  rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos hp N),mul_comm]
  exact le_of_mul_le_mul_left H (pow_pos hp M)

theorem combined_decays {D : Type z} {F : D → (Fin n → V) → ℝ} {x : (Fin n → V) → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hg : ∀ d i, 0 ≤ F d i) (hb : ∀ d, Bound x 1 (F d))
    (h : ∀ j : Fin n, Controls (fun t ↦ t j) x (prefixSize j.val) F) (d : D) :
    Decays x size (F d) := by
  let r := fun j (t : Fin n → V) ↦ weight t j
  rw [show (size : (Fin n → V) → ℝ) = total r n from funext fun t ↦ (prefixSize_eq t).symm]
  apply combined (fun j _ s ↦ weight_ge s j) hx (hg d) (hb d)
  intro j hj N
  simp only [r,weight,dif_pos hj]
  exact (h ⟨j,hj⟩).rapid hx (prefixSize_ge _) N d
end BUFM.PositiveBG.Rankin.Harmonic
end

end


-- KMVelocity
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
open BUFM.Fourier

namespace Angular
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Route (K : Type u) [Field K] [NumberField K] (n : ℕ) (V : Type v)
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  k : V → Factor K n
  front : ContDiff ℝ ∞ (fun x ↦ (k x).val)
  back : ContDiff ℝ ∞ (fun x ↦ ((k x)⁻¹).val)

variable (R : Route K n V)

def Route.tangent (x v : V) :=
  ((R.k x)⁻¹).val * (fderiv ℝ (fun z ↦ (R.k z).val) x v)

def adjoint (c : Ambient K n) : Mat K n →L[ℝ] Mat K n :=
  ContinuousLinearMap.mulLeftRight ℝ _ ((split K n c).1⁻¹).val (split K n c).1.val

lemma Route.tangent_smooth (v : V) : ContDiff ℝ ∞ (fun x ↦ R.tangent x v) :=
  R.back.mul ((R.front.fderiv_right (by simp)).clm_apply contDiff_const)

lemma route_cancel (g c : Factor K n) (x v : V) :
    (g * R.k x * c).val * ((c⁻¹).val * R.tangent x v * c.val) =
      g.val * fderiv ℝ (fun z ↦ (R.k z).val) x v * c.val := by
  simp only [Units.val_mul,Route.tangent]
  rw [←mul_assoc, mul_assoc (g.val * (R.k x).val),←mul_assoc c.val,Units.mul_inv,one_mul,
    mul_assoc g.val,←mul_assoc (R.k x).val,Units.mul_inv,one_mul]

def pathValue (f : X.V → Ambient K n → ℂ) (y : X.V) (g c : Ambient K n) (x : V) :=
  f y (g * archPart K n (R.k x) * c)

def localPath (g c : Ambient K n) : V → Mat K n :=
  (ContinuousLinearMap.mulLeftRight ℝ _ (split K n g).1.val (split K n c).1.val) ∘
    (fun x ↦ (R.k x).val)

lemma path_sample (y : X.V) (g c : Ambient K n) :
    pathValue R sample y g c =
    Spectrum.ambient y ((split K n g).2 * (split K n c).2) ∘ localPath R g c := by
  funext x
  have he : localPath R g c x = ((split K n g).1 * R.k x * (split K n c).1).val := rfl
  have ha : split K n (archPart K n (R.k x)) = (R.k x,1) := (split K n).apply_symm_apply _
  simp only [pathValue,sample,map_mul,ha,Function.comp_apply,he,ambient_unit]
  change (y.val ((split K n g).1 * R.k x * (split K n c).1)
    ((split K n g).2 * 1 * (split K n c).2)).down = _
  rw [mul_one]

lemma path_smooth (y : X.V) (g c : Ambient K n) :
    ContDiff ℝ ∞ (pathValue R sample y g c) := by
  rw [path_sample]
  rw [contDiff_iff_contDiffAt]
  intro x
  apply ContDiffAt.comp
  · exact Spectrum.chart y _ ((split K n g).1 * R.k x * (split K n c).1)
  unfold localPath
  exact ((ContinuousLinearMap.contDiff _).comp R.front).contDiffAt
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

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
open BUFM.Fourier

namespace Angular
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] (R : Route K n V)

lemma path_diff (y : X.V) (g c : Ambient K n) (x v : V) :
    fderiv ℝ (pathValue R sample y g c) x v =
       pathValue R sample (diffOp X (adjoint c (R.tangent x v)) y) g c x := by
  let d := (split K n g).1 * R.k x * (split K n c).1
  let b := (split K n g).2 * (split K n c).2
  let L := ContinuousLinearMap.mulLeftRight ℝ (Mat K n) (split K n g).1.val (split K n c).1.val
  let h := fun z ↦ (R.k z).val
  have he : localPath R g c x = d.val := rfl
  have hp : DifferentiableAt ℝ (localPath R g c) x :=
    L.differentiableAt.comp _ (R.front.differentiable (by simp) _)
  have hm : DifferentiableAt ℝ (Spectrum.ambient y b) (localPath R g c x) :=
    (Spectrum.chart y b d).differentiableAt (by simp)
  have ht : fderiv ℝ (localPath R g c) x v =
      d.val * adjoint c (R.tangent x v) := by
    change fderiv ℝ (L ∘ h) x v = _
    rw [fderiv_comp _ L.differentiableAt (R.front.differentiable (by simp) _),
      L.fderiv,ContinuousLinearMap.comp_apply]
    exact (route_cancel R (split K n g).1 (split K n c).1 x v).symm
  rw [path_sample,path_sample,fderiv_comp x hm hp,ContinuousLinearMap.comp_apply,
    ht,Function.comp_apply,he,ambient_unit]
  exact (operate_ev y (adjoint c (R.tangent x v)) (d,b)).symm

end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

end


-- KMRouteBasis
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
open BUFM.Fourier
namespace Angular

abbrev Dir (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  Fin (Module.finrank ℝ (Mat K n))

def base (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    Basis (Dir K n) ℝ (Mat K n) := Module.finBasis ℝ _

def coord (i : Dir K n) : Mat K n →L[ℝ] ℝ := ((base K n).coord i).toContinuousLinearMap

def entry (c : Ambient K n) (i j : Dir K n) : ℂ :=
  coord j (adjoint c (base K n i))

lemma entry_bound (c : Ambient K n) (i j : Dir K n) :
    ‖entry c i j‖ ≤ ‖coord j‖ * ‖base K n i‖ *
      (‖((split K n c).1⁻¹).val‖ * ‖(split K n c).1.val‖) := by
  rw [entry,Complex.norm_real]
  apply ((coord j).le_opNorm _).trans
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  change ‖((split K n c).1⁻¹).val * base K n i * (split K n c).1.val‖ ≤ _
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans_eq
    (by ring))

lemma basis_eval (y : X.V) (g c : Ambient K n) (z : Mat K n) :
    sample (diffOp X (adjoint c z) y) g =
      ∑ i, ∑ j, entry c i j * coord i z * sample (diffOp X (base K n j) y) g := by
  let d := (split K n g).1.val
  let L := fderiv ℝ (Spectrum.ambient y (split K n g).2) d
  let T := L.comp (ContinuousLinearMap.mulLeftRight ℝ (Mat K n) d 1)
  have hd : ∀ A : Mat K n, sample (diffOp X A y) g = T A := by
    intro A
    change sample _ _ = L (d * A * 1)
    rw [mul_one]
    exact operate_ev y A (split K n g)
  have hex (A : Mat K n) : ∑ i, coord i A • base K n i = A := (base K n).sum_repr A
  simp only [hd]
  conv_lhs => rw [← hex z,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul,map_smul,Complex.real_smul,←hex (adjoint c (base K n i)),map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul,Complex.real_smul,entry]
  ring

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] (R : Route K n V)

end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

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
open BUFM.Fourier

namespace Angular
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] (R : Route K n V)

structure Window (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  f : V → ℂ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

def Window.slope (P : Window V) (v : V) : Window V where
  f x := fderiv ℝ P.f x v
  smooth := (P.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  compact := (P.compact.fderiv ℝ).comp_left (g := fun A : V →L[ℝ] ℂ ↦ A v) rfl

def Window.factor (P : Window V) (R : Route K n V) (i : Dir K n) (v : V) : Window V where
  f x := P.f x * coord i (R.tangent x v)
  smooth := by
    have h : ContDiff ℝ ∞ (fun x ↦ coord i (R.tangent x v)) := by
      let B : Mat K n →L[ℝ] ℝ := coord (K:=K) (n:=n) i
      have hb : ContDiff ℝ ∞ B := @ContinuousLinearMap.contDiff ℝ _ (Mat K n) _ _ ℝ _ _ ∞ B
      exact hb.comp (R.tangent_smooth v)
    have h' : ContDiff ℝ ∞ (fun x ↦ (coord i (R.tangent x v) : ℂ)) := Complex.ofRealCLM.contDiff.comp h
    exact P.smooth.mul h'
  compact := P.compact.mul_right

lemma window_diff (P : Window V) (y : X.V) (g c : Ambient K n) (x v : V) :
    fderiv ℝ (fun z ↦ P.f z * pathValue R sample y g c z) x v =
      (P.slope v).f x * pathValue R sample y g c x +
      ∑ i, ∑ j, entry c i j *
        ((P.factor R i v).f x * pathValue R sample (diffOp X (base K n j) y) g c x) := by
  rw [fderiv_mul (P.smooth.differentiable (by simp) _)
        ((path_smooth R y g c).differentiable (by simp) _),
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    path_diff,smul_eq_mul,smul_eq_mul,add_comm,mul_comm (pathValue _ _ _ _ _ _)]
  congr 1
  unfold pathValue
  rw [basis_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Window.factor]
  ring

end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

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
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (R : Route K n V)

def kernel (t : V) (x : V) : ℂ := Real.fourierChar (-⟪x,t⟫)

lemma kernel_continuous (t : V) : Continuous (kernel t) :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_id.inner continuous_const).neg)

lemma integral_series {A : Type w} [MeasurableSpace A] {μ : Measure A} {ι : Type} [Fintype ι]
    {F : A → ℂ} {H : ι → ι → A → ℂ} {B : ι → ι → ℂ}
    (hF : Integrable F μ) (hH : ∀ i j, Integrable (H i j) μ) :
    ∫ a, F a + ∑ i, ∑ j, B i j * H i j a ∂μ =
    ∫ a, F a ∂μ + ∑ i, ∑ j, B i j * ∫ a, H i j a ∂μ := by
  have hi (i : ι) := integrable_finset_sum Finset.univ
    (fun j _ ↦ (hH i j).const_mul (B i j))
  rw [integral_add hF (integrable_finset_sum Finset.univ (fun i _ ↦ hi i)),
    integral_finset_sum _ (fun i _ ↦ hi i)]
  simp only [integral_finset_sum _ (fun j _ ↦ (hH _ j).const_mul (B _ j)),integral_const_mul]

def transform (P : Window V) (f : X.V → Ambient K n → ℂ) (y : X.V) (g c : Ambient K n) (t : V) :=
  𝓕 (fun x ↦ P.f x * pathValue R f y g c x) t

lemma transform_eq (P : Window V) (f : X.V → Ambient K n → ℂ) (y : X.V) (g c : Ambient K n) (t : V) :
    transform R P f y g c t =
      ∫ x, kernel t x * (P.f x * pathValue R f y g c x) := by
  simp only [transform,Real.fourierIntegral_eq,Circle.smul_def,smul_eq_mul,kernel]

def Transport (f : X.V → Ambient K n → ℂ) : Prop :=
  ∀ (P : Window V) (y : X.V) (g c : Ambient K n) (v t : V),
    (2*Real.pi*Complex.I:ℂ) * (⟪t,v⟫:ℂ) * transform R P f y g c t =
    transform R (P.slope v) f y g c t +
    ∑ i, ∑ j, entry c i j *
       transform R (P.factor R i v) f (diffOp X (base K n j) y) g c t

lemma route_continuous : Continuous R.k := by
  rw [Units.continuous_iff]
  exact ⟨R.front.continuous,R.back.continuous⟩

lemma transform_integrable {f : X.V → Ambient K n → ℂ}
    (P : Window V) (y : X.V) (hf : Continuous (f y)) (g c : Ambient K n) (t : V) :
    Integrable (fun x ↦ kernel t x * (P.f x * pathValue R f y g c x)) := by
  have hs : Continuous (pathValue R f y g c) :=
    hf.comp ((continuous_const.mul ((split K n).symm.continuous.comp ((route_continuous R).prodMk continuous_const))).mul
      continuous_const)
  exact ((kernel_continuous t).mul (P.smooth.continuous.mul hs)).integrable_of_hasCompactSupport
    P.compact.mul_right.mul_left

lemma sample_transport : Transport R (sample (X := X)) := by
  intro P y g c v t
  unfold transform
  have hw : ContDiff ℝ ∞ (fun x ↦ P.f x * pathValue R sample y g c x) :=
    P.smooth.mul (path_smooth R y g c)
  rw [←Rankin.Harmonic.derivative (hw.of_le (by simp)) P.compact.mul_right v t]
  simp only [Real.fourierIntegral_eq,Circle.smul_def,smul_eq_mul,window_diff,
    mul_add,Finset.mul_sum, mul_left_comm (↑(Real.fourierChar _) : ℂ) (entry _ _ _)]
  exact integral_series
    (transform_integrable R _ _ (sample_cont y) _ _ _)
    (fun i j ↦ transform_integrable R _ _ (sample_cont (diffOp X (base K n j) y)) _ _ _)

end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- PencilTwistedEuler
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open MvPolynomial Module Finset 
namespace Sand
variable {J : Type u} [Fintype J] {K : Type v} [Field K] {m : ℕ} (x : K) (hm : Fintype.card J = m)
    (h₂ : 2 ≤ m) (hx : x^m ≠ 1)
set_option maxHeartbeats 640000

variable [NeZero m] [CharZero K] {P Q : MvPolynomial J K} {d q : ℕ}

theorem homogeneous_deriv (i : J) (h : P.IsHomogeneous d) :
    (pderiv i P).IsHomogeneous (d-1) := by
  rw [P.as_sum,map_sum]
  refine IsHomogeneous.sum _ _ _ fun a ha ↦ ?_
  have he : a.degree = d := of_not_not fun hn ↦ mem_support_iff.mp ha (h.coeff_eq_zero hn)
  rw [pderiv_monomial]
  by_cases hi : a i = 0
  · rw [hi,Nat.cast_zero,mul_zero,map_zero]
    exact isHomogeneous_zero _ _ _
  have h₁ : Finsupp.single i 1 ≤ a := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  have h' := congrArg Finsupp.degree (tsub_add_cancel_of_le h₁)
  rw [Finsupp.degree_add,Finsupp.degree_single,he] at h'
  exact isHomogeneous_monomial _ (by omega)

theorem homogeneous_euler (h : P.IsHomogeneous d) :
    ∑ i : J, X i * pderiv i P = (d:K) • P := by
  conv_rhs => rw [P.as_sum,Finset.smul_sum]
  conv_lhs => enter [2,i];rw [P.as_sum,map_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have he : a.degree = d := of_not_not fun hn ↦ mem_support_iff.mp ha (h.coeff_eq_zero hn)
  simp only [X_mul_pderiv_monomial,← Finset.sum_smul]
  have hs : (∑ i, a i) = d :=
    (Finsupp.sum_fintype a (fun _ i ↦ i) (fun _ ↦ rfl)).symm.trans he
  rw [hs,Nat.cast_smul_eq_nsmul]

include hm in
theorem homogeneous_dwork : (dwork J m x).IsHomogeneous m := by
  apply IsHomogeneous.sub
  · refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    simpa only [one_mul] using (isHomogeneous_X K i).pow m
  apply IsHomogeneous.C_mul
  simpa only [Finset.sum_const,card_univ,hm,smul_eq_mul,mul_one] using
    IsHomogeneous.prod (univ : Finset J) (fun j ↦ X j : J → MvPolynomial J K)
      (fun _ ↦ 1) (fun i _ ↦ isHomogeneous_X K i)

include hm h₂ in
theorem dwork_ne : dwork J m x ≠ 0 := by
  obtain ⟨i,j,hij⟩ := Fintype.exists_pair_of_one_lt_card (α:=J) (by omega)
  let y : J → K := Pi.single i 1
  have h : (∏ k, y k) = 0 := Finset.prod_eq_zero (mem_univ j) (Pi.single_eq_of_ne (Ne.symm hij) _)
  have h' : ∑ k, y k^m = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [y]
    · exact fun k _ hi ↦ by rw [show y k = 0 from Pi.single_eq_of_ne hi _,zero_pow (NeZero.ne m)]
    exact fun hi ↦ (hi (mem_univ _)).elim
  intro e
  have he := congrArg (MvPolynomial.eval y) e
  rw [dwork,map_sub,map_mul,map_prod,map_sum,map_zero] at he
  simp only [map_pow,eval_X,h,h',mul_zero,sub_zero] at he
  exact one_ne_zero he

include hm in
theorem euler_class (hp : P.IsHomogeneous (q*m)) :
    toTwist m x (dwork J m x * P) = ((q+1:ℕ):K) • toTwist m x P := by
  have he := congrArg (fun Q ↦ toTwist m x (Q * P)) (homogeneous_euler (homogeneous_dwork x hm))
  have hs : (∑ i, X i * pderiv i (dwork J m x)) * P =
      ∑ i, pderiv i (dwork J m x) * (X i * P) := by
    rw [Finset.sum_mul];exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [hs,map_sum,integration_by_parts,pderiv_mul,pderiv_X_self,one_mul,map_add,
    Finset.sum_add_distrib,sum_const,card_univ,hm,smul_mul_assoc,map_smul] at he
  rw [← map_sum,homogeneous_euler hp,map_smul] at he
  have hn : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  apply smul_right_injective _ hn
  dsimp only
  rw [← he,← Nat.cast_smul_eq_nsmul K,← add_smul,smul_smul]
  congr 1
  push_cast
  ring

abbrev fraction (J : Type u) (K : Type v) [Field K] := FractionRing (MvPolynomial J K)
abbrev injection : MvPolynomial J K →ₐ[K] fraction J K :=
  IsScalarTower.toAlgHom K _ _

theorem injective : Injective (injection (J:=J) (K:=K)) :=
  IsFractionRing.injective _ _

def poleNumerator (m q : ℕ) (x : K) :
    MvPolynomial J K →ₗ[K] fraction J K :=
  (injection (dwork J m x)^(q+1))⁻¹ • injection.toLinearMap

theorem poleNumerator_apply (q : ℕ) :
    poleNumerator m q x P = injection P / (injection (dwork J m x)^(q+1)) := by
  rw [div_eq_inv_mul]
  rfl

def poleCoefficient (m q : ℕ) (x : K) : MvPolynomial J K →ₗ[K] twisted J m x :=
  ((q.factorial:K)⁻¹) • toTwist m x

include hm h₂ in
theorem poleNumerator_raise (P : MvPolynomial J K) :
    poleNumerator m (q+1) x (dwork J m x * P) = poleNumerator m q x P := by
  have h : injection (dwork J m x) ≠ 0 :=
    fun e ↦ dwork_ne x hm h₂ (injective (e.trans (map_zero _).symm))
  rw [poleNumerator_apply,poleNumerator_apply,map_mul,pow_succ' _ (q+1),
    mul_div_mul_left _ _ h]

include hm in
theorem poleCoefficient_raise (hp : P.IsHomogeneous (q*m)) :
    poleCoefficient m (q+1) x (dwork J m x * P) = poleCoefficient m q x P := by
  have h : (↑(q+1):K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [poleCoefficient,poleCoefficient,LinearMap.smul_apply,LinearMap.smul_apply,
    euler_class x hm hp,Nat.factorial_succ,Nat.cast_mul,mul_inv_rev,
    mul_smul,inv_smul_smul₀ h]

include hm h₂ in
theorem raise_by (hp : P.IsHomogeneous (q*m)) (n : ℕ) :
    ∃ Q : MvPolynomial J K, Q.IsHomogeneous ((q+n)*m) ∧
      poleNumerator m (q+n) x Q = poleNumerator m q x P ∧
      poleCoefficient m (q+n) x Q = poleCoefficient m q x P := by
  induction n with
  | zero => exact ⟨P,hp,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨Q,hQ,h₁,h₂'⟩ := ih
    refine ⟨dwork J m x * Q,?_,(poleNumerator_raise x hm h₂ Q).trans h₁,
      (poleCoefficient_raise x hm hQ).trans h₂'⟩
    rw [← Nat.add_assoc,Nat.succ_mul,add_comm _ m]
    exact (homogeneous_dwork x hm).mul hQ

def records (J : Type u) [Fintype J] (m : ℕ) (x : K) :
    Set (fraction J K × twisted J m x) :=
  {v | ∃ (q : ℕ) (P : MvPolynomial J K), P.IsHomogeneous (q*m) ∧
    poleNumerator m q x P = v.1 ∧ poleCoefficient m q x P = v.2}

def graph (x : K) (hm : Fintype.card J = m) (h₂ : 2 ≤ m) :
    Submodule K (fraction J K × twisted J m x) where
  carrier := records J m x
  zero_mem' := ⟨0,0,isHomogeneous_zero _ _ _,map_zero _,map_zero _⟩
  add_mem' := by
    rintro u v ⟨q,P,hP,hp,hp'⟩ ⟨r,Q,hQ,hq,hq'⟩
    obtain ⟨P',hP',a,b⟩ := raise_by x hm h₂ hP r
    obtain ⟨Q',hQ',c,d⟩ := raise_by x hm h₂ hQ q
    rw [add_comm r q] at hQ' c d
    refine ⟨q+r,P'+Q',hP'.add hQ',?_,?_⟩
    · rw [map_add,a,c,hp,hq];rfl
    rw [map_add,b,d,hp',hq'];rfl
  smul_mem' := by
    rintro a y ⟨q,P,hP,hp,hp'⟩
    refine ⟨q,a • P,?_,?_,?_⟩
    · rw [← C_mul']
      exact hP.C_mul _
    · rw [map_smul,hp];rfl
    rw [map_smul,hp'];rfl

theorem graph_kernel {u : twisted J m x} (h : (0,u) ∈ graph x hm h₂) : u = 0 := by
  obtain ⟨q,P,hP,hp,hu⟩ := h
  change poleNumerator _ _ _ P = 0 at hp
  change poleCoefficient _ _ _ P = u at hu
  have hn : injection (dwork J m x) ≠ 0 :=
    fun e ↦ dwork_ne x hm h₂ (injective (e.trans (map_zero _).symm))
  rw [poleNumerator_apply,div_eq_zero_iff] at hp
  have he : P = 0 := injective ((hp.resolve_right (pow_ne_zero _ hn)).trans (map_zero _).symm)
  rw [← hu,he,map_zero]

end Sand
end BUFM.PoleProof
end



end
