import CoreBatch16153
import CoreBatch16125


-- RedIAPure
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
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


namespace LocalArch
open BUFM.Jacquet.Whittaker.AtInfinity
open TopologicalSpace
set_option linter.unusedSectionVars false

open ArchAtPlace
variable {S T : Set (InfinitePlace K)} {v w : InfinitePlace K}
    {x y : Factor K n}
variable {X : IntegralSpace K n}
open BUFM.Jacquet.Whittaker

open SmoothTest
variable {ω : Idelic K →* ℂˣ}
variable {M : Submodule Coefficient.{u} X.V}

abbrev factorOps (X : IntegralSpace K n) (v : InfinitePlace K) := operators X {v}

theorem factors_joint (h : Central X.V ω)
    (hf : Preserved X.minimal.space.action M)
    (hv : ∀ v : InfinitePlace K, Keeps (factorOps X v) M) :
    M = ⊥ ∨ M = ⊤ := by
  apply X.minimal.joint M hf (all_rotations fun v k hk ↦ hv v _ (op_rotation hk))
  rintro _ ⟨r,rfl⟩
  exact all_directions h (fun v a ha ↦ hv v _ (op_direction ha)) r

theorem single_joint (h : Central X.V ω) (ha : Admissibility X.minimal)
    (v : InfinitePlace K) : AtInfinity.Joint (factorOps X v) := by
  intro N hn hc
  refine factors_joint h (fun g ↦ hc _ (op_finite ha g)) (fun w ↦ ?_)
  by_cases hw : w = v
  · exact hw.symm ▸ hn
  exact fun f hf ↦ hc _ (op_commutes (Set.disjoint_singleton.mpr hw) _ hf)

theorem single_copy (h : Central X.V ω) (ha : Admissibility X.minimal)
    (v : InfinitePlace K) : ∃ D, AtInfinity.Simple (factorOps X v) D :=
  exists_simple ha (slotK {v}) (slotK_continuous _) (op_finite ha)
    (single_joint h ha v) (op_splits X _)

def pureVectors (X : IntegralSpace K n) : Set X.V := {z | ∀ v, Line (factorOps X v) z}

theorem span_pure (h : Central X.V ω) (ha : Admissibility X.minimal) :
    Submodule.span Coefficient.{u} (pureVectors X) = ⊤ := by
  let P := Submodule.span Coefficient.{u} (pureVectors X)
  have he (f : Op X) (hf : ∀ z ∈ pureVectors X, f z ∈ pureVectors X) : ∀ z ∈ P, f z ∈ P := by
    have hh : P ≤ P.comap f := Submodule.span_le.mpr fun z hz ↦ Submodule.subset_span (hf z hz)
    exact fun _ hz ↦ hh hz
  have hf : Preserved X.minimal.space.action P := by
    intro g
    exact he _ fun z hz v ↦ (hz v).apply (op_finite ha g)
  have hv (v : InfinitePlace K) : Keeps (factorOps X v) P := by
    intro f hfv
    apply he
    intro z hz w
    by_cases e : v = w
    · subst w
      rcases hz v with rfl|⟨D,hD,hd⟩
      · exact Or.inl (f.map_zero)
      exact Or.inr ⟨D,hD,hD.2.1 _ hfv _ hd⟩
    exact (hz w).apply (op_commutes (Set.disjoint_singleton.mpr e) _ hfv)
  rcases factors_joint h hf hv with h₀|ht
  · obtain ⟨z,hz,hz₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot X.minimal.nonzero
    obtain ⟨y,hy,hl⟩ := choose_many (single_joint h ha) (single_copy h ha)
      (fun i j e ↦ op_commutes (Set.disjoint_singleton.mpr e)) Finset.univ
      (x:=⟨z,hz⟩) (fun hh ↦ hz₀ (congrArg Subtype.val hh))
    have hy' : y ∈ P := Submodule.subset_span (show y ∈ pureVectors X from
      fun v ↦ hl v (Finset.mem_univ _))
    rw [h₀,Submodule.mem_bot] at hy'
    exact (hy hy').elim
  exact ht

theorem detect_pure (h : Central X.V ω) (ha : Admissibility X.minimal)
    (f : Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}) (hf : f ≠ 0) :
    ∃ z ∈ pureVectors X, ∃ d, f d z ≠ 0 := by
  by_contra! hn
  apply hf
  funext d
  apply LinearMap.ext
  intro z
  have hs : ⊤ ≤ LinearMap.ker (f d) := by
    rw [← span_pure h ha]
    exact Submodule.span_le.mpr fun y hy ↦ hn y hy d
  exact hs Submodule.mem_top

end LocalArch
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIASmooth
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

def modelSpace (W : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}) :
    Submodule ℝ (Adelic.Factor K n → ℂ) where
  carrier := {f | ∃ x : X.V, (fun g ↦ (W g x).down) = f}
  zero_mem' := ⟨0,funext fun g ↦ by rw [map_zero];rfl⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,funext fun g ↦ by rw [map_add];rfl⟩
  smul_mem' := by
    rintro c _ ⟨x,rfl⟩
    refine ⟨complexLift.{u} (c : ℂ) • x,funext fun g ↦ ?_⟩
    rw [map_smul,Pi.smul_apply,Complex.real_smul]
    rfl

theorem model_directions (hW : BoundedModel X η₀ S W) (v : Tangent K n) :
    ((placesModel K).model _).Direction (modelSpace W) ((placesModel K).project _ v) := by
  haveI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,X.positive⟩⟩⟩
  have hc : ∀ f ∈ modelSpace W, Continuous f := by
    rintro _ ⟨x,rfl⟩
    exact hW.continuous x
  have hg (p : ℝ → Adelic.Factor K n) (w : Tangent K n) (hp : (placesModel K).Axis p w)
      (ha : Acts (modelSpace W) p) : ((placesModel K).model _).Direction (modelSpace W) w :=
    Coordinates.Direction.flow hc ha hp.start hp.add hp.continuous
      (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun s ↦ hp.smooth i j s)
      ((placesModel K).axis_velocity hp)
  apply (placesModel K).all_by_axes
  · intro b
    rw [show b.smulRight (0 : Tangent K n) = 0 from by ext; simp]
    exact Coordinates.Attains.zero
  · exact fun _ _ a b ↦ a.sum b
  · intro p w hp hs
    have h : SmoothEntry p := fun s i j ↦ (hp.smooth i j s).differentiable (by simp) 0
    have hi : SmoothEntry (fun t ↦ (p t)⁻¹) := by
      intro s i j
      simp only [hp.inverse]
      exact ((hp.smooth i j s).differentiable (by simp)).comp differentiable_neg _
    let r : Arc K n := ⟨p,hp.start,hs,h,hi⟩
    apply hg _ _ hp
    rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨X.minimal.direction r x,rfl⟩,fun g ↦ hW.derivative r hp.add g x⟩
  intro p w hp hz
  apply hg _ _ hp
  by_cases ht : ∃ f ∈ modelSpace W, ∃ g, f g ≠ 0
  · obtain ⟨x,hx,g,hg'⟩ := ht
    let χ : ℝ → ℂ := fun t ↦ x (g * p t) / x g
    have he : ∀ f ∈ modelSpace W, ∀ a t, f (a * p t) = χ t * f a := by
      rintro _ ⟨y,rfl⟩ a t
      obtain ⟨u,hu⟩ := hz t
      obtain ⟨z,rfl⟩ := hx
      change p t = Adelic.scalar n u at hu
      dsimp only [χ]
      rw [hu,hW.central,hW.central,mul_div_cancel_right₀ _ hg']
    apply acts_of_character _ _ (χ:=χ) _ _ _ he
    · rintro _ ⟨y,rfl⟩ c
      exact ⟨complexLift.{u} c • y,funext fun d ↦ by rw [map_smul];rfl⟩
    · exact ((hc x hx).comp (continuous_const.mul hp.continuous)).div_const _
    · simp [χ,hp.start,hg']
    intro s t
    change x (g * p (s+t)) / x g = _
    rw [hp.add,← mul_assoc,he x hx _ t,he x hx g s,← mul_assoc,mul_div_cancel_right₀ _ hg',mul_comm]
  intro f hf
  have hf' : f = 0 := funext fun g ↦ Classical.byContradiction fun hh ↦ ht ⟨f,hf,g,hh⟩
  subst f
  exact ⟨0,(modelSpace W).zero_mem,fun _ ↦ hasDerivAt_const _ _⟩

theorem smooth_model (hW : BoundedModel X η₀ S W)
    (x : X.V) (m : ℕ) (p : (Fin m → ℝ) → Adelic.Factor K n)
    (hp : ∀ i j s, ContDiff ℝ ∞ (fun t ↦ ((p t).val i j).val s))
    (hi : ∀ i j s, ContDiff ℝ ∞ (fun t ↦ (((p t)⁻¹).val i j).val s)) :
    ContDiff ℝ ∞ (fun t ↦ (W (p t) x).down) :=
  Coordinates.smooth (c:=p) (placesModel K).project_project (placesModel K).project_read
    (model_directions hW)
    (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun s ↦ hp i j s)
    (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun s ↦ hi i j s)
    (fun g ↦ (W g x).down) ⟨x,rfl⟩

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIAPlace
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

/-- The single real or complex general linear group indexed by v, realized by
extending matrices by identity at every other archimedean place. -/
def atGroup (v : InfinitePlace K) (n : ℕ) : Subgroup (Adelic.Factor K n) where
  carrier := {g | On {v} g}
  one_mem' := map_one (slot {v})
  mul_mem' := by
    intro a b ha hb
    exact (map_mul _ a b).trans (congrArg₂ (·*·) (show slot {v} a = a from ha)
      (show slot {v} b = b from hb))
  inv_mem' := by
    intro a ha
    exact (map_inv _ a).trans (congrArg Inv.inv (show slot {v} a = a from ha))

def atCompact (v : InfinitePlace K) (n : ℕ) : Subgroup (Adelic.unitary K n) :=
  (atGroup v n).comap (Adelic.unitary K n).subtype

def atCenter (v : InfinitePlace K) (n : ℕ) : Subgroup ((realRing K)ˣ) :=
  (atGroup v n).comap (Adelic.scalar n)

abbrev atFlow (v : InfinitePlace K) (n : ℕ) := {r : Flow K n // r.support {v}}

def atUpper (b : atGroup v n) := UnitUpper b.val

def atWhittaker (b : atGroup v n) := (traceCharacter K).ρ (simpleSum b.val)

variable {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]

structure LocalModule (v : InfinitePlace K) (n : ℕ) (V : Type u) [AddCommGroup V]
    [Module Coefficient.{u} V] where
  compact : atCompact v n →* Module.End Coefficient.{u} V
  infinitesimal : atFlow v n → Module.End Coefficient.{u} V
  finite : ∀ x, ∃ E : Submodule Coefficient.{u} V, FiniteDimensional Coefficient.{u} E ∧
    ∀ k, compact k x ∈ E
  simple : ∀ E : Submodule Coefficient.{u} V, Preserved compact E →
    (∀ r, ∀ x ∈ E, infinitesimal r x ∈ E) → E = ⊥ ∨ E = ⊤

/-- A bounded smooth realization on one Archimedean GL. The center is
specified separately, so the derived operators only need determinant-one
one-parameter subgroups. -/
structure LocalModel (D : LocalModule v n V) (θ : atCenter v n →* ℂˣ)
    (f : atGroup v n → V →ₗ[Coefficient.{u}] Coefficient.{u}) : Prop where
  continuous : ∀ x, Continuous (fun g ↦ (f g x).down)
  smooth : ∀ x (m : ℕ) (p : (Fin m → ℝ) → atGroup v n),
    (∀ i j s, ContDiff ℝ ∞ (fun t ↦ ((p t).val.val i j).val s)) →
    (∀ i j s, ContDiff ℝ ∞ (fun t ↦ (((p t).val)⁻¹.val i j).val s)) →
    ContDiff ℝ ∞ (fun t ↦ (f (p t) x).down)
  bounded : ∀ x, ∃ B : ℝ, ∀ g, ‖(f g x).down‖ ≤ B
  unipotent : ∀ b : atGroup v n, atUpper b → ∀ g x,
    (f (b*g) x).down = atWhittaker b * (f g x).down
  central : ∀ (a : atCenter v n) g x,
    (f (g * ⟨Adelic.scalar n a.val,a.prop⟩) x).down = (θ a).val * (f g x).down
  compact : ∀ k g x, f g (D.compact k x) = f (g * ⟨k.val.val,k.prop⟩) x
  derivative : ∀ r g x, HasDerivAt
    (fun t ↦ (f (g * ⟨r.val.path t,r.prop t⟩) x).down) (f g (D.infinitesimal r x)).down 0

/-- Local uniqueness of smooth moderate-growth Whittaker realizations, only
in the bounded case. Neither automorphic representations, Galois groups,
global periods, nor Hecke operators enter the quantifiers. -/
def SinglePlaceUniqueness.{a} : Prop :=
  ∀ {F : Type a} [Field F] [NumberField F] (v : InfinitePlace F) {m : ℕ}, 1 < m →
    ∀ {V : Type a} [AddCommGroup V] [Module Coefficient.{a} V]
      (D : LocalModule v m V) (θ : atCenter v m →* ℂˣ), (∀ a, ‖(θ a).val‖ = 1) →
    ∀ W T : atGroup v m → V →ₗ[Coefficient.{a}] Coefficient.{a},
      LocalModel D θ W → LocalModel D θ T → T ≠ 0 →
      ∃ c : Coefficient.{a}, W = c • T

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIARestriction
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

variable {D : Submodule Coefficient.{u} X.V}

def centerCharacter (v : InfinitePlace K) (n : ℕ) (η₀ : Idelic K →* ℂˣ) :
    atCenter v n →* ℂˣ where
  toFun a := η₀ (1,coordinates a.val)
  map_one' := by
    rw [Subgroup.coe_one,map_one]
    exact η₀.map_one
  map_mul' a b := by
    rw [Subgroup.coe_mul,map_mul,← map_mul η₀,Prod.mk_mul_mk,one_mul]

def localKAction (hD : AtInfinity.Simple (factorOps X v) D) :
    atCompact v n →* Module.End Coefficient.{u} D :=
  part (r:=X.minimal.rotate.comp (atCompact v n).subtype)
    (fun k ↦ hD.2.1 _ (op_rotation (k:=k.val) k.prop))

def localInfinitesimal (hD : AtInfinity.Simple (factorOps X v) D) (r : atFlow v n) :
    Module.End Coefficient.{u} D :=
  (X.minimal.direction r.val.toArc).restrict (hD.2.1 _ (op_direction r.prop))

def localModule (ha : Admissibility X.minimal) (hD : AtInfinity.Simple (factorOps X v) D) :
    LocalModule v n D where
  compact := localKAction hD
  infinitesimal := localInfinitesimal hD
  finite := by
    intro x
    let H := translates X.minimal.rotate (Submodule.span Coefficient.{u} {x.val})
    haveI : FiniteDimensional Coefficient.{u} H := ha.finite x.val
    have hx : x.val ∈ H := le_translates _ _ (Submodule.subset_span (Set.mem_singleton _))
    let E := H.comap D.subtype
    let f : E →ₗ[Coefficient.{u}] H :=
      (D.subtype.comp E.subtype).codRestrict H fun y ↦ y.prop
    have hf : Function.Injective f := fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun y : H ↦ y.val) h))
    exact ⟨E,FiniteDimensional.of_injective (V₂:=H) f hf,
      fun k ↦ translates_preserved _ _ k.val x.val hx⟩
  simple := by
    intro E hk hr
    have he : Keeps (factorOps X v) (E.map D.subtype) := by
      apply keeps_of_gens
      · rintro k h _ ⟨x,hx,rfl⟩
        exact ⟨_,hk ⟨k,h⟩ x hx,rfl⟩
      rintro r h _ ⟨x,hx,rfl⟩
      exact ⟨_,hr ⟨r,h⟩ x hx,rfl⟩
    rcases hD.2.2 _ (Submodule.map_subtype_le ..) he with h0 | h
    · left
      exact Submodule.map_injective_of_injective D.injective_subtype (by rw [h0,Submodule.map_bot])
    right
    exact Submodule.map_injective_of_injective D.injective_subtype
      (by rw [h,Submodule.map_top,Submodule.range_subtype])

theorem mul_smooth {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {p q : U → Adelic.Factor K n}
    (hp : ∀ i j s, ContDiff ℝ ∞ (fun t ↦ ((p t).val i j).val s))
    (hq : ∀ i j s, ContDiff ℝ ∞ (fun t ↦ ((q t).val i j).val s)) :
    ∀ i j s, ContDiff ℝ ∞ (fun t ↦ ((p t * q t).val i j).val s) := by
  intro i j s
  change ContDiff ℝ ∞ (fun t ↦ evalAt s ((p t * q t).val i j))
  simp only [Units.val_mul,Matrix.mul_apply,map_sum,map_mul]
  exact ContDiff.sum (fun k _ ↦ (hp _ _ _).mul (hq _ _ _))

def slice (v : InfinitePlace K)
    (W : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u})
    (D : Submodule Coefficient.{u} X.V) (a : Adelic.Factor K n) :
    atGroup v n → D →ₗ[Coefficient.{u}] Coefficient.{u} :=
  fun g ↦ (W (a * g.val)).comp D.subtype

theorem local_model (ha : Admissibility X.minimal) (hD : AtInfinity.Simple (factorOps X v) D)
    (hW : BoundedModel X η₀ S W) {a : Adelic.Factor K n} (h : On {v}ᶜ a) :
    LocalModel (localModule ha hD) (centerCharacter v n η₀) (slice v W D a) where
  continuous x := (hW.continuous x.val).comp (continuous_const.mul continuous_subtype_val)
  smooth := by
    intro x m p hp hi
    apply smooth_model hW x.val m (fun t ↦ a*(p t).val)
    · exact mul_smooth (p:=fun _ ↦ a) (q:=fun t ↦ (p t).val) (fun _ _ _ ↦ contDiff_const) hp
    simp only [_root_.mul_inv_rev]
    exact mul_smooth (p:=fun t ↦ ((p t).val)⁻¹) (q:=fun _ ↦ a⁻¹) hi (fun _ _ _ ↦ contDiff_const)
  bounded := by
    intro x
    obtain ⟨B,hB⟩ := hW.bounded x.val
    exact ⟨B,fun g ↦ hB _⟩
  unipotent := by
    intro b hb g x
    change (W (a*(b.val * g.val)) x.val).down = atWhittaker b * (W (a*g.val) x.val).down
    rw [← mul_assoc,On.commute disjoint_compl_left h (show On {v} b.val from b.prop),mul_assoc]
    exact hW.unipotent _ hb _ _
  central := by
    intro c g x
    change (W (a*(g.val*Adelic.scalar n c.val)) x.val).down = _
    rw [← mul_assoc]
    exact hW.central _ _ _
  compact := by
    intro k g x
    change W (a*g.val) (X.minimal.rotate k.val x.val) = W (a*(g.val*k.val.val)) x.val
    rw [hW.compact,mul_assoc]
  derivative := by
    intro r g x
    change HasDerivAt (fun t ↦ (W (a*(g.val*r.val.path t)) x.val).down) _ 0
    simp_rw [← mul_assoc]
    exact hW.derivative _ r.val.add (a*g.val) x.val

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIBAdmissible
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 350000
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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

variable {D : Submodule Coefficient.{u} X.V}

variable {d : Adelic.Factor K n} {x : X.V}

variable {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]

def LocalModule.Admissible (B : LocalModule v n V) : Prop :=
  ∀ E : Submodule Coefficient.{u} V, ∀ hE : SimplePart B.compact E,
  FiniteDimensional Coefficient.{u} E → finiteMultiplicity hE.2.1 ⊤

theorem admissible_restriction (ha : Admissibility X.minimal)
    (hD : AtInfinity.Simple (factorOps X v) D) :
    (localModule ha hD).Admissible := by
  haveI : IsAlgClosed Coefficient.{u} := LocalWD.copyClosed
  haveI := compact_unitary K n
  have hb : Bounded X.minimal.rotate := bounded_motions ha (MonoidHom.id _) continuous_id
  have hc : ∀ x : X.V, Controlled (factorOps X v) X.minimal.rotate x :=
    control_all hb ha.finite (fun E h hf ↦ detected ha h hf (op_finite ha))
  let r := X.minimal.rotate.comp (slotK {v})
  have hp (k : Adelic.unitary K n) : ∃ g : atCompact v n,
      ∀ y : D, r k (D.subtype y) = D.subtype (localKAction hD g y) :=
    ⟨⟨slotK {v} k,slot_on _ k.val⟩,fun _ ↦ rfl⟩
  have hu (g : atCompact v n) : ∃ b ∈ factorOps X v,
      ∀ y : D, b (D.subtype y) = D.subtype (localKAction hD g y) :=
    ⟨_,op_rotation (k:=g.val) g.prop,fun _ ↦ rfl⟩
  have hb' : Bounded r := bounded_motions ha (slotK {v}) (slotK_continuous _)
  exact local_finiteMultiplicity (V:=X.V) (D:=D) (W:=D) (J:=atCompact v n)
    (A:=factorOps X v) (c:=X.minimal.rotate) (r:=r) hD hc hb' (op_splits X {v})
    D.subtype D.injective_subtype (fun w ↦ w.prop) (localKAction hD) hp hu

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker.admissible_restriction


end


-- RedICGroup
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

variable {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
    {B : LocalModule v n V} {θ : atCenter v n →* ℂˣ}
    {P Q : atGroup v n → V →ₗ[Coefficient.{u}] Coefficient.{u}}

def includeCompact (v : InfinitePlace K) (n : ℕ) : atCompact v n →* atGroup v n where
  toFun k := ⟨k.val.val,k.prop⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem includeContinuous (v : InfinitePlace K) (n : ℕ) :
    Continuous (includeCompact v n) :=
  (show Continuous (fun k : atCompact v n ↦ k.val.val) from
    continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun k ↦ k.prop)

theorem compactAt (v : InfinitePlace K) (n : ℕ) : CompactSpace (atCompact v n) := by
  haveI := compact_unitary K n
  let f : Adelic.unitary K n → atCompact v n := fun k ↦ ⟨slotK {v} k,slot_on _ k.val⟩
  have hf : Continuous f := continuous_induced_rng.mpr (slotK_continuous _)
  have hs : Function.Surjective f := fun k ↦ ⟨k.val,Subtype.ext (Subtype.ext k.prop)⟩
  have h := isCompact_range hf
  rw [hs.range_eq] at h
  exact ⟨h⟩

def pathAt (r : atFlow v n) (t : ℝ) : atGroup v n := ⟨r.val.path t,r.prop t⟩
def centerAt (z : atCenter v n) : atGroup v n := ⟨Adelic.scalar n z.val,z.prop⟩

theorem path_add (r : atFlow v n) (s t : ℝ) :
    pathAt r (s+t) = pathAt r s * pathAt r t := Subtype.ext (r.val.add s t)

@[simp] theorem path_zero (r : atFlow v n) : pathAt r 0 = 1 := Subtype.ext r.val.start

theorem local_trajectory (h : LocalModel B θ P) (r : atFlow v n) (x : V)
    (b : atGroup v n) (s : ℝ) :
    HasDerivAt (fun t ↦ (P (b*pathAt r t) x).down)
      (P (b*pathAt r s) (B.infinitesimal r x)).down s := by
  have hd : HasDerivAt (fun t ↦ (P (b*pathAt r s*pathAt r t) x).down)
      (P (b*pathAt r s) (B.infinitesimal r x)).down (s-s) := by
    rw [sub_self]
    exact h.derivative r _ _
  apply (hd.comp_sub_const s s).congr_of_eventuallyEq
  filter_upwards with t
  rw [mul_assoc,← path_add,add_sub_cancel]

def pairMap (hP : LocalModel B θ P) (hQ : LocalModel B θ Q) :
    V →ₗ[Coefficient.{u}] Analytic.BSpace (atGroup v n) where
  toFun x := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun g ↦ ((P g x).down,(Q g x).down))
    ((hP.continuous x).prodMk (hQ.continuous x))
    (max (hP.bounded x).choose (hQ.bounded x).choose)
    (fun g ↦ max_le_max ((hP.bounded x).choose_spec g) ((hQ.bounded x).choose_spec g))
  map_add' x y := by
    apply BoundedContinuousFunction.ext
    intro g
    change ((P g (x+y)).down,(Q g (x+y)).down) = _
    rw [map_add,map_add]
    rfl
  map_smul' c x := by
    apply BoundedContinuousFunction.ext
    intro g
    change ((P g (c • x)).down,(Q g (c • x)).down) = _
    rw [map_smul,map_smul]
    rfl

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedICJet
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

variable {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
    {B : LocalModule v n V} {θ : atCenter v n →* ℂˣ}
    {P Q : atGroup v n → V →ₗ[Coefficient.{u}] Coefficient.{u}}

abbrev LocalPairSpace (v : InfinitePlace K) (n : ℕ) := Analytic.BSpace (atGroup v n)
variable {i : V →ₗ[Coefficient.{u}] LocalPairSpace v n}

/-- Smooth functions with bounded right derivatives. This condition
does not involve an upper triangular subgroup or a Whittaker character. -/
structure SmoothPair (B : LocalModule v n V) (θ : atCenter v n →* ℂˣ)
    (i : V →ₗ[Coefficient.{u}] LocalPairSpace v n) : Prop where
  smooth : ∀ x (m : ℕ) (p : (Fin m → ℝ) → atGroup v n),
    (∀ a b s, ContDiff ℝ ∞ (fun t ↦ ((p t).val.val a b).val s)) →
    (∀ a b s, ContDiff ℝ ∞ (fun t ↦ (((p t).val)⁻¹.val a b).val s)) →
    ContDiff ℝ ∞ (fun t ↦ i x (p t))
  central : ∀ a x, Analytic.shift _ (centerAt a) (i x) = (θ a).val • i x
  compact : ∀ k x, i (B.compact k x) = Analytic.shift _ (includeCompact v n k) (i x)
  infinitesimal : ∀ r x, HasDerivAt (fun t ↦ Analytic.shift _ (pathAt r t) (i x))
    (i (B.infinitesimal r x)) 0

theorem smooth_pair (hP : LocalModel B θ P) (hQ : LocalModel B θ Q) :
    SmoothPair B θ (pairMap hP hQ) where
  smooth x m p h h' := (hP.smooth x m p h h').prodMk (hQ.smooth x m p h h')
  central a x := by
    apply BoundedContinuousFunction.ext
    intro g
    exact Prod.ext (hP.central a _ _) (hQ.central a _ _)
  compact k x := by
    apply BoundedContinuousFunction.ext
    intro g
    exact Prod.ext (congrArg ULift.down (hP.compact k _ _))
      (congrArg ULift.down (hQ.compact k _ _))
  infinitesimal r x := by
    let F := pairMap hP hQ
    let y := B.infinitesimal r x
    let z := B.infinitesimal r y
    refine Analytic.norm_derivative (norm_nonneg (F z)) ?_
    intro g
    refine ⟨fun t ↦ F y (g * pathAt r t),fun t ↦ F z (g * pathAt r t),?_,?_,?_,?_⟩
    · change F y (g * pathAt r 0) = F y g
      rw [path_zero,mul_one]
    · exact fun t ↦ (local_trajectory hP r x g t).prodMk (local_trajectory hQ r x g t)
    · exact fun t ↦ (local_trajectory hP r y g t).prodMk (local_trajectory hQ r y g t)
    exact fun t ↦ (F z).norm_coe_le_norm _

theorem SmoothPair.inj (hi : SmoothPair B θ i) (hne : ∃ x g, (i x g).2 ≠ 0) :
    Function.Injective i := by
  let N := LinearMap.ker i
  have hk : Preserved B.compact N := by
    intro k x hx
    rw [LinearMap.mem_ker,hi.compact,show i x = 0 from hx,map_zero]
  have hd (r : atFlow v n) : ∀ x ∈ N, B.infinitesimal r x ∈ N := by
    intro x hx
    have h := hi.infinitesimal r x
    simp only [show i x = 0 from hx,map_zero] at h
    exact h.unique (hasDerivAt_const _ _)
  have hn : N ≠ ⊤ := by
    intro e
    obtain ⟨x,g,h⟩ := hne
    have hh : x ∈ N := by rw [e]; exact Submodule.mem_top
    rw [show i x = 0 from hh] at h
    exact h rfl
  exact LinearMap.ker_eq_bot.mp ((B.simple N hk hd).resolve_right hn)

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIAInsert
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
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


namespace LocalArch
open BUFM.Jacquet.Whittaker.AtInfinity
open TopologicalSpace
set_option linter.unusedSectionVars false

open ArchAtPlace
variable {S T : Set (InfinitePlace K)} {v w : InfinitePlace K}
    {x y : Factor K n}
variable {X : IntegralSpace K n}
open BUFM.Jacquet.Whittaker

open SmoothTest
variable {ω : Idelic K →* ℂˣ}

theorem slots_induction (d : Factor K n) (P : Factor K n → Prop) (h : P d)
    (hs : ∀ (v : InfinitePlace K) (a : Factor K n), On {v}ᶜ a → P (a * slot {v} d) →
      ∀ g, On {v} g → P (a*g)) : ∀ x, P x := by
  intro x
  let y (S : Set (InfinitePlace K)) := slot S x * slot Sᶜ d
  have he (s : Finset (InfinitePlace K)) : P (y s) := by
    induction s using Finset.induction_on with
    | empty => simpa [y] using h
    | @insert v s hv ih =>
      let a := slot {v}ᶜ (y s)
      have h₀ : a * slot {v} d = y s := by
        apply same
        intro b
        rw [map_mul,show a = slot {v}ᶜ (y s) from rfl,eval_slot,eval_slot]
        by_cases e : site b = v
        · simp [e,y,eval_slot,hv]
        simp [e]
      have h₁ : a * slot {v} x = y (↑(insert v s)) := by
        apply same
        intro b
        rw [map_mul,show a = slot {v}ᶜ (y s) from rfl,eval_slot,eval_slot]
        by_cases e : site b = v <;> simp [e,y,eval_slot]
      rw [← h₁]
      exact hs v a (slot_on _ _) (h₀.symm ▸ ih) _ (slot_on _ _)
  simpa [y] using he Finset.univ

theorem outside_first (d : Factor K n) (v : InfinitePlace K) :
    slot {v}ᶜ d * slot {v} d = d := by
  rw [slot_commute _ _ disjoint_compl_left,← slot_parts]

end LocalArch
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIAPropagate
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

variable {D : Submodule Coefficient.{u} X.V}

variable {d : Adelic.Factor K n} {x : X.V}

theorem proportional_at (A : SinglePlaceUniqueness.{u}) (hn : 1 < n)
    (hη : ∀ z, ‖(η₀ z).val‖ = 1) (ha : Admissibility X.minimal)
    (hW : BoundedModel X η₀ S W) (hT : BoundedModel X η₀ S T)
    (ht : T d x ≠ 0) (hD : AtInfinity.Simple (factorOps X v) D) (hx : x ∈ D)
    {a : Adelic.Factor K n} (h : On {v}ᶜ a) :
    ∃ c : Coefficient.{u}, ∀ g, On {v} g → W (a*g) x = c * T (slot {v}ᶜ d * g) x := by
  have h0 : slice v T D (slot {v}ᶜ d) ≠ 0 := by
    intro e
    have he := congrArg (fun f : atGroup v n → D →ₗ[Coefficient.{u}] Coefficient.{u} ↦
      f ⟨slot {v} d,slot_on _ _⟩ ⟨x,hx⟩) e
    change T (slot {v}ᶜ d * slot {v} d) x = 0 at he
    rw [outside_first] at he
    exact ht he
  obtain ⟨c,hc⟩ := A v hn (localModule ha hD) (centerCharacter v n η₀)
    (fun b ↦ hη _) _ _ (local_model ha hD hW h) (local_model ha hD hT (slot_on _ d)) h0
  refine ⟨c, fun g hg ↦ ?_⟩
  exact congrArg (fun f : atGroup v n → D →ₗ[Coefficient.{u}] Coefficient.{u} ↦
    f ⟨g,hg⟩ ⟨x,hx⟩) hc

theorem scalar_on_vector (A : SinglePlaceUniqueness.{u}) (hn : 1 < n)
    (hη : ∀ z, ‖(η₀ z).val‖ = 1) (ha : Admissibility X.minimal)
    (hW : BoundedModel X η₀ S W) (hT : BoundedModel X η₀ S T)
    (ht : T d x ≠ 0) (hx : x ∈ pureVectors X) :
    ∃ c : Coefficient.{u}, ∀ b, W b x = c * T b x := by
  let c : Coefficient.{u} := W d x / T d x
  refine ⟨c,slots_induction d (fun b ↦ W b x = c * T b x) (div_mul_cancel₀ _ ht).symm ?_⟩
  intro v a ha' h g hg
  obtain ⟨D,hD,hx'⟩ := (hx v).resolve_left (by intro he;apply ht;rw [he,map_zero])
  obtain ⟨α,hα⟩ := proportional_at A hn hη ha hW hT ht hD hx' ha'
  obtain ⟨β,hβ⟩ := proportional_at A hn hη ha hT hT ht hD hx' ha'
  have e : α = c * β := by
    rw [hα _ (slot_on _ _),hβ _ (slot_on _ _),outside_first,← mul_assoc] at h
    exact mul_right_cancel₀ ht h
  rw [hα _ hg,hβ _ hg,e,mul_assoc]

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIACompare
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

variable {D : Submodule Coefficient.{u} X.V}

variable {d : Adelic.Factor K n} {x : X.V}

def equalSpace (W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u})
    (c : Coefficient.{u}) : Submodule Coefficient.{u} X.V where
  carrier := {y | ∀ a, W a y = c * T a y}
  zero_mem' := fun a ↦ by rw [map_zero,map_zero,mul_zero]
  add_mem' := by
    intro y z hy hz a
    rw [map_add,map_add,hy a,hz a,mul_add]
  smul_mem' := by
    intro t y hy a
    rw [map_smul,map_smul,hy a,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem stable_equal (h : UnitaryCusp X η₀) (hW : BoundedModel X η₀ S W)
    (hT : BoundedModel X η₀ S T) (c : Coefficient.{u}) :
    Stable (arch h.admissible.model) (equalSpace W T c) := by
  have ht : ∀ r : Arc K n, ∀ z ∈ equalSpace W T c,
      X.minimal.direction r z ∈ equalSpace W T c := by
    apply all_directions h.character
    intro v r _ z hz b
    apply ULift.ext
    apply (hW.derivative r.toArc r.add b z).unique
    apply ((hT.derivative r.toArc r.add b z).const_mul c.down).congr_of_eventuallyEq
    filter_upwards with t
    exact congrArg ULift.down (hz _)
  rintro _ (⟨k,rfl⟩ | ⟨r,rfl⟩)
  · intro z hz b
    change W b (X.minimal.rotate k z) = c * T b (X.minimal.rotate k z)
    rw [hW.compact,hT.compact]
    exact hz _
  exact ht r

theorem infinite_of_single (A : SinglePlaceUniqueness.{u}) : InfiniteUniqueness.{u} := by
  intro F _ _ m hn X η hη h S hS W T hW hT ht
  obtain ⟨x,hx,d,hd⟩ := detect_pure h.character h.admissible T ht
  obtain ⟨c,hc⟩ := scalar_on_vector A hn hη h.admissible hW hT hd hx
  have he : S ≤ equalSpace W T c := by
    intro z hz b
    rw [hW.descend b z hz,hT.descend b z hz,mul_zero]
  have hh : equalSpace W T c ≠ S := by
    intro e
    exact hd (hT.descend d x (e ▸ (show x ∈ equalSpace W T c from hc)))
  have hall := (hS.2.2 _ he (stable_equal h hW hT c)).resolve_left hh
  refine ⟨c,?_⟩
  funext b
  apply LinearMap.ext
  intro z
  exact (show z ∈ equalSpace W T c from by rw [hall];exact Submodule.mem_top) b

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker.infinite_of_single


end


-- RedIMultiplicity
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {ω : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


theorem trivial_central_line {e : X.V ≃ₗ[Coefficient.{u}] Y.V} (he : lieIntertwines X Y e)
    (r : Arc K n) (x : X.V) : e (X.minimal.direction r x) = Y.minimal.direction r (e x) := by
  let a : ScalarLine K := ⟨fun _ ↦ 1,continuous_const,rfl,fun _ _ ↦ (one_mul _).symm⟩
  have ha (t : ℝ) : Adelic.scalar n (a.path t) = (1 : Adelic.Factor K n) := map_one _
  have h : firstDerivative a r x.val (X.minimal.direction r x).val := by
    intro d g
    simp_rw [ha, mul_one]
    exact (X.minimal.derive r x).choose_spec d g
  apply Subtype.ext
  refine uniqueDerivative (r:=r) ?_ (Y.minimal.derive r (e x)).choose_spec
  intro d g
  have h' := he a r x _ h d g
  simpa only [ha, mul_one] using h'

theorem scalar_model (U : FiniteUniqueness.{u}) (A : InfiniteUniqueness.{u})
    (hi : ((traceCharacter K).unipotent n).Invariant μ) (hn : 1 < n)
    (hu : ∀ z, ‖(ω z).val‖ = 1) (hx : UnitaryCusp X ω) (hy : UnitaryCusp Y ω)
    {e : X.V ≃ₗ[Coefficient.{u}] Y.V} (he : Commutes X Y e) :
    ∃ c : Coefficient.{u}, transfer μ X Y e = c • archIntegral X μ := by
  have hf := nonzero X hi
  obtain ⟨d,hd⟩ := not_forall.mp (mt funext hf)
  have hs := simple_arch (X:=X.minimal.space) U hn hx.admissible.model
    (integral_test X hi d) hd
  have ht : BoundedModel X ω (kernel (tests X.minimal.space)) (archIntegral X μ) :=
    model hi hx (e:=LinearEquiv.refl _ X.V) (X:=X)
      ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
  exact A hn X ω hu hx _ hs _ _ (model hi hy he) ht hf

theorem scalar_forms (U : FiniteUniqueness.{u}) (A : InfiniteUniqueness.{u})
    (hi : ((traceCharacter K).unipotent n).Invariant μ) (hn : 1 < n)
    (hu : ∀ z, ‖(ω z).val‖ = 1) (hx : UnitaryCusp X ω) (hy : UnitaryCusp Y ω)
    {e : X.V ≃ₗ[Coefficient.{u}] Y.V} (he : Commutes X Y e) :
    ∃ c : Coefficient.{u}, ∀ x : X.V, (e x).val = c • x.val := by
  obtain ⟨c,hc⟩ := scalar_model U A hi hn hu hx hy he
  refine ⟨c,fun x ↦ compare (X:=Y) (Y:=X) hi (e x) x c ?_⟩
  intro g
  rw [← all_places Y (e x) g, ← all_places X x g, ← he.finite]
  exact congrArg ULift.down (DFunLike.congr_fun (congrFun hc g.1)
    (X.minimal.space.action g.2 x))

theorem shalika (U : FiniteUniqueness.{u}) (A : InfiniteUniqueness.{u}) : Shalika.{u} := by
  intro F _ _ m hn X Y ω hu hx hy e hf hk hd
  have he : Commutes X Y e := ⟨hf,hk,trivial_central_line hd⟩
  let p := traceCharacter F
  obtain ⟨μ,hμ,_,hi⟩ := p.right_probability (show IsClosed p.principal from
    AdditiveBox.closed F) m
  letI := hμ
  obtain ⟨c,hc⟩ := scalar_forms U A hi hn hu hx hy he
  have hle : Y.V ≤ X.V := by
    intro y hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    have heq : c • x.val = y := (hc x).symm.trans (congrArg Subtype.val hx)
    exact heq ▸ X.V.smul_mem c x.prop
  exact ((X.minimal.simple _ hle Y.minimal.toInvariant).resolve_left Y.minimal.nonzero).symm

/-- The finite and infinite local Whittaker uniqueness inputs replace global
multiplicity one. The diagonal and distinct Rankin–Selberg products replace
the linear independence input. -/
theorem matrices (U : FiniteUniqueness.{u}) (A : InfiniteUniqueness.{u})
    (rs : RankinSelberg.{u}) {Z : InfinityData.{u}}
    (h : Z.characters.SpectrumLaws) : MatrixIndependence.{u} :=
  rs.matrices (shalika U A) h

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker.shalika
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker.matrices


end
