import CoreBatch19160


-- JrAutoCuspSpectrum
section


/-! # Multiplicity one in the split quotient suffices for matrix independence -/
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

/-- On the split quotient only. The ambient Cuspidal L² space carries
its usual right regular action and fixed-character multiplicities. -/
def CuspidalSpectrum.{a} : Prop :=
  ∀ {F : Type a} [Field F] [NumberField F] {r : ℕ}, 1 < r →
    Nonempty (SplitCenter.Hilbert.Spectrum.{a,a} F r)

theorem CuspidalSpectrum.onQuotient (S : CuspidalSpectrum.{u}) :
    SplitCenter.multiplicity.{u} := by
  intro F _ _ r hr X Y hx hy e he
  obtain ⟨C⟩ := S (F:=F) hr
  exact congrArg IntegralSpace.V (C.D.unique_space C.distinct hx hy ⟨e,he⟩)

theorem CuspidalSpectrum.shalika (S : CuspidalSpectrum.{u}) {A : InfinityData.{u}}
    (U : A.characters.SpectrumLaws) : Shalika.{u} :=
  SplitCenter.multiplicity.shalika (CuspidalSpectrum.onQuotient S) U.arithmetic.proper.simple.scalar.spectral.laws.full.full.full.full.unitary

theorem CuspidalSpectrum.matrices (S : CuspidalSpectrum.{u}) {A : InfinityData.{u}}
    (U : A.characters.SpectrumLaws) (js : JacquetShalika.{u}) : MatrixIndependence.{u} :=
  Shalika.matrices (CuspidalSpectrum.shalika S U) U js

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end




end


-- JrAutoHilbertQuotients
section


/-! # The two adelic homogeneous spaces and their equivariant projection -/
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

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

namespace Quotients
variable {A B : Subgroup (Idelic K)} {ω : Idelic K →* ℂˣ}

/-- Left quotient by rational points and a chosen central subgroup. -/
def related (n : ℕ) (A : Subgroup (Idelic K)) (x y : Point K n) : Prop :=
  ∃ (m : GL (Ix.{u} n) K) (z : Idelic K), z ∈ A ∧ rational m * centreMap K n z * x = y

abbrev Space (n : ℕ) (A : Subgroup (Idelic K)) := Quot (related n A)

abbrev small (K : Type u) [Field K] [NumberField K] := (SplitCenter.scalar K).range

instance (priority := 4000) measureSpace : MeasurableSpace (Space n A) := borel _
instance (priority := 4000) : BorelSpace (Space n A) := ⟨rfl⟩

def proj (n : ℕ) (le : A ≤ B) : Space n A → Space n B :=
  Quot.lift (Quot.mk (related n B)) (by
    rintro x y ⟨m,z,hz,he⟩
    exact Quot.sound ⟨m,z,le hz,he⟩)

theorem proj_cont (le : A ≤ B) : Continuous (proj n le) :=
  continuous_quot_lift _ continuous_quot_mk

def right (A : Subgroup (Idelic K)) (g : Point K n) : Space n A → Space n A :=
  Quot.lift (fun x ↦ Quot.mk (related n A) (x*g)) (by
    rintro x y ⟨m,z,hz,he⟩
    exact Quot.sound ⟨m,z,hz,by rw [← mul_assoc,he]⟩)

theorem right_cont (A : Subgroup (Idelic K)) (g : Point K n) : Continuous (right A g) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (continuous_id.mul continuous_const))

theorem equivariant (le : A ≤ B) (g : Point K n) :
    proj n le ∘ right A g = right B g ∘ proj n le := by
  funext x
  exact Quot.inductionOn x (fun _ ↦ rfl)

end Quotients

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoHilbertMeasures
section


/-! # The invariant pushforward of adelic quotient measure -/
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

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

namespace Quotients
variable {A B : Subgroup (Idelic K)} {ω : Idelic K →* ℂˣ}

/-- Haar probability in quotient coordinates. -/
structure Invariant (n : ℕ) (A : Subgroup (Idelic K)) where
  measure : Measure (Space n A)
  probability : IsProbabilityMeasure measure
  translation : ∀ g : Point K n, measure.map (right A g) = measure

attribute [instance] Invariant.probability

namespace Invariant
variable (μ : Invariant n A) (le : A ≤ B)

def push : Invariant n B where
  measure := μ.measure.map (proj n le)
  probability := isProbabilityMeasure_map (proj_cont le).measurable.aemeasurable
  translation g := by
    rw [Measure.map_map (right_cont _ _).measurable (proj_cont _).measurable,
      ← equivariant, ← Measure.map_map (proj_cont _).measurable (right_cont _ _).measurable,
      μ.translation]

theorem integrates {f : Space n B → ℝ} (hf : Continuous f) :
    Integrable f (μ.push le).measure ↔ Integrable (f ∘ proj n le) μ.measure :=
  integrable_map_measure hf.aestronglyMeasurable (proj_cont le).measurable.aemeasurable

theorem integral {f : Space n B → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂(μ.push le).measure) = ∫ y, f (proj n le y) ∂μ.measure :=
  integral_map (proj_cont le).measurable.aemeasurable hf.aestronglyMeasurable

end Invariant

end Quotients

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoHilbertModulus
section


/-! # The square modulus of a function with unitary central character -/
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

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

namespace Quotients
variable {A B : Subgroup (Idelic K)} {ω : Idelic K →* ℂˣ}

abbrev Fn (K : Type u) [Field K] [NumberField K] (n : ℕ) := Point K n → ℂ

def left (f : Fn K n) : Prop :=
  ∀ (m : GL (Ix.{u} n) K) (g : Point K n), f (rational m * g) = f g

def central (ω : Idelic K →* ℂˣ) (f : Fn K n) : Prop :=
  ∀ z g, f (centreMap K n z * g) = (ω z).val * f g

def descends (A : Subgroup (Idelic K)) (f : Fn K n) : Prop :=
  ∀ g h : Point K n, related n A g h → ‖f g‖ ^ 2 = ‖f h‖ ^ 2

def square {f : Fn K n} (h : descends A f) : Space n A → ℝ :=
  Quot.lift (fun g ↦ ‖f g‖ ^ 2) h

theorem continuous_square {f : Fn K n} (h : descends A f) (hc : Continuous f) :
    Continuous (square h) := continuous_quot_lift _ (hc.norm.pow 2)

theorem square_proj {f : Fn K n} (le : A ≤ B) (h : descends A f) (k : descends B f) :
    square k ∘ proj n le = square h := by
  funext x
  exact Quot.inductionOn x (fun _ ↦ rfl)

theorem central.descend {f : Fn K n} (h : central ω f) (hl : left f)
    (hu : ∀ z, ‖(ω z).val‖ = 1) : descends ⊤ f := by
  rintro g _ ⟨m,z,_,rfl⟩
  rw [mul_assoc,hl,h,norm_mul,hu,one_mul]

end Quotients

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoHilbertRealization
section


/-! # Common model for continuous representatives on both homogeneous spaces -/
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

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

namespace Quotients
variable {A B : Subgroup (Idelic K)} {ω : Idelic K →* ℂˣ}

def shift (g : Point K n) (f : Fn K n) : Fn K n := fun x ↦ f (x*g)

/-- Continuous representatives in a Hilbert space of automorphic
forms with the usual norm and right translation. -/
structure Realization (μ : Invariant n A) (V : Rep (Point K n)) where
  domain : Submodule ℂ (Fn K n)
  toL2 : domain →ₗ[ℂ] V.H
  cont : ∀ f : domain, Continuous f.val
  automorphic : ∀ f : domain, left f.val
  modulo : ∀ f : domain, descends A f.val
  integrable : ∀ f : domain, Integrable (square (modulo f)) μ.measure
  norm : ∀ f : domain, ‖toL2 f‖ ^ 2 = ∫ x, square (modulo f) x ∂μ.measure
  stable : ∀ g (f : domain), shift g f.val ∈ domain
  right : ∀ g (f : domain), toL2 ⟨_,stable g f⟩ = V.action g (toL2 f)

def full (ω : Idelic K →* ℂˣ) {μ : Invariant n (⊤ : Subgroup (Idelic K))}
    {V : Rep (Point K n)} (F : Realization μ V) : Prop :=
  ∀ f : Fn K n, Continuous f → left f → central ω f →
    ∀ h : descends ⊤ f, Integrable (square h) μ.measure → f ∈ F.domain

theorem central.shift {f : Fn K n} (h : central ω f) (g : Point K n) :
    central ω (Quotients.shift g f) := by
  intro z x
  change f ((centreMap K n z * x)*g) = (ω z).val * f (x*g)
  rw [mul_assoc,h]

end Quotients

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoHilbertGraph
section


/-! # Closing the common graph inside the product of Hilbert spaces -/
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

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

namespace Rep
variable {U V W : Rep G}

/-- A common space of representative pairs carrying two equal norms,
stable under simultaneous right translation. -/
structure Graph (V W : Rep G) where
  test : Submodule ℂ (V.H × W.H)
  norms : ∀ p ∈ test, ‖p.1‖ = ‖p.2‖
  stable : ∀ g p, p ∈ test → (V.action g p.1,W.action g p.2) ∈ test

namespace Graph
variable (D : Graph V W)

abbrev closed := D.test.topologicalClosure

theorem equality (p : D.closed) : ‖p.val.1‖ = ‖p.val.2‖ := by
  have h : IsClosed {q : V.H × W.H | ‖q.1‖ = ‖q.2‖} :=
    isClosed_eq continuous_fst.norm continuous_snd.norm
  exact closure_minimal (s:=(D.test : Set (V.H × W.H))) (fun p hp ↦ D.norms p hp) h p.prop

theorem preserves (g : G) (p : D.closed) :
    (V.action g p.val.1,W.action g p.val.2) ∈ D.closed := by
  let t (x : V.H × W.H) := (V.action g x.1, W.action g x.2)
  have hc : Continuous t := ((V.action g).continuous.comp continuous_fst).prodMk
    ((W.action g).continuous.comp continuous_snd)
  exact closure_minimal (s:=(D.test : Set (V.H × W.H))) (t:=t ⁻¹' (D.closed : Set (V.H × W.H)))
    (fun x hx ↦ D.test.le_topologicalClosure (D.stable g x hx))
    (D.test.isClosed_topologicalClosure.preimage hc) p.prop

def first : D.closed →ₗᵢ[ℂ] V.H where
  toFun p := p.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' p := by
    change ‖p.val.1‖ = ‖p.val‖
    rw [Prod.norm_def,D.equality p,max_self]

theorem closed_domain : IsClosed (Set.range D.first) :=
  D.first.isometry.isClosedEmbedding.isClosed_range

end Graph

end Rep

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoHilbertGraphLift
section


/-! # An isometric realization in the target of a closed graph -/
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

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

namespace Rep
variable {U V W : Rep G}

namespace Graph
variable (D : Graph V W) (f : U.H →ₗᵢ[ℂ] V.H) (hf : ∀ x, f x ∈ Set.range D.first)

def lift : U.H →ₗᵢ[ℂ] D.closed where
  toFun x := (hf x).choose
  map_add' x y := by
    apply D.first.injective
    rw [map_add D.first,(hf (x+y)).choose_spec,(hf x).choose_spec,(hf y).choose_spec,map_add]
  map_smul' c x := by
    apply D.first.injective
    rw [map_smul D.first,(hf (c • x)).choose_spec,(hf x).choose_spec,map_smul]
    rfl
  norm_map' x := by
    change ‖(hf x).choose‖ = ‖x‖
    rw [← D.first.norm_map,(hf x).choose_spec,f.norm_map]

theorem first_lift (x : U.H) : D.first (D.lift f hf x) = f x :=
  (hf x).choose_spec

def second : D.closed →ₗᵢ[ℂ] W.H where
  toFun p := p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' p := (D.equality p).symm.trans (D.first.norm_map p)

def transfer : U.H →ₗᵢ[ℂ] W.H := D.second.comp (D.lift f hf)

theorem on_graph (x : U.H) :
    (f x,D.transfer f hf x) ∈ D.closed := by
  have h : (D.lift f hf x).val.1 = f x := D.first_lift f hf x
  nth_rw 1 [← h]
  exact (D.lift f hf x).prop

end Graph

end Rep

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoHilbertGraphTransfer
section


/-! # Intertwining and dense extension from continuous representatives -/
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

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

namespace Rep
variable {U V W : Rep G}

namespace Graph
variable (D : Graph V W)

theorem comparable {x y : V.H} {a b : W.H} (h : (x,a) ∈ D.closed)
    (k : (y,b) ∈ D.closed) : x = y ↔ a = b := by
  have hs (u v : D.closed) : D.first u = D.first v ↔ D.second u = D.second v := by
    rw [D.first.injective.eq_iff,D.second.injective.eq_iff]
  exact hs ⟨_,h⟩ ⟨_,k⟩

theorem commute (f : U.H →ₗᵢ[ℂ] V.H) (hf : ∀ x, f x ∈ Set.range D.first)
    (he : ∀ g x, f (U.action g x) = V.action g (f x)) (g : G) (x : U.H) :
    D.transfer f hf (U.action g x) = W.action g (D.transfer f hf x) :=
  (D.comparable (D.on_graph f hf (U.action g x))
    (D.preserves g ⟨_,D.on_graph f hf x⟩)).mp (he g x)

theorem domain {T : Type u} {l : T → U.H} (hl : DenseRange l)
    (f : U.H →ₗᵢ[ℂ] V.H) (h : ∀ x, ∃ y, (f (l x),y) ∈ D.test) (x : U.H) :
    f x ∈ Set.range D.first := by
  apply closure_minimal (s:=Set.range l) _ (D.closed_domain.preimage f.continuous) (hl x)
  rintro _ ⟨t,rfl⟩
  obtain ⟨y,hy⟩ := h t
  exact ⟨⟨_,D.test.le_topologicalClosure hy⟩,rfl⟩

end Graph

end Rep

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoHilbertCommon
section


/-! # Continuous vectors represented by one and the same function -/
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

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

namespace Quotients
variable {A B : Subgroup (Idelic K)} {ω : Idelic K →* ℂˣ}

namespace Realization
variable {V W : Rep (Point K n)} {μ : Invariant n A}
  (P : Realization μ V) (F : Realization (μ.push (le_top : A ≤ ⊤)) W)

/-- Pairs represented by the same continuous function on the adelic group. -/
def common : Submodule ℂ (V.H × W.H) where
  carrier := {p | ∃ (x : P.domain) (y : F.domain),
    x.val = y.val ∧ p.1 = P.toL2 x ∧ p.2 = F.toL2 y}
  zero_mem' := ⟨0,0,rfl,(map_zero _).symm,(map_zero _).symm⟩
  add_mem' := by
    rintro p q ⟨x,y,h,h₁,h₂⟩ ⟨x',y',k,k₁,k₂⟩
    refine ⟨x+x',y+y',congrArg₂ (· + ·) h k,?_,?_⟩
    · rw [Prod.fst_add,h₁,k₁,map_add]
    rw [Prod.snd_add,h₂,k₂,map_add]
  smul_mem' := by
    rintro a p ⟨x,y,h,h₁,h₂⟩
    refine ⟨a • x,a • y,congrArg (a • ·) h,?_,?_⟩
    · change a • p.1 = _
      rw [map_smul,h₁]
    change a • p.2 = _
    rw [map_smul,h₂]

theorem translated (g : Point K n) (p : V.H × W.H) (h : p ∈ P.common F) :
    (V.action g p.1,W.action g p.2) ∈ P.common F := by
  obtain ⟨x,y,he,hx,hy⟩ := h
  refine ⟨⟨_,P.stable g x⟩,⟨_,F.stable g y⟩,congrArg (shift g) he,?_,?_⟩
  · exact (congrArg (V.action g) hx).trans (P.right g x).symm
  exact (congrArg (W.action g) hy).trans (F.right g y).symm

end Realization

end Quotients

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoHilbertNorms
section


/-! # Equality of the two quotient norms and inclusion for a unitary character -/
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

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

namespace Quotients
variable {A B : Subgroup (Idelic K)} {ω : Idelic K →* ℂˣ}

namespace Realization
variable {V W : Rep (Point K n)} {μ : Invariant n A}
  (P : Realization μ V) (F : Realization (μ.push (le_top : A ≤ ⊤)) W)

theorem project {x : P.domain} {y : F.domain} (he : x.val = y.val) :
    square (F.modulo y) ∘ proj n (le_top : A ≤ ⊤) = square (P.modulo x) := by
  funext t
  refine Quot.inductionOn t ?_
  intro g
  change ‖y.val g‖ ^ 2 = ‖x.val g‖ ^ 2
  rw [he]

theorem equal_norm (p : V.H × W.H) (h : p ∈ P.common F) :
    ‖p.1‖ = ‖p.2‖ := by
  obtain ⟨x,y,he,hx,hy⟩ := h
  rw [hx,hy]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [P.norm,F.norm,μ.integral _ (continuous_square _ (F.cont y))]
  exact congrArg (fun f : Space n A → ℝ ↦ ∫ t, f t ∂μ.measure) (P.project F he).symm

def graph : V.Graph W where
  test := P.common F
  norms := P.equal_norm F
  stable := P.translated F

theorem belongs (H : full ω F) (hu : ∀ z, ‖(ω z).val‖ = 1)
    (x : P.domain) (hx : central ω x.val) :
    ∃ y, (P.toL2 x,y) ∈ (P.graph F).test := by
  have h := hx.descend (P.automorphic x) hu
  have ht := (μ.integrates (le_top : A ≤ ⊤) (continuous_square h (P.cont x))).mpr
    (by rw [square_proj _ (P.modulo x)]; exact P.integrable x)
  let y : F.domain := ⟨x.val,H _ (P.cont x) (P.automorphic x) hx h ht⟩
  exact ⟨F.toL2 y,x,y,rfl,rfl,rfl⟩

end Realization

end Quotients

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoHilbertNoCopies
section


/-! # Multiplicity one through a closed common graph -/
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

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

namespace Rep
variable {U V W : Rep G}

/-- Equivalent irreducible Hilbert subrepresentations coincide. -/
def noCopies (W : Rep G) : Prop :=
  ∀ V : Rep G, V.irreducible → ∀ f g : V.H →ₗᵢ[ℂ] W.H,
    (∀ a x, f (V.action a x) = W.action a (f x)) →
    (∀ a x, g (V.action a x) = W.action a (g x)) → Set.range f = Set.range g

namespace Pieces
variable {I : Type u} (D : Pieces G I) (T : Graph D.space W)

theorem disjoint (i j : I) (h : i ≠ j) (x : (D.part i).H) (y : (D.part j).H)
    (he : D.incl i x = D.incl j y) : x = 0 := by
  have hp := D.orthogonal i j h x y
  rw [← he] at hp
  apply (D.incl i).injective
  rw [map_zero]
  exact inner_self_eq_zero.mp hp

theorem unique_through (i j : I)
    (hi : ∀ x, D.incl i x ∈ Set.range T.first)
    (hj : ∀ y, D.incl j y ∈ Set.range T.first)
    (hm : noCopies W) (he : (D.part i).same (D.part j)) : i = j := by
  obtain ⟨e,he⟩ := he
  let f := T.transfer (D.incl i) hi
  let g := (T.transfer (D.incl j) hj).comp e.toLinearIsometry
  have hf : ∀ a x, f ((D.part i).action a x) = W.action a (f x) :=
    T.commute (D.incl i) hi (D.intertwine i)
  have hg : ∀ a x, g ((D.part i).action a x) = W.action a (g x) := by
    intro a x
    change T.transfer (D.incl j) hj (e _) = W.action a (T.transfer (D.incl j) hj (e x))
    rw [he,T.commute (D.incl j) hj (D.intertwine j)]
  have hr := hm (D.part i) (D.irreducible i) f g hf hg
  by_contra h
  letI := (D.irreducible i).1
  obtain ⟨x,hx⟩ := exists_ne (0 : (D.part i).H)
  obtain ⟨y,hy⟩ := (show f x ∈ Set.range g by rw [← hr]; exact ⟨x,rfl⟩)
  exact hx (D.disjoint i j h x (e y) ((T.comparable (T.on_graph (D.incl i) hi x)
    (T.on_graph (D.incl j) hj (e y))).mpr hy.symm))

end Pieces

end Rep

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoHilbertSmoothCenter
section


/-! # Smoothness of the archimedean component of a central character -/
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

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

namespace Quotients
variable {A B : Subgroup (Idelic K)} {χ₀ : Idelic K →* ℂˣ}

open scoped ContDiff

/-- Smoothness of a full central character at the infinite places. -/
def archSmooth (χ₀ : Idelic K →* ℂˣ) : Prop :=
  ∀ (m : ℕ) (a : (Fin m → ℝ) → (realRing K)ˣ),
    (∀ σ, ContDiff ℝ ∞ (fun t ↦ (a t).val.val σ)) →
    (∀ σ, ContDiff ℝ ∞ (fun t ↦ ((a t)⁻¹).val.val σ)) →
    ContDiff ℝ ∞ (fun t ↦ (χ₀ (1,coordinates (a t))).val)

theorem smooth_scalar {X : IntegralSpace K n} (h : Central X.V χ₀) (x : X.V)
    (g : Point K n) (m : ℕ) (a : (Fin m → ℝ) → (realRing K)ˣ)
    (ha : ∀ σ, ContDiff ℝ ∞ (fun t ↦ (a t).val.val σ))
    (hi : ∀ σ, ContDiff ℝ ∞ (fun t ↦ ((a t)⁻¹).val.val σ)) :
    ContDiff ℝ ∞ (fun t ↦ (x.val (g.1 * Adelic.scalar n (a t)) g.2).down) := by
  apply X.read.smooth_of_central h x g.2 m (fun t ↦ g.1 * Adelic.scalar n (a t))
  · intro i j σ
    simp only [OneParameter.mul_entry]
    exact contDiff_const.mul (ha σ)
  intro i j σ
  simp only [_root_.mul_inv_rev,← map_inv,← Adelic.scalar_central,OneParameter.mul_entry]
  exact contDiff_const.mul (hi σ)

theorem smooth_centre {X : IntegralSpace K n} (h : Central X.V χ₀) : archSmooth χ₀ := by
  intro m a ha hi
  obtain ⟨x,g,hg⟩ := nonzero_value X.minimal
  have hz : (x.val g.1 g.2).down ≠ 0 := fun he ↦ hg (ULift.ext _ _ he)
  have he (t : Fin m → ℝ) :
      (x.val (g.1 * Adelic.scalar n (a t)) g.2).down = (χ₀ (1,coordinates (a t))).val *
        (x.val g.1 g.2).down := by
    have hx := h.action (a t) 1 x g
    rw [map_one,show g * (Adelic.scalar n (a t),1) = (g.1 * Adelic.scalar n (a t),g.2)
      from Prod.ext rfl (mul_one _)] at hx
    exact congrArg ULift.down hx
  have hw := (smooth_scalar (X:=X) h x g m a ha hi).div_const (x.val g.1 g.2).down
  simp only [he,mul_div_cancel_right₀ _ hz] at hw
  exact hw

end Quotients

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoHilbertRegular
section


/-! # The unitary regular representation with full central character -/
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

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

namespace Quotients
variable {A B : Subgroup (Idelic K)} {ω : Idelic K →* ℂˣ}

/-- Parameters of §1.5 of Badulescu and Renard. -/
structure Grossencharacter (ω : Idelic K →* ℂˣ) : Prop where
  continuous : Continuous ω
  trivial : ∀ z : Kˣ, ω (SinglePlace.Induction.diagonal K z,diagonalPart z) = 1
  unitary : ∀ z, ‖(ω z).val‖ = 1
  finite : IsLocallyConstant fun z : Ideles K ↦ ω (z,1)
  arch : archSmooth ω

theorem grossencharacter {X : IntegralSpace K n} {V : Rep (Point K n)}
    (H : ContinuousRepresentatives X V) (hi : V.irreducible) (h : Central X.V ω) :
    Grossencharacter ω :=
  ⟨h.continuous,h.trivial X.read.discrete,H.unitary hi h,(h.split X.read.discrete).smooth,
    smooth_centre (X:=X) h⟩

/-- Theorem 18.1(b), first assertion, with division algebra the field
itself. Only the fixed-character L² representation is needed. -/
def badulescuRenard (K : Type u) [Field K] [NumberField K] (n : ℕ) : Prop :=
  ∀ (ω : Idelic K →* ℂˣ), Grossencharacter ω →
    ∀ μ : Invariant n (⊤ : Subgroup (Idelic K)),
      ∃ (W : Rep (Point K n)) (F : Realization μ W), full ω F ∧ W.noCopies

end Quotients

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoHilbertDecompositions
section


/-! # The cuspidal decompositions on the small central quotient -/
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

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

namespace Quotients
variable {A B : Subgroup (Idelic K)} {ω : Idelic K →* ℂˣ}

open OneParameter

def coefficient (x : Form K n) : Fn K n := fun g ↦ (value x g).down

theorem at_centre {X : IntegralSpace K n} (h : Central X.V ω) (x : X.V) :
    central ω (coefficient x.val) := by
  rintro ⟨u,t⟩ g
  rw [← centreMap_commute]
  have hx := h.action (fromInfinite t) u x g
  rw [coordinate_back] at hx
  exact congrArg ULift.down hx

/-- Grobner and Žunar's (4.29), (4.30) and Lemma 4.33 on the
real split quotient with the usual continuous representatives. -/
structure Decompositions (K : Type u) [Field K] [NumberField K] (n : ℕ) where
  D : Decomposition K n
  H : Rep.Pieces (Point K n) D.I
  vectors : ∀ i, ContinuousRepresentatives (D.X i) (H.part i)
  μ : Invariant n (small K)
  P : Realization μ H.space
  represents : ∀ i (x : (D.X i).V), coefficient x.val ∈ P.domain
  realizes : ∀ i (x : (D.X i).V),
    H.incl i ((vectors i).toL2 x) = P.toL2 ⟨_,represents i x⟩
  globalization : ∀ i j, ∀ e : (D.X i).V ≃ₗ[Coefficient.{u}] (D.X j).V,
    (∀ g x, e ((D.X i).minimal.space.action g x) = (D.X j).minimal.space.action g (e x)) →
    (∀ k x, e ((D.X i).minimal.rotate k x) = (D.X j).minimal.rotate k (e x)) →
    (∀ (P : Line K n) (x : (D.X i).V), ∃ y : (D.X i).V, P.differentiates x.val y.val ∧
      P.differentiates (e x).val (e y).val) →
    (H.part i).same (H.part j)

end Quotients

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoHilbertCentralComparison
section


/-! # Equivalent cuspidal summands have the same central character and common domain -/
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

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

namespace Quotients
variable {A B : Subgroup (Idelic K)} {ω : Idelic K →* ℂˣ}

theorem same_center {V W : Rep (Point K n)} {χ : Idelic K →* ℂˣ}
    (hv : V.irreducible) (he : V.same W) (h : actsBy V ω) (k : actsBy W χ) : χ = ω := by
  obtain ⟨e,he⟩ := he
  letI := hv.1
  obtain ⟨x,hx⟩ := exists_ne (0 : V.H)
  have hx' : e x ≠ 0 := fun he ↦ hx (e.injective (he.trans (map_zero e).symm))
  ext z
  have hh := he (centreMap K n z) x
  rw [h,k,map_smul] at hh
  exact smul_left_injective ℂ hx' hh.symm

namespace Decompositions
variable (C : Decompositions K n)

theorem equivalent (i j : C.D.I) (h : same (C.D.X i) (C.D.X j)) :
    (C.H.part i).same (C.H.part j) := by
  obtain ⟨e,he⟩ := h
  apply C.globalization i j e he.finite he.compact
  intro P x
  obtain ⟨y,hy⟩ := derivative _ P x
  exact ⟨y,hy,OneParameter.transport he P x y hy⟩

theorem domain (i : C.D.I) (h : Central (C.D.X i).V ω)
    {W : Rep (Point K n)} {F : Realization (C.μ.push (le_top : small K ≤ ⊤)) W}
    (hf : full ω F) (hu : ∀ z, ‖(ω z).val‖ = 1) :
    ∀ x, C.H.incl i x ∈ Set.range (C.P.graph F).first := by
  apply (C.P.graph F).domain (C.vectors i).dense
  intro x
  rw [C.realizes]
  exact C.P.belongs F hf hu _ (at_centre (X:=C.D.X i) h x)

end Decompositions

end Quotients

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end
