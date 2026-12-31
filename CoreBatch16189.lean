import CoreBatch16157
import CoreBatch16179
import Mathlib.Algebra.FreeAlgebra


-- JrAutoSmoothDomain
section


/-! # The common domain of the archimedean differential operators -/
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
open CompactMultiplicity
namespace Ambient
open scoped ContDiff

variable {a : ScalarLine K} {r : Arc K n} {x y z w : Form K n}

theorem unique (h : firstDerivative a r x y) (g : firstDerivative a r x z) : y = z :=
  funext fun d ↦ funext fun b ↦ ULift.ext _ _ ((h d b).unique (g d b))

theorem deriv_zero (a : ScalarLine K) (r : Arc K n) : firstDerivative a r 0 0 :=
  fun _ _ ↦ hasDerivAt_const (0 : ℝ) (0 : ℂ)

theorem deriv_add (h : firstDerivative a r x y) (g : firstDerivative a r z w) :
    firstDerivative a r (x+z) (y+w) :=
  fun d b ↦ (h d b).add (g d b)

theorem deriv_smul (c : Coefficient.{u}) (h : firstDerivative a r x y) :
    firstDerivative a r (c • x) (c • y) :=
  fun d b ↦ (h d b).const_mul c.down

def smooth (x : Form K n) : Prop :=
  ∀ (b : FiniteGL K n) (m : ℕ) (p : (Fin m → ℝ) → Factor K n),
    (∀ i j s, ContDiff ℝ ∞ (fun t ↦ ((p t).val i j).val s)) →
    (∀ i j s, ContDiff ℝ ∞ (fun t ↦ (((p t)⁻¹).val i j).val s)) →
    ContDiff ℝ ∞ (fun t ↦ (x (p t) b).down)

/-- A common domain for the archimedean derived action, before
imposing any growth, level or left-invariance condition. -/
def differentiated (W : Piece K n) : Prop :=
  ∀ x ∈ W, smooth x ∧ ∀ (a : ScalarLine K) (r : Arc K n), ∃ y ∈ W, firstDerivative a r x y

def domain (K : Type u) [Field K] [NumberField K] (n : ℕ) : Piece K n :=
  Submodule.span Coefficient.{u} {x | ∃ W : Piece K n, differentiated W ∧ x ∈ W}

theorem domain_mem {W : Piece K n} (h : differentiated W) : W ≤ domain K n :=
  fun _ hx ↦ Submodule.subset_span ⟨W,h,hx⟩

theorem stable_domain (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    differentiated (domain K n) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨W,hW,hx⟩ := hx
    refine ⟨(hW x hx).1,fun a r ↦ ?_⟩
    obtain ⟨y,hy,he⟩ := (hW x hx).2 a r
    exact ⟨y,domain_mem hW hy,he⟩
  | zero =>
    exact ⟨fun _ _ _ _ _ ↦ contDiff_const,fun a r ↦ ⟨0,Submodule.zero_mem _,deriv_zero a r⟩⟩
  | add x y _ _ hx hy =>
    refine ⟨fun b m p h i ↦ (hx.1 b m p h i).add (hy.1 b m p h i),fun a r ↦ ?_⟩
    obtain ⟨x',h₁,e₁⟩ := hx.2 a r
    obtain ⟨y',h₂,e₂⟩ := hy.2 a r
    exact ⟨_,Submodule.add_mem _ h₁ h₂,deriv_add e₁ e₂⟩
  | smul c x _ hx =>
    refine ⟨fun b m p h i ↦ (contDiff_const (c:=c.down)).mul (hx.1 b m p h i),fun a r ↦ ?_⟩
    obtain ⟨x',h₁,e₁⟩ := hx.2 a r
    exact ⟨_,Submodule.smul_mem _ c h₁,deriv_smul c e₁⟩

end Ambient

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Ambient.stable_domain

end


-- JrAutoAmbientOperators
section


/-! # Derived operators on classical forms and their common domain -/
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
open CompactMultiplicity
namespace Ambient

variable {W : Piece K n}

theorem differentiated.step (h : differentiated W) (a : ScalarLine K)
    (r : Arc K n) (x : W) : ∃ y : W, firstDerivative a r x.val y.val := by
  obtain ⟨y,hy,he⟩ := (h _ x.prop).2 a r
  exact ⟨⟨y,hy⟩,he⟩

def differential (h : differentiated W) (a : ScalarLine K)
    (r : Arc K n) : Module.End Coefficient.{u} W where
  toFun x := (h.step a r x).choose
  map_add' x y := Subtype.ext (unique (h.step a r (x+y)).choose_spec
    (deriv_add (h.step a r x).choose_spec (h.step a r y).choose_spec))
  map_smul' c x := Subtype.ext (unique (h.step a r (c • x)).choose_spec
    (deriv_smul c (h.step a r x).choose_spec))

theorem differential_spec (h : differentiated W) (a : ScalarLine K)
    (r : Arc K n) (x : W) : firstDerivative a r x.val (differential h a r x).val :=
  (h.step a r x).choose_spec

variable (X : ClassicalSpace K n)

theorem classical_domain : differentiated X.V := by
  obtain ⟨ω,h⟩ := X.central
  intro x hx
  refine ⟨X.smooth_of_central h ⟨x,hx⟩,fun a r ↦ ?_⟩
  let y := lieAction X.ordinary ω a r ⟨x,hx⟩
  exact ⟨_,y.prop,derivative_formula (X:=X.ordinary) h a r ⟨x,hx⟩⟩

abbrev incl := Submodule.inclusion (domain_mem (classical_domain X))

theorem incl_injective : Function.Injective (incl X) :=
  Submodule.inclusion_injective _

theorem generator (a : ScalarLine K) (r : Arc K n) :
    differential (classical_domain X) a r ∈ generators X :=
  ⟨a,r,differential_spec _ a r⟩

theorem compatible (a : ScalarLine K) (r : Arc K n) (x : X.V) :
    differential (stable_domain K n) a r (incl X x) =
      incl X (differential (classical_domain X) a r x) :=
  Subtype.ext (unique (differential_spec _ a r (incl X x))
    (differential_spec (classical_domain X) a r x))

def full (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  Algebra.adjoin Coefficient.{u} (Set.range fun p : ScalarLine K × Arc K n ↦
    differential (stable_domain K n) p.1 p.2)

end Ambient

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Ambient.classical_domain
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Ambient.compatible

end


-- JrAutoAmbientRestriction
section


/-! # Restriction of the common differential algebra to classical forms -/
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
open CompactMultiplicity
namespace Ambient

variable (X : ClassicalSpace K n)

theorem projects {D : Module.End Coefficient.{u} (domain K n)}
    (h : D ∈ full K n) : ∃ d ∈ enveloping X, ∀ x, D (incl X x) = incl X (d x) := by
  induction h using Algebra.adjoin_induction with
  | mem D h =>
    obtain ⟨⟨a,r⟩,rfl⟩ := h
    exact ⟨_,Algebra.subset_adjoin (generator X a r),compatible X a r⟩
  | algebraMap c =>
    refine ⟨_,(enveloping X).algebraMap_mem c,fun x ↦ ?_⟩
    exact (map_smul (incl X) c x).symm
  | add D E _ _ hD hE =>
    obtain ⟨d,hd,he⟩ := hD
    obtain ⟨e,hf,hg⟩ := hE
    refine ⟨_,(enveloping X).add_mem hd hf,fun x ↦ ?_⟩
    rw [LinearMap.add_apply,LinearMap.add_apply,he,hg,map_add]
  | mul D E _ _ hD hE =>
    obtain ⟨d,hd,he⟩ := hD
    obtain ⟨e,hf,hg⟩ := hE
    refine ⟨_,(enveloping X).mul_mem hd hf,fun x ↦ ?_⟩
    rw [Module.End.mul_apply,Module.End.mul_apply,hg,he]

def projected (D : full K n) := (projects X D.prop).choose

theorem projected_apply (D : full K n) (x : X.V) :
    incl X (projected X D x) = D.val (incl X x) :=
  ((projects X D.prop).choose_spec.2 x).symm

def restriction : full K n →ₐ[Coefficient.{u}] Module.End Coefficient.{u} X.V where
  toFun := projected X
  map_one' := LinearMap.ext fun x ↦ incl_injective X (projected_apply X 1 x)
  map_zero' := LinearMap.ext fun x ↦ incl_injective X
    ((projected_apply X 0 x).trans (map_zero _).symm)
  map_add' D E := LinearMap.ext fun x ↦ incl_injective X (by
    rw [LinearMap.add_apply,map_add,projected_apply,projected_apply,projected_apply]; rfl)
  map_mul' D E := LinearMap.ext fun x ↦ incl_injective X (by
    rw [Module.End.mul_apply,projected_apply,projected_apply,projected_apply]; rfl)
  commutes' c := LinearMap.ext fun x ↦ incl_injective X
    ((projected_apply X _ x).trans (map_smul (incl X) c x).symm)

theorem lifts {d : Module.End Coefficient.{u} X.V} (h : d ∈ enveloping X) :
    ∃ D : full K n, restriction X D = d := by
  induction h using Algebra.adjoin_induction with
  | mem d h =>
    obtain ⟨a,r,he⟩ := h
    let D : full K n := ⟨differential (stable_domain K n) a r,
      Algebra.subset_adjoin ⟨(a,r),rfl⟩⟩
    refine ⟨D,LinearMap.ext fun x ↦ incl_injective X ((projected_apply X D x).trans ?_)⟩
    exact Subtype.ext (unique (differential_spec (stable_domain K n) a r (incl X x)) (he x))
  | algebraMap c => exact ⟨_,(restriction X).commutes c⟩
  | add x y _ _ hx hy =>
    obtain ⟨X₁,rfl⟩ := hx
    obtain ⟨X₂,rfl⟩ := hy
    exact ⟨_,map_add _ X₁ X₂⟩
  | mul x y _ _ hx hy =>
    obtain ⟨X₁,rfl⟩ := hx
    obtain ⟨X₂,rfl⟩ := hy
    exact ⟨_,map_mul _ X₁ X₂⟩

end Ambient

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Ambient.restriction
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Ambient.lifts

end


-- JrAutoAmbientCenter
section


/-! # A central differential operator restricts centrally on every classical module -/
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
open CompactMultiplicity
namespace Ambient

variable {Z : Type u} [CommRing Z] [Algebra Coefficient.{u} Z]
    {ρ : Z →ₐ[Coefficient.{u}] full K n}


/-- An algebra of central invariant differential operators on
archimedean smooth functions. -/
def central (ρ : Z →ₐ[Coefficient.{u}] full K n) : Prop :=
  ∀ z, (∀ D : full K n, Commute (ρ z) D) ∧
    ∀ (g : Factor K n) (x y : domain K n), (∀ d b, y.val d b = x.val (d*g) b) →
      ∀ d b, ((ρ z).val y).val d b = ((ρ z).val x).val (d*g) b

variable (X : ClassicalSpace K n)

theorem restricts (h : central ρ) : centralAlgebra X ((restriction X).comp ρ) := by
  intro z
  refine ⟨(projects X (ρ z).prop).choose_spec.1,?_,?_⟩
  · intro d hd
    obtain ⟨D,rfl⟩ := lifts X hd
    exact ((h z).1 D).map (restriction X)
  intro k
  apply LinearMap.ext
  intro x
  apply incl_injective X
  let y := X.discrete.toMinimal.rotate k x
  change incl X (projected X (ρ z) y) =
    incl X (X.discrete.toMinimal.rotate k (projected X (ρ z) x))
  rw [projected_apply]
  apply Subtype.ext
  funext d b
  exact ((h z).2 k.val (incl X x) (incl X y) (fun _ _ ↦ rfl) d b).trans
    (congrArg (fun w : domain K n ↦ w.val (d*k.val) b) (projected_apply X (ρ z) x).symm)

end Ambient

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Ambient.restricts

end


-- JrAutoAmbientForms
section


/-! # All smooth bounded automorphic forms at a fixed level and ideal -/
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
open CompactMultiplicity
namespace Ambient

variable {Z : Type u} [CommRing Z] [Algebra Coefficient.{u} Z]
    {ρ : Z →ₐ[Coefficient.{u}] full K n}


def bounded (x : domain K n) : Prop :=
  ∀ D : full K n, ∃ B : ℝ, ∀ g : Point K n, ‖(value (D.val x).val g).down‖ ≤ B

theorem bounded.zero : bounded (0 : domain K n) := by
  intro D
  rw [map_zero]
  exact ⟨0,fun _ ↦ (norm_zero : ‖(0 : ℂ)‖ = 0).le⟩

variable {x y : domain K n}

theorem bounded.add (h : bounded x) (i : bounded y) : bounded (x+y) := by
  intro D
  obtain ⟨B,hB⟩ := h D
  obtain ⟨C,hC⟩ := i D
  rw [map_add]
  exact ⟨B+C,fun g ↦ le_trans (norm_add_le (value (D.val x).val g).down
    (value (D.val y).val g).down) (add_le_add (hB g) (hC g))⟩

theorem bounded.smul (c : Coefficient.{u}) (h : bounded x) : bounded (c • x) := by
  intro D
  obtain ⟨B,hB⟩ := h D
  rw [map_smul]
  exact ⟨‖c.down‖ * B,fun g ↦ le_trans (norm_mul c.down (value (D.val x).val g).down).le
    (mul_le_mul_of_nonneg_left (hB g) (norm_nonneg _))⟩

def finiteOrbit (x : domain K n) := FormTests.FiniteOrbit (Adelic.unitary K n) x.val

theorem finiteOrbit.add (h : finiteOrbit x) (i : finiteOrbit y) : finiteOrbit (x+y) := by
  obtain ⟨V,hV,f⟩ := h
  obtain ⟨W,hW,g⟩ := i
  haveI := hV
  haveI := hW
  exact ⟨V ⊔ W,inferInstance,fun k hk ↦ Submodule.mem_sup.mpr
    ⟨_,f k hk,_,g k hk,rfl⟩⟩

/-- The compact-finite vectors in the smooth space of growth index
zero at the indicated level and ideal. -/
def forms (ρ : Z →ₐ[Coefficient.{u}] full K n) (L : FiniteLevel K n) (P : Ideal Z) :
    Submodule Coefficient.{u} (domain K n) where
  carrier := {x | Left x.val ∧ (∀ g : L.product, ∀ d b, x.val d (b*g.val) = x.val d b) ∧
    finiteOrbit x ∧ bounded x ∧ ∀ z ∈ P, (ρ z).val x = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl,fun _ _ _ ↦ rfl,⟨⊥,inferInstance,
    fun _ _ ↦ Submodule.zero_mem _⟩,bounded.zero,fun _ _ ↦ map_zero _⟩
  add_mem' := by
    rintro x y ⟨hl,hf,ht,hb,hc⟩ ⟨il,jf,jt,jb,jc⟩
    exact ⟨fun m g ↦ congrArg₂ (· + ·) (hl m g) (il m g),
      fun g d b ↦ congrArg₂ (· + ·) (hf g d b) (jf g d b),ht.add jt,hb.add jb,
      fun z hz ↦ by rw [map_add,hc z hz,jc z hz,zero_add]⟩
  smul_mem' := by
    rintro c x ⟨hl,hf,⟨V,hV,hv⟩,hb,hc⟩
    exact ⟨fun m g ↦ congrArg (c • ·) (hl m g),fun g d b ↦ congrArg (c • ·) (hf g d b),
      ⟨V,hV,fun k hk ↦ V.smul_mem c (hv k hk)⟩,hb.smul c,
      fun z hz ↦ by rw [map_smul,hc z hz,smul_zero]⟩

end Ambient

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Ambient.forms

end


-- JrAutoAmbientMultiplicity
section


/-! # Admissibility descends to the classical level submodule -/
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
open CompactMultiplicity
namespace Ambient

variable {Z : Type u} [CommRing Z] [Algebra Coefficient.{u} Z]
    {ρ : Z →ₐ[Coefficient.{u}] full K n}


def evaluate (ρ : Z →ₐ[Coefficient.{u}] full K n) (L : FiniteLevel K n) (P : Ideal Z)
    (g : Point K n) : forms ρ L P →ₗ[Coefficient.{u}] Coefficient.{u} where
  toFun x := value x.val.val g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def admissible (ρ : Z →ₐ[Coefficient.{u}] full K n) (L : FiniteLevel K n) (P : Ideal Z) :=
  onSimple (k:=Coefficient.{u}) (V:=↥(forms ρ L P)) (I:=Point K n) (evaluate ρ L P) arch_right (fun f ↦ Continuous fun j ↦ (f j).down)

variable {X : ClassicalSpace K n} {L : FiniteLevel K n} {P : Ideal Z}

theorem included (hb : ∀ D ∈ enveloping X, ∀ x ∈ atLevel X L,
    ∃ B : ℝ, ∀ g : Point K n, ‖(value (D x).val g).down‖ ≤ B)
    (hp : ∀ z ∈ P, ∀ x ∈ atLevel X L, ((restriction X).comp ρ) z x = 0)
    (x : atLevel X L) : incl X x.val ∈ forms ρ L P := by
  refine ⟨X.discrete.left _ x.val.prop,fun g d b ↦ ?_,(X.vector x.val).1.finite,?_,?_⟩
  · exact congrArg (fun y : X.V ↦ y.val d b) (x.prop g)
  · intro D
    rw [← projected_apply]
    exact hb _ (projects X D.prop).choose_spec.1 _ x.prop
  intro z hz
  rw [← projected_apply]
  exact (congrArg (incl X) (hp z hz _ x.prop)).trans (map_zero _)

theorem admissible.classical (h : admissible ρ L P)
    (hb : ∀ D ∈ enveloping X, ∀ x ∈ atLevel X L,
      ∃ B : ℝ, ∀ g : Point K n, ‖(value (D x).val g).down‖ ≤ B)
    (hp : ∀ z ∈ P, ∀ x ∈ atLevel X L, ((restriction X).comp ρ) z x = 0) :
    onSimple (k:=Coefficient.{u}) (V:=↥(atLevel X L)) (I:=Point K n) (arch_eval X L) arch_right (fun f ↦ Continuous fun j ↦ (f j).down) := by
  intro E _ _ _ _ b hc hs
  let v := ((incl X).comp (atLevel X L).subtype).codRestrict (forms ρ L P)
    (included hb hp)
  let w : intertwiners (k:=Coefficient.{u}) (V:=↥(atLevel X L)) (I:=Point K n) (arch_eval X L) arch_right b →ₗ[Coefficient.{u}]
      intertwiners (k:=Coefficient.{u}) (V:=↥(forms ρ L P)) (I:=Point K n) (evaluate ρ L P) arch_right b :=
    { toFun T := ⟨v.comp T.val,fun k z g ↦ T.prop k z g⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  haveI := h E b hc hs
  refine FiniteDimensional.of_injective w ?_
  intro T U e
  refine Subtype.ext (LinearMap.ext fun x ↦ Subtype.ext (incl_injective X ?_))
  exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Subtype.val e) x)

end Ambient

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Ambient.included
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Ambient.admissible.classical

end


-- JrAutoAdmissibility
section



/-! # Ambient admissibility supplies the full compact-type hypothesis -/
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

/-- Grobner--Žunar, Proposition 2.5, admissibility of compact-finite
vectors in the whole smooth automorphic space of growth index zero.
The center acts on the common archimedean smooth domain, independently
of the group at the finite places and independently of any cusp. -/
def Admissibility.{a} : Prop :=
  ∀ {F : Type a} [Field F] [NumberField F] {r : ℕ}, 1 < r →
    ∃ (Z : Type a) (_ : CommRing Z) (_ : Algebra Coefficient.{a} Z)
      (ρ : Z →ₐ[Coefficient.{a}] Ambient.full F r), Ambient.central ρ ∧
      ∀ κ : ℕ → FiniteLevel F r, BasisAtFinite κ → ∀ (i : ℕ) (I : Ideal Z),
        FiniteDimensional Coefficient.{a} (Z ⧸ I) →
          Ambient.admissible ρ (κ i) (I ^ (i+1))

theorem Admissibility.grobnerZunar (H : Admissibility.{u}) : GrobnerZunar.{u} := by
  intro F _ _ r hn
  obtain ⟨Z,_,_,ρ,hρ,ha⟩ := H (F:=F) hn
  refine ⟨Z,inferInstance,inferInstance,fun X ↦ (Ambient.restriction X).comp ρ,
    fun X ↦ Ambient.restricts X hρ,?_⟩
  intro κ hκ i I hi X _ hb hp
  exact (ha κ hκ i I hi).classical (X:=X) (fun D hd x hx ↦ (hb D hd x hx).2) hp

theorem Admissibility.spectrum {A : InfinityData.{u}} (H : Admissibility.{u})
    (AV : AdamsVogan A) : A.characters.SpectrumLaws :=
  AV.spectrum H.grobnerZunar

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Admissibility.grobnerZunar
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Admissibility.spectrum

end


-- JrAutoHCGroup
section



/-! # The local product group and its Cartan involution -/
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
open Duality
namespace HC
variable {r : Bool}

theorem pull_mul (a : Operation) (b : Bool) (p q : ComplexPair.{u} n) :
    pull a b (p*q) = pull a b p * pull a b q := by
  cases b
  · exact compose a p q
  exact (congrArg (Duality.act a) (bar_mul p q)).trans (compose a _ _)

theorem pull_one (a : Operation) (b : Bool) : pull a b (1 : ComplexPair.{u} n) = 1 := by
  have h := pull_mul a b (1 : ComplexPair.{u} n) 1
  rw [one_mul] at h
  exact mul_left_cancel ((mul_one _).trans h).symm

theorem pull_continuous (a : Operation) (b : Bool) :
    Continuous (pull (n:=n) a b : ComplexPair.{u} n → _) := by
  have hc : Continuous (switch b : ComplexPair.{u} n → _) := by
    cases b
    · exact continuous_id
    have h : Continuous (Units.map (starRingEnd ℂ).toMonoidHom : ℂˣ → ℂˣ) :=
      Units.continuous_iff.mpr
        ⟨continuous_star.comp Units.continuous_val,continuous_star.comp Units.continuous_coe_inv⟩
    exact ((FormTests.gl_map (starRingEnd ℂ) continuous_star).comp continuous_fst).prodMk
      (h.comp continuous_snd)
  cases a
  · exact hc
  · change Continuous (fun p : ComplexPair.{u} n ↦ ((switch b p).1,
        GeneralLinearGroup.det (switch b p).1 / (switch b p).2))
    simp only [div_eq_mul_inv]
    exact hc.fst.prodMk ((FormTests.gl_det.comp hc.fst).mul hc.snd.inv)
  exact ((FormTests.gl_scalar.comp hc.snd).mul hc.fst).prodMk hc.snd.inv

theorem cartan_bar (p : ComplexPair.{u} n) :
    cartan (conjugation p) = conjugation (cartan p) := by
  refine Prod.ext ?_ ?_
  · exact Units.ext (Matrix.ext fun _ _ ↦ rfl)
  exact (map_inv (Units.map (starRingEnd ℂ).toMonoidHom) p.2).symm

theorem pull_bar (a : Operation) (b : Bool) (p : ComplexPair.{u} n) :
    conjugation (pull a b p) = pull a b (conjugation p) := by
  cases b <;> exact (natural a (starRingEnd ℂ) _).symm

theorem pull_compact (a : Operation) (b : Bool) (p : ComplexPair.{u} n)
    (h : cartan p = conjugation p) : cartan (pull a b p) = conjugation (pull a b p) := by
  rw [pull_bar,Duality.pull,Duality.pull,← commutes_cartan]
  cases b
  · exact congrArg (Duality.act a) h
  exact congrArg (Duality.act a) ((cartan_bar p).trans (congrArg conjugation h))

def over (r : Bool) (p : ComplexPair.{u} n) := r = true → conjugation p = p

theorem over_pull {p : ComplexPair.{u} n} (a : Operation) (b : Bool) (h : over r p) :
    over r (pull a b p) :=
  fun e ↦ (pull_bar _ _ _).trans (congrArg (pull a b) (h e))

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.HC.pull_continuous
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.HC.pull_compact

end


-- JrAutoHCOperators
section


/-! # The compact and derived tests under the product automorphisms -/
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
open Duality
namespace HC
variable {r : Bool}

/-- The compact group and the real one-parameter subgroups of
GLₙ(F) × Fˣ, with F equal to ℝ or ℂ. -/
structure Rotation (r : Bool) (n : ℕ) where
  point : ComplexPair.{u} n
  field : over r point
  compact : cartan point = conjugation point

structure Line (r : Bool) (n : ℕ) where
  path : ℝ → ComplexPair.{u} n
  field : ∀ t, over r (path t)
  cont : Continuous path
  start : path 0 = 1
  add : ∀ t u, path (t+u) = path t * path u

inductive Test (r : Bool) (n : ℕ)
| rotate (k : Rotation.{u} r n)
| derive (l : Line.{u} r n)

def Test.move (a : Operation) (b : Bool) : Test.{u} r n → Test.{u} r n
| .rotate k => .rotate ⟨pull a b k.point,over_pull _ _ k.field,pull_compact _ _ _ k.compact⟩
| .derive l => .derive ⟨fun t ↦ pull a b (l.path t),fun t ↦ over_pull _ _ (l.field t),
    (pull_continuous a b).comp l.cont,(congrArg _ l.start).trans (pull_one a b),
    fun t u ↦ (congrArg _ (l.add t u)).trans (pull_mul _ _ _ _)⟩

theorem Test.twice (a : Operation) (b : Bool) (d : Test.{u} r n) :
    Test.move a b (Test.move a b d) = d := by
  cases d with
  | rotate k =>
    cases k
    simp [Test.move,pull_twice]
  | derive l =>
    cases l
    simp [Test.move,pull_twice]

abbrev Fibres.{a} (n : ℕ) := ComplexPair.{a} n → ℂ

def follows (d : Test.{u} r n) (f g : Fibres.{u} n) : Prop :=
  match d with
  | .rotate k => ∀ p, f (p*k.point) = g p
  | .derive l => ∀ p, HasDerivAt (fun t ↦ f (p*l.path t)) (g p) 0

theorem follows.pull {f g : Fibres.{u} n} {d : Test.{u} r n}
    (a : Operation) (b : Bool) (h : follows (Test.move a b d) f g) :
    follows d (f ∘ Duality.pull a b) (g ∘ Duality.pull a b) := by
  cases d with
  | rotate k =>
    intro p
    simp only [Function.comp_apply,pull_mul]
    exact h _
  | derive l =>
    intro p
    simp only [Function.comp_apply,pull_mul]
    exact h _

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.HC.Test.twice
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.HC.follows.pull

end


-- JrAutoHCDomain
section


/-! # The common domain for right translation and Lie derivatives -/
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
open Duality
namespace HC
variable {r : Bool}

variable {f g f' g' : Fibres.{u} n} {d : Test.{u} r n}

theorem follows.unique (h : follows d f g) (h' : follows d f g') : g = g' := by
  cases d
  · exact funext fun p ↦ (h p).symm.trans (h' p)
  exact funext fun p ↦ (h p).unique (h' p)

theorem follows.zero (d : Test.{u} r n) : follows d 0 0 := by
  cases d
  · exact fun _ ↦ rfl
  exact fun _ ↦ hasDerivAt_const (0 : ℝ) (0 : ℂ)

theorem follows.add (h : follows d f g) (h' : follows d f' g') :
    follows d (f+f') (g+g') := by
  cases d
  · exact fun p ↦ congrArg₂ (· + ·) (h p) (h' p)
  exact fun p ↦ (h p).add (h' p)

theorem follows.smul (h : follows d f g) (c : ℂ) : follows d (c • f) (c • g) := by
  cases d
  · exact fun p ↦ congrArg (c * ·) (h p)
  exact fun p ↦ (h p).const_mul c

def stable (r : Bool) (W : Submodule ℂ (Fibres.{u} n)) :=
  ∀ f ∈ W, ∀ d : Test.{u} r n, ∃ g ∈ W, follows d f g

def domain.{a} (r : Bool) (n : ℕ) : Submodule ℂ (Fibres.{a} n) :=
  Submodule.span ℂ {f | ∃ W, stable r W ∧ f ∈ W}

theorem stable.le {W : Submodule ℂ (Fibres.{u} n)} (h : stable r W) :
    W ≤ domain.{u} r n :=
  fun _ hf ↦ Submodule.subset_span ⟨_,h,hf⟩

theorem stable_domain (r : Bool) (n : ℕ) : stable r (domain.{u} r n) := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨W,hW,hf⟩ := hf
    intro d
    obtain ⟨g,hg,h⟩ := hW _ hf d
    exact ⟨_,hW.le hg,h⟩
  | zero => exact fun d ↦ ⟨_,Submodule.zero_mem _,follows.zero d⟩
  | add x y _ _ hx hy =>
    intro d
    obtain ⟨f,hf,h₁⟩ := hx d
    obtain ⟨g,hg,h₂⟩ := hy d
    exact ⟨_,Submodule.add_mem _ hf hg,h₁.add h₂⟩
  | smul c x _ hx =>
    intro d
    obtain ⟨f,hf,h⟩ := hx d
    exact ⟨_,Submodule.smul_mem _ c hf,h.smul c⟩

def precomp (a : Operation) (b : Bool) : Fibres.{u} n →ₗ[ℂ] Fibres.{u} n where
  toFun f := f ∘ pull a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem domain_preserved (a : Operation) (b : Bool) :
    (domain.{u} r n).map (precomp a b) ≤ domain.{u} r n := by
  apply stable.le
  rintro _ ⟨f,hf,rfl⟩ d
  obtain ⟨g,hg,h⟩ := stable_domain _ _ _ hf (Test.move a b d)
  exact ⟨_,⟨g,hg,rfl⟩,follows.pull a b h⟩

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.HC.stable_domain
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.HC.domain_preserved

end


-- JrAutoHCAlgebra
section


/-! # The algebra generated by compact operators and infinitesimal actions -/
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
open Duality
namespace HC
variable {r : Bool}

abbrev AlgebraOf.{a} (r : Bool) (n : ℕ) :=
  FreeAlgebra Coefficient.{a} (Test.{a} r n)

variable {V W : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
  [AddCommGroup W] [Module Coefficient.{u} W]

abbrev Operators.{a} (r : Bool) (n : ℕ) (V : Type a) [AddCommGroup V]
    [Module Coefficient.{a} V] := Test.{a} r n → Module.End Coefficient.{a} V

def action (D : Operators.{u} r n V) : Module (AlgebraOf.{u} r n) V :=
  Module.compHom V (FreeAlgebra.lift Coefficient.{u} D).toRingHom

variable {D : Operators.{u} r n V} {E : Operators.{u} r n W}

def lift (D : Operators.{u} r n V) (E : Operators.{u} r n W)
    (f : V →ₗ[Coefficient.{u}] W) (h : ∀ d x, f (D d x) = E d (f x)) :
    letI := action D
    letI := action E
    V →ₗ[AlgebraOf.{u} r n] W := by
  letI := action D
  letI := action E
  refine { f.toAddHom with map_smul' := ?_ }
  intro c x
  change f (FreeAlgebra.lift Coefficient.{u} D c x) = FreeAlgebra.lift Coefficient.{u} E c (f x)
  induction c using FreeAlgebra.induction generalizing x with
  | grade0 c =>
    rw [AlgHom.commutes,AlgHom.commutes]
    exact map_smul f c x
  | grade1 d => rw [FreeAlgebra.lift_ι_apply,FreeAlgebra.lift_ι_apply,h]
  | mul a b ha hb => rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,ha,hb]
  | add a b ha hb =>
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,ha,hb]

instance domainModule : Module Coefficient.{u} (domain.{u} r n) :=
  Module.compHom _ (ULift.ringEquiv : Coefficient.{u} ≃+* ℂ).toRingHom

theorem obtains (d : Test.{u} r n) (f : domain.{u} r n) :
    ∃ g : domain.{u} r n, follows d f.val g.val := by
  obtain ⟨g,hg,h⟩ := stable_domain _ _ _ f.prop d
  exact ⟨⟨g,hg⟩,h⟩

def regular (r : Bool) (n : ℕ) : Operators.{u} r n (domain.{u} r n) :=
  fun d ↦
    { toFun := fun f ↦ (obtains d f).choose
      map_add' := fun f g ↦ Subtype.ext ((obtains d (f+g)).choose_spec.unique
        ((obtains d f).choose_spec.add (obtains d g).choose_spec))
      map_smul' := fun c f ↦ Subtype.ext ((obtains d (c • f)).choose_spec.unique
        ((obtains d f).choose_spec.smul c.down)) }

theorem regular_spec (d : Test.{u} r n) (f : domain.{u} r n) :
    follows d f.val (regular r n d f).val :=
  (obtains d f).choose_spec

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.HC.lift
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.HC.regular_spec

end


-- JrAutoHCSimplicity
section


/-! # Irreducibility and equivalence in generator coordinates -/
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
open Duality
namespace HC
variable {r : Bool}

variable {V W : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
  [AddCommGroup W] [Module Coefficient.{u} W]
  {D : Operators.{u} r n V} {E : Operators.{u} r n W}

def irreducible (D : Operators.{u} r n V) : Prop :=
  Nontrivial V ∧ ∀ U : Submodule Coefficient.{u} V,
    (∀ d, ∀ x ∈ U, D d x ∈ U) → U = ⊥ ∨ U = ⊤

def related (D : Operators.{u} r n V) (E : Operators.{u} r n W) : Prop :=
  ∃ f : V ≃ₗ[Coefficient.{u}] W, ∀ d x, f (D d x) = E d (f x)

theorem letter (D : Operators.{u} r n V) (d : Test.{u} r n) (x : V) :
    letI := action D
    (FreeAlgebra.ι Coefficient.{u} d) • x = D d x :=
  DFunLike.congr_fun (FreeAlgebra.lift_ι_apply D d) x

theorem scalar (D : Operators.{u} r n V) (c : Coefficient.{u}) (x : V) :
    letI := action D
    (algebraMap Coefficient.{u} (AlgebraOf.{u} r n) c) • x = c • x :=
  DFunLike.congr_fun ((FreeAlgebra.lift Coefficient.{u} D).commutes c) x

theorem irreducible.simple (h : irreducible D) :
    letI := action D
    IsSimpleModule (AlgebraOf.{u} r n) V := by
  letI := action D
  haveI := h.1
  refine { eq_bot_or_eq_top := fun U ↦ ?_ }
  let L : Submodule Coefficient.{u} V :=
    { U.toAddSubmonoid with
      smul_mem' := fun c x hx ↦ (scalar D c x) ▸ U.smul_mem _ hx }
  have hl (d : Test.{u} r n) (x : V) (hx : x ∈ L) : D d x ∈ L := by
    rw [← letter D d x]
    exact U.smul_mem _ hx
  rcases h.2 L hl with he|he
  · exact Or.inl (Submodule.ext fun x ↦ SetLike.ext_iff.mp he x)
  exact Or.inr (Submodule.ext fun x ↦ SetLike.ext_iff.mp he x)

theorem related_of_linear (D : Operators.{u} r n V) (E : Operators.{u} r n W)
    (h : letI := action D
         letI := action E
         Nonempty (V ≃ₗ[AlgebraOf.{u} r n] W)) : related D E := by
  letI := action D
  letI := action E
  obtain ⟨f⟩ := h
  refine ⟨{ f.toAddEquiv with map_smul' := ?_ },?_⟩
  · intro c x
    change f (c • x) = c • f x
    rw [← scalar D c x,map_smul,scalar E]
  intro d x
  change f (D d x) = E d (f x)
  rw [← letter D d x,map_smul,letter E]

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.HC.related_of_linear
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.HC.irreducible.simple

end


-- JrAutoHCPackets
section


/-! # Packets and the pullback of a local Harish-Chandra module -/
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
open Duality
namespace HC
variable {r : Bool}

open LocalModule
attribute [local instance] Model.ring Model.action

/-- Local Langlands in Harish-Chandra module coordinates. Parameters
are recorded only on the complex Weil group, so uniqueness here is
in the direction from modules to parameter classes. -/
structure Packets.{a} (r : Bool) (n : ℕ) where
  represents : ∀ {V : Type a} [AddCommGroup V] [Module Coefficient.{a} V],
    Operators.{a} r n V → (ℂˣ →* Dual n) → Prop
  simple : ∀ {V : Type a} [AddCommGroup V] [Module Coefficient.{a} V]
    (D : Operators.{a} r n V) (P : ℂˣ →* Dual n), represents D P → irreducible D
  unique : ∀ {V W : Type a} [AddCommGroup V] [Module Coefficient.{a} V]
    [AddCommGroup W] [Module Coefficient.{a} W]
    (D : Operators.{a} r n V) (E : Operators.{a} r n W) (P Q : ℂˣ →* Dual n),
    represents D P → represents E Q → related D E → equivalent P Q

namespace Packets
variable (B : Packets.{u} r n)

def carries (M : Type u) [AddCommGroup M] [Module (AlgebraOf.{u} r n) M]
    (P : ℂˣ →* Dual n) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module Coefficient.{u} V)
    (D : Operators.{u} r n V), B.represents D P ∧
    letI := action D
    Nonempty (V ≃ₗ[AlgebraOf.{u} r n] M)

def model : Model.{u} n where
  R := AlgebraOf.{u} r n
  ambient := domain.{u} r n
  action := action (regular r n)
  carries := B.carries
  simple := by
    rintro M _ _ P ⟨V,_,_,D,hD,⟨f⟩⟩
    letI := action D
    haveI := (B.simple _ _ hD).simple
    exact IsSimpleModule.congr f.symm
  unique := by
    rintro M N _ _ _ _ P Q ⟨V,_,_,D,hD,⟨f⟩⟩ ⟨W,_,_,E,hE,⟨g⟩⟩ ⟨h⟩
    letI := action D
    letI := action E
    exact B.unique D E P Q hD hE (related_of_linear D E ⟨f.trans (h.trans g.symm)⟩)

/-- The automorphism rule for an actual local module. The formula
does not specify a function model or any global embedding. -/
def natural : Prop :=
  ∀ (a : Operation) (b : Bool), (a ≠ .fixed ∨ b = true) → (b = true → r = false) →
    Pinned.{u} n a (Duality.transpose a) b →
    ∀ {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
      (D : Operators.{u} r n V) (P : ℂˣ →* Dual n), B.represents D P →
        B.represents (D ∘ Test.move a b) (dualProjection r (Duality.transpose a) b P)

end Packets

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.HC.Packets.model

end
