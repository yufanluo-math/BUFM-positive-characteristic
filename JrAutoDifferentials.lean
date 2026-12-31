import JrAutoArchAdmissible



/-! # Full infinitesimal operators and uniform growth at each finite level -/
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
/-- The infinitesimal action in the module of classical forms. All
central lines and all determinant-one arcs are included. -/
def generators (X : ClassicalSpace K n) : Set (Module.End Coefficient.{u} X.V) :=
  {D | ∃ (a : ScalarLine K) (r : Arc K n), ∀ x : X.V, firstDerivative a r x.val (D x).val}

def enveloping (X : ClassicalSpace K n) :=
  Algebra.adjoin Coefficient.{u} (generators X)

def constantLine (K : Type u) [Field K] [NumberField K] : ScalarLine K :=
  ⟨fun _ ↦ 1,continuous_const,rfl,fun _ _ ↦ (one_mul _).symm⟩

variable (X : ClassicalSpace K n)

theorem tangent_generator (r : Arc K n) :
    X.discrete.toMinimal.direction r ∈ generators X := by
  refine ⟨constantLine K,r,fun x d g ↦ ?_⟩
  change HasDerivAt
    (fun t ↦ (x.val ((d * r.path t) * Adelic.scalar n (1 : (realRing K)ˣ)) g).down)
    _ 0
  simp only [map_one,mul_one]
  exact (X.discrete.toMinimal.derive r x).choose_spec d g

theorem full_enveloping : enveloping X = X.differentialAlgebra := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro D ⟨a,r,hD⟩
    obtain ⟨ω,hω⟩ := X.central
    let c := complexLift.{u} (deriv (scalarValue ω a) 0)
    have he : D = algebraMap Coefficient.{u} (Module.End Coefficient.{u} X.V) c +
        X.discrete.toMinimal.direction r := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext d g
      exact ULift.ext _ _ ((hD x d g).unique
        (derivative_formula (X:=X.ordinary) hω a r x d g))
    rw [he]
    exact X.differentialAlgebra.add_mem (X.differentialAlgebra.algebraMap_mem c)
      (Algebra.subset_adjoin ⟨r,rfl⟩)
  apply Algebra.adjoin_le
  rintro _ ⟨r,rfl⟩
  exact Algebra.subset_adjoin (tangent_generator X r)

theorem images_bounded (hb : X.UniformBounds)
    (D : Module.End Coefficient.{u} X.V) (x : X.V) :
    ∃ B : ℝ, ∀ g : Point K n, ‖(value (D x).val g).down‖ ≤ B :=
  hb (D x)

theorem fixed_under_enveloping (L : FiniteLevel K n)
    (D : Module.End Coefficient.{u} X.V) (hd : D ∈ enveloping X)
    (x : X.V) (hx : x ∈ atLevel X L) : D x ∈ atLevel X L := by
  rw [full_enveloping X] at hd
  intro g
  exact (DFunLike.congr_fun (X.differential_commutes D hd g.val).symm.eq x).trans
    (congrArg D (hx g))

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.tangent_generator
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.full_enveloping
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.images_bounded
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.fixed_under_enveloping
