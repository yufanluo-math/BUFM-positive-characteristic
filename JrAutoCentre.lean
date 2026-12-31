import JrAutoDifferentials



/-! # The commutative algebra of invariant differential operators in a cusp module -/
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
def biInvariant (X : ClassicalSpace K n) :
    Subalgebra Coefficient.{u} (Module.End Coefficient.{u} X.V) :=
  enveloping X ⊓ Subalgebra.centralizer Coefficient.{u}
    ((enveloping X : Set _) ∪ Set.range X.discrete.toMinimal.rotate)

variable (X : ClassicalSpace K n)

theorem centralizes (z : biInvariant X) (D : Module.End Coefficient.{u} X.V)
    (hd : D ∈ enveloping X ∨ D ∈ Set.range X.discrete.toMinimal.rotate) :
    Commute z.val D :=
  ((Subalgebra.mem_centralizer_iff _).mp z.prop.2 _ hd).symm

private def asCommRing {R V : Type u} [Field R] [AddCommGroup V] [Module R V]
    (B : Subalgebra R (Module.End R V)) (h : ∀ z w : B, Commute z.val w.val) : CommRing B where
  __ := inferInstanceAs (Ring B)
  mul_comm z w := Subtype.ext (h z w).eq

instance : CommRing (biInvariant X) :=
  asCommRing (biInvariant X) fun z w ↦ centralizes X z w.val (Or.inl w.prop.1)

theorem acts_centrally : X.centralOperators (Z:=↥(biInvariant X)) (biInvariant X).val := by
  intro z
  rw [← full_enveloping X]
  exact ⟨z.prop.1,fun D hd ↦ centralizes X z D (Or.inl hd),
    fun k ↦ centralizes X z _ (Or.inr ⟨k,rfl⟩)⟩

theorem central_ideal (hi : X.commonIdeal) :
    ∃ I : Ideal (biInvariant X), FiniteDimensional Coefficient.{u} (biInvariant X ⧸ I) ∧
      ∀ m : ℕ, m ≠ 0 → ∀ z ∈ I ^ m, ∀ x : X.V, z.val x = 0 := by
  obtain ⟨I,hf,_,he⟩ := hi (biInvariant X) (biInvariant X).val (acts_centrally X)
  exact ⟨I,hf,fun _ hm z hz ↦ he z (Ideal.pow_le_self hm hz)⟩

theorem central_image {Z : Type u} [CommRing Z] [Algebra Coefficient.{u} Z]
    (ρ : Z →ₐ[Coefficient.{u}] Module.End Coefficient.{u} X.V)
    (h : ∀ z, ρ z ∈ enveloping X ∧
      (∀ D ∈ enveloping X, Commute (ρ z) D) ∧
      ∀ k, Commute (ρ z) (X.discrete.toMinimal.rotate k)) :
    ∃ f : Z →ₐ[Coefficient.{u}] biInvariant X, ∀ z, (f z).val = ρ z := by
  refine ⟨ρ.codRestrict (biInvariant X) ?_,fun _ ↦ rfl⟩
  intro z
  refine ⟨(h z).1,(Subalgebra.mem_centralizer_iff _).mpr ?_⟩
  rintro D (hd|⟨k,rfl⟩)
  · exact ((h z).2.1 D hd).symm.eq
  exact ((h z).2.2 k).symm.eq

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.acts_centrally
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.central_ideal
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.central_image
