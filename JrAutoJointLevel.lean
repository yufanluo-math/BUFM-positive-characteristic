import JrAutoMultiplicity



/-! # A common finite place level from one simple compact type -/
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
open CompactFamily

variable {X : ClassicalSpace K n} {E : Type u}
    [AddCommGroup E] [Module Coefficient.{u} E]
    {b : J K n →* Module.End Coefficient.{u} E}

abbrev JointHom (X : ClassicalSpace K n) (b : J K n →* Module.End Coefficient.{u} E) :=
  intertwiners (atAdele X) (fun j g ↦ g * CompactFamily.inside j) b

abbrev atLevel (X : ClassicalSpace K n) (L : FiniteLevel K n) :=
  FixSpace (X.discrete.toMinimal.space.action.comp L.product.subtype)

theorem joint_injective (hb : simple b) {T : JointHom X b} (ht : T ≠ 0) :
    Function.Injective T.val := by
  have hs : stable b (LinearMap.ker T.val) := by
    intro j z hz
    apply LinearMap.mem_ker.mpr
    apply atAdele_separates
    intro g
    rw [T.property,LinearMap.mem_ker.mp hz,map_zero]
  apply LinearMap.ker_eq_bot.mp
  exact (hb _ hs).resolve_right fun e ↦ ht (Subtype.ext (LinearMap.ker_eq_top.mp e))

theorem finite_action (T : JointHom X b) (g : FiniteLevel.Basics K n) (z : E) :
    T.val (b (1,g) z) = X.discrete.toMinimal.space.action g.val (T.val z) := by
  apply Subtype.ext
  funext d a
  have h := T.property (1,g) z (d,a)
  change (T.val (b (1,g) z)).val d a = (T.val z).val (d*1) (a * g.val) at h
  rwa [mul_one] at h

theorem common_level (T : E →ₗ[Coefficient.{u}] X.V)
    [FiniteDimensional Coefficient.{u} E] :
    ∃ L : FiniteLevel K n, L.product ≤ FiniteLevel.Basics K n ∧
      ∀ z, T z ∈ atLevel X L := by
  let s := Module.finBasis Coefficient.{u} E
  have h (A : Finset (Fin (finrank Coefficient.{u} E))) :
      ∃ L : FiniteLevel K n, L.product ≤ FiniteLevel.Basics K n ∧
        ∀ i ∈ A, T (s i) ∈ atLevel X L := by
    induction A using Finset.induction_on with
    | empty => exact ⟨FiniteLevel.standard K n,le_rfl,by simp⟩
    | @insert i A _ ih =>
      obtain ⟨L,hL,hl⟩ := ih
      obtain ⟨P,hp⟩ := X.smooth (T (s i))
      refine ⟨meet L P,fun _ hg ↦ hL (mem_meet hg).1,?_⟩
      intro j hj g
      rcases Finset.mem_insert.mp hj with rfl | ha
      · exact hp g.val (mem_meet g.prop).2
      exact hl j ha ⟨g.val,(mem_meet g.prop).1⟩
  obtain ⟨L,hL,hf⟩ := h Finset.univ
  refine ⟨L,hL,fun z g ↦ ?_⟩
  have he : (X.discrete.toMinimal.space.action g.val).comp T = T := by
    apply s.ext
    exact fun i ↦ hf i (Finset.mem_univ i) g
  exact DFunLike.congr_fun he z

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.joint_injective
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.common_level
