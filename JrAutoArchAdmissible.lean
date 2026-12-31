import JrAutoJointLevel



/-! # From admissibility at finite level to the vector-by-vector adelic assertion -/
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

theorem all_at_one_level (hb : simple b) [FiniteDimensional Coefficient.{u} E] :
    ∃ L : FiniteLevel K n, L.product ≤ FiniteLevel.Basics K n ∧
      ∀ T : JointHom X b, ∀ z, T.val z ∈ atLevel X L := by
  by_cases h : ∀ T : JointHom X b, T = 0
  · refine ⟨FiniteLevel.standard K n,le_rfl,fun T z ↦ ?_⟩
    rw [h T]
    exact Submodule.zero_mem _
  push_neg at h
  obtain ⟨T,ht⟩ := h
  obtain ⟨L,hL,hf⟩ := common_level (X:=X) T.val
  refine ⟨L,hL,fun U z g ↦ ?_⟩
  let a : FiniteLevel.Basics K n := ⟨g.val,hL g.prop⟩
  have he : b (1,a) z = z := joint_injective hb ht ((finite_action T a z).trans (hf z g))
  exact (finite_action U a z).symm.trans (congrArg U.val he)

def arch_eval (X : ClassicalSpace K n) (L : FiniteLevel K n) (g : Point K n) :
    atLevel X L →ₗ[Coefficient.{u}] Coefficient.{u} :=
  (atAdele X g).comp (atLevel X L).subtype

def arch_right (k : Adelic.unitary K n) (g : Point K n) := g * CompactFamily.inside (k,1)

def atInfinity (b : J K n →* Module.End Coefficient.{u} E) :
    Adelic.unitary K n →* Module.End Coefficient.{u} E :=
  b.comp (MonoidHom.inl _ _)

def restrictHom {L : FiniteLevel K n}
    (hs : ∀ T : JointHom X b, ∀ z, T.val z ∈ atLevel X L) :
    JointHom X b →ₗ[Coefficient.{u}] intertwiners (V:=↥(atLevel X L)) (I:=Point K n) (arch_eval X L) arch_right (atInfinity b) where
  toFun T := ⟨T.val.codRestrict (atLevel X L) (hs T),fun k z g ↦ T.prop (k,1) z g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_injective {L : FiniteLevel K n}
    (hs : ∀ T : JointHom X b, ∀ z, T.val z ∈ atLevel X L) :
    Function.Injective (restrictHom hs) := by
  intro T U h
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Subtype.val h) z)

def ArchAdmissible (X : ClassicalSpace K n) : Prop :=
  ∀ L : FiniteLevel K n, L.product ≤ FiniteLevel.Basics K n →
    onSimple (arch_eval X L) arch_right (fun f ↦ Continuous fun j ↦ (f j).down)

private theorem subfinite {R G V I D N : Type u} [Field R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup D] [Module R D] [FiniteDimensional R D]
    [AddCommGroup N] [Module R N] (T : Submodule R (D →ₗ[R] N)) (eval : I → V →ₗ[R] R) (act : G → I → I)
    (P : (G → R) → Prop) (ρ : G →* Module.End R D) (h : onSimple eval act P)
    (hc : coefficients P ρ) (f : T →ₗ[R] intertwiners eval act ρ)
    (hi : Function.Injective f) : FiniteDimensional R T := by
  haveI := CompactMultiplicity.onSimple.all eval act P h hc
  exact FiniteDimensional.of_injective f hi

theorem ArchAdmissible.full (h : ArchAdmissible X) : CompactFamily.simpleMultiplicity X := by
  intro E _ _ _ _ b hb hs
  obtain ⟨L,hL,hf⟩ := all_at_one_level (X:=X) hs
  have hc : coefficients (fun f ↦ Continuous fun j ↦ (f j).down) (atInfinity b) :=
    fun z l ↦ (hb z l).comp (continuous_id.prodMk continuous_const)
  exact subfinite (R:=Coefficient.{u}) (V:=↥(atLevel X L)) (I:=Point K n)
    (N:=↥X.V) (JointHom X b) (arch_eval X L) arch_right
    (fun f ↦ Continuous fun j ↦ (f j).down) (atInfinity b) (h L hL)
    hc (restrictHom hf) (restrict_injective hf)

theorem ArchAdmissible.types (h : ArchAdmissible X) : CompactFamily.finiteAtType X :=
  (CompactFamily.finiteAtType_iff X).mpr (CompactFamily.simpleMultiplicity.isotypic X h.full)

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.all_at_one_level
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.ArchAdmissible.types
