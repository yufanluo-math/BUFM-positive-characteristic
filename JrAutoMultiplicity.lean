import CoreBatch16145



/-! # Removing unitary normalization and deriving multiplicity one for maps -/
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
variable {X : IntegralSpace K n} {T : X.V →ₗ[Coefficient.{u}] Form K n}
    {Z : UnitaryParameters.{u}}

theorem endomorphism (t : CuspMap X T) (h : LinearMap.range T ≤ X.V) :
    ∃ c : Coefficient.{u}, T = c • X.V.subtype := by
  let f : Module.End Coefficient.{u} X.V := T.codRestrict X.V (fun x ↦ h ⟨x,rfl⟩)
  have hf (g : FiniteGL K n) : Commute f (X.minimal.space.action g) :=
    LinearMap.ext fun x ↦ Subtype.ext (t.finite g x)
  have hk (k : Adelic.unitary K n) : Commute f (X.minimal.rotate k) :=
    LinearMap.ext fun x ↦ Subtype.ext (t.compact k x)
  have hd (r : Arc K n) : Commute f (X.minimal.direction r) :=
    LinearMap.ext fun x ↦ Subtype.ext (uniqueDerivative (t.derived r x)
      (X.minimal.derive r (f x)).choose_spec)
  obtain ⟨c,hc⟩ := X.read.scalar f hf hk hd
  exact ⟨c,LinearMap.ext fun x ↦ congrArg Subtype.val (DFunLike.congr_fun hc x)⟩

theorem Shalika.scalar (S : Shalika.{u}) (U : Z.Laws)
    (t : CuspMap X T) (hx : OnUnitarySpectrum X.read) :
    ∃ c : Coefficient.{u}, T = c • X.V.subtype := by
  by_cases ht : T = 0
  · exact ⟨0,ht.trans (zero_smul _ _).symm⟩
  obtain ⟨ω,hω,hu⟩ := hx
  have he := S.equal U hω (map_central t hω) hu (image_commutes t ht)
  exact endomorphism t (le_of_eq he.symm)

private theorem span_line {R V : Type u} [Field R] [AddCommGroup V] [Module R V]
    (S : Submodule R V) (x : V) (hx : x ∈ S) (h : S ≤ Submodule.span R {x}) :
    Module.rank R S ≤ 1 :=
  (rank_submodule_le_one_iff S).mpr ⟨x,hx,h⟩

theorem Shalika.multiplicity (S : Shalika.{u}) (U : Z.Laws) : multiplicityOne.{u} := by
  intro F _ _ r X _
  refine span_line (cuspHom X) X.V.subtype (identity_map X) ?_
  apply Submodule.span_le.mpr
  intro T hT
  let D := normalizeBy X.read
  obtain ⟨c,hc⟩ := S.scalar U (cusp_twist D T hT) (normalized X.read)
  apply Submodule.mem_span_singleton.mpr
  refine ⟨c,LinearMap.ext ?_⟩
  intro x
  have he := DFunLike.congr_fun hc (Unitarize.equiv X.read D x)
  rw [eval_twist] at he
  apply (Change.character D).pullback.injective
  rw [LinearMap.smul_apply,map_smul]
  exact he.symm

theorem Shalika.matrices (S : Shalika.{u}) {A : InfinityData.{u}}
    (U : A.characters.SpectrumLaws) (js : JacquetShalika.{u}) : MatrixIndependence.{u} :=
  ⟨S.multiplicity U.arithmetic.proper.simple.scalar.spectral.laws.full.full.full.full.unitary,
    js.matrices⟩

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.endomorphism
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Shalika.multiplicity
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Shalika.matrices
