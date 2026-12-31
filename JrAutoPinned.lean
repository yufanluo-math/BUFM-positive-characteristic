import CoreBatch16157



/-! # The maps on the pinned torus and the dual cocharacter lattice -/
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
namespace Duality
universe v
open FormTests.Pivot
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {R : Type u} [CommRing R]

theorem fixes_derived (a : Operation) (g : GL ι R) (hg : GeneralLinearGroup.det g = 1) :
    act a (g,1) = (g,1) := by
  cases a <;> simp [act,hg]

abbrev Lattice (ι : Type v) := (ι → ℤ) × ℤ

def weight : Operation → Lattice ι → Lattice ι
| .fixed, x => x
| .tensor, x => (x.1, (∑ i, x.1 i) - x.2)
| .central, x => (fun i ↦ x.1 i + x.2,-x.2)

def pairing (x y : Lattice ι) := (∑ i, x.1 i * y.1 i) + x.2 * y.2

theorem transpose_identity (a : Operation) (x y : Lattice ι) :
    pairing (weight a x) y = pairing x (weight (transpose a) y) := by
  cases a <;> simp only [pairing,weight,transpose,sub_mul,mul_sub,add_mul,mul_add,Finset.sum_add_distrib,
    Finset.sum_mul,Finset.mul_sum] <;> ring

omit [DecidableEq ι] in
theorem roots (a : Operation) (x : Lattice ι) (i j : ι) :
    (weight a x).1 i - (weight a x).1 j = x.1 i - x.1 j := by
  cases a <;> simp [weight]

def cocharacter (x : Lattice ι) (t : Rˣ) : Pair ι R :=
  (FormTests.Pivot.diag (fun i ↦ t ^ x.1 i),t ^ x.2)

private theorem prod_z (f : ι → ℤ) (t : Rˣ) (s : Finset ι) :
    ∏ i ∈ s, t ^ f i = t ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [Finset.prod_insert h,Finset.sum_insert h,ih,_root_.zpow_add]

theorem diagonal_det (f : ι → Rˣ) : GeneralLinearGroup.det (FormTests.Pivot.diag f) =
    ∏ i, f i := by
  apply Units.ext
  change (Matrix.diagonal (fun i ↦ (f i).val)).det = _
  rw [Matrix.det_diagonal,Units.coe_prod]

theorem on_torus (a : Operation) (x : Lattice ι) (t : Rˣ) :
    act a (cocharacter x t) = cocharacter (weight a x) t := by
  cases a with
  | fixed => rfl
  | tensor =>
    simp only [cocharacter,act,weight,diagonal_det,prod_z,_root_.zpow_sub,div_eq_mul_inv]
  | central =>
    have he (u : Rˣ) : centre ι u = FormTests.Pivot.diag (fun _ ↦ u) := Units.ext rfl
    simp only [act,cocharacter,weight,he,← map_mul,_root_.zpow_neg]
    refine Prod.ext ?_ rfl
    apply congrArg FormTests.Pivot.diag
    funext i
    rw [Pi.mul_apply,_root_.zpow_add,mul_comm]

end Duality

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.fixes_derived
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.on_torus
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.transpose_identity
