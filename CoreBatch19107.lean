import CoreBatch16195


-- JrAutoInfinitySum
section


/-! # Unordered infinitesimal characters and the real exponents of the residual induction -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

namespace Infinitesimal
universe a b
variable {I : Type a} {J : Type b} [Fintype I] [Fintype J]

def values (x : I → ℂ) := Finset.univ.val.map x

theorem match_block {x : I → ℂ} {y : J → ℂ} (h : values x = values y) :
    ∃ e : I ≃ J, ∀ i, y (e i) = x i := by
  have hc (z : ℂ) : Fintype.card {i // x i = z} = Fintype.card {j // y j = z} := by
    have he := congrArg (Multiset.count z) h
    rw [values,values,Multiset.count_map,Multiset.count_map] at he
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa only [Finset.card,Finset.filter_val,eq_comm] using he
  let f := fun z ↦ Fintype.equivOfCardEq (hc z)
  exact ⟨Equiv.ofFiberEquiv f,Equiv.ofFiberEquiv_map f⟩

def shifted (x : I → ℂ) (r : ℝ) := (values x).map (fun z ↦ z + (r : ℂ))

def shifts (x : I → ℂ) (b : ℕ) : Multiset ℂ :=
  Finset.univ.val.bind fun j : Fin b ↦ shifted x (((b : ℝ) - 1) / 2 - (j.val : ℝ))

theorem shifts_eq (x : I → ℂ) (b : ℕ) :
    shifts x b = values (fun j : Fin b × I ↦ x j.2 + (((b : ℂ) - 1) / 2 - (j.1.val : ℂ))) := by
  change _ = ((Finset.univ : Finset (Fin b)).val.bind fun j ↦
    (Finset.univ : Finset I).val.map (Prod.mk j)).map _
  simp only [shifts,shifted,values,Multiset.map_bind,Multiset.map_map,Function.comp_def,
    Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    Complex.ofReal_natCast]

theorem shifts_match {x : I → ℂ} {y : J → ℂ} {b : ℕ} (h : values y = shifts x b) :
    ∃ e : Fin b × I ≃ J, ∀ (j : Fin b) i, y (e (j,i)) =
      x i + (((b : ℂ)-1)/2 - (j.val : ℂ)) := by
  rw [shifts_eq] at h
  obtain ⟨e,he⟩ := match_block h.symm
  exact ⟨e,fun j i ↦ he (j,i)⟩

end Infinitesimal

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoSpehWord
section


/-! # The descending quotient of repeated copies of one local component -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

/-- One representation ring for each completion. -/
structure AtAll (Y : CuspidalData.{u}) where
  atPlace : ∀ {F : Type u} [Field F] [NumberField F] (v : Place F), ClassesAt Y v
  inputs : ∀ {F : Type u} [Field F] [NumberField F] (v : Place F), (atPlace v).Inputs

def AtAll.rings (C : AtAll Y) (ht : respectsIsomorphisms Y.correspondence) : Rings Y :=
  ⟨fun v ↦ (C.atPlace v).realize ht (C.inputs v),fun _ ↦ rfl⟩

namespace ClassesAt
variable {a m : ℕ} (R : ClassesAt Y v)

theorem speh_word (π : cusp Y K a) (m : ℕ) :
    let F := Y.factors.all K a
    R.word (fun _ ↦ a) (fun _ ↦ F.positive π) (descendingRate m)
      (fun _ ↦ F.space π v) (fun _ ↦ F.simple π v) =
      (List.ofFn fun j : Fin m ↦ R.atPower ((((m : ℤ) - 1 - 2 * j.val : ℤ) : ℝ) / 2)
        (R.atom (atCode Y π v))).prod := by
  letI : Nonempty (Ix.{u} a) := ⟨⟨⟨0,(Y.factors.all K a).positive π⟩⟩⟩
  unfold word
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  have he : -((descendingRate m (⟨j⟩ : Ix.{u} m)) : ℝ) / 2 =
      ((((m : ℤ) - 1 - 2 * j.val : ℤ) : ℝ) / 2) := by
    rw [half_rate]
    push_cast
    ring
  change R.atPower _ (R.atom _) = R.atPower _ (R.atom _)
  rw [he]
  exact congrArg (fun x ↦ R.atPower _ (R.atom x)) (raw_code (v:=v) Y π).symm

theorem from_quotient (π : cusp Y K a) (T : TensorClass K n) (hm : 0 < m)
    (D : Blocks (Ix.{u} n) (blockAt (fun _ : Ix.{u} m ↦ a)))
    (h : actualQuotient (v:=v) _ D (descendingRate m)
      (fun _ ↦ (Y.factors.all K a).space π v) (T.V v)) :
    R.quotient ((List.ofFn fun j : Fin m ↦ R.atPower ((((m : ℤ) - 1 - 2 * j.val : ℤ) : ℝ) / 2)
      (R.atom (atCode Y π v))).prod) ((T.profile Y).label v) := by
  let F := Y.factors.all K a
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,T.positive⟩⟩⟩
  exact ⟨m,n,hm,T.positive,fun _ ↦ a,fun _ ↦ F.positive π,D,descendingRate m,
    fun _ ↦ F.space π v,fun _ ↦ F.simple π v,T.V v,T.simple v,
    (R.speh_word π m).symm,T.code Y v,h⟩

end ClassesAt

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoActualResidual
section


/-! # The residual spectrum in actual smooth normalized quotients -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

open Infinitesimal

/-- One unitary cuspidal source of a discrete constituent. The order
in the finite induction uses descending real powers of the determinant.
At infinity the support of the induction is a union with multiplicity. -/
structure ResidualSource (Y : CuspidalData.{u}) (T : TensorClass K n) where
  a : ℕ
  b : ℕ
  pos : 0 < a
  length : 0 < b
  rank : a * b = n
  π : cusp Y K a
  unitary : unitaryTensor ((Y.factors.all K a).space π)
  quotient : ∀ v : Place K,
    ∃ D : Blocks (Ix.{u} n) (blockAt (fun _ : Ix.{u} b ↦ a)),
      actualQuotient (v:=v) _ D (descendingRate b)
        (fun _ ↦ (Y.factors.all K a).space π v) (T.V v)
  support : ∀ s : Emb K, values (T.inf s) =
      shifts (((catalog Y).cusps K a).infinitesimal π s) b

def discreteSpectrum (Y : CuspidalData.{u}) (μ : DiscreteSpectrum.{u}) : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {r : ℕ} (T : TensorClass F r), T ∈ μ F r →
    unitaryTensor T.V ∧ Nonempty (ResidualSource Y T)

def ResidualSource.origin {T : TensorClass K n} (S : ResidualSource Y T)
    (C : AtAll Y) (ht : respectsIsomorphisms Y.correspondence) :
    SpehOrigin Y (C.rings ht).val T where
  a := S.a
  b := S.b
  pos := S.pos
  length := S.length
  rank := S.rank
  π := S.π
  unitary := S.unitary
  quotient v := by
    obtain ⟨D,h⟩ := S.quotient v
    exact (C.atPlace v).from_quotient S.π T S.length D h
  inf s := shifts_match (S.support s)

theorem discreteSpectrum.residual {μ : DiscreteSpectrum.{u}} (h : discreteSpectrum Y μ)
    (C : AtAll Y) (ht : respectsIsomorphisms Y.correspondence) :
    residual Y (C.rings ht).val μ := by
  intro F _ _ r T hT
  obtain ⟨hu,⟨S⟩⟩ := h T hT
  exact ⟨hu,⟨S.origin C ht⟩⟩

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoInertSubquotient
section


/-! # Evaluation and compact smoothness of the spherical principal series -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

namespace TransferSatake
open BUFM.Control.Adeles.SphericalHecke
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L : Subgroup G} {V : Type u} [AddCommGroup V] [Module (ULift.{u} ℂ) V]

/-- The source of a spherical transfer is a subquotient of the
normalized unramified induction, in its smooth function model. -/
def principalPart (A : UnramifiedDatum L) (s : G →* Module.End (ULift.{u} ℂ) V) : Prop :=
  ∃ (U : Submodule (ULift.{u} ℂ) (Series.induced A.χ))
    (p : Preserved (Series.action A.χ) U) (q : U →ₗ[ULift.{u} ℂ] V),
    Function.Surjective q ∧ ∀ g x, q (p.subaction g x) = s g (q x)

theorem principalPart.evaluates {A : UnramifiedDatum L}
    {s : G →* Module.End (ULift.{u} ℂ) V}
    (h : principalPart A s) (hc : IsCompact (L : Set G)) : A.Constituent s := by
  obtain ⟨U,p,q,hq,hg⟩ := h
  let ev : U →ₗ[ULift.{u} ℂ] ULift.{u} ℂ :=
    ((LinearMap.proj 1).comp (Series.induced A.χ).subtype).comp U.subtype
  have hc' (b : A.B) (x : U) : ev (p.subaction b.val x) = A.χ b * ev x := by
    change x.val.val (1*b.val) = A.χ b * x.val.val 1
    rw [one_mul,← x.val.property.1 b 1,mul_one]
  have hs (x : U) (hx : ∀ g, ev (p.subaction g x) = 0) : x = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change x.val.val g = 0
    have he : x.val.val (1*g) = 0 := hx g
    simpa using he
  refine ⟨U,_,_,p.subaction,⟨⟨ev,hc',hs⟩⟩,?_,q,hq,hg⟩
  intro x
  obtain ⟨K,hK⟩ := Jacquet.SphericalPiece.action_smooth A.χ x.val
  exact ⟨K.toSubgroup.subgroupOf L,open_intersection hc K.isOpen,
    fun g h ↦ Subtype.ext (hK g.val h)⟩

end TransferSatake

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoDefiniteComponents
section


/-! # Independence of the realization of every definite local component -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K']
  {J : FieldView K K'} {E : Arithmetic.{u}}
  {C₀ : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
  {Q : Roster C₀ (ULift.{u} (Fin n)) J}
  [Nonempty (ULift.{u} (Fin n))] {v : Place K} {y : Place K'}
  {P : RationalChart Q} {Ξ : InertDecompositions Q}
  {W : FiniteVector Q} {C : Collection Y}
  {Ω : Set (DiscreteClass K')} {Z : Partition Ω n}

open Schur DescentPrime

open LocalLanglands.SmoothDual
namespace GlobalTransfer

abbrev Representation (Q : Roster C₀ (ULift.{u} (Fin n)) J) := Periods.Irrep Q.model.H (ULift.{u} ℂ)

structure Components (V : Representation Q) where
  part : ∀ v, localIrrep Q v
  tensor : ∀ v, Nonempty (CuspidalTensor.Factor (k:=ULift.{u} ℂ)
    (V:=(part v).space) (X:=V.space) (part v).r (fun g ↦ V.r ((Q.B.single v).inl g)))

variable {V : Representation Q}

omit [Nonempty (ULift.{u} (Fin n))] [IsGalois K K'] [NumberField K'] in
theorem Components.occurs (C : Components V) (v : Place K) :
    HasLocalMap (C.part v).r (V.r.comp (Q.B.single v).inl) := by
  obtain ⟨F⟩ := C.tensor v
  obtain ⟨x,hx⟩ := exists_ne (0 : V.space)
  obtain ⟨m,w,hw⟩ := F.on_pure (LinearMap.id : V.space →ₗ[ULift.{u} ℂ] V.space)
    (fun h₀ ↦ hx (DFunLike.congr_fun h₀ x))
  exact ⟨F.insert m,fun h ↦ hw (DFunLike.congr_fun h w),fun g z ↦ (F.act g z m).symm⟩

omit [Nonempty (ULift.{u} (Fin n))] [IsGalois K K'] [NumberField K'] in
theorem Components.unique (C : Components V) {U : localIrrep Q v}
    (h : HasLocalMap U.r (V.r.comp (Q.B.single v).inl)) : (C.part v).Equivalent U := by
  obtain ⟨_,a,f,hf⟩ := (C.occurs v).image (C.part v).simple
  obtain ⟨_,b,g,hg⟩ := h.image U.simple
  obtain ⟨r,hr⟩ := (Q.B.single v).local_unique V.simple a b
  refine ⟨(f.trans r).trans g.symm,fun y x ↦ ?_⟩
  apply g.injective
  simp only [LinearEquiv.trans_apply,g.apply_symm_apply,hg,hf,hr]

def Components.vector (C : Components V) : FiniteVector Q where
  a := 0
  dominant _ _ _ _ := le_rfl
  V := V
  parts := C.part
  localMap := C.occurs

end GlobalTransfer

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoAtTwoPlaces
section


/-! # Split and inert base change under an intertwiner of the source module -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K']
  {J : FieldView K K'} {E : Arithmetic.{u}}
  {C₀ : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
  {Q : Roster C₀ (ULift.{u} (Fin n)) J}
  [Nonempty (ULift.{u} (Fin n))] {v : Place K} {y : Place K'}
  {P : RationalChart Q} {Ξ : InertDecompositions Q}
  {W : FiniteVector Q} {C : Collection Y}
  {Ω : Set (DiscreteClass K')} {Z : Partition Ω n}

open Schur DescentPrime

open LocalLanglands.SmoothDual
namespace GlobalTransfer

open TransferSatake
variable {U U' : localIrrep Q v}

/-- The spherical principal characters of the source and target in
the standard unramified base change. Both refer to the normalized
induction in the smooth function model. -/
def sphericalPair (Ξ : InertDecompositions Q) (v : Place K) (hv : ¬ Completions.SplitAt J v)
    (U : localIrrep Q v) (y : Place K') (M : LocalSpace (panel y) (Ix.{u} n)) : Prop :=
  ∃ (a : Coordinate n) (e : Ix.{u} n ≃ Twisted.Slots n),
    principalPart ((Ξ.chart v hv).A.principal a) U.r ∧
      TransferSatake.normalized (b:=y) M (TransferSatake.row a ∘ e)

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem sphericalPair.invariant {hv : ¬ Completions.SplitAt J v}
    {T : LocalSpace (panel y) (Ix.{u} n)}
    (h : sphericalPair Ξ v hv U y T) (e : U.Equivalent U') :
    TransferSatake.baseChange Ξ v hv U' y T := by
  obtain ⟨a,b,hp,hn⟩ := h
  obtain ⟨V,_,_,r,hr,hc,q,hq,hg⟩ := hp.evaluates (Q.B.cp v)
  obtain ⟨f,hf⟩ := e
  exact ⟨a,b,⟨V,_,_,r,hr,hc,f.toLinearMap.comp q,f.surjective.comp hq,
    fun g x ↦ (congrArg f (hg g x)).trans (hf g (q x))⟩,hn⟩

omit [Nonempty (ULift.{u} (Fin n))] in
theorem at_split {hs : Completions.SplitAt J v}
    {T : LocalSpace (panel (selectedPrime J v)) (Ix.{u} n)}
    (h : linkedSpaces (v:=selectedPrime J v) T (sourceAt E hs U)) (e : U.Equivalent U') :
    linkedSpaces (v:=selectedPrime J v) T (sourceAt E hs U') := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := e
  refine ⟨f.trans g,fun t x ↦ ?_⟩
  exact (congrArg g (hf t x)).trans (hg
    ((Q.away (reference v) (by simp) hs).e.symm
      (matrixIso (Split.reverse E hs (above_selected J v)) (Ix.{u} n) t)) (f x))

end GlobalTransfer

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoInfinitesimalPair
section


/-! # Base change of infinitesimal characters and the opposite highest weight -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K']
  {J : FieldView K K'} {E : Arithmetic.{u}}
  {C₀ : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
  {Q : Roster C₀ (ULift.{u} (Fin n)) J}
  [Nonempty (ULift.{u} (Fin n))] {v : Place K} {y : Place K'}
  {P : RationalChart Q} {Ξ : InertDecompositions Q}
  {W : FiniteVector Q} {C : Collection Y}
  {Ω : Set (DiscreteClass K')} {Z : Partition Ω n}

open Schur DescentPrime

open LocalLanglands.SmoothDual
namespace GlobalTransfer

open Infinitesimal

/-- Infinitesimal base change from the compact real group. The
second multiset is the negative of the first one. -/
def paired (a : Emb K → Fin n → ℤ) (T : TensorClass K' n) : Prop :=
  ∀ σ : Emb K, values (T.inf (selected K' σ)) = values (dominantValues (a σ)) ∧
    values (T.inf (mate (selected K' σ))) = values (fun i ↦ -dominantValues (a σ) i)

omit [Nonempty (ULift.{u} (Fin n))] in
theorem reverse_weight (a : Fin n → ℤ) (i : Fin n) :
    dominantValues (opposite a) i = -dominantValues a i.rev := by
  have hi : (i.val : ℂ) + (i.rev.val : ℂ) + 1 = n := by
    exact_mod_cast (show i.val + i.rev.val + 1 = n by rw [Fin.val_rev]; omega)
  unfold dominantValues opposite Isobaric.Ranks.exponent
  rw [Int.cast_neg]
  linear_combination -hi

omit [Nonempty (ULift.{u} (Fin n))] [IsGalois K K'] in
theorem other (h : CM J) (τ : Emb K') (he : τ ≠ selected K' (under K τ)) :
    τ = mate (selected K' (under K τ)) := by
  let σ := under K τ
  let j := selected K' σ
  have hd : mate j ≠ j := by
    obtain ⟨x,hx⟩ := h.imaginary j.toRingHom
    exact fun e ↦ hx (DFunLike.congr_fun e x)
  have hc : under K (mate j) = σ := by
    apply AlgHom.ext
    intro x
    change star (selected K' σ (algebraMap K K' x)) = σ x
    rw [selected_extends]
    exact h.real σ.toRingHom x
  by_contra hne
  exact (other_half h.degree hne hc.symm).elim he hd

omit [Nonempty (ULift.{u} (Fin n))] [IsGalois K K'] in
theorem paired.weights {a : Emb K → Fin n → ℤ} {T : TensorClass K' n}
    (h : paired a T) (hc : CM J) : archType T (extendWeight K' a) := by
  intro τ
  let σ := under K τ
  by_cases he : τ = selected K' σ
  · have h₀ : values (T.inf τ) = values (dominantValues (a σ)) :=
      (congrArg (fun z ↦ values (T.inf z)) he).trans (h σ).1
    obtain ⟨e,he'⟩ := match_block h₀.symm
    exact ⟨e,fun j ↦ (he' j).trans (by rw [extendWeight,if_pos he])⟩
  have h₀ : values (T.inf τ) = values (fun i ↦ -dominantValues (a σ) i) :=
    (congrArg (fun z ↦ values (T.inf z)) (other hc τ he)).trans (h σ).2
  obtain ⟨e,he'⟩ := match_block h₀.symm
  refine ⟨(Fin.revPerm (n:=n)).trans e,fun i ↦ (he' i.rev).trans ?_⟩
  rw [extendWeight,if_neg he,reverse_weight]

end GlobalTransfer

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoIsobaricInduction
section


/-! # Realizing a normalized isobaric sum and its infinitesimal support -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K']
  {J : FieldView K K'} {E : Arithmetic.{u}}
  {C₀ : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
  {Q : Roster C₀ (ULift.{u} (Fin n)) J}
  [Nonempty (ULift.{u} (Fin n))] {v : Place K} {y : Place K'}
  {P : RationalChart Q} {Ξ : InertDecompositions Q}
  {W : FiniteVector Q} {C : Collection Y}
  {Ω : Set (DiscreteClass K')} {Z : Partition Ω n}

open Schur DescentPrime

open LocalLanglands.SmoothDual
namespace GlobalTransfer

open Infinitesimal

/-- A realization by normalized parabolic induction. -/
def inducedAt {I : Type u} [Fintype I] [LinearOrder I] {d : I → ℕ}
    (D : Blocks (Ix.{u} n) (blockAt d))
    (V : ∀ i, LocalSpace (panel v) (blockAt d i)) (W : LocalSpace (panel v) (Ix.{u} n)) : Prop :=
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  ∃ f : smoothVectors (LocalSpace.induced D 0 V) ≃ₗ[ULift.{u} ℂ] W.space,
    ∀ g x, f (Jacquet.Parabolic.translate (LocalSpace.induced D 0 V) g x) = W.r g (f x)

omit [Nonempty (ULift.{u} (Fin n))] in
theorem inducedAt.occurs {I : Type u} [Fintype I] [LinearOrder I] {d : I → ℕ}
    {D : Blocks (Ix.{u} n) (blockAt d)}
    {V : ∀ i, LocalSpace (panel v) (blockAt d i)} {W : LocalSpace (panel v) (Ix.{u} n)}
    (h : inducedAt (v:=v) D V W) : LocalSpace.subquotient (v:=v) D 0 V W := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  obtain ⟨f,hf⟩ := h
  refine ⟨⊤,fun _ _ _ ↦ Submodule.mem_top,f.toLinearMap.comp (Submodule.subtype ⊤),?_,
    fun g x ↦ hf g x.val⟩
  exact fun x ↦ ⟨⟨f.symm x,Submodule.mem_top⟩,f.apply_symm_apply x⟩

/-- One choice of the CM involution suffices to state conjugate
self-duality of the inducing representations. -/
def atConjugate (c : K ≃ₐ[ℚ] K) (T : TensorClass K n) : Prop :=
  ∀ v : Place K, matchesAlong (x:=Conjugation.moved c.toRingEquiv v) (y:=v)
    (over_moved c v).ring (T.V (Conjugation.moved c.toRingEquiv v))
    (LocalLanglands.SmoothDual.model (T.V v))

omit [Nonempty (ULift.{u} (Fin n))] in
theorem atConjugate.isSelfDual {c : K ≃ₐ[ℚ] K} {T : TensorClass K n}
    (h : atConjugate c T) (hc : ActsAsConjugation c) : T.selfDual := by
  intro s hs
  rw [Classes.unique_conjugation hs hc]
  exact h

theorem sigma_values {I : Type u} [Fintype I] (d : I → ℕ) (x : ∀ i, Fin (d i) → ℂ) :
    Finset.univ.val.bind (fun i ↦ values (x i)) =
      values (fun j : Σ i, Fin (d i) ↦ x j.1 j.2) := by
  change _ = ((Finset.univ : Finset I).val.bind fun i ↦
    (Finset.univ : Finset (Fin (d i))).val.map (Sigma.mk i)).map _
  simp only [Infinitesimal.values,Multiset.map_bind,Multiset.map_map,Function.comp_def]

end GlobalTransfer

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoNormalizedTuple
section


/-! # Passing from one normalized induction to the common local tuple -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K']
  {J : FieldView K K'} {E : Arithmetic.{u}}
  {C₀ : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
  {Q : Roster C₀ (ULift.{u} (Fin n)) J}
  [Nonempty (ULift.{u} (Fin n))] {v : Place K} {y : Place K'}
  {P : RationalChart Q} {Ξ : InertDecompositions Q}
  {W : FiniteVector Q} {C : Collection Y}
  {Ω : Set (DiscreteClass K')} {Z : Partition Ω n}

open Schur DescentPrime

open LocalLanglands.SmoothDual
namespace GlobalTransfer

open Infinitesimal

/-- Normalized induction from a single finite ordered tuple of
conjugate self-dual discrete automorphic representations. -/
structure IsobaricSum (μ : DiscreteSpectrum.{u}) (T : TensorClass K n) where
  I : Type u
  [finite : Fintype I]
  [linear : LinearOrder I]
  rank : I → ℕ
  member : ∀ i, TensorClass K (rank i)
  valid : ∀ i, member i ∈ μ K (rank i)
  c : K ≃ₐ[ℚ] K
  conjugation : ActsAsConjugation c
  csd : ∀ i, atConjugate c (member i)
  D : Blocks (Ix.{u} n) (blockAt rank)
  finitePlaces : ∀ v : Place K, inducedAt (v:=v) D (fun i ↦ (member i).V v) (T.V v)
  support : ∀ s : Emb K, values (T.inf s) =
    Finset.univ.val.bind (fun i ↦ values ((member i).inf s))

attribute [instance] IsobaricSum.finite IsobaricSum.linear

def IsobaricSum.tuple {μ : DiscreteSpectrum.{u}} {T : TensorClass K n}
    (A : IsobaricSum μ T) : TransferTuple μ T where
  I := A.I
  rank := A.rank
  member := A.member
  valid := A.valid
  csd i := (A.csd i).isSelfDual A.conjugation
  size := by
    have h := (Fintype.card_congr A.D.e).symm
    rw [Fintype.card_sigma] at h
    simpa [blockAt,Ix] using h
  D := A.D
  induced v := (A.finitePlaces v).occurs
  arch s := by
    have he := A.support s
    rw [sigma_values A.rank (fun i ↦ (A.member i).inf s)] at he
    obtain ⟨e,he⟩ := match_block he.symm
    exact ⟨e,fun i j ↦ he ⟨i,j⟩⟩

end GlobalTransfer

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoModularOccurrence
section


/-! # Occurrence of an irreducible representation in the space of algebraic modular forms -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K']
  {J : FieldView K K'} {E : Arithmetic.{u}}
  {C₀ : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
  {Q : Roster C₀ (ULift.{u} (Fin n)) J}
  [Nonempty (ULift.{u} (Fin n))] {v : Place K} {y : Place K'}
  {P : RationalChart Q} {Ξ : InertDecompositions Q}
  {W : FiniteVector Q} {C : Collection Y}
  {Ω : Set (DiscreteClass K')} {Z : Partition Ω n}

open Schur DescentPrime

open LocalLanglands.SmoothDual
namespace GlobalTransfer

/-- Occurrence of the finite part, using the dual coefficient space.
A nonzero equivariant map is enough. -/
def modular (P : RationalChart Q) (V : Representation Q) (a : Emb K → Fin n → ℤ) : Prop :=
  ∃ f : V.space →ₗ[ULift.{u} ℂ] (Q.model.H → algebraicCoefficients a), f ≠ 0 ∧
    (∀ g x h, f (V.r g x) h = f x (h*g)) ∧
      ∀ γ x h y, (f x (P.finite γ * h)).val y =
        (f x h).val ((infinity P γ)⁻¹ * y)

omit [Nonempty (ULift.{u} (Fin n))] [IsGalois K K'] in
theorem modular.iff {a : Emb K → Fin n → ℤ} :
    modular P W.V a ↔ automorphic P W a := by
  constructor
  · rintro ⟨f,hf,hr,hg⟩
    refine ⟨f,?_,hr,hg,?_⟩
    · have hk : Preserved W.V.r (LinearMap.ker f) := by
        intro g x hx
        apply LinearMap.mem_ker.mpr
        funext t
        rw [hr,LinearMap.mem_ker.mp hx]
        rfl
      exact LinearMap.ker_eq_bot.mp
        ((W.V.simple _ hk).resolve_right (fun ht ↦ hf (LinearMap.ker_eq_top.mp ht)))
    intro x
    obtain ⟨U,hU⟩ := W.V.smooth x
    exact ⟨U,fun g hu t ↦ by rw [← hr,hU g hu]⟩
  rintro ⟨f,hi,hr,hg,_⟩
  refine ⟨f,?_,hr,hg⟩
  intro h
  obtain ⟨x,hx⟩ := exists_ne (0 : W.V.space)
  exact hx (hi (by rw [h];rfl))

omit [Nonempty (ULift.{u} (Fin n))] [IsGalois K K'] in
theorem modular.occurs {V : Representation Q} {a : Emb K → Fin n → ℤ}
    (h : modular P V a) (C : Components V) : automorphic P C.vector a :=
  (modular.iff (W:=C.vector)).mp h

end GlobalTransfer

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoStrongBaseChange
section


/-! # The local projections of one strong base change -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K']
  {J : FieldView K K'} {E : Arithmetic.{u}}
  {C₀ : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
  {Q : Roster C₀ (ULift.{u} (Fin n)) J}
  [Nonempty (ULift.{u} (Fin n))] {v : Place K} {y : Place K'}
  {P : RationalChart Q} {Ξ : InertDecompositions Q}
  {W : FiniteVector Q} {C : Collection Y}
  {Ω : Set (DiscreteClass K')} {Z : Partition Ω n}

open Schur DescentPrime

open LocalLanglands.SmoothDual
namespace GlobalTransfer

/-- Strong base change for the compact-at-infinity group. Given
the irreducible finite representation, local factors need only be
specified in one restricted tensor decomposition. -/
def strong (P : RationalChart Q) (μ : DiscreteSpectrum.{u})
    (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) : Prop :=
  ∀ (V : Representation Q) (a : Emb K → Fin n → ℤ), (∀ s, Antitone (a s)) →
    modular P V a → ∃ (C : Components V) (T : TensorClass K' n) (_ : IsobaricSum μ T),
      paired a T ∧
      (∀ (v : Place K) (hs : Completions.SplitAt J v),
        linkedSpaces (v:=selectedPrime J v) (T.V (selectedPrime J v)) (sourceAt E hs (C.part v))) ∧
      ∀ (y : Place K') (hs : ¬ Completions.SplitAt J (Reduction.below K y)),
        let v := Reduction.below K y
        HasFixed ((C.part v).r.comp (Q.B.K v).subtype) →
        sphericalPair Ξ v hs (C.part v) y (T.V y)

omit [Nonempty (ULift.{u} (Fin n))] in
theorem strong.all_realizations {μ : DiscreteSpectrum.{u}}
    (h : strong P μ Ξ E) (hc : CM J) : guerberoff P μ Ξ E := by
  intro W a ha hw
  obtain ⟨C,T,A,ht,hs,hi⟩ := h W.V a ha ((modular.iff (W:=W)).mpr hw)
  refine ⟨T,A.tuple,ht.weights hc,?_,?_⟩
  · exact fun v hv ↦ at_split (hs v hv) (C.unique (W.localMap v))
  intro y hy v hf
  have he := C.unique (W.localMap (Reduction.below K y))
  exact (hi y hy (fixed_of_equivalent he.symm hf)).invariant he

end GlobalTransfer

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoAdelicLevel
section


/-! # The good level as a subgroup of the finite adelic group -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K']
  {J : FieldView K K'} {E : Arithmetic.{u}}
  {C₀ : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
  {Q : Roster C₀ (ULift.{u} (Fin n)) J}
  [Nonempty (ULift.{u} (Fin n))] {v : Place K} {y : Place K'}
  {P : RationalChart Q} {Ξ : InertDecompositions Q}
  {W : FiniteVector Q} {C : Collection Y}
  {Ω : Set (DiscreteClass K')} {Z : Partition Ω n}

open Schur DescentPrime

open LocalLanglands.SmoothDual
namespace GlobalTransfer

variable {S : Set (Place K)} {ℓ : ℕ}

def integralInclusion (Q : Roster C₀ (ULift.{u} (Fin n)) J) :
    (∀ v, Q.B.K v) →* Q.B.H where
  toFun := Q.B.into
  map_one' := Q.B.into_one
  map_mul' x y := Q.B.eq (fun i ↦ by rw [map_mul]; rfl)

def level (D : GoodLevel Q S ℓ) : Subgroup Q.B.H := D.U.map (integralInclusion Q)

omit [Nonempty (ULift.{u} (Fin n))] [IsGalois K K'] [NumberField K'] in
theorem local_image (D : GoodLevel Q S ℓ) (v : Place K) :
    (level D).map (Q.B.ev v) =
      (D.U.map (Pi.evalMonoidHom _ v)).map (Q.B.K v).subtype := by
  rw [level,Subgroup.map_map,Subgroup.map_map]
  rfl

omit [Nonempty (ULift.{u} (Fin n))] [IsGalois K K'] [NumberField K'] in
theorem spherical_image (D : GoodLevel Q S ℓ) {v : Place K} (hv : v ∉ S) :
    (level D).map (Q.B.ev v) = Q.B.K v := by
  rw [local_image,D.hyperspecial v hv]
  apply Subgroup.ext
  intro x
  constructor
  · rintro ⟨z,_,rfl⟩
    exact z.property
  exact fun hx ↦ ⟨⟨x,hx⟩,Subgroup.mem_top _,rfl⟩

omit [Nonempty (ULift.{u} (Fin n))] [IsGalois K K'] [NumberField K'] in
theorem product (D : GoodLevel Q S ℓ) (g : Q.B.H) :
    g ∈ level D ↔ ∀ v, Q.B.ev v g ∈ (level D).map (Q.B.ev v) := by
  refine ⟨fun h v ↦ ⟨g,h,rfl⟩,fun h ↦ ?_⟩
  have hv (v : Place K) := h v
  simp only [local_image,Subgroup.mem_map] at hv
  have ha (v : Place K) : ∃ x ∈ D.U.map (Pi.evalMonoidHom _ v), x.val = Q.B.ev v g := by
    obtain ⟨x,hx,he⟩ := hv v
    exact ⟨x,hx,he⟩
  choose x hx he using ha
  exact ⟨x,(D.product x).mpr hx,Q.B.eq he⟩

omit [Nonempty (ULift.{u} (Fin n))] [IsGalois K K'] [NumberField K'] in
theorem no_torsion (D : GoodLevel Q S ℓ) :
    ∃ v ∈ S, ∀ g ∈ (level D).map (Q.B.ev v), orderOf g ≠ ℓ := by
  obtain ⟨v,hv,h⟩ := D.auxiliary
  refine ⟨v,hv,?_⟩
  rw [local_image]
  rintro _ ⟨x,hx,rfl⟩
  rw [orderOf_injective _ Subtype.val_injective]
  exact h x hx

end GlobalTransfer

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end
