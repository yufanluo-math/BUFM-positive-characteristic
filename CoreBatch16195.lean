import CoreBatch16194
import JrLLCInvariant


-- JrAutoUnitaryClasses
section


/-! # The classes of actual unitarizable irreducibles -/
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

namespace ClassesAt
variable (R : ClassesAt Y v)

theorem actual_genuine (Y : CuspidalData.{u}) [Nonempty (Ix.{u} n)]
    (V : LocalSpace (panel v) (Ix.{u} n)) (h : V.simple) : genuine v (smoothCode Y V h) :=
  ⟨_,Fintype.card_pos,_,(Y.correspondence.atPlace v).normal V h,rfl⟩

theorem unitary_genuine (Y : CuspidalData.{u}) {x : IrrepLabel v} (h : unitaryLabel Y v x) :
    genuine v x := by
  obtain ⟨n,hn,V,hV,_,rfl⟩ := h
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,hn⟩⟩⟩
  exact actual_genuine Y V hV

/-- Unitary irreducible classes only. The specified form lives on
the actual irreducible module. -/
def unitary (p : R.Rep) : Prop :=
  ∃ x, unitaryLabel Y v x ∧ p = R.atom x

/-- Binary unitary irreducibility for the split general linear group. -/
def bernstein : Prop := ∀ p q : R.Rep, R.unitary p → R.unitary q → R.unitary (p*q)

theorem atom_inj {x y : IrrepLabel v} (hx : genuine v x) (hy : genuine v y)
    (h : R.atom x = R.atom y) : x = y := by
  have e := congrArg (fun p ↦ R.G.coefficient x (R.symbol p)) h
  simp only [R.atom_symbol _ hx,R.atom_symbol _ hy,
    R.G.coefficient_simple _ hy,R.G.coefficient_simple _ hx,if_pos rfl] at e
  by_contra he
  simp [he] at e

theorem unitary_atom {x : IrrepLabel v} (hx : genuine v x) :
    R.unitary (R.atom x) ↔ unitaryLabel Y v x := by
  constructor
  · rintro ⟨y,hu,he⟩
    rwa [R.atom_inj hx (unitary_genuine Y hu) he]
  exact fun h ↦ ⟨x,h,rfl⟩

theorem binary (h : R.bernstein) (x y : IrrepLabel v)
    (hx : unitaryLabel Y v x) (hy : unitaryLabel Y v y) :
    ∃ z, genuine v z ∧ unitaryLabel Y v z ∧ R.atom x * R.atom y = R.atom z := by
  obtain ⟨z,hz,he⟩ := h _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact ⟨z,unitary_genuine Y hz,hz,he⟩

end ClassesAt

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ClassesAt.binary
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ClassesAt.unitary_atom

end


-- JrAutoExponent
section


/-! # The exponent of a twist from its unitary normalization -/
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

namespace ClassesAt
variable (R : ClassesAt Y v)

/-- The real exponent of an essentially square-integrable class is
specified by the unique unitary point on its line of real twists. -/
def measures (e : IrrepLabel v → ℝ) : Prop :=
  ∀ x, genuine v x → indecomposable x → ∀ t : ℝ, R.unitary (R.atPower (-t) (R.atom x)) ↔ t = e x

theorem exponent {e : IrrepLabel v → ℝ} (he : R.measures e) {x y : IrrepLabel v}
    (hx : genuine v x) (hy : genuine v y) (ix : indecomposable x) (iy : indecomposable y)
    (t : ℝ) (h : R.atPower t (R.atom x) = R.atom y) :
    e y = e x + t := by
  symm
  apply (he y hy iy _).mp
  rw [← h,← R.at_add,show -(e x + t) + t = -(e x) by ring]
  exact (he x hx ix _).mpr rfl

theorem transport [Nonempty (Ix.{u} n)] (ht : respectsIsomorphisms Y.correspondence)
    (V W : LocalSpace (panel v) (Ix.{u} n)) (hv : V.simple) (hw : W.simple)
    (k : ℤ) (h : detTwist (b:=v) V W (halfPower v (-k))) :
    R.atPower ((k : ℝ) / 2) (R.atom (smoothCode Y V hv)) = R.atom (smoothCode Y W hw) := by
  rw [twist_code ht hv hw h]
  exact R.shift V hv k

theorem transport_code (ht : respectsIsomorphisms Y.correspondence) (hn : 0 < n)
    (D D' : Parameter (reference v) n) (hD : D.FrobeniusSemisimple)
    (hD' : D'.FrobeniusSemisimple) (k : ℤ)
    (h : detTwist (b:=v) (onFin (smoothModels Y) D) (onFin (smoothModels Y) D') (halfPower v (-k))) :
    R.atPower ((k : ℝ) / 2) (R.atom (parameterCode D)) = R.atom (parameterCode D') := by
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,hn⟩⟩⟩
  rw [← onFin_code Y hD,← onFin_code Y hD']
  exact R.transport ht _ _ _ _ k h

/-- Genericity expressed by an actual Whittaker functional. -/
def whittakerLabel (Y : CuspidalData.{u}) (v : Place K) (x : IrrepLabel v) : Prop :=
  ∃ n : ℕ, ∃ hn : 0 < n,
    letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,hn⟩⟩⟩
    ∃ V : LocalSpace (panel v) (Ix.{u} n), ∃ h : V.simple,
      hasWhittaker (b:=v) V ∧ smoothCode Y V h = x

theorem whittaker (Y : CuspidalData.{u}) (hn : 0 < n)
    (D : Parameter (reference v) n) (hD : D.FrobeniusSemisimple)
    (h : hasWhittaker (b:=v) (onFin (smoothModels Y) D)) :
    whittakerLabel Y v (parameterCode D) := by
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,hn⟩⟩⟩
  exact ⟨n,hn,_,onFin_simple Y D,h,onFin_code Y hD⟩

end ClassesAt

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ClassesAt.exponent
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ClassesAt.transport_code
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ClassesAt.whittaker

end


-- JrAutoQuotients
section


/-! # The quotient relation of a standard product on smooth functions -/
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

namespace ClassesAt
variable (R : ClassesAt Y v)

/-- Isomorphism class of the ordered induction. The determinant
power of a uniformizer is recorded in powers of √q, giving −s/2. -/
def word {m : ℕ} (d : Ix.{u} m → ℕ) (hd : ∀ i, 0 < d i) (s : Ix.{u} m → ℤ)
    (V : ∀ i, LocalSpace (panel v) (Ix.{u} (d i))) (hV : ∀ i, (V i).simple) : R.Rep :=
  (List.ofFn fun j : Fin m ↦
    let i : Ix.{u} m := ⟨j⟩
    letI : Nonempty (Ix.{u} (d i)) := ⟨⟨⟨0,hd i⟩⟩⟩
    R.atPower (-(s i : ℝ) / 2) (R.atom (smoothCode Y (V i) (hV i)))).prod

/-- Quotient means there is a surjective equivariant linear map on
an actual smooth presentation of the normalized product. -/
def quotient (p : R.Rep) (x : IrrepLabel v) : Prop :=
  ∃ (m n : ℕ) (_ : 0 < m) (hn : 0 < n) (d : Ix.{u} m → ℕ)
    (hd : ∀ i, 0 < d i) (D : Blocks (Ix.{u} n) (blockAt d)) (s : Ix.{u} m → ℤ)
    (V : ∀ i, LocalSpace (panel v) (Ix.{u} (d i))) (hV : ∀ i, (V i).simple)
    (W : LocalSpace (panel v) (Ix.{u} n)) (hW : W.simple),
      letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,hn⟩⟩⟩
      p = R.word d hd s V hV ∧ x = smoothCode Y W hW ∧ actualQuotient d D s V W

theorem quotient_genuine {p : R.Rep} {x : IrrepLabel v} (h : R.quotient p x) : genuine v x := by
  obtain ⟨_,n,_,hn,_,_,_,_,_,_,W,hW,_,rfl,_⟩ := h
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,hn⟩⟩⟩
  exact actual_genuine Y W hW

def products (hb : R.bernstein) : ProductsAt (genuine v) where
  G := R.G
  Rep := R.Rep
  atom := R.atom
  symbol := R.symbol
  quotient := R.quotient
  atom_symbol := R.atom_symbol
  unit := R.unit
  finite := R.finite
  twist k := R.atPower ((k : ℝ) / 2)
  twist_unit p := by
    simp only [Int.cast_zero,zero_div]
    exact R.at_zero p
  unitary := unitaryLabel Y v
  bernstein x y _ _ hx hy := R.binary hb x y hx hy

end ClassesAt

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ClassesAt.products
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ClassesAt.quotient_genuine

end


-- JrAutoMatrixSummands
section



/-! # From simultaneous indecomposability to invariant complements -/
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

namespace Summands
variable {I : Type u} {m k : ℕ} {A : I → Square n}

def stable (A : I → Square n) (U : Submodule ℂ (VectorAt n)) : Prop :=
  ∀ i, ∀ x ∈ U, A i *ᵥ x ∈ U

def noComplement (A : I → Square n) : Prop :=
  ∀ U V : Submodule ℂ (VectorAt n), stable A U → stable A V →
    IsCompl U V → U = ⊥ ∨ V = ⊥

def basis (U : Submodule ℂ (VectorAt n)) : U ≃ₗ[ℂ] VectorAt (finrank ℂ U) :=
  (Module.finBasis ℂ U).equivFun

def restriction (U : Submodule ℂ (VectorAt n)) (h : stable A U) (i : I) :
    Square (finrank ℂ U) :=
  LinearMap.toMatrix' (((basis U).toLinearMap.comp ((toLin' (A i)).restrict (h i))).comp
    (basis U).symm.toLinearMap)

theorem restriction_apply (U : Submodule ℂ (VectorAt n)) (h : stable A U) (i : I)
    (x : VectorAt (finrank ℂ U)) :
    ((basis U).symm (restriction U h i *ᵥ x)).val = A i *ᵥ ((basis U).symm x).val := by
  rw [← Matrix.toLin'_apply,restriction,Matrix.toLin'_toMatrix']
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

theorem code_decompose {U V : Submodule ℂ (VectorAt n)}
    (hu : stable A U) (hv : stable A V) (h : IsCompl U V) :
    code A = code (restriction U hu) + code (restriction V hv) := by
  rw [add_code,equal]
  let e := (decompose _ _).trans (((basis U).symm.prodCongr (basis V).symm).trans
    (Submodule.prodEquivOfIsCompl U V h))
  refine ⟨e,fun i x ↦ ?_⟩
  simp only [e,LinearEquiv.trans_apply,decompose_blocks,LinearEquiv.prodCongr_apply,
    Submodule.coe_prodEquivOfIsCompl',mulVec_add,restriction_apply]

theorem code_not_empty (U : Submodule ℂ (VectorAt n)) (h : stable A U)
    (he : code (restriction U h) = 0) : U = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  exact Nat.eq_zero_of_not_pos fun hu ↦ code_ne_zero _ hu he

theorem of_irrep (h : indecomposable (code A)) : noComplement A := by
  intro U V hu hv hUV
  exact (h.2 _ _ (code_decompose hu hv hUV).symm).imp (code_not_empty U hu) (code_not_empty V hv)

end Summands

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.Summands.of_irrep

end


-- JrAutoComplement
section


/-! # Complementary subspaces transported from a direct sum -/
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

namespace Summands
variable {I : Type u} {m k : ℕ} {A : I → Square n}

variable (e : VectorAt n ≃ₗ[ℂ] VectorAt m × VectorAt k)

def first : Submodule ℂ (VectorAt n) :=
  LinearMap.ker ((LinearMap.snd ℂ _ _).comp e.toLinearMap)

def last : Submodule ℂ (VectorAt n) :=
  LinearMap.ker ((LinearMap.fst ℂ _ _).comp e.toLinearMap)

theorem complement : IsCompl (first e) (last e) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hy
    apply e.injective
    rw [map_zero]
    exact Prod.ext hy hx
  apply codisjoint_iff.mpr
  refine Submodule.eq_top_iff'.mpr fun x ↦ Submodule.mem_sup.mpr
    ⟨e.symm ((e x).1,0),?_,e.symm (0,(e x).2),?_,?_⟩
  · change (e (e.symm _)).2 = 0
    rw [e.apply_symm_apply]
  · change (e (e.symm _)).1 = 0
    rw [e.apply_symm_apply]
  rw [← map_add]
  simp

theorem trivial_code {B : I → Square m} (h : ∀ x : VectorAt m, x = 0) : code B = 0 := by
  have hm : m = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    have he := congrFun (h (fun _ ↦ 1)) ⟨0,hpos⟩
    exact one_ne_zero he
  subst m
  have he : B = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
  rw [he]
  rfl

theorem trivial_left {B : I → Square m} (h : first e = ⊥) : code B = 0 := by
  apply trivial_code
  intro x
  have he : e.symm (x,0) ∈ first e := by
    change (e (e.symm _)).2 = 0
    rw [e.apply_symm_apply]
  rw [h,Submodule.mem_bot] at he
  have hc := congrArg e he
  rw [e.apply_symm_apply,map_zero] at hc
  exact congrArg Prod.fst hc

theorem trivial_right {C : I → Square k} (h : last e = ⊥) : code C = 0 := by
  apply trivial_code
  intro x
  have he : e.symm (0,x) ∈ last e := by
    change (e (e.symm _)).1 = 0
    rw [e.apply_symm_apply]
  rw [h,Submodule.mem_bot] at he
  have hc := congrArg e he
  rw [e.apply_symm_apply,map_zero] at hc
  exact congrArg Prod.snd hc

end Summands

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.Summands.complement
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.Summands.trivial_left

end


-- JrAutoIndecomposable
section


/-! # Equivalence between invariant complements and indecomposability of the class -/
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

namespace Summands
variable {I : Type u} {m k : ℕ} {A : I → Square n}

theorem empty_factor (h : noComplement A) {B : I → Square m} {C : I → Square k}
    (he : code B + code C = code A) : code B = 0 ∨ code C = 0 := by
  rw [add_code,equal] at he
  obtain ⟨f,hf⟩ := he
  let e := f.trans (decompose m k)
  have h₀ (i : I) (x : VectorAt n) :
      e (A i *ᵥ x) = (B i *ᵥ (e x).1, C i *ᵥ (e x).2) := by
    simp only [e,LinearEquiv.trans_apply,← hf,decompose_blocks]
  have hl : stable A (first e) := by
    intro i x hx
    change (e x).2 = 0 at hx
    change (e (A i *ᵥ x)).2 = 0
    rw [h₀,hx,mulVec_zero]
  have hr : stable A (last e) := by
    intro i x hx
    change (e x).1 = 0 at hx
    change (e (A i *ᵥ x)).1 = 0
    rw [h₀,hx,mulVec_zero]
  exact (h _ _ hl hr (complement e)).imp (trivial_left e) (trivial_right e)

theorem noComplement.iff (hn : 0 < n) : noComplement A ↔ indecomposable (code A) := by
  refine ⟨fun h ↦ ⟨code_ne_zero _ hn,?_⟩,of_irrep⟩
  intro a b
  induction a using by_code with
  | h m B =>
    induction b using by_code with
    | h k C =>
      exact empty_factor h

end Summands

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.Summands.noComplement.iff

end


-- JrAutoWDLabels
section


/-! # Full Weil–Deligne indecomposability and invariant subspaces -/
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

namespace Summands
variable {I : Type u} {m k : ℕ} {A : I → Square n}

open LocalLanglands.Journal

theorem stable_iff (D : Parameter (reference v) n) (U : Submodule ℂ (Fin n → ℂ)) :
    stable (testOperators false id D) U ↔ preserved D U := by
  constructor
  · exact fun h ↦ ⟨fun g ↦ h (some g), h none⟩
  rintro ⟨hg,hN⟩ (_|g)
  · exact hN
  exact hg g

theorem code_iff (D : Parameter (reference v) n) (hn : 0 < n) :
    indecomposable (parameterCode D) ↔ indecomposableWD D := by
  rw [parameterCode,← noComplement.iff hn]
  simp only [noComplement,indecomposableWD,stable_iff]

def discrete (v : Place K) (x : IrrepLabel v) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ D : Parameter (reference v) n,
    D.FrobeniusSemisimple ∧ indecomposableWD D ∧ parameterCode D = x

theorem discrete_iff (x : IrrepLabel v) :
    discrete v x ↔ genuine v x ∧ indecomposable x := by
  constructor
  · rintro ⟨n,hn,D,hD,hd,rfl⟩
    exact ⟨⟨n,hn,D,hD,rfl⟩,(code_iff D hn).mpr hd⟩
  rintro ⟨⟨n,hn,D,hD,rfl⟩,hx⟩
  exact ⟨n,hn,D,hD,(code_iff D hn).mp hx,rfl⟩

end Summands

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.Summands.code_iff
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.Summands.discrete_iff

end


-- JrAutoCohen
section


/-! # The Langlands-quotient formula as an equality of simultaneous operator classes -/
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

namespace ClassesAt
variable (R : ClassesAt Y v)

def ordered (s : List (IrrepLabel v)) : R.Rep := (s.map R.atom).prod

abbrev Factor (v : Place K) := Σ n : ℕ, Parameter (reference v) n

def discreteFactor (p : Factor v) : Prop :=
  0 < p.1 ∧ p.2.FrobeniusSemisimple ∧ LocalLanglands.Journal.indecomposableWD p.2

def label (p : Factor v) : IrrepLabel v := parameterCode p.2

theorem admits_factors {s : List (IrrepLabel v)} (hs : Products.discrete (genuine v) s) :
    ∃ L : List (Factor v), (∀ p ∈ L, discreteFactor p) ∧ L.map label = s := by
  induction s with
  | nil => exact ⟨[],by simp⟩
  | cons x s ih =>
    obtain ⟨n,hn,D,hd,hi,rfl⟩ := (Summands.discrete_iff x).mpr (hs x (by simp))
    obtain ⟨L,hL,rfl⟩ := ih fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy)
    refine ⟨⟨n,D⟩ :: L,?_,rfl⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨hn,hd,hi⟩
    exact hL p hp

/-- Cohen's Langlands-quotient formula for a split general linear
group. It compares the actual Weil operators and the monodromy
operator to the simultaneous direct sum. -/
def cohen (e : IrrepLabel v → ℝ) : Prop :=
  ∀ L : List (Factor v), L ≠ [] → (∀ p ∈ L, discreteFactor p) →
    L.Pairwise (fun a b ↦ e (label b) ≤ e (label a)) →
    ∀ n, 0 < n → ∀ D : Parameter (reference v) n, D.FrobeniusSemisimple →
      R.quotient (R.ordered (L.map label)) (parameterCode D) →
        EquiAction (testOperators false id D) (localSum (fun p : Factor v ↦
          testOperators false id p.2) L)

theorem code_quotient {e : IrrepLabel v → ℝ} (h : R.cohen e)
    {s : List (IrrepLabel v)} (hs : orderedFactors (genuine v) e s)
    {x : IrrepLabel v} (hx : R.quotient (R.ordered s) x) : x = s.sum := by
  obtain ⟨n,hn,D,hd,rfl⟩ := R.quotient_genuine hx
  obtain ⟨L,hL,rfl⟩ := admits_factors hs.2.1
  have hnL : L ≠ [] := fun he ↦ hs.1 (by rw [he]; rfl)
  have he := equal.mpr (h L hnL hL (List.pairwise_map.mp hs.2.2) n hn D hd hx)
  rw [code_sum] at he
  rw [← Multiset.sum_coe,← Multiset.map_coe]
  exact he

end ClassesAt

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ClassesAt.code_quotient

end


-- JrAutoTadic
section


/-! # The ordered standard module attached to each multiset -/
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

namespace ClassesAt
variable (R : ClassesAt Y v)

open Summands

def multisegment (s : Multiset (IrrepLabel v)) : Prop :=
  s ≠ 0 ∧ ∀ x ∈ s, discrete v x

theorem segment_standard {s : List (IrrepLabel v)} {e : IrrepLabel v → ℝ}
    (hs : orderedFactors (genuine v) e s) : multisegment (v:=v) s :=
  ⟨by simpa using hs.1,fun x hx ↦ (discrete_iff x).mpr (hs.2.1 x hx)⟩

theorem multisegment.add {s t : Multiset (IrrepLabel v)}
    (hs : multisegment s) (ht : multisegment t) : multisegment (s+t) := by
  refine ⟨?_,fun x hx ↦ (Multiset.mem_add.mp hx).elim (hs.2 x) (ht.2 x)⟩
  intro h
  have h' := congrArg Multiset.card h
  rw [Multiset.card_zero, Multiset.card_add] at h'
  exact hs.1 (Multiset.card_eq_zero.mp (by omega))

theorem multisegment.sort {s : Multiset (IrrepLabel v)}
    (hs : multisegment s) (e : IrrepLabel v → ℝ) :
    ∃ t : List (IrrepLabel v), (t : Multiset _) = s ∧ orderedFactors (genuine v) e t := by
  let cmp := fun a b ↦ decide (e b ≤ e a)
  let t := s.toList.mergeSort cmp
  have hp : List.Perm t s.toList := List.mergeSort_perm _ cmp
  have he : (t : Multiset _) = s := by
    have h₀ : (t : Multiset (IrrepLabel v)) = (s.toList : Multiset (IrrepLabel v)) := Quotient.sound hp
    simpa using h₀
  refine ⟨t,he,fun ht ↦ hs.1 (by rw [← he,ht]; rfl),?_,?_⟩
  · intro x hx
    rw [he] at hx
    exact (discrete_iff x).mp (hs.2 x hx)
  have h := List.sorted_mergeSort (le:=cmp)
    (fun a b c hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hbc)
      (of_decide_eq_true hab)))
    (fun a b ↦ by simp [cmp,le_total]) s.toList
  exact h.imp fun h ↦ of_decide_eq_true h

/-- The ordered classification and the binary multiplicity theorem
in terms of the multiset L ↦ Langlands quotient, before the LLC formula. -/
structure Tadic where
  exponent : IrrepLabel v → ℝ
  unitary : ∀ x, discrete v x → ∀ t : ℝ, R.unitary (R.atPower (-t) (R.atom x)) ↔ t = exponent x
  L : Multiset (IrrepLabel v) → IrrepLabel v
  exhaust : ∀ x, genuine v x → ∃ s : Multiset (IrrepLabel v), multisegment (v:=v) s ∧ L s = x
  ordered : ∀ s : List (IrrepLabel v), multisegment (v:=v) s →
    s.Pairwise (fun a b ↦ exponent b ≤ exponent a) →
      ∀ x, R.quotient (R.ordered s) x ↔ x = L s
  rodier : ∀ s t : Multiset (IrrepLabel v), multisegment (v:=v) s → multisegment (v:=v) t →
    R.G.coefficient (L (s+t)) (R.G.simple (L s) * R.G.simple (L t)) = 1

end ClassesAt

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ClassesAt.multisegment.sort
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ClassesAt.multisegment.add

end


-- JrAutoGenericUnion
section


/-! # Union of standard modules and uniqueness of the generic factorization -/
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

namespace ClassesAt
variable (R : ClassesAt Y v)

def genericProduct (s : List (IrrepLabel v)) (x : IrrepLabel v) : Prop :=
  multisegment (v:=v) s ∧ R.ordered s = R.atom x

/-- The unordered generic decomposition, its uniqueness and the bound
in the unitary case, as stated in Lapid–Mao §2.1. -/
def lapidMao (e : IrrepLabel v → ℝ) : Prop :=
  ∀ x, whittakerLabel Y v x → ∃ s, R.genericProduct s x ∧
    (∀ t, R.genericProduct t x → t.Perm s) ∧
    (R.unitary (R.atom x) → ∀ a ∈ s, ∀ b ∈ s, e b - e a < 1)

theorem segments {s : List (IrrepLabel v)} (hs : multisegment (v:=v) s) :
    s ≠ [] ∧ Products.discrete (genuine v) s :=
  ⟨by simpa using hs.1,fun x hx ↦ (Summands.discrete_iff x).mp (hs.2 x hx)⟩

theorem listed {s : List (IrrepLabel v)} (hs : s ≠ []) (hd : Products.discrete (genuine v) s) :
    multisegment (v:=v) s :=
  ⟨by simpa using hs,fun x hx ↦ (Summands.discrete_iff x).mpr (hd x hx)⟩

namespace Tadic
variable {R} (T : R.Tadic)

theorem measures : R.measures T.exponent :=
  fun x hx hi ↦ T.unitary x ((Summands.discrete_iff x).mpr ⟨hx,hi⟩)

theorem classify {x : IrrepLabel v} (hx : genuine v x) :
    ∃ s, orderedFactors (genuine v) T.exponent s ∧ R.quotient (R.ordered s) x := by
  obtain ⟨s,h,rfl⟩ := T.exhaust x hx
  obtain ⟨t,ht,h₀⟩ := h.sort T.exponent
  exact ⟨t,h₀,(T.ordered t (segment_standard h₀) h₀.2.2 _).mpr (congrArg T.L ht.symm)⟩

theorem union {s t : List (IrrepLabel v)} (hs : orderedFactors (genuine v) T.exponent s)
    (ht : orderedFactors (genuine v) T.exponent t) {x y : IrrepLabel v}
    (hx : R.quotient (R.ordered s) x) (hy : R.quotient (R.ordered t) y) :
    ∃ u z, List.Perm u (s ++ t) ∧ orderedFactors (genuine v) T.exponent u ∧
      R.quotient (R.ordered u) z ∧ R.G.coefficient z (R.G.simple x * R.G.simple y) = 1 := by
  have hs' := segment_standard hs
  have ht' := segment_standard ht
  rw [(T.ordered s hs' hs.2.2 x).mp hx,(T.ordered t ht' ht.2.2 y).mp hy]
  obtain ⟨u,hu,ho⟩ := (hs'.add ht').sort T.exponent
  have hp : List.Perm u (s ++ t) := by simpa using hu
  refine ⟨u,T.L (↑s + ↑t),hp,ho,?_,T.rodier _ _ hs' ht'⟩
  exact (T.ordered u (segment_standard ho) ho.2.2 _).mpr (congrArg T.L hu.symm)

end Tadic

end ClassesAt

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ClassesAt.Tadic.union
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ClassesAt.Tadic.classify

end


-- JrAutoOrderedProducts
section


/-! # Ordered quotients, permutation of generic factors and the unitary bound -/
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

namespace ClassesAt
variable (R : ClassesAt Y v)

def langlands (b : R.bernstein) (T : R.Tadic) (c : R.cohen T.exponent)
    (g : R.lapidMao T.exponent) : Langlands (R.products b) where
  exponent := T.exponent
  classify _ hx := T.classify hx
  parameter _ hs _ h := R.code_quotient c hs h
  joined _ _ hs ht _ _ hx hy := T.union hs ht hx hy
  generic := whittakerLabel Y v
  factors x _ hg := by
    obtain ⟨s,⟨hs,he⟩,_⟩ := g x hg
    exact ⟨s,(segments hs).1,(segments hs).2,he⟩
  tempered x _ hg hu t ht hd he := by
    obtain ⟨s,_,huniq,hat⟩ := g x hg
    have hp := huniq t ⟨listed ht hd,he⟩
    have hu' : R.unitary (R.atom x) := ⟨x,hu,rfl⟩
    exact fun a ha b hb ↦ hat hu' _ (hp.mem_iff.mp ha) _ (hp.mem_iff.mp hb)

end ClassesAt

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ClassesAt.langlands

end


-- JrAutoJordan
section


/-! # Composition layers of an actual smooth induction -/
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

namespace ClassesAt
variable (R : ClassesAt Y v)

/-- Finite length of a normalized induction. The product is the
product of the classes of the actual inducing representations. -/
def jordan : Prop :=
  ∀ {ι A : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype A] [LinearOrder A]
    (d : A → ℕ) [∀ i, Nonempty (blockAt d i)] (D : Blocks ι (blockAt d))
    (V : ∀ i, LocalSpace (panel v) (blockAt d i)) (hV : ∀ i, (V i).simple),
    letI := (placeTopology v).top
    letI := (placeTopology v).ring
    ∃ (k : ℕ) (Z : StableSeries (Jacquet.Parabolic.translate (LocalSpace.induced D 0 V)) k)
      (W : Fin k → LocalSpace (panel v) ι) (hW : ∀ i, (W i).simple),
      (∀ i, Z.layer i (W i).r) ∧
      R.G.total (Finset.univ.val.map (fun i ↦
        parameterCode ((Y.correspondence.atPlace v).param (W i) (hW i)))) =
        R.G.product (Finset.univ.val.map fun i ↦ smoothCode Y (V i) (hV i))

variable {ι A : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {X : Type u} [AddCommGroup X] [Module (ULift.{u} ℂ) X]
  {π : GL ι (panel v).F →* Module.End (ULift.{u} ℂ) X} {k : ℕ}

theorem graded_space (Y : CuspidalData.{u})
    {Z : StableSeries π k} {i : Fin k} (W : LocalSpace (panel v) ι)
    (hw : W.simple) (hl : Z.layer i W.r) :
    Z.layer i ((smoothModels Y).space (ι:=ι) v ((Y.correspondence.atPlace v).param W hw).label).r := by
  obtain ⟨f,hf⟩ := hl
  obtain ⟨g,hg⟩ := inverse_at_forward Y.correspondence (Y.inductionFromParameters actualInduction)
    W hw _ rfl
  refine ⟨f.trans g.symm,fun a x ↦ ?_⟩
  apply g.injective
  simp only [LinearEquiv.trans_apply,g.apply_symm_apply,hg,hf]

end ClassesAt

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ClassesAt.graded_space

end


-- JrAutoFinitePlace
section


/-! # The local isomorphism classes furnish the full finite-place calculus -/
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

namespace ClassesAt
variable (R : ClassesAt Y v)

theorem composition (b : R.bernstein) (hj : R.jordan) :
    compositionFactors (smoothModels Y) v (R.products b) := by
  intro ι A _ _ _ _ _ d hd D C hC
  letI : ∀ i, Nonempty (blockAt d i) := fun i ↦ ⟨⟨⟨0,hd i⟩⟩⟩
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  obtain ⟨k,Z,W,hW,hL,hEq⟩ := hj d D (fun i ↦ onFin (smoothModels Y) (C i))
    (fun i ↦ onFin_simple Y (C i))
  let U := fun i ↦ (Y.correspondence.atPlace v).param (W i) (hW i)
  refine ⟨Finset.univ.val.map (fun i ↦ parameterCode (U i)),⟨k,U,Z,
    fun i ↦ (Y.correspondence.atPlace v).normal _ (hW i),
    fun i ↦ graded_space Y _ _ (hL i),rfl⟩,?_⟩
  rw [(R.products b).symbol_ordered]
  · rw [← Multiset.map_coe,Finset.sort_eq]
    refine hEq.trans ?_
    exact congrArg R.G.product (congrArg (fun f ↦ (Finset.univ : Finset A).val.map f)
      (funext fun i ↦ onFin_code Y (hC i)))
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨d i,hd i,C i,hC i,rfl⟩

/-- The finite-place inputs on one chosen correspondence. -/
structure Inputs where
  bernstein : R.bernstein
  tadic : R.Tadic
  cohen : R.cohen tadic.exponent
  lapidMao : R.lapidMao tadic.exponent
  jordan : R.jordan

def realize (ht : respectsIsomorphisms Y.correspondence) (H : R.Inputs) :
    Local (smoothModels Y) v where
  products := R.products H.bernstein
  langlands := R.langlands H.bernstein H.tadic H.cohen H.lapidMao
  layers := R.composition H.bernstein H.jordan
  twist := R.transport_code ht
  exponents _ _ _ hx hy ix iy h := R.exponent H.tadic.measures hx hy ix iy _ h
  whittaker := whittaker Y

end ClassesAt

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ClassesAt.composition
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ClassesAt.realize

end
