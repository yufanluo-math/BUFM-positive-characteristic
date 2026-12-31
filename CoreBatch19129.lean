import CoreBatch19122


-- JrAutoWords
section


/-! # Recovering the ordered inducing family from a list of irreducibles -/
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

namespace Normalized
open scoped Multiplicative

namespace Ordered
variable (W : Ordered v)

/-- An ordered list of irreducible classes. -/
def entries (Y : CuspidalData.{u}) : List (IrrepLabel v) :=
  List.ofFn fun j : Fin W.m ↦ W.term Y ⟨j⟩

theorem choose_entries (Y : CuspidalData.{u}) {s : List (IrrepLabel v)} (hs : s ≠ [])
    (hg : ∀ x ∈ s, genuine v x) : ∃ W : Ordered v, W.entries Y = s := by
  have hm := List.length_pos_iff.mpr hs
  choose d hd D hD he using fun i : Ix.{u} s.length ↦ hg _ (s.get_mem i.down)
  letI : ∀ i, Nonempty (Ix.{u} (d i)) := fun i ↦ ⟨⟨⟨0,hd i⟩⟩⟩
  let W := family hm d hd (fun i ↦ onFin (smoothModels Y) (D i))
    (fun i ↦ onFin_simple Y (D i))
  refine ⟨W,?_⟩
  have eq : (fun j : Fin s.length ↦ W.term Y ⟨j⟩) = s.get := by
    funext i
    exact (onFin_code Y (hD ⟨i⟩)).trans (he ⟨i⟩)
  exact (congrArg List.ofFn eq).trans (List.ofFn_get s)

variable (R : RingData Y v)

theorem product : R.classes.ordered (W.entries Y) = (W.factors R.P).prod := by
  unfold ClassesAt.ordered entries factors
  rw [List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  letI : Nonempty (Ix.{u} (W.d ⟨j⟩)) := ⟨⟨⟨0,W.positive ⟨j⟩⟩⟩⟩
  exact R.P.at_smooth Y _ (W.irreducible ⟨j⟩) _

theorem word (s : Ix.{u} W.m → ℤ) :
    R.classes.word W.d W.positive s W.V W.irreducible = ((W.shifted s).factors R.P).prod := by
  unfold ClassesAt.word factors
  apply congrArg List.prod
  apply congrArg (List.ofFn (n:=W.m))
  funext j
  let i : Ix.{u} W.m := ⟨j⟩
  letI : Nonempty (Ix.{u} (W.d i)) := ⟨⟨⟨0,W.positive i⟩⟩⟩
  change R.P.power (Multiplicative.ofAdd (-(s i : ℝ) / 2))
    (R.P.atLabel Y (smoothCode Y (W.V i) (W.irreducible i))) =
    R.P.includeSimple (W.positive i) (iso ((W.V i).shifted (s i)) _)
  rw [R.P.at_smooth Y _ (W.irreducible i) (W.positive i),← Int.cast_neg,
    R.P.half_acts (W.positive i) _ (W.irreducible i) (-s i)]
  simp only [neg_neg]

end Ordered

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoOrderedQuotient
section


/-! # An actual quotient of the specified normalized induction -/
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

namespace Normalized
open scoped Multiplicative

namespace Ordered
variable (W : Ordered v) (R : RingData Y v)

theorem word_zero :
    R.classes.word W.d W.positive 0 W.V W.irreducible = (W.factors R.P).prod := by
  unfold ClassesAt.word factors
  apply congrArg List.prod
  apply congrArg (List.ofFn (n:=W.m))
  funext j
  let i : Ix.{u} W.m := ⟨j⟩
  letI : Nonempty (Ix.{u} (W.d i)) := ⟨⟨⟨0,W.positive i⟩⟩⟩
  simp only [Pi.zero_apply,Int.cast_zero,neg_zero,zero_div,ClassesAt.at_zero]
  exact R.P.at_smooth Y _ (W.irreducible i) (W.positive i)

def quotient (Y : CuspidalData.{u}) (x : IrrepLabel v) : Prop :=
  letI : Nonempty (Ix.{u} W.n) := ⟨⟨⟨0,W.rank⟩⟩⟩
  ∃ (V : LocalSpace (panel v) (Ix.{u} W.n)) (hV : V.simple),
    epi W.module V ∧ smoothCode Y V hV = x

theorem quotient_iff (x : IrrepLabel v) :
    R.classes.quotient (R.classes.ordered (W.entries Y)) x ↔ W.quotient Y x := by
  rw [W.product]
  constructor
  · rintro ⟨m,n,hm,hn,d,hd,D,s,V,hV,U,hU,hp,hx,hq⟩
    let W' : Ordered v := ⟨m,n,hm,hn,d,hd,D,V,hV⟩
    have hp' : (W.factors R.P).prod = ((W'.shifted s).factors R.P).prod := hp.trans (W'.word R s)
    have he := (R.T.induction W).symm.trans ((congrArg R.T.module hp').trans
      (R.T.induction (W'.shifted s)))
    have he' : W.n = n := congrArg Sigma.fst he
    subst n
    refine ⟨U,hU,?_,hx.symm⟩
    exact (W'.shifted_quotient (s:=s) (U:=U) hq).precompose (value_eq.mp he)
  rintro ⟨V,hV,hq,hx⟩
  exact ⟨W.m,W.n,W.length,W.rank,W.d,W.positive,W.D,0,W.V,W.irreducible,V,hV,
    (W.word_zero R).symm,hx.symm,hq⟩

end Ordered

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoUnitarySmooth
section


/-! # The real unitary normalization of an actual smooth module -/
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

namespace Normalized
open scoped Multiplicative

namespace RingData
variable (R : RingData Y v)

def unitary (p : R.P.Rep) : Prop :=
  ∃ n : ℕ, ∃ hn : 0 < n, ∃ (V : LocalSpace (panel v) (Ix.{u} n)) (h : V.simple),
    unitarizable V.r ∧ p = R.P.includeSimple hn (iso V h)

theorem unitary_class {p : R.P.Rep} :
    R.classes.unitary p ↔ R.unitary p := by
  constructor
  · rintro ⟨x,⟨r,hr,V,hV,hu,rfl⟩,rfl⟩
    letI : Nonempty (Ix.{u} r) := ⟨⟨⟨0,hr⟩⟩⟩
    exact ⟨r,hr,V,hV,hu,R.P.at_smooth Y V hV hr⟩
  rintro ⟨r,hr,V,hV,hu,rfl⟩
  letI : Nonempty (Ix.{u} r) := ⟨⟨⟨0,hr⟩⟩⟩
  exact ⟨_,⟨r,hr,V,hV,hu,rfl⟩,(R.P.at_smooth Y V hV hr).symm⟩

theorem unitary_simple (hn : 0 < n) (V : LocalSpace (panel v) (Ix.{u} n)) (hV : V.simple) :
    R.classes.unitary (R.P.includeSimple hn (iso V hV)) ↔ unitarizable V.r := by
  rw [R.unitary_class]
  constructor
  · rintro ⟨m,hm,W,hW,hu,h⟩
    have he : value V = value W :=
      (R.T.simple _ _ _).symm.trans ((congrArg R.T.module h).trans (R.T.simple _ _ _))
    have he' : n = m := congrArg Sigma.fst he
    subst m
    obtain ⟨e,he⟩ := value_eq.mp he
    exact hu.restrict e.toLinearMap e.injective id he
  exact fun hu ↦ ⟨n,hn,V,hV,hu,rfl⟩

theorem unitary_power [Nonempty (Ix.{u} n)] (hn : 0 < n)
    (V : LocalSpace (panel v) (Ix.{u} n)) (hV : V.simple) (t : ℝ) :
    R.classes.unitary (R.classes.atPower t (R.classes.atom (smoothCode Y V hV))) ↔
      unitarizable (twist V (normPower v t)).r := by
  change R.classes.unitary (R.P.byDet (normPower v t)
    (R.P.atLabel Y (smoothCode Y V hV))) ↔ _
  rw [R.P.at_smooth Y V hV hn,R.P.onSimple,R.unitary_simple]

end RingData

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoUnitaryDualTheorem
section


/-! # Binary irreducibility from the split unitary classification -/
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

namespace Normalized
open scoped Multiplicative

namespace RingData
variable (R : RingData Y v)

/-- The multiset of unitarily centered real twists of a discrete
series representation, in Tadić's decreasing order. -/
def row [Nonempty (Ix.{u} n)] (V : LocalSpace (panel v) (Ix.{u} n)) (h : V.simple)
    (m : ℕ) : Multiset (IrrepLabel v) :=
  Finset.univ.val.map fun j : Fin m ↦
    let t := ((m : ℝ) - 1) / 2 - (j.val : ℝ)
    smoothCode Y (twist V (normPower v t)) (simple V _ h)

def speh [Nonempty (Ix.{u} n)] (V : LocalSpace (panel v) (Ix.{u} n)) (h : V.simple)
    (m : ℕ) : R.P.Rep :=
  R.P.atLabel Y (R.U.L (row (Y:=Y) V h m))

/-- The set B_F in §1.13 of Tadić. -/
def elementary (p : R.P.Rep) : Prop :=
  ∃ n : ℕ, ∃ hn : 0 < n,
    letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,hn⟩⟩⟩
    ∃ (V : LocalSpace (panel v) (Ix.{u} n)) (h : V.simple), unitarizable V.r ∧
      Summands.discrete v (smoothCode Y V h) ∧ ∃ m : ℕ, 0 < m ∧
        let u := R.speh V h m
        p = u ∨ ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧
          p = R.P.byDet (normPower v t) u * R.P.byDet (normPower v (-t)) u

/-- The two existence assertions in the classification of the
unitary dual. Uniqueness of the multiset will not be required. -/
def unitaryDual : Prop :=
  ∀ p : R.P.Rep, R.unitary p ↔
    ∃ t : List R.P.Rep, t ≠ [] ∧ (∀ x ∈ t, R.elementary x) ∧ t.prod = p

theorem binary (h : R.unitaryDual) : R.classes.bernstein := by
  intro p q hp hq
  obtain ⟨s,hs,hs',he⟩ := (h p).mp (R.unitary_class.mp hp)
  obtain ⟨t,_,ht',hf⟩ := (h q).mp (R.unitary_class.mp hq)
  apply R.unitary_class.mpr
  apply (h _).mpr
  refine ⟨s ++ t,?_,fun x hx ↦ (List.mem_append.mp hx).elim (hs' x) (ht' x),?_⟩
  · exact fun he ↦ hs (List.append_eq_nil_iff.mp he).1
  rw [List.prod_append,he,hf]

end RingData

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoStandardModules
section


/-! # The ordinary quotient theorem on concrete standard modules -/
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

namespace Normalized
open scoped Multiplicative

open ClassesAt

/-- The real unitary point of each essentially square-integrable representation. -/
def exponent (Y : CuspidalData.{u}) (e : IrrepLabel v → ℝ) : Prop :=
  ∀ {r : ℕ} [Nonempty (Ix.{u} r)] (V : LocalSpace (panel v) (Ix.{u} r)) (h : V.simple),
    Summands.discrete v (smoothCode Y V h) → ∀ t : ℝ,
      unitarizable (twist V (normPower v (-t))).r ↔ t = e (smoothCode Y V h)

namespace RingData
variable (R : RingData Y v)

/-- The unique irreducible quotient of the actual standard module
in descending order, depending only on the given multiset. -/
def langlands (e : IrrepLabel v → ℝ) : Prop :=
  ∀ W : Ordered v, multisegment (v:=v) (W.entries Y) →
    (W.entries Y).Pairwise (fun a b ↦ e b ≤ e a) →
    letI : Nonempty (Ix.{u} W.n) := ⟨⟨⟨0,W.rank⟩⟩⟩
    ∃ (V : LocalSpace (panel v) (Ix.{u} W.n)) (h : V.simple), epi W.module V ∧
      smoothCode Y V h = R.U.L (W.entries Y) ∧
        ∀ U : LocalSpace (panel v) (Ix.{u} W.n), U.simple → epi W.module U →
          linkedSpaces (v:=v) U V

def tadic {e : IrrepLabel v → ℝ} (hu : exponent Y e) (hl : R.langlands e)
    (ht : respectsIsomorphisms Y.correspondence) : R.classes.Tadic where
  exponent := e
  unitary x hx t := by
    obtain ⟨n,hn,D,hD,hi,rfl⟩ := hx
    letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,hn⟩⟩⟩
    have hh : Summands.discrete v (smoothCode Y (onFin (smoothModels Y) D) (onFin_simple Y D)) := by
      rw [onFin_code Y hD]
      exact ⟨n,hn,D,hD,hi,rfl⟩
    rw [← onFin_code Y hD, R.unitary_power hn]
    exact hu _ _ hh t
  L := R.U.L
  exhaust := R.U.exhaust
  rodier := R.U.rodier
  ordered s hs ho x := by
    obtain ⟨W,rfl⟩ := Ordered.choose_entries Y (segments hs).1
      (fun y hy ↦ ((segments hs).2 y hy).1)
    rw [W.quotient_iff R]
    letI : Nonempty (Ix.{u} W.n) := ⟨⟨⟨0,W.rank⟩⟩⟩
    obtain ⟨V,hV,hq,he,hu⟩ := hl W hs ho
    constructor
    · rintro ⟨U,hU,h₁,rfl⟩
      exact (code_of_label (ht hU hV (hu U hU h₁))).trans he
    rintro rfl
    exact ⟨V,hV,hq,he⟩

end RingData

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoStandardDirectSum
section


/-! # The direct sum formula on concrete normalized inductions -/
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

namespace Normalized
open scoped Multiplicative

open ClassesAt
namespace Ordered
variable (W : Ordered v)

def blockParameter (Y : CuspidalData.{u}) (i : Ix.{u} W.m) : ClassesAt.Factor v :=
  letI : Nonempty (Ix.{u} (W.d i)) := ⟨⟨⟨0,W.positive i⟩⟩⟩
  ⟨_,(Y.correspondence.atPlace v).param (W.V i) (W.irreducible i)⟩

def parameters (Y : CuspidalData.{u}) : List (ClassesAt.Factor v) :=
  List.ofFn fun j : Fin W.m ↦ W.blockParameter Y ⟨j⟩

theorem map_label (Y : CuspidalData.{u}) :
    (W.parameters Y).map ClassesAt.label = W.entries Y := by
  rw [parameters,List.map_ofFn]
  rfl

end Ordered

/-- For a quotient of an actual decreasing standard module the
simultaneous Weil and monodromy operators are the block direct sum. -/
def directSum (Y : CuspidalData.{u}) (e : IrrepLabel v → ℝ) : Prop :=
  ∀ W : Ordered v, multisegment (v:=v) (W.entries Y) →
    (W.entries Y).Pairwise (fun a b ↦ e b ≤ e a) →
    letI : Nonempty (Ix.{u} W.n) := ⟨⟨⟨0,W.rank⟩⟩⟩
    ∀ V : LocalSpace (panel v) (Ix.{u} W.n), ∀ h : V.simple, epi W.module V →
      EquiAction (testOperators false id ((Y.correspondence.atPlace v).param V h))
        (localSum (fun p : ClassesAt.Factor v ↦ testOperators false id p.2) (W.parameters Y))

theorem RingData.cohen (R : RingData Y v) {e : IrrepLabel v → ℝ}
    (h : directSum Y e) : R.classes.cohen e := by
  intro L hL hd ho r _ D _ hq
  have hs : multisegment (v:=v) (L.map ClassesAt.label) := by
    refine ⟨by simpa using hL,?_⟩
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact ⟨p.1,(hd p hp).1,p.2,(hd p hp).2.1,(hd p hp).2.2,rfl⟩
  obtain ⟨W,hW⟩ := Ordered.choose_entries Y (segments hs).1
    (fun y hy ↦ ((segments hs).2 y hy).1)
  have he : (L.map ClassesAt.label).Pairwise (fun a b ↦ e b ≤ e a) := List.pairwise_map.mpr ho
  rw [← hW] at hq hs he
  obtain ⟨V,hV,hq,hx⟩ := (W.quotient_iff R _).mp hq
  letI : Nonempty (Ix.{u} W.n) := ⟨⟨⟨0,W.rank⟩⟩⟩
  have hv := equal.mpr (h W hs he V hV hq)
  apply equal.mp
  rw [code_sum] at hv ⊢
  refine hx.symm.trans (hv.trans ?_)
  change ((↑(W.parameters Y) : Multiset (ClassesAt.Factor v)).map (ClassesAt.label (v:=v))).sum =
    ((↑L : Multiset (ClassesAt.Factor v)).map (ClassesAt.label (v:=v))).sum
  rw [Multiset.map_coe,Multiset.map_coe,W.map_label,hW]

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoNormalizedGeneric
section


/-! # Generic decomposition for actual smooth induced modules -/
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

namespace Normalized
open scoped Multiplicative

open ClassesAt

/-- Generic decomposition up to permutation and the approximately
tempered range for a unitarizable generic representation. -/
def generic (Y : CuspidalData.{u}) (e : IrrepLabel v → ℝ) : Prop :=
  ∀ {n : ℕ} [Nonempty (Ix.{u} n)] (V : LocalSpace (panel v) (Ix.{u} n)), V.simple →
    hasWhittaker (b:=v) V →
    ∃ W : Ordered v, multisegment (v:=v) (W.entries Y) ∧ value W.module = value V ∧
      (∀ U : Ordered v, multisegment (v:=v) (U.entries Y) → value U.module = value V →
        (U.entries Y).Perm (W.entries Y)) ∧
      (unitarizable V.r → ∀ x ∈ W.entries Y, ∀ y ∈ W.entries Y, e y - e x < 1)

namespace RingData
variable (R : RingData Y v)

theorem product_at [Nonempty (Ix.{u} n)] (hn : 0 < n)
    (V : LocalSpace (panel v) (Ix.{u} n)) (h : V.simple) (W : Ordered v) :
    R.classes.ordered (W.entries Y) = R.classes.atom (smoothCode Y V h) ↔
      value W.module = value V := by
  rw [W.product]
  change (W.factors R.P).prod = R.P.atLabel Y (smoothCode Y V h) ↔ _
  rw [R.P.at_smooth Y _ h hn,← R.T.module.injective.eq_iff,R.T.induction,R.T.simple]

theorem lapidMao {e : IrrepLabel v → ℝ} (h : generic Y e) : R.classes.lapidMao e := by
  rintro x ⟨r,hr,V,hV,hg,rfl⟩
  letI : Nonempty (Ix.{u} r) := ⟨⟨⟨0,hr⟩⟩⟩
  obtain ⟨W,hW,hw,hu,hb⟩ := h V hV hg
  refine ⟨W.entries Y,⟨hW,(R.product_at hr V hV W).mpr hw⟩,?_,?_⟩
  · rintro t ⟨ht,he⟩
    obtain ⟨U,rfl⟩ := Ordered.choose_entries Y (segments ht).1
      (fun y hy ↦ ((segments ht).2 y hy).1)
    exact hu U ht ((R.product_at hr V hV U).mp he)
  intro hs
  change R.classes.unitary (R.P.atLabel Y (smoothCode Y V hV)) at hs
  rw [R.P.at_smooth Y _ hV hr,R.unitary_simple] at hs
  exact hb hs

end RingData

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoLocalFamily
section


/-! # A common family of local representation-theoretic inputs -/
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

namespace Normalized
open scoped Multiplicative

/-- The local theorems in one representation ring and one
correspondence. The power and composition-factor identities above
are consequences, so they need no fields here. -/
structure LocalTheorems (Y : CuspidalData.{u}) (v : Place K) where
  R : RingData Y v
  e : IrrepLabel v → ℝ
  normalize : exponent Y e
  decreasing : R.langlands e
  unitary : R.unitaryDual
  cohen : directSum Y e
  lapidMao : generic Y e

def LocalTheorems.inputs (A : LocalTheorems Y v) (ht : respectsIsomorphisms Y.correspondence) :
    A.R.classes.Inputs where
  bernstein := A.R.binary A.unitary
  tadic := A.R.tadic A.normalize A.decreasing ht
  cohen := A.R.cohen A.cohen
  lapidMao := A.R.lapidMao A.lapidMao
  jordan := A.R.jordan

structure LocalFamily (Y : CuspidalData.{u}) where
  atPlace : ∀ {F : Type u} [Field F] [NumberField F] (w : Place F), LocalTheorems Y w

def LocalFamily.classification (J : LocalFamily Y) (ht : respectsIsomorphisms Y.correspondence) :
    AtAll Y where
  atPlace v := (J.atPlace v).R.classes
  inputs v := (J.atPlace v).inputs ht

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoNormalizedTransfer
section


/-! # Specialization of the finite and archimedean representation-theoretic inputs -/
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
open Length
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

open SignedSatake.Reflection


/-- Representation-theoretic inputs at finite and infinite places. -/
def NormalizedTransfer (Y : CuspidalData.{u}) {E : Arithmetic.{u}} (B : Definite.BorelTheorem E)
    (A : CuspidalModel.Family Y.factors) : Prop :=
  Schur.BorelWeil ∧ ∃ (_C : Length.Normalized.LocalFamily Y) (μ : DiscreteSpectrum.{u}), discreteSpectrum Y μ ∧
    ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
      (J : FieldView K K') (f : Eligible J),
      letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
      ∀ n : ℕ, ∀ hn : 0 < n,
        letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
        ∀ b : Nonempty (Definite.Setup J), publishedAt
          (FiniteVector.standardRational (n:=n) B b.some.valid (Definite.plain b.some.real)) Y A μ E (Definite.standard_model B (Definite.plain b.some.real) b.some.valid n)



theorem NormalizedTransfer.published {B : Definite.BorelTheorem E} {A : CuspidalModel.Family Y.factors}
    (G : NormalizedTransfer Y B A) (ht : respectsIsomorphisms Y.correspondence) :
    PublishedTransfer Y B A := by
  obtain ⟨bw,C,μ,mw,h⟩ := G
  exact ⟨bw,C.classification ht,μ,mw,h⟩

theorem NormalizedTransfer.speh {E₁ : Arithmetic.{u}} {A : CuspidalModel.Family Y.factors}
    (G : NormalizedTransfer Y (Definite.ReferenceClassNumber.borel (Definite.Adelic.class_numbers E₁)) A)
    (hF : restrictionLaw Y.correspondence)
    (hG : LocalLanglands.SmoothDual.GelfandKazhdan.{u})
    (hD : LocalLanglands.SmoothDual.DualLaw Y.correspondence)
    (E₀ : ArtinInputs.{u}) (ht : respectsIsomorphisms Y.correspondence)
    (hχ : LocalCharacter.Compatible Y.correspondence)
    (m : HeckeIndependence A) : SpehTransfer E₁ Y A :=
  (G.published ht).speh hF hG hD E₀ ht hχ m

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoSplitCenter
section


/-! # The real split centre and its full idele norm -/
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

/-- The real split center at infinity is given by a common positive
real scalar at all embeddings. The finite part is trivial. -/
def diagonal (K : Type u) [Field K] [NumberField K] : ℂˣ →* LocalWD.Infinity.components K where
  toFun z := ⟨fun _ ↦ powAbs 1 z,fun _ ↦ by
    change ((‖z.val‖ ^ (1 : ℝ) : ℝ) : ℂ) = conj (((‖z.val‖ ^ (1 : ℝ) : ℝ) : ℂ))
    rw [Complex.conj_ofReal]⟩
  map_one' := by apply Subtype.ext;funext s;exact map_one _
  map_mul' _ _ := by apply Subtype.ext;funext s;exact map_mul _ _ _

def scalar (K : Type u) [Field K] [NumberField K] : ℂˣ →* Idelic K :=
  (MonoidHom.inr _ _).comp (diagonal K)

theorem continuous_diagonal : Continuous (diagonal K) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_pi fun _ ↦ cont_powAbs 1

theorem continuous_scalar : Continuous (scalar K) :=
  continuous_const.prodMk continuous_diagonal

theorem at_scalar (z : ℂˣ) (σ : Emb K) : ((scalar K z).2.val σ).val = (‖z.val‖ : ℂ) := by
  change ((‖z.val‖ ^ (1 : ℝ) : ℝ) : ℂ) = _
  rw [Real.rpow_one]

theorem all_scalars (r : ℝ) (hr : 0 < r) :
    ∃ z : ℂˣ, ∀ σ : Emb K, ((scalar K z).2.val σ).val = (r : ℂ) := by
  refine ⟨Units.mk0 (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne'),fun σ ↦ ?_⟩
  rw [at_scalar,Units.val_mk0,Complex.norm_real,Real.norm_of_nonneg hr.le]

theorem product (K : Type u) [Field K] [NumberField K] (z : ℂˣ) :
    (archProduct K (diagonal K z)).val = (‖z.val‖ : ℂ) ^ Fintype.card (Emb K) := by
  rw [archProduct,powers_eval]
  simp only [zpow_one]
  exact (Finset.prod_congr rfl (fun s _ ↦ at_scalar z s)).trans (by simp)

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoSplitPower
section


/-! # Root of the global determinant norm on the real split centre -/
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

open NumberField.Units.dirichletUnitTheorem

def degree (K : Type u) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ((Fintype.card (Emb K) : ℝ) * n)⁻¹

def rootNorm (K : Type u) [Field K] [NumberField K] (n : ℕ) : ClassChar K :=
  Modulus.power K (degree K n)

theorem dividing (K : Type u) [Field K] [NumberField K] (hn : 0 < n)
    (a : ℝ) (ha : 0 ≤ a) :
    ((a ^ Fintype.card (Emb K) : ℝ) ^ degree K n) ^ n = a := by
  letI : Nonempty (Emb K) := ⟨(w₀ (K:=K)).embedding.toRatAlgHom⟩
  have hm : (Fintype.card (Emb K) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hx : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← Real.rpow_natCast_mul ha,← Real.rpow_mul_natCast ha]
  have he : (Fintype.card (Emb K) : ℝ) * degree K n * n = 1 := by
    unfold degree
    rw [mul_right_comm,mul_inv_cancel₀ (mul_ne_zero hm hx)]
  rw [he,Real.rpow_one]

theorem root_value (K : Type u) [Field K] [NumberField K] (hn : 0 < n) (z : ℂˣ) :
    (rootNorm K n).full (scalar K z) ^ n = powAbs 1 z := by
  change ((rootNorm K n).fin 1 * ((rootNorm K n).inf (diagonal K z))) ^ n = _
  rw [map_one,one_mul]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  change (((‖(archProduct K (diagonal K z)).val‖ ^ degree K n : ℝ) : ℂ) ^ n) =
    ((‖z.val‖ ^ (1 : ℝ) : ℝ) : ℂ)
  rw [product,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    ← Complex.ofReal_pow,dividing K hn _ (norm_nonneg _),Real.rpow_one]

theorem idempotent (K : Type u) [Field K] [NumberField K] (z : ℂˣ) :
    scalar K (powAbs 1 z) = scalar K z := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Subtype.ext
  funext σ
  apply Units.ext
  rw [at_scalar,at_scalar]
  change (‖((‖z.val‖ ^ (1 : ℝ) : ℝ) : ℂ)‖ : ℂ) = _
  rw [Real.rpow_one,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoSplitTwist
section


/-! # One common unitary character cancelling the real split centre -/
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

variable {ω : Idelic K →* ℂˣ}

def inverse (ω : Idelic K →* ℂˣ) : ℂˣ →* ℂˣ := (ω.comp (scalar K))⁻¹

theorem continuous_inverse (h : Continuous ω) : Continuous (inverse ω) :=
  (h.comp continuous_scalar).inv

/-- The inverse of the given unitary center, extended by the
appropriate fractional power of the global determinant norm. -/
def correction (n : ℕ) (h : Continuous ω) : ClassChar K where
  fin := (inverse ω).comp (rootNorm K n).fin
  inf := (inverse ω).comp (rootNorm K n).inf
  cont := (continuous_inverse h).comp (rootNorm K n).cont
  arch := (continuous_inverse h).comp (rootNorm K n).arch
  principal x := by
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,← map_mul,(rootNorm K n).principal,map_one]

theorem correction_full (n : ℕ) (h : Continuous ω) (z : Idelic K) :
    (correction n h).full z = inverse ω ((rootNorm K n).full z) :=
  (map_mul (inverse ω) ((rootNorm K n).fin z.1) ((rootNorm K n).inf z.2)).symm

theorem correction_unitary (n : ℕ) (h : Continuous ω) (hu : ∀ z, ‖(ω z).val‖ = 1) :
    IsUnitary (correction n h) := by
  intro z
  rw [correction_full]
  change ‖(ω (scalar K ((rootNorm K n).full z)))⁻¹.val‖ = 1
  rw [Units.val_inv_eq_inv_val,norm_inv,hu,inv_one]

def trivial (ω : Idelic K →* ℂˣ) : Prop := ∀ z : ℂˣ, ω (scalar K z) = 1

theorem cancels (hn : 0 < n) (h : Continuous ω) :
    trivial ((correction n h).full ^ n * ω) := by
  intro z
  rw [MonoidHom.mul_apply,MonoidHom.pow_apply,correction_full,← map_pow,root_value K hn]
  change (ω (scalar K (powAbs 1 z)))⁻¹ * ω (scalar K z) = 1
  rw [idempotent,inv_mul_cancel]

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoTwistTransport
section


/-! # Twisting full cuspidal intertwiners and reflecting equality -/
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

variable {X Y : IntegralSpace K n} {e : X.V ≃ₗ[Coefficient.{u}] Y.V}

def constant : ScalarLine K := ⟨fun _ ↦ 1,continuous_const,rfl,fun _ _ ↦ (one_mul _).symm⟩

theorem constant_iff {x y : Form K n} {r : Arc K n} :
    firstDerivative constant r x y ↔ Derivative r x y := by
  simp only [firstDerivative,constant,map_one,mul_one,Derivative]

theorem commute (hf : ∀ g x, e (X.minimal.space.action g x) =
    Y.minimal.space.action g (e x))
    (hk : ∀ k x, e (X.minimal.rotate k x) = Y.minimal.rotate k (e x))
    (hl : lieIntertwines X Y e) : Commutes X Y e := by
  refine ⟨hf,hk,?_⟩
  intro r x
  apply Subtype.ext
  exact uniqueDerivative (constant_iff.mp
    (hl constant r x (X.minimal.direction r x) (constant_iff.mpr (X.minimal.derive r x).choose_spec)))
    (Y.minimal.derive r (e x)).choose_spec

def twistIso (D : ClassChar K) (e : X.V ≃ₗ[Coefficient.{u}] Y.V) :
    (twistSpace X D).V ≃ₗ[Coefficient.{u}] (twistSpace Y D).V :=
  ((Unitarize.equiv X.read D).symm.trans e).trans (Unitarize.equiv Y.read D)

theorem twistIso_apply (D : ClassChar K) (e : X.V ≃ₗ[Coefficient.{u}] Y.V) (x : X.V) :
    twistIso (X:=X) (Y:=Y) D e (Unitarize.equiv X.read D x) =
      Unitarize.equiv Y.read D (e x) := by
  unfold twistIso
  exact congrArg (fun t : X.V ↦ Unitarize.equiv Y.read D (e t))
    ((Unitarize.equiv X.read D).symm_apply_apply x)

theorem twist_intertwines (D : ClassChar K) (h : Commutes X Y e) :
    Commutes (twistSpace X D) (twistSpace Y D) (twistIso (X:=X) (Y:=Y) D e) := by
  constructor
  · intro g y
    obtain ⟨x,rfl⟩ := (Unitarize.equiv X.read D).surjective y
    rw [finite_twist,map_smul,twistIso_apply,twistIso_apply,finite_twist,h.finite]
  · intro k y
    obtain ⟨x,rfl⟩ := (Unitarize.equiv X.read D).surjective y
    rw [twistIso_apply]
    change twistIso (X:=X) (Y:=Y) D e
      ((X.read.twist D).discrete.toMinimal.rotate k (Unitarize.equiv X.read D x)) =
      ((Y.read.twist D).discrete.toMinimal.rotate k (Unitarize.equiv Y.read D (e x)))
    rw [Unitarize.rotate,map_smul,Unitarize.rotate,twistIso_apply]
    exact congrArg (fun y ↦ ((Change.character (n:=n) D).factor (k.val,1)).val •
      Unitarize.equiv Y.read D y) (h.compact k x)
  · intro r y
    obtain ⟨x,rfl⟩ := (Unitarize.equiv X.read D).surjective y
    rw [tangent_twist,twistIso_apply,twistIso_apply,tangent_twist,h.derived]

theorem untwist (D : ClassChar K) (h : (twistSpace X D).V = (twistSpace Y D).V) : X.V = Y.V :=
  Submodule.map_injective_of_injective (Change.character D).pullback.injective h

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end
