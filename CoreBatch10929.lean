import CoreBatch10917
import CoreBatch10923
import CoreBatch10924
import CoreBatch10916
import Mathlib.FieldTheory.IsAlgClosed.Basic
import CoreBatch00615
import CoreBatch10752
import CoreBatch10902
import CoreBatch10903
import CoreBatch10465
import CoreBatch00721
import CoreBatch00707
import CoreBatch10755


-- SingleHecke
section


/-! # A single Hecke eigenvalue on a hyperspecial fixed vector -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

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
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {W : CuspidalData.{u}}

namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor

open Matrix IsDedekindDomain

attribute [local instance 4000] instDecidableEqIx

variable {L : Type u} [Field L] [NumberField L] {D E : Type u}
    {X : Space D K n} {Y : Space E L n}

open SinglePlace.Induction.IdeleOrder
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses

open SatakeChoice

open SinglePlace.Induction.CMNorm

open StringLabel
variable {A : Family W.factors}

open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary

open Control.Panel
variable {v : Place K} {c : ℂ} {j : ℕ}

def hasScalar {V : Type u} [AddCommGroup V] [Module (ULift.{u} ℂ) V]
    (v : Place K) (r : LocalGL n v →* Module.End (ULift.{u} ℂ) V)
    (j : ℕ) (c : ℂ) : Prop :=
  ∃ x : V, x ≠ 0 ∧ (∀ k : (panel v).hyp (Ix.{u} n), r k.val x = x) ∧
    ∃ (J : Places (Ix.{u} n) j) (T : Type u) (_ : Fintype T)
      (R : OrdinaryReps ((panel v).hyp (Ix.{u} n)) (step (panel v) J.val) T),
      (∑ y, r (R.line y)) x = complexLift.{u} c • x

def Space.scalarAt (X : Space D K n) (v : Place K) (j : ℕ) (c : ℂ) : Prop :=
  hasScalar v (X.localAt v) j c

theorem Space.scalarAt.lower (h : X.scalarAt v j c)
    {U : LocalSpace (panel v) (Ix.{u} n)} (e : Realizes (v:=v) X U) :
    hasScalar v U.r j c := by
  obtain ⟨x,hx,hk,J,T,i,R,hR⟩ := h
  obtain ⟨B⟩ := e
  obtain ⟨f,hf,he⟩ := B.separate hx
  refine ⟨f x,hf,fun g ↦ ?_,J,T,i,R,?_⟩
  · rw [← he,hk]
  have hr := congrArg f hR
  simp only [LinearMap.sum_apply,map_sum,he,map_smul] at hr ⊢
  exact hr

theorem Family.fixed_of_scalar (A : Family W.factors)
    {π : (W.factors.all K n).Rep} (h : (A.cusps.π π).scalarAt v j c) :
    (((W.system.data K n).finitePart π).localAt v).unramified := by
  obtain ⟨x,hx,hk,_⟩ := h.lower (A.cusps.models.tensor π v)
  exact ((W.factors.all K n).fixed_iff W.correspondence π v).mp ⟨x,hx,hk⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- HeckeScalarValue
section


/-! # A single minuscule eigenvalue on the cuspidal realization -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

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
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {W : CuspidalData.{u}}

namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor

open Matrix IsDedekindDomain

attribute [local instance 4000] instDecidableEqIx

variable {L : Type u} [Field L] [NumberField L] {D E : Type u}
    {X : Space D K n} {Y : Space E L n}

open SinglePlace.Induction.IdeleOrder
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses

open SatakeChoice

open SinglePlace.Induction.CMNorm

open StringLabel
variable {A : Family W.factors}

open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary

open Control.Panel
variable {v : Place K} {c : ℂ} {j : ℕ}

open Isobaric
def normalizedValue (v : Place K) (z : Ix.{u} n → ℂ) (j : ℕ) : ℂ :=
  sphericalValues (sqrtNorm v) z j

theorem complex_value (v : Place K) (z : Ix.{u} n → ℂ) (j : ℕ) :
    sphericalValues (ComplexRoots.root complexLift.{u}.toRingHom v)
      (fun i ↦ complexLift (z i)) j = complexLift.{u} (normalizedValue v z j) := by
  rw [normalizedValue,sphericalValues,sphericalValues,map_mul,map_pow,Finset.esymm_map_val,
    Finset.esymm_map_val,map_sum]
  apply congrArg ((ComplexRoots.root complexLift.{u}.toRingHom v).val ^ (j * (Fintype.card (Ix.{u} n)-j)) * ·)
  exact Finset.sum_congr rfl fun i _ ↦ (map_prod complexLift.{u} z i).symm

theorem Family.scalar_value (A : Family W.factors)
    {π : (W.factors.all K n).Rep} {z : Ix.{u} n → ℂ}
    (h : (A.cusps.π π).scalarAt v j c) (hz : (A.cusps.π π).hecke v z)
    (hj : 0 < j) (hn : j ≤ n) : c = normalizedValue v z j := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  letI : IsAlgClosed (ULift.{u} ℂ) := LocalWD.copyClosed
  letI : CharZero (ULift.{u} ℂ) := (complexLift.{u}).symm.toRingHom.charZero
  let F := W.factors.all K n
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,F.positive π⟩⟩⟩
  let V := F.space π v
  have hi : Panel.FullLevel.HasVector (A:=panel v) V.r := by
    obtain ⟨x,hx,hk,_⟩ := h.lower (A.cusps.models.tensor π v)
    exact ⟨x,hx,fun g hg ↦ hk ⟨g,Panel.Place.include_ordinary hg⟩⟩
  obtain ⟨ξ,hξ,⟨a⟩⟩ := Panel.Frame.Spherical.of_iwahori
    (UpperPoints.atPrime v (Ix.{u} n) 1) V.r (panelVal v)
    (ComplexRoots.root (complexLift.{u}).toRingHom v).ne_zero
    ((placeTopology v).compact_gl _) ((placeTopology v).unit_open (panelVal v))
    (F.simple π v) hi
  have hq : (ComplexRoots.root complexLift.{u}.toRingHom v).val ^ 2 =
      (Fintype.card (panel v).K : ULift.{u} ℂ) := by rw [ComplexRoots.square,PlaceRing.size]
  obtain ⟨x,hx,hk,I,T,i,R,hR⟩ := h.lower (A.cusps.models.tensor π v)
  obtain ⟨y,hy,hm,ht⟩ := hz.lower (A.cusps.models.tensor π v)
  obtain ⟨J,U,k,S,hS⟩ := ht j hj (by simpa using hn)
  apply complexLift.{u}.injective
  rw [← complex_value]
  exact ((smul_left_injective _ hx) (hR.symm.trans (on_embedding a hξ hq R hk))).trans
    ((smul_left_injective _ hy) ((on_embedding a hξ hq S hm).symm.trans hS))

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- ScalarNormalization
section



/-! # Normalization for separate spherical eigenvalue tests -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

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
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {W : CuspidalData.{u}}

namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor

open Matrix IsDedekindDomain

attribute [local instance 4000] instDecidableEqIx

variable {L : Type u} [Field L] [NumberField L] {D E : Type u}
    {X : Space D K n} {Y : Space E L n}

open SinglePlace.Induction.IdeleOrder
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses

open SatakeChoice

open SinglePlace.Induction.CMNorm

open StringLabel
variable {A : Family W.factors}

open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary

open Control.Panel
variable {v : Place K} {c : ℂ} {j : ℕ}


open Isobaric SinglePlace.BaseChange.OrdinaryDual.OrdinaryPair

theorem normalizedParameter (v : Place K) (z : Ix.{u} n → ℂ) :
    Spherical.Parameter (Primes.norm v)
      ((LocalWD.factor v n).val • Matrix.diagonal (fun i : Fin n ↦ z ⟨i⟩))
      (normalizedValue v z) 1 := by
  refine ⟨(sqrtNorm v).val,fun i : Fin n ↦ z ⟨i⟩,(sqrtNorm v).ne_zero,
    LocalWD.sqrt_square _,?_,?_⟩
  · rw [Fintype.card_fin,one_mul,LocalWD.factor] <;> rfl
  intro j _ _
  rw [normalizedValue,sphericalValues,Fintype.card_fin,
    show Fintype.card (Ix.{u} n) = n by simp]
  let e : Fin n ≃ Ix.{u} n := Equiv.ulift.symm
  have h : (Finset.univ : Finset (Fin n)).val.map e = (Finset.univ : Finset (Ix.{u} n)).val :=
    congrArg Finset.val (Finset.univ_map_equiv_to_embedding e)
  rw [← h,Multiset.map_map]
  rfl

theorem normalizedFirst (v : Place K) (z : Ix.{u} n → ℂ) (hn : 0 < n) :
    normalizedValue v z 1 = Potential.firstValue v z := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h := (normalizedParameter v z).first one_ne_zero
  rw [trace_smul,smul_eq_mul,trace_diagonal,one_mul] at h
  rw [← h,Potential.firstValue]
  exact congrArg ((LocalWD.factor v n).val * ·)
    (Equiv.sum_comp (Equiv.ulift.symm : Fin n ≃ Ix.{u} n) z)

theorem normalizedCoefficient (v : Place K) (z : Ix.{u} n → ℂ) (hj : 0 < j) (hn : j ≤ n) :
    (-1 : ℂ)^j * (eulerAt v z).coeff (n-j) =
      (Primes.norm v : ℂ)^(triangles j) * normalizedValue v z j := by
  simpa only [Spherical.elementary,one_pow,one_mul,Fintype.card_fin,eulerAt] using
    (normalizedParameter v z).value one_ne_zero hj (by simpa using hn)

theorem Family.first_scalar (A : Family W.factors) (l : LocalClassification W)
    {π : (W.factors.all K n).Rep} (h : (A.cusps.π π).scalarAt v 1 c) :
    ∃ z : Ix.{u} n → ℂ, (A.cusps.π π).hecke v z ∧ c = Potential.firstValue v z := by
  have hz := A.satake l π v (A.fixed_of_scalar h)
  have hn := (W.factors.all K n).positive π
  exact ⟨_,hz,(A.scalar_value h hz zero_lt_one hn).trans (normalizedFirst v _ hn)⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- FirstScalar
section



/-! # Trace comparison using one spherical operator -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace
open Matrix Module IsLocalRing Reduction Primes Completions
open Specialization AuxiliaryPrime Coefficient CyclicTower OrderedFlag Dwork.Hecke
open Induction SingleBlock Reduction.Avoidance Dwork.Binary
open AtCoefficient CutAt Crystalline
namespace Potential
open BaseChange BaseChange.Satake.Cuspidal BaseChange.Satake.Cuspidal.LocalWD
open BaseChange.OrdinaryDual BaseChange.OrdinaryDual.OrdinaryPair PlaceRing
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 465000
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {E₀ : ArtinInputs.{u}} {W : LocalWD.Polar.Spectra.{u}}
    {Z : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity Z}
    {Φ : RationalTheory.{u}}
    {r : GK K →* GL ι V.D} {C : AlgebraicField K}
    {c : Closure V.D ≃+* Cplx.{u}} {π : (W.systems K (Fintype.card ι)).Rep}
    {a : Highest.Weight K (Fintype.card ι)}
    {t : GK K →* GL ι (Closure V.D)}
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {P₁ : DirectArtin.Family.{u}} {U : LocalWD.Polar.Operations W P₁.weilSystem}
    {D₀ : RawSystems P₁}

variable {E L : Type u} [Field E] [Field L] [CharZero E] [IsAlgClosed E]
    {κ : ℤ_[p] →+* V.D} {j : FractionRing V.D →+* E}
open BUFM.Periods.Weil.Splitting
variable {G : Type u} [Group G]

open LargeResidual LargeResidual.CompactSylow

open Hodge.TensorLabel.Weights
open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData

open LocalWD.Polar Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {Φ₀ : Rational.PeriodRings} {J : FinitePairs.FunctionalAttachment Φ₀ Y A}

open Dwork.Correction Filter
variable {D : Coefficient.Comparison V.D} {x : (Y.factors.all K (Fintype.card ι)).Rep}
    {s : GK K →* GL ι (Closure V.D)}


def scalarTrace (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (D : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep) (s : GK K →* GL ι (Closure V.D)) : Prop :=
  ∃ S : Set (Place K), S.Finite ∧ ∀ v ∉ S, ∃ c : ℂ,
    (A.cusps.π x).scalarAt v 1 c ∧ (s (reference v).φ⁻¹).val.trace = D.j c

omit [Fact p.Prime] [CharZero V.D] in
theorem scalarTrace.first (l : LocalClassification Y) (h : scalarTrace Y A D x s) :
    firstChoice Y A D x s := by
  obtain ⟨S,hS,h⟩ := h
  refine ⟨S,hS,?_⟩
  intro v hv
  obtain ⟨c,hc,ec⟩ := h v hv
  obtain ⟨z,hz,e⟩ := A.first_scalar l hc
  exact ⟨reference v,rfl,z,hz,ec.trans (congrArg D.j e)⟩


end Potential
end BUFM.PositiveBG.SinglePlace
end

end


-- ScalarProjection
section


/-! # The single-coordinate projections of a spherical eigensystem -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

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
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {W : CuspidalData.{u}}

namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor

open Matrix IsDedekindDomain

attribute [local instance 4000] instDecidableEqIx

variable {L : Type u} [Field L] [NumberField L] {D E : Type u}
    {X : Space D K n} {Y : Space E L n}

open SinglePlace.Induction.IdeleOrder
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses

open SatakeChoice

open SinglePlace.Induction.CMNorm

open StringLabel
variable {A : Family W.factors}

open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary

open Control.Panel
variable {v : Place K} {c : ℂ} {j : ℕ}


theorem Space.hecke.scalarAt {z : Ix.{u} n → ℂ}
    (h : X.hecke v z) (hj : 0 < j) (hn : j ≤ n) :
    X.scalarAt v j (normalizedValue v z j) := by
  obtain ⟨x,hx,hk,hD⟩ := h
  obtain ⟨J,T,i,R,hR⟩ := hD j hj (by simpa using hn)
  refine ⟨x,hx,hk,J,T,i,R,?_⟩
  rw [← complex_value]
  exact hR

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- TrivialPolarTwist
section


/-! # Self-duality from the unramified values of the polarizing character -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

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
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {W : CuspidalData.{u}}

namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor

open Matrix IsDedekindDomain

attribute [local instance 4000] instDecidableEqIx

variable {L : Type u} [Field L] [NumberField L] {D E : Type u}
    {X : Space D K n} {Y : Space E L n}

open SinglePlace.Induction.IdeleOrder
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses

open SatakeChoice

open SinglePlace.Induction.CMNorm

open StringLabel
variable {A : Family W.factors}

open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary

open Control.Panel
variable {v : Place K} {c : ℂ} {j : ℕ}


def PolarAtGood {Z : Realizations.{u}} (A : Family Z) (π : (Z.all K n).Rep) : Prop :=
  ∃ (τ : (Z.all K n).Rep) (C : ClassChar K), (A.cusps.π π).byDual (A.cusps.π τ) ∧
    (A.cusps.π π).byTwist (A.cusps.π τ) C.fin ∧
    ∀ᶠ v : Place K in cofinite, Angular.valueAt C.fin v = 1

theorem Family.trivialAway (A : Family W.factors) (l : LocalClassification W)
    (hm : HeckeIndependence A)
    {π τ : (W.factors.all K n).Rep} {C : ClassChar K}
    (ht : (A.cusps.π π).byTwist (A.cusps.π τ) C.fin)
    (hc : ∀ᶠ v : Place K in cofinite, Angular.valueAt C.fin v = 1) : τ = π := by
  have h := A.twist_by_class l (π:=π) (τ:=τ) (C:=C) ht
  have m : SatakeChoice.Independence W.system := HeckeIndependence.traces hm l
  apply Catalogue.IndependentTraces.single (X:=W.packets.spectrum.catalogue)
    (K:=K) (n:=n) m.traces
  filter_upwards [good_units C.smooth,hc] with v hu hv
  have e := h.polynomial hu
  rw [hv,Units.val_one,one_smul] at e
  exact e

theorem PolarAtGood.dual (l : LocalClassification W) (hm : HeckeIndependence A)
    {π : (W.factors.all K n).Rep} (h : PolarAtGood A π) :
    (A.cusps.π π).byDual (A.cusps.π π) := by
  obtain ⟨τ,C,hd,ht,hc⟩ := h
  have he := A.trivialAway l hm (π:=π) (τ:=τ) (C:=C) ht hc
  rwa [he] at hd

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- ParameterDiagram
section



/-! # Inflation on the common image and independence of the prolongation -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}

namespace LocalLanglands.Level
open Topology Filter Patch IsLocalRing PlaceRing.DirectArtin
open DefiniteCatalogue.Intrinsic.Spherical
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L} {d : FractionRing (O y) ≃+* FractionRing (O x)}

open DeligneSL CuspidalBlocks

variable {σ : group (reference y) ≃* group (reference x)}

open PositiveBG.CompletionOne PlaceRing.DirectArtin.AlgebraicUnits

/-- Conjugacy on a common quotient, for the extension used in a local diagram. -/
def Diagram (d : FractionRing (O y) ≃+* FractionRing (O x))
    (φ : Phi y n) (ψ : Phi x n) : Prop :=
  ∃ (b : Ω y ≃+* Ω x) (hb : aboveMap d b) (N : Subgroup (AlgebraicUnits.Chart.Loc x)) (_ : N.Normal),
    ∀ H : (readAt hb N).range = (atQuotient N).range,
    ∃ (θ : (atQuotient N).range × Two →* GL (Fin n) ℂ) (S : GL (Fin n) ℂ),
      (∀ g t, φ (g,t) * S = S * θ (pulls (N:=N) hb H.le g,t)) ∧
      ∀ k t, ψ (k,t) = θ ((atQuotient N).rangeRestrict k,t)

theorem Diagram.inflate (E : ArtinInputs.{u}) {ψ : Phi x n} {P : Parameter (reference x) n}
    (h : JM R ψ P) {a : Ω y ≃+* Ω x} (ha : aboveMap d a)
    (hs : ∀ g, Carries a g (σ g)) {φ : Phi y n} (hd : Diagram d φ ψ) :
    ∃ S : GL (Fin n) ℂ, ∀ g t, φ (g,t) * S = S * ψ (σ g,t) := by
  obtain ⟨b,hb,N,hn,hq⟩ := hd
  have he := common_image ha hb hs N
  obtain ⟨θ,S,hS,hψ⟩ := hq he
  refine transport_parameter E h ha hb hs S ?_
  intro g k hc t
  rw [hS,hψ,pulls_eq (N:=N) hb he.le hc]

end LocalLanglands.Level

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- ProlongationLaw
section



/-! # The split close-fields diagram stated for isomorphisms of local fields -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 510000

namespace DefiniteCatalogue


open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}

open LocalIndices LocalIndices.Roster

open CMFactors.CuspidalBlocks Completions

variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}

open LocalWD.LinearLabels

open CMFactors.FullComponents.LocalFactors

open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}


variable {ι κ : Type u} [Fintype ι] [Fintype κ]

open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic

variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods

open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}

open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical


open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 11800000

variable {v : Place K} {y : Place K'}

variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}


open SatakeChoice
variable {W : LocalWD.SatakeChoice.System.{u}}

open LocalWD.Infinity LocalWD.Infinity.LocalType LocalWD.Infinity.LocalType.Logarithm
open SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments

open PlaceRing.DirectArtin PlaceRing.LocalWeil

open LocalSupport.LocalLanglands.Level

open PositiveBG.CompletionOne

/-- The local input mentions no embedding of global fields or comparison of global primes. -/
def isoLevelLaw (T : LocalSupport.Bijections R₂) : Prop :=
  ∀ {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L}
    (d : FractionRing (PlaceRing.O y) ≃+* FractionRing (PlaceRing.O x)),
    ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
      {V : LocalSpace (panel x) ι} {U : LocalSpace (panel y) ι}
      (hV : V.simple) (hU : U.simple),
    ∀ (r l : ℕ), 0 < r → 2 ^ (Fintype.card ι - 1) * r < l →
    Identified d l → HasVector U r → HasVector V r → HeckeMatch d r U V →
    ∀ (φ : Phi y (Fintype.card ι)) (ψ : Phi x (Fintype.card ι)),
    JM R₂ φ ((T.atPlace y).param U hU) →
    JM R₂ ψ ((T.atPlace x).param V hV) →
    Diagram d φ ψ

theorem isoLevelLaw.level (h : isoLevelLaw T) (E : ArtinInputs.{u}) : closeFieldsLaw T := by
  intro F L _ _ _ _ _ x y J e hn d hd σ hσ hi hf ι _ _ _ V U hV hU r l hr hl hid hu hv he φ ψ hφ hψ
  obtain ⟨a,ha,hs⟩ := realization J e hn hd hσ
  exact (h d hV hU r l hr hl hid hu hv he φ ψ hφ hψ).inflate E hψ ha hs

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- WeilClosureImage
section



/-! # The local Weil image on the chosen algebraic closure
The trivial normal subgroup suffices for the image diagram when the
two local fields are isomorphic. Its range records the full Weil group. -/

noncomputable section
namespace BUFM.PositiveBG
open Primes Reduction Module IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD LocalWD.Parameter.LocalClass
open LocalWD.SplitPair SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped Classical
universe u
set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 330000
namespace CompletionOne
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    {v : Place K} {t : Place L}
open PlaceRing.LocalWeil AlgebraicUnits.Chart

noncomputable def extension (d : FractionRing (O t) ≃+* FractionRing (O v)) : Ω t ≃+* Ω v :=
  IsAlgClosure.equivOfEquiv (Ω t) (Ω v) d

theorem above_extension (d : FractionRing (O t) ≃+* FractionRing (O v)) :
    aboveMap d (extension d) :=
  IsAlgClosure.equivOfEquiv_algebraMap (Ω t) (Ω v) d

theorem action_injective (v : Place K) : Function.Injective (localAction v) := by
  intro g h e
  have e' := ((chosen v).onto (reference v).frob.1).symm.injective e
  have he := congrArg Subtype.val e'
  exact Subtype.ext he

theorem trivial_quotient_injective (v : Place K) :
    Function.Injective (QuotientGroup.mk' (⊥ : Subgroup (Loc v))) := by
  intro g h e
  exact inv_mul_eq_one.mp (show g⁻¹ * h = 1 from QuotientGroup.eq.mp e)

theorem image_injective (v : Place K) :
    Function.Injective (atQuotient (⊥ : Subgroup (Loc v))) :=
  (trivial_quotient_injective v).comp (action_injective v)

noncomputable def imageEquiv (v : Place K) : group (reference v) ≃*
    (atQuotient (⊥ : Subgroup (Loc v))).range :=
  MonoidHom.ofInjective (image_injective v)

variable {d : FractionRing (O t) ≃+* FractionRing (O v)}
    {a : Ω t ≃+* Ω v} (ha : aboveMap d a)
    (H : (readAt ha (⊥ : Subgroup (Loc v))).range ≤ (atQuotient (⊥ : Subgroup (Loc v))).range)

noncomputable def mapWeil (ha : aboveMap d a)
    (H : (readAt ha (⊥ : Subgroup (Loc v))).range ≤ (atQuotient (⊥ : Subgroup (Loc v))).range) : group (reference t) →* group (reference v) :=
  (imageEquiv v).symm.toMonoidHom.comp (pulls ha H)

theorem mapWeil_eq (g : group (reference t)) :
    readAt ha ⊥ g = atQuotient (⊥ : Subgroup (Loc v)) (mapWeil ha H g) := by
  have he := (imageEquiv v).apply_symm_apply (pulls ha H g)
  have ee := congrArg Subtype.val he.symm
  exact ee

theorem mapWeil_carries (g : group (reference t)) : Carries a g (mapWeil ha H g) := by
  have he : overLoc ha (localAction t g) = localAction v (mapWeil ha H g) :=
    trivial_quotient_injective v (mapWeil_eq ha H g)
  intro x
  rw [← he]
  change _ = a (localAction t g (a.symm (a x)))
  rw [a.symm_apply_apply]

end CompletionOne
end BUFM.PositiveBG
end

end


-- ParameterTests
section




/-! # The isomorphic-field comparison from four restrictions
We compare inertia, a single geometric Frobenius and two integral
elements of the algebraic factor. The closure, the common range
and the parameter on this range are constructed here. -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}

namespace LocalLanglands.Level
open Topology Filter Patch IsLocalRing PlaceRing.DirectArtin
open DefiniteCatalogue.Intrinsic.Spherical
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L} {d : FractionRing (O y) ≃+* FractionRing (O x)}

open DeligneSL CuspidalBlocks

variable {σ : group (reference y) ≃* group (reference x)}

open PositiveBG.CompletionOne PlaceRing.DirectArtin.AlgebraicUnits


variable {φ : Phi y n} {ψ : Phi x n}

noncomputable def restriction (φ : Phi y n) : group (reference y) →* GL (Fin n) ℂ where
  toFun g := φ (g,1)
  map_one' := map_one φ
  map_mul' a b := by rw [← map_mul]; simp

def testAt (d : FractionRing (O y) ≃+* FractionRing (O x))
    (φ : Phi y n) (ψ : Phi x n) (S : GL (Fin n) ℂ)
    (g : group (reference y)) : Prop :=
  ∀ k : group (reference x), Carries (extension d) g k →
    φ (g,1) * S = S * ψ (k,1)

def FourTests (d : FractionRing (O y) ≃+* FractionRing (O x))
    (φ : Phi y n) (ψ : Phi x n) : Prop :=
  ∃ S : GL (Fin n) ℂ,
    (∀ i, testAt d φ ψ S (LocalWeil.incl (reference y) i)) ∧
    testAt d φ ψ S (geometricLift (reference y) (reference y).frob) ∧
    φ (1,DeligneSL.upper 1) * S = S * ψ (1,DeligneSL.upper 1) ∧
    φ (1,DeligneSL.reflection) * S = S * ψ (1,DeligneSL.reflection)

theorem onWeil (S : GL (Fin n) ℂ)
    (hi : ∀ i, testAt d φ ψ S (LocalWeil.incl (reference y) i))
    (hf : testAt d φ ψ S (geometricLift (reference y) (reference y).frob))
    (f : group (reference y) →* group (reference x))
    (hc : ∀ g, Carries (extension d) g (f g)) :
    ∀ g, φ (g,1) * S = S * ψ (f g,1) := by
  let s := (MulAut.conj S).toMonoidHom.comp ((restriction ψ).comp f)
  have aux (g) (hg : testAt d φ ψ S g) : restriction φ g = s g := by
    change φ (g,1) = S * ψ (f g,1) * S⁻¹
    exact eq_mul_inv_iff_mul_eq.mpr (hg _ (hc _))
  have e : restriction φ = s := LocalWeil.hom_ext (reference y) (reference y).frob
    (aux _ hf) (fun i ↦ aux _ (hi i))
  intro g
  apply eq_mul_inv_iff_mul_eq.mp
  exact DFunLike.congr_fun e g

noncomputable def onRange (ψ : Phi x n) :
    (atQuotient (⊥ : Subgroup (AlgebraicUnits.Chart.Loc x))).range × Two →* GL (Fin n) ℂ :=
  ψ.comp ((imageEquiv x).symm.toMonoidHom.prodMap (MonoidHom.id Two))

theorem onRange_eq (ψ : Phi x n) (k : group (reference x)) (t : Two) :
    ψ (k,t) = onRange ψ ((atQuotient (⊥ : Subgroup (AlgebraicUnits.Chart.Loc x))).rangeRestrict k,t) := by
  change ψ (k,t) = ψ ((imageEquiv x).symm (imageEquiv x k),t)
  rw [MulEquiv.symm_apply_apply]

theorem FourTests.diagram (h : FourTests d φ ψ)
    (hφ : RegularSL φ) (hψ : RegularSL ψ) : Diagram d φ ψ := by
  obtain ⟨S,hi,hf,hu,hw⟩ := h
  refine ⟨extension d,above_extension d,⊥,inferInstance,fun H ↦
    ⟨onRange ψ,S,?_,onRange_eq ψ⟩⟩
  let f := mapWeil (above_extension d) H.le
  have hw' := onWeil S hi hf f (mapWeil_carries _ _)
  have hs := DeligneSL.two_tests (φ:=φ) (ψ:=ψ) hφ hψ S hu hw
  intro g t
  change φ (g,t) * S = S * ψ (f g,t)
  have hx : ∀ (k : group (reference y)), φ (k,t) = φ (k,1) * φ (1,t) :=
    fun k ↦ by rw [← map_mul]; simp
  have hy : ∀ (k : group (reference x)), ψ (k,t) = ψ (k,1) * ψ (1,t) :=
    fun k ↦ by rw [← map_mul]; simp
  rw [hx g,hy (f g),mul_assoc,hs,← mul_assoc,hw',mul_assoc]

end LocalLanglands.Level

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- KernelArithmetic
section





/-! # From cup-product nondegeneracy to the finite-level duality data -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Reduction.Classes Primes Primes.Marking TameGeometry Geometry Incidence Series

namespace Published
open PlaceRing.DirectArtin


open PlaceRing Primes.Catalogue Sites Completions
open FiniteComparison.FiniteExtensions.Independent

variable {K : Type u} [Field K] [NumberField K]
variable {d : FiniteReciprocity.{u}}

structure KernelPairings (d : FiniteReciprocity.{u}) (K : Type u) [Field K] [NumberField K] :
    Prop where
  finite : ∀ (p : ℕ) [Fact p.Prime], CompletedEuler K p
  global : ∀ (p : ℕ) [Fact p.Prime], ArchEuler K p
  three : RealBase K → ∀ (p : ℕ) [Fact p.Prime], RealLocalization K p
  exactness : ∃ I : ∀ v : Place K, CyclicInvariant (d (O v)), RealBase K →
    ∀ (p : ℕ) [Fact p.Prime], FinalArrow.ExactPerPlace
      (fun v ↦ traceOfCyclic (d:=d) (v:=v) (I v)) p
  cups : RealBase K → ∀ (p : ℕ) [Fact p.Prime], CompactSecond.FiniteRing.DetectionAt K p

theorem KernelPairings.cyclic (P : KernelPairings d K) (hc : HilbertClass K)
    (l : LocalGeneration K) : CyclicPairings d K := by
  refine {P with cups := ?_}
  intro t p _
  obtain ⟨I,hI⟩ := P.exactness
  let D := fun v ↦ traceOfCyclic (d:=d) (v:=v) (I v)
  let N : d.every.theorems.fields.allFields.FiniteNorm := d.every.theorems.fields.test.norm
  obtain ⟨J,hJ⟩ := traceAt_changes D N
  have he := FinalArrow.ExactPerPlace.fixed hJ (hI t p)
  exact (P.cups t p).rings hc l (P.three t p) he.right

open TameGeometry.MatrixTheorem SinglePlace SinglePlace.BaseChange.Satake.Cuspidal
structure KernelArithmetic.{a} (D : FiniteReciprocity.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], IntegralLevels.ConjugacyDensity F
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], KernelPairings D K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.StructuralTheorems.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.UnitType.Components D p
  products : TensorCompletion.LemmaThree.{a}


theorem KernelArithmetic.hilbert (E : KernelArithmetic d)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.every.theorems.fields.allFields K) :
    HilbertClass K := by
  let P := d.every.theorems.fields.allFields
  have t : P.FiniteNorm := d.every.theorems.fields.test.norm
  have N : ∀ (K : Type u) [Field K] [NumberField K], LocalWD.Infinity.Global.NormTheorem P K :=
    fun K _ _ ↦ ((B K).normGroups d.every.theorems.fields.test).fixed t
  let R := LocalSymbols.assembled
    (LocalWD.Infinity.Global.finite (LocalWD.Infinity.Global.forget N))
    (fun F _ _ ↦ (E.split F).exact.quotients)
  exact Induction.GlobalArtin.hilbert (PlaceRing.DirectArtin.Global P.family R)

theorem KernelArithmetic.framed (E : KernelArithmetic d)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.every.theorems.fields.allFields K) :
    FramedArithmetic d :=
  { E with dual := fun K _ _ ↦ (E.dual K).cyclic (E.hilbert B) (E.localGen.finite.generates K) }

end Published
end BUFM.PositiveBG
end

end


-- ResidualArithmetic
section



/-! # Arithmetic with the valuation ring form of BLGHT, Lemma 3.3 -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Reduction.Classes Primes Primes.Marking TameGeometry Geometry Incidence Series

namespace Published
open PlaceRing.DirectArtin


open PlaceRing Primes.Catalogue Sites Completions
open FiniteComparison.FiniteExtensions.Independent

variable {K : Type u} [Field K] [NumberField K]
variable {d : FiniteReciprocity.{u}}

open TameGeometry.MatrixTheorem SinglePlace SinglePlace.BaseChange.Satake.Cuspidal
structure ResidueArithmetic.{a} (D : FiniteReciprocity.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], IntegralLevels.ConjugacyDensity F
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], KernelPairings D K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.StructuralTheorems.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.UnitType.Components D p
  products : TensorCompletion.PublishedProducts.{a}


theorem ResidueArithmetic.kernels (E : ResidueArithmetic d) : KernelArithmetic d :=
  { E with products := E.products.three }

end Published
end BUFM.PositiveBG
end

end


-- SupportArithmetic
section



/-! # Arithmetic with just the two top degree inputs in local cohomology -/
noncomputable section
namespace BUFM.Geometry.Parameters.Punctured.Cohomology
open IsLocalRing

structure TopDegree.{a} : Prop where
  vanish : ∀ (A : Type a) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
    [IsAdicComplete (maximalIdeal A) A] (d : ℕ), ringKrullDim A = d →
    ∀ I : Ideal A, 0 < ringKrullDim (A ⧸ I) → Subsingleton (groups I d)
  nonzero : ∀ (A : Type a) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (d : ℕ), 0 < d → ringKrullDim A = d → Nontrivial (groups (maximalIdeal A) d)

universe v
theorem TopDegree.complete (h : TopDegree.{v}) : ClassicalResults.{v} where
  sequence := SupportSequence.mayer_vietoris
  vanish := h.vanish
  nonzero := h.nonzero

end BUFM.Geometry.Parameters.Punctured.Cohomology
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Reduction.Classes Primes Primes.Marking TameGeometry Geometry Incidence Series

namespace Published
open PlaceRing.DirectArtin


open PlaceRing Primes.Catalogue Sites Completions
open FiniteComparison.FiniteExtensions.Independent

variable {K : Type u} [Field K] [NumberField K]
variable {d : FiniteReciprocity.{u}}

open TameGeometry.MatrixTheorem SinglePlace SinglePlace.BaseChange.Satake.Cuspidal
structure SupportArithmetic.{a} (D : FiniteReciprocity.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], IntegralLevels.ConjugacyDensity F
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], KernelPairings D K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.StructuralTheorems.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.TopDegree.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.UnitType.Components D p
  products : TensorCompletion.PublishedProducts.{a}


theorem SupportArithmetic.residue (E : SupportArithmetic d) : ResidueArithmetic d :=
  { E with cohomology := E.cohomology.complete }

end Published
end BUFM.PositiveBG
end

#print axioms BUFM.PositiveBG.Published.SupportArithmetic.residue


end


-- JrRecTwo
section




/-! # The degree-two Poitou–Tate arrow, without a chosen reciprocity system -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open AlgebraicUnits AlgebraicUnits.Chart
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000

namespace Poitou
variable {K : Type u} [Field K] [NumberField K]

/-- A Brauer invariant at one completion with the ordinary unramified
normalization of the local fundamental class. -/
structure LocalInvariant (v : Place K) where
  iso : HTwo (algebraic (AtCompletion.identity v)) ≃+ CompactSupport.Circle
  normalized : Carry.Unramified (R:=O v) iso.toAddMonoidHom

/-- Pull back the local invariant by extension of scalars, for an arbitrary
embedding into the completed algebraic closure. The real invariant is read on
the sign of the normalized cocycle. -/
inductive At (I : ∀ v : Place K, LocalInvariant v) (R : Infinity K) :
    Place K ⊕ R.W → (H : Subgroup (GK K)) → Invariant H.subtype → Prop
  | finite (v : Place K) (w : RootIdeal K) (h : Above w v) (C : AlgebraicUnits.Chart v w) :
    At I R (.inl v) (decomp w) ((I v).iso.toAddMonoidHom.comp
      (ScalarMap.extension (l:=(decomp w).subtype) (r:=AtCompletion.identity v)
        (e:=C.onto h) C.i (C.compatibility h)))
  | real (i : R.W) (φ : Invariant (R.lift i).subgroup.subtype)
      (ι : AlgebraicClosure K →+* ℂ)
      (hc : ∀ z, ι (actOn (R.c i) z) = star (ι z))
      (hv : ∀ z : ZTwo (algebraic (R.lift i).subgroup.subtype),
        φ (qTwo _ z) =
          if 0 < (ι (valSc (entry (R.lift i).generator z))).re then 0 else AtReal.midpoint) :
    At I R (.inr i) (R.lift i).subgroup φ

/-- The final two maps in the nine-term sequence for the roots of
unity, with the full dual of the global group of invariants. -/
def DegreeTwo (I : ∀ v : Place K, LocalInvariant v) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p → ∀ (R : Infinity K)
    {U : Type u} [Fintype U] (f : U → Place K ⊕ R.W), Invariants.Enumeration S R f →
    ∀ (d : U → Subgroup (GK K)) (φ : ∀ i, Invariant (d i).subtype),
      (∀ i, At I R (f i) (d i) (φ i)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : GK K →* G) (q : Restricted S π)
      (e : G →* ℤ_[p]), FiniteLevels e → ∀ he : ∀ g, e (π g) = cyclotomic K p g,
      ∀ b, 0 < b →
        Function.Exact (locTwo (Tate K e b) (collection d q.quotient.continuous))
          (FinalArrow.pairing (sum_invariants d φ q.quotient.continuous he b) (Tate K e b))

variable (d : FiniteReciprocity.{u}) (I : ∀ v : Place K, LocalInvariant v)

/-- Identify the invariant on every cyclic extension, including ramified
ones, with the convention of an arbitrary finite reciprocity system. -/
def chosen (v : Place K) : CyclicInvariant (d (O v)) :=
  Carry.realize _ (I v).iso.toAddMonoidHom (I v).iso.injective (I v).normalized

theorem compare {R : Infinity K} {x : Place K ⊕ R.W} {H : Subgroup (GK K)}
    {φ : Invariant H.subtype}
    (h : TraceAt (fun v ↦ Published.traceOfCyclic (d:=d) (chosen d I v)) R x H φ) :
    At I R x H φ := by
  cases h with
  | finite v w h =>
    exact .finite v w h (chart_exists h).some
  | real i =>
    obtain ⟨ι,_,hc⟩ := (R.lift i).lift
    exact .real i _ ι hc (AtReal.Comparison.brauer_value (R.lift i) ι hc)

theorem per_place {p : ℕ} [Fact p.Prime] (h : DegreeTwo I p) :
    FinalArrow.ExactPerPlace (fun v ↦ Published.traceOfCyclic (d:=d) (chosen d I v)) p := by
  intro S hs hp R U _ f hf a φ hφ
  exact h S hs hp R f hf a φ (fun i ↦ compare d I (hφ i))

end Poitou
end BUFM.PositiveBG.Journal
end

#print axioms BUFM.PositiveBG.Journal.Poitou.per_place

end


-- JrRecPoitou
section



/-! # Last maps of Poitou–Tate and the compact duality morphism -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000


open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite

namespace Poitou
variable {K G M U : Type u} [Field K] [NumberField K] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [AddCommGroup M]
    {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {R : Infinity K} {f : U → Place K ⊕ R.W} {d : U → Subgroup (GK K)}
    {π : GK K →* G} {e : G →* ℤ_[p]} {I : ∀ v : Place K, LocalInvariant v}

/-- Česnavičius, Theorem 5.1, last two places of the exact sequence,
for a finite module and its Cartier dual. -/
def Terminal (I : ∀ v : Place K, LocalInvariant v) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p → ∀ (R : Infinity K)
    {U : Type u} [Fintype U] (f : U → Place K ⊕ R.W), Invariants.Enumeration S R f →
    ∀ (d : U → Subgroup (GK K)) (φ : ∀ i, Invariant (d i).subtype),
      (∀ i, At I R (f i) (d i) (φ i)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : GK K →* G) (q : Restricted S π)
      (e : G →* ℤ_[p]), FiniteLevels e → ∀ he : ∀ g, e (π g) = cyclotomic K p g,
      ∀ b, 0 < b → ∀ (M : Type u) [AddCommGroup M] [Finite M] (A : Action G M),
      IsLocallyConstant A → (∀ x, p^b • x = (0 : M)) →
      let t := FinalArrow.pairing (sum_invariants d φ q.quotient.continuous he b) A
      Function.Exact (locTwo A (collection d q.quotient.continuous)) t ∧ Function.Surjective t

theorem two (h : Terminal I p) : DegreeTwo I p := by
  intro S hs hp R U _ f hf d φ hφ G _ _ _ _ π q e he hε b hb
  haveI := finite_mu K p b
  exact (h S hs hp R f hf d φ hφ π q e he hε b hb _ (Tate K e b)
    (scale_lc (he b)) (fun x ↦ Subtype.ext x.property)).1

theorem at_site {x : Place K ⊕ R.W} {D : Subgroup (GK K)} (h : Site R x D) :
    ∃ φ, At I R x D φ := by
  cases h with
  | finite v w h =>
    exact ⟨_,.finite _ _ h (AlgebraicUnits.chart_exists h).some⟩
  | real i =>
    obtain ⟨ι,_,hc⟩ := (R.lift i).lift
    exact ⟨_,.real i _ ι hc (AtReal.Comparison.brauer_value (R.lift i) ι hc)⟩

theorem injective_three [Fintype U] [Finite M]
    (H : Terminal I p) (C : CompactDual.At K p)
    (hs : S.Finite) (hp : ContainsP S p) (hf : Invariants.Enumeration S R f)
    (hd : ∀ i, Site R (f i) (d i)) (q : Restricted S π) (he : FiniteLevels e)
    (hε : ∀ g, e (π g) = cyclotomic K p g) (hb : 0 < b)
    (A : Action G M) (ha : IsLocallyConstant A) (hm : ∀ x, p^b • x = (0 : M)) :
    DegreeThreeInjective A (collection d q.quotient.continuous) := by
  choose φ hφ using fun i ↦ at_site (I:=I) (hd i)
  haveI := finite_mu K p b
  letI : Module (ZMod (p^b)) M := AddCommGroup.zmodModule hm
  obtain ⟨ht,h₀⟩ := H S hs hp R f hf d φ hφ π q e he hε b hb M A ha hm
  obtain ⟨_,h₃⟩ := C S hs hp R f hf d hd π q e he hε b hb M A ha (scale_lc (he b))
  exact CompactDual.high_of_adjunction h₃ _ ht h₀

end Poitou
end BUFM.PositiveBG.Journal
end

#print axioms BUFM.PositiveBG.Journal.Poitou.injective_three

end


-- JrRecReal
section



/-! # Real localization, also for dyadic modules -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000


open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite

namespace Poitou
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {I : ∀ v : Place K, LocalInvariant v}

theorem real_injective (L : LocalDimension K p) (H : Terminal I p)
    (C : CompactDual.At K p) : RealLocalization K p := by
  intro S hs hp R G _ _ _ _ π q b hb M _ _ A ha hm c hc h₃ hR
  letI : Fintype S := hs.fintype
  let w : S → RootIdeal K := fun v ↦ (Reduction.prime_above v.val).choose
  have hw (v : S) : Above (w v) v.val := (Reduction.prime_above v.val).choose_spec
  let f := Sum.map (Subtype.val : S → Place K) (id : R.W → R.W)
  let d : S ⊕ R.W → Subgroup (GK K) :=
    Sum.elim (fun v ↦ decomp (w v)) (fun i ↦ (R.lift i).subgroup)
  have hd : ∀ i, Site R (f i) (d i) := by
    rintro (v|i)
    · exact .finite _ _ (hw v)
    · exact .real i
  obtain ⟨e,he,hε⟩ := cyclotomic_lift hp q
  apply injective_three H C hs hp (labels S R) hd q he hε hb A ha hm c hc h₃
  rintro (v|i)
  · let j := π.comp (decomp (w v)).subtype
    have hj : Continuous j := q.quotient.continuous.comp continuous_subtype_val
    let y := fun g h k ↦ c (j g) (j h) (j k)
    have hy : LC₃ y := hc.comp_continuous (show Continuous (Prod.map j (Prod.map j j)) from
      hj.prodMap (hj.prodMap hj))
    have hy' (g h k l) : d₃ (A.comp j) y g h k l = 0 := by
      change A (j g) (c (j h) (j k) (j l)) - c (j (g*h)) (j k) (j l) +
        c (j g) (j (h*k)) (j l) - c (j g) (j h) (j (k*l)) + c (j g) (j h) (j k) = 0
      rw [map_mul,map_mul,map_mul]
      exact h₃ _ _ _ _
    obtain ⟨z,hz,h⟩ := finite_vanish L (hw v) hb (A.comp j) (ha.comp_continuous hj) hm y hy hy'
    exact ⟨z,hz,fun g i k ↦ congrFun (congrFun (congrFun h g) i) k⟩
  · exact hR i

end Poitou
end BUFM.PositiveBG.Journal
end

#print axioms BUFM.PositiveBG.Journal.Poitou.real_injective

end
