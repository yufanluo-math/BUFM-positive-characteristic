import CoreBatch10916
import CoreBatch16164
import CoreBatch00629
import CoreBatch10887
import Packed743.B0060
import CoreBatch10929


-- CompleteTransfers
section



/-! # Local classification with transport on the two complete fields -/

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

open CuspidalData PlaceRing.DirectArtin in
def CompleteClassification (W : CuspidalData.{u}) : Prop :=
  completedLaw W.correspondence ∧ dualCompatibility W.correspondence ∧
    ∃ b : UnshiftedInduction.{u},
      (∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        ∃ _O : LocalSupport.FixedParabolicClassification
          (W.correspondence.inverse.all (inductionFromParameters W b)).models v,
          ∀ χ : ClassChar N, discreteCharacter
            (W.correspondence.inverse.all (inductionFromParameters W b)).models
            W.symbols.family.weilSystem v χ.fin)



theorem CompleteClassification.classify (h : CompleteClassification W) : LocalClassification W :=
  ⟨completedLaw.natural h.1,h.2⟩

def CompleteTransfers (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  CompleteClassification Y ∧
    ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E), onHaarSpectrum Y A H

theorem CompleteTransfers.haar {A : Family W.factors}
    (h : CompleteTransfers W A) : HaarTransfers W A :=
  ⟨h.1.classify,h.2⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- WeightedSpectrum
section



/-! # One highest weight spectrum for the two transfer theorems -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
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
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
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
set_option maxHeartbeats 4200000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

variable {Ξ : InertDecompositions Q}

def weightedSet (P : RationalChart Q) : Set (FiniteVector Q) := {W | OccursAt P W}

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem occurs_iff (P : RationalChart Q) (W : FiniteVector Q) :
    appears (weightedSet P) W ↔ OccursAt P W := by
  constructor
  · intro h
    by_cases ha : W.trivialWeight
    · exact (zero_iff P ha).mpr (h.1 ha)
    exact h.2 ha
  · intro h
    exact ⟨fun ha ↦ (zero_iff P ha).mp h,fun _ ↦ h⟩

def localData (P : RationalChart Q) (W : FiniteVector Q) (hw : ClassicalAt P W) :
    localSource Q :=
  W.source (fun ha ↦ hw.occurs.period ha)

def classicalForward (P : RationalChart Q)
    (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∀ W : FiniteVector Q, ∀ hw : ClassicalAt P W,
    normLists Y A Ξ E hQ (localData P W hw)

def classicalDescent (P : RationalChart Q) (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  let X := Y.packets.spectrum.catalogue
  ∀ {S : Set (Place K)} {ℓ : ℕ}, Admissible J S ℓ →
  ∀ U : Subgroup (∀ v, Q.B.K v), ProductLevel S ℓ U →
  ∀ π : (X.cusps K' n).Rep, CM J → (X.cusps K' n).zero π →
  (∀ s, ActsAsConjugation s → ConjugateDual A π s) →
  (∀ y : Place K', Reduction.below K y ∉ S → ((X.cusps K' n).finitePart π |>.localAt y).unramified) →
  ∃ W : FiniteVector Q, ∃ hw : ClassicalAt P W,
    let d := localData P W hw
    (∀ v ∉ S, HasFixed ((d.parts v).r.comp (Q.B.K v).subtype)) ∧
    normComparison Ξ E Y.correspondence hQ d ({⟨n,π⟩} : Multiset (X.Term K'))


theorem classicalForward.transfer (H : classicalForward P Y A Ξ E hQ) :
    forward (weightedSet P) Y A Ξ E hQ := by
  intro W hw
  exact H W ((occurs_iff P W).mp hw).realize

theorem classicalDescent.transfer (H : classicalDescent P Y A Ξ E hQ) :
    descent (weightedSet P) Y A Ξ E hQ := by
  intro S ℓ hS U hu π hcm h0 hπ hp
  obtain ⟨W,hw,hf,hg⟩ := H hS U hu π hcm h0 hπ hp
  exact ⟨W,(occurs_iff P W).mpr hw.occurs,hf,hg⟩

def withWeights (P : RationalChart Q) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors) (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∃ D : HaarDecompositions Q,
    classicalForward P Y A D.count.original E hQ ∧
    classicalDescent P Y A D.count.original E hQ

theorem withWeights.haar (h : withWeights P Y A E hQ) : withHaar Y A E hQ := by
  obtain ⟨D,hf,hd⟩ := h
  exact ⟨D,weightedSet P,hf.transfer,hd.transfer⟩

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- WeylWeight
section



/-! # One family of minimal parabolics for both directions of transfer -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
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
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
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
set_option maxHeartbeats 4200000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

variable {Ξ : InertDecompositions Q}


structure Elementary (Q : Roster C (ULift.{u} (Fin n)) J) where
  chart : ∀ v : Place K, ¬ Completions.SplitAt J v →
    SignedSatake.Reflection.Based (Q.B.op v) (Q.B.cp v) (n / 2)

def Elementary.haar (D : Elementary Q) : HaarDecompositions Q where
  chart v hv := (D.chart v hv).chamber

def withWalls (P : RationalChart Q) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors) (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∃ D : Elementary Q,
    classicalForward P Y A D.haar.count.original E hQ ∧
    classicalDescent P Y A D.haar.count.original E hQ

theorem withWalls.weights (h : withWalls P Y A E hQ) : withWeights P Y A E hQ := by
  obtain ⟨D,hf,hd⟩ := h
  exact ⟨D.haar,hf,hd⟩

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue

end BUFM.Primes.Marking.Ambient.Projection
end

end


-- ConcreteWeightTransfers
section



/-! # Transfer for the explicit spaces of highest weight functions -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7900000
set_option synthInstance.maxHeartbeats 7900000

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
variable {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
namespace Spherical

variable {T : LocalSupport.Bijections R₂} {B₀ : LocalTheorems.{u}}

open SatakeChoice Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

def onWeightSpaces (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n,
      letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
      ∀ b : Nonempty (Definite.Setup J), FiniteVector.withWeights
        (FiniteVector.standardRational (n:=n) B b.some.valid (Definite.plain b.some.real)) Y A E
        (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)


theorem onWeightSpaces.haar {B : Definite.BorelTheorem E} (h : onWeightSpaces Y A B) :
    onHaarSpectrum Y A B := by
  intro K K' _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  intro b
  exact (h J f n hn b).haar

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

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

open CuspidalData PlaceRing.DirectArtin in

def WeightedTransfers (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  CompleteClassification Y ∧
    ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E), onWeightSpaces Y A H

theorem WeightedTransfers.complete {A : Family W.factors} (h : WeightedTransfers W A) :
    CompleteTransfers W A :=
  ⟨h.1,fun E H ↦ onWeightSpaces.haar (B:=H) (h.2 E H)⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- ParabolicTransfer
section



/-! # Fixed parabolics use the same forward local correspondence as determinant twists -/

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


open CuspidalData PlaceRing.DirectArtin in
def ParabolicTransfer (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  (completedLaw Y.correspondence ∧ dualCompatibility Y.correspondence ∧
    ∃ B : UnshiftedInduction.{u},
      ∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        Nonempty (LocalSupport.FixedParabolicClassification
          (Y.correspondence.inverse.all (inductionFromParameters Y B)).models v)) ∧
    ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E), onWeightSpaces Y A H

theorem ParabolicTransfer.withTwists {A : Family W.factors} (h : ParabolicTransfer W A)
    (hχ : LocalCharacter.Compatible W.correspondence) : WeightedTransfers W A := by
  obtain ⟨⟨ht,hd,B,hB⟩,hu⟩ := h
  refine ⟨⟨ht,hd,B,?_⟩,hu⟩
  intro N _ _ v
  exact ⟨(hB v).some,LocalCharacter.inverse_formula (T:=W.correspondence)
    hχ (CuspidalData.inductionFromParameters W B) v⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- IntegralAllWeights
section


/-! # Integral fixed vectors outside a finite set for every weight -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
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
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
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
set_option maxHeartbeats 4200000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

variable {Ξ : InertDecompositions Q}



omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem integral_almost_everywhere (W : FiniteVector Q) :
    ∀ᶠ v : Place K in cofinite, HasFixed ((W.parts v).r.comp (Q.B.K v).subtype) := by
  obtain ⟨x,hx⟩ := exists_ne (0 : W.V.space)
  obtain ⟨U,hU⟩ := W.V.smooth x
  obtain ⟨s,hs⟩ := Q.B.finitely_many U.toSubgroup U.isOpen
  have hu : ∀ᶠ v in cofinite, v ∉ s := eventually_cofinite.mpr (by simp)
  filter_upwards [hu] with v hv
  apply ((Q.B.single v).fixed_iff_of_map W.V.simple (W.parts v).simple
    (W.localMap v) (Q.B.K v)).mpr
  rw [← hasFixed_iff_ne_bot]
  refine ⟨x,hx,fun g ↦ hU _ (hs _ ((Q.B.single_base v).enter g.val g.property) ?_)⟩
  intro i hi
  exact Q.B.diff (i:=v) (k:=i) (fun e ↦ hv (e ▸ hi)) g.val

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem integral_above (W : FiniteVector Q) :
    ∀ᶠ y : Place K' in cofinite, HasFixed
      ((W.parts (Reduction.below K y)).r.comp (Q.B.K (Reduction.below K y)).subtype) :=
  eventually_cofinite.mpr (above_finite (L:=K')
    (eventually_cofinite.mp W.integral_almost_everywhere))

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- TransferByClasses
section



/-! # Local transfer and contragredients using the smooth dual -/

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


open CuspidalData PlaceRing.DirectArtin in
def ClassTransfer (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  (completedLaw Y.correspondence ∧ LocalLanglands.SmoothDual.GelfandKazhdan.{u} ∧
    LocalLanglands.SmoothDual.DualLaw Y.correspondence ∧
    ∃ B : UnshiftedInduction.{u},
      ∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        Nonempty (LocalSupport.FixedParabolicClassification
          (Y.correspondence.inverse.all (inductionFromParameters Y B)).models v)) ∧
    ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E), onWeightSpaces Y A H


theorem ClassTransfer.parabolic {A : Family W.factors} (h : ClassTransfer W A)
    (ht : respectsIsomorphisms W.correspondence) : ParabolicTransfer W A := by
  obtain ⟨⟨he,hG,hL,hB⟩,hu⟩ := h
  exact ⟨⟨he,LocalLanglands.SmoothDual.comparison W.correspondence ht hG hL,hB⟩,hu⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- InertNormFrame
section


/-! # The unramified parameter on the entire isobaric sum -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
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
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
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
set_option maxHeartbeats 4200000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

variable {Ξ : InertDecompositions Q}



/-- A single identification of the unramified parameter on the standard
representation. The vector space on the left has the paired Satake coordinates.
No assertion about individual Euler factors is part of this identification. -/
structure NormFrame {X : LocalWD.Catalogue.{u}} (y : Place K') {I : Type u}
    (g : I → X.Term K') (t : Twisted.Diag n) where
  e : (Twisted.Slots n → ℂ) ≃ₗ[ℂ] ((i : I) → Fin (g i).1 → ℂ)
  nil : ∀ x i, ((termData (g i)).localAt y).N *ᵥ e x i = 0
  inertia : ∀ σ x i,
    (((termData (g i)).localAt y).r (LocalWeil.incl (reference y) σ)).val *ᵥ e x i = e x i
  frobenius : ∀ x i, e (Twisted.square t *ᵥ x) i = ((termData (g i)).raw y).val *ᵥ e x i

namespace NormFrame
omit [Nonempty (ULift.{u} (Fin n))]
variable {g : I → X.Term K'} {t : Twisted.Diag n}
variable (H : NormFrame y g t)
include H

theorem onto (i : I) (v : Fin (g i).1 → ℂ) : ∃ x, H.e x i = v := by
  obtain ⟨x,hx⟩ := H.e.surjective (Pi.single i v)
  exact ⟨x,by rw [hx,Pi.single_eq_same]⟩

theorem unramified (i : I) : ((termData (g i)).localAt y).unramified := by
  constructor
  · apply Matrix.ext_of_mulVec_single
    intro j
    obtain ⟨x,hx⟩ := H.onto i (Pi.single j 1)
    rw [← hx,H.nil,Matrix.zero_mulVec]
  · ext σ : 1
    apply Units.ext
    change (((termData (g i)).localAt y).r (LocalWeil.incl (reference y) σ)).val = 1
    apply Matrix.ext_of_mulVec_single
    intro j
    obtain ⟨x,hx⟩ := H.onto i (Pi.single j 1)
    rw [← hx,H.inertia,Matrix.one_mulVec]

theorem polynomial [Fintype I] :
    euler (Finset.univ.val.map g) y = (Twisted.square t).charpoly := by
  let d (i : I) := (g i).1
  let T : Isobaric.Blocks d ℂ := fun i ↦ ((termData (g i)).raw y).val
  let f := H.e.trans (LinearEquiv.piCurry ℂ (κ:=fun i ↦ Fin (d i)) fun _ _ ↦ ℂ).symm
  have he : f.conj (toLin' (Twisted.square t)) = toLin' (blockDiagonal' T) := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := f.surjective v
    rw [LinearEquiv.conj_apply_apply,f.symm_apply_apply,toLin'_apply,toLin'_apply]
    funext ⟨i,j⟩
    change H.e (Twisted.square t *ᵥ x) i j = (blockDiagonal' T *ᵥ f x) ⟨i,j⟩
    rw [H.frobenius]
    simp [mulVec,dotProduct,Fintype.sum_sigma,blockDiagonal'_apply]
    rfl
  rw [euler,Multiset.map_map]
  change ∏ i : I, (T i).charpoly = _
  rw [← Isobaric.charpoly_blocks T,← polynomial_of_matrix,← polynomial_of_matrix (Twisted.square t),
    ← he,LinearEquiv.charpoly_conj]

end NormFrame

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- SelectedSplitRows
section


/-! # The opposite split prime for a translated cuspidal list -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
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
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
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
set_option maxHeartbeats 4200000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

variable {Ξ : InertDecompositions Q}



variable {Z₀ : Published.CuspidalModel.Centers Y A K'}

def splitRows (Y : Published.CuspidalData.{u}) {A : Published.CuspidalModel.Family Y.factors}
    (Z₀ : Published.CuspidalModel.Centers Y A K')
    (E : Arithmetic.{u}) (hQ : usualCharts Q) (d : localSource Q) : Prop :=
  ∀ (v : Place K) (hs : Completions.SplitAt J v),
    Z₀.sumAt (selectedPrime J v)
      (SplitPair.pull E hs (sourceParameter Y.correspondence hQ hs (d.parts v)) _
        (above_selected J v))

omit [IsGalois K K'] in
theorem center_euler (l : LocalClassification Y) (m : SatakeChoice.Independence Y.system)
    (Z₀ : Published.CuspidalModel.Centers Y A K') :
    ∀ᶠ y : Place K' in cofinite,
      euler (Finset.univ.val.map (shiftedTerms Z₀)) y =
        (Z₀.discrete l.compatible m).polynomial y :=
  DiscreteFamily.eventually_polynomial (Z:=Z₀.discrete l.compatible m) (f:=Z₀.row)
    (fun b ↦ A.twistedClass_twist l (Z₀.cusp b.1) (shift (Z₀.len b.1) b.2))

theorem splitRows.good (f : Eligible J)
    (l : LocalClassification Y) (m : SatakeChoice.Independence Y.system)
    (hs : splitRows Y Z₀ E hQ d) :
    ∀ᶠ y : Place K' in cofinite, ∀ h : Completions.SplitAt J (Reduction.below K y),
      let v := Reduction.below K y
      let z := selectedPrime J v
      let G := pull E h (sourceParameter Y.correspondence hQ h (d.parts v)) z (above_selected J v)
      let M := G.r (LocalWeil.frob (reference z))⁻¹
      euler (Finset.univ.val.map (shiftedTerms Z₀)) y =
        if y = z then M.val.charpoly else M⁻¹.val.charpoly := by
  obtain ⟨c,hc⟩ := cm_involution f.real f.imaginary f.quadratic
  let R := Z₀.discrete l.compatible m
  filter_upwards [center_euler l m Z₀,R.good,R.goodBelowConjugate hc] with y he hg hu
  intro h
  dsimp only
  rw [he]
  obtain ⟨L⟩ := Z₀.read l m (hs (Reduction.below K y) h)
  by_cases ey : y = selectedPrime J (Reduction.below K y)
  · rw [if_pos ey]
    exact (congrArg R.polynomial ey).trans (L.at_good_center (ey ▸ hg))
  rw [if_neg ey]
  obtain ⟨hf,hp⟩ := hu _ (exchanged_primes f hc (above_selected J _) rfl ey)
  exact hp.trans (L.inverse_at_good_center hf)

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- UniformBaseChange
section



/-! # A single isobaric sum determines the cofinite comparisons -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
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
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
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
set_option maxHeartbeats 4200000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

variable {Ξ : InertDecompositions Q}



variable {Z₀ : Published.CuspidalModel.Centers Y A K'}

def sphericalRows (Ξ : InertDecompositions Q) (d : localSource Q)
    (Z₀ : Published.CuspidalModel.Centers Y A K') : Prop :=
  ∀ (y : Place K') (hs : ¬ Completions.SplitAt J (Reduction.below K y)),
    let v := Reduction.below K y
    HasFixed ((d.parts v).r.comp (Q.B.K v).subtype) →
    ∃ t : Twisted.Diag n,
      ((Ξ.chart v hs).A.principal (Twisted.component t)).Constituent (d.parts v).r ∧
        Nonempty (NormFrame y (shiftedTerms Z₀) t)

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem sphericalRows.read
    (r : sphericalRows Ξ d Z₀) (y : Place K') (hs : ¬ Completions.SplitAt J (Reduction.below K y))
    (hf : HasFixed ((d.parts (Reduction.below K y)).r.comp (Q.B.K (Reduction.below K y)).subtype)) :
    (∀ i, ((termData (shiftedTerms Z₀ i)).localAt y).unramified) ∧
    normTest Ξ (Reduction.below K y) (d.parts (Reduction.below K y))
      (euler (Finset.univ.val.map (shiftedTerms Z₀)) y) := by
  obtain ⟨t,ht,⟨N⟩⟩ := r y hs hf
  exact ⟨N.unramified,t,⟨hf,hs,ht⟩,N.polynomial⟩

theorem all_good (f : Eligible J) (l : LocalClassification Y)
    (m : SatakeChoice.Independence Y.system)
    (hu : ∀ᶠ y : Place K' in cofinite, HasFixed
      ((d.parts (Reduction.below K y)).r.comp (Q.B.K (Reduction.below K y)).subtype))
    (hs : splitRows Y Z₀ E hQ d) (hi : sphericalRows Ξ d Z₀) :
    normComparison Ξ E Y.correspondence hQ d (Finset.univ.val.map (shiftedTerms Z₀)) := by
  filter_upwards [hs.good f l m,hu] with y h hy
  dsimp only
  by_cases ht : Completions.SplitAt J (Reduction.below K y)
  · rw [dif_pos ht]
    exact h ht
  rw [dif_neg ht]
  exact (hi.read y ht hy).2

/-- Only the comparisons at infinity, at one selected place of each split
pair, and on the spherical inert spectrum enter the forward theorem. -/
def strongTransfer (P : RationalChart Q)
    (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∀ W : FiniteVector Q, ∀ hw : ClassicalAt P W,
    let d := localData P W hw
    ∃ Z₀ : Published.CuspidalModel.Centers Y A K', Z₀.arch d.a ∧
      splitRows Y Z₀ E hQ d ∧ sphericalRows Ξ d Z₀

theorem strongTransfer.forward (f : Eligible J) (l : LocalClassification Y)
    (m : SatakeChoice.Independence Y.system)
    (H : strongTransfer P Y A Ξ E hQ) : classicalForward P Y A Ξ E hQ := by
  intro W hw
  obtain ⟨Z₀,hz,hs,hi⟩ := H W hw
  have hg := all_good f l m W.integral_above hs hi
  refine ⟨⟨Z₀,hz,hg⟩,?_,?_⟩
  · intro v hv
    obtain ⟨e,hn,hr⟩ := hs v hv
    exact ⟨Z₀.positions,inferInstance,shiftedTerms Z₀,hg,⟨⟨e,hn,hr⟩⟩⟩
  · intro y hy hf
    exact ⟨Z₀.positions,inferInstance,shiftedTerms Z₀,hg,hi.read y hy hf⟩

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- TransferByLevel
section



/-! # Local transfer from the close-fields diagram on invariant modules -/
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


def FixedLevelLaw {R₀ : ReciprocitySystem.{u}} {R₃ : LocalWeil.Reciprocity R₀}
    (T : LocalSupport.Bijections R₃) : Prop :=
  LocalLanglands.Level.JMExistence R₃ ∧ closeFieldsLaw T

open CuspidalData PlaceRing.DirectArtin in
def LevelTransfer (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  (FixedLevelLaw Y.correspondence ∧ LocalLanglands.SmoothDual.GelfandKazhdan.{u} ∧
    LocalLanglands.SmoothDual.DualLaw Y.correspondence ∧
    ∃ B : UnshiftedInduction.{u},
      ∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        Nonempty (LocalSupport.FixedParabolicClassification
          (Y.correspondence.inverse.all (inductionFromParameters Y B)).models v)) ∧
    ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E), onWeightSpaces Y A H


theorem LevelTransfer.classes {A : Family W.factors} (h : LevelTransfer W A) :
    ClassTransfer W A := by
  obtain ⟨⟨⟨hj,hc⟩,hG,hD,hB⟩,hu⟩ := h
  exact ⟨⟨hc.completed hj,hG,hD,hB⟩,hu⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- DiscreteTermBasis
section



/-! # Simultaneous local bases for the terms of a discrete string -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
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
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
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
set_option maxHeartbeats 4200000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

variable {Ξ : InertDecompositions Q}



open LocalWD.Infinity LocalWD.Infinity.Modulus


variable (Z₀ : Published.CuspidalModel.Centers Y A K')

abbrev plain (b : Z₀.positions) (y : Place K') :=
  ((Y.packets.spectrum.catalogue.cusps K' (Z₀.rank b.1)).finitePart
    (Z₀.cusp b.1)).localAt y

def weightAt (b : Z₀.positions) (y : Place K') : ℂˣ :=
  LocalWD.normPower y (shift (Z₀.len b.1) b.2)

/-- A single basis works on the two operators and every Weil element,
also for a ramified local representation. -/
structure TermBasis (y : Place K') where
  M : ∀ b : Z₀.positions, GL (Fin (Z₀.rank b.1)) ℂ
  nil : ∀ b, (Z₀.parameter b y).N = (M b).val * (plain Z₀ b y).N * (M b).inv
  weil : ∀ b g, ((Z₀.parameter b y).r g).val = (M b).val *
    (((weightAt Z₀ b y ^ exponentAt Y.symbols.family.weilSystem (reference y) g).val) •
      ((plain Z₀ b y).r g).val) * (M b).inv

omit [IsGalois K K'] in
theorem term_bases (l : LocalClassification Y) (y : Place K') :
    Nonempty (TermBasis Z₀ y) := by
  have ht (b : Z₀.positions) :
      Twisted Y.symbols.family.weilSystem (plain Z₀ b y) (Z₀.parameter b y)
        (Modulus.power K' (shift (Z₀.len b.1) b.2)).fin := by
    let r := shift (Z₀.len b.1) b.2
    obtain ⟨a,_,h⟩ := (A.laws.twist (Z₀.cusp b.1) (Modulus.power K' r)).choose_spec
    exact A.twist_by_class l (π:=Z₀.cusp b.1) (τ:=Z₀.row b)
      (C:=Modulus.power K' r) ⟨a,h⟩ y
  choose M hN hw using ht
  refine ⟨M,hN,?_⟩
  intro b g
  exact (hw b g).trans (by rw [norm_on_weil];rfl)

theorem forward_conjugation {a : ℕ} (M : GL (Fin a) ℂ)
    {S T : Matrix (Fin a) (Fin a) ℂ} (h : T = M.val * S * M.inv) (x : Fin a → ℂ) :
    M.val *ᵥ (S *ᵥ x) = T *ᵥ (M.val *ᵥ x) := by
  rw [mulVec_mulVec,mulVec_mulVec,h,mul_assoc _ M.inv M.val,M.inv_val,mul_one]

namespace TermBasis
variable {Z₀}

def changeBasis (R : TermBasis Z₀ y) : Z₀.space ≃ₗ[ℂ] Z₀.space :=
  LinearEquiv.piCongrRight fun b : Z₀.positions ↦
    (Matrix.GeneralLinearGroup.toLin (R.M b)).toLinearEquiv

end TermBasis

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- TransferByField
section



/-! # Local transfer from a single prolongation of the field isomorphism -/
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


def IsomorphicFields {R₀ : ReciprocitySystem.{u}} {R₃ : LocalWeil.Reciprocity R₀}
    (T : LocalSupport.Bijections R₃) : Prop :=
  LocalLanglands.Level.JMExistence R₃ ∧ isoLevelLaw T

open CuspidalData PlaceRing.DirectArtin in
def GeometricTransfer (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  (IsomorphicFields Y.correspondence ∧ LocalLanglands.SmoothDual.GelfandKazhdan.{u} ∧
    LocalLanglands.SmoothDual.DualLaw Y.correspondence ∧
    ∃ B : UnshiftedInduction.{u},
      ∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        Nonempty (LocalSupport.FixedParabolicClassification
          (Y.correspondence.inverse.all (inductionFromParameters Y B)).models v)) ∧
    ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E), onWeightSpaces Y A H


theorem GeometricTransfer.level {A : Family W.factors} (h : GeometricTransfer W A)
    (E : ArtinInputs.{u}) : LevelTransfer W A := by
  obtain ⟨⟨⟨hj,hc⟩,hG,hD,hB⟩,hu⟩ := h
  exact ⟨⟨⟨hj,hc.level E⟩,hG,hD,hB⟩,hu⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- WeylTransfer
section



/-! # Definite transfer with the normalized transform determined by its root data -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7900000
set_option synthInstance.maxHeartbeats 7900000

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
variable {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
namespace Spherical

variable {T : LocalSupport.Bijections R₂} {B₀ : LocalTheorems.{u}}

open SatakeChoice Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

def onRootData (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n,
      letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
      ∀ b : Nonempty (Definite.Setup J), FiniteVector.withWalls
        (FiniteVector.standardRational (n:=n) B b.some.valid (Definite.plain b.some.real)) Y A E
        (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)


theorem onRootData.weights {B : Definite.BorelTheorem E} (h : onRootData Y A B) :
    onWeightSpaces Y A B := by
  intro K K' _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  intro b
  exact (h J f n hn b).weights

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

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


open CuspidalData PlaceRing.DirectArtin in
def StructuralTransfer (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  (IsomorphicFields Y.correspondence ∧ LocalLanglands.SmoothDual.GelfandKazhdan.{u} ∧
    LocalLanglands.SmoothDual.DualLaw Y.correspondence ∧
    ∃ B : UnshiftedInduction.{u},
      ∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        Nonempty (LocalSupport.FixedParabolicClassification
          (Y.correspondence.inverse.all (inductionFromParameters Y B)).models v)) ∧
    ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E), onRootData Y A H


theorem StructuralTransfer.geometric {A : Family W.factors} (h : StructuralTransfer W A) :
    GeometricTransfer W A :=
  ⟨h.1,fun E B ↦ onRootData.weights (B:=B) (h.2 E B)⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RecoverCenters
section


/-! # Recover the cuspidal centers from good block polynomials -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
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
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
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
set_option maxHeartbeats 4200000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

variable {Ξ : InertDecompositions Q}



open LocalWD.Infinity LocalWD.Infinity.Modulus


variable (A : Published.CuspidalModel.Family Y.factors) (l : LocalClassification Y)
    (m : SatakeChoice.Independence Y.system) (E₀ : ArtinInputs.{u})
    (L : DiscreteFamily Y.packets.spectrum.catalogue K')

def actualCenters : Published.CuspidalModel.Centers Y A K' where
  I := L.I
  rank i := (L.block i).a
  len i := (L.block i).b
  positive i := (L.block i).length
  cusp i := (L.block i).center
  conjugate i := A.center_of_block l.compatible m E₀ (L.block i)

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem center_weights {a : (K' →ₐ[ℚ] ℂ) → Fin n → ℤ}
    (h : L.matchesWeight a) : (actualCenters A l m E₀ L).arch a := by
  intro s
  obtain ⟨e,he⟩ := h s
  let Z₀ := actualCenters A l m E₀ L
  choose u hu using fun b : Z₀.positions ↦
    (A.twistedClass_twist l (Z₀.cusp b.1) (shift (Z₀.len b.1) b.2)).infinity s
  let f : Z₀.slots ≃ L.entries :=
    { toFun b := ⟨b.1.1,(u b.1).symm b.2,b.1.2⟩
      invFun b := ⟨⟨b.1,b.2.2⟩,u ⟨b.1,b.2.2⟩ b.2.1⟩
      left_inv := by
        rintro ⟨⟨i,j⟩,k⟩
        dsimp
        rw [Equiv.apply_symm_apply]
      right_inv := by
        rintro ⟨i,j,k⟩
        dsimp
        rw [Equiv.symm_apply_apply] }
  refine ⟨f.trans e,fun b ↦ ?_⟩
  rw [Equiv.trans_apply,← he]
  have eq := hu b.1 ((u b.1).symm b.2)
  rw [Equiv.apply_symm_apply] at eq
  exact eq.trans (congrArg (_ + ·) (shift_cast (Z₀.len b.1.1) b.1.2))

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end
