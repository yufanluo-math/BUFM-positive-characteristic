import InertiaCriterion
import CoreBatch10887
import CoreBatch16173
import CoreBatch00629
import CoreBatch10465
import CoreBatch00672
import CoreBatch10849
import CoreBatch10929
import CoreBatch10907
import CoreBatch00604
import CoreBatch10916


-- JMForWeil
section




/-! # The normalized Jacobson–Morozov construction on the local Weil group -/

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


open DeligneSL.Chains
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift

def root (R : LocalWeil.Reciprocity R₁) (x : Place F) :
    group (reference x) →* ℂˣ := (LocalWD.weight R (reference x) 2)⁻¹

theorem root_sq (R : LocalWeil.Reciprocity R₁) (g : group (reference x)) :
    (root R x g).val ^ 2 = (Primes.norm x : ℂ) ^ (-exponentAt R (reference x) g) := by
  change ((LocalWD.factor x 2 ^ exponentAt R (reference x) g)⁻¹).val ^ 2 = _
  rw [half_square,LocalWD.factor_square]
  simp

theorem existence (R : LocalWeil.Reciprocity R₁) : JMExistence R := by
  intro F _ _ x n _ D h
  have he (g : group (reference x)) :
      (D.r g).val * D.N * (D.r g).inv = (root R x g).val ^ 2 • D.N := by
    rw [root_sq]
    exact h.2.2.1 g
  exact from_inertia (LocalWeil.incl (reference x)) (LocalWeil.frob (reference x))⁻¹
    conjugate_inertia generated D.r D.N h.1 (h.2.2.2 _) h.2.1 he

end LocalLanglands.Level
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.PositiveBG
universe u
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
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


open CuspidalData


open CuspidalData PlaceRing.DirectArtin in
def UnshiftedTransfer (E₀ : Arithmetic.{u}) (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  (isoLevelLaw Y.correspondence ∧ LocalLanglands.SmoothDual.GelfandKazhdan.{u} ∧
    LocalLanglands.SmoothDual.DualLaw Y.correspondence ∧
    ∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        Nonempty (LocalSupport.FixedParabolicClassification
          (Y.correspondence.inverse.all (inductionFromParameters Y actualInduction)).models v)) ∧
    eulerProjection Y A (Definite.ReferenceClassNumber.borel (Definite.Adelic.class_numbers E₀))


variable {E₁ : Arithmetic.{u}}

theorem UnshiftedTransfer.euler {A : Family W.factors} (h : UnshiftedTransfer E₁ W A) :
    EulerTransfer E₁ W A :=
  ⟨⟨⟨LocalLanglands.Level.existence _,h.1.1⟩,h.1.2⟩,h.2⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- WittBasisTransfer
section



/-! # Transfer using integral Witt bases at the inert places -/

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


open SignedSatake.Reflection

/-- The same integral model is used to evaluate the transfer in both directions. -/
structure WittModels (Q : Roster C (ULift.{u} (Fin n)) J) where
  atPlace : ∀ v : Place K, ¬ Completions.SplitAt J v →
    Hyperbolic.Model (Q.B.K v) (n / 2)
  decompositions : ∀ v hv, (atPlace v hv).Decompositions

def WittModels.elementary (M : WittModels Q) : Elementary Q where
  chart v hv := (M.atPlace v hv).based (Q.B.op v) (Q.B.cp v) (M.decompositions v hv)

def fromWitt (P : RationalChart Q) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors) (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∃ M : WittModels Q,
    let D := M.elementary
    eulerTransfer P Y D.haar.count.original E hQ ∧
    chosenDescent P Y A D.haar.count.original E hQ

theorem fromWitt.read (h : fromWitt P Y A E hQ) : fromEuler P Y A E hQ := by
  obtain ⟨D,hf,hd⟩ := h
  exact ⟨D.elementary,hf,hd⟩

end FiniteVector

def wittProjection (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n,
      letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
      ∀ b : Nonempty (Definite.Setup J), FiniteVector.fromWitt
        (FiniteVector.standardRational (n:=n) B b.some.valid (Definite.plain b.some.real)) Y A E
        (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)


theorem wittProjection.euler {B : Definite.BorelTheorem E} (h : wittProjection Y A B) :
    eulerProjection Y A B := by
  intro K K' _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  intro b
  exact (h J f n hn b).read

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.PositiveBG
universe u
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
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


open CuspidalData


open CuspidalData PlaceRing.DirectArtin in
def WittBasisTransfer (E₀ : Arithmetic.{u}) (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  (isoLevelLaw Y.correspondence ∧ LocalLanglands.SmoothDual.GelfandKazhdan.{u} ∧
    LocalLanglands.SmoothDual.DualLaw Y.correspondence ∧
    ∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        Nonempty (LocalSupport.FixedParabolicClassification
          (Y.correspondence.inverse.all (inductionFromParameters Y actualInduction)).models v)) ∧
    wittProjection Y A (Definite.ReferenceClassNumber.borel (Definite.Adelic.class_numbers E₀))


variable {E₁ : Arithmetic.{u}}

theorem WittBasisTransfer.unshifted {A : Family W.factors} (h : WittBasisTransfer E₁ W A) :
    UnshiftedTransfer E₁ W A :=
  ⟨h.1,wittProjection.euler (B:=Definite.ReferenceClassNumber.borel
    (Definite.Adelic.class_numbers E₁)) h.2⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- DefiniteMatrixTransfer
section



/-! # Transfer on the actual local factors of the definite group -/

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


open SignedSatake.Reflection


variable {M₀ : ∀ v : Place K, ¬ Completions.SplitAt J v → Hyperbolic.Model (Q.B.K v) (n / 2)}

def atActual (P : RationalChart Q) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors) (E : Arithmetic.{u}) (hQ : usualCharts Q)
    (M₀ : ∀ v : Place K, ¬ Completions.SplitAt J v → Hyperbolic.Model (Q.B.K v) (n / 2)) : Prop :=
  ∃ h : ∀ v hv, (M₀ v hv).Decompositions,
    let M : WittModels Q := ⟨M₀,h⟩
    let Ξ := M.elementary.haar.count.original
    eulerTransfer P Y Ξ E hQ ∧ chosenDescent P Y A Ξ E hQ

theorem atActual.read (h : atActual P Y A E hQ M₀) : fromWitt P Y A E hQ := by
  obtain ⟨D,hf,hd⟩ := h
  exact ⟨⟨M₀,D⟩,hf,hd⟩

end FiniteVector

def matrixProjection (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n,
      letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
      ∀ b : Nonempty (Definite.Setup J), FiniteVector.atActual
        (FiniteVector.standardRational (n:=n) B b.some.valid (Definite.plain b.some.real)) Y A E
        (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)
        (Definite.standard_model B (Definite.plain b.some.real) b.some.valid n)


theorem matrixProjection.witt {B : Definite.BorelTheorem E} (h : matrixProjection Y A B) :
    wittProjection Y A B := by
  intro K K' _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  intro b
  exact (h J f n hn b).read

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.PositiveBG
universe u
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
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


open CuspidalData


open CuspidalData PlaceRing.DirectArtin in
def DefiniteMatrixTransfer (E₀ : Arithmetic.{u}) (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  (isoLevelLaw Y.correspondence ∧ LocalLanglands.SmoothDual.GelfandKazhdan.{u} ∧
    LocalLanglands.SmoothDual.DualLaw Y.correspondence ∧
    ∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        Nonempty (LocalSupport.FixedParabolicClassification
          (Y.correspondence.inverse.all (inductionFromParameters Y actualInduction)).models v)) ∧
    matrixProjection Y A (Definite.ReferenceClassNumber.borel (Definite.Adelic.class_numbers E₀))


variable {E₁ : Arithmetic.{u}}

theorem DefiniteMatrixTransfer.witt {A : Family W.factors} (h : DefiniteMatrixTransfer E₁ W A) :
    WittBasisTransfer E₁ W A :=
  ⟨h.1,matrixProjection.witt (B:=Definite.ReferenceClassNumber.borel
    (Definite.Adelic.class_numbers E₁)) h.2⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- UnitaryTransfer
section



/-! # Transfer and descent for the constructed inert transforms -/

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


open SignedSatake.Reflection


variable {M₀ : ∀ v : Place K, ¬ Completions.SplitAt J v → Hyperbolic.Model (Q.B.K v) (n / 2)}

def onMatrices (P : RationalChart Q) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors) (E : Arithmetic.{u}) (hQ : usualCharts Q)
    (M₀ : ∀ v : Place K, ¬ Completions.SplitAt J v → Hyperbolic.Model (Q.B.K v) (n / 2)) : Prop :=
    let M : WittModels Q := ⟨M₀,fun v hv ↦ (M₀ v hv).decompositions⟩
    let Ξ := M.elementary.haar.count.original
    eulerTransfer P Y Ξ E hQ ∧ chosenDescent P Y A Ξ E hQ

theorem onMatrices.read (h : onMatrices P Y A E hQ M₀) : atActual P Y A E hQ M₀ :=
  ⟨fun v hv ↦ (M₀ v hv).decompositions,h⟩

end FiniteVector

def unitaryProjection (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n,
      letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
      ∀ b : Nonempty (Definite.Setup J), FiniteVector.onMatrices
        (FiniteVector.standardRational (n:=n) B b.some.valid (Definite.plain b.some.real)) Y A E
        (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)
        (Definite.standard_model B (Definite.plain b.some.real) b.some.valid n)


theorem unitaryProjection.matrices {B : Definite.BorelTheorem E} (h : unitaryProjection Y A B) :
    matrixProjection Y A B := by
  intro K K' _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  intro b
  exact (h J f n hn b).read

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.PositiveBG
universe u
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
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


open CuspidalData


open CuspidalData PlaceRing.DirectArtin in
def UnitaryTransfer (E₀ : Arithmetic.{u}) (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  (isoLevelLaw Y.correspondence ∧ LocalLanglands.SmoothDual.GelfandKazhdan.{u} ∧
    LocalLanglands.SmoothDual.DualLaw Y.correspondence ∧
    ∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        Nonempty (LocalSupport.FixedParabolicClassification
          (Y.correspondence.inverse.all (inductionFromParameters Y actualInduction)).models v)) ∧
    unitaryProjection Y A (Definite.ReferenceClassNumber.borel (Definite.Adelic.class_numbers E₀))


variable {E₁ : Arithmetic.{u}}

theorem UnitaryTransfer.matrices {A : Family W.factors} (h : UnitaryTransfer E₁ W A) :
    DefiniteMatrixTransfer E₁ W A :=
  ⟨h.1,unitaryProjection.matrices (B:=Definite.ReferenceClassNumber.borel
    (Definite.Adelic.class_numbers E₁)) h.2⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- GrothendieckTransfer
section



/-! # Transfer with a single local Grothendieck ring at each finite place -/
noncomputable section
namespace BUFM.PositiveBG
universe u
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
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


open CuspidalData


open CuspidalData PlaceRing.DirectArtin in
def GrothendieckTransfer (E₀ : Arithmetic.{u}) (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  (isoLevelLaw Y.correspondence ∧ LocalLanglands.SmoothDual.GelfandKazhdan.{u} ∧
    LocalLanglands.SmoothDual.DualLaw Y.correspondence ∧
    ∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        Nonempty (LocalSupport.GrothendieckClassification
          (Y.correspondence.inverse.all (inductionFromParameters Y actualInduction)).models v)) ∧
    unitaryProjection Y A (Definite.ReferenceClassNumber.borel (Definite.Adelic.class_numbers E₀))


variable {E₁ : Arithmetic.{u}}

theorem GrothendieckTransfer.transfer {A : Family W.factors} (h : GrothendieckTransfer E₁ W A) :
    UnitaryTransfer E₁ W A := by
  refine ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1,?_⟩,h.2⟩
  intro N _ _ v
  exact (h.1.2.2.2 v).map LocalSupport.GrothendieckClassification.parabolic

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- ParameterTransfer
section



/-! # Four restrictions in the local correspondence
Use the isomorphic-field case of the close-fields diagram only on
inertia, one geometric Frobenius and the two integral matrices. -/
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

def restrictionLaw (T : LocalSupport.Bijections R₂) : Prop :=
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
    FourTests d φ ψ


theorem restrictionLaw.levels (h : restrictionLaw T) : isoLevelLaw T := by
  intro F L _ _ _ _ x y d ι _ _ _ V U hV hU r l hr hl hid hu hv he φ ψ hφ hψ
  exact (h d hV hU r l hr hl hid hu hv he φ ψ hφ hψ).diagram hφ.1 hψ.1

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.PositiveBG
universe u
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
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


open CuspidalData


open CuspidalData PlaceRing.DirectArtin in
def RestrictedTransfer (E₀ : Arithmetic.{u}) (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  (restrictionLaw Y.correspondence ∧ LocalLanglands.SmoothDual.GelfandKazhdan.{u} ∧
    LocalLanglands.SmoothDual.DualLaw Y.correspondence ∧
    ∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        Nonempty (LocalSupport.GrothendieckClassification
          (Y.correspondence.inverse.all (inductionFromParameters Y actualInduction)).models v)) ∧
    unitaryProjection Y A (Definite.ReferenceClassNumber.borel (Definite.Adelic.class_numbers E₀))


variable {E₁ : Arithmetic.{u}}


theorem RestrictedTransfer.grothendieck {A : Family W.factors} (h : RestrictedTransfer E₁ W A) :
    GrothendieckTransfer E₁ W A :=
  ⟨⟨restrictionLaw.levels (T:=W.correspondence) h.1.1,h.1.2⟩,h.2⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- AutoTransferCoordinates
section


/-! # Variable ranks in a simultaneous sum

An equality of simultaneous operator classes supplies one change of
coordinates for all the operators. The ranks may vary with the block,
and no separate equation of total ranks is assumed.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000

namespace LocalWD
open LocalSegments LocalComparison.Common
namespace LinearLabels
namespace Simultaneous
variable {I : Type u} {m n k : ℕ}

variable {A : Type u} {d : A → ℕ}

variable {K : Type u} [Field K] {z : Frobenius K}
open scoped BigOperators
set_option maxHeartbeats 6500000
/-- Write one vector in each listed coordinate. Repeated members of
the list use the same vector. -/
theorem insert_variable (R : ∀ a : A, I → Square (d a)) (s : List A) :
    ∃ f : ((a : A) → VectorAt (d a)) →ₗ[ℂ] VectorAt (sizeOfSum d s),
      (∀ x, f x = 0 → ∀ a ∈ s, x a = 0) ∧
      ∀ i x, f (fun a ↦ R a i *ᵥ x a) =
        localSum (w₀:=d) R s i *ᵥ f x := by
  induction s with
  | nil =>
    exact ⟨0,fun _ _ _ h ↦ (List.not_mem_nil h).elim,fun _ _ ↦ by simp⟩
  | cons a s ih =>
    obtain ⟨g,hg,hR⟩ := ih
    let e := decompose (d a) (sizeOfSum d s)
    let f := e.symm.toLinearMap.comp
      ((LinearMap.proj a : ((a : A) → VectorAt (d a)) →ₗ[ℂ] VectorAt (d a)).prod g)
    have he (x : (a : A) → VectorAt (d a)) : e (f x) = (x a,g x) := e.apply_symm_apply _
    refine ⟨f,?_,?_⟩
    · intro x hx b hb
      change f x = 0 at hx
      have hz := he x
      rw [hx,map_zero] at hz
      have hu : x a = 0 := congrArg Prod.fst hz.symm
      have hv : g x = 0 := congrArg Prod.snd hz.symm
      rcases List.mem_cons.mp hb with rfl|ht
      · exact hu
      · exact hg x hv b ht
    · intro i x
      apply e.injective
      change e (f _) = e (blocks (R a i) (localSum (w₀:=d) R s i) *ᵥ f x)
      rw [he,show e (blocks (R a i) (localSum (w₀:=d) R s i) *ᵥ f x) =
        (R a i *ᵥ (e (f x)).1,(localSum (w₀:=d) R s i) *ᵥ (e (f x)).2)
        from decompose_blocks _ _ _,he,hR]

theorem variable_coordinates [Fintype A] (R : ∀ a : A, I → Square (d a)) (U : I → Square m)
    (h : code U = ∑ a, code (R a)) :
    ∃ e : VectorAt m ≃ₗ[ℂ] ((a : A) → VectorAt (d a)),
      ∀ i x a, e (U i *ᵥ x) a = R a i *ᵥ e x a := by
  have he : m = ∑ a, d a := by
    have e := congrArg (operatorDimension I) h
    simpa only [map_sum,operatorDimension_code] using e
  change code U = (Finset.univ.val.map fun a ↦ code (R a)).sum at h
  rw [← as_multiset (d:=d) R] at h
  obtain ⟨g,hg⟩ := equal.mp h
  obtain ⟨f,hf,hR⟩ := insert_variable R Finset.univ.toList
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    exact LinearMap.ker_eq_bot'.mpr fun x hx ↦ funext fun a ↦ hf x hx a (by simp)
  let p := g.toLinearMap.comp f
  have hs : finrank ℂ ((a : A) → VectorAt (d a)) = finrank ℂ (VectorAt m) := by
    simp [VectorAt,Module.finrank_pi_fintype,he]
  have hp : Function.Injective p := g.injective.comp hi
  let e := LinearEquiv.ofBijective p
    ⟨hp,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hs).mp hp⟩
  refine ⟨e.symm,?_⟩
  intro i x a
  obtain ⟨z,rfl⟩ := e.surjective x
  have ha : U i *ᵥ e z = e (fun j ↦ R j i *ᵥ z j) :=
    (hg i (f z)).trans (congrArg g (hR i z).symm)
  rw [ha,e.symm_apply_apply,e.symm_apply_apply]
#print axioms variable_coordinates
end Simultaneous
end LinearLabels
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- AutoTransferClassification
section



/-! # Half-integral twists and the local classification used in definite transfer -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
open CMNorm
open CuspidalBlocks
open Jacquet.Parabolic
namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
open LocalWD
open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000
namespace LocalFactors
open LocalWeil
open LinearLabels LocalWD
open Jacquet.Parabolic
open LinearLabels.Simultaneous 
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} (R : LocalWeil.Reciprocity R₁)


namespace LocalSupport
open Constituents StandardModule LocalSpace

abbrev IrrepLabel (y : Place N) := Simultaneous.Class (Option (group (reference y)))

/-- Positive k denotes the twist by |det|^(k/2).
The geometric Frobenius convention gives the minus sign. -/
def halfNormLabel (R : LocalWeil.Reciprocity R₁) (y : Place N) (k : ℤ) :
    IrrepLabel y ≃+ IrrepLabel y :=
  Scaling.automorphism (fun i ↦ Option.elim i 1 (powerOnWeil R y (-k)))

theorem halfNormLabel.twist (R : LocalWeil.Reciprocity R₁) (k : ℤ)
    {n : ℕ} (D : Parameter (reference b) n) :
    halfNormLabel R b k (parameterCode D) = parameterCode (normParameter R (-k) D) := by
  unfold parameterCode halfNormLabel
  change code (Scaling.rescale _ (testOperators false id D)) = _
  congr 1
  funext i
  cases i with
  | none => exact one_smul ℂ D.N
  | some g => rfl

theorem halfNormLabel.geometric (R : LocalWeil.Reciprocity R₁) (y : Place N)
    (a : ℕ) (j : Fin a) :
    powerOnWeil R y (-StandardModule.weight a j) (frob (reference y))⁻¹ =
      LocalWD.normPower y (StringLabel.shift a j) := by
  have ht : StringLabel.shift a j = ((StandardModule.weight a j : ℤ) : ℝ) / 2 := by
    unfold StringLabel.shift StandardModule.weight
    push_cast
    ring
  change (sqrtNorm y ^ (-StandardModule.weight a j)) ^
    (panelVal (reference y).v).order ((R.atFrob (reference y)).toUnits (frob (reference y))⁻¹) = _
  rw [geometric_order,zpow_one,ht,LocalWD.normPower_half]

/-- Replace the many-factor constituent hypothesis by the two-factor
Rodier law. The same graded ring interprets normalized products, including
the product of the discrete automorphic blocks. -/
structure SpehClassification (M : Models.{u}) (R : LocalWeil.Reciprocity R₁) (b : Place N) where
  classes : Grothendieck (genuine b)
  layers : productSeries M b classes
  rodier : classes.rodier
  generic : ∀ {n : ℕ}, 0 < n → ∀ D : Parameter (reference b) n, D.FrobeniusSemisimple →
    hasWhittaker (b:=b) (onFin M D) →
    ∃ s, s ≠ 0 ∧ Products.discrete (genuine b) s ∧
      classes.product s = classes.simple (parameterCode D)
  quotients : Quotients classes (halfNormLabel R b)

namespace SpehClassification
variable {R₂ : LocalWeil.Reciprocity R₁} {M : Models.{u}} (P : SpehClassification M R₂ b)

def grothendieck : GrothendieckClassification M b where
  classes := P.classes
  layers := P.layers
  quotient _ hn hd := P.rodier.coefficient_sum (productSeries.two P.layers) hn (fun a h ↦ (hd a h).1)
  generic := P.generic

/-- A local statement about an irreducible normalized product of
discrete factors. Each discrete factor is specified as a quotient of
a string of twists of one generic unitary center. -/
def induced {A : Type u} [Fintype A] (x : A → IrrepLabel b) (m : A → ℕ) (z : IrrepLabel b) : Prop :=
  ∃ d : A → IrrepLabel b,
    (∀ i, genuine b (x i) ∧ approximatelyTempered P.classes P.quotients.exponent (x i) ∧
      genuine b (d i) ∧ P.quotients.quotient (StandardModule.string (m i) (x i)) (d i)) ∧
    (∏ i, P.classes.simple (d i)) = P.classes.simple z

variable {A : Type u} [Fintype A] {x : A → IrrepLabel b} {m : A → ℕ} {z : IrrepLabel b}

theorem induced.label [Nonempty A] (hm : ∀ i, 0 < m i) (h : P.induced x m z) :
    z = ∑ i, ∑ j : Fin (m i), halfNormLabel R₂ b (StandardModule.weight (m i) j) (x i) := by
  obtain ⟨d,hd,he⟩ := h
  rw [P.rodier.irreducible_product (productSeries.two P.layers) d (fun i ↦ (hd i).2.2.1) he]
  exact Finset.sum_congr rfl fun i _ ↦ P.quotients.speh P.rodier (productSeries.two P.layers)
    (hm i) (hd i).1 (hd i).2.1 (hd i).2.2.2

#print axioms grothendieck
#print axioms induced.label
end SpehClassification

end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- AutoTransferBlocks
section


/-! # All three operators of a local sum of discrete automorphic blocks -/
set_option autoImplicit false
set_option Elab.async false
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

open LocalSupport LocalWD.LinearLabels.Simultaneous

/-- Local induction is a product in the same Grothendieck ring as in
the fixed-parabolic classification. The input specifies irreducible
quotients of the individual strings, without their parameters. -/
def discreteProduct (P : SpehClassification M R₂ y) (Z : DiscreteFamily X K')
    (u : IrrepLabel y) : Prop :=
  Nonempty Z.I ∧ P.induced (fun i ↦ parameterCode ((Z.dataAt i).localAt y))
    (fun i ↦ (Z.block i).b) u

variable {P : SpehClassification M R₂ y}

theorem discreteProduct.sum
    (h : discreteProduct P Z (parameterCode D)) :
    parameterCode D =
      ∑ b : Z.positions, parameterCode (normParameter R₂
        (-StandardModule.weight (Z.block b.1).b b.2) ((Z.dataAt b.1).localAt y)) := by
  haveI : Nonempty Z.I := h.1
  rw [SpehClassification.induced.label P (fun i ↦ (Z.block i).length) h.2]
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    halfNormLabel.twist _ _ _

theorem discreteProduct.blocks
    (h : discreteProduct P Z (parameterCode D)) : Nonempty (LocalBlockSum y Z D) := by
  let F := fun b : Z.positions ↦ normParameter R₂
    (-StandardModule.weight (Z.block b.1).b b.2) ((Z.dataAt b.1).localAt y)
  let T := fun b : Z.positions ↦ testOperators false id (F b)
  obtain ⟨e,he⟩ := variable_coordinates (d:=fun b : Z.positions ↦ (Z.block b.1).a)
    T (testOperators false id D) h.sum
  refine ⟨e,?_,?_,?_⟩
  · intro x b
    exact he none x b
  · intro i x b
    have hi := he (some (LocalWeil.incl (reference y) i)) x b
    change e ((D.r (LocalWeil.incl (reference y) i)).val *ᵥ x) b =
      ((powerOnWeil R₂ y (-StandardModule.weight (Z.block b.1).b b.2)
        (LocalWeil.incl (reference y) i)).val •
      (((Z.dataAt b.1).localAt y).r (LocalWeil.incl (reference y) i)).val) *ᵥ e x b at hi
    rw [powerOnWeil_units,Units.val_one,one_smul] at hi
    exact hi
  · intro x b
    have hf := he (some (frob (reference y))⁻¹) x b
    change e ((D.r (frob (reference y))⁻¹).val *ᵥ x) b =
      ((powerOnWeil R₂ y (-StandardModule.weight (Z.block b.1).b b.2)
        (frob (reference y))⁻¹).val • ((Z.dataAt b.1).raw y).val) *ᵥ e x b at hf
    rw [halfNormLabel.geometric] at hf
    exact hf

#print axioms discreteProduct.blocks
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- JrLLCTransport
section




/-! # Comparison of the full fixed-space modules at a given truncation -/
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

open CongruenceTest

open DeligneSL CuspidalBlocks
open PositiveBG.CompletionOne PlaceRing.DirectArtin.AlgebraicUnits
open BUFM.Control.Adeles.SphericalHecke
open LocalLanglands.Journal

/-- Comparison of the full Hecke actions, with the Haar volume of the
principal subgroup equal to one on both sides. -/
def congruent (d : FractionRing (O y) ≃+* FractionRing (O x)) (r : ℕ)
    (U : LocalSpace (panel y) ι) (V : LocalSpace (panel x) ι) : Prop :=
  letI := (placeTopology y).top
  letI := (placeTopology y).ring
  letI := (placeTopology x).top
  letI := (placeTopology x).ring
  ∃ E : CongruenceTest.fixed (principal y ι r) U.r ≃ₗ[ULift.{u} ℂ]
      CongruenceTest.fixed (principal x ι r) V.r,
    ∀ (T : Test (principal y ι r)) (S : Test (principal x ι r)),
      (∀ g, S.value (matrixIso d ι g) = T.value g) →
      ∀ v, E (CongruenceTest.Journal.integrate U.r T v) =
        CongruenceTest.Journal.integrate V.r S (E v)

theorem HeckeMatch.congruent {a : O y ≃+* O x} (hd : Lifts d a) {r : ℕ}
    {U : LocalSpace (panel y) ι} {V : LocalSpace (panel x) ι}
    (he : HeckeMatch d r U V) : congruent d r U V := by
  letI := (placeTopology y).top
  letI := (placeTopology y).ring
  letI := (placeTopology x).top
  letI := (placeTopology x).ring
  obtain ⟨E,hE⟩ := he
  have p := compact_open y ι r
  have q := compact_open x ι r
  exact ⟨E,CongruenceTest.Journal.all_tests p.2 p.1 q.2 q.1
    (principal_iff hd r) E hE⟩

def conjugateAcross (a : Ω y ≃+* Ω x) (φ : Phi y n) (ψ : Phi x n) : Prop :=
  ∃ S : GL (Fin n) ℂ, ∀ g k, Carries a g k → ∀ t, φ (g,t) * S = S * ψ (k,t)

theorem conjugateAcross.tests {φ : Phi y n} {ψ : Phi x n}
    (h : conjugateAcross (extension d) φ ψ) : FourTests d φ ψ := by
  obtain ⟨S,hS⟩ := h
  have h1 : Carries (extension d) 1 1 := by
    intro z
    rw [map_one,map_one]
    rfl
  exact ⟨S,fun i k hk ↦ hS _ k hk 1,fun k hk ↦ hS _ k hk 1,
    hS 1 1 h1 _,hS 1 1 h1 _⟩

end LocalLanglands.Level
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- JrLLCComparison
section


/-! # The isomorphic-field case of the ABPS diagram -/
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

open CongruenceTest

open DeligneSL CuspidalBlocks
open PositiveBG.CompletionOne PlaceRing.DirectArtin.AlgebraicUnits
open BUFM.Control.Adeles.SphericalHecke
open LocalLanglands.Journal

/-- ABPS, Theorem 6.1, isomorphic ground fields. The upper arrow is
transport of normalized test functions as in (46)–(50), the lower one
acts via a lift of the field isomorphism to the algebraic closures as in
(63)–(66). Both parameters are expressed on Weil times SL₂. -/
def ABPSAtLevel (C : LocalLanglands.Journal.Table.{u}) (R : LocalWeil.Reciprocity R₁) : Prop :=
  ∀ {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L}
    (d : FractionRing (O y) ≃+* FractionRing (O x)) (a : O y ≃+* O x), Lifts d a →
    ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
      {U : LocalSpace (panel y) ι} {V : LocalSpace (panel x) ι}
      (hU : U.simple) (hV : V.simple) (r l : ℕ), 0 < r → 2 ^ (Fintype.card ι - 1) * r < l →
    ∀ t : O y ⧸ maximalIdeal (O y) ^ l ≃+* O x ⧸ maximalIdeal (O x) ^ l,
      (∀ z, t (reduceAt y l z) = reduceAt x l (a z)) →
      HasVector U r → HasVector V r → congruent d r U V →
    ∀ (D : Parameter (reference y) (Fintype.card ι))
      (P : Parameter (reference x) (Fintype.card ι)),
      LocalLanglands.Journal.Matches (C.recAt y) U hU D → LocalLanglands.Journal.Matches (C.recAt x) V hV P →
    ∀ (φ : Phi y (Fintype.card ι)) (ψ : Phi x (Fintype.card ι)),
      JM R φ D → JM R ψ P → ∀ q : Ω y ≃+* Ω x, aboveMap d q → conjugateAcross q φ ψ

theorem ABPSAtLevel.restriction {C : LocalLanglands.Journal.Table.{u}} (H : ABPSAtLevel C R)
    (h : C.normalized) (s : C.characters R) (i : C.inertial)
    (a : C.segment) (z : LocalLanglands.Journal.Table.flags.{u}) :
    restrictionLaw (LocalLanglands.Journal.Table.family h s i a z).forward.systems.flags.bijections := by
  intro F L _ _ _ _ x y d ι _ _ _ V U hV hU r l hr hl hid hu hv he φ ψ hφ hψ
  obtain ⟨f,π,hf,_,_,ht⟩ := hid
  obtain ⟨t,ht⟩ := ht l le_rfl
  exact (H d f hf hU hV r l hr hl t ht hu hv (he.congruent hf)
    _ _ ((C.recAt y).matches_param R U hU) ((C.recAt x).matches_param R V hV)
    φ ψ hφ hψ (extension d) (above_extension d)).tests

end LocalLanglands.Level
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- JrLLCLift
section



/-! # Eliminating the choice of the lift to the algebraic closures -/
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

open CongruenceTest

open DeligneSL CuspidalBlocks
open PositiveBG.CompletionOne PlaceRing.DirectArtin.AlgebraicUnits
open BUFM.Control.Adeles.SphericalHecke
open LocalLanglands.Journal


theorem conjugateAcross.change (E : ArtinInputs.{u}) (R : LocalWeil.Reciprocity R₁)
    {φ : Phi y n} {ψ : Phi x n} {P : Parameter (reference x) n}
    (hj : JM R ψ P) {a b : Ω y ≃+* Ω x}
    (ha : aboveMap d a) (hb : aboveMap d b) (h : conjugateAcross b φ ψ) :
    conjugateAcross a φ ψ := by
  obtain ⟨u,hu⟩ := adjust ha hb
  obtain ⟨A,hA⟩ := full_inner E hj u
  obtain ⟨S,hS⟩ := h
  refine ⟨S*A,fun g k hg t ↦ ?_⟩
  rw [← mul_assoc,hS _ _ (hu g k hg),mul_assoc,hA,← mul_assoc]

/-- In Theorem 6.1 the lower horizontal arrow is defined up to
inner conjugacy. One extension of the specified field map suffices. -/
def diagram (C : LocalLanglands.Journal.Table.{u}) (R : LocalWeil.Reciprocity R₁) : Prop :=
  ∀ {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L}
    (d : FractionRing (O y) ≃+* FractionRing (O x)) (a : O y ≃+* O x), Lifts d a →
    ∀ π : O y, _root_.Irreducible π → _root_.Irreducible (a π) →
    ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
      {U : LocalSpace (panel y) ι} {V : LocalSpace (panel x) ι}
      (hU : U.simple) (hV : V.simple) (r l : ℕ), 0 < r → 2 ^ (Fintype.card ι - 1) * r < l →
    ∀ t : O y ⧸ maximalIdeal (O y) ^ l ≃+* O x ⧸ maximalIdeal (O x) ^ l,
      (∀ z, t (reduceAt y l z) = reduceAt x l (a z)) →
      HasVector U r → HasVector V r → congruent d r U V →
    ∀ (D : Parameter (reference y) (Fintype.card ι))
      (P : Parameter (reference x) (Fintype.card ι)),
      LocalLanglands.Journal.Matches (C.recAt y) U hU D → LocalLanglands.Journal.Matches (C.recAt x) V hV P →
    ∀ (φ : Phi y (Fintype.card ι)) (ψ : Phi x (Fintype.card ι)),
      JM R φ D → JM R ψ P → ∃ q : Ω y ≃+* Ω x, aboveMap d q ∧ conjugateAcross q φ ψ


theorem diagram.compatible (E : ArtinInputs.{u}) {C : LocalLanglands.Journal.Table.{u}}
    {R : LocalWeil.Reciprocity R₁} (h : diagram C R) : ABPSAtLevel C R := by
  intro F L _ _ _ _ x y d a ha ι _ _ _ U V hU hV r l hr hl t ht u v c D P hd hp φ ψ hφ hψ q hq
  obtain ⟨π,hi,hi'⟩ := uniformizers a
  obtain ⟨q',hq',hz⟩ := h d a ha π hi hi' hU hV r l hr hl t ht u v c D P hd hp φ ψ hφ hψ
  exact hz.change E R hψ hq hq'

end LocalLanglands.Level
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end
