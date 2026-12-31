import CoreBatch10781
import Packed743.B0083
import CoreBatch10784
import CoreBatch10837
import CoreBatch10805
import Packed743.B0081


-- Extended755.E023
section



/-! # Induction in stages and the cuspidal embedding suffice for the support tests -/
set_option autoImplicit false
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
variable {W : Polar.Spectra.{u}}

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

namespace CuspidalData
def UnshiftedInduction.{a} : Prop :=
  ∀ {N : Type a} [Field N] [NumberField N] (y : Place N),
    LocalSpace.cuspidalEmbedding y ∧ LocalSpace.stages y

theorem inductionFromParameters (W : CuspidalData.{u}) (b : UnshiftedInduction.{u}) :
    LocalTheorems.{u} :=
  fun y ↦ ⟨(b y).1,(W.correspondence.atPlace y).toSmoothAssignment.same_support,(b y).2⟩

def withSupportFromTraces (W : CuspidalData.{u}) : Prop :=
  W.symbols.FiniteNorm ∧ W.factors.Equivariant W.correspondence ∧
    ∃ b : UnshiftedInduction.{u},
      LocalSupport.ConstituentsAtEveryPlace
        (W.correspondence.inverse.all (inductionFromParameters W b)).models ∧
      ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E),
        baseChangeAllWeights W.system H W.correspondence

theorem withSupportFromTraces.rows {W : CuspidalData.{u}} (h : W.withSupportFromTraces) :
    W.withLanglandsRows := by
  obtain ⟨ha,hb,b,hj,hc⟩ := h
  exact ⟨ha,hb,inductionFromParameters W b,hj,hc⟩
end CuspidalData
end Published
end BUFM.PositiveBG

end
end


-- Extended755.E043
section



/-! # The local classification with one ordering of each family of blocks -/
set_option autoImplicit false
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
variable {W : Polar.Spectra.{u}}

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

namespace CuspidalData
def withOrderedInductions (W : CuspidalData.{u}) : Prop :=
  W.symbols.FiniteNorm ∧ W.factors.Equivariant W.correspondence ∧
    ∃ b : UnshiftedInduction.{u},
      (∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        Nonempty (LocalSupport.OrderedClassification
          (W.correspondence.inverse.all (inductionFromParameters W b)).models v)) ∧
      ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E),
        baseChangeAllWeights W.system H W.correspondence

theorem withOrderedInductions.traces {W : CuspidalData.{u}} (h : W.withOrderedInductions) :
    W.withSupportFromTraces := by
  obtain ⟨ha,hb,b,hj,hc⟩ := h
  exact ⟨ha,hb,b,LocalSupport.from_ordered hj,hc⟩

end CuspidalData
end Published
end BUFM.PositiveBG

end
end


-- Extended755.E091
section



/-! # The same inert characters in the two unitary comparisons -/
set_option autoImplicit false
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

variable {V : Copy Q}

variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}

variable {ℓ : ℕ} {U : Subgroup (∀ v, Q.B.K v)}

open StringLabel


variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}

variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}

/-- The inert local label of a factor can be witnessed by any embedding
of a subrepresentation of an unramified principal series and any
surjection from that subrepresentation onto the factor. -/
def inductionRows (X : LocalWD.Catalogue.{u}) (E : Arithmetic.{u})
    (T : LocalSupport.Bijections R₂) (hQ : usualCharts Q) : Prop :=
  ∃ (A : InertTransforms Q) (M₁ : Set (localSource Q)),
    (∀ V : Copy Q, localSource.ofCopy V ∈ M₁) ∧
      (∀ d ∈ M₁, Nonempty (baseChangeRows A.torus X E T hQ d)) ∧
      fixedDescent A.torus X E T hQ M₁

theorem inductionRows.all (h : inductionRows X E T hQ) :
    unitaryRows X E T hQ := by
  obtain ⟨A,M,hc,ht,hd⟩ := h
  exact ⟨A.torus,M,A.satake,hc,ht,hd⟩
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E092
section



/-! # Unramified principal series on the specified groups in every rank -/
set_option autoImplicit false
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
variable {A : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
namespace Spherical


variable {T : LocalSupport.Bijections R₂} {B₀ : LocalTheorems.{u}}


def InductionAtRank (X : LocalWD.Catalogue.{u}) {E : Arithmetic.{u}}
    (B : Definite.BorelTheorem E) (T : LocalSupport.Bijections R₂)
    (f : Eligible J) (hn : 0 < n) : Prop :=
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  ∀ b : Nonempty (Definite.Setup J), inductionRows X E T
    (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)

theorem InductionAtRank.all {B : Definite.BorelTheorem E} {f : Eligible J}
    {hn : 0 < n} (h : InductionAtRank X B T f hn) :
    RowsAtRank X B T f hn := by
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  exact fun b ↦ (h b).all

open SatakeChoice
variable {W : LocalWD.SatakeChoice.System.{u}}

def baseChangeByInduction (W : SatakeChoice.System.{u}) {E : Arithmetic.{u}}
    (B : Definite.BorelTheorem E) (T : LocalSupport.Bijections R₂) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n, InductionAtRank W.packets.spectrum.catalogue B T f hn

theorem baseChangeByInduction.all {H : Definite.BorelTheorem E}
    (h : baseChangeByInduction W H T) : baseChangeAllWeights W H T := by
  intro F L _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension F L := ⟨f.quadratic⟩
  exact fun n hn ↦ (h J f n hn).all
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E014
section




/-! # Cyclic descent before the choice of a norm character -/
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
variable {W : Polar.Spectra.{u}}

open Module Filter Completions CyclicTower
open Dwork.Hecke Dwork.Binary AuxiliaryPrime SinglePlace.Induction Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step Infinity.LocalType UnitaryClasses

open Infinity.LocalType.Logarithm

open Polar

def OrbitWithoutCharacter (Y : CuspidalData.{u}) : Prop :=
  let W := Y.packets
  ∀ {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D]
    [Algebra F D] [IsGalois F D] [IsCyclic (D ≃ₐ[F] D)]
    (J : FieldView F D) {n : ℕ} (π : (W.spectrum.catalogue.cusps D n).Rep), (finrank F D).Prime →
    unitary W.spectrum π → Independent F (W.spectrum.catalogue.cusps D n) π →
    ∃ (σ : (W.spectrum.catalogue.cusps F (finrank F D * n)).Rep),
      CuspOrbit.Lifts (F:=F) (D:=D) (n:=n) (m:=finrank F D * n) W π σ ∧
      CuspOrbit.smoothProduct (n:=n) (m:=finrank F D * n) Y J π σ

theorem OrbitWithoutCharacter.with_characters {Y : CuspidalData.{u}}
    (h : OrbitWithoutCharacter Y) (hy : Y.equivariant)
    (m : LocalWD.SatakeChoice.Independence Y.system)
    (U : Modulus.Laws Y.packets.spectrum Y.symbols.family.weilSystem)
    (iC : PrimeCyclicChange Y.packets)
    (B : ∀ (F : Type u) [Field F] [NumberField F], Global.NormTheorem Y.symbols F) :
    SmoothOrbit Y := by
  intro F D _ _ _ _ _ _ _ J n π hp hu hi C hk
  obtain ⟨σ,hb,hs⟩ := h J (n:=n) π hp hu hi
  exact ⟨σ,hb,hb.fixed_by_norm_characters hy m U iC (B F) J hp hu C hk,hs⟩

end Published
end BUFM.PositiveBG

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
variable {W : Polar.Spectra.{u}}

open Module Filter Completions CyclicTower
open Dwork.Hecke Dwork.Binary AuxiliaryPrime SinglePlace.Induction Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step Infinity.LocalType UnitaryClasses

open Infinity.LocalType.Logarithm

open Polar

theorem OrbitWithoutCharacter.recover {Y : CuspidalData.{u}}
    (h : OrbitWithoutCharacter Y) (hy : Y.withLanglandsRows)
    (m : LocalWD.SatakeChoice.Independence Y.system)
    (U : Logarithm.Laws Y.packets Y.symbols.family.weilSystem)
    (iC : PrimeCyclicChange Y.packets)
    (B : ∀ (F : Type u) [Field F] [NumberField F], Global.NormTheorem Y.symbols F) :
    SmoothOrbit Y :=
  h.with_characters (hy.equivariant m U) m U.labels iC B

end Published
end BUFM.PositiveBG

end
end
