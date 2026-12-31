import CoreBatch10842
import Packed743.B0084
import Packed743.B0061
import Packed743.B0062
import CoreBatch10840
import Packed743.B0055
import Packed743.B0053


-- Extended755.E051
section




/-! # Recovery of character compatibility on every finite factor of a cusp -/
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
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} (W : CuspidalData.{u})

theorem code_at_rank {v : Place K} {m : ℕ} (e : n = m)
    (A : Parameter (reference v) m) :
    parameterCode (LocalFactorsOfCusps.parameterOfRank e A) = parameterCode A := by
  subst m
  rfl

theorem raw_code {v : Place K} (π : (W.packets.classes K n).Rep)
    [Nonempty (ULift.{u} (Fin n))] :
    parameterCode (((W.packets.classes K n).finitePart π).localAt v) =
    parameterCode ((W.correspondence.atPlace v).param ((W.factors.all K n).space π v)
      ((W.factors.all K n).simple π v)) := by
  exact code_at_rank (by simp) _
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
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} (W : CuspidalData.{u})

theorem CharacterTensor.laws {W : CuspidalData.{u}}
    (l : W.withDiscreteTwists) (u : CharacterTensor W) :
    SmoothCharacterLaws W := by
  refine ⟨u.central,?_,u.line⟩
  obtain ⟨_,hW,b,hj,_⟩ := l
  intro K _ _ n π C
  obtain ⟨τ,ha,hτ⟩ := u.twist n π C
  refine ⟨τ,ha,?_⟩
  intro v
  obtain ⟨O,hO⟩ := hj v
  obtain ⟨D⟩ := hO C
  let F := W.factors.all K n
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,F.positive π⟩⟩⟩
  apply D.parameter (F.positive π)
  · exact W.semisimple_at π v
  · exact onFin_whittaker W.correspondence (W.inductionFromParameters b)
      (F.parameter W.correspondence π v) (F.space π v) (F.simple π v)
      (F.parameter_label W.correspondence π v) (hW.generic n π v)
  · rw [raw_code W π,raw_code W τ]
    exact D.action _ _ _ _ (hτ v)
end Published
end BUFM.PositiveBG
end
end


-- Extended755.E062
section




/-! # Twisting a generic representation without a hypothesis about products of two blocks -/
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
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

variable (T' : UnramifiedModels R₂) (B' : LocalTheorems.{u}) (r : ℤ)

open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open Constituents
variable {M₀ : Models.{u}}


open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Jacquet.Parabolic
open DefiniteCatalogue.Intrinsic.Spherical
variable {χ₀ : Ideles N →* ℂˣ} {A₀ : Type u} [Fintype A₀]
    {d₀ : A₀ → ℕ}

theorem commonParabolic.identified [Nonempty ι]
    (T : Bijections R₂) (J : LocalTheorems.{u}) (ht : respectsIsomorphisms T)
    (O : OrderedClassification (T.inverse.all J).models b)
    (H : commonParabolic (T.inverse.all J).models b O.H)
    (hD : discreteCharacter (T.inverse.all J).models R₂ b χ₀)
    (X Y : LocalSpace (panel b) ι) (hX : X.simple) (hY : Y.simple)
    (hχ : smoothTwist χ₀ X Y)
    {s : FactorsAt b} (hn : s ≠ 0) (hs : Products.discrete (genuine b) s)
    (h : O.composition.J s = {parameterCode ((T.atPlace b).param X hX)}) :
    parameterCode ((T.atPlace b).param Y hY) =
      Scaling.automorphism (operatorCharacter R₂ χ₀ b)
        (parameterCode ((T.atPlace b).param X hX)) := by
  let A := (T.atPlace b).param X hX
  have hsum : s.sum = parameterCode A := by
    have hm := O.composition.langlands s hn hs
    rwa [h,Multiset.mem_singleton] at hm
  obtain ⟨d,C,hd,he,hc,hi,hlist⟩ := discrete_presentation s hs A hsum
  obtain ⟨E,hE,hw,hmem⟩ := hD.blocks O hd (he.symm ▸ Fintype.card_pos) hc hi
  obtain ⟨l,D,hP⟩ := H.all_at_once (O:=O) hd he
  letI := l
  have hmain := hP C hc
  rw [hlist,h] at hmain
  rw [hlist,hsum] at hmem
  have hnew : smoothTwist χ₀ ((T.inverse.all J).models.space (ι:=ι) b A.label) Y := by
    obtain ⟨e,hef⟩ := inverse_at_forward T J X hX A.label rfl
    obtain ⟨w,hg⟩ := hχ
    refine ⟨e.trans w,fun g x ↦ ?_⟩
    simp only [LinearEquiv.trans_apply,hg,hef]
  obtain ⟨B,hB,heq,hlink⟩ :=
    hmain.unique_twisted_member (hP E hE) hmem hY hnew hd hw
  exact (linked_code T J ht Y hY B hB hlink).trans heq
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end
end


-- Extended755.E063
section




/-! # From one fixed parabolic and the discrete formula to twists at every finite place -/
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
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} (W : CuspidalData.{u})

namespace CuspidalData
def withFixedParabolics (W : CuspidalData.{u}) : Prop :=
  W.symbols.FiniteNorm ∧ W.factors.Equivariant W.correspondence ∧
    ∃ b : UnshiftedInduction.{u},
      (∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        ∃ _O : LocalSupport.FixedParabolicClassification
          (W.correspondence.inverse.all (inductionFromParameters W b)).models v,
          ∀ χ : ClassChar N, discreteCharacter
            (W.correspondence.inverse.all (inductionFromParameters W b)).models
            W.symbols.family.weilSystem v χ.fin) ∧
      ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E),
        baseChangeAllWeights W.system H W.correspondence

theorem withFixedParabolics.ordered {W : CuspidalData.{u}} (h : W.withFixedParabolics) :
    W.withOrderedInductions := by
  obtain ⟨ha,hb,b,hj,hc⟩ := h
  refine ⟨ha,hb,b,?_,hc⟩
  intro N _ _ v
  obtain ⟨O,_⟩ := hj v
  exact ⟨O.ordered⟩

end CuspidalData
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
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} (W : CuspidalData.{u})

theorem CharacterTensor.laws_of_fixed_parabolics {W : CuspidalData.{u}}
    (l : W.withFixedParabolics) (u : CharacterTensor W) :
    SmoothCharacterLaws W := by
  refine ⟨u.central,?_,u.line⟩
  obtain ⟨_,hW,b,hj,_⟩ := l
  intro K _ _ n π C
  obtain ⟨τ,ha,hτ⟩ := u.twist n π C
  refine ⟨τ,ha,?_⟩
  intro v
  obtain ⟨O,hO⟩ := hj v
  let F := W.factors.all K n
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,F.positive π⟩⟩⟩
  have hw := onFin_whittaker W.correspondence (W.inductionFromParameters b)
    (F.parameter W.correspondence π v) (F.space π v) (F.simple π v)
    (F.parameter_label W.correspondence π v) (hW.generic n π v)
  obtain ⟨s,hn,hs,h⟩ := O.ordered.composition.generic
    (F.positive π) _ (W.semisimple_at π v) hw
  have eq := raw_code (v:=v) W π
  have hh := h.trans (congrArg (fun x : CodeAt v ↦ ({x} : FactorsAt v)) eq)
  apply twist_of_all_operators
  rw [eq,raw_code W τ]
  exact commonParabolic.identified W.correspondence (W.inductionFromParameters b)
    (degreeOneLaw.isomorphic hW.naturality) O.ordered O.layers (hO C)
    (F.space π v) (F.space τ v) (F.simple π v) (F.simple τ v) (hτ v) hn hs hh
end Published
end BUFM.PositiveBG
end
end


-- Extended755.E093
section



/-! # The local parameters of one global correspondence and the inert principal series -/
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
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} (W : CuspidalData.{u})

namespace CuspidalData
def withInertPrincipalSeries (W : CuspidalData.{u}) : Prop :=
  W.symbols.FiniteNorm ∧ W.factors.Equivariant W.correspondence ∧
    ∃ b : UnshiftedInduction.{u},
      (∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        ∃ _O : LocalSupport.FixedParabolicClassification
          (W.correspondence.inverse.all (inductionFromParameters W b)).models v,
          ∀ χ : ClassChar N, discreteCharacter
            (W.correspondence.inverse.all (inductionFromParameters W b)).models
            W.symbols.family.weilSystem v χ.fin) ∧
      ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E),
        baseChangeByInduction W.system H W.correspondence

theorem withInertPrincipalSeries.fixed {W : CuspidalData.{u}}
    (h : W.withInertPrincipalSeries) : W.withFixedParabolics := by
  obtain ⟨ha,hb,b,hj,hc⟩ := h
  exact ⟨ha,hb,b,hj,fun E H ↦ baseChangeByInduction.all (H:=H) (hc E H)⟩

end CuspidalData
end Published
end BUFM.PositiveBG

end
end


-- Extended755.E144
section


/-! # Spherical fixed vectors and standard parameters pass to equivalent factors. -/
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

variable {P : SphericalTorus Q} {d : localSource Q}

omit [NumberField K'] [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem fixed_of_equivalent {D₁ D₂ : localIrrep Q v} (he : D₁.Equivalent D₂)
    (hf : HasFixed (D₁.r.comp (Q.B.K v).subtype)) :
    HasFixed (D₂.r.comp (Q.B.K v).subtype) := by
  obtain ⟨f,hf'⟩ := he
  obtain ⟨x,hx,h⟩ := hf
  exact ⟨f x,fun e ↦ hx (f.injective (e.trans (map_zero f).symm)),
    fun g ↦ (hf' g.val x).symm.trans (congrArg f (h g))⟩

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
/-- An inert parameter for an isomorphic representation can be read
from any torus coordinate available on the new representation. -/
theorem SphericalTorus.standard.transport
    {D₁ D₂ : localIrrep Q (Reduction.below K y)}
    {Z₁ Z₂ : LocalWD.Parameter (reference y) n}
    (h : P.standard y D₁ Z₁) (he : D₁.Equivalent D₂)
    (h₂ : P.standard y D₂ Z₂) :
    P.standard y D₂ Z₁ := by
  obtain ⟨hu,hf,a,ha,hc⟩ := h
  obtain ⟨_,_,b,hb,_⟩ := h₂
  exact ⟨hu,hf,b,hb,hc.trans (P.orbit _ he ha hb).same.symm⟩
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E145
section



/-! # Every good local comparison passes to the chosen scalar copy. -/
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

variable {P : SphericalTorus Q} {d : localSource Q}

/-- A transfer on the scalar copy supplies the inert coordinates
needed to transport the given unramified comparison to that copy. -/
theorem atTorus.on_scalar (B : LocalTheorems.{u})
    (h : atTorus P E T hQ d S π) (hz : ∀ τ i, d.a τ i = 0)
    (H : baseChangeRows P X E T hQ (localSource.ofCopy (d.scalar hz))) :
    atTorus P E T hQ (localSource.ofCopy (d.scalar hz)) S π := by
  have hi (v : Place K) :
      (d.parts v).Equivalent ((localSource.ofCopy (d.scalar hz)).parts v) :=
    (d.occurs hz v).identify
  constructor
  · intro v hv
    obtain ⟨hf,hs⟩ := h.1 v hv
    refine ⟨fixed_of_equivalent (hi v) hf,fun a ↦ (hs a).trans ?_⟩
    exact (pull_reflects E a (above_selected J v) _ _).mpr
      (sourceParameter.iso B T hQ a (hi v) hf)
  intro y hy hs
  obtain ⟨Z,hZ,_⟩ := H.inert y hs (fixed_of_equivalent (hi _) (h.1 _ hy).1)
  exact (h.2 y hy hs).transport (hi _) hZ
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E146
section



/-! # A weak transfer at the unknown weight supplies a scalar copy at the prescribed level. -/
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

variable {P : SphericalTorus Q} {d : localSource Q}

/-- Descent with hyperspecial level. For a descending member, the only
transfer data used here are an infinitesimal character and equality of
the Euler denominators at almost every place. -/
def weakAtLevel (P₁ : SphericalTorus Q) (X : LocalWD.Catalogue.{u})
    (E : Arithmetic.{u}) (T : LocalSupport.Bijections R₂)
    (hQ : usualCharts Q) : Prop :=
    ∀ {S : Set (Place K)} {ℓ : ℕ}, Admissible J S ℓ →
    ∀ U : Subgroup (∀ v, Q.B.K v), ProductLevel S ℓ U →
    ∀ π : (X.cusps K' n).Rep, CM J → (X.cusps K' n).zero π →
    (∀ s, ActsAsConjugation s → (X.cusps K' n).move s π = (X.cusps K' n).dual π) →
    (∀ y : Place K', Reduction.below K y ∉ S → ((X.cusps K' n).finitePart π |>.localAt y).unramified) →
    ∃ d : localSource Q, atTorus P₁ E T hQ d S π ∧
      ∃ s : Multiset (X.Term K'), agreesAtGood s {⟨n,π⟩} ∧
        ∀ τ z, (s.map (infinitesimalFactor τ z)).prod = hcValue (d.a τ) z
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end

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

variable {P : SphericalTorus Q} {d : localSource Q}

theorem weakAtLevel.scalar_descent (B : LocalTheorems.{u}) (hX : Euler.Factors X)
    (h : weakAtLevel P X E T hQ)
    (hc : ∀ V : Copy Q, Nonempty (baseChangeRows P X E T hQ (localSource.ofCopy V))) :
    fixedDescent P X E T hQ (Set.range (localSource.ofCopy (Q:=Q))) := by
  intro S ℓ hs U hu π hcm hw hπ hp
  obtain ⟨d,hd,s,he,ha⟩ := h hs U hu π hcm hw hπ hp
  have hz := agreesAtGood.archimedean hX hw he d.dominant ha
  let V := d.scalar hz
  obtain ⟨hV⟩ := hc V
  exact ⟨_,⟨V,rfl⟩,hd.on_scalar B hz hV⟩
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E147
section


/-! # The source spectrum can be the range of the map from scalar copies. -/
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

variable {P : SphericalTorus Q} {d : localSource Q}

/-- Only scalar automorphic copies need strong transfer. The separate
descent assertion can be applied before the infinity type is known. -/
def scalarRows (X : LocalWD.Catalogue.{u}) (E : Arithmetic.{u})
    (T : LocalSupport.Bijections R₂) (hQ : usualCharts Q) : Prop :=
  ∃ A : InertTransforms Q,
    (∀ V : Copy Q, Nonempty (baseChangeRows A.torus X E T hQ (localSource.ofCopy V))) ∧
      weakAtLevel A.torus X E T hQ

theorem scalarRows.full (B : LocalTheorems.{u}) (hX : Euler.Factors X)
    (h : scalarRows X E T hQ) : inductionRows X E T hQ := by
  obtain ⟨A,hc,hd⟩ := h
  refine ⟨A,Set.range (localSource.ofCopy (Q:=Q)),fun V ↦ ⟨V,rfl⟩,?_,
    hd.scalar_descent B hX hc⟩
  rintro _ ⟨V,rfl⟩
  exact hc V
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E148
section


/-! # Only scalar copies require strong transfer at the split and inert places. -/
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


def ScalarAtRank (X : LocalWD.Catalogue.{u}) {E : Arithmetic.{u}}
    (B : Definite.BorelTheorem E) (T : LocalSupport.Bijections R₂)
    (f : Eligible J) (hn : 0 < n) : Prop :=
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  ∀ b : Nonempty (Definite.Setup J), scalarRows X E T
    (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)

theorem ScalarAtRank.full {B : Definite.BorelTheorem E} {f : Eligible J}
    {hn : 0 < n} (L : LocalTheorems.{u}) (hX : Euler.Factors X)
    (h : ScalarAtRank X B T f hn) :
    InductionAtRank X B T f hn := by
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  exact fun b ↦ (h b).full L hX

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end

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


open SatakeChoice
variable {W : LocalWD.SatakeChoice.System.{u}}

def baseChangeOnScalars (W : SatakeChoice.System.{u}) {E : Arithmetic.{u}}
    (B : Definite.BorelTheorem E) (T : LocalSupport.Bijections R₂) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n, ScalarAtRank W.packets.spectrum.catalogue B T f hn

theorem baseChangeOnScalars.full {H : Definite.BorelTheorem E}
    (B₁ : LocalTheorems.{u}) (hX : Euler.Factors W.packets.spectrum.catalogue)
    (h : baseChangeOnScalars W H T) : baseChangeByInduction W H T := by
  intro F L _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension F L := ⟨f.quadratic⟩
  exact fun n hn ↦ (h J f n hn).full B₁ hX
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end
end
