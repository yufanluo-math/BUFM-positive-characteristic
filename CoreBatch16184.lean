import AutoTransferFactors
import CoreBatch16175
import CoreBatch10895
import CoreBatch10929
import CoreBatch10924
import CoreBatch16179
import Mathlib.Data.Sigma.Order


-- AutoTransferDescent
section


/-! # The same upper projection for the weak descent comparison

The split equality only uses the geometric polynomial of the parameter
of the actual representation over the upper completion. The comparison
with restriction of the lower Weil representation is deduced in Lean.
-/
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



open LocalSupport LocalWD.LinearLabels.Simultaneous

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem polynomial_of_code {m : ℕ} {P : LocalWD.Parameter (reference y) m}
    (h : parameterCode P = parameterCode D) (g : LocalWeil.group (reference y)) :
    (P.r g).val.charpoly = (D.r g).val.charpoly := by
  obtain ⟨e,he⟩ := equal.mp h
  have eq : e.conj (toLin' (D.r g).val) = toLin' (P.r g).val := by
    apply LinearMap.ext
    intro x
    obtain ⟨t,rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply,e.symm_apply_apply,toLin'_apply,toLin'_apply]
    exact (he (some g) t).symm
  rw [← polynomial_of_matrix, ← polynomial_of_matrix (D.r g).val, ← eq,
    LinearEquiv.charpoly_conj]

def upperParam (T : LocalSupport.Bijections R₂) (E : Arithmetic.{u}) (hQ : usualCharts Q)
    (hs : Completions.SplitAt J v) (U : localIrrep Q v) :
    LocalWD.Parameter (reference (selectedPrime J v)) (Fintype.card (ULift.{u} (Fin n))) :=
  (T.atPlace (selectedPrime J v)).param
    (overUpper E hs (above_selected J v) (inChart hs U))
    (overUpper_simple E hs (above_selected J v) (inChart_simple hQ hs U))

def upperComparison (Ξ : InertDecompositions Q) (E : Arithmetic.{u})
    (T : LocalSupport.Bijections R₂) (hQ : usualCharts Q)
    (d : localSource Q) (π : (X.cusps K' n).Rep) : Prop :=
  ∀ᶠ v : Place K in cofinite,
    if hs : Completions.SplitAt J v then
      let z := selectedPrime J v
      let G := upperParam T E hQ hs (d.parts v)
      (((X.cusps K' n).finitePart π).raw z).val.charpoly =
        (G.r (LocalWeil.frob (reference z))⁻¹).val.charpoly
    else ∀ y : Place K', Reduction.below K y = v →
      normTest Ξ v (d.parts v) (((X.cusps K' n).finitePart π).raw y).val.charpoly


theorem upperComparison_iff (hf : fieldCompatibility T E J) :
    upperComparison (X:=X) Ξ E T hQ d π ↔ chosenComparison (X:=X) Ξ E T hQ d π := by
  unfold upperComparison chosenComparison
  apply eventually_congr
  filter_upwards with v
  by_cases hs : Completions.SplitAt J v
  · rw [dif_pos hs,dif_pos hs]
    have e := polynomial_of_code (P:=upperParam T E hQ hs (d.parts v))
      (D:=SplitPair.pull E hs (sourceParameter T hQ hs (d.parts v)) _ (above_selected J v))
      (selectedLabel.pull (hQ:=hQ) hf hs (d.parts v))
      (frob (reference (selectedPrime J v)))⁻¹
    dsimp only
    rw [e]
  rw [dif_neg hs,dif_neg hs]

def upperDescent (P : RationalChart Q) (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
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
    upperComparison (X:=X) Ξ E Y.correspondence hQ d π




theorem upperDescent_iff (hf : fieldCompatibility Y.correspondence E J) :
    upperDescent P Y A Ξ E hQ ↔ chosenDescent P Y A Ξ E hQ := by
  constructor
  · intro h S ℓ hS U hU π hcm hw hπ hp
    obtain ⟨W,hW,hu,hc⟩ := h hS U hU π hcm hw hπ hp
    exact ⟨W,hW,hu,(upperComparison_iff (X:=Y.packets.spectrum.catalogue) (π:=π) (hQ:=hQ) (Ξ:=Ξ) (d:=localData P W hW) hf).mp hc⟩
  intro h S ℓ hS U hU π hcm hw hπ hp
  obtain ⟨W,hW,hu,hc⟩ := h hS U hU π hcm hw hπ hp
  exact ⟨W,hW,hu,(upperComparison_iff (X:=Y.packets.spectrum.catalogue) (π:=π) (hQ:=hQ) (Ξ:=Ξ) (d:=localData P W hW) hf).mpr hc⟩

#print axioms upperDescent_iff
end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- AutoTransferProjection
section






/-! # Definite transfer using products of discrete representations

One classification is used for the local correspondence and for the
two kinds of finite place in forward transfer. Both directions compare
the actual representation on the selected split projection.
-/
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

variable {H : LocalProducts Y}

def productTransfer (P : RationalChart Q) (Y : Published.CuspidalData.{u}) (H : LocalProducts Y)
    (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∀ W : FiniteVector Q, ∀ hw : ClassicalAt P W,
    let d := localData P W hw
    ∃ L : DiscreteFamily Y.packets.spectrum.catalogue K', L.matchesWeight d.a ∧
      splitInduction (Y:=Y) H L E hQ d ∧ inertInduction (Y:=Y) H L Ξ d

theorem productTransfer.euler (hf : fieldCompatibility Y.correspondence E J)
    (h : productTransfer P Y H Ξ E hQ) : eulerTransfer P Y Ξ E hQ := by
  intro W hw
  obtain ⟨L,ha,hs,hi⟩ := h W hw
  exact ⟨L,ha,splitInduction.read hf hs,inertInduction.read hi⟩

def onProducts (P : RationalChart Q) (Y : Published.CuspidalData.{u}) (H : LocalProducts Y)
    (A : Published.CuspidalModel.Family Y.factors) (E : Arithmetic.{u}) (hQ : usualCharts Q)
    (M₀ : ∀ v : Place K, ¬ Completions.SplitAt J v → Hyperbolic.Model (Q.B.K v) (n / 2)) : Prop :=
    let M : WittModels Q := ⟨M₀,fun v hv ↦ (M₀ v hv).decompositions⟩
    let Ξ := M.elementary.haar.count.original
    productTransfer P Y H Ξ E hQ ∧ upperDescent P Y A Ξ E hQ


theorem onProducts.matrices (hf : fieldCompatibility Y.correspondence E J)
    (h : onProducts P Y H A E hQ M₀) : onMatrices P Y A E hQ M₀ :=
  ⟨productTransfer.euler (H:=H) hf h.1,(upperDescent_iff (P:=P) (hQ:=hQ) (A:=A) hf).mp h.2⟩

end FiniteVector

def productProjection (Y : Published.CuspidalData.{u}) (H : LocalProducts Y) (A : Published.CuspidalModel.Family Y.factors)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n,
      letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
      ∀ b : Nonempty (Definite.Setup J), FiniteVector.onProducts
        (FiniteVector.standardRational (n:=n) B b.some.valid (Definite.plain b.some.real)) Y H A E
        (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)
        (Definite.standard_model B (Definite.plain b.some.real) b.some.valid n)



theorem productProjection.unitary {H : LocalProducts Y} {B : Definite.BorelTheorem E}
    (hf : degreeOneLaw Y.correspondence) (h : productProjection Y H A B) :
    unitaryProjection Y A B := by
  intro K K' _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  intro b
  exact FiniteVector.onProducts.matrices (H:=H) (degreeOneLaw.split hf E J) (h J f n hn b)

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


/-- The replacement for the definite transfer input. The ring, local
quotients, field covariance and actual definite representations are
specified without choosing any block coordinates. -/
def SpehTransfer (E₀ : Arithmetic.{u}) (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  restrictionLaw Y.correspondence ∧ LocalLanglands.SmoothDual.GelfandKazhdan.{u} ∧
    LocalLanglands.SmoothDual.DualLaw Y.correspondence ∧
    ∃ H : LocalProducts Y, productProjection Y H A
      (Definite.ReferenceClassNumber.borel (Definite.Adelic.class_numbers E₀))

theorem SpehTransfer.restricted {E₁ : Arithmetic.{u}} {A : Family W.factors}
    (h : SpehTransfer E₁ W A) (E : ArtinInputs.{u}) : RestrictedTransfer E₁ W A := by
  obtain ⟨hF,hG,hD,H,hH⟩ := h
  have hL : isoLevelLaw W.correspondence := restrictionLaw.levels (T:=W.correspondence) hF
  have hf : degreeOneLaw W.correspondence := completedLaw.natural (closeFieldsLaw.completed
    (isoLevelLaw.level hL E) (LocalLanglands.Level.existence W.symbols.family.weilSystem))
  refine ⟨⟨hF,hG,hD,?_⟩,productProjection.unitary (Y:=W) (A:=A) (H:=H)
    (B:=Definite.ReferenceClassNumber.borel (Definite.Adelic.class_numbers E₁)) hf hH⟩
  intro N _ _ v
  exact ⟨(H v).grothendieck⟩

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open LocalWD.Infinity.Global.NormClasses

/-- No additional arithmetic hypothesis at the current entry point. -/
theorem SpehTransfer.current (E₀ : Arithmetic.{u}) (Y : CuspidalData.{u}) (A : Family Y.factors)
    (h : SpehTransfer E₀ Y A) (d : FiniteReciprocity.{u}) (E : SupportArithmetic d)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      ClassNormLaw d.every.theorems.fields.allFields K) : RestrictedTransfer E₀ Y A :=
  h.restricted (arithmetic_of_norm_classes d.every
    (E.residue.kernels.framed (LocalWD.Infinity.Global.NormClasses.allQuotients B)).full.full.expand (LocalWD.Infinity.Global.NormClasses.allQuotients B)).1

#print axioms SpehTransfer.restricted
#print axioms SpehTransfer.current
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- JrAutoInduction
section



/-! # Normalized induction before and after passage to the Grothendieck ring -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule
namespace Length
variable {I : Type u} {V : Class I → Prop} {T : ℤ → Class I ≃+ Class I}

/-- The multiplicative monoid here consists of actual isomorphism
classes under normalized induction. Its map to the Grothendieck
ring need not be injective. A finite-length class is the unit in
degree zero, is irreducible, or has at least two composition factors. -/
structure ProductsAt {I : Type u} (V : Class I → Prop) where
  G : Grothendieck V
  Rep : Type u
  [instMonoid : Monoid Rep]
  atom : Class I → Rep
  symbol : Rep →* G.R
  quotient : Rep → Class I → Prop
  atom_symbol : ∀ x, V x → symbol (atom x) = G.simple x
  unit : ∀ x, G.coefficient x 1 = 0
  finite : ∀ p : Rep, p = 1 ∨ (∃ x, V x ∧ p = atom x) ∨
    ∃ s : Multiset (Class I), Grothendieck.positive V s ∧ 2 ≤ s.card ∧ symbol p = G.total s
  twist : ℤ → Rep ≃* Rep
  twist_unit : ∀ p, twist 0 p = p
  unitary : Class I → Prop
  bernstein : ∀ x y, V x → V y → unitary x → unitary y →
    ∃ z, V z ∧ unitary z ∧ atom x * atom y = atom z

attribute [instance] ProductsAt.instMonoid
namespace ProductsAt
variable (P : ProductsAt V)

theorem detect {p : P.Rep} {x : Class I} (hx : V x) (h : P.symbol p = P.G.simple x) :
    p = P.atom x := by
  rcases P.finite p with rfl | ⟨y,hy,rfl⟩ | ⟨s,hs,hc,he⟩
  · have h' := congrArg (P.G.coefficient x) h
    simp [P.unit,P.G.coefficient_simple x hx] at h'
  · have h' := congrArg (P.G.coefficient x) h
    rw [P.atom_symbol _ hy,P.G.coefficient_simple _ hy,P.G.coefficient_simple _ hx,
      if_pos rfl] at h'
    by_cases e : x = y
    · rw [e]
    simp [e] at h'
  have hp : Grothendieck.positive V ({x} : Multiset (Class I)) := by
    simpa [Grothendieck.positive]
  have he' : P.G.total s = P.G.total {x} :=
    he.symm.trans (h.trans (by simp [Grothendieck.total]))
  rw [P.G.total_injective hs hp he',Multiset.card_singleton] at hc
  omega

def ordered (s : List (Class I)) : P.Rep := (s.map P.atom).prod

theorem symbol_ordered (s : List (Class I)) (hs : ∀ x ∈ s, V x) :
    P.symbol (P.ordered s) = P.G.product s := by
  induction s with
  | nil => simp [ordered,Grothendieck.product]
  | cons x s ih =>
    have h : P.ordered (x :: s) = P.atom x * P.ordered s := rfl
    rw [h,map_mul,P.atom_symbol _ (hs x (by simp)),ih (fun y hy ↦ hs y (by simp [hy]))]
    simp [Grothendieck.product]

def normalize (s : List (ℤ × Class I)) : P.Rep :=
  (s.map fun a ↦ P.twist a.1 (P.atom a.2)).prod

theorem normalize_row (k : ℤ) (s : List (Class I)) :
    P.normalize (StandardModule.row k s) = P.twist k (P.ordered s) := by
  simp [normalize,StandardModule.row,ordered,map_list_prod,Function.comp_def]

theorem stages (p q : List (ℤ × Class I)) (k : ℤ) (s : List (Class I))
    (x : Class I) (hs : Products.discrete V s) (hx : V x)
    (he : P.G.product s = P.G.simple x) :
    P.normalize ((p ++ StandardModule.row k s) ++ q) = P.normalize (p ++ (k,x) :: q) := by
  have ht := P.detect hx ((P.symbol_ordered s (fun y hy ↦ (hs y hy).1)).trans he)
  have ha (a b : List (ℤ × Class I)) :
      P.normalize (a ++ b) = P.normalize a * P.normalize b := by
    simp [normalize]
  rw [ha,ha,ha,P.normalize_row,ht,mul_assoc]
  rfl

end ProductsAt

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ProductsAt.detect
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ProductsAt.stages

end


-- JrAutoUnitaryProducts
section


/-! # Unitary two-factor irreducibility suffices for each transferred family -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule
namespace Length
variable {I : Type u} {V : Class I → Prop} {T : ℤ → Class I ≃+ Class I}
namespace ProductsAt
variable (P : ProductsAt V)

theorem unitary_product {s : Multiset (Class I)} (hn : s ≠ 0)
    (hu : ∀ x ∈ s, V x ∧ P.unitary x) :
    ∃ z, V z ∧ P.unitary z ∧ P.G.product s = P.G.simple z := by
  induction s using Multiset.induction_on with
  | empty => exact (hn rfl).elim
  | @cons x s ih =>
    obtain ⟨hx,ux⟩ := hu x (Multiset.mem_cons_self _ _)
    by_cases he : s = 0
    · exact ⟨x,hx,ux,by simp [Grothendieck.product,he]⟩
    obtain ⟨y,hy,uy,hp⟩ := ih he (fun a ha ↦ hu a (Multiset.mem_cons_of_mem ha))
    obtain ⟨z,hz,uz,e⟩ := P.bernstein x y hx hy ux uy
    have h := congrArg P.symbol e
    rw [map_mul,P.atom_symbol x hx,P.atom_symbol y hy,P.atom_symbol z hz] at h
    refine ⟨z,hz,uz,?_⟩
    calc
      _ = P.G.simple x * P.G.product s := by simp [Grothendieck.product]
      _ = _ := by rw [hp,h]

theorem unitary_constituent {s : Multiset (Class I)} {a : Class I} (hn : s ≠ 0)
    (hu : ∀ x ∈ s, V x ∧ P.unitary x) (ha : 0 < P.G.coefficient a (P.G.product s)) :
    P.G.product s = P.G.simple a := by
  obtain ⟨z,hz,_,e⟩ := P.unitary_product hn hu
  rw [e,P.G.coefficient_simple a hz] at ha
  by_cases h : a = z
  · rwa [h]
  simp [h] at ha

theorem unitary_family {A : Type*} [Fintype A] [Nonempty A] (x : A → Class I)
    {a : Class I} (hu : ∀ i, V (x i) ∧ P.unitary (x i))
    (ha : 0 < P.G.coefficient a (∏ i, P.G.simple (x i))) :
    (∏ i, P.G.simple (x i)) = P.G.simple a := by
  let s := Finset.univ.val.map x
  have hn : s ≠ 0 := by
    intro h
    have hh : Fintype.card A = 0 := by
      rw [← Finset.card_univ,Finset.card_def,← Multiset.card_map x]
      exact congrArg Multiset.card h
    exact (Fintype.card_pos (α:=A)).ne' hh
  have hs : ∀ z ∈ s, V z ∧ P.unitary z := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
    exact hu i
  have he : P.G.product s = ∏ i, P.G.simple (x i) := by
    rw [Grothendieck.product,Multiset.map_map]
    rfl
  rw [← he] at ha ⊢
  exact P.unitary_constituent hn hs ha

end ProductsAt

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.ProductsAt.unitary_family

end


-- JrAutoLanglands
section


/-! # Ordered standard modules, joined multisets and unitary generic factors -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule
namespace Length
variable {I : Type u} {V : Class I → Prop} {T : ℤ → Class I ≃+ Class I}

def orderedFactors (V : Class I → Prop) (e : Class I → ℝ) (s : List (Class I)) :=
  s ≠ [] ∧ Products.discrete V s ∧ s.Pairwise (fun a b ↦ e b ≤ e a)

/-- Ordered Langlands classification and the multiplicity-one
constituent of the union of two Langlands multisets. -/
structure Langlands {I : Type u} {V : Class I → Prop} (P : ProductsAt V) where
  exponent : Class I → ℝ
  classify : ∀ x, V x → ∃ s, orderedFactors V exponent s ∧ P.quotient (P.ordered s) x
  parameter : ∀ s, orderedFactors V exponent s →
    ∀ x, P.quotient (P.ordered s) x → x = s.sum
  joined : ∀ s t, orderedFactors V exponent s → orderedFactors V exponent t →
    ∀ x y, P.quotient (P.ordered s) x → P.quotient (P.ordered t) y →
    ∃ u z, List.Perm u (s ++ t) ∧ orderedFactors V exponent u ∧ P.quotient (P.ordered u) z ∧
      P.G.coefficient z (P.G.simple x * P.G.simple y) = 1
  generic : Class I → Prop
  factors : ∀ x, V x → generic x → ∃ s : List (Class I),
    s ≠ [] ∧ Products.discrete V s ∧ P.ordered s = P.atom x
  tempered : ∀ x, V x → generic x → P.unitary x → ∀ s, s ≠ [] → Products.discrete V s →
    P.ordered s = P.atom x → ∀ a ∈ s, ∀ b ∈ s, exponent b - exponent a < 1

namespace Langlands
variable {P : ProductsAt V} (E₁ : Langlands P)

include E₁ in
theorem rodier : P.G.rodier := by
  intro x y hx hy
  obtain ⟨s,hs,hsx⟩ := E₁.classify x hx
  obtain ⟨t,ht,hty⟩ := E₁.classify y hy
  obtain ⟨u,z,he,hu,huz,hz⟩ := E₁.joined _ _ hs ht x y hsx hty
  have e : z = x+y := by
    rw [E₁.parameter _ hu _ huz,he.sum_eq,List.sum_append,
      ← E₁.parameter _ hs _ hsx,← E₁.parameter _ ht _ hty]
  rw [← e,hz]
  exact zero_lt_one

include E₁ in
theorem generic_factors {x : Class I} (hx : V x) (hg : E₁.generic x) :
    ∃ s, s ≠ 0 ∧ Products.discrete V s ∧ P.G.product s = P.G.simple x := by
  obtain ⟨s,hs,hd,he⟩ := E₁.factors x hx hg
  refine ⟨s,by simpa using hs,hd,?_⟩
  rw [← P.symbol_ordered s (fun y hy ↦ (hd y hy).1),he,P.atom_symbol x hx]

theorem approximate {x : Class I} (hx : V x) (hg : E₁.generic x) (hu : P.unitary x) :
    approximatelyTempered P.G E₁.exponent x := by
  obtain ⟨s,hs,hd,he⟩ := E₁.factors x hx hg
  let cmp := fun a b ↦ decide (E₁.exponent b ≤ E₁.exponent a)
  let t := s.mergeSort cmp
  have hp : List.Perm t s := List.mergeSort_perm s cmp
  have hh : (t : Multiset (Class I)) = s := Quotient.sound hp
  have ht : t ≠ [] := fun h ↦ hs (by simpa [h] using hp.symm)
  have hs' : Products.discrete V t := hh.symm ▸ hd
  have e : P.G.product t = P.G.simple x := by
    rw [hh,← P.symbol_ordered s (fun y hy ↦ (hd y hy).1),he,P.atom_symbol x hx]
  refine ⟨t,ht,hs',e,?_,?_⟩
  · have h := List.sorted_mergeSort (le:=cmp)
      (fun a b c hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hbc)
        (of_decide_eq_true hab)))
      (fun a b ↦ by simp [cmp,le_total]) s
    exact h.imp fun h ↦ of_decide_eq_true h
  exact E₁.tempered x hx hg hu t ht hs' (P.detect hx
    ((P.symbol_ordered t (fun y hy ↦ (hs' y hy).1)).trans e))

end Langlands

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.Langlands.rodier
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.Langlands.generic_factors
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.Langlands.approximate

end


-- JrAutoStandard
section


/-! # Untwisting the ordered Langlands quotient law -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule
namespace Length
variable {I : Type u} {V : Class I → Prop} {T : ℤ → Class I ≃+ Class I}

namespace Langlands
variable {P : ProductsAt V} (D : Langlands P)

structure Twists (T : ℤ → Class I ≃+ Class I) : Prop where
  genuine : ∀ k x, V x → V (T k x)
  class_eq : ∀ k x, V x → P.twist k (P.atom x) = P.atom (T k x)
  exponent : ∀ k x, V x → indecomposable x →
    D.exponent (T k x) = D.exponent x + k / 2

variable {D}

theorem ordered_twists (e : D.Twists T) (s : List (ℤ × Class I))
    (hn : s ≠ []) (hs : ∀ a ∈ s, V a.2 ∧ indecomposable a.2)
    (ho : s.Pairwise (descending D.exponent)) :
    orderedFactors V D.exponent (s.map fun a ↦ T a.1 a.2) := by
  refine ⟨by simpa,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hx)
    exact ⟨e.genuine _ _ (hs a ha).1,Scaling.indecomposable_image _ _ (hs a ha).2⟩
  rw [List.pairwise_map]
  apply ho.imp_of_mem
  intro x y hx hy h
  rw [e.exponent _ _ (hs x hx).1 (hs x hx).2,e.exponent _ _ (hs y hy).1 (hs y hy).2]
  exact h

def quotients (D : Langlands P) (e : D.Twists T) : Quotients P.G T where
  exponent := D.exponent
  quotient s z := P.quotient (P.normalize s) z
  stages p q k s x z _ hs hx he hz := by
    rw [P.stages p q k s x hs hx he]
    exact hz
  standard s z hn hs ho hz := by
    apply D.parameter _ (ordered_twists e s hn hs ho)
    have ht : P.normalize s = P.ordered (s.map fun a ↦ T a.1 a.2) := by
      unfold ProductsAt.normalize ProductsAt.ordered
      rw [List.map_map]
      exact congrArg List.prod (List.map_congr_left fun a ha ↦ e.class_eq _ _ (hs a ha).1)
    rwa [← ht]

end Langlands

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.Langlands.ordered_twists
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.Langlands.quotients

end


-- JrAutoParabolic
section



/-! # Choosing block coordinates and recovering the semisimplified product -/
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
open Jacquet.Parabolic
namespace Length
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁} {M : LocalFactors.Models.{u}}

def standardBlocks {ι A : Type u} [Fintype ι] [LinearOrder ι] [Fintype A] [LinearOrder A]
    (d : A → ℕ) (hd : (∑ i, d i) = Fintype.card ι) : Blocks ι (blockAt d) :=
  let h : Fintype.card ι = Fintype.card (Σₗ i, blockAt d i) := by
    rw [Fintype.card_congr ofLex,Fintype.card_sigma]
    simpa [blockAt] using hd.symm
  let e := (Fintype.orderIsoFinOfCardEq ι h).symm.trans (Fintype.orderIsoFinOfCardEq _ rfl)
  { e := e.toEquiv.trans ofLex
    sorted := by
      intro x y hxy
      rcases Sigma.Lex.le_def.mp (e.monotone hxy) with hlt|⟨he,_⟩
      · exact hlt.le
      · exact he.le }

/-- The finite length theorem for normalized products. The class
of the displayed representation is computed before semisimplifying.
The statement applies to each specified ordered standard parabolic. -/
def compositionFactors (M : LocalFactors.Models.{u}) (b : Place N)
    (P : ProductsAt (genuine b)) : Prop :=
  ∀ {ι A : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype A] [LinearOrder A]
    (d : A → ℕ), (∀ i, 0 < d i) → ∀ D : Blocks ι (blockAt d),
    ∀ C : ∀ i, Parameter (reference b) (d i), (∀ i, (C i).FrobeniusSemisimple) →
      ∃ s, hasSeries D M C s ∧ P.G.total s =
        P.symbol (P.ordered ((Finset.univ.sort (· ≤ ·)).map fun i ↦ parameterCode (C i)))

theorem layers {P : ProductsAt (genuine b)} (h : compositionFactors M b P) :
    productSeries M b P.G := by
  intro ι A _ _ _ _ d hd he
  letI := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  let D := standardBlocks d he
  refine ⟨inferInstance,D,?_⟩
  intro C hC
  obtain ⟨s,hs,he'⟩ := h d hd D C hC
  refine ⟨s,hs,he'.trans ?_⟩
  rw [P.symbol_ordered]
  · simp only [Grothendieck.product,← Multiset.map_coe,Finset.sort_eq,
      Multiset.map_map]
    rfl
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨d i,hd i,C i,hC i,rfl⟩

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.layers

end


-- JrAutoSmooth
section


/-! # From actual determinant twists and Whittaker spaces to the local classification -/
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
open Jacquet.Parabolic
namespace Length
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁} {M : LocalFactors.Models.{u}}

/-- The local representation category in isomorphism-class coordinates.
Twists and the Whittaker test are stated on the given smooth spaces. -/
structure Local (M : LocalFactors.Models.{u}) (b : Place N) where
  products : ProductsAt (genuine b)
  langlands : Langlands products
  layers : compositionFactors M b products
  twist : ∀ {r : ℕ}, 0 < r → ∀ D D' : Parameter (reference b) r, D.FrobeniusSemisimple →
    D'.FrobeniusSemisimple → ∀ k : ℤ, detTwist (b:=b) (onFin M D) (onFin M D') (halfPower b (-k)) →
      products.twist k (products.atom (parameterCode D)) = products.atom (parameterCode D')
  exponents : ∀ k x x', genuine b x → genuine b x' → indecomposable x → indecomposable x' →
    products.twist k (products.atom x) = products.atom x' →
      langlands.exponent x' = langlands.exponent x + k / 2
  whittaker : ∀ {r : ℕ}, 0 < r → ∀ D : Parameter (reference b) r, D.FrobeniusSemisimple →
    hasWhittaker (b:=b) (onFin M D) → langlands.generic (parameterCode D)

theorem half_genuine (R : LocalWeil.Reciprocity R₁) (k : ℤ) (x : IrrepLabel b) (h : genuine b x) :
    genuine b (halfNormLabel R b k x) := by
  obtain ⟨n,hn,D,hD,rfl⟩ := h
  rw [halfNormLabel.twist]
  exact ⟨n,hn,_,norm_semisimple R (-k) D hD,rfl⟩

namespace Local
variable (C : Local M b) (h : LocalFactors.TwistLaw R M b)

include h in
theorem twist_label (k : ℤ) (x : IrrepLabel b) (hx : genuine b x) :
    C.products.twist k (C.products.atom x) = C.products.atom (halfNormLabel R b k x) := by
  obtain ⟨n,hn,D,hD,rfl⟩ := hx
  rw [halfNormLabel.twist]
  exact C.twist hn D _ hD (norm_semisimple R (-k) D hD) k (h hn D hD (-k))

include h in
theorem twists : C.langlands.Twists (halfNormLabel R b) where
  genuine := half_genuine R
  class_eq := C.twist_label h
  exponent k x hx hi := C.exponents k x _ hx (half_genuine R _ _ hx) hi
    (Scaling.indecomposable_image _ _ hi) (C.twist_label h _ x hx)

def speh (C : Local M b) (h : LocalFactors.TwistLaw R M b) : SpehClassification M R b where
  classes := C.products.G
  layers := Length.layers C.layers
  rodier := C.langlands.rodier
  generic hn D hd hw :=
    C.langlands.generic_factors ⟨_,hn,D,hd,rfl⟩ (C.whittaker hn D hd hw)
  quotients := C.langlands.quotients (C.twists h)

end Local

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.half_genuine
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.Local.twists
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.Local.speh

end


-- JrAutoCollection
section


/-! # The same local classification for every cuspidal factor and base change -/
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

abbrev smoothModels (Y : CuspidalData.{u}) :=
  (Y.correspondence.inverse.all (Y.inductionFromParameters actualInduction)).models

abbrev Collection (Y : CuspidalData.{u}) :=
  ∀ {F : Type u} [Field F] [NumberField F] (v : Place F), Local (smoothModels Y) v

def table (Y : CuspidalData.{u}) (C : Collection Y) : LocalProducts Y :=
  fun v ↦ (C v).speh (Y.correspondence.inverse.half_integral
    (Y.inductionFromParameters actualInduction) v)

abbrev catalog (Y : CuspidalData.{u}) := Y.packets.spectrum.catalogue

abbrev cusp (Y : CuspidalData.{u}) (F : Type u) [Field F] [NumberField F] (n : ℕ) :=
  ((catalog Y).cusps F n).Rep

abbrev finite (Y : CuspidalData.{u}) (π : cusp Y K n) :=
  ((catalog Y).cusps K n).finitePart π

abbrev atCode (Y : CuspidalData.{u}) (π : cusp Y K n) (v : Place K) :=
  parameterCode ((finite Y π).localAt v)

theorem atCode_genuine (Y : CuspidalData.{u}) (π : cusp Y K n) (v : Place K) :
    genuine v (atCode Y π v) :=
  ⟨_,(finite Y π).positive,_,Y.semisimple_at π v,rfl⟩

theorem atCode_generic (C : Collection Y) (A : CuspidalModel.Family Y.factors)
    (π : cusp Y K n) (v : Place K) :
    (C v).langlands.generic (atCode Y π v) := by
  let F := Y.factors.all K n
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,F.positive π⟩⟩⟩
  have hw := (A.laws.fourier π).localize.generic (A.cusps.models.tensor π v)
  have ht := onFin_whittaker Y.correspondence (Y.inductionFromParameters actualInduction)
    (F.parameter Y.correspondence π v) (F.space π v) (F.simple π v)
    (F.parameter_label Y.correspondence π v) hw
  have hu := (C v).whittaker (F.positive π) _ (Y.semisimple_at π v) ht
  exact hu

theorem atCode_at (C : Collection Y) (A : CuspidalModel.Family Y.factors)
    (π : cusp Y K n) (v : Place K) (hu : (C v).products.unitary (atCode Y π v)) :
    approximatelyTempered (table Y C v).classes (table Y C v).quotients.exponent (atCode Y π v) :=
  (C v).langlands.approximate (atCode_genuine Y π v) (atCode_generic C A π v) hu

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.table
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.atCode_generic
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.atCode_at

end


-- JrAutoStrings
section


/-! # The two Euler polynomials of a discrete string -/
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
open Jacquet.Parabolic
namespace Length
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁} {M : LocalFactors.Models.{u}}

theorem component_polynomial {a l : ℕ} (D : Parameter (reference b) n)
    (E : Fin l → Parameter (reference b) a)
    (he : parameterCode D = ∑ j, parameterCode (E j)) (g : group (reference b)) :
    (D.r g).val.charpoly = ∏ j, ((E j).r g).val.charpoly := by
  let I := ULift.{u} (Fin l)
  let e : I ≃ Fin l := Equiv.ulift
  have ht : parameterCode D = ∑ j : I, parameterCode (E (e j)) :=
    he.trans (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
  let R₀ := fun j : I ↦ testOperators false id (E (e j))
  obtain ⟨f,hf⟩ := variable_coordinates (d:=fun _ : I ↦ a) R₀
    (testOperators false id D) ht
  let T := fun j : I ↦ ((E (e j)).r g).val
  rw [polynomial_by_blocks (d:=fun _ : I ↦ a) (D.r g).val T f (hf (some g))]
  exact Fintype.prod_equiv e _ _ (fun _ ↦ rfl)

open StringLabel

theorem string_polynomials {a l : ℕ} (R : LocalWeil.Reciprocity R₁)
    (D : Parameter (reference b) n) (E : Parameter (reference b) a)
    (he : parameterCode D = ∑ j : Fin l, halfNormLabel R b
      (StandardModule.weight l j) (parameterCode E)) :
    let g := (frob (reference b))⁻¹
    (D.r g).val.charpoly = blockPoly b l (E.r g) ∧
      ((D.r g)⁻¹.valᵀ).charpoly = dualBlockPoly b l (E.r g) := by
  let F := fun j : Fin l ↦ normParameter R (-StandardModule.weight l j) E
  have hf : parameterCode D = ∑ j : Fin l, parameterCode (F j) :=
    he.trans (Finset.sum_congr rfl fun _ _ ↦ halfNormLabel.twist _ _ _)
  intro g
  constructor
  · rw [component_polynomial _ F hf]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change ((powerOnWeil R b (-StandardModule.weight l j) g).val • (E.r g).val).charpoly = _
    rw [halfNormLabel.geometric]
  rw [OrdinaryDual.transpose,← map_inv,component_polynomial _ F hf]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change ((powerOnWeil R b (-StandardModule.weight l j) g⁻¹).val • (E.r g⁻¹).val).charpoly = _
  rw [map_inv _ g,map_inv E.r g,halfNormLabel.geometric,OrdinaryDual.transpose]

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.component_polynomial
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.string_polynomials

end


-- JrAutoDiscrete
section


/-! # Coordinates for discrete automorphic representations and cuspidal strings -/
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

/-- Coordinates for one discrete automorphic representation before
choosing its cuspidal support or a length. -/
structure DiscreteClass (F : Type u) [Field F] [NumberField F] where
  rank : ℕ
  positive : 0 < rank
  inf : Emb F → Fin rank → ℂ
  localAt : ∀ v : Place F, Parameter (reference v) rank
  semisimple : ∀ v, (localAt v).FrobeniusSemisimple

namespace DiscreteClass
variable (D : DiscreteClass K)

def label (v : Place K) := parameterCode (D.localAt v)
def raw (v : Place K) := (D.localAt v).r (frob (reference v))⁻¹

theorem valid (v : Place K) : genuine v (D.label v) :=
  ⟨D.rank,D.positive,_,D.semisimple _,rfl⟩

/-- The unramified local conjugacy tests of conjugate self-duality. -/
def paired : Prop :=
  ∀ s : K ≃ₐ[ℚ] K, ActsAsConjugation s → ∀ᶠ v : Place K in cofinite,
    ∃ g : GL (Fin D.rank) ℂ, D.raw (Conjugation.moved s.toRingEquiv v) =
      g * Hermitian.dual (D.raw v) * g⁻¹

end DiscreteClass

def shiftAt (b : ℕ) (j : Fin b) : ℂ := (StandardModule.weight b j : ℂ) / 2

theorem shift_eq (b : ℕ) (j : Fin b) : shiftAt b j = Isobaric.Ranks.exponent b j := by
  unfold shiftAt StandardModule.weight Isobaric.Ranks.exponent
  push_cast
  ring

/-- The descending normalized induction attached to a unitary cusp
in the residual spectrum theorem. At infinity only the infinitesimal
character of the normalized induction is retained. -/
structure StringOf (Y : CuspidalData.{u}) (C : Collection Y) (D : DiscreteClass K) where
  a : ℕ
  b : ℕ
  pos : 0 < a
  length : 0 < b
  rank : a * b = D.rank
  π : cusp Y K a
  unitary : ∀ v : Place K, (C v).products.unitary (atCode Y π v)
  quotient : ∀ v : Place K,
    (C v).products.quotient
      ((List.ofFn fun j : Fin b ↦ (C v).products.twist (StandardModule.weight b j)
        ((C v).products.atom (atCode Y π v))).prod) (D.label v)
  infinitesimal : ∀ (s : Emb K) (z : ℂ),
    (∏ j, (z - D.inf s j)) =
      ∏ j : Fin b, ∏ i : Fin a,
        (z - (((catalog Y).cusps K a).infinitesimal π s i + shiftAt b j))

def MoeglinWaldspurger (Y : CuspidalData.{u}) (C : Collection Y)
    (spectrum : ∀ (F : Type u) [Field F] [NumberField F], Set (DiscreteClass F)) : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F], ∀ D ∈ spectrum F,
    (∀ v, (C v).products.unitary (D.label v)) ∧ Nonempty (StringOf Y C D)

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.shift_eq
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.DiscreteClass.valid

end
