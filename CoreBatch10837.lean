import CoreBatch00555
import Packed743.B0082
import Extended755.E125
import CoreBatch10443
import CoreBatch10458
import CoreBatch10751
import CoreBatch10750
import CoreBatch00447
import CoreBatch00332
import CoreBatch10769


-- Extended755.E090
section



/-! # Recovery of the Satake orbit from the inducing characters -/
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

variable {hQ : usualCharts Q}

open Adeles.SphericalHecke

/-- Only the scalar transform, evaluated on a normalized inducing
character, enters this input. All smooth constituents are left free. -/
structure InertTransforms (Q : Roster C (ULift.{u} (Fin n)) J) where
  principal : ∀ v : Place K, ¬ Completions.SplitAt J v →
    Coordinate n → UnramifiedDatum (Q.B.K v)
  onto : ∀ (v : Place K) (hs : ¬ Completions.SplitAt J v)
    (f : Coordinate n → ℂ), invariantLaurent f →
      ∃ h : Test (Q.B.K v), ∀ a,
        (principal v hs a).transform (Q.B.op v) h = ULift.up (f a)

namespace InertTransforms
variable (A : InertTransforms Q)

def spherical (v : Place K) (D : localIrrep Q v) (a : Coordinate n) : Prop :=
  (∃ x, x ≠ 0 ∧ PairOperators.fixed D x) ∧
  ∃ hs : ¬ Completions.SplitAt J v, (A.principal v hs a).Constituent D.r

omit [NumberField K'] [IsGalois K K'] in
theorem realizes (v : Place K) (hs : ¬ Completions.SplitAt J v)
    (f : Coordinate n → ℂ) (hf : invariantLaurent f)
    (D : localIrrep Q v) (a : Coordinate n) (ha : A.spherical v D a)
    (x : D.space) (hx : PairOperators.fixed D x) :
    (A.onto v hs f hf).choose.act D.r x =
      (ULift.up (f a) : ULift.{u} ℂ) • x := by
  obtain ⟨_,hs',h⟩ := ha
  rw [h.test (Q.B.op v) _ x hx,(A.onto v hs f hf).choose_spec a]
end InertTransforms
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

variable {hQ : usualCharts Q}

open Adeles.SphericalHecke


namespace InertTransforms
variable (A : InertTransforms Q)

def operators : PairOperators Q where
  terms v j := if hs : Completions.SplitAt J v then 0 else
    ((A.onto v hs _ (pair_coefficients_invariant j)).choose.evaluation (Q.B.op v))

omit [NumberField K'] [IsGalois K K'] in
theorem eigensystem {D : localIrrep Q v} {a : Coordinate n}
    (ha : A.spherical v D a) : A.operators.eigensystem D a := by
  obtain ⟨hs,_⟩ := ha.2
  refine ⟨ha.1,?_⟩
  intro x hx j
  unfold PairOperators.act operators
  simp only [dif_neg hs]
  rw [Test.act_eq]
  exact A.realizes v hs _ (pair_coefficients_invariant j) D a ha x hx

def torus : SphericalTorus Q where
  represents := A.spherical
  orbit := fun _ _ _ _ _ h ha hb ↦
    pairPolynomial_detects (A.operators.identify h (A.eigensystem ha) (A.eigensystem hb))

omit [NumberField K'] [IsGalois K K'] in
theorem satake : SatakeAtInert A.torus where
  fixed _ _ _ _ h := h.1
  transform v hs f hf := ⟨_,A.realizes v hs f hf⟩
end InertTransforms
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E126
section




/-! # Only cohomological pairings are needed on the fixed system of local symbols. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000


variable {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
/-- The version of the arithmetic input involving only pairings on
classes gives the explicit cochain tests with the very same local symbols. -/
theorem ArithmeticWithProducts.on_cochains (h : ArithmeticWithProducts P) :
    Published.CochainAt P :=
  { h with dual := fun K _ _ ↦ (h.dual K).cochain }

theorem arithmetic_iff_classes :
    Published.CochainAt P ↔ ArithmeticWithProducts P :=
  ⟨fun h ↦ { h with dual := fun K _ _ ↦ (h.dual K).cohomology },ArithmeticWithProducts.on_cochains⟩

end BUFM.PositiveBG
end
end


-- Extended755.E141
section



/-! # The local symbols and prime-power compact duality -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

namespace Published
open PlaceRing.DirectArtin

structure FiniteRingsAt.{a} (P : LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], IntegralLevels.InfiniteFrobenius F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.FiniteTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], RingPairings P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.StructuralTheorems.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.UnitType.Theorem P p
  products : TensorCompletion.LemmaThree.{a}


variable {P : LocalSymbols.{u}}

theorem FiniteRingsAt.withCommonTrace (h : FiniteRingsAt P) : ArithmeticWithProducts P :=
  { h with dual := fun K _ _ ↦ (h.dual K).finiteTraces.cohomology }

theorem FiniteRingsAt.on_cochains (h : FiniteRingsAt P) : CochainAt P :=
  h.withCommonTrace.on_cochains

end Published
end BUFM.PositiveBG

end
end


-- Extended755.E300
section




/-! # The arithmetic theorems with independent local choices -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

namespace Published
open PlaceRing.DirectArtin


structure PerPlaceArithmetic.{a} : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], IntegralLevels.InfiniteFrobenius F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.FiniteTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PerPlacePairings K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.StructuralTheorems.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.UnitType.Separate.{a} p
  products : TensorCompletion.LemmaThree.{a}


theorem PerPlaceArithmetic.fixed (h : PerPlaceArithmetic.{u}) {P : LocalSymbols.{u}}
    (N : P.FiniteNorm) : FiniteRingsAt P :=
  { h with
    dual := fun K _ _ ↦ (h.dual K).fixed N
    old := fun p _ ↦ MatrixTheorem.FixedResidue.UnitType.Separate.fixed (h.old p) N }
end Published
end BUFM.PositiveBG
end
end


-- Extended755.E332
section






/-! # The arithmetic input in the comparison at split places -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 7900000
set_option synthInstance.maxHeartbeats 1600000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
open BaseChange.Satake.Cuspidal Crystalline
namespace Published

/-- Supply the arithmetic theorem used to identify the completed
fields. This is the same derivation as in the comparison of levels. -/
theorem FiniteRingsAt.completions {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (A : FiniteRingsAt P)
    (B : ∀ (K : Type u) [Field K] [NumberField K], LocalWD.Infinity.Global.NormTheorem P K) :
    Arithmetic.{u} := by
  let R := A.withCommonTrace.unitTypes.represented.divisible.tameSequence.frobenii.moduli
  let S := R.artin.lifts.quotients.structureLaws.fibres.pairings.support.geometric.fields
  let T := S.inertial.pairing.real.brauer.completion.euler.components.closed
  let H := T.height.rational.shifted.fields
  let N := PlaceRing.DirectArtin.LocalSymbols.assembled
    (LocalWD.Infinity.Global.finite (LocalWD.Infinity.Global.forget B)) H.split
  let E := ((H.absolute.compact.classical N).shared N).artin.duality
    (PlaceRing.DirectArtin.Global P.family N)
  exact E.serre.localization.localData.geometric.standard.classical.arithmetic.bounds.criteria.inputs.derive
    Incidence.FlagFamily.FlagSpace.Affine.Atlas.Space.projectivity Incidence.Completion.at_maximal
end Published
end BUFM.PositiveBG

end
end
