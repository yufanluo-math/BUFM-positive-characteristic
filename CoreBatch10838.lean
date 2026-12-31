import CoreBatch00595
import CoreBatch10837
import BUFM.HenselBasis
import TameSequenceProof
import CoreBatch00635
import Packed743.B0025


-- InertDecompositions
section



/-! # Recovering the inert transform from rank-one character coordinates -/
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
set_option maxHeartbeats 1300000

variable {v : Place K} {y : Place K'}

variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}

variable {V : Copy Q}

variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}

variable {ℓ : ℕ} {U : Subgroup (∀ v, Q.B.K v)}

open StringLabel


variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}

variable {hQ : usualCharts Q}

open Adeles.SphericalHecke


/-- The parabolic at an inert prime is chosen once for the entire torus. -/
structure InertDecompositions (Q : Roster C (ULift.{u} (Fin n)) J) where
  chart : ∀ v : Place K, ¬ Completions.SplitAt J v →
    BUFM.PositiveBG.SignedSatake.Chamber (Q.B.K v) (Fin (n / 2))

def InertDecompositions.inert (D : InertDecompositions Q) : InertTransforms Q where
  principal v h a := (D.chart v h).A.principal a
  onto v hs f hf := (D.chart v hs).onto (Q.B.op v) (Q.B.cp v) f hf.1 hf.2

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- TwistedNorm
section



/-! # The square of twisted diagonal Frobenius on the standard representation -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 1120000
set_option synthInstance.maxHeartbeats 1120000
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
set_option maxHeartbeats 1120000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}

open StringLabel
namespace Twisted

abbrev Slots (n : ℕ) := Fin (n % 2) ⊕ (Fin (n / 2) × Bool)
abbrev Diag (n : ℕ) := Slots n → ℂˣ

def reflect : Slots n → Slots n
  | .inl j => .inl j
  | .inr (i,bit₁) => .inr (i,!bit₁)

/-- The pinned involution on a diagonal element, in paired coordinates. -/
def frob (t : Diag n) : Diag n := fun i ↦ (t (reflect i))⁻¹
def component (t : Diag n) : Coordinate n :=
  fun i ↦ t (.inr (i,true)) * (t (.inr (i,false)))⁻¹
def square (t : Diag n) : Matrix (Slots n) (Slots n) ℂ :=
  Matrix.diagonal (fun i ↦ (t i).val) * Matrix.diagonal (fun i ↦ (frob t i).val)

def choose (a : Coordinate n) : Diag n
  | .inr (i,true) => a i
  | _ => 1

theorem section_eq (a : Coordinate n) : component (choose a) = a := by
  ext i
  simp [component,choose]

theorem norm_poly (t : Diag n) :
    (square t).charpoly = standardPolynomial (component t) := by
  rw [square, Matrix.diagonal_mul_diagonal, BUFM.LocalBasis.diagonal_poly,
    Fintype.prod_sum_type, Fintype.prod_prod_type,standardPolynomial]
  congr 1
  · simp only [frob, reflect, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.prod_bool]
    simp [frob, reflect, component, reciprocalFactor, _root_.mul_inv_rev]

end Twisted
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- DerivedTameArithmetic
section





/-! # Removing the tame exact sequence from the arithmetic inputs -/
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


structure DensityArithmetic.{a} : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], IntegralLevels.ConjugacyDensity F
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

theorem deriveTame : PlaceRing.DirectArtin.AlgebraicUnits.FiniteTameTheorem.{u} := by
  intro ℓ _ R _ _ _ _ _ _ _ _
  apply TameTower.tame_sequence
  intro τ q n hτ hn hc x hx
  exact Crystalline.Rational.Logarithm.LocalCrystal.local_power_on_roots
    (p:=ℓ) hτ hn hc hx

theorem DensityArithmetic.expand (h : DensityArithmetic.{u}) : PerPlaceArithmetic.{u} :=
  { h with
    split := fun F _ _ ↦ (h.split F).exact
    tame := deriveTame }

end Published
end BUFM.PositiveBG
end

#print axioms BUFM.PositiveBG.Published.deriveTame

end
