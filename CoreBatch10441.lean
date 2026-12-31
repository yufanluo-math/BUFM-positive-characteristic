import CoreBatch10439
import CoreBatch00453
import CoreBatch00480
import CoreBatch10378
import CoreBatch10410
import CoreBatch00300
import CoreBatch10398
import CoreBatch00494
import CoreBatch10364
import CoreBatch00303


-- Positive.ArithmeticWithTheThreeStructuralGroupTheorems
section



/-! # Arithmetic inputs with simultaneous triangularization proved -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ArithmeticStructure.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.GlobalPairings P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.BorelStructure.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.LocalStatements.{a} p
  products : TensorCompletion.TensorStatements.{a}

theorem ArithmeticStructure.fibres {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : ArithmeticStructure P) : ArithmeticFibres P :=
  ⟨E.split,E.tame,E.localGen,E.dual,E.powers,E.borel.complete,E.regular,
    E.series,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.ArithmeticWithThePerfectSemisimpleQuotient
section



/-! # Arithmetic inputs with the perfect quotient by the radical -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ArithmeticQuotients.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.GlobalPairings P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.StructuralTheorems.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.LocalStatements.{a} p
  products : TensorCompletion.TensorStatements.{a}

theorem ArithmeticQuotients.structureLaws {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : ArithmeticQuotients P) : ArithmeticStructure P :=
  ⟨E.split,E.tame,E.localGen,E.dual,E.powers,E.borel.borel,E.regular,
    E.series,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.ArithmeticFromTheLocalLiftingFunctor
section



/-! # The classical inputs with the local framed lifting theorem -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ArithmeticLifts.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.GlobalPairings P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.StructuralTheorems.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.LiftingStatements.{a} p
  products : TensorCompletion.TensorStatements.{a}

theorem ArithmeticLifts.quotients {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : ArithmeticLifts P) : ArithmeticQuotients P :=
  ⟨E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,E.regular,
    E.series,E.cohomology,E.normalize,fun p _ ↦ MatrixTheorem.LiftingStatements.matrices (p := p) (E.old p) E.tame,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.ArithmeticWithTheAffineAndFixedResidueLiftingTheorems
section



/-! # Arithmetic inputs using the completed local statement -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ArithmeticArtin.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.GlobalPairings P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.StructuralTheorems.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.LocalLaw.{a} p
  products : TensorCompletion.TensorStatements.{a}

theorem ArithmeticArtin.lifts {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : ArithmeticArtin P) : ArithmeticLifts P :=
  ⟨E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,E.regular,
    E.series,E.cohomology,E.normalize,
    fun p _ ↦ MatrixTheorem.FixedResidue.lifting (E.old p),E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.ArithmeticWithRepresentingAlgebrasForBothLocalTheorems
section



/-! # The arithmetic inputs via the two local moduli problems -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ArithmeticModuli.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.GlobalPairings P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.StructuralTheorems.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.LocalLaw.{a} p
  products : TensorCompletion.TensorStatements.{a}

theorem ArithmeticModuli.artin {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : ArithmeticModuli P) : ArithmeticArtin P :=
  ⟨E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,E.regular,
    E.series,E.cohomology,E.normalize,
    E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.ArithmeticWithOnlyInfinitudeOfPrimesForFiniteExtensions
section



/-! # Arithmetic inputs with infinitude for finite Galois extensions -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ArithmeticFrobenii.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], IntegralLevels.InfiniteFrobenius F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.GlobalPairings P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.StructuralTheorems.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.LocalLaw.{a} p
  products : TensorCompletion.TensorStatements.{a}

theorem ArithmeticFrobenii.moduli {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : ArithmeticFrobenii P) : ArithmeticModuli P :=
  ⟨fun F _ _ ↦ (E.split F).quotients,E.tame,E.localGen,E.dual,E.powers,E.borel,E.regular,
    E.series,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.ArithmeticWithOneTameExactSequenceOverEachLocalField
section



/-! # One tame exact sequence for each local field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ArithmeticTameSequence.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], IntegralLevels.InfiniteFrobenius F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.FiniteTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.GlobalPairings P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.StructuralTheorems.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.LocalLaw.{a} p
  products : TensorCompletion.TensorStatements.{a}

theorem ArithmeticTameSequence.frobenii {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : ArithmeticTameSequence P) : ArithmeticFrobenii P :=
  ⟨E.split,E.tame.localTame,E.localGen,E.dual,E.powers,E.borel,E.regular,
    E.series,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.GlobalDualityWithOneTraceOnAllRoots
section



/-! # Global duality with the divisible trace module -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

namespace PlaceRing.DirectArtin
open Primes Primes.Catalogue
variable {P : LocalSymbols.{u}} {K : Type u} [Field K] [NumberField K]

open Sites Completions
structure AllPairings (P : LocalSymbols.{u}) (K : Type u) [Field K] [NumberField K] : Prop where
  finite : ∀ (p : ℕ) [Fact p.Prime], CompletedEuler K p
  global : ∀ (p : ℕ) [Fact p.Prime], ArchEuler K p
  three : RealBase K → ∀ (p : ℕ) [Fact p.Prime], RealLocalization K p
  exactness : ∃ I : P.ClassTraces K, RealBase K →
    ∀ (p : ℕ) [Fact p.Prime], FinalArrow.ExactAtTwo I.finite.withReal.assembled.invariants p
  cups : RealBase K → ∀ (p : ℕ) [Fact p.Prime], CompactSecond.Infinite.Full K p

theorem AllPairings.finiteLevels (H : AllPairings P K) : GlobalPairings P K :=
  ⟨H.finite,H.global,H.three,H.exactness,fun h p _ ↦ (H.cups h p).finite⟩

end PlaceRing.DirectArtin
end BUFM.PositiveBG

end
end


-- Positive.ArithmeticWithOneCompactTraceForAllFiniteModules
section



/-! # Arithmetic with the full Poitou--Tate trace at every exponent -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ArithmeticDivisible.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], IntegralLevels.InfiniteFrobenius F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.FiniteTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.AllPairings P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.StructuralTheorems.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.LocalLaw.{a} p
  products : TensorCompletion.TensorStatements.{a}

theorem ArithmeticDivisible.tameSequence {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : ArithmeticDivisible P) : ArithmeticTameSequence P :=
  ⟨E.split,E.tame,E.localGen,fun K _ _ ↦ (E.dual K).finiteLevels,E.powers,E.borel,E.regular,
    E.series,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.ArithmeticWithASingleLocalRingForEachTameType
section



/-! # A single representing ring for each tame type -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ArithmeticRepresented.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], IntegralLevels.InfiniteFrobenius F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.FiniteTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.AllPairings P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.StructuralTheorems.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.Yoneda.OneRing.{a} p
  products : TensorCompletion.TensorStatements.{a}

theorem ArithmeticRepresented.divisible {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : ArithmeticRepresented P) : ArithmeticDivisible P :=
  ⟨E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,E.regular,
    E.series,E.cohomology,E.normalize,fun p _ ↦ MatrixTheorem.FixedResidue.Yoneda.OneRing.all (E.old p),E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.UnitCharactersUsingTheCommonInverseArtinSymbol
section




/-! # From Galois characters to characters of the local units -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 270000

namespace FixedResidue
open Primes NormSymbol PositiveBG.PlaceRing.DirectArtin
attribute [local instance] local_top

namespace UnitType
variable {A R ι : Type u} [CommRing A] [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R]
    {ψ : ι → LocalGroup R →* Aˣ}
    (hψ : ∀ i, IsLocallyConstant (ψ i)) (C : CompleteSymbol R)

def onAbelian (hψ : ∀ i, IsLocallyConstant (ψ i)) (i : ι) :
    TopologicalAbelianization (LocalGroup R) →* Aˣ :=
  QuotientGroup.lift (commutator (LocalGroup R)).topologicalClosure (ψ i)
    (Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker (ψ i))
      ((hψ i).isClosed_fiber 1))

omit [Fintype ι] [DecidableEq ι] [TopologicalSpace R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] in
theorem onAbelian_lc (i : ι) : IsLocallyConstant (onAbelian hψ i) := by
  intro s
  apply (QuotientGroup.isQuotientMap_mk (commutator (LocalGroup R)).topologicalClosure).isOpen_preimage.mp
  exact hψ i s

def character (C : CompleteSymbol R) (hψ : ∀ i, IsLocallyConstant (ψ i)) (i : ι) : Rˣ →* Aˣ :=
  ((onAbelian hψ i).comp (C.art.comp (unitsInto R)))⁻¹

omit [Fintype ι] [DecidableEq ι] in
theorem smooth (i : ι) : IsLocallyConstant (character C hψ i) :=
  ((onAbelian_lc hψ i).comp_continuous C.units_continuous).inv

end UnitType
end FixedResidue
end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.EveryUnitAndEveryInertiaElementHaveMatchingArtinClasses
section


/-! # Matching local units with classes of inertia in both directions -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 270000

namespace FixedResidue
open Primes NormSymbol PositiveBG.PlaceRing.DirectArtin
attribute [local instance] local_top

namespace UnitType
variable {A R ι : Type u} [CommRing A] [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R]
    {ψ : ι → LocalGroup R →* Aˣ}
    (hψ : ∀ i, IsLocallyConstant (ψ i)) (C : CompleteSymbol R)

omit [Fintype ι] [DecidableEq ι]
variable {x : LocalGroup R} {u : Rˣ}

abbrev Matches (C : CompleteSymbol R) (u : Rˣ) (x : LocalGroup R) :=
  C.art (unitsInto R u) = projection (LocalGroup R) x

theorem inertia_for_unit (u : Rˣ) :
    ∃ x : LocalGroup R, ResiduePower R x 1 ∧ Matches C u x := by
  obtain ⟨x,hx,he⟩ := (C.image (C.art (unitsInto R u))).mp ⟨u,rfl⟩
  exact ⟨x,hx,he.symm⟩

theorem unit_for_inertia (hx : ResiduePower R x 1) : ∃ u : Rˣ, Matches C u x :=
  (C.image _).mpr ⟨x,hx,rfl⟩

theorem value (i : ι) (h : Matches C u x) :
    character C hψ i u = (ψ i x)⁻¹ := by
  change (onAbelian hψ i (C.art (unitsInto R u)))⁻¹ = _
  rw [h]
  rfl

theorem finite (i : ι) (hf : (Set.range (ψ i)).Finite) :
    (Set.range (character C hψ i)).Finite := by
  apply (hf.image Inv.inv).subset
  rintro _ ⟨u,rfl⟩
  obtain ⟨x,_,h⟩ := inertia_for_unit C u
  exact ⟨_,⟨x,rfl⟩,(value hψ C i h).symm⟩

end UnitType
end FixedResidue
end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.ReductionAndDistinctnessOnTheUnitGroupOfTheLocalField
section


/-! # Reduction, triviality and distinctness for the unit characters -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 270000

namespace FixedResidue
open Primes NormSymbol PositiveBG.PlaceRing.DirectArtin
attribute [local instance] local_top

namespace UnitType
variable {A R ι : Type u} [CommRing A] [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R]
    {ψ : ι → LocalGroup R →* Aˣ}
    (hψ : ∀ i, IsLocallyConstant (ψ i)) (C : CompleteSymbol R)

omit [Fintype ι] [DecidableEq ι]
variable {x : LocalGroup R} {u : Rˣ}

theorem residual [IsLocalRing A] (i : ι) (hr : ∀ x, residue A (ψ i x) = 1)
    (u : Rˣ) : residue A (character C hψ i u) = 1 := by
  obtain ⟨x,_,h⟩ := inertia_for_unit C u
  rw [value hψ C i h]
  have e := congrArg (residue A) (ψ i x).val_inv
  rw [map_mul,hr,one_mul,map_one] at e
  exact e

theorem trivial (h : ∀ i x, ResiduePower R x 1 → ψ i x = 1) :
    ∀ i, character C hψ i = 1 := by
  intro i
  apply MonoidHom.ext
  intro u
  obtain ⟨x,hx,h'⟩ := inertia_for_unit C u
  rw [value hψ C i h',h i x hx,inv_one]
  rfl

theorem distinct (h : Distinct (fun x ↦ ResiduePower R x 1) ψ) :
    Function.Injective (character C hψ) := by
  intro i j he
  apply h
  intro x hx
  obtain ⟨u,h'⟩ := unit_for_inertia C hx
  have h₁ := DFunLike.congr_fun he u
  rw [value hψ C i h',value hψ C j h',_root_.inv_inj] at h₁
  exact h₁

end UnitType
end FixedResidue
end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.TheFramedLiftingConditionWrittenUsingUnitsAndArtin
section


/-! # The local lifting problem using the Artin image of a unit -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 270000

namespace FixedResidue
open Primes NormSymbol PositiveBG.PlaceRing.DirectArtin
attribute [local instance] local_top

namespace UnitType
variable {A R ι : Type u} [CommRing A] [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R]
    {ψ : ι → LocalGroup R →* Aˣ}
    (hψ : ∀ i, IsLocallyConstant (ψ i)) (C : CompleteSymbol R)

variable [IsLocalRing A] {X : Yoneda.Source A} {Z Z' : Test A}
    {χ : ι → Rˣ →* Aˣ}

def condition (C : CompleteSymbol R) (χ : ι → Rˣ →* Aˣ) (Z : Test A)
    (t : LocalGroup R →* GL ι Z.R) : Prop :=
  IsLocallyConstant t ∧
  (∀ x, GeneralLinearGroup.map (residue Z.R) (t x) = 1) ∧
    ∀ x, ResiduePower R x 1 → ∀ u, Matches C u x → (t x).val.charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (Z.l ((χ i u)⁻¹).val))

theorem condition_iff (t : LocalGroup R →* GL ι Z.R) :
    condition C (character C hψ) Z t ↔ Framed (fun x ↦ ResiduePower R x 1) ψ Z t := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_,?_⟩
  · intro h x hx
    obtain ⟨u,hu⟩ := unit_for_inertia C hx
    simpa only [value hψ C _ hu,inv_inv] using h x hx u hu
  intro h x hx u hu
  simpa only [value hψ C _ hu,inv_inv] using h x hx

end UnitType
end FixedResidue
end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.TheSameFramedFunctorWithTheTwoCharacterConventions
section


/-! # The two character conventions yield the same represented functor -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 270000

namespace FixedResidue
open Primes NormSymbol PositiveBG.PlaceRing.DirectArtin
attribute [local instance] local_top

namespace UnitType
variable {A R ι : Type u} [CommRing A] [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R]
    {ψ : ι → LocalGroup R →* Aˣ}
    (hψ : ∀ i, IsLocallyConstant (ψ i)) (C : CompleteSymbol R)

variable [IsLocalRing A] {X : Yoneda.Source A} {Z Z' : Test A}
    {χ : ι → Rˣ →* Aˣ}

def Presented (C : CompleteSymbol R) (χ : ι → Rˣ →* Aˣ) (X : Yoneda.Source A) : Prop :=
  ∃ e : ∀ Z : Test A, Maps X.l Z ≃ {t // condition C χ Z t},
    ∀ (Z Z' : Test A) (w : Z.R →+* Z'.R) (hw : w.comp Z.l = Z'.l)
      (hl : IsLocalHom w) (v : Maps X.l Z),
      (e Z' (post w hw hl v)).val =
        (GeneralLinearGroup.map w).comp (e Z v).val

theorem presented (h : Presented C (character C hψ) X) :
    Natural X.l (fun x ↦ ResiduePower R x 1) ψ := by
  obtain ⟨e,he⟩ := h
  exact ⟨fun Z ↦ (e Z).trans (Equiv.subtypeEquivRight (condition_iff hψ C)),he⟩

end UnitType
end FixedResidue
end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.TheTameLiftingTheoremForFiniteOrderCharactersOfTheUnits
section


/-! # The tame lifting theorem with finite order unit characters -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 270000

namespace FixedResidue
open Primes NormSymbol PositiveBG.PlaceRing.DirectArtin
attribute [local instance] local_top

namespace UnitType
variable {A R ι : Type u} [CommRing A] [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R]
    {ψ : ι → LocalGroup R →* Aˣ}
    (hψ : ∀ i, IsLocallyConstant (ψ i)) (C : CompleteSymbol R)

/-- Thorne 2012, Proposition 3.16, with the Galois action on the
trivial residual representation framed and all characters on units. -/
def Theorem (P : LocalSymbols.{u}) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {A ι : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
    [CharP (ResidueField A) p] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    [TopologicalSpace V.D] [CompactSpace V.D] [T2Space V.D] [IsTopologicalRing V.D]
    {a : A} {q : ℕ},
    PadicIntegers p A → PadicIntegers ℓ V.D → ℓ ≠ p →
    Irreducible a → IsPrimePow q → q ≡ 1 [MOD p] → Nat.card (ResidueField V.D) = q →
    ∀ (χ : ι → V.Dˣ →* Aˣ),
    (∀ i, IsLocallyConstant (χ i) ∧ (∀ u, residue A (χ i u) = 1) ∧ (Set.range (χ i)).Finite) →
    ((∀ i, χ i = 1) ∨ Function.Injective χ) →
      ∃ X : Yoneda.Source A, Presented (P.localMap V.D) χ X ∧
        Whole X.R (X.l a) (Fintype.card ι ^ 2) ∧
        ((∀ i, χ i = 1) → UniqueLift X.R (X.l a)) ∧
        (Function.Injective χ → IrreducibleSpectrum X.R)

end UnitType
end FixedResidue
end BUFM.TameGeometry.MatrixTheorem

end
end
