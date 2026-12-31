import Positive.TheRealHypothesisInCompactGlobalDuality
import CoreBatch10421
import CoreBatch10374
import CoreBatch10404
import CoreBatch00349
import CoreBatch10278
import CoreBatch00402
import CoreBatch00480
import CoreBatch00474


-- Positive.ArithmeticWithBothNormalizedEulerFormulas
section



/-! # Classical sources with the two normalized Euler characteristics -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure EulerSources.{a} (P : PlaceRing.DirectArtin.Family.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.NormalizedDuality P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : NormalAscent.{a} ∧ Fibres.RegularMaps.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem EulerSources.components {P : PlaceRing.DirectArtin.Family.{u}}
    (E : EulerSources P) : ComponentSources P :=
  ⟨E.split,E.tame,E.localGen,fun K _ _ ↦ (E.dual K).shifted,E.powers,E.borel,E.regular,
    E.series,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.TheClassicalTheoremsAtTheCompletions
section



/-! # The local Euler input needs no choice of prolongation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

namespace PlaceRing.DirectArtin
open Primes Primes.Catalogue
variable {P : Family.{u}} {K : Type u} [Field K] [NumberField K]

open Sites Completions
structure CompletedDuality (P : Family.{u}) (K : Type u) [Field K] [NumberField K] : Prop where
  finite : ∀ (p : ℕ) [Fact p.Prime], CompletedEuler K p
  global : ∀ (p : ℕ) [Fact p.Prime], ArchEuler K p
  three : RealBase K → ∀ (p : ℕ) [Fact p.Prime], RealLocalization K p
  exactness : ∃ I : LocalTraces P K, RealBase K →
    ∀ (p : ℕ) [Fact p.Prime], RightEnd I.invariants p
  cups : RealBase K → ∀ (p : ℕ) [Fact p.Prime], CompactSecond.Shifted K p

theorem CompletedDuality.normalized (H : CompletedDuality P K) : NormalizedDuality P K :=
  ⟨fun p _ ↦ (H.finite p).nonarch,H.global,H.three,H.exactness,H.cups⟩

end PlaceRing.DirectArtin
end BUFM.PositiveBG

end
end


-- Positive.ArithmeticWithEulerOnTheAbsoluteLocalGroups
section



/-! # Local Euler formula at a completion before choosing a prolongation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure CompletionSources.{a} (P : PlaceRing.DirectArtin.Family.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.CompletedDuality P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : NormalAscent.{a} ∧ Fibres.RegularMaps.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem CompletionSources.euler {P : PlaceRing.DirectArtin.Family.{u}}
    (E : CompletionSources P) : EulerSources P :=
  ⟨E.split,E.tame,E.localGen,fun K _ _ ↦ (E.dual K).normalized,E.powers,E.borel,E.regular,
    E.series,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.CompactDualityWithTheLocalBrauerGroups
section



/-! # Exactness at the sum of the intrinsic local Brauer invariants -/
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
structure BrauerDuality (P : LocalSymbols.{u}) (K : Type u) [Field K] [NumberField K] : Prop where
  finite : ∀ (p : ℕ) [Fact p.Prime], CompletedEuler K p
  global : ∀ (p : ℕ) [Fact p.Prime], ArchEuler K p
  three : RealBase K → ∀ (p : ℕ) [Fact p.Prime], RealLocalization K p
  exactness : ∃ I : P.Traces K, RealBase K →
    ∀ (p : ℕ) [Fact p.Prime], RightEnd I.assembled.invariants p
  cups : RealBase K → ∀ (p : ℕ) [Fact p.Prime], CompactSecond.Shifted K p

theorem BrauerDuality.completed (H : BrauerDuality P K) : CompletedDuality P.family K := by
  obtain ⟨I,hI⟩ := H.exactness
  exact ⟨H.finite,H.global,H.three,⟨I.assembled,hI⟩,H.cups⟩

end PlaceRing.DirectArtin
end BUFM.PositiveBG

end
end


-- Positive.ArithmeticFromIntrinsicBrauerInvariants
section



/-! # Local invariant maps attached to completions -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure BrauerSources.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.BrauerDuality P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : NormalAscent.{a} ∧ Fibres.RegularMaps.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem BrauerSources.completion {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : BrauerSources P) : CompletionSources P.family :=
  ⟨E.split,E.tame,E.localGen,fun K _ _ ↦ (E.dual K).completed,E.powers,E.borel,E.regular,
    E.series,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.DualityWithTheIntrinsicRealInvariant
section



/-! # The final invariant sum with its intrinsic summands at infinity -/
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
structure RealDuality (P : LocalSymbols.{u}) (K : Type u) [Field K] [NumberField K] : Prop where
  finite : ∀ (p : ℕ) [Fact p.Prime], CompletedEuler K p
  global : ∀ (p : ℕ) [Fact p.Prime], ArchEuler K p
  three : RealBase K → ∀ (p : ℕ) [Fact p.Prime], RealLocalization K p
  exactness : ∃ I : P.FiniteTraces K, RealBase K →
    ∀ (p : ℕ) [Fact p.Prime], RightEnd I.withReal.assembled.invariants p
  cups : RealBase K → ∀ (p : ℕ) [Fact p.Prime], CompactSecond.Shifted K p

theorem RealDuality.brauer (H : RealDuality P K) : BrauerDuality P K := by
  obtain ⟨I,hI⟩ := H.exactness
  exact ⟨H.finite,H.global,H.three,⟨I.withReal,hI⟩,H.cups⟩

end PlaceRing.DirectArtin
end BUFM.PositiveBG

end
end


-- Positive.ArithmeticWithTheIntrinsicRealInvariant
section



/-! # Classical sources using the computed real invariants -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure RealSources.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.RealDuality P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : NormalAscent.{a} ∧ Fibres.RegularMaps.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem RealSources.brauer {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : RealSources P) : BrauerSources P :=
  ⟨E.split,E.tame,E.localGen,fun K _ _ ↦ (E.dual K).brauer,E.powers,E.borel,E.regular,
    E.series,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.LocalAndGlobalClassFormationConventions
section



/-! # One system of intrinsic invariants with arithmetic reciprocity -/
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
structure PairingDuality (P : LocalSymbols.{u}) (K : Type u) [Field K] [NumberField K] : Prop where
  finite : ∀ (p : ℕ) [Fact p.Prime], CompletedEuler K p
  global : ∀ (p : ℕ) [Fact p.Prime], ArchEuler K p
  three : RealBase K → ∀ (p : ℕ) [Fact p.Prime], RealLocalization K p
  exactness : ∃ I : P.ClassTraces K, RealBase K →
    ∀ (p : ℕ) [Fact p.Prime], RightEnd I.finite.withReal.assembled.invariants p
  cups : RealBase K → ∀ (p : ℕ) [Fact p.Prime], CompactSecond.Shifted K p

theorem PairingDuality.real (H : PairingDuality P K) : RealDuality P K := by
  obtain ⟨I,hI⟩ := H.exactness
  exact ⟨H.finite,H.global,H.three,⟨I.finite,hI⟩,H.cups⟩

end PlaceRing.DirectArtin
end BUFM.PositiveBG

end
end


-- Positive.ArithmeticFromTheClassFormationPairing
section



/-! # Classical inputs with Milne's integral connecting character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure PairingSources.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.PairingDuality P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : NormalAscent.{a} ∧ Fibres.RegularMaps.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem PairingSources.real {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : PairingSources P) : RealSources P :=
  ⟨E.split,E.tame,E.localGen,fun K _ _ ↦ (E.dual K).real,E.powers,E.borel,E.regular,
    E.series,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.ArithmeticWithLocalInertialCharacters
section



/-! # Arithmetic and geometry with actual residue characters at auxiliary places -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure InertialSources.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.PairingDuality P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : NormalAscent.{a} ∧ Fibres.RegularMaps.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.CharacterStatements.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem InertialSources.pairing {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : InertialSources P) : PairingSources P :=
  ⟨E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,E.regular,
    E.series,E.cohomology,E.normalize,fun p _ ↦ MatrixTheorem.CharacterStatements.matrix (E.old p),E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.ArithmeticOverRingsOfIntegersAtTheTamePlaces
section




/-! # Arithmetic and geometry over the prescribed local fields -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure LocalFieldSources.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.PairingDuality P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : NormalAscent.{a} ∧ Fibres.RegularMaps.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.LocalStatements.{a} p
  products : TensorCompletion.TensorStatements.{a}

theorem LocalFieldSources.inertial {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : LocalFieldSources P) : InertialSources P :=
  ⟨E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,E.regular,E.series,E.cohomology,
    E.normalize,fun p _ ↦ MatrixTheorem.LocalStatements.characters (E.old p),E.products.products⟩

end BUFM.PositiveBG

end
end


-- Positive.ArithmeticWithIrreducibleAlgebraicGroupInputs
section



/-! # Arithmetic with irreducible linear algebraic groups -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure GeometricBorelSources.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.PairingDuality P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.GeometricLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : NormalAscent.{a} ∧ Fibres.RegularMaps.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.LocalStatements.{a} p
  products : TensorCompletion.TensorStatements.{a}

theorem GeometricBorelSources.fields {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : GeometricBorelSources P) : LocalFieldSources P :=
  ⟨E.split,E.tame,E.localGen,E.dual,E.powers,E.borel.laws,E.regular,E.series,E.cohomology,
    E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.ArithmeticWithExtDefinedLocalCohomology
section



/-! # Local cohomology defined by the colimit of Ext -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ExtSupportSources.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.PairingDuality P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.GeometricLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : NormalAscent.{a} ∧ Fibres.RegularMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.LocalStatements.{a} p
  products : TensorCompletion.TensorStatements.{a}

theorem ExtSupportSources.geometric {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : ExtSupportSources P) : GeometricBorelSources P :=
  ⟨E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,E.regular,E.series,
    E.cohomology.localGroups,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.DualityWithTheActualFinalPoitouTateArrow
section



/-! # Arithmetic duality with the entire last pairing of Poitou–Tate -/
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
structure GlobalPairings (P : LocalSymbols.{u}) (K : Type u) [Field K] [NumberField K] : Prop where
  finite : ∀ (p : ℕ) [Fact p.Prime], CompletedEuler K p
  global : ∀ (p : ℕ) [Fact p.Prime], ArchEuler K p
  three : RealBase K → ∀ (p : ℕ) [Fact p.Prime], RealLocalization K p
  exactness : ∃ I : P.ClassTraces K, RealBase K →
    ∀ (p : ℕ) [Fact p.Prime], FinalArrow.ExactAtTwo I.finite.withReal.assembled.invariants p
  cups : RealBase K → ∀ (p : ℕ) [Fact p.Prime], CompactSecond.Shifted K p

theorem GlobalPairings.scalar (H : GlobalPairings P K) : PairingDuality P K := by
  obtain ⟨I,hI⟩ := H.exactness
  exact ⟨H.finite,H.global,H.three,⟨I,fun h p _ ↦ (hI h p).right⟩,H.cups⟩

end PlaceRing.DirectArtin
end BUFM.PositiveBG

end
end


-- Positive.ArithmeticWithTheFullLastArrowInPoitouTate
section



/-! # Arithmetic inputs with the full final map for roots of unity -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ArithmeticPairings.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.GlobalPairings P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.GeometricLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : NormalAscent.{a} ∧ Fibres.RegularMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.LocalStatements.{a} p
  products : TensorCompletion.TensorStatements.{a}

theorem ArithmeticPairings.support {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : ArithmeticPairings P) : ExtSupportSources P :=
  ⟨E.split,E.tame,E.localGen,fun K _ _ ↦ (E.dual K).scalar,E.powers,E.borel,E.regular,
    E.series,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.ArithmeticWithClassicalRegularHomomorphisms
section



/-! # Classical inputs on the ordinary geometric fibres -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ArithmeticFibres.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.GlobalPairings P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.GeometricLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.LocalStatements.{a} p
  products : TensorCompletion.TensorStatements.{a}

theorem ArithmeticFibres.pairings {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : ArithmeticFibres P) : ArithmeticPairings P :=
  ⟨E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,E.regular,
    E.series.apply,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end
