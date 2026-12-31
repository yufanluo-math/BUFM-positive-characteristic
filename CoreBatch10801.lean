import CoreBatch10465
import Packed743.B0060
import CoreBatch10758


-- EnlargedSemistable
section



/-! # Enlarging the coefficients on a semistable period module -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
open Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open scoped TensorProduct
open Periods.Weil.Splitting.Spectral.CharacterPeriods


namespace Logarithm
open Polynomial
variable {B : Model p} (D : Logarithm B) {F : Type u} [Field F]

open Filter Topology BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Constants
open scoped Polynomial

open BUFM.Periods.Weil
namespace Change
open OverUnramified

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {z : Frobenius K} {e₀ : Primes.below z.v = p}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁} {g : LocalWeil.group z}

variable {D} {n : ℕ} {s : decomp z.w →* Matrix (Fin n) (Fin n) F}


open BUFM.Periods.LocalComparison.Descent
set_option maxHeartbeats 6750000


open BUFM.Jacquet RationalDescent RationalDescent.CoordinateComparison
open Periods.Weil.Splitting.Spectral.Unprojected ComparisonMaps
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed


open ModuleComparison BUFM.Isobaric
open scoped TensorProduct
namespace AttachedParameter
variable [Algebra ℚ_[p] F] {ρ : LocalWeil.group z →* Matrix (Fin n) (Fin n) F}
namespace PeriodModule
variable {L : PeriodModule D z e₀ s}
open Periods.Weil.RationalDescent.CompareActions
open LocalWeil
variable (L : PeriodModule D z e₀ s)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000

open GroundChange
variable (M : IntermediateField ℚ_[p] F) [FiniteDimensional ℚ_[p] M]
    [Algebra L.E M] [IsScalarTower ℚ_[p] L.E M] [IsScalarTower L.E M F]
    {J : Type u} [Fintype J] [DecidableEq J] (b : Basis J L.E M)

def representation : decomp z.w →* Matrix (Fin n) (Fin n) M :=
  (algebraMap L.E M).mapMatrix.toMonoidHom.comp L.t

theorem realization :
    M.val.toRingHom.mapMatrix.toMonoidHom.comp (L.representation M) = s := by
  refine Eq.trans ?_ L.realizes
  ext g i j
  change algebraMap M F (algebraMap L.E M (L.t g i j)) = algebraMap L.E F (L.t g i j)
  exact (IsScalarTower.algebraMap_apply L.E M F _).symm

theorem changed_matrix (g : decomp z.w) (x : J → L.V) :
    letI := L.j.toAlgebra
    operate (σ D z e₀ g)
        (matrixOp ℚ_[p] (BUFM.Isobaric.reorder Equiv.ulift.{u}.symm (L.representation M)) g)
        (value (GroundChange.comparison b L.e) x) =
      value (GroundChange.comparison b L.e) (fun i ↦ L.move g (x i)) := by
  letI := L.j.toAlgebra
  exact GroundChange.move b L.e _ _ _
    (split_matrix b L.reindexed _ (fun _ _ _ ↦ rfl) g) _ (L.galois g) x

def expanded : PeriodModule D z e₀ s where
  E := M
  K₀ := L.K₀
  j := L.j
  V := J → L.V
  t := L.representation M
  realizes := L.realization M
  e := by
    letI := L.j.toAlgebra
    exact GroundChange.comparison b L.e
  act := GroundChange.action b L.act
  move g x i := L.move g (x i)
  φ x i := L.φ (x i)
  coefficients := by
    letI := L.j.toAlgebra
    exact GroundChange.coefficients b L.e _ L.coefficients
  openKernel := by
    filter_upwards [L.openKernel] with g hg
    intro x
    exact funext fun i ↦ hg (x i)
  galois := L.changed_matrix M b
  frob := by
    letI := L.j.toAlgebra
    exact GroundChange.move b L.e _ _ _ (fun _ _ ↦ rfl) _ L.frob

end PeriodModule
end AttachedParameter
end Change
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- SemistableColumn
section



/-! # A common column for both semilinear operators -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
open Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open scoped TensorProduct
open Periods.Weil.Splitting.Spectral.CharacterPeriods


namespace Logarithm
open Polynomial
variable {B : Model p} (D : Logarithm B) {F : Type u} [Field F]

open Filter Topology BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Constants
open scoped Polynomial

open BUFM.Periods.Weil
namespace Change
open OverUnramified

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {z : Frobenius K} {e₀ : Primes.below z.v = p}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁} {g : LocalWeil.group z}

variable {D} {n : ℕ} {s : decomp z.w →* Matrix (Fin n) (Fin n) F}


open BUFM.Periods.LocalComparison.Descent
set_option maxHeartbeats 6750000


open BUFM.Jacquet RationalDescent RationalDescent.CoordinateComparison
open Periods.Weil.Splitting.Spectral.Unprojected ComparisonMaps
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed


open ModuleComparison BUFM.Isobaric
open scoped TensorProduct
namespace AttachedParameter
variable [Algebra ℚ_[p] F] {ρ : LocalWeil.group z →* Matrix (Fin n) (Fin n) F}
namespace PeriodModule
variable {L : PeriodModule D z e₀ s}
open Periods.Weil.RationalDescent.CompareActions
open LocalWeil
variable (L : PeriodModule D z e₀ s)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000

open GroundChange
variable (M : IntermediateField ℚ_[p] F) [FiniteDimensional ℚ_[p] M]
    [Algebra L.E M] [IsScalarTower ℚ_[p] L.E M] [IsScalarTower L.E M F]
    {J : Type u} [Fintype J] [DecidableEq J] (b : Basis J L.E M)

theorem scalar_laws : GroundChange.Pointed L.act := by
  letI := L.j.toAlgebra
  exact GroundChange.pointed L.e _ L.coefficients

def componentEquiv (j : J) : L.Part ≃ₗ[F] (L.expanded M b).Part :=
  GroundChange.identify (K:=L.K₀) (F:=F) b L.scalar_laws j
    (L.dimension.trans (L.expanded M b).dimension.symm)

theorem read_column (j : J) (x : L.V) :
    L.componentEquiv M b j (Component.read F L.act x) =
    Component.read F (L.expanded M b).act (Pi.single j x) :=
  GroundChange.mapColumn_read b L.scalar_laws j x

theorem column_move (j : J) (g : decomp z.w) :
    Function.Semiconj (Pi.single j) (L.move g) ((L.expanded M b).move g) := by
  letI := L.j.toAlgebra
  have h0 := zero_preserved L.e _ _ _ (L.galois g)
  intro x
  change Pi.single j (L.move g x) = fun i ↦ L.move g ((Pi.single j x : J → L.V) i)
  funext i
  by_cases h : i = j
  · subst i
    simp
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,h0]

theorem column_frob (j : J) :
    Function.Semiconj (Pi.single j) L.φ (L.expanded M b).φ := by
  letI := L.j.toAlgebra
  have h0 := zero_preserved L.e _ _ _ L.frob
  intro x
  change Pi.single j (L.φ x) = fun i ↦ L.φ ((Pi.single j x : J → L.V) i)
  funext i
  by_cases h : i = j
  · subst i
    simp
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,h0]

theorem column_geo (j : J) :
    Function.Semiconj (Pi.single j) L.geo (L.expanded M b).geo := by
  intro x
  rw [geo,geo,Function.comp_apply,Function.comp_apply,L.column_move M b j,
    (L.column_frob M b j).iterate_right]

end PeriodModule
end AttachedParameter
end Change
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- EnlargedTraces
section


/-! # Operator traces survive enlargement of the coefficient field -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
open Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open scoped TensorProduct
open Periods.Weil.Splitting.Spectral.CharacterPeriods


namespace Logarithm
open Polynomial
variable {B : Model p} (D : Logarithm B) {F : Type u} [Field F]

open Filter Topology BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Constants
open scoped Polynomial

open BUFM.Periods.Weil
namespace Change
open OverUnramified

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {z : Frobenius K} {e₀ : Primes.below z.v = p}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁} {g : LocalWeil.group z}

variable {D} {n : ℕ} {s : decomp z.w →* Matrix (Fin n) (Fin n) F}


open BUFM.Periods.LocalComparison.Descent
set_option maxHeartbeats 6750000


open BUFM.Jacquet RationalDescent RationalDescent.CoordinateComparison
open Periods.Weil.Splitting.Spectral.Unprojected ComparisonMaps
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed


open ModuleComparison BUFM.Isobaric
open scoped TensorProduct
namespace AttachedParameter
variable [Algebra ℚ_[p] F] {ρ : LocalWeil.group z →* Matrix (Fin n) (Fin n) F}
namespace PeriodModule
variable {L : PeriodModule D z e₀ s}
open Periods.Weil.RationalDescent.CompareActions
open LocalWeil
variable (L : PeriodModule D z e₀ s)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000

open GroundChange
variable (M : IntermediateField ℚ_[p] F) [FiniteDimensional ℚ_[p] M]
    [Algebra L.E M] [IsScalarTower ℚ_[p] L.E M] [IsScalarTower L.E M F]
    {J : Type u} [Fintype J] [DecidableEq J] (b : Basis J L.E M)

theorem pull_implements (j : J) (i : Primes.inertia z.w) (m : ℕ)
    (A : End F (L.expanded M b).Part) (hA : (L.expanded M b).implements i m A) :
    L.implements i m ((L.componentEquiv M b j).symm.conj A) := by
  intro x
  let f := L.componentEquiv M b j
  change f.symm (A (f (Component.read F L.act x))) = _
  apply f.symm_apply_eq.mpr
  dsimp only [f]
  rw [L.read_column M b j,hA,L.read_column M b j,L.column_move M b j,
    (L.column_geo M b j).iterate_right]

variable {τ : group z →* Matrix (Fin n) (Fin n) F}

theorem expanded_traces (j : J) (h : L.periodTraces τ) :
    (L.expanded M b).periodTraces τ := by
  intro i m hm hn A hA
  rw [← LinearMap.trace_conj' A (L.componentEquiv M b j).symm]
  exact h i m hm hn _ (L.pull_implements M b j i m A hA)

theorem enlarge_traces (U : IntermediateField ℚ_[p] F) [FiniteDimensional ℚ_[p] U]
    (h : L.periodTraces τ) :
    ∃ L' : PeriodModule D z e₀ s, U ≤ L'.E ∧ L'.periodTraces τ := by
  let N := L.E ⊔ U
  have hN : L.E ≤ N := le_sup_left
  letI : Algebra L.E N := (IntermediateField.inclusion hN).toAlgebra
  letI : IsScalarTower ℚ_[p] L.E N := IsScalarTower.of_algebraMap_eq fun x ↦
    ((IntermediateField.inclusion hN).commutes x).symm
  letI : IsScalarTower L.E N F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : FiniteDimensional ℚ_[p] N := IntermediateField.finiteDimensional_sup _ _
  letI : FiniteDimensional L.E N := Module.Finite.of_restrictScalars_finite ℚ_[p] L.E N
  let B₁ := Module.Free.chooseBasis L.E N
  let j := Classical.arbitrary (Module.Free.ChooseBasisIndex L.E N)
  exact ⟨L.expanded N B₁,show U ≤ N from le_sup_right,L.expanded_traces N B₁ j h⟩

end PeriodModule
end AttachedParameter
end Change
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- UnframedWeil
section


/-! # Local compatibility on the underlying semisimplified Weil representation -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
open Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open scoped TensorProduct
open Periods.Weil.Splitting.Spectral.CharacterPeriods


namespace Logarithm
open Polynomial
variable {B : Model p} (D : Logarithm B) {F : Type u} [Field F]

open Filter Topology BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Constants
open scoped Polynomial

open BUFM.Periods.Weil
namespace Change
open OverUnramified

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {z : Frobenius K} {e₀ : Primes.below z.v = p}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁} {g : LocalWeil.group z}

variable {D} {n : ℕ} {s : decomp z.w →* Matrix (Fin n) (Fin n) F}


open BUFM.Periods.LocalComparison.Descent
set_option maxHeartbeats 6750000


open BUFM.Jacquet RationalDescent RationalDescent.CoordinateComparison
open Periods.Weil.Splitting.Spectral.Unprojected ComparisonMaps
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed


open ModuleComparison BUFM.Isobaric
open scoped TensorProduct
namespace AttachedParameter
variable [Algebra ℚ_[p] F] {ρ : LocalWeil.group z →* Matrix (Fin n) (Fin n) F}
namespace PeriodModule
variable {L : PeriodModule D z e₀ s}
open Periods.Weil.RationalDescent.CompareActions
open LocalWeil
variable (L : PeriodModule D z e₀ s)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000

open BUFM.Isobaric.WeilFactors
variable {L}
def WeilOperators.object (W : L.WeilOperators) : Object (group z) F where
  space := L.Part
  act := W.projected

theorem WeilOperators.trace_compatibility (W : L.WeilOperators)
    {τ : group z →* Matrix (Fin n) (Fin n) F}
    (h : Same W.object (ofMatrix τ)) (w : group z) :
    LinearMap.trace F L.Part (W.projected w) = (τ w).trace :=
  (h.character w).trans (BUFM.Isobaric.endTrace τ w)

theorem WeilOperators.comparison (W : L.WeilOperators)
    {τ : group z →* Matrix (Fin n) (Fin n) F}
    (h : Same W.object (ofMatrix τ)) : L.periodTraces τ := by
  apply W.traces_iff.mpr
  intro i j _ _
  exact W.trace_compatibility h _

end PeriodModule
end AttachedParameter
end Change
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational

end
end
