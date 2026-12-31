import CoreBatch10750
import CoreBatch10441


-- Extended755.E296
section



/-! # Local normalization for each framed tame lifting problem -/
set_option autoImplicit false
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

/-- A separate symbol is allowed for every framed tame lifting problem. -/
def Separate (p : ℕ) [Fact p.Prime] : Prop :=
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
      WithLocalMap V.D fun C ↦
      ∃ X : Yoneda.Source A, Presented C χ X ∧
        Whole X.R (X.l a) (Fintype.card ι ^ 2) ∧
        ((∀ i, χ i = 1) → UniqueLift X.R (X.l a)) ∧
        (Function.Injective χ → IrreducibleSpectrum X.R)

theorem Separate.fixed {p : ℕ} [Fact p.Prime] (h : Separate.{u} p)
    {P : LocalSymbols.{u}} (N : P.FiniteNorm) : Theorem P p := by
  intro A ι _ _ _ _ _ _ _ _ _ _ ℓ _ V _ _ _ _ _ a q hp hℓ hne ha hq hm hr χ hc hd
  exact (h hp hℓ hne ha hq hm hr χ hc hd).atSystem N
end UnitType
end FixedResidue
end BUFM.TameGeometry.MatrixTheorem

end
end


-- Extended755.E307
section


/-! # Independent local witnesses for separate comparisons -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols

/-- The witnesses are local to this assertion. They need not be
normalized jointly with those used for a different assertion. -/
def WithSeparateMaps (C : LocalSymbols.{u} → Prop) : Prop :=
  ∃ P : LocalSymbols.{u}, P.SingleField ∧ C P

theorem WithSeparateMaps.iff {C : LocalSymbols.{u} → Prop}
    {P : LocalSymbols.{u}} (N : P.FiniteNorm) : WithSeparateMaps C ↔ C P := by
  refine ⟨?_,fun c ↦ ⟨P,LocalSymbols.singleField_iff.mpr N,c⟩⟩
  rintro ⟨Q,M,c⟩
  rw [N.unique M.norm]
  exact c
end BUFM.PositiveBG.PlaceRing.DirectArtin
end
end
