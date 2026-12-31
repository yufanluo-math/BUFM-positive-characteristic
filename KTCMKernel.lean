import KTCMCharacter
import CoreBatch18123
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

open BUFM.Jacquet.Transpose.Regular
variable {L : Type u} [Field L] [NumberField L]

namespace ImaginaryField
variable (B : ImaginaryField L)

open LocalBase
variable (d : FiniteReciprocity.{u})

theorem local_zero {v : Place B.realField} {w : Place L} (h : Reduction.below B.realField w = v)
    (x : Locals v) : B.symbol d v x = 0 ↔ x ∈ (localNorm h).range := by
  rw [symbol,read_zero,← local_kernel d.every B.view (restrict_locally B.view) (Step.kernel B.view) h]
  rfl

theorem norm_symbol (v : Place B.realField) (z : Lˣ) :
    B.symbol d v (localization v (nr B.realField L z)) = 0 := by
  have hp : normFinite B.realField (diagonal L z) =
      diagonal B.realField (nr B.realField L z) := congrArg Prod.fst (norm_principal z)
  rw [B.local_zero d (below_top L v),← Fundamental.local_principal,← hp]
  exact norm_local_part _ _

theorem global_zero (x : B.realFieldˣ) :
    (∃ z : Lˣ, nr B.realField L z = x) ↔
      (∀ v : Place B.realField, B.symbol d v (localization v x) = 0) ∧
      ∀ σ : B.realField →+* ℝ, B.sign σ x = 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨fun v ↦ B.norm_symbol d v z,fun σ ↦ (B.sign_zero σ _).mpr (B.norm_positive σ z)⟩
  rintro ⟨hf,hr⟩
  have hp : (finrank B.realField L).Prime := by rw [B.degree]; exact Nat.prime_two
  apply hasse_prime d.every B.view hp
  · intro i
    change 0 < (i.val.val x.val).re
    rw [← emb_eq,Complex.ofReal_re]
    exact (B.sign_zero _ _).mp (hr _)
  exact fun v ↦ (read_zero B.comparison _).mp (hf v)

#print axioms global_zero
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
