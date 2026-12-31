import KTCMPlaceTest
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


/-- A single real coordinate suffices to absorb any discrepancy in the finite
    parity prescription. No separation at dyadic primes is needed. -/
theorem assign_finite (f : Place B.realField → CompactSupport.Circle)
    (hf : ∀ v, 2 • f v = 0 ∧ (f v ≠ 0 → B.fixedAbove v))
    (hs : {v | f v ≠ 0}.Finite) :
    ∃ x, ∀ v, (B.entry d x).finite v = f v := by
  let S := hs.toFinset
  let σ := embedding (B.restrictReal (Classical.arbitrary _))
  let t := ∑ v ∈ S, f v
  have ht : 2 • t = 0 :=
    Finset.smul_sum.trans (Finset.sum_eq_zero fun v _ ↦ (hf v).1)
  let g := fun τ ↦ if σ = τ then -t else 0
  have hS : ∀ v ∉ S, f v = 0 := fun v h ↦ by_contra fun hn ↦ h (hs.mem_toFinset.mpr hn)
  have hg (τ) : 2 • g τ = 0 := by
    by_cases e : σ = τ <;> simp [g,e,ht,smul_neg]
  have hp : t + ∑ τ, g τ = 0 := by simp [g]
  obtain ⟨x,hx,_⟩ := (B.admissible d f g hS).mpr ⟨hf,hg,hp⟩
  exact ⟨x,hx⟩

theorem quotient_test {v : Place B.realField} {w : Place L} (hv : ConjugateArtin.Over B.rational w w)
    (hw : Reduction.below B.realField w = v) (x y : B.realFieldˣ) :
    (B.entry d x).finite v = (B.entry d y).finite v ↔
      ∃ z : (FractionRing (O w))ˣ, atField w (inc B.realField L (x / y)) = z.val * fieldShift hv z.val := by
  rw [← B.symbol_norm d hv hw]
  change B.symbol d v (localization v x) = B.symbol d v (localization v y) ↔ _
  have e := B.symbol_mul d v (localization v (x / y)) (localization v y)
  rw [← map_mul,div_mul_cancel] at e
  rw [e,add_eq_right]
#print axioms assign_finite
#print axioms quotient_test
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
