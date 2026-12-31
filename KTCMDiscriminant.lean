import KTCMLocalValues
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

theorem norm_dependency (x y : B.realFieldˣ) :
    (∃ a : Lˣ, unitNorm B.star a * inc B.realField L x = inc B.realField L y) ↔
    (∀ v : Place B.realField, B.symbol d v (localization v x) = B.symbol d v (localization v y)) ∧
    ∀ σ : B.realField →+* ℝ, B.sign σ x = B.sign σ y := by
  have hi : Function.Injective (inc B.realField L) := Units.map_injective (algebraMap B.realField L).injective
  have hf (v : Place B.realField) :
      B.symbol d v (localization v (y/x)) = 0 ↔
      B.symbol d v (localization v x) = B.symbol d v (localization v y) := by
    conv_rhs => rw [← zero_add (B.symbol d v (localization v x))]
    rw [← add_left_inj (B.symbol d v (localization v x)),← B.symbol_mul,← map_mul,div_mul_cancel,eq_comm]
  have hr (σ : B.realField →+* ℝ) :
      B.sign σ (y/x) = 0 ↔ B.sign σ x = B.sign σ y := by
    have h : B.sign σ (y/x) + B.sign σ x = B.sign σ y := by
      rw [sign,sign,← map_add,← Character.value_mul,div_mul_cancel]; rfl
    rw [← add_left_inj (B.sign σ x),h,zero_add,eq_comm]
  rw [← forall_congr' hf,← forall_congr' hr,← B.global_zero d]
  refine exists_congr fun a ↦ ?_
  rw [← B.actual_norm,← map_mul,hi.eq_iff]
  exact ⟨fun h ↦ by rw [← h,mul_div_cancel_right],fun h ↦ by rw [h,div_mul_cancel]⟩

theorem admissible {S : Finset (Place B.realField)} (f : Place B.realField → CompactSupport.Circle)
    (g : (B.realField →+* ℝ) → CompactSupport.Circle) (hs : ∀ v ∉ S, f v = 0) :
    (∃ x : B.realFieldˣ, (∀ v, B.symbol d v (localization v x) = f v) ∧
      ∀ σ, B.sign σ x = g σ) ↔
    (∀ v, 2 • f v = 0 ∧ (f v ≠ 0 → B.fixedAbove v)) ∧
    (∀ σ, 2 • g σ = 0) ∧ (∑ v ∈ S, f v) + ∑ σ, g σ = 0 := by
  simp_rw [symbol_value,sign]
  have hp := parity d (restrict_locally B.view) (Step.onto _) B.imaginary B.comparison g hs
  constructor
  · rintro hx
    obtain ⟨x,hf,hg⟩ := hx
    have h₁ (v) : Allowed d (restrict_locally B.view) B.comparison v (f v) :=
      ⟨localization v x,(B.symbol_value d v x).trans (hf v)⟩
    have h₂ (σ) : 2 • g σ = 0 := by rw [← hg,real_period]
    exact ⟨fun v ↦ (B.allowed_iff d v _).mp (h₁ v),h₂,(hp (fun v _ ↦ h₁ v) h₂).mp ⟨x,hf,hg⟩⟩
  rintro ⟨hf,hg,h⟩
  exact (hp (fun v _ ↦ (B.allowed_iff d v _).mpr (hf v)) hg).mpr h

#print axioms admissible
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
