import KTSplitUnits
import KTCyclicParity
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


structure ImaginaryField (L : Type u) [Field L] where
  star : L ≃+* L
  actual : genuine star
  proper : ∃ a, star a ≠ a

namespace ImaginaryField
variable (B : ImaginaryField L)

def rational : L ≃ₐ[ℚ] L :=
  AlgEquiv.ofRingEquiv (f:=B.star) (fun x ↦ B.star.toRingHom.toRatAlgHom.commutes x)

theorem order : orderOf B.rational = 2 := by
  apply orderOf_eq_prime
  · ext x
    let e : L →+* ℂ := Classical.arbitrary _
    apply e.injective
    rw [pow_two]
    change e (B.star (B.star x)) = e x
    rw [B.actual,B.actual,star_star]
  · obtain ⟨x,hx⟩ := B.proper
    exact fun he ↦ hx (DFunLike.congr_fun he x)

def realField : IntermediateField ℚ L :=
  IntermediateField.fixedField (Subgroup.zpowers B.rational)

theorem fixed (a : L) : a ∈ B.realField ↔ B.star a = a := by
  rw [realField,IntermediateField.mem_fixedField_iff]
  constructor
  · exact fun h ↦ h _ (Subgroup.mem_zpowers _)
  intro ha g hg
  rw [(isOfFinOrder_of_finite _).mem_zpowers_iff_mem_range_orderOf,B.order] at hg
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hg
  have hn' : n = 0 ∨ n = 1 := by have := Finset.mem_range.mp hn; omega
  rcases hn' with rfl|rfl
  · rw [pow_zero]; rfl
  rw [pow_one]
  exact ha

theorem degree : finrank B.realField L = 2 := by
  rw [realField,IntermediateField.finrank_fixedField_eq_card,← Nat.card_eq_fintype_card,
    Nat.card_zpowers,B.order]

instance quadratic : Algebra.IsQuadraticExtension B.realField L := ⟨B.degree⟩

def view : FieldView B.realField L :=
  ⟨(IsAlgClosure.equivOfAlgebraic _ L (AlgebraicClosure L) _).symm⟩

#print axioms view
#print axioms quadratic
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
