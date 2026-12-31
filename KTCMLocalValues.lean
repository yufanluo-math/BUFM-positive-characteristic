import KTCMKernel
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

theorem symbol_mul (v : Place B.realField) (x y : Locals v) :
    B.symbol d v (x*y) = B.symbol d v x + B.symbol d v y := by
  rw [symbol,map_mul,read_mul]; rfl

theorem symbol_double (v : Place B.realField) (x : Locals v) :
    2 • B.symbol d v x = 0 := by
  have hc : Nat.card (L ≃ₐ[B.realField] L) = 2 := by
    rw [Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,B.degree]
  rw [two_smul,symbol,← read_mul,← pow_two,read_zero,← hc]
  exact pow_card_eq_one'

def fixedAbove (v : Place B.realField) : Prop :=
  ConjugateArtin.Over B.rational (topOf L v) (topOf L v)

theorem nonsplit_value (v : Place B.realField) :
    (∃ x : Locals v, B.symbol d v x ≠ 0) ↔ B.fixedAbove v := by
  have hp : (finrank B.realField L).Prime := by rw [B.degree]; exact Nat.prime_two
  have he := local_range d.every B.view (commutative_prime hp) (below_top L v)
  let r := localValue d.every.theorems.fields.allFields (restrict_locally B.view) v
  change r.range = _ at he
  constructor
  · rintro ⟨x,hx⟩
    have hm : r x ∈ D B.realField (topOf L v) := by rw [← he]; exact ⟨x,rfl⟩
    have hh := Finset.mem_univ (r x)
    rw [B.all_aut,Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with ht|ht
    · exact (hx ((read_zero _ _).mpr ht)).elim
    rw [ht] at hm
    exact hm
  intro h
  have hh : B.invol ∈ D B.realField (topOf L v) := h
  rw [← he] at hh
  obtain ⟨x,hx⟩ := hh
  exact ⟨x,fun h₁ ↦ B.nontrivial (hx.symm.trans ((read_zero _ _).mp h₁))⟩

theorem allowed_iff (v : Place B.realField) (t : CompactSupport.Circle) :
    Allowed d (restrict_locally B.view) B.comparison v t ↔
      2 • t = 0 ∧ (t ≠ 0 → B.fixedAbove v) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨B.symbol_double d v x,fun h ↦ (B.nonsplit_value d v).mp ⟨x,h⟩⟩
  rintro ⟨ht,hv⟩
  by_cases h : t = 0
  · exact ⟨1,by rw [map_one,read_one,h]⟩
  obtain ⟨x,hx⟩ := (B.nonsplit_value d v).mpr (hv h)
  exact ⟨x,(AtReal.only_half (by rw [← two_smul ℕ,B.symbol_double]) hx).trans
    (AtReal.only_half (by rw [← two_smul ℕ,ht]) h).symm⟩

#print axioms allowed_iff
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
