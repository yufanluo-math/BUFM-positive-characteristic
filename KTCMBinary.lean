import KTCMReal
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

open BUFM.PositiveBG.Specialization.Approx.Quadratic

theorem binary_one (d : FiniteReciprocity.{u}) {x y : L} (hx : B.star x = x)
    (hy : B.star y = y) (hp : ∀ e : L →+* ℂ, 0 < (e x).re) (hn : y ≠ 0) :
    ∃ s t : L, x * (s * B.star s) + y * (t * B.star t) = 1 := by
  let a : B.realField := ⟨x,(B.fixed _).mpr hx⟩
  let b : B.realField := ⟨y,(B.fixed _).mpr hy⟩
  have ha (σ : B.realField →+* ℝ) : 0 < σ a := by
    obtain ⟨e,he⟩ := B.extendReal σ
    have h : 0 < (e (algebraMap B.realField L a)).re := hp e
    rwa [he,Complex.ofReal_re] at h
  have hb : b ≠ 0 := fun h ↦ hn (congrArg Subtype.val h)
  obtain ⟨δ,⟨z⟩⟩ := B.radical
  let e := embedding (B.restrictReal (Classical.arbitrary _))
  obtain ⟨s,t,h⟩ := norm_binary d e z (n:=1) ha hb (by simp)
  have h' := congrArg (algebraMap B.realField L) h
  rw [map_add,map_mul,map_mul,B.norm_val,B.norm_val,map_one] at h'
  exact ⟨s,t,h'⟩

#print axioms binary_one
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
