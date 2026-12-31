import KTCMDiscriminant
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

open Matrix BUFM.PositiveBG.Hermitian BUFM.PositiveBG.Hermitian.Twisted
universe t
variable {ι : Type t} [Fintype ι] [DecidableEq ι] {g : GL ι L}
    (hg : g ∈ subgroup B.star ι) (h : g.val.charpoly.Separable)

theorem involutive : Function.Involutive B.star := by
  let e : L →+* ℂ := Classical.arbitrary _
  intro x
  apply e.injective
  rw [B.actual,B.actual,star_star]

def factor (I : Factors g.val) : ImaginaryField (Piece I) where
  star := pieceStar B.involutive hg h B.actual I
  actual := genuine_pieceStar B.involutive hg h B.actual I
  proper := by
    obtain ⟨x,hx⟩ := B.proper
    exact ⟨algebraMap L (Piece I) x,by rw [pieceStar_scalar]; exact fun he ↦ hx ((algebraMap L (Piece I)).injective he)⟩

abbrev Tuple := ∀ I : Factors g.val, (B.factor hg h I).realFieldˣ

def assemble (x : B.Tuple hg h) : UnitsAt g :=
  (decompose h).symm fun I ↦ inc (B.factor hg h I).realField (Piece I) (x I)

theorem assemble_apply (x : B.Tuple hg h) (I : Factors g.val) :
    component I (B.assemble hg h x) = inc (B.factor hg h I).realField (Piece I) (x I) := by
  rw [← decompose_apply h,assemble,MulEquiv.apply_symm_apply]

theorem fixed_classes (a : UnitsAt g) :
    bar B.involutive hg h a = a ↔ ∃ x : B.Tuple hg h, B.assemble hg h x = a := by
  rw [component_ext h]
  simp_rw [component_bar B.involutive hg h B.actual]
  have he (I : Factors g.val) := (B.factor hg h I).fixed_unit (component I a)
  constructor
  · intro ha
    choose x hx using fun I ↦ (he I).mp (ha I)
    exact ⟨x,(component_ext h).mpr fun I ↦ (B.assemble_apply hg h x I).trans (hx I)⟩
  rintro ⟨x,rfl⟩ I
  exact (he I).mpr ⟨x I,(B.assemble_apply hg h x I).symm⟩

#print axioms fixed_classes
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
