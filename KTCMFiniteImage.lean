import KTCMDet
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

variable (d : FiniteReciprocity.{u})

open scoped ComplexOrder
open BUFM.Jacquet.Transpose.DefiniteForm


theorem determinant_norm (T : B.Invariants hg h) :
    Discriminant B.star (B.metric hg h d T).val ↔
    ∃ a : Lˣ, nr B.realField L a = B.detInvariant hg h d T := by
  let r := B.detInvariant hg h d T
  have he : r.val ≠ 0 := r.ne_zero
  have eq : algebraMap B.realField L r.val = (B.metric hg h d T).val.det :=
    congrArg Units.val (B.detInvariant_eq hg h d T)
  have hn : (B.metric hg h d T).val.det ≠ 0 := eq ▸ (map_ne_zero _).mpr he
  constructor
  · rintro ⟨s,hs⟩
    have hz : s ≠ 0 := left_ne_zero_of_mul (hs ▸ hn)
    refine ⟨Units.mk0 s hz,Units.ext ((algebraMap B.realField L).injective ?_)⟩
    change algebraMap B.realField L (Algebra.norm B.realField s) = algebraMap B.realField L r.val
    rw [B.norm_val,eq,hs]
  rintro ⟨s,hs⟩
  refine ⟨s.val,?_⟩
  change nr B.realField L s = r at hs
  rw [← eq,← hs]
  exact B.norm_val _

theorem finite_image (T : B.Invariants hg h) :
    (∃ t, B.presents hg h d T t) ↔
    B.positive hg h T ∧ ∀ v : Place B.realField,
      B.fixedAbove v → B.symbol d v (localization v (B.detInvariant hg h d T)) = 0 := by
  rw [B.unitary_image hg h d,B.determinant_norm,B.global_zero d]
  constructor
  · rintro ⟨hp,hf,_⟩
    exact ⟨hp,fun v _ ↦ hf v⟩
  rintro ⟨hp,hf⟩
  refine ⟨hp,?_,B.determinant_positive hg h d hp⟩
  intro v
  by_contra he
  exact he (hf v ((B.nonsplit_value d v).mp ⟨_,he⟩))

#print axioms finite_image
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
