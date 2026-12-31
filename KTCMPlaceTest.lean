import KTCMLocalNorm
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

theorem metric_at (T : B.Invariants hg h) {v : Place B.realField} {w : Place L}
    (hv : ConjugateArtin.Over B.rational w w) (hw : Reduction.below B.realField w = v) :
    B.symbol d v (localization v (B.detInvariant hg h d T)) = 0 ↔
      Discriminant (fieldShift hv) (GeneralLinearGroup.map (atField w) (B.metric hg h d T)).val := by
  rw [B.symbol_norm d hv hw,B.detInvariant_eq]
  let H := GeneralLinearGroup.map (atField w) (B.metric hg h d T)
  have he : atField w (GeneralLinearGroup.det (B.metric hg h d T)).val = H.val.det :=
    (atField w).map_det _
  rw [he]
  constructor
  · rintro ⟨z,hz⟩; exact ⟨z.val,hz⟩
  rintro ⟨a,ha⟩
  have hn : H.val.det ≠ 0 := det_ne_zero_of_left_inverse H.inv_val
  have hn' : a ≠ 0 := left_ne_zero_of_mul (ha ▸ hn)
  exact ⟨Units.mk0 a hn',ha⟩

theorem place_test (T : B.Invariants hg h) :
    (∃ t, B.presents hg h d T t) ↔ B.positive hg h T ∧
      ∀ (w : Place L) (hw : ConjugateArtin.Over B.rational w w),
      Discriminant (fieldShift hw) (GeneralLinearGroup.map (atField w) (B.metric hg h d T)).val := by
  constructor
  · intro hp
    obtain ⟨h₁,hd⟩ := (B.unitary_image hg h d T).mp hp
    have hf := ((B.global_zero d _).mp ((B.determinant_norm hg h d T).mp hd)).1
    exact ⟨h₁,fun w hw ↦ (B.metric_at hg h d T hw rfl).mp (hf _)⟩
  rintro ⟨h₁,ha⟩
  exact (B.finite_image hg h d T).mpr ⟨h₁,fun v hv ↦
    (B.metric_at hg h d T hv (below_top L v)).mpr (ha _ hv)⟩

#print axioms place_test
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
