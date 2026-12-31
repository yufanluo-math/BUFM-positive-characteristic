import KTCMPositive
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

def metric (T : B.Invariants hg h) : GL ι L :=
  unitsAt g (B.assemble hg h (B.coeff hg h d T))

theorem unitary_image (T : B.Invariants hg h) :
    (∃ t, B.presents hg h d T t) ↔
    B.positive hg h T ∧ Discriminant B.star (B.metric hg h d T).val := by
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨B.only_positive hg h d ht,?_⟩
    obtain ⟨x,hx,_⟩ := ht
    rw [metric,hx]
    exact form_discriminant x
  rintro ⟨hp,hd⟩
  have hz := B.fixed_assemble hg h (B.coeff hg h d T)
  have ht := B.positive_tuple hg h d (B.coeff hg h d T) (by rw [B.coeff_table]; exact hp)
  obtain ⟨x,hx⟩ := (criterion B.actual B.involutive (B.binary (d:=d)) hg h hz).mpr ⟨hd,ht⟩
  exact ⟨_,x,hx,rfl⟩

theorem image_twist {p : GL ι L} {α : L} (hp : pencil B.star α g p)
    (T : B.Invariants hg h) :
    contributes B.star α (B.representative hg h d p T) ↔
    B.positive hg h T ∧ Discriminant B.star (B.metric hg h d T).val :=
  (B.occurs hg h d hp T).trans (B.unitary_image hg h d T)

theorem represents_unitary {T : B.Invariants hg h} {x : GL ι L}
    (ht : B.presents hg h d T x) : x ∈ subgroup B.star ι := by
  obtain ⟨u,hu,rfl⟩ := ht
  exact (spectrum B.involutive hg h u).mpr ⟨_,B.fixed_assemble hg h _,hu⟩

#print axioms unitary_image
#print axioms image_twist
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
