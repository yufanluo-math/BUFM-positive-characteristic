import KTCMPieces
import KTCMRecord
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

abbrev Invariants := ∀ I : Factors g.val, (B.factor hg h I).Record

def table (x : B.Tuple hg h) : B.Invariants hg h :=
  fun I ↦ (B.factor hg h I).entry d (x I)

theorem table_onto : Function.Surjective (B.table hg h d) := by
  intro T
  choose x hx using fun I ↦ (B.factor hg h I).entry_onto d (T I)
  exact ⟨x,funext hx⟩

theorem table_eq (x y : B.Tuple hg h) :
    B.table hg h d x = B.table hg h d y ↔
    related B.involutive hg h (B.assemble hg h x) (B.assemble hg h y) := by
  rw [related_split B.involutive hg h B.actual,funext_iff]
  refine forall_congr' fun I ↦ ?_
  rw [B.assemble_apply,B.assemble_apply]
  exact (B.factor hg h I).entry_eq d (x I) (y I)

def twist (p : GL ι L) (x : B.Tuple hg h) : GL ι L := p * unitsAt g (B.assemble hg h x)

theorem fixed_assemble (x : B.Tuple hg h) :
    bar B.involutive hg h (B.assemble hg h x) = B.assemble hg h x :=
  (B.fixed_classes hg h _).mpr ⟨x,rfl⟩

variable {p : GL ι L} {α : L}
include hg h in
theorem classify_twist (hp : pencil B.star α g p) (x y : B.Tuple hg h) :
    B.table hg h d x = B.table hg h d y ↔
      ∃ u : GL ι L, action B.star u (B.twist hg h p x) = B.twist hg h p y :=
  (B.table_eq hg h d x y).trans
    (twist_equiv B.involutive hg h hp (B.fixed_assemble hg h x) (B.fixed_assemble hg h y))

theorem classify_unitary (x y : B.Tuple hg h) {u t : GL ι L}
    (hu : unitsAt g (B.assemble hg h x) = form B.star u)
    (ht : unitsAt g (B.assemble hg h y) = form B.star t) :
    B.table hg h d x = B.table hg h d y ↔
      ∃ v ∈ subgroup B.star ι, v * (u*g*u⁻¹) * v⁻¹ = t*g*t⁻¹ :=
  (B.table_eq hg h d x y).trans (unitary_equiv B.involutive hg h hu ht)

#print axioms classify_twist
#print axioms classify_unitary
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
