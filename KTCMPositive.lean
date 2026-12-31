import KTHermCriterion
import KTCMSignatures
import KTCMBinary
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

theorem through_factor (e : AdjoinRoot g.val.charpoly →+* ℂ) :
    ∃ (I : Factors g.val) (j : Piece I →+* ℂ), ∀ x,
      e x = j (BUFM.Jacquet.Transpose.Regular.project I x) := by
  letI : (RingHom.ker e).IsPrime := RingHom.ker_isPrime e
  let I : Factors g.val := ⟨RingHom.ker e,IsArtinianRing.isMaximal_of_isPrime _⟩
  exact ⟨I,Ideal.Quotient.lift I.asIdeal e (fun _ h ↦ h),fun _ ↦ rfl⟩

theorem positive_tuple (x : B.Tuple hg h) (hp : B.positive hg h (B.table hg h d x))
    (e : AdjoinRoot g.val.charpoly →+* ℂ) : 0 < e (B.assemble hg h x).val := by
  obtain ⟨I,j,hj⟩ := through_factor e
  let F := B.factor hg h I
  let r := F.restrictReal j
  have hr : 0 < embedding r (x I).val := (F.sign_zero _ _).mp (hp I (embedding r))
  have ht : (embedding r (x I).val : ℂ) = e (B.assemble hg h x).val := by
    rw [emb_eq,hj]
    change _ = j (component I (B.assemble hg h x)).val
    rw [B.assemble_apply]
    rfl
  rw [← ht,Complex.pos_iff]; exact ⟨hr,rfl⟩

include d in
theorem binary : Binary B.star := by
  intro a b ha hb hp hn
  exact B.binary_one d ha hb hp hn

#print axioms positive_tuple
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
