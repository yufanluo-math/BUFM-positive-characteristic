import KTPositiveForm
import KTCMUnitary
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

def positive (T : B.Invariants hg h) : Prop := ∀ I σ, (T I).real σ = 0

theorem all_positive (x : B.Tuple hg h) {u : GL ι L}
    (hu : unitsAt g (B.assemble hg h x) = form B.star u) :
    B.positive hg h (B.table hg h d x) := by
  intro I σ
  let F := B.factor hg h I
  change F.sign σ (x I) = 0
  rw [F.sign_zero]
  obtain ⟨c,hc⟩ := lift_exists σ
  obtain ⟨j,hj,_⟩ := hc.lift
  let e := j.comp F.view.subfield.toRingHom
  let r := e.comp (BUFM.Jacquet.Transpose.Regular.project I).toRingHom
  have he : r (B.assemble hg h x).val = (σ (x I).val : ℂ) := by
    change e (component I (B.assemble hg h x)).val = _
    rw [B.assemble_apply]
    change j (F.view.subfield (algebraMap F.realField (Piece I) (x I).val)) = _
    rw [F.view.subfield.commutes,hj]
    rfl
  have hp := positive_embeddings B.actual u hu r
  rwa [he,Complex.ofReal_re] at hp

theorem only_positive {T : B.Invariants hg h} {t : GL ι L}
    (ht : B.presents hg h d T t) : B.positive hg h T := by
  obtain ⟨u,hu,_⟩ := ht
  have he := B.all_positive hg h d _ hu
  rwa [B.coeff_table] at he

#print axioms only_positive
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
