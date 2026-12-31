import KTRadicalRepresentation
import KTCMNorm
import KTCMPieces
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

def restrictReal (e : L →+* ℂ) : RealHom B.realField :=
  ⟨(e.comp (algebraMap B.realField L)).toRatAlgHom, by
    apply AlgHom.ext
    intro x
    exact (B.actual e x.val).symm.trans (congrArg e ((B.fixed _).mp x.prop))⟩

theorem extendReal (σ : B.realField →+* ℝ) :
    ∃ e : L →+* ℂ, ∀ x : B.realField, e (algebraMap B.realField L x) = (σ x : ℂ) := by
  obtain ⟨c,hc⟩ := lift_exists σ
  obtain ⟨j,hj,_⟩ := hc.lift
  exact ⟨j.comp B.view.subfield.toRingHom,fun x ↦ by
    change j (B.view.subfield (algebraMap B.realField L x)) = _
    rw [B.view.subfield.commutes,hj]
    rfl⟩

theorem proper_element : ∃ y : L, y ≠ 0 ∧ B.star y = - y := by
  obtain ⟨x,hx⟩ := B.proper
  exact ⟨B.star x - x,sub_ne_zero.mpr hx,by rw [map_sub,B.involutive,neg_sub]⟩

theorem radical : ∃ a : B.realField, Nonempty (Radical a L) := by
  obtain ⟨y,hy,hc⟩ := B.proper_element
  let a : B.realField := ⟨y^2,(B.fixed _).mpr (by rw [map_pow,hc,neg_sq])⟩
  refine ⟨a,⟨⟨y,rfl,?_⟩⟩⟩
  intro h
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp h
  have h' : y^2 = z.val^2 := congrArg Subtype.val hz
  have hf : B.star y = y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with e|e
    · rw [e]; exact (B.fixed _).mp z.prop
    rw [e,map_neg,(B.fixed _).mp z.prop]
  apply hy
  apply (mul_left_cancel₀ (two_ne_zero : (2:L) ≠ 0))
  rw [mul_zero,two_mul]
  exact (eq_neg_iff_add_eq_zero.mp (hf.symm.trans hc))

theorem norm_val (x : L) :
    algebraMap B.realField L (Algebra.norm B.realField x) = x * B.star x :=
  Radical.product x B.nontrivial

#print axioms radical
#print axioms norm_val
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
