import KTCMNorm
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

theorem imaginary : Imaginary (Step.restriction B.view) := by
  intro σ c hc h
  have hm : c ∈ B.view.emb.range := by rw [← Step.kernel]; exact h
  obtain ⟨j,hj,he⟩ := hc.lift
  obtain ⟨x,hx⟩ := B.proper
  let e := j.comp B.view.subfield.toRingHom
  have hk := he (B.view.subfield x)
  change j (actOn c (B.view.subfield x)) = Star.star (e x) at hk
  rw [(B.view.mem_range c).mp hm] at hk
  exact hx (e.injective ((B.actual e x).trans hk.symm))

def comparison : (L ≃ₐ[B.realField] L) ≃* Multiplicative (ZMod 2) := by
  have h : Nat.card (L ≃ₐ[B.realField] L) = 2 := by
    rw [Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,B.degree]
  rw [← h]
  exact (zmodCyclicMulEquiv inferInstance).symm

def character : Carry.Character B.realField 2 := charOf (restrict_locally B.view) B.comparison

variable (d : FiniteReciprocity.{u})
def symbol (v : Place B.realField) (a : Locals v) : CompactSupport.Circle :=
  read B.comparison (localValue d.every.theorems.fields.allFields (restrict_locally B.view) v a)

def sign (σ : B.realField →+* ℝ) (x : B.realFieldˣ) : CompactSupport.Circle :=
  realAt σ (B.character.value x)

theorem symbol_value (v : Place B.realField) (a : B.realFieldˣ) :
    B.symbol d v (localization v a) = finiteAt d v (B.character.value a) :=
  (read_at d (restrict_locally B.view) B.comparison _ _).symm

theorem sign_zero (σ : B.realField →+* ℝ) (x : B.realFieldˣ) :
    B.sign σ x = 0 ↔ 0 < σ x.val := by
  obtain ⟨c,hc⟩ := lift_exists σ
  rw [sign,character,read_real _ _ hc,ite_eq_left_iff,read_zero]
  exact ⟨fun h ↦ by_contra fun hn ↦ B.imaginary σ c hc (h hn),fun h hn ↦ (hn h).elim⟩

#print axioms sign_zero
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
