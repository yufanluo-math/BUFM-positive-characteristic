import KTRadicalKernel
import CoreBatch18126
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

open BUFM.PositiveBG.Specialization.Approx.Quadratic
open FiniteUnits LocalBase
variable {R E : Type u} [Field R] [NumberField R] [Algebra K R] [Algebra.IsQuadraticExtension K R]
    [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
    {t : Place R} {d₁ a : K}

variable {M : Type u} [Field M] [NumberField M] [Algebra R M] [Algebra.IsQuadraticExtension R M]

variable (d : FiniteReciprocity.{u}) (U : FieldView K E) (V : FieldView K R)
  (i : (E ≃ₐ[K] E) ≃* Multiplicative (ZMod 2)) (x : Kˣ)

theorem exponent_two (v : Place K) :
    2 • finiteAt d v ((charOf (restrict_locally U) i).value x) = 0 := by
  have hc : Nat.card (E ≃ₐ[K] E) = 2 := by
    rw [Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  rw [read_at,two_smul,← read_mul,← pow_two,read_zero,← hc]
  exact pow_card_eq_one'

def deficit (a : K) : Prop :=
  ∀ v : Place K, finiteAt d v ((charOf (restrict_locally U) i).value x) ≠ 0 →
    ¬ IsSquare (intoField v a)

theorem existence_auxiliary {n : K} (hn : n ≠ 0) (hp : ∀ σ : K →+* ℝ, 0 < σ n) :
    ∃ s, deficit d U i x (s^2-n) ∧ ∀ σ : K →+* ℝ, σ (s^2-n) < 0 := by
  let h := support d K ((charOf (restrict_locally U) i).value x)
  obtain ⟨s,hs,hs'⟩ := Specialization.Approx.Quadratic.simultaneous h.toFinset hn hp
  exact ⟨s,fun v hv ↦ hs v (h.mem_toFinset.mpr hv),hs'⟩

include V in
theorem restricted_zero (hf : deficit d U i x a) (r : Radical a R) (t : Place R) :
    localValue (q:=(Step.restriction U).comp V.emb) d.every.theorems.fields.allFields
      ((restrict_locally U).comp_continuous V.continuous) t (localization t (inc K R x)) = 1 := by
  let v := Reduction.below K t
  let χ := charOf (restrict_locally U) i
  have he := restrict_finite d V (t:=t) (v:=v) rfl (χ.classAt x)
  unfold χ at he
  rw [resC_class] at he
  apply (cyclic_zero (q:=(Step.restriction U).comp V.emb) d t _ i _).mp
  refine he.trans ?_
  change Nat.card (LocalBase.D K t) • finiteAt d v (χ.value x) = 0
  by_cases hz : finiteAt d v (χ.value x) = 0
  · rw [hz,smul_zero]
  rw [local_even r rfl (hf v hz)]
  exact exponent_two d U i x v

#print axioms restricted_zero
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
