import KTAdicAvoid
import KTRadicalNorm
import CoreBatch18126
import Positive.BaseInclusionInCompletions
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

theorem completion_map (v : Place K) (x : K) :
    Tower.toCompletion v (atField v x) = intoField v x := by
  have e : (Tower.toCompletion v).toRingHom.comp (atField v) = intoField v := by
    apply atField_ext
    intro y
    rw [RingHom.comp_apply,atField_int]
    have he (z : O v) : Tower.toCompletion v (into (O v) z) = (FiniteUnits.equiv v z).val :=
      IsFractionRing.ringEquivOfRingEquiv_algebraMap (K:=FractionRing (O v))
        (L:=fieldAt v) (FiniteUnits.equiv v) z
    exact (he _).trans (congrArg Subtype.val (FiniteUnits.equiv_incl v y))
  exact DFunLike.congr_fun e x

theorem local_even (r : Radical a R) (ht : Reduction.below K t = v)
    (h : ¬IsSquare (intoField v a)) : Nat.card (LocalBase.D K t) = 2 := by
  have hc := (LocalBase.D K t).card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α := R ≃ₐ[K] R),IsGalois.card_aut_eq_finrank,Algebra.IsQuadraticExtension.finrank_eq_two] at hc
  apply ((Nat.dvd_prime Nat.prime_two).mp hc).resolve_left
  intro ho
  let z := Units.mk0 r.val r.nonzero
  let x := Units.mk0 a (show a ≠ 0 from fun e ↦ r.proper (e.symm ▸ IsSquare.zero))
  have hz : z^2 = inc K R x := Units.ext ((Units.val_pow_eq_pow_val _ _).trans r.sq)
  have he := local_degree ht x
  rw [ho,pow_one,← hz,map_pow,map_pow] at he
  apply h
  rw [← completion_map]
  apply IsSquare.map
  exact (isSquare_iff_exists_sq _).mpr ⟨(localNorm ht (localization t z)).val,(congrArg Units.val he.symm).trans (Units.val_pow_eq_pow_val _ _)⟩

#print axioms local_even
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
