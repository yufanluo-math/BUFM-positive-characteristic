import KTCMFixed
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

def invol : L ≃ₐ[B.realField] L :=
  AlgEquiv.ofRingEquiv (f:=B.star) fun x ↦ (B.fixed _).mp x.prop

theorem nontrivial : B.invol ≠ 1 := by
  obtain ⟨x,hx⟩ := B.proper
  exact fun he ↦ hx (DFunLike.congr_fun he x)

theorem all_aut : (Finset.univ : Finset (L ≃ₐ[B.realField] L)) = {1,B.invol} := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ,IsGalois.card_aut_eq_finrank,B.degree,Finset.card_pair B.nontrivial.symm]

theorem actual_norm (a : Lˣ) :
    inc B.realField L (nr B.realField L a) = unitNorm B.star a := by
  rw [inc_nr,B.all_aut,Finset.prod_insert (by simp [B.nontrivial.symm]),Finset.prod_singleton]
  rfl

theorem fixed_unit (b : Lˣ) :
    cc B.star b = b ↔ ∃ x : B.realFieldˣ, inc B.realField L x = b := by
  constructor
  · intro h
    let a : B.realField := ⟨b.val,(B.fixed _).mpr (congrArg Units.val h)⟩
    have ha : a ≠ 0 := fun e ↦ b.ne_zero (congrArg Subtype.val e)
    exact ⟨Units.mk0 a ha,Units.ext rfl⟩
  rintro ⟨x,rfl⟩
  exact Units.ext ((B.fixed _).mp x.val.prop)

theorem norm_positive (σ : B.realField →+* ℝ) (a : Lˣ) :
    0 < σ (nr B.realField L a).val := by
  obtain ⟨c,hc⟩ := lift_exists σ
  obtain ⟨j,hj,_⟩ := hc.lift
  let e := j.comp B.view.subfield.toRingHom
  have he (z : B.realFieldˣ) : e (inc B.realField L z).val = (σ z.val : ℂ) := by
    change j (B.view.subfield (algebraMap B.realField L z.val)) = _
    rw [B.view.subfield.commutes,hj]
    rfl
  have h := he (nr B.realField L a)
  rw [B.actual_norm] at h
  change e (a.val * B.star a.val) = _ at h
  rw [map_mul,B.actual] at h
  have hz := Complex.ofReal_injective ((Complex.mul_conj _).symm.trans h)
  rw [← hz,Complex.normSq_pos]
  exact (map_ne_zero e).mpr a.ne_zero

#print axioms norm_positive
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
