import KTRadicalHasse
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


/-- A prescribed totally positive scalar is represented by the quaternion norm
    with any nonsquare first entry, including at dyadic primes. -/
theorem norm_quaternion (d : FiniteReciprocity.{u}) (e : K →+* ℝ)
    (z : Radical d₁ E) {n c : K} (hc : c ≠ 0) (hp : ∀ σ : K →+* ℝ, 0 < σ n) :
    represents d₁ c n := by
  have hn : n ≠ 0 := fun h ↦ (hp e).ne' (by rw [h,map_zero])
  let x : Kˣ := Units.mk0 (-c) (neg_ne_zero.mpr hc)
  let U := ambient K E
  have hc' : Nat.card (E ≃ₐ[K] E) = 2 := by
    rw [Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  let i : (E ≃ₐ[K] E) ≃* Multiplicative (ZMod 2) := by
    rw [← hc']
    exact (zmodCyclicMulEquiv inferInstance).symm
  obtain ⟨s,hs,hn⟩ := existence_auxiliary d U i x hn hp
  have hn' : ¬ IsSquare (s^2-n) := by
    intro h
    obtain ⟨b,hb⟩ := (isSquare_iff_exists_sq _).mp h
    have h' := hn e
    rw [hb,map_pow] at h'
    exact (not_lt_of_ge (sq_nonneg _)) h'
  obtain ⟨R,hR,⟨r⟩⟩ := Radical.produce hn'
  letI : Algebra.IsQuadraticExtension K R := ⟨hR⟩
  letI : NumberField R := NumberField.of_module_finite K _
  apply descend_representation r hc
  rw [← map_neg]
  exact after_extension d U (ambient K R) i x z hs r hn

theorem norm_binary (d : FiniteReciprocity.{u}) (e : K →+* ℝ)
    (z : Radical d₁ E) {n a b : K} (ha : ∀ σ : K →+* ℝ, 0 < σ a) (hb : b ≠ 0)
    (hp : ∀ σ : K →+* ℝ, 0 < σ n) :
    ∃ s t : E, a * Algebra.norm K s + b * Algebra.norm K t = n := by
  have haz : a ≠ 0 := fun h ↦ (ha e).ne' (by rw [h,map_zero])
  obtain ⟨p,q,r,s,h⟩ := norm_quaternion d e z (n:=n/a) (div_ne_zero hb haz)
    (fun σ ↦ by rw [map_div₀]; exact div_pos (hp σ) (ha σ))
  refine ⟨z.pair p q,z.pair r s,?_⟩
  rw [z.norm_pair,z.norm_pair]
  field_simp at h
  linear_combination h

#print axioms norm_binary
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
