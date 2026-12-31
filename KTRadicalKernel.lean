import KTRadicalAdic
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

theorem fixes_radical (z : Radical d₁ E) (U : FieldView K E) (c : GK K) :
    c ∈ U.emb.range ↔ actOn c (U.subfield z.val) = U.subfield z.val := by
  rw [U.mem_range]
  refine ⟨fun h ↦ h z.val,?_⟩
  intro h x
  obtain ⟨a,b,rfl⟩ := z.expand x
  rw [map_add,map_mul,map_add,map_mul,U.subfield.commutes,U.subfield.commutes,h,
    (actOn c).commutes,(actOn c).commutes]

theorem same_square {c : GK K} {x y : AlgebraicClosure K} (h : x^2 = y^2) :
    actOn c x = x ↔ actOn c y = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · rw [h]
  rw [h,map_neg,neg_inj]

theorem radical_kernel (z : Radical d₁ E) (z' : Radical (algebraMap K R d₁) M)
    (U : FieldView K E) (V : FieldView K R) (W : FieldView R M) :
    ((Step.restriction U).comp V.emb).ker = W.emb.range := by
  have he : (V.e (U.subfield z.val))^2 = (W.subfield z'.val)^2 := by
    rw [← map_pow,← map_pow,z.sq,U.subfield.commutes,V.e.commutes,← map_pow,z'.sq,
      W.subfield.commutes,IsScalarTower.algebraMap_apply K R (AlgebraicClosure R)]
  ext c
  change V.emb c ∈ (Step.restriction U).ker ↔ c ∈ W.emb.range
  rw [Step.kernel,fixes_radical z U,fixes_radical z' W,← same_square he]
  change V.e.symm (actOn c (V.e _)) = _ ↔ _
  rw [AlgEquiv.symm_apply_eq]

#print axioms radical_kernel
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
