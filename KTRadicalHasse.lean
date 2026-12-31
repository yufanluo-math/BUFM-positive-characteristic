import KTRadicalSplit
import KTRadicalDescent
import CoreBatch18123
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


theorem nonreal (r : Radical a R) (hn : ∀ σ : K →+* ℝ, σ a < 0) (j : R →+* ℝ) : False := by
  have h := hn (j.comp (algebraMap K R))
  rw [RingHom.comp_apply,← r.sq,map_pow] at h
  exact (not_lt_of_ge (sq_nonneg _)) h

include V in
theorem as_norm (W : FieldView R M) (z : Radical d₁ E) (y : Radical (algebraMap K R d₁) M)
    (hf : deficit d U i x a) (r : Radical a R) (hn : ∀ σ : K →+* ℝ, σ a < 0) :
    ∃ w : Mˣ, nr R M w = inc K R x := by
  have hp : (finrank R M).Prime := by
    rw [Algebra.IsQuadraticExtension.finrank_eq_two]
    exact Nat.prime_two
  apply hasse_prime d.every W hp
  · intro j
    exact (nonreal r hn (embedding j.val)).elim
  intro v
  let hq : IsLocallyConstant ((Step.restriction U).comp V.emb) :=
    (restrict_locally U).comp_continuous V.continuous
  have he : localization v (inc K R x) ∈
      (localValue d.every.theorems.fields.allFields hq v).ker := restricted_zero d U V i x hf r v
  rw [local_kernel d.every W hq (radical_kernel z y U V W) (below_top M v),←
    local_kernel d.every W (restrict_locally W) (Step.kernel W) (below_top M v)] at he
  exact he

def ambient (K R : Type u) [Field K] [Field R] [Algebra K R]
    [Algebra.IsAlgebraic K R] : FieldView K R :=
  ⟨(IsAlgClosure.equivOfAlgebraic _ R (AlgebraicClosure R) _).symm⟩

include V in
theorem after_extension (z : Radical d₁ E) (hf : deficit d U i x a) (r : Radical a R)
    (hn : ∀ σ : K →+* ℝ, σ a < 0) :
    ∃ p q : R, p^2 - algebraMap K R d₁ * q^2 = algebraMap K R x.val := by
  by_cases h : IsSquare (algebraMap K R d₁)
  · have hd : d₁ ≠ 0 := fun e ↦ z.proper (e.symm ▸ IsSquare.zero)
    exact split_quadratic ((map_ne_zero _).mpr hd) h _
  obtain ⟨T,hT,⟨y⟩⟩ := Radical.produce h
  letI : Algebra.IsQuadraticExtension R T := ⟨hT⟩
  letI : NumberField T := NumberField.of_module_finite R _
  obtain ⟨w,hw⟩ := as_norm d U V i x (ambient R T) z y hf r hn
  exact (y.norm_equation).mp ⟨w.val,congrArg Units.val hw⟩

#print axioms after_extension
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
