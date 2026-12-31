import LocalEulerBound
import LCNormalized
import OrdinaryPeriodMatrix

/-! # Arithmetic parameter count and the invariant matrix at an actual completion -/


set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue

open scoped NumberField
open GlobalBrauer GlobalBrauer.Fibre Completions Primes.Catalogue Primes.Catalogue.FinalArrow
open CompactSecond.Infinite AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {A₀ : CompactSupport.Action (decomp w) M}
    {D : CompactSupport.Action (decomp w) (Mu K p b)}

open SinglePlace.Induction SinglePlace.OrdinaryGrading

/-- The sharp upper bound on every p-adic completion, without a reciprocity
hypothesis. The exceptional character is precisely the cyclotomic character. -/
theorem local_estimate (v : PointAt K p)
    {χ : decomp v.w →* ℤ_[p]} (hc : Continuous χ) (hne : χ ≠ canonical v.w p) :
    letI := structureMap v
    estimate K χ (Module.finrank ℚ_[p] (localField v) + 1) := by
  letI := structureMap v
  have h := estimate_actual Single.normalizedSymbols.complete v.above hc hne
  rw [localDegree,if_pos v.char,← local_degree v] at h
  exact h

lemma compact_norm [CompactSpace G] {χ : G →* ℚ_[p]} (hc : Continuous χ) (g : G) :
    ‖χ g‖ ≤ 1 := by
  obtain ⟨c,hc⟩ := (isCompact_range hc.norm).bddAbove
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt c h
  have he : ‖χ (g^n)‖ ≤ c := hc ⟨g^n,rfl⟩
  rw [map_pow,norm_pow] at he
  exact not_le_of_gt hn he

lemma compact_lift [CompactSpace G] {χ : G →* ℚ_[p]} (hc : Continuous χ) :
    ∃ δ : G →* ℤ_[p], Continuous δ ∧ ∀ g, (δ g : ℚ_[p]) = χ g := by
  let δ : G →* ℤ_[p] := {
    toFun := fun g ↦ ⟨χ g,compact_norm hc g⟩
    map_one' := PadicInt.ext (map_one χ)
    map_mul' := fun g h ↦ PadicInt.ext (map_mul χ g h) }
  exact ⟨δ,hc.subtype_mk (compact_norm hc),fun _ ↦ rfl⟩

end BUFM.PositiveBG.Signed.LocalBound
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue

open scoped NumberField
open GlobalBrauer GlobalBrauer.Fibre Completions Primes.Catalogue Primes.Catalogue.FinalArrow
open CompactSecond.Infinite AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {A₀ : CompactSupport.Action (decomp w) M}
    {D : CompactSupport.Action (decomp w) (Mu K p b)}

open SinglePlace.Induction SinglePlace.OrdinaryGrading

lemma ratio_lift (v : PointAt K p) {a b : decomp v.w →* ℚ_[p]}
    (ha : Continuous a) (hb : Continuous b) (c : decomp v.w → ℚ_[p])
    (hc : ∀ g, b g * c g = 1)
    (hn : ∃ g, a g * c g ≠ (canonical v.w p g : ℚ_[p])) :
    letI := structureMap v
    ∃ χ : decomp v.w →* ℤ_[p],
      (∀ g, a g * c g = (χ g : ℚ_[p])) ∧
      estimate K χ (Module.finrank ℚ_[p] (localField v)+1) := by
  haveI := compact_decomp v.w
  letI := structureMap v
  let r : decomp v.w →* ℚ_[p] := {
    toFun := fun g ↦ a g * b g⁻¹
    map_one' := by simp
    map_mul' := fun g h ↦ by simp only [map_mul,mul_inv_rev]; ring }
  have he (g : decomp v.w) : a g * c g = r g := by
    change a g * c g = a g * b g⁻¹
    have hh : b g⁻¹ * b g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    rw [show c g = b g⁻¹ from (left_inv_eq_right_inv hh (hc g)).symm]
  have h : Continuous r := ha.mul (hb.comp continuous_inv)
  obtain ⟨χ,hχ,hv⟩ := compact_lift h
  refine ⟨χ,fun g ↦ (he g).trans (hv g).symm,local_estimate v hχ ?_⟩
  intro heq
  obtain ⟨g,hg⟩ := hn
  exact hg ((he g).trans (by rw [← hv,heq]))

end BUFM.PositiveBG.Signed.LocalBound
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue

open scoped NumberField
open GlobalBrauer GlobalBrauer.Fibre Completions Primes.Catalogue Primes.Catalogue.FinalArrow
open CompactSecond.Infinite AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {A₀ : CompactSupport.Action (decomp w) M}
    {D : CompactSupport.Action (decomp w) (Mu K p b)}

open SinglePlace.Induction SinglePlace.OrdinaryGrading Matrix Module
universe w'
attribute [local instance] structureMap
variable {R : Type v} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {E : Type w'} [Field E] [Algebra ℚ_[p] E]
    {σ : R →ₐ[ℚ_[p]] E} {O : Subring E} {φ ψ : R →ₐ[ℚ_[p]] R}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem local_matrix (v : PointAt K p)
    {ρ : decomp v.w → Matrix ι ι ℚ_[p]}
    {α : decomp v.w → R →ₐ[ℚ_[p]] R} {β : decomp v.w → E →ₐ[ℚ_[p]] E}
    {κ : localField v →ₐ[ℚ_[p]] E} {n : ι → ℕ} {t : ι → Rˣ}
    {d : ι → decomp v.w →* ℚ_[p]}
    (P : PeriodFacts σ O φ ψ α β κ)
    (hr : ∀ g h, ρ (g*h) = ρ g * ρ h)
    (hc : ∀ j k, Continuous (fun g ↦ ρ g j k))
    (hu : weight_condition ρ n)
    (hd : ∀ i g, d i g * ρ g i i = 1) (hct : ∀ i, Continuous (d i))
    (he : ∀ i g, α g (t i).val = algebraMap ℚ_[p] R (d i g) * (t i).val)
    (ht : ∀ i j, n j < n i →
      let x := (↑((t i)⁻¹) : R) * (t j).val
      σ x ∉ O ∧ ∃ a : ℚ_[p], a ≠ 1 ∧ ψ x = algebraMap ℚ_[p] R a * x)
    (hn : ∀ i j, n j < n i → ∃ g, d i g * ρ g j j ≠ (canonical v.w p g : ℚ_[p])) :
    ∃ T : Matrix ι ι R, IsUnit T ∧ ∀ j, good_column ρ n α t j (fun i ↦ T i j) := by
  haveI := compact_decomp v.w
  haveI := SinglePlace.OrdinaryGrading.finite v
  exact period_matrix (K:=K) P (t:=t) (d:=d)
    ⟨hr,hc,hu,hd,hct,he,ht,fun i j h ↦
      ratio_lift v (hct i) (hct j) (fun g ↦ ρ g j j) (hd j) (hn i j h)⟩

end BUFM.PositiveBG.Signed.LocalBound
end



#print axioms BUFM.PositiveBG.Signed.LocalBound.local_estimate

#print axioms BUFM.PositiveBG.Signed.LocalBound.local_matrix

