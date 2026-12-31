import KTCyclicProduct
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
variable {H : Type u} [CommGroup H] {q : GK K →* H} {m : ℕ} [NeZero m]
    {S : Finset (Place K)} {f : Place K → CompactSupport.Circle}


def Imaginary (q : GK K →* H) : Prop :=
  ∀ (σ : K →+* ℝ) (c : GK K), RealLift (realEmb σ) c → q c ≠ 1

theorem parity [Finite H] (d : FiniteReciprocity.{u}) (hq : IsLocallyConstant q)
    (ho : Function.Surjective q) (hi : Imaginary q)
    (i : H ≃* Multiplicative (ZMod m)) (g : (K →+* ℝ) → CompactSupport.Circle)
    (hs : ∀ v ∉ S, f v = 0) (he : ∀ v ∈ S, Allowed d hq i v (f v)) (hg : ∀ σ, 2 • g σ = 0) :
    (∃ x : Kˣ, (∀ v, finiteAt d v ((charOf hq i).value x) = f v) ∧
      ∀ σ, realAt σ ((charOf hq i).value x) = g σ) ↔ (∑ v ∈ S, f v) + ∑ σ, g σ = 0 := by
  constructor
  · rintro ⟨x,hx,hx'⟩
    rw [← funext hx,← funext hx']
    exact product_formula d _ fun v hv ↦ (hx v).trans (hs v hv)
  intro hz
  have h : Wide d ∅ 0 q := ⟨hq,ho,fun _ hv ↦ by simp at hv,hi⟩
  let P := d.every.theorems.fields.allFields
  obtain ⟨t,ht,ht'⟩ := finite_data d hq i hs he
  obtain ⟨x,hx⟩ := prescribe_real h i g hg
  have hp := total d hq i x
  simp only [hx] at hp
  have hm : ideleSymbol P hq (t / diagonal K x) = 1 := by
    rw [map_div,div_eq_one]
    apply read_injective i
    apply add_right_cancel (b:=∑ σ, g σ)
    rw [ht']
    exact hz.trans hp.symm
  obtain ⟨y,hy,hy'⟩ := principal_values h hm
  refine ⟨y*x,?_,?_⟩
  · intro v
    rw [read_at d hq i,map_mul,map_mul,hy',map_div,Fundamental.local_principal,
      map_div,div_mul_cancel]
    exact ht v
  intro σ
  rw [Character.value_mul,map_add,hx,read_real hq i (lift_exists σ).choose_spec,if_pos (hy σ),
    zero_add]

#print axioms parity
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
