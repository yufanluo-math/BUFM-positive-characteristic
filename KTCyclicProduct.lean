import CoreBatch18126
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
local notation "QZ" => CompactSupport.Circle
variable {H : Type u} [CommGroup H] {q : GK K →* H} {m : ℕ} [NeZero m]
    {S : Finset (Place K)} {f : Place K → QZ}


theorem total (d : FiniteReciprocity.{u}) (hq : IsLocallyConstant q)
    (i : H ≃* Multiplicative (ZMod m)) (x : Kˣ) :
    read i (ideleSymbol d.every.theorems.fields.allFields hq (diagonal K x)) +
      (∑ σ : K →+* ℝ, realAt σ ((charOf hq i).value x)) = 0 := by
  let a := (charOf hq i).value x
  let T := (support d K a).toFinset
  have hs (v : Place K) (hv : v ∉ T) : finiteAt d v a = 0 := by
    by_contra hn
    exact hv ((support d K a).mem_toFinset.mpr hn)
  exact (congrArg (· + _) (sum_finite d hq i x hs).symm).trans (product_formula d a hs)

def Allowed (d : FiniteReciprocity.{u}) (hq : IsLocallyConstant q)
    (i : H ≃* Multiplicative (ZMod m)) (v : Place K) (r : QZ) : Prop :=
  ∃ t : Locals v, read i (localValue d.every.theorems.fields.allFields hq v t) = r

theorem finite_data (d : FiniteReciprocity.{u}) (hq : IsLocallyConstant q)
    (i : H ≃* Multiplicative (ZMod m)) (hs : ∀ v ∉ S, f v = 0)
    (he : ∀ v ∈ S, Allowed d hq i v (f v)) :
    ∃ t : Ideles K, (∀ v, read i (localValue d.every.theorems.fields.allFields hq v
        (Fundamental.localPart v t)) = f v) ∧
      read i (ideleSymbol d.every.theorems.fields.allFields hq t) = ∑ v ∈ S, f v := by
  let P := d.every.theorems.fields.allFields
  unfold Allowed at he
  choose a ha using fun v : ↥S ↦ he v v.property
  let t := combine S a
  have hx (v : Place K) : read i (localValue P hq v (Fundamental.localPart v t)) = f v := by
    by_cases hv : v ∈ S
    · let w : ↥S := ⟨v,hv⟩
      rw [show Fundamental.localPart v t = a w from combine_here a w]
      exact ha w
    rw [show Fundamental.localPart v t = 1 from combine_support a hv,map_one,read_one,hs v hv]
  refine ⟨t,hx,?_⟩
  change read i (∏ᶠ v, localValue P hq v (Fundamental.localPart v t)) = _
  rw [finprod_eq_prod_of_mulSupport_subset _ (s:=S),read_prod]
  · exact Finset.sum_congr rfl (fun v _ ↦ hx v)
  intro v hv
  by_contra hn
  exact hv ((read_zero i _).mp ((hx v).trans (hs v hn)))

#print axioms finite_data
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
