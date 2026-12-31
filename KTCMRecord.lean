import KTCMDiscriminant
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

open LocalBase
variable (d : FiniteReciprocity.{u})

/-- Local norm symbols with the unique global parity relation retained. -/
structure Record where
  finite : Place B.realField → CompactSupport.Circle
  real : (B.realField →+* ℝ) → CompactSupport.Circle
  limit : ∃ S : Finset (Place B.realField), (∀ v ∉ S, finite v = 0) ∧
    (∑ v ∈ S, finite v) + ∑ σ, real σ = 0
  places : ∀ v, 2 • finite v = 0 ∧ (finite v ≠ 0 → B.fixedAbove v)
  signs : ∀ σ, 2 • real σ = 0

theorem record_ext {a b : B.Record} :
    a = b ↔ (∀ v, a.finite v = b.finite v) ∧ ∀ σ, a.real σ = b.real σ := by
  constructor
  · rintro rfl; exact ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩
  rintro ⟨hf,hr⟩
  cases a; cases b
  congr
  · exact funext hf
  exact funext hr

def entry (x : B.realFieldˣ) : B.Record where
  finite v := B.symbol d v (localization v x)
  real σ := B.sign σ x
  limit := by
    let ht := support d B.realField (B.character.value x)
    let S := ht.toFinset
    have hs (v : Place B.realField) (hv : v ∉ S) :
        B.symbol d v (localization v x) = 0 := by
      rw [B.symbol_value]
      exact by_contra fun hn ↦ hv (ht.mem_toFinset.mpr hn)
    exact ⟨S,hs,((B.admissible d _ _ hs).mp ⟨x,fun _ ↦ rfl,fun _ ↦ rfl⟩).2.2⟩
  places v := (B.allowed_iff d v _).mp ⟨localization v x,rfl⟩
  signs σ := real_period _ _

theorem entry_onto : Function.Surjective (B.entry d) := by
  intro a
  obtain ⟨S,hs,h⟩ := a.limit
  obtain ⟨x,hf,hr⟩ := (B.admissible d _ _ hs).mpr ⟨a.places,a.signs,h⟩
  exact ⟨x,(B.record_ext).mpr ⟨hf,hr⟩⟩

theorem entry_eq (x y : B.realFieldˣ) :
    B.entry d x = B.entry d y ↔
      ∃ a : Lˣ, unitNorm B.star a * inc B.realField L x = inc B.realField L y :=
  B.record_ext.trans (B.norm_dependency d x y).symm

#print axioms entry_eq
#print axioms entry_onto
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
