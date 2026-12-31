import KTCMFiniteImage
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

variable {v : Place B.realField} {w : Place L} (hv : ConjugateArtin.Over B.rational w w)
    (hw : Reduction.below B.realField w = v)

theorem norm_lift (z : Locals w) :
    LocalBase.lift hw (localNorm hw z) = z * Fundamental.shift hv z := by
  let s : D B.realField w := ⟨B.invol,hv⟩
  have hs : s ≠ 1 := fun h ↦ B.nontrivial (congrArg Subtype.val h)
  have hD : (Finset.univ : Finset (D B.realField w)) = {1,s} := by
    symm
    apply Finset.eq_univ_iff_forall.mpr
    intro k
    rw [Finset.mem_insert,Finset.mem_singleton]
    have he := Finset.mem_univ k.val
    rw [B.all_aut,Finset.mem_insert,Finset.mem_singleton] at he
    exact he.imp (fun t ↦ Subtype.ext t) (fun t ↦ Subtype.ext t)
  rw [LocalBase.norm_formula,hD,Finset.prod_insert (by simp [hs.symm]),Finset.prod_singleton]
  have he : Fundamental.shift (fixes (1 : D B.realField w)) z = z := by
    letI := (LocalBase.incl hw).toAlgebra
    exact Units.ext (DFunLike.congr_fun (map_one (LocalBase.action hw)) z.val)
  rw [he]

include hw in
theorem symbol_norm (x : B.realFieldˣ) :
    B.symbol d v (localization v x) = 0 ↔
    ∃ z : (FractionRing (O w))ˣ, atField w (inc B.realField L x).val = z.val * fieldShift hv z.val := by
  rw [B.local_zero d hw]
  have he (z : (FractionRing (O w))ˣ) :
      localNorm hw z = localization v x ↔
      atField w (inc B.realField L x).val = z.val * fieldShift hv z.val := by
    rw [← (LocalBase.lift_injective hw).eq_iff,B.norm_lift hv hw,
      show LocalBase.lift hw (localization v x) = localization w (inc B.realField L x)
        from Units.ext (LocalBase.incl_global hw _)]
    exact ⟨fun h ↦ congrArg Units.val h.symm,fun h ↦ Units.ext h.symm⟩
  exact exists_congr he

#print axioms symbol_norm
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
