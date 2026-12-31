import KTCMRegular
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

open Matrix BUFM.PositiveBG.Hermitian BUFM.PositiveBG.Hermitian.Twisted
universe t
variable {ι : Type t} [Fintype ι] [DecidableEq ι] {g : GL ι L}
    (hg : g ∈ subgroup B.star ι) (h : g.val.charpoly.Separable)

variable (d : FiniteReciprocity.{u})

def coeff (T : B.Invariants hg h) : B.Tuple hg h :=
  (B.table_onto hg h d T).choose

theorem coeff_table (T : B.Invariants hg h) :
    B.table hg h d (B.coeff hg h d T) = T := (B.table_onto hg h d T).choose_spec

def representative (p : GL ι L) (T : B.Invariants hg h) : GL ι L :=
  B.twist hg h p (B.coeff hg h d T)

variable {p : GL ι L} {α : L}

theorem rep_norm (hp : pencil B.star α g p) (T : B.Invariants hg h) :
    Twisted.norm B.star (B.representative hg h d p T) = g :=
  (parameterize B.involutive hg h hp _).mpr ⟨_,B.fixed_assemble hg h (B.coeff hg h d T),rfl⟩

theorem rep_conj (hp : pencil B.star α g p) (T S : B.Invariants hg h) :
    (∃ u : GL ι L, action B.star u (B.representative hg h d p T) =
      B.representative hg h d p S) ↔ T = S := by
  rw [representative,representative,← B.classify_twist hg h d hp,B.coeff_table,B.coeff_table]

theorem full_twisted (hp : pencil B.star α g p)
    {δ : GL ι L} (e : (Twisted.norm B.star δ).val.charpoly = g.val.charpoly) :
    ∃! T : B.Invariants hg h, ∃ u : GL ι L, action B.star u (B.representative hg h d p T) = δ := by
  obtain ⟨w,a,ha,rfl⟩ := stable_twisted B.involutive hg h hp e
  obtain ⟨x,rfl⟩ := (B.fixed_classes hg h a).mp ha
  let T := B.table hg h d x
  have ht : ∃ u : GL ι L, action B.star u (B.representative hg h d p T) =
      action B.star w (p * unitsAt g (B.assemble hg h x)) := by
    obtain ⟨z,hz⟩ := (B.classify_twist hg h d hp (B.coeff hg h d T) x).mp (B.coeff_table hg h d T)
    exact ⟨w*z,by rw [compose_action,representative,hz]; rfl⟩
  refine ⟨T,ht,?_⟩
  rintro S ⟨v,hv⟩
  obtain ⟨u,hu⟩ := ht
  exact (B.rep_conj hg h d hp S T).mp
    ⟨u⁻¹*v,by rw [compose_action,hv,← hu,← compose_action,inv_mul_cancel,identity_action]⟩

#print axioms full_twisted
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
