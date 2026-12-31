import KTCMTwisted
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

def presents (T : B.Invariants hg h) (t : GL ι L) : Prop :=
  ∃ u : GL ι L, unitsAt g (B.assemble hg h (B.coeff hg h d T)) = form B.star u ∧ t = u*g*u⁻¹

theorem compare_presentations {T S : B.Invariants hg h} {t s : GL ι L}
    (ht : B.presents hg h d T t) (hs : B.presents hg h d S s) :
    T = S ↔ ∃ v ∈ subgroup B.star ι, v * t * v⁻¹ = s := by
  obtain ⟨x,hx,rfl⟩ := ht
  obtain ⟨y,hy,rfl⟩ := hs
  have he := B.classify_unitary hg h d _ _ hx hy
  rwa [B.coeff_table,B.coeff_table] at he

theorem full_unitary {t : GL ι L} (ht : t ∈ subgroup B.star ι)
    (e : t.val.charpoly = g.val.charpoly) :
    ∃! T : B.Invariants hg h, B.presents hg h d T t := by
  obtain ⟨u,a,ha,hu,rfl⟩ := stable_unitary B.involutive hg h ht e
  obtain ⟨x,rfl⟩ := (B.fixed_classes hg h a).mp ha
  let T := B.table hg h d x
  have ht' : B.presents hg h d T (u*g*u⁻¹) := by
    have h₁ := (B.table_eq hg h d x (B.coeff hg h d T)).mp (B.coeff_table hg h d T).symm
    obtain ⟨z,hz,he⟩ := (related_iff B.involutive hg h).mp h₁
    refine ⟨u*z⁻¹,?_,?_⟩
    · rw [← he,hu,form,form,_root_.mul_inv_rev,inv_inv,compose_action]
    rw [show u*z⁻¹*g*(u*z⁻¹)⁻¹ = u*(z⁻¹*g*z)*u⁻¹ by group,
      mul_assoc z⁻¹,← hz.eq,inv_mul_cancel_left]
  refine ⟨T,ht',fun S hS ↦ ?_⟩
  exact (B.compare_presentations hg h d hS ht').mpr ⟨1,Subgroup.one_mem _,by group⟩

theorem occurs {p : GL ι L} {α : L} (hp : pencil B.star α g p)
    (T : B.Invariants hg h) :
    contributes B.star α (B.representative hg h d p T) ↔ ∃ t, B.presents hg h d T t := by
  rw [representative,twist,contributes_iff B.involutive hg h hp (B.fixed_assemble hg h _)]
  exact ⟨fun ⟨x,hx⟩ ↦ ⟨_,x,hx,rfl⟩,fun ⟨_,x,hx,_⟩ ↦ ⟨x,hx⟩⟩

#print axioms full_unitary
#print axioms occurs
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
