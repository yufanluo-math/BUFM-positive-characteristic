import KTCMImage
import KTHermDet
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

open scoped ComplexOrder
open BUFM.Jacquet.Transpose.DefiniteForm


theorem determinant_fixed (T : B.Invariants hg h) :
    ∃ a : B.realFieldˣ, inc B.realField L a = GeneralLinearGroup.det (B.metric hg h d T) := by
  rw [← B.fixed_unit]
  have he := bar_apply B.involutive hg h (B.assemble hg h (B.coeff hg h d T))
  rw [B.fixed_assemble] at he
  have hh : (B.metric hg h d T).val = adj B.star (B.metric hg h d T).val := congrArg Units.val he
  apply Units.ext
  exact (adj_det _).symm.trans (congrArg Matrix.det hh.symm)

def detInvariant (T : B.Invariants hg h) : B.realFieldˣ :=
  (B.determinant_fixed hg h d T).choose

theorem detInvariant_eq (T : B.Invariants hg h) :
    inc B.realField L (B.detInvariant hg h d T) = GeneralLinearGroup.det (B.metric hg h d T) :=
  (B.determinant_fixed hg h d T).choose_spec

theorem determinant_positive {T : B.Invariants hg h} (hp : B.positive hg h T)
    (σ : B.realField →+* ℝ) : B.sign σ (B.detInvariant hg h d T) = 0 := by
  rw [B.sign_zero]
  obtain ⟨e,he⟩ := B.extendReal σ
  have ht := B.positive_tuple hg h d (B.coeff hg h d T) (by rw [B.coeff_table]; exact hp)
  have hh := value_positive h ht e
  have hh' : 0 < e (inc B.realField L (B.detInvariant hg h d T)).val := by
    rw [B.detInvariant_eq]
    exact hh
  change 0 < e (algebraMap B.realField L (B.detInvariant hg h d T).val) at hh'
  rw [he] at hh'
  exact (Complex.pos_iff.mp hh').1

#print axioms determinant_positive
end ImaginaryField
end BUFM.PositiveBG.GlobalBrauer.RelativeSymbols
end
