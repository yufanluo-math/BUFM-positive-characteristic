import CoreBatch10844
import CoreBatch10801





/-! # One rational comparison per coefficient place -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}


open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil


open Rational.Logarithm.Change.AttachedParameter
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000


open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule

/-- At the reference prime use just one local module, over one coefficient
field, compared on ordinary semisimplifications. -/
def OnePeriod (Φ : Rational.PeriodRings) (R : LocalWeil.Reciprocity P)
    (W : Spectra.{u}) (π : (W.systems K (Fintype.card ι)).Rep)
    (c : Coefficient.Comparison V.D) (t : GK K →* GL ι (Closure V.D)) : Prop :=
  letI := fieldStructure V
  ∀ (v : Place K) (e₀ : Primes.below v = p),
    let y := reference v
    ∃ (L : PeriodModule (Φ.log p) y e₀ ((indexed t).comp (decomp y.w).subtype))
      (M : L.WeilOperators),
      Isobaric.WeilFactors.Same M.object
        (ofMatrix (complexAction R c.j ((W.systems K _).finitePart π) y))

theorem OnePeriod.referencePeriods (h : OnePeriod Φ R W π c t) :
    ReferencePeriods Φ R W π c t := by
  letI := fieldStructure V
  intro v hv E hE _
  obtain ⟨L,M,ht⟩ := h v hv
  exact ⟨(reference v).φ,(reference v).frob,L.enlarge_traces E (M.comparison ht)⟩

end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end
