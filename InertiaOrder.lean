import CoreBatch10869



/-! # The valuation of a period fixed by rational inertia -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 560000
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
attribute [local instance] cpBase
attribute [local instance] Ambient.base
attribute [local instance] FilteredAmbient.valuation FilteredAmbient.complete FilteredAmbient.fractions
namespace FilteredAmbient
variable (P : FilteredAmbient.{u} D t)


theorem inertia_order (hs : senRational) (x : P.V.Y) (hx : x ≠ 0)
    (h : ∀ g, Inertia g → P.ρ g x = x) :
    ∃ y : P.O, y.val = x ∧ P.θ y ≠ 0 := by
  obtain ⟨n,y,hy,he⟩ := AlgebraicSection.order P.O P.θ P.onto P.generator x hx
  have hn : n = 0 := by
    by_contra hn
    refine hy (Unprojected.Total.vanishing_here hs (standardCp p) ⊥ inferInstance
      (-n) (neg_ne_zero.mpr hn) (P.θ y) ?_)
    intro g _ hg
    exact P.leading_action he g (h g hg)
  rw [hn,zpow_zero,one_mul] at he
  exact ⟨y,he,hy⟩

theorem inertia_reduction (y : P.O) (h : ∀ g, Inertia g → P.ρ g y.val = y.val) :
    ∀ g, Inertia g → operation (standardCp p) g (P.θ y) = P.θ y := by
  intro g hg
  obtain ⟨u,hu,hθ⟩ := P.onPlus g y
  have he : u = y := Subtype.ext (hu.trans (h g hg))
  exact hθ.trans (congrArg P.θ he)

theorem inertia_zero (hs : senRational) (y : P.O)
    (h : ∀ g, Inertia g → P.ρ g y.val = y.val) (hz : P.θ y = 0) : y.val = 0 := by
  by_contra hy
  obtain ⟨z,he,hn⟩ := P.inertia_order hs _ hy h
  exact hn ((congrArg P.θ (Subtype.ext he : z = y)).trans hz)

end FilteredAmbient
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end
