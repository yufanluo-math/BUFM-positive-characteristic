import CoreBatch18102
import CoreBatch10680





/-! # The fundamental exact sequence for the constructed Frobenius at every prime -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 4500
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

open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt

attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

open BUFM.Periods.GhostLifts

namespace Fontaine
open BUFM.Periods

attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image
open BUFM.Periods.FiniteFiltration


attribute [local instance] crystallineAlg

namespace Fundamental

theorem comparison (p : ℕ) [Fact p.Prime] :
    FiniteFiltration.Context p (Subring.inclusion (integral_le p)) (Bcris p).subtype
      (Odr p) (intoDR p) (restriction p) (constructed p).φ (integralT p) where
  inj := fun _ _ h ↦ Subtype.ext (congrArg (Bcris p).subtype h)
  val _ := rfl
  positive := positive_scalars p
  intertwine _ := rfl
  eigen := integral_eigen _ follows
  unit := SeriesRing.t_unit (tate_in_A p) (tate_ne p)
  represent x := by
    obtain ⟨n,h⟩ := x.property
    refine ⟨n,⟨_,h⟩,Subtype.ext ?_⟩
    simp only [Subring.coe_mul,Subring.coe_pow]
    rfl

theorem proved : FundamentalSequence := by
  intro p hp
  have h := comparison p
  constructor
  · intro x
    constructor
    · intro e
      have he : (constructed p).φ x.val = x.val := sub_eq_zero.mp e
      obtain ⟨a,ha⟩ := h.fixed ((toA p).comp (scalars p))
        (fun z ↦ Subtype.ext (integral_map_base z).symm) eigenspace x.val x.property he
      exact ⟨a,Subtype.ext ha⟩
    rintro ⟨a,rfl⟩
    exact sub_eq_zero.mpr ((constructed p).φ.commutes a)
  intro x
  obtain ⟨y,hy,he⟩ := h.onto integral_onto x
  exact ⟨⟨y,hy⟩,he⟩

end Fundamental


#check Fundamental.proved


end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end
