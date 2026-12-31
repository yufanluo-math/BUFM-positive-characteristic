import CoreBatch19240
import CoreBatch19249
import CoreBatch10564




set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 290000
variable {p : ℕ} [Fact p.Prime]
open BUFM.Periods.Truncated
namespace Radicals.Tilt
open IsLocalRing
attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants
namespace Division.Fontaine.LT
open BUFM.PositiveBG.Specialization.NormExtension UniformSpace
open BUFM.Periods.DivisionTower
open Fundamental BUFM.Periods

attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image
attribute [local instance] wint aint
open BUFM.Periods.FilteredDescent BUFM.Periods.SeriesRing
set_option maxHeartbeats 4800000
set_option maxRecDepth 6800

open BUFM.Periods.Specializations Filter

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
attribute [local instance] crystallineAlg cpBase perAlg
set_option maxHeartbeats 5900000
set_option maxRecDepth 10500
variable (Z : Frobenii) (hs : RationalSen.tensorCriterion) (hs' : senRational)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p)
    (h : Tilt.input (packageOf.{u} Z))

theorem domain_actual (p : ℕ) [Fact p.Prime] : IsDomain ((actual.{u} Z hs hf h).family.base.rings.periods.cris p).R :=
  inferInstanceAs (IsDomain (Bcris p))

attribute [local instance] domain_actual
theorem eigen_member (a : Acris p) (ha : frobA p a=(p:Acris p)*a) :
    (actualData.{u} Z hs hs' hf h p).ray.E
      (landing.{u} Z hs hs' hf h p (toPlus p a)) := by
  let T := actualData.{u} Z hs hs' hf h p
  refine ⟨T.j a,?_,?_⟩
  · rw [T.frobenius,ha,map_mul,map_natCast]
  exact (actual_eval.{u} Z hs hs' hf h _).trans (landing_val.{u} Z hs hs' hf h (toPlus p a)).symm

def actualBridge (p : ℕ) [Fact p.Prime] :
    (actualData.{u} Z hs hs' hf h p).ray.Bridge p (disk p) (Acris p) where
  F := (frobA p).toRingHom
  θ := residueA p
  J := readJet p
  ρ := (landing.{u} Z hs hs' hf h p).toRingHom.comp (toPlus p)
  γ := res p (compares_T p).symm.choose.val
  ng := ((compares_T p).symm.choose.isUnit.map (res p)).ne_zero
  eigen := fun {a} ↦ eigen_member.{u} Z hs hs' hf h a
  residue a := landing_res.{u} Z hs hs' hf h _
  surj := by
    intro x
    obtain ⟨w,hw⟩ := x.property
    exact ⟨input p w,(residue_input w).trans (Subtype.ext hw)⟩
  lift_t := ⟨integralT p,land_T.{u} Z hs hs' hf h _⟩
  divide := fun {x} ↦ (actualData.{u} Z hs hs' hf h p).divides x
  read := by
    rintro a b ⟨y,hy,hb⟩
    let j := landing.{u} Z hs hs' hf h p
    let u := (compares_T p).symm.choose
    have he : toPlus p (integralT p)*u.val=inside p (ξ p) := (compares_T p).symm.choose_spec
    refine ⟨j (u.val*y),?_,?_⟩
    · change j (toPlus p a)= (⟨_,_⟩:(actualW.{u} Z hs hs' hf h p).O)*_
      rw [hy,←he,mul_assoc,map_mul j]
      dsimp only [j]
      rw [land_T]
    change (actualW.{u} Z hs hs' hf h p).θ (j _)=_
    dsimp only [j]
    rw [landing_res,map_mul,hb]


end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end
