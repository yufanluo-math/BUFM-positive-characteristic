import SubobjectPeriods

/-! # Crystalline dimension at a completion from a period basis in an ambient representation -/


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


namespace Ordinary
open BUFM.PositiveBG.Signed.LocalBound

theorem fixed_integral (P : FilteredAmbient.{u} D t) (hs : senRational) (hf : completedFixed p)
    (L : IntermediateField ℚ_[p] (A p)) [FiniteDimensional ℚ_[p] L] (x : P.V.Y)
    (hx : ∀ g ∈ L.fixingSubgroup, P.ρ g x = x) : IsIntegral ℚ_[p] x := by
  by_cases h : x = 0
  · rw [h]
    exact isIntegral_zero
  obtain ⟨y,hy,_⟩ := P.invariant_unit hs L x h hx
  obtain ⟨z,hz⟩ := hf L (P.θ y) (P.invariant_residue L y (fun g _ ↦ by rw [hy,hx]; assumption))
  have hint : IsIntegral ℚ_[p] (P.θ y) := by
    rw [←hz]
    exact (Algebra.IsIntegral.isIntegral (R:=ℚ_[p]) z.val).map (residueEmbedding p)
  obtain ⟨q,hq,he⟩ := hint
  rw [←aeval_def,aeval_algHom_apply] at he
  refine ⟨q,hq,?_⟩
  rw [←aeval_def]
  by_contra hn
  have hqf (g : G p) (hg : g ∈ L.fixingSubgroup) : P.ρ g (aeval x q) = aeval x q := by
    rw [←aeval_algHom_apply,hx g hg]
  obtain ⟨b,hb,h₀⟩ := P.invariant_unit hs L _ hn hqf
  have hby : b = aeval y q := by
    apply Subtype.ext
    change b.val = P.O.val (aeval y q)
    rw [hb,←aeval_algHom_apply]
    exact congrArg (fun r ↦ aeval r q) hy.symm
  exact h₀ (hby.symm ▸ he)

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end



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


namespace Ordinary
open BUFM.PositiveBG.Signed.LocalBound

open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
attribute [local instance] structureMap
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
  (d : Position v) {M : Frobenii}

abbrev upstairs (h : Rational.Laws B) : B.R →ₐ[ℚ_[p]] (localPeriods h d).R :=
  (copy ℚ_[p] B.R).symm.toAlgHom

variable {I : Type v} [Fintype I] [DecidableEq I] {r : decomp v.w → Matrix I I ℚ_[p]}

theorem lift_period_basis (h : Rational.Laws B) {T : Matrix I I B.R} (ht : IsUnit T)
    (hs : ∀ g, (r g).map (algebraMap ℚ_[p] B.R) * T.map (B.σ (d.lift g)).toAlgHom.toRingHom = T) :
    let U := T.map (upstairs d h).toRingHom
    IsUnit U ∧ ∀ g, (r g).map (algebraMap ℚ_[p] (localPeriods h d).R) *
      U.map ((localPeriods h d).σ g).toAlgHom.toRingHom = U := by
  let j := (upstairs d h).toRingHom
  refine ⟨ht.map j.mapMatrix,fun g ↦ ?_⟩
  have hx := congrArg (fun X : Matrix I I B.R ↦ X.map j) (hs g)
  dsimp only at hx
  rw [Matrix.map_mul] at hx
  have hj : ((r g).map (algebraMap ℚ_[p] B.R)).map j =
      (r g).map (algebraMap ℚ_[p] (localPeriods h d).R) :=
    Matrix.ext fun _ _ ↦ (upstairs d h).commutes _
  rw [hj] at hx
  exact hx

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end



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


namespace Ordinary
open BUFM.PositiveBG.Signed.LocalBound

open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
attribute [local instance] structureMap
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
  (d : Position v) {M : Frobenii}

variable {I : Type v} [Fintype I] [DecidableEq I] {r : decomp v.w → Matrix I I ℚ_[p]}
  {W : Type u} [AddCommGroup W] [Module ℚ_[p] W]
  {E : Type w} [AddCommGroup E] [Module ℚ_[p] E]

theorem dimension_at (h : Rational.Laws B) (P : FilteredAmbient.{u} D t)
    (hs : senRational) (hf : completedFixed p)
    [FiniteDimensional ℚ_[p] W] (b : decomp v.w → W →ₗ[ℚ_[p]] W)
    (f : W →ₗ[ℚ_[p]] (I → E)) (hi : Function.Injective f)
    (hc : ∀ g x i, f (b g x) i = ∑ l, r g i l • f x l)
    {T : Matrix I I B.R} (ht : IsUnit T)
    (hp : ∀ g, (r g).map (algebraMap ℚ_[p] B.R) * T.map (B.σ (d.lift g)).toAlgHom.toRingHom = T) :
    finrank (localPeriods h d).F ((localPeriods h d).invariantsUnder b) = finrank ℚ_[p] W := by
  let m : B.R →ₐ[ℚ_[p]] P.V.Y := ⟨P.V.ι,P.V.on_scalars⟩
  let j : (localPeriods h d).R →ₐ[ℚ_[p]] P.V.Y := m.comp (copy ℚ_[p] B.R).toAlgHom
  have he : Function.Injective j := P.V.injective.comp (copy ℚ_[p] B.R).injective
  let τ := fun g ↦ (P.ρ (d.lift g)).toAlgHom.toRingHom
  obtain ⟨ht',hp'⟩ := lift_period_basis d h ht hp
  refine Subobjects.dimension_of_embedding (localPeriods h d) j (τ:=τ) he
    (fun g x ↦ (P.onC (d.lift g) x.down).symm) ?_ b f hi hc ht' hp'
  intro z hz
  letI := d.i.finite
  apply fixed_integral P hs hf d.i.F z
  intro g hg
  obtain ⟨u,rfl⟩ := d.onto g (fun a ↦
    (IntermediateField.mem_fixingSubgroup_iff d.i.F g).mp hg a.val a.property)
  exact hz u

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end



#print axioms BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary.dimension_at

#print axioms BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary.fixed_integral

