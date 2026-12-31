import CoreBatch19189
import CoreBatch19225
import CoreBatch18102
import CoreBatch10564
import CoreBatch10687
import CoreBatch19198
import CoreBatch10692


-- JTransport
section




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

abbrev landing (p : ℕ) [Fact p.Prime] : Odr p ≃+* (actualW.{u} Z hs hs' hf h p).O :=
  ((datum p).imageEquiv (ident p)).symm.trans ((datum p).imageEquiv (carried.{u} Z p))

theorem landing_res (y : Odr p) :
    (actualW.{u} Z hs hs' hf h p).θ (landing.{u} Z hs hs' hf h p y) = res p y :=
  (datum p).residue_image (carried.{u} Z p) _

theorem landing_val (y : Odr p) :
    (landing.{u} Z hs hs' hf h p y).val=carried.{u} Z p y.val := by
  obtain ⟨z,rfl⟩ := ((datum p).imageEquiv (ident p)).surjective y
  unfold landing
  rw [RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
  rfl

theorem compares_T (p : ℕ) [Fact p.Prime] :
    Associated (inside p (ξ p)) (toPlus p (integralT p)) :=
  Fundamental.parameters p

theorem land_T (p : ℕ) [Fact p.Prime] :
    let W := actualW.{u} Z hs hs' hf h p
    landing.{u} Z hs hs' hf h p (toPlus p (integralT p))=(⟨W.t,W.positive⟩ : W.O) :=
  Subtype.ext (landing_val.{u} Z hs hs' hf h _)



end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- IGenerator
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 8400
variable [IsDomain B.R] [FiniteDimensional ℚ_[p] M]
    {V : Type u} [CommRing V] [Algebra ℤ_[p] V]
    [Algebra ℤ_[p] M] [Algebra V M] [IsScalarTower ℤ_[p] V M] [IsScalarTower ℤ_[p] ℚ_[p] M]
    {ι : Type v} [Fintype ι] {f : ℕ} {π : V}
local notation "IT" => Acris p ⊗[ℤ_[p]] V
local notation "IR" => Ext.right ℤ_[p] (Acris p) V
local notation "IL" => Ext.left ℤ_[p] (Acris p) V
local notation "E" => residueClosure p
namespace At
variable (T : At P W)
local notation "Q" => extension T V M
local notation "X" => window T M

variable [IsDomain V] [IsDiscreteValuationRing V] [CharZero V]
    [CharP (ResidueField V) p] [Finite (ResidueField V)] [IsAdicComplete (maximalIdeal V) V]
    [Module.Free ℤ_[p] V] [Module.Finite ℤ_[p] V]
    {j : V →+* Inertial.O p} [IsLocalHom j]
local notation "r₀" => RingHom.comp (ResidueField.map j) (IsLocalRing.residue V)

attribute [local instance] closed_residue
include T
theorem any_generator (hf : 0 < f) :
    ∃ w : B.R, (D.φ^f) w = w ∧ Bounded D.φ (inField P) W.O.toSubring w ∧
      Function.Injective (fun a : Fin f ↦ (D.φ^a.val) w) := by
  obtain ⟨a,ha⟩ := periodic_root (p:=p) E hf
  let t := WittVector.teichmuller p a
  let w := T.j (constA p t)
  have hw : (D.φ^f) w = w := by
    have hm := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
    unfold w t
    rw [T.rational_iter,const_frobA,Unram.atTeich,show p^f=p^f-1+1 by omega,
      pow_succ,ha.pow_eq_one,one_mul]
  refine ⟨w,hw,?_,?_⟩
  · intro n
    unfold w
    rw [T.rational_iter]
    exact T.integral _
  · intro x y h
    dsimp only [w,t] at h
    rw [T.rational_iter,T.rational_iter,const_frobA,const_frobA,Unram.atTeich,Unram.atTeich] at h
    have ht := congrArg (fun s : W₀ p ↦ s.coeff 0) (constA_injective p (T.inj h))
    simp only [WittVector.teichmuller_coeff_zero] at ht
    exact Fin.ext (index_inj ha x.isLt y.isLt ht)


end At
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- TAtSharp
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental BUFM.Periods.FilteredDescent AtCoefficient.PrimitiveDescent
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 8400
variable [IsDomain B.R] [FiniteDimensional ℚ_[p] M]

open BUFM.Periods.Weil.RationalDescent.Trivialization
namespace At
variable (T : At P W)

include T in
theorem sharper {j : M →ₐ[ℚ_[p]] ULift.{u} B.R} {σ : M ≃ₐ[ℚ_[p]] M}
    (hσ : ∀ a, (copyOp.{u} (Change.frobenius D)) (C (j a)) = C (j (σ a))) [Algebra M P.Y]
    (i : letI := (C.comp j.toRingHom).toAlgebra; (Polynomial (ULift.{u} B.R)) →ₐ[M] P.Y)
    (hi : ∀ x, i x = P.j x) (hm : ∀ a : M, algebraMap M P.Y a ∈ W.O) :
    letI := (C.comp j.toRingHom).toAlgebra
    SharpLines ((-Monodromy.derivation ℚ_[p] (ULift.{u} B.R))) (copyOp.{u} (Change.frobenius D)) i W.t W.O.toSubring (AtCoefficient.PrimitiveDescent.degree p) := by
  letI := (C.comp j.toRingHom).toAlgebra
  let j' := (copy ℚ_[p] B.R).toAlgHom.comp j
  have he (a) : D.φ (j' a) = j' (σ a) := by
    apply inj_inc.{u}
    rw [←phi_inc]
    exact hσ a
  have hx (y : B.R) : i (inc B y) = inField P y := hi _
  have ha (a) : inField P (j' a) ∈ W.O := by
    rw [←hx]
    change i (algebraMap M _ a) ∈ W.O
    rw [i.commutes]
    exact hm _
  exact (T.data he ha).sharpLines _ _ i (inc B) inj_inc killed (phi_inc D) hx (fun _ ↦ rfl)


end At
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- IUnbounded
section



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

set_option maxHeartbeats 4800000
set_option maxRecDepth 6800



open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
attribute [local instance] crystallineAlg cpBase perAlg
set_option maxHeartbeats 5900000
set_option maxRecDepth 10500
variable (Z : Frobenii) (hs : RationalSen.tensorCriterion) (hs' : senRational)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p)
    (h : Tilt.input (packageOf.{u} Z))

theorem actual_exhaust (p : ℕ) [Fact p.Prime] :
    let P := actualP.{u} Z hs hs' hf h p
    let W := actualW.{u} Z hs hs' hf h p
    ∀ y : P.Y, ∃ n : ℕ, W.t^n*y∈W.O := by
  intro P W y
  let H := (datum p).plusImage (carried.{u} Z p)
  haveI := (datum p).fractions_image (carried.{u} Z p)
  let t : H := ⟨W.t,W.positive⟩
  have ht : ¬ IsUnit t := by
    intro hu
    have hh : IsUnit (⟨W.t,W.positive⟩ : W.O) := hu
    exact (hh.map W.θ).ne_zero W.zero
  exact clear_pole ((datum p).plusImage (carried.{u} Z p)) t ht (show (ambient.{u} Z p).Y from y)


end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end
