import DPeriodWitt
import CoreBatch10623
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
variable {a : Inertial.O p} {f e : ℕ} {z : ℕ → Inertial.O p}

open scoped TensorProduct
variable {V : Type u} [CommRing V] [Algebra ℤ_[p] V] {ι : Type v} [Fintype ι] {π : V}

attribute [local instance] Unram.alg perfect_residue

def constW (p : ℕ) [Fact p.Prime] : W₀ p →ₐ[ℤ_[p]] Witt p :=
  { Tilt.inclusion p with commutes' := Tilt.scalars_eq }

def constA (p : ℕ) [Fact p.Prime] : W₀ p →ₐ[ℤ_[p]] Acris p :=
  (input p).comp (constW p)

theorem constW_injective (p : ℕ) [Fact p.Prime] : Function.Injective (constW p) :=
  Function.LeftInverse.injective (g := WittVector.map (origin p)) Tilt.retract

theorem constA_injective (p : ℕ) [Fact p.Prime] : Function.Injective (constA p) :=
  (toA_injective p).comp (constW_injective p)

theorem const_frob (w : W₀ p) (n : ℕ) :
    (frobW p ^ n) (constW p w) = constW p ((Unram.frob p (residueClosure p) ^ n) w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change frobW p ((frobW p ^ n) (constW p w)) =
      constW p (WittVector.frobenius ((Unram.frob p (residueClosure p) ^ n) w))
    rw [ih]
    apply WittVector.ext
    intro i
    change (WittVector.frobenius (WittVector.map (c p) _)).coeff i =
      (WittVector.map (c p) (WittVector.frobenius _)).coeff i
    rw [WittVector.coeff_frobenius_charP,WittVector.map_coeff,WittVector.map_coeff,
      WittVector.coeff_frobenius_charP,map_pow]

theorem const_frobA (w : W₀ p) (n : ℕ) :
    (frobA p ^ n) (constA p w) = constA p ((Unram.frob p (residueClosure p) ^ n) w) := by
  change (frobA p ^ n) (input p (constW p w)) = input p (constW p _)
  rw [frob_pow,const_frob]

theorem const_action {g : G p} (hg : ∀ x, Constants.residueAction g x = x ^ (p ^ f))
    (w : W₀ p) :
    autoA g (constA p w) = (frobA p ^ f) (constA p w) := by
  change autoA g (input p (constW p w)) = (frobA p ^ f) (input p (constW p w))
  rw [auto_map,frob_pow,const_frob]
  apply congrArg (input p)
  change Tilt.action g (Tilt.inclusion p w) = Tilt.inclusion p _
  rw [Tilt.natural]
  apply congrArg (Tilt.inclusion p)
  apply WittVector.ext
  intro i
  rw [WittVector.map_coeff,hg,Unram.atCoeff]

theorem const_action_tensor {g : G p} (hg : ∀ x, Constants.residueAction g x = x ^ (p ^ f))
    (x : W₀ p ⊗[ℤ_[p]] V) :
    Ext.op V (autoA g) (Ext.op V (constA p) x) =
      Ext.op V (frobA p ^ f) (Ext.op V (constA p) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul w v => simp only [Ext.op_tmul,const_action hg]

theorem op_const (x : W₀ p ⊗[ℤ_[p]] V) :
    Ext.op V (input p) (Ext.op V (constW p) x) = Ext.op V (constA p) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul w v => rfl

set_option maxHeartbeats 10000000 in
theorem op_const_frob (x : W₀ p ⊗[ℤ_[p]] V) (n : ℕ) :
    Ext.op V (frobA p ^ n) (Ext.op V (constA p) x) =
      Ext.op V (constA p) (Ext.op V (Unram.frob p (residueClosure p) ^ n) x) :=
  Ext.op_commute (V:=V) (constA p) (Unram.frob p (residueClosure p) ^ n)
    (frobA p ^ n) (fun w ↦ const_frobA w n) x



end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end
