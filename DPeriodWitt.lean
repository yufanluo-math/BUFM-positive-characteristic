import CoreBatch18102
import DPeriodTilt
import CoreBatch10564





/-! # Injectivity of the Witt embedding and the integral Frobenius maps -/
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

theorem adic_A (p : ℕ) [Fact p.Prime] : Adic (p : Acris p) :=
  adic_of_tails (separated_A p) (all_tails p)

theorem vanish (w : Witt p) (h : toA p w = 0) : (p:Witt p) ∣ w := by
  rw [←Ideal.mem_span_singleton,WittVector.mem_span_p_iff_coeff_zero_eq_zero,
    ←WittVector.constantCoeff_apply]
  apply Subtype.ext
  funext n
  let f := (Pi.evalRingHom (fun _ : ℕ ↦ Thick p) n).comp (Ring p).subtype
  obtain ⟨z,hz⟩ := power_reflect w (p^n) (by rw [h,map_zero]; exact dvd_zero _)
  have hr : f (root p)^(p^n) = 0 := by
    change (reduce p (radical p n))^(p^n) = _
    rw [←map_pow,p_power]
    exact zero_test.mpr (dvd_refl _)
  change f (WittVector.constantCoeff w) = 0
  rw [hz,map_mul,map_pow,constant_ξ,map_mul,map_pow,map_neg,←neg_one_mul (f (root p)),mul_pow,hr,mul_zero,zero_mul]

theorem toA_injective (p : ℕ) [Fact p.Prime] : Function.Injective (toA p) := by
  have h₀ (n : ℕ) (x : Witt p) (hx : toA p x = 0) : (p:Witt p)^n ∣ x := by
    induction n generalizing x with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      obtain ⟨y,rfl⟩ := vanish x hx
      have hy : (p:Acris p) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
      rw [map_mul,map_natCast] at hx
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih y ((mul_eq_zero.mp hx).resolve_left hy))
  intro x y he
  apply sub_eq_zero.mp
  apply adic_zero (a:=(p:Witt p))
  exact fun n ↦ h₀ n _ (by rw [map_sub,he,sub_self])

theorem frob_base (x : ℤ_[p]) :
    WittVector.frobenius (scalars p x) = scalars p x := by
  apply WittVector.ext
  intro i
  rw [WittVector.coeff_frobenius_charP,scalars,RingHom.comp_apply,WittVector.map_coeff,
    ←map_pow,ZMod.pow_card]

def wint (p : ℕ) [Fact p.Prime] : Algebra ℤ_[p] (Witt p) := (scalars p).toAlgebra
def aint (p : ℕ) [Fact p.Prime] : Algebra ℤ_[p] (Acris p) :=
  ((toA p).comp (scalars p)).toAlgebra
attribute [local instance] wint aint

def input (p : ℕ) [Fact p.Prime] : Witt p →ₐ[ℤ_[p]] Acris p :=
  { toA p with commutes' := fun _ ↦ rfl }

def frobW (p : ℕ) [Fact p.Prime] : Witt p ≃ₐ[ℤ_[p]] Witt p :=
  { WittVector.frobeniusEquiv p (Ring p) with commutes' := frob_base }

def frobA (p : ℕ) [Fact p.Prime] : Acris p →ₐ[ℤ_[p]] Acris p :=
  { Fundamental.restriction p with commutes' := fun x ↦ (follows (scalars p x)).trans (congrArg (toA p) (frob_base x)) }

def autoW (g : G p) : Witt p →ₐ[ℤ_[p]] Witt p :=
  { Tilt.action g with commutes' := fixed_integer g }

theorem frob_map (w : Witt p) :
    frobA p (input p w) = input p (frobW p w) := follows w

theorem frob_pow (f : ℕ) (w : Witt p) :
    (frobA p ^ f) (input p w) = input p ((frobW p ^ f) w) := by
  induction f with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change frobA p ((frobA p ^ n) (input p w)) = input p (frobW p ((frobW p ^ n) w))
    rw [ih,frob_map]

def autoA (g : G p) : Acris p →ₐ[ℤ_[p]] Acris p where
  toRingHom := (((operations p).fractionAction g).toRingHom.comp (Acris p).subtype).codRestrict
    (Acris p) (fun x ↦ action_on_A g x.val x.property)
  commutes' x := Subtype.ext (((datum p).equivariant_j (operations p) g (scalars p x)).trans
    (congrArg (into p) (fixed_integer g x)))

theorem auto_map (g : G p) (w : Witt p) :
    autoA g (input p w) = input p (autoW g w) :=
  Subtype.ext ((datum p).equivariant_j (operations p) g w)

theorem auto_commute (g : G p) (f : ℕ) (w : Witt p) :
    autoW g ((frobW p ^ f) w) = (frobW p ^ f) (autoW g w) := by
  induction f with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change autoW g (frobW p ((frobW p ^ n) w)) = frobW p ((frobW p ^ n) (autoW g w))
    rw [←ih]
    exact (action_commutes g _).symm




end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end
