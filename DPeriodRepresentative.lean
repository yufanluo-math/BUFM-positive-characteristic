import DPeriodWitt


/-! # The digit on the relative Frobenius lattice -/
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

def repOf (r : Ring p) : Witt p := WittVector.teichmuller p r

theorem rep_digit (r : Ring p) : WittVector.constantCoeff (repOf r) = r :=
  WittVector.teichmuller_coeff_zero p r

theorem autoW_eval (g : G p) (w : Witt p) :
    autoW g w = Tilt.action g w := rfl

theorem rep_map (f : Ring p →+* Ring p) (r : Ring p) :
    WittVector.map f (repOf r) = repOf (f r) :=
  WittVector.map_teichmuller p f r

set_option maxHeartbeats 12000000 in
theorem rep_action (g : G p) (r : Ring p) :
    autoW g (repOf r) = repOf (Tilt.σ g r) := by
  rw [autoW_eval, Tilt.action]
  exact rep_map _ _

theorem rep_frob (r : Ring p) (f : ℕ) :
    (frobW p ^ f) (repOf r) = repOf (r^(p^f)) := by
  induction f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change frobW p ((frobW p ^ n) (repOf r)) = _
    rw [ih,pow_succ p,pow_mul]
    change WittVector.frobenius (WittVector.teichmuller p _) = _
    rw [WittVector.frobenius_eq_map_frobenius,WittVector.map_teichmuller,frobenius_def]
    rfl

theorem powers (r : Ring p) (hr : r ≠ 0) (n : ℕ) : r^n ≠ 0 := by
  intro h
  have hd : n ≤ p^n := (Nat.lt_two_pow_self (n:=n)).le.trans
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le n)
  have hh := (pow_dvd_pow r hd)
  rw [h,zero_dvd_iff] at hh
  exact hr ((iterateFrobeniusEquiv (Ring p) p n).injective
    (by rw [map_zero,iterateFrobeniusEquiv_def,hh]))

def later (r : Ring p) (k : ℕ) : Ring p :=
  ⟨fun n ↦ r.val (n+k),fun n ↦ by
    dsimp only
    rw [show n+1+k = n+k+1 by omega]
    exact r.property _⟩

theorem later_pow (r : Ring p) (k m : ℕ) :
    later r (m+k) ^ (p^m) = later r k := by
  induction m with
  | zero =>
    rw [zero_add,pow_zero,pow_one]
  | succ m ih =>
    have he : later r (m+1+k)^p = later r (m+k) := by
      apply Subtype.ext
      funext i
      change r.val (i+(m+1+k)) ^ p = r.val (i+(m+k))
      rw [show i+(m+1+k) = i+(m+k)+1 by omega]
      exact r.property _
    rw [pow_succ' p,pow_mul,he,ih]

theorem rep_back (r : Ring p) (f n : ℕ) :
    (frobW p ^ f).symm^[n] (repOf r) = repOf (later r (f*n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    apply (frobW p ^ f).injective
    rw [AlgEquiv.apply_symm_apply,rep_frob,mul_add,mul_one,add_comm (f*n),later_pow]

theorem first_nil {w : Witt p} (h : modP p w = 0) :
    (p:Acris p) ∣ (toA p w)^p := by
  obtain ⟨v,hv⟩ := division_mod h
  have ht := map_dvd (toA p) hv
  rw [map_sub,map_mul,map_natCast] at ht
  have hp := ht.trans (sub_dvd_pow_sub_pow _ _ p)
  rw [mul_pow] at hp
  obtain ⟨u,hu⟩ := upward p
  rw [hu,mul_assoc] at hp
  exact (dvd_sub_left (dvd_mul_right _ _)).mp hp

theorem Digit.nil (t : Digit a f e z) (hz : z 0 = 0) (h₂ : (p:Inertial.O p) ∣ a^e) :
    ∃ m : ℕ, (p:Acris p) ∣ (input p (repOf t.r))^m := by
  have hd := t.close 0
  rw [hz,sub_zero] at hd
  have ha : modP p (repOf t.r ^ e) = 0 := by
    rw [modP,RingHom.comp_apply,map_pow,rep_digit,map_pow]
    change t.r.val 0 ^ e = _
    have he := t.mark 0
    rw [mul_zero] at he
    rw [he,←map_pow,zero_test]
    exact h₂.trans (pow_dvd_pow_of_dvd hd e)
  refine ⟨e*p,?_⟩
  rw [pow_mul,←map_pow]
  exact first_nil ha


end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end
