import CoreBatch13106
import CoreBatch10564



/-! # Division points inside the constructed tilt and their theta coordinates -/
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
variable {a : Inertial.O p} {f e : ℕ} {z : ℕ → Inertial.O p}

theorem separated (p : ℕ) [Fact p.Prime] : Sep (p:Inertial.O p) := by
  intro x h
  have hz : emb (standardCp p) x.val = 0 := by
    by_contra hn
    obtain ⟨n,hn'⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hn) (small_p p)
    obtain ⟨y,hy⟩ := h n
    have he : x.val = (p:A p)^n * y.val := congrArg Subtype.val hy
    rw [he,map_mul,map_pow,map_natCast,norm_mul,norm_pow] at hn'
    exact not_le.mpr hn' (mul_le_of_le_one_right (by positivity) (norm_of_integer y))
  exact Subtype.ext ((emb (standardCp p)).injective (hz.trans (map_zero _).symm))

structure Digit (a : Inertial.O p) (f e : ℕ) (z : ℕ → Inertial.O p) where
  r : Ring p
  w : ℕ → Inertial.O p
  mark : ∀ n, r.val (f*n) = reduce p (w n)
  close : ∀ n, a ∣ w n-z n
  formula : ∀ n, r.val n = reduce p (z (n+e)) ^ ((p^f)^e * p^(n*(f-1)))

theorem digit (hf : 0 < f) (h₁ : a ∣ (p:Inertial.O p)) (h₂ : (p:Inertial.O p) ∣ a^e)
    (h : ∀ n, step a (p^f) (z (n+1)) = z n) : Nonempty (Digit a f e z) := by
  obtain ⟨t,w,ht,hw,ha,hb⟩ :=
    tilt_digit (Fact.out : p.Prime).pos hf h₁ h₂ z h (reduce p) (zero_test.mpr (dvd_refl _))
  exact ⟨⟨⟨t,ht⟩,w,hw,ha,hb⟩⟩

namespace Digit
variable (t : Digit a f e z)
theorem nonzero (hf : 0 < f) (h₁ : a ∣ (p:Inertial.O p)) (h₂ : (p:Inertial.O p) ∣ a^e)
    (h : ∀ n, step a (p^f) (z (n+1)) = z n) (hz : z 1 ≠ 0) : t.r ≠ 0 := by
  intro he
  apply tilt_nonzero ((separated p).of_dvd h₂) (Fact.out : p.Prime).pos hf h₁ h hz t.close
  intro n
  rw [←zero_test,←t.mark,he]
  rfl

theorem fixed (hf : 0 < f) (h₁ : a ∣ (p:Inertial.O p)) (h₂ : (p:Inertial.O p) ∣ a^e)
    (h : ∀ n, step a (p^f) (z (n+1)) = z n)
    (g : G p) (hg : onIntegral g a = a) :
    Tilt.σ g t.r = t.r ↔ ∀ n, onIntegral g (z n) = z n := by
  constructor
  · intro ht
    apply tilt_fix ((separated p).of_dvd h₂) (Fact.out : p.Prime).pos hf h₁ h t.close
      (onIntegral g).toRingHom hg
    intro n
    rw [←zero_test,map_sub,sub_eq_zero]
    change reduce p (onIntegral g (t.w n)) = reduce p (t.w n)
    rw [←mod_action,←t.mark]
    exact congrArg (fun s : Ring p ↦ s.val (f*n)) ht
  intro hz
  apply Subtype.ext
  funext n
  change onThick g (t.r.val n) = _
  rw [t.formula,map_pow,mod_action,hz]

end Digit

theorem mod_theta (w : Witt p) (b : Inertial.O p) (hw : modP p w = reduce p b) :
    ∃ u : Witt p, theta p w - emb (standardCp p) b.val =
      (p : (standardCp p).C) * theta p u := by
  choose k hk using fun x : A p => IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
  let y : towers p := ⟨fun n => k^[n] b.val,b.property,by
    intro n
    change (k^[n+1] b.val)^p = k^[n] b.val
    rw [Function.iterate_succ_apply',hk]⟩
  have hh : modP p (w-rep p y) = 0 := by
    rw [map_sub,test_rep,hw,show component y 0 = b from Subtype.ext rfl,sub_self]
  obtain ⟨a,u,h⟩ := division_mod hh
  have he := congrArg (theta p) h
  rw [map_sub,map_sub,map_mul,period_zero (theta p) eval,zero_mul,sub_zero,
    map_mul,map_natCast,eval] at he
  exact ⟨u,he⟩



end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end
