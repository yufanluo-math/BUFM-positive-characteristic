import DPeriodRepresentative
import CoreBatch10564



/-! # Division digits under theta and the bounded integral target -/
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

abbrev disk (p : ℕ) [Fact p.Prime] := (theta p).range

abbrev th (p : ℕ) [Fact p.Prime] : Witt p →+* disk p := (theta p).rangeRestrict

def alg (p : ℕ) [Fact p.Prime] : Inertial.O p →+* disk p :=
  ((emb (standardCp p)).comp (Inertial.O p).val.toRingHom).codRestrict _
    (fun v ↦ (image _).mpr (norm_of_integer v))

theorem disk_sep (p : ℕ) [Fact p.Prime] : Sep (p : disk p) := by
  intro x h
  have hz : x.val = 0 := by
    by_contra hn
    obtain ⟨n,hn'⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hn) (small_p p)
    obtain ⟨y,hy⟩ := h n
    have he : x.val = (p:(standardCp p).C)^n * y.val := congrArg Subtype.val hy
    rw [he,norm_mul,norm_pow] at hn'
    exact not_le.mpr hn' (mul_le_of_le_one_right (by positivity) ((image _).mp y.property))
  exact Subtype.ext hz

theorem Digit.read (t : Digit a f e z) (h₁ : a ∣ (p:Inertial.O p)) (n : ℕ) :
    alg p a ∣ th p ((frobW p ^ f).symm^[n] (repOf t.r)) - alg p (z n) := by
  rw [rep_back]
  have hh : modP p (repOf (later t.r (f*n))) = reduce p (t.w n) := by
    rw [modP,RingHom.comp_apply,rep_digit]
    change t.r.val (0+f*n) = _
    rw [zero_add,t.mark]
  obtain ⟨u,hu⟩ := mod_theta _ _ hh
  have ht : th p (repOf (later t.r (f*n))) - alg p (t.w n) = alg p p * th p u := by
    rw [map_natCast]
    exact Subtype.ext hu
  rw [←sub_add_sub_cancel _ (alg p (t.w n)),ht,←map_sub]
  exact dvd_add (dvd_mul_of_dvd_left (map_dvd (alg p) h₁) _) (map_dvd (alg p) (t.close n))

theorem Digit.annihilate (t : Digit a f e z) (hf : 0 < f)
    (h₁ : a ∣ (p:Inertial.O p)) (h₂ : (p:Inertial.O p) ∣ a^e)
    (hz : ∀ n : ℕ, (step a (p^f))^[n] (z n) = 0)
    {S : Type v} [CommRing S] {b v₀ w : S} (φ : S ≃+* S) (hb : φ b = b)
    (j : S →+* disk p) (hj : j b = alg p a)
    (hw : ∀ n : ℕ, j (φ.symm^[n] w) = th p ((frobW p ^ f).symm^[n] (repOf t.r)))
    (hv : b ∣ v₀-w) (he : φ v₀ = step b (p^f) v₀) :
    j v₀ = 0 := by
  refine theta_zero_of_sep φ hb he j ?_ (pow_pos (Fact.out : p.Prime).pos f) ?_
    (fun n ↦ alg p (z n)) ?_ w hv ?_
  · rw [hj]
    apply (disk_sep p).of_dvd (e:=e)
    rw [←map_natCast (alg p),←map_pow]
    exact map_dvd _ h₂
  · rw [hj,←map_natCast (alg p)]
    exact map_dvd _ (q_dvd h₁ hf)
  · intro n
    rw [hj,←step.iterate_map,hz,map_zero]
  · intro n
    rw [hw,hj]
    exact t.read h₁ n


end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end
