import CoreBatch13106
import CoreBatch00667




/-! # Canonical representatives and their two logarithms -/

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

abbrev ident (p : ℕ) [Fact p.Prime] := RingEquiv.refl (FieldOfPeriods p)
abbrev Odr (p : ℕ) [Fact p.Prime] := (datum p).plusImage (ident p)
abbrev into (p : ℕ) [Fact p.Prime] := (datum p).k (ident p)
abbrev inside (p : ℕ) [Fact p.Prime] := (datum p).j (ident p)
abbrev res (p : ℕ) [Fact p.Prime] := (datum p).residueOnImage (ident p)
abbrev pi (p : ℕ) [Fact p.Prime] := (datum p).b (ident p)
abbrev baseMap (p : ℕ) [Fact p.Prime] := (datum p).rationalBase (scalars p)
abbrev integralBase (p : ℕ) [Fact p.Prime] := (into p).comp (scalars p)

def fieldAlgebra (p : ℕ) [Fact p.Prime] : Algebra ℚ_[p] (FieldOfPeriods p) :=
  (baseMap p).toAlgebra

attribute [local instance] fieldAlgebra IntegralDatum.dvr_image IntegralDatum.complete_image

theorem char (p : ℕ) [Fact p.Prime] : CharZero (FieldOfPeriods p) :=
  Algebra.charZero_of_charZero ℚ_[p] _

attribute [local instance] char

theorem integral_map (a : Witt p) : into p a ∈ Odr p := (datum p).k_mem (ident p) a

theorem integral_res (a : Witt p) : res p (inside p a) = theta p a :=
  (datum p).residue_j (ident p) a

theorem integral_map_base (x : ℤ_[p]) :
    baseMap p (algebraMap ℤ_[p] ℚ_[p] x) = integralBase p x :=
  congrArg (datum p).into ((datum p).base_integer (scalars p) x)

theorem divides {a : Witt p} (ha : theta p a = 0) : ξ p ∣ a := by
  rw [← Ideal.mem_span_singleton,← kernel,RingHom.mem_ker]
  exact ha

def Teich (p : ℕ) [Fact p.Prime] :
    Representatives (into p).range (O:=Odr p) (p:=p) (res p) where
  lift := (inside p).toMonoidHom.comp (rep p)
  integral z := ⟨rep p z,rfl⟩
  residue z := (integral_res _).trans (eval z)

theorem image_ξ (p : ℕ) [Fact p.Prime] :
    inside p (ξ p) = (p:Odr p) - (Teich p).lift (uniformizer (chosen p)) := by
  rw [ξ,map_sub,map_natCast]
  rfl

theorem roots (p : ℕ) [Fact p.Prime] :
    IntegralRoots (integralBase p) (chosen p) (pi p) (Teich p) where
  sub := by
    rintro _ ⟨w,rfl⟩
    exact integral_map _
  integral z := ⟨scalars p z,rfl⟩
  bounded := by
    intro a ha
    obtain ⟨w,hw⟩ := ha
    have he : a = inside p w := Subtype.ext hw.symm
    rw [he,integral_res]
    exact bound w
  scaled := ((datum p).scaled_b _).trans (image_ξ p)
  principal := (datum p).b_kernel _
  kernel := by
    intro a ha hz
    obtain ⟨w,hw⟩ := ha
    have he : a = inside p w := Subtype.ext hw.symm
    rw [he,integral_res] at hz
    obtain ⟨u,hu⟩ := divides hz
    refine ⟨into p u,⟨u,rfl⟩,?_⟩
    rw [← image_ξ,← hw,hu,map_mul]
    rfl
  second := by
    have hd := map_dvd (inside p)
      (second_generator (theta p) eval (fun _ h ↦ divides h))
    rw [image_ξ] at hd
    unfold ξ' at hd
    rw [map_sum] at hd
    simp only [map_pow] at hd
    exact hd

theorem digits (p : ℕ) [Fact p.Prime] :
    Digits p (pi p).val (into p).range (Odr p) := by
  letI : IsHausdorff (RingHom.ker (res p)) (Odr p) := by
    rw [(datum p).image_maximal]
    infer_instance
  have hb : pi p ≠ 0 := ((datum p).b_irreducible (ident p)).ne_zero
  exact ((roots p).residue_model hb).digits Fact.out (FilteredAmbient.rational_prime_small p)
    ((datum p).prime_inverse (ident p))

theorem root_eq (p : ℕ) [Fact p.Prime] :
    (roots p).system.e 1 = into p (rep p (unity (chosen p))) := by
  change into p (rep p (power (chosen p) 1)) = _
  rw [power_one]

theorem cyclotomic_division (p : ℕ) [Fact p.Prime] :
    ∃ a : Witt p, 1-(roots p).system.e 1 = into p (ξ p) * into p a := by
  have h : theta p (1 - rep p (power (chosen p) 1)) = 0 := by
    rw [map_sub,map_one,eval,power_zero_level,map_one,sub_self]
  obtain ⟨a,ha⟩ := divides h
  refine ⟨a,?_⟩
  have h' := congrArg (into p) ha
  rw [map_sub,map_one,map_mul] at h'
  exact h'

theorem exists_t (p : ℕ) [Fact p.Prime] :
    ∃ t, satisfies (Odr p) (pi p).val ((roots p).system.e 1) t := by
  letI : IsAdicComplete (Ideal.span {pi p}) (Odr p) := (datum p).b_complete _
  obtain ⟨a,ha⟩ := cyclotomic_division p
  refine exists_log (all_inverses (digits p)) (pi p) ⟨(p:FieldOfPeriods p)*into p a,
    mul_mem (natCast_mem _ _) (integral_map _),?_⟩
  have hs : (p:FieldOfPeriods p) * (pi p).val = into p (ξ p) :=
    congrArg Subtype.val ((datum p).scaled_b (ident p))
  rw [ha,← hs,mul_assoc,mul_left_comm]

theorem exists_x (p : ℕ) [Fact p.Prime] : ∃ x, expansion (Odr p) (pi p).val x := by
  letI : IsAdicComplete (Ideal.span {pi p}) (Odr p) := (datum p).b_complete _
  obtain ⟨x,h⟩ := exists_log (all_inverses (digits p)) (pi p)
    (a:=1-(pi p).val) ⟨1,one_mem _,by ring⟩
  refine ⟨x,?_⟩
  unfold satisfies jet at h
  rw [sub_sub_cancel] at h
  exact h

def tate (p : ℕ) [Fact p.Prime] := (exists_t p).choose
def kummer (p : ℕ) [Fact p.Prime] := (exists_x p).choose

theorem tate_log (p : ℕ) [Fact p.Prime] :
    satisfies (Odr p) (pi p).val ((roots p).system.e 1) (tate p) :=
  (exists_t p).choose_spec

theorem kummer_log (p : ℕ) [Fact p.Prime] : expansion (Odr p) (pi p).val (kummer p) :=
  (exists_x p).choose_spec

def tateInt (p : ℕ) [Fact p.Prime] : Odr p := ⟨tate p,(tate_log p).nonnegative⟩

theorem uniformizes (p : ℕ) [Fact p.Prime] : Irreducible (tateInt p) := by
  have h := (datum p).image_maximal (ident p)
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    (h.symm.trans ((roots p).uniformizes h (digits p) (tate_log p)))

theorem tate_ne (p : ℕ) [Fact p.Prime] : tate p ≠ 0 :=
  fun h ↦ (uniformizes p).ne_zero (Subtype.ext h)

theorem tate_transform (g : G p) :
    (operations p).fractionAction g (tate p) = integralBase p (χ g).val * tate p := by
  letI : IsAdicComplete (Ideal.span {pi p}) (Odr p) := (datum p).b_complete _
  have hr (z : towers p) :
      (operations p).fractionAction g (into p (rep p z)) = into p (rep p (actOn g z)) := by
    rw [← act_rep]
    exact (datum p).equivariant_j (operations p) g _
  exact ((roots p).operators (digits p) (tate_log p) (kummer_log p) g
    ((operations p).fractionAction g).toRingHom hr ((datum p).preserved (operations p) g)).1

end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
