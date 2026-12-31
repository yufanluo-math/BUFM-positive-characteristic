import DPeriodCpDisk
import DPeriodConstBridge
import CoreBatch10622
import CoreBatch10564
import CoreBatch18211
import CoreBatch10675
import CoreBatch10563
import RedIHrReciprocity
import LCNormalized
import CoreBatch18213
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Algebra.MatrixExponential


-- CFProjection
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

theorem acris_le (p : ℕ) [Fact p.Prime] : Acris p ≤ Odr p :=
  ring_le _ (dividedBase p) _

def toPlus (p : ℕ) [Fact p.Prime] : Acris p →+* Odr p :=
  Subring.inclusion (acris_le p)

theorem toPlus_input (w : Witt p) : toPlus p (input p w)=inside p w := rfl

theorem xi_res (p : ℕ) [Fact p.Prime] : res p (inside p (ξ p))=0 :=
  (integral_res _).trans (period_zero (theta p) eval)

theorem mod_square (x : Acris p) :
    ∃ w, (inside p (ξ p))^2 ∣ toPlus p x-inside p w := by
  obtain ⟨f,_,hf⟩ := x.property
  obtain ⟨z,hz,hx⟩ := hf 2
  refine ⟨f 0 + f 1*ξ p,⟨z,hz⟩,(Odr p).subtype_injective ?_⟩
  rw [map_sub,map_mul,map_pow]
  change x.val - into p (f 0 + f 1*ξ p)=into p (ξ p)^2*z
  rw [hx,Finset.sum_range_succ,Finset.sum_range_one,map_add,map_mul]
  simp only [term,pow_zero,pow_one,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,div_one,mul_one]
  abel

theorem res_disk (x : Acris p) : res p (toPlus p x) ∈ disk p := by
  obtain ⟨w,z,hz⟩ := mod_square x
  refine ⟨w,?_⟩
  have h := congrArg (res p) hz
  rw [map_sub,map_mul,map_pow,xi_res,zero_pow (by decide : 2≠0),zero_mul,integral_res] at h
  exact (sub_eq_zero.mp h).symm

def residueA (p : ℕ) [Fact p.Prime] : Acris p →+* disk p :=
  ((res p).comp (toPlus p)).codRestrict _ res_disk

theorem residue_input (w : Witt p) : residueA p (input p w)=th p w :=
  Subtype.ext (integral_res _)

theorem mod_square_eq (x : Acris p) (w : Witt p)
    (h : (inside p (ξ p))^2 ∣ toPlus p x-inside p w) : residueA p x=th p w := by
  obtain ⟨z,hz⟩ := h
  have h := congrArg (res p) hz
  rw [map_sub,map_mul,map_pow,xi_res,zero_pow (by decide : 2≠0),zero_mul,integral_res] at h
  exact Subtype.ext (sub_eq_zero.mp h)



end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- CFSeedLift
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

def baseDigit (p : ℕ) [Fact p.Prime] := toTilt p (uniformizer (chosen p))

def unitDigit (p : ℕ) [Fact p.Prime] : Witt p := repOf (baseDigit p)

theorem digitC (p : ℕ) [Fact p.Prime] : th p (unitDigit p) = (p:disk p) := by
  have he := period_zero (theta p) eval
  change theta p ((p:Witt p)-unitDigit p)=0 at he
  rw [map_sub,map_natCast] at he
  exact Subtype.ext ((sub_eq_zero.mp he).symm.trans ((disk p).coe_natCast p).symm)

theorem digit_div (p : ℕ) [Fact p.Prime] :
    (p:Acris p) ∣ (input p (unitDigit p))^p := by
  apply first_nil
  rw [modP,RingHom.comp_apply,unitDigit,rep_digit]
  change reduce p (radical p 0)=0
  apply zero_test.mpr
  have h : (radical p 0)^(p^0) = (p:Inertial.O p) := p_power p 0
  rw [pow_zero,pow_one] at h
  exact dvd_of_eq h.symm

def baseFactor (p : ℕ) [Fact p.Prime] : Acris p := (digit_div p).choose

theorem digit_pow (p : ℕ) [Fact p.Prime] :
    (input p (unitDigit p))^p = (p:Acris p)*baseFactor p := (digit_div p).choose_spec

def starts (r : Ring p) : Witt p := unitDigit p * repOf r ^ p

def orbitA (r : Ring p) (n : ℕ) := input p ((frobW p).symm^[n] (starts r))

def startsFactor (r : Ring p) : Acris p := baseFactor p * ((input p (repOf r))^p)^p

def piC (p : ℕ) [Fact p.Prime] : disk p := th p ((frobW p).symm (unitDigit p))

theorem orbit_base (r : Ring p) :
    (orbitA r 0)^p=(p:Acris p)*startsFactor r := by
  change (input p (starts r))^p=_
  rw [starts,map_mul,map_pow,mul_pow,digit_pow,mul_assoc]
  rfl

theorem frob_rep (r : Ring p) : frobW p (repOf r)=repOf r ^ p := by
  have he := rep_frob r 1
  rw [pow_one,pow_one] at he
  exact he.trans (map_pow (WittVector.teichmuller p) r p)

theorem orbit_frob (r : Ring p) : frobA p (orbitA r 0)=(orbitA r 0)^p := by
  change frobA p (input p (starts r))=(input p (starts r))^p
  rw [frob_map,starts,map_mul (frobW p),map_pow (frobW p),frob_rep,
    show frobW p (unitDigit p)=unitDigit p ^ p from frob_rep _,←mul_pow,map_pow]

theorem orbit_back (r : Ring p) (n : ℕ) : frobA p (orbitA r (n+1))=orbitA r n := by
  rw [orbitA,Function.iterate_succ_apply',frob_map,AlgEquiv.apply_symm_apply]
  rfl

theorem orbit_first (r : Ring p) :
    residueA p (orbitA r 0)=(p:disk p)*th p (repOf r)^p := by
  change residueA p (input p (starts r))=_
  rw [residue_input,starts,map_mul,map_pow,digitC]

theorem orbit_next (r : Ring p) :
    residueA p (orbitA r 1) = piC p * th p (repOf r) := by
  change residueA p (input p ((frobW p).symm (starts r)))=_
  rw [residue_input,starts,map_mul,←frob_rep,AlgEquiv.symm_apply_apply,map_mul]
  rfl



end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- CFBoundedLift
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

theorem bounded_orbit (r : Ring p) :
    ∃ u : Acris p, OrbitSum p (startsFactor r) (orbitA r) u :=
  orbit_exists (Fact.out : p.Prime).two_le (all_tails p) _ _

theorem bounded_equations (r : Ring p) {u : Acris p}
    (h : OrbitSum p (startsFactor r) (orbitA r) u) :
    frobA p u=(p:Acris p)*u ∧
      (p:disk p)^4 ∣ residueA p u - (p:disk p)^3*mainTerm p (piC p) (th p (repOf r)) := by
  have hp := (Fact.out : p.Prime).two_le
  have ha : (p:Acris p)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hb : (p:disk p)≠0 := by
    intro hzero
    have h0 := congrArg (disk p).subtype hzero
    rw [map_natCast,map_zero] at h0
    rw [←map_natCast (emb (standardCp p)),←map_zero (emb (standardCp p))] at h0
    exact (Nat.cast_ne_zero.mpr (NeZero.ne p)) ((emb (standardCp p)).injective h0)
  exact ⟨h.eigen (F:=(frobA p).toRingHom) (separated_A p) hp ha (orbit_base r)
    (orbit_frob r) (orbit_back r),h.lead hp hb (orbit_base r) (orbit_first r) (orbit_next r)⟩

theorem one_lift (x : disk p) :
    ∃ u : Acris p, frobA p u=(p:Acris p)*u ∧
      (p:disk p)^4 ∣ residueA p u - (p:disk p)^3*x := by
  obtain ⟨r,hr⟩ := disk_root (piC p) x
  obtain ⟨u,hu⟩ := bounded_orbit r
  obtain ⟨hf,hv⟩ := bounded_equations r hu
  refine ⟨u,hf,?_⟩
  rw [←sub_add_sub_cancel _ ((p:disk p)^3 * mainTerm p (piC p) (th p (repOf r))),←mul_sub]
  exact dvd_add hv (by rw [show (p:disk p)^4=(p:disk p)^3*p from pow_succ _ _]
                       exact mul_dvd_mul_left _ hr)

theorem bounded_lift (x : disk p) :
    ∃ u : Acris p, frobA p u=(p:Acris p)*u ∧ residueA p u=(p:disk p)^3*x :=
  lift_eigen (F:=(frobA p).toRingHom) (θ:=residueA p) (separated_A p)
    (all_tails p) (disk_sep p) one_lift x


end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- GDisk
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

theorem integer_ratio {x y : A p} (h : ‖emb (standardCp p) y‖ ≤ ‖emb (standardCp p) x‖)
    (hx : x≠0) : IsIntegral ℤ_[p] (y/x) := by
  apply integral_of_norm
  rw [map_div₀,norm_div]
  exact (div_le_one (norm_pos_iff.mpr ((map_ne_zero_iff _
    (emb (standardCp p)).injective).mpr hx))).mpr h

theorem dvd_norm {a b : Inertial.O p}
    (h : ‖emb (standardCp p) b.val‖ ≤ ‖emb (standardCp p) a.val‖) : a ∣ b := by
  by_cases ha : a.val=0
  · rw [ha,map_zero,norm_zero] at h
    have h := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    have hb : b=0 := Subtype.ext ((emb (standardCp p)).injective (h.trans (map_zero _).symm))
    rw [hb]
    exact dvd_zero _
  exact ⟨⟨_,integer_ratio h ha⟩,Subtype.ext (mul_div_cancel₀ b.val ha).symm⟩

theorem valuation_ground (p : ℕ) [Fact p.Prime] : ValuationRing (Inertial.O p) where
  cond' a b := by
    rcases le_total ‖emb (standardCp p) b.val‖ ‖emb (standardCp p) a.val‖ with h|h
    · obtain ⟨c,hc⟩ := dvd_norm h
      exact ⟨c,Or.inl hc.symm⟩
    obtain ⟨c,hc⟩ := dvd_norm h
    exact ⟨c,Or.inr hc.symm⟩

attribute [local instance] valuation_ground

theorem fractions_ground (p : ℕ) [Fact p.Prime] :
    IsFractionRing (Inertial.O p) (A p) := by
  haveI : FaithfulSMul (Inertial.O p) (A p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  apply IsFractionRing.of_field
  intro x
  rcases le_total ‖emb (standardCp p) x‖ 1 with h|h
  · refine ⟨⟨x,integral_of_norm h⟩,1,?_⟩
    rw [map_one,div_one];rfl
  have hb : IsIntegral ℤ_[p] x⁻¹ := by
    apply integral_of_norm
    rw [map_inv₀,norm_inv]
    exact inv_le_one_of_one_le₀ h
  refine ⟨1,⟨x⁻¹,hb⟩,?_⟩
  rw [map_one,one_div]
  exact (inv_inv x).symm

attribute [local instance] fractions_ground

theorem disk_dense (p : ℕ) [Fact p.Prime] : Specializations.Dense (alg p) (p:Inertial.O p) := by
  unfold Specializations.Dense
  rw [map_natCast]
  exact disk_approx

theorem disk_reflects (p : ℕ) [Fact p.Prime] : Reflects (alg p) := by
  rintro b c ⟨x,hx⟩
  apply dvd_norm
  change ‖(alg p c).val‖ ≤ ‖(alg p b).val‖
  rw [hx,Subring.coe_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((image _).mp x.property)

theorem disk_prime (p : ℕ) [Fact p.Prime] : (p:disk p)≠0 := by
  intro he
  have e := congrArg (disk p).subtype he
  rw [map_natCast,map_zero] at e
  exact p_nonzero p e

abbrev FieldOver (p : ℕ) [Fact p.Prime] := GenericField (Inertial.O p)

theorem generic_curve (p : ℕ) [Fact p.Prime] :
    ∃ (B : ValuationSubring (FieldOver p)) (i : Algebra (Inertial.O p) B),
      @Curve (Inertial.O p) _ _ _ B _ _ i := by
  haveI := closed_fractions (Inertial.O p) (A p)
  haveI := residue_closed (Inertial.O p) (A p) Subtype.val_injective
    (fun x hx ↦ ⟨⟨x,isIntegral_trans x hx⟩,rfl⟩)
  exact Specializations.construct (Inertial.O p)


end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- GTilt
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

attribute [local instance] valuation_ground fractions_ground
variable {B : Type u} [CommRing B] [IsDomain B] [IsLocalRing B]
    [ValuationRing B] [Algebra (Inertial.O p) B]
local notation "S" => Sample (Inertial.O p) B

def atDigit (p : ℕ) [Fact p.Prime] (n : ℕ) : Ring p →+* Thick p :=
  (Pi.evalRingHom (fun _ : ℕ ↦ Thick p) n).comp (Ring p).subtype

def tilts (p : ℕ) [Fact p.Prime] (B : Type u) [CommRing B] [IsDomain B] [IsLocalRing B]
    [ValuationRing B] [Algebra (Inertial.O p) B] : Families (Sample (Inertial.O p) B) (Ring p) :=
  reducedFamilies B (Tilt.reduce p) Ideal.Quotient.mk_surjective (atDigit p)

theorem digit_shift (r : Ring p) (n : ℕ) :
    atDigit p (n+1) r ^ p=atDigit p n r := r.property n

theorem rooted (p : ℕ) [Fact p.Prime] (B : Type u) [CommRing B] [IsDomain B] [IsLocalRing B]
    [ValuationRing B] [Algebra (Inertial.O p) B] : (tilts p B).Rooted p := by
  intro f hf n
  have h : Reduced (Tilt.reduce p) (fun w ↦ atDigit p (n+1) (f w ^ p)) := hf (n+1)
  simp only [map_pow,digit_shift] at h
  exact h

theorem digit_onto (p : ℕ) [Fact p.Prime] (n : ℕ) (x : Thick p) :
    ∃ r, atDigit p n r=x := by
  obtain ⟨a,rfl⟩ := (show Function.Surjective (Tilt.reduce p) from Ideal.Quotient.mk_surjective) x
  choose k hk using fun a : A p ↦ IsAlgClosed.exists_pow_nat_eq a (Fact.out : p.Prime).pos
  let y : towers p := ⟨fun n ↦ k^[n] a.val,a.property,by
    intro n
    change (k^[n+1] a.val)^p = k^[n] a.val
    rw [Function.iterate_succ_apply',hk]⟩
  let r := toTilt p y
  refine ⟨r^(p^n),?_⟩
  have h (m : ℕ) : atDigit p m (r^(p^m))=atDigit p 0 r := by
    induction m with
    | zero => rw [pow_zero,pow_one]
    | succ m ih => rw [pow_succ' p,pow_mul,map_pow,map_pow,digit_shift,←map_pow,ih]
  exact h n

theorem tilt_lift (H : Curve (Inertial.O p) B) (x : B) :
    ∃ f : S → Ring p, (tilts p B).valid f ∧
      ∀ᶠ w in samples (Inertial.O p) B, atDigit p 0 (f w)=Tilt.reduce p (w.2 x) := by
  obtain ⟨f,hf,h⟩ := H.tower (Fact.out : p.Prime).pos
    (fun r n ↦ atDigit p n r) (fun b ↦ b^p) (Tilt.reduce p)
    (fun _ ↦ (map_pow _ _ _).symm) digit_shift (digit_onto p) x
  exact ⟨f,h,hf⟩

theorem radical_pair (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∃ c, (p:Inertial.O p)=radical p (n+1)*c ∧ (p:Inertial.O p) ∣ c^p := by
  let m := p^(n+1)
  have hp := (Fact.out : p.Prime).two_le
  have hm : 2≤m := hp.trans (Nat.le_self_pow (by omega) _)
  let b := radical p (n+1)
  have he : b^m=(p:Inertial.O p) := p_power p _
  refine ⟨b^(m-1),?_,?_⟩
  · rw [←he,show radical p (n+1)=b from rfl,←pow_succ',Nat.sub_add_cancel (by omega)]
  rw [←he,←pow_mul]
  exact pow_dvd_pow _ (le_trans (show m≤(m-1)*2 by omega) (Nat.mul_le_mul_left _ hp))

theorem tilt_divide (H : Curve (Inertial.O p) B) (r : S → Ring p)
    (h : (tilts p B).valid (fun w ↦ WittVector.constantCoeff (ξ p)*r w)) :
    (tilts p B).valid r := by
  have h₀ : WittVector.constantCoeff (ξ p)= -baseDigit p := by
    change WittVector.constantCoeff ((p:Witt p)-unitDigit p)=_
    rw [map_sub,map_natCast,CharP.cast_eq_zero,zero_sub,unitDigit,rep_digit]
  have h₁ := (tilts p B).neg h
  simp only [h₀,neg_mul,neg_neg] at h₁
  intro n
  have h₂ : Reduced (Tilt.reduce p) (fun w ↦ atDigit p (n+1) (baseDigit p*r w)) := h₁ _
  simp only [map_mul] at h₂
  obtain ⟨c,hc,hd⟩ := radical_pair p n
  have hb : radical p (n+1) ≠ 0 := by
    intro e
    rw [e,zero_mul] at hc
    exact (Nat.cast_ne_zero.mpr (NeZero.ne p)) hc
  have h₃ := Reduced.divide (p:=p) (f:=fun w ↦ atDigit p (n+1) (r w))
    (q:=Tilt.reduce p) h₂ H Ideal.Quotient.mk_surjective (fun _ ↦ zero_test) hb hc hd
  simp only [digit_shift] at h₃
  exact h₃



end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- GTiltTheta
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

attribute [local instance] valuation_ground fractions_ground
variable {B : Type u} [CommRing B] [IsDomain B] [IsLocalRing B]
    [ValuationRing B] [Algebra (Inertial.O p) B]
local notation "S" => Sample (Inertial.O p) B

abbrev digits (p : ℕ) [Fact p.Prime] (B : Type u) [CommRing B] [IsDomain B] [IsLocalRing B]
    [ValuationRing B] [Algebra (Inertial.O p) B] : Families (Sample (Inertial.O p) B) (Witt p) :=
  (tilts p B).witt p

abbrev bounded (p : ℕ) [Fact p.Prime] (B : Type u) [CommRing B] [IsDomain B] [IsLocalRing B]
    [ValuationRing B] [Algebra (Inertial.O p) B] : Families (Sample (Inertial.O p) B) (disk p) :=
  controlledFamilies B (alg p) (p:Inertial.O p) (disk_dense p)

theorem later_zero (r : Ring p) : later r 0 = r :=
  Subtype.ext (funext fun n ↦ congrArg r.val (Nat.add_zero n))

theorem later_res (r : Ring p) (n : ℕ) :
    th p (repOf (later r n)) ^ (p^n) = th p (repOf r) := by
  have h := later_pow r 0 n
  rw [Nat.add_zero,later_zero] at h
  rw [←map_pow]
  unfold repOf
  rw [←map_pow,h]

theorem tilt_residue (r : S → Ring p) (h : (tilts p B).valid r) :
    (bounded p B).valid (fun w ↦ th p (repOf (r w))) := by
  intro n
  obtain ⟨x,hx⟩ := h n
  refine ⟨x^(p^n),(hx.and (powering x (p^n))).mono ?_⟩
  rintro w ⟨hw,he⟩
  have h₀ : (later (r w) n).val 0=Tilt.reduce p (w.2 x) := by
    change (r w).val (0+n)=_
    rw [zero_add]
    exact hw
  have hv := power_gain (Fact.out : p.Prime).pos (dvd_refl _)
    (entry _ _ h₀) n
  rw [later_res] at hv
  dsimp only
  rw [he,map_pow,map_natCast,map_pow]
  exact (pow_dvd_pow _ (Nat.le_succ n)).trans hv

theorem digit_residue {g : S → Witt p} (h : (digits p B).valid g) :
    (bounded p B).valid (fun w ↦ th p (g w)) :=
  (tilts p B).project (th p) (bounded p B) (rooted p B) (disk_closed (disk_dense p))
    tilt_residue h

theorem digit_divide (H : Curve (Inertial.O p) B) {g : S → Witt p}
    (h : (digits p B).valid (fun w ↦ ξ p * g w)) :
    (digits p B).valid g :=
  (tilts p B).divide _ (rooted p B) (tilt_divide H) h



end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- GlobalReciprocity
section



/-! # The finite arithmetic Artin theorem for all number fields -/
namespace BUFM.Theorem13
open BUFM.PositiveBG
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 5000000

universe u
theorem globalArtin : ArithmeticSymbols.{u} :=
  CyclicBound.arithmetic Single.normalizedSymbols.complete.every


end BUFM.Theorem13

end


-- SpExp
section




set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open NormedSpace
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

abbrev Mat (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  Matrix (Ix.{u} n) (Ix.{u} n) (realRing K)

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def expo (x : A) : Aˣ where
  val := exp ℝ x
  inv := exp ℝ (-x)
  val_inv := by rw [← exp_add_of_commute (Commute.refl x).neg_right,add_neg_cancel,exp_zero]
  inv_val := by rw [← exp_add_of_commute (Commute.refl x).neg_left,neg_add_cancel,exp_zero]

@[simp] theorem expo_zero : expo (0:A) = 1 := Units.ext exp_zero

theorem exp_smooth : ContDiff ℝ ∞ (exp ℝ : A → A) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ (exp_analytic (𝕂:=ℝ) x).contDiffAt

theorem local_log (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] :
    ∃ l : A → A, ContDiffAt ℝ ∞ l 1 ∧ l 1 = 0 ∧ ∀ᶠ x in 𝓝 (1:A), exp ℝ (l x) = x := by
  have hd : HasStrictFDerivAt (exp ℝ : A → A) (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0 :=
    hasStrictFDerivAt_exp_zero
  let f := hd.toPartialHomeomorph (exp ℝ)
  have he : f 0 = 1 := exp_zero
  have h0 : 0 ∈ f.source := hd.mem_toPartialHomeomorph_source
  have h1 : 1 ∈ f.target := he ▸ f.map_source h0
  have ei : f.symm 1 = 0 := by rw [←he,f.left_inv h0]
  refine ⟨f.symm,?_,ei,?_⟩
  · apply f.contDiffAt_symm (f₀':=ContinuousLinearEquiv.refl ℝ A) h1
    · rw [ei]; exact hd.hasFDerivAt
    · exact exp_smooth.contDiffAt
  · filter_upwards [f.open_target.mem_nhds h1] with x hx
    exact f.right_inv hx

theorem smooth_from_exp (f : A → ℂ) (g : Aˣ)
    (h : ContDiff ℝ ∞ (fun a ↦ f (g.val * exp ℝ a))) :
    ContDiffAt ℝ ∞ f g.val := by
  obtain ⟨l,hl,_,he⟩ := local_log A
  have hi : (fun a ↦ g.inv * a) g.val = 1 := g.inv_val
  have hc : ContDiffAt ℝ ∞ (fun a ↦ g.inv * a) g.val :=
    contDiffAt_const.mul contDiffAt_id
  have hc' : ContDiffAt ℝ ∞ (fun a ↦ l (g.inv * a)) g.val :=
    (show ContDiffAt ℝ ∞ l ((fun a ↦ g.inv * a) g.val) by rw [hi]; exact hl).comp _ hc
  refine (h.contDiffAt.comp g.val hc').congr_of_eventuallyEq ?_
  have ht : Tendsto (fun a ↦ g.inv * a) (𝓝 g.val) (𝓝 1) := hi ▸ hc.continuousAt
  filter_upwards [ht.eventually he] with a ha
  change f a = f (g.val * exp ℝ (l (g.inv * a)))
  rw [ha,← mul_assoc,g.val_inv,one_mul]

end

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open NormedSpace
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

section
variable {Z : Type*} [NormedRing Z] [NormedAlgebra ℝ Z] [CompleteSpace Z]
def orbit (A : Z) (t : ℝ) : Zˣ := expo (t • A)

@[simp] theorem orbit_zero (A : Z) : orbit A 0 = 1 := by rw [orbit,zero_smul,expo_zero]

theorem orbit_add (A : Z) (t s : ℝ) :
    orbit A (t+s) = orbit A t * orbit A s := by
  apply Units.ext
  change exp ℝ ((t+s) • A) = exp ℝ (t • A) * exp ℝ (s • A)
  rw [add_smul,exp_add_of_commute (((Commute.refl A).smul_left t).smul_right s)]

theorem orbit_pow (A : Z) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    orbit ((n:ℝ)⁻¹ • A) t ^ n = orbit A t := by
  apply Units.ext
  change exp ℝ (t • ((n:ℝ)⁻¹ • A)) ^ n = exp ℝ (t • A)
  rw [←NormedSpace.exp_nsmul (𝕂:=ℝ) n (t • ((n:ℝ)⁻¹ • A)),←Nat.cast_smul_eq_nsmul ℝ,smul_comm (n:ℝ) t,
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]

theorem orbit_smooth (A : Z) :
    ContDiff ℝ ∞ (fun t ↦ (orbit A t).val) :=
  exp_smooth.comp (contDiff_id.smul contDiff_const)

theorem orbit_back (A : Z) :
    ContDiff ℝ ∞ (fun t ↦ ((orbit A t)⁻¹).val) :=
  exp_smooth.comp (contDiff_id.smul contDiff_const).neg

end

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open NormedSpace
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {Z : Type*} [NormedRing Z] [NormedAlgebra ℝ Z] [CompleteSpace Z]

def dfield (f : Z → ℂ) (A : Z) (d : Z) : ℂ :=
  fderiv ℝ f d (d * A)

theorem along (f : Z → ℂ) (A : Z) (d : Zˣ)
    (hf : ∀ q : Zˣ, ContDiffAt ℝ ∞ f q.val) (t : ℝ) :
    HasDerivAt (fun s ↦ f (d * orbit A s).val) (dfield f A (d * orbit A t).val) t := by
  have h : HasDerivAt (fun s ↦ (d * orbit A s).val) ((d * orbit A t).val * A) t := by
    rw [Units.val_mul,mul_assoc]
    exact (hasDerivAt_exp_smul_const (𝕂:=ℝ) A t).const_mul d.val
  exact ((hf _).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h

theorem along_zero (f : Z → ℂ) (A : Z) (d : Zˣ)
    (hf : ∀ q : Zˣ, ContDiffAt ℝ ∞ f q.val) :
    HasDerivAt (fun s ↦ f (d * orbit A s).val) (dfield f A d.val) 0 := by
  simpa only [orbit_zero,mul_one] using along f A d hf 0

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open NormedSpace
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {X : ClassicalSpace K n}

def coord (K : Type u) [Field K] [NumberField K]
    (i j : Ix.{u} n) (s : Emb K) : Mat K n →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (⟨⟨fun A ↦ (A i j).val s, fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩ :
    Mat K n →ₗ[ℝ] ℂ)

def ambient (x : X.V) (b : FiniteGL K n) (a : Mat K n) : ℂ :=
  if h : IsUnit a then (x.val h.unit b).down else 0

@[simp] theorem ambient_unit (x : X.V) (b : FiniteGL K n) (d : Factor K n) :
    ambient x b d.val = (x.val d b).down := by
  unfold ambient
  rw [dif_pos d.isUnit,show d.isUnit.unit = d from Units.ext rfl]

theorem chart (x : X.V) (b : FiniteGL K n) (d : Factor K n) :
    ContDiffAt ℝ ∞ (ambient x b) d.val := by
  obtain ⟨χ,hχ⟩ := X.central
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,X.positive⟩⟩⟩
  apply smooth_from_exp _ d
  let p : Mat K n → Factor K n := fun A ↦ d * expo A
  have hf : ∀ i j s, ContDiff ℝ ∞ (fun A ↦ ((p A).val i j).val s) := by
    intro i j s
    exact (coord K i j s).contDiff.comp (contDiff_const.mul exp_smooth)
  have hi : ∀ i j s, ContDiff ℝ ∞ (fun A ↦ (((p A)⁻¹).val i j).val s) := by
    intro i j s
    simp only [p,_root_.mul_inv_rev,Units.val_mul]
    exact (coord K i j s).contDiff.comp ((exp_smooth.comp contDiff_id.neg).mul contDiff_const)
  have hp := (placesModel K).smooth (X.slice_tests hχ b) p hf hi _ (show
    (fun g ↦ (x.val g b).down) ∈ X.sliceAt b from ⟨x,rfl⟩)
  have he : (fun A ↦ ambient x b (d.val * exp ℝ A)) = (fun A ↦ (x.val (p A) b).down) :=
    funext fun A ↦ ambient_unit x b (p A)
  rwa [he]

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open NormedSpace
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem det_smooth : ContDiff ℝ ∞ (Matrix.det : Mat K n → realRing K) := by
  have he (i j : Ix.{u} n) : ContDiff ℝ ∞ (fun A : Mat K n ↦ A i j) :=
    by
      let q : Mat K n →L[ℝ] (realRing K) :=
        LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ (realRing K) i j)
      exact ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=Mat K n) (F:=realRing K) (n:=∞) q
  have hp (σ : Equiv.Perm (Ix.{u} n)) (s : Finset (Ix.{u} n)) :
      ContDiff ℝ ∞ (fun A : Mat K n ↦ ∏ i ∈ s, A (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact contDiff_const
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (he _ _).mul ih
  change ContDiff ℝ ∞ (fun A : Mat K n ↦ A.det)
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (hp σ _)

def scalarLinear (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    realRing K →ₗ[ℝ] Mat K n where
  toFun := Matrix.scalar (Ix.{u} n)
  map_add' := map_add _
  map_smul' r x := by
    change Matrix.scalar _ (r • x) = r • Matrix.scalar _ x
    rw [Matrix.scalar_apply,Matrix.scalar_apply]
    exact Matrix.diagonal_smul r (fun _ ↦ x)

theorem scalar_smooth : ContDiff ℝ ∞ (Matrix.scalar (Ix.{u} n) : realRing K → Mat K n) :=
  by
    let q : realRing K →L[ℝ] Mat K n := LinearMap.toContinuousLinearMap (scalarLinear K n)
    exact ContinuousLinearMap.contDiff (𝕜:=ℝ) (F:=Mat K n) (E:=realRing K) (n:=∞) q

theorem det_scalar (a : (realRing K)ˣ) :
    GeneralLinearGroup.det (Adelic.scalar n a) = a ^ n := by
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply]
  change (Matrix.scalar _ a.val).det = a.val ^ n
  rw [Matrix.scalar_apply,Matrix.det_diagonal,Finset.prod_const,Finset.card_univ]
  change a.val ^ Fintype.card (ULift.{u} (Fin n)) = _
  rw [Fintype.card_ulift,Fintype.card_fin]

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open NormedSpace
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

def axisRoot (A : Mat K n) (t : ℝ) : (realRing K)ˣ :=
  GeneralLinearGroup.det (orbit ((n:ℝ)⁻¹ • A) t)

@[simp] theorem axisRoot_zero (A : Mat K n) : axisRoot A 0 = 1 := by
  rw [axisRoot,orbit_zero,map_one]

theorem axisRoot_smooth (A : Mat K n) :
    ContDiff ℝ ∞ (fun t ↦ (axisRoot A t).val) :=
  (det_smooth (K:=K) (n:=n)).comp (orbit_smooth ((n:ℝ)⁻¹ • A))

theorem axisRoot_back (A : Mat K n) :
    ContDiff ℝ ∞ (fun t ↦ ((axisRoot A t)⁻¹).val) := by
  simp only [axisRoot,←map_inv]
  exact (det_smooth (K:=K) (n:=n)).comp (orbit_back ((n:ℝ)⁻¹ • A))

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- SpLie
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open NormedSpace
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {Z : Type*} [NormedRing Z] [NormedAlgebra ℝ Z] [CompleteSpace Z]

theorem along_mul (A : Z) (d : Zˣ) :
    HasDerivAt (fun t ↦ (d * orbit A t).val) (d.val * A) 0 := by
  simpa only [zero_smul,exp_zero,one_mul] using
    (hasDerivAt_exp_smul_const (𝕂:=ℝ) A 0).const_mul d.val

theorem field_along {f : Z → ℂ} (A B : Z) (d : Zˣ) (hf : ContDiffAt ℝ ∞ f d.val) :
    HasDerivAt (fun t ↦ dfield f B (d * orbit A t).val)
      (fderiv ℝ (fderiv ℝ f) d.val (d.val * A) (d.val * B) + dfield f (A * B) d.val) 0 := by
  have h0 : (d * orbit A 0).val = d.val := by rw [orbit_zero,mul_one]
  have h : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) d.val) (d * orbit A 0).val := by
    rw [h0]
    exact ((hf.fderiv_right (m:=1) (WithTop.coe_le_coe.mpr (le_top (a:=((1:ℕ∞)+1))))).differentiableAt le_rfl).hasFDerivAt
  have hu := along_mul A d
  have hc := (h.comp_hasDerivAt 0 hu).clm_apply (hu.mul_const B)
  simp only [Function.comp_apply,h0,mul_assoc] at hc
  exact hc

theorem field_bracket {f : Z → ℂ} (A B : Z) (d : Zˣ) (hf : ContDiffAt ℝ ∞ f d.val) :
    HasDerivAt (fun t ↦ dfield f B (d * orbit A t).val - dfield f A (d * orbit B t).val)
      (dfield f (A * B - B * A) d.val) 0 := by
  have h := (field_along A B d hf).sub (field_along B A d hf)
  have he := hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top (a:=(2:ℕ∞))))
  rw [he _ _,add_sub_add_left_eq_sub] at h
  simpa only [dfield,mul_sub,map_sub] using h

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open NormedSpace
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

def slPath (A : Mat K n) (t : ℝ) : Factor K n :=
  orbit A t * Adelic.scalar n (axisRoot A t)⁻¹

theorem slPath_smooth (A : Mat K n) :
    ContDiff ℝ ∞ (fun t ↦ (slPath A t).val) :=
  (orbit_smooth A).mul ((scalar_smooth (K:=K) (n:=n)).comp (axisRoot_back A))

theorem slPath_back (A : Mat K n) :
    ContDiff ℝ ∞ (fun t ↦ ((slPath A t)⁻¹).val) := by
  simp only [slPath,_root_.mul_inv_rev,← map_inv,inv_inv,Units.val_mul]
  exact ((scalar_smooth (K:=K) (n:=n)).comp (axisRoot_smooth A)).mul (orbit_back A)

theorem smooth_coord {q : ℝ → Mat K n} (hq : ContDiff ℝ ∞ q)
    (i j : Ix.{u} n) (s : Emb K) : DifferentiableAt ℝ (fun t ↦ (q t i j).val s) 0 := by
  have hh := ContinuousLinearMap.contDiff (𝕜:=ℝ) (n:=∞) (E:=Mat K n) (F:=ℂ) (coord K i j s)
  exact (hh.comp hq).differentiable (by simp) 0

def slArc (hn : 0 < n) (A : Mat K n) : Arc K n where
  path := slPath A
  start := by simp [slPath]
  special t := by
    rw [slPath,map_mul,det_scalar,inv_pow,axisRoot,←map_pow,orbit_pow A t hn,mul_inv_cancel]
  forward s i j := smooth_coord (slPath_smooth A) i j s
  backward s i j := smooth_coord (slPath_back A) i j s

theorem rebuild (A : Mat K n) (t : ℝ) :
    slPath A t * Adelic.scalar n (axisRoot A t) = orbit A t := by
  rw [slPath,map_inv,inv_mul_cancel_right]

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open NormedSpace
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {X : ClassicalSpace K n}

def pointDiff (x : X.V) (A : Mat K n) (g : Point K n) : ℂ :=
  dfield (ambient x g.2) A g.1.val

theorem ambient_path (x : X.V) (g : Point K n) (A : Mat K n) :
    HasDerivAt (fun t ↦ (x.val (g.1 * orbit A t) g.2).down) (pointDiff x A g) 0 := by
  refine (along_zero (ambient x g.2) A g.1 (chart x g.2)).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun t ↦ (ambient_unit x g.2 (g.1 * orbit A t)).symm

theorem orbit_param (x : X.V) (g : Point K n) (A : Mat K n) (t : ℝ) :
    HasDerivAt (fun s ↦ (x.val (g.1 * orbit A s) g.2).down)
      (pointDiff x A (g.1 * orbit A t,g.2)) t := by
  refine (along (ambient x g.2) A g.1 (chart x g.2) t).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun s ↦ (ambient_unit x g.2 (g.1 * orbit A s)).symm

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open NormedSpace
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {X : ClassicalSpace K n} {χ : Idelic K →* ℂˣ}

def centralPath (χ : Idelic K →* ℂˣ) (A : Mat K n) (t : ℝ) : ℂ :=
  (χ (1,coordinates (axisRoot A t))).val

@[simp] theorem centralPath_zero (χ : Idelic K →* ℂˣ) (A : Mat K n) :
    centralPath χ A 0 = 1 := by
  unfold centralPath
  rw [axisRoot_zero,map_one,show ((1,1):Idelic K) = 1 from rfl,map_one]
  rfl

theorem sl_value (h : Central X.V χ) (x : X.V) (d : Factor K n)
    (b : FiniteGL K n) (A : Mat K n) (t : ℝ) :
    (x.val (d * orbit A t) b).down =
      centralPath χ A t * (x.val (d * slPath A t) b).down := by
  have ha := h.action (axisRoot A t) 1 x (d * slPath A t,b)
  rw [map_one,Prod.mk_mul_mk,mul_one,mul_assoc,rebuild] at ha
  exact congrArg ULift.down ha

theorem centralPath_diff (h : Central X.V χ) (A : Mat K n) :
    DifferentiableAt ℝ (centralPath χ A) 0 := by
  obtain ⟨y,hy,h0⟩ := (X.V.ne_bot_iff).mp X.discrete.nonzero
  let x : X.V := ⟨y,hy⟩
  obtain ⟨d,b,hdb⟩ : ∃ d b, (x.val d b).down ≠ 0 := by
    by_contra! hx
    exact h0 (funext fun d ↦ funext fun b ↦ ULift.ext _ _ (hx d b))
  let r := slArc X.positive A
  let f := fun t ↦ (x.val (d * slPath A t) b).down
  have hg : DifferentiableAt ℝ f 0 :=
    ((X.discrete.toMinimal.toInvariant.derive r x).choose_spec d b).differentiableAt
  have hn : f 0 ≠ 0 := by
    change (x.val (d * r.path 0) b).down ≠ _
    rwa [r.start,mul_one]
  have hf := (ambient_path x (d,b) A).differentiableAt
  refine (hf.div hg hn).congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.eventually_ne hn] with t ht
  change centralPath χ A t = (x.val (d * orbit A t) b).down / f t
  rw [sl_value h]
  exact (mul_div_cancel_right₀ _ ht).symm

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open NormedSpace
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

abbrev Ops (X : ClassicalSpace K n) := Module.End Coefficient.{u} X.V

def operate (X : ClassicalSpace K n) (A : Mat K n) : Ops X :=
  algebraMap Coefficient.{u} (Ops X) (ULift.up (deriv (centralPath X.central.choose A) 0)) +
    X.discrete.toMinimal.toInvariant.direction (slArc X.positive A)

theorem differential (X : ClassicalSpace K n) (A : Mat K n) :
    operate X A ∈ X.differentialAlgebra :=
  X.differentialAlgebra.add_mem (X.differentialAlgebra.algebraMap_mem _) (Algebra.subset_adjoin ⟨_,rfl⟩)

variable {X : ClassicalSpace K n}

def ev (x : X.V) (g : Point K n) : ℂ := (value x.val g).down

theorem ev_ext {x y : X.V} (h : ∀ g, ev x g = ev y g) : x = y :=
  Subtype.ext (funext fun d ↦ funext fun b ↦ ULift.ext _ _ (h (d,b)))

theorem operate_ev (x : X.V) (A : Mat K n) (g : Point K n) :
    ev (operate X A x) g = pointDiff x A g := by
  let r := slArc X.positive A
  let χ := X.central.choose
  have hc : Central X.V χ := X.central.choose_spec
  have h := (centralPath_diff hc A).hasDerivAt.mul
    ((X.discrete.toMinimal.toInvariant.derive r x).choose_spec g.1 g.2)
  rw [r.start,mul_one,centralPath_zero,one_mul] at h
  apply HasDerivAt.unique _ (ambient_path x g A)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (sl_value hc x g.1 g.2 A))

theorem evolve (x : X.V) (A : Mat K n) (g : Point K n) (t : ℝ) :
    HasDerivAt (fun s ↦ ev x (g.1 * orbit A s,g.2))
      (ev (operate X A x) (g.1 * orbit A t,g.2)) t := by
  rw [operate_ev]
  exact orbit_param x g A t

theorem evolve_zero (x : X.V) (A : Mat K n) (g : Point K n) :
    HasDerivAt (fun s ↦ ev x (g.1 * orbit A s,g.2)) (ev (operate X A x) g) 0 := by
  rw [operate_ev]
  exact ambient_path x g A

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open NormedSpace
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


theorem dfield_smul {Z : Type*} [NormedRing Z] [NormedAlgebra ℝ Z] (f : Z → ℂ)
    (d a : Z) (r : ℝ) : dfield f (r • a) d = r • dfield f a d := by
  unfold dfield
  rw [mul_smul_comm,map_smul]

def diffOp (X : ClassicalSpace K n) : Mat K n →ₗ[ℝ] Ops X where
  toFun := operate X
  map_add' A B := by
    apply LinearMap.ext
    intro x
    apply ev_ext
    intro g
    change ev (operate X (A+B) x) g = ev (operate X A x) g + ev (operate X B x) g
    simp only [operate_ev,pointDiff,dfield,mul_add,map_add]
  map_smul' r A := by
    apply LinearMap.ext
    intro x
    apply ev_ext
    intro g
    change ev (operate X (r • A) x) g = r • ev (operate X A x) g
    rw [operate_ev,operate_ev]
    exact dfield_smul _ _ A r

theorem lie_action (X : ClassicalSpace K n) (A B : Mat K n) :
    diffOp X (A * B - B * A) = diffOp X A * diffOp X B - diffOp X B * diffOp X A := by
  apply LinearMap.ext
  intro x
  apply ev_ext
  intro g
  change ev (operate X (A * B - B * A) x) g =
    ev (operate X A (operate X B x)) g - ev (operate X B (operate X A x)) g
  rw [operate_ev]
  have h := (evolve_zero (operate X B x) A g).sub (evolve_zero (operate X A x) B g)
  apply HasDerivAt.unique _ h
  apply (field_bracket A B g.1 (chart x g.2 g.1)).congr_of_eventuallyEq
  filter_upwards with t
  rw [operate_ev,operate_ev]
  rfl

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

end


-- SpRotation
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open NormedSpace
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem diff_from_inj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (u : E →ₗ[ℝ] F) (hu : Function.Injective u) {p : ℝ → E}
    (hp : DifferentiableAt ℝ (fun t ↦ u (p t)) 0) : DifferentiableAt ℝ p 0 := by
  obtain ⟨v,hv⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  let w : F →L[ℝ] E := LinearMap.toContinuousLinearMap v
  have he : p = w ∘ fun t ↦ u (p t) :=
    funext fun t ↦ (DFunLike.congr_fun hv (p t)).symm
  rw [he]
  exact w.differentiableAt.comp _ hp

theorem arc_diff (r : Arc K n) : DifferentiableAt ℝ (fun t ↦ (r.path t).val) 0 := by
  let f : Mat K n →ₗ[ℝ] (Ix.{u} n → Ix.{u} n → Emb K → ℂ) :=
    LinearMap.pi fun i ↦ LinearMap.pi fun j ↦ LinearMap.pi fun s ↦ (coord K i j s).toLinearMap
  have hf : Function.Injective f := by
    intro A B h
    exact Matrix.ext fun i j ↦ Subtype.ext (congrFun (congrFun h i) j)
  apply diff_from_inj (E:=Mat K n) f hf
  exact differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦
    differentiableAt_pi.mpr fun s ↦ r.forward s i j

theorem tangent_is_op (X : ClassicalSpace K n) (r : Arc K n) :
    ∃ A : Mat K n, X.discrete.toMinimal.toInvariant.direction r = diffOp X A := by
  let F := fun t ↦ (r.path t).val
  refine ⟨deriv F 0,?_⟩
  apply LinearMap.ext
  intro x
  apply ev_ext
  rintro ⟨d,b⟩
  change _ = ev (operate X (deriv F 0) x) (d,b)
  rw [operate_ev]
  have h : HasDerivAt (fun t ↦ (d * r.path t).val) (d.val * deriv F 0) 0 :=
    (arc_diff r).hasDerivAt.const_mul d.val
  have hc : HasFDerivAt (ambient x b) (fderiv ℝ (ambient x b) d.val) (d * r.path 0).val := by
    rw [r.start,mul_one]
    exact ((chart x b d).differentiableAt (by simp)).hasFDerivAt
  apply HasDerivAt.unique ((X.discrete.toMinimal.toInvariant.derive r x).choose_spec d b)
  exact (hc.comp_hasDerivAt 0 h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (ambient_unit x b (d * r.path t)).symm)

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open NormedSpace
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

section
variable {Z : Type*} [Ring Z] [Algebra ℝ Z]

def adjoint (k : Zˣ) : Z ≃ₗ[ℝ] Z where
  toFun x := k.val * x * (k⁻¹).val
  invFun x := (k⁻¹).val * x * k.val
  left_inv x := by dsimp only; rw [←mul_assoc,Units.inv_mul_cancel_left,Units.inv_mul_cancel_right]
  right_inv x := by dsimp only; rw [←mul_assoc,Units.mul_inv_cancel_left,Units.mul_inv_cancel_right]
  map_add' x y := by rw [mul_add,add_mul]
  map_smul' r x := by rw [mul_smul_comm,smul_mul_assoc]; rfl
end

theorem adjoint_orbit {Z : Type*} [NormedRing Z] [NormedAlgebra ℝ Z] [CompleteSpace Z]
    (k : Zˣ) (A : Z) (t : ℝ) :
    orbit (adjoint k A) t * k = k * orbit A t := by
  apply Units.ext
  change exp ℝ (t • (k.val * A * (k⁻¹).val)) * k.val = k.val * exp ℝ (t • A)
  rw [← smul_mul_assoc,←mul_smul_comm,NormedSpace.exp_units_conj,Units.inv_mul_cancel_right]

abbrev rotate (X : ClassicalSpace K n) := X.discrete.toMinimal.toInvariant.rotate

theorem rotate_op (X : ClassicalSpace K n) (k : unitary K n) (A : Mat K n) :
    diffOp X (adjoint k.val A) * rotate X k = rotate X k * diffOp X A := by
  apply LinearMap.ext
  intro x
  apply ev_ext
  rintro ⟨d,b⟩
  have h := evolve_zero (rotate X k x) (adjoint k.val A) (d,b)
  have ht := evolve_zero x A (d*k.val,b)
  apply HasDerivAt.unique h
  refine ht.congr_of_eventuallyEq ?_
  filter_upwards with t
  change (x.val (d * orbit (adjoint k.val A) t * k.val) b).down =
    (x.val (d * k.val * orbit A t) b).down
  rw [mul_assoc,adjoint_orbit,mul_assoc]

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

end


-- SpPair
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

namespace Tensor
variable {R : Type*} [Ring R] [Algebra ℝ R]

structure Pair {I : Type*} [Fintype I] (tr : R →ₗ[ℝ] ℝ) (a b : I → R) : Prop where
  cyclic : ∀ x y, tr (x * y) = tr (y * x)
  left : ∀ x, ∑ i, tr (x * b i) • a i = x
  right : ∀ x, ∑ i, tr (a i * x) • b i = x

variable {I : Type*} [Fintype I] {tr : R →ₗ[ℝ] ℝ} {a b : I → R}

theorem Pair.flip (h : Pair tr a b) : Pair tr b a where
  cyclic := h.cyclic
  left x := by simp_rw [h.cyclic x]; exact h.right _
  right x := by simp_rw [h.cyclic _ x]; exact h.left _

theorem orthogonal [FiniteDimensional ℝ R] (tr : R →ₗ[ℝ] ℝ) (d : R →ₗ[ℝ] R)
    (hc : ∀ x y, tr (x * y) = tr (y * x)) (hd : ∀ x, d (d x) = x)
    (hs : ∀ x y, tr (x * d y) = tr (y * d x))
    (hp : ∀ x, 0 ≤ tr (x * d x)) (hz : ∀ x, tr (x * d x) = 0 → x = 0) :
    ∃ e : Fin (Module.finrank ℝ R) → R, Pair tr e (d ∘ e) := by
  letI core : InnerProductSpace.Core ℝ R := {
    inner := fun x y ↦ tr (x * d y)
    conj_inner_symm := fun x y ↦ hs _ _
    re_inner_nonneg := hp
    add_left := fun x y z ↦ by rw [add_mul,map_add]
    smul_left := fun x y r ↦ by
      change tr ((r • x) * d y) = r * tr (x * d y)
      rw [smul_mul_assoc,map_smul,smul_eq_mul]
    definite := hz }
  letI : NormedAddCommGroup R := InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℝ)
  letI : InnerProductSpace ℝ R := InnerProductSpace.ofCore core
  let e := stdOrthonormalBasis ℝ R
  refine ⟨e,hc,?_,?_⟩
  · intro x
    simp only [Function.comp_apply]
    simp_rw [hs x]
    exact e.sum_repr' x
  intro x
  have h := congrArg d (e.sum_repr' (d x))
  change d (∑ i, tr (e i * d (d x)) • e i) = d (d x) at h
  simp only [map_sum,map_smul,hd] at h
  exact h

end Tensor

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

namespace Tensor
variable {R : Type*} [Ring R] [Algebra ℝ R]
variable {I : Type*} [Fintype I] {tr : R →ₗ[ℝ] ℝ} {a b : I → R}
variable {E : Type*} [Ring E] [Algebra ℝ E]
variable (D : R →ₗ[ℝ] E)

theorem Pair.transfer (h : Pair tr a b) (F : R →ₗ[ℝ] E) (p q : R → R)
    (he : ∀ x y, tr (p x * y) = tr (x * q y)) :
    ∑ i, D (p (a i)) * F (b i) = ∑ j, D (a j) * F (q (b j)) := by
  calc
    _ = ∑ i, ∑ j, tr (p (a i) * b j) • (D (a j) * F (b i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← congrArg D (h.left (p (a i))),map_sum,Finset.sum_mul]
      simp only [map_smul,smul_mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [he]
      rw [← congrArg F (h.right (q (b j))),map_sum,Finset.mul_sum]
      simp only [map_smul,mul_smul_comm]

def quad (a b : I → R) : E := ∑ i, D (a i) * D (b i)

theorem Pair.invariance (h : Pair tr a b) (k : Rˣ) :
    quad D (adjoint k ∘ a) (adjoint k ∘ b) = quad D a b := by
  have ht : ∀ x y, tr (adjoint k x * y) = tr (x * (adjoint k).symm y) := by
    intro x y
    change tr (k.val * x * (k⁻¹).val * y) = tr (x * ((k⁻¹).val * y * k.val))
    rw [←mul_assoc x,←mul_assoc x,h.cyclic _ k.val]
    simp only [mul_assoc]
  have e := h.transfer D (D.comp (adjoint k).toLinearMap) (adjoint k) ((adjoint k).symm) ht
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe] at e
  exact e.trans (Finset.sum_congr rfl fun i _ ↦ by
    change D (a i) * D (adjoint k ((adjoint k).symm (b i))) = _
    rw [LinearEquiv.apply_symm_apply])

end Tensor

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

namespace Tensor
variable {R : Type*} [Ring R] [Algebra ℝ R]
variable {I : Type*} [Fintype I] {tr : R →ₗ[ℝ] ℝ} {a b : I → R}
variable {E : Type*} [Ring E] [Algebra ℝ E]
variable (D : R →ₗ[ℝ] E)

theorem Pair.central (h : Pair tr a b)
    (hD : ∀ x y, D (x * y - y * x) = D x * D y - D y * D x) (z : R) :
    Commute (quad D a b) (D z) := by
  have hp : ∀ x y, tr ((x * z - z * x) * y) = tr (x * (z * y - y * z)) := by
    intro x y
    rw [sub_mul,mul_sub,map_sub,map_sub,mul_assoc,mul_assoc z,h.cyclic z,mul_assoc]
  have e := h.transfer D D (fun x ↦ x * z - z * x) (fun y ↦ z * y - y * z) hp
  simp only [hD,sub_mul,mul_sub,mul_assoc,Finset.sum_sub_distrib] at e
  have he := sub_right_inj.mp e
  unfold Commute SemiconjBy quad
  rw [Finset.sum_mul,Finset.mul_sum]
  simpa only [mul_assoc] using he.symm

theorem Pair.commutes (h : Pair tr a b) (k : Rˣ) (g : E)
    (hg : ∀ x, D (adjoint k x) * g = g * D x) : Commute (quad D a b) g := by
  unfold Commute SemiconjBy
  calc
    _ = quad D (adjoint k ∘ a) (adjoint k ∘ b) * g := by rw [h.invariance]
    _ = g * quad D a b := by
      unfold quad
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Function.comp_apply,mul_assoc,hg]
      rw [←mul_assoc,hg,mul_assoc]

theorem pair_square (a b : I → R) :
    ∑ i, D (a i + b i) * D (a i + b i) =
      (quad D a b + quad D b a) + (quad D a b + quad D b a) +
        ∑ i, D (a i - b i) * D (a i - b i) := by
  unfold quad
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_add,map_sub]
  noncomm_ring

end Tensor

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end
