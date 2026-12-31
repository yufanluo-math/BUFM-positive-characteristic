import CoreBatch10561
import CoreBatch16111
import CoreBatch10649
import CoreBatch10680


-- HZFoundation
section



/-! # The integral setup on Fontaine's ring -/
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
namespace Fundamental

theorem inK (a : Acris p) : a.val ∈ Odr p := by
  obtain ⟨f,_,h⟩ := a.property
  exact SeriesRing.Expands.mem h

theorem upward (p : ℕ) [Fact p.Prime] : ∃ u : Acris p, toA p (ξ p)^p = p*u := by
  have hu : SeriesRing.Scaled (Acris p) p (into p (ξ p)^p) := by
    simpa using SeriesRing.gamma_scaled (Fact.out : p.Prime).pos (dividedBase p) (ξ p)
      (show 0 < 1 by decide)
  obtain ⟨u,hu,e⟩ := hu
  exact ⟨⟨u,hu⟩,Subtype.ext (by
    change (Acris p).subtype (toA p (ξ p)^p) = (Acris p).subtype (p * ⟨u,hu⟩)
    rw [map_pow,map_mul,map_natCast]
    exact e)⟩

theorem reflection {u : Acris p} (hu : toA p (ξ p)^p = p*u)
    (k : ℕ) (a : Witt p) (b : Acris p)
    (he : (p:Acris p)^k * toA p a = u*b) : ∃ c : Witt p, a = ξ p^p*c := by
  have hf : (p:Acris p)^(k+1) * toA p a = toA p (ξ p)^p*b := by
    rw [hu,pow_succ',mul_assoc,he,mul_assoc]
  have hg := congrArg (Acris p).subtype hf
  simp only [map_mul,map_pow,map_natCast] at hg
  have h0 : (p:FieldOfPeriods p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

  apply (reflected p).power (integral_map _) p a _
    (mul_mem (pow_mem ((dividedBase p).denom p) (k+1)) (inK b))
  rw [inv_pow,mul_left_comm]
  apply mul_left_cancel₀ (pow_ne_zero (k+1) h0)
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ h0)]
  exact hg

theorem witt_q (p : ℕ) [Fact p.Prime] :
    WittVector.frobenius (ξ p) = p - ((p:Witt p)-ξ p)^p := by
  rw [show ξ p = p - rep p (uniformizer (chosen p)) from rfl,
    map_sub,map_natCast,rep_frob,sub_sub_cancel]

def restriction (p : ℕ) [Fact p.Prime] : Acris p →+* Acris p :=
  (((Bcris p).subtype.comp (constructed p).φ.toRingHom).comp
    (Subring.inclusion (integral_le p))).codRestrict (Acris p)
      (fun a ↦ (constructed p).integral _ a.property)

theorem follows (a : Witt p) :
    restriction p (toA p a) = toA p (WittVector.frobenius a) :=
  Subtype.ext (congrArg (Bcris p).subtype ((constructed p).witt a))

theorem exists_setup (p : ℕ) [Fact p.Prime] :
    ∃ d : Setup p (Witt p) (Acris p), d.i = toA p ∧ d.q = ξ p ∧
      d.φ = restriction p ∧ d.σ = WittVector.frobenius := by
  obtain ⟨u,hu⟩ := upward p
  obtain ⟨f,hf,hn⟩ := divided_power _ _ (witt_q p) hu
  have h0 : toA p (ξ p) ≠ 0 := fun h ↦ (reflected p).regular (congrArg (Acris p).subtype h)

  have hnz : u ≠ 0 := fun h ↦ pow_ne_zero p h0 (hu.trans (by rw [h,mul_zero]))
  exact ⟨⟨_,_,u,_,_,f,hnz,hu,reflection hu,follows,
    (follows _).trans hf,hn⟩,rfl,rfl,rfl,rfl⟩

end Fundamental


end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- HZAtDR
section


/-! # The integral embedding and finite approximation in the de Rham filtration -/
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


namespace Fundamental
open BUFM.Periods.DividedPowers

def intoDR (p : ℕ) [Fact p.Prime] : Acris p →+* Odr p :=
  (Acris p).subtype.codRestrict (Odr p) inK

theorem punit (p : ℕ) [Fact p.Prime] : IsUnit (p:Odr p) :=
  (datum p).prime_image (ident p)

theorem power_reflect (a : Witt p) (r : ℕ)
    (h : intoDR p (toA p (ξ p))^r ∣ intoDR p (toA p a)) : ξ p^r ∣ a := by
  obtain ⟨z,hz⟩ := h
  have e := congrArg (Odr p).subtype hz
  rw [map_mul,map_pow] at e
  exact (reflected p).power (integral_map _) r a _ z.property e

theorem parameters (p : ℕ) [Fact p.Prime] :
    Associated (intoDR p (toA p (ξ p))) (intoDR p (integralT p)) := by
  have h : Irreducible ((datum p).j (ident p) (datum p).s) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← (datum p).image_kernel,(datum p).image_maximal]
  exact IsDiscreteValuationRing.associated_of_irreducible (Odr p) h (uniformizes p)

theorem scalars_tails (p : ℕ) [Fact p.Prime] : SeriesRing.Tails p ℤ_[p] := by
  letI : IsAdicComplete (Ideal.span {(p:ℤ_[p])}) ℤ_[p] := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  refine SeriesRing.tails_of_series ?_ (fun a ↦ series_sums (π:=(p:ℤ_[p])) a)

  intro x hx
  apply IsHausdorff.haus (I:=Ideal.span {(p:ℤ_[p])}) inferInstance
  intro n
  rw [SModEq.sub_mem,sub_zero,smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact hx n

theorem truncate (a : Acris p) (r : ℕ) : ∃ w : Witt p,
    intoDR p (toA p (ξ p))^r ∣ intoDR p ((p:Acris p)^r*a - toA p w) := by
  obtain ⟨f,_,hf⟩ := a.property
  obtain ⟨z,hz,he⟩ := hf r
  obtain ⟨w,hw⟩ := denominators_clear (into p) (ξ p) f r
  obtain ⟨c,hc⟩ := SeriesRing.factorial_scalar p r
  have hh := congrArg ((into p).comp (scalars p)) hc
  rw [map_pow,map_natCast,map_mul,map_natCast,RingHom.comp_apply] at hh
  have hv : into p (w * scalars p c) =
      (p:FieldOfPeriods p)^r * partialSum (into p) (ξ p) f r := by
    rw [map_mul,hw,hh]
    ring
  refine ⟨w * scalars p c,(p:Odr p)^r * ⟨z,hz⟩,?_⟩
  apply (show Function.Injective (Odr p).subtype from Subtype.val_injective)
  simp only [map_mul,map_pow,map_natCast,map_sub]

  rw [map_mul] at hv
  change (p:FieldOfPeriods p)^r * a.val - into p w * into p (scalars p c) =
    into p (ξ p)^r * ((p:FieldOfPeriods p)^r * z)
  change a.val = partialSum (into p) (ξ p) f r + (into p (ξ p))^r * z at he
  rw [he,hv]
  ring

end Fundamental


end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- HZAdic
section



/-! # Adic convergence and the integral image constraint -/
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


namespace Fundamental

def gamma (p : ℕ) [Fact p.Prime] (n : ℕ) : Acris p :=
  ⟨_,SeriesRing.gamma p (dividedBase p) (ξ p) n⟩

theorem factorial (n : ℕ) : (n.factorial:Acris p)*gamma p n = toA p (ξ p)^n := by
  apply Subtype.ext
  change (Acris p).subtype (n.factorial * gamma p n) = (Acris p).subtype (toA p (ξ p)^n)
  rw [map_mul,map_natCast,map_pow]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

theorem adic (v : Acris p) :
    ∃ f : ℕ → Witt p, SeriesRing.Null p f ∧
      SeriesRing.Converges p (fun n ↦ toA p (f n)*gamma p n) v := by
  obtain ⟨f,hf,he⟩ := v.property
  refine ⟨f,hf,?_⟩
  intro d
  obtain ⟨n,g,hg,hu,hw⟩ := DividedPowers.Null.extract (p:=p) (f:=f) hf d
  obtain ⟨y,hy⟩ := (integral_coordinates p).sum g
  have ev := DividedPowers.Expansion.compare
    (DividedPowers.separated_powers (integral_map (ξ p)) ((datum p).j_complete _))
    (integral_map (ξ p)) hu hw he hy
  let a := fun m ↦ toA p (f m)*gamma p m
  have ea : (p:Acris p)^d ∣ v - ∑ i ∈ Finset.range n, a i := by
    refine ⟨⟨y,g,hg,hy⟩,?_⟩
    apply (show Function.Injective (Acris p).subtype from Subtype.val_injective)

    simp only [map_sub,map_sum,a,map_mul,map_pow,map_natCast]
    exact sub_eq_iff_eq_add'.mpr ev
  have ed : ∀ i ≥ n, (p:Acris p)^d ∣ a i := by
    intro i hi
    unfold a
    rw [hw i hi,map_mul,map_pow,map_natCast,mul_assoc]
    exact dvd_mul_right _ _
  refine ⟨n,fun t ht ↦ ?_⟩
  simpa only [sub_sub_sub_cancel_right] using dvd_sub ea (SeriesRing.prefix_diff ed ht)

theorem all_tails (p : ℕ) [Fact p.Prime] : SeriesRing.Tails p (Acris p) :=
  SeriesRing.complete_pd (dividedBase p) (integral_coordinates p) (witt_tails p)

theorem frob_image (d : Setup p (Witt p) (Acris p)) (hi : d.i = toA p)
    (hq : d.q = ξ p) (j : ℕ) (a : Acris p) : d.φ a ∈ d.T j := by
  obtain ⟨f,hf,hg⟩ := adic a
  apply d.applied (scalars p) j (witt_tails p) (all_tails p) (separated_A p)
    (gamma p) _ f hf
  · rw [hi]; exact hg
  · rw [hi,hq]; exact factorial

end Fundamental


end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- HZShift
section



/-! # The first shifted projection of the tilt -/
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


namespace Fundamental

abbrev σW (p : ℕ) [Fact p.Prime] : Witt p ≃+* Witt p :=
  WittVector.frobeniusEquiv p (Ring p)

abbrev shifted (p : ℕ) [Fact p.Prime] : Witt p →+* Thick p :=
  (modP p).comp (σW p).symm.toRingHom

theorem onto (p : ℕ) [Fact p.Prime] : Function.Surjective (shifted p) := by
  intro b
  obtain ⟨z,hz⟩ := lift_rep_zero b
  refine ⟨σW p (rep p z),?_⟩
  change modP p ((σW p).symm _) = b
  rwa [RingEquiv.symm_apply_apply]

theorem frob_difference (a : Witt p) :
    (p:Witt p) ∣ σW p a - a^p := by
  rw [← Ideal.mem_span_singleton,WittVector.mem_span_p_iff_coeff_zero_eq_zero,
    ← WittVector.constantCoeff_apply,map_sub,map_pow]
  exact sub_eq_zero.mpr (WittVector.coeff_frobenius_charP p a 0)

theorem shift_frob (a : Witt p) :
    shifted p (WittVector.frobenius a) = (shifted p a)^p := by
  obtain ⟨z,hz⟩ := frob_difference a
  change shifted p (σW p a) = _
  rw [sub_eq_iff_eq_add.mp hz,map_add,map_mul,map_natCast,CharP.cast_eq_zero (Thick p) p,
    zero_mul,zero_add,map_pow]

theorem shift_eq (a : Witt p) : (shifted p a)^p = modP p a := by
  rw [← shift_frob]
  exact congrArg (modP p) ((σW p).symm_apply_apply a)

theorem lower (a : Witt p) (h : (shifted p a)^p = 0) :
    ∃ b c : Witt p, a = p*b + ξ p*c := by
  rw [shift_eq] at h
  obtain ⟨x,y,he⟩ := division_mod h
  exact ⟨y,x,sub_eq_iff_eq_add.mp he⟩

theorem kernel (a : Witt p) : shifted p a = 0 ↔
    ∃ b c : Witt p, a = p*b + ξ p^p*c := by
  constructor
  · intro h
    obtain ⟨c,b,e⟩ := division_mod (w := (σW p).symm a) h
    obtain ⟨t,ht⟩ := frob_difference (ξ p)
    have ha := congrArg (σW p) (sub_eq_iff_eq_add.mp e)
    rw [RingEquiv.apply_symm_apply,map_add,map_mul,map_natCast,map_mul,
        sub_eq_iff_eq_add.mp ht] at ha
    exact ⟨σW p b + t*σW p c,σW p c,ha.trans (by ring)⟩
  rintro ⟨b,c,rfl⟩
  have hx : modP p (ξ p) = 0 := (Gauss.first_reduction p).kill
  rw [map_add,map_mul,map_natCast,map_mul,map_pow,shift_eq,hx,CharP.cast_eq_zero (Thick p) p]
  ring

end Fundamental


end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- HZArtin
section


/-! # Solution of the residue equations by integrality over the valuation ring -/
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
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected hiding X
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


namespace Fundamental

theorem artin (b c : Thick p) : ∃ z : Thick p, z^p-b*z=c := by
  obtain ⟨B,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨C',rfl⟩ := Ideal.Quotient.mk_surjective c
  let D := C B * X + C C'
  let P := X ^ p - D
  have hp := (Fact.out : p.Prime).one_lt
  have hd : D.natDegree < p := by
    apply lt_of_le_of_lt _ hp
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (le_of_eq natDegree_X))
      (by simp))
  have hm : P.Monic := monic_X_pow_sub (degree_lt_degree
    (show D.natDegree < (X ^ p : (Inertial.O p)[X]).natDegree by rwa [natDegree_X_pow]) |>.trans_le
      (le_of_eq (degree_X_pow p)))
  have hdP : P.natDegree = p := by
    unfold P
    rw [natDegree_sub_eq_left_of_natDegree_lt _,natDegree_X_pow]
    rwa [natDegree_X_pow]
  let f := algebraMap (Inertial.O p) (A p)
  have hv : (P.map f).degree ≠ 0 := by
    rw [degree_eq_natDegree (hm.map f).ne_zero,hm.natDegree_map f,hdP]
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (P.map f) hv
  have hx' : aeval x P = 0 := by
    rw [← eval_map_algebraMap]
    exact hx
  have hi : IsIntegral ℤ_[p] x :=
    isIntegral_trans (A := Inertial.O p) x ⟨P,hm,hx'⟩
  let y : Inertial.O p := ⟨x,hi⟩
  have he : y^p-B*y = C' := by
    apply Subtype.ext
    simp only [P,D,map_sub,map_pow,aeval_X,map_add,map_mul,aeval_C] at hx'
    exact sub_eq_iff_eq_add'.mpr (sub_eq_zero.mp hx')
  refine ⟨reduce p y,?_⟩
  change (reduce p y)^p - reduce p B * reduce p y = reduce p C'
  rw [← map_pow,← map_mul,← map_sub,he]

end Fundamental


end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- HZThick
section


/-! # The scalar kernel and the neighboring digit -/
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


namespace Fundamental

theorem scalar (b : Thick p) (h : b^p=b) : ∃ z : ℕ, b = z := by
  have hs := (Subfield.mem_bot_iff_pow_eq_self (residueClosure p) p
    (x := specialize p b)).mpr (by rw [← map_pow,h])
  rw [← ZMod.fieldRange_castHom_eq_bot p] at hs
  obtain ⟨a,ha⟩ := hs
  have hb : b ∈ constants p := ⟨1,by decide,by rw [iterateFrobenius_def,pow_one,h]⟩
  refine ⟨a.val,constants_inj hb (natCast_mem _ _) ?_⟩
  rw [map_natCast]
  exact ha.symm.trans (by conv => lhs;rw [← ZMod.natCast_zmod_val a,map_natCast])

theorem comparable (a b : Thick p) : a ∣ b ∨ b ∣ a := by
  have step (x y : Inertial.O p) (h : ‖emb (standardCp p) y.val‖ ≤ ‖emb (standardCp p) x.val‖) :
      x ∣ y := by
    by_cases he : x.val = 0
    · rw [he,map_zero,norm_zero] at h
      have hy : emb (standardCp p) y.val = 0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
      rw [map_eq_zero_iff _ (emb (standardCp p)).injective] at hy
      exact ⟨0, by rw [mul_zero];exact Subtype.ext hy⟩
    have hi : IsIntegral ℤ_[p] (y.val/x.val) := by
      apply integral_of_norm
      rw [map_div₀,norm_div]
      exact div_le_one_of_le₀ h (norm_nonneg _)
    exact ⟨⟨_,hi⟩,Subtype.ext (mul_div_cancel₀ _ he).symm⟩
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
  rcases le_total ‖emb (standardCp p) y.val‖ ‖emb (standardCp p) x.val‖ with h|h
  · exact .inl (map_dvd _ (step x y h))
  exact .inr (map_dvd _ (step y x h))

theorem small_root {a b : Thick p} (ha : a^p=0)
    (he : b^p = a^(p-1)*b) : a^(p-1)*b=0 := by
  rw [← he]
  rcases comparable a b with h|⟨z,hz⟩
  · obtain ⟨x,rfl⟩ := h
    rw [mul_pow,ha,zero_mul]
  have hp := (Fact.out : p.Prime).two_le
  have hs : (1-z^(p-1))*b^p = 0 := by
    rw [sub_mul,one_mul,sub_eq_zero]
    calc
      b^p = a^(p-1)*b := he
      _ = z^(p-1)*b^p := by rw [hz,mul_pow,mul_comm (b^_),mul_assoc,← pow_succ,
        Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  have h : b^p = z^(p-1)*b^p := by
    rw [sub_mul,one_mul,sub_eq_zero] at hs
    exact hs
  rw [hz,mul_pow,mul_comm] at ha
  calc
    b^p = z^(p-1) * (z^(p-1) * b^p) := by
      calc
        _ = z^(p-1) * b^p := h
        _ = _ := congrArg (fun w ↦ z^(p-1)*w) h
    _ = 0 := by
      rw [← mul_assoc,← pow_add,show p-1+(p-1)=p-2+p by omega,pow_add,mul_assoc,ha,mul_zero]

end Fundamental


end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- HZDigitLaws
section




/-! # Residue laws for the shifted Witt map -/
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


namespace Fundamental

theorem digitLaws (p : ℕ) [Fact p.Prime] :
    FiniteFiltration.Digits p (ξ p) WittVector.frobenius (shifted p) :=
  ⟨onto p,shift_frob,kernel,lower,artin,
    fun _ he ↦ small_root ((shift_eq (ξ p)).trans (Gauss.first_reduction p).kill) he,scalar⟩

end Fundamental


end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- HZIntegral
section





/-! # The two integral assertions for the canonical Frobenius -/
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


namespace Fundamental
open FiniteFiltration.Setup

variable {j : ℕ}

theorem eigenspace (hj : 0 < j) (hd : p ∣ j) (y : Acris p)
    (hy : intoDR p (integralT p)^weight p j ∣ intoDR p y)
    (hf : restriction p y = (p:Acris p)^weight p j * y) :
    ∃ (m : ℕ) (a : ℤ_[p]), (p:Acris p)^m*y = toA p (scalars p a) * integralT p^weight p j := by
  obtain ⟨d,hi,hq,hF,hσ⟩ := exists_setup p
  letI : Nontrivial (Thick p) := (specialize p).domain_nontrivial
  have D : FiniteFiltration.Digits p d.q d.σ (shifted p) := by rw [hq,hσ];exact digitLaws p
  have hx : intoDR p (d.i d.q)^weight p j ∣ intoDR p (integralT p^weight p j) := by
    rw [hi,hq,map_pow]
    exact pow_dvd_pow_of_dvd (parameters p).dvd _
  have h0 : integralT p ≠ 0 := fun e ↦ tate_ne p (congrArg (Acris p).subtype e)
  have ht := integral_eigen _ (follows (p:=p))
  refine d.compare D (frob_image d hi hq j) (separated_A p) (intoDR p) (punit p)
    ?_ hj hd ((toA p).comp (scalars p)) (scalars_tails p) hx ?_ ?_ ?_ (pow_ne_zero _ h0)
  · rw [hi,hq];exact power_reflect
  · exact hx.trans (by rw [map_pow];exact hy)
  · rw [hF,map_pow,ht,mul_pow]
  · rw [hF];exact hf

theorem integral_onto (hj : 0 < j) (hd : p ∣ j) (a : Acris p) :
    ∃ (m : ℕ) (y : Acris p),
      intoDR p (integralT p)^weight p j ∣ intoDR p y ∧
      restriction p y = (p:Acris p)^weight p j * (y + (p:Acris p)^m*a) := by
  obtain ⟨d,hi,hq,hF,hσ⟩ := exists_setup p
  letI : Nontrivial (Thick p) := (specialize p).domain_nontrivial
  have D : FiniteFiltration.Digits p d.q d.σ (shifted p) := by rw [hq,hσ];exact digitLaws p
  obtain ⟨w,hw⟩ := truncate a (weight p j)
  rw [← hi,← hq] at hw
  obtain ⟨y,hy,he⟩ := d.solve_all D (frob_image d hi hq j) (separated_A p)
    (intoDR p) (punit p) hj hd (witt_tails p) (all_tails p) a hw
  rw [hF] at he
  rw [hi,hq] at hy
  exact ⟨_,y,(pow_dvd_pow_of_dvd (parameters p).symm.dvd _).trans hy,he⟩

end Fundamental


end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end
