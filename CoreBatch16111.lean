import CoreBatch16105
import CoreBatch00667
import CanonicalRoots
import FilterZero
import CoreBatch00721
import Mathlib.RingTheory.WittVector.Complete
import CoreBatch10019
import CoreBatch00693
import CoreBatch10414


-- PDBridge
section



/-! # Using the completed sums and null tails in the integral subring -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}

open BUFM.Periods.DividedPowers
variable [CharZero E] (B : Base k D)

theorem as_expansion (x : E) :
    x ∈ ring p q B ↔ ∃ f : ℕ → W, DividedPowers.Null p f ∧ Expansion D k q f x := Iff.rfl

theorem integral_scaled (hp : p.Prime)
    (hc : IsAdicComplete (Ideal.span {(⟨k q,B.coef q⟩ : D)}) D)
    (hf : Null p f) (h : f 0 = 0) (he : Expands D k q f x) :
    Scaled (ring p q B) p (x^p) := by
  obtain ⟨n,g,hg,h₀,h₁⟩ := DividedPowers.Null.extract (show DividedPowers.Null p f from hf) 1
  obtain ⟨a,ha⟩ := completed_sum k q B.coef B.denom hc g
  apply scaled_of_tail hp B q h n x
  refine ⟨a,⟨g,hg,ha⟩,?_⟩
  have e := Expansion.compare (separated_powers (B.coef q) hc) (B.coef q)
    h₀ h₁ (show Expansion D k q f x from he) ha
  rw [pow_one] at e
  exact e

theorem integral_action (p : ℕ)
    (σ : W →+* W) (τ : E →+* E) (hσ : q ∣ σ q)
    (ht : ∀ w, τ (k w) = k (σ w)) (hs : ∀ x ∈ D, τ x ∈ D)
    (hx : x ∈ ring p q B) : τ x ∈ ring p q B := by
  obtain ⟨u,hu⟩ := hσ
  obtain ⟨f,hf,e⟩ := (as_expansion B x).mp hx
  exact ⟨_,hf.twistSeries σ u,e.transport σ τ u (B.coef u) hu ht hs⟩

end BUFM.Periods.SeriesRing

end
end


-- CanonicalCrystal
section




/-! # The crystalline subring, its scalar map and its natural Galois action -/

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

def dividedBase (p : ℕ) [Fact p.Prime] : SeriesRing.Base (into p) (Odr p) where
  coef := integral_map
  denom := all_inverses (digits p)

def Acris (p : ℕ) [Fact p.Prime] : Subring (FieldOfPeriods p) :=
  SeriesRing.ring p (ξ p) (dividedBase p)

theorem into_A (a : Witt p) : into p a ∈ Acris p :=
  SeriesRing.coefficient _ _ _ _

theorem tate_series (p : ℕ) [Fact p.Prime] :
    ∃ a : Witt p, SeriesRing.Expands (Odr p) (into p) (ξ p)
        (SeriesRing.logarithm a) (tate p) := by
  obtain ⟨a,ha⟩ := cyclotomic_division p
  refine ⟨a,SeriesRing.expand_log (dividedBase p) p a ha ?_⟩
  have eq : (pi p).val = into p (ξ p) / p := (datum p).b_val _
  rw [← eq]
  exact tate_log p

theorem tate_in_A (p : ℕ) [Fact p.Prime] : tate p ∈ Acris p := by
  obtain ⟨a,ha⟩ := tate_series p
  exact ⟨_,SeriesRing.logarithm_null (Fact.out : p.Prime).pos a,ha⟩

theorem tate_scaled (p : ℕ) [Fact p.Prime] : SeriesRing.Scaled (Acris p) p ((tate p)^p) := by
  obtain ⟨a,ha⟩ := tate_series p
  exact SeriesRing.integral_scaled (dividedBase p) Fact.out ((datum p).j_complete _)
    (SeriesRing.logarithm_null (Fact.out : p.Prime).pos a) rfl ha

def Bcris (p : ℕ) [Fact p.Prime] : Subring (FieldOfPeriods p) :=
  SeriesRing.away (Acris p) (tate p) (tate_in_A p)

theorem integral_le (p : ℕ) [Fact p.Prime] : Acris p ≤ Bcris p :=
  SeriesRing.into_away (tate_in_A p)

theorem base_in_cris (a : ℚ_[p]) : baseMap p a ∈ Bcris p := by
  apply SeriesRing.p_adic (baseMap p)
  · intro z
    rw [integral_map_base]
    exact integral_le p (into_A _)
  exact SeriesRing.p_inv (tate_in_A p) (tate_scaled p)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

def crystallineBase (p : ℕ) [Fact p.Prime] : ℚ_[p] →+* Bcris p :=
  (baseMap p).codRestrict (Bcris p) base_in_cris

def crystallineAlg (p : ℕ) [Fact p.Prime] : Algebra ℚ_[p] (Bcris p) :=
  (crystallineBase p).toAlgebra

attribute [local instance] crystallineAlg

def wittMap (p : ℕ) [Fact p.Prime] : Witt p →+* Bcris p :=
  (into p).codRestrict (Bcris p) (fun w ↦ integral_le p (into_A w))

def tUnit (p : ℕ) [Fact p.Prime] : (Bcris p)ˣ :=
  (SeriesRing.t_unit (tate_in_A p) (tate_ne p)).unit

theorem action_on_A (g : G p) (x : FieldOfPeriods p) (hx : x ∈ Acris p) :
    (operations p).fractionAction g x ∈ Acris p := by
  have hd : ξ p ∣ Tilt.action g (ξ p) := by
    apply divides
    rw [equivariant,period_zero (theta p) eval,map_zero]
  exact SeriesRing.integral_action (dividedBase p) p (Tilt.action g)
    ((operations p).fractionAction g).toRingHom hd
    ((datum p).equivariant_j (operations p) g) ((datum p).preserved (operations p) g) hx

theorem action_on_B (g : G p) (x : FieldOfPeriods p) (hx : x ∈ Bcris p) :
    (operations p).fractionAction g x ∈ Bcris p := by
  refine SeriesRing.stable (tate_in_A p) ((operations p).fractionAction g).toRingHom
    (action_on_A g) ⟨integralBase p ((χ g)⁻¹).val, into_A _,?_⟩ hx
  change integralBase p ((χ g)⁻¹).val * (operations p).fractionAction g (tate p) = _
  rw [tate_transform,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]

def onCrystal (p : ℕ) [Fact p.Prime] : G p →* (Bcris p ≃ₐ[ℚ_[p]] Bcris p) :=
  SeriesRing.linearAction
    (SeriesRing.limitAction (operations p).fractionAction (Bcris p) action_on_B)
    (fun g a ↦ Subtype.ext (fixed_rational g a))

theorem positive_scalars (p : ℕ) [Fact p.Prime] (a : ℚ_[p]) :
    (Bcris p).subtype (algebraMap ℚ_[p] (Bcris p) a) ∈ Odr p :=
  ⟨(datum p).base (scalars p) a,rfl⟩

def integralPart (p : ℕ) [Fact p.Prime] : Subring (Bcris p) :=
  (Acris p).comap (Bcris p).subtype

open BUFM.Periods.DividedPowers

theorem presentation (p : ℕ) [Fact p.Prime] :
    Integral p (wittMap p) (Bcris p).subtype (ξ p) (Odr p) (integralPart p) := by
  have hd : SeriesImage p (wittMap p) (Bcris p).subtype (ξ p) (Odr p) (integralPart p) := by
    intro x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    intro hx
    exact ⟨⟨x,integral_le p hx⟩,hx,rfl⟩
  have e := hd.presentation integral_map (all_inverses (digits p)) ((datum p).j_complete _)
  have hq : into p (ξ p) = (p:FieldOfPeriods p) * (pi p).val :=
    (congrArg Subtype.val ((datum p).scaled_b (ident p))).symm
  exact e.integral Fact.out Subtype.val_injective hq (digits p)

/-- The Frobenius on the specified ring, with its integral restriction and
the degree-zero part of the fundamental exact sequence. -/
structure Frobenius (p : ℕ) [Fact p.Prime] where
  φ : Bcris p →ₐ[ℚ_[p]] Bcris p
  witt : ∀ a, φ (wittMap p a) = wittMap p (WittVector.frobenius a)
  integral : ∀ a : Bcris p, a.val ∈ Acris p → (φ a).val ∈ Acris p
  fundamental : FilterZero.Fundamental (Bcris p).subtype (Odr p) (positive_scalars p) φ

theorem unique_frobenius (M N : Frobenius p) : M.φ = N.φ := by
  apply AlgHom.ext
  intro a
  exact (presentation p).on_fraction_ring Subtype.val_injective M.φ.toRingHom N.φ.toRingHom
    M.integral N.integral (fun x ↦ (M.witt x).trans (N.witt x).symm)
    (tUnit p) (tate_in_A p) (fun x ↦ x.property) a

instance frobenius_unique (p : ℕ) [Fact p.Prime] : Subsingleton (Frobenius p) where
  allEq M N := by
    have he := unique_frobenius M N
    cases M
    cases N
    cases he
    rfl

def crystal (M : Frobenius p) : Crystal p where
  R := Bcris p
  σ := onCrystal p
  j := wittMap p
  φ := M.φ
  t := tUnit p
  scalar a := Subtype.ext (integral_map_base a).symm
  galois g a := Subtype.ext ((datum p).equivariant_j (operations p) g a)
  frob := M.witt

abbrev Frobenii := ∀ (p : ℕ) [Fact p.Prime], Frobenius p

def FontaineTheorem : Prop := ∀ (p : ℕ) [Fact p.Prime], Nonempty (Frobenius p)

def selected (H : FontaineTheorem) : Frobenii := fun p _ ↦ Classical.choice (H p)

def family (M : Frobenii) : FamilyBase := ⟨fun p _ ↦ crystal (M p)⟩

end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end
end


-- PDWitt
section




/-! # Witt expansions and the extension of Frobenius to the integral crystalline ring -/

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

attribute [local instance] crystallineAlg
open BUFM.Periods.DividedPowers

theorem witt_tails (p : ℕ) [Fact p.Prime] : SeriesRing.Tails p (Witt p) := by
  refine SeriesRing.tails_of_series ?_ (fun a ↦ series_sums (π:=(p:Witt p)) a)
  intro x hx
  apply IsHausdorff.haus (I:=Ideal.span {(p:Witt p)}) inferInstance
  intro n
  rw [SModEq.sub_mem,sub_zero,smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact hx n

theorem integral_coordinates (p : ℕ) [Fact p.Prime] :
    SeriesRing.Coordinates (into p) (ξ p) (Odr p) where
  sum f := completed_sum (into p) (ξ p) integral_map (all_inverses (digits p))
    ((datum p).j_complete _) f
  unique := by
    intro f x y hx hy
    apply sub_eq_zero.mp
    apply separated_powers (integral_map (ξ p)) ((datum p).j_complete _)
    intro n
    obtain ⟨a,ha,ea⟩ := hx n
    obtain ⟨b,hb,eb⟩ := hy n
    refine ⟨a-b,sub_mem ha hb,?_⟩
    rw [ea,eb,add_sub_add_left_eq_sub,mul_sub]

theorem reflected (p : ℕ) [Fact p.Prime] :
    SeriesRing.Reflects (into p) (ξ p) (Odr p) where
  regular := by
    have h : (p:FieldOfPeriods p) * (pi p).val = into p (ξ p) :=
      congrArg Subtype.val ((datum p).scaled_b (ident p))
    rw [←h]
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) ?_
    exact fun e ↦ ((datum p).b_irreducible (ident p)).ne_zero (Subtype.ext e)
  first := by
    intro w z hz he
    have h : inside p w = inside p (ξ p) * ⟨z,hz⟩ := Subtype.ext he
    apply divides
    rw [←integral_res,h,map_mul,integral_res,period_zero (theta p) eval,zero_mul]

def toA (p : ℕ) [Fact p.Prime] : Witt p →+* Acris p :=
  (into p).codRestrict (Acris p) into_A

theorem separated_A (p : ℕ) [Fact p.Prime] :
    SeriesRing.Separated p (Acris p) := by
  intro x hx
  let e : Acris p →+* Bcris p := Subring.inclusion (integral_le p)
  have h : e x = 0 := by
    apply (presentation p).separated
    intro d
    obtain ⟨y,hy⟩ := hx d
    refine ⟨e y,y.prop,?_⟩
    rw [hy,map_mul,map_pow,map_natCast]
  exact Subtype.ext (congrArg (Bcris p).subtype h)

theorem existence (p : ℕ) [Fact p.Prime] :
    ∃ F : Acris p →+* Acris p, ∀ a : Witt p, F (toA p a) = toA p (WittVector.frobenius a) :=
  SeriesRing.substitute (Fact.out : p.Prime).pos (dividedBase p) (integral_coordinates p)
    (witt_tails p) (separated_A p) (reflected p)
    (SeriesRing.admitsFrob (dividedBase p) (scalars p) WittVector.frobenius
      (show ξ p = p - rep p (uniformizer (chosen p)) from rfl) (rep_frob _))


end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end
end


-- AlgebraicDigits
section



/-! # Multiplicative representatives of algebraic towers in the Witt ring -/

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

open BUFM.Periods.ResidueIndex
namespace Gauss

def lifts (p : ℕ) [Fact p.Prime] : Submonoid (Witt p) where
  carrier := {a | ∃ z : towers p, z.val 0 ≠ 0 ∧ a = rep p z}
  one_mem' := ⟨1,one_ne_zero,(map_one _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨z,hz,rfl⟩ ⟨t,ht,rfl⟩
    exact ⟨z*t,mul_ne_zero hz ht,(map_mul _ _ _).symm⟩

abbrev lead (p : ℕ) [Fact p.Prime] := rep p (uniformizer (chosen p))
abbrev red (p : ℕ) [Fact p.Prime] := (specialize p).comp (modP p)

theorem start (p : ℕ) [Fact p.Prime] :
    (uniformizer (chosen p)).val 0 = (p : A p) := (chosen p).start

theorem chain {z u : towers p} (hz : z.val 0 ≠ 0)
    (h : ‖emb (standardCp p) (u.val 0)‖ ≤ ‖emb (standardCp p) (z.val 0)‖) :
    ∃ t : towers p, u = z * t := by
  have hn (n : ℕ) : z.val n ≠ 0 := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      intro he
      exact ih (by rw [←z.prop.2 n,he,zero_pow (Fact.out : p.Prime).ne_zero])
  have hi : IsIntegral ℤ_[p] (u.val 0 / z.val 0) := by
    apply integral_of_norm
    rw [map_div₀,norm_div]
    exact div_le_one_of_le₀ h (norm_nonneg _)
  refine ⟨⟨fun n ↦ u.val n / z.val n,hi,fun n ↦ ?_⟩,?_⟩
  · rw [div_pow,u.prop.2,z.prop.2]
  · apply Subtype.ext
    funext n
    exact (mul_div_cancel₀ (u.val n) (hn n)).symm

theorem compare {a b : Witt p} (ha : a ∈ lifts p) (hb : b ∈ lifts p) :
    ∃ c ∈ lifts p, a = b*c ∨ b = a*c := by
  obtain ⟨z,hz,rfl⟩ := ha
  obtain ⟨u,hu,rfl⟩ := hb
  rcases le_total ‖emb (standardCp p) (u.val 0)‖ ‖emb (standardCp p) (z.val 0)‖ with h|h
  · obtain ⟨t,rfl⟩ := chain hz h
    exact ⟨rep p t,⟨t,right_ne_zero_of_mul hu,rfl⟩,Or.inr (map_mul _ _ _)⟩
  · obtain ⟨t,rfl⟩ := chain hu h
    exact ⟨rep p t,⟨t,right_ne_zero_of_mul hz,rfl⟩,Or.inl (map_mul _ _ _)⟩

theorem nonzero {a : Witt p} (ha : a ∈ lifts p) : inside p a ≠ 0 := by
  obtain ⟨t,ht,rfl⟩ := ha
  intro e
  have he := integral_res (rep p t)
  rw [e,map_zero,Fontaine.eval] at he
  exact ht ((emb (standardCp p)).injective (he.symm.trans (map_zero _).symm))

end Gauss
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- AlgebraicNormPower
section



/-! # The norm of an algebraic integer raised to its orbit size -/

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

open BUFM.Periods.ResidueIndex
namespace Gauss

variable {L : IntermediateField ℚ_[p] (A p)}
open IntermediateField

open Finset

theorem orbit_norm (a : A p) :
    ∃ (n : ℕ) (_ : 0 < n) (y : ℚ_[p]), ‖emb (standardCp p) a‖ ^ n = ‖y‖ := by
  let E := IntermediateField.adjoin ℚ_[p] ({a} : Set (A p))
  letI : FiniteDimensional ℚ_[p] E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral a)
  have hf : (Set.range fun g : G p ↦ g a).Finite :=
    BUFM.FixedField.finite_orbit E id id ⟨a,mem_adjoin_simple_self _ _⟩
  let T := hf.toFinset
  have hm (x : A p) : x ∈ T ↔ ∃ g : G p, g a = x := by simp only [T,Set.Finite.mem_toFinset,Set.mem_range]
  let z := ∏ x ∈ T, x
  have hb : z ∈ (⊥ : IntermediateField ℚ_[p] (A p)) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ_[p] (A p))]
    apply (mem_fixedField_iff _ _).mpr
    intro g _
    dsimp only [z]
    rw [map_prod]
    refine Finset.prod_bij (fun x _ ↦ g x) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x hx
      obtain ⟨d,rfl⟩ := (hm x).mp hx
      exact (hm _).mpr ⟨g*d,rfl⟩
    · exact fun _ _ _ _ h ↦ g.injective h
    · intro x hx
      obtain ⟨d,rfl⟩ := (hm x).mp hx
      exact ⟨_,(hm _).mpr ⟨g⁻¹*d,rfl⟩,g.apply_symm_apply (d a)⟩
  obtain ⟨y,hy⟩ := IntermediateField.mem_bot.mp hb
  refine ⟨T.card,card_pos.mpr ⟨a,(hm a).mpr ⟨1,rfl⟩⟩,y,?_⟩
  rw [←base_norm y,hy]
  dsimp only [z]
  rw [map_prod,norm_prod,←Finset.prod_const]
  apply Finset.prod_congr rfl
  intro b hb
  obtain ⟨g,rfl⟩ := (hm _).mp hb
  rw [←on_base]
  exact (RationalSen.preserves_norm (standardCp p) g (emb (standardCp p) a)).symm

theorem norm_power {a : A p} (ha : a ≠ 0) (hu : ‖emb (standardCp p) a‖ ≤ 1) :
    ∃ (n : ℕ) (_ : 0 < n) (d : ℕ), ‖emb (standardCp p) a‖^n = ‖(p : (standardCp p).C)‖^d := by
  obtain ⟨n,hn,y,hy⟩ := orbit_norm a
  let z : ℤ_[p] := ⟨y,by rw [←hy];exact pow_le_one₀ (norm_nonneg _) hu⟩
  have hz : z ≠ 0 := by
    intro h
    have he : y = 0 := congrArg Subtype.val h
    rw [he,norm_zero] at hy
    exact pow_ne_zero n (norm_ne_zero_iff.mpr ((map_ne_zero_iff _ (emb (standardCp p)).injective).mpr ha)) hy
  refine ⟨n,hn,z.valuation,hy.trans ?_⟩
  have h : ‖(p : (standardCp p).C)‖ = ‖(p : ℚ_[p])‖ := by simpa using base_norm (p : ℚ_[p])
  rw [h,←norm_pow,padicNormE.norm_p_pow]
  exact PadicInt.norm_eq_zpow_neg_valuation hz

end Gauss
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- CanonicalPackage
section



/-! # A de Rham field and a crystalline algebra in the same universe -/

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

attribute [local instance] fieldAlgebra char crystallineAlg IntegralDatum.dvr_image
  IntegralDatum.complete_image IntegralDatum.dvr_positive

variable (M : Frobenii)

def copyField (p : ℕ) [Fact p.Prime] :
    FieldOfPeriods p ≃+* ULift.{u} (FieldOfPeriods p) := ULift.ringEquiv.symm

def ambient (M : Frobenii) (p : ℕ) [Fact p.Prime] :
    Ambient.{u} ((Tilt.base (family M)).rings.cris p) where
  Y := ULift.{u} (FieldOfPeriods p)
  ι := (copyField.{u} p).toRingHom.comp (Bcris p).subtype
  injective := (copyField.{u} p).injective.comp Subtype.val_injective
  x := copyField.{u} p (kummer p)

abbrev carried (M : Frobenii) (p : ℕ) [Fact p.Prime] :
    FieldOfPeriods p ≃+* (ambient.{u} M p).Y := copyField.{u} p

theorem carries_scalar (a : ℚ_[p]) :
    carried.{u} M p (baseMap p a) = algebraMap ℚ_[p] (ambient.{u} M p).Y a :=
  (ambient.{u} M p).on_scalars a

def raw (p : ℕ) [Fact p.Prime] : RawField.{u} (Tilt.base (family M)).rings p where
  V := ambient.{u} M p
  ρ := IntegralDatum.onAmbient (carried.{u} M p) (scalars p) (carries_scalar M)
    (operations p) fixed_integer
  onC g a := IntegralDatum.on_carried (carried.{u} M p) (scalars p) (carries_scalar M)
    (operations p) fixed_integer g (show Bcris p from a).val
  O := IntegralDatum.positive (carried.{u} M p) (scalars p) (carries_scalar M)
  valuation := IntegralDatum.dvr_positive _ _ _
  complete := IntegralDatum.complete_positive (carried.{u} M p) (scalars p) (carries_scalar M)
  fractions := IntegralDatum.fractions_positive (carried.{u} M p) (scalars p) (carries_scalar M)
  θ := IntegralDatum.evaluation (carried.{u} M p) (scalars p) (carries_scalar M) reduction_scalar
  onto := IntegralDatum.evaluation_onto (carried.{u} M p) (scalars p) (carries_scalar M)
    reduction_scalar
  onPlus := IntegralDatum.on_positive (carried.{u} M p) (scalars p) (carries_scalar M)
    reduction_scalar (operations p) fixed_integer
  constants a ha he := (M p).fundamental.constants a ha (((datum p).mem_plus (carried.{u} M p) _).mp he)

def packageOf : Package.{u} := ⟨family M,raw.{u} M⟩

theorem integral (p : ℕ) [Fact p.Prime] : integralAt (packageOf.{u} M) p :=
  (datum p).k_mem (carried.{u} M p)

theorem restrict_eq (a : Witt p) :
    restricted (packageOf.{u} M) (integral.{u} M p) a = theta p a :=
  (datum p).residue_j (carried.{u} M p) a

theorem comparison (p : ℕ) [Fact p.Prime] :
    IntegralReduction (packageOf.{u} M) (integral.{u} M p) where
  eval z := (restrict_eq M _).trans (eval _)
  bounded w := by rw [restrict_eq];exact bound _

theorem tate_parameter (p : ℕ) [Fact p.Prime] :
    tateParameter (packageOf.{u} M) p :=
  (datum p).uniformizer (carried.{u} M p) (tateInt p) (uniformizes p)

theorem carry_pi (p : ℕ) [Fact p.Prime] :
    (β (packageOf.{u} M) (integral.{u} M p)).val = carried.{u} M p (pi p).val := by
  let V := ambient.{u} M p
  let e := carried.{u} M p
  change (algebraMap ℚ_[p] V.Y ((p:ℚ_[p])⁻¹)) * e (into p (ξ p)) = e (pi p).val
  rw [map_inv₀,map_natCast,(datum p).b_val,map_div₀,map_natCast]
  exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

theorem both_logs (p : ℕ) [Fact p.Prime] :
    Envelope.Logarithms (packageOf.{u} M) (integral.{u} M p) := by
  let e := carried.{u} M p
  have h := (datum p).mem_plus e
  constructor
  · have ht := SeriesRing.change_log e h (1-(roots p).system.e 1) (pi p).val
      (tate p) (tate_log p)
    rw [map_sub,map_one,root_eq] at ht
    rw [carry_pi]
    exact ht
  · rw [carry_pi]
    exact SeriesRing.change_log e h (pi p).val (pi p).val (kummer p) (kummer_log p)

theorem integral_series (p : ℕ) [Fact p.Prime] :
    Envelope.bySeries (packageOf.{u} M) p (integralPart p) := by
  let e := carried.{u} M p
  intro x
  obtain ⟨a,rfl⟩ := e.surjective x
  constructor
  · rintro ⟨b,hb,he⟩
    have eq : (show Bcris p from b).val = a := e.injective he
    subst a
    obtain ⟨f,hf,hs⟩ := (show SeriesRing.integral p (into p) (ξ p) (Odr p)
      (show Bcris p from b).val from hb)
    exact ⟨f,hf,(SeriesRing.change_series e ((datum p).mem_plus e) (into p) (ξ p) f _).mp hs⟩
  rintro ⟨f,hf,hs⟩
  have ha : a ∈ Acris p :=
    ⟨f,hf,(SeriesRing.change_series e ((datum p).mem_plus e) (into p) (ξ p) f a).mpr hs⟩
  exact ⟨(⟨a,integral_le p ha⟩ : Bcris p),ha,rfl⟩

theorem realized : Envelope.integralSeries (packageOf.{u} M) := by
  intro p hp
  refine ⟨integral M p,comparison M p,tate_parameter M p,both_logs M p,
    integralPart p,integral_series M p,?_,?_⟩
  · exact (M p).integral
  intro x
  obtain ⟨n,hn⟩ := (show Bcris p from x).property
  exact ⟨n,hn⟩

theorem surjective : filteredSurjective (packageOf.{u} M) := by
  intro p hp a
  obtain ⟨b,hb,he⟩ := (M p).fundamental.onto a
  exact ⟨b,((datum p).mem_plus (carried.{u} M p) b.val).mpr hb,he⟩

end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end
end


-- PDTate
section


/-! # The cyclotomic eigenvector before inverting its period -/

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

attribute [local instance] crystallineAlg
open BUFM.Periods.DividedPowers

def integralT (p : ℕ) [Fact p.Prime] : Acris p := ⟨tate p,tate_in_A p⟩

theorem presentation_A (p : ℕ) [Fact p.Prime] :
    Integral p (toA p) (Acris p).subtype (ξ p) (Odr p) ⊤ := by
  have hd : SeriesImage p (toA p) (Acris p).subtype (ξ p) (Odr p) ⊤ := by
    intro x
    constructor
    · rintro ⟨a,_,rfl⟩
      exact a.prop
    intro hx
    exact ⟨⟨x,hx⟩,Subring.mem_top _,rfl⟩
  have e := hd.presentation integral_map (all_inverses (digits p)) ((datum p).j_complete _)
  have hq : (Acris p).subtype (toA p (ξ p)) = (p:FieldOfPeriods p) * (pi p).val :=
    (congrArg Subtype.val ((datum p).scaled_b (ident p))).symm
  exact e.integral Fact.out Subtype.val_injective hq (digits p)

theorem integral_eigen (F : Acris p →+* Acris p)
    (h : ∀ a : Witt p, F (toA p a) = toA p (WittVector.frobenius a)) :
    F (integralT p) = (p:Acris p) * integralT p := by
  have hp := (Fact.out : p.Prime).pos
  let z := power (chosen p) 1
  let u := rep p z
  have hu : F (toA p u) = toA p u ^ p := by rw [h,rep_frob,map_pow]
  refine (presentation_A p).frobenius_period Subtype.val_injective hp F
    (fun _ _ ↦ Subring.mem_top _) hu (fun m hm ↦ ?_)
  have hd : ξ p ∣ 1-u := by
    apply divides
    unfold u z
    rw [map_sub,map_one,eval,power_zero_level,map_one,sub_self]
  have hq : (Acris p).subtype (toA p (ξ p)) = (p:FieldOfPeriods p) * (pi p).val :=
    (congrArg Subtype.val ((datum p).scaled_b (ident p))).symm
  exact (presentation_A p).estimate Subtype.val_injective hp (pi p).prop
    (separated_powers (pi p).prop ((datum p).b_complete _)) hq hd
    (t:=integralT p) (tate_log p) hm

theorem fixed_scalars (x : ℤ_[p]) :
    WittVector.frobenius (scalars p x) = scalars p x := by
  apply WittVector.ext
  intro i
  unfold scalars
  rw [RingHom.comp_apply,WittVector.coeff_frobenius_charP,WittVector.map_coeff,←map_pow]
  congr 1
  exact ZMod.pow_card _

end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end
end


-- PDExtension
section



/-! # The rational Frobenius on the crystalline ring -/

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

attribute [local instance] crystallineAlg
open BUFM.Periods.DividedPowers

theorem fixes_base (F : Bcris p →+* Bcris p)
    (h : ∀ a, F (wittMap p a) = wittMap p (WittVector.frobenius a))
    (x : ℚ_[p]) :
    F (algebraMap ℚ_[p] (Bcris p) x) = algebraMap ℚ_[p] (Bcris p) x := by
  have e : F.comp (crystallineBase p) = crystallineBase p := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p])
    ext1 y
    change F (crystallineBase p (algebraMap ℤ_[p] ℚ_[p] y)) = crystallineBase p (algebraMap ℤ_[p] ℚ_[p] y)
    have h' : crystallineBase p (algebraMap ℤ_[p] ℚ_[p] y) =
        wittMap p (scalars p y) := Subtype.ext (integral_map_base y)
    rw [h',h,fixed_scalars]
  exact DFunLike.congr_fun e x

structure Lifted (p : ℕ) [Fact p.Prime] where
  φ : Bcris p →ₐ[ℚ_[p]] Bcris p
  witt : ∀ a, φ (wittMap p a) = wittMap p (WittVector.frobenius a)
  integral : ∀ a : Bcris p, a.val ∈ Acris p → (φ a).val ∈ Acris p

theorem exists_lift (p : ℕ) [Fact p.Prime] : Nonempty (Lifted p) := by
  obtain ⟨F,hF⟩ := existence p
  let e := Subring.inclusion (integral_le p)
  have ht : IsUnit ((e.comp F) (integralT p)) := by
    rw [RingHom.comp_apply,integral_eigen F hF,map_mul,map_natCast]
    have h : IsUnit (p:Bcris p) := by
      have hu := (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr
        (Fact.out : p.Prime).ne_zero : (p:ℚ_[p]) ≠ 0)).map (crystallineBase p)
      rwa [map_natCast] at hu
    exact h.mul (SeriesRing.t_unit (tate_in_A p) (tate_ne p))
  obtain ⟨φ,hφ⟩ := SeriesRing.away_lift (tate_in_A p) (tate_ne p) (e.comp F) ht
  have hw (a : Witt p) : φ (wittMap p a) = wittMap p (WittVector.frobenius a) :=
    (hφ (toA p a)).trans (congrArg e (hF a))
  refine ⟨⟨⟨φ,fixes_base φ hw⟩,hw,?_⟩⟩
  intro a ha
  have he : φ a = e (F ⟨a.val,ha⟩) := hφ ⟨a.val,ha⟩
  change (φ a).val ∈ Acris p
  rw [he]
  exact (F ⟨a.val,ha⟩).prop

def constructed (p : ℕ) [Fact p.Prime] : Lifted p := Classical.choice (exists_lift p)

theorem Lifted.unique (M N : Lifted p) : M.φ = N.φ := by
  apply AlgHom.ext
  intro a
  exact (presentation p).on_fraction_ring Subtype.val_injective M.φ.toRingHom N.φ.toRingHom
    M.integral N.integral (fun x ↦ (M.witt x).trans (N.witt x).symm)
    (tUnit p) (tate_in_A p) (fun x ↦ x.property) a

/-- Fontaine's fundamental sequence in degree zero for the constructed operator. -/
def FundamentalSequence : Prop := ∀ (p : ℕ) [Fact p.Prime],
    FilterZero.Fundamental (Bcris p).subtype (Odr p) (positive_scalars p) (constructed p).φ

theorem complete_frobenius (h : FundamentalSequence) : FontaineTheorem := fun p _ ↦
  ⟨⟨(constructed p).φ,(constructed p).witt,(constructed p).integral,h p⟩⟩

end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end
end


-- PrincipalUnitRoot
section



/-! # Prime-to-p division of a principal unit inside the given algebraic field -/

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

open BUFM.Periods.ResidueIndex
namespace Gauss

variable {L : IntermediateField ℚ_[p] (A p)}
open IntermediateField

theorem principal_solution {a : Inertial.O p} (ha : residue _ a = 1)
    {n : ℕ} (hn : 0 < n) (hc : (n : residueClosure p) ≠ 0) :
    ∃ y : Inertial.O p, residue _ y = 1 ∧ y^n = a := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq a.val hn
  let z : Inertial.O p := ⟨y,IsIntegral.of_pow hn (by rw [hy];exact a.prop)⟩
  have hz : z^n = a := Subtype.ext hy
  have he : (residue _ z) ^ n = 1 := by rw [←map_pow,hz,ha]
  letI : NeZero n := ⟨hn.ne'⟩
  have hne : residue _ z ≠ 0 := by
    intro hh
    rw [hh,zero_pow hn.ne'] at he
    exact zero_ne_one he
  obtain ⟨t,ht⟩ := rootsInTheIntegers p n hn
  obtain ⟨i,_,hi⟩ := (primitiveReduction hn hc ht).eq_pow_of_pow_eq_one
    (show ((residue _ z)⁻¹)^n = 1 by rw [inv_pow,he,inv_one])
  refine ⟨z*t^i,?_,?_⟩
  · rw [map_mul,map_pow,hi,mul_inv_cancel₀ hne]
  · rw [mul_pow,←pow_mul,mul_comm i n,pow_mul,ht.pow_eq_one,one_pow,mul_one,hz]

theorem principal_rigid {y z : Inertial.O p} (hy : residue _ y = 1)
    (hz : residue _ z = 1) {n : ℕ} (hn : 0 < n) (hc : (n : residueClosure p) ≠ 0)
    (he : y^n = z^n) : y = z := by
  have h : IsUnit z := (residue_ne_zero_iff_isUnit _).mp (by rw [hz];exact one_ne_zero)
  obtain ⟨b,hb⟩ := h.exists_right_inv
  have hr : residue _ b = 1 := by
    have e := congrArg (residue _) hb
    rwa [map_mul,hz,one_mul,map_one] at e
  have hd : (y*b)^n = 1 := by rw [mul_pow,he,←mul_pow,hb,one_pow]
  have he' : y*b = 1 := uniqueRoot hn hc hd (one_pow n)
    (by rw [map_mul,hy,hr,mul_one,map_one])
  exact (isUnit_of_mul_eq_one b z ((mul_comm _ _).trans hb)).mul_left_inj.mp
    (he'.trans hb.symm)

theorem principal_inside {a : Inertial.O p} (ha : a.val ∈ L) (h : residue _ a = 1)
    {n : ℕ} (hn : 0 < n) (hc : (n : residueClosure p) ≠ 0) :
    ∃ u ∈ L, u^n = a.val := by
  obtain ⟨y,hy,he⟩ := principal_solution h hn hc
  refine ⟨y.val,?_,congrArg Subtype.val he⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup L]
  apply (mem_fixedField_iff _ _).mpr
  intro g hg
  let e := onIntegral g
  have he' : e a = a := Subtype.ext ((mem_fixingSubgroup_iff L g).mp hg _ ha)
  have h' : e y - 1 ∈ maximalIdeal (Inertial.O p) := by
    rw [←map_one e,←map_sub]
    apply (show ¬IsUnit (e (y-1)) ↔ ¬IsUnit (y-1) from not_congr
      (isUnit_map_iff e _)).mpr
    exact (residue_eq_zero_iff _).mp (by rw [map_sub,hy,map_one,sub_self])
  have hr := (residue_eq_zero_iff _).mpr h'
  rw [map_sub,map_one,sub_eq_zero] at hr
  exact congrArg Subtype.val (principal_rigid hr hy hn hc (by rw [←map_pow,he,he']))

end Gauss
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- OrderOfUnits
section



/-! # The integer order vanishes on every algebraic unit -/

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

open BUFM.Periods.ResidueIndex
namespace Gauss

variable {L : IntermediateField ℚ_[p] (A p)}
open IntermediateField

theorem unit_of_norm {a : Inertial.O p} (h : ‖emb (standardCp p) a.val‖ = 1) :
    IsUnit a := by
  have hn : a.val ≠ 0 := fun e ↦ by rw [e,map_zero,norm_zero] at h;exact zero_ne_one h
  have hi : IsIntegral ℤ_[p] a.val⁻¹ := by
    apply integral_of_norm
    rw [map_inv₀,norm_inv,h,inv_one]
  exact isUnit_of_mul_eq_one a ⟨_,hi⟩ (Subtype.ext (mul_inv_cancel₀ hn))

theorem index_unit (v : IntegerOrder L.toSubfield p) {a : A p}
    (ha : a ∈ L) (h : ‖emb (standardCp p) a‖ = 1) : v.value a = 0 := by
  let u : Inertial.O p := ⟨a,integral_of_norm h.le⟩
  have hu : residue _ u ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr (unit_of_norm h)
  obtain ⟨m,hm,_,he⟩ := residue_exponent hu
  have hn : a ≠ 0 := fun e ↦ by rw [e,map_zero,norm_zero] at h;exact zero_ne_one h
  have ht : v.value (a^m) = 0 := by
    refine v.kills (pow_ne_zero m hn) (fun t ↦ ?_) (Fact.out : p.Prime).pos
    have hr : residue _ (u^m) = 1 := by rw [map_pow,he]
    exact principal_inside (L:=L) (a:=u^m) (pow_mem ha _) hr
      (Nat.succ_pos (p*t)) (by rw [Nat.cast_add,Nat.cast_mul,
        CharP.cast_eq_zero (residueClosure p) p,zero_mul,zero_add,Nat.cast_one];exact one_ne_zero)
  rw [v.pow ha hn] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

end Gauss
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- SimultaneousResidue
section


/-! # Simultaneous reduction of Witt vectors modulo p and the kernel of theta -/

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

open BUFM.Periods.ResidueIndex
namespace Gauss

theorem zero_lead (p : ℕ) [Fact p.Prime] : modP p (lead p) = 0 := by
  rw [lead,test_rep,zero_test]
  exact dvd_of_eq (Subtype.ext (start p).symm)

theorem chosen_digit (w : Witt p) (hw : modP p w ≠ 0) :
    ∃ b ∈ lifts p, modP p w = modP p b ∧ ∃ c, lead p = b*c ∧ red p c = 0 := by
  obtain ⟨z,hz⟩ := lift_rep_zero (modP p w)
  have hm : reduce p (component z 0) ≠ 0 := by rw [←test_rep,hz];exact hw
  have ht : ‖(p:(standardCp p).C)‖ < ‖emb (standardCp p) (z.val 0)‖ :=
    lt_of_not_ge (fun h ↦ hm (divisible_of_small h))
  have hn : z.val 0 ≠ 0 := fun e ↦ by
    rw [e,map_zero,norm_zero] at ht
    exact not_lt_of_ge (norm_nonneg _) ht
  obtain ⟨t,he⟩ := chain (u:=uniformizer (chosen p)) hn
    (by rw [start,map_natCast];exact ht.le)
  have h : lead p = rep p z * rep p t := by rw [lead,he,map_mul]
  refine ⟨rep p z,⟨z,hn,rfl⟩,hz.symm,rep p t,h,?_⟩
  by_contra hne
  rw [red,RingHom.comp_apply,test_rep] at hne
  have hu := (residue_ne_zero_iff_isUnit (component t 0)).mp hne
  have hi : IsUnit (modP p (rep p t)) := by rw [test_rep];exact hu.map _
  have hz' := zero_lead p
  rw [h,map_mul,←zero_mul (modP p (rep p t))] at hz'
  exact hw (hz.symm.trans (hi.mul_left_inj.mp hz'))

theorem lift_digits (p : ℕ) [Fact p.Prime] :
    ResidueIndex.Digits (lifts p) (lead p) (inside p) (modP p) (red p) where
  special := ⟨uniformizer (chosen p),by rw [start];exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero,rfl⟩
  regular := fun _ ↦ nonzero
  chain := fun _ ha _ hb ↦ compare ha hb
  lift := chosen_digit

theorem joint (p : ℕ) [Fact p.Prime] : JointKernel (modP p) (ξ p) p := by
  intro w hw
  obtain ⟨b,a,ha⟩ := division_mod hw
  exact ⟨a,b,sub_eq_iff_eq_add.mp ha⟩

theorem first_reduction (p : ℕ) [Fact p.Prime] :
    ResidueIndex.Reduction p (ξ p) (modP p) where
  kill := by rw [ξ,map_sub,map_natCast,CharP.cast_eq_zero (Thick p) p,zero_lead,sub_zero]
  prime := CharP.cast_eq_zero (Thick p) p

theorem final_reduction (p : ℕ) [Fact p.Prime] :
    ResidueIndex.Reduction p (ξ p) (red p) where
  kill := by rw [red,RingHom.comp_apply,(first_reduction p).kill,map_zero]
  prime := CharP.cast_eq_zero (residueClosure p) p

end Gauss
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- DiscreteGap
section



/-! # No value strictly between the norm of p and one -/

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

open BUFM.Periods.ResidueIndex
namespace Gauss

variable {L : IntermediateField ℚ_[p] (A p)}
open IntermediateField

theorem gap (v : IntegerOrder L.toSubfield p) {a : A p}
    (ha : a ∈ L) (hs : ‖emb (standardCp p) a‖ < 1) :
    ‖emb (standardCp p) a‖ ≤ ‖(p:(standardCp p).C)‖ := by
  by_cases hz : a = 0
  · rw [hz,map_zero,norm_zero]
    exact norm_nonneg _
  obtain ⟨n,hn,d,he⟩ := norm_power hz hs.le
  have hd : d ≠ 0 := by
    intro h
    rw [h,pow_zero] at he
    exact (pow_lt_one₀ (norm_nonneg _) hs hn.ne').ne he
  have hp : (p:A p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let u := a^n / (p:A p)^d
  have hu : u ∈ L := div_mem (pow_mem ha _) (pow_mem (_root_.natCast_mem L _) _)
  have hne : u ≠ 0 := div_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ hp)
  have he' : ‖emb (standardCp p) u‖ = 1 := by
    unfold u
    rw [map_div₀,map_pow,map_pow,map_natCast,norm_div,norm_pow,norm_pow,he]
    exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr (p_nonzero p)))
  have h := v.product hu (pow_mem (_root_.natCast_mem L.toSubfield p) d) hne (pow_ne_zero _ hp)
  dsimp only [u] at h
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hp), v.pow ha hz,v.pow (_root_.natCast_mem L.toSubfield p) hp,
    index_unit v hu he',v.prime,zero_add,mul_one] at h
  have hdv : n ∣ d := by
    have hb : (n:ℤ) ∣ (d:ℤ) := ⟨_,h.symm⟩
    exact_mod_cast hb
  have hu' := pow_le_pow_of_le_one (norm_nonneg _) (small_p p).le (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hdv)
  apply le_of_not_gt
  intro hl
  exact (not_lt_of_ge (he.le.trans hu')) (pow_lt_pow_left₀ hl (norm_nonneg _) hn.ne')

theorem divide_by_prime (v : IntegerOrder L.toSubfield p) {a : Inertial.O p}
    (ha : a.val ∈ L) (hr : residue _ a = 0) :
    ∃ b : Inertial.O p, b.val ∈ L ∧ a = p*b := by
  have h : ‖emb (standardCp p) a.val‖ < 1 :=
    lt_of_le_of_ne (norm_of_integer a) (fun e ↦ (residue_ne_zero_iff_isUnit a).mpr (unit_of_norm e) hr)
  obtain ⟨b,hb⟩ := zero_test.mp (divisible_of_small (a:=a) (gap v ha h))
  refine ⟨b,?_,hb⟩
  have e : a.val = p*b.val := congrArg Subtype.val hb
  rw [e] at ha
  have hn : (p:A p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simpa only [inv_mul_cancel_left₀ hn] using L.mul_mem (L.inv_mem (_root_.natCast_mem L p)) ha

end Gauss
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- OriginSeparation
section


/-! # Separation of the divided chart by the reduction in the completed algebraic closure -/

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

open BUFM.Periods.ResidueIndex
namespace Gauss

theorem at_zero (p : ℕ) [Fact p.Prime] :
    res p (pi p) = 0 := by
  rw [←RingHom.mem_ker, (datum p).b_kernel,Ideal.mem_span_singleton]

theorem scale (p : ℕ) [Fact p.Prime] : inside p (ξ p) = p * pi p :=
  ((datum p).scaled_b (ident p)).symm

theorem prime_ne (p : ℕ) [Fact p.Prime] : (p:Odr p) ≠ 0 := by
  intro h
  have e := congrArg (res p) h
  rw [map_natCast,map_zero] at e
  exact p_nonzero p e

theorem is_unit (p : ℕ) [Fact p.Prime] : IsUnit (p:Odr p) := by
  apply isUnit_of_mul_eq_one _ (⟨(p:FieldOfPeriods p)⁻¹,(datum p).prime_inverse (ident p)⟩ : Odr p)
  apply Subtype.ext
  change (p:FieldOfPeriods p) * _ = 1
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

theorem coordinates (p : ℕ) [Fact p.Prime] :
    ResidueIndex.Coordinates (inside p) (ξ p) p (pi p) where
  nz := ((datum p).b_irreducible (ident p)).ne_zero
  reg := prime_ne p
  scale := scale p
  divide := by
    rintro w ⟨b,hb⟩
    apply divides
    rw [←integral_res,hb,map_mul,at_zero,zero_mul]

theorem origin (p : ℕ) [Fact p.Prime] :
    AtOrigin (inside p) p (pi p) := by
  intro a ha
  have ht : theta p a = 0 := by
    by_contra hn
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hn) (small_p p)
    obtain ⟨b,c,hc⟩ := ha n
    have e := congrArg (res p) hc
    rw [map_sub,map_mul,map_pow,map_natCast,map_mul,at_zero,zero_mul,
      integral_res,integral_res,sub_eq_zero] at e
    rw [e,norm_mul,norm_pow] at hn
    exact (not_lt_of_ge (mul_le_of_le_one_right (by positivity) (bound b))) hn
  rw [←Ideal.mem_span_singleton,←(datum p).b_kernel (ident p),RingHom.mem_ker,integral_res,ht]

theorem separated (p : ℕ) [Fact p.Prime] (a : Odr p) (h : ∀ n : ℕ, pi p ^ n ∣ a) : a = 0 := by
  letI : IsHausdorff (RingHom.ker (res p)) (Odr p) := by
    rw [(datum p).image_maximal]
    infer_instance
  apply IsHausdorff.haus (I:=RingHom.ker (res p)) inferInstance
  intro n
  rw [SModEq.sub_mem,sub_zero,smul_eq_mul,Ideal.mul_top,(datum p).b_kernel,
    Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  exact h n

end Gauss
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- TeichmullerInField
section


/-! # Lifting the residue of an algebraic integer inside its own field -/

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

open BUFM.Periods.ResidueIndex
namespace Gauss

variable {L : IntermediateField ℚ_[p] (A p)}
open IntermediateField

theorem same_residue {a : Inertial.O p} (ha : a.val ∈ L) :
    ∃ b : Inertial.O p, b.val ∈ L ∧ b.val ∈ maximalUnramified p ∧
        residue _ b = residue _ a := by
  by_cases h : residue _ a = 0
  · exact ⟨0,L.zero_mem,(maximalUnramified p).zero_mem,(map_zero _).trans h.symm⟩
  obtain ⟨b,z,⟨t,ht,n,hn,hc,he⟩,hb,hr⟩ := root_lift h
  have hf : t = b := Subtype.ext (ht.trans hb.symm)
  subst t
  refine ⟨b,?_,by rw [hb];exact z.prop,hr⟩
  rw [←InfiniteGalois.fixedField_fixingSubgroup L]
  apply (mem_fixedField_iff _ _).mpr
  intro g hg
  let e := onIntegral g
  have ea : e a = a := Subtype.ext ((mem_fixingSubgroup_iff L g).mp hg _ ha)
  have h₁ : b - a ∈ maximalIdeal _ := (residue_eq_zero_iff _).mp
    (by rw [map_sub,hr,sub_self])
  have h₂ : e (b-a) ∈ maximalIdeal _ := (not_congr (isUnit_map_iff e _)).mpr h₁
  rw [map_sub,ea] at h₂
  have h₃ := (residue_eq_zero_iff _).mpr h₂
  rw [map_sub,sub_eq_zero,←hr] at h₃
  exact congrArg Subtype.val (uniqueRoot hn hc (by rw [←map_pow,he,map_one]) he h₃)

theorem separated_integer {a : Inertial.O p} (ha : ∀ n : ℕ, (p:Inertial.O p)^n ∣ a) :
    a = 0 := by
  apply Subtype.ext
  apply (emb (standardCp p)).injective
  change emb (standardCp p) a.val = emb (standardCp p) 0
  rw [map_zero]
  by_contra hn
  obtain ⟨n,ht⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hn) (small_p p)
  obtain ⟨b,hb⟩ := ha n
  have e : a.val = p^n*b.val := congrArg Subtype.val hb
  rw [e,map_mul,map_pow,map_natCast,norm_mul,norm_pow] at ht
  exact (not_lt_of_ge (mul_le_of_le_one_right (by positivity) (norm_of_integer b))) ht

end Gauss
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- CrystallineIndex
section




/-! # An integer valued multiplicative order on the fractions of the crystalline ring -/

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

open BUFM.Periods.ResidueIndex
namespace Gauss

theorem data (p : ℕ) [Fact p.Prime] :
    Setup (lifts p) (lead p) (inside p) (modP p) (red p) p (ξ p) (pi p) where
  coordinates := coordinates p
  digits := lift_digits p
  reduction := first_reduction p
  kernel := joint p
  residue := final_reduction p
  relation := by
    have h := scale p
    rw [ξ,map_sub,map_natCast] at h
    rw [lead,mul_sub,mul_one]
    rw [←h,sub_sub_cancel]
  unit := is_unit p
  origin := origin p
  separated := separated p

theorem restricts (a : FieldOfPeriods p) (h : a ∈ Acris p) :
    ∃ t, (Odr p).subtype t = a ∧ Restricted (inside p) p (pi p) t := by
  obtain ⟨f,hf,ha⟩ := h
  have he : into p (ξ p) = p * (pi p).val := congrArg Subtype.val (scale p)
  exact ⟨⟨a,ha.mem⟩,rfl,ResidueIndex.expanded (j₀:=inside p) (is_unit p) (fun _ ↦ rfl) he
    ((digits p).factorial_integral Fact.out) hf ha⟩

abbrev fractions (p : ℕ) [Fact p.Prime] := Subfield.closure (Acris p : Set (FieldOfPeriods p))

def order (p : ℕ) [Fact p.Prime] : IntegerOrder (fractions p) p :=
  (data p).order (i:=(Odr p).subtype) Subtype.val_injective _ restricts

theorem crystalline {a : FieldOfPeriods p} (ha : a ∈ Bcris p) :
    a ∈ fractions p := by
  obtain ⟨m,hm⟩ := ha
  have ht : tate p ∈ fractions p := Subfield.subset_closure (tate_in_A p)
  have hc : tate p ^ m * a ∈ fractions p := Subfield.subset_closure hm
  simpa only [inv_mul_cancel_left₀ (pow_ne_zero m (tate_ne p))] using
    (fractions p).mul_mem ((fractions p).inv_mem (pow_mem ht m)) hc

theorem ratio {a b : Bcris p} {x : FieldOfPeriods p} (hb : b.val ≠ 0)
    (h : x * b.val = a.val) : x ∈ fractions p := by
  rw [← eq_div_iff hb] at h
  rw [h]
  exact (fractions p).div_mem (crystalline a.prop) (crystalline b.prop)

end Gauss
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- IndexInertia
section



/-! # An algebraic subfield with normalized integer order is unramified -/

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

open BUFM.Periods.ResidueIndex
namespace Gauss

variable {L : IntermediateField ℚ_[p] (A p)}
open IntermediateField

theorem integral_inertia (v : IntegerOrder L.toSubfield p) (g : G p) (hg : Inertia g)
    (a : Inertial.O p) (ha : a.val ∈ L) : g a.val = a.val := by
  let e := onIntegral g
  suffices he : e a - a = 0 from congrArg Subtype.val (sub_eq_zero.mp he)
  apply separated_integer
  intro n
  induction n generalizing a with
  | zero => rw [pow_zero];exact one_dvd _
  | succ n ih =>
    obtain ⟨b,hb,hu,hr⟩ := same_residue ha
    have h : e b = b := Subtype.ext ((inertia_iff g).mp hg ⟨b.val,hu⟩)
    have h' : residue _ (a-b) = 0 := by rw [map_sub,hr,sub_self]
    obtain ⟨c,hc,he⟩ := divide_by_prime v (a:=a-b) (L.sub_mem ha hb) h'
    rw [sub_eq_iff_eq_add] at he
    rw [he,map_add,map_mul,map_natCast,h,add_sub_add_right_eq_sub,
      ←mul_sub,pow_succ']
    exact mul_dvd_mul_left _ (ih c hc)

theorem algebraic_inertia (v : IntegerOrder L.toSubfield p) (g : G p) (hg : Inertia g)
    (a : A p) (ha : a ∈ L) : g a = a := by
  by_cases ht : ‖emb (standardCp p) a‖ ≤ 1
  · exact integral_inertia v g hg ⟨a,integral_of_norm ht⟩ ha
  have h : ‖emb (standardCp p) a⁻¹‖ ≤ 1 := by
    rw [map_inv₀,norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_not_ge ht)
  have he : g a⁻¹ = a⁻¹ := integral_inertia v g hg ⟨_,integral_of_norm h⟩ (L.inv_mem ha)
  rwa [map_inv₀,inv_inj] at he

end Gauss
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end
