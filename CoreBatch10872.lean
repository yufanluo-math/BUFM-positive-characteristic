import Lean
import Verify
import CoreBatch10869


-- RepresentativePeriods
section






/-!
# Multiplicative representatives and the two root systems
The period actions are computed on the same compatible sequences used
to define the Kummer coordinate and the local cyclotomic character.
The representative of the shifted cyclotomic sequence controls the
first term of the Tate period.
-/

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

/-- Integral compatible roots inside the algebraic closure fixed for
the rational local group. -/
def towers (p : ℕ) [Fact p.Prime] : Submonoid (ℕ → A p) where
  carrier := {x | IsIntegral ℤ_[p] (x 0) ∧ ∀ n : ℕ, x (n+1)^p = x n}
  one_mem' := ⟨isIntegral_one,fun _ ↦ one_pow _⟩
  mul_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨ha.mul hb,fun n ↦ by rw [Pi.mul_apply,mul_pow,ha',hb',Pi.mul_apply]⟩

def actOn (g : G p) (x : towers p) : towers p :=
  ⟨fun n ↦ g (x.val n),x.property.1.map g,fun n ↦ by rw [← map_pow,x.property.2]⟩

variable (d : Roots p)

def uniformizer : towers p :=
  ⟨d.π,by rw [d.start,← map_natCast (algebraMap ℤ_[p] (A p))]; exact isIntegral_algebraMap, d.next⟩

def unity : towers p :=
  ⟨d.ζ,by
    apply IsIntegral.of_pow (show 0 < p^0 by simp)
    rw [(d.primitive 0).pow_eq_one]
    exact isIntegral_one,d.descent⟩

def shifted : towers p :=
  ⟨fun n ↦ d.ζ (n+1),by
    apply IsIntegral.of_pow (show 0 < p^1 by exact pow_pos (Fact.out : p.Prime).pos _)
    rw [(d.primitive 1).pow_eq_one]
    exact isIntegral_one,fun n ↦ d.descent (n+1)⟩

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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
variable (d : Roots p)

theorem same_power (n i j : ℕ) (h : (i:ZMod (p^n)) = (j:ZMod (p^n))) :
    d.ζ n ^ i = d.ζ n ^ j := by
  rw [pow_eq_pow_mod i (d.primitive n).pow_eq_one,
    pow_eq_pow_mod j (d.primitive n).pow_eq_one]
  exact congrArg (fun a ↦ d.ζ n ^ a) ((ZMod.natCast_eq_natCast_iff i j _).mp h)

theorem cut (u : ℤ_[p]) (n : ℕ) :
    (((PadicInt.toZModPow (n+1) u).val:ℕ) : ZMod (p^n)) = PadicInt.toZModPow n u := by
  let F := ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p^n))
  rw [← map_natCast F, ZMod.natCast_zmod_val]
  exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow n (n+1) (Nat.le_succ n)) u

def power (u : ℤ_[p]) : towers p := by
  refine ⟨fun n ↦ d.ζ n ^ (PadicInt.toZModPow n u).val,?_,?_⟩
  · exact (unity d).property.1.pow _
  · intro n
    rw [← pow_mul,mul_comm,pow_mul,d.descent]
    exact same_power d n _ _ ((cut u n).trans (ZMod.natCast_zmod_val _).symm)

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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
variable (d : Roots p)

theorem power_zero_level (u : ℤ_[p]) : (power d u).val 0 = 1 := by
  have hz := (d.primitive 0).pow_eq_one
  rw [pow_zero,pow_one] at hz
  change d.ζ 0 ^ _ = _
  rw [hz,one_pow]

theorem power_add (u v : ℤ_[p]) : power d (u+v) = power d u * power d v := by
  apply Subtype.ext
  funext n
  change d.ζ n ^ (PadicInt.toZModPow n (u+v)).val =
    d.ζ n ^ (PadicInt.toZModPow n u).val * d.ζ n ^ (PadicInt.toZModPow n v).val
  rw [← pow_add]
  apply same_power
  rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,map_add]

theorem power_one : power d 1 = unity d := by
  apply Subtype.ext
  funext n
  exact (same_power d n (PadicInt.toZModPow n 1).val 1 (by
    rw [ZMod.natCast_zmod_val,map_one,Nat.cast_one])).trans (pow_one _)

theorem shifted_pow : (shifted d)^p = unity d := by
  apply Subtype.ext
  funext n
  change ((towers p).subtype (shifted d ^ p)) n = _
  rw [map_pow,Pi.pow_apply]
  exact d.descent n

theorem conjugate_unity (g : G p) : actOn g (unity d) = power d (χ g).val := by
  apply Subtype.ext
  funext n
  exact CyclotomicCharacter.spec p g.toRingEquiv _ (d.primitive n).pow_eq_one

theorem conjugate_uniformizer (g : G p) :
    actOn g (uniformizer d) = power d (d.coordinate g) * uniformizer d := by
  apply Subtype.ext
  funext n
  exact d.action g n

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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
variable {E : Type u} [Field E] {O W : Subring E}
    {θ : O →+* (standardCp p).C}

/-- Multiplicative representatives on the inverse limit under p-th
powers, with the residue at the zeroth coordinate. -/
structure Representatives (W : Subring E) (θ : O →+* (standardCp p).C) where
  lift : towers p →* O
  integral : ∀ z, (lift z).val ∈ W
  residue : ∀ z, θ (lift z) = emb (standardCp p) (z.val 0)

namespace Representatives
variable (T : Representatives W θ) (d : Roots p)

theorem shifted_residue : θ (T.lift (shifted d)) ≠ 1 := by
  rw [T.residue,← map_one (emb (standardCp p))]
  intro h
  have he : d.ζ 1 = 1 := (emb (standardCp p)).injective h
  have ht := (d.primitive 1).dvd_of_pow_eq_one 1 (by rw [he,one_pow])
  rw [pow_one,Nat.dvd_one] at ht
  exact (Fact.out : p.Prime).ne_one ht

theorem power_lift (u v : ℤ_[p]) :
    T.lift (power d (u+v)) = T.lift (power d u) * T.lift (power d v) := by
  rw [power_add,map_mul]

theorem shifted_power :
    (T.lift (shifted d))^p = T.lift (power d 1) := by
  rw [← map_pow,shifted_pow,power_one]
end Representatives

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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
variable {E : Type u} [Field E] {O W : Subring E}
    {θ : O →+* (standardCp p).C}

variable {σ : ℤ_[p] →+* E} {d : Roots p} {b : O} {T : Representatives W θ}

/-- The kernel on integral Witt vectors is generated by p minus the
representative of the radical tower. The second generator is evaluated
on the shifted cyclotomic tower. -/
structure IntegralRoots (σ : ℤ_[p] →+* E) (d : Roots p) (b : O)
    (T : Representatives W θ) : Prop where
  sub : W ≤ O
  integral : ∀ z, σ z ∈ W
  bounded : ∀ a : O, a.val ∈ W → ‖θ a‖ ≤ 1
  scaled : (p:O) * b = (p:O) - T.lift (uniformizer d)
  principal : RingHom.ker θ = Ideal.span {b}
  kernel : ∀ a : O, a.val ∈ W → θ a = 0 →
    ∃ c ∈ W, a.val = ((p:O)-T.lift (uniformizer d)).val * c
  second : (∑ i ∈ Finset.range p, (T.lift (shifted d))^i) ∣ (p:O) - T.lift (uniformizer d)

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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
variable {E : Type u} [Field E] {O W : Subring E}
    {θ : O →+* (standardCp p).C}

variable {σ : ℤ_[p] →+* E} {d : Roots p} {b : O} {T : Representatives W θ}

namespace IntegralRoots
variable (H : IntegralRoots σ d b T)

include H in
theorem residue_model (hb : b ≠ 0) : IntegralModel p W O θ b where
  included := H.sub
  primeTo := BUFM.Periods.Truncated.inverse_away H.integral
  bounded := H.bounded
  uniformizer := H.principal
  nonzero := hb
  kernel a ha hz := by
    obtain ⟨z,hz',he⟩ := H.kernel a ha hz
    rw [← H.scaled,Subring.coe_mul,Subring.coe_natCast] at he
    exact ⟨z,hz',he⟩

def system : BUFM.Periods.Truncated.System p W b.val where
  e u := (T.lift (power d u)).val
  add u v := congrArg Subtype.val (T.power_lift d u v)
  near u := by
    have hz : θ (1 - T.lift (power d u)) = 0 := by
      rw [map_sub,map_one,T.residue,power_zero_level,map_one,sub_self]
    obtain ⟨z,hz',he⟩ := H.kernel _ (W.sub_mem W.one_mem (T.integral _)) hz
    rw [← H.scaled,Subring.coe_mul,Subring.coe_natCast] at he
    exact ⟨z,hz',he⟩

end IntegralRoots

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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
variable {E : Type u} [Field E] {O W : Subring E}
    {θ : O →+* (standardCp p).C}

variable {σ : ℤ_[p] →+* E} {d : Roots p} {b : O} {T : Representatives W θ}

namespace IntegralRoots
variable (H : IntegralRoots σ d b T)

include H in
theorem primitive : (T.lift (uniformizer d)).val = (p:E)*(1-b.val) := by
  have hh := congrArg Subtype.val H.scaled
  change ((p:O) * b).val = (p:O).val - (T.lift (uniformizer d)).val at hh
  rw [Subring.coe_mul,Subring.coe_natCast] at hh
  linear_combination hh

theorem conjugate [CharZero E] (g : G p) (r : E →+* E)
    (hr : ∀ z : towers p, r (T.lift z).val = (T.lift (actOn g z)).val) :
    r (1-b.val) = H.system.e (d.coordinate g) * (1-b.val) ∧
    r (H.system.e 1) = H.system.e (χ g).val := by
  constructor
  · have h := hr (uniformizer d)
    rw [conjugate_uniformizer,map_mul,Subring.coe_mul,H.primitive,map_mul,map_natCast] at h
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p:E) ≠ 0)
    rw [h,mul_left_comm]
    rfl
  · change r (T.lift (power d 1)).val = (T.lift (power d (χ g).val)).val
    rw [power_one,hr,conjugate_unity]

end IntegralRoots

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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
variable {E : Type u} [Field E] {O W : Subring E}
    {θ : O →+* (standardCp p).C}

variable {σ : ℤ_[p] →+* E} {d : Roots p} {b : O} {T : Representatives W θ}

namespace IntegralRoots
variable (H : IntegralRoots σ d b T)

theorem uniformizes [CharZero E] [IsLocalRing O] (h : RingHom.ker θ = IsLocalRing.maximalIdeal O)
    (A : Digits p b.val W O) {t : E} (ht : satisfies O b.val (H.system.e 1) t) :
    RingHom.ker θ = Ideal.span {(⟨t,ht.nonnegative⟩:O)} := by
  have hθ : θ b = 0 :=
    RingHom.mem_ker.mp (by rw [H.principal]; exact Ideal.subset_span rfl)
  have he : (T.lift (shifted d)).val^p = H.system.e 1 := by
    rw [← Subring.coe_pow,T.shifted_power]
    rfl
  have hv : (∑ i ∈ Finset.range p, (T.lift (shifted d))^i) ∣ (p:O)*b := by
    rw [H.scaled]
    exact H.second
  exact H.principal.trans
    (H.system.parameter A h hθ _ (T.shifted_residue d) he hv ht).symm

theorem operators [CharZero E] [IsPrecomplete (Ideal.span {b}) O]
    (A : Digits p b.val W O) {t x : E} (ht : satisfies O b.val (H.system.e 1) t)
    (hx : expansion O b.val x) (g : G p) (r : E →+* E)
    (hr : ∀ z : towers p, r (T.lift z).val = (T.lift (actOn g z)).val)
    (ho : ∀ a ∈ O, r a ∈ O) :
    r t = σ (χ g).val * t ∧ r x = x + σ (d.coordinate g) * t :=
  H.system.actions A H.integral (all_inverses A) b rfl ht hx r ho _ _
    (H.conjugate g r hr).1 (H.conjugate g r hr).2

end IntegralRoots

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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
attribute [local instance] Ambient.base
variable {Z : CrystallineRings}

/-- Data before either logarithmic transformation rule and before
the comparison of uniformizers. -/
structure RawField (Z : CrystallineRings) (p : ℕ) [Fact p.Prime] where
  V : Ambient.{u} (Z.cris p)
  ρ : G p →* (V.Y ≃ₐ[ℚ_[p]] V.Y)
  onC : ∀ g a, ρ g (V.ι a) = V.ι ((Z.cris p).σ g a)
  O : Subalgebra ℚ_[p] V.Y
  [valuation : IsDiscreteValuationRing O]
  [complete : IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [fractions : IsFractionRing O V.Y]
  θ : O →ₐ[ℚ_[p]] (standardCp p).C
  onto : Function.Surjective θ
  onPlus : ∀ g (x : O), ∃ y : O,
    y.val = ρ g x.val ∧ auto (standardCp p) g (θ x) = θ y
  constants : ∀ a, (Z.φ p) a = a → V.ι a ∈ O → ∃ c : ℚ_[p], algebraMap ℚ_[p] (Z.cris p).R c = a

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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
attribute [local instance] Ambient.base
variable {Z : CrystallineRings}

attribute [local instance] RawField.valuation RawField.complete RawField.fractions
namespace RawField
variable (P : RawField.{u} Z p)

abbrev scalar : ℤ_[p] →+* P.V.Y := P.V.ι.comp (Z.inclusion p)
abbrev τ : P.V.Y := P.V.ι (Z.t p).val

/-- The Galois action is specified on integral multiplicative
representatives. The two periods are specified by finite truncations. -/
def fromRoots : Prop :=
  ∃ (W : Subring P.V.Y) (b : P.O.toSubring)
    (T : Representatives W (O:=P.O.toSubring) (p:=p) P.θ.toRingHom)
    (H : IntegralRoots P.scalar (chosen p) b T),
    (∀ g : G p, ∀ z : towers p,
      P.ρ g (T.lift z).val = (T.lift (actOn g z)).val) ∧
    satisfies P.O.toSubring b.val (H.system.e 1) P.τ ∧
    expansion P.O.toSubring b.val P.V.x ∧
    ∀ a : (Z.cris p).R, ∃ i j : ℕ, Digits.divided W P.O.toSubring ((p:P.V.Y)*b.val)
      ((p:P.V.Y)^i * P.τ^j * P.V.ι a)

structure Derived : Prop where
  onX : ∀ g, P.ρ g P.V.x = P.V.x + P.V.ι ((Z.periods.log p).c g)
  positive : P.τ ∈ P.O
  generator : RingHom.ker P.θ = Ideal.span {⟨P.τ,positive⟩}
  onTate : ∀ g, (Z.cris p).σ g (Z.t p).val =
    algebraMap ℚ_[p] (Z.cris p).R (χ g).val * (Z.t p).val

def realization (h : P.Derived) : FilteredAmbient.{u} (Z.periods.log p) (Z.t p) where
  V := P.V
  ρ := P.ρ
  onC := P.onC
  onX := h.onX
  O := P.O
  valuation := P.valuation
  complete := P.complete
  fractions := P.fractions
  θ := P.θ
  onto := P.onto
  positive := h.positive
  generator := h.generator
  onPlus := P.onPlus
  onTate := h.onTate
  constants := P.constants

end RawField

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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
attribute [local instance] Ambient.base
variable {Z : CrystallineRings}

attribute [local instance] RawField.valuation RawField.complete RawField.fractions
namespace RawField
variable (P : RawField.{u} Z p)

theorem τ_ne : P.τ ≠ 0 := by
  intro h
  exact (Z.t p).ne_zero (P.V.injective (h.trans (map_zero P.V.ι).symm))

theorem prime_inverse : (p:P.V.Y)⁻¹ ∈ P.O.toSubring := by
  have h := P.O.algebraMap_mem ((p:ℚ_[p])⁻¹)
  rwa [map_inv₀,map_natCast] at h

theorem acts (g : G p) : ∀ a ∈ P.O.toSubring, P.ρ g a ∈ P.O.toSubring := by
  intro a ha
  obtain ⟨b,hb,_⟩ := P.onPlus g ⟨a,ha⟩
  change b.val = P.ρ g a at hb
  rw [← hb]
  exact b.property

theorem at_maximal {W : Subring P.V.Y} {b : P.O.toSubring}
    {T : Representatives W (O:=P.O.toSubring) (p:=p) P.θ.toRingHom}
    (H : IntegralRoots P.scalar (chosen p) b T) :
    IntegralModel p W P.O.toSubring P.θ.toRingHom b ∧
    Digits p b.val W P.O.toSubring ∧
    IsPrecomplete (Ideal.span {b}) P.O.toSubring := by
  let c : P.O := ⟨b.val,b.property⟩
  have hh : RingHom.ker P.θ = Ideal.span {c} := H.principal
  have hb : b ≠ 0 := (AlgebraicSection.uniformizer P.O P.θ P.onto hh).ne_zero
  have hm : RingHom.ker P.θ = IsLocalRing.maximalIdeal P.O :=
    AlgebraicSection.kernel P.O P.θ P.onto
  have hs : IsHausdorff (RingHom.ker P.θ) P.O := by rw [hm];infer_instance
  letI : CharZero P.V.Y := Algebra.charZero_of_charZero ℚ_[p] P.V.Y
  refine ⟨H.residue_model hb,?_,?_⟩
  · exact @IntegralModel.digits _ _ _ p P.O.toSubring W _ _ P.θ.toRingHom b hs
      (H.residue_model hb) Fact.out (FilteredAmbient.rational_prime_small p) P.prime_inverse
  · have hc : IsPrecomplete (Ideal.span {c}) P.O := by rw [← hh,hm];infer_instance
    exact hc

end RawField

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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
attribute [local instance] Ambient.base
variable {Z : CrystallineRings}

attribute [local instance] RawField.valuation RawField.complete RawField.fractions
namespace RawField
variable (P : RawField.{u} Z p)

/-- The two actions, membership of the Tate period, its order one,
and the divided powers condition all hold for the same operators. -/
theorem comparison (h : P.fromRoots) : ∃ q : P.Derived, (P.realization q).series := by
  obtain ⟨W,b,T,H,hg,ht,hx,hc⟩ := h
  obtain ⟨hm,hd,hcomp⟩ := P.at_maximal H
  letI : CharZero P.V.Y := Algebra.charZero_of_charZero ℚ_[p] P.V.Y
  letI : IsLocalRing P.O.toSubring := inferInstanceAs (IsLocalRing P.O)
  have hr := fun g : G p ↦ H.operators hd ht hx g (P.ρ g).toRingEquiv.toRingHom (hg g) (P.acts g)
  have hmax : RingHom.ker P.θ = IsLocalRing.maximalIdeal P.O :=
    AlgebraicSection.kernel P.O P.θ P.onto
  have ht' : ∀ g, (Z.cris p).σ g (Z.t p).val =
      algebraMap ℚ_[p] (Z.cris p).R (χ g).val * (Z.t p).val := by
    intro g
    apply P.V.injective
    rw [← P.onC,map_mul]
    exact (hr g).1
  have hx' : ∀ g, P.ρ g P.V.x = P.V.x + P.V.ι ((Z.periods.log p).c g) := by
    intro g
    change _ = _ + P.V.ι (Z.inclusion p ((chosen p).coordinate g) * (Z.t p).val)
    rw [map_mul]
    exact (hr g).2
  let q : P.Derived := ⟨hx',ht.nonnegative,H.uniformizes hmax hd ht,ht'⟩
  have hdiv := ht.divided (Fact.out : p.Prime) P.prime_inverse (H.system.near 1)
  exact ⟨q,W,b,hm,⟨P.τ_ne,hdiv,hc⟩,hx⟩

end RawField

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

structure RootRings.{a} where
  base : OverUnramified.Constants.System
  atPrime : ∀ (p : ℕ) [Fact p.Prime], RawField.{a} base.rings p

namespace RootRings
variable (P : RootRings.{u})

def expansions : Prop := ∀ (p : ℕ) [Fact p.Prime], (P.atPrime p).fromRoots

def analytic (h : P.expansions) : AnalyticRings.{u} where
  base := P.base
  atPrime p := (P.atPrime p).realization ((P.atPrime p).comparison (h p)).choose

theorem integral (h : P.expansions) : (P.analytic h).expansions :=
  fun p _ ↦ ((P.atPrime p).comparison (h p)).choose_spec

def realize (hs : RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p)
    (hx : P.expansions) : Rings.{u} :=
  (P.analytic hx).realize hs hf (P.integral hx)

theorem same (hs : RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p)
    (hx : P.expansions) (p : ℕ) [Fact p.Prime] :
    ((P.realize hs hf hx).family.field p).j = (P.atPrime p).V.eval := rfl
end RootRings

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
variable (W : Published.DiscreteCusps.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor W.core)
    (iC : Published.PrimeCyclicPolynomials W.core.packets) (m₁ : LocalWD.SatakeChoice.Independence W.core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (P : Rational.Logarithm.Change.Ground.Radicals.RootRings.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : P.expansions)

variable (hΦ : P.base.FrobeniusLaws ∧ (P.realize hs hf hx).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.OtherPeriodTests (P.realize hs hf hx))
    (hL : W.core.withPrimeTests)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment W.core.packets.spectrum ∧
      LocalWD.Polar.ReferenceAttachmentsWithSeparateMaps P.base.rings.periods W.core.packets.spectrum)

variable (A : ∀ h : Rational.Valid P.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} P.base.rings.cris h) W.core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddCrystals (P.realize hs hf hx))
    (c' : Published.OrbitByPlaces W.core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness W.core.packets.spectrum)
    (e : ∀ h : Rational.Valid P.base.rings.cris,
      RealCohomology.IntegralPencil.EvenRationalFibre
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} P.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_the_root_systems : Boston.Inertial.{u,u} :=
  torsion_from_the_finite_jets W E₁ L T U iC m₁ B (P.analytic hx) hs hf (P.integral hx) hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_the_root_systems : Boston.FiniteImage.{u,u} :=
  away_from_the_finite_jets W E₁ L T U iC m₁ B (P.analytic hx) hs hf (P.integral hx) hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_the_root_systems : Boston.FullResults.{u} :=
  statements_from_the_finite_jets W E₁ L T U iC m₁ B (P.analytic hx) hs hf (P.integral hx) hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_the_root_systems : Deformation.FullWittCorollary.{u} :=
  witt_from_the_finite_jets W E₁ L T U iC m₁ B (P.analytic hx) hs hf (P.integral hx) hΦ hP hL hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end


-- TiltConstants
section





/-! Constant coefficients in the perfect ring of integral root sequences.
The quotient here is the quotient by p itself. Its reduction to the residue
field is used only to identify the Frobenius-periodic elements. -/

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

abbrev modIdeal (p : ℕ) [Fact p.Prime] : Ideal (Inertial.O p) :=
  Ideal.span {(p : Inertial.O p)}

abbrev Thick (p : ℕ) [Fact p.Prime] := Inertial.O p ⧸ modIdeal p

abbrev reduce (p : ℕ) [Fact p.Prime] : Inertial.O p →+* Thick p :=
  Ideal.Quotient.mk _

def specialize (p : ℕ) [Fact p.Prime] : Thick p →+* residueClosure p :=
  Ideal.Quotient.lift _ (residue _) (by
    have h : modIdeal p ≤ RingHom.ker (residue _) := by
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      rw [RingHom.mem_ker,map_natCast]
      exact CharP.cast_eq_zero (residueClosure p) p
    exact fun _ ha => h ha)

theorem image (a : Inertial.O p) :
    specialize p (reduce p a) = residue _ a := rfl

instance (p : ℕ) [Fact p.Prime] : CharP (Thick p) p where
  cast_eq_zero_iff m := by
    constructor
    · intro hm
      apply (CharP.cast_eq_zero_iff (residueClosure p) p m).mp
      rw [← map_natCast (specialize p),hm,map_zero]
    · rintro ⟨k,rfl⟩
      have hz : (p:Thick p) = 0 := by
        rw [← map_natCast (reduce p)]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      rw [Nat.cast_mul,hz,zero_mul]

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

/-- Reduction modulo the maximal ideal loses only nilpotents modulo p. -/
theorem kernel_nil {x : Thick p} (hx : specialize p x = 0) :
    IsNilpotent x := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha : a ∈ (modIdeal p).radical := by
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    rintro I ⟨hle,hi⟩
    let J := Ideal.comap (algebraMap ℤ_[p] (Inertial.O p)) I
    have hj : J.IsPrime := hi.comap _
    have hm : maximalIdeal ℤ_[p] ≤ J := by
      rw [PadicInt.maximalIdeal_eq_span_p,Ideal.span_singleton_le_iff_mem]
      change algebraMap ℤ_[p] (Inertial.O p) p ∈ I
      rw [map_natCast]
      exact (Ideal.span_singleton_le_iff_mem I).mp hle
    have hjm : J.IsMaximal := by
      have h := (maximalIdeal.isMaximal ℤ_[p]).eq_of_le hj.ne_top hm
      rw [← h]
      infer_instance
    have him := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap I hjm
    rw [eq_maximalIdeal him]
    exact (residue_eq_zero_iff a).mp hx
  obtain ⟨n,hn⟩ := ha
  exact ⟨n,by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hn⟩

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

def recurring (x : Thick p) : Prop :=
  ∃ d : ℕ, 0 < d ∧ iterateFrobenius (Thick p) p d x = x

theorem simultaneous {x y : Thick p} (hx : recurring x) (hy : recurring y) :
    ∃ d : ℕ, 0 < d ∧ iterateFrobenius (Thick p) p d x = x ∧
      iterateFrobenius (Thick p) p d y = y := by
  obtain ⟨d,hd,he⟩ := hx
  obtain ⟨e,ha,hb⟩ := hy
  refine ⟨d*e,Nat.mul_pos hd ha,?_,?_⟩
  · rw [iterateFrobenius_mul_apply]
    exact Function.iterate_fixed he e
  · rw [Nat.mul_comm,iterateFrobenius_mul_apply]
    exact Function.iterate_fixed hb d

def constants (p : ℕ) [Fact p.Prime] : Subring (Thick p) where
  carrier := {x | recurring x}
  zero_mem' := ⟨1,one_pos,map_zero _⟩
  one_mem' := ⟨1,one_pos,map_one _⟩
  neg_mem' := by
    rintro a ⟨d,hd,he⟩
    exact ⟨d,hd,by rw [map_neg,he]⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨d,hd,he,hf⟩ := simultaneous hx hy
    exact ⟨d,hd,by rw [map_add,he,hf]⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨d,hd,he,hf⟩ := simultaneous hx hy
    exact ⟨d,hd,by rw [map_mul,he,hf]⟩

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

theorem constants_inj {x y : Thick p} (hx : x ∈ constants p)
    (hy : y ∈ constants p) (he : specialize p x = specialize p y) : x = y := by
  have h : specialize p (x-y) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨n,hn⟩ := kernel_nil h
  obtain ⟨d,hd,heq⟩ := (constants p).sub_mem hx hy
  apply sub_eq_zero.mp
  have hh : iterateFrobenius (Thick p) p (d*n) (x-y) = x-y := by
    rw [iterateFrobenius_mul_apply]
    exact Function.iterate_fixed heq n
  rw [← hh,iterateFrobenius_def]
  apply pow_eq_zero_of_le _ hn
  exact le_trans (Nat.le_mul_of_pos_left n hd) (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le

theorem prime_period {M : Type u} [Monoid M] {x : M} {n : ℕ}
    (hc : (n : residueClosure p) ≠ 0) (hx : x^n = 1) :
    x^(p^n.totient) = x := by
  have hp := (Fact.out : p.Prime)
  have hcop := hp.coprime_iff_not_dvd.mpr
    (mt (CharP.cast_eq_zero_iff (residueClosure p) p n).mpr hc)
  have hle : 1 ≤ p^n.totient := pow_pos hp.pos _
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hle).mp (Nat.ModEq.pow_totient hcop).symm
  have h : p^n.totient = n*j+1 := by omega
  rw [h,pow_succ,pow_mul,hx,one_pow,one_mul]

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

theorem prime_constant {x : Inertial.O p} {n : ℕ} (hn : 0 < n)
    (hc : (n : residueClosure p) ≠ 0) (hx : x^n = 1) :
    reduce p x ∈ constants p := by
  refine ⟨n.totient, Nat.totient_pos.mpr hn, ?_⟩
  rw [iterateFrobenius_def,← map_pow,prime_period hc hx]

def restriction (p : ℕ) [Fact p.Prime] : constants p →+* residueClosure p :=
  (specialize p).comp (constants p).subtype

theorem restriction_surj (p : ℕ) [Fact p.Prime] :
    Function.Surjective (restriction p) := by
  intro a
  by_cases h : a = 0
  · exact ⟨0,(map_zero _).trans h.symm⟩
  obtain ⟨n,hn,hc,he⟩ := residue_exponent h
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z,hz⟩ := rootsInTheIntegers p n hn
  obtain ⟨i,_,hi⟩ := (primitiveReduction hn hc hz).eq_pow_of_pow_eq_one he
  refine ⟨⟨reduce p (z^i),prime_constant hn hc ?_⟩,?_⟩
  · rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  · change residue _ (z^i) = a
    rw [map_pow,hi]

def iso (p : ℕ) [Fact p.Prime] : constants p ≃+* residueClosure p :=
  RingEquiv.ofBijective (restriction p)
    ⟨fun a b h => Subtype.ext (constants_inj a.property b.property h),restriction_surj _⟩

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

def embed (p : ℕ) [Fact p.Prime] : residueClosure p →+* Thick p :=
  (constants p).subtype.comp (iso p).symm.toRingHom

theorem embeds (x : residueClosure p) : embed p x ∈ constants p :=
  ((iso p).symm x).property

theorem specializes (x : residueClosure p) : specialize p (embed p x) = x :=
  (iso p).apply_symm_apply x

theorem embed_prime {a : Inertial.O p} {n : ℕ} (hn : 0 < n)
    (hc : (n : residueClosure p) ≠ 0) (ha : a^n = 1) :
    embed p (residue _ a) = reduce p a :=
  constants_inj (embeds _) (prime_constant hn hc ha) (specializes _)

theorem step_back {M : Type u} [Monoid M] {x : M} {n : ℕ} (hn : 0 < n)
    (hc : (n : residueClosure p) ≠ 0) (hx : x^n = 1) :
    (x^(p^(n.totient-1)))^p = x := by
  rw [← pow_mul,← pow_succ,Nat.sub_add_cancel (Nat.totient_pos.mpr hn)]
  exact prime_period hc hx

def perfect (p : ℕ) [Fact p.Prime] : PerfectRing (residueClosure p) p := by
  apply PerfectRing.ofSurjective
  intro x
  by_cases hx : x = 0
  · exact ⟨0,(map_zero _).trans hx.symm⟩
  obtain ⟨n,hn,hc,he⟩ := residue_exponent hx
  exact ⟨_,step_back hn hc he⟩

attribute [local instance] perfect

def back (p : ℕ) [Fact p.Prime] : ℕ → residueClosure p →+* residueClosure p
  | 0 => RingHom.id _
  | n+1 => (frobeniusEquiv (residueClosure p) p).symm.toRingHom.comp (back p n)

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

attribute [local instance] perfect

theorem back_next (a : residueClosure p) (n : ℕ) :
    (back p (n+1) a)^p = back p n a :=
  (frobeniusEquiv (residueClosure p) p).apply_symm_apply _

def Ring (p : ℕ) [Fact p.Prime] : Subring (ℕ → Thick p) where
  carrier := {s | ∀ i, s (i+1)^p = s i}
  zero_mem' := fun _ => map_zero (_root_.frobenius (Thick p) p)
  one_mem' := fun _ => one_pow _
  neg_mem' := by
    intro a ha i
    change _root_.frobenius (Thick p) p (-a (i+1)) = - a i
    rw [map_neg,frobenius_def,ha i]
  add_mem' := by
    intro a b ha hb i
    change _root_.frobenius (Thick p) p (a (i+1)+b (i+1)) = a i+b i
    rw [map_add,frobenius_def,frobenius_def,ha i,hb i]
  mul_mem' := by
    intro a b ha hb i
    rw [Pi.mul_apply,mul_pow,ha i,hb i,Pi.mul_apply]

def c (p : ℕ) [Fact p.Prime] : residueClosure p →+* Ring p :=
  (Pi.ringHom (f:=fun _ : ℕ => Thick p) fun n => (embed p).comp (back p n)).codRestrict
    (Ring p) (by
      intro x i
      change (embed p (back p (i+1) x))^p = embed p (back p i x)
      rw [← map_pow,back_next])

theorem comp_c (a : residueClosure p) (n : ℕ) :
    (c p a).val n = embed p (back p n a) := rfl

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

def origin (p : ℕ) [Fact p.Prime] : Ring p →+* residueClosure p :=
  (specialize p).comp ((Pi.evalRingHom (fun _ : ℕ => Thick p) 0).comp (Ring p).subtype)

theorem origin_c (x : residueClosure p) : origin p (c p x) = x :=
  specializes x

instance (p : ℕ) [Fact p.Prime] : Nontrivial (Ring p) :=
  (origin p).domain_nontrivial

instance (p : ℕ) [Fact p.Prime] : CharP (Ring p) p :=
  CharP.of_ringHom_of_ne_zero (c p) p (Fact.out : p.Prime).ne_zero

def shift (s : Ring p) : Ring p :=
  ⟨fun n => s.val (n+1),fun n => s.property (n+1)⟩

theorem shift_frob (s : Ring p) : shift (s^p) = s :=
  Subtype.ext (funext fun i => (Pi.pow_apply s.val p (i+1)).trans (s.property i))

theorem frob_shift (s : Ring p) : shift s ^ p = s :=
  Subtype.ext (funext fun i => (Pi.pow_apply (shift s).val p i).trans (s.property i))

instance (p : ℕ) [Fact p.Prime] : PerfectRing (Ring p) p :=
  ⟨⟨(show Function.LeftInverse (shift (p:=p)) (_root_.frobenius (Ring p) p)
      from shift_frob).injective,fun x => ⟨shift x,frob_shift x⟩⟩⟩

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

theorem determined {s : Ring p} (hs : ∀ n, s.val n ∈ constants p)
    {a : residueClosure p} (ha : origin p s = a) : s = c p a := by
  have h : ∀ n, specialize p (s.val n) = back p n a := by
    intro n
    induction n with
    | zero => exact ha
    | succ n ih =>
        apply frobenius_inj (residueClosure p) p
        rw [frobenius_def,frobenius_def,← map_pow,s.property,back_next,ih]
  apply Subtype.ext
  funext n
  rw [comp_c]
  exact constants_inj (hs n) (embeds _) ((h n).trans (specializes _).symm)

theorem at_integral (z : towers p) (n : ℕ) : IsIntegral ℤ_[p] (z.val n) := by
  induction n with
  | zero => exact z.property.1
  | succ n ih =>
    apply IsIntegral.of_pow (Fact.out : p.Prime).pos
    rw [z.property.2]
    exact ih

def component (z : towers p) (n : ℕ) : Inertial.O p :=
  ⟨z.val n,at_integral z n⟩

theorem coherent (z : towers p) (n : ℕ) : component z (n+1)^p = component z n :=
  Subtype.ext (z.property.2 n)

def toTilt (p : ℕ) [Fact p.Prime] : towers p →* Ring p where
  toFun z := ⟨fun n => reduce p (component z n), fun i => by rw [← map_pow,coherent]⟩
  map_one' := Subtype.ext (funext fun _ => map_one (reduce p))
  map_mul' a b := Subtype.ext (funext fun i => map_mul (reduce p) (component a i) (component b i))

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

/-- An explicit compatible tower with prescribed prime-to-p initial root. -/
theorem prime_tower {a : Inertial.O p} (ha : Constants.primeRoot a) :
    ∃ z : towers p, z.val 0 = a.val ∧ toTilt p z = c p (residue _ a) := by
  obtain ⟨n,hn,hc,he⟩ := ha
  let m := p^(n.totient-1)
  let u : ℕ → Inertial.O p := fun i => a^(m^i)
  have hu : ∀ i, (u i)^n = 1 := by
    intro i
    unfold u
    rw [← pow_mul,mul_comm,pow_mul,he,one_pow]
  have h0 : u 0 = a := by simp [u]
  have hp : ∀ i, (u (i+1))^p = u i := by
    intro i
    have hs : u (i+1) = u i ^ m := by
      unfold u
      rw [pow_succ m i,pow_mul]
    rw [hs]
    exact step_back hn hc (hu i)
  let z : towers p := ⟨fun i => (u i).val,(u 0).property,
    fun i => congrArg Subtype.val (hp i)⟩
  refine ⟨z,congrArg Subtype.val h0,determined (fun i =>
    prime_constant hn hc (hu i)) ?_⟩
  exact congrArg (residue _) h0

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

def onThick (g : G p) : Thick p →+* Thick p :=
  Ideal.Quotient.lift _ ((reduce p).comp (onIntegral g).toRingHom) (by
    have h : modIdeal p ≤ RingHom.ker ((reduce p).comp (onIntegral g).toRingHom) := by
      rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_natCast,
        CharP.cast_eq_zero (Thick p) p]
    exact fun _ ha => h ha)

theorem mod_action (g : G p) (a : Inertial.O p) :
    onThick g (reduce p a) = reduce p (onIntegral g a) := rfl

theorem res_action (g : G p) (x : Thick p) :
    specialize p (onThick g x) = Constants.residueAction g (specialize p x) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem acts_constants (g : G p) {x : Thick p} (hx : x ∈ constants p) :
    onThick g x ∈ constants p := by
  obtain ⟨d,hd,he⟩ := hx
  rw [iterateFrobenius_def] at he
  refine ⟨d,hd,?_⟩
  rw [iterateFrobenius_def,← map_pow,he]

def σ (g : G p) : Ring p →+* Ring p :=
  (Pi.ringHom (f:=fun _ : ℕ => Thick p) fun i =>
    (onThick g).comp ((Pi.evalRingHom (fun _ : ℕ => Thick p) i).comp (Ring p).subtype)
    ).codRestrict (Ring p) (by
      intro s i
      change (onThick g (s.val (i+1)))^p = onThick g (s.val i)
      rw [← map_pow,s.property])

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

theorem act_c (g : G p) (x : residueClosure p) :
    σ g (c p x) = c p (Constants.residueAction g x) := by
  apply determined
  · intro i
    exact acts_constants g (embeds (back p i x))
  · exact (res_action g _).trans (congrArg (Constants.residueAction g) (origin_c x))

theorem act_tower (g : G p) (z : towers p) :
    σ g (toTilt p z) = toTilt p (actOn g z) := by
  apply Subtype.ext
  funext i
  exact mod_action g (component z i)

theorem σ_one (s : Ring p) : σ (1:G p) s = s := by
  apply Subtype.ext
  funext i
  change onThick (1:G p) (s.val i) = s.val i
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (s.val i)
  rw [← hx]
  rfl

theorem σ_mul (g h : G p) (s : Ring p) : σ (g*h) s = σ g (σ h s) := by
  apply Subtype.ext
  funext i
  change onThick (g*h) (s.val i) = onThick g (onThick h (s.val i))
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (s.val i)
  rw [← hx]
  rfl

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

abbrev Witt (p : ℕ) [Fact p.Prime] := WittVector p (Ring p)

def inclusion (p : ℕ) [Fact p.Prime] : W₀ p →+* Witt p :=
  WittVector.map (c p)

def action (g : G p) : Witt p →+* Witt p := WittVector.map (σ g)

def rep (p : ℕ) [Fact p.Prime] : towers p →* Witt p :=
  (WittVector.teichmuller p).comp (toTilt p)

theorem natural (g : G p) (x : W₀ p) :
    action g (inclusion p x) = inclusion p (WittVector.map (Constants.residueAction g) x) := by
  apply WittVector.ext
  intro i
  unfold action inclusion
  rw [WittVector.map_coeff,WittVector.map_coeff,WittVector.map_coeff,WittVector.map_coeff,act_c]

theorem frob_natural (x : W₀ p) :
    WittVector.frobenius (inclusion p x) = inclusion p (WittVector.frobenius x) := by
  apply WittVector.ext
  intro i
  unfold inclusion
  rw [WittVector.coeff_frobenius_charP,WittVector.map_coeff,WittVector.map_coeff,
    WittVector.coeff_frobenius_charP,map_pow]

theorem act_rep (g : G p) (z : towers p) :
    action g (rep p z) = rep p (actOn g z) := by
  unfold action rep
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,WittVector.map_teichmuller,act_tower]

theorem lift_rep {a : Inertial.O p} (ha : Constants.primeRoot a) :
    ∃ z : towers p, z.val 0 = a.val ∧ rep p z = inclusion p (Constants.lift a) := by
  obtain ⟨z,hz,he⟩ := prime_tower ha
  refine ⟨z,hz,?_⟩
  unfold rep inclusion Constants.lift
  rw [MonoidHom.comp_apply,WittVector.map_teichmuller,he]

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

def scalars (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* Witt p :=
  (WittVector.map (ZMod.castHom (dvd_refl p) (Ring p))).comp (WittVector.fromPadicInt p)

theorem scalars_eq (x : ℤ_[p]) :
    inclusion p (Constants.base p x) = scalars p x := by
  apply WittVector.ext
  intro i
  unfold inclusion Constants.base scalars
  rw [RingHom.comp_apply,RingHom.comp_apply,WittVector.map_coeff,WittVector.map_coeff,
    WittVector.map_coeff]
  generalize (WittVector.fromPadicInt p x).coeff i = z
  rw [← ZMod.natCast_zmod_val z,map_natCast,map_natCast,map_natCast]

theorem retract (x : W₀ p) : WittVector.map (origin p) (inclusion p x) = x := by
  apply WittVector.ext
  intro i
  unfold inclusion
  rw [WittVector.map_coeff,WittVector.map_coeff,origin_c]

theorem rep_frob (z : towers p) : WittVector.frobenius (rep p z) = rep p z ^ p := by
  unfold rep
  rw [MonoidHom.comp_apply,WittVector.frobenius_eq_map_frobenius,
    WittVector.map_teichmuller,frobenius_def,map_pow]

theorem action_commutes (g : G p) (x : Witt p) :
    WittVector.frobenius (action g x) = action g (WittVector.frobenius x) := by
  apply WittVector.ext
  intro i
  unfold action
  rw [WittVector.coeff_frobenius_charP,WittVector.map_coeff,WittVector.map_coeff,
    WittVector.coeff_frobenius_charP,map_pow]

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


end


-- WittCoefficients
section





/-! Witt coefficients, reduction on prime-to-p roots and crystalline invariants.
The maps on the coefficient ring and on the integral systems now come
from a single map on the Witt vectors of the inverse limit. -/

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

/-- The crystalline data before restriction to unramified constants. -/
structure Crystal (p : ℕ) [Fact p.Prime] where
  R : Type
  [ring : CommRing R]
  [nontriv : Nontrivial R]
  [alg : Algebra ℚ_[p] R]
  σ : G p →* (R ≃ₐ[ℚ_[p]] R)
  j : Witt p →+* R
  φ : R →ₐ[ℚ_[p]] R
  t : Rˣ
  scalar : ∀ z : ℤ_[p], j (scalars p z) = algebraMap ℚ_[p] R (algebraMap ℤ_[p] ℚ_[p] z)
  galois : ∀ g a, σ g (j a) = j (action g a)
  frob : ∀ a, φ (j a) = j (WittVector.frobenius a)

attribute [instance] Crystal.ring Crystal.nontriv Crystal.alg

def asRaw (C : Crystal p) : Constants.Raw p where
  R := C.R
  σ := C.σ
  ι := C.j.comp (inclusion p)
  scalars := by
    apply RingHom.ext
    intro z
    rw [RingHom.comp_apply,RingHom.comp_apply,scalars_eq,C.scalar]
    rfl
  φ := C.φ
  t := C.t

structure FamilyBase where
  crystal : ∀ (p : ℕ) [Fact p.Prime], Crystal p

def base (F : FamilyBase) : Constants.System :=
  ⟨fun p _ => asRaw (F.crystal p)⟩

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

/-- Finite descent of the fixing subgroup over the maximal unramified extension. -/
theorem descend_inertia (M : Layer p) [FiniteDimensional (maximalUnramified p) M] :
    ∃ L : IntermediateField ℚ_[p] (A p), FiniteDimensional ℚ_[p] L ∧
    ∀ g : G p, g ∈ (M.restrictScalars ℚ_[p]).fixingSubgroup ↔
      Inertia g ∧ g ∈ L.fixingSubgroup := by
  let b := Module.finBasis (maximalUnramified p) M
  let S := Set.range fun i => M.val (b i)
  let L := IntermediateField.adjoin ℚ_[p] S
  have hLM : L ≤ M.restrictScalars ℚ_[p] := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact (b i).property
  refine ⟨L,IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x),?_⟩
  intro g
  constructor
  · intro hg
    exact ⟨fixing_inertia M hg,(L.mem_fixingSubgroup_iff g).mpr fun x hx =>
      ((M.restrictScalars ℚ_[p]).mem_fixingSubgroup_iff g).mp hg x (hLM hx)⟩
  · rintro ⟨hi,hl⟩
    apply ((M.restrictScalars ℚ_[p]).mem_fixingSubgroup_iff g).mpr
    intro x hx
    let z : M := ⟨x,hx⟩
    change g (M.val z) = M.val z
    rw [← b.sum_repr z,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def,map_mul,M.val.commutes,map_mul]
    exact congrArg₂ (· * ·) ((OverUnramified.inertia_iff g).mp hi _)
      ((L.mem_fixingSubgroup_iff g).mp hl _ (IntermediateField.subset_adjoin _ S ⟨i,rfl⟩))

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

/-- A fraction of unramified Witt constants for the relative inertia of
a finite local field. The denominator may be any nonzero Witt vector. -/
def fractions (C : Crystal p) : Prop :=
  ∀ L : IntermediateField ℚ_[p] (A p), FiniteDimensional ℚ_[p] L →
    ∀ x : C.R, (∀ g : G p, Inertia g → g ∈ L.fixingSubgroup → C.σ g x = x) →
      ∃ a b : W₀ p, b ≠ 0 ∧ C.j (inclusion p b) * x = C.j (inclusion p a)

attribute [local instance] perfect

theorem clear (C : Crystal p) (h : fractions C)
    (M : Layer p) (hm : FiniteDimensional (maximalUnramified p) M)
    (x : C.R) (hx : OverUnramified.invariant (asRaw C).model M x) :
    ∃ (n : ℕ) (b : W₀ p), (p : C.R)^n * x = C.j (inclusion p b) := by
  obtain ⟨L,hL,he⟩ := descend_inertia M
  obtain ⟨a,b,hb,hx'⟩ := h L hL x fun g hi hl => hx g ((he g).mpr ⟨hi,hl⟩)
  obtain ⟨n,u,rfl⟩ := WittVector.exists_eq_pow_p_mul' b hb
  refine ⟨n,(u⁻¹ : (W₀ p)ˣ).val * a,?_⟩
  let f := C.j.comp (inclusion p)
  change f ((p:W₀ p)^n * u.val) * x = f a at hx'
  change _ = f _
  rw [map_mul,← hx',map_mul,map_pow,map_natCast]
  calc
    _ = f ((u⁻¹ : (W₀ p)ˣ).val * u.val) * ((p:C.R)^n * x) := by rw [Units.inv_mul,map_one,one_mul]
    _ = _ := by rw [map_mul]; ring

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

structure Laws (C : Crystal p) : Prop where
  period : C.φ C.t.val = (p:C.R) * C.t.val
  commute : ∀ g x, C.φ (C.σ g x) = C.σ g (C.φ x)
  fixed : fractions C

theorem frobenius_laws (F : FamilyBase)
    (h : ∀ (p : ℕ) [Fact p.Prime], Laws (F.crystal p)) :
    (base F).FrobeniusLaws where
  t p _ := (h p).period
  commute p _ := (h p).commute
  witt p _ := clear _ (h p).fixed
  frobenius p _ b := ((F.crystal p).frob _).trans (congrArg _ (frob_natural b))
  galois p _ g b := ((F.crystal p).galois g _).trans (congrArg _ (natural g b))

/-- The field and all crystalline maps at one and the same prime. -/
structure Package.{a} where
  F : FamilyBase
  atPrime : ∀ (p : ℕ) [Fact p.Prime], RawField.{a} (base F).rings p

def asRoot (C : Package.{u}) : RootRings.{u} := ⟨base C.F,C.atPrime⟩

variable (C : Package.{u})

def mapInto (p : ℕ) [Fact p.Prime] : Witt p →+* (C.atPrime p).V.Y :=
  (C.atPrime p).V.ι.comp (C.F.crystal p).j

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

variable (C : Package.{u})

/-- The map into the valuation ring is a restriction of the one
Witt map into the crystalline ring. -/
def integralAt (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ x : Witt p, mapInto C p x ∈ (C.atPrime p).O

def integralMapAt (h : integralAt C p) : Witt p →+* (C.atPrime p).O.toSubring :=
  (mapInto C p).codRestrict (C.atPrime p).O.toSubring h

def restricted (h : integralAt C p) : Witt p →+* (standardCp p).C :=
  (C.atPrime p).θ.toRingHom.comp (integralMapAt C h)

theorem into_action (g : G p) (x : Witt p) :
    (C.atPrime p).ρ g (mapInto C p x) = mapInto C p (action g x) := by
  unfold mapInto
  rw [RingHom.comp_apply,RingHom.comp_apply,(C.atPrime p).onC]
  exact congrArg _ ((C.F.crystal p).galois g x)

theorem into_scalar (z : ℤ_[p]) :
    mapInto C p (scalars p z) = (C.atPrime p).scalar z := by
  exact congrArg (C.atPrime p).V.ι ((C.F.crystal p).scalar z)

def ξ (p : ℕ) [Fact p.Prime] : Witt p :=
  (p:Witt p) - rep p (uniformizer (chosen p))

def ξ' (p : ℕ) [Fact p.Prime] : Witt p :=
  ∑ i ∈ Finset.range p, rep p (shifted (chosen p)) ^ i

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

variable (C : Package.{u})

/-- Units in the perfection are detected at the original residue field. -/
theorem detected {x : Ring p} (h : origin p x ≠ 0) : IsUnit x := by
  have hne : ∀ i, specialize p (x.val i) ≠ 0 := by
    intro i
    induction i with
    | zero => exact h
    | succ i ih =>
      intro hz
      apply ih
      rw [← x.property i,map_pow,hz,zero_pow (Fact.out : p.Prime).ne_zero]
  have hu : ∀ i, IsUnit (x.val i) := by
    intro i
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (x.val i)
    have hr := hne i
    rw [← ha] at hr ⊢
    exact ((residue_ne_zero_iff_isUnit a).mp hr).map (reduce p)
  choose y hy using fun i => isUnit_iff_exists_inv.mp (hu i)
  have hc : ∀ i, y (i+1)^p = y i := by
    intro i
    apply (hu i).mul_left_cancel
    rw [hy i,← x.property i,← mul_pow,hy,one_pow]
  refine isUnit_iff_exists_inv.mpr ⟨⟨y,hc⟩,?_⟩
  exact Subtype.ext (funext hy)

abbrev augmentation (p : ℕ) [Fact p.Prime] : Witt p →+* W₀ p :=
  WittVector.map (origin p)

theorem detected_witt {x : Witt p} (h : augmentation p x = 1) : IsUnit x := by
  have he := congrArg (fun b : W₀ p => b.coeff 0) h
  change (WittVector.map (origin p) x).coeff 0 = (1:W₀ p).coeff 0 at he
  rw [WittVector.map_coeff,WittVector.one_coeff_zero] at he
  obtain ⟨u,hu⟩ := detected (he.symm ▸ one_ne_zero : origin p (x.coeff 0) ≠ 0)
  exact ⟨WittVector.mkUnit hu.symm, rfl⟩

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

variable (C : Package.{u})

theorem aug_rep (z : towers p) :
    augmentation p (rep p z) = WittVector.teichmuller p (residue _ (component z 0)) := by
  unfold augmentation rep
  rw [MonoidHom.comp_apply,WittVector.map_teichmuller]
  rfl

theorem aug_ξ (p : ℕ) [Fact p.Prime] : augmentation p (ξ p) = p := by
  have h : component (uniformizer (chosen p)) 0 = (p:Inertial.O p) := by
    apply Subtype.ext
    exact (chosen p).start
  unfold ξ
  rw [map_sub,map_natCast,aug_rep,h,map_natCast,CharP.cast_eq_zero (residueClosure p) p,
    WittVector.teichmuller_zero,sub_zero]

theorem aug_ξ' (p : ℕ) [Fact p.Prime] : augmentation p (ξ' p) = p := by
  have h : component (shifted (chosen p)) 0 ^ p = 1 := by
    have h1 := ((chosen p).primitive 1).pow_eq_one
    rw [pow_one] at h1
    exact Subtype.ext h1
  have h1 : residue _ (component (shifted (chosen p)) 0) = 1 := by
    apply frobenius_inj (residueClosure p) p
    rw [frobenius_def,← map_pow,h,map_one,map_one]
  have he : augmentation p (rep p (shifted (chosen p))) = 1 := by
    rw [aug_rep,h1,map_one]
  unfold ξ'
  rw [map_sum]
  simp only [map_pow,he,one_pow,Finset.sum_const,Finset.card_range, nsmul_eq_mul,mul_one]

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

variable (C : Package.{u})

attribute [local instance] perfect WittVector.isDiscreteValuationRing

theorem second_generator (θ : Witt p →+* (standardCp p).C)
    (hθ : ∀ z, θ (rep p z) = emb (standardCp p) (z.val 0))
    (h : ∀ x, θ x = 0 → ξ p ∣ x) : ξ' p ∣ ξ p := by
  have hz : θ (ξ' p) = 0 := by
    unfold ξ'
    rw [map_sum]
    simp only [map_pow,hθ]
    have ht := (chosen p).primitive 1
    rw [pow_one] at ht
    exact (ht.map_of_injective (emb (standardCp p)).injective).geom_sum_eq_zero
      (Fact.out : p.Prime).one_lt
  obtain ⟨u,hu⟩ := h _ hz
  have hem := congrArg (augmentation p) hu
  rw [map_mul,aug_ξ,aug_ξ'] at hem
  have he : augmentation p u = 1 := by
    apply mul_left_cancel₀ (WittVector.p_nonzero p (residueClosure p))
    rw [mul_one]
    exact hem.symm
  exact (detected_witt he).dvd_mul_right.mp (dvd_of_eq hu)

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

variable (C : Package.{u})

/-- The Witt reduction, its kernel, and its image after passing to the
de Rham completion. There is no second kernel generator in the input. -/
structure ReductionLaws (h : integralAt C p) : Prop where
  eval : ∀ z, restricted C h (rep p z) = emb (standardCp p) (z.val 0)
  bounded : ∀ w, ‖restricted C h w‖ ≤ 1
  witt : RingHom.ker (restricted C h) = Ideal.span {ξ p}
  completion : RingHom.ker (C.atPrime p).θ.toRingHom =
    Ideal.span {integralMapAt C h (ξ p)}

def lifts (h : integralAt C p) (H : ReductionLaws C h) :
    Representatives (mapInto C p).range (O:=(C.atPrime p).O.toSubring) (p:=p)
      (C.atPrime p).θ.toRingHom where
  lift := (integralMapAt C h).toMonoidHom.comp (rep p)
  integral z := ⟨rep p z,rfl⟩
  residue := H.eval

theorem equivariant (h : integralAt C p) (H : ReductionLaws C h)
    (g : G p) (z : towers p) :
    (C.atPrime p).ρ g ((lifts C h H).lift z).val =
      ((lifts C h H).lift (actOn g z)).val := by
  change (C.atPrime p).ρ g (mapInto C p (rep p z)) = mapInto C p (rep p (actOn g z))
  rw [into_action,act_rep]

def β (h : integralAt C p) : (C.atPrime p).O.toSubring :=
  (show (C.atPrime p).O.toSubring from algebraMap ℚ_[p] (C.atPrime p).O ((p:ℚ_[p])⁻¹)) * integralMapAt C h (ξ p)

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

variable (C : Package.{u})

theorem scale_β (h : integralAt C p) :
    (p:(C.atPrime p).O.toSubring) * β C h = integralMapAt C h (ξ p) := by
  let v : (C.atPrime p).O.toSubring := algebraMap ℚ_[p] (C.atPrime p).O ((p:ℚ_[p])⁻¹)
  have hv : (p:(C.atPrime p).O.toSubring) * v = 1 := by
    change (p:(C.atPrime p).O) * algebraMap ℚ_[p] (C.atPrime p).O ((p:ℚ_[p])⁻¹) = 1
    rw [← map_natCast (algebraMap ℚ_[p] (C.atPrime p).O),← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),map_one]
  exact (mul_assoc _ v _).symm.trans (by rw [hv,one_mul])

theorem principal_β (h : integralAt C p) (H : ReductionLaws C h) :
    RingHom.ker (C.atPrime p).θ.toRingHom = Ideal.span {β C h} := by
  have hu : IsUnit (p:(C.atPrime p).O.toSubring) := by
    change IsUnit (p:(C.atPrime p).O)
    rw [← map_natCast (algebraMap ℚ_[p] (C.atPrime p).O)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).map _
  rw [H.completion]
  exact (congrArg (fun i => Ideal.span {i}) (scale_β C h).symm).trans
    (Ideal.span_singleton_mul_left_unit hu _)

theorem ξ_image (h : integralAt C p) (H : ReductionLaws C h) :
    integralMapAt C h (ξ p) = (p:(C.atPrime p).O.toSubring) -
      (lifts C h H).lift (uniformizer (chosen p)) := by
  unfold ξ
  rw [map_sub,map_natCast]
  rfl

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

variable (C : Package.{u})

theorem divides (h : integralAt C p) (H : ReductionLaws C h) :
    ∀ x, restricted C h x = 0 → ξ p ∣ x := by
  intro x hx
  rw [← Ideal.mem_span_singleton,← H.witt,RingHom.mem_ker]
  exact hx

theorem root_conditions (h : integralAt C p) (H : ReductionLaws C h) :
    IntegralRoots (C.atPrime p).scalar (chosen p) (β C h) (lifts C h H) where
  sub := by
    rintro a ⟨x,rfl⟩
    exact h x
  integral z := ⟨scalars p z,into_scalar C z⟩
  bounded := by
    intro a ha
    obtain ⟨w,hw⟩ := ha
    have he : a = integralMapAt C h w := Subtype.ext hw.symm
    rw [he]
    exact H.bounded w
  scaled := (scale_β C h).trans (ξ_image C h H)
  principal := principal_β C h H
  kernel := by
    intro a ha hz
    obtain ⟨w,hw⟩ := ha
    have he : a = integralMapAt C h w := Subtype.ext hw.symm
    rw [he] at hz
    obtain ⟨u,hu⟩ := divides C h H w hz
    refine ⟨mapInto C p u,⟨u,rfl⟩,?_⟩
    rw [← ξ_image C h H,← hw,hu,map_mul]
    rfl
  second := by
    have hd := map_dvd (integralMapAt C h)
      (second_generator _ H.eval (divides C h H))
    rw [ξ_image C h H] at hd
    unfold ξ' at hd
    rw [map_sum] at hd
    simp only [map_pow] at hd
    exact hd

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

variable (C : Package.{u})

structure Expansions (h : integralAt C p) : Prop where
  t : satisfies (C.atPrime p).O.toSubring (β C h).val
    (mapInto C p (rep p (unity (chosen p)))) (C.atPrime p).τ
  x : expansion (C.atPrime p).O.toSubring (β C h).val (C.atPrime p).V.x
  divided : ∀ a : (C.F.crystal p).R, ∃ i j : ℕ, Digits.divided (mapInto C p).range
    (C.atPrime p).O.toSubring (mapInto C p (ξ p))
    ((p:(C.atPrime p).V.Y)^i * (C.atPrime p).τ^j * (C.atPrime p).V.ι a)

def elementary (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ h : integralAt C p, ReductionLaws C h ∧ Expansions C h

theorem construct (h : elementary C p) : (C.atPrime p).fromRoots := by
  obtain ⟨i,H,E⟩ := h
  refine ⟨(mapInto C p).range,β C i,lifts C i H,root_conditions C i H,
    equivariant C i H,?_,E.x,?_⟩
  · change satisfies _ _ (mapInto C p (rep p (power (chosen p) 1))) _
    rw [power_one]
    exact E.t
  · have hb : (p:(C.atPrime p).V.Y) * (β C i).val = mapInto C p (ξ p) :=
      congrArg Subtype.val (scale_β C i)
    rw [hb]
    exact E.divided

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end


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

variable (C : Package.{u})

def input : Prop := ∀ (p : ℕ) [Fact p.Prime], elementary C p

theorem expansions (h : input C) : (asRoot C).expansions := fun p _ => construct C (h p)

def full (hs : RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p) (h : input C) : Rings.{u} :=
  (asRoot C).realize hs hf (expansions C h)

theorem constant_lift (a : W₀ p) :
    (C.atPrime p).V.eval (Polynomial.C (ULift.up ((asRaw (C.F.crystal p)).ι a))) =
      mapInto C p (inclusion p a) := by
  let D := (C.atPrime p).V
  change eval₂ D.ι D.x (down ((base C.F).rings.cris p)
    (Polynomial.C (ULift.up ((asRaw (C.F.crystal p)).ι a)))) = _
  rw [down_C,eval₂_C]
  rfl

theorem prime_residues (hs : RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p) (h : input C)
    (p : ℕ) [Fact p.Prime] :
    let F := (full C hs hf h).family
    Shared.onRoots (F.base.atPrime p) (F.field p) (F.order p) := by
  intro F a ha
  obtain ⟨i,H,_⟩ := h p
  obtain ⟨z,hz,he⟩ := lift_rep ha
  refine ⟨integralMapAt C i (rep p z),?_,?_⟩
  · change mapInto C p (rep p z) = (C.atPrime p).V.eval
      (Polynomial.C (ULift.up ((asRaw (C.F.crystal p)).ι (Constants.lift a))))
    rw [he,constant_lift]
  · exact (H.eval z).trans (congrArg _ hz)

end Tilt

end Radicals

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Module IsLocalRing Reduction PositiveBG
universe u
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 700000
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open Crystalline Rational.AtLabel Rational.Logarithm Rational.OverUnramified Rational.RationalLT
open Rational.Logarithm.Change LocalModel.ScalarPeriods.FieldData Rational.Logarithm.LocalCrystal
open LocalIndices.Roster.CMFactors
namespace LocalIndices.Roster.CMFactors
namespace SplitComparison
namespace AtPrime
variable {p : ℕ} [Fact p.Prime]


def ComparisonTests (T : Ground.Rings.{u}) : Prop :=
  let F := T.family
  (∀ (p : ℕ) [Fact p.Prime], (T.atPrime p).algebraicRatios) ∧
  ∀ (p : ℕ) [Fact p.Prime] (hs : senRational) (hf : completedFixed p),
    let Y := (F.order p).asPeriods hs hf
    let V₀ := (F.order p).asValuation hs hf
    (∀ {V : Curves.Valuation.{u} p} [CharZero V.D] (γ : Coefficient.Comparison V.D),
      solutionTestAt F.base.rings.periods Y V₀ γ) ∧ separatePeriod F.base.rings.periods Y V₀



open Ground.Radicals.Tilt

theorem ComparisonTests.witt {C : Package.{u}}
    {hs : RationalSen.tensorCriterion}
    {hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p} {h : Ground.Radicals.Tilt.input C}
    (H : ComparisonTests (full C hs hf h)) : OtherPeriodTests (full C hs hf h) :=
  ⟨H.1,prime_residues C hs hf h,H.2⟩
end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
variable (W : Published.DiscreteCusps.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor W.core)
    (iC : Published.PrimeCyclicPolynomials W.core.packets) (m₁ : LocalWD.SatakeChoice.Independence W.core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.input P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ (Tilt.full P hs hf hx).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.ComparisonTests (Tilt.full P hs hf hx))
    (hL : W.core.withPrimeTests)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment W.core.packets.spectrum ∧
      LocalWD.Polar.ReferenceAttachmentsWithSeparateMaps (Tilt.base P.F).rings.periods W.core.packets.spectrum)

variable (A : ∀ h : Rational.Valid (Tilt.base P.F).rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} (Tilt.base P.F).rings.cris h) W.core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddCrystals (Tilt.full P hs hf hx))
    (c' : Published.OrbitByPlaces W.core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness W.core.packets.spectrum)
    (e : ∀ h : Rational.Valid (Tilt.base P.F).rings.cris,
      RealCohomology.IntegralPencil.EvenRationalFibre
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} (Tilt.base P.F).rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_the_witt_coefficients : Boston.Inertial.{u,u} :=
  torsion_from_the_root_systems W E₁ L T U iC m₁ B (Tilt.asRoot P) hs hf (Tilt.expansions P hx)
    ⟨Tilt.frobenius_laws P.F hΦ.1,hΦ.2⟩ hP.witt hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_the_witt_coefficients : Boston.FiniteImage.{u,u} :=
  away_from_the_root_systems W E₁ L T U iC m₁ B (Tilt.asRoot P) hs hf (Tilt.expansions P hx)
    ⟨Tilt.frobenius_laws P.F hΦ.1,hΦ.2⟩ hP.witt hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_the_witt_coefficients : Boston.FullResults.{u} :=
  statements_from_the_root_systems W E₁ L T U iC m₁ B (Tilt.asRoot P) hs hf (Tilt.expansions P hx)
    ⟨Tilt.frobenius_laws P.F hΦ.1,hΦ.2⟩ hP.witt hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_the_witt_coefficients : Deformation.FullWittCorollary.{u} :=
  witt_from_the_root_systems W E₁ L T U iC m₁ B (Tilt.asRoot P) hs hf (Tilt.expansions P hx)
    ⟨Tilt.frobenius_laws P.F hΦ.1,hΦ.2⟩ hP.witt hL hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end
