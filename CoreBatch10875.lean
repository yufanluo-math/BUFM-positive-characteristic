import Lean
import Verify
import CoreBatch10872


-- KernelsOfReduction
section





/-!
# Kernels of the reduction map
The first component calculation takes place in the algebraic closure
modulo p. It requires no surjectivity of algebraic towers onto the tilt.
The second calculation uses completeness of the Witt vectors. Reduction
to the de Rham completion needs only its first order approximations.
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
open IsLocalRing
namespace Tilt

attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants

namespace Division

/-- Divide by an integral p-power root before passing to the inverse limit. -/
theorem divide_once {a b : Inertial.O p} {m : ℕ} (hm : 0 < m)
    (hb : b^m = (p:Inertial.O p)) (ha : (p:Inertial.O p) ∣ a^m) :
    b ∣ a := by
  obtain ⟨d,hd⟩ := ha
  have he : (b.val)^m = (p:A p) := congrArg Subtype.val hb
  have hz : (p : A p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hv : (a.val/b.val)^m = d.val := by
    have h : a.val^m = (p:A p)*d.val := congrArg Subtype.val hd
    rw [div_pow,h,he,mul_comm,mul_div_cancel_right₀ _ hz]
  have hi : IsIntegral ℤ_[p] (a.val/b.val) :=
    IsIntegral.of_pow hm (hv.symm ▸ (show IsIntegral ℤ_[p] d.val from d.property))
  have hb' : b.val ≠ 0 := by
    intro h
    rw [h,zero_pow hm.ne'] at he
    exact hz he.symm
  refine ⟨⟨_,hi⟩,Subtype.ext ?_⟩
  exact (mul_div_cancel₀ a.val hb').symm

def radical (p : ℕ) [Fact p.Prime] (n : ℕ) : Inertial.O p :=
  component (uniformizer (chosen p)) n

def root (p : ℕ) [Fact p.Prime] : Ring p :=
  toTilt p (uniformizer (chosen p))

end Division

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

namespace Division

theorem initial (s : Ring p) (n : ℕ) :
    s.val n ^ (p^n) = s.val 0 := by
  induction n with
  | zero => rw [pow_zero,pow_one]
  | succ n ih => rw [pow_succ',pow_mul,s.property,ih]

theorem p_power (p : ℕ) [Fact p.Prime] (n : ℕ) :
    radical p n ^ (p^n) = (p:Inertial.O p) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_one]
    exact Subtype.ext (chosen p).start
  | succ n ih =>
    have h : radical p (n+1)^p = radical p n := coherent _ _
    rw [pow_succ',pow_mul,h,ih]

theorem zero_test {a : Inertial.O p} :
    reduce p a = 0 ↔ (p:Inertial.O p) ∣ a :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem lift_factor {s : Ring p} (hs : s.val 0 = 0) (n : ℕ) :
    ∃ y : Inertial.O p, reduce p (radical p n) * reduce p y = s.val n := by
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (s.val n)
  have hu : (p:Inertial.O p) ∣ x^(p^n) := by
    apply zero_test.mp
    change reduce p x = _ at hx
    rw [map_pow,hx,initial,hs]
  obtain ⟨y,hy⟩ := divide_once (pow_pos (Fact.out : p.Prime).pos n) (p_power p n) hu
  exact ⟨y,by rw [← map_mul,← hy]; exact hx⟩

end Division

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

namespace Division

/-- The error after division at any positive depth is square-zero. -/
theorem divide_error (n : ℕ) {x : Thick p}
    (h : reduce p (radical p (n+1)) * x = 0) : x^2 = 0 := by
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective x
  change reduce p y = _ at hy
  rw [← hy,← map_mul,zero_test] at h
  let a := radical p (n+1)
  have ha : a^2 ∣ (p:Inertial.O p) := by
    conv_rhs => rw [← p_power p (n+1)]
    apply pow_dvd_pow
    rw [pow_succ]
    exact le_trans (Fact.out : p.Prime).two_le
      (Nat.le_mul_of_pos_left _ (pow_pos (Fact.out : p.Prime).pos _))
  have hn : a ≠ 0 := by
    intro hh
    rw [hh,zero_pow (by decide : 2 ≠ 0),zero_dvd_iff] at ha
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) ha
  change (p:Inertial.O p) ∣ a*y at h
  have had : a ∣ y := by
    have h2 := ha.trans h
    rw [pow_two] at h2
    exact (mul_dvd_mul_iff_left hn).mp h2
  obtain ⟨z,hz⟩ := had
  rw [← hy,← map_pow,zero_test,pow_two]
  exact h.trans ⟨z,by rw [mul_comm a, mul_assoc,← hz]⟩

end Division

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

namespace Division

theorem quotient {s : Ring p} (hs : s.val 0 = 0) : root p ∣ s := by
  choose y hy using lift_factor hs
  let z : ℕ → Thick p := fun n => reduce p (y n)
  have h : ∀ n, (root p).val n * z n = s.val n := hy
  let w : ℕ → Thick p := fun n => (z (n+1))^p
  have he : ∀ n, (root p).val n * w n = s.val n := by
    intro n
    unfold w
    rw [← (root p).property n,← mul_pow,h,s.property]
  have hw : w ∈ Ring p := by
    intro n
    have hn : (w (n+1) - z (n+1)) ^ 2 = 0 := by
      apply divide_error n
      change (root p).val (n+1) * _ = 0
      rw [mul_sub,he,h,sub_self]
    have hn' := pow_eq_zero_of_le (Fact.out : p.Prime).two_le hn
    rw [← frobenius_def,map_sub,frobenius_def,frobenius_def,sub_eq_zero] at hn'
    exact hn'
  exact ⟨⟨w,hw⟩,Subtype.ext (funext fun n => (he n).symm)⟩

theorem special_kernel (s : Ring p) : s.val 0 = 0 ↔ root p ∣ s := by
  refine ⟨quotient,?_⟩
  rintro ⟨z,rfl⟩
  have h : (root p).val 0 = 0 := by
    change reduce p (radical p 0) = 0
    rw [zero_test]
    have he := p_power p 0
    rw [pow_zero,pow_one] at he
    rw [he]
  change (root p).val 0 * z.val 0 = 0
  rw [h,zero_mul]

end Division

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

namespace Division

variable {R : Type v} [CommRing R] {K : Type w} [Field K]
  {π δ : R} {f : R →+* K}

/-- A principal kernel test in a complete ring. The residue test
needs one digit of divisibility only. -/
theorem first_digit (hδ : f δ = 0) (hπ : f π ≠ 0)
    (hd : ∀ z, f z = 0 → ∃ x, π ∣ z - δ*x)
    (z : RingHom.ker f) : ∃ x : R, ∃ y : RingHom.ker f, z.val = δ*x + π*y.val := by
  obtain ⟨x,y,hy⟩ := hd _ z.property
  have hf : f y = 0 := by
    have he := congrArg f hy
    rw [map_sub,map_mul,hδ,zero_mul,sub_zero,map_mul,
      show f z.val = 0 from z.property] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hπ
  refine ⟨x,⟨y,hf⟩,?_⟩
  exact (sub_eq_iff_eq_add'.mp hy)

theorem series_sums (a : ℕ → R) [IsAdicComplete (Ideal.span {π}) R] :
    ∃ x : R, ∀ n : ℕ, π^n ∣ (∑ i ∈ Finset.range n, π^i * a i) - x := by
  let g := fun n : ℕ => ∑ i ∈ Finset.range n, π^i * a i
  have hp : ∀ {m n : ℕ}, m ≤ n → π^m ∣ g m - g n := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => rw [sub_self]; exact dvd_zero _
    | succ k hk ih =>
      have hstep : g (k+1) = g k + π^k * a k := Finset.sum_range_succ _ _
      rw [hstep,← sub_sub]
      exact dvd_sub ih (dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _)
  obtain ⟨x,hx⟩ := IsPrecomplete.prec' (I:=Ideal.span {π}) g (by
    intro m n h
    simpa only [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] using hp h)
  exact ⟨x,fun n => by
    simpa only [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] using hx n⟩

end Division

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

namespace Division

variable {R : Type v} [CommRing R] {K : Type w} [Field K]
  {π δ : R} {f : R →+* K}

theorem complete_kernel [IsAdicComplete (Ideal.span {π}) R]
    (hδ : f δ = 0) (hπ : f π ≠ 0)
    (hd : ∀ z, f z = 0 → ∃ x, π ∣ z - δ*x) :
    RingHom.ker f = Ideal.span {δ} := by
  apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem _).mpr hδ)
  intro a ha
  choose x y hy using first_digit hδ hπ hd
  let z : ℕ → RingHom.ker f := fun n => y^[n] ⟨a,ha⟩
  have hstep (n : ℕ) : (z n).val = δ*x (z n) + π*(z (n+1)).val := by
    have he : z (n+1) = y (z n) := Function.iterate_succ_apply' _ _ _
    rw [he]
    exact hy (z n)
  let s := fun n : ℕ => ∑ i ∈ Finset.range n, π^i * x (z i)
  have he (n : ℕ) : a = δ*s n + π^n * (z n).val := by
    induction n with
    | zero => simp [s,z]
    | succ n ih =>
      have hs : s (n+1) = s n + π^n * x (z n) := Finset.sum_range_succ _ _
      rw [ih,hstep n,hs,pow_succ]
      ring
  obtain ⟨b,hb⟩ := series_sums (π:=π) fun i => x (z i)
  apply Ideal.mem_span_singleton.mpr
  refine ⟨b,sub_eq_zero.mp ?_⟩
  apply IsHausdorff.haus (I:=Ideal.span {π}) inferInstance
  intro n
  rw [SModEq.sub_mem,sub_zero,smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  have heq : a - δ*b = δ * (s n - b) + π^n * (z n).val := by rw [he n]; ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_right (hb n) _) (dvd_mul_right _ _)

end Division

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

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

/-- The integral bound is tested in the completion that appears in θ. -/
def valuationChoice (p : ℕ) [Fact p.Prime] : Specialization.NormExtension.Compatible ℚ_[p] (A p) :=
  Classical.choice Specialization.NormExtension.Compatible.exists_ring

theorem norm_algebraic (x : A p) :
    ‖emb (standardCp p) x‖ = (valuationChoice p).absolute x := by
  letI := (valuationChoice p).absolute.toNormedField
  change ‖(x : Completion (A p))‖ = ‖x‖
  rw [Completion.norm_coe]

theorem base_norm (x : ℚ_[p]) :
    ‖emb (standardCp p) (algebraMap ℚ_[p] (A p) x)‖ = ‖x‖ := by
  rw [norm_algebraic]
  exact (valuationChoice p).isometry x

def ball (p : ℕ) [Fact p.Prime] : Subring (A p) where
  carrier := {x | ‖emb (standardCp p) x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by
    intro x hx
    change ‖emb (standardCp p) (-x)‖ ≤ 1
    rw [map_neg,norm_neg]
    exact hx
  add_mem' := by
    intro x y hx hy
    change ‖emb (standardCp p) (x+y)‖ ≤ 1
    rw [norm_algebraic]
    refine ((valuationChoice p).triangle x y).trans (max_le ?_ ?_)
    · exact (norm_algebraic x).symm.le.trans hx
    · exact (norm_algebraic y).symm.le.trans hy
  mul_mem' := by
    intro x y hx hy
    change ‖emb (standardCp p) (x*y)‖ ≤ 1
    rw [map_mul,norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) hy

end Division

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

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

theorem stable_ball {x : A p} (hx : x ∈ ball p) {y : A p}
    (hy : aeval y (minpoly ℚ_[p] x) = 0) : y ∈ ball p := by
  obtain ⟨φ,hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (normal_iff.mp inferInstance) hy
  let g : G p := AlgEquiv.ofBijective φ (φ.normal_bijective _ _ _)
  change ‖emb (standardCp p) y‖ ≤ 1
  rw [← show g x = y from hφ,← on_base]
  exact (RationalSen.preserves_norm (standardCp p) g (emb (standardCp p) x)).le.trans hx

theorem minpoly_bound {x : A p} (hx : x ∈ ball p) :
    (minpoly ℚ_[p] x).map (algebraMap ℚ_[p] (A p)) ∈ Polynomial.lifts (ball p).subtype := by
  let f := (minpoly ℚ_[p] x).map (algebraMap ℚ_[p] (A p))
  have hm : f.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
  change f ∈ _
  rw [Polynomial.eq_prod_roots_of_splits_id (IsAlgClosed.splits f)]
  rw [hm.leadingCoeff,map_one,one_mul]
  apply Subsemiring.multiset_prod_mem
  intro q hq
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hq
  have h : y ∈ ball p := stable_ball hx
    (Polynomial.mem_aroots.mp (show y ∈ (minpoly ℚ_[p] x).aroots (A p) from hy)).2
  apply (Polynomial.mem_lifts _).mpr
  refine ⟨Polynomial.X - Polynomial.C (⟨y,h⟩ : ball p),?_⟩
  rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rfl

end Division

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

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

theorem integral_of_norm {x : A p} (hx : ‖emb (standardCp p) x‖ ≤ 1) :
    IsIntegral ℤ_[p] x := by
  have hp : minpoly ℚ_[p] x ∈ Polynomial.lifts (algebraMap ℤ_[p] ℚ_[p]) := by
    apply (Polynomial.lifts_iff_coeff_lifts _).mpr
    intro n
    have h := (Polynomial.lifts_iff_coeff_lifts _).mp (minpoly_bound (p:=p) hx) n
    rw [Polynomial.coeff_map] at h
    obtain ⟨a,ha⟩ := h
    have Hb : ‖(minpoly ℚ_[p] x).coeff n‖ ≤ 1 := by
      rw [← base_norm,← ha]
      exact a.property
    exact ⟨⟨_,Hb⟩,rfl⟩
  obtain ⟨f,hf,_,hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hp
    (minpoly.monic (Algebra.IsIntegral.isIntegral x))
  refine ⟨f,hm,?_⟩
  change aeval x f = 0
  rw [← Polynomial.aeval_map_algebraMap ℚ_[p],hf,minpoly.aeval]

theorem divisible_of_small {a : Inertial.O p}
    (ha : ‖emb (standardCp p) a.val‖ ≤ ‖(p:(standardCp p).C)‖) :
    reduce p a = 0 := by
  have hn : (p : A p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hi : IsIntegral ℤ_[p] (a.val / p) := by
    apply integral_of_norm
    rw [map_div₀,map_natCast,norm_div]
    exact div_le_one_of_le₀ ha (norm_nonneg _)
  exact zero_test.mpr ⟨⟨_,hi⟩,Subtype.ext (mul_div_cancel₀ _ hn).symm⟩

end Division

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

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

def atZero (p : ℕ) [Fact p.Prime] : Ring p →+* Thick p :=
  (Pi.evalRingHom (fun _ : ℕ => Thick p) 0).comp (Ring p).subtype

def modP (p : ℕ) [Fact p.Prime] : Witt p →+* Thick p :=
  (atZero p).comp WittVector.constantCoeff

theorem of_rep (z : towers p) :
    WittVector.constantCoeff (rep p z) = toTilt p z :=
  WittVector.teichmuller_coeff_zero p (toTilt p z)

theorem test_rep (z : towers p) : modP p (rep p z) = reduce p (component z 0) := by
  rw [modP,RingHom.comp_apply,of_rep]
  rfl

theorem lift_rep_zero (b : Thick p) :
    ∃ z : towers p, modP p (rep p z) = b := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective b
  choose f hf using fun x : A p => IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
  let z : towers p := ⟨fun n => f^[n] a.val,a.property,by
    intro n
    change (f^[n+1] a.val)^p = f^[n] a.val
    rw [Function.iterate_succ_apply',hf]⟩
  exact ⟨z,(test_rep z).trans ha⟩

theorem constant_ξ (p : ℕ) [Fact p.Prime] :
    WittVector.constantCoeff (ξ p) = -root p := by
  unfold ξ
  rw [map_sub,map_natCast,of_rep,CharP.cast_eq_zero (Ring p) p,zero_sub]
  rfl

theorem division_mod {w : Witt p} (h : modP p w = 0) :
    ∃ x : Witt p, (p:Witt p) ∣ w - ξ p*x := by
  obtain ⟨u,hu⟩ := quotient (s:=WittVector.constantCoeff w) h
  refine ⟨WittVector.teichmuller p (-u),?_⟩
  rw [← Ideal.mem_span_singleton,WittVector.mem_span_p_iff_coeff_zero_eq_zero,
    ← WittVector.constantCoeff_apply,map_sub,map_mul,constant_ξ,hu,
    WittVector.constantCoeff_apply,WittVector.teichmuller_coeff_zero,neg_mul_neg,sub_self]

end Division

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

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

variable (θ : Witt p →+* (standardCp p).C)
    (hs : ∀ z, θ (rep p z) = emb (standardCp p) (z.val 0))
    (hb : ∀ w, ‖θ w‖ ≤ 1)

include hs in
theorem period_zero : θ (ξ p) = 0 := by
  unfold ξ
  rw [map_sub,map_natCast,hs]
  change (p:(standardCp p).C) - emb (standardCp p) ((chosen p).π 0) = 0
  rw [(chosen p).start,map_natCast,sub_self]

include hs hb in
theorem from_theta {w : Witt p} (hw : θ w = 0) : modP p w = 0 := by
  obtain ⟨z,hz⟩ := lift_rep_zero (modP p w)
  have hm : modP p (rep p z - w) = 0 := by rw [map_sub,hz,sub_self]
  obtain ⟨a,b,h⟩ := division_mod hm
  have he := congrArg θ h
  rw [map_sub,map_sub,hw,sub_zero,map_mul,period_zero θ hs,zero_mul,sub_zero,
    map_mul,map_natCast,hs] at he
  rw [← hz,test_rep]
  apply divisible_of_small
  change ‖emb (standardCp p) (z.val 0)‖ ≤ _
  rw [he,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb b)

end Division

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

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

/-- The hypotheses only prescribe the values on algebraic towers and
bound the image of the Witt ring. Both kernel generators follow. -/
theorem principal (θ : Witt p →+* (standardCp p).C)
    (hs : ∀ z, θ (rep p z) = emb (standardCp p) (z.val 0))
    (hb : ∀ w, ‖θ w‖ ≤ 1) :
    RingHom.ker θ = Ideal.span {ξ p} := by
  apply complete_kernel (π:=(p:Witt p)) (period_zero θ hs)
  · rw [map_natCast,← map_natCast (emb (standardCp p))]
    exact (map_ne_zero_iff _ (emb (standardCp p)).injective).mpr
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  · exact fun _ hw => division_mod (from_theta θ hs hb hw)

theorem cyclotomic (θ : Witt p →+* (standardCp p).C)
    (hs : ∀ z, θ (rep p z) = emb (standardCp p) (z.val 0))
    (hb : ∀ w, ‖θ w‖ ≤ 1) :
    RingHom.ker θ = Ideal.span {ξ' p} := by
  have hk : ∀ x, θ x = 0 → ξ p ∣ x := by
    intro x h
    rw [← Ideal.mem_span_singleton,← principal θ hs hb,RingHom.mem_ker]
    exact h
  apply le_antisymm
  · exact fun x hx => Ideal.mem_span_singleton.mpr ((second_generator θ hs hk).trans (hk x hx))
  · rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,ξ',map_sum]
    simp only [map_pow,hs]
    have ht := (chosen p).primitive 1
    rw [pow_one] at ht
    exact (ht.map_of_injective (emb (standardCp p)).injective).geom_sum_eq_zero
      (Fact.out : p.Prime).one_lt

end Division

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

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

/-- Only approximation to first order is needed in the de Rham completion. -/
theorem in_completion {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {K : Type v} [Field K] (θ : R →+* K) (j : Witt p →+* R)
    (hp : IsUnit (p:R)) (hk : RingHom.ker (θ.comp j) = Ideal.span {ξ p})
    (hd : ∀ x : R, ∃ (m : ℕ) (a : Witt p),
      (p:R)^m * x - j a ∈ (RingHom.ker θ)^2) :
    RingHom.ker θ = Ideal.span {j (ξ p)} := by
  let I := RingHom.ker θ
  let J := Ideal.span {j (ξ p)}
  have hj : J ≤ I := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change ξ p ∈ RingHom.ker (θ.comp j)
    rw [hk]
    exact Ideal.subset_span (Set.mem_singleton _)
  apply le_antisymm _ hj
  have hr : I ≤ Ideal.jacobson (⊥:Ideal R) := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top θ)
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian I) hr
  intro x hx
  obtain ⟨m,a,ha⟩ := hd x
  rw [pow_two] at ha
  have ha' : j a ∈ I := by
    have hsub : I*I ≤ I := Ideal.mul_le_left
    simpa only [sub_sub_cancel] using I.sub_mem (I.mul_mem_left ((p:R)^m) hx) (hsub ha)
  have hja : j a ∈ J := by
    have h : a ∈ RingHom.ker (θ.comp j) := ha'
    rw [hk,Ideal.mem_span_singleton] at h
    exact Ideal.mem_span_singleton.mpr (map_dvd j h)
  apply ((J ⊔ I*I : Ideal R).unit_mul_mem_iff_mem (hp.pow m)).mp
  exact Submodule.mem_sup.mpr ⟨_,hja,_,ha,add_sub_cancel _ _⟩

end Division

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

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

structure FirstOrder (C : Package.{u}) (h : integralAt C p) : Prop where
  eval : ∀ z, restricted C h (rep p z) = emb (standardCp p) (z.val 0)
  bounded : ∀ w, ‖restricted C h w‖ ≤ 1
  dense : ∀ x : (C.atPrime p).O, ∃ (m : ℕ) (a : Witt p),
    (p:(C.atPrime p).O)^m * x - (show (C.atPrime p).O from integralMapAt C h a)
      ∈ (RingHom.ker (C.atPrime p).θ.toRingHom)^2

theorem reduction_laws {C : Package.{u}} {h : integralAt C p} (H : FirstOrder C h) :
    ReductionLaws C h where
  eval := H.eval
  bounded := H.bounded
  witt := principal _ H.eval H.bounded
  completion := by
    have hu : IsUnit (p:(C.atPrime p).O) := by
      rw [← map_natCast (algebraMap ℚ_[p] (C.atPrime p).O)]
      exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).map _
    exact in_completion (C.atPrime p).θ.toRingHom (integralMapAt C h) hu
      (principal _ H.eval H.bounded) H.dense

def density (C : Package.{u}) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ h : integralAt C p, FirstOrder C h ∧ Expansions C h

theorem recover {C : Package.{u}} (H : density C) : Tilt.input C := by
  intro p hp
  obtain ⟨h,hr,he⟩ := H p
  exact ⟨h,reduction_laws hr,he⟩

end Division

end Tilt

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
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ (Tilt.full P hs hf (Tilt.Division.recover hx)).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.ComparisonTests (Tilt.full P hs hf (Tilt.Division.recover hx)))
    (hL : W.core.withPrimeTests)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment W.core.packets.spectrum ∧
      LocalWD.Polar.ReferenceAttachmentsWithSeparateMaps (Tilt.base P.F).rings.periods W.core.packets.spectrum)

variable (A : ∀ h : Rational.Valid (Tilt.base P.F).rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} (Tilt.base P.F).rings.cris h) W.core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddCrystals (Tilt.full P hs hf (Tilt.Division.recover hx)))
    (c' : Published.OrbitByPlaces W.core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness W.core.packets.spectrum)
    (e : ∀ h : Rational.Valid (Tilt.base P.F).rings.cris,
      RealCohomology.IntegralPencil.EvenRationalFibre
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} (Tilt.base P.F).rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_the_first_order_comparison : Boston.Inertial.{u,u} :=
  torsion_from_the_witt_coefficients W E₁ L T U iC m₁ B P hs hf (Tilt.Division.recover hx) hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_the_first_order_comparison : Boston.FiniteImage.{u,u} :=
  away_from_the_witt_coefficients W E₁ L T U iC m₁ B P hs hf (Tilt.Division.recover hx) hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_the_first_order_comparison : Boston.FullResults.{u} :=
  statements_from_the_witt_coefficients W E₁ L T U iC m₁ B P hs hf (Tilt.Division.recover hx) hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_the_first_order_comparison : Deformation.FullWittCorollary.{u} :=
  witt_from_the_witt_coefficients W E₁ L T U iC m₁ B P hs hf (Tilt.Division.recover hx) hΦ hP hL hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end


-- FilteredComparison
section





/-!
# Crystalline and semistable comparisons from the positive rank criterion
The numerical clauses are those of Colmez and Fontaine, Theorem 4.3.
The evaluation assertion uses the comparison for admissible objects
and the equivalence of Proposition 4.2. The zero monodromy case is
proved by descent along the constant polynomial inclusion.
-/

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 790000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]

/-- The finite dimensionality, numerical and comparison assertions
for one filtered module in the published sign convention. -/
def inequalities [FiniteDimensional K V] (v : K → ℚ) (ψ : V → V) (A : V →ₗ[K] V)
    (f : ℤ → Submodule L (L ⊗[K] V)) : Prop :=
  ∀ U : Submodule K V, ∀ hu : preserved ψ U, preserved A U →
    hodge f U ≤ newton v ψ U hu

variable [Algebra k K]

def test (p : ℕ) (δ : R →ₗ[k] R) (φ : R →ₐ[k] R) (i : R →ₐ[K] D)
    (l : L →ₐ[K] D) (Λ : ℤ → Set D) (σ : K ≃ₐ[k] K) (v : K → ℚ) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    0 < finrank K V → ∀ (ψ : V → V) (A : V →ₗ[K] V) (f : ℤ → Submodule L (L ⊗[K] V)),
    Function.Bijective ψ → (∀ x y, ψ (x+y) = ψ x + ψ y) →
    (∀ a x, ψ (a • x) = σ a • ψ x) →
    (∀ x, A (ψ x) = (p:K) • ψ (A x)) →
    IsNilpotent (A : Module.End K V) →
    Antitone f → (∃ a, f a = ⊤) → (∃ b, f b = ⊥) →
    ∃ (T N : (R ⊗[K] V) → (R ⊗[K] V)) (S : Submodule k (R ⊗[K] V)),
      (∀ x y, T (x+y) = T x + T y) ∧
      (∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x) ∧
      (∀ x y, N (x+y) = N x + N y) ∧
      (∀ a x, N (a ⊗ₜ[K] x) = δ a ⊗ₜ[K] x + a ⊗ₜ[K] A x) ∧
      Monodromy.solutions T N i (periodStep l Λ f) S ∧
      (FiniteDimensional k S ↔ inequalities v ψ A f) ∧
      ∀ _ : FiniteDimensional k S, ∀ h : preserved ψ (⊤ : Submodule K V),
        (hodge f ⊤ = newton v ψ ⊤ h ↔ finrank k S = finrank K V) ∧
        (finrank k S = finrank K V → Function.Bijective (beta S))

end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization

end


noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 790000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]

theorem tensor_compare {W : Type u} [AddCommGroup W]
    {T N : (R ⊗[K] V) → W}
    (ht : ∀ x y, T (x+y) = T x + T y) (hn : ∀ x y, N (x+y) = N x + N y)
    (he : ∀ a x, T (a ⊗ₜ[K] x) = N (a ⊗ₜ[K] x)) : T = N := by
  funext x
  induction x using TensorProduct.induction_on with
  | zero => simpa only [zero_tmul] using he 0 0
  | tmul a x => exact he _ _
  | add x y hx hy => rw [ht,hn,hx,hy]

variable [Algebra k K]

theorem finite_test {p : ℕ} {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {i : R →ₐ[K] D} {l : L →ₐ[K] D} {Λ : ℤ → Set D} {σ : K ≃ₐ[k] K} {v : K → ℚ}
    (h : test p δ φ i l Λ σ v) : Monodromy.finiteSolutionTest p δ φ i l Λ σ v := by
  intro V _ _ _ hV ψ A f hi ha hs hc hn hf hu hl T ht he N hN heN S hS hfin
  obtain ⟨U,M,B,hU,hU',hM,hM',hb,hb',hd⟩ := h V hV ψ A f hi ha hs hc hn hf hu hl
  obtain rfl := tensor_compare ht hU fun a x => (he a x).trans (hU' a x).symm
  obtain rfl := tensor_compare hN hM fun a x => (heN a x).trans (hM' a x).symm
  have heq : S = B := Submodule.ext fun x => (hS x).trans (hb x).symm
  subst B
  exact ⟨hb'.mp hfin,fun ht' => (hd hfin ht').1⟩

end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization

end


noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 790000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]

def constant (K : Type u) [Field K] (R : Type u) [CommRing R] [Algebra K R] :
    R →ₐ[K] R[X] :=
  { Polynomial.C with
    commutes' := fun _ => rfl }

def value (K : Type u) [Field K] (R : Type u) [CommRing R] [Algebra K R] :
    R[X] →ₐ[K] R :=
  { Polynomial.evalRingHom 0 with
    commutes' := by
      intro a
      change Polynomial.eval 0 (Polynomial.C (algebraMap K R a)) = _
      rw [eval_C] }

theorem split_derivative [NoZeroSMulDivisors ℕ R] :
    ∃ u : R[X] →ₗ[K] R[X],
      ∀ a, u (-(derivative a)) = a - Polynomial.C (value K R a) := by
  let d : R[X] →ₗ[K] R[X] := -Monodromy.derivation K R
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective d.rangeRestrict
    d.range_rangeRestrict
  obtain ⟨l,hl⟩ := s.exists_extend
  let j := LinearMap.id - (constant K R).toLinearMap.comp (value K R).toLinearMap
  refine ⟨j.comp l,?_⟩
  intro a
  have hh : l (d a) = s (d.rangeRestrict a) :=
    DFunLike.congr_fun hl (d.rangeRestrict a)
  have hd : d (l (d a)) = d a := by
    rw [hh]
    exact congrArg Subtype.val (DFunLike.congr_fun hs (d.rangeRestrict a))
  have h0 : derivative (a - l (d a)) = 0 := by
    have ht : d (a - l (d a)) = 0 := by rw [map_sub,hd,sub_self]
    exact neg_eq_zero.mp ht
  have hj : j (a - l (d a)) = 0 := by
    change (a - l (d a)) - Polynomial.C (Polynomial.eval 0 (a - l (d a))) = 0
    rw [← coeff_zero_eq_eval_zero]
    exact sub_eq_zero.mpr (eq_C_of_derivative_eq_zero h0)
  rw [map_sub,sub_eq_zero] at hj
  exact hj.symm

end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization

end


noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 790000
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]

def up : (R ⊗[K] V) →ₗ[K] (R[X] ⊗[K] V) :=
  TensorProduct.map (constant K R).toLinearMap LinearMap.id

def down : (R[X] ⊗[K] V) →ₗ[K] (R ⊗[K] V) :=
  TensorProduct.map (value K R).toLinearMap LinearMap.id

theorem up_pure (a : R) (x : V) : up (a ⊗ₜ[K] x) = Polynomial.C a ⊗ₜ[K] x := by
  unfold up
  rw [TensorProduct.map_tmul]
  rfl

theorem down_pure (a : R[X]) (x : V) :
    down (a ⊗ₜ[K] x) = Polynomial.eval 0 a ⊗ₜ[K] x := by
  unfold down
  rw [TensorProduct.map_tmul]
  rfl

theorem retract (x : R ⊗[K] V) : down (up x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | tmul a x => rw [up_pure,down_pure,eval_C]
  | add a b ha hb => rw [map_add,map_add,ha,hb]

theorem up_injective : Function.Injective (up (R:=R) (V:=V) (K:=K)) :=
  Function.LeftInverse.injective retract

theorem killed [NoZeroSMulDivisors ℕ R] {N : (R[X] ⊗[K] V) → (R[X] ⊗[K] V)}
    (ha : ∀ x y, N (x+y) = N x + N y)
    (he : ∀ a x, N (a ⊗ₜ[K] x) = (-derivative a) ⊗ₜ[K] x) (x : R[X] ⊗[K] V)
    (hx : N x = 0) : up (down x) = x := by
  obtain ⟨u,hu⟩ := split_derivative (R:=R) (K:=K)
  let U : (R[X] ⊗[K] V) →ₗ[K] (R[X] ⊗[K] V) := TensorProduct.map u LinearMap.id
  have hf : (fun a => U (N a)) = (fun a => a - up (down a)) := by
    apply tensor_compare
    · intro a b
      rw [ha,map_add]
    · intro a b
      rw [map_add,map_add,add_sub_add_comm]
    · intro a v
      simp only [U,he,TensorProduct.map_tmul,hu,LinearMap.id_apply,down_pure,up_pure,sub_tmul]
      rfl
  have h := congrFun hf x
  rw [hx,map_zero] at h
  exact (sub_eq_zero.mp h.symm).symm

end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization

end


noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 790000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]

theorem up_smul (a : R) (x : R ⊗[K] V) : up (a • x) = Polynomial.C a • up x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | tmul b x =>
    rw [smul_tmul',up_pure,up_pure,smul_tmul',smul_eq_mul,smul_eq_mul,map_mul]
  | add a b ha hb => rw [smul_add,map_add,ha,hb,map_add,smul_add]

theorem down_smul (a : R[X]) (x : R[X] ⊗[K] V) :
    down (a • x) = Polynomial.eval 0 a • down x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | tmul b x =>
    rw [smul_tmul',down_pure,down_pure,smul_tmul',smul_eq_mul,smul_eq_mul,eval_mul]
  | add a b ha hb => rw [smul_add,map_add,ha,hb,map_add,smul_add]

def linearUp (k : Type v) [Field k] [Algebra k R] :
    (R ⊗[K] V) →ₗ[k] (R[X] ⊗[K] V) where
  toFun x := up x
  map_add' := map_add _
  map_smul' a x := up_smul (algebraMap k R a) x

theorem monodromy_zero {N : (R[X] ⊗[K] V) → (R[X] ⊗[K] V)}
    (ha : ∀ x y, N (x+y) = N x + N y)
    (he : ∀ a x, N (a ⊗ₜ[K] x) = (-derivative a) ⊗ₜ[K] x)
    (x : R ⊗[K] V) : N (up x) = 0 := by
  have e : (fun a => N (up a)) = (fun _ : R ⊗[K] V => 0) := by
    apply tensor_compare
    · intro a b; rw [map_add,ha]
    · intro a b; rw [add_zero]
    · intro a v; rw [up_pure,he,derivative_C,neg_zero,zero_tmul]
  exact congrFun e x

end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization

end


noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 790000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]

theorem push_up (i : R →ₐ[K] D) (j : R[X] →ₐ[K] D)
    (hj : ∀ a, j (Polynomial.C a) = i a) (x : R ⊗[K] V) :
    push j (up x) = push i x := by
  unfold push
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | tmul a x =>
    rw [up_pure,TensorProduct.map_tmul,TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,hj]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]

theorem act_up {T : (R ⊗[K] V) → (R ⊗[K] V)}
    {U : (R[X] ⊗[K] V) → (R[X] ⊗[K] V)}
    (ht : ∀ x y, T (x+y) = T x + T y) (hu : ∀ x y, U (x+y) = U x + U y)
    (he : ∀ a x, U (Polynomial.C a ⊗ₜ[K] x) = up (T (a ⊗ₜ[K] x))) (x : R ⊗[K] V) :
    U (up x) = up (T x) := by
  have e : (fun x => U (up x)) = fun x => up (T x) := by
    apply tensor_compare
    · intro a b; rw [map_add,hu]
    · intro a b; rw [ht,map_add]
    · intro a b; rw [up_pure,he]
  exact congrFun e x

theorem evaluate_simple {S : Submodule k (R ⊗[K] V)} (r : R) (x : S) :
    beta S (r ⊗ₜ[k] x) = r • x.val := by
  unfold beta
  rw [LinearMap.liftBaseChange_tmul]
  rfl

end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization

end


noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 790000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]

variable (S : Submodule k (R[X] ⊗[K] V))

def fromConstants : Submodule k (R ⊗[K] V) := S.comap (linearUp k)

def ident (h : ∀ x ∈ S, up (down x) = x) : fromConstants S ≃ₗ[k] S where
  toFun x := ⟨up x.val,x.property⟩
  invFun y := ⟨down y.val,by
    show up (down y.val) ∈ S
    rw [h _ y.property]
    exact y.property⟩
  left_inv x := Subtype.ext (retract x.val)
  right_inv y := Subtype.ext (h _ y.property)
  map_add' x y := Subtype.ext (map_add up x.val y.val)
  map_smul' a x := Subtype.ext (up_smul (algebraMap k R a) x.val)

theorem equations {i : R →ₐ[K] D} {j : R[X] →ₐ[K] D}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}
    {U N : (R[X] ⊗[K] V) → (R[X] ⊗[K] V)}
    {P : ℤ → Set (D ⊗[K] V)}
    (hi : ∀ a, j (Polynomial.C a) = i a)
    (hs : Monodromy.solutions U N j P S)
    (he : ∀ x, U (up x) = up (T x)) (hn : ∀ x : R ⊗[K] V, N (up x) = 0) :
    realizes T i P (fromConstants S) := by
  intro x
  change up x ∈ S ↔ _
  rw [hs,he,up_injective.eq_iff,hn,push_up i j hi,eq_self_iff_true,true_and]

end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization

end


noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 790000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]

variable {S : Submodule k (R[X] ⊗[K] V)}
    (h : ∀ x ∈ S, up (down x) = x)

def extendCoeff (K : Type v) [Field K] (R : Type u) [CommRing R] [Algebra K R] :
    R →ₐ[K] R[X] :=
  { Polynomial.C with
    commutes' := fun _ => rfl }

def evalZero (K : Type v) [Field K] (R : Type u) [CommRing R] [Algebra K R] :
    R[X] →ₐ[K] R :=
  { Polynomial.evalRingHom 0 with
    commutes' := by
      intro a
      change Polynomial.eval 0 (Polynomial.C (algebraMap K R a)) = _
      rw [eval_C] }


def send : (R ⊗[k] (fromConstants S)) →+ (R[X] ⊗[k] S) :=
  (TensorProduct.map (extendCoeff k R).toLinearMap (ident S h).toLinearMap).toAddMonoidHom

def project : (R[X] ⊗[k] S) →+ (R ⊗[k] (fromConstants S)) :=
  (TensorProduct.map (evalZero k R).toLinearMap (ident S h).symm.toLinearMap).toAddMonoidHom

theorem send_simple (a : R) (x : fromConstants S) :
    send h (a ⊗ₜ[k] x) = Polynomial.C a ⊗ₜ[k] ident S h x :=
  TensorProduct.map_tmul (extendCoeff k R).toLinearMap (ident S h).toLinearMap a x

theorem project_simple (a : R[X]) (x : S) :
    project h (a ⊗ₜ[k] x) = Polynomial.eval 0 a ⊗ₜ[k] (ident S h).symm x :=
  TensorProduct.map_tmul (evalZero k R).toLinearMap (ident S h).symm.toLinearMap a x

theorem project_send (x : R ⊗[k] (fromConstants S)) : project h (send h x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | tmul a x => rw [send_simple,project_simple,eval_C,LinearEquiv.symm_apply_apply]
  | add a b ha hb => rw [map_add,map_add,ha,hb]

end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization

end


noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 790000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]

variable {S : Submodule k (R[X] ⊗[K] V)}
    (h : ∀ x ∈ S, up (down x) = x)

theorem square_const (x : R ⊗[k] fromConstants S) :
    beta S (send h x) = up (beta (fromConstants S) x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | tmul a x =>
    rw [send_simple,evaluate_simple,evaluate_simple,up_smul]
    rfl
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

theorem square_value (x : R[X] ⊗[k] S) :
    beta (fromConstants S) (project h x) = down (beta S x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | tmul a x =>
    rw [project_simple,evaluate_simple,evaluate_simple,down_smul]
    rfl
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

include h in
theorem descend (he : Function.Bijective (beta S)) :
    Function.Bijective (beta (fromConstants S)) := by
  constructor
  · intro x y hxy
    have hu := he.injective ((square_const h x).trans
      ((congrArg up hxy).trans (square_const h y).symm))
    rw [← project_send h x,hu,project_send]
  · intro x
    obtain ⟨z,hz⟩ := he.surjective (up x)
    exact ⟨project h z,by rw [square_value,hz,retract]⟩

theorem solution_rank [Nontrivial R] (T : Submodule k (R ⊗[K] V))
    (hT : Function.Bijective (beta T)) : finrank k T = finrank K V := by
  letI : Module.Free k T := Module.Free.of_divisionRing k ↥T
  letI : Module.Free K V := Module.Free.of_divisionRing _ _
  have he := (LinearEquiv.ofBijective (beta T) hT).finrank_eq
  rw [finrank_baseChange,finrank_baseChange] at he
  exact he

end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization

end


noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 790000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]

variable {S : Submodule k (R[X] ⊗[K] V)}
    (h : ∀ x ∈ S, up (down x) = x)

theorem empty_case [FiniteDimensional K V] (h0 : finrank K V = 0)
    {v : K → ℚ} (hv : v 1 = 0) (ψ : V → V) (f : ℤ → Submodule L (L ⊗[K] V))
    (T : (R ⊗[K] V) → (R ⊗[K] V)) (i : R →ₐ[K] D) (l : L →ₐ[K] D)
    (Λ : ℤ → Set D) : numerical v ψ f ⊤ ↔ comparisonIso k T i l Λ f := by
  haveI : Subsingleton V := finrank_zero_iff.mp h0
  constructor
  · intro _
    let S : Submodule k (R ⊗[K] V) := ⊤
    have ht : Subsingleton (R ⊗[K] V) := inferInstance
    haveI : Subsingleton S := inferInstance
    refine ⟨S,?_,fun _ _ _ => Subsingleton.elim _ _,fun y => ⟨0,Subsingleton.elim _ _⟩⟩
    intro x
    refine ⟨fun _ => ⟨Subsingleton.elim _ _,?_⟩,fun _ => Submodule.mem_top⟩
    rw [Subsingleton.elim (push i x) 0]
    exact Submodule.zero_mem _
  · intro _
    have hh : ∀ A : Submodule K V, ∀ h : preserved ψ A, hodge f A = newton v ψ A h := by
      intro A
      rw [Subsingleton.elim A ⊥]
      intro h
      rw [Monodromy.hodge_zero,Monodromy.newton_zero hv]
    have hp : preserved ψ (⊤ : Submodule K V) := fun _ _ => Submodule.mem_top
    exact ⟨hp,hh _ hp,fun B _ h => (hh B h).le⟩

end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization

end


noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 790000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]

variable {S : Submodule k (R[X] ⊗[K] V)}
    (h : ∀ x ∈ S, up (down x) = x)

include h in
theorem transfer [Nontrivial R] [FiniteDimensional K V]
    {v : K → ℚ} {ψ : V → V} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : (R ⊗[K] V) → (R ⊗[K] V)} {i : R →ₐ[K] D} {l : L →ₐ[K] D} {Λ : ℤ → Set D}
    (hr : realizes T i (periodStep l Λ f) (fromConstants S))
    (hf : FiniteDimensional k S ↔ inequalities v ψ 0 f)
    (hd : ∀ _ : FiniteDimensional k S, ∀ hp : preserved ψ (⊤ : Submodule K V),
        (hodge f ⊤ = newton v ψ ⊤ hp ↔ finrank k S = finrank K V) ∧
        (finrank k S = finrank K V → Function.Bijective (beta S))) :
    numerical v ψ f ⊤ ↔ comparisonIso k T i l Λ f := by
  constructor
  · rintro ⟨hp,he,hi⟩
    have hdim := hf.mpr (fun U hu _ => hi U le_top hu)
    exact ⟨_,hr,descend h ((hd hdim hp).2 ((hd hdim hp).1.mp he))⟩
  · rintro ⟨X,hX,hb⟩
    have he : X = fromConstants S := Submodule.ext fun x => (hX x).trans (hr x).symm
    subst X
    haveI := finite_solutions _ hb
    have hdim : FiniteDimensional k S := Module.Finite.equiv (ident S h)
    have hp : preserved ψ (⊤ : Submodule K V) := fun _ _ => Submodule.mem_top
    have nr : finrank k S = finrank K V :=
      (ident S h).finrank_eq.symm.trans (solution_rank _ hb)
    refine ⟨hp,(hd hdim hp).1.mpr nr,?_⟩
    intro U _ hu
    exact hf.mp hdim U hu (fun x _ => by simp)

end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization

end


noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 790000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]

/-- The crystalline criterion follows by taking zero monodromy in the
semistable statement on the very same polynomial period ring. -/
theorem crystalline [Algebra k K] [FiniteDimensional k K] [CharZero k]
    [Nontrivial R] [NoZeroSMulDivisors ℕ R]
    {p : ℕ} (hp : 2 ≤ p)
    {φ : R →ₐ[k] R} {Φ : R[X] →ₐ[k] R[X]} {i : R →ₐ[K] D} {j : R[X] →ₐ[K] D}
    {l : L →ₐ[K] D} {Λ : ℤ → Set D} {σ : K ≃ₐ[k] K} {v : K → ℚ}
    (hv : v 1 = 0) (hi : ∀ a, j (Polynomial.C a) = i a)
    (hφ : ∀ a, Φ (Polynomial.C a) = Polynomial.C (φ a))
    (h : test p (-Monodromy.derivation k R) Φ j l Λ σ v) :
    criterionByComparison φ i l Λ σ v := by
  intro V _ _ _ ψ f hin hadd hmul hf hu hl T ht he
  rcases Nat.eq_zero_or_pos (finrank K V) with h0|hpos
  · exact empty_case h0 hv ψ f T i l Λ
  have h0 : ψ 0 = 0 := by
    simpa only [zero_smul,map_zero] using hmul 0 0
  have hr : ∀ x, (0 : V →ₗ[K] V) (ψ x) = (p:K) • ψ ((0 : V →ₗ[K] V) x) := by
    intro x
    simp [h0]
  obtain ⟨hb,hn⟩ := Monodromy.bijective_and_nilpotent hp σ ψ 0 hin hadd hmul hr
  obtain ⟨U,N,S,hU,hU',hN,hN',hs,hfin,hd⟩ := h V hpos ψ 0 f hb hadd hmul hr hn hf hu hl
  have hder : ∀ a x, N (a ⊗ₜ[K] x) = (-derivative a) ⊗ₜ[K] x := by
    intro a x
    rw [hN',LinearMap.zero_apply,tmul_zero,add_zero,LinearMap.neg_apply,Monodromy.derivation_at]
  have hc : ∀ a x, U (Polynomial.C a ⊗ₜ[K] x) = up (T (a ⊗ₜ[K] x)) := by
    intro a x
    rw [hU',hφ,he,up_pure]
  have hfix : ∀ x ∈ S, up (down x) = x :=
    fun x hx => killed hN hder x ((hs x).mp hx).2.1
  exact transfer hfix
    (equations S hi hs (act_up ht hU hc) (monodromy_zero hN hder)) hfin hd

end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization

end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open IntermediateField
open scoped Classical
universe u v w
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 460000
variable {p : ℕ} [Fact p.Prime] {B : Model p}
    {D : Logarithm B} {L : IntermediateField ℚ_[p] (A p)}
namespace Logarithm.Change

open SinglePlace.Induction
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
    (d : Position v) (hB : Laws B) (h : FixedLaws D)


open Kummer CharacterPair.IntegralStalk
variable (T : CrystallineRings) (hT : T.BaseLaws) (h₀ : Valid T.cris)

open SinglePlace.OrdinaryGrading AtCoefficient.PrimitiveDescent


open BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Trivialization
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open scoped TensorProduct
namespace Shared
attribute [local instance] PeriodField.fieldBase
variable (P : PeriodField.{u} D) (W : P.Parameter)
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 850000
open FilteredTest Polynomial

/-- The embedding of the semistable polynomial ring over the very same
unramified subfield as the crystalline comparison. -/
def overPolynomial :
    letI := overConstants d hB P
    letI := ((localPeriods hB d).j.comp
      (AlgEquiv.refl : (localPeriods hB d).F ≃ₐ[ℚ_[p]] _).toAlgHom).toRingHom.toAlgebra
    Polynomial (localPeriods hB d).R →ₐ[(localPeriods hB d).F] P.Y :=
  letI := overConstants d hB P
  letI := ((localPeriods hB d).j.comp
    (AlgEquiv.refl : (localPeriods hB d).F ≃ₐ[ℚ_[p]] _).toAlgHom).toRingHom.toAlgebra
  { __ := P.j
    commutes' := fun _ => rfl }

theorem restrict_frobenius (D : Logarithm B) (a : ULift.{u} B.R) :
    copyOp (frobenius D) (Polynomial.C a) = Polynomial.C (onPeriodRing D a) := by
  apply (down B).injective
  obtain ⟨a⟩ := a
  rw [down_copy,down_C,frobenius_C]
  exact (down_C _).symm

def positiveSemistable (ha : agrees P) : Prop :=
  letI : IsDomain (PlaceRing.O v.v) := (SinglePlace.OrdinaryGrading.integral v).domain
  letI : Field (localField v) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral v).domain
  letI := structureMap v
  letI := overConstants d hB P
  letI := (completionOver d hB).toRingHom.toAlgebra
  letI := ((localPeriods hB d).j.comp
    (AlgEquiv.refl : (localPeriods hB d).F ≃ₐ[ℚ_[p]] _).toAlgHom).toRingHom.toAlgebra
  FilteredTest.test p (-Monodromy.derivation ℚ_[p] (localPeriods hB d).R)
    (copyOp (frobenius D)) (overPolynomial d hB P) (overLocal d hB P ha)
    (step P W) (constantOperator d hB h) (degree p)

end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational

end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open IntermediateField
open scoped Classical
universe u v w
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 460000
variable {p : ℕ} [Fact p.Prime] {B : Model p}
    {D : Logarithm B} {L : IntermediateField ℚ_[p] (A p)}
namespace Logarithm.Change

open SinglePlace.Induction
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
    (d : Position v) (hB : Laws B) (h : FixedLaws D)


open Kummer CharacterPair.IntegralStalk
variable (T : CrystallineRings) (hT : T.BaseLaws) (h₀ : Valid T.cris)

open SinglePlace.OrdinaryGrading AtCoefficient.PrimitiveDescent


open BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Trivialization
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open scoped TensorProduct
namespace Shared
attribute [local instance] PeriodField.fieldBase
variable (P : PeriodField.{u} D) (W : P.Parameter)
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 850000
open FilteredTest Polynomial

theorem positiveSemistable.crystals (ha : agrees P)
    (H : positiveSemistable d hB h P W ha) : crystalIso d hB h P W ha := by
  letI : IsDomain (PlaceRing.O v.v) := (SinglePlace.OrdinaryGrading.integral v).domain
  letI : Field (localField v) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral v).domain
  letI := structureMap v
  letI := overConstants d hB P
  letI := (completionOver d hB).toRingHom.toAlgebra
  letI := ((localPeriods hB d).j.comp
    (AlgEquiv.refl : (localPeriods hB d).F ≃ₐ[ℚ_[p]] _).toAlgHom).toRingHom.toAlgebra
  letI : FiniteDimensional ℚ_[p] (localPeriods hB d).F := (localPeriods hB d).finite
  have hv : degree p (1 : (localPeriods hB d).F) = 0 := by
    have he := degree_mul p (1:(localPeriods hB d).F) 1 one_ne_zero one_ne_zero
    rw [one_mul] at he
    exact (add_eq_left.mp he.symm)
  letI : NoZeroSMulDivisors ℕ (localPeriods hB d).R := by
    constructor
    intro n a hn
    by_cases h0 : n = 0
    · exact Or.inl h0
    have hu : IsUnit (n : (localPeriods hB d).R) := by
      rw [← map_natCast (algebraMap ℚ_[p] (localPeriods hB d).R)]
      exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr h0)).map _
    rw [nsmul_eq_mul] at hn
    exact Or.inr (hu.mul_left_cancel (hn.trans (mul_zero _).symm))
  exact FilteredTest.crystalline (R:=(localPeriods hB d).R) (i:=overPeriod d hB P)
    (φ:=onPeriodRing D) (Fact.out : p.Prime).two_le hv
    (fun _ => rfl) (restrict_frobenius D) H

end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational

end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace Ground
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B}
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral.Unprojected
attribute [local instance] LogField.base DeRham.valuation DeRham.complete DeRham.fractions
attribute [local instance] cpBase
variable {t : B.Rˣ}
open Shared LocalModel.ScalarPeriods.FieldData SinglePlace.Induction

variable (T : Rings.{u})


def Rings.atCompletions (m : Shared.Matches T.family) (H : T.base.rings.BaseLaws)
    (h : Valid T.base.rings.cris) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K] (v : PointAt K p),
    Shared.positiveSemistable (position v) (h p) (H.all.stable p)
      (T.family.field p) (T.family.order p) (m.unramified p)

theorem Rings.atCompletions.crystals {T : Rings.{u}} {m : Shared.Matches T.family}
    {H : T.base.rings.BaseLaws} {h : Valid T.base.rings.cris}
    (h₁ : T.atCompletions m H h) : T.crystals m H h := by
  intro p hp K _ _ v
  exact Shared.positiveSemistable.crystals (position v) (h p) (H.all.stable p)
    (T.family.field p) (T.family.order p) (m.unramified p) (h₁ v)

end Ground
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change

end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
open Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open scoped TensorProduct
open Periods.Weil.Splitting.Spectral.CharacterPeriods


namespace Logarithm
open Polynomial
variable {B : Model p} (D : Logarithm B) {F : Type u} [Field F] [Algebra ℚ_[p] F]

open Filter Topology BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Constants
open scoped Polynomial

open BUFM.Periods.Weil
namespace Change
open OverUnramified

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {D} {n : ℕ}
open BUFM.Periods.LocalComparison.Descent
set_option maxHeartbeats 1250000


open SinglePlace.Hodge.TateFixed
open BUFM.PositiveBG.Crystalline.ScalarExtension
open Periods.Weil.Splitting.Spectral


open Description
variable [TopologicalSpace F] {E : IntermediateField ℚ_[p] F}


variable {α : F ≃ₐ[ℚ_[p]] A p} [FiniteDimensional ℚ_[p] E] [IsGalois ℚ_[p] E]
namespace LocalModel
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 690000

open BUFM.Periods.Weil.Splitting.Coefficient
open BUFM.Periods.Weil.Splitting.Spectral.BeforeProjection
open BUFM.Periods.Weil.RationalDescent.InvariantBasis
open BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.PositiveBG.SinglePlace.Hodge
variable {K₀ : IntermediateField ℚ_[p] E} [Normal ℚ_[p] K₀]

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open BUFM.Periods.Weil.RationalDescent.Trivialization.Symbols
open BUFM.Periods.Weil.Splitting.Spectral.BeforeProjection
set_option maxHeartbeats 13000000
set_option synthInstance.maxHeartbeats 830000

namespace ScalarPeriods
variable (P : ScalarPeriods.{u} D)

namespace FieldData
variable {P} {q : ℕ} (J : FieldData P α E q)

open BUFM.Periods.Weil.RationalDescent
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1300000

variable (V : ValuationData P)


open InvariantBasis.Homogeneous
def semistableTest (J : FieldData P α E q) (V : ValuationData P) : Prop :=
  letI := J.over
  letI := (Polynomial.C.comp J.j.toRingHom).toAlgebra
  FilteredTest.test p (-Monodromy.derivation ℚ_[p] (ULift.{u} B.R))
    (copyOp (frobenius D)) J.periodMap J.algebraicMap V.filtration J.σ
    (fun x ↦ ((Algebra.norm ℚ_[p] x).valuation : ℚ) / (finrank ℚ_[p] J.K₀ : ℚ))



omit [TopologicalSpace F] [IsGalois ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥E] in
theorem semistableTest.test (h : J.semistableTest V) : J.colmezFontaine V := by
  letI := J.over
  letI := (Polynomial.C.comp J.j.toRingHom).toAlgebra
  exact FilteredTest.finite_test h
end FieldData
end ScalarPeriods
end LocalModel
end Change
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational

end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}

open Coefficient
variable {V : Curves.Valuation.{u} p} [CharZero V.D]
    {γ : Coefficient.Comparison V.D} [LinearOrder ι]
    {π : (Y.classes K' n).Rep}

variable {r s : GK K' →* Matrix (Fin n) (Fin n) (Closure V.D)}

variable {D : Comparison K' (Closure V.D) L p} {σ : GK K' →* GK K'}
    {ε : GK K' →* (Closure V.D)ˣ} {c : (K' →ₐ[ℚ] ℂ) → Fin n → ℤ}

open CMNorm
open DeRhamPlaces SinglePlace FiniteUnits ArtinCoordinates
open Comparison SinglePlace.OrdinaryGrading CyclicTower
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 680000
namespace SplitComparison

open scoped Classical
namespace AtPrime
variable {z : Frobenius K} {y : ↥(aboveEll K' p)}
    {e₀ : Primes.below z.v = p} {p₀ : ℕ}

open DirectArtin
variable {P₁ : DirectArtin.Family.{u}}
open Crystalline OrdinaryGrading
variable {B : Crystalline.RationalTheory.{u}}
open SinglePlace.Hodge.TateFixed.Inertial

open PeriodEquation
variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

variable {ρ : group z →* Matrix (Fin n) (Fin n) (Closure V.D)}
variable {t : decomp z.w →* Matrix (Fin n) (Fin n) (Closure V.D)}
open Hodge.TateFixed DirectArtin.AlgebraicUnits

open Filter Topology

open Weil.Splitting.Spectral

open Rational.AtLabel Rational.Logarithm

open Rational.OverUnramified

open Rational.RationalLT
set_option maxHeartbeats 3700000

open BUFM.PositiveBG.Published


open Hodge.TateFixed


open Rational.Logarithm.Change


open LocalModel.ScalarPeriods.FieldData

open Rational.OverUnramified.Constants


def criterionAtLabel (Φ : Rational.PeriodRings)
    (P : LocalModel.ScalarPeriods.{u} (Φ.log p)) (W : P.ValuationData)
    (γ : Coefficient.Comparison V.D) : Prop :=
  letI := Valued.mk' γ.A.valuation
  letI := fieldStructure V

  ∀ (α : Closure V.D ≃ₐ[ℚ_[p]] Hodge.TateFixed.A p)
    (E : IntermediateField ℚ_[p] (Closure V.D)),
    ∀ [FiniteDimensional ℚ_[p] E] [IsGalois ℚ_[p] E],
      (LocalModel.ScalarPeriods.FieldData.absoluteConstants P α E).semistableTest W


theorem criterionAtLabel.test (Φ : Rational.PeriodRings)
    (P : LocalModel.ScalarPeriods.{u} (Φ.log p)) (W : P.ValuationData)
    (γ : Coefficient.Comparison V.D) (h : criterionAtLabel Φ P W γ) :
    solutionTestAt Φ P W γ := by
  letI := Valued.mk' γ.A.valuation
  letI := fieldStructure V
  intro α E _ _
  exact semistableTest.test _ _ (h α E)
end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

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



/-- Two families of local fields occur. In both families the positive-rank
test uses the same period rings and the negative polynomial derivative. -/
structure SemistableComparisons (T : Ground.Rings.{u}) : Prop where
  places : ∀ (H : T.base.rings.BaseLaws) (h : Rational.Valid T.base.rings.cris)
    (m : Shared.Matches T.family), T.atCompletions m H h
  labels : ∀ (p : ℕ) [Fact p.Prime] (hs : senRational) (hf : completedFixed p),
    let Y := (T.family.order p).asPeriods hs hf
    let V₀ := (T.family.order p).asValuation hs hf
    ∀ {V : Curves.Valuation.{u} p} [CharZero V.D] (γ : Coefficient.Comparison V.D),
      criterionAtLabel T.family.base.rings.periods Y V₀ γ

structure PeriodComparisons (T : Ground.Rings.{u}) : Prop where
  solutions : SemistableComparisons T
  ratios : ∀ (p : ℕ) [Fact p.Prime], (T.atPrime p).algebraicRatios
  lubinTate : ∀ (p : ℕ) [Fact p.Prime] (hs : senRational) (hf : completedFixed p),
    let Y := (T.family.order p).asPeriods hs hf
    let V₀ := (T.family.order p).asValuation hs hf
    separatePeriod T.family.base.rings.periods Y V₀

theorem PeriodComparisons.comparison {T : Ground.Rings.{u}} (H : PeriodComparisons T) :
    ComparisonTests T := by
  refine ⟨H.ratios,?_⟩
  intro p hp hs hf
  refine ⟨?_,H.lubinTate p hs hf⟩
  intro V _ γ
  exact criterionAtLabel.test _ _ _ γ (H.solutions.labels p hs hf γ)
end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover


open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint


open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}


open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil


open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
def OddSheaves (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) 
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ s₀ : AllPoints.{u},
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddCovariantData F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) s₀ Q hr hn d hz e


theorem OddSheaves.crystals {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddSheaves T H) : OddCrystals T := by
  intro H₀ h₀ m hs i
  exact ⟨Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m),X H₀ h₀ m hs i⟩

end CharacterPair
end BUFM.PositiveBG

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
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ (Tilt.full P hs hf (Tilt.Division.recover hx)).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.PeriodComparisons (Tilt.full P hs hf (Tilt.Division.recover hx)))
    (hL : W.core.withPrimeTests)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment W.core.packets.spectrum ∧
      LocalWD.Polar.ReferenceAttachmentsWithSeparateMaps (Tilt.base P.F).rings.periods W.core.packets.spectrum)

variable (A : ∀ h : Rational.Valid (Tilt.base P.F).rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} (Tilt.base P.F).rings.cris h) W.core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddSheaves (Tilt.full P hs hf (Tilt.Division.recover hx)) hP.solutions)
    (c' : Published.OrbitByPlaces W.core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness W.core.packets.spectrum)
    (e : ∀ h : Rational.Valid (Tilt.base P.F).rings.cris,
      RealCohomology.IntegralPencil.EvenRationalFibre
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} (Tilt.base P.F).rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_one_filtered_criterion : Boston.Inertial.{u,u} :=
  torsion_from_the_first_order_comparison W E₁ L T U iC m₁ B P hs hf hx hΦ hP.comparison hL hr
    A S T₀ ⟨g.1, g.2.crystals⟩ c' a₀ r e M

theorem away_from_one_filtered_criterion : Boston.FiniteImage.{u,u} :=
  away_from_the_first_order_comparison W E₁ L T U iC m₁ B P hs hf hx hΦ hP.comparison hL hr
    A S T₀ ⟨g.1, g.2.crystals⟩ c' a₀ r e M

theorem statements_from_one_filtered_criterion : Boston.FullResults.{u} :=
  statements_from_the_first_order_comparison W E₁ L T U iC m₁ B P hs hf hx hΦ hP.comparison hL hr
    A S T₀ ⟨g.1, g.2.crystals⟩ c' a₀ r e M

theorem witt_from_one_filtered_criterion : Deformation.FullWittCorollary.{u} :=
  witt_from_the_first_order_comparison W E₁ L T U iC m₁ B P hs hf hx hΦ hP.comparison hL hr
    A S T₀ ⟨g.1, g.2.crystals⟩ c' a₀ r e M

end BUFM.PositiveBG

end


end
