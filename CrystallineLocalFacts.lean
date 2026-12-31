import PeriodMotion
import ArithmeticPeriodMatrix
import CoreBatch19183

/-! # Crystalline periods at a number-field prime and exclusion of the cyclotomic quotient by purity -/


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


namespace Ordinary
open BUFM.PositiveBG.Signed.LocalBound

def canonical (p : ℕ) [Fact p.Prime] : Fontaine.Frobenius p :=
  ⟨(constructed p).φ,(constructed p).witt,(constructed p).integral,Fundamental.proved p⟩

theorem commute (g : G p) (x : Bcris p) :
    (constructed p).φ (actB g x) = actB g ((constructed p).φ x) :=
  (LT.commuteB (canonical p) g x).symm

theorem fix_iterate {R : Type v} [CommRing R] [Algebra ℚ_[p] R] {φ : R →ₐ[ℚ_[p]] R}
    (m : ℕ) (x : R) (h : φ x = x) : (φ^m) x = x := by
  induction m with
  | zero => rw [pow_zero,AlgHom.one_apply]
  | succ n ih => rw [pow_succ,AlgHom.mul_apply,h,ih]

variable {H : Type u} [Group H] [TopologicalSpace H] [CompactSpace H]
variable {F : Type v} [Field F] [Algebra ℚ_[p] F]

theorem period_facts {δ : H →* G p} (hδ : Continuous δ)
    {κ : F →ₐ[ℚ_[p]] FieldOfPeriods p} (hi : ∀ a, κ a ∈ Odr p)
    (hk : ∀ g a, transport (δ g) (κ a) = κ a) {m : ℕ}
    (hp : ∀ x : Bcris p, (∀ g, actB (δ g) x = x) → ((constructed p).φ^m) x = x) :
    PeriodFacts (incl p) (Odr p) (constructed p).φ ((constructed p).φ^m)
      (fun g ↦ actB (δ g)) (fun g ↦ transport (δ g)) κ where
  act g h x := by rw [map_mul]; exact actB_mul _ _ _
  commute g := commute _
  compare g := actB_val _
  stable g := actD_preserves _
  scalar := positive_scalars p
  constants := φ_constants
  continuous hr x f hf := Jets.continuous_defect hδ hr x f hf
  onto := φ_onto
  dense := dense
  field := hi
  fixed := hk
  power := fix_iterate m
  periodic := hp

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end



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


namespace Ordinary
open BUFM.PositiveBG.Signed.LocalBound

theorem base_scalar (a : ℚ_[p]) :
    ident p ((datum p).rationalBase (scalars p) a) = algebraMap ℚ_[p] (FieldOfPeriods p) a := rfl

abbrev dr (p : ℕ) [Fact p.Prime] : Subalgebra ℚ_[p] (FieldOfPeriods p) :=
  IntegralDatum.positive (ident p) (scalars p) base_scalar

abbrev residueMap (p : ℕ) [Fact p.Prime] :
    dr p →ₐ[ℚ_[p]] (standardCp p).C :=
  IntegralDatum.evaluation (ident p) (scalars p) base_scalar reduction_scalar

attribute [local instance] IntegralDatum.dvr_positive IntegralDatum.complete_positive

theorem algebraic_section (p : ℕ) [Fact p.Prime] :
    ∃! u : A p →ₐ[ℚ_[p]] dr p, ∀ a, residueMap p (u a) = residueEmbedding p a :=
  AlgebraicSection.lift_complete (dr p) (residueMap p)
    (IntegralDatum.evaluation_onto (ident p) (scalars p) base_scalar reduction_scalar)
    (residueEmbedding p)

def algebraic_inclusion (p : ℕ) [Fact p.Prime] : A p →ₐ[ℚ_[p]] FieldOfPeriods p :=
  (dr p).val.comp (algebraic_section p).exists.choose

theorem algebraic_integral (a : A p) : algebraic_inclusion p a ∈ Odr p :=
  ((algebraic_section p).exists.choose a).property

theorem algebraic_action (g : G p) (a : A p) :
    transport g (algebraic_inclusion p a) = algebraic_inclusion p (g a) := by
  refine AlgebraicSection.equivariant (dr p) (residueMap p) (residueEmbedding p)
    (algebraic_section p).exists.choose (algebraic_section p).exists.choose_spec
    (transport g) g.toAlgHom (auto (standardCp p) g) ?_ (on_base (standardCp p) g) a
  intro x
  obtain ⟨y,hy,h⟩ := IntegralDatum.on_positive (ident p) (scalars p) base_scalar
    reduction_scalar (operations p) fixed_integer g x
  exact ⟨y,hy.trans (IntegralDatum.on_carried (ident p) (scalars p) base_scalar
    (operations p) fixed_integer g x.val),h⟩

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end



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


namespace Ordinary
open BUFM.PositiveBG.Signed.LocalBound

/-- A linear endomorphism preserving a finite subextension has finite order there. -/
theorem period_on_field {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    [FiniteDimensional K L] {R : Type w} [CommRing R] [Nontrivial R] [Algebra K R]
    (j : L →ₐ[K] R) (φ : R →ₐ[K] R) (h : ∀ x, φ (j x) ∈ j.range) :
    ∃ m : ℕ, 0 < m ∧ ∀ a, (φ^m) (j a) = j a := by
  let e := AlgEquiv.ofInjective j j.injective
  let s : L →ₐ[K] j.range := (φ.comp j).codRestrict j.range h
  let f : L →ₐ[K] L := e.symm.toAlgHom.comp s
  let σ := AlgEquiv.ofBijective f f.bijective
  have eσ (a : L) : j (σ a) = φ (j a) := by
    change (e (e.symm (s a))).val = _
    rw [e.apply_symm_apply]
    rfl
  have expand (n : ℕ) (a : L) : (φ^n) (j a) = j ((σ^n) a) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih => rw [pow_succ',pow_succ',AlgHom.mul_apply,ih,AlgEquiv.mul_apply,eσ]
  refine ⟨orderOf σ,orderOf_pos σ,fun a ↦ ?_⟩
  rw [expand,pow_orderOf_eq_one]
  rfl

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end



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


namespace Ordinary
open BUFM.PositiveBG.Signed.LocalBound

abbrev period_model (M : Frobenii) (p : ℕ) [Fact p.Prime] : Model p :=
  (Tilt.base (family M)).rings.cris p

/-- A common positive Frobenius iterate fixes all the local invariants. -/
theorem fixed_iterate {M : Frobenii} (h : Rational.Laws (period_model M p))
    (L : IntermediateField ℚ_[p] (A p)) (hL : FiniteDimensional ℚ_[p] L) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : Bcris p,
      (∀ s : G p, (∀ a : L, s a.val = a.val) → actB s x = x) →
      ((constructed p).φ^m) x = x := by
  let j : unramified L →ₐ[ℚ_[p]] Bcris p :=
    (period_model M p).j.comp (intoUnramified L)
  have test (x : Bcris p) :
      (∀ s : G p, (∀ a : L, s a.val = a.val) → actB s x = x) ↔ ∃ a, j a = x :=
    h.fixed L hL x
  letI := finite_unramified L hL
  have stable (x) : (constructed p).φ (j x) ∈ j.range := by
    apply (test _).mp
    intro s hs
    rw [← commute, (test _).mpr ⟨x,rfl⟩ s hs]
  obtain ⟨m,hm,he⟩ := period_on_field j (constructed p).φ stable
  refine ⟨m,hm,fun x hx ↦ ?_⟩
  obtain ⟨a,rfl⟩ := (test _).mp hx
  exact he a

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end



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


namespace Ordinary
open BUFM.PositiveBG.Signed.LocalBound

open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
attribute [local instance] structureMap
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
  (d : Position v) {M : Frobenii}

abbrev completed : localField v →ₐ[ℚ_[p]] A p :=
  d.i.F.val.comp ((copy ℚ_[p] d.i.F).toAlgHom.comp (identifyLocal d).toAlgHom)

def extension_map : localField v →ₐ[ℚ_[p]] FieldOfPeriods p :=
  (algebraic_inclusion p).comp (completed d)

theorem extension_fixed (g : decomp v.w) (x : localField v) :
    transport (d.lift g) (extension_map d x) = extension_map d x := by
  change transport _ (algebraic_inclusion p (completed d x)) = _
  rw [algebraic_action,show d.lift g (completed d x) = completed d x from
    d.fixed g ((identifyLocal d x).down)]
  rfl

theorem local_facts (h : Rational.Laws (period_model M p)) :
    ∃ m : ℕ, 0 < m ∧ ∀ f : ℕ, m ∣ f →
      PeriodFacts (incl p) (Odr p) (constructed p).φ ((constructed p).φ^f)
        (fun g ↦ actB (d.lift g)) (fun g ↦ transport (d.lift g)) (extension_map d) := by
  letI := compact_decomp v.w
  obtain ⟨m,hm,he⟩ := fixed_iterate h d.i.F d.i.finite
  refine ⟨m,hm,fun _ hf ↦ ?_⟩
  obtain ⟨a,rfl⟩ := hf
  refine period_facts (lift_continuous d) (fun x ↦ algebraic_integral (completed d x))
    (extension_fixed d) ?_
  intro x hx
  rw [pow_mul]
  refine fix_iterate a x (he x ?_)
  intro s hs
  obtain ⟨g,rfl⟩ := d.onto s hs
  exact hx g

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end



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


namespace Ordinary
open BUFM.PositiveBG.Signed.LocalBound

theorem pole_of_weights {R : Type u} [CommRing R] {D : Type v} [Field D]
    (σ : R →+* D) (O : Subring D) (t : Rˣ)
    (ht : σ t.val ∈ O) (hn : ¬IsUnit (⟨σ t.val,ht⟩ : O))
    {a b : Rˣ} (ha : σ a.val ∈ O) (hb : σ (b⁻¹).val ∈ O)
    {i j : ℕ} (h : j < i) :
    σ ((↑((a*t^i)⁻¹):R) * (b*t^j).val) ∉ O := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_lt h
  let x := ((a*t^i)⁻¹) * (b*t^j)
  let y := t^r * a * b⁻¹ * x
  have he : t*y=1 := by
    dsimp [y,x]
    rw [hr,pow_succ,pow_add]
    let k := a * (t^j*t^r*t)
    have regroup (z : Rˣ) :
        t * (t^r * a * b⁻¹ * (z * (b * t^j))) =
          a * (t^j*t^r*t) * z * (b⁻¹*b) := by ac_rfl
    rw [regroup k⁻¹]
    change k * k⁻¹ * (b⁻¹*b) = 1
    rw [mul_inv_cancel,inv_mul_cancel,mul_one]
  intro hmem
  have hy : σ y.val ∈ O := by
    have hx : σ x.val ∈ O := hmem
    unfold y
    rw [Units.val_mul,Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,
      map_mul,map_mul,map_mul,map_pow]
    exact O.mul_mem (O.mul_mem (O.mul_mem (O.pow_mem ht _) ha) hb) hx
  refine hn (isUnit_iff_exists_inv.mpr ⟨⟨_,hy⟩,?_⟩)
  apply Subtype.ext
  change σ t.val * σ y.val = 1
  rw [← map_mul,← Units.val_mul,he,Units.val_one,map_one]

theorem pole (u v : (Bcris p)ˣ)
    (hu : incl p u.val ∈ Odr p) (hv : incl p (v⁻¹).val ∈ Odr p)
    {i j : ℕ} (h : j < i) :
    incl p ((↑((u*tUnit p^i)⁻¹) : Bcris p) * (v*tUnit p^j).val) ∉ Odr p :=
  pole_of_weights (incl p).toRingHom (Odr p) (tUnit p) (tateInt p).property
    (uniformizes p).not_isUnit (a:=u) (b:=v) hu hv h

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end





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


namespace Ordinary
open BUFM.PositiveBG.Signed.LocalBound

section
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {φ : R →ₐ[k] R} {a b : k} {x y : Rˣ}

theorem eigen_iterate {z : R} (e : φ z = algebraMap k R a * z) (m : ℕ) :
    (φ^m) z = algebraMap k R (a^m) * z := by
  induction m with
  | zero => rw [pow_zero,pow_zero,map_one,one_mul,AlgHom.one_apply]
  | succ n ih =>
    rw [pow_succ',AlgHom.mul_apply,ih,map_mul,AlgHom.commutes,e,pow_succ,map_mul,mul_assoc]

theorem eigen_ratio (ha : a ≠ 0) (ex : φ x.val = algebraMap k R a * x.val)
    (ey : φ y.val = algebraMap k R b * y.val) :
    φ (↑(x⁻¹) * y.val) = algebraMap k R (b/a) * (↑(x⁻¹) * y.val) := by
  apply ((x.isUnit.map φ).mul_left_inj).mp
  have cancel : (↑(x⁻¹) : R) * y.val * x.val = y.val := by
    rw [mul_right_comm,Units.inv_mul,one_mul]
  rw [← map_mul,cancel,ey,ex]
  have h : algebraMap k R (b/a) * algebraMap k R a = algebraMap k R b := by
    rw [←map_mul,div_mul_cancel₀ b ha]
  rw [mul_mul_mul_comm (algebraMap k R (b/a)) _ _ _,h,cancel]
end

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end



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


namespace Ordinary
open BUFM.PositiveBG.Signed.LocalBound

def slope_eigenvalue (a : ℤ_[p]ˣ) (n : ℕ) : ℚ_[p] :=
  algebraMap ℤ_[p] ℚ_[p] a.val * (p:ℚ_[p])^n

lemma slope_eigenvalue_ne (a : ℤ_[p]ˣ) (n : ℕ) : slope_eigenvalue a n ≠ 0 :=
  mul_ne_zero (a.isUnit.map (algebraMap ℤ_[p] ℚ_[p])).ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

theorem distinct_slope_eigenvalue (a b : ℤ_[p]ˣ) {i j m : ℕ} (hlt : j < i) (hm : 0 < m) :
    slope_eigenvalue b j ^ m ≠ slope_eigenvalue a i ^ m := by
  intro h
  have hp := Nat.cast_ne_zero (R:=ℚ_[p]) |>.mpr (Fact.out : p.Prime).ne_zero
  apply hlt.ne
  apply Nat.mul_right_cancel hm
  apply (pow_right_strictAnti₀ (norm_pos_iff.mpr hp) padicNormE.norm_p_lt_one).injective
  have ha (u : ℤ_[p]ˣ) : ‖algebraMap ℤ_[p] ℚ_[p] u.val‖ = 1 := PadicInt.norm_units u
  dsimp only
  rw [pow_mul,pow_mul]
  simpa only [slope_eigenvalue,norm_mul,norm_pow,ha,one_mul] using congrArg Norm.norm h

theorem pure_avoids_tate {a b : ℚ_[p]} (ha : a ≠ 0) (i : ℚ_[p] →+* ℂ)
    {m : ℕ} (hm : 0 < m) (he : ‖i (a^m)‖ = ‖i (b^m)‖) :
    a^m ≠ ((p:ℚ_[p])*b)^m := by
  have h₁ : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp : 1 < ‖i ((p:ℚ_[p])^m)‖ := by
    rw [map_pow,map_natCast,norm_pow,Complex.norm_natCast]
    exact one_lt_pow₀ h₁ hm.ne'
  have h₀ : 0 < ‖i (b^m)‖ := by
    rw [←he]
    exact norm_pos_iff.mpr ((map_ne_zero_iff i i.injective).mpr (pow_ne_zero _ ha))
  intro eqn
  have hlt := (mul_lt_mul_of_pos_right hp h₀)
  rw [eqn,mul_pow,map_mul,norm_mul] at he
  rw [one_mul,he] at hlt
  exact (lt_irrefl _) hlt

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end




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


namespace Ordinary
open BUFM.PositiveBG.Signed.LocalBound

/-- An equality of characters would force a quotient period times the
Tate period to be fixed. This contradicts the Frobenius eigenvalues. -/
theorem nonresonance {H : Type u} {k : Type v} [Field k] {R : Type w}
    [CommRing R] [Nontrivial R] [Algebra k R]
    {φ : R →ₐ[k] R} {α : H → R →ₐ[k] R} {m : ℕ}
    (hf : ∀ z, (∀ g, α g z = z) → (φ^m) z = z)
    {X Y T : Rˣ} {a b q : k} {x y c r : H → k}
    (gx : ∀ g, α g X.val = algebraMap k R (x g) * X.val)
    (gy : ∀ g, α g Y.val = algebraMap k R (y g) * Y.val)
    (gt : ∀ g, α g T.val = algebraMap k R (c g) * T.val)
    (hr : ∀ g, y g * r g = 1) (hx : ∀ g, x g ≠ 0)
    (fa : φ X.val = algebraMap k R a * X.val)
    (fb : φ Y.val = algebraMap k R b * Y.val)
    (ft : φ T.val = algebraMap k R q * T.val)
    (ha : a ≠ 0) (hn : a^m ≠ (q*b)^m) :
    ∃ g, x g * r g ≠ c g := by
  by_contra! h
  let u := X⁻¹ * Y * T
  have hu : (φ^m) u.val = u.val := by
    apply hf
    intro g
    have e : y g / x g * c g = 1 := by
      rw [←h g,←mul_assoc,div_mul_cancel₀ _ (hx g),hr]
    unfold u
    rw [Units.val_mul,Units.val_mul,map_mul,eigen_ratio (hx g) (gx g) (gy g),gt,
      mul_mul_mul_comm,←map_mul,e,map_one,one_mul]
  have hv : φ u.val = algebraMap k R (q*b/a) * u.val := by
    unfold u
    rw [Units.val_mul,Units.val_mul,map_mul,eigen_ratio ha fa fb,ft,
      mul_mul_mul_comm,←map_mul,div_mul_eq_mul_div,mul_comm b]
  have he : (q*b/a)^m = 1 := by
    apply (algebraMap k R).injective
    apply (u.mul_left_inj).mp
    rw [←eigen_iterate hv,hu,map_one,one_mul]
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ ha)] at he
  exact hn he.symm

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end



#print axioms BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary.local_facts

#print axioms BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary.nonresonance

#print axioms BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary.pure_avoids_tate

#print axioms BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary.pole

