import CrystallineLocalFacts

/-! # A crystalline period basis for an ordinary triangular representation -/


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

theorem local_tate (g : decomp v.w) :
    actB (d.lift g) (tUnit p).val = algebraMap ℚ_[p] (Bcris p)
      (Signed.LocalBound.canonical v.w p g : ℚ_[p]) * (tUnit p).val := by
  have eq : (Signed.LocalBound.canonical v.w p g : ℚ_[p]) =
      algebraMap ℤ_[p] ℚ_[p] (χ (d.lift g)).val := by rw [d.cyclotomic]; rfl
  rw [eq]
  apply Subtype.ext
  change (operations p).fractionAction (d.lift g) (tate p) = baseMap p _ * tate p
  rw [tate_transform,integral_map_base]

theorem frob_tate (p : ℕ) [Fact p.Prime] :
    (constructed p).φ (tUnit p).val =
      algebraMap ℚ_[p] (Bcris p) (p:ℚ_[p]) * (tUnit p).val := by
  rw [map_natCast]
  exact LT.eigenB (canonical p)


theorem eigen_hom {H : Type u} [Group H] [TopologicalSpace H]
    {R : Type v} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {σ : H → R →ₐ[ℚ_[p]] R} (e : ∀ z, σ 1 z = z)
    (m : ∀ g h z, σ (g*h) z = σ g (σ h z))
    (x : Rˣ) {f : H → ℚ_[p]} (hc : Continuous f)
    (he : ∀ g, ∃ c, c * f g = 1 ∧ σ g x.val = algebraMap ℚ_[p] R c * x.val) :
    ∃ l : H →* ℚ_[p], Continuous l ∧ (∀ g, l g * f g = 1) ∧
      ∀ g, σ g x.val = algebraMap ℚ_[p] R (l g) * x.val := by
  choose c hi hx using he
  have hz (g) : f g ≠ 0 := right_ne_zero_of_mul_eq_one (hi g)
  have heq : c = fun g ↦ (f g)⁻¹ := funext fun g ↦ eq_inv_of_mul_eq_one_left (hi g)
  have hc' : Continuous c := by rw [heq]; exact hc.inv₀ hz
  have h₁ : c 1 = 1 := by
    apply (algebraMap ℚ_[p] R).injective
    apply x.mul_left_inj.mp
    rw [← hx,e,map_one,one_mul]
  have h₂ (g h) : c (g*h) = c g * c h := by
    apply (algebraMap ℚ_[p] R).injective
    apply x.mul_left_inj.mp
    rw [← hx,m,hx h,map_mul,AlgHom.commutes,hx g,map_mul]
    ac_rfl
  exact ⟨⟨⟨c,h₁⟩,h₂⟩,hc',hi,hx⟩

theorem act_one (x : Bcris p) : actB (d.lift 1) x = x := by
  rw [map_one]
  change onCrystal p 1 x = x
  rw [map_one]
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

open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
attribute [local instance] structureMap
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
  (d : Position v) {M : Frobenii}
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {ρ : decomp v.w → Matrix ι ι ℚ_[p]} {n : ι → ℕ}
  {t₀ u₀ : ι → (Bcris p)ˣ} {a : ι → ℤ_[p]ˣ}

theorem crystalline_basis (h : Rational.Laws (period_model M p))
    (hr : ∀ g h, ρ (g*h) = ρ g * ρ h)
    (hc : ∀ j k, Continuous (fun g ↦ ρ g j k))
    (hu : weight_condition ρ n)
    (he : ∀ i (g : decomp v.w), ∃ c, c * ρ g i i = 1 ∧
      actB (d.lift g) (t₀ i).val = algebraMap ℚ_[p] (Bcris p) c * (t₀ i).val)
    (hv : ∀ i, ∃ u : (Bcris p)ˣ, t₀ i = u * tUnit p ^ n i ∧
      incl p u.val ∈ Odr p ∧ incl p (u⁻¹).val ∈ Odr p)
    (hf : ∀ i, (constructed p).φ (t₀ i).val =
      algebraMap ℚ_[p] (Bcris p) (slope_eigenvalue (a i) (n i)) * (t₀ i).val)
    (hν : ∀ i j, n j < n i → ∀ m : ℕ, 0 < m →
      slope_eigenvalue (a i) (n i) ^ m ≠
        ((p:ℚ_[p])*slope_eigenvalue (a j) (n j)) ^ m) :
    ∃ T : Matrix ι ι (Bcris p), IsUnit T ∧
      ∀ j, good_column ρ n (fun g ↦ actB (d.lift g)) t₀ j (fun i ↦ T i j) := by
  obtain ⟨m,hm,hh⟩ := local_facts d h
  have P := hh m (dvd_refl m)
  choose c hct hd hg using fun i ↦ eigen_hom (σ:=fun g ↦ actB (d.lift g))
    (act_one d) P.act (t₀ i) (hc i i) (he i)
  refine local_matrix v P hr hc hu hd hct hg ?_ ?_
  · intro i j hj
    dsimp only
    constructor
    · obtain ⟨x,hx,hx₁,_⟩ := hv i
      obtain ⟨y,hy,_,hy₁⟩ := hv j
      rw [hx,hy]
      exact pole x y hx₁ hy₁ hj
    refine ⟨(slope_eigenvalue (a j) (n j) / slope_eigenvalue (a i) (n i))^m,
      ?_,eigen_iterate (eigen_ratio (slope_eigenvalue_ne _ _) (hf i) (hf j)) m⟩
    rw [div_pow,Ne,div_eq_one_iff_eq (pow_ne_zero _ (slope_eigenvalue_ne _ _))]
    exact distinct_slope_eigenvalue _ _ hj hm
  intro i j hj
  exact nonresonance P.periodic (hg i) (hg j) (local_tate d) (hd j)
    (fun g ↦ left_ne_zero_of_mul_eq_one (hd i g)) (hf i) (hf j)
    (frob_tate p) (slope_eigenvalue_ne _ _) (hν i j hj m hm)

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end



#print axioms BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary.crystalline_basis

