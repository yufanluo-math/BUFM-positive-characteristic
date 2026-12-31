import IntegralPeriodBasis

/-! # Equivariant Hodge–Tate bases with exact weight labels -/


set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

open Matrix Module
universe w z
variable {R : Type v} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {D : Type w} [Field D] [Algebra ℚ_[p] D]
    {σ : R →ₐ[ℚ_[p]] D} {O : Subring D} {φ : R →ₐ[ℚ_[p]] R}

variable {ι : Type u} [Fintype ι] {ρ : G → Matrix ι ι ℚ_[p]}
    {α : G → R →ₐ[ℚ_[p]] R} {β : G → D →ₐ[ℚ_[p]] D}

variable {n : ι → ℕ} {i : ι}



variable {P : Subalgebra ℚ_[p] D} {E : Type z} [Field E] [Algebra ℚ_[p] E]
    (θ : P →ₐ[ℚ_[p]] E) (a : G → E →+* E)
    (hβ : ∀ g (x : P), ∃ y : P, y.val = β g x.val ∧ a g (θ x) = θ y)

include hβ in
theorem reduce_equation {x : ι → D} (h : upper_solution ρ n β P.toSubring i x) :
    ∃ v : ι → E, v i = 1 ∧ (∀ j, j ≠ i → n i ≤ n j → v j = 0) ∧
      ∀ g j, (∑ k, algebraMap ℚ_[p] E (ρ g j k) * a g (v k)) =
        v j * algebraMap ℚ_[p] E (ρ g i i) := by
  let y : ι → P := fun l => ⟨x l,h.1 l⟩
  refine ⟨fun l => θ (y l),?_,?_,?_⟩
  · change θ (y i) = 1
    rw [show y i = 1 from Subtype.ext h.2.1,map_one]
  · intro j hj hk
    change θ (y j) = 0
    rw [show y j = 0 from Subtype.ext (h.2.2.1 j hj hk),map_zero]
  intro g j
  choose z hz hv using fun k => hβ g (y k)
  have he : ∑ k, algebraMap ℚ_[p] P (ρ g j k) * z k =
      y j * algebraMap ℚ_[p] P (ρ g i i) := by
    apply (show Function.Injective P.val from fun a b h => Subtype.ext h)
    simp only [map_sum,map_mul,AlgHom.commutes,Subalgebra.val_apply,hz]
    exact h.2.2.2 g j
  simpa only [map_sum,map_mul,AlgHom.commutes,hv] using congrArg θ he

end BUFM.PositiveBG.Signed.LocalBound
end





set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

open Matrix Module
universe w z
variable {R : Type v} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {D : Type w} [Field D] [Algebra ℚ_[p] D]
    {σ : R →ₐ[ℚ_[p]] D} {O : Subring D} {φ : R →ₐ[ℚ_[p]] R}

variable {ι : Type u} [Fintype ι] {ρ : G → Matrix ι ι ℚ_[p]}
    {α : G → R →ₐ[ℚ_[p]] R} {β : G → D →ₐ[ℚ_[p]] D}

variable {n : ι → ℕ} {i : ι}



variable {P : Subalgebra ℚ_[p] D} {E : Type z} [Field E] [Algebra ℚ_[p] E]
    (θ : P →ₐ[ℚ_[p]] E) (a : G → E →+* E)
    (hβ : ∀ g (x : P), ∃ y : P, y.val = β g x.val ∧ a g (θ x) = θ y)

theorem apply_factor (x : ι → E) (z : E) (c d : G → ℚ_[p])
    (h : ∀ g j, (∑ k, algebraMap ℚ_[p] E (ρ g j k) * a g (x k)) =
      x j * algebraMap ℚ_[p] E (ρ g i i))
    (hz : ∀ g, a g z = algebraMap ℚ_[p] E (c g) * z)
    (hc : ∀ g, c g * ρ g i i = d g) (g : G) (j : ι) :
    ∑ k, algebraMap ℚ_[p] E (ρ g j k) * a g (z * x k) =
      z * x j * algebraMap ℚ_[p] E (d g) := by
  simp_rw [map_mul (a g),← mul_assoc, mul_comm _ (a g z),mul_assoc]
  rw [← Finset.mul_sum,h,hz,← hc g,map_mul]
  ring

theorem ratio_inv {u : ℤ_[p]ˣ} (m : ℕ) {r c : ℚ_[p]}
    (h : c * (u.val:ℚ_[p]) ^ m * r = 1) :
    c * r = ((u ^ (-(m:ℤ))).val:ℚ_[p]) := by
  apply mul_right_cancel₀ (show (u.val:ℚ_[p])^m ≠ 0 from pow_ne_zero _ ((u.isUnit.map (algebraMap ℤ_[p] ℚ_[p])).ne_zero))
  rw [mul_right_comm,h]
  change 1 = algebraMap ℤ_[p] ℚ_[p] _ * (algebraMap ℤ_[p] ℚ_[p] u.val)^m
  rw [← map_pow,← map_mul,_root_.zpow_neg,zpow_natCast,← Units.val_pow_eq_pow_val,
    ← Units.val_mul,inv_mul_cancel,Units.val_one,map_one]

end BUFM.PositiveBG.Signed.LocalBound
end





set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

open Matrix Module
universe w z
variable {R : Type v} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {D : Type w} [Field D] [Algebra ℚ_[p] D]
    {σ : R →ₐ[ℚ_[p]] D} {O : Subring D} {φ : R →ₐ[ℚ_[p]] R}

variable {ι : Type u} [Fintype ι] {ρ : G → Matrix ι ι ℚ_[p]}
    {α : G → R →ₐ[ℚ_[p]] R} {β : G → D →ₐ[ℚ_[p]] D}

variable {n : ι → ℕ} {i : ι}



variable [DecidableEq ι] {F₁ : Type z} [Field F₁] (b : ℚ_[p] →+* F₁)
  (y : G → F₁ →+* F₁) {J : Type v}
  (s : J → ι → ℚ_[p])
  (hρ : ∀ g j, Commute (ρ g) (Matrix.diagonal (s j)))

include hρ in
theorem support_row {g : G} {i k : ι} (h : ρ g i k ≠ 0) (j : J) : s j i = s j k := by
  have ht := congrFun (congrFun (hρ g j).eq i) k
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm] at ht
  exact mul_right_cancel₀ h ht.symm

include hρ in
theorem preserve_block (v : ι → F₁)
    (d : G → F₁) (h : ∀ g j, ∑ k, b (ρ g j k) * y g (v k) = v j * d g) (i : ι) :
    ∃ w : ι → F₁, w i = v i ∧ (∀ j, v j = 0 → w j = 0) ∧
      (∀ r j, b (s r j) * w j = b (s r i) * w j) ∧
      ∀ g j, ∑ k, b (ρ g j k) * y g (w k) = w j * d g := by
  let P := fun j => ∀ r, s r j = s r i
  let w := fun j => if P j then v j else 0
  refine ⟨w,if_pos (fun _ => rfl),fun j hv => by simp [w,hv],?_,?_⟩
  · intro r j
    by_cases hj : P j
    · rw [hj r]
    simp [w,hj]
  intro g j
  have ha k (hn : ρ g j k ≠ 0) : P k ↔ P j := by
    unfold P
    simp_rw [support_row s hρ hn]
  by_cases hj : P j
  · rw [show w j = v j from if_pos hj,← h g j]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hn : ρ g j k = 0
    · simp [hn]
    rw [show w k = v k from if_pos ((ha k hn).mpr hj)]
  rw [show w j = 0 from if_neg hj,zero_mul]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  by_cases hn : ρ g j k = 0
  · simp [hn]
  rw [show w k = 0 from if_neg (mt (ha k hn).mp hj),map_zero,mul_zero]

end BUFM.PositiveBG.Signed.LocalBound
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

open Matrix Module
universe w z
variable {R : Type v} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {D : Type w} [Field D] [Algebra ℚ_[p] D]
    {σ : R →ₐ[ℚ_[p]] D} {O : Subring D} {φ : R →ₐ[ℚ_[p]] R}

variable {ι : Type u} [Fintype ι] {ρ : G → Matrix ι ι ℚ_[p]}
    {α : G → R →ₐ[ℚ_[p]] R} {β : G → D →ₐ[ℚ_[p]] D}

variable {n : ι → ℕ} {i : ι}



variable [DecidableEq ι] {F₁ : Type z} [Field F₁] (b : ℚ_[p] →+* F₁)
  (y : G → F₁ →+* F₁) {J : Type v}
  (s : J → ι → ℚ_[p])
  (hρ : ∀ g j, Commute (ρ g) (Matrix.diagonal (s j)))


include hρ in
theorem eigen_block (d : G → ι → F₁)
    (h : ∀ i, ∃ v : ι → F₁, v i ≠ 0 ∧ (∀ j, j ≠ i → n i ≤ n j → v j = 0) ∧
     ∀ g j, ∑ k, b (ρ g j k) * y g (v k) = v j * d g i) :
    ∃ T : Matrix ι ι F₁, IsUnit T ∧
      (∀ r, Commute (b.mapMatrix (Matrix.diagonal (s r))) T) ∧
      ∀ g, b.mapMatrix (ρ g) * (y g).mapMatrix T = T * Matrix.diagonal (d g) := by
  choose v hv hl ht using h
  choose w hw hm hb he using fun i => preserve_block b y s hρ (v i) (fun g => d g i) (ht i) i
  let T := Matrix.of fun i j => w j i
  refine ⟨T,?_,?_,?_⟩
  · obtain ⟨ord,ho⟩ := can_order n
    letI : LinearOrder ι := ord
    have htri : T.BlockTriangular id := by
      intro i j h
      change j < i at h
      exact hm j i (hl j i h.ne' (ho h.le))
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_of_upperTriangular htri]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
      (fun i _ => show w i i ≠ 0 from (hw i).symm ▸ hv i))
  · intro r
    change _ * T = T * _
    have hd : b.mapMatrix (Matrix.diagonal (s r)) = Matrix.diagonal (b ∘ s r) := by
      ext i j
      simp [Matrix.diagonal_apply]; split <;> simp
    rw [hd]
    ext i j
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (T i j)]
    exact hb j r i
  intro g
  ext i j
  rw [Matrix.mul_diagonal]
  exact he j g i

end BUFM.PositiveBG.Signed.LocalBound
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
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 320000

theorem reduce_transform (g : G p) (x : dr p) :
    ∃ y : dr p, y.val = transport g x.val ∧
      auto (standardCp p) g (residueMap p x) = residueMap p y := by
  obtain ⟨y,hy,h⟩ := IntegralDatum.on_positive (ident p) (scalars p) base_scalar
    reduction_scalar (operations p) fixed_integer g x
  exact ⟨y,hy.trans (IntegralDatum.on_carried (ident p) (scalars p) base_scalar
    (operations p) fixed_integer g x.val),h⟩

def unit_res (x : (W₀ p)ˣ) : dr p := ⟨incl p (witt_unit x).val,(unit_bounds x).1⟩

def factor (x : (W₀ p)ˣ) := residueMap p (unit_res x)

theorem factor_nonzero (x : (W₀ p)ˣ) : factor x ≠ 0 := by
  have h : unit_res x * (⟨_,(unit_bounds x).2⟩ : dr p) = 1 := by
    apply Subtype.ext
    change incl p _ * incl p _ = (1 : FieldOfPeriods p)
    rw [← map_mul,Units.mul_inv,map_one]
  exact left_ne_zero_of_mul_eq_one (show factor x *
      residueMap p ⟨_,(unit_bounds x).2⟩ = 1 by rw [factor,← map_mul,h,map_one])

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
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 320000

theorem factor_move {x : (W₀ p)ˣ} {g : G p} {c : ℤ_[p]}
    (h : WittVector.map (residueAction g) x.val = Constants.base p c * x.val) :
    auto (standardCp p) g (factor x) =
      algebraMap ℚ_[p] (standardCp p).C (c:ℚ_[p]) * factor x := by
  obtain ⟨y,hy,he⟩ := reduce_transform g (unit_res x)
  have h₀ : y = algebraMap ℚ_[p] (dr p) (c:ℚ_[p]) * unit_res x := by
    apply Subtype.ext
    rw [hy]
    change transport g (incl p (witt_unit x).val) = algebraMap ℚ_[p] (FieldOfPeriods p) (c:ℚ_[p]) * _
    rw [← actB_val,unit_action h,map_mul,AlgHom.commutes]
    rfl
  rw [factor,he,h₀,map_mul,AlgHom.commutes]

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
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 320000

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {ρ : decomp v.w → Matrix ι ι ℚ_[p]} {n : ι → ℕ} {a : ι → ℤ_[p]ˣ}
open Matrix

theorem ht_column (M : Frobenii)
    (hr : ∀ g h, ρ (g*h) = ρ g * ρ h)
    (hc : ∀ j k, Continuous (fun g ↦ ρ g j k))
    (hu : weight_condition ρ n)
    {x : ι → (W₀ p)ˣ}
    (hf : ∀ i, WittVector.frobenius (x i).val = Constants.base p (a i).val * (x i).val)
    (hw : same_weight a n)
    (he : ∀ i g, constant_factor (x i) (n i) (d.lift g) (ρ g i i))
    (i : ι) :
    ∃ B : ι → (standardCp p).C, B i ≠ 0 ∧ (∀ j, j ≠ i → n i ≤ n j → B j = 0) ∧
      ∀ g j, (∑ k, algebraMap ℚ_[p] (standardCp p).C (ρ g j k) *
        auto (standardCp p) (d.lift g) (B k)) =
        B j * algebraMap ℚ_[p] (standardCp p).C (((χ (d.lift g)) ^ (-(n i:ℤ))).val : ℚ_[p]) := by
  obtain ⟨z,hz⟩ := witt_integral d M hr hc hu hf hw he i
  let b := fun g : decomp v.w => (auto (standardCp p) (d.lift g)).toRingHom
  obtain ⟨w,h₁,h₂,h₃⟩ := reduce_equation (P:=dr p) (residueMap p) b
    (β:=fun g => transport (d.lift g)) (fun g => reduce_transform (d.lift g)) hz
  choose c hv hh using he i
  refine ⟨fun j => factor (x i) * w j,?_,?_,?_⟩
  · simpa only [h₁,mul_one] using factor_nonzero (x i)
  · intro j hj hk
    simp [h₂ j hj hk]
  exact apply_factor b w _ (fun g => (c g:ℚ_[p])) _ h₃
    (fun g => factor_move (hv g)) (fun g => ratio_inv _ (hh g))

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
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 320000

theorem cp_transport (C : Cp.{u} p) :
    ∃ f : (standardCp p).C ≃+* C.C,
      (∀ z, f (emb (standardCp p) z) = emb C z) ∧
      ∀ g x, f (auto (standardCp p) g x) = operation C g (f x) := by
  let B := standardCp p
  let L := Inertial.liftCompletion.{u} B
  obtain ⟨f,hf,_,he⟩ := CompletionData.ring_change L C
  let q := Inertial.down.{u} B
  have h (z : A p) : f (emb L z) = emb C z := he _
  have ht (g : G p) (x : L.C) : f (TateFixed.action L g x) = TateFixed.action C g (f x) := by
    refine (TateFixed.dense L).induction_on x
      (isClosed_eq (hf.comp (action_cont L g)) ((action_cont C g).comp hf)) ?_
    intro z
    rw [on_base,h,h,on_base]
  refine ⟨q.symm.trans f,fun z => h z,fun g x => ?_⟩
  obtain ⟨z,rfl⟩ := q.surjective x
  change f (q.symm (operation B g (q z))) = operation C g (f (q.symm (q z)))
  rw [← show q (operation L g z) = operation B g (q z) from Inertial.equivariant B g z,
    q.symm_apply_apply,q.symm_apply_apply]
  exact ht _ _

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
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 320000

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {ρ : decomp v.w → Matrix ι ι ℚ_[p]} {n : ι → ℕ} {a : ι → ℤ_[p]ˣ}
open Matrix

def cpMap (C : Cp.{u} p) : ℚ_[p] →+* C.C := (emb C).comp (algebraMap ℚ_[p] (A p))

theorem ht_matrix (C : Cp.{u} p) (M : Frobenii)
    (hr : ∀ g h, ρ (g*h) = ρ g * ρ h)
    (hc : ∀ j k, Continuous (fun g ↦ ρ g j k))
    (hu : weight_condition ρ n)
    {x : ι → (W₀ p)ˣ}
    (hf : ∀ i, WittVector.frobenius (x i).val = Constants.base p (a i).val * (x i).val)
    (hw : same_weight a n)
    (he : ∀ i g, constant_factor (x i) (n i) (d.lift g) (ρ g i i))
    {J : Type v} (s : J → ι → ℚ_[p])
    (hρ : ∀ g j, Commute (ρ g) (Matrix.diagonal (s j))) :
    ∃ T : Matrix ι ι C.C, IsUnit T ∧
      (∀ r, Commute ((cpMap C).mapMatrix (Matrix.diagonal (s r))) T) ∧
      ∀ g, (cpMap C).mapMatrix (ρ g) * (operation C (d.lift g)).toRingHom.mapMatrix T =
        T * Matrix.diagonal (fun i => Inertial.factor C (d.lift g) (-(n i:ℤ))) := by
  obtain ⟨f,hf',hg⟩ := cp_transport C
  have hb (z : ℚ_[p]) : f (algebraMap ℚ_[p] (standardCp p).C z) = cpMap C z := hf' _
  apply eigen_block (n:=n) (cpMap C) (fun g => (operation C (d.lift g)).toRingHom) s hρ
    (fun g i => Inertial.factor C (d.lift g) (-(n i:ℤ)))
  intro i
  obtain ⟨B,hB,hu',hT⟩ := ht_column d M hr hc hu hf hw he i
  refine ⟨fun j => f (B j), (map_ne_zero_iff f f.injective).mpr hB,?_,?_⟩
  · intro j hj h
    simp only [hu' j hj h,map_zero]
  intro g j
  have hh := congrArg f (hT g j)
  simp only [map_sum,map_mul,hb,hg] at hh
  exact hh

end Ordinary
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end




