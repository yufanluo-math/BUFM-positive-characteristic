import PencilKFormula
import PencilTangentMonodromy

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open Specialization.RadicalCover.Generic.Splitting
local notation "Bₘ" => YCover L m
local notation "rₘ" => radical m (discRad L m)
open PowerSeries
open Plane Finset
local notation "Aₘ" => RingAt (AlgebraicClosure L) m
local notation "Tₘ" => Localization.Away (Plane.y (AlgebraicClosure L) m)
variable {R : Type u} [CommRing R]
variable [Fintype R] [DecidableEq R]
variable (α γ : Weight (AlgebraicClosure L) m R)
    (β : AlgebraicClosure L →+* ℂ) (hm : 2<m)
    (d : P.pr.ker → R) (h : Certificate P β hm α γ d)
    (ψ : Multiplicative R →* AlgebraicClosure L) {n : ℕ}
local notation "Gₘ" => Fox.Action.Affine (signed R)
local notation "Nₘ" => MonoidHom.ker (Fox.Action.Affine.linear (signed R))
open NumberField
open scoped NumberField
variable (z : Primes.Frobenius L) {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (r₀ : 𝓞 L →+* F) (hr : ∀ a : 𝓞 L, r₀ a = 0 ↔ a ∈ z.v.val)
    (hs : Surjective r₀) (hq : Fintype.card F = Primes.norm z.v)
variable {r : ℕ} (χ : Fˣ → 𝓞 (AlgebraicClosure L))
  (hχ : ∀ u, χ u ^ m = 1)
  (hw : ∀ (u : Fˣ) (a : 𝓞 L), r₀ a = (u:F) →
      res z (χ u) = res z (algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L)) a) ^ r)
variable (ho : Odd m) (hd : r*m = Fintype.card Fˣ) (hn : (n:F) ≠ 0)

theorem sheet_preserved (u : GK L) (hu : fixesRoots m u) (g : P.pr.ker) :
    sheet P (Realization.inner P u g) = sheet P g := by
  obtain ⟨s,hs⟩ := onto P g
  obtain ⟨t,ht⟩ := onto P (P.sections.zero u)
  have h : quotient P (t*s*t⁻¹) = (Realization.inner P u g).val := by
    rw [map_mul,map_mul,map_inv,ht,hs,inner_formula]
  have ht' : t⁻¹ (y P) = y P := t.symm_apply_eq.mpr (atOrigin_y P u ht).symm
  have hc : t ((chosen L m).embed (sheet P g)) = (chosen L m).embed (actOn (P.pr (quotient P t)) (sheet P g)) :=
    (P.equivalence GenericSets.affine_sites).surjection.constants t _
  rw [ht,P.sections.proj,hu _ (sheet_pow P g)] at hc
  have H := scale_from P _ _ h
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,ht',scale_from P s g hs,map_mul,hc,atOrigin_y P u ht] at H
  exact (chosen L m).embed.injective (mul_right_cancel₀ (y_ne P) H.symm)

include h in
theorem rotated_inner (u : GK L) (hu : fixesRoots m u)
    (k : ZMod m) (a : K) (ha : a^m=1) (he : β a = Compass.ray.{u} m ⟨k⟩)
    (i : RootIndex.{u} m) :
    d (Realization.inner P u (gen P β hm (Compass.rotate k i))) =
      α.v a * d (Realization.inner P u (gen P β hm i)) := by
  have E := Spin.commute_for β P hm (lift P α γ β hm d 1 h)
    (lift P α γ β hm d (α.v a) h) k u hu (lift_lc P α γ β hm d 1 h)
    (lift_lc P α γ β hm d (α.v a) h) (by
      intro l
      apply Fox.Action.Affine.ext
      · change γ.value (sheet P _) = γ.value (sheet P _)
        rw [sheet_on,sheet_on P β hm l]
      · change 1 * d (gen P β hm (Compass.rotate k l)) = α.v a * d (gen P β hm l)
        rw [one_mul,h.direction k a ha he]) i
  exact (one_mul _).symm.trans (congrArg Fox.Action.Affine.offset E)

include h in
theorem difference {g j : P.pr.ker} (e : sheet P g = sheet P j) :
    d (g⁻¹*j) = d j - d g := by
  have h₁ : sheet P (g⁻¹*j) = 1 := by rw [map_mul,map_inv,e,inv_mul_cancel₀ (IsUnit.of_pow_eq_one (sheet_pow P j) (NeZero.ne m)).ne_zero]
  have h₂ := h.law g (g⁻¹*j)
  rw [mul_inv_cancel_left,h₁,γ.v_one,mul_one] at h₂
  exact (sub_eq_of_eq_add' h₂).symm


end BUFM.PoleProof.Fox.Kummer
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open Specialization.RadicalCover.Generic.Splitting
local notation "Bₘ" => YCover L m
local notation "rₘ" => radical m (discRad L m)
open PowerSeries
open Plane Finset
local notation "Aₘ" => RingAt (AlgebraicClosure L) m
local notation "Tₘ" => Localization.Away (Plane.y (AlgebraicClosure L) m)
variable {R : Type u} [CommRing R]
variable [Fintype R] [DecidableEq R]
variable (α γ : Weight (AlgebraicClosure L) m R)
    (β : AlgebraicClosure L →+* ℂ) (hm : 2<m)
    (d : P.pr.ker → R) (h : Certificate P β hm α γ d)
    (ψ : Multiplicative R →* AlgebraicClosure L) {n : ℕ}
local notation "Gₘ" => Fox.Action.Affine (signed R)
local notation "Nₘ" => MonoidHom.ker (Fox.Action.Affine.linear (signed R))
open NumberField
open scoped NumberField
variable (z : Primes.Frobenius L) {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (r₀ : 𝓞 L →+* F) (hr : ∀ a : 𝓞 L, r₀ a = 0 ↔ a ∈ z.v.val)
    (hs : Surjective r₀) (hq : Fintype.card F = Primes.norm z.v)
variable {r : ℕ} (χ : Fˣ → 𝓞 (AlgebraicClosure L))
  (hχ : ∀ u, χ u ^ m = 1)
  (hw : ∀ (u : Fˣ) (a : 𝓞 L), r₀ a = (u:F) →
      res z (χ u) = res z (algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L)) a) ^ r)
variable (ho : Odd m) (hd : r*m = Fintype.card Fˣ) (hn : (n:F) ≠ 0)

include h hχ hr hs hq hw ho hd hn in
theorem frobenius_cocycle (hz : (n:R)=0) {a : K} (ha : a^m=1)
    (hu : IsUnit (normalizer α γ a)) (hv : IsUnit (α.v a - 1))
    (hfix : fixesRoots m z.φ) (g : P.pr.ker) :
    d (Realization.inner P z.φ g) = beta α γ χ * d g := by
  obtain ⟨k,he⟩ := towards β _ ha
  let τ := gen P β hm
  let θ := Realization.inner P z.φ
  let t := beta α γ χ
  have hh (i : RootIndex.{u} m) : d (θ (τ i)) = t*d (τ i) := by
    let j := Compass.rotate k i
    have h₁ : sheet P (τ i) = sheet P (τ j) :=
      (sheet_on P β hm i).trans (sheet_on P β hm j).symm
    have h₂ : sheet P (θ (τ i)) = sheet P (θ (τ j)) :=
      (sheet_preserved P _ hfix _).trans (h₁.trans (sheet_preserved P _ hfix _).symm)
    have hg : sheet P ((τ i)⁻¹ * τ j) = 1 := by
      rw [map_mul,map_inv,h₁,inv_mul_cancel₀ (IsUnit.of_pow_eq_one (sheet_pow P _) (NeZero.ne m)).ne_zero]
    have E := kernel_formula P α γ β hm d h z r₀ hr hs hq χ hχ hw ho hd hn hz ha hu _ hg
    rw [map_mul,map_inv,difference P α γ β hm d h h₂,difference P α γ β hm d h h₁,
      rotated_inner P α γ β hm d h _ hfix k a ha he i,h.direction k a ha he i] at E
    apply hv.mul_left_cancel
    rw [sub_mul,one_mul,E,sub_mul,one_mul]
    unfold t
    ring
  let ρ := lift P α γ β hm d 1 h
  let σ := lift P α γ β hm d t h
  have H : ρ.comp θ = σ := by
    refine (Realization.free P β hm Gₘ (fun i => σ (τ i))).unique
      ⟨(lift_lc P α γ β hm d 1 h).comp_continuous (Realization.inner_cont P z.φ),?_⟩
      ⟨lift_lc P α γ β hm d t h,fun _ => rfl⟩
    intro i
    apply Fox.Action.Affine.ext
    · change γ.value (sheet P (θ (τ i))) = γ.value (sheet P (τ i))
      rw [sheet_preserved P _ hfix]
    · change 1 * d (θ (τ i)) = t * d (τ i)
      rw [one_mul,hh]
  exact (one_mul _).symm.trans (congrArg Fox.Action.Affine.offset (DFunLike.congr_fun H g))


end BUFM.PoleProof.Fox.Kummer
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open Specialization.RadicalCover.Generic.Splitting
local notation "Bₘ" => YCover L m
local notation "rₘ" => radical m (discRad L m)
open PowerSeries
open Plane Finset
local notation "Aₘ" => RingAt (AlgebraicClosure L) m
local notation "Tₘ" => Localization.Away (Plane.y (AlgebraicClosure L) m)
variable {R : Type u} [CommRing R]
variable [Fintype R] [DecidableEq R]
variable (α γ : Weight (AlgebraicClosure L) m R)
    (β : AlgebraicClosure L →+* ℂ) (hm : 2<m)
    (d : P.pr.ker → R) (h : Certificate P β hm α γ d)
    (ψ : Multiplicative R →* AlgebraicClosure L) {n : ℕ}
local notation "Gₘ" => Fox.Action.Affine (signed R)
local notation "Nₘ" => MonoidHom.ker (Fox.Action.Affine.linear (signed R))
open NumberField
open scoped NumberField
variable (z : Primes.Frobenius L) {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (r₀ : 𝓞 L →+* F) (hr : ∀ a : 𝓞 L, r₀ a = 0 ↔ a ∈ z.v.val)
    (hs : Surjective r₀) (hq : Fintype.card F = Primes.norm z.v)
variable {r : ℕ} (χ : Fˣ → 𝓞 (AlgebraicClosure L))
  (hχ : ∀ u, χ u ^ m = 1)
  (hw : ∀ (u : Fˣ) (a : 𝓞 L), r₀ a = (u:F) →
      res z (χ u) = res z (algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L)) a) ^ r)
variable (ho : Odd m) (hd : r*m = Fintype.card Fˣ) (hn : (n:F) ≠ 0)

def knot (i : RootIndex.{u} m) : K := (ray_data β i.down).choose

theorem knot_root (i : RootIndex.{u} m) : knot β i ^ m = 1 := (ray_data β i.down).choose_spec.1

theorem knot_view (i : RootIndex.{u} m) : β (knot β i) = Compass.ray m i :=
  (ray_data β i.down).choose_spec.2

theorem knot_zero : knot (m:=m) β ⟨0⟩ = 1 := by
  apply β.injective
  rw [knot_view,map_one,Compass.ray,ZMod.val_zero,pow_zero]

theorem knot_add (i : RootIndex.{u} m) (j : ZMod m) :
    knot β (Compass.rotate j i) = knot β ⟨j⟩ * knot β i := by
  apply β.injective
  rw [map_mul,knot_view,knot_view,knot_view]
  simp only [Compass.ray,unit_eq]
  change Branch.Horizon.ray m (j+i.down) = Branch.Horizon.ray m j * Branch.Horizon.ray m i.down
  rw [←ZMod.natCast_zmod_val j,←ZMod.natCast_zmod_val i.down,←Nat.cast_add,
    Branch.Horizon.ray_nat,Branch.Horizon.ray_nat,Branch.Horizon.ray_nat,pow_add]


def entrance (i : RootIndex.{u} m) : R := α.v (knot β i)

theorem exists_standard : ∃! d : P.pr.ker → R,
    Fox.Derivation (gen P β hm) (signed R) (multiplier P γ) (entrance α β) d :=
  Fox.deriv_unique (signed R) _ _ (Realization.free P β hm)
    ((sheet_lc P).comp γ.value)

def standard : P.pr.ker → R := (exists_standard P α γ β hm).choose

theorem starts (i : RootIndex.{u} m) :
    standard P α γ β hm (gen P β hm i) = α.v (knot β i) :=
  (exists_standard P α γ β hm).choose_spec.1.initial i

theorem start_one :
    standard P α γ β hm (Tangent.first β P hm) = 1 := by
  rw [Tangent.first,starts,knot_zero,Weight.v_one]

theorem standard_spec : Certificate P β hm α γ (standard P α γ β hm) := by
  have hh := (exists_standard P α γ β hm).choose_spec.1
  refine ⟨hh.locally,hh.slope,?_⟩
  intro k a ha e i
  have eh : knot (m:=m) β ⟨k⟩ = a := β.injective ((knot_view β _).trans e.symm)
  rw [starts,starts,knot_add,eh,α.v_mul ha (knot_root β _)]


end BUFM.PoleProof.Fox.Kummer
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open Specialization.RadicalCover.Generic.Splitting
local notation "Bₘ" => YCover L m
local notation "rₘ" => radical m (discRad L m)
open PowerSeries
open Plane Finset
local notation "Aₘ" => RingAt (AlgebraicClosure L) m
local notation "Tₘ" => Localization.Away (Plane.y (AlgebraicClosure L) m)
variable {R : Type u} [CommRing R]
variable [Fintype R] [DecidableEq R]
variable (α γ : Weight (AlgebraicClosure L) m R)
    (β : AlgebraicClosure L →+* ℂ) (hm : 2<m)
    (d : P.pr.ker → R) (h : Certificate P β hm α γ d)
    (ψ : Multiplicative R →* AlgebraicClosure L) {n : ℕ}
local notation "Gₘ" => Fox.Action.Affine (signed R)
local notation "Nₘ" => MonoidHom.ker (Fox.Action.Affine.linear (signed R))
open NumberField
open scoped NumberField
variable (z : Primes.Frobenius L) {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (r₀ : 𝓞 L →+* F) (hr : ∀ a : 𝓞 L, r₀ a = 0 ↔ a ∈ z.v.val)
    (hs : Surjective r₀) (hq : Fintype.card F = Primes.norm z.v)
variable {r : ℕ} (χ : Fˣ → 𝓞 (AlgebraicClosure L))
  (hχ : ∀ u, χ u ^ m = 1)
  (hw : ∀ (u : Fˣ) (a : 𝓞 L), r₀ a = (u:F) →
      res z (χ u) = res z (algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L)) a) ^ r)
variable (ho : Odd m) (hd : r*m = Fintype.card Fˣ) (hn : (n:F) ≠ 0)

theorem weight_period {b : K} (hb : b^m=1) : α.value b ^ m = 1 := by
  have h₁ (i : ℕ) : α.value (b^i) = α.value b ^ i := by
    induction i with
    | zero => rw [pow_zero,pow_zero,α.atOne]
    | succ i hi =>
      rw [pow_succ,pow_succ,α.mul (show (b^i)^m=1 by rw [pow_right_comm,hb,one_pow]) hb,hi]
  rw [←h₁,hb,α.atOne]

def stamp : Rˣ →* Gₘ where
  toFun x := ⟨x,0⟩
  map_one' := rfl
  map_mul' x y := by
    apply Fox.Action.Affine.ext
    · rfl
    exact (show 0 = 0*y.val+0 by rw [zero_mul,zero_add])

theorem affine_power (X : Gₘ) (n : ℕ) :
    (X.first.val - 1) * (X^n).offset = (X.first.val^n - 1) * X.offset := by
  induction n with
  | zero => simp
  | succ i hi =>
    rw [pow_succ,pow_succ,Fox.Action.Affine.mul_o]
    change _ * ((X^i).offset * X.first.val + X.offset) = _
    rw [mul_add,← mul_assoc,hi]
    ring

theorem affine_period (X : Gₘ) (hp : X.first^m = 1)
    (hu : IsUnit (X.first.val - 1)) : X^m = 1 := by
  apply Fox.Action.Affine.ext
  · change Fox.Action.Affine.linear (signed R) (X^m) = 1
    rw [map_pow]
    exact hp
  apply hu.mul_left_cancel
  rw [affine_power,← Units.val_pow_eq_pow_val,hp,Units.val_one,sub_self,
    zero_mul,Fox.Action.Affine.one_o,mul_zero]

include h in
theorem affine_cycles :
    cycles β P hm (lift P α γ β hm d 1 h) (stamp (α.value (knot (m:=m) β ⟨1⟩))⁻¹) := by
  intro i
  let a := knot (m:=m) β ⟨1⟩
  have he := h.direction 1 a (knot_root (m:=m) β ⟨1⟩) (knot_view (m:=m) β ⟨1⟩) i
  rw [←map_inv,inv_inv]
  apply Fox.Action.Affine.ext
  · change γ.value (sheet P (gen P β hm (Compass.rotate 1 i))) =
      (α.value a)⁻¹ * γ.value (sheet P (gen P β hm i)) * α.value a
    rw [sheet_on,sheet_on P β hm i,mul_comm _ (α.value a),←mul_assoc,mul_inv_cancel,one_mul]
  · change 1 * d (gen P β hm (Compass.rotate 1 i)) =
      (0 * γ.v (sheet P (gen P β hm i)) + 1*d (gen P β hm i)) * α.v a + 0
    rw [he]
    ring


end BUFM.PoleProof.Fox.Kummer
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open Specialization.RadicalCover.Generic.Splitting
local notation "Bₘ" => YCover L m
local notation "rₘ" => radical m (discRad L m)
open PowerSeries
open Plane Finset
local notation "Aₘ" => RingAt (AlgebraicClosure L) m
local notation "Tₘ" => Localization.Away (Plane.y (AlgebraicClosure L) m)
variable {R : Type u} [CommRing R]
variable [Fintype R] [DecidableEq R]
variable (α γ : Weight (AlgebraicClosure L) m R)
    (β : AlgebraicClosure L →+* ℂ) (hm : 2<m)
    (d : P.pr.ker → R) (h : Certificate P β hm α γ d)
    (ψ : Multiplicative R →* AlgebraicClosure L) {n : ℕ}
local notation "Gₘ" => Fox.Action.Affine (signed R)
local notation "Nₘ" => MonoidHom.ker (Fox.Action.Affine.linear (signed R))
open NumberField
open scoped NumberField
variable (z : Primes.Frobenius L) {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (r₀ : 𝓞 L →+* F) (hr : ∀ a : 𝓞 L, r₀ a = 0 ↔ a ∈ z.v.val)
    (hs : Surjective r₀) (hq : Fintype.card F = Primes.norm z.v)
variable {r : ℕ} (χ : Fˣ → 𝓞 (AlgebraicClosure L))
  (hχ : ∀ u, χ u ^ m = 1)
  (hw : ∀ (u : Fˣ) (a : 𝓞 L), r₀ a = (u:F) →
      res z (χ u) = res z (algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L)) a) ^ r)
variable (ho : Odd m) (hd : r*m = Fintype.card Fˣ) (hn : (n:F) ≠ 0)

def branchScalar (u : GK L) :=
  let x := Tangent.path β P hm .branch u
  γ.v (sheet P x) + (1 - γ.v (sheet P (Tangent.first β P hm))) * d x

include h in
theorem branch_action (u : GK L) (hg : fixesRoots m u)
    (hγ : IsUnit (γ.v (sheet P (Tangent.first β P hm)) - 1))
    (hd : d (Tangent.first β P hm) = 1) :
    d (Realization.inner P u (Tangent.first β P hm)) = branchScalar P γ β hm d u := by
  let C := Tangent.first β P hm
  let x := Tangent.path β P hm .branch u
  let ρ := lift P α γ β hm d 1 h
  have he : (stamp (α.value (knot (m:=m) β ⟨1⟩))⁻¹)^m = 1 := by
    rw [←map_pow,inv_pow,weight_period α (knot_root β _),inv_one,map_one]
  obtain ⟨l,-,hr,-,e,-⟩ := Tangent.monodromy β P hm ρ _
    (lift_lc P α γ β hm d 1 h) (affine_cycles P α γ β hm d h) he u hg 1
  have hc : ρ C ^ m = 1 :=
    affine_period _ (weight_period γ (sheet_pow P _)) hγ
  rw [Branch.Horizon.power_fixed hr hc] at e
  have h₀ := congrArg Fox.Action.Affine.offset e
  change 1 * d x * γ.v (sheet P (Realization.inner P u C)) + 1*d (Realization.inner P u C) =
    1 * d (Tangent.first β P hm) * γ.v (sheet P x) + 1*d x at h₀
  rw [sheet_preserved P _ hg,hd,one_mul,one_mul,one_mul,one_mul] at h₀
  change d (Realization.inner P u C) = γ.v (sheet P x) + (1 - γ.v (sheet P C)) * d x
  rw [←sub_eq_of_eq_add' h₀.symm]
  ring

include hχ hr hs hq hw ho hd hn in
theorem branch_jacobi (hz : (n:R)=0)
    (hu : IsUnit (normalizer α γ (sheet P (Tangent.first β P hm))))
    (hv : IsUnit (α.v (sheet P (Tangent.first β P hm)) - 1))
    (hfix : fixesRoots m z.φ) :
    branchScalar P γ β hm (standard P α γ β hm) z.φ = beta α γ χ := by
  have hh := standard_spec P α γ β hm
  rw [←branch_action P α γ β hm _ hh z.φ hfix (IsUnit.mul_iff.mp hu).2 (start_one P α γ β hm),
    frobenius_cocycle P α γ β hm _ hh z r₀ hr hs hq χ hχ hw ho hd hn hz (sheet_pow P _) hu hv hfix,
    start_one,mul_one]


end BUFM.PoleProof.Fox.Kummer
end

#print axioms BUFM.PoleProof.Fox.Kummer.branch_jacobi
