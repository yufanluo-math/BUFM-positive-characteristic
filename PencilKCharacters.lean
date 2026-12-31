import PencilKMotion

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
variable {G : Type u} [Group G] [Finite G] (ν : G → A.atZero)
    (N : Subgroup G) [Fintype N] (χ : N →* AlgebraicClosure L)

theorem diagonal {R T E : Type u} [CommRing R] [CommRing T] [Algebra R T]
    [Field E] [Algebra R E] (D : OpenLine.Diagonal R T) (φ ψ : T →ₐ[R] E) :
    ∑ q ∈ D.pairs, φ q.1 * ψ q.2 = if φ = ψ then 1 else 0 := by
  split_ifs with h
  · subst ψ
    simp only [← map_mul,← map_sum,D.unit,map_one]
  have he : ∃ a, φ a ≠ ψ a := by
    by_contra! hh
    exact h (AlgHom.ext hh)
  obtain ⟨a,ha⟩ := he
  let f := Algebra.TensorProduct.lift φ ψ (fun _ _ => Commute.all _ _)
  have h := congrArg f (D.annihilate a)
  simp only [f,map_zero,map_sub,map_mul,map_sum,Algebra.TensorProduct.lift_tmul,
    map_one,one_mul,mul_one] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ha.symm)

def eigen (u : G) (a : A.A) : Ωₘ :=
  ∑ w : N, (chosen L m).embed (χ w⁻¹) * Tangent.generic P A (ν (u*w.val)) a

def germ (u : G) (a : A.A) : Sₘ :=
  ∑ w : N, C K (χ w⁻¹) * jet A (ν (u*w.val)) a

theorem matched (u : G) (a : A.A) :
    (canonical P).i (eigen P A ν N χ u a) = (canonical P).j (germ A ν N χ u a) := by
  simp only [eigen,germ,map_sum,map_mul,Alignment.pair,Alignment.scalar]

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
variable {G : Type u} [Group G] [Finite G] (ν : G → A.atZero)
    (N : Subgroup G) [Fintype N] (χ : N →* AlgebraicClosure L)

def dual : N →* K where
  toFun w := χ w⁻¹
  map_one' := by rw [inv_one,map_one]
  map_mul' a b := by rw [mul_inv_rev,map_mul,mul_comm]

theorem pairing (hi : Injective ν) (D : OpenLine.Diagonal Rₘ A.A) :
    ∑ q ∈ D.pairs, eigen P A ν N χ 1 q.1 * eigen P A ν N (dual N χ) 1 q.2 = Fintype.card N := by
  let a := fun w : N => (chosen L m).embed (χ w)
  let φ := fun w : N => Tangent.generic P A (ν w.val)
  have e (v w : N) : ∑ q ∈ D.pairs, (a v⁻¹ * φ v q.1) * (a w * φ w q.2) =
      if v=w then 1 else 0 := by
    have h : φ v = φ w ↔ v=w :=
      ((Tangent.generic P A).injective.comp (hi.comp Subtype.val_injective)).eq_iff
    simp_rw [mul_mul_mul_comm (a v⁻¹) _ (a w)]
    rw [←Finset.mul_sum,diagonal,h]
    split_ifs with h'
    · subst w
      unfold a
      rw [mul_one,←map_mul,←map_mul,inv_mul_cancel,map_one,map_one]
    rw [mul_zero]
  have h (w : N) : (dual N χ) w⁻¹ = χ w := congrArg χ (inv_inv _)
  simp only [eigen,one_mul,h,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold a φ at e
  simp_rw [Finset.sum_comm (s:=D.pairs),e]
  simp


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
variable {G : Type u} [Group G] [Finite G] (ν : G → A.atZero)
    (N : Subgroup G) [Fintype N] (χ : N →* AlgebraicClosure L)

theorem eigen_integral (u : G) (a : A.A) : IsIntegral Rₘ (eigen P A ν N χ u a) := by
  refine IsIntegral.sum _ fun w _ => ?_
  have hc : IsIntegral Rₘ ((chosen L m).embed (χ w⁻¹)) := by
    refine IsIntegral.of_pow (orderOf_pos w⁻¹) ?_
    rw [←map_pow,←map_pow,pow_orderOf_eq_one,map_one,map_one]
    exact isIntegral_one
  exact hc.mul ((Algebra.IsIntegral.isIntegral (R:=Rₘ) a).map _)

theorem germ_shift (u : G) (w : N) (a : A.A) :
    germ A ν N χ (u*w.val) a = C K (χ w) * germ A ν N χ u a := by
  unfold germ
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft w) _ _ (fun v => ?_)
  change C K (χ v⁻¹) * jet A (ν ((u*w.val)*v.val)) a =
    C K (χ w) * (C K (χ (w*v)⁻¹) * jet A (ν (u*(w*v).val)) a)
  rw [←mul_assoc (C K (χ w)),←map_mul,mul_inv_rev,map_mul χ,
    mul_left_comm (χ w),←map_mul χ w,mul_inv_cancel,map_one,mul_one,mul_assoc]
  rfl

theorem germ_add {f h : N → Sₘ} (g : P.pr.ker) (e : ∀ w : N, Moves P g (f w) (h w))
    (c : N → K) :
    Moves P g (∑ w, C K (c w) * f w) (∑ w, C K (c w) * h w) :=
  Moves.sum _ (fun w => (Moves.scalar g (c w)).mul (e w))

variable (ρ : P.pr.ker →* G) (hν : follows P A ρ ν)
include hν in
theorem germ_move (g : P.pr.ker) (u : G) (a : A.A) :
    Moves P g (germ A ν N χ u a) (germ A ν N χ (ρ g*u) a) := by
  refine Moves.sum _ fun w => (Moves.scalar g _).mul ?_
  rw [mul_assoc,←hν]
  exact Moves.jet_move A (P:=P) g _ _

include hν in
theorem eigen_move (s : Ωₘ ≃ₐ[Rₘ] Ωₘ) (g : P.pr.ker) (hs : quotient P s = g)
    (u : G) (a : A.A) : s (eigen P A ν N χ u a) = eigen P A ν N χ (ρ g*u) a := by
  obtain ⟨v,hv,h⟩ := germ_move P A ν N χ ρ hν g u a
  have he : v = eigen P A ν N χ u a :=
    (canonical P).i.injective (hv.trans (matched P A ν N χ u a).symm)
  rw [he] at h
  exact (canonical P).i.injective ((h s hs).trans (matched P A ν N χ _ a).symm)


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
variable {G : Type u} [Group G] [Finite G] (ν : G → A.atZero)
    (N : Subgroup G) [Fintype N] (χ : N →* AlgebraicClosure L)
variable (ρ : P.pr.ker →* G) (hν : Tangent.follows P A ρ ν)
    (β : AlgebraicClosure L →+* ℂ) (hm : 2<m)

include hν in
theorem germ_rotated (b : K) (hb : b^m = 1) (k : ZMod m) (e : β b = Compass.ray.{u} m ⟨k⟩)
    (τ : P.pr.ker →* G) (hτ : IsLocallyConstant τ)
    (hr : ∀ i, ρ (gen P β hm (Compass.rotate k i)) = τ (gen P β hm i))
    (g : P.pr.ker) (u : G) (w : N) (hw : τ g * u = u*w.val) (a : A.A) :
    Moves P g (rescale b (germ A ν N χ u a))
      (C K (χ w) * rescale b (germ A ν N χ u a)) := by
  have h : Moves P g (rescale b (germ A ν N χ u a)) (rescale b (germ A ν N χ (τ g*u) a)) := by
    simp only [germ,map_sum,map_mul,measure]
    refine Moves.sum _ fun t => (Moves.scalar g _).mul ?_
    rw [mul_assoc]
    exact orbit_spin P A β hm ρ ν hν b hb k e τ hτ hr g _ a
  rwa [hw,germ_shift,map_mul,measure] at h

include hν in
theorem germ_twisted (g : P.pr.ker) (d : GK L)
    (w : N) (hw : ρ (inner P d⁻¹ g) = w.val) (a : A.A) :
    let δ := (actOn d).toRingEquiv.toRingHom
    Moves P g (PowerSeries.map δ (germ A ν N χ 1 a))
      (C K (δ (χ w)) * PowerSeries.map δ (germ A ν N χ 1 a)) := by
  let δ := (actOn d).toRingEquiv.toRingHom
  have h : Moves P g (PowerSeries.map δ (germ A ν N χ 1 a))
      (PowerSeries.map δ (germ A ν N χ (1*w.val) a)) := by
    simp only [germ,map_sum,map_mul,PowerSeries.map_C]
    refine Moves.sum _ fun t => (Moves.scalar g _).mul ?_
    rw [one_mul,one_mul,←hw]
    exact orbit_galois P A ρ ν hν g d _ a
  rwa [germ_shift,map_mul,PowerSeries.map_C] at h

include hν in
theorem eigen_scalar (s : Ωₘ ≃ₐ[Rₘ] Ωₘ) (g : P.pr.ker) (hs : quotient P s = g)
    (w : N) (hw : ρ g = w.val) (a : A.A) :
    s (eigen P A ν N χ 1 a) = (chosen L m).embed (χ w) * eigen P A ν N χ 1 a := by
  rw [eigen_move P A ν N χ ρ hν s g hs,hw,mul_one,←one_mul w.val]
  apply (show Injective (canonical P).i from (canonical P).i.injective)
  rw [matched,germ_shift,map_mul,map_mul,Alignment.scalar,matched]


end BUFM.PoleProof.Fox.Kummer
end

#print axioms BUFM.PoleProof.Fox.Kummer.germ_rotated
