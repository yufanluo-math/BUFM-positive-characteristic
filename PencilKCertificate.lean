import PencilKAction
import PencilFoxAffine
import Mathlib.GroupTheory.FiniteAbelian.Basic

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

structure Weight (k : Type u) [Field k] (m : ℕ) (R : Type v) [CommRing R] where
  value : k → Rˣ
  atOne : value 1 = 1
  mul : ∀ {a b}, a^m=1 → b^m=1 → value (a*b) = value a * value b

namespace Weight
variable {k : Type u} [Field k] (W : Weight k m R)
def v (a : k) : R := W.value a

@[simp] theorem v_one : W.v 1 = 1 := by rw [v,W.atOne];rfl

theorem v_mul {a b : k} (ha : a^m=1) (hb : b^m=1) : W.v (a*b) = W.v a * W.v b :=
  congrArg Units.val (W.mul ha hb)
end Weight

variable (α γ : Weight (AlgebraicClosure L) m R)
    (β : AlgebraicClosure L →+* ℂ) (hm : 2<m)

def signed (R : Type u) [CommRing R] : Fox.Action Rˣ R where
  run x t := x*t.val
  unital _ := mul_one _
  assoc _ _ _ := mul_assoc _ _ _
  add _ _ _ := add_mul .. 

structure Certificate (P : PointedLine L m) (β : K →+* ℂ) (hm : 2<m)
    (α γ : Weight K m R) (d : P.pr.ker → R) : Prop where
  lc : IsLocallyConstant d
  law : ∀ g h, d (g*h) = d g * γ.v (sheet P h) + d h
  direction : ∀ k : ZMod m, ∀ b : K, b^m=1 → β b = Compass.ray.{u} m ⟨k⟩ →
    ∀ i, d (gen P β hm (Compass.rotate k i)) = α.v b * d (gen P β hm i)

def multiplier (γ : Weight K m R) : P.pr.ker →* Rˣ where
  toFun g := γ.value (sheet P g)
  map_one' := by rw [map_one,γ.atOne]
  map_mul' g h := by rw [map_mul,γ.mul (sheet_pow P _) (sheet_pow P _)]

theorem sheet_lc : IsLocallyConstant (sheet P) := by
  letI := zero_finite P Bₘ
  have h : IsLocallyConstant (fun g : P.pr.ker => onZero P Bₘ g (start L m)) :=
    (locallyConstant (fibre U) P.identify (P.paths.fromZero Bₘ)
    (start L m)).comp_continuous continuous_subtype_val
  exact h.comp (fun v : (YCover L m).atZero => v rₘ)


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

def lift (t : R) (h : Certificate P β hm α γ d) : P.pr.ker →* Gₘ where
  toFun g := ⟨multiplier P γ g,t*d g⟩
  map_one' := by
    have e := h.law 1 1
    simp only [one_mul,map_one,Weight.v_one,mul_one] at e
    have e' : d 1 = 0 := add_left_cancel (e.symm.trans (add_zero (d 1)).symm)
    rw [map_one,e',mul_zero];rfl
  map_mul' g k := by
    rw [map_mul,h.law,mul_add,←mul_assoc]
    rfl

theorem lift_lc (t : R) (h : Certificate P β hm α γ d) :
    IsLocallyConstant (lift P α γ β hm d t h) :=
  ((sheet_lc P).prodMk h.lc).comp (fun v : K × R => (⟨γ.value v.1,t*v.2⟩ : Gₘ))

def encode (ψ : Multiplicative R →* K) : Nₘ →* K where
  toFun x := ψ (Multiplicative.ofAdd x.val.offset)
  map_one' := map_one ψ
  map_mul' x y := by
    have ey : y.val.first = 1 := y.property
    change ψ (Multiplicative.ofAdd (x.val.offset*y.val.first.val+y.val.offset)) = _
    rw [ey,Units.val_one,mul_one,ofAdd_add,map_mul]

theorem enc_order (hn : (n:R) = 0) (w : Nₘ) : encode ψ w ^ n = 1 := by
  change ψ (Multiplicative.ofAdd w.val.offset) ^ n = 1
  rw [← map_pow,← ofAdd_nsmul,nsmul_eq_mul,hn,zero_mul]
  exact map_one ψ

include β hm in
theorem on_sheet (b : K) (hb : b^m = 1) : ∃ g, sheet P g = b := by
  obtain ⟨j,-,hj⟩ := Branch.primitive.eq_pow_of_pow_eq_one
    (show β b ^ m = 1 by rw [←map_pow,hb,map_one])
  refine ⟨(Tangent.first β P hm)^j,β.injective ?_⟩
  rw [map_pow,map_pow,sheet_first,hj]

theorem towards (a : K) (ha : a^m = 1) :
    ∃ i, β a = Compass.ray.{u} m ⟨i⟩ := by
  obtain ⟨j,-,hj⟩ := Branch.primitive.eq_pow_of_pow_eq_one
    (show β a ^ m = 1 by rw [←map_pow,ha,map_one])
  refine ⟨j,?_⟩
  unfold Compass.ray
  rw [unit_eq]
  exact hj.symm.trans (Branch.Horizon.ray_nat (m:=m) j).symm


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

def Law (g : P.pr.ker) (n : ℕ) (ψ : Multiplicative R →* K)
    (α γ : Weight K m R) (r : R) (f : Aₘ) : Prop :=
  ∀ (a b : K) (ha : a^m=1) (hb : b^m=1),
    RootAction P g n (rot ha hb f) (ψ (Multiplicative.ofAdd (α.v a * γ.v b * r)))

include h in
theorem realize (hn : (n:R) = 0) (hn' : n ≠ 0) :
    ∃ f : Aₘ, f ≠ 0 ∧ Power n (algebraMap Aₘ Tₘ f) ∧
      ∀ g : P.pr.ker, sheet P g = 1 → Law P g n ψ α γ (d g) f := by
  let ρ := lift P α γ β hm d 1 h
  obtain ⟨D,ν,hi,hν⟩ := Tangent.has_orbit β P hm ρ (lift_lc P α γ β hm d 1 h)
  letI : Fintype Nₘ := Fintype.ofFinite _
  have hN : ∀ g, sheet P g = 1 → ρ g ∈ Nₘ := by
    intro g hg
    change γ.value (sheet P g) = 1
    rw [hg,γ.atOne]
  obtain ⟨z,k,f,hf,hpow,he⟩ :=
    polynomial_power P D ν Nₘ (encode ψ) ρ hν hN (enc_order ψ hn) hi hn'
  refine ⟨f,hf,hpow,?_⟩
  intro g hg a b ha hb
  obtain ⟨i,e⟩ := towards β a ha
  obtain ⟨j,rfl⟩ := on_sheet P β hm b hb
  let τ := lift P α γ β hm d (α.v a) h
  have hr : ∀ l, ρ (gen P β hm (Compass.rotate i l)) = τ (gen P β hm l) := by
    intro l
    apply Fox.Action.Affine.ext
    · change γ.value (sheet P _) = γ.value (sheet P _)
      rw [sheet_on,sheet_on P β hm l]
    · change 1 * d (gen P β hm (Compass.rotate i l)) = α.v a * d (gen P β hm l)
      rw [one_mul,h.direction i a ha e]
  let w : Nₘ := ⟨⟨1,α.v a * γ.v (sheet P j) * d g⟩,rfl⟩
  have hw : τ g * ρ j = ρ j * w.val := by
    apply Fox.Action.Affine.ext
    · change γ.value (sheet P g)*γ.value (sheet P j) = γ.value (sheet P j)*1
      rw [hg,γ.atOne,one_mul,mul_one]
    · change α.v a * d g * γ.v (sheet P j) + 1*d j =
        (1*d j)*1 + α.v a * γ.v (sheet P j) * d g
      ring
  exact mixed_root P D ν Nₘ (encode ψ) ρ hν β hm he ha i e τ
    (lift_lc P α γ β hm d (α.v a) h) hr g hg j w hw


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

theorem cast_neg (hn : (n:R) = 0) (hn' : n ≠ 0) : ((n-1:ℕ):R) = -1 := by
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn'),Nat.cast_one,hn,zero_sub]

theorem Law.delta {g : P.pr.ker} {f : Aₘ} {r : R} (H : Law P g n ψ α γ r f)
    (hn : (n:R)=0) (hn' : n ≠ 0)
    {s t : K} (hs : s^m=1) (ht : t^m=1) :
    Law P g n ψ α γ ((α.v s * γ.v t - 1)*r) (rot hs ht f * f^(n-1)) := by
  intro a b ha hb
  have h₁ : (a*s)^m = 1 := by rw [mul_pow,ha,hs,one_mul]
  have h₂ : (b*t)^m = 1 := by rw [mul_pow,hb,ht,one_mul]
  rw [map_mul,map_pow,rot_mul ha hb hs ht h₁ h₂]
  have T := (H _ _ h₁ h₂).mul ((H _ _ ha hb).pow (n-1))
  rw [←map_pow ψ,←map_mul ψ,←ofAdd_nsmul,←ofAdd_add,nsmul_eq_mul,cast_neg hn hn',
    α.v_mul ha hs,γ.v_mul hb ht] at T
  have hh : α.v a * γ.v b * ((α.v s * γ.v t - 1) * r) =
      α.v a * α.v s * (γ.v b * γ.v t) * r + -1 * (α.v a * γ.v b * r) := by ring
  rw [hh]
  exact T

def normalizer (a : K) := (α.v a * γ.v a - 1)*(γ.v a-1)

include h in
theorem corrected (hn : (n:R)=0) (hn' : n ≠ 0)
    (ho : Odd m) {a : K} (ha : a^m=1) :
    ∃ f : Aₘ, f ≠ 0 ∧ Window (-1) n f ∧
      ∀ g : P.pr.ker, sheet P g = 1 → Law P g n ψ α γ (normalizer α γ a * d g) f := by
  obtain ⟨f,hf,hp,hl⟩ := realize P α γ β hm d h ψ hn hn'
  have hx : rot (one_pow m) ha f * f^(n-1) ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ (rot_bijective (one_pow m) ha).injective).mpr hf)
      (pow_ne_zero _ hf)
  refine ⟨both ha f n,mul_ne_zero
    ((map_ne_zero_iff _ (rot_bijective ha ha).injective).mpr hx)
    (pow_ne_zero _ hx),two_chart ha hn' ho.neg_one_pow hf hp,?_⟩
  intro g hg
  have T := Law.delta P α γ ψ (Law.delta P α γ ψ (hl g hg) hn hn' (one_pow m) ha) hn hn' ha ha
  rw [α.v_one,one_mul,←mul_assoc] at T
  exact T


end BUFM.PoleProof.Fox.Kummer
end

#print axioms BUFM.PoleProof.Fox.Kummer.corrected
