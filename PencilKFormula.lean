import PencilKCertificate
import PencilCurveGalois
import Mathlib.GroupTheory.FiniteAbelian.Duality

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

omit [Fintype R] [DecidableEq R] in
theorem preserve_torsion {S : Type v} [CommRing S] [IsDomain S] [IsDomain R]
    (j : R →+* S) (hn : (n:S) ≠ 0)
    {b c : R} (hb : b^n = 1) (hc : c^n = 1) (he : j b = j c) : b = c := by
  apply Classical.byContradiction
  intro h
  have H := geom_sum₂_mul b c n
  rw [hb,hc,sub_self] at H
  have H' := congrArg j ((mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr h))
  rw [RingHom.map_geom_sum₂,he,geom_sum₂_self,map_zero] at H'
  have hn' : n ≠ 0 := by intro e;rw [e,Nat.cast_zero] at hn; exact hn rfl
  have hc' : j c ≠ 0 := by
    intro e
    have t := congrArg j hc
    rw [map_pow,e,zero_pow hn',map_one] at t
    exact zero_ne_one t
  exact mul_ne_zero hn (pow_ne_zero _ hc') H'

include hr hn in
theorem geo_torsion {b : K} (hb : b^n=1) :
    geo z b ^ Primes.norm z.v = b := by
  have ht : (n:𝓞 K ⧸ z.w) ≠ 0 := by
    intro h₀
    apply hn
    rw [←map_natCast r₀,hr,←Plane.over z,map_natCast,map_natCast]
    exact h₀
  have hn' : n ≠ 0 := by intro e;rw [e,Nat.cast_zero] at hn; exact hn rfl
  let v : 𝓞 K := ⟨b,IsIntegral.of_pow (Nat.pos_of_ne_zero hn')
    (by rw [hb];exact isIntegral_one)⟩
  let w : 𝓞 K := ⟨geo z b,IsIntegral.of_pow (Nat.pos_of_ne_zero hn')
    (by rw [←map_pow,hb,map_one];exact isIntegral_one)⟩
  have hv : v^n=1 := Subtype.ext hb
  have hw : (w^Primes.norm z.v)^n=1 := by
    rw [pow_right_comm]
    have he : w^n = 1 := Subtype.ext (show geo z b ^ n = 1 by rw [←map_pow,hb,map_one])
    rw [he,one_pow]
  obtain ⟨y,hy,h⟩ := z.frob.2 w
  have he : y = v-w^Primes.norm z.v := by
    apply Subtype.ext
    rw [h]
    exact congrArg (· - (w:K)^Primes.norm z.v) ((geo z).symm_apply_apply b)
  have hres : res z v = res z (w^Primes.norm z.v) := by
    rw [←sub_eq_zero,←map_sub,←he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
  haveI : (show Ideal (𝓞 K) from z.w).IsPrime := z.frob.1.1
  exact congrArg (fun t : 𝓞 K => (t:K)) (preserve_torsion (res z) ht hw hv hres.symm)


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

def evalS (S : Finset Fˣ) (δ₀ : Fˣ → Fˣ) : R :=
  ∑ u ∈ S, α.v (χ u) * γ.v (χ (δ₀ u))

def beta : R := evalS α γ χ univ (fun u => -u) - evalS α γ χ (univ.erase 1) Plane.δ

theorem sum_law {g : P.pr.ker} {f : Aₘ} {x : R} (H : Law P g n ψ α γ x f)
    (S : Finset Fˣ) (δ₀ : Fˣ → Fˣ) :
    RootAction P g n
      (∏ u ∈ S, Plane.turn (fun u => (χ u:K)) (coe_chi χ hχ) u (δ₀ u) f)
      (ψ (Multiplicative.ofAdd (evalS α γ χ S δ₀ * x))) := by
  rw [evalS,sum_mul,ofAdd_sum,map_prod]
  exact RootAction.prod S (fun i => H _ _ (coe_chi χ hχ i) (coe_chi χ hχ (δ₀ i)))

theorem plain_law {g : P.pr.ker} {f : Aₘ} {x : R} (H : Law P g n ψ α γ x f) :
    RootAction P g n f (ψ (Multiplicative.ofAdd x)) := by
  have e : rot (one_pow m : (1:K)^m = 1) (one_pow m) = RingHom.id _ := by
    apply Plane.plane_ext
    · intro t; simp
    · simp [rot_x]
    · simp [rot_y]
  specialize H 1 1 (one_pow m) (one_pow m)
  rw [e,RingHom.id_apply,α.v_one,γ.v_one,one_mul,one_mul] at H
  exact H

include hr hn in
theorem geo_law {g : P.pr.ker} {f : Aₘ} {x : R}
    (H : Law P (Realization.inner P (z.φ⁻¹)⁻¹ g) n ψ α γ x f)
    (hz : (n:R) = 0) :
    RootAction P g n (Plane.coeffMap (geo z).toRingEquiv.toRingHom m f ^ Primes.norm z.v)
      (ψ (Multiplicative.ofAdd x)) := by
  have hψ : ψ (Multiplicative.ofAdd x) ^ n = 1 := by
    rw [←map_pow,←ofAdd_nsmul,nsmul_eq_mul,hz,zero_mul]
    exact map_one ψ
  rw [←geo_torsion z r₀ hr hn hψ]
  exact (RootAction.coeff P (z.φ⁻¹) (plain_law P α γ ψ H)).pow _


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

theorem word_ne_zero {f : Aₘ} (hf : f ≠ 0) :
    jacobiWord (fun u => (χ u:K)) (coe_chi χ hχ) n (Primes.norm z.v) f
      (Plane.coeffMap (geo z).toRingEquiv.toRingHom m f) ≠ 0 := by
  have h₁ : Plane.coeffMap (geo z).toRingEquiv.toRingHom m f ≠ 0 :=
    (map_ne_zero_iff _ (cmap_inj _ m (geo z).injective)).mpr hf
  have h₂ (u v : Fˣ) : Plane.turn (fun u => (χ u:K)) (coe_chi χ hχ) u v f ≠ 0 :=
    (map_ne_zero_iff _ (rot_bijective (coe_chi χ hχ u) (coe_chi χ hχ v)).injective).mpr hf
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h₁)
    (prod_ne_zero_iff.mpr (fun u _ => h₂ u (Plane.δ u))))
    (pow_ne_zero _ (prod_ne_zero_iff.mpr (fun u _ => h₂ u (-u))))

include hχ hr hs hq hw ho hd hn in
theorem weight_law {g : P.pr.ker} {f : Aₘ} {x y : R}
    (hg : sheet P g = 1) (hf : f ≠ 0) (hW : Window (-1) n f)
    (H : Law P g n ψ α γ x f)
    (H' : Law P (Realization.inner P (z.φ⁻¹)⁻¹ g) n ψ α γ y f)
    (hz : (n:R) = 0) :
    ψ (Multiplicative.ofAdd (y - beta α γ χ * x)) = 1 := by
  have hn' : n ≠ 0 := by intro e;rw [e,Nat.cast_zero] at hn; exact hn rfl
  have h₁ := geo_law P α γ ψ z r₀ hr hn H' hz
  have h₂ := sum_law P α γ ψ χ hχ H (univ.erase 1) Plane.δ
  have h₃ := sum_law P α γ ψ χ hχ H univ (fun u => -u)
  have e := RootAction.trivial P ((h₁.mul h₂).mul (h₃.pow (n-1)))
    hg hn' (word_ne_zero z χ hχ hf) (galois_beta z r₀ hr hs hq χ hχ hw ho hd hn hf hW)
  rw [←map_pow ψ,←map_mul ψ,←map_mul ψ,←ofAdd_nsmul,←ofAdd_add,←ofAdd_add,
    nsmul_eq_mul,cast_neg hz hn'] at e
  have H₀ : y - beta α γ χ * x = y + evalS α γ χ (univ.erase 1) Plane.δ * x +
      -1 * (evalS α γ χ univ (fun u => -u) * x) := by
    unfold beta
    ring
  rw [H₀]
  exact e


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

variable (L) in
theorem detect (t : R) (e : ∀ ψ : Multiplicative R →* K, ψ (Multiplicative.ofAdd t) = 1) :
    t = 0 := by
  apply Classical.byContradiction
  intro ht
  have hv : Multiplicative.ofAdd t ≠ 1 := ht
  obtain ⟨f,hf⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative R) K hv
  exact hf (Units.ext (e ((Units.coeHom K).comp f)))

include h hχ hr hs hq hw ho hd hn in
theorem kernel_weighted (hz : (n:R)=0) {a : K} (ha : a^m=1)
    (g : P.pr.ker) (hg : sheet P g = 1) :
    normalizer α γ a *
      (d (Realization.inner P z.φ g) - beta α γ χ * d g) = 0 := by
  apply detect L
  intro φ
  have hn' : n ≠ 0 := by intro e;rw [e,Nat.cast_zero] at hn; exact hn rfl
  obtain ⟨f,hf,hW,hL⟩ := corrected P α γ β hm d h φ hz hn' ho ha
  have E := weight_law P α γ φ z r₀ hr hs hq χ hχ hw ho hd hn hg hf hW
    (hL g hg) (hL _ (kernel_stable P g hg z.φ⁻¹)) hz
  rw [inv_inv] at E
  rw [mul_sub,mul_left_comm (normalizer α γ a) (beta α γ χ)]
  exact E

/- Geometric origin fixed at zero. With the right cocycle convention,
   the torsor class below transforms by arithmetic Frobenius. -/
include h hχ hr hs hq hw ho hd hn in
theorem kernel_formula (hz : (n:R)=0) {a : K} (ha : a^m=1)
    (hu : IsUnit (normalizer α γ a))
    (g : P.pr.ker) (hg : sheet P g = 1) :
    d (Realization.inner P z.φ g) = beta α γ χ * d g := by
  have e := kernel_weighted P α γ β hm d h z r₀ hr hs hq χ hχ hw ho hd hn hz ha g hg
  exact sub_eq_zero.mp (hu.mul_left_cancel (e.trans (mul_zero _).symm))


end BUFM.PoleProof.Fox.Kummer
end

#print axioms BUFM.PoleProof.Fox.Kummer.kernel_formula
