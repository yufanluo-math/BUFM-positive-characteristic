import PencilKCharacters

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
variable {R E : Type u} [CommRing R] [Field E]
    {I : Type v} [Fintype I] {n : ℕ}

theorem product_power (φ : R →+* E) (hi : Injective φ) (b : E) (f g : I → E)
    {c d : R} (h₀ : IsUnit c) (h₁ : (∑ i, f i * g i) = φ c)
    (hf : ∀ t : Fin n → I, ∃ a, φ a = ∏ i, f (t i))
    (hg : ∀ t : Fin n → I, ∃ a, φ a = ∏ i, g (t i))
    (hb : φ d = b^n)
    (hk : ∀ i, ∃ a, φ a = b * g i) : Power n d := by
  choose h hh using hk
  choose a ha using hf
  have e (t : Fin n → I) : φ (wordProduct h t) = b^n * ∏ i, g (t i) := by
    simp only [wordProduct,map_prod,hh,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  refine ⟨Ideal.span (Set.range h),?_⟩
  rw [Plane.generated_power]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨t,rfl⟩
    obtain ⟨x,hx⟩ := hg t
    exact Ideal.mem_span_singleton.mpr ⟨x,hi (by rw [e,map_mul,hb,hx])⟩
  rw [Ideal.span_singleton_le_iff_mem]
  have hp : ∑ t : Fin n → I, a t * wordProduct h t = c^n*d := by
    apply hi
    rw [map_sum,map_mul,map_pow,hb,←h₁]
    have e' := Fintype.prod_sum (ι:=Fin n) (κ:=fun _ => I) (fun _ i => f i*g i)
    rw [prod_const,card_univ,Fintype.card_fin] at e'
    rw [e',sum_mul]
    apply sum_congr rfl
    intro t _
    rw [map_mul,ha,e,prod_mul_distrib,mul_left_comm,mul_comm (b^n)]
  obtain ⟨x,hx⟩ := isUnit_iff_exists_inv.mp (h₀.pow n)
  rw [show d = x*(∑ t : Fin n → I, a t * wordProduct h t) by
    rw [hp,←mul_assoc,mul_comm x,hx,one_mul]]
  exact Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun t _ =>
    Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t,rfl⟩))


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

def embed : Aₘ →+* Ωₘ :=
  Plane.point (chosen L m).embed (x L m) (y P) (by rw [y_eq,add_sub_cancel])

variable (L m) in
def evaluate : Aₘ →+* Sₘ := Plane.point (C K) X (jet Bₘ (start L m) rₘ) (by rw [rad_jet,add_sub_cancel])

@[simp] theorem embed_base (a : K) : embed P (Plane.base K m a) = (chosen L m).embed a :=
  Plane.point_base _ _ _ _ _

@[simp] theorem embed_y : embed P (Plane.y K m) = y P := Plane.point_y _ _ _ _
@[simp] theorem embed_x : embed P (Plane.x K m) = x L m := Plane.point_x _ _ _ _

@[simp] theorem eval_base (a : K) : evaluate L m (Plane.base K m a) = C K a :=
  Plane.point_base _ _ _ _ _

@[simp] theorem eval_y : evaluate L m (Plane.y K m) = jet Bₘ (start L m) rₘ :=
  Plane.point_y _ _ _ _
@[simp] theorem eval_x : evaluate L m (Plane.x K m) = X := Plane.point_x _ _ _ _

theorem eval_injective : Injective (evaluate L m) := by
  apply Plane.axis_injective
  have h : (evaluate L m).comp (AdjoinRoot.of (Plane.equation K m)) =
      Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro a
      exact (eval_base a).trans (by simp)
    exact eval_x.trans (by simp)
  rw [h]
  exact Polynomial.coe_injective _

theorem to_series (a : Aₘ) :
    (canonical P).i (embed P a) = (canonical P).j (evaluate L m a) := by
  have e : (canonical P).i.toRingHom.comp (embed P) =
      (canonical P).j.toRingHom.comp (evaluate L m) := by
    apply Plane.plane_ext
    · intro c
      simp only [RingHom.comp_apply,embed_base,eval_base,AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom]
      exact Alignment.scalar _ c
    · rw [RingHom.comp_apply,embed_x,RingHom.comp_apply,eval_x]
      exact Alignment.parameter _
    · rw [RingHom.comp_apply,embed_y,RingHom.comp_apply,eval_y]
      exact Alignment.pair _ _ _ _
  exact DFunLike.congr_fun e a

theorem embed_inj : Injective (embed P) := by
  intro a b h
  exact eval_injective ((canonical P).hj ((to_series P a).symm.trans
    (by rw [h,to_series])))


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

variable (L m)
theorem loc_unit :
    IsUnit (((algebraMap Aₘ Tₘ).comp (AdjoinRoot.of (Plane.equation K m))).comp
      (Polynomial.mapRingHom (algebraMap L K)) ((Polynomial.X:L[X])^m-1)) := by
  rw [RingHom.comp_apply,RingHom.comp_apply,map_sub,map_pow,map_one,
    Polynomial.coe_mapRingHom,Polynomial.map_X,map_sub,map_pow,map_one]
  change IsUnit (algebraMap Aₘ Tₘ (Plane.x K m^m - 1))
  have e : Plane.x K m^m - 1 = -(Plane.y K m^m) := by
    rw [←Plane.curve (R:=K) (m:=m),sub_add_cancel_left]
  rw [e,map_neg,map_pow]
  exact ((IsLocalization.Away.algebraMap_isUnit (Plane.y K m)).pow m).neg

def chart : Rₘ →+* Tₘ :=
  IsLocalization.Away.lift ((Polynomial.X:L[X])^m-1) (loc_unit L m)

theorem chart_poly (f : L[X]) : chart L m (algebraMap L[X] Rₘ f) =
    algebraMap Aₘ Tₘ (AdjoinRoot.of (Plane.equation K m) (Polynomial.map (algebraMap L K) f)) :=
  IsLocalization.Away.lift_eq _ _ _

variable {L m}
def localEmbed : Tₘ →+* Ωₘ :=
  IsLocalization.Away.lift (Plane.y K m) (g:=embed P)
    (isUnit_iff_ne_zero.mpr ((embed_y P).symm ▸ y_ne P))

theorem local_embed (a : Aₘ) : localEmbed P (algebraMap Aₘ Tₘ a) = embed P a :=
  IsLocalization.Away.lift_eq _ _ _

theorem local_inj : Injective (localEmbed P) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (Plane.y K m))]
  intro a b
  exact ⟨congrArg _,fun e => congrArg (algebraMap Aₘ Tₘ) (embed_inj P
    (by rwa [local_embed,local_embed] at e))⟩

theorem local_scale : (localEmbed P).comp (chart L m) = algebraMap Rₘ Ωₘ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ((Polynomial.X:L[X])^m-1))
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,RingHom.comp_apply,chart_poly,local_embed,Polynomial.map_C]
    change embed P (Plane.base K m (algebraMap L K a)) =
      algebraMap Rₘ Ωₘ (algebraMap L[X] Rₘ (algebraMap L L[X] a))
    rw [embed_base,←IsScalarTower.algebraMap_apply L L[X] Rₘ]
    have h := (canonical P).scalar (algebraMap L K a)
    apply (show Injective (canonical P).i from (canonical P).i.injective)
    rw [h,AlgHom.commutes,← AlgHom.commutes (canonical P).j]
    exact congrArg (canonical P).j (coord_const L m a).symm
  rw [RingHom.comp_apply,RingHom.comp_apply,chart_poly,local_embed,Polynomial.map_X]
  exact embed_x P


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

theorem full_fixed {R D F : Type u} [CommRing R] [CommRing D] [Field F]
    [Algebra R F] [CharZero F] [FaithfulSMul R F] [IsDomain D] [IsIntegrallyClosed D]
    [Algebra.IsAlgebraic R F] [IsAlgClosed F]
    (j : R →+* D) (i : D →+* F) (hi : Injective i) (h : i.comp j = algebraMap R F)
    {z : F} (hz : IsIntegral R z)
    (hf : ∀ σ : F ≃ₐ[R] F, (∀ d, σ (i d) = i d) → σ z = z) :
    ∃ d, i d = z := by
  letI := j.toAlgebra
  letI := i.toAlgebra
  haveI : IsScalarTower R D F := IsScalarTower.of_algebraMap_eq' h.symm
  haveI : FaithfulSMul D F := (faithfulSMul_iff_algebraMap_injective D F).mpr hi
  haveI : Algebra.IsAlgebraic D F := Algebra.IsAlgebraic.extendScalars (R:=R)
    (fun x y he => FaithfulSMul.algebraMap_injective R F (by
      rw [IsScalarTower.algebraMap_apply R D,he,← IsScalarTower.algebraMap_apply]))
  obtain ⟨a,b,c⟩ := Orbits.fraction (R:=D) (Ω:=F)
  haveI := (algebraMap (FractionRing D) F).charZero
  haveI := IsAlgClosure.isGalois (FractionRing D) F
  exact Orbits.fixed_integral (FractionRing D) (hz.tower_top (A:=D))
    (fun s => hf (s.restrictScalars R) s.commutes)

theorem constant_of_fix (s : Ωₘ ≃ₐ[Rₘ] Ωₘ)
    (hs : ∀ a : K, s ((chosen L m).embed a) = (chosen L m).embed a) :
    P.pr (quotient P s) = 1 := by
  change actOn (P.pr (quotient P s)) = (1 : K ≃ₐ[L] K)
  refine AlgEquiv.ext fun a => (chosen L m).embed.injective ?_
  exact (((P.equivalence GenericSets.affine_sites).surjection.constants s a).symm.trans (hs a))

theorem scale_from (s : Ωₘ ≃ₐ[Rₘ] Ωₘ) (g : P.pr.ker) (hs : quotient P s = g) :
    s (y P) = (chosen L m).embed (sheet P g) * y P := by
  unfold y
  rw [go,hs,generic_model]
  rfl

theorem fixed_descend {z : Ωₘ} (hz : IsIntegral Rₘ z)
    (hf : ∀ (s : Ωₘ ≃ₐ[Rₘ] Ωₘ) (g : P.pr.ker), quotient P s = g → sheet P g = 1 → s z = z) :
    ∃ d, localEmbed P d = z := by
  have ht := powers_le_nonZeroDivisors_of_noZeroDivisors (Plane.y_ne (k:=K) (m:=m))
  haveI : IsDomain Tₘ := IsLocalization.isDomain_of_le_nonZeroDivisors Aₘ ht
  haveI : IsIntegrallyClosed Tₘ := isIntegrallyClosed_of_isLocalization Tₘ _ ht
  haveI := (Orbits.coordinate L U).2.1
  haveI : CharZero Ωₘ := ⟨fun a b e => Nat.cast_injective (R:=K)
    ((chosen L m).embed.injective (by rwa [map_natCast,map_natCast]))⟩
  apply full_fixed (chart L m) (localEmbed P) (local_inj P) (local_scale P) hz
  intro s hs
  have h (a : Aₘ) : s (embed P a) = embed P a := by rw [←local_embed,hs]
  let g : P.pr.ker := ⟨quotient P s,constant_of_fix P s (fun c => by rw [←embed_base,h])⟩
  have he : s (y P) = y P := by rw [←embed_y,h]
  rw [scale_from P s g rfl] at he
  exact hf s g rfl ((map_eq_one_iff _ (chosen L m).embed.injective).mp
    (mul_right_cancel₀ (y_ne P) (he.trans (one_mul _).symm)))


end BUFM.PoleProof.Fox.Kummer
end

#print axioms BUFM.PoleProof.Fox.Kummer.fixed_descend
