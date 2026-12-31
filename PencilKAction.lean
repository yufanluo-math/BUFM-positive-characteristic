import PencilKWindow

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
variable {n : ℕ} {g : P.pr.ker} {f f' : Plane.RingAt (AlgebraicClosure L) m}
    {c d : AlgebraicClosure L}

def RootAction (P : PointedLine L m) (g : P.pr.ker) (n : ℕ) (f : Aₘ) (c : K) : Prop :=
  ∃ t : Ωₘ, t^n = embed P f ∧
    ∀ s : Ωₘ ≃ₐ[Rₘ] Ωₘ, quotient P s = g → s t = (chosen L m).embed c * t

theorem geo_scale {s : Ωₘ ≃ₐ[Rₘ] Ωₘ} (hs : quotient P s = g) (a : K) :
    s ((chosen L m).embed a) = (chosen L m).embed a := by
  have h : s ((chosen L m).embed a) = (chosen L m).embed (actOn (P.pr (quotient P s)) a) :=
    (P.equivalence GenericSets.affine_sites).surjection.constants s a
  rw [h,hs,show P.pr g.val = 1 from g.property]
  rfl

theorem geo_rot {s : Ωₘ ≃ₐ[Rₘ] Ωₘ} (hs : quotient P s = g)
    {b : K} (hb : b^m=1) (he : sheet P g = b) (f : Aₘ) :
    s (embed P f) = embed P (Plane.rot (one_pow m) hb f) := by
  have h : s.toRingEquiv.toRingHom.comp (embed P) =
      (embed P).comp (Plane.rot (one_pow m) hb) := by
    apply Plane.plane_ext
    · intro a
      rw [RingHom.comp_apply,RingHom.comp_apply,rot_base,embed_base]
      exact geo_scale P hs _
    · rw [RingHom.comp_apply,RingHom.comp_apply,rot_x,map_one,one_mul,embed_x]
      exact s.commutes _
    rw [RingHom.comp_apply,RingHom.comp_apply,rot_y,map_mul,embed_y,embed_base,←he]
    exact scale_from P s g hs
  exact DFunLike.congr_fun h f

theorem geo_eval {s : Ωₘ ≃ₐ[Rₘ] Ωₘ} (hs : quotient P s = g) (hg : sheet P g = 1)
    (f : Aₘ) : s (embed P f) = embed P f := by
  have h : Plane.rot (R:=K) (one_pow m) (one_pow m) = RingHom.id _ := by
    apply Plane.plane_ext <;> simp
  rw [geo_rot P hs (one_pow m) hg,h,RingHom.id_apply]

namespace RootAction
variable {P}
theorem mul (h : RootAction P g n f c) (h' : RootAction P g n f' d) :
    RootAction P g n (f*f') (c*d) := by
  obtain ⟨t,ht,e⟩ := h
  obtain ⟨t',ht',e'⟩ := h'
  exact ⟨t*t',by rw [mul_pow,ht,ht',map_mul],fun s hs => by
    rw [map_mul,e _ hs,e' _ hs,map_mul,mul_mul_mul_comm]⟩

theorem pow (h : RootAction P g n f c) (k : ℕ) : RootAction P g n (f^k) (c^k) := by
  obtain ⟨t,ht,e⟩ := h
  exact ⟨t^k,by rw [←pow_mul,mul_comm, pow_mul,ht,map_pow],fun s hs => by
    rw [map_pow,e _ hs,mul_pow,map_pow]⟩

theorem prod {I : Type v} (T : Finset I) {f : I → Aₘ} {c : I → K}
    (h : ∀ i, RootAction P g n (f i) (c i)) :
    RootAction P g n (∏ i ∈ T, f i) (∏ i ∈ T, c i) := by
  choose t ht he using h
  refine ⟨∏ i ∈ T, t i,?_,fun s hs => ?_⟩
  · rw [←Finset.prod_pow,map_prod]
    exact Finset.prod_congr rfl (fun i _ => ht i)
  simp only [map_prod,fun i => he i s hs,prod_mul_distrib]

end RootAction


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
variable {n : ℕ} {g : P.pr.ker} {f f' : Plane.RingAt (AlgebraicClosure L) m}
    {c d : AlgebraicClosure L}

theorem geo_root {s : Ωₘ ≃ₐ[Rₘ] Ωₘ} (hs : quotient P s = g)
    (a : Ωₘ) (ha : a^n=1) (hn : n ≠ 0) : s a=a := by
  letI := (chosen L m).embed.toAlgebra
  have hi : IsIntegral K a := IsIntegral.of_pow (Nat.pos_of_ne_zero hn)
    (by rw [ha];exact isIntegral_one)
  obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k:=K) («K»:=integralClosure K Ωₘ)).surjective ⟨a,hi⟩
  rw [←show (chosen L m).embed c = a from congrArg Subtype.val hc]
  exact geo_scale P hs _

theorem RootAction.trivial (h : RootAction P g n f c)
    (hg : sheet P g = 1) (hn : n ≠ 0) (hf : f ≠ 0)
    (hp : ∃ a, a^n=f) : c=1 := by
  obtain ⟨t,ht,e⟩ := h
  obtain ⟨a,ha⟩ := hp
  obtain ⟨s,hs⟩ := onto P g
  have h₀ := (map_ne_zero_iff _ (embed_inj P)).mpr hf
  have h₁ : embed P a ^ n ≠ 0 := by rwa [←map_pow,ha]
  have h₂ : (t / embed P a) ^ n = 1 := by rw [div_pow,ht,div_eq_iff h₁,one_mul,←map_pow,ha]
  have h₃ := geo_root P hs _ h₂ hn
  rw [map_div₀,geo_eval P hs hg,e _ hs,mul_div_assoc] at h₃
  have hnz := (IsUnit.of_pow_eq_one h₂ hn).ne_zero
  exact (map_eq_one_iff _ (chosen L m).embed.injective).mp
    (mul_right_cancel₀ hnz (h₃.trans (one_mul _).symm))

theorem atOrigin_y (d : GK L) {s : Ωₘ ≃ₐ[Rₘ] Ωₘ} (hs : quotient P s = P.sections.zero d) :
    s (y P) = y P := by
  have h := ((P.equivalence GenericSets.affine_sites).T Bₘ).zero d (start L m) rₘ
  have h' : onZero P Bₘ (P.sections.zero d) (start L m) = start L m := by
    refine AdjoinRoot.algHom_ext ?_
    exact h.symm.trans (by rw [start_val,map_one]; exact (start_val _ _).symm)
  unfold y
  rw [go,hs,h']

theorem atOrigin_coeff (u : GK L) {s : Ωₘ ≃ₐ[Rₘ] Ωₘ} (hs : quotient P s = P.sections.zero u)
    (f : Aₘ) :
    s (embed P f) = embed P (coeffMap (actOn u).toRingEquiv.toRingHom m f) := by
  have h : s.toRingEquiv.toRingHom.comp (embed P) =
      (embed P).comp (coeffMap (actOn u).toRingEquiv.toRingHom m) := by
    apply Plane.plane_ext
    · intro a
      rw [RingHom.comp_apply,RingHom.comp_apply,coeffMap_base,embed_base,embed_base]
      have he : s ((chosen L m).embed a) = (chosen L m).embed (actOn (P.pr (quotient P s)) a) :=
        (P.equivalence GenericSets.affine_sites).surjection.constants s a
      rw [hs,P.sections.proj] at he
      exact he
    · rw [RingHom.comp_apply,RingHom.comp_apply,coeffMap_x,embed_x]
      exact s.commutes _
    rw [RingHom.comp_apply,RingHom.comp_apply,coeffMap_y,embed_y]
    exact atOrigin_y P u hs
  exact DFunLike.congr_fun h f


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
variable {n : ℕ} {g : P.pr.ker} {f f' : Plane.RingAt (AlgebraicClosure L) m}
    {c d : AlgebraicClosure L}

theorem conjugated {s t : Ωₘ ≃ₐ[Rₘ] Ωₘ} {u : GK L} (ht : quotient P t = P.sections.zero u)
    (hs : quotient P s = g) :
    quotient P (t⁻¹ * s * t) = (inner P u⁻¹ g).val := by
  rw [map_mul,map_mul,map_inv,hs,ht,inner_formula,map_inv,inv_inv]

theorem kernel_stable (g : P.pr.ker) (hg : sheet P g = 1) (u : GK L) :
    sheet P (inner P u⁻¹ g) = 1 := by
  obtain ⟨s,hs⟩ := onto P g
  obtain ⟨t,ht⟩ := onto P (P.sections.zero u)
  have h : s (y P) = y P := by rw [scale_from P s g hs,hg,map_one,one_mul]
  have he : (t⁻¹*s*t) (y P) = y P := by
    rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,atOrigin_y P u ht,h]
    exact t.symm_apply_eq.mpr (atOrigin_y P u ht).symm
  rw [scale_from P _ _ (conjugated P ht hs)] at he
  exact (map_eq_one_iff _ (chosen L m).embed.injective).mp
    (mul_right_cancel₀ (y_ne P) (he.trans (one_mul _).symm))

theorem RootAction.coeff (u : GK L) (h : RootAction P (inner P u⁻¹ g) n f c) :
    RootAction P g n (coeffMap (actOn u).toRingEquiv.toRingHom m f) (actOn u c) := by
  obtain ⟨z,hz,e⟩ := h
  obtain ⟨t,ht⟩ := onto P (P.sections.zero u)
  refine ⟨t z,by rw [←map_pow,hz,atOrigin_coeff P u ht],fun s hs => ?_⟩
  have he : t ((chosen L m).embed c) = (chosen L m).embed (actOn (P.pr (quotient P t)) c) :=
    (P.equivalence GenericSets.affine_sites).surjection.constants t c
  rw [ht,P.sections.proj] at he
  have hh := e _ (conjugated P ht hs)
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply] at hh
  rw [←he,←map_mul,←hh]
  exact (t.apply_symm_apply _).symm

theorem spin_eval (a : K) (ha : a^m=1) (f : Aₘ) :
    rescale a (evaluate L m f) = evaluate L m (Plane.rot ha (one_pow m) f) := by
  have h : (rescale a).comp (evaluate L m) = (evaluate L m).comp (Plane.rot ha (one_pow m)) := by
    apply Plane.plane_ext
    · intro b
      rw [RingHom.comp_apply,RingHom.comp_apply,rot_base,eval_base,measure]
    · rw [RingHom.comp_apply,RingHom.comp_apply,rot_x,eval_x,map_mul,eval_x,eval_base,rescale_X]
    rw [RingHom.comp_apply,RingHom.comp_apply,rot_y,map_one,one_mul,eval_y,root_invariant a ha]
  exact DFunLike.congr_fun h f

theorem rot_mul {a b a' b' : K} (ha : a^m=1) (hb : b^m=1) (ha' : a'^m=1) (hb' : b'^m=1)
    (h₁ : (a*a')^m=1) (h₂ : (b*b')^m=1) (f : Aₘ) :
    Plane.rot ha hb (Plane.rot ha' hb' f) = Plane.rot h₁ h₂ f := by
  have he : (Plane.rot ha hb).comp (Plane.rot ha' hb') = Plane.rot h₁ h₂ := by
    apply Plane.plane_ext
    · intro c;rw [RingHom.comp_apply,rot_base,rot_base,rot_base]
    · rw [RingHom.comp_apply,rot_x,map_mul,rot_base,rot_x,rot_x,map_mul,mul_left_comm,mul_assoc]
    rw [RingHom.comp_apply,rot_y,map_mul,rot_base,rot_y,rot_y,map_mul,mul_left_comm,mul_assoc]
  exact DFunLike.congr_fun he f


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
variable {n : ℕ} {g : P.pr.ker} {f f' : Plane.RingAt (AlgebraicClosure L) m}
    {c d : AlgebraicClosure L}

theorem of_moves {t : Sₘ}
    (ht : t^n = evaluate L m f) (h : Moves P g t (C K c*t)) :
    RootAction P g n f c := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,?_,fun s hs => ?_⟩
  · apply (show Injective (canonical P).i from (canonical P).i.injective)
    rw [map_pow,ha,←map_pow,ht,to_series]
  apply (show Injective (canonical P).i from (canonical P).i.injective)
  rw [h s hs,map_mul,map_mul,Alignment.scalar,ha]

theorem root_fixed (g : P.pr.ker) (hg : sheet P g = 1) (k : ℕ) :
    Moves P g (jet Bₘ (start L m) rₘ ^ k) (jet Bₘ (start L m) rₘ ^ k) := by
  refine ⟨(y P)^k,?_,fun s hs => ?_⟩
  · unfold y;rw [map_pow,Alignment.pair,map_pow]
  rw [map_pow,scale_from P s g hs,hg,map_one,one_mul]
  unfold y
  rw [map_pow,Alignment.pair,map_pow]

theorem ordinary_root {a b : K} (ha : a^m=1) (hb : b^m=1)
    (g : P.pr.ker) (hg : sheet P g = 1) {t : Sₘ} {k : ℕ}
    (he : evaluate L m (Plane.rot (one_pow m) hb f) = (t * jet Bₘ (start L m) rₘ ^k)^n)
    (h : Moves P g (rescale a t) (C K c * rescale a t)) :
    RootAction P g n (Plane.rot ha hb f) c := by
  have he' := congrArg (rescale a) he
  rw [spin_eval a ha,rot_mul ha (one_pow m) (one_pow m) hb
    (by rw [mul_one,ha]) (by rw [one_mul,hb])] at he'
  simp only [mul_one,one_mul,map_pow,map_mul,root_invariant a ha] at he'
  have hh := h.mul (root_fixed P g hg k)
  rw [mul_assoc] at hh
  exact of_moves P he'.symm hh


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
variable {G : Type u} [Group G] [Finite G] (ν : G → A.atZero)
    (N : Subgroup G) [Fintype N] (χ : N →* AlgebraicClosure L)
    (ρ : P.pr.ker →* G) (hν : Tangent.follows P A ρ ν)
    (hN : ∀ g : P.pr.ker, sheet P g = 1 → ρ g ∈ N)
    {n : ℕ} (hn : ∀ w : N, χ w ^ n = 1)
variable (β : AlgebraicClosure L →+* ℂ) (hm : 2<m)
    {f : Plane.RingAt (AlgebraicClosure L) m} {k : ℕ} {z : A.A}
    (hf : embed P f = (eigen P A ν N χ 1 z * y P ^ k)^n)

include hf hν in
theorem root_adjust (h : P.pr.ker) :
    evaluate L m (Plane.rot (one_pow m) (sheet_pow P h) f) =
      (C K (sheet P h ^k) * germ A ν N χ (ρ h) z * jet Bₘ (start L m) rₘ ^k)^n := by
  obtain ⟨s,hs⟩ := onto P h
  have ht := geo_rot P hs (sheet_pow P h) rfl f
  rw [hf,map_pow,map_mul,eigen_move P A ν N χ ρ hν s h hs,mul_one,map_pow,scale_from P s h hs,
    mul_pow _ (y P) k,mul_left_comm (eigen P A ν N χ (ρ h) z),←mul_assoc,←map_pow] at ht
  apply (canonical P).hj
  rw [←to_series,←ht,map_pow,map_mul,map_mul,matched,Alignment.scalar,map_pow (canonical P).i,
    show (canonical P).i (y P) = _ from Alignment.pair _ Bₘ (start L m) rₘ]
  simp only [map_pow,map_mul]

include hf hν in
theorem mixed_root
    {a : K} (ha : a^m=1) (i : ZMod m) (e : β a = Compass.ray.{u} m ⟨i⟩)
    (τ : P.pr.ker →* G) (hτ : IsLocallyConstant τ)
    (hr : ∀ j, ρ (gen P β hm (Compass.rotate i j)) = τ (gen P β hm j))
    (g : P.pr.ker) (hg : sheet P g = 1) (h : P.pr.ker) (w : N)
    (hw : τ g * ρ h = ρ h * w.val) :
    RootAction P g n (Plane.rot ha (sheet_pow P h) f) (χ w) := by
  have ht := germ_rotated P A ν N χ ρ hν β hm a ha i e τ hτ hr g (ρ h) w hw z
  have hs := (Moves.scalar g (sheet P h ^ k)).mul ht
  refine ordinary_root P ha (sheet_pow P h) g hg (root_adjust P A ν N χ ρ hν hf h) ?_
  rw [map_mul,measure,mul_left_comm]
  exact hs


end BUFM.PoleProof.Fox.Kummer
end

#print axioms BUFM.PoleProof.Fox.Kummer.mixed_root
