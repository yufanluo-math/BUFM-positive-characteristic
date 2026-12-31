import PencilKBranch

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

theorem rad_const (x : (YCover L m).atZero) : x rₘ ^m = 1 := by
  rw [←map_pow,satisfies]
  refine (x.commutes (discRad L m)).trans ?_
  change centre L m (discRad L m) = 1
  rw [discRad,map_sub,map_pow,map_one]
  change 1 - (poly L m Polynomial.X)^m = _
  rw [poly_X,zero_pow (NeZero.ne m),sub_zero]

variable (L m)
def start : (YCover L m).atZero := by
  refine evaluate 1 (z:=discRad L m) (d:=m) ?_
  change (1:K)^m = centre L m (discRad L m)
  rw [discRad,map_sub,map_pow,map_one]
  change (1:K)^m = 1 - (poly L m Polynomial.X)^m
  rw [poly_X,zero_pow (NeZero.ne m),sub_zero,one_pow]

theorem start_val : start L m rₘ = 1 := evaluate_apply _ _
variable {L m}

theorem rad_jet (x : (YCover L m).atZero) :
    jet Bₘ x rₘ ^m = 1-(PowerSeries.X:Sₘ)^m := by
  rw [←map_pow,satisfies]
  refine (jet_right Bₘ x (discRad L m)).trans ?_
  change coord L m (discRad L m) = _
  rw [discRad,map_sub,map_pow,map_one,coord_X]

theorem rad_identity (a b : Sₘ) (h : a^m=b^m)
    (hc : PowerSeries.constantCoeff K a = PowerSeries.constantCoeff K b)
    (hu : PowerSeries.constantCoeff K b ≠ 0) : a=b := by
  let t := ∑ i ∈ Finset.range m, a^i * b^(m-1-i)
  have ht : t * (a-b) = 0 := (geom_sum₂_mul a b m).trans (sub_eq_zero.mpr h)
  have hn : t ≠ 0 := by
    intro e
    have h' := congrArg (PowerSeries.constantCoeff K) e
    simp only [t,map_sum,map_mul,map_pow,hc,←pow_add,map_zero] at h'
    rw [Finset.sum_congr (s₂:=Finset.range m) (g:=fun _ => PowerSeries.constantCoeff K b ^ (m-1))
      rfl (fun i hi => congrArg _ (by have := Finset.mem_range.mp hi;omega)),
      Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h'
    exact mul_ne_zero (NeZero.ne (m:K)) (pow_ne_zero _ hu) h'
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hn)

theorem rad_model (x : (YCover L m).atZero) :
    jet Bₘ x rₘ = PowerSeries.C K (x rₘ) * jet Bₘ (start L m) rₘ := by
  apply rad_identity (m:=m)
  · rw [rad_jet,mul_pow,←map_pow,rad_const,map_one,one_mul,rad_jet]
  · rw [map_mul,PowerSeries.constantCoeff_C,jet_zero,jet_zero,start_val,mul_one]
  rw [map_mul,PowerSeries.constantCoeff_C,jet_zero,start_val,mul_one]
  exact (IsUnit.of_pow_eq_one (rad_const x) (NeZero.ne m)).ne_zero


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

def y : Ωₘ := Tangent.generic P Bₘ (start L m) rₘ
def x (L : Type u) [Field L] [NumberField L] (m : ℕ) [NeZero m] : Ωₘ :=
  algebraMap Rₘ Ωₘ (parameter U)

theorem y_eq : y P ^ m = 1 - x L m ^m := by
  unfold y
  rw [←map_pow,satisfies]
  refine ((Tangent.generic P Bₘ _).commutes (discRad L m)).trans ?_
  rw [discRad,map_sub,map_pow,map_one]
  rfl

theorem y_ne : y P ≠ 0 := by
  intro h
  have e := (canonical P).pair Bₘ (start L m) rₘ
  rw [show Tangent.generic P Bₘ (start L m) rₘ = 0 from h,map_zero,eq_comm] at e
  have h₀ := congrArg (PowerSeries.constantCoeff K) ((canonical P).hj (e.trans (map_zero _).symm))
  rw [jet_zero,start_val,map_zero] at h₀
  exact one_ne_zero h₀

theorem generic_model (u : (YCover L m).atZero) :
    Tangent.generic P Bₘ u rₘ = (chosen L m).embed (u rₘ) * y P := by
  let e := canonical P
  apply (show Injective e.i from e.i.injective)
  unfold y
  rw [e.pair,rad_model,map_mul,map_mul,e.scalar,e.pair]

theorem geometric_value (g : P.pr.ker) (u : (YCover L m).atZero) :
    onZero P Bₘ g u rₘ = u rₘ * onZero P Bₘ g (start L m) rₘ := by
  obtain ⟨s,hs⟩ := onto P g.val
  have h := (P.equivalence GenericSets.affine_sites).surjection.constants s (u rₘ)
  change s ((chosen L m).embed (u rₘ)) = (chosen L m).embed (actOn (P.pr (quotient P s)) (u rₘ)) at h
  rw [hs,show P.pr g.val = 1 from g.prop] at h
  have e : s (y P) = (chosen L m).embed (onZero P Bₘ g (start L m) rₘ) * y P := by
    rw [←generic_model]
    exact (go P Bₘ s _ _).trans (by rw [hs])
  have he := go P Bₘ s u rₘ
  rw [hs,generic_model,generic_model,map_mul,h,e,←mul_assoc] at he
  apply (chosen L m).embed.injective
  rw [map_mul]
  exact mul_right_cancel₀ (y_ne P) he.symm

def sheet : P.pr.ker →* K where
  toFun g := onZero P Bₘ g (start L m) rₘ
  map_one' := by rw [Subgroup.coe_one,map_one];exact start_val L m
  map_mul' g h := by
    rw [Subgroup.coe_mul,map_mul,Equiv.Perm.mul_apply,geometric_value,mul_comm]

theorem sheet_pow (g : P.pr.ker) : sheet P g ^m = 1 := rad_const _

theorem order_sheet (g : P.pr.ker) : onZero P Bₘ g ^ m = 1 := by
  have e (i : ℕ) (u : (YCover L m).atZero) :
      (onZero P Bₘ g ^ i) u rₘ = u rₘ * sheet P g ^ i := by
    induction i with
    | zero => rw [pow_zero,pow_zero,mul_one];rfl
    | succ i ih => rw [pow_succ',Equiv.Perm.mul_apply,geometric_value,ih,pow_succ,mul_assoc];rfl
  refine Equiv.ext fun u => AdjoinRoot.algHom_ext ?_
  exact (e m u).trans (by rw [sheet_pow,mul_one];rfl)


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
variable (β : AlgebraicClosure L →+* ℂ) (hm : 2<m)
open BUFM.PoleProof.Branch

theorem sheet_first : β (sheet P (first β P hm)) = (root m).val := by
  let b := (Tangent.atlas β P hm Bₘ).atOne
  let F : Tangent.Place β Bₘ → ℂ := fun a => a.value rₘ
  have hc : Continuous F := Point.at_element _
  have hp (a) : F a ^m = 1-a.coord ^m := by
    unfold F
    have he : rₘ^m = algebraMap Rₘ (YCover L m).A (1 - (ComplexPoints.parameter U)^m) :=
      satisfies _ _
    rw [←map_pow,he,map_sub,map_one,map_pow,map_sub,map_one,map_pow]
    rfl
  have hn (a) : F a ≠ 0 := by
    intro h
    have ht := hp a
    rw [h,zero_pow (NeZero.ne m)] at ht
    exact a.away (sub_eq_zero.mp ht.symm).symm
  have he : sigma β P hm Bₘ 0 = onZero P Bₘ (first β P hm) :=
    Equiv.ext (Tangent.action β P hm Bₘ 0)
  have ht : sigma β P hm Bₘ 0 ^m = 1 := by rw [he];exact order_sheet P _
  have ha := periphery b hc hp hn (start L m) ht ((bound β Bₘ).regular rₘ)
  change β (sigma β P hm Bₘ 0 (start L m) rₘ) / β (start L m rₘ) = _ at ha
  rw [he,start_val,map_one,div_one] at ha
  exact ha


end BUFM.PoleProof.Fox.Kummer
end

#print axioms BUFM.PoleProof.Fox.Kummer.sheet_first
