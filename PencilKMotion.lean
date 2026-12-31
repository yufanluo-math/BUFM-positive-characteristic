import PencilKModel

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

def Moves (P : PointedLine L m) (g : P.Γ) (f h : Sₘ) : Prop :=
  ∃ a : Ωₘ, (canonical P).i a = (canonical P).j f ∧
    ∀ s : Ωₘ ≃ₐ[Rₘ] Ωₘ, quotient P s = g → (canonical P).i (s a) = (canonical P).j h

namespace Moves
variable {P : PointedLine L m} {g : P.Γ} {f f' h h' : PowerSeries (AlgebraicClosure L)}

theorem unique (a : Moves P g f h) (b : Moves P g f h') : h = h' := by
  obtain ⟨a,ha,ha'⟩ := a
  obtain ⟨b,hb,hb'⟩ := b
  have e : a=b := (canonical P).i.injective (ha.trans hb.symm)
  obtain ⟨s,hs⟩ := onto P g
  rw [e] at ha'
  exact (canonical P).hj ((ha' s hs).symm.trans (hb' s hs))

theorem add (a : Moves P g f h) (b : Moves P g f' h') : Moves P g (f+f') (h+h') := by
  obtain ⟨a,ha,ha'⟩ := a
  obtain ⟨b,hb,hb'⟩ := b
  exact ⟨a+b,by rw [map_add,map_add,ha,hb], fun s hs => by
    rw [map_add,map_add,map_add,ha' s hs,hb' s hs]⟩

theorem mul (a : Moves P g f h) (b : Moves P g f' h') : Moves P g (f*f') (h*h') := by
  obtain ⟨a,ha,ha'⟩ := a
  obtain ⟨b,hb,hb'⟩ := b
  exact ⟨a*b,by rw [map_mul,map_mul,ha,hb], fun s hs => by
    rw [map_mul,map_mul,map_mul,ha' s hs,hb' s hs]⟩

theorem sum {I : Type v} (d : Finset I) {f h : I → Sₘ} (a : ∀ i, Moves P g (f i) (h i)) :
    Moves P g (∑ i ∈ d, f i) (∑ i ∈ d, h i) := by
  choose b hb hb' using a
  refine ⟨∑ i ∈ d, b i,?_,fun s hs => ?_⟩
  · simp only [map_sum,hb]
  simp only [map_sum,fun i => hb' i s hs]

theorem jet_move (g : P.Γ) (u : A.atZero) (a : A.A) :
    Moves P g (jet A u a) (jet A (onZero P A g u) a) :=
  ⟨Tangent.generic P A u a,(canonical P).pair A u a,fun s hs => by
    rw [go,hs,Alignment.pair]⟩

theorem scalar (g : P.pr.ker) (c : K) : Moves P g (C K c) (C K c) := by
  refine ⟨(chosen L m).embed c,(canonical P).scalar c,fun s hs => ?_⟩
  have he : s ((chosen L m).embed c) = (chosen L m).embed (actOn (P.pr (quotient P s)) c) :=
    (P.equivalence GenericSets.affine_sites).surjection.constants s c
  rw [he,hs,show P.pr g.val=1 from g.prop]
  exact (canonical P).scalar c

end Moves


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
variable (β : AlgebraicClosure L →+* ℂ) (hm : 2<m)
open IntermediateField
open scoped IntermediateField

theorem generator_spin (b : K) (hb : b^m = 1) (k : ZMod m) (e : β b = Compass.ray.{u} m ⟨k⟩)
    (i : RootIndex.{u} m) (u : A.atZero) (a : A.A) :
    Moves P (gen P β hm i)
      (rescale b (jet A u a))
      (rescale b (jet A (onZero P A (gen P β hm (Compass.rotate k i)) u) a)) := by
  let T := L⟮b⟯
  letI : FiniteDimensional L T := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral b)
  letI : NumberField T := NumberField.of_module_finite L T
  let z : T := ⟨b,mem_adjoin_simple_self L b⟩
  have hz : z^m = 1 := Subtype.ext hb
  have g := Moves.jet_move (Spin.shifted U (chosen T m) A hz) (P:=P) (gen P β hm i)
    (Spin.lift U (chosen T m) A T.val hz u)
    (Spin.right U (chosen T m) A hz a)
  rw [Spin.lift_gen _ hz T.val β P hm A k e,jet_spin,jet_spin] at g
  exact g

theorem root_invariant (b : K) (hb : b^m=1) (u : (YCover L m).atZero) :
    rescale b (jet Bₘ u rₘ) = jet Bₘ u rₘ := by
  apply rad_identity (m:=m)
  · rw [←map_pow,rad_jet,map_sub,map_one,map_pow,rescale_X,mul_pow,←map_pow,hb,map_one,one_mul]
  · rw [measure_zero]
  rw [jet_zero]
  exact (IsUnit.of_pow_eq_one (rad_const u) (NeZero.ne m)).ne_zero

theorem ray_data (k : ZMod m) :
    ∃ b : K, b^m=1 ∧ β b = Compass.ray.{u} m ⟨k⟩ := by
  obtain ⟨u,hu⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K m
  obtain ⟨v,hv⟩ := Singular.Pencil.Lattice.find_root β hu (Compass.roots.{u} m ⟨k⟩)
  refine ⟨v.val.val,?_,hv⟩
  simpa only [Units.val_pow_eq_pow_val,Units.val_one] using
    congrArg Units.val ((mem_rootsOfUnity _ _).mp v.property)

theorem sheet_on (i : RootIndex.{u} m) : sheet P (gen P β hm i) = sheet P (Tangent.first β P hm) := by
  rcases i with ⟨k⟩
  obtain ⟨b,hb,e⟩ := ray_data (m:=m) β k
  have h := generator_spin P Bₘ β hm b hb k e ⟨0⟩ (start L m) rₘ
  rw [root_invariant b hb,root_invariant b hb,show Compass.rotate k ⟨0⟩ = (⟨k⟩:RootIndex.{u} m)
    from ULift.ext _ _ (add_zero k)] at h
  have he := h.unique (Moves.jet_move Bₘ (P:=P) _ _ _)
  have hd := congrArg (constantCoeff K) he
  rw [jet_zero,jet_zero] at hd
  exact hd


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
variable (β : AlgebraicClosure L →+* ℂ) (hm : 2<m)
open IntermediateField
open scoped IntermediateField
variable {G : Type u} [Group G] [Finite G]
    (ρ : P.pr.ker →* G) (ν : G → A.atZero)
    (hν : Tangent.follows P A ρ ν)

include hν in
theorem orbit_spin (b : K) (hb : b^m = 1) (k : ZMod m) (e : β b = Compass.ray.{u} m ⟨k⟩)
    (τ : P.pr.ker →* G) (hτ : IsLocallyConstant τ)
    (hr : ∀ i, ρ (gen P β hm (Compass.rotate k i)) = τ (gen P β hm i))
    (g : P.pr.ker) (u : G) (a : A.A) :
    Moves P g (rescale b (jet A (ν u) a)) (rescale b (jet A (ν (τ g * u)) a)) := by
  let T := L⟮b⟯
  letI : FiniteDimensional L T := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral b)
  letI : NumberField T := NumberField.of_module_finite L T
  let z : T := ⟨b,mem_adjoin_simple_self L b⟩
  have hz : z^m = 1 := Subtype.ext hb
  let B := Spin.shifted U (chosen T m) A hz
  let w := Spin.lift U (chosen T m) A T.val hz
  have h : follows P B τ (w ∘ ν) := by
    apply orbit_of_local β P hm B τ hτ
    intro i x
    unfold w
    rw [Function.comp_apply,Spin.lift_gen (chosen T m) hz T.val β P hm A k e,hν,hr]
    rfl
  have ht := Moves.jet_move B (P:=P) g ((w ∘ ν) u) (Spin.right U (chosen T m) A hz a)
  rw [h,Function.comp_apply,Function.comp_apply] at ht
  unfold w at ht
  rw [jet_spin,jet_spin] at ht
  exact ht

include hν in
theorem orbit_galois (g : P.pr.ker) (d : GK L) (u : G) (a : A.A) :
    let δ := (actOn d).toRingEquiv.toRingHom
    Moves P g (PowerSeries.map δ (jet A (ν u) a))
      (PowerSeries.map δ (jet A (ν (ρ (inner P d⁻¹ g)*u)) a)) := by
  dsimp only
  rw [←jet_galois P,←jet_galois P,←hν]
  have h : (P.sections.zero d) * (inner P d⁻¹ g).val = g.val * P.sections.zero d := by
    rw [inner_formula,map_inv,inv_inv,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul]
  rw [←Equiv.Perm.mul_apply,←map_mul,h,map_mul,Equiv.Perm.mul_apply]
  exact Moves.jet_move A (P:=P) g _ _


end BUFM.PoleProof.Fox.Kummer
end

#print axioms BUFM.PoleProof.Fox.Kummer.orbit_spin
