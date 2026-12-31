import PencilJSpinLaws
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open Matrix Module BUFM.PositiveBG
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.Analytic Meridians.ComplexPoints
open scoped ComplexConjugate TensorProduct Polynomial
open Compass Analytic.Radial
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open RH Realization
open Reduction Primes
namespace Spin
variable {m : ℕ} [NeZero m] {L K : Type u} [Field L] [NumberField L]
   [Field K] [Algebra L K] [FiniteDimensional L K] (R : Base L m) (T : Base K m)
   {z : K} (hz : z ^ m = 1)

variable (A : CoverOn R) (j : K →ₐ[L] AlgebraicClosure L)

variable (β : AlgebraicClosure L →+* ℂ)
   (P : PointedLine L m) (hm : 2 < m)

open CategoryTheory CategoryTheory.PreGaloisCategory
open PurityModel Restriction
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]
    (A₀ : CoverOn (chosen L m))
    (ρ η : P.pr.ker →* Equiv.Perm X)

theorem signed_cover (τ : RootIndex.{u} m → Equiv.Perm X) :
    ∃ (B₀ : CoverOn (chosen L m)) (v : X → B₀.atZero), Injective v ∧
      ∀ i x, onZero P B₀ (gen P β hm i) (v x) = v (τ i x) := by
  obtain ⟨K,_,_,e,B,j,he,-,hb⟩ := meridians β τ
  have hc : (Compass.baseMap e).comp (algebraMap L K) = Compass.baseMap β := by
    rw [he]
    exact RingHom.ext fun x => congrArg β (K.val.commutes x)
  let A := Restriction.forget (chosen L m) B
  let J := Equiv.ofBijective _ (bijection P β hm A)
  let u := zeroEmbed (chosen L m) B hc
  let t := fun x => PencilCheck.complexZero e (j x)
  let v := fun x => J.symm (u (t x))
  have hi : Injective v := J.symm.injective.comp
    (u.injective.comp ((zero_inj e B).comp j.injective))
  refine ⟨A,v,hi,?_⟩
  intro i x
  apply J.injective
  change PencilCheck.complexZero β (onZero P A (gen P β hm i) (v x)) = J (v (τ i x))
  rw [←gen_action]
  have hv (a) : J (v a) = u (t a) := J.apply_symm_apply _
  rw [show PencilCheck.complexZero β (v x) = u (t x) from hv _,hv]
  exact (zeroEmbed_turn (chosen L m) B hc i (t x)).trans (congrArg u (hb i x))

theorem lift_all (hρ : IsLocallyConstant ρ) (v : X → A₀.atZero)
    (hv : ∀ i x, onZero P A₀ (gen P β hm i) (v x) = v (ρ (gen P β hm i) x)) :
    ∀ g : P.pr.ker, ∀ x, onZero P A₀ g (v x) = v (ρ g x) := by
  let F := (onZero P A₀).comp P.pr.ker.subtype
  let D : Subgroup P.pr.ker := {
    carrier := {g | ∀ x, F g (v x) = v (ρ g x)}
    one_mem' := fun x => by rw [map_one,map_one]; rfl
    mul_mem' := by
      intro g h hg hh x
      rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hh,hg]
    inv_mem' := by
      intro g h x
      apply (F g).injective
      rw [←Equiv.Perm.mul_apply,←map_mul,mul_inv_cancel,map_one,h,
        ←Equiv.Perm.mul_apply,←map_mul,mul_inv_cancel,map_one]
      rfl }
  have hd : Subgroup.closure (Set.range (gen P β hm)) ≤ D := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact hv i
  have hl (a : A₀.atZero) : IsLocallyConstant (fun g => F g a) :=
    (locallyConstant (fibre (chosen L m)) P.identify (P.paths.fromZero A₀) a).comp_continuous
      continuous_subtype_val
  have hc : IsClosed {g | ∀ x, F g (v x) = v (ρ g x)} := by
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro x
    simpa only [eq_iff_iff,iff_true] using
      ((hl (v x)).comp₂ hρ (fun y p => y = v (p x))).isClosed_fiber True
  exact fun g => (dense_gen P β hm).induction_on g hc (fun a => hd a.prop)

end Spin

end General
end Jacobi
end BUFM.PoleProof
end
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open Matrix Module BUFM.PositiveBG
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.Analytic Meridians.ComplexPoints
open scoped ComplexConjugate TensorProduct Polynomial
open Compass Analytic.Radial
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open RH Realization
open Reduction Primes
namespace Spin
variable {m : ℕ} [NeZero m] {L K : Type u} [Field L] [NumberField L]
   [Field K] [Algebra L K] [FiniteDimensional L K] (R : Base L m) (T : Base K m)
   {z : K} (hz : z ^ m = 1)

variable (A : CoverOn R) (j : K →ₐ[L] AlgebraicClosure L)

variable (β : AlgebraicClosure L →+* ℂ)
   (P : PointedLine L m) (hm : 2 < m)

open CategoryTheory CategoryTheory.PreGaloisCategory
open PurityModel Restriction
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]
    (A₀ : CoverOn (chosen L m))
    (ρ η : P.pr.ker →* Equiv.Perm X)

include hz in
theorem lift_inner [NumberField K] (k : ZMod m) (h : β (j z) = ray.{u} m ⟨k⟩)
    (g : GK L) (he : ∀ y, actOn g (j y) = j y)
    (i : RootIndex.{u} m) (x : A₀.atZero) :
    onZero P (shifted (chosen L m) T A₀ hz) (inner P g (gen P β hm i))
      (lift (chosen L m) T A₀ j hz x) =
    lift (chosen L m) T A₀ j hz
      (onZero P A₀ (inner P g (gen P β hm (Compass.rotate k i))) x) := by
  have hgi (y : K) : actOn g⁻¹ (j y) = j y := (actOn g).symm_apply_eq.mpr (he y).symm
  simp only [inner_formula,map_mul,Equiv.Perm.mul_apply,←map_inv P.sections.zero]
  rw [lift_zero T hz j P A₀ g⁻¹ hgi,lift_gen T hz j β P hm A₀ k h,
    lift_zero T hz j P A₀ g he]

include hz j in
theorem commute_over [NumberField K] (k : ZMod m) (h : β (j z) = ray.{u} m ⟨k⟩)
    (g : GK L) (he : ∀ y, actOn g (j y) = j y)
    (hρ : IsLocallyConstant ρ) (hη : IsLocallyConstant η)
    (hrot : ∀ i, ρ (gen P β hm (Compass.rotate k i)) = η (gen P β hm i)) (i : RootIndex.{u} m) :
    ρ (inner P g (gen P β hm (Compass.rotate k i))) = η (inner P g (gen P β hm i)) := by
  obtain ⟨A,v,hv,hV⟩ := signed_cover β P hm (fun i => ρ (gen P β hm i))
  let T₀ := chosen K m
  let w := lift (chosen L m) T₀ A j hz
  have hw (i : RootIndex.{u} m) (x : X) :
      onZero P (shifted (chosen L m) T₀ A hz) (gen P β hm i) ((w ∘ v) x) =
        (w ∘ v) (η (gen P β hm i) x) := by
    unfold w
    rw [Function.comp_apply,Function.comp_apply,lift_gen T₀ hz j β P hm A k h,hV,hrot]
  apply Equiv.ext
  intro x
  apply ((lift_injective (chosen L m) T₀ hz A j).comp hv)
  change w (v _) = _
  rw [←lift_all β P hm A ρ hρ v hV,←lift_all β P hm _ η hη (w ∘ v) hw]
  exact (lift_inner T₀ hz j β P hm A k h g he i (v x)).symm

end Spin

end General
end Jacobi
end BUFM.PoleProof
end
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open Matrix Module BUFM.PositiveBG
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.Analytic Meridians.ComplexPoints
open scoped ComplexConjugate TensorProduct Polynomial
open Compass Analytic.Radial
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open RH Realization
open Reduction Primes
namespace Spin
variable {m : ℕ} [NeZero m] {L K : Type u} [Field L] [NumberField L]
   [Field K] [Algebra L K] [FiniteDimensional L K] (R : Base L m) (T : Base K m)
   {z : K} (hz : z ^ m = 1)

variable (A : CoverOn R) (j : K →ₐ[L] AlgebraicClosure L)

variable (β : AlgebraicClosure L →+* ℂ)
   (P : PointedLine L m) (hm : 2 < m)

open CategoryTheory CategoryTheory.PreGaloisCategory
open PurityModel Restriction
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]
    (A₀ : CoverOn (chosen L m))
    (ρ η : P.pr.ker →* Equiv.Perm X)

open IntermediateField

theorem commute (k : ZMod m) (g : GK L) (hg : fixesRoots m g)
    (hρ : IsLocallyConstant ρ) (hη : IsLocallyConstant η)
    (hrot : ∀ i, ρ (gen P β hm (Compass.rotate k i)) = η (gen P β hm i)) (i : RootIndex.{u} m) :
    ρ (inner P g (gen P β hm (Compass.rotate k i))) = η (inner P g (gen P β hm i)) := by
  obtain ⟨u,hu⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure L) m
  obtain ⟨v,hv⟩ := Singular.Pencil.Lattice.find_root β hu (roots.{u} m ⟨k⟩)
  let z := v.val.val
  have hz : z^m = 1 := by
    simpa only [z,Units.val_pow_eq_pow_val,Units.val_one] using
      congrArg Units.val ((mem_rootsOfUnity _ _).mp v.property)
  let D := L⟮z⟯
  have hi := Algebra.IsIntegral.isIntegral (R:=L) z
  letI : FiniteDimensional L D := IntermediateField.adjoin.finiteDimensional hi
  letI : NumberField D := NumberField.of_module_finite L D
  let y : D := ⟨z,mem_adjoin_simple_self L z⟩
  have hy : y^m = 1 := Subtype.ext hz
  have he : (actOn g).toAlgHom.comp D.val = D.val := by
    apply IntermediateField.adjoin_algHom_ext L
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact hg _ hz
  exact commute_over hy D.val β P hm ρ η k hv g (DFunLike.congr_fun he) hρ hη hrot i

theorem commute_for {G : Type u} [Group G] [Finite G] (f l : P.pr.ker →* G)
    (k : ZMod m) (g : GK L) (hg : fixesRoots m g)
    (hf : IsLocallyConstant f) (hl : IsLocallyConstant l)
    (hrot : ∀ i, f (gen P β hm (Compass.rotate k i)) = l (gen P β hm i)) (i : RootIndex.{u} m) :
    f (inner P g (gen P β hm (Compass.rotate k i))) = l (inner P g (gen P β hm i)) := by
  letI := Fintype.ofFinite G
  let ι := MulAction.toPermHom G G
  exact MulAction.toPerm_injective (commute β P hm (ι.comp f) (ι.comp l) k g hg
    (hf.comp ι) (hl.comp ι) (fun i => congrArg ι (hrot i)) i)

end Spin
end General
end Jacobi
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Jacobi.General.Spin.commute_for
