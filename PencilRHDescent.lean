import CoreBatch18176



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

open PurityModel Restriction
variable (P : PointedLine L m) (β : AlgebraicClosure L →+* ℂ) (hm : 2 < m)
    (A : CoverOn (chosen L m))

theorem free (M : Type u) [Group M] [Finite M] (τ : RootIndex.{u} m → M) :
    ∃! ρ : P.pr.ker →* M, IsLocallyConstant ρ ∧ ∀ i, ρ (gen P β hm i) = τ i := by
  letI := Fintype.ofFinite M
  let f := MulAction.toPermHom M M
  let e := MonoidHom.ofInjective (f:=f) MulAction.toPerm_injective
  obtain ⟨s,⟨hs,hτ⟩,-⟩ := free_permutations P β hm (fun i => f (τ i))
  have hmem : Subgroup.closure (Set.range (gen P β hm)) ≤ f.range.comap s := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨τ i,(hτ i).symm⟩
  have hc : ∀ g, s g ∈ f.range := by
    have hcl : IsClosed {g | s g ∈ f.range} := by
      simpa only [eq_iff_iff,iff_true] using
        (hs.comp (fun y => y ∈ f.range)).isClosed_fiber True
    exact fun g => (dense_gen P β hm).induction_on g hcl (fun a => hmem a.prop)
  let ψ := e.symm.toMonoidHom.comp (s.codRestrict f.range hc)
  have hp (g) : f (ψ g) = s g := congrArg Subtype.val (e.apply_symm_apply (s.codRestrict f.range hc g))
  have hψ : IsLocallyConstant ψ := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [hs.eventually_eq g] with x hx
    exact MulAction.toPerm_injective ((hp x).trans (hx.trans (hp g).symm))
  have he (i) : ψ (gen P β hm i) = τ i :=
    MulAction.toPerm_injective ((hp _).trans (hτ i))
  exact ⟨ψ,⟨hψ,he⟩,fun η h => unique P β hm h.1 hψ (fun i => (h.2 i).trans (he i).symm)⟩

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

open PurityModel Restriction
variable (P : PointedLine L m) (β : AlgebraicClosure L →+* ℂ) (hm : 2 < m)
    (A : CoverOn (chosen L m))

variable {M : Type v} [Group M]
  (ρ : P.pr.ker →* M) (τ : GK L →* M)

def inner (g : GK L) : P.pr.ker →* P.pr.ker :=
  ((MulAut.conj (P.sections.zero g)).toMonoidHom.comp P.pr.ker.subtype).codRestrict _
    (fun x => (inferInstance : P.pr.ker.Normal).conj_mem _ x.prop _)

theorem inner_formula (g : GK L) (x : P.pr.ker) :
    (inner P g x).val = P.sections.zero g * x.val * (P.sections.zero g)⁻¹ := rfl

theorem inner_cont (g : GK L) : Continuous (inner P g) :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _

def part (x : P.Γ) : P.pr.ker := ⟨x * (P.sections.zero (P.pr x))⁻¹,by
  rw [MonoidHom.mem_ker,map_mul,map_inv,P.sections.proj,mul_inv_cancel]⟩

theorem part_cont : Continuous (part P) :=
  Continuous.subtype_mk (continuous_id.mul ((P.sections.cont.comp P.cont).inv)) _

theorem decompose (x : P.Γ) : (part P x).val * P.sections.zero (P.pr x) = x :=
  inv_mul_cancel_right _ _

theorem part_mul (x y : P.Γ) :
    part P (x*y) = part P x * inner P (P.pr x) (part P y) := by
  apply Subtype.ext
  simp only [part,Subgroup.coe_mul,inner_formula,map_mul,mul_inv_rev]
  group

theorem part_zero (g : GK L) : part P (P.sections.zero g) = 1 := by
  apply Subtype.ext
  simp only [part,P.sections.proj,mul_inv_cancel,Subgroup.coe_one]

theorem part_kernel (x : P.pr.ker) : part P x = x := by
  apply Subtype.ext
  simp only [part,MonoidHom.mem_ker.mp x.prop,map_one,inv_one,mul_one]

def Respects : Prop :=
  ∀ (g : GK L) (i : RootIndex.{u} m),
    ρ (inner P g (gen P β hm i)) = τ g * ρ (gen P β hm i) * (τ g)⁻¹

theorem Respects.all (h : Respects P β hm ρ τ)
    (hr : IsLocallyConstant ρ) (g : GK L) (x : P.pr.ker) :
    ρ (inner P g x) = τ g * ρ x * (τ g)⁻¹ := by
  have he : ρ.comp (inner P g) = (MulAut.conj (τ g)).toMonoidHom.comp ρ :=
    unique P β hm (hr.comp_continuous (inner_cont P g)) (hr.comp (MulAut.conj (τ g))) (h g)
  exact DFunLike.congr_fun he x

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

open PurityModel Restriction
variable (P : PointedLine L m) (β : AlgebraicClosure L →+* ℂ) (hm : 2 < m)
    (A : CoverOn (chosen L m))

variable {M : Type v} [Group M]
  (ρ : P.pr.ker →* M) (τ : GK L →* M)

structure Extends (F : P.Γ →* M) : Prop where
  lc : IsLocallyConstant F
  geom : ∀ x : P.pr.ker, F x = ρ x
  origin : ∀ g : GK L, F (P.sections.zero g) = τ g

theorem Extends.determine {F : P.Γ →* M} (h : Extends P ρ τ F) (x) :
    F x = ρ (part P x) * τ (P.pr x) := by
  rw [←h.geom,←h.origin,←map_mul,decompose]

theorem Extends.respects {F : P.Γ →* M} (h : Extends P ρ τ F) :
    Respects P β hm ρ τ := by
  intro g i
  rw [←h.geom,inner_formula,map_mul,map_mul,map_inv,h.origin,h.geom]

theorem Respects.extend (h : Respects P β hm ρ τ) (hr : IsLocallyConstant ρ)
    (ht : IsLocallyConstant τ) : ∃! F : P.Γ →* M, Extends P ρ τ F := by
  let F : P.Γ →* M := {
    toFun x := ρ (part P x) * τ (P.pr x)
    map_one' := by
      have he : part P 1 = 1 := by simpa using part_zero P 1
      simp only [he,map_one,one_mul]
    map_mul' := by
      intro x y
      rw [part_mul,map_mul,h.all P β hm ρ τ hr,map_mul,map_mul]
      group }
  have he : Extends P ρ τ F := by
    refine ⟨(hr.comp_continuous (part_cont P)).comp₂ (ht.comp_continuous P.cont) (·*·),?_,?_⟩
    · intro x
      change ρ (part P x) * τ (P.pr x) = _
      rw [part_kernel,MonoidHom.mem_ker.mp x.prop,map_one,mul_one]
    · intro g
      change ρ (part P (P.sections.zero g)) * τ (P.pr (P.sections.zero g)) = _
      rw [part_zero,P.sections.proj,map_one,one_mul]
  exact ⟨F,he,fun G hG => MonoidHom.ext fun x => hG.determine P ρ τ x⟩

theorem descends (hr : IsLocallyConstant ρ) (ht : IsLocallyConstant τ) :
    (∃! F : P.Γ →* M, Extends P ρ τ F) ↔ Respects P β hm ρ τ :=
  ⟨fun ⟨_,h,_⟩ => h.respects P β hm ρ τ,
   fun h => h.extend P β hm ρ τ hr ht⟩

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

open PurityModel Restriction
variable (P : PointedLine L m) (β : AlgebraicClosure L →+* ℂ) (hm : 2 < m)
    (A : CoverOn (chosen L m))

def atOrigin (j : X ≃ A.atZero) (τ : GK L →* Equiv.Perm X) : Prop :=
  ∀ (g : GK L) x r, actOn g ((A.coordinate (initial L m) (j x)).val r) =
    (A.coordinate (initial L m) (j (τ g x))).val r

def characters (j : X ≃ A.atZero) : P.Γ →* Equiv.Perm X :=
  pullback (fibre (chosen L m)) P.identify (j.trans (P.paths.fromZero A))

theorem char_apply (j : X ≃ A.atZero) (g : P.Γ) (x : X) :
    j (characters P A j g x) = onZero P A g (j x) := by
  change j (j.symm ((P.paths.fromZero A).symm
    (P.identify g • (P.paths.fromZero A) (j x)))) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem char_loc (j : X ≃ A.atZero) : IsLocallyConstant (characters P A j) :=
  local_of_each fun x => locallyConstant _ P.identify (j.trans (P.paths.fromZero A)) x

theorem char_turn (j : X ≃ A.atZero) (σ : RootIndex.{u} m → Equiv.Perm X) :
    Acts β j (fun i x => σ i x) ↔ ∀ i, characters P A j (gen P β hm i) = σ i := by
  constructor
  · intro h i
    apply Equiv.ext
    intro x
    apply j.injective
    rw [char_apply]
    exact zero_inj β A ((gen_action P β hm A i (j x)).symm.trans (h i x))
  · intro h i x
    rw [gen_action,←char_apply,h]

theorem char_origin (j : X ≃ A.atZero) (τ : GK L →* Equiv.Perm X) :
    atOrigin A j τ ↔ ∀ g, characters P A j (P.sections.zero g) = τ g := by
  have e (g : GK L) (x : X) (r : A.A) :
      actOn g ((A.coordinate (initial L m) (j x)).val r) =
      (A.coordinate (initial L m) (j (characters P A j (P.sections.zero g) x))).val r := by
    rw [char_apply]
    exact (P.paths.tower P.identify A).zero g (j x) r
  constructor
  · intro h g
    apply Equiv.ext
    intro x
    apply j.injective
    apply (A.coordinate (initial L m)).injective
    exact Subtype.ext (AlgHom.ext fun r => (e g x r).symm.trans (h g x r))
  · intro h g x r
    rw [e,h]

theorem essential {F : P.Γ →* Equiv.Perm X} (hf : IsLocallyConstant F) :
    ∃ (A : CoverOn (chosen L m)) (j : X ≃ A.atZero), characters P A j = F := by
  obtain ⟨A,j,hj⟩ := (P.equivalence GenericSets.affine_sites).essential X F hf
  refine ⟨A,j,MonoidHom.ext fun g => Equiv.ext fun x => j.injective ?_⟩
  rw [char_apply]
  exact (hj g x).symm

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

open PurityModel Restriction
variable (P : PointedLine L m) (β : AlgebraicClosure L →+* ℂ) (hm : 2 < m)
    (A : CoverOn (chosen L m))

variable (σ : RootIndex.{u} m → Equiv.Perm X) (τ : GK L →* Equiv.Perm X)

def geo : P.pr.ker →* Equiv.Perm X :=
  (free_permutations P β hm σ).exists.choose

theorem geo_loc : IsLocallyConstant (geo P β hm σ) :=
  (free_permutations P β hm σ).exists.choose_spec.1

theorem geo_on (i : RootIndex.{u} m) : geo P β hm σ (gen P β hm i) = σ i :=
  (free_permutations P β hm σ).exists.choose_spec.2 i

theorem exactly (j : X ≃ A.atZero) :
    Acts β j (fun i x => σ i x) ∧ atOrigin A j τ ↔
    Extends P (geo P β hm σ) τ (characters P A j) := by
  rw [char_turn P β hm A j σ,char_origin P]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨char_loc P A j,?_,h₂⟩
    have he : (characters P A j).comp P.pr.ker.subtype = geo P β hm σ :=
      unique P β hm ((char_loc P A j).comp_continuous continuous_subtype_val)
        (geo_loc P β hm σ) (fun i => (h₁ i).trans (geo_on P β hm σ i).symm)
    exact fun x => DFunLike.congr_fun he x
  · intro h
    exact ⟨fun i => (h.geom _).trans (geo_on P β hm σ i),h.origin⟩

def Compat : Prop :=
  ∀ (g : GK L) (i : RootIndex.{u} m), geo P β hm σ (inner P g (gen P β hm i)) =
    τ g * σ i * (τ g)⁻¹

theorem respects_iff : Respects P β hm (geo P β hm σ) τ ↔ Compat P β hm σ τ := by
  simp only [Respects,Compat,geo_on]

theorem arithmetic_iff (ht : IsLocallyConstant τ) :
    (∃ (A : CoverOn (chosen L m)) (j : X ≃ A.atZero),
      Acts β j (fun i x => σ i x) ∧ atOrigin A j τ) ↔ Compat P β hm σ τ := by
  rw [← respects_iff]
  constructor
  · rintro ⟨A,j,h⟩
    exact ((exactly P β hm A σ τ j).mp h).respects P β hm _ _
  · intro h
    obtain ⟨F,hF,-⟩ := h.extend P β hm _ _ (geo_loc P β hm σ) ht
    obtain ⟨A,j,rfl⟩ := essential P hF.lc
    exact ⟨A,j,(exactly P β hm A σ τ j).mpr hF⟩

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end


