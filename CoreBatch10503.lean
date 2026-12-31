import CoreBatch10502
import Mathlib.CategoryTheory.Limits.Preserves.Ulift


-- Extended755.E177
section



/-! # The geometric fibre preserves the required diagrams at either universe level. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open CategoryTheory CategoryTheory.Limits
open LinePaths.Diagonal
namespace GenericSets
universe u v w w'
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K : Type u} [Field K] {m : ℕ} {U : Base K m}

variable [NeZero m] [CharZero K]

theorem pre : PreGaloisCategory (CoverOn U) where
  hasTerminal := ⟨fun F ↦ (terminal_shape F).1⟩
  hasPullbacks := ⟨fun F ↦ (pullback_shape F).1⟩
  hasFiniteCoproducts := ⟨fun _ ↦ ⟨fun F ↦ (discrete_shape F).1⟩⟩
  hasQuotientsByFiniteGroups _ _ _ := ⟨fun F ↦ (quotient_shape F).1⟩
  monoInducesIsoOnDirectSummand i _ := split_mono i

def finitePoints (U : Base K m) : CoverOn U ⥤ FintypeCat.{max u v} where
  obj X := by
    letI := finite_fibre X
    letI := Fintype.ofFinite (points X)
    exact FintypeCat.of (ULift.{v} (points X))
  map {X _} i := fun (x : ULift.{v} (points X)) ↦ ULift.up (onArrow i x.down)
  map_id _ := rfl
  map_comp _ _ := rfl

omit [NeZero m] [CharZero K] in
theorem finite_limits {J : Type w} [Category.{w'} J] [PreservesLimitsOfShape J (plain U)] :
    PreservesLimitsOfShape J (finitePoints.{u,v} U) := by
  haveI : PreservesLimitsOfShape J
      (finitePoints.{u,v} U ⋙ CategoryTheory.forget FintypeCat) :=
    inferInstanceAs (PreservesLimitsOfShape J ((plain U) ⋙ uliftFunctor.{v,u}))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (CategoryTheory.forget FintypeCat)

omit [NeZero m] [CharZero K] in
theorem finite_colimits {J : Type w} [Category.{w'} J] [PreservesColimitsOfShape J (plain U)] :
    PreservesColimitsOfShape J (finitePoints.{u,v} U) := by
  haveI : PreservesColimitsOfShape J
      (finitePoints.{u,v} U ⋙ CategoryTheory.forget FintypeCat) :=
    inferInstanceAs (PreservesColimitsOfShape J ((plain U) ⋙ uliftFunctor.{v,u}))
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (CategoryTheory.forget FintypeCat)

end GenericSets
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open CategoryTheory CategoryTheory.Limits
open LinePaths.Diagonal
namespace GenericSets
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K : Type u} [Field K] {m : ℕ} {U : Base K m}

variable [NeZero m] [CharZero K]

theorem finite_epis : (finitePoints.{u,v} U).PreservesEpimorphisms where
  preserves {X Y} i _ := by
    apply ConcreteCategory.epi_of_surjective
    intro y
    obtain ⟨x,h⟩ := epi i (show ULift.{v} (points Y) from y).down
    exact ⟨ULift.up x,congrArg ULift.up h⟩

theorem finite_isos : (finitePoints.{u,v} U).ReflectsIsomorphisms where
  reflects i _ := by
    haveI : IsIso (uliftFunctor.{v,u}.map ((plain U).map i)) :=
      (CategoryTheory.forget FintypeCat).map_isIso ((finitePoints.{u,v} U).map i)
    haveI := isIso_of_reflects_iso ((plain U).map i) uliftFunctor.{v,u}
    letI := plain_isos (U:=U)
    exact isIso_of_reflects_iso i (plain U)

theorem finite_fibre_functor [PreGaloisCategory (CoverOn U)] :
    PreGaloisCategory.FiberFunctor (finitePoints.{u,v} U) where
  preservesTerminalObjects := by
    letI : PreservesLimitsOfShape (Discrete PEmpty.{1}) (plain U) :=
      ⟨fun {F} ↦ (terminal_shape F).2⟩
    exact finite_limits
  preservesPullbacks := by
    letI : PreservesLimitsOfShape WalkingCospan (plain U) :=
      ⟨fun {F} ↦ (pullback_shape F).2⟩
    exact finite_limits
  preservesFiniteCoproducts := by
    constructor
    intro n
    letI : PreservesColimitsOfShape (Discrete (Fin n)) (plain U) :=
      ⟨fun {F} ↦ (discrete_shape F).2⟩
    exact finite_colimits
  preservesEpis := finite_epis
  preservesQuotientsByFiniteGroups G _ _ := by
    letI : PreservesColimitsOfShape (SingleObj G) (plain U) :=
      ⟨fun {F} ↦ (quotient_shape F).2⟩
    exact finite_colimits
  reflectsIsos := finite_isos

end GenericSets
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Extended755.E178
section


/-! # The category and actual geometric fibre functor for the line with the roots of unity removed. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open CategoryTheory CategoryTheory.Limits
open LinePaths.Diagonal
namespace GenericSets
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K : Type u} [Field K] {m : ℕ} {U : Base K m}

variable [NeZero m] [CharZero K]

theorem category (U : Base K m) : GaloisCategory (CoverOn U) := by
  letI := pre (U:=U)
  exact ⟨⟨finitePoints.{u,u} U,⟨finite_fibre_functor⟩⟩⟩

theorem geometric_site (U : Base K m) : Paths.Site U :=
  ⟨category U, by
    letI := category U
    exact finite_fibre_functor.{u,u+1} (U:=U)⟩

/-- The affine Galois category and its actual geometric generic fibre
functor. This is the site used in the construction of marked paths. -/
theorem affine_sites : AffineSites.{u} := by
  intro L _ _ n _
  exact geometric_site (chosen L n)

end GenericSets
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end
