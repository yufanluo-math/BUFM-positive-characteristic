import CoreBatch10768
import Packed743.B0050
import Packed743.B0042
import CoreBatch10016
import Packed743.B0019
import CoreBatch00425


-- Extended755.E022
section




/-! # Compatibility of both inducing lists in the common local correspondence -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching
variable {N : Type u} [Field N] [NumberField N] {y : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {τ : Type u} [Fintype τ] [LinearOrder τ] [Nonempty τ]
def slots (S : CuspidalSeries y τ) :
    Fin (Fintype.card τ) ≃ Σ i : Fin (Fintype.card S.indices), Fin (S.size ((Fintype.equivFin S.indices).symm i)) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_sigma,← Equiv.sum_comp (Fintype.equivFin S.indices)]
    simp only [Equiv.symm_apply_apply,Fintype.card_fin,CuspidalSeries.size]
    rw [← Fintype.card_sigma,Fintype.card_congr S.blocks.e])

def summand (L : SmoothAssignment y R) (S : CuspidalSeries y τ) (i : Fin (Fintype.card S.indices)) :
    Parameter (reference y) (S.size ((Fintype.equivFin S.indices).symm i)) :=
  L.param (S.reps _) (S.cusps ((Fintype.equivFin S.indices).symm i)).1

theorem SmoothAssignment.separate_blocks (L : SmoothAssignment y R)
    (V : LocalSpace (panel y) τ) (h : V.simple) (S : CuspidalSeries y τ)
    (hs : subquotient S.blocks 0 S.reps V) :
    ∃ T : GL (Fin (Fintype.card τ)) ℂ, ∀ g,
      T.val * ((L.param V h).r g).val * T.inv =
        (blockDiagonal' fun i ↦ ((summand L S i).r g).val).submatrix (slots S) (slots S) := by
  refine complex_basis (L.param V h) (summand L S) (slots S) (L.normal V h)
    (fun i ↦ L.normal (S.reps _) (S.cusps ((Fintype.equivFin S.indices).symm i)).1) ?_
  intro g
  rw [L.trace V h S hs,← Equiv.sum_comp (Fintype.equivFin S.indices).symm]
  rfl
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching
variable {N : Type u} [Field N] [NumberField N] {y : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {τ : Type u} [Fintype τ] [LinearOrder τ] [Nonempty τ]
theorem SmoothAssignment.same_support (L : SmoothAssignment y R) : LocalSpace.associatedLists y := by
  intro ι _ _ _ V h S T hs ht
  obtain ⟨X,hX⟩ := L.separate_blocks V h S hs
  obtain ⟨Y,hY⟩ := L.separate_blocks V h T ht
  let a := Fintype.equivFin S.indices
  let b := Fintype.equivFin T.indices
  obtain ⟨p,hp,hq⟩ := match_blocks (d:=fun i ↦ S.size (a.symm i)) (b:=fun i ↦ T.size (b.symm i))
    (fun _ ↦ Fintype.card_pos) (fun _ ↦ Fintype.card_pos)
    (slots S) (slots T) (fun i g ↦ ((summand L S i).r g).val)
    (fun j g ↦ ((summand L T j).r g).val)
    (fun i ↦ L.cusp _ (S.cusps (a.symm i)))
    (fun j ↦ L.cusp _ (T.cusps (b.symm j)))
    (Y * X⁻¹) (fun g ↦ by rw [← hX,← hY]; exact transition X Y _)
  refine ⟨a.trans (p.trans b.symm),fun i ↦ ?_,fun i ↦ ?_⟩
  · simpa only [Equiv.trans_apply,Equiv.symm_apply_apply] using hp (a i)
  · apply MonoidHom.ext
    intro x
    obtain ⟨g,rfl⟩ := Infinity.onto (R.atFrob (reference y)) x
    have he := (L.centre _ (S.cusps (a.symm (a i))) _ (S.central _) g).symm.trans
      ((hq (a i) g).trans (L.centre _ (T.cusps (b.symm (p (a i)))) _ (T.central _) g))
    simpa only [Equiv.trans_apply,Equiv.symm_apply_apply] using he
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E004
section





/-! # Character lines as a concrete cuspidal inducing list -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {v : Place K} {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
open CuspidalBlocks Jacquet.Parabolic Jacquet.Parabolic.DiagonalLevi
open scoped Classical TensorProduct
open FullComponents
namespace LocalSpace

theorem single_cusp {χ : (panel v).Fˣ →* ULift.{u} ℂ}
    (h : (single (v:=v) χ).simple) : (single (v:=v) χ).isCuspidal := by
  refine ⟨h,?_⟩
  intro J _ _ hJ D _ _ _ d
  obtain ⟨i,j,hij⟩ := exists_pair_ne J
  let a : D i := Classical.arbitrary _
  let b : D j := Classical.arbitrary _
  have he : (⟨i,a⟩ : Σ k, D k) = ⟨j,b⟩ :=
    d.e.symm.injective (Subsingleton.elim _ _)
  exact (hij (congrArg Sigma.fst he)).elim

theorem single_central (χ : (panel v).Fˣ →* ULift.{u} ℂ) :
    (single (v:=v) χ).centralAction (toComplex (v:=v) complexLift χ) := by
  intro z x
  change χ (GeneralLinearGroup.det (Blocks.scalarElement PUnit.{u+1} (panel v).F z)) *
    (x : ULift.{u} ℂ) = complexLift.{u} (complexLift.{u}.symm (χ z)) * x
  rw [Blocks.scalar_det,RingEquiv.apply_symm_apply]

def lines (χ : ι → (panel v).Fˣ →* ULift.{u} ℂ)
    (h : ∀ i, (single (v:=v) (χ i)).simple) : CuspidalSeries v ι where
  indices := ι
  dims := fun _ ↦ PUnit.{u+1}
  blocks := blocks ι
  reps i := single (v:=v) (χ i)
  cusps i := single_cusp (h i)
  chars i := toComplex (v:=v) complexLift (χ i)
  central i := single_central (χ i)

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {v : Place K} {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
open CuspidalBlocks Jacquet.Parabolic Jacquet.Parabolic.DiagonalLevi
open scoped Classical TensorProduct
open FullComponents
namespace LocalSpace

theorem from_principal_factor (V : LocalSpace (panel v) ι)
    (χ : ι → (panel v).Fˣ →* ULift.{u} ℂ) :
    letI := (placeTopology v).top
    letI := (placeTopology v).ring
    Panel.Frame.SubquotientOf V.r (Series.action
      ((UpperPoints.atPrime v ι 1).borelCharacter (panelVal v)
        (ComplexRoots.root (complexLift.{u}).toRingHom v).ne_zero χ)) →
    subquotient (blocks ι) (fun _ ↦ 0) (fun i ↦ single (v:=v) (χ i)) V := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  intro a
  exact induced_from_subquotient _ _ _ (normScale v) (scale_is_root v) a

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end
end
