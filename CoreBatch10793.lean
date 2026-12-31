import CoreBatch10781
import Packed743.B0051
import Packed743.B0055
import CoreBatch00424


-- Extended755.E005
section




/-! # A spherical class determined by the unordered inducing lines -/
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

open FullComponents.LocalFactors
variable [Nonempty ι] (L : LocalSupport.CorrespondenceAt v R₂)

theorem equal_on_permuted_lines (V W : LocalSpace (panel v) ι) (hv : V.simple) (hw : W.simple)
    (χ : ι → (panel v).Fˣ →* ULift.{u} ℂ) (h : ∀ i, (single (v:=v) (χ i)).simple)
    (σ : Equiv.Perm ι)
    (a : subquotient (blocks ι) (fun _ ↦ 0) (fun i ↦ single (v:=v) (χ i)) V)
    (b : subquotient (blocks ι) (fun _ ↦ 0) (fun i ↦ single (v:=v) (χ (σ i))) W) :
    ∀ g, ((L.param V hv).r g).val.trace = ((L.param W hw).r g).val.trace := by
  intro g
  have t₁ := L.trace V hv (lines χ h) a g
  have t₂ := L.trace W hw (lines (χ ∘ σ) (fun i ↦ h (σ i))) b g
  exact t₁.trans ((Equiv.sum_comp σ
    (fun i ↦ ((L.param (single (v:=v) (χ i)) (h i)).r g).val.trace)).symm.trans t₂.symm)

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

open FullComponents.LocalFactors
variable [Nonempty ι] (L : LocalSupport.CorrespondenceAt v R₂)

theorem iso_of_spherical_traces (V W : LocalSpace (panel v) ι) (hv : V.simple) (hw : W.simple)
    (fv : FixSpace V.compact.act ≠ ⊥) (fw : FixSpace W.compact.act ≠ ⊥)
    (ht : ∀ g, ((L.param V hv).r g).val.trace = ((L.param W hw).r g).val.trace) :
    ∃ e : V.space ≃ₗ[ULift.{u} ℂ] W.space, ∀ g x, e (V.r g x) = W.r g (e x) := by
  obtain ⟨x,hx,hx'⟩ := (Submodule.ne_bot_iff _).mp fv
  obtain ⟨y,hy,hy'⟩ := (Submodule.ne_bot_iff _).mp fw
  have h₁ : (L.param V hv).unramified := (L.spherical V hv).mp ⟨x,hx',hx⟩
  have h₂ : (L.param W hw).unramified := (L.spherical W hw).mp ⟨y,hy',hy⟩
  apply L.injective V W hv hw
  exact DefiniteCatalogue.Intrinsic.Spherical.label_of_equal_characters
    (L.normal V hv) (L.normal W hw) h₁.1 h₂.1 ht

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

open FullComponents.LocalFactors
variable [Nonempty ι] (L : LocalSupport.CorrespondenceAt v R₂)

omit [Nonempty ι] in
theorem transport_factor (V W : LocalSpace (panel v) ι)
    (e : W.space ≃ₗ[ULift.{u} ℂ] V.space) (he : ∀ g x, e (W.r g x) = V.r g (e x))
    {Y : Type u} [AddCommGroup Y] [Module (ULift.{u} ℂ) Y]
    {a : GL ι (panel v).F →* Module.End (ULift.{u} ℂ) Y}
    (h : Panel.Frame.SubquotientOf W.r a) : Panel.Frame.SubquotientOf V.r a := by
  obtain ⟨U,hU,q,hq,ht⟩ := h
  refine ⟨U,hU,e.toLinearMap.comp q,e.surjective.comp hq,?_⟩
  intro g x
  change e (q _) = V.r g (e (q x))
  rw [ht,he]

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E006
section



/-! # Spherical subquotients under permutation of unramified characters -/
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

open FullComponents.LocalFactors
variable [Nonempty ι] (L : LocalSupport.CorrespondenceAt v R₂)

include L in
theorem permuted_subquotient (V : LocalSpace (panel v) ι) (hv : V.simple)
    (fv : FixSpace V.compact.act ≠ ⊥) (χ : ι → (panel v).Fˣ →* ULift.{u} ℂ)
    (h : ∀ i, (single (v:=v) (χ i)).simple)
    (hu : ∀ i t, (panelVal v).order t = 0 → χ i t = 1) (σ : Equiv.Perm ι) :
    letI := (placeTopology v).top
    letI := (placeTopology v).ring
    let b := (UpperPoints.atPrime v ι 1).borelCharacter (panelVal v)
      (ComplexRoots.root (complexLift.{u}).toRingHom v).ne_zero
    Panel.Frame.SubquotientOf V.r (Series.action (b χ)) →
    Panel.Frame.SubquotientOf V.r (Series.action (b (χ ∘ σ))) := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  intro b a
  obtain ⟨Y,_,_,s,hs,hb,hf⟩ := SphericalPiece.in_principal (UpperPoints.atPrime v ι 1)
    (panelVal v) (ComplexRoots.root (complexLift.{u}).toRingHom v).ne_zero
    ((placeTopology v).open_gl ι).isOpen_range (χ ∘ σ) (fun i ↦ hu (σ i))
  let W : LocalSpace (panel v) ι := ⟨Y,s⟩
  have ht := equal_on_permuted_lines L V W hv hs χ h σ
    (from_principal_factor V χ a) (from_principal_factor W (χ ∘ σ) hb)
  obtain ⟨e,he⟩ := iso_of_spherical_traces L W V hs hv hf fv (fun g ↦ (ht g).symm)
  exact transport_factor V W e he hb

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E008
section




/-! # Permutation invariance from the chosen local correspondence -/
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

open FullComponents.LocalFactors
open Jacquet.FieldChange
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 650000

theorem from_forward_map [Nonempty ι] (L : LocalSupport.CorrespondenceAt v R₂) :
    letI := (placeTopology v).top
    letI := (placeTopology v).ring
    sphericalOrder (UpperPoints.atPrime v ι 1) (panelVal v)
      (ComplexRoots.root complexLift.{u}.toRingHom v).ne_zero := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  intro χ hc Y _ _ s hs hq hf hu σ
  exact permuted_subquotient L (ι:=ι) ⟨Y,s⟩ hs hf χ
    (fun i ↦ single_simple (v:=v) (χ i) (hc i)) hu σ hq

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

open FullComponents.LocalFactors
open Jacquet.FieldChange
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 650000

def sphericalBorelOrder : Prop :=
  ∀ {K F ι : Type u} [Field K] [NumberField K] [Field F] [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (j : ℂ ≃+* F) (v : Place K),
    letI := (placeTopology v).top
    letI := (placeTopology v).ring
    let b := (UpperPoints.atPrime v ι 1).borelCharacter (panelVal v)
      (ComplexRoots.root j.toRingHom v).ne_zero
    ∀ (χ : ι → (panel v).Fˣ →* F), (∀ i, IsOpen ((χ i).ker : Set (panel v).Fˣ)) →
    ∀ {W : Type u} [AddCommGroup W] [Module F W] {r : GL ι (panel v).F →* Module.End F W},
    Panel.Frame.IrreducibleSmooth (P:=panel v) r →
    Panel.Frame.SubquotientOf r (Series.action (b χ)) →
    FixSpace (r.comp ((panel v).hyp ι).subtype) ≠ ⊥ →
    (∀ i x, (panelVal v).order x = 0 → χ i x = 1) →
    ∀ σ : Equiv.Perm ι, Panel.Frame.SubquotientOf r (Series.action (b (χ ∘ σ)))

theorem order_of_bijections (L : LocalSupport.Bijections R₂) :
    sphericalBorelOrder.{u} := by
  intro K F ι _ _ _ _ _ _ j v
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  let k := complexLift.{u}.symm.trans j
  have hr : k (ComplexRoots.root complexLift.{u}.toRingHom v).val =
      (ComplexRoots.root j.toRingHom v).val := rfl
  exact spherical_order_change _ hr (from_forward_map (ι:=ι) (L.atPlace v))

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end
end
