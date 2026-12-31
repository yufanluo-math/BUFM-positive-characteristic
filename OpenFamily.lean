import CoreBatch00664



/-! # Restricting the projective family to an open part of the parameter line -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace Pencil
open Fermat LocalSystem
universe z
variable {B : Type u} [TopologicalSpace B] {m : ℕ}
    {J : Type v} [Fintype J] {t : B → ℂ} {b : B}
variable {S : Set ℂ}
abbrev Region (S : Set ℂ) (m : ℕ) (J : Type v) [Fintype J] :=
  ↥(parameter id m J ⁻¹' S)
abbrev subfamily (S : Set ℂ) (m : ℕ) (J : Type v) [Fintype J] :=
  Variety (Subtype.val : ↥S → ℂ) m J

def inRaw (x : Raw id m J) (h : x.val.1 ∈ S) : Raw (Subtype.val : ↥S → ℂ) m J :=
  ⟨(⟨x.val.1,h⟩,x.val.2),x.property⟩

theorem out_param (z : Variety id m J) : z.out.val.1 = parameter id m J z :=
  congrArg (parameter id m J) (Quotient.out_eq z)

def shrink (z : Region S m J) : subfamily S m J :=
  point (inRaw z.val.out (by rw [out_param]; exact z.property))

theorem shrink_point (x : Raw id m J) (h : x.val.1 ∈ S) :
    shrink (S:=S) ⟨point x,h⟩ = point (inRaw x h) := by
  have a : similar (point x).out x := Quotient.exact (Quotient.out_eq (point x))
  exact Quotient.sound ⟨Subtype.ext a.1,a.2⟩

theorem parameter_shrink (z : Region S m J) :
    (parameter Subtype.val m J (shrink z)).val = parameter id m J z.val :=
  out_param z.val

theorem shrink_continuous (h : IsOpen S) : Continuous (shrink (m:=m) (J:=J) (S:=S)) := by
  let A := parameter id m J ⁻¹' S
  apply ((quotient id m J).restrictPreimage_isOpen
    (h.preimage continuous_parameter)).continuous_iff.mpr
  let f : ↥(point ⁻¹' A) → Raw (Subtype.val : ↥S → ℂ) m J := fun x ↦ inRaw x.val x.property
  have eq : shrink ∘ (A.restrictPreimage point) = point ∘ f :=
    funext fun x ↦ shrink_point x.val x.property
  rw [eq]
  refine (quotient _ m J).continuous.comp ?_
  have hc : Continuous fun x : ↥(point ⁻¹' A) ↦ x.val.val :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((hc.fst.subtype_mk fun x ↦ x.property).prodMk hc.snd).subtype_mk (fun x ↦ (f x).property)

def extendRaw (x : Raw (Subtype.val : ↥S → ℂ) m J) : Raw id m J :=
  ⟨(x.val.1.val,x.val.2),x.property⟩

def extend (S : Set ℂ) (m : ℕ) (J : Type v) [Fintype J] :
    subfamily S m J → Variety id m J :=
  Quotient.lift (fun x ↦ point (extendRaw x)) (fun _ _ h ↦
    Quotient.sound ⟨congrArg Subtype.val h.1,h.2⟩)

theorem continuous_extend : Continuous (extend S m J) := by
  apply (quotient _ m J).continuous_iff.mpr
  refine (quotient id m J).continuous.comp (show Continuous (extendRaw (S:=S) (m:=m) (J:=J)) from ?_)
  exact (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val))).subtype_mk fun x ↦ x.property

theorem shrink_extend (x : subfamily S m J) (h : parameter id m J (extend S m J x) ∈ S) :
    shrink (S:=S) ⟨extend S m J x,h⟩ = x := by
  obtain ⟨x,rfl⟩ := (quotient _ m J).surjective x
  exact shrink_point (extendRaw x) h


end Pencil
end BUFM.Singular
end
