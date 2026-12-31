import CircuitReturn



/-! # Following a continuous family of points over one path -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace LocalSystem
universe z
variable {B : Type u} {E : Type v} {F : Type w} [TopologicalSpace B]
    [TopologicalSpace E] [TopologicalSpace F] {p : E → B}
    {b : B} {n : ℕ}
open scoped unitInterval
variable {l r : B} {a d : Trivialization F p} {U : Set B}

/-- Jointly continuous movement above a path. No lifting property is imposed. -/
structure Passage (p : E → B) (U : Set B)
    {l r : B} (f : C(F,Over p l)) (g : C(F,Over p r)) where
  path : Path l r
  inside : ∀ t, path t ∈ U
  move : C(I × F,E)
  above : ∀ t x, p (move (t,x)) = path t
  beginAt : ∀ x, move (0,x) = (f x).val
  endAt : ∀ x, move (1,x) = (g x).val

namespace Passage
variable {f : C(F,Over p l)} {g : C(F,Over p r)}

def readAt (a : Trivialization F p) (h : l ∈ a.baseSet) (f : C(F,Over p l)) :
    C(F,F) where
  toFun x := (a (f x).val).2
  continuous_toFun := by
    apply Continuous.snd
    refine a.toPartialHomeomorph.continuousOn.comp_continuous f.continuous.subtype_val ?_
    intro x
    exact a.mem_source.mpr ((show p (f x).val = l from (f x).prop).symm ▸ h)

theorem compare (v : Passage p U f g) (h : U ⊆ a.baseSet)
    (hl : l ∈ a.baseSet) (hr : r ∈ a.baseSet) :
    (readAt a hl f).Homotopic (readAt a hr g) := by
  refine ⟨⟨⟨fun q ↦ (a (v.move q)).2,?_⟩,?_,?_⟩⟩
  · refine (a.toPartialHomeomorph.continuousOn.comp_continuous v.move.continuous ?_).snd
    rintro ⟨t,x⟩
    apply a.mem_source.mpr
    rw [v.above]
    exact h (v.inside t)
  · intro x
    exact congrArg (fun y ↦ (a y).2) (v.beginAt x)
  · intro x
    exact congrArg (fun y ↦ (a y).2) (v.endAt x)

theorem change (ha : l ∈ a.baseSet) (hd : l ∈ d.baseSet) (f : C(F,Over p l)) :
    (switch a d l).comp (readAt a ha f) = readAt d hd f := by
  ext x
  have e : p (f x).val = l := (f x).prop
  rw [ContinuousMap.comp_apply,switch_on_fun _ _ ha hd]
  have h := a.coordChange_apply_snd d (p:=(f x).val) (by rw [e];exact ha)
  rw [e] at h
  exact h

theorem varying (e : JoinedIn (a.baseSet ∩ d.baseSet) l r) :
    (switch a d l).Homotopic (switch a d r) := by
  obtain ⟨γ,hγ⟩ := e
  refine ⟨⟨⟨fun x ↦ switch a d (γ x.1) x.2,?_⟩,?_,?_⟩⟩
  · exact (switch_joint a d).comp_continuous
      ((γ.continuous.comp continuous_fst).prodMk continuous_snd) (fun x ↦ ⟨hγ _,mem_univ _⟩)
  · intro x
    exact congrArg (fun y ↦ switch a d y x) γ.source
  · intro x
    exact congrArg (fun y ↦ switch a d y x) γ.target

end Passage

end LocalSystem
end BUFM.Singular
end
