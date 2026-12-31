import FibrePassage



/-! # Recovering the return from three continuous transports over a circuit -/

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

variable {V L R : Set B} {θ : F ≃ₜ Over p b} {f : C(F,F)}

def locate (θ : F ≃ₜ Over p b) : C(F, Over p b) := ⟨θ,θ.continuous⟩

structure Trip (p : E → B) (θ : F ≃ₜ Over p b) (U V L R : Set B) (f : C(F,F)) where
  low : B
  high : B
  inLow : low ∈ L
  inHigh : high ∈ R
  after : C(F, Over p low)
  before : C(F, Over p high)
  leave : Passage p U (locate θ) after
  round : Passage p V after before
  arrive : Passage p U before ((locate θ).comp f)

open Passage

theorem throughSwitch {i : C(F,Over p r)} {g : C(F,F)}
    {ha : r ∈ a.baseSet} {hd : r ∈ d.baseSet}
    (e : JoinedIn (a.baseSet ∩ d.baseSet) l r) (h : g.Homotopic (readAt a ha i)) :
    ((switch a d l).comp g).Homotopic (readAt d hd i) := by
  rw [← Passage.change ha hd i]
  exact h.hcomp (varying e)

theorem throughFixed {i : C(F,Over p r)} {g : C(F,F)}
    {ha : r ∈ a.baseSet} {hd : r ∈ d.baseSet} (h : g.Homotopic (readAt a ha i)) :
    ((switch a d r).comp g).Homotopic (readAt d hd i) :=
  throughSwitch (JoinedIn.refl ⟨ha,hd⟩) h

theorem identified {D : Atlas p F} (hd : D.Marked θ) (f : C(F,F)) :
    readAt (D.e b) (D.covers b) ((locate θ).comp f) = f :=
  ContinuousMap.ext (fun x ↦ hd (f x))

namespace Trip
variable (T : Trip p θ U V L R f) (C : Circuit p F b l r) (D : Atlas p F)

theorem comparison (hd : D.Marked θ)
    (hu : U ⊆ C.main.baseSet) (hv : V ⊆ C.side.baseSet)
    (hl : JoinedIn (C.main.baseSet ∩ C.side.baseSet) l T.low)
    (hr : JoinedIn (C.side.baseSet ∩ C.main.baseSet) r T.high) :
    (asMap (C.returnMap D)).Homotopic f := by
  have x : (switch (D.e b) C.main b).Homotopic (readAt C.main C.atBase (locate θ)) := by
    have e := throughFixed (a:=D.e b) (d:=C.main) (ha:=D.covers b) (hd:=C.atBase)
      (i:=locate θ) (g:=.id F) (by
        have h : readAt (D.e b) (D.covers b) (locate θ) = .id F := ContinuousMap.ext hd
        rw [h])
    exact e
  have h₁ := x.trans (T.leave.compare hu C.atBase hl.target_mem.1)
  have h₂ := (throughSwitch (hd:=hl.target_mem.2) hl h₁).trans
    (T.round.compare hv hl.target_mem.2 hr.target_mem.1)
  have h₃ := (throughSwitch (hd:=hr.target_mem.2) hr h₂).trans
    (T.arrive.compare hu hr.target_mem.2 C.atBase)
  have h₄ := throughFixed (d:=D.e b) (hd:=D.covers b) h₃
  rw [identified hd] at h₄
  rw [C.as_composite]
  exact h₄
end Trip

end LocalSystem
end BUFM.Singular
end
