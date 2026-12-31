import HomologySections



/-! # The return homeomorphism on a pair of overlapping charts -/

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

structure Circuit (p : E → B) (F : Type w) [TopologicalSpace F] (b l r : B) where
  main : Trivialization F p
  side : Trivialization F p
  atBase : b ∈ main.baseSet
  lower : l ∈ main.baseSet ∩ side.baseSet
  upper : r ∈ main.baseSet ∩ side.baseSet

namespace Circuit
variable {l r : B} (C : Circuit p F b l r) (D : Atlas p F)

def returnMap : F ≃ₜ F :=
  let u := (D.e b).coordChangeHomeomorph C.main (D.covers b) C.atBase
  let h := C.main.coordChangeHomeomorph C.side C.lower.1 C.lower.2
  let k := C.side.coordChangeHomeomorph C.main C.upper.2 C.upper.1
  let q := C.main.coordChangeHomeomorph (D.e b) C.atBase (D.covers b)
  ((u.trans h).trans k).trans q

theorem as_composite : asMap (C.returnMap D) =
    (switch C.main (D.e b) b).comp ((switch C.side C.main r).comp
      ((switch C.main C.side l).comp (switch (D.e b) C.main b))) := by
  rw [switch_on _ _ C.atBase (D.covers _),switch_on _ _ C.upper.2 C.upper.1,
    switch_on _ _ C.lower.1 C.lower.2,switch_on _ _ (D.covers _) C.atBase]
  rfl

variable [LocPathConnectedSpace B]

theorem across (v : Sheet F n) :
    ∃ x y z : Sheet F n, D.plane C.main x b = (D.label n b v).val ∧
      D.plane C.main x l = D.plane C.side y l ∧
      D.plane C.main z r = D.plane C.side y r ∧
      D.plane C.main z b = (D.label n b (act (asMap (C.returnMap D)) v)).val := by
  let x := act (switch (D.e b) C.main b) v
  let y := act (switch C.main C.side l) x
  let z := act (switch C.side C.main r) y
  refine ⟨x,y,z,?_,D.bridge _ _ C.lower.1 C.lower.2 x,(D.bridge _ _ C.upper.2 C.upper.1 y).symm,?_⟩
  · exact (D.bridge _ _ (D.covers b) C.atBase v).symm.trans (D.preferred b v)
  rw [C.as_composite,act_comp,act_comp,act_comp]
  exact (D.bridge _ _ C.atBase (D.covers b) z).trans (D.preferred _ _)
end Circuit

end LocalSystem
end BUFM.Singular
end
