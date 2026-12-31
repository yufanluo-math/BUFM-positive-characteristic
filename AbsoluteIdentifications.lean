import AlexanderRestriction



/-! # Two absolute identifications for duality on closed subsets
In the convention for positive-degree singular chains, relative homology
for the empty subspace is absolute homology. Pullback through a
homeomorphism is invertible on the cochain quotient. -/

noncomputable section
namespace BUFM.Singular
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 480000
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ}

namespace Pair
theorem supported_empty (n : ℕ) : supported (∅ : Set X) n = ⊥ := by
  have hf : chains n (inclusion (∅ : Set X)) = 0 := by
    apply FreeAbelianGroup.lift.ext
    intro s
    let a : Simplex n := ⟨_,single_mem_stdSimplex ℝ (0 : Fin (n+1))⟩
    exact False.elim (s a).prop
  unfold supported
  rw [hf]
  exact AddMonoidHom.range_zero

theorem restrict_empty (n : ℕ) :
    Function.Bijective (restrict (∅ : Set X) n) := by
  constructor
  · intro a b h
    rw [← sub_eq_zero,← map_sub] at h
    rw [← sub_eq_zero]
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) (a-b)
    change cl n x = _ at hx
    rw [← hx,restrict_mk] at h
    have hb : incl (∅ : Set X) n x ∈ B ∅ n := (QuotientAddGroup.eq_zero_iff _).mp h
    change x.val ∈ (boundary (n+1)).range ⊔ supported (∅ : Set X) (n+1) at hb
    rw [supported_empty,sup_bot_eq] at hb
    rw [← hx]
    apply (QuotientAddGroup.eq_zero_iff x).mpr
    obtain ⟨c,hc⟩ := hb
    exact ⟨c,Subtype.ext hc⟩
  intro a
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (B (∅ : Set X) n) a
  have hx : boundary n x.val ∈ supported (∅ : Set X) n := x.prop
  rw [supported_empty] at hx
  exact ⟨cl n ⟨x.val,show boundary n x.val = 0 from hx⟩,rfl⟩

theorem restrict_full_complement (n : ℕ) :
    Function.Bijective (restrict (Set.univ : Set X)ᶜ n) := by
  rw [Set.compl_univ]
  exact restrict_empty n

end Pair

namespace Integral
theorem pull_identity (n : ℕ) (a : Coh X n) :
    pullCoh n (ContinuousMap.id X) a = a := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary (X:=X) n).range a
  apply congrArg (cls n)
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  exact congrArg c.val (chains_id x)

theorem pull_composite (n : ℕ) (f : C(X,Y)) (g : C(Y,Z)) (a : Coh Z n) :
    pullCoh n (g.comp f) a = pullCoh n f (pullCoh n g a) := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary (X:=Z) n).range a
  apply congrArg (cls n)
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  exact congrArg c.val (chains_comp f g x)

def onSpace (e : X ≃ₜ Y) : C(X,Y) := ⟨e,e.continuous⟩

theorem pull_inverse (n : ℕ) (e : X ≃ₜ Y) (a : Coh Y n) :
    pullCoh n (onSpace e.symm) (pullCoh n (onSpace e) a) = a := by
  rw [← pull_composite, show (onSpace e).comp (onSpace e.symm) =
      ContinuousMap.id Y by ext y; exact e.apply_symm_apply y, pull_identity]

def pullEquiv (n : ℕ) (e : X ≃ₜ Y) : Coh Y n ≃+ Coh X n where
  toFun := pullCoh n (onSpace e)
  invFun := pullCoh n (onSpace e.symm)
  left_inv := pull_inverse n e
  right_inv := pull_inverse n e.symm
  map_add' := map_add _

end Integral
end BUFM.Singular
end
