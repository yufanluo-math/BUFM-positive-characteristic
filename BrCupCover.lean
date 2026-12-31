import CoreBatch18213




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open Completions Primes.Catalogue Primes.Catalogue.FinalArrow
namespace Fibre
variable {G M N L U : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : CompactSupport.Action G M} {B : CompactSupport.Action G N}
    {Ω : Places G U}
    {p b : ℕ} [Fact p.Prime]
open CompactSecond.Infinite

namespace Context
variable (C : Context K G U p b)
variable [T2Space G]
lemma surj_of_cover [Fintype U] [Finite M] [Finite N] {j : M →+ N}
    (ha : IsLocallyConstant A) (hm : ∀ x : M, p^b • x = 0)
    (hb : IsLocallyConstant B) (hn : ∀ x : N, p^b • x = 0)
    (hj : LocalRank.Equivariant A B j) (hs : Function.Surjective j)
    (ht : Function.Surjective (pair3 A C.W C.scalar)) :
    Function.Surjective (pair3 B C.W C.scalar) := by
  intro χ
  obtain ⟨y,hy⟩ := ht (χ.comp (cov C.localities hj))
  let P := subaction j hj
  let i := j.ker.subtype
  have hi : LocalRank.Equivariant P A i := fun _ _ ↦ rfl
  let a : invariants (dual P C.W) :=
    ⟨y.val.comp i,fixed_of_eq (A:=P) (B:=C.W)
      (fun g x ↦ inv_equivariant y g (i x))⟩
  have hz : a = 0 := by
    apply C.inj (A:=P) (sub_lc j hj ha)
      (fun x ↦ Subtype.ext (show p^b • x.val = 0 from hm _))
    rw [map_zero]
    apply AddMonoidHom.ext
    intro z
    have h := DFunLike.congr_fun hy (cov C.localities hi z)
    rw [pair3_apply,AddMonoidHom.comp_apply,cov_comp hi (inv_equivariant y)
      (show LocalRank.Equivariant P C.W (y.val.comp i) from inv_equivariant a),
      cov_comp hi hj (show LocalRank.Equivariant P B (j.comp i) from
        fun g x ↦ hj g (i x))] at h
    have h0 : cov C.localities (i:=j.comp i) (A:=P) (B:=B) (fun g x ↦ hj g (i x)) = 0 := by
      let a₀ : invariants (dual P B) := ⟨j.comp i,fixed_of_eq (A:=P) (B:=B)
        (fun g x ↦ hj g (i x))⟩
      change ev3 C.localities P B a₀ = 0
      rw [show a₀ = 0 from Subtype.ext (AddMonoidHom.ext fun x ↦ x.property),map_zero]
    rw [h0,AddMonoidHom.zero_apply,map_zero] at h
    exact h
  have hk : j.ker ≤ y.val.ker := by
    intro x hx
    change y.val x = 0
    exact DFunLike.congr_fun (congrArg Subtype.val hz) (⟨x,hx⟩ : j.ker)
  let l := j.liftOfSurjective hs ⟨y.val,hk⟩
  have hl (x) : l (j x) = y.val x := by simp [l]
  have he : LocalRank.Equivariant B C.W l := by
    intro g x
    obtain ⟨z,rfl⟩ := hs x
    rw [← hj,hl,hl,inv_equivariant]
  refine ⟨⟨l,fixed_of_eq he⟩,AddMonoidHom.ext fun x ↦ ?_⟩
  obtain ⟨z,rfl⟩ := C.epi ha hm hb hn hj hs x
  let w : invariants (dual A C.W) := ⟨l.comp j,fixed_of_eq (A:=A) (B:=C.W)
    (fun g x ↦ by simp only [AddMonoidHom.comp_apply,hj g,he g])⟩
  change C.scalar (cov C.localities he (cov C.localities hj z)) = _
  rw [cov_comp hj he (show LocalRank.Equivariant A C.W (l.comp j) from inv_equivariant w)]
  change pair3 A C.W C.scalar w z = _
  rw [show w = y from Subtype.ext (AddMonoidHom.ext hl),hy]
  rfl

end Context

end Fibre

end BUFM.PositiveBG.GlobalBrauer
end


