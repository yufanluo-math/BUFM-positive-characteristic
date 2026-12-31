import CoreBatch00699



/-! # Passing from a semisimple algebraic quotient to arbitrary radical quotients -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 330000
variable {k ι κ : Type u} [Field k] [Fintype ι] [dd : DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {H L : Subgroup (GL ι k)} {B P : Subgroup (GL κ k)}
    {f : H →* GL κ k}

/-- Matrix entries regular on the closed affine embedding of the source. -/
def Morphism (f : H →* GL κ k) : Prop :=
  ∀ i j : κ, ∃ q : Pol ι k, ∀ x : H, plug x.val q = (f x).val i j

theorem Morphism.regular (h : Morphism f) : Regular f := by
  choose q hq using h
  choose r hr using fun i j ↦ morph_id.inv.pull (q i j)
  let a : Bool × κ × κ → Pol ι k :=
    fun s ↦ if s.1 then r s.2.1 s.2.2 else q s.2.1 s.2.2
  refine ⟨bind₁ a,fun x p ↦ ?_⟩
  have he : (fun s ↦ aeval (coords x.val) (a s)) = coords (f x) := by
    funext s
    rcases s with ⟨b,i,j⟩
    cases b
    · exact hq i j x
    exact (hr i j x.val).trans ((hq i j x⁻¹).trans (by rw [map_inv]; rfl))
  exact (aeval_bind₁ (coords x.val) a p).trans (by rw [he]; rfl)

theorem push_full (f : H →* GL κ k) : push f H = f.range := by
  rw [push,Subgroup.subgroupOf_self,← f.range_eq_map]

theorem Morphism.image [IsAlgClosed k] (h : Morphism f)
    (hh : hull H = H) (hp : (equations H).IsPrime) :
    hull f.range = f.range ∧ (equations f.range).IsPrime := by
  rw [← push_full f]
  exact ⟨h.regular.closed_connected_image le_rfl hh hp,h.regular.prime le_rfl hp⟩

/-- Trivial connected solvable radical. -/
def Semi (H : Subgroup (GL ι k)) : Prop :=
  ∀ R, geometricSoluble R → R ≤ H → H ≤ R.normalizer → R = ⊥

theorem Semi.perfect (h : Semi H)
    (hc : ∃ C : Subgroup (GL ι k), hull C = C ∧ (equations C).IsPrime ∧ C ≤ H ∧
      C ≤ Subgroup.centralizer (H : Set (GL ι k)) ∧
      ∀ x : H, ∃ y ∈ commutator H, ∃ t ∈ C, x.val = y.val*t) :
    commutator H = ⊤ := by
  let o := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have heq : o.toDecidableEq = dd := Subsingleton.elim _ _
  subst dd
  obtain ⟨C,hz,hp,hl,hs,he⟩ := hc
  have hC := h C ⟨hz,hp,Radical.solvable_central hl hs⟩ hl (Radical.normal_of_central hs)
  refine top_unique ?_
  intro x _
  obtain ⟨y,hy,t,ht,hx⟩ := he x
  rw [hC,Subgroup.mem_bot] at ht
  rw [ht,mul_one] at hx
  exact (Subtype.ext hx : x = y).symm ▸ hy

theorem commutators {G J : Type u} [Group G] [Group J] {q : G →* J}
    (hq : Function.Surjective q) : (commutator G).map q = commutator J := by
  rw [commutator_def,Subgroup.map_commutator,Subgroup.map_top_of_surjective q hq,commutator_def]

end BUFM.SingleBlock.Components.Algebraic

namespace BUFM.SingleBlock.Components.Algebraic
open Matrix
universe u
variable {k ι κ : Type u} [Field k] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {H L : Subgroup (GL ι k)} {f : H →* GL κ k}
theorem perfect_quotient (hk : geometricSoluble (pull f ⊥)) (hp : commutator f.range = ⊤)
    (hr : Radical.IsRadical H L) :
    letI := Subgroup.normal_subgroupOf_of_le_normalizer hr.2.2.1
    commutator (H ⧸ L.subgroupOf H) = ⊤ := by
  letI := Subgroup.normal_subgroupOf_of_le_normalizer hr.2.2.1
  have hs := hr.2.2.2 _ hk (sub f ⊥) (normal f)
  rw [← commutators (QuotientGroup.mk'_surjective (L.subgroupOf H))]
  refine top_unique ?_
  intro z _
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (L.subgroupOf H) z
  have hg : f.rangeRestrict x ∈ (commutator H).map f.rangeRestrict := by
    rw [commutators f.rangeRestrict_surjective,hp]
    exact Subgroup.mem_top _
  obtain ⟨y,hy,he⟩ := hg
  refine ⟨y,hy,QuotientGroup.eq_iff_div_mem.mpr ?_⟩
  apply hs
  apply (at_pull f ⊥ (y / x)).mpr
  rw [map_div,show f y = f x from congrArg Subtype.val he,div_eq_mul_inv,mul_inv_cancel]
  exact Subgroup.one_mem _

end BUFM.SingleBlock.Components.Algebraic
end
#print axioms BUFM.SingleBlock.Components.Algebraic.Morphism.image
#print axioms BUFM.SingleBlock.Components.Algebraic.perfect_quotient
