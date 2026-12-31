import CoreBatch10233
import Mathlib.GroupTheory.Perm.Cycle.Type



set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
variable {G : Type u} [Group G] {a b c g x y z : G}
open Matrix
variable {k : Type v} [Field k] [CharP k 2]
    {X Y Z : M₂ k}

namespace Rep
variable (ρ : Rep G k)
variable [Finite G]

theorem odd_cen (hx : ρ.tr x ≠ 0) : Odd (cn x) := by
  rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
  intro e
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' 2 e
  obtain ⟨h,n⟩ := orderOf_eq_prime_iff.mp ha
  have ne : (a : G) ≠ 1 := fun z ↦ n (Subtype.ext z)
  apply ρ.cen_reg hx ne a.property
  exact (ρ.involution _).mp (congrArg Subtype.val ((sq a).symm.trans h))

theorem large_cen (hx : ρ.tr x ≠ 0) : 3 ≤ cn x := by
  have h := cn_min (ρ.regular hx)
  obtain ⟨m,hm⟩ := ρ.odd_cen hx
  omega

theorem twice_norm (hx : ρ.tr x ≠ 0) (e : g*x*g⁻¹=x⁻¹) :
    nn x = 2*cn x := by
  have hx' := ρ.regular hx
  have hg : g ∈ (cen x).normalizer := by
    apply TransitiveCommute.normalizes ρ.transitive hx' hx' (mem_cen.mpr rfl)
    rw [e]
    exact (cen x).inv_mem (mem_cen.mpr rfl)
  have hg' : g ∉ cen x := by
    intro h
    have t : x = x⁻¹ := by rw [← e,← mem_cen.mp h,mul_inv_cancel_right]
    exact hx ((ρ.involution x).mp (by conv_rhs => rw [← mul_inv_cancel x]
                                      exact congrArg _ t))
  let A := (cen x : Set G)
  let B := (fun a ↦ g*a) '' A
  have u : ((cen x).normalizer : Set G) = A ∪ B := by
    ext y
    constructor
    · intro hy
      rcases ρ.conjugate_options hx hy with m|m
      · exact .inl m
      right
      refine ⟨g⁻¹*y,mem_cen.mpr ?_,by group⟩
      have h : g⁻¹*y*x*(g⁻¹*y)⁻¹=x := by
        rw [show g⁻¹*y*x*(g⁻¹*y)⁻¹=g⁻¹*(y*x*y⁻¹)*g by group,m,← e]
        group
      exact (mul_inv_eq_iff_eq_mul.mp h).symm
    rintro (hy|⟨a,ha,rfl⟩)
    · exact (cen x).le_normalizer hy
    · exact (cen x).normalizer.mul_mem hg ((cen x).le_normalizer ha)
  have d : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨a,ha,rfl⟩
    apply hg'
    simpa using (cen x).mul_mem h ((cen x).inv_mem ha)
  change ((cen x).normalizer : Set G).ncard = 2*A.ncard
  rw [u,Set.ncard_union_eq d,show B.ncard = A.ncard from
    Set.ncard_image_of_injective _ (mul_right_injective g),two_mul]

theorem norm_options (hx : ρ.tr x ≠ 0) :
    nn x = cn x ∨ nn x = 2*cn x := by
  by_cases e : ∃ g : G, g*x*g⁻¹=x⁻¹
  · exact .inr (ρ.twice_norm hx e.choose_spec)
  left
  have h : (cen x).normalizer = cen x := le_antisymm
    (fun g hg ↦ (ρ.conjugate_options hx hg).resolve_right fun l ↦ e ⟨g,l⟩) (cen x).le_normalizer
  rw [nn,h]

include ρ in
theorem abelian (h : Odd (Nat.card G)) (x y : G) : x*y=y*x := by
  apply odd_commute ρ.transitive _ x y
  intro z hz
  have t : ρ.tr z ≠ 0 := by
    intro t
    have ht : orderOf z = 2 := orderOf_eq_prime ((sq z).trans ((ρ.involution _).mpr t)) hz
    apply Nat.not_even_iff_odd.mpr h
    rw [even_iff_two_dvd,← ht]
    exact orderOf_dvd_natCard z
  refine (ρ.norm_options t).resolve_right fun he ↦ Nat.not_even_iff_odd.mpr h ?_
  rw [even_iff_two_dvd]
  exact (show 2 ∣ nn z from ⟨cn z,he⟩).trans (Subgroup.card_subgroup_dvd_card _)

end Rep

end BUFM.Dwork.Pencils.Dyad
end

