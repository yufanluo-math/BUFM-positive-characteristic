import DyadField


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
namespace BasisPair
variable {ρ : Rep G k} (p : BasisPair ρ) [Finite G]

theorem first_squared : p.x*p.x = 1 :=
  ρ.inj (by rw [map_mul,p.first,upper_invol,map_one])

theorem first_ne : p.x ≠ 1 := by
  intro e
  exact one_ne_zero (α:=k) (inject_U (p.first.symm.trans
    (by rw [e,map_one,unit_upper])))

theorem cen_iff {g : G} : g ∈ cen p.x ↔ ∃ a, ρ.a g = U a := by
  rw [mem_cen,← ρ.mul_iff,p.first,upper_comm one_ne_zero (ρ.det g)]

theorem cen_size : cn p.x = Nat.card p.field := by
  choose c hc using fun a : p.field ↦ show upper ρ a from a.property
  let u : p.field → cen p.x := fun a ↦ ⟨c a,p.cen_iff.mpr ⟨a,hc a⟩⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective u ?_)
  constructor
  · intro a b e
    exact Subtype.ext (inject_U ((hc a).symm.trans
      ((congrArg ρ.a (congrArg Subtype.val e)).trans (hc b))))
  rintro ⟨g,hg⟩
  obtain ⟨a,ha⟩ := p.cen_iff.mp hg
  exact ⟨⟨a,g,ha⟩,Subtype.ext (ρ.inj ((hc _).trans ha.symm))⟩

theorem upper_diag {X : M₂ k} (he : X 1 0 = 0) (d : X.det=1) :
    X 0 0 ≠ 0 ∧ X 1 1 = (X 0 0)⁻¹ ∧ X*U 1=U (X 0 0^2)*X := by
  rw [det_fin_two,he,mul_zero,sub_zero] at d
  obtain ⟨nz,u⟩ := dual d
  refine ⟨nz,u,?_⟩
  apply matrix_ext₂ <;> simp [mul_apply,Fin.sum_univ_two,U,he]
  rw [sq,mul_assoc,d,mul_one,add_comm]

theorem norm_iff {g : G} : g ∈ (cen p.x).normalizer ↔ ρ.a g 1 0 = 0 := by
  constructor
  · intro hg
    obtain ⟨a,ha⟩ := p.cen_iff.mp
      ((Subgroup.mem_normalizer_iff.mp hg _).mp (mem_cen.mpr rfl))
    have e : ρ.a g * U 1 = U a * ρ.a g := by
      rw [← p.first,← ha,← map_mul,← map_mul,mul_assoc,mul_assoc,inv_mul_cancel,mul_one]
    have t := congrArg (fun X : M₂ k ↦ X 1 1) e
    simpa [mul_apply,Fin.sum_univ_two,U] using t
  intro hg
  apply TransitiveCommute.normalizes ρ.transitive p.first_ne p.first_ne (mem_cen.mpr rfl)
  refine p.cen_iff.mpr ⟨ρ.a g 0 0^2,?_⟩
  rw [map_mul,map_mul,p.first,(upper_diag hg (ρ.det g)).2.2,mul_assoc,← map_mul,
    mul_inv_cancel,map_one,mul_one]

def tor (ρ : Rep G k) : Set G := {g | ∃ a, a ≠ 0 ∧ ρ.a g = D a}

theorem diag_scale {g : G} (h : g ∈ (cen p.x).normalizer) :
    ρ.a g 0 0 ≠ 0 ∧ ρ.a g 0 0 ^ 2 ∈ p.field := by
  obtain ⟨n,_,e⟩ := upper_diag (p.norm_iff.mp h) (ρ.det g)
  refine ⟨n,g*p.x*g⁻¹,?_⟩
  rw [map_mul,map_mul,p.first,e,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem tor_square {g : G} (h : g ∈ tor ρ) : ρ.a g 0 0 ≠ 0 ∧ ρ.a g 0 0 ^ 2 ∈ p.field :=
  p.diag_scale (p.norm_iff.mpr (by obtain ⟨a,_,e⟩ := h;rw [e];rfl))

theorem tor_diag {g : G} (h : g ∈ tor ρ) : ρ.a g = D (ρ.a g 0 0) := by
  obtain ⟨a,_,e⟩ := h
  rw [e]
  rfl

theorem tor_size [Finite k] : (tor ρ).ncard = Nat.card p.field - 1 := by
  let T : Set p.field := Set.univ \ {0}
  have card : T.ncard = Nat.card p.field - 1 := by
    unfold T
    rw [Set.ncard_diff_singleton_of_mem (Set.mem_univ _),Set.ncard_univ]
  rw [← card]
  let f : tor ρ → T := fun g ↦
    ⟨⟨_,(p.tor_square g.property).2⟩,trivial,
      fun e ↦ (pow_ne_zero 2 (p.tor_square g.property).1) (congrArg Subtype.val e)⟩
  change Nat.card (tor ρ) = Nat.card T
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro g h eq
    have e : ρ.a g.val 0 0=ρ.a h.val 0 0 :=
      sq_eq (congrArg (fun z : T ↦ z.val.val) eq)
    exact Subtype.ext (ρ.inj (by rw [tor_diag g.property,tor_diag h.property,e]))
  intro a
  have ne : a.val.val ≠ 0 := fun e ↦ a.property.2 (Subtype.ext e)
  obtain ⟨z,g,hz,hg,h⟩ := p.torus a.val.property ne
  exact ⟨⟨g,z,hz,hg⟩,Subtype.ext (Subtype.ext (show ρ.a g 0 0^2 = _ from by rw [hg];exact h))⟩

end BasisPair

end BUFM.Dwork.Pencils.Dyad
end

