import DyadBorel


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

include p in
theorem anti_exists : ∃ (g : G) (z : k), z ≠ 0 ∧ ρ.a g = J z := by
  obtain ⟨z,g,hz,w,_⟩ := p.duality ⟨_,p.first⟩ one_ne_zero
  exact ⟨g,z,hz,w⟩

theorem inverse_diag {a : k} (ha : a ≠ 0) (e : ρ.a g = D a) :
    ρ.a g⁻¹ = D a⁻¹ := by
  rw [← one_mul (D _),← map_one ρ.a,← inv_mul_cancel g,map_mul,mul_assoc,e,
    diag_inv ha,mul_one]

theorem norm_size [Finite k] :
    nn p.x = Nat.card p.field * (Nat.card p.field - 1) := by
  let C := cen p.x
  have n {b : G} (hb : b ∈ tor ρ) : b ∈ C.normalizer := by
    obtain ⟨a,_,e⟩ := hb
    exact p.norm_iff.mpr (by rw [e]; rfl)
  let f : C × (tor ρ) → C.normalizer := fun x ↦ ⟨x.1*x.2,
    C.normalizer.mul_mem (C.le_normalizer x.1.property) (n x.2.property)⟩
  have first (c : C) (b : tor ρ) : ρ.a (f (c,b)).val 0 0 = ρ.a b.val 0 0 := by
    obtain ⟨a,ha⟩ := p.cen_iff.mp c.property
    obtain ⟨t,_,ht⟩ := b.property
    change ρ.a (c.val*b.val) 0 0 = _
    rw [map_mul,ha,ht]
    simp [U,D,mul_apply,Fin.sum_univ_two]
  have inj : Injective f := by
    rintro ⟨x,y⟩ ⟨z,w⟩ e
    have a := congrArg (fun t : C.normalizer ↦ ρ.a t.val 0 0) e
    dsimp only at a
    rw [first,first] at a
    obtain rfl : y=w := Subtype.ext (ρ.inj (by rw [tor_diag y.property,tor_diag w.property,a]))
    exact Prod.ext (Subtype.ext (mul_right_cancel (congrArg Subtype.val e))) rfl
  have surj : Surjective f := by
    rintro ⟨g,hg⟩
    obtain ⟨ne,m⟩ := p.diag_scale hg
    obtain ⟨a,b,na,hb,eq⟩ := p.torus m (pow_ne_zero _ ne)
    obtain rfl : a=ρ.a g 0 0 := sq_eq eq
    have h₀ := p.norm_iff.mp hg
    have h₁ := (upper_diag h₀ (ρ.det g)).2.1
    have hx : g*b⁻¹ ∈ C := by
      refine p.cen_iff.mpr ⟨ρ.a g 0 1 * ρ.a g 0 0,?_⟩
      rw [map_mul,inverse_diag ne hb]
      apply matrix_ext₂ <;> simp [D,U,Matrix.mul_apply,Fin.sum_univ_two,h₀,h₁,ne]
    exact ⟨(⟨g*b⁻¹,hx⟩,⟨b,_,ne,hb⟩),Subtype.ext (show g*b⁻¹*b=g by group)⟩
  rw [← p.tor_size,← p.cen_size]
  change Nat.card C.normalizer = Nat.card C * Nat.card (tor ρ)
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm

theorem noncentral {a : k} (n : a ≠ 0) (ne : a ≠ 1) : a ≠ a⁻¹ := by
  intro h
  exact ne (sq_eq (by rw [sq,show a*a=1 from (congrArg (a*·) h).trans (mul_inv_cancel₀ n),one_pow]))

theorem tor_centralizer {g : G} {a : k} (n : a ≠ 0) (ne : a ≠ 1) (he : ρ.a g = D a) :
    (cen g : Set G) = tor ρ := by
  ext z
  rw [SetLike.mem_coe,mem_cen,← ρ.mul_iff,he]
  constructor
  · intro h
    have b := congrArg (fun X : M₂ k ↦ X 0 1) h
    have c := congrArg (fun X : M₂ k ↦ X 1 0) h
    simp [mul_apply,Fin.sum_univ_two,D] at b c
    have u : ρ.a z 0 1=0 := by
      by_contra hu
      exact noncentral n ne (mul_right_cancel₀ hu (b.trans (mul_comm _ _)))
    have v : ρ.a z 1 0=0 := by
      by_contra hv
      exact noncentral n ne (mul_right_cancel₀ hv ((mul_comm _ _).trans c.symm))
    obtain ⟨e,t,_⟩ := upper_diag v (ρ.det z)
    exact ⟨_,e,matrix_ext₂ rfl u v t⟩
  rintro ⟨b,_,r⟩
  rw [r]
  apply matrix_ext₂ <;> simp [mul_apply,Fin.sum_univ_two,D,mul_comm]

theorem split_exists [Finite k] (h : 4 ≤ Nat.card p.field) :
    ∃ g : G, ρ.tr g ≠ 0 ∧ cn g = Nat.card p.field - 1 ∧ nn g = 2*(Nat.card p.field - 1) := by
  obtain ⟨x,hx⟩ : ∃ x : p.field, x ∉ ({0,1} : Set p.field) := by
    by_contra! h'
    have e := Set.ncard_le_ncard (show Set.univ ⊆ ({0,1} : Set p.field) from fun a _ ↦ h' a)
    rw [Set.ncard_univ] at e
    have t := Set.ncard_insert_le (0:p.field) ({1}:Set p.field)
    rw [Set.ncard_singleton] at t
    omega
  have n : x.val ≠ 0 := fun e ↦ hx (Or.inl (Subtype.ext e))
  have m : x.val ≠ 1 := fun e ↦ hx (Or.inr (Subtype.ext e))
  obtain ⟨a,g,na,e,s⟩ := p.torus x.property n
  have ne : a ≠ 1 := fun h' ↦ m (s.symm.trans (by rw [h',one_pow]))
  have nz : ρ.tr g ≠ 0 := by
    rw [Rep.tr,e,← sub_eq_tr]
    exact sub_ne_zero.mpr (noncentral na ne)
  have eq : cn g = Nat.card p.field - 1 := by
    change (cen g : Set G).ncard = _
    rw [tor_centralizer na ne e,p.tor_size]
  obtain ⟨w,z,hz,r⟩ := p.anti_exists
  have inv : w*g*w⁻¹=g⁻¹ := by
    apply ρ.inj
    rw [map_mul,map_mul,r,e,diag_anti,inverse_diag na e,← r,mul_assoc,
       ← map_mul,mul_inv_cancel,map_one,mul_one]
  exact ⟨g,nz,eq,by rw [ρ.twice_norm nz inv,eq]⟩

end BasisPair

end BUFM.Dwork.Pencils.Dyad
end

