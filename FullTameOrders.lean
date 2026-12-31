import InertiaRadicals



/-! # A simultaneous generator without choosing compatible radicals -/
noncomputable section
namespace BUFM.PositiveBG.TameTower
open IsLocalRing Primes Tame Topology
open PlaceRing.DirectArtin.AlgebraicUnits TameGeometry.MatrixTheorem
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 340000
open scoped Classical
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP (ResidueField R) ℓ]

variable {π : R} (L : RootLaw R ℓ) (hπ : Irreducible π)
omit [Finite (ResidueField R)] [Fact ℓ.Prime] [CharP (ResidueField R) ℓ]
    [IsAdicComplete (maximalIdeal R) R] [IsDiscreteValuationRing R] in
theorem mu_order (i : Level ℓ) : Nat.card (Mu R i) = i.n := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Coefficient.Closure R) i.n
  exact Nat.card_eq_fintype_card.trans hζ.card_rootsOfUnity

theorem test_surj (i : Level ℓ) : Function.Surjective (test L hπ i) := by
  let χ := test L hπ i
  let d := Nat.card χ.range
  have hd : d ∣ i.n := (mu_order (R:=R) i) ▸ χ.range.card_subgroup_dvd_card
  have he : ∀ g : inertia R, χ (g ^ d) = 1 := by
    intro g
    rw [map_pow]
    exact congrArg Subtype.val (pow_card_eq_one' (x:=χ.rangeRestrict g))
  have hv : i.n ∣ d := by
    apply ramified_power L i.pos i.good hπ (x:=(radical π i)^d)
    · rw [← pow_mul,mul_comm,pow_mul,radical_pow,← map_pow]
    intro g
    have hc := congrArg (fun u : Mu R i ↦ u.val.val) (he g)
    rw [map_pow] at hc
    change ((test L hπ i g ^ d).val.val) = 1 at hc
    rw [rootsOfUnity.coe_pow,test_val,div_pow,
      div_eq_one_iff_eq (pow_ne_zero d (root_nonzero hπ.ne_zero i.pos (radical_pow π i)))] at hc
    rw [map_pow,hc]
  apply MonoidHom.range_eq_top.mp
  apply Subgroup.eq_top_of_card_eq
  exact (Nat.dvd_antisymm hd hv).trans (mu_order (R:=R) i).symm

omit [CharZero R] [Finite (ResidueField R)] [Fact ℓ.Prime] [CharP (ResidueField R) ℓ] in
theorem kernel_mono {i j : Level ℓ} (hd : i.n ∣ j.n) :
    (test L hπ j).ker ≤ (test L hπ i).ker := by
  obtain ⟨s,hs⟩ := hd
  intro g hg
  have hx : (radical π j ^ s)^i.n = base R π := by
    rw [← pow_mul,mul_comm,← hs,radical_pow]
  exact (test_trivial L hπ i g hx).mpr (by
    rw [map_pow,(test_trivial L hπ j g (radical_pow π j)).mp hg])

def Generates (τ : inertia R) (i : Level ℓ) : Prop :=
  ∀ a : Mu R i, ∃ r : ℕ, (test L hπ i τ)^r = a

theorem descends {τ : inertia R} {i j : Level ℓ} (hd : i.n ∣ j.n) (h : Generates L hπ τ j) :
    Generates L hπ τ i := by
  intro a
  obtain ⟨g,rfl⟩ := test_surj L hπ i a
  obtain ⟨r,hr⟩ := h (test L hπ j g)
  have hk : (τ^r)*g⁻¹ ∈ (test L hπ j).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_pow,map_inv,hr,mul_inv_cancel]
  have hh := MonoidHom.mem_ker.mp (kernel_mono L hπ hd hk)
  rw [map_mul,map_pow,map_inv,mul_inv_eq_one] at hh
  exact ⟨r,hh⟩

theorem all_generators : ∃ τ : inertia R, ∀ i, Generates L hπ τ i := by
  haveI := compact_inertia (R:=R)
  let C (i : Level ℓ) := {g | Generates L hπ g i}
  have hc (i : Level ℓ) : IsClosed (C i) := by
    let f := fun x : Mu R i ↦ ∀ a : Mu R i, ∃ r : ℕ, x ^ r = a
    have eq : C i = {g | (f ∘ test L hπ i) g = True} := by
      ext g
      simp only [C,Set.mem_setOf_eq,eq_iff_iff,iff_true,Function.comp_apply];rfl
    rw [eq]
    exact ((test_lc L hπ i).comp f).isClosed_fiber _
  have hn (i : Level ℓ) : (C i).Nonempty := by
    obtain ⟨a,ha⟩ := IsCyclic.exists_monoid_generator (α:=Mu R i)
    obtain ⟨g,rfl⟩ := test_surj L hπ i a
    exact ⟨g,fun x ↦ ha x⟩
  have hd : Directed (· ⊇ ·) C := fun i j ↦
    ⟨i.join j,fun _ h ↦ descends L hπ (dvd_mul_right ..) h,
      fun _ h ↦ descends L hπ (dvd_mul_left ..) h⟩
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    hd hn (fun i ↦ (hc i).isCompact) hc
  exact ⟨g,Set.mem_iInter.mp hg⟩

end BUFM.PositiveBG.TameTower
end
