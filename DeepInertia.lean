import InertiaRadicals



/-! # The common kernel on all tame radicals -/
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

omit [Finite (ResidueField R)] [CharZero R] [Fact ℓ.Prime] [CharP (ResidueField R) ℓ]
open Coefficient
variable {π : R}

/-- Inertia acting trivially on every prime-to-ℓ root of the chosen uniformizer. -/
def deep (π : R) (ℓ : ℕ) : Subgroup (LocalGroup R) where
  carrier := {g | rho g = 1 ∧ ∀ (i : Level ℓ) (x : Closure R), x^i.n = base R π → g x = x}
  one_mem' := ⟨map_one _,fun _ _ _ ↦ rfl⟩
  mul_mem' := by
    intro g h hg hh
    exact ⟨(map_mul rho g h).trans (by rw [hg.1,hh.1,one_mul]),
      fun i x hx ↦ (congrArg g (hh.2 i x hx)).trans (hg.2 i x hx)⟩
  inv_mem' := by
    intro g hg
    exact ⟨(map_inv rho g).trans (by rw [hg.1,inv_one]),
      fun i x hx ↦ (g.symm_apply_eq).mpr (hg.2 i x hx).symm⟩

instance deepNormal : (deep π ℓ).Normal := by
  constructor
  intro g hg s
  constructor
  · change rho _ = 1
    rw [map_mul,map_mul,map_inv,hg.1,mul_one,mul_inv_cancel]
  intro i x hx
  have hy : (s⁻¹ x)^i.n = base R π := by rw [← map_pow,hx,base_fixed]
  change s (g (s⁻¹ x)) = x
  rw [hg.2 i _ hy]
  exact s.apply_symm_apply x

theorem deep_closed [Finite (ResidueField R)] : IsClosed (deep π ℓ : Set (LocalGroup R)) := by
  let F (x : Closure R) := {g : LocalGroup R | g x = x}
  have hF (x : Closure R) : IsClosed (F x) := by
    have hl : IsLocallyConstant (fun s : LocalGroup R ↦ s x) := NormSymbol.radical_lc x
    exact hl.isClosed_fiber x
  have he : (deep π ℓ : Set (LocalGroup R)) = (rho (R:=R) ⁻¹' {1}) ∩
      ⋂ (i : Level ℓ) (x : Closure R) (_ : x^i.n = base R π), F x := by
    ext g
    rw [Set.mem_inter_iff]
    simp only [Set.mem_iInter]
    rfl
  rw [he]
  exact (isClosed_singleton.preimage (continuous_rho (R:=R))).inter
    (isClosed_iInter fun _ ↦ isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ hF x)

variable (L : RootLaw R ℓ) (hπ : Irreducible π)
theorem detected (g : inertia R) :
    g.val ∈ deep π ℓ ↔ ∀ i, test L hπ i g = 1 := by
  refine ⟨fun h i ↦ (test_trivial L hπ i g (radical_pow π i)).mpr
      (h.2 i _ (radical_pow π i)), fun h ↦ ⟨g.property,?_⟩⟩
  exact fun i _ hx ↦ (test_trivial L hπ i g hx).mp (h i)

end BUFM.PositiveBG.TameTower
end
