import CoreBatch10398



/-! # From cyclic tests to simultaneous digit maps -/
noncomputable section
namespace BUFM.PositiveBG.TameTower
open IsLocalRing Primes Tame Topology
open PlaceRing.DirectArtin.AlgebraicUnits
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 340000
open scoped Classical

variable {G : Type u} [Group G] [TopologicalSpace G] {F : Type v} [Group F]
    {m : ℕ} {a : G}

/-- A cyclic test with unspecified generator coordinates suffices. -/
theorem digit_of_powers (χ : G →* F) (hc : IsLocallyConstant χ)
    (hp : ∀ g : G, ∃ n : ℕ, χ g = χ a ^ n) (hd : m ∣ orderOf (χ a)) :
    hasDigit a m := by
  let e (g : G) : ℕ := (hp g).choose
  have he (g : G) : χ g = χ a ^ e g := (hp g).choose_spec
  let c (g : G) : ZMod m := e g
  have value (g : G) (n : ℕ) (h : χ g = χ a ^ n) : c g = n :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((pow_eq_pow_iff_modEq.mp ((he g).symm.trans h)).of_dvd hd)
  have h₁ : c 1 = 0 := by simpa using value 1 0 (by rw [map_one,pow_zero])
  have hm (g h : G) : c (g*h) = c g + c h := by
    have hu : χ (g*h) = χ a ^ (e g + e h) := by rw [map_mul,pow_add,← he,← he]
    rw [value _ _ hu,Nat.cast_add]
  let ψ : G →* Multiplicative (ZMod m) :=
    { toFun := fun g ↦ .ofAdd (c g)
      map_one' := by rw [h₁];rfl
      map_mul' := fun g h ↦ congrArg Multiplicative.ofAdd (hm g h) }
  refine ⟨ψ,?_,congrArg Multiplicative.ofAdd (show c a = 1 by
    simpa using value a 1 (pow_one _).symm)⟩
  refine (IsLocallyConstant.iff_exists_open _).mpr fun g ↦
    ⟨_,hc.isOpen_fiber (χ g),rfl,?_⟩
  intro y hy
  exact congrArg Multiplicative.ofAdd (value y (e g) ((show χ y = χ g from hy).trans (he g)))

end BUFM.PositiveBG.TameTower
end
