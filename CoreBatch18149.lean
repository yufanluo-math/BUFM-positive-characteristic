import LCPadicFieldRamification
import CoreBatch10293


-- LCPadicFieldFieldNorm
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file PadicField/FieldNorm.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# The field norm and the absolute value

For an extension `L/K` of fields finite over `ℚ_[p]` we prove

* `PadicField.nrm_norm`: `‖N_{L/K} x‖ = ‖x‖ ^ [L : K]`;
* `PadicField.v_norm`: `v_K (N_{L/K} x) = f(L/K) * v_L (x)`;
* the norm maps `𝒪 p L` to `𝒪 p K` and units to units.
-/

open Polynomial

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K L : Type*} [Field K] [Field L] [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
  [Algebra K L] [IsScalarTower ℚ_[p] K L] [FiniteDimensional ℚ_[p] K]
  [FiniteDimensional ℚ_[p] L]

/-- `‖N_{L/K} x‖ = ‖x‖ ^ [L : K]`. -/
theorem nrm_norm (x : L) :
    nrm p K (Algebra.norm K x) = nrm p L x ^ Module.finrank K L := by
  haveI := finiteDimensional_tower (p := p) K L
  haveI := charZero p K
  set E := AlgebraicClosure L
  haveI : Algebra.IsAlgebraic ℚ_[p] E := Algebra.IsAlgebraic.trans ℚ_[p] L E
  have h := Algebra.norm_eq_prod_embeddings K E x
  have h1 : nrm p E (algebraMap K E (Algebra.norm K x)) = nrm p K (Algebra.norm K x) :=
    nrm_algebraMap_tower _
  rw [← h1, h, map_prod]
  have h2 : ∀ σ : L →ₐ[K] E, nrm p E (σ x) = nrm p L x := fun σ ↦ nrm_algHom_tower K L σ x
  simp only [h2, Finset.prod_const, Finset.card_univ]
  rw [AlgHom.card]

/-- `‖x‖ = ‖π‖ ^ v x`. -/
theorem nrm_eq_nrm_uniformizer_zpow {π : K} (hπ : IsUniformizer p K π) {x : K} (hx : x ≠ 0) :
    nrm p K x = nrm p K π ^ v p x := by
  obtain ⟨u, hu, hxu⟩ := eq_zpow_mul_unit hπ hx
  conv_lhs => rw [hxu]
  rw [nrm_mul, hu, mul_one, nrm_zpow]

/-- `v_K (N_{L/K} x) = f(L/K) * v_L (x)`. -/
theorem v_norm {x : L} (hx : x ≠ 0) : v p (Algebra.norm K x) = f p K L * v p x := by
  haveI := finiteDimensional_tower (p := p) K L
  have hN : Algebra.norm K x ≠ 0 := Algebra.norm_ne_zero_iff.2 hx
  set πK := uniformizer p K
  set πL := uniformizer p L
  have hπK := uniformizer_spec (p := p) (K := K)
  have hπL := uniformizer_spec (p := p) (K := L)
  -- `‖π_K‖ = ‖π_L‖ ^ e`
  have hKL : nrm p K πK = nrm p L πL ^ (e p K L : ℤ) := by
    rw [← nrm_algebraMap_tower (L := L), nrm_eq_nrm_uniformizer_zpow hπL
      ((map_ne_zero_iff _ (algebraMap K L).injective).2 hπK.ne_zero), v_algebraMap_uniformizer]
  have key : nrm p K (Algebra.norm K x) = nrm p K (πK ^ (f p K L * v p x)) := by
    rw [nrm_norm, nrm_zpow, hKL, nrm_eq_nrm_uniformizer_zpow hπL hx, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, ← e_mul_f (p := p) (K := K) (L := L)]
    congr 1
    push_cast; ring
  rw [nrm_eq_iff_v_eq hN (zpow_ne_zero _ hπK.ne_zero), v_zpow hπK.ne_zero, hπK] at key
  rw [key, mul_one]

/-- The norm of an integer is an integer. -/
theorem nrm_norm_le_one {x : L} (hx : nrm p L x ≤ 1) : nrm p K (Algebra.norm K x) ≤ 1 := by
  rw [nrm_norm]; exact pow_le_one₀ (nrm_nonneg x) hx

/-- The norm of a unit is a unit. -/
theorem nrm_norm_eq_one {x : L} (hx : nrm p L x = 1) : nrm p K (Algebra.norm K x) = 1 := by
  rw [nrm_norm, hx, one_pow]

end PadicField

end


-- LCClassFieldAxiomCoordinates
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file ClassFieldAxiom/Coordinates.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# Coordinates with respect to a basis are bounded

For an extension `L/K` of fields finite over `ℚ_[p]` and any `K`-basis `b` of `L`, the coordinate
functionals are bounded: `‖b.repr x i‖ ≤ C * ‖x‖` (`PadicField.exists_repr_bound`). The proof writes
the coordinates as traces against the dual basis for the trace form, and uses
`‖Tr_{L/K} y‖ ≤ ‖y‖` (`PadicField.nrm_trace_le`).
-/

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K L : Type*} [Field K] [Field L] [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
  [Algebra K L] [IsScalarTower ℚ_[p] K L] [FiniteDimensional ℚ_[p] K]
  [FiniteDimensional ℚ_[p] L]

/-- The trace does not increase the absolute value. -/
theorem nrm_trace_le (x : L) : nrm p K (Algebra.trace K L x) ≤ nrm p L x := by
  haveI := finiteDimensional_tower (p := p) K L
  haveI := charZero p K
  set E := AlgebraicClosure L
  haveI : Algebra.IsAlgebraic ℚ_[p] E := Algebra.IsAlgebraic.trans ℚ_[p] L E
  have h := trace_eq_sum_embeddings (K := K) E (x := x)
  rw [← nrm_algebraMap_tower (L := E), h]
  exact nrm_sum_le _ _ (nrm_nonneg x) fun σ _ ↦ (nrm_algHom_tower K L σ x).le

/-- Coordinates with respect to a basis are bounded by the absolute value. -/
theorem exists_repr_bound {ι : Type*} [Finite ι] (b : Basis ι K L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x i, nrm p K (b.repr x i) ≤ C * nrm p L x := by
  classical
  haveI := Fintype.ofFinite ι
  haveI := finiteDimensional_tower (p := p) K L
  haveI := charZero p K
  set B := Algebra.traceForm K L
  have hB : B.Nondegenerate := traceForm_nondegenerate K L
  set β := B.flip.dualBasis hB.flip b
  have hb : B.dualBasis hB β = b := LinearMap.BilinForm.dualBasis_dualBasis_flip B hB b
  refine ⟨∑ i, nrm p L (β i), Finset.sum_nonneg fun i _ ↦ nrm_nonneg _, fun x i ↦ ?_⟩
  have hrepr : b.repr x i = Algebra.trace K L (x * β i) := by
    rw [← hb, LinearMap.BilinForm.dualBasis_repr_apply]
    rfl
  rw [hrepr]
  refine (nrm_trace_le (p := p) _).trans ?_
  rw [nrm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun i ↦ nrm p L (β i)) (fun i _ ↦ nrm_nonneg _)
      (Finset.mem_univ i)) (nrm_nonneg x)

end PadicField

end


-- LCPadicFieldTower
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file PadicField/Tower.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# Towers and intermediate fields

* Intermediate fields of an extension of fields finite over `ℚ_[p]` are again finite over `ℚ_[p]`
  (instances), so the whole theory applies to them.
* Multiplicativity of `e` and `f` in towers `K ⊆ E ⊆ L`.
* If every residue class of `L` is represented in `E`, then `f(L/E) = 1`.
-/

open IsLocalRing

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]

section IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
  [Algebra K L] [IsScalarTower ℚ_[p] K L] (E : IntermediateField K L)

instance intermediateField_isScalarTower_top : IsScalarTower ℚ_[p] E L :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply ℚ_[p] K L, IsScalarTower.algebraMap_apply ℚ_[p] K E]
    rfl

instance intermediateField_finiteDimensional [FiniteDimensional ℚ_[p] L] :
    FiniteDimensional ℚ_[p] E :=
  Module.Finite.of_injective ((IsScalarTower.toAlgHom ℚ_[p] E L).toLinearMap)
    (algebraMap E L).injective

end IntermediateField

section TowerTypes

variable {K E L : Type*} [Field K] [Field E] [Field L] [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
  [Algebra ℚ_[p] L] [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower ℚ_[p] K E]
  [IsScalarTower ℚ_[p] E L] [IsScalarTower ℚ_[p] K L] [IsScalarTower K E L]

instance integers_isScalarTower [Algebra.IsAlgebraic ℚ_[p] K] [Algebra.IsAlgebraic ℚ_[p] E]
    [Algebra.IsAlgebraic ℚ_[p] L] : IsScalarTower (𝒪 p K) (𝒪 p E) (𝒪 p L) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ Integers.ext <| by
    simp only [Integers.coe_algebraMap]
    exact IsScalarTower.algebraMap_apply K E L _

variable [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] L]

theorem residue_map {F H : Type*} [CommRing F] [CommRing H] [IsLocalRing F] [IsLocalRing H]
    [Algebra F H] [IsLocalHom (algebraMap F H)] (x : F) :
    algebraMap (ResidueField F) (ResidueField H) (residue F x) = residue H (algebraMap F H x) :=
  rfl

instance residue_tower : IsScalarTower (𝓴 p K) (𝓴 p E) (𝓴 p L) := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  obtain ⟨a,rfl⟩ := residue_surjective x
  rw [residue_map, residue_map, residue_map, IsScalarTower.algebraMap_apply (𝒪 p K) (𝒪 p E) (𝒪 p L)]

theorem f_mul_f : f p K E * f p E L = f p K L := by
  haveI := finiteDimensional_tower (p := p) K E
  haveI := finiteDimensional_tower (p := p) E L
  exact Module.finrank_mul_finrank (𝓴 p K) (𝓴 p E) (𝓴 p L)

theorem e_mul_e : e p K E * e p E L = e p K L := by
  have h := v_algebraMap (p := p) (K := E) (L := L) (algebraMap K E (uniformizer p K))
  rw [← IsScalarTower.algebraMap_apply, v_algebraMap_uniformizer,
    v_algebraMap_uniformizer] at h
  exact_mod_cast (h.trans (mul_comm _ _)).symm

/-- If the residue map `𝓴 E → 𝓴 L` is surjective then `f(L/E) = 1`. -/
theorem f_eq_one_of_forall_exists
    (h : ∀ y : 𝒪 p L, ∃ x : 𝒪 p E, y - algebraMap (𝒪 p E) (𝒪 p L) x ∈ maximalIdeal (𝒪 p L)) :
    f p E L = 1 := by
  have hsurj : Function.Surjective (algebraMap (𝓴 p E) (𝓴 p L)) := by
    intro b
    obtain ⟨y, rfl⟩ := residue_surjective b
    obtain ⟨x, hx⟩ := h y
    refine ⟨residue _ x, ?_⟩
    rw [residue_map, eq_comm, ← sub_eq_zero, ← map_sub]
    exact (residue_eq_zero_iff _).2 hx
  have hbij : Function.Bijective (algebraMap (𝓴 p E) (𝓴 p L)) :=
    ⟨(algebraMap (𝓴 p E) (𝓴 p L)).injective, hsurj⟩
  have e := (AlgEquiv.ofBijective (Algebra.ofId (𝓴 p E) (𝓴 p L)) hbij).toLinearEquiv
  rw [f, ← e.finrank_eq, Module.finrank_self]

end TowerTypes

end PadicField

end


-- LCUnitComparison
section


/-! # Comparing an abstract integral model with the p-adic valuation ring -/
namespace BUFM.LocalNorm
open PadicField IsLocalRing
open scoped PadicField
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]

theorem integral_iff [Algebra.IsAlgebraic ℚ_[p] K] (x : K) :
    IsIntegral ℤ_[p] x ↔ nrm p K x ≤ 1 := by
  have he : (algebraMap ℤ_[p] K).comp (integersQpEquiv p).toRingHom =
      algebraMap (𝒪 p ℚ_[p]) K := by
    ext a
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] K]
    rfl
  have he' : (algebraMap (𝒪 p ℚ_[p]) K).comp (integersQpEquiv p).symm.toRingHom =
      algebraMap ℤ_[p] K := by
    rw [← he]; exact RingHom.ext fun a ↦ congrArg _ ((integersQpEquiv p).apply_symm_apply a)
  have hi : IsIntegral (𝒪 p ℚ_[p]) x ↔ nrm p K x ≤ 1 := by
    rw [IsIntegralClosure.isIntegral_iff (A := 𝒪 p K)]
    constructor
    · rintro ⟨a, rfl⟩
      exact Integers.nrm_coe_le_one _
    · exact fun hx ↦ ⟨Integers.mk x hx, rfl⟩
  rw [← hi]
  constructor
  · rintro ⟨g, hg, hgx⟩
    refine ⟨g.map (integersQpEquiv p).symm.toRingHom, hg.map _, ?_⟩
    rw [Polynomial.eval₂_map, he']; exact hgx
  · rintro ⟨g, hg, hgx⟩
    refine ⟨g.map (integersQpEquiv p).toRingHom, hg.map _, ?_⟩
    rw [Polynomial.eval₂_map, he]; exact hgx

section Model

variable (p K) (S : Type*) [CommRing S] [Algebra S K] [FiniteDimensional ℚ_[p] K]
    [IsIntegralClosure S ℤ_[p] K]

theorem integral_bounded (s : S) : nrm p K (algebraMap S K s) ≤ 1 :=
  (integral_iff _).mp ((IsIntegralClosure.isIntegral_iff (A := S)).mpr ⟨s, rfl⟩)

def modelMap : S →+* 𝒪 p K where
  toFun s := Integers.mk (algebraMap S K s) (integral_bounded p K S s)
  map_zero' := Integers.ext (map_zero (algebraMap S K))
  map_one' := Integers.ext (map_one (algebraMap S K))
  map_mul' a b := Integers.ext (map_mul (algebraMap S K) a b)
  map_add' a b := Integers.ext (map_add (algebraMap S K) a b)

def modelEquiv : S ≃+* 𝒪 p K :=
  RingEquiv.ofBijective (modelMap p K S) (by
    constructor
    · intro x y he
      exact IsIntegralClosure.algebraMap_injective S ℤ_[p] K (congrArg Integers.val he)
    · intro y
      have hy : IsIntegral ℤ_[p] (y : K) := (integral_iff _).mpr (Integers.nrm_coe_le_one y)
      obtain ⟨s, hs⟩ := (IsIntegralClosure.isIntegral_iff (A := S)).mp hy
      exact ⟨s, Integers.ext hs⟩)

theorem q_model [IsLocalRing S] : q p K = Nat.card (ResidueField S) :=
  (Nat.card_congr (ResidueField.mapEquiv (modelEquiv p K S)).toEquiv).symm

theorem v_model {s : S} (hs : Irreducible s) : v p (algebraMap S K s) = 1 := by
  let e := modelEquiv p K S
  have ha := Irreducible.map e hs
  have hb : Irreducible (Integers.ϖ p K) := Integers.irreducible_ϖ
  have h := IsDiscreteValuationRing.associated_of_irreducible _ ha hb
  have h₁ := ((Integers.dvd_iff_v_le ha.ne_zero).mp h.dvd).resolve_left hb.ne_zero
  have h₂ := ((Integers.dvd_iff_v_le hb.ne_zero).mp h.symm.dvd).resolve_left ha.ne_zero
  exact (le_antisymm h₁ h₂).trans Integers.v_ϖ

end Model
end
end BUFM.LocalNorm



end


-- LCResidueKernel
section



/-! # Reading a lift of arithmetic Frobenius on the integral closure -/
noncomputable section
namespace BUFM.LocalNorm
open PositiveBG PositiveBG.PlaceRing.DirectArtin
open AlgebraicUnits IsLocalRing PadicField Polynomial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false
universe u
variable {S : Type u} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [IsAdicComplete (maximalIdeal S) S]

theorem power_difference {α β : LocalGroup S} {d : ℕ}
    (ha : ResiduePower S α d) (hb : ResiduePower S β d) :
    ResiduePower S (α * β⁻¹) 1 := by
  letI := integral_local S (ValRing S)
  intro x
  rw [pow_one]
  let z := integralAction β⁻¹ x
  have hx : integralAction β z = x := Subtype.ext (β.apply_symm_apply x.val)
  exact (ha z).trans ((hb z).symm.trans (congrArg (residue _) hx))

variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω]
  [Algebra.IsAlgebraic ℚ_[p] Ω]

theorem bounded_integral (θ : Coefficient.Closure S →+* Ω)
    (hθ : ∀ a, nrm p Ω (θ (algebraMap S _ a)) ≤ 1) (z : ValRing S) :
    nrm p Ω (θ z) ≤ 1 := by
  obtain ⟨P, hP, hz⟩ := (show IsIntegral S z.val from z.property)
  let ι := θ.comp (algebraMap S _)
  refine nrm_le_one_of_monic_root (P.map ι) (hP.map _) ?_ fun i ↦ ?_
  · rw [aeval_def, eval₂_map]
    have e := congrArg θ hz
    rw [hom_eval₂, map_zero] at e
    exact e
  · rw [coeff_map]
    exact hθ _

theorem residue_of_bound (θ : Coefficient.Closure S →+* Ω)
    (hθ : ∀ a, nrm p Ω (θ (algebraMap S _ a)) ≤ 1) {γ : LocalGroup S} {d : ℕ}
    (hγ : ∀ x, nrm p Ω (θ x) ≤ 1 → nrm p Ω (θ (γ x) - θ x ^ d) < 1) :
    ResiduePower S γ d := by
  letI := integral_local S (ValRing S)
  intro z
  rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  let x := integralAction γ z - z ^ d
  have hx : nrm p Ω (θ x) < 1 := by
    change nrm p Ω (θ (γ z.val - z.val ^ d)) < 1
    rw [map_sub, map_pow]
    exact hγ z (bounded_integral θ hθ z)
  change ¬ IsUnit x
  intro hu
  obtain ⟨y,hy⟩ := hu.exists_right_inv
  have h1 := congrArg (fun w : ValRing S ↦ nrm p Ω (θ w.val)) hy
  change nrm p Ω (θ (x.val * y.val)) = nrm p Ω (θ 1) at h1
  rw [map_mul, nrm_mul, map_one, nrm_one] at h1
  have hy' := bounded_integral θ hθ y
  exact (ne_of_lt ((mul_le_of_le_one_right (nrm_nonneg _) hy').trans_lt hx)) h1

end BUFM.LocalNorm
end



end
