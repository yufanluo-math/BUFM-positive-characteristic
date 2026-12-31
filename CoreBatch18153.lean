import CoreBatch10077
import CoreBatch18149
import LCClassFieldAxiomApproximation
import LCHerbrandExamples
import CoreBatch10080


-- LCClassFieldAxiomLattice
section

/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file ClassFieldAxiom/Lattice.lean.
Local changes include the imports, Lean syntax and proofs.
-/



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# A normal-basis lattice and the filtration `1 + 𝔅ₖ` of the unit group

Let `L/K` be a finite Galois extension of fields finite over `ℚ_[p]`, and `b` a normal basis
(`b g = g (b 1)`) with `‖b 1‖ ≤ 1`. For `k : ℕ` let `𝔅 k` be the set of `x : L` whose coordinates
have absolute value `≤ ρ ^ k`, where `ρ = ‖π_K‖`. This is a `Gal(L/K)`-stable lattice, contained
in the ball of radius `ρ ^ k` and containing the ball of radius `ρ ^ (k + N)` for a fixed `N`.

Here we set up `𝔅` and the basic estimates; see `ClassFieldAxiom/Units.lean` for the unit
filtration.
-/

open Polynomial

-- The section variables are shared by many small lemmas; not all of them use every instance.
set_option linter.unusedSectionVars false

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K L : Type*} [Field K] [Field L] [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
  [Algebra K L] [IsScalarTower ℚ_[p] K L] [FiniteDimensional ℚ_[p] K]
  [FiniteDimensional ℚ_[p] L] [FiniteDimensional K L] [IsGalois K L]

variable (p K) in
/-- `ρ = ‖π_K‖`. -/
noncomputable def ρ : ℝ := nrm p K (uniformizer p K)

theorem ρ_nonneg : 0 ≤ ρ p K := nrm_nonneg _

theorem ρ_lt_one : ρ p K < 1 := uniformizer_spec.nrm_lt_one

theorem ρ_pos : 0 < ρ p K := nrm_pos_iff.2 uniformizer_spec.ne_zero

/-- Products of `1 + z_i` with small `z_i`: `‖∏ (1 + z_i) - 1 - ∑ z_i‖ ≤ r ^ 2`. -/
theorem nrm_prod_one_add_sub_le {ι : Type*} (s : Finset ι) (z : ι → L) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hz : ∀ i ∈ s, nrm p L (z i) ≤ r) :
    nrm p L (∏ i ∈ s, (1 + z i) - 1 - ∑ i ∈ s, z i) ≤ r ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_nonneg hr0 2
  | insert a s ha ih =>
    have ih := ih fun i hi ↦ hz i (by simp [hi])
    have hza := hz a (by simp)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    set P := ∏ i ∈ s, (1 + z i)
    set S := ∑ i ∈ s, z i
    have hS : nrm p L S ≤ r := nrm_sum_le _ _ hr0 fun i hi ↦ hz i (by simp [hi])
    have : (1 + z a) * P - 1 - (z a + S) = (P - 1 - S) + z a * S + z a * (P - 1 - S) := by ring
    rw [this]
    have hr2 : r ^ 2 ≤ r := by nlinarith
    refine (nrm_add_le_max _ _).trans (max_le ((nrm_add_le_max _ _).trans (max_le ih ?_)) ?_)
    · rw [nrm_mul, sq]; exact mul_le_mul hza hS (nrm_nonneg _) hr0
    · rw [nrm_mul]
      calc nrm p L (z a) * nrm p L (P - 1 - S) ≤ 1 * r ^ 2 :=
            mul_le_mul (hza.trans hr1) ih (nrm_nonneg _) zero_le_one
        _ = r ^ 2 := one_mul _

section Basis

variable (b : Basis (L ≃ₐ[K] L) K L)

/-- Coordinates with respect to a normal basis are permuted by the Galois action. -/
theorem repr_apply_galois (hb : ∀ g, b g = g (b 1)) (g h : L ≃ₐ[K] L) (x : L) :
    b.repr (g x) h = b.repr x (g⁻¹ * h) := by
  classical
  let f₁ : L →ₗ[K] K := (Finsupp.lapply h).comp (b.repr.toLinearMap.comp g.toLinearMap)
  let f₂ : L →ₗ[K] K := (Finsupp.lapply (g⁻¹ * h)).comp b.repr.toLinearMap
  have : f₁ = f₂ := by
    refine b.ext fun k ↦ ?_
    simp only [f₁, f₂, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      LinearEquiv.coe_coe, Finsupp.lapply_apply, Basis.repr_self]
    have hgk : g (b k) = b (g * k) := by rw [hb k, hb (g * k), AlgEquiv.mul_apply]
    rw [hgk, Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    congr 1
    apply propext
    constructor
    · rintro rfl; group
    · rintro rfl; group
  exact congrArg (fun f : L →ₗ[K] K ↦ f x) this

variable (p) in
/-- The lattice `𝔅 k`: elements whose coordinates have absolute value `≤ ρ ^ k`. -/
noncomputable def lat (k : ℕ) : AddSubgroup L where
  carrier := {x | ∀ g, nrm p K (b.repr x g) ≤ ρ p K ^ k}
  zero_mem' g := by
    rw [map_zero, Finsupp.zero_apply, map_zero]; exact pow_nonneg ρ_nonneg k
  add_mem' {x y} hx hy g := by
    rw [map_add, Finsupp.add_apply]
    exact (nrm_add_le_max _ _).trans (max_le (hx g) (hy g))
  neg_mem' {x} hx g := by
    rw [map_neg, Finsupp.neg_apply, nrm_neg]; exact hx g

theorem mem_lat {b : Basis (L ≃ₐ[K] L) K L} {k : ℕ} {x : L} :
    x ∈ lat p b k ↔ ∀ g, nrm p K (b.repr x g) ≤ ρ p K ^ k := Iff.rfl

theorem lat_antitone {j k : ℕ} (hjk : j ≤ k) : lat p b k ≤ lat p b j := fun _ hx g ↦
  (hx g).trans (pow_le_pow_of_le_one ρ_nonneg ρ_lt_one.le hjk)

theorem galois_mem_lat (hb : ∀ g, b g = g (b 1)) {k : ℕ} {x : L} (hx : x ∈ lat p b k)
    (g : L ≃ₐ[K] L) : g x ∈ lat p b k := fun h ↦ by
  rw [repr_apply_galois b hb]; exact hx _

theorem smul_basis_mem_lat {k : ℕ} {a : K} (ha : nrm p K a ≤ ρ p K ^ k) (g : L ≃ₐ[K] L) :
    a • b g ∈ lat p b k := fun h ↦ by
  classical
  rw [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs
  · simpa using ha
  · simpa using pow_nonneg ρ_nonneg k

/-- Elements of `𝔅 k` have absolute value `≤ ρ ^ k`. -/
theorem nrm_le_of_mem_lat (hb : ∀ g, b g = g (b 1)) (hb1 : nrm p L (b 1) ≤ 1) {k : ℕ} {x : L}
    (hx : x ∈ lat p b k) : nrm p L x ≤ ρ p K ^ k := by
  rw [← b.sum_repr x]
  refine nrm_sum_le _ _ (pow_nonneg ρ_nonneg k) fun g _ ↦ ?_
  rw [Algebra.smul_def, nrm_mul, nrm_algebraMap_tower, hb g, nrm_algEquiv_tower]
  calc nrm p K (b.repr x g) * nrm p L (b 1) ≤ ρ p K ^ k * 1 :=
        mul_le_mul (hx g) hb1 (nrm_nonneg _) (pow_nonneg ρ_nonneg k)
    _ = _ := mul_one _

/-- The lattice contains a ball: there is `N` with `‖x‖ ≤ ρ ^ (k + N) → x ∈ 𝔅 k`. -/
theorem exists_lat_ball : ∃ N : ℕ, ∀ k : ℕ, ∀ x : L,
    nrm p L x ≤ ρ p K ^ (k + N) → x ∈ lat p b k := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_repr_bound (p := p) b
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (C + 1) by positivity)
    (ρ_lt_one (p := p) (K := K))
  refine ⟨N, fun k x hx g ↦ (hC x g).trans ?_⟩
  have hN' : C * ρ p K ^ N ≤ 1 := by
    have h1 : ρ p K ^ N * (C + 1) < 1 := by
      rwa [lt_div_iff₀ (by positivity)] at hN
    nlinarith [pow_nonneg (ρ_nonneg (p := p) (K := K)) N]
  calc C * nrm p L x ≤ C * ρ p K ^ (k + N) := mul_le_mul_of_nonneg_left hx hC0
    _ = (C * ρ p K ^ N) * ρ p K ^ k := by rw [pow_add]; ring
    _ ≤ 1 * ρ p K ^ k := mul_le_mul_of_nonneg_right hN' (pow_nonneg ρ_nonneg k)
    _ = ρ p K ^ k := one_mul _

end Basis

/-- There is a normal basis with `‖b 1‖ ≤ 1`. -/
theorem exists_integral_normalBasis :
    ∃ b : Basis (L ≃ₐ[K] L) K L, (∀ g, b g = g (b 1)) ∧ nrm p L (b 1) ≤ 1 := by
  haveI := charZero p K
  obtain ⟨b₀, hb₀⟩ := OrbitBasis.basis_exists K L
  set α := b₀ 1
  have hα : α ≠ 0 := b₀.ne_zero 1
  have hpos : 0 < nrm p L α := nrm_pos_iff.2 hα
  have hp1 : ‖(p : ℚ_[p])‖ < 1 := by rw [padicNormE.norm_p]; exact inv_lt_one_of_one_lt₀ one_lt_p_real
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / nrm p L α by positivity) hp1
  set c : K := algebraMap ℚ_[p] K ((p : ℚ_[p]) ^ M)
  have hc : c ≠ 0 := by
    simp only [c, ne_eq, map_eq_zero_iff _ (algebraMap ℚ_[p] K).injective]
    exact pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  refine ⟨b₀.isUnitSMul (w := fun _ ↦ c) fun _ ↦ hc.isUnit, fun g ↦ ?_, ?_⟩
  · simp only [Basis.isUnitSMul_apply, hb₀ g, map_smul]
    rfl
  · rw [Basis.isUnitSMul_apply, Algebra.smul_def, nrm_mul, nrm_algebraMap_tower,
      nrm_algebraMap, norm_pow]
    rw [lt_div_iff₀ hpos] at hM
    exact hM.le

end PadicField

end


-- LCClassFieldAxiomUnits
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file ClassFieldAxiom/Units.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# An open subgroup of the units with trivial Tate cohomology

Let `L/K` be a finite cyclic extension of fields finite over `ℚ_[p]`, with `Gal(L/K)` generated by
`σ`. Using an integral normal basis `b` and the lattices `𝔅 k = lat p b k`, we define the
filtration `V k = 1 + 𝔅 (k + c)` of `Lˣ` by `Gal(L/K)`-stable subgroups and show, by successive
approximation, that on `V 0`

* every `σ`-invariant element is a norm `∏_g g y` of some `y ∈ V 0`;
* every element of norm one is of the form `σ y / y` with `y ∈ V 0`.

(Serre, *Local Fields*, V §2, and the corresponding lemma in XII §3.) Moreover `V 0` contains a
ball around `1` and consists of units of absolute value one.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K L : Type*} [Field K] [Field L] [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
  [Algebra K L] [IsScalarTower ℚ_[p] K L] [FiniteDimensional ℚ_[p] K]
  [FiniteDimensional ℚ_[p] L] [FiniteDimensional K L] [IsGalois K L]

/-- The Galois action on units, as a monoid homomorphism. -/
abbrev galUnits (g : L ≃ₐ[K] L) : Lˣ →* Lˣ := Units.map (g : L →* L)

@[simp]
theorem coe_galUnits (g : L ≃ₐ[K] L) (x : Lˣ) : (galUnits g x : L) = g x := rfl

/-- The norm `∏_g g x` on units. -/
noncomputable def normUnits : Lˣ →* Lˣ := ∏ g : L ≃ₐ[K] L, galUnits g

theorem coe_normUnits (x : Lˣ) : (normUnits (K := K) x : L) = ∏ g : L ≃ₐ[K] L, g x := by
  simp [normUnits, Units.coe_prod]

theorem coe_normUnits_eq_norm (x : Lˣ) :
    (normUnits (K := K) x : L) = algebraMap K L (Algebra.norm K (x : L)) := by
  rw [coe_normUnits, Algebra.norm_eq_prod_automorphisms]

section Filtration

variable (b : Basis (L ≃ₐ[K] L) K L) (hb : ∀ g, b g = g (b 1))
  (hb1 : nrm p L (b 1) ≤ 1) (N : ℕ)
  (hN : ∀ k : ℕ, ∀ x : L, nrm p L x ≤ ρ p K ^ (k + N) → x ∈ lat p b k)

include hb hb1 hN

theorem nrm_le_ρ_pow_of_mem {k : ℕ} {x : L} (hx : x ∈ lat p b k) : nrm p L x ≤ ρ p K ^ k :=
  nrm_le_of_mem_lat b hb hb1 hx

omit hb hb1 hN in
theorem ρ_pow_le {i j : ℕ} (h : i ≤ j) : ρ p K ^ j ≤ ρ p K ^ i :=
  pow_le_pow_of_le_one ρ_nonneg ρ_lt_one.le h

/-- A product of two elements of `𝔅 j` (with `j ≥ N`) is again in `𝔅 j`, and better. -/
theorem mul_mem_lat {j : ℕ} (hj : N ≤ j) {x y : L} (hx : x ∈ lat p b j) (hy : y ∈ lat p b j) :
    x * y ∈ lat p b j := by
  refine hN j _ ?_
  rw [nrm_mul]
  calc nrm p L x * nrm p L y ≤ ρ p K ^ j * ρ p K ^ j :=
        mul_le_mul (nrm_le_ρ_pow_of_mem b hb hb1 N hN hx) (nrm_le_ρ_pow_of_mem b hb hb1 N hN hy)
          (nrm_nonneg _) (pow_nonneg ρ_nonneg _)
    _ = ρ p K ^ (j + j) := (pow_add _ _ _).symm
    _ ≤ ρ p K ^ (j + N) := ρ_pow_le (by omega)

theorem nrm_eq_one_of_sub_one_mem {j : ℕ} {u : L} (hu : u - 1 ∈ lat p b (j + 1)) :
    nrm p L u = 1 := by
  have h := nrm_le_ρ_pow_of_mem b hb hb1 N hN hu
  have h1 : nrm p L (u - 1) < 1 := h.trans_lt (pow_lt_one₀ ρ_nonneg ρ_lt_one (by omega))
  have : u = 1 + (u - 1) := by ring
  rw [this, nrm_add_eq_left (by simpa using h1), nrm_one]

/-- The filtration `V k = 1 + 𝔅 (k + 2 N + 1)` of `Lˣ`. -/
noncomputable def filt (k : ℕ) : Subgroup Lˣ where
  carrier := {u | (u : L) - 1 ∈ lat p b (k + (2 * N + 1))}
  one_mem' := by simp [(lat p b _).zero_mem]
  mul_mem' {u v} hu hv := by
    simp only [Set.mem_setOf_eq, Units.val_mul] at *
    have : (u : L) * v - 1 = ((u : L) - 1) + ((v : L) - 1) + ((u : L) - 1) * ((v : L) - 1) := by
      ring
    rw [this]
    exact add_mem (add_mem hu hv) (mul_mem_lat b hb hb1 N hN (by omega) hu hv)
  inv_mem' {u} hu := by
    simp only [Set.mem_setOf_eq] at *
    have hu1 : nrm p L (u : L) = 1 := nrm_eq_one_of_sub_one_mem b hb hb1 N hN
      (j := k + 2 * N) (by simpa [add_assoc] using hu)
    have : ((u⁻¹ : Lˣ) : L) - 1 = -((u : L) - 1) + ((u : L) - 1) * ((u : L) - 1) * (u⁻¹ : Lˣ) := by
      have hu0 : (u : L) ≠ 0 := u.ne_zero
      simp only [Units.val_inv_eq_inv_val]
      field_simp
      ring
    rw [this]
    refine add_mem (neg_mem hu) (hN _ _ ?_)
    rw [nrm_mul, nrm_mul, Units.val_inv_eq_inv_val, nrm_inv, hu1, inv_one, mul_one]
    have h := nrm_le_ρ_pow_of_mem b hb hb1 N hN hu
    calc nrm p L ((u : L) - 1) * nrm p L ((u : L) - 1)
        ≤ ρ p K ^ (k + (2 * N + 1)) * ρ p K ^ (k + (2 * N + 1)) :=
          mul_le_mul h h (nrm_nonneg _) (pow_nonneg ρ_nonneg _)
      _ = ρ p K ^ (k + (2 * N + 1) + (k + (2 * N + 1))) := (pow_add _ _ _).symm
      _ ≤ _ := ρ_pow_le (by omega)

theorem mem_filt {k : ℕ} {u : Lˣ} :
    u ∈ filt b hb hb1 N hN k ↔ (u : L) - 1 ∈ lat p b (k + (2 * N + 1)) := Iff.rfl

theorem filt_succ_le (k : ℕ) : filt b hb hb1 N hN (k + 1) ≤ filt b hb hb1 N hN k :=
  fun _ hu ↦ lat_antitone b (by omega) hu

theorem nrm_sub_one_le_of_mem_filt {k : ℕ} {u : Lˣ} (hu : u ∈ filt b hb hb1 N hN k) :
    nrm p L ((u : L) - 1) ≤ ρ p K ^ (k + 1) :=
  (nrm_le_ρ_pow_of_mem b hb hb1 N hN hu).trans (ρ_pow_le (by omega))

theorem nrm_eq_one_of_mem_filt {k : ℕ} {u : Lˣ} (hu : u ∈ filt b hb hb1 N hN k) :
    nrm p L (u : L) = 1 :=
  nrm_eq_one_of_sub_one_mem b hb hb1 N hN (j := k + 2 * N) (by
    rw [mem_filt] at hu; simpa [add_assoc] using hu)

theorem mem_filt_of_nrm_le (k : ℕ) (u : Lˣ)
    (hu : nrm p L ((u : L) - 1) ≤ ρ p K ^ (k + (2 * N + 1) + N)) : u ∈ filt b hb hb1 N hN k :=
  hN _ _ hu

theorem galUnits_mem_filt {k : ℕ} {u : Lˣ} (hu : u ∈ filt b hb hb1 N hN k)
    (g : L ≃ₐ[K] L) : galUnits g u ∈ filt b hb hb1 N hN k := by
  rw [mem_filt, coe_galUnits, show g (u : L) - 1 = g ((u : L) - 1) by simp]
  exact galois_mem_lat b hb hu g

theorem normUnits_mem_filt {k : ℕ} {u : Lˣ} (hu : u ∈ filt b hb hb1 N hN k) :
    normUnits (K := K) u ∈ filt b hb hb1 N hN k := by
  rw [normUnits, MonoidHom.finset_prod_apply]
  exact Subgroup.prod_mem _ fun g _ ↦ galUnits_mem_filt b hb hb1 N hN hu g

end Filtration

end PadicField

end


-- LCClassFieldAxiomVanishing
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file ClassFieldAxiom/Vanishing.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# Vanishing of `Ĥ⁰` and `Ĥ⁻¹` on the unit filtration

For a cyclic extension `L/K` with generator `σ` of `Gal(L/K)` and the filtration
`filt b hb hb1 N hN` of `Lˣ` (see `ClassFieldAxiom/Units.lean`):

* `PadicField.exists_normUnits_eq`: every `σ`-invariant element of `V 0` is the norm of an
  element of `V 0`;
* `PadicField.exists_galUnits_div_eq`: every element of `V 0` of norm one is `σ y / y` for some
  `y ∈ V 0`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K L : Type*} [Field K] [Field L] [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
  [Algebra K L] [IsScalarTower ℚ_[p] K L] [FiniteDimensional ℚ_[p] K]
  [FiniteDimensional ℚ_[p] L] [FiniteDimensional K L] [IsGalois K L]

section Enumeration

variable {G : Type*} [Group G] (σ : G) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
include hσ

theorem bijective_pow_fin [Finite G] :
    Function.Bijective fun i : Fin (orderOf σ) ↦ σ ^ (i : ℕ) := by
  classical
  haveI := Fintype.ofFinite G
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j hij ↦ ?_, ?_⟩
  · exact Fin.ext (pow_injOn_Iio_orderOf (Set.mem_Iio.2 i.2) (Set.mem_Iio.2 j.2) hij)
  · rw [Fintype.card_fin, orderOf_eq_card_of_forall_mem_zpowers hσ, Nat.card_eq_fintype_card]

theorem sum_eq_sum_range [Fintype G] {M : Type*} [AddCommMonoid M] (F : G → M) :
    ∑ g, F g = ∑ i ∈ Finset.range (orderOf σ), F (σ ^ i) := by
  rw [← Fintype.sum_bijective _ (bijective_pow_fin σ hσ) (fun i ↦ F (σ ^ (i : ℕ))) F
    (fun _ ↦ rfl), Fin.sum_univ_eq_sum_range (fun i ↦ F (σ ^ i))]

theorem prod_eq_prod_range [Fintype G] {M : Type*} [CommMonoid M] (F : G → M) :
    ∏ g, F g = ∏ i ∈ Finset.range (orderOf σ), F (σ ^ i) := by
  rw [← Fintype.prod_bijective _ (bijective_pow_fin σ hσ) (fun i ↦ F (σ ^ (i : ℕ))) F
    (fun _ ↦ rfl), Fin.prod_univ_eq_prod_range (fun i ↦ F (σ ^ i))]

end Enumeration

theorem normUnits_galUnits (g : L ≃ₐ[K] L) (x : Lˣ) :
    normUnits (K := K) (galUnits g x) = normUnits (K := K) x := by
  ext
  rw [coe_normUnits (K := K), coe_normUnits (K := K)]
  exact Fintype.prod_equiv (Equiv.mulRight g) _ _ fun h ↦ by simp [AlgEquiv.mul_apply]

theorem galUnits_normUnits (g : L ≃ₐ[K] L) (x : Lˣ) :
    galUnits g (normUnits (K := K) x) = normUnits (K := K) x := by
  ext
  rw [coe_galUnits, coe_normUnits (K := K), map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun h ↦ by simp [AlgEquiv.mul_apply]

section Steps

variable (b : Basis (L ≃ₐ[K] L) K L) (hb : ∀ g, b g = g (b 1))
  (hb1 : nrm p L (b 1) ≤ 1) (N : ℕ)
  (hN : ∀ k : ℕ, ∀ x : L, nrm p L x ≤ ρ p K ^ (k + N) → x ∈ lat p b k)

include hb hb1 hN

theorem galois_smul_basis (g : L ≃ₐ[K] L) (a : K) (h : L ≃ₐ[K] L) :
    g (a • b h) = a • b (g * h) := by
  rw [map_smul, hb h, hb (g * h), AlgEquiv.mul_apply]

theorem nrm_normUnits_eq_one {k : ℕ} {y : Lˣ} (hy : y ∈ filt b hb hb1 N hN k) :
    nrm p L (normUnits (K := K) y : L) = 1 :=
  nrm_eq_one_of_mem_filt b hb hb1 N hN (normUnits_mem_filt b hb hb1 N hN hy)

/-- The approximation step for `Ĥ⁰`. -/
theorem step_H0 (k : ℕ) (x : Lˣ) (hx : x ∈ filt b hb hb1 N hN k)
    (hfix : ∀ g : L ≃ₐ[K] L, galUnits g x = x) :
    ∃ y ∈ filt b hb hb1 N hN k, x / normUnits (K := K) y ∈ filt b hb hb1 N hN (k + 1) := by
  set j := k + (2 * N + 1)
  set t : L := (x : L) - 1
  have ht : t ∈ lat p b j := hx
  have htfix : ∀ g : L ≃ₐ[K] L, g t = t := fun g ↦ by
    have := congrArg Units.val (hfix g)
    simp only [coe_galUnits] at this
    simp [t, this]
  set a : K := b.repr t 1
  have hconst : ∀ g, b.repr t g = a := fun g ↦ by
    have := repr_apply_galois b hb g g t
    rw [htfix g, inv_mul_cancel] at this
    exact this
  set z : L := a • b 1
  have hz : z ∈ lat p b j := smul_basis_mem_lat b (ht 1) 1
  have hzn : nrm p L z ≤ ρ p K ^ j := nrm_le_ρ_pow_of_mem b hb hb1 N hN hz
  have hz1 : nrm p L z < 1 := hzn.trans_lt (pow_lt_one₀ ρ_nonneg ρ_lt_one (by omega))
  have hy0 : (1 + z) ≠ 0 := by
    intro h
    have : z = -1 := by linear_combination h
    rw [this, nrm_neg, nrm_one] at hz1
    exact lt_irrefl _ hz1
  set y : Lˣ := Units.mk0 (1 + z) hy0
  have hyV : y ∈ filt b hb hb1 N hN k := by
    rw [mem_filt]; simpa [y] using hz
  refine ⟨y, hyV, ?_⟩
  -- the norm of `y`
  have hgz : ∀ g : L ≃ₐ[K] L, g z = a • b g := fun g ↦ by
    rw [galois_smul_basis b hb hb1 N hN g a 1, mul_one]
  have hsum : ∑ g : L ≃ₐ[K] L, g z = t := by
    simp_rw [hgz]
    conv_rhs => rw [← b.sum_repr t]
    simp [hconst]
  have hNy : (normUnits (K := K) y : L) = ∏ g : L ≃ₐ[K] L, (1 + g z) := by
    rw [coe_normUnits (K := K)]; simp [y]
  have hE := nrm_prod_one_add_sub_le (p := p) Finset.univ (fun g : L ≃ₐ[K] L ↦ g z)
    (pow_nonneg ρ_nonneg j) (pow_le_one₀ ρ_nonneg ρ_lt_one.le)
    (fun g _ ↦ by rw [nrm_algEquiv_tower]; exact hzn)
  rw [hsum, ← hNy] at hE
  refine mem_filt_of_nrm_le b hb hb1 N hN _ _ ?_
  have hNy1 := nrm_normUnits_eq_one b hb hb1 N hN hyV
  have hcalc : ((x / normUnits (K := K) y : Lˣ) : L) - 1 =
      -(((normUnits (K := K) y : L)) - 1 - t) / (normUnits (K := K) y : L) := by
    have h0 : (normUnits (K := K) y : L) ≠ 0 := (normUnits (K := K) y).ne_zero
    simp only [Units.val_div_eq_div_val, t]
    field_simp
  rw [hcalc, nrm_div, nrm_neg, hNy1, div_one]
  refine hE.trans ?_
  rw [← pow_mul]
  exact ρ_pow_le (by omega)

/-- The approximation step for `Ĥ⁻¹`. -/
theorem step_Hm1 (σ : L ≃ₐ[K] L) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (k : ℕ) (x : Lˣ)
    (hx : x ∈ filt b hb hb1 N hN k) (hnorm : normUnits (K := K) x = 1) :
    ∃ y ∈ filt b hb hb1 N hN k,
      x / (galUnits σ y / y) ∈ filt b hb hb1 N hN (k + 1) := by
  set j := k + (2 * N + 1)
  set t : L := (x : L) - 1
  have ht : t ∈ lat p b j := hx
  have htn : nrm p L t ≤ ρ p K ^ j := nrm_le_ρ_pow_of_mem b hb hb1 N hN ht
  obtain ⟨m, hm⟩ : ∃ m, orderOf σ = m + 1 :=
    Nat.exists_eq_add_one_of_ne_zero (orderOf_pos σ).ne'
  set c : ℕ → K := fun i ↦ b.repr t (σ ^ i)
  set s : K := ∑ i ∈ Finset.range (m + 1), c i
  set d : ℕ → K := fun i ↦ -∑ l ∈ Finset.range i, c (l + 1)
  set w : L := ∑ i ∈ Finset.range (m + 1), d i • b (σ ^ i)
  have hc : ∀ i, nrm p K (c i) ≤ ρ p K ^ j := fun i ↦ ht _
  have hd : ∀ i, nrm p K (d i) ≤ ρ p K ^ j := fun i ↦ by
    simp only [d, nrm_neg]
    exact nrm_sum_le _ _ (pow_nonneg ρ_nonneg _) fun l _ ↦ hc _
  have hw : w ∈ lat p b j :=
    AddSubgroup.sum_mem _ fun i _ ↦ smul_basis_mem_lat b (hd i) _
  have hwn : nrm p L w ≤ ρ p K ^ j := nrm_le_ρ_pow_of_mem b hb hb1 N hN hw
  -- expansion of `t` in the basis `σ ^ i (b 1)`
  have ht_exp : t = ∑ i ∈ Finset.range (m + 1), c i • b (σ ^ i) := by
    conv_lhs => rw [← b.sum_repr t]
    rw [sum_eq_sum_range σ hσ, hm]
  have hσpow : σ ^ (m + 1) = 1 := by rw [← hm]; exact pow_orderOf_eq_one σ
  -- `σ w - w = t - s • b 1`
  have key : σ w - w = t - s • b 1 := by
    have e1 : σ w = ∑ i ∈ Finset.range m, d i • b (σ ^ (i + 1)) + d m • b 1 := by
      simp only [w, map_sum, galois_smul_basis b hb hb1 N hN, ← pow_succ']
      rw [Finset.sum_range_succ, hσpow]
    have e2 : w = ∑ i ∈ Finset.range m, d (i + 1) • b (σ ^ (i + 1)) := by
      simp only [w]
      rw [Finset.sum_range_succ']
      simp [d]
    have e3 : t = c 0 • b 1 + ∑ i ∈ Finset.range m, c (i + 1) • b (σ ^ (i + 1)) := by
      rw [ht_exp, Finset.sum_range_succ', add_comm, pow_zero]
    have e4 : ∀ i, d (i + 1) = d i - c (i + 1) := fun i ↦ by
      simp only [d, Finset.sum_range_succ]; ring
    have e5 : d m = c 0 - s := by
      simp only [d, s, Finset.sum_range_succ']; ring
    rw [e1, e2, e3, e5]
    simp_rw [e4, sub_smul, Finset.sum_sub_distrib]
    abel
  -- the sum of the conjugates of `t` is very small
  have hprod : ∏ g : L ≃ₐ[K] L, (1 + g t) = 1 := by
    have := congrArg Units.val hnorm
    rw [coe_normUnits (K := K), Units.val_one] at this
    refine Eq.trans (Finset.prod_congr rfl fun g _ ↦ ?_) this
    simp [t]
  have hE := nrm_prod_one_add_sub_le (p := p) Finset.univ (fun g : L ≃ₐ[K] L ↦ g t)
    (pow_nonneg ρ_nonneg j) (pow_le_one₀ ρ_nonneg ρ_lt_one.le)
    (fun g _ ↦ by rw [nrm_algEquiv_tower]; exact htn)
  rw [hprod, sub_self, zero_sub, nrm_neg, ← pow_mul] at hE
  have hlat : ∑ g : L ≃ₐ[K] L, g t ∈ lat p b (j * 2 - N) :=
    hN _ _ (hE.trans (le_of_eq (by congr 1; omega)))
  have hs_eq : b.repr (∑ g : L ≃ₐ[K] L, g t) 1 = s := by
    rw [map_sum, Finsupp.finset_sum_apply]
    simp_rw [repr_apply_galois b hb, mul_one]
    rw [Fintype.sum_equiv (Equiv.inv _) _ (fun g ↦ b.repr t g) (fun g ↦ by simp),
      sum_eq_sum_range σ hσ, hm]
  have hs : nrm p K s ≤ ρ p K ^ (j * 2 - N) := hs_eq ▸ hlat 1
  -- the correction `y = 1 + w`
  have hw1 : nrm p L w < 1 := hwn.trans_lt (pow_lt_one₀ ρ_nonneg ρ_lt_one (by omega))
  have hy0 : (1 + w) ≠ 0 := by
    intro h
    have : w = -1 := by linear_combination h
    rw [this, nrm_neg, nrm_one] at hw1
    exact lt_irrefl _ hw1
  set y : Lˣ := Units.mk0 (1 + w) hy0
  have hyV : y ∈ filt b hb hb1 N hN k := by rw [mem_filt]; simpa [y] using hw
  refine ⟨y, hyV, mem_filt_of_nrm_le b hb hb1 N hN _ _ ?_⟩
  have hσyV := galUnits_mem_filt b hb hb1 N hN hyV σ
  have hσy1 := nrm_eq_one_of_mem_filt b hb hb1 N hN hσyV
  have hσy : (galUnits σ y : L) = 1 + σ w := by simp [y]
  have hnum : (1 + t) * (1 + w) - (1 + σ w) = s • b 1 + t * w := by
    linear_combination (-1 : L) * key
  have hcalc : ((x / (galUnits σ y / y) : Lˣ) : L) - 1 =
      (s • b 1 + t * w) / (galUnits σ y : L) := by
    have h0 : (galUnits σ y : L) ≠ 0 := (galUnits σ y).ne_zero
    have hy0' : (y : L) ≠ 0 := y.ne_zero
    have hval : ((x / (galUnits σ y / y) : Lˣ) : L) = (x : L) * (y : L) / (galUnits σ y : L) := by
      simp only [Units.val_div_eq_div_val]
      field_simp
    have hxL : (x : L) = 1 + t := by simp [t]
    have hy' : (y : L) = 1 + w := rfl
    rw [hval, div_sub_one h0, hxL, hy', hσy, hnum]
  rw [hcalc, nrm_div, hσy1, div_one]
  refine (nrm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [Algebra.smul_def, nrm_mul, nrm_algebraMap_tower]
    calc nrm p K s * nrm p L (b 1) ≤ ρ p K ^ (j * 2 - N) * 1 :=
          mul_le_mul hs hb1 (nrm_nonneg _) (pow_nonneg ρ_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact ρ_pow_le (by omega)
  · rw [nrm_mul]
    calc nrm p L t * nrm p L w ≤ ρ p K ^ j * ρ p K ^ j :=
          mul_le_mul htn hwn (nrm_nonneg _) (pow_nonneg ρ_nonneg _)
      _ = ρ p K ^ (j + j) := (pow_add _ _ _).symm
      _ ≤ _ := ρ_pow_le (by omega)

/-- `Ĥ⁰` vanishes on `V 0`: invariant elements are norms. -/
theorem exists_normUnits_eq (σ : L ≃ₐ[K] L) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (x : Lˣ)
    (hx : x ∈ filt b hb hb1 N hN 0) (hfix : galUnits σ x = x) :
    ∃ y ∈ filt b hb hb1 N hN 0, normUnits (K := K) y = x := by
  let W : Subgroup Lˣ :=
    { carrier := {z | ∀ g : L ≃ₐ[K] L, galUnits g z = z}
      one_mem' := fun g ↦ map_one _
      mul_mem' := fun ha hb' g ↦ by rw [map_mul, ha g, hb' g]
      inv_mem' := fun ha g ↦ by rw [map_inv, ha g] }
  have hxW : x ∈ W := by
    intro g
    let S : Subgroup (L ≃ₐ[K] L) :=
      { carrier := {a | a (x : L) = x}
        one_mem' := rfl
        mul_mem' := fun {a c} ha hc ↦ by
          simp only [Set.mem_setOf_eq, AlgEquiv.mul_apply] at *; rw [hc, ha]
        inv_mem' := fun {a} ha ↦ by
          simp only [Set.mem_setOf_eq] at *
          rw [AlgEquiv.aut_inv]; exact (a.symm_apply_eq).2 ha.symm }
    have hσS : σ ∈ S := congrArg Units.val hfix
    have hgS : g ∈ S := (Subgroup.zpowers_le.2 hσS) (hσ g)
    exact Units.ext hgS
  exact exists_eq_of_approx (V := filt b hb hb1 N hN) (W := W) (Φ := normUnits (K := K))
    ρ_nonneg ρ_lt_one (filt_succ_le b hb hb1 N hN)
    (fun k u hu ↦ nrm_sub_one_le_of_mem_filt b hb hb1 N hN hu)
    (fun k ↦ ⟨k + (2 * N + 1) + N, fun u hu ↦ mem_filt_of_nrm_le b hb hb1 N hN k u hu⟩)
    (fun k u hu ↦ normUnits_mem_filt b hb hb1 N hN hu)
    (fun u g ↦ galUnits_normUnits g u)
    (fun k u hu huW ↦ step_H0 b hb hb1 N hN k u hu huW) x hx hxW

/-- `Ĥ⁻¹` vanishes on `V 0`: elements of norm one are of the form `σ y / y`. -/
theorem exists_galUnits_div_eq (σ : L ≃ₐ[K] L) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (x : Lˣ)
    (hx : x ∈ filt b hb hb1 N hN 0) (hnorm : normUnits (K := K) x = 1) :
    ∃ y ∈ filt b hb hb1 N hN 0, galUnits σ y / y = x := by
  let Φ : Lˣ →* Lˣ := galUnits σ / MonoidHom.id Lˣ
  have hΦ : ∀ y, Φ y = galUnits σ y / y := fun _ ↦ rfl
  obtain ⟨y, hy, hyx⟩ := exists_eq_of_approx (V := filt b hb hb1 N hN)
    (W := (normUnits (K := K)).ker) (Φ := Φ)
    ρ_nonneg ρ_lt_one (filt_succ_le b hb hb1 N hN)
    (fun k u hu ↦ nrm_sub_one_le_of_mem_filt b hb hb1 N hN hu)
    (fun k ↦ ⟨k + (2 * N + 1) + N, fun u hu ↦ mem_filt_of_nrm_le b hb hb1 N hN k u hu⟩)
    (fun k u hu ↦ by rw [hΦ]; exact div_mem (galUnits_mem_filt b hb hb1 N hN hu σ) hu)
    (fun u ↦ by rw [MonoidHom.mem_ker, hΦ, _root_.map_div, normUnits_galUnits, div_self'])
    (fun k u hu huW ↦ by
      simp_rw [hΦ]
      exact step_Hm1 b hb hb1 N hN σ hσ k u hu (MonoidHom.mem_ker.1 huW))
    x hx (MonoidHom.mem_ker.2 hnorm)
  exact ⟨y, hy, hyx⟩

end Steps

end PadicField

end


-- LCClassFieldAxiomHerbrandUnits
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file ClassFieldAxiom/HerbrandUnits.lean.
Local changes include the imports, Lean syntax and proofs.
-/




set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# The Herbrand quotient of the units of a cyclic extension

Let `L/K` be a cyclic extension of fields finite over `ℚ_[p]`, `σ` a generator of `Gal(L/K)` and
`n` its order. We view `Additive Lˣ` as a module over the cyclic group via `σ`.

* `PadicField.herbrand_unitGroup`: the Herbrand quotient of the units of absolute value one is
  `1` (they contain the finite-index subgroup `V 0` with trivial Tate groups).
-/

open Polynomial Herbrand

set_option linter.unusedSectionVars false

namespace Herbrand

variable {M : Type*} [AddCommGroup M] {σ : AddMonoid.End M} {n : ℕ}
variable (A : AddSubgroup M) (hA : ∀ x ∈ A, σ x ∈ A)

theorem coe_N_restrict (y : A) : ((N (restrict σ A hA) n y : A) : M) = N σ n y :=
  map_N_apply A.subtype (fun _ ↦ rfl) y

theorem subsingleton_H0_restrict_iff :
    Subsingleton (H0 (restrict σ A hA) n) ↔ ∀ x ∈ A, σ x = x → ∃ y ∈ A, N σ n y = x := by
  rw [subsingleton_H0_iff]
  constructor
  · intro h x hx hfix
    obtain ⟨y, hy⟩ := h ⟨x, hx⟩ (Subtype.ext hfix)
    exact ⟨y, y.2, by rw [← coe_N_restrict A hA, hy]⟩
  · intro h x hfix
    obtain ⟨y, hy, hyx⟩ := h x x.2 (congrArg Subtype.val hfix)
    exact ⟨⟨y, hy⟩, Subtype.ext (by rw [coe_N_restrict A hA, hyx])⟩

theorem subsingleton_Hm1_restrict_iff :
    Subsingleton (Hm1 (restrict σ A hA) n) ↔
      ∀ x ∈ A, N σ n x = 0 → ∃ y ∈ A, σ y - y = x := by
  rw [subsingleton_Hm1_iff]
  constructor
  · intro h x hx hN
    obtain ⟨y, hy⟩ := h ⟨x, hx⟩ (Subtype.ext (by rw [coe_N_restrict A hA]; exact hN))
    exact ⟨y, y.2, congrArg Subtype.val hy⟩
  · intro h x hN
    obtain ⟨y, hy, hyx⟩ := h x x.2 (by rw [← coe_N_restrict A hA, hN]; rfl)
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩

end Herbrand

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K L : Type*} [Field K] [Field L] [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
  [Algebra K L] [IsScalarTower ℚ_[p] K L] [FiniteDimensional ℚ_[p] K]
  [FiniteDimensional ℚ_[p] L] [FiniteDimensional K L] [IsGalois K L]

variable (p L) in
/-- The units of absolute value one. -/
noncomputable def unitGroup : Subgroup Lˣ where
  carrier := {u | nrm p L (u : L) = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by simp_all
  inv_mem' {a} ha := by simp_all [Units.val_inv_eq_inv_val]

theorem mem_unitGroup {u : Lˣ} : u ∈ unitGroup p L ↔ nrm p L (u : L) = 1 := Iff.rfl

/-- `σ` acting on `Lˣ`, as a monoid endomorphism. -/
abbrev galEnd (σ : L ≃ₐ[K] L) : Monoid.End Lˣ := galUnits σ

theorem galEnd_pow_apply (σ : L ≃ₐ[K] L) (i : ℕ) (u : Lˣ) :
    (galEnd σ ^ i) u = galUnits (σ ^ i) u := by
  rw [Monoid.End.coe_pow]
  induction i generalizing u with
  | zero => ext; simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    ext
    simp only [coe_galUnits, pow_succ, AlgEquiv.mul_apply]
    rfl

/-- `σ` acting on `Additive Lˣ`. -/
abbrev σL (σ : L ≃ₐ[K] L) : AddMonoid.End (Additive Lˣ) := ofMonoidEnd (galEnd σ)

theorem σL_pow (σ : L ≃ₐ[K] L) (i : ℕ) (x : Additive Lˣ) :
    (σL σ ^ i) x = Additive.ofMul (galUnits (σ ^ i) x.toMul) := by
  rw [σL, ofMonoidEnd_pow, ofMonoidEnd_apply, galEnd_pow_apply]

theorem σL_pow_orderOf (σ : L ≃ₐ[K] L) : σL σ ^ orderOf σ = 1 := by
  apply DFunLike.ext
  intro x
  rw [σL_pow, pow_orderOf_eq_one]
  rfl

theorem N_σL (σ : L ≃ₐ[K] L) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (x : Additive Lˣ) :
    N (σL σ) (orderOf σ) x = Additive.ofMul (normUnits (K := K) x.toMul) := by
  rw [N_apply]
  simp_rw [σL_pow]
  apply Additive.toMul.injective
  rw [toMul_sum]
  simp only [toMul_ofMul]
  rw [normUnits, MonoidHom.finset_prod_apply, prod_eq_prod_range σ hσ]

theorem galUnits_mem_unitGroup (σ : L ≃ₐ[K] L) {u : Lˣ} (hu : u ∈ unitGroup p L) :
    galUnits σ u ∈ unitGroup p L := by
  rw [mem_unitGroup, coe_galUnits, nrm_algEquiv_tower]; exact hu

end PadicField

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K L : Type*} [Field K] [Field L] [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
  [Algebra K L] [IsScalarTower ℚ_[p] K L] [FiniteDimensional ℚ_[p] K]
  [FiniteDimensional ℚ_[p] L] [FiniteDimensional K L] [IsGalois K L]

theorem finite_quotient_of_ker_le {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite H]
    (f : G →+ H) (A : AddSubgroup G) (h : f.ker ≤ A) : Finite (G ⧸ A) := by
  haveI : Finite (G ⧸ f.ker) := Finite.of_injective _ (QuotientAddGroup.kerLift_injective f)
  exact Finite.of_surjective (QuotientAddGroup.map f.ker A (AddMonoidHom.id G) h)
    (fun q ↦ QuotientAddGroup.induction_on q fun g ↦ ⟨g, rfl⟩)

/-- `‖π_K‖ = ‖π_L‖ ^ e`. -/
theorem ρ_eq_pow_e : ρ p K = nrm p L (uniformizer p L) ^ e p K L := by
  have hπK := uniformizer_spec (p := p) (K := K)
  rw [ρ, ← nrm_algebraMap_tower (L := L), nrm_eq_nrm_uniformizer_zpow uniformizer_spec
    ((map_ne_zero_iff _ (algebraMap K L).injective).2 hπK.ne_zero), v_algebraMap_uniformizer,
    zpow_natCast]

/-- Units of absolute value one, as units of `𝒪 p L`. -/
noncomputable def toIntegersUnits : unitGroup p L →* (𝒪 p L)ˣ where
  toFun u :=
    { val := Integers.mk (u : Lˣ) (le_of_eq u.2)
      inv := Integers.mk ((u : Lˣ)⁻¹ : Lˣ) (le_of_eq (inv_mem u.2))
      val_inv := Integers.ext (by simp)
      inv_val := Integers.ext (by simp) }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

theorem finite_quotient_unitGroup (M : ℕ) (A : AddSubgroup (unitGroup p L).toAddSubgroup)
    (hA : ∀ u : (unitGroup p L).toAddSubgroup,
      nrm p L ((Additive.toMul (u : Additive Lˣ) : Lˣ) - 1 : L) ≤
        nrm p L (uniformizer p L) ^ M → u ∈ A) :
    Finite ((unitGroup p L).toAddSubgroup ⧸ A) := by
  set I := IsLocalRing.maximalIdeal (𝒪 p L) ^ M
  haveI : Finite (𝒪 p L ⧸ IsLocalRing.maximalIdeal (𝒪 p L)) :=
    inferInstanceAs (Finite (𝓴 p L))
  haveI : Finite (𝒪 p L ⧸ I) :=
    Ideal.finite_quotient_pow (IsNoetherian.noetherian _) M
  let φ : (unitGroup p L).toAddSubgroup →+ Additive (𝒪 p L ⧸ I)ˣ :=
    { toFun := fun u ↦ Additive.ofMul (Units.map (Ideal.Quotient.mk I).toMonoidHom
        (toIntegersUnits ⟨Additive.toMul (u : Additive Lˣ), u.2⟩))
      map_zero' := by simp; rfl
      map_add' := fun u v ↦ by
        rw [← ofMul_mul, ← map_mul, ← map_mul]; rfl }
  refine finite_quotient_of_ker_le φ A fun u hu ↦ hA u ?_
  have h1 := congrArg (fun z : Additive (𝒪 p L ⧸ I)ˣ ↦ ((Additive.toMul z : (𝒪 p L ⧸ I)ˣ) :
    𝒪 p L ⧸ I)) (AddMonoidHom.mem_ker.1 hu)
  simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, Units.coe_map,
    MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe, toMul_zero, Units.val_one] at h1
  rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at h1
  have := (Integers.mem_maximalIdeal_pow_iff_nrm _ M).1 h1
  simpa [toIntegersUnits] using this


section Cyclic

variable (σ : L ≃ₐ[K] L) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)

theorem σL_mem_AU : ∀ x ∈ (unitGroup p L).toAddSubgroup, σL σ x ∈ (unitGroup p L).toAddSubgroup :=
  fun _ hx ↦ galUnits_mem_unitGroup σ hx

/-- `σ` acting on the additive group of units of absolute value one. -/
noncomputable abbrev σU : AddMonoid.End (unitGroup p L).toAddSubgroup :=
  restrict (σL σ) (unitGroup p L).toAddSubgroup (σL_mem_AU σ)

include hσ

/-- The units of absolute value one have trivial Herbrand quotient, with finite Tate groups. -/
theorem herbrand_σU :
    Finite (H0 (σU (p := p) σ) (orderOf σ)) ∧ Finite (Hm1 (σU (p := p) σ) (orderOf σ)) ∧
      herbrand (σU (p := p) σ) (orderOf σ) = 1 := by
  obtain ⟨b, hb, hb1⟩ := exists_integral_normalBasis (p := p) (K := K) (L := L)
  obtain ⟨N, hN⟩ := exists_lat_ball (p := p) b
  set V := filt b hb hb1 N hN 0
  have hVU : ∀ u ∈ V, u ∈ unitGroup p L := fun u hu ↦ nrm_eq_one_of_mem_filt b hb hb1 N hN hu
  set AU := (unitGroup p L).toAddSubgroup
  let A : AddSubgroup AU := V.toAddSubgroup.addSubgroupOf AU
  have hmemA : ∀ x : AU, x ∈ A ↔ Additive.toMul (x : Additive Lˣ) ∈ V := fun x ↦ Iff.rfl
  have hA : ∀ x ∈ A, σU σ x ∈ A := fun x hx ↦ by
    rw [hmemA] at hx ⊢
    exact galUnits_mem_filt b hb hb1 N hN hx σ
  have hσn : σU (p := p) σ ^ orderOf σ = 1 := restrict_pow_eq_one _ (σL_pow_orderOf σ)
  -- finite index
  haveI hfin : Finite (AU ⧸ A) := by
    refine finite_quotient_unitGroup (e p K L * (2 * N + 1 + N)) A fun u hu ↦ ?_
    rw [hmemA]
    refine mem_filt_of_nrm_le b hb hb1 N hN 0 _ (hu.trans (le_of_eq ?_))
    rw [ρ_eq_pow_e (L := L), ← pow_mul, zero_add]
  -- trivial Tate groups of `V 0`
  have hH0 : Subsingleton (H0 (restrict (σU (p := p) σ) A hA) (orderOf σ)) := by
    rw [subsingleton_H0_restrict_iff]
    intro x hx hfix
    have hfix' : galUnits σ (Additive.toMul (x : Additive Lˣ)) =
        Additive.toMul (x : Additive Lˣ) := by
      exact congrArg (fun z : AU ↦ Additive.toMul (z : Additive Lˣ)) hfix
    obtain ⟨y, hyV, hyx⟩ := exists_normUnits_eq b hb hb1 N hN σ hσ _ hx hfix'
    refine ⟨⟨Additive.ofMul y, hVU y hyV⟩, hyV, Subtype.ext ?_⟩
    rw [coe_N_restrict, N_σL σ hσ]
    simp [hyx]
  have hHm1 : Subsingleton (Hm1 (restrict (σU (p := p) σ) A hA) (orderOf σ)) := by
    rw [subsingleton_Hm1_restrict_iff]
    intro x hx hNx
    have hN1 : normUnits (K := K) (Additive.toMul (x : Additive Lˣ)) = 1 := by
      have := congrArg (fun z : AU ↦ Additive.toMul (z : Additive Lˣ)) hNx
      simp only [coe_N_restrict, N_σL σ hσ, toMul_ofMul] at this
      simpa using this
    obtain ⟨y, hyV, hyx⟩ := exists_galUnits_div_eq b hb hb1 N hN σ hσ _ hx hN1
    refine ⟨⟨Additive.ofMul y, hVU y hyV⟩, hyV, Subtype.ext ?_⟩
    apply Additive.toMul.injective
    change galUnits σ y / y = _
    rw [hyx]
    rfl
  haveI := hH0
  haveI := hHm1
  have hfH0 := finite_H0_of_finite_quotient hσn A hA
  have hfHm1 := finite_Hm1_of_finite_quotient hσn A hA
  refine ⟨hfH0, hfHm1, ?_⟩
  rw [herbrand_eq_of_finite_quotient hσn A hA, herbrand,
    Nat.card_of_subsingleton (0 : H0 (restrict (σU (p := p) σ) A hA) (orderOf σ)),
    Nat.card_of_subsingleton (0 : Hm1 (restrict (σU (p := p) σ) A hA) (orderOf σ))]
  norm_num

end Cyclic

end PadicField

end


-- LCClassFieldAxiomAxiom
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file ClassFieldAxiom/Axiom.lean.
Local changes include the imports, Lean syntax and proofs.
-/



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# The class field axiom for cyclic extensions

Let `L/K` be a cyclic extension of fields finite over `ℚ_[p]`. Then
`[Kˣ : N_{L/K} Lˣ] = [L : K]` (`PadicField.index_normGroup_of_isCyclic`).

Proof: the Herbrand quotient of `Lˣ` is `h(𝒪ˣ_L) · h(ℤ) = 1 · n` (valuation sequence
`1 → 𝒪ˣ_L → Lˣ → ℤ → 0`), `Ĥ⁻¹(Lˣ) = 1` by Hilbert 90, and `Ĥ⁰(Lˣ) = Kˣ / N Lˣ`.
(Serre, *Local Fields*, XIII §2 and V §2; Neukirch, ANT V.1.)
-/

open Herbrand

set_option linter.unusedSectionVars false

namespace PadicField

theorem mem_bot_fixed {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (x : E) :
    x ∈ (⊥ : IntermediateField F E) ↔ ∀ g : E ≃ₐ[F] E, g x = x := by
  rw [← InfiniteGalois.fixedField_bot]
  exact ⟨fun h g => h ⟨g,Subgroup.mem_top _⟩, fun h g => h g.1⟩

theorem card_aut_nat (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] :
    Nat.card (E ≃ₐ[F] E) = Module.finrank F E := by
  rw [Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]


variable {p : ℕ} [hp : Fact p.Prime]
variable {K L : Type*} [Field K] [Field L] [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
  [Algebra K L] [IsScalarTower ℚ_[p] K L] [FiniteDimensional ℚ_[p] K]
  [FiniteDimensional ℚ_[p] L] [FiniteDimensional K L] [IsGalois K L]

variable (K L) in
/-- The norm group `N_{L/K} Lˣ ≤ Kˣ`. -/
noncomputable def normGroup : Subgroup Kˣ := (Units.map (Algebra.norm K : L →* K)).range

theorem mem_normGroup {a : Kˣ} : a ∈ normGroup K L ↔ ∃ y : Lˣ, Algebra.norm K (y : L) = a := by
  simp only [normGroup, MonoidHom.mem_range]
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩; exact ⟨y, Units.ext hy⟩

omit [IsGalois K L] in
/-- An element fixed by a generator is fixed by the whole Galois group. -/
theorem apply_eq_of_generator (σ : L ≃ₐ[K] L) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) {y : L}
    (h : σ y = y) (g : L ≃ₐ[K] L) : g y = y := by
  let S : Subgroup (L ≃ₐ[K] L) :=
    { carrier := {a | a y = y}
      one_mem' := rfl
      mul_mem' := fun {a c} ha hc ↦ by
        simp only [Set.mem_setOf_eq, AlgEquiv.mul_apply] at *; rw [hc, ha]
      inv_mem' := fun {a} ha ↦ by
        simp only [Set.mem_setOf_eq] at *
        rw [AlgEquiv.aut_inv]; exact (a.symm_apply_eq).2 ha.symm }
  exact (Subgroup.zpowers_le.2 (show σ ∈ S from h)) (hσ g)

section Cyclic

variable (σ : L ≃ₐ[K] L) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
include hp

variable (p L) in
/-- The valuation `Additive Lˣ →+ ℤ`. -/
noncomputable def valHom : Additive Lˣ →+ ℤ where
  toFun x := v p ((Additive.toMul x : Lˣ) : L)
  map_zero' := by simp
  map_add' x y := by
    simp only [toMul_add, Units.val_mul]
    exact v_mul (Additive.toMul x).ne_zero (Additive.toMul y).ne_zero

theorem valHom_σL (x : Additive Lˣ) : valHom p L (σL σ x) = valHom p L x := by
  simp only [valHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, σL, ofMonoidEnd_apply, toMul_ofMul]
  rw [← nrm_eq_iff_v_eq (Units.ne_zero _) (Units.ne_zero _)]
  exact nrm_algEquiv_tower (p := p) _ _ σ _

theorem valHom_surjective : Function.Surjective (valHom p L) := by
  intro m
  have hπ := uniformizer_spec (p := p) (K := L)
  refine ⟨Additive.ofMul (Units.mk0 _ (zpow_ne_zero m hπ.ne_zero)), ?_⟩
  simp only [valHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, Units.val_mk0]
  rw [v_zpow hπ.ne_zero, hπ, mul_one]

theorem range_subtype_eq_ker_valHom :
    (unitGroup p L).toAddSubgroup.subtype.range = (valHom p L).ker := by
  ext x
  rw [AddSubgroup.range_subtype, AddMonoidHom.mem_ker]
  change nrm p L ((Additive.toMul x : Lˣ) : L) = 1 ↔ _
  exact nrm_eq_one_iff_v_eq_zero (Additive.toMul x).ne_zero

include hσ

/-- The Herbrand quotient of `Lˣ` is `[L : K]` (more precisely, the order of the generator). -/
theorem herbrand_σL :
    Finite (H0 (σL σ) (orderOf σ)) ∧ Finite (Hm1 (σL σ) (orderOf σ)) ∧
      herbrand (σL σ) (orderOf σ) = orderOf σ := by
  obtain ⟨h0, h1, hU⟩ := herbrand_σU (p := p) σ hσ
  have hn : 0 < orderOf σ := orderOf_pos σ
  haveI : Finite (H0 (1 : AddMonoid.End ℤ) (orderOf σ)) :=
    Nat.finite_of_card_ne_zero (by rw [card_H0_int]; exact hn.ne')
  haveI : Subsingleton (Hm1 (1 : AddMonoid.End ℤ) (orderOf σ)) := subsingleton_Hm1_int hn
  have hσn := σL_pow_orderOf (K := K) σ
  set AU := (unitGroup p L).toAddSubgroup
  refine ⟨finite_H0_of_ses hσn AU.subtype (valHom p L) Subtype.val_injective valHom_surjective
      range_subtype_eq_ker_valHom (σA := σU (p := p) σ) (σC := 1) (fun _ ↦ rfl)
      (fun x ↦ valHom_σL σ x),
    finite_Hm1_of_ses hσn AU.subtype (valHom p L) Subtype.val_injective valHom_surjective
      range_subtype_eq_ker_valHom (σA := σU (p := p) σ) (σC := 1) (fun _ ↦ rfl)
      (fun x ↦ valHom_σL σ x), ?_⟩
  rw [herbrand_eq_mul_of_ses hσn AU.subtype (valHom p L) Subtype.val_injective valHom_surjective
      range_subtype_eq_ker_valHom (σA := σU (p := p) σ) (σC := 1) (fun _ ↦ rfl)
      (fun x ↦ valHom_σL σ x), hU, herbrand_int hn, one_mul]

theorem normUnits_eq_partialNorm (u : Lˣ) :
    normUnits (K := K) u = partialNorm σ u (orderOf σ) := by
  rw [normUnits, MonoidHom.finset_prod_apply, prod_eq_prod_range σ hσ]
  rfl

/-- Hilbert 90: `Ĥ⁻¹(Lˣ)` is trivial. -/
theorem subsingleton_Hm1_σL : Subsingleton (Hm1 (σL σ) (orderOf σ)) := by
  rw [subsingleton_Hm1_iff]
  intro x hx
  rw [N_σL σ hσ] at hx
  have h1 : partialNorm σ (Additive.toMul x) (orderOf σ) = 1 := by
    rw [← normUnits_eq_partialNorm (p := p) σ hσ]
    exact Additive.ofMul.injective hx
  obtain ⟨y, hy⟩ := exists_div_of_prod_eq_one σ hσ _ h1
  refine ⟨Additive.ofMul y, ?_⟩
  apply Additive.toMul.injective
  simp only [σL, ofMonoidEnd_apply, toMul_sub, toMul_ofMul]
  exact hy

theorem card_H0_σL : Nat.card (H0 (σL σ) (orderOf σ)) = orderOf σ := by
  obtain ⟨-, -, h⟩ := herbrand_σL (p := p) σ hσ
  haveI := subsingleton_Hm1_σL (p := p) σ hσ
  rw [herbrand, Nat.card_of_subsingleton (0 : Hm1 (σL σ) (orderOf σ)), Nat.cast_one,
    div_one] at h
  exact_mod_cast h

/-- `Ĥ⁰(Lˣ) = Kˣ / N Lˣ`. -/
theorem card_H0_σL_eq_index : Nat.card (H0 (σL σ) (orderOf σ)) = (normGroup K L).index := by
  let φ : Additive Kˣ →+ Additive Lˣ := (Units.map (algebraMap K L : K →* L)).toAdditive
  have hker : (D (σL σ)).ker = φ.range := by
    ext x
    rw [mem_ker_D_iff, AddMonoidHom.mem_range]
    constructor
    · intro hx
      have hfix : σ ((Additive.toMul x : Lˣ) : L) = ((Additive.toMul x : Lˣ) : L) :=
        congrArg (fun z : Additive Lˣ ↦ ((Additive.toMul z : Lˣ) : L)) hx
      have hbot : ((Additive.toMul x : Lˣ) : L) ∈ (⊥ : IntermediateField K L) :=
        (mem_bot_fixed _).2 (apply_eq_of_generator σ hσ hfix)
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hbot
      have ha0 : a ≠ 0 := by
        rintro rfl; simp at ha; exact (Additive.toMul x).ne_zero ha.symm
      refine ⟨Additive.ofMul (Units.mk0 a ha0), ?_⟩
      apply Additive.toMul.injective
      ext
      simp [φ, ha]
    · rintro ⟨a, rfl⟩
      apply Additive.toMul.injective
      ext
      exact σ.commutes _
  have hcomap : (N (σL σ) (orderOf σ)).range.comap φ = (normGroup K L).toAddSubgroup := by
    ext a
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range]
    change _ ↔ Additive.toMul a ∈ normGroup K L
    rw [mem_normGroup]
    constructor
    · rintro ⟨z, hz⟩
      rw [N_σL σ hσ] at hz
      refine ⟨Additive.toMul z, ?_⟩
      have := congrArg (fun w : Additive Lˣ ↦ ((Additive.toMul w : Lˣ) : L)) hz
      simp only [toMul_ofMul, coe_normUnits_eq_norm, φ] at this
      exact (algebraMap K L).injective (by simpa using this)
    · rintro ⟨y, hy⟩
      refine ⟨Additive.ofMul y, ?_⟩
      rw [N_σL σ hσ]
      apply Additive.toMul.injective
      ext
      simp [φ, coe_normUnits_eq_norm, hy]
  rw [TateQuot.card_eq_relindex, hker, AddMonoidHom.range_eq_map φ,
    ← AddSubgroup.relindex_comap, AddSubgroup.relindex_top_right, hcomap,
    Subgroup.index_toAddSubgroup]

/-- **The class field axiom**: for a cyclic extension `L/K`, `[Kˣ : N_{L/K} Lˣ] = [L : K]`. -/
theorem index_normGroup_of_generator : (normGroup K L).index = Module.finrank K L := by
  rw [← card_H0_σL_eq_index (p := p) σ hσ, card_H0_σL (p := p) σ hσ,
    orderOf_eq_card_of_forall_mem_zpowers hσ, card_aut_nat]

end Cyclic

include hp in
/-- **The class field axiom**: for a cyclic extension `L/K` of fields finite over `ℚ_[p]`,
`[Kˣ : N_{L/K} Lˣ] = [L : K]`. -/
theorem index_normGroup_of_isCyclic [IsCyclic (L ≃ₐ[K] L)] :
    (normGroup K L).index = Module.finrank K L := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := L ≃ₐ[K] L)
  exact index_normGroup_of_generator (p := p) σ hσ

end PadicField

end


-- LCAbelianCompat
section


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

/-- Abelian Galois extensions, with the automorphism group of the given algebra. -/
class IsAbelianGalois (K L : Type*) [Field K] [Field L] [Algebra K L] : Prop
  extends IsGalois K L, IsMulCommutative (L ≃ₐ[K] L)

namespace IsAbelianGalois

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

theorem of_isCyclic [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] : IsAbelianGalois K L where
  is_comm := by
    letI := IsCyclic.commGroup (α := L ≃ₐ[K] L)
    exact ⟨mul_comm⟩

variable {K L}

instance fixed [IsAbelianGalois K L] (H : Subgroup (L ≃ₐ[K] L)) :
    IsAbelianGalois K (IntermediateField.fixedField H) where
  is_comm := ⟨by
    intro σ τ
    let f := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) (IntermediateField.fixedField H)
    have hs : Function.Surjective f := AlgEquiv.restrictNormalHom_surjective L
    obtain ⟨s,rfl⟩ := hs σ
    obtain ⟨t,rfl⟩ := hs τ
    rw [← map_mul, ← map_mul, mul_comm s t]⟩

end IsAbelianGalois

end
