import CoreBatch18193
import CoreBatch18192


-- LCReciprocityCyclicLevel
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file Reciprocity/CyclicLevel.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# Reciprocity for cyclic subextensions of a standard level

Let `F = M U` be a standard extension, `N ≥ 1` such that `[M:K] k ∣ [U:K]` for all
`1 ≤ k ≤ N`, and `E = M K_N ⊆ F` the fixed field of `(1, φ^N)`. For every cyclic `L/K` with
`L ⊆ E`, the preimage under `ρ_F` of `Gal(F/L)` is exactly `N_{L/K} Lˣ`
(`PadicField.comap_rhoF_fixingSubgroup`). Consequently `ρ_F` induces
`Kˣ / N_{L/K} Lˣ ≃ Gal(L/K)`.
-/

set_option linter.unusedSectionVars false

open IntermediateField

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]

section Mono

variable {K F : Type*} [Field K] [Field F] [Algebra ℚ_[p] K] [Algebra ℚ_[p] F]
  [Algebra K F] [IsScalarTower ℚ_[p] K F] [FiniteDimensional ℚ_[p] K]
  [FiniteDimensional ℚ_[p] F]

include hp in
/-- Norm groups shrink in towers (for intermediate fields). -/
theorem normGroup_le_of_le {L L' : IntermediateField K F} (h : L ≤ L') :
    normGroup K L' ≤ normGroup K L := by
  letI : Algebra L L' := (IntermediateField.inclusion h).toAlgebra
  haveI : IsScalarTower K L L' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower ℚ_[p] L L' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI := finiteDimensional_tower (p := p) K L
  haveI := finiteDimensional_tower (p := p) L L'
  rw [normGroup_tower (E := L)]
  rintro _ ⟨y, -, rfl⟩
  exact ⟨y, rfl⟩

include hp in
/-- Norms from `F` are norms from any intermediate field. -/
theorem normGroup_top_le (L : IntermediateField K F) : normGroup K F ≤ normGroup K L := by
  haveI := finiteDimensional_tower (p := p) K L
  haveI := finiteDimensional_tower (p := p) L F
  rw [normGroup_tower (E := L)]
  rintro _ ⟨y, -, rfl⟩
  exact ⟨y, rfl⟩

end Mono

variable {K M U F : Type*} [Field K] [Field M] [Field U] [Field F]
  [Algebra ℚ_[p] K] [Algebra ℚ_[p] M] [Algebra ℚ_[p] U] [Algebra ℚ_[p] F]
  [Algebra K M] [Algebra K U] [Algebra K F] [Algebra M F] [Algebra U F]
  [IsScalarTower ℚ_[p] K M] [IsScalarTower ℚ_[p] K U] [IsScalarTower ℚ_[p] K F]
  [IsScalarTower ℚ_[p] M F] [IsScalarTower ℚ_[p] U F]
  [IsScalarTower K M F] [IsScalarTower K U F]
  [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] M] [FiniteDimensional ℚ_[p] U]
  [FiniteDimensional ℚ_[p] F] [IsGalois K F] [IsGalois K M] [IsCyclic (M ≃ₐ[K] M)]
  [FiniteDimensional U F]

variable (hM : e p K M = Module.finrank K M) (hU : IsUnramified p K U)
  (hdeg : Module.finrank K F = Module.finrank K M * Module.finrank K U)
  (s : M ≃ₐ[K] M) (hs : ∀ g, g ∈ Subgroup.zpowers s)
  (he : Module.finrank K M ∣ Module.finrank K U)
include hM hU hdeg

theorem rhoF_stdVarpi :
    rhoF hM hU hdeg s hs he (stdVarpi (p := p) (K := K) (M := M)) =
      tau hM hU hdeg 1 1 := by
  have hup : unitPart hM (stdVarpi (p := p) (K := K) (M := M)) = 1 := by
    ext
    rw [unitPart_apply, v_stdVarpi hM]
    simp
  rw [rhoF_apply, hup, map_one, v_stdVarpi hM, tau]
  congr 2
  exact (MulEquiv.ofBijective _ (stdResM_bijective hM hU hdeg)).symm.map_one

variable (N : ℕ) (hN0 : 0 < N)
  (hNt : ∀ k, 0 < k → k ≤ N → Module.finrank K M * k ∣ Module.finrank K U)
include hN0 hNt

/-- `ϖ ^ N` is a norm from `E = M K_N`. -/
theorem stdVarpi_pow_mem_normGroup :
    stdVarpi (p := p) (K := K) (M := M) ^ N ∈
      normGroup K (fixedField (Subgroup.zpowers (tau hM hU hdeg 1 N))) := by
  have hπ := uniformizer_spec (p := p) (K := M)
  set E := fixedField (Subgroup.zpowers (tau hM hU hdeg 1 N))
  have hmem : algebraMap M F (uniformizer p M) ∈ E := by
    rintro ⟨_, j, rfl⟩
    change (tau hM hU hdeg 1 N ^ j) (algebraMap M F (uniformizer p M)) = _
    refine zpow_apply_eq_of_apply_eq ?_ j
    rw [tau, stdProd_apply, AlgEquiv.commutes, AlgEquiv.one_apply]
  set y : E := ⟨_, hmem⟩
  have hy0 : y ≠ 0 := fun h ↦ hπ.ne_zero
    ((map_eq_zero_iff _ (algebraMap M F).injective).1 (congrArg Subtype.val h))
  refine ⟨Units.mk0 y hy0, Units.ext ?_⟩
  apply (algebraMap K F).injective
  change algebraMap K F (Algebra.norm K y) = _
  rw [algebraMap_norm_tau hM hU hdeg 1 N hN0 (hNt N hN0 le_rfl) y]
  have hNU : algebraMap U F (Algebra.norm U (y : F)) =
      algebraMap K F (stdVarpi (p := p) (K := K) (M := M) : K) := by
    change algebraMap U F (Algebra.norm U (algebraMap M F (uniformizer p M))) = _
    rw [std_norm_M hM hU hdeg, ← IsScalarTower.algebraMap_apply]
    rfl
  rw [hNU]
  have hfix : ∀ j : ℕ, (stdFrob hM hU hdeg ^ j)
      (algebraMap K F (stdVarpi (p := p) (K := K) (M := M) : K)) =
      algebraMap K F (stdVarpi (p := p) (K := K) (M := M) : K) := fun j ↦ by
    rw [IsScalarTower.algebraMap_apply K M F]; exact AlgEquiv.commutes _ _
  simp_rw [hfix]
  rw [Finset.prod_const, Finset.card_range, Units.val_pow_eq_pow_val, map_pow]


omit hN0 hNt in
theorem tau_one_pow (n : ℕ) : tau hM hU hdeg 1 1 ^ n = tau hM hU hdeg 1 n := by
  rw [tau, tau, ← map_pow, Prod.pow_mk, one_pow, pow_one]

/-- **Reciprocity for a cyclic subextension of a standard level**: `ρ_F⁻¹(Gal(F/L)) = N Lˣ`. -/
theorem comap_rhoF_fixingSubgroup (L : IntermediateField K F)
    (hLE : L ≤ fixedField (Subgroup.zpowers (tau hM hU hdeg 1 N)))
    [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] :
    L.fixingSubgroup.comap (rhoF hM hU hdeg s hs he) = normGroup K L := by
  haveI := finiteDimensional_tower (p := p) K F
  set E := fixedField (Subgroup.zpowers (tau hM hU hdeg 1 N))
  set ϖ := stdVarpi (p := p) (K := K) (M := M)
  have hϖN : ϖ ^ N ∈ normGroup K L :=
    normGroup_le_of_le (p := p) hLE (stdVarpi_pow_mem_normGroup hM hU hdeg N hN0 hNt)
  have hρϖN : rhoF hM hU hdeg s hs he (ϖ ^ N) ∈ L.fixingSubgroup := by
    rw [map_pow, rhoF_stdVarpi, tau_one_pow]
    exact (le_iff_le (K := L) (H := Subgroup.zpowers (tau hM hU hdeg 1 N))).1 hLE
      (Subgroup.mem_zpowers _)
  have hle : L.fixingSubgroup.comap (rhoF hM hU hdeg s hs he) ≤ normGroup K L := by
    intro x hx
    rw [Subgroup.mem_comap] at hx
    -- normalise the valuation into `[1, N]`
    set a := v p (x : K)
    set r : ℤ := (a - 1) % N + 1
    have hN' : (0 : ℤ) < N := by exact_mod_cast hN0
    have hr1 : 1 ≤ r := by have := Int.emod_nonneg (a - 1) hN'.ne'; omega
    have hrN : r ≤ N := by have := Int.emod_lt_of_pos (a - 1) hN'; omega
    set q : ℤ := (a - 1) / N
    have hqr : a = N * q + r := by
      have h := Int.emod_def (a - 1) N
      change a = N * ((a - 1) / N) + ((a - 1) % N + 1)
      linarith
    set x' := x * (ϖ ^ N) ^ (-q)
    have hvx' : v p (x' : K) = r := by
      simp only [x', Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val]
      rw [v_mul x.ne_zero (zpow_ne_zero _ (pow_ne_zero _ (Units.ne_zero _))),
        v_zpow (pow_ne_zero _ (Units.ne_zero _)), v_pow (Units.ne_zero _), v_stdVarpi hM]
      have ha : a = v p (x : K) := rfl
      linarith
    have hx'L : rhoF hM hU hdeg s hs he x' ∈ L.fixingSubgroup := by
      simp only [x', map_mul, map_zpow]
      exact mul_mem hx (zpow_mem hρϖN _)
    -- `ρ_F x' = τ = (g, φ^k)`
    set k : ℕ := r.toNat
    have hk : 0 < k := by omega
    have hkN : k ≤ N := by omega
    have hkr : (k : ℤ) = r := Int.toNat_of_nonneg (by omega)
    set g := (MulEquiv.ofBijective _ (stdResM_bijective hM hU hdeg)).symm
      (psi hM hU hdeg s hs he (unitPart hM x'))
    have hτ : rhoF hM hU hdeg s hs he x' = tau hM hU hdeg g k := by
      rw [rhoF_apply, hvx', ← hkr, zpow_natCast]
      rfl
    obtain ⟨y, hy⟩ := exists_v_eq_one_tau hM hU hdeg g k hk (hNt k hk hkN)
    have hy0 : Algebra.norm K y ≠ 0 := by
      refine Algebra.norm_ne_zero_iff.2 fun h ↦ ?_
      rw [h, ZeroMemClass.coe_zero] at hy
      simp [v, wval] at hy
    have hN := rhoF_norm_tau hM hU hdeg g k hk (hNt k hk hkN) s hs he y hy hy0
    -- `L ⊆ Σ`
    have hLS : L ≤ fixedField (Subgroup.zpowers (tau hM hU hdeg g k)) := by
      rw [le_iff_le, Subgroup.zpowers_le, ← hτ]
      exact hx'L
    have hNy : Units.mk0 _ hy0 ∈ normGroup K L :=
      normGroup_le_of_le (p := p) hLS
        ⟨Units.mk0 y (fun h ↦ hy0 (Algebra.norm_eq_zero_iff.2 h)), Units.ext rfl⟩
    have hker : x' * (Units.mk0 _ hy0)⁻¹ ∈ normGroup K L := by
      apply normGroup_top_le (p := p) L
      apply mem_normGroup_of_rhoF_eq_one hM hU hdeg s hs he
      rw [map_mul, map_inv, hN, hτ, mul_inv_cancel]
    have hx' : x' ∈ normGroup K L := by
      have := mul_mem hker hNy
      rwa [inv_mul_cancel_right] at this
    have : x = x' * (ϖ ^ N) ^ q := by simp [x']
    rw [this]
    exact mul_mem hx' (zpow_mem hϖN _)
  -- indices
  have hidx1 : (L.fixingSubgroup.comap (rhoF hM hU hdeg s hs he)).index = Module.finrank K L := by
    rw [Subgroup.index_comap_of_surjective _ (rhoF_surjective hM hU hdeg s hs he)]
    classical
    have h1 := Subgroup.index_mul_card L.fixingSubgroup
    rw [Nat.card_eq_fintype_card (α := L.fixingSubgroup), IsGalois.card_fixingSubgroup_eq_finrank, card_aut_nat,
      ← Module.finrank_mul_finrank K L F] at h1
    exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos h1
  have hidx2 : (normGroup K L).index = Module.finrank K L :=
    index_normGroup_of_isCyclic (p := p)
  have h1 := Subgroup.relindex_mul_index hle
  rw [hidx1, hidx2] at h1
  have : (L.fixingSubgroup.comap (rhoF hM hU hdeg s hs he)).relindex (normGroup K L) = 1 :=
    Nat.eq_of_mul_eq_mul_right Module.finrank_pos (h1.trans (one_mul _).symm)
  exact le_antisymm hle (Subgroup.relindex_eq_one.1 this)

end PadicField

end


-- LCReciprocityTools
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file Reciprocity/Tools.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# Auxiliary facts on towers `K ⊆ S ⊆ T`

* `PadicField.v_eq_one_of_v_algebraMap_eq_one`: if `v_T(y) = 1` for `y ∈ S` then `v_S(y) = 1`
  and `T/S` is unramified;
* `PadicField.v_norm_eq_one_of_f_eq`: if `f(S/K) = f(T/K)`, norms of uniformisers of `T` are
  uniformisers of `S`;
* `PadicField.exists_norm_eq_of_e_eq_one`: units are norms from unramified extensions;
* `PadicField.normGroup_le_of_algHom`: norm groups are antitone along `K`-embeddings;
* `PadicField.e_eq_of_algEquiv`, `PadicField.f_eq_of_algEquiv`: invariance under
  `K`-isomorphisms.
-/

set_option linter.unusedSectionVars false

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]

section Tower

variable {K S T : Type*} [Field K] [Field S] [Field T] [Algebra ℚ_[p] K] [Algebra ℚ_[p] S]
  [Algebra ℚ_[p] T] [Algebra K S] [Algebra K T] [Algebra S T] [IsScalarTower ℚ_[p] K S]
  [IsScalarTower ℚ_[p] K T] [IsScalarTower ℚ_[p] S T] [IsScalarTower K S T]
  [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] S] [FiniteDimensional ℚ_[p] T]

include hp in
theorem v_eq_one_of_v_algebraMap_eq_one {y : S} (hy : v p (algebraMap S T y) = 1) :
    v p y = 1 ∧ e p S T = 1 := by
  rw [v_algebraMap] at hy
  have he := e_pos (p := p) (K := S) (L := T)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hy with h | h
  · refine ⟨?_, by exact_mod_cast h⟩
    rw [h, one_mul] at hy; exact hy
  · have : (0 : ℤ) < e p S T := by exact_mod_cast he
    omega

include hp in
theorem f_eq_one_of_f_eq (hf : f p K S = f p K T) : f p S T = 1 := by
  have h := f_mul_f (p := p) (K := K) (E := S) (L := T)
  rw [← hf] at h
  exact (Nat.mul_eq_left (f_pos (p := p) (K := K) (L := S)).ne').1 h

include hp in
theorem e_eq_one_of_e_eq (he : e p K S = e p K T) : e p S T = 1 := by
  have h := e_mul_e (p := p) (K := K) (E := S) (L := T)
  rw [← he] at h
  exact (Nat.mul_eq_left (e_pos (p := p) (K := K) (L := S)).ne').1 h

include hp in
theorem v_norm_eq_one_of_f_eq (hf : f p K S = f p K T) {y : T} (hy : v p y = 1) :
    v p (Algebra.norm S y) = 1 := by
  have hy0 : y ≠ 0 := by rintro rfl; simp [v, wval] at hy
  rw [v_norm hy0, f_eq_one_of_f_eq (K := K) hf, hy]; rfl

include hp in
/-- In an unramified extension `T/S` every unit of `S` is a norm. -/
theorem exists_norm_eq_of_e_eq_one (he : e p S T = 1) (u : S) (hu : nrm p S u = 1) :
    ∃ w : Tˣ, Algebra.norm S (w : T) = u := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨w, -, hw⟩ := exists_norm_eq_of_isUnramified (K := S) (L := T) he (Units.mk0 u hu0) hu
  exact ⟨w, hw⟩

include hp in
/-- Units of `S` are norms from an unramified extension `T / S`, hence their norms to `K` lie in
`N_{T/K} Tˣ`. -/
theorem mk0_norm_mem_normGroup_of_e_eq_one (he : e p S T = 1) (u : S) (hu : nrm p S u = 1)
    (hu0 : Algebra.norm K u ≠ 0) : Units.mk0 _ hu0 ∈ normGroup K T := by
  haveI := finiteDimensional_tower (p := p) K S
  haveI := finiteDimensional_tower (p := p) S T
  obtain ⟨w, hw⟩ := exists_norm_eq_of_e_eq_one (p := p) he u hu
  refine ⟨w, Units.ext ?_⟩
  change Algebra.norm K (w : T) = Algebra.norm K u
  rw [← hw, Algebra.norm_norm]

end Tower

section Descent

variable {K S T : Type*} [Field K] [Field S] [Field T] [Algebra ℚ_[p] K] [Algebra ℚ_[p] S]
  [Algebra ℚ_[p] T] [Algebra K S] [Algebra K T] [IsScalarTower ℚ_[p] K S]
  [IsScalarTower ℚ_[p] K T] [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] S]
  [FiniteDimensional ℚ_[p] T]

include hp in
/-- If `j : S → T` is a `K`-embedding with `f(S/K) = f(T/K)`, then the norm of a uniformiser of
`T` is the norm of a uniformiser of `S`. -/
theorem exists_norm_eq_of_algHom (j : S →ₐ[K] T) (hf : f p K S = f p K T) (y : T)
    (hy : v p y = 1) : ∃ x : S, v p x = 1 ∧ Algebra.norm K x = Algebra.norm K y := by
  letI : Algebra S T := j.toRingHom.toAlgebra
  letI : SMul S T := Algebra.toSMul
  letI : Module S T := Algebra.toModule
  haveI : IsScalarTower K S T := IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
  haveI : IsScalarTower ℚ_[p] S T := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply ℚ_[p] K S, IsScalarTower.algebraMap_apply ℚ_[p] K T]
    exact (j.commutes _).symm
  haveI := finiteDimensional_tower (p := p) K S
  haveI := finiteDimensional_tower (p := p) S T
  exact ⟨Algebra.norm S y, v_norm_eq_one_of_f_eq (K := K) hf hy, Algebra.norm_norm⟩

end Descent

section NormGroup

variable {K E E' : Type*} [Field K] [Field E] [Field E'] [Algebra K E] [Algebra K E']
  [FiniteDimensional K E] [FiniteDimensional K E']

theorem mem_normGroup_iff {a : Kˣ} : a ∈ normGroup K E ↔ ∃ y : Eˣ, Algebra.norm K (y : E) = a := by
  simp only [normGroup, MonoidHom.mem_range]
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩; exact ⟨y, Units.ext hy⟩

/-- Norm groups are antitone along `K`-embeddings. -/
theorem normGroup_le_of_algHom (φ : E →ₐ[K] E') : normGroup K E' ≤ normGroup K E := by
  letI : Algebra E E' := φ.toAlgebra
  haveI : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  haveI : FiniteDimensional E E' := FiniteDimensional.right K E E'
  rw [normGroup_tower (E := E)]
  rintro _ ⟨y, -, rfl⟩
  exact ⟨y, rfl⟩

theorem norm_mem_normGroup_of_algHom (φ : E →ₐ[K] E') (y : E'ˣ) :
    Units.map (Algebra.norm K : E' →* K) y ∈ normGroup K E :=
  normGroup_le_of_algHom φ ⟨y, rfl⟩

end NormGroup

section Equiv

variable {K E E' : Type*} [Field K] [Field E] [Field E'] [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
  [Algebra ℚ_[p] E'] [Algebra K E] [Algebra K E'] [IsScalarTower ℚ_[p] K E]
  [IsScalarTower ℚ_[p] K E'] [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
  [FiniteDimensional ℚ_[p] E']

include hp in
/-- `K`-isomorphisms preserve the ramification index. -/
theorem e_eq_of_algEquiv (σ : E ≃ₐ[K] E') : e p K E = e p K E' := by
  have h1 := e_dvd_of_algHom (p := p) σ.toAlgHom
  have h2 := e_dvd_of_algHom (p := p) σ.symm.toAlgHom
  exact Nat.dvd_antisymm h1 h2

include hp in
/-- `K`-isomorphisms preserve the inertia degree. -/
theorem f_eq_of_algEquiv (σ : E ≃ₐ[K] E') : f p K E = f p K E' :=
  Nat.dvd_antisymm (f_dvd_of_algHom (p := p) σ.toAlgHom) (f_dvd_of_algHom (p := p) σ.symm.toAlgHom)

include hp in
theorem isUnramified_of_algEquiv (σ : E ≃ₐ[K] E') (h : IsUnramified p K E) :
    IsUnramified p K E' := by
  unfold IsUnramified at *
  rw [← e_eq_of_algEquiv σ, h]

include hp in
/-- `K`-isomorphisms preserve the normalised valuation. -/
theorem v_algEquiv (σ : E ≃ₐ[K] E') (x : E) : v p (σ x) = v p x := by
  letI : Algebra E E' := σ.toRingHom.toAlgebra
  haveI : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun x ↦ (σ.commutes x).symm
  haveI : IsScalarTower ℚ_[p] E E' := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply ℚ_[p] K E, IsScalarTower.algebraMap_apply ℚ_[p] K E']
    exact (σ.commutes _).symm
  have he : e p E E' = 1 := e_eq_one_of_e_eq (K := K) (e_eq_of_algEquiv σ)
  have := v_algebraMap (p := p) (K := E) (L := E') x
  rw [he, Nat.cast_one, one_mul] at this
  exact this

end Equiv

end PadicField

end


-- LCReciprocityLevelFrob
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file Reciprocity/LevelFrob.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# Frobenius components at a standard level

For a standard extension `F = M U`:

* `PadicField.stdResU_stdFrob`: the Frobenius of `F/M` restricts to the Frobenius of `U/K`;
* `PadicField.eq_tau_of_restrict`: an automorphism of `F/K` acting on `U` as `Frob_U ^ k` is the
  Frobenius lift `τ = (g, φ^k)` for its `Gal(F/U)`-component `g`.
-/

set_option linter.unusedSectionVars false

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]

variable {K M U F : Type*} [Field K] [Field M] [Field U] [Field F]
  [Algebra ℚ_[p] K] [Algebra ℚ_[p] M] [Algebra ℚ_[p] U] [Algebra ℚ_[p] F]
  [Algebra K M] [Algebra K U] [Algebra K F] [Algebra M F] [Algebra U F]
  [IsScalarTower ℚ_[p] K M] [IsScalarTower ℚ_[p] K U] [IsScalarTower ℚ_[p] K F]
  [IsScalarTower ℚ_[p] M F] [IsScalarTower ℚ_[p] U F]
  [IsScalarTower K M F] [IsScalarTower K U F]
  [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] M] [FiniteDimensional ℚ_[p] U]
  [FiniteDimensional ℚ_[p] F] [IsGalois K F] [IsGalois K M] [IsCyclic (M ≃ₐ[K] M)]

variable (hM : e p K M = Module.finrank K M) (hU : IsUnramified p K U)
  (hdeg : Module.finrank K F = Module.finrank K M * Module.finrank K U)
include hM hU hdeg

/-- The Frobenius of `F/M` restricts to the Frobenius of `U/K`. -/
theorem stdResU_stdFrob : stdResU hU (stdFrob hM hU hdeg) = frob hU := by
  have hqM : q p M = q p K := by
    have hf : f p K M = 1 := by
      have h1 := e_mul_f (p := p) (K := K) (L := M)
      rw [hM] at h1
      haveI := finiteDimensional_tower (p := p) K M
      exact (Nat.mul_eq_left Module.finrank_pos.ne').1 h1
    rw [q_eq_pow_f (K := K) (L := M), hf, pow_one]
  rw [eq_frob_iff]
  intro x
  rw [← Integers.algebraMap_mem_maximalIdeal_iff (L := F)]
  have h := frob_spec (std_isUnramified_top hM hU hdeg) (algebraMap (𝒪 p U) (𝒪 p F) x)
  rw [hqM] at h
  convert h using 1
  apply Integers.ext
  simp only [map_sub, map_pow, Integers.coe_algebraMap,
    Integers.coe_smul]
  rw [stdResU_apply]
  rfl

/-- An automorphism acting on `U` as `Frob_U ^ k` is a Frobenius lift `(g, φ^k)`. -/
theorem eq_tau_of_restrict (τ : F ≃ₐ[K] F) (k : ℕ)
    (h : ∀ u : U, τ (algebraMap U F u) = algebraMap U F ((frob hU ^ k) u)) :
    τ = tau hM hU hdeg ((stdProd hM hU hdeg).symm τ).1 k := by
  set gh := (stdProd hM hU hdeg).symm τ with hgh
  have hτ : τ = stdProd hM hU hdeg gh := by rw [hgh, MulEquiv.apply_symm_apply]
  have h2 : gh.2 = stdFrob hM hU hdeg ^ k := by
    apply (stdResU_bijective hM hU hdeg).1
    rw [map_pow, stdResU_stdFrob]
    ext u
    apply (algebraMap U F).injective
    rw [stdResU_apply, ← h u, hτ, stdProd_apply, ← stdResU_apply hU gh.2 u, gh.1.commutes]
  rw [tau, ← h2]
  exact hτ

end PadicField

end


-- LCReciprocityOmegaLevel
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file Reciprocity/OmegaLevel.lean.
Local changes include the imports, Lean syntax and proofs.
-/



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# Standard levels inside an algebraic closure

Let `Ω` be an algebraically closed extension of `K`. A *standard level* `Λ` inside `Ω` consists of
a finite cyclic totally ramified Galois `M = Λ.M ⊆ Ω` and `t = Λ.t` with `[M : K] ∣ t`; its field
is `Λ.F = M ⊔ K_t`. We equip `Λ.M`, `Λ.U = K_t` and `Λ.F` with the algebra structures required
by the standard-level API and define the reciprocity map `PadicField.StdLevel.rho : Kˣ →* Gal(F/K)`.

* `PadicField.resHom`: restriction `Gal(E'/K) → Gal(E/K)` for `E ≤ E'` inside `Ω`;
* `PadicField.StdLevel.finrank_F`: `[F : K] = [M : K] t`;
* `PadicField.StdLevel.rho_mem_ker_iff`: for cyclic `L ⊆ M ⊔ K_N ⊆ F` (`N` small),
  `ρ(x)|_L = 1 ↔ x ∈ N_{L/K} Lˣ`.
-/

set_option linter.unusedSectionVars false

open IntermediateField

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω]

section Res

variable {E E' : IntermediateField K Ω} [Normal K E]

/-- Restriction `Gal(E'/K) → Gal(E/K)` for `E ≤ E'`. -/
noncomputable def resHom (h : E ≤ E') : (E' ≃ₐ[K] E') →* (E ≃ₐ[K] E) :=
  letI : Algebra E E' := (inclusion h).toAlgebra
  haveI : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  AlgEquiv.restrictNormalHom E

theorem resHom_apply (h : E ≤ E') (σ : E' ≃ₐ[K] E') (x : E) :
    ((resHom h σ x : E) : Ω) = (σ (inclusion h x) : Ω) := by
  letI : Algebra E E' := (inclusion h).toAlgebra
  haveI : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := AlgEquiv.restrictNormal_commutes (σ : E' ≃ₐ[K] E') E x
  exact congrArg (fun y : E' ↦ (y : Ω)) this

theorem resHom_eq_iff (h : E ≤ E') (σ : E' ≃ₐ[K] E') (τ : E ≃ₐ[K] E) :
    resHom h σ = τ ↔ ∀ x : E, (σ (inclusion h x) : Ω) = (τ x : Ω) := by
  constructor
  · rintro rfl x; exact (resHom_apply h σ x).symm
  · intro H; ext x; rw [resHom_apply, H]

theorem resHom_surjective [Normal K E'] (h : E ≤ E') : Function.Surjective (resHom h) := by
  letI : Algebra E E' := (inclusion h).toAlgebra
  haveI : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact AlgEquiv.restrictNormalHom_surjective E'

theorem resHom_trans {E'' : IntermediateField K Ω} [Normal K E'] (h : E ≤ E') (h' : E' ≤ E'')
    (σ : E'' ≃ₐ[K] E'') : resHom h (resHom h' σ) = resHom (h.trans h') σ := by
  rw [resHom_eq_iff]
  intro x
  rw [resHom_apply, resHom_apply]
  rfl

/-- An automorphism of `A = L ⊔ U` trivial on `L` and on `U` is trivial. -/
theorem eq_one_of_resHom_eq_one {L U A : IntermediateField K Ω} [Normal K L] [Normal K U]
    (hA : A = L ⊔ U) (hLA : L ≤ A) (hUA : U ≤ A) (σ : A ≃ₐ[K] A) (hL : resHom hLA σ = 1)
    (hU : resHom hUA σ = 1) : σ = 1 := by
  have hfix : ∀ (E : IntermediateField K Ω) [Normal K E] (hEA : E ≤ A),
      resHom hEA σ = 1 → E ≤ lift (fixedField (Subgroup.zpowers σ)) := by
    intro E _ hEA h x hx
    have h1 := resHom_apply hEA σ ⟨x, hx⟩
    rw [h, AlgEquiv.one_apply] at h1
    refine (mem_lift (⟨x, hEA hx⟩ : A)).2 ?_
    rintro ⟨_, j, rfl⟩
    exact zpow_apply_eq_of_apply_eq (Subtype.ext h1.symm) j
  have hle := sup_le (hfix L hLA hL) (hfix U hUA hU)
  ext a
  have ha : (a : Ω) ∈ L ⊔ U := by rw [← hA]; exact a.2
  have := (mem_lift a).1 (hle ha) ⟨σ, Subgroup.mem_zpowers _⟩
  rw [AlgEquiv.one_apply]
  exact congrArg Subtype.val this

end Res

variable (p K Ω) in
/-- A standard level inside `Ω`: a cyclic totally ramified Galois `M/K` and `t` with
`[M : K] ∣ t`. -/
structure StdLevel where
  /-- The totally ramified part. -/
  M : IntermediateField K Ω
  /-- The degree of the unramified part. -/
  t : ℕ
  finiteDimensional : FiniteDimensional K M
  isGalois : IsGalois K M
  isCyclic : IsCyclic (M ≃ₐ[K] M)
  totRam : e p K M = Module.finrank K M
  dvd : Module.finrank K M ∣ t
  pos : 0 < t

namespace StdLevel

attribute [instance] StdLevel.finiteDimensional StdLevel.isGalois StdLevel.isCyclic

variable [IsAlgClosed Ω] (Λ : StdLevel p K Ω)

/-- The unramified part `K_t`. -/
noncomputable def U : IntermediateField K Ω := unramifiedOfDegree p K Ω Λ.t

/-- The field `F = M ⊔ K_t` of the level. -/
noncomputable def F : IntermediateField K Ω := Λ.M ⊔ Λ.U

theorem M_le : Λ.M ≤ Λ.F := le_sup_left
theorem U_le : Λ.U ≤ Λ.F := le_sup_right

instance : FiniteDimensional K Λ.U := unramifiedOfDegree_finiteDimensional _
instance : FiniteDimensional K Λ.F := by unfold F; infer_instance
theorem isUnramified_U : IsUnramified p K Λ.U := isUnramified_unramifiedOfDegree p K Ω _

instance : IsGalois K Λ.U := isGalois_of_isUnramified (K := K) (L := Λ.U) Λ.isUnramified_U
instance : IsGalois K Λ.F := by unfold F; infer_instance

noncomputable instance algM : Algebra Λ.M Λ.F := (inclusion Λ.M_le).toAlgebra
noncomputable instance algU : Algebra Λ.U Λ.F := (inclusion Λ.U_le).toAlgebra
instance : IsScalarTower K Λ.M Λ.F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
instance : IsScalarTower K Λ.U Λ.F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
instance : IsScalarTower ℚ_[p] Λ.M Λ.F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
instance : IsScalarTower ℚ_[p] Λ.U Λ.F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
instance : FiniteDimensional Λ.U Λ.F := FiniteDimensional.right K Λ.U Λ.F
instance : FiniteDimensional Λ.M Λ.F := FiniteDimensional.right K Λ.M Λ.F

theorem algebraMap_M (m : Λ.M) : ((algebraMap Λ.M Λ.F m : Λ.F) : Ω) = m := rfl
theorem algebraMap_U (u : Λ.U) : ((algebraMap Λ.U Λ.F u : Λ.F) : Ω) = u := rfl

theorem finrank_U : Module.finrank K Λ.U = Λ.t := finrank_unramifiedOfDegree p K Ω Λ.pos

theorem finrank_F : Module.finrank K Λ.F = Module.finrank K Λ.M * Module.finrank K Λ.U := by
  refine le_antisymm (IntermediateField.finrank_sup_le _ _) ?_
  have h1 := e_dvd_of_algHom (p := p) (inclusion Λ.M_le)
  have h2 := f_dvd_of_algHom (p := p) (inclusion Λ.U_le)
  rw [Λ.totRam] at h1
  rw [Λ.isUnramified_U.f_eq] at h2
  rw [← e_mul_f (p := p) (K := K) (L := Λ.F)]
  exact Nat.mul_le_mul (Nat.le_of_dvd e_pos h1) (Nat.le_of_dvd f_pos h2)

theorem dvd_U : Module.finrank K Λ.M ∣ Module.finrank K Λ.U := Λ.finrank_U ▸ Λ.dvd

/-- A generator of `Gal(M/K)`. -/
noncomputable def gen : Λ.M ≃ₐ[K] Λ.M := (IsCyclic.exists_generator (α := Λ.M ≃ₐ[K] Λ.M)).choose

theorem gen_spec : ∀ g, g ∈ Subgroup.zpowers Λ.gen :=
  (IsCyclic.exists_generator (α := Λ.M ≃ₐ[K] Λ.M)).choose_spec

/-- The reciprocity map of the level. -/
noncomputable def rho : Kˣ →* (Λ.F ≃ₐ[K] Λ.F) :=
  rhoF Λ.totRam Λ.isUnramified_U Λ.finrank_F Λ.gen Λ.gen_spec Λ.dvd_U

theorem rho_surjective : Function.Surjective Λ.rho := rhoF_surjective _ _ _ _ _ _

theorem mem_normGroup_of_rho_eq_one (x : Kˣ) (hx : Λ.rho x = 1) : x ∈ normGroup K Λ.F :=
  mem_normGroup_of_rhoF_eq_one _ _ _ _ _ _ x hx

/-- The Frobenius lift `τ = (g, φ^k)` of the level. -/
noncomputable abbrev tauL (g : Λ.F ≃ₐ[Λ.U] Λ.F) (k : ℕ) : Λ.F ≃ₐ[K] Λ.F :=
  tau (K := K) (M := Λ.M) (U := Λ.U) (F := Λ.F) Λ.totRam Λ.isUnramified_U Λ.finrank_F g k

theorem frob_pow_apply_of_mem {n N : ℕ} (hN : 0 < N) (hNn : N ∣ n) (hn : 0 < n)
    (u : unramifiedOfDegree p K Ω n) (hu : (u : Ω) ∈ unramifiedOfDegree p K Ω N) :
    (frob (isUnramified_unramifiedOfDegree p K Ω n) ^ N) u = u := by
  have h := unramifiedOfDegree_le_of_dvd (p := p) (K := K) (Ω := Ω) hn.ne' hNn
  set w : unramifiedOfDegree p K Ω N := ⟨u, hu⟩
  have hw : ∀ j : ℕ, ((frob (isUnramified_unramifiedOfDegree p K Ω n) ^ j) (inclusion h w) : Ω)
      = ((frob (isUnramified_unramifiedOfDegree p K Ω N) ^ j) w : Ω) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', AlgEquiv.mul_apply, pow_succ', AlgEquiv.mul_apply]
      have : (frob (isUnramified_unramifiedOfDegree p K Ω n) ^ j) (inclusion h w) =
          inclusion h ((frob (isUnramified_unramifiedOfDegree p K Ω N) ^ j) w) :=
        Subtype.ext ih
      rw [this, frob_unramifiedOfDegree_inclusion hN hn h]
  have h1 : frob (isUnramified_unramifiedOfDegree p K Ω N) ^ N = 1 := by
    have := pow_orderOf_eq_one (frob (isUnramified_unramifiedOfDegree p K Ω N))
    rwa [orderOf_frob, finrank_unramifiedOfDegree p K Ω hN] at this
  apply Subtype.ext
  have := hw N
  rw [h1, AlgEquiv.one_apply] at this
  exact this

/-- `τ = (1, φ^N)` fixes `M ⊔ K_N`. -/
theorem le_fixedField_tauL {N : ℕ} (hN : 0 < N) (hNt : N ∣ Λ.t) {L : IntermediateField K Ω}
    (hL : L ≤ Λ.M ⊔ unramifiedOfDegree p K Ω N) (hLF : L ≤ Λ.F) :
    L.restrict hLF ≤ fixedField (Subgroup.zpowers (Λ.tauL 1 N)) := by
  have hle : Λ.M ⊔ unramifiedOfDegree p K Ω N ≤
      lift (fixedField (Subgroup.zpowers (Λ.tauL 1 N))) := by
    have hfix : ∀ x : Λ.F, Λ.tauL 1 N x = x →
        (x : Ω) ∈ lift (fixedField (Subgroup.zpowers (Λ.tauL 1 N))) := by
      intro x hx
      rw [mem_lift]
      rintro ⟨_, j, rfl⟩
      exact zpow_apply_eq_of_apply_eq hx j
    refine sup_le (fun m hm ↦ hfix ⟨m, Λ.M_le hm⟩ ?_) (fun u hu ↦ ?_)
    · change stdProd Λ.totRam Λ.isUnramified_U Λ.finrank_F
        (1, stdFrob Λ.totRam Λ.isUnramified_U Λ.finrank_F ^ N) (algebraMap Λ.M Λ.F ⟨m, hm⟩) =
          algebraMap Λ.M Λ.F ⟨m, hm⟩
      rw [stdProd_apply, AlgEquiv.commutes, AlgEquiv.one_apply]
    · have huU : u ∈ Λ.U := unramifiedOfDegree_le_of_dvd Λ.pos.ne' hNt hu
      refine hfix ⟨u, Λ.U_le huU⟩ ?_
      change stdProd Λ.totRam Λ.isUnramified_U Λ.finrank_F
        (1, stdFrob Λ.totRam Λ.isUnramified_U Λ.finrank_F ^ N) (algebraMap Λ.U Λ.F ⟨u, huU⟩) =
          algebraMap Λ.U Λ.F ⟨u, huU⟩
      rw [stdProd_apply, AlgEquiv.one_apply, ← stdResU_apply Λ.isUnramified_U, map_pow,
        stdResU_stdFrob]
      congr 1
      exact frob_pow_apply_of_mem hN hNt Λ.pos ⟨u, huU⟩ hu
  intro x hx
  rw [mem_restrict] at hx
  exact (mem_lift x).1 (hle (hL hx))

/-- **Reciprocity for a cyclic subextension of a level**: `ρ(x)|_L = 1 ↔ x ∈ N_{L/K} Lˣ`. -/
theorem rho_res_eq_one_iff (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] {N : ℕ} (hN0 : 0 < N)
    (hNt : ∀ k, 0 < k → k ≤ N → Module.finrank K Λ.M * k ∣ Λ.t)
    (hL : L ≤ Λ.M ⊔ unramifiedOfDegree p K Ω N) (hLF : L ≤ Λ.F) (x : Kˣ) :
    resHom hLF (Λ.rho x) = 1 ↔ x ∈ normGroup K L := by
  set L' := L.restrict hLF
  let ε : L ≃ₐ[K] L' := restrict_algEquiv hLF
  haveI : IsGalois K L' := IsGalois.of_algEquiv ε
  haveI : IsCyclic (L' ≃ₐ[K] L') :=
    isCyclic_of_surjective (AlgEquiv.autCongr ε).toMonoidHom (AlgEquiv.autCongr ε).surjective
  have hNt' : ∀ k, 0 < k → k ≤ N → Module.finrank K Λ.M * k ∣ Module.finrank K Λ.U := by
    intro k hk hkN; rw [Λ.finrank_U]; exact hNt k hk hkN
  have hNdvd : N ∣ Λ.t := (Dvd.intro_left _ rfl).trans (hNt N hN0 le_rfl)
  have key := comap_rhoF_fixingSubgroup Λ.totRam Λ.isUnramified_U Λ.finrank_F Λ.gen Λ.gen_spec
    Λ.dvd_U N hN0 hNt' L' (Λ.le_fixedField_tauL hN0 hNdvd hL hLF)
  have hng : normGroup K L' = normGroup K L :=
    le_antisymm (normGroup_le_of_algHom ε.toAlgHom) (normGroup_le_of_algHom ε.symm.toAlgHom)
  rw [hng] at key
  rw [← key, Subgroup.mem_comap, IntermediateField.mem_fixingSubgroup_iff]
  change _ ↔ ∀ y ∈ L', Λ.rho x y = y
  constructor
  · intro h y hy
    have := resHom_apply hLF (Λ.rho x) ⟨y, (mem_restrict hLF y).1 hy⟩
    rw [h, AlgEquiv.one_apply] at this
    exact Subtype.ext this.symm
  · intro h
    ext y
    rw [resHom_apply, AlgEquiv.one_apply]
    exact congrArg Subtype.val (h _ ((mem_restrict hLF _).2 y.2))

end StdLevel

end PadicField

end


-- LCReciprocityLevelNeukirch
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file Reciprocity/LevelNeukirch.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# Neukirch's formula for a cyclic subextension of a level

Let `Λ` be a standard level in `Ω` with field `F = M ⊔ K_t`, let `L ⊆ F` be cyclic with
`L ⊆ M ⊔ K_N` (`N` small), and `A = L ⊔ K_t`. For `τ ∈ Gal(A/K)` acting on `K_t` as `Frob^k`
(with `[M : K] k ∣ t` and `[L : K] k ∣ t`) and a uniformiser `π` of the fixed field `S` of `τ`
in `A`, `ρ_Λ(N_{S/K} π)|_L = τ|_L` (`PadicField.StdLevel.rho_norm_fixedField`).

The proof lifts `τ` to a Frobenius lift `(g, φ^k)` of `F`, compares the uniformiser `π` with the
norm of a uniformiser of the fixed field `Σ ⊇ S` of the lift (`f(Σ) = f(S) = k`), and uses that
`A/S` is unramified, so that units of `S` are norms from `A`, hence from `L`.
-/

set_option linter.unusedSectionVars false

open IntermediateField

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω]
  [IsAlgClosed Ω]

/-- The `t`-th Frobenius `Frob_{K_t}`. -/
noncomputable abbrev frobT (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra ℚ_[p] Ω]
    [IsScalarTower ℚ_[p] K Ω] [IsAlgClosed Ω] (t : ℕ) :
    unramifiedOfDegree p K Ω t ≃ₐ[K] unramifiedOfDegree p K Ω t :=
  frob (isUnramified_unramifiedOfDegree p K Ω t)

theorem frobT_pow_eq_one {t : ℕ} (ht : 0 < t) : frobT p K Ω t ^ t = 1 := by
  have := pow_orderOf_eq_one (frobT p K Ω t)
  rwa [orderOf_frob, finrank_unramifiedOfDegree p K Ω ht] at this

/-- An automorphism of `A = L ⊔ K_t` acting as `Frob^k` on `K_t` has order dividing `t / k` if
`[L : K] k ∣ t`. -/
theorem pow_div_eq_one {L U A : IntermediateField K Ω} [FiniteDimensional K L] [IsGalois K L]
    [Normal K U] (hA : A = L ⊔ U) (hLA : L ≤ A) (hUA : U ≤ A) (τ : A ≃ₐ[K] A) (n : ℕ)
    (hL : Module.finrank K L ∣ n) (hU : resHom hUA (τ ^ n) = 1) : τ ^ n = 1 := by
  have hLn : resHom hLA (τ ^ n) = 1 := by
    rw [map_pow]
    refine orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_natCard _).trans ?_)
    rwa [card_aut_nat]
  have hfix : ∀ (E : IntermediateField K Ω) [Normal K E] (hEA : E ≤ A),
      resHom hEA (τ ^ n) = 1 → E ≤ lift (fixedField (Subgroup.zpowers (τ ^ n))) := by
    intro E _ hEA h x hx
    have h1 := resHom_apply hEA (τ ^ n) ⟨x, hx⟩
    rw [h, AlgEquiv.one_apply] at h1
    refine (mem_lift (⟨x, hEA hx⟩ : A)).2 ?_
    rintro ⟨_, j, rfl⟩
    exact zpow_apply_eq_of_apply_eq (Subtype.ext h1.symm) j
  have hle := sup_le (hfix L hLA hLn) (hfix U hUA hU)
  ext a
  have ha : (a : Ω) ∈ L ⊔ U := by rw [← hA]; exact a.2
  have := (mem_lift a).1 (hle ha) ⟨τ ^ n, Subgroup.mem_zpowers _⟩
  rw [AlgEquiv.one_apply]
  exact congrArg Subtype.val this

theorem aux_eq_one {e a b c k t : ℕ} (hk : 0 < k) (h1 : e * a ≤ c) (h3 : k * a = b)
    (h5 : t ≤ b) (h6 : c * k = t) (ha : 0 < a) (he : 0 < e) : e = 1 := by
  by_contra hne
  have he2 : 2 ≤ e := by omega
  have h7 : 2 * a ≤ c := le_trans (Nat.mul_le_mul_right a he2) h1
  have h8 : 2 * a * k ≤ c * k := Nat.mul_le_mul_right k h7
  nlinarith

/-- The fixed field of `τ`. -/
local notation "𝔽" τ:max => IntermediateField.fixedField (Subgroup.zpowers τ)

namespace StdLevel

variable (Λ : StdLevel p K Ω)

/-- **Neukirch's formula for a cyclic subextension `L` of a level**: if `τ ∈ Gal(A/K)`,
`A = L ⊔ K_t`, acts on `K_t` as `Frob^k`, and `π` is a uniformiser of the fixed field `S` of `τ`,
then `ρ_Λ(N_{S/K} π)|_L = τ|_L`. -/
theorem rho_norm_fixedField (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] {N : ℕ} (hN0 : 0 < N)
    (hNt : ∀ k, 0 < k → k ≤ N → Module.finrank K Λ.M * k ∣ Λ.t)
    (hL : L ≤ Λ.M ⊔ unramifiedOfDegree p K Ω N) (hLF : L ≤ Λ.F)
    (A : IntermediateField K Ω) [FiniteDimensional K A] [IsGalois K A] (hA : A = L ⊔ Λ.U)
    (hLA : L ≤ A) (hUA : Λ.U ≤ A) (hAF : A ≤ Λ.F)
    {k : ℕ} (hk : 0 < k) (hkM : Module.finrank K Λ.M * k ∣ Λ.t)
    (hkL : Module.finrank K L * k ∣ Λ.t)
    (τ : A ≃ₐ[K] A) (hτ : resHom hUA τ = frob Λ.isUnramified_U ^ k)
    (π : fixedField (Subgroup.zpowers τ)) (hπ : v p π = 1) (hπ0 : Algebra.norm K π ≠ 0) :
    resHom hLF (Λ.rho (Units.mk0 _ hπ0)) = resHom hLA τ := by
  classical
  have hke : Module.finrank K Λ.M * k ∣ Module.finrank K Λ.U := by rw [Λ.finrank_U]; exact hkM
  have hkt : k ∣ Λ.t := (Dvd.intro_left _ rfl).trans hkM
  -- lift `τ` to `F`
  obtain ⟨τF, hτF⟩ := resHom_surjective hAF τ
  have hτFA : ∀ a : A, (τF (inclusion hAF a) : Ω) = (τ a : Ω) := by
    intro a
    rw [← resHom_apply, hτF]
  have hτFU : ∀ u : Λ.U, τF (algebraMap Λ.U Λ.F u) =
      algebraMap Λ.U Λ.F ((frob Λ.isUnramified_U ^ k) u) := by
    intro u
    apply Subtype.ext
    have h2 := resHom_apply hUA τ u
    rw [hτ] at h2
    exact (hτFA (inclusion hUA u)).trans h2.symm
  set g := ((stdProd Λ.totRam Λ.isUnramified_U Λ.finrank_F).symm τF).1
  have hτg : τF = Λ.tauL g k := eq_tau_of_restrict _ _ _ τF k hτFU
  set Sig := fixedField (Subgroup.zpowers (Λ.tauL g k))
  have hfixA : ∀ a : A, τ a = a → Λ.tauL g k (inclusion hAF a) = inclusion hAF a := by
    intro a ha
    rw [← hτg]
    apply Subtype.ext
    rw [hτFA, ha]
    rfl
  -- the embedding `(𝔽 τ) → Σ`
  let ι : (𝔽 τ) →ₐ[K] Sig :=
    { toFun := fun x ↦ ⟨inclusion hAF x.1, by
        rintro ⟨_, j, rfl⟩
        exact zpow_apply_eq_of_apply_eq (hfixA _ (x.2 ⟨τ, Subgroup.mem_zpowers _⟩)) j⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  -- inertia degrees
  have hfSig : f p K Sig ≤ k := f_fixedField_tau_le Λ.totRam Λ.isUnramified_U Λ.finrank_F g k hk hke
  have hkS : k ∣ f p K (𝔽 τ) := by
    have hkU : unramifiedOfDegree p K Ω k ≤ Λ.U := unramifiedOfDegree_le_of_dvd Λ.pos.ne' hkt
    let κ : unramifiedOfDegree p K Ω k →ₐ[K] (𝔽 τ) :=
      { toFun := fun x ↦ ⟨inclusion hUA (inclusion hkU x), by
          rintro ⟨_, j, rfl⟩
          refine zpow_apply_eq_of_apply_eq ?_ j
          apply Subtype.ext
          have h2 := resHom_apply hUA τ (inclusion hkU x)
          have h3 : (frob Λ.isUnramified_U ^ k) (inclusion hkU x) = inclusion hkU x :=
            frob_pow_apply_of_mem hk hkt Λ.pos (inclusion hkU x) x.2
          rw [hτ, h3] at h2
          exact h2.symm⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have h := f_dvd_of_algHom (p := p) κ
    rwa [(isUnramified_unramifiedOfDegree p K Ω k).f_eq, finrank_unramifiedOfDegree p K Ω hk] at h
  have hSSig : f p K (𝔽 τ) ∣ f p K Sig := f_dvd_of_algHom (p := p) ι
  have hfS : f p K (𝔽 τ) = k := by
    have h1 := Nat.le_of_dvd f_pos hSSig
    have h2 := Nat.le_of_dvd f_pos hkS
    omega
  have hfSig' : f p K Sig = k := by
    have h1 := Nat.le_of_dvd f_pos hSSig
    omega
  -- a uniformiser of `Σ`
  obtain ⟨y, hy⟩ := exists_v_eq_one_tau Λ.totRam Λ.isUnramified_U Λ.finrank_F g k hk hke
  have hySig : v p y = 1 := (v_eq_one_of_v_algebraMap_eq_one (S := Sig) (T := Λ.F) hy).1
  have hy0' : y ≠ 0 := by rintro rfl; simp [v, wval] at hySig
  have hy0 : Algebra.norm K y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy0'
  have hρy : Λ.rho (Units.mk0 _ hy0) = Λ.tauL g k :=
    rhoF_norm_tau Λ.totRam Λ.isUnramified_U Λ.finrank_F g k hk hke Λ.gen Λ.gen_spec Λ.dvd_U y
      hy hy0
  -- the tower `(𝔽 τ) → Σ`
  obtain ⟨π', hπ', hNπ'⟩ : ∃ π' : 𝔽 τ, v p π' = 1 ∧ Algebra.norm K π' = Algebra.norm K y := by
    letI : Algebra (𝔽 τ) Sig := ι.toRingHom.toAlgebra
    letI : SMul (𝔽 τ) Sig := Algebra.toSMul
    letI : Module (𝔽 τ) Sig := Algebra.toModule
    haveI : Module.Free (𝔽 τ) Sig := Module.Free.of_divisionRing _ _
    haveI : IsScalarTower K (𝔽 τ) Sig :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (ι.commutes x).symm
    haveI : IsScalarTower ℚ_[p] (𝔽 τ) Sig := IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply ℚ_[p] K (𝔽 τ), IsScalarTower.algebraMap_apply ℚ_[p] K Sig]
      exact (ι.commutes _).symm
    haveI : FiniteDimensional (𝔽 τ) Sig := FiniteDimensional.right K (𝔽 τ) Sig
    exact ⟨Algebra.norm (𝔽 τ) y, v_norm_eq_one_of_f_eq (K := K) (by rw [hfS, hfSig']) hySig,
      Algebra.norm_norm⟩
  have hπ'0 : π' ≠ 0 := by rintro h; rw [h] at hπ'; simp [v, wval] at hπ'
  -- the unit `u = π / π'`
  obtain ⟨u, hu_def⟩ : ∃ u : 𝔽 τ, u = π / π' := ⟨_, rfl⟩
  have hπne : (π : (𝔽 τ)) ≠ 0 := by rintro h; rw [h] at hπ; simp [v, wval] at hπ
  have hu : nrm p (𝔽 τ) u = 1 := by
    rw [hu_def, nrm_eq_one_iff_v_eq_zero (div_ne_zero hπne hπ'0), v_div hπne hπ'0, hπ, hπ',
      sub_self]
  -- `A / (𝔽 τ)` is unramified
  have hpow : τ ^ (Λ.t / k) = 1 := by
    refine pow_div_eq_one hA hLA hUA τ (Λ.t / k) (Nat.dvd_div_of_mul_dvd (mul_comm k _ ▸ hkL)) ?_
    rw [map_pow, hτ, ← pow_mul, Nat.mul_div_cancel' hkt]
    have := pow_orderOf_eq_one (frob Λ.isUnramified_U)
    rwa [orderOf_frob, Λ.finrank_U] at this
  have heSA : e p (𝔽 τ) A = 1 := by
    have h1 := e_mul_f (p := p) (K := (𝔽 τ)) (L := A)
    rw [finrank_fixedField_eq_card, ← Nat.card_eq_fintype_card, Nat.card_zpowers] at h1
    have h2 := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd Λ.pos hkt) hk)
      (orderOf_dvd_of_pow_eq_one hpow)
    have h3 := f_mul_f (p := p) (K := K) (E := (𝔽 τ)) (L := A)
    have h4 : Λ.t ∣ f p K A := by
      have := f_dvd_of_algHom (p := p) (inclusion hUA)
      rwa [Λ.isUnramified_U.f_eq, Λ.finrank_U] at this
    rw [hfS] at h3
    have h5 : Λ.t ≤ f p K A := Nat.le_of_dvd f_pos h4
    have h6 : Λ.t / k * k = Λ.t := Nat.div_mul_cancel hkt
    have he := e_pos (p := p) (K := (𝔽 τ)) (L := A)
    have hf := f_pos (p := p) (K := (𝔽 τ)) (L := A)
    exact aux_eq_one hk (h1 ▸ h2) h3 h5 h6 hf he
  have hu0 : Algebra.norm K u ≠ 0 :=
    Algebra.norm_ne_zero_iff.2 (hu_def ▸ div_ne_zero hπne hπ'0)
  have hNu : Units.mk0 _ hu0 ∈ normGroup K L :=
    normGroup_le_of_algHom (inclusion hLA) (mk0_norm_mem_normGroup_of_e_eq_one heSA u hu hu0)
  have hρu : resHom hLF (Λ.rho (Units.mk0 _ hu0)) = 1 :=
    (Λ.rho_res_eq_one_iff L hN0 hNt hL hLF _).2 hNu
  have hsplit : Units.mk0 _ hπ0 = Units.mk0 _ hy0 * Units.mk0 _ hu0 := by
    ext
    simp only [Units.val_mk0, Units.val_mul]
    rw [← hNπ', ← map_mul]
    congr 1
    rw [hu_def]
    field_simp
  rw [hsplit, map_mul, map_mul, hρu, mul_one, hρy, ← hτg, ← hτF, resHom_trans]


end StdLevel

end PadicField

end


-- LCReciprocityEmbedding
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file Reciprocity/Embedding.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# Cyclic extensions inside standard levels

Every finite cyclic `L ⊆ Ω` is contained in `M ⊔ K_s` for a cyclic totally ramified Galois
`M ⊆ Ω` and some `s` with `[L : K] ∣ s` (`PadicField.exists_totRam_le_sup`): with `D = L ⊔ K_n`,
`n = [L : K]`, `s = f(D/K)` and a lift `φ̃ ∈ Gal(D/K)` of the Frobenius of `K_s`, `M` is the fixed
field of `φ̃`. Consequently `L` lies in the standard level `(M, [M : K] s s!)`
(`PadicField.StdLevel.ofCyclic`).
-/

set_option linter.unusedSectionVars false

open IntermediateField

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω]
  [IsAlgClosed Ω]

omit [IsAlgClosed Ω] in
theorem mul_comm_of_isCyclic {G : Type*} [Group G] [IsCyclic G] (a b : G) : a * b = b * a := by
  letI := IsCyclic.commGroup (α := G)
  exact mul_comm a b

omit [IsAlgClosed Ω] in
/-- The Galois group of a compositum of two cyclic extensions is commutative. -/
theorem mul_comm_of_sup {L U A : IntermediateField K Ω} [Normal K L] [Normal K U]
    [IsCyclic (L ≃ₐ[K] L)] [IsCyclic (U ≃ₐ[K] U)]
    (hA : A = L ⊔ U) (hLA : L ≤ A) (hUA : U ≤ A) (σ τ : A ≃ₐ[K] A) : σ * τ = τ * σ := by
  have h := eq_one_of_resHom_eq_one hA hLA hUA (σ * τ * (τ * σ)⁻¹)
    (by rw [map_mul, map_inv, map_mul, map_mul, mul_comm_of_isCyclic (resHom hLA σ),
      mul_inv_cancel])
    (by rw [map_mul, map_inv, map_mul, map_mul, mul_comm_of_isCyclic (resHom hUA σ),
      mul_inv_cancel])
  exact mul_inv_eq_one.1 h

/-- **Cyclic extensions lie in `M ⊔ K_s`** for a cyclic totally ramified `M`. -/
theorem exists_totRam_le_sup (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] :
    ∃ (M : IntermediateField K Ω) (_ : FiniteDimensional K M) (_ : IsGalois K M)
      (_ : IsCyclic (M ≃ₐ[K] M)) (s : ℕ), e p K M = Module.finrank K M ∧ 0 < s ∧
      Module.finrank K L ∣ s ∧ L ≤ M ⊔ unramifiedOfDegree p K Ω s := by
  classical
  set n := Module.finrank K L
  have hn : 0 < n := Module.finrank_pos
  haveI : IsGalois K (unramifiedOfDegree p K Ω n) :=
    isGalois_of_isUnramified (isUnramified_unramifiedOfDegree p K Ω n)
  obtain ⟨D, hDdef⟩ : ∃ D, D = L ⊔ unramifiedOfDegree p K Ω n := ⟨_, rfl⟩
  haveI : FiniteDimensional K D := hDdef ▸ inferInstance
  haveI : IsGalois K D := hDdef ▸ inferInstance
  obtain ⟨s, hsdef⟩ : ∃ s, s = f p K D := ⟨_, rfl⟩
  have hs : 0 < s := hsdef ▸ f_pos
  have hKs : unramifiedOfDegree p K Ω s ≤ D := unramifiedOfDegree_le_of_f_eq D hsdef.symm
  have hLD : L ≤ D := hDdef ▸ le_sup_left
  have hns : n ∣ s := by
    have := f_dvd_f_of_le (p := p) (show unramifiedOfDegree p K Ω n ≤ D from hDdef ▸ le_sup_right)
    rwa [(isUnramified_unramifiedOfDegree p K Ω n).f_eq, finrank_unramifiedOfDegree p K Ω hn,
      ← hsdef] at this
  have hD : D = L ⊔ unramifiedOfDegree p K Ω s := by
    refine le_antisymm ?_ (sup_le hLD hKs)
    rw [hDdef]
    exact sup_le le_sup_left ((unramifiedOfDegree_le_of_dvd hs.ne' hns).trans le_sup_right)
  haveI : IsCyclic (unramifiedOfDegree p K Ω s ≃ₐ[K] unramifiedOfDegree p K Ω s) :=
    isCyclic_gal (isUnramified_unramifiedOfDegree p K Ω s)
  obtain ⟨φ, hφ⟩ := resHom_surjective hKs (frobT p K Ω s)
  have hcomm : ∀ a b : D ≃ₐ[K] D, a * b = b * a := mul_comm_of_sup hD hLD hKs
  haveI hHn : (Subgroup.zpowers φ).Normal :=
    ⟨fun x hx g ↦ by rwa [hcomm g x, mul_inv_cancel_right]⟩
  set MD := fixedField (Subgroup.zpowers φ)
  set M := lift MD
  let εM : MD ≃ₐ[K] M := liftAlgEquiv MD
  haveI : FiniteDimensional K M := LinearEquiv.finiteDimensional εM.toLinearEquiv
  haveI : IsGalois K M := IsGalois.of_algEquiv εM
  have hMD : M ≤ D := lift_le MD
  have hφM : ∀ y : D, (y : Ω) ∈ M → φ y = y := fun y hy ↦
    (mem_lift y).1 hy ⟨φ, Subgroup.mem_zpowers φ⟩
  -- `M / K` is totally ramified
  have hfM : f p K M = 1 := by
    obtain ⟨m, hmdef⟩ : ∃ m, m = f p K M := ⟨_, rfl⟩
    have hKm : unramifiedOfDegree p K Ω m ≤ M := unramifiedOfDegree_le_of_f_eq M hmdef.symm
    have hm0 : 0 < m := hmdef ▸ f_pos
    have hms : m ∣ s := by
      have := f_dvd_f_of_le (p := p) (hKm.trans hMD)
      rwa [(isUnramified_unramifiedOfDegree p K Ω m).f_eq, finrank_unramifiedOfDegree p K Ω hm0,
        ← hsdef] at this
    have hKmKs : unramifiedOfDegree p K Ω m ≤ unramifiedOfDegree p K Ω s :=
      unramifiedOfDegree_le_of_dvd hs.ne' hms
    have hfix : ∀ x : unramifiedOfDegree p K Ω m,
        (frobT p K Ω s (inclusion hKmKs x) : Ω) = x := by
      intro x
      have h1 := resHom_apply hKs φ (inclusion hKmKs x)
      rw [hφ] at h1
      rw [h1, hφM _ (hKm x.2)]
      rfl
    have h1 : frobT p K Ω m = 1 := by
      ext x
      rw [← frob_unramifiedOfDegree_inclusion hm0 hs hKmKs x, hfix x]
      rfl
    have := orderOf_frob (isUnramified_unramifiedOfDegree p K Ω m)
    rw [show frob (isUnramified_unramifiedOfDegree p K Ω m) = frobT p K Ω m from rfl, h1,
      orderOf_one, finrank_unramifiedOfDegree p K Ω hm0] at this
    rw [← hmdef, ← this]
  have heM : e p K M = Module.finrank K M := by
    have := e_mul_f (p := p) (K := K) (L := M)
    rwa [hfM, mul_one] at this
  -- degrees
  have hφs : φ ^ s = 1 := by
    refine eq_one_of_resHom_eq_one hD hLD hKs _ ?_ ?_
    · rw [map_pow]
      refine orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_natCard _).trans ?_)
      rwa [card_aut_nat]
    · rw [map_pow, hφ, frobT_pow_eq_one hs]
  have hdegD : Module.finrank K D ≤ s * Module.finrank K M := by
    have h1 := Module.finrank_mul_finrank K MD D
    rw [finrank_fixedField_eq_card, ← Nat.card_eq_fintype_card, Nat.card_zpowers] at h1
    have h2 : orderOf φ ≤ s := Nat.le_of_dvd hs (orderOf_dvd_of_pow_eq_one hφs)
    have h3 : Module.finrank K MD = Module.finrank K M := εM.toLinearEquiv.finrank_eq
    rw [← h1, h3, mul_comm]
    exact Nat.mul_le_mul_right _ h2
  have hE : M ⊔ unramifiedOfDegree p K Ω s = D := by
    apply eq_of_le_of_finrank_le (sup_le hMD hKs)
    have he := e_dvd_of_algHom (p := p)
      (inclusion (le_sup_left : M ≤ M ⊔ unramifiedOfDegree p K Ω s))
    have hf := f_dvd_of_algHom (p := p)
      (inclusion (le_sup_right : unramifiedOfDegree p K Ω s ≤ M ⊔ unramifiedOfDegree p K Ω s))
    rw [heM] at he
    rw [(isUnramified_unramifiedOfDegree p K Ω s).f_eq, finrank_unramifiedOfDegree p K Ω hs] at hf
    rw [← e_mul_f (p := p) (K := K) (L := (M ⊔ unramifiedOfDegree p K Ω s :
      IntermediateField K Ω))]
    calc Module.finrank K D ≤ s * Module.finrank K M := hdegD
      _ = Module.finrank K M * s := mul_comm _ _
      _ ≤ _ := Nat.mul_le_mul (Nat.le_of_dvd e_pos he) (Nat.le_of_dvd f_pos hf)
  -- `Gal(M/K)` is cyclic
  have hcyc : IsCyclic (M ≃ₐ[K] M) := by
    set Hs := (resHom hKs).ker
    haveI : IsCyclic Hs := by
      refine isCyclic_of_injective ((resHom hLD).comp Hs.subtype) ?_
      rw [injective_iff_map_eq_one]
      rintro ⟨h, hh⟩ h1
      exact Subtype.ext (eq_one_of_resHom_eq_one hD hLD hKs h h1 hh)
    have hψφ : resHom hMD φ = 1 := by
      ext x
      rw [resHom_apply, hφM _ (by exact x.2)]
      rfl
    refine isCyclic_of_surjective ((resHom hMD).comp Hs.subtype) ?_
    intro g
    obtain ⟨g', rfl⟩ := resHom_surjective hMD g
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1
      ((zpowers_frob (isUnramified_unramifiedOfDegree p K Ω s)).symm ▸ Subgroup.mem_top
        (resHom hKs g'))
    refine ⟨⟨g' * φ ^ (-j), ?_⟩, ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_zpow, hφ, ← hj]
      rw [zpow_neg]
      exact mul_inv_cancel _
    · simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, map_mul, map_zpow, hψφ, one_zpow,
        mul_one]
  exact ⟨M, inferInstance, inferInstance, hcyc, s, heM, hs, hns, hLD.trans hE.ge⟩

end PadicField

end


-- LCReciprocityCyclicRec
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file Reciprocity/CyclicRec.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# The reciprocity map of a cyclic extension

For a finite cyclic `L ⊆ Ω` we choose a standard level `Λ` adapted to `L` (`L ⊆ M ⊔ K_N`) and
define `PadicField.cycRec L : Kˣ →* Gal(L/K)` as `ρ_Λ` followed by restriction.

* `PadicField.StdLevel.rho_norm_frobLift`: Neukirch's formula for Frobenius lifts in an arbitrary
  finite Galois `D ⊇ L ⊔ K_t`;
* `PadicField.StdLevel.rho_res_eq_of_le`: independence of the level;
* `PadicField.cycRec_eq_one_iff`: the kernel of `cycRec L` is `N_{L/K} Lˣ`;
* `PadicField.cycRec_surjective`;
* `PadicField.cycRec_norm_frobLift`: Neukirch's formula for `cycRec`.
-/

set_option linter.unusedSectionVars false

open IntermediateField

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω]
  [IsAlgClosed Ω]

namespace StdLevel

variable (Λ : StdLevel p K Ω)

/-- `Λ` is adapted to `L` (with parameter `N`): `L ⊆ M ⊔ K_N` and `[M : K] k ∣ t` for
`1 ≤ k ≤ N`. -/
structure Adapted (L : IntermediateField K Ω) (N : ℕ) : Prop where
  pos : 0 < N
  dvd : ∀ k, 0 < k → k ≤ N → Module.finrank K Λ.M * k ∣ Λ.t
  le : L ≤ Λ.M ⊔ unramifiedOfDegree p K Ω N

variable {Λ}

theorem Adapted.le_F {L : IntermediateField K Ω} {N : ℕ} (h : Λ.Adapted L N) : L ≤ Λ.F := by
  refine h.le.trans (sup_le Λ.M_le ((unramifiedOfDegree_le_of_dvd Λ.pos.ne' ?_).trans Λ.U_le))
  exact (Dvd.intro_left _ rfl).trans (h.dvd N h.pos le_rfl)

variable (Λ)

/-- **Neukirch's formula for Frobenius lifts**: let `D ⊇ L ⊔ K_t` be finite Galois and
`τ ∈ Gal(D/K)` acting on `K_t` as the Frobenius, such that its fixed field `Σ` has
`f(Σ/K) = 1`. Then `ρ_Λ(N_{Σ/K} π)|_L = τ|_L` for every uniformiser `π` of `Σ`. -/
theorem rho_norm_frobLift (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] {N : ℕ} (hΛ : Λ.Adapted L N) (hLt : Module.finrank K L ∣ Λ.t)
    (D : IntermediateField K Ω) [FiniteDimensional K D] [IsGalois K D] (hLD : L ≤ D)
    (hUD : Λ.U ≤ D) (τ : D ≃ₐ[K] D) (hτ : resHom hUD τ = frob Λ.isUnramified_U)
    (hf : f p K (fixedField (Subgroup.zpowers τ)) = 1)
    (π : fixedField (Subgroup.zpowers τ)) (hπ : v p π = 1) (hπ0 : Algebra.norm K π ≠ 0) :
    resHom hΛ.le_F (Λ.rho (Units.mk0 _ hπ0)) = resHom hLD τ := by
  obtain ⟨A, hA⟩ : ∃ A, A = L ⊔ Λ.U := ⟨_, rfl⟩
  haveI : FiniteDimensional K A := hA ▸ inferInstance
  haveI : IsGalois K A := hA ▸ inferInstance
  have hLA : L ≤ A := hA ▸ le_sup_left
  have hUA : Λ.U ≤ A := hA ▸ le_sup_right
  have hAD : A ≤ D := hA ▸ sup_le hLD hUD
  have hAF : A ≤ Λ.F := hA ▸ sup_le hΛ.le_F Λ.U_le
  set τA := resHom hAD τ
  have hτA : resHom hUA τA = frob Λ.isUnramified_U ^ 1 := by
    rw [pow_one, resHom_trans]; exact hτ
  -- the embedding `Fix(τ_A) → Fix(τ)`
  let j : fixedField (Subgroup.zpowers τA) →ₐ[K] fixedField (Subgroup.zpowers τ) :=
    { toFun := fun a ↦ ⟨inclusion hAD a.1, by
        rintro ⟨_, i, rfl⟩
        refine zpow_apply_eq_of_apply_eq ?_ i
        apply Subtype.ext
        rw [← resHom_apply hAD τ a.1]
        exact congrArg Subtype.val (a.2 ⟨τA, Subgroup.mem_zpowers _⟩)⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hfA : f p K (fixedField (Subgroup.zpowers τA)) = 1 := by
    have := f_dvd_of_algHom (p := p) j
    rw [hf] at this
    exact Nat.eq_one_of_dvd_one this
  obtain ⟨πS, hπS, hNπS⟩ := exists_norm_eq_of_algHom j (hfA.trans hf.symm) π hπ
  have hπS0 : Algebra.norm K πS ≠ 0 := by rw [hNπS]; exact hπ0
  have hcore := rho_norm_fixedField Λ L hΛ.pos hΛ.dvd hΛ.le hΛ.le_F A hA hLA hUA hAF one_pos
    (by simpa using hΛ.dvd 1 one_pos hΛ.pos) (by rw [mul_one]; exact hLt) τA hτA πS hπS
    hπS0
  have hu : Units.mk0 _ hπS0 = Units.mk0 _ hπ0 := Units.ext hNπS
  rw [← hu, hcore, resHom_trans]

/-- Two elements of `Kˣ` of valuation one generate: homomorphisms agreeing on elements of
valuation one agree. -/
theorem _root_.PadicField.monoidHom_ext_of_v_eq_one {G : Type*} [Group G] {φ ψ : Kˣ →* G}
    (h : ∀ x : Kˣ, v p (x : K) = 1 → φ x = ψ x) : φ = ψ := by
  have hπ := uniformizer_spec (p := p) (K := K)
  set π : Kˣ := Units.mk0 _ hπ.ne_zero
  have hvπ : v p (π : K) = 1 := hπ
  ext x
  obtain ⟨y, hydef⟩ : ∃ y, y = x * π ^ (1 - v p (x : K)) := ⟨_, rfl⟩
  have hy : v p (y : K) = 1 := by
    simp only [hydef, Units.val_mul, Units.val_zpow_eq_zpow_val]
    rw [v_mul x.ne_zero (zpow_ne_zero _ π.ne_zero), v_zpow π.ne_zero, hvπ]
    ring
  have hx : x = y * π ^ (v p (x : K) - 1) := by
    simp only [hydef, mul_assoc, ← zpow_add]
    simp
  rw [hx, map_mul, map_mul, map_zpow, map_zpow, h y hy, h π hvπ]

/-- **Independence of the level**: if `Λ` is adapted to `L`, `[L : K] ∣ t` and `Λ'` is a level
with `L ⊆ F'` and `t ∣ t'`, then `ρ_Λ(x)|_L = ρ_Λ'(x)|_L`. -/
theorem rho_res_eq_of_le (Λ' : StdLevel p K Ω) (L : IntermediateField K Ω) [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] {N : ℕ} (hΛ : Λ.Adapted L N)
    (hLt : Module.finrank K L ∣ Λ.t) (hLF' : L ≤ Λ'.F) (htt' : Λ.t ∣ Λ'.t) (x : Kˣ) :
    resHom hΛ.le_F (Λ.rho x) = resHom hLF' (Λ'.rho x) := by
  suffices h : (resHom hΛ.le_F).comp Λ.rho = (resHom hLF').comp Λ'.rho from
    DFunLike.congr_fun h x
  refine monoidHom_ext_of_v_eq_one (p := p) fun x hx ↦ ?_
  simp only [MonoidHom.comp_apply]
  have hUU : Λ.U ≤ Λ'.U := unramifiedOfDegree_le_of_dvd Λ'.pos.ne' htt'
  have hUD : Λ.U ≤ Λ'.F := hUU.trans Λ'.U_le
  -- `ρ_Λ'(x) = (g, φ)` is a Frobenius lift
  obtain ⟨g, hρ'⟩ : ∃ g, Λ'.rho x = Λ'.tauL g 1 :=
    ⟨_, by rw [rho, rhoF_apply, hx, zpow_one, tauL, tau, pow_one]⟩
  have hke : Module.finrank K Λ'.M * 1 ∣ Module.finrank K Λ'.U := by
    rw [mul_one]; exact Λ'.dvd_U
  have hfSig : f p K (fixedField (Subgroup.zpowers (Λ'.tauL g 1))) = 1 :=
    le_antisymm (f_fixedField_tau_le Λ'.totRam Λ'.isUnramified_U Λ'.finrank_F g 1 one_pos hke)
      f_pos
  obtain ⟨y, hy⟩ := exists_v_eq_one_tau Λ'.totRam Λ'.isUnramified_U Λ'.finrank_F g 1 one_pos hke
  have hySig : v p y = 1 := (v_eq_one_of_v_algebraMap_eq_one (T := Λ'.F) hy).1
  have hy0' : y ≠ 0 := by rintro rfl; simp [v, wval] at hySig
  have hy0 : Algebra.norm K y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy0'
  have hρy : Λ'.rho (Units.mk0 _ hy0) = Λ'.tauL g 1 :=
    rhoF_norm_tau Λ'.totRam Λ'.isUnramified_U Λ'.finrank_F g 1 one_pos hke Λ'.gen Λ'.gen_spec
      Λ'.dvd_U y hy hy0
  -- the Frobenius lift acts on `K_t` as the Frobenius
  have hτU : resHom hUD (Λ'.tauL g 1) = frob Λ.isUnramified_U := by
    rw [resHom_eq_iff]
    intro u
    have h1 : Λ'.tauL g 1 (inclusion hUD u) =
        algebraMap Λ'.U Λ'.F ((frob Λ'.isUnramified_U) (inclusion hUU u)) := by
      change stdProd _ _ _ (g, _) (algebraMap Λ'.U Λ'.F (inclusion hUU u)) = _
      rw [stdProd_apply, pow_one, ← stdResU_apply Λ'.isUnramified_U, stdResU_stdFrob,
        g.commutes]
    rw [h1, algebraMap_U]
    exact frob_unramifiedOfDegree_inclusion Λ.pos Λ'.pos hUU u
  have hN := rho_norm_frobLift Λ L hΛ hLt Λ'.F hLF' hUD (Λ'.tauL g 1) hτU hfSig y hySig hy0
  have hker : x * (Units.mk0 _ hy0)⁻¹ ∈ normGroup K L := by
    refine normGroup_le_of_algHom (inclusion hLF') (Λ'.mem_normGroup_of_rho_eq_one _ ?_)
    rw [map_mul, map_inv, hρy, hρ', mul_inv_cancel]
  have h1 := (Λ.rho_res_eq_one_iff L hΛ.pos hΛ.dvd hΛ.le hΛ.le_F _).2 hker
  rw [map_mul, map_mul, map_inv, map_inv, hN, mul_inv_eq_one] at h1
  rw [h1, hρ']

end StdLevel

section CycRec

variable (p) in
/-- An embedding datum for a cyclic `L`: `L ⊆ M ⊔ K_s` with `M` cyclic totally ramified Galois
and `[L : K] ∣ s`. -/
structure CycEmb (L : IntermediateField K Ω) where
  /-- The totally ramified field. -/
  M : IntermediateField K Ω
  /-- The unramified degree. -/
  s : ℕ
  finiteDimensional : FiniteDimensional K M
  isGalois : IsGalois K M
  isCyclic : IsCyclic (M ≃ₐ[K] M)
  totRam : e p K M = Module.finrank K M
  pos : 0 < s
  dvd : Module.finrank K L ∣ s
  le : L ≤ M ⊔ unramifiedOfDegree p K Ω s

attribute [instance] CycEmb.finiteDimensional CycEmb.isGalois CycEmb.isCyclic

variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
  [IsCyclic (L ≃ₐ[K] L)]

theorem nonempty_cycEmb : Nonempty (CycEmb p L) := by
  obtain ⟨M, _, _, _, s, h1, h2, h3, h4⟩ := exists_totRam_le_sup (p := p) L
  exact ⟨⟨M, s, inferInstance, inferInstance, inferInstance, h1, h2, h3, h4⟩⟩

variable (p) in
/-- A chosen embedding datum. -/
noncomputable def cycEmb : CycEmb p L := Classical.choice (nonempty_cycEmb L)

/-- The standard level `(M, [M : K] s s! c)` attached to an embedding datum. -/
noncomputable def CycEmb.level {L : IntermediateField K Ω} (E : CycEmb p L) (c : ℕ) (hc : 0 < c) :
    StdLevel p K Ω where
  M := E.M
  t := Module.finrank K E.M * (E.s * (E.s.factorial * c))
  finiteDimensional := inferInstance
  isGalois := inferInstance
  isCyclic := inferInstance
  totRam := E.totRam
  dvd := dvd_mul_right _ _
  pos := Nat.mul_pos Module.finrank_pos (Nat.mul_pos E.pos (Nat.mul_pos E.s.factorial_pos hc))

theorem CycEmb.level_adapted {L : IntermediateField K Ω} (E : CycEmb p L) (c : ℕ) (hc : 0 < c) :
    (E.level c hc).Adapted L E.s where
  pos := E.pos
  dvd k hk hks := by
    change Module.finrank K E.M * k ∣ Module.finrank K E.M * (E.s * (E.s.factorial * c))
    refine Nat.mul_dvd_mul_left _ ((Nat.dvd_factorial hk hks).trans ?_)
    exact (dvd_mul_right _ c).trans (dvd_mul_left _ _)
  le := E.le

theorem CycEmb.dvd_level_t {L : IntermediateField K Ω} (E : CycEmb p L) (c : ℕ) (hc : 0 < c) :
    Module.finrank K L * c ∣ (E.level c hc).t := by
  change _ ∣ Module.finrank K E.M * (E.s * (E.s.factorial * c))
  exact (Nat.mul_dvd_mul E.dvd (dvd_mul_left c E.s.factorial)).trans (dvd_mul_left _ _)

theorem CycEmb.level_t_dvd {L : IntermediateField K Ω} (E : CycEmb p L) {c c' : ℕ} (hc : 0 < c)
    (hc' : 0 < c') (h : c ∣ c') : (E.level c hc).t ∣ (E.level c' hc').t := by
  change Module.finrank K E.M * (E.s * (E.s.factorial * c)) ∣
    Module.finrank K E.M * (E.s * (E.s.factorial * c'))
  exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ h))

variable (p) in
/-- **The reciprocity map of a cyclic extension** `L ⊆ Ω`: `Kˣ → Gal(L/K)`. -/
noncomputable def cycRec : Kˣ →* (L ≃ₐ[K] L) :=
  (resHom ((cycEmb p L).level_adapted 1 one_pos).le_F).comp ((cycEmb p L).level 1 one_pos).rho

/-- `cycRec` is computed by any adapted level `Λ` with `[L : K] ∣ t`. -/
theorem cycRec_eq_of_adapted (Λ : StdLevel p K Ω) {N : ℕ} (hΛ : Λ.Adapted L N)
    (hLt : Module.finrank K L ∣ Λ.t) (x : Kˣ) :
    cycRec p L x = resHom hΛ.le_F (Λ.rho x) := by
  set E := cycEmb p L
  have ht0 : 0 < Λ.t := Λ.pos
  set Λ₃ := E.level Λ.t ht0
  have hL3 : L ≤ Λ₃.F := (E.level_adapted Λ.t ht0).le_F
  have h1 := StdLevel.rho_res_eq_of_le (E.level 1 one_pos) Λ₃ L (E.level_adapted 1 one_pos)
    (by simpa using E.dvd_level_t 1 one_pos) hL3 (E.level_t_dvd one_pos ht0 (one_dvd _)) x
  have h2 := StdLevel.rho_res_eq_of_le Λ Λ₃ L hΛ hLt hL3
    ((dvd_mul_left _ _).trans (E.dvd_level_t Λ.t ht0)) x
  exact h1.trans h2.symm

/-- The kernel of `cycRec L` is the norm group `N_{L/K} Lˣ`. -/
theorem cycRec_eq_one_iff (x : Kˣ) : cycRec p L x = 1 ↔ x ∈ normGroup K L :=
  StdLevel.rho_res_eq_one_iff _ L (cycEmb p L).pos ((cycEmb p L).level_adapted 1 one_pos).dvd
    (cycEmb p L).le _ x

theorem ker_cycRec : (cycRec p L).ker = normGroup K L := by
  ext x; exact cycRec_eq_one_iff L x

theorem cycRec_surjective : Function.Surjective (cycRec p L) :=
  (resHom_surjective _).comp (StdLevel.rho_surjective _)

theorem resHom_frobT {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : unramifiedOfDegree p K Ω m ≤ unramifiedOfDegree p K Ω n) :
    resHom h (frobT p K Ω n) = frobT p K Ω m := by
  rw [resHom_eq_iff]
  intro x
  exact frob_unramifiedOfDegree_inclusion hm hn h x

variable (p) in
/-- The unramified degree of the chosen level of a cyclic `L`. -/
noncomputable def cycDeg : ℕ := ((cycEmb p L).level 1 one_pos).t

theorem cycDeg_pos : 0 < cycDeg p L := StdLevel.pos _

/-- **Neukirch's formula for `cycRec`**: let `D ⊇ L ⊔ K_s` be finite Galois with
`cycDeg L ∣ s`, and `τ ∈ Gal(D/K)` acting on `K_s` as the Frobenius, whose fixed field `Σ` has
`f(Σ/K) = 1`. Then `cycRec L (N_{Σ/K} π) = τ|_L` for every uniformiser `π` of `Σ`. -/
theorem cycRec_norm_frobLift {s : ℕ} (hs0 : 0 < s) (hs : cycDeg p L ∣ s)
    (D : IntermediateField K Ω) [FiniteDimensional K D] [IsGalois K D] (hLD : L ≤ D)
    (hsD : unramifiedOfDegree p K Ω s ≤ D) (τ : D ≃ₐ[K] D) (hτ : resHom hsD τ = frobT p K Ω s)
    (hf : f p K (fixedField (Subgroup.zpowers τ)) = 1)
    (π : fixedField (Subgroup.zpowers τ)) (hπ : v p π = 1) (hπ0 : Algebra.norm K π ≠ 0) :
    cycRec p L (Units.mk0 _ hπ0) = resHom hLD τ := by
  set Λ := (cycEmb p L).level 1 one_pos
  have hUs : Λ.U ≤ unramifiedOfDegree p K Ω s := unramifiedOfDegree_le_of_dvd hs0.ne' hs
  have hτU : resHom (hUs.trans hsD) τ = frob Λ.isUnramified_U := by
    rw [← resHom_trans hUs hsD, hτ]
    exact resHom_frobT Λ.pos hs0 hUs
  exact StdLevel.rho_norm_frobLift Λ L ((cycEmb p L).level_adapted 1 one_pos)
    (by simpa using (cycEmb p L).dvd_level_t 1 one_pos) D hLD (hUs.trans hsD) τ hτU hf π hπ hπ0

end CycRec

end PadicField

end
