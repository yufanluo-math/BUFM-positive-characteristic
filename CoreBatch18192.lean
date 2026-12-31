import CoreBatch10080
import LCPadicFieldGalois
import CoreBatch18149
import CoreBatch10466
import CoreBatch18153


-- LCPadicFieldUnramifiedExistence
section

/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file PadicField/UnramifiedExistence.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# Existence and uniqueness of unramified extensions

Let `K` be a field finite over `ℚ_[p]` and `Ω` an algebraically closed extension of `K`
(compatible with the `ℚ_[p]`-structures). Finite intermediate fields `K ⊆ E ⊆ Ω` are again finite
over `ℚ_[p]` (`PadicField.intermediateField_finiteDimensional_of_finiteDimensional`).

## Main definitions

* `PadicField.unramifiedOfDegree p K Ω n`: the subfield `K_n` of `Ω` generated over `K` by the
  roots of `X ^ (q ^ n) - X`, where `q = #𝓴 K`.

## Main results

* `PadicField.exists_isUnramified`: for each `n ≥ 1` there is an unramified extension of `K` of
  degree `n` inside `Ω`.
* `PadicField.finrank_unramifiedOfDegree`, `PadicField.isUnramified_unramifiedOfDegree`:
  `K_n / K` is unramified of degree `n`.
* `PadicField.eq_unramifiedOfDegree`: every finite unramified `E ⊆ Ω` equals `K_{[E : K]}`; in
  particular unramified intermediate fields of the same degree coincide
  (`PadicField.IsUnramified.eq_of_finrank_eq`).
* `PadicField.unramifiedOfDegree_le_iff`: `K_m ≤ K_n ↔ m ∣ n` (for `m, n ≥ 1`).
* `PadicField.IsUnramified.of_le`, `PadicField.IsUnramified.sup`: subextensions and composita of
  unramified extensions are unramified.
* `PadicField.unramifiedOfDegree_le_of_f_eq`: if `f(L/K) = n` then `K_n ≤ L`; conversely every
  unramified `E ≤ L` satisfies `E ≤ K_{f(L/K)}` (`PadicField.IsUnramified.le_unramifiedOfDegree_f`),
  so `K_{f(L/K)}` is the maximal unramified subextension of `L / K`.
-/

open Polynomial IsLocalRing

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]

section Card

variable {K L : Type*} [Field K] [Field L] [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
  [Algebra K L] [IsScalarTower ℚ_[p] K L] [FiniteDimensional ℚ_[p] K]
  [FiniteDimensional ℚ_[p] L]

/-- `q_L = q_K ^ f(L/K)`. -/
theorem q_eq_pow_f : q p L = q p K ^ f p K L := by
  haveI := finiteDimensional_tower (p := p) K L
  exact Module.natCard_eq_pow_finrank

end Card

section Polynomial

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

theorem mem_rootSet_X_pow_sub_X {N : ℕ} (hN : 1 < N) {x : Ω} :
    x ∈ (X ^ N - X : K[X]).rootSet Ω ↔ x ^ N = x := by
  rw [mem_rootSet, _root_.map_sub, aeval_X_pow, aeval_X, sub_eq_zero]
  exact and_iff_right (FiniteField.X_pow_card_sub_X_ne_zero K hN)

theorem ncard_rootSet_X_pow_sub_X_le {N : ℕ} (hN : 1 < N) :
    ((X ^ N - X : K[X]).rootSet Ω).ncard ≤ N := by
  classical
  rw [rootSet_def, Set.ncard_coe_Finset]
  refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · simpa using hN

end Polynomial

variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω]

/-- A finite intermediate field of `Ω / K` is finite over `ℚ_[p]`. -/
instance intermediateField_finiteDimensional_of_finiteDimensional (E : IntermediateField K Ω)
    [FiniteDimensional K E] : FiniteDimensional ℚ_[p] E :=
  Module.Finite.trans K E

/-- There is a monic polynomial over `𝒪 p K` of degree `n` whose reduction is irreducible. -/
theorem exists_monic_irreducible_residue (n : ℕ) (hn : 0 < n) :
    ∃ G : (𝒪 p K)[X], G.Monic ∧ G.natDegree = n ∧
      Irreducible (G.map (algebraMap (𝒪 p K) (𝓴 p K))) := by
  obtain ⟨r, hr⟩ := CharP.exists (𝓴 p K)
  haveI := Fact.mk (CharP.char_is_prime (𝓴 p K) r)
  haveI : NeZero n := ⟨hn.ne'⟩
  let F := (fieldPoly (𝓴 p K) n).SplittingField
  haveI : Finite F := Module.finite_of_finite (𝓴 p K)
  haveI : FiniteDimensional (𝓴 p K) F := by unfold F; infer_instance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (𝓴 p K) F
  have hdeg := (Field.primitive_element_iff_minpoly_natDegree_eq (𝓴 p K) α).1 hα
  have hdim : Module.finrank (𝓴 p K) F = n := extension_rank _ _ hn
  rw [hdim] at hdeg
  have hint : IsIntegral (𝓴 p K) α := .of_finite _ _
  have hlift : minpoly (𝓴 p K) α ∈ lifts (algebraMap (𝒪 p K) (𝓴 p K)) :=
    lifts_iff_coeff_lifts _ |>.2 fun _ ↦ residue_surjective _
  obtain ⟨G, hG, hGdeg, hGm⟩ := lifts_and_natDegree_eq_and_monic hlift (minpoly.monic hint)
  exact ⟨G, hGm, hGdeg.trans hdeg, hG ▸ minpoly.irreducible hint⟩

/-- Existence of unramified extensions of every degree `n ≥ 1` inside an algebraically closed
field. -/
theorem exists_isUnramified [IsAlgClosed Ω] (n : ℕ) (hn : 0 < n) :
    ∃ E : IntermediateField K Ω, ∃ _ : FiniteDimensional K E,
      Module.finrank K E = n ∧ IsUnramified p K E := by
  obtain ⟨G, hGm, hGdeg, hGirr⟩ := exists_monic_irreducible_residue (p := p) (K := K) n hn
  set G' := G.map (algebraMap (𝒪 p K) K)
  have hG'm : G'.Monic := hGm.map _
  have hG'deg : G'.natDegree = n := by rw [hGm.natDegree_map, hGdeg]
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero Ω G'
    (by rw [degree_eq_natDegree hG'm.ne_zero, hG'deg]; exact_mod_cast hn.ne')
  have hint : IsIntegral K β := ⟨G', hG'm, by rwa [← aeval_def]⟩
  set E := IntermediateField.adjoin K {β}
  haveI : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hint
  have hle : Module.finrank K E ≤ n := by
    rw [IntermediateField.adjoin.finrank hint, ← hG'deg]
    exact natDegree_le_natDegree (minpoly.min K β hG'm hβ)
  set γ := IntermediateField.AdjoinSimple.gen K β
  have hγ : aeval γ G = 0 := by
    rw [← aeval_map_algebraMap K γ G]
    apply (algebraMap E Ω).injective
    rw [map_zero, ← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen, hβ]
  have hγint : IsIntegral (𝒪 p K) γ := ⟨G, hGm, by rwa [← aeval_def]⟩
  obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝒪 p E)).1 hγint
  have hy0 : aeval y G = 0 := by
    apply Integers.coe_injective (p := p)
    rw [map_zero, ← aeval_algebraMap_apply, hy, hγ]
  set b := residue (𝒪 p E) y
  have hb : aeval b (G.map (algebraMap (𝒪 p K) (𝓴 p K))) = 0 := by
    rw [aeval_map_algebraMap]
    have : b = IsScalarTower.toAlgHom (𝒪 p K) (𝒪 p E) (𝓴 p E) y := rfl
    rw [this, aeval_algHom_apply, hy0, map_zero]
  have hmin := minpoly.eq_of_irreducible_of_monic hGirr hb (hGm.map _)
  have hf : n ≤ f p K E := by
    rw [f, ← hGdeg, ← hGm.natDegree_map (algebraMap (𝒪 p K) (𝓴 p K)), hmin]
    exact minpoly.natDegree_le b
  have hef := e_mul_f (p := p) (K := K) (L := E)
  have he := e_pos (p := p) (K := K) (L := E)
  refine ⟨E, inferInstance, ?_, ?_⟩
  · nlinarith
  · unfold IsUnramified; nlinarith

/-! ### The unramified extension of degree `n` -/

variable (p K Ω) in
/-- The unramified extension `K_n` of degree `n` of `K` inside `Ω`: the subfield generated by the
roots of `X ^ (q ^ n) - X`. (For `n = 0` this is `⊥`.) -/
irreducible_def unramifiedOfDegree (n : ℕ) : IntermediateField K Ω :=
  IntermediateField.adjoin K ((X ^ q p K ^ n - X : K[X]).rootSet Ω)

theorem one_lt_q_pow {n : ℕ} (hn : 0 < n) : 1 < q p K ^ n :=
  Nat.one_lt_pow hn.ne' (one_lt_q p K)

omit [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω] in
theorem mem_unramifiedOfDegree_of_pow_eq {n : ℕ} (hn : 0 < n) {x : Ω} (hx : x ^ q p K ^ n = x) :
    x ∈ unramifiedOfDegree p K Ω n := by
  rw [unramifiedOfDegree_def]
  exact IntermediateField.subset_adjoin _ _ ((mem_rootSet_X_pow_sub_X (one_lt_q_pow hn)).2 hx)

omit [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω] in
variable (p K Ω) in
theorem unramifiedOfDegree_zero : unramifiedOfDegree p K Ω 0 = ⊥ := by
  rw [unramifiedOfDegree_def, pow_zero, pow_one, sub_self, rootSet_zero,
    IntermediateField.adjoin_empty]

/-- Every finite unramified intermediate field `E` equals `K_{[E : K]}`. -/
theorem eq_unramifiedOfDegree (E : IntermediateField K Ω) [FiniteDimensional K E]
    (h : IsUnramified p K E) : E = unramifiedOfDegree p K Ω (Module.finrank K E) := by
  have hs := isSplittingField_of_isUnramified h
  rw [q_eq_pow_f (K := K), h.f_eq] at hs
  rw [unramifiedOfDegree_def]
  exact (IntermediateField.isSplittingField_iff.1 hs).2

theorem isUnramified_bot : IsUnramified p K (⊥ : IntermediateField K Ω) := by
  have h := e_mul_f (p := p) (K := K) (L := (⊥ : IntermediateField K Ω))
  rw [IntermediateField.finrank_bot] at h
  exact Nat.eq_one_of_mul_eq_one_right h

theorem IsUnramified.of_eq {E F : IntermediateField K Ω} [FiniteDimensional K E]
    [FiniteDimensional K F] (hE : IsUnramified p K E) (h : E = F) : IsUnramified p K F := by
  subst h; exact hE

variable [IsAlgClosed Ω]

omit [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω] in
variable (p K Ω) in
theorem isSplittingField_unramifiedOfDegree (n : ℕ) :
    IsSplittingField K (unramifiedOfDegree p K Ω n) (X ^ q p K ^ n - X) := by
  rw [unramifiedOfDegree_def]
  exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits_codomain _)

instance unramifiedOfDegree_finiteDimensional (n : ℕ) :
    FiniteDimensional K (unramifiedOfDegree p K Ω n) := by
  haveI := isSplittingField_unramifiedOfDegree p K Ω n
  exact IsSplittingField.finiteDimensional _ (X ^ q p K ^ n - X)

instance unramifiedOfDegree_normal (n : ℕ) : Normal K (unramifiedOfDegree p K Ω n) := by
  haveI := isSplittingField_unramifiedOfDegree p K Ω n
  exact Normal.of_isSplittingField (X ^ q p K ^ n - X)

variable (p K Ω) in
theorem finrank_unramifiedOfDegree {n : ℕ} (hn : 0 < n) :
    Module.finrank K (unramifiedOfDegree p K Ω n) = n := by
  obtain ⟨E, _, hE, hEu⟩ := exists_isUnramified (p := p) (K := K) (Ω := Ω) n hn
  have := eq_unramifiedOfDegree E hEu
  rw [hE] at this
  subst this
  exact hE

variable (p K Ω) in
theorem isUnramified_unramifiedOfDegree (n : ℕ) :
    IsUnramified p K (unramifiedOfDegree p K Ω n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isUnramified_bot.of_eq (unramifiedOfDegree_zero p K Ω).symm
  obtain ⟨E, _, hE, hEu⟩ := exists_isUnramified (p := p) (K := K) (Ω := Ω) n hn
  have := eq_unramifiedOfDegree E hEu
  rw [hE] at this
  exact hEu.of_eq this

omit [IsAlgClosed Ω] in
/-- Uniqueness: an unramified intermediate field of degree `n` is `K_n`. -/
theorem IsUnramified.eq_unramifiedOfDegree {E : IntermediateField K Ω} [FiniteDimensional K E]
    (h : IsUnramified p K E) {n : ℕ} (hn : Module.finrank K E = n) :
    E = unramifiedOfDegree p K Ω n :=
  hn ▸ PadicField.eq_unramifiedOfDegree E h

omit [IsAlgClosed Ω] in
/-- Two unramified intermediate fields of the same degree coincide. -/
theorem IsUnramified.eq_of_finrank_eq {E F : IntermediateField K Ω} [FiniteDimensional K E]
    [FiniteDimensional K F] (hE : IsUnramified p K E) (hF : IsUnramified p K F)
    (h : Module.finrank K E = Module.finrank K F) : E = F :=
  (hE.eq_unramifiedOfDegree h).trans (hF.eq_unramifiedOfDegree rfl).symm

theorem pow_pow_mul_eq_self {M : Type*} [Monoid M] {x : M} {N m : ℕ} (hx : x ^ N ^ m = x)
    (k : ℕ) : x ^ N ^ (m * k) = x := by
  rw [pow_mul]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, hx]

omit [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω] [IsAlgClosed Ω] in
theorem unramifiedOfDegree_le_of_dvd {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) :
    unramifiedOfDegree p K Ω m ≤ unramifiedOfDegree p K Ω n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [unramifiedOfDegree_zero]; exact bot_le
  rw [unramifiedOfDegree_def p K Ω m]
  refine IntermediateField.adjoin_le_iff.2 fun x hx ↦ ?_
  rw [SetLike.mem_coe]
  rw [mem_rootSet_X_pow_sub_X (one_lt_q_pow hm)] at hx
  obtain ⟨k, rfl⟩ := h
  exact mem_unramifiedOfDegree_of_pow_eq (Nat.pos_of_ne_zero hn) (pow_pow_mul_eq_self hx k)

theorem unramifiedOfDegree_le_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    unramifiedOfDegree p K Ω m ≤ unramifiedOfDegree p K Ω n ↔ m ∣ n := by
  refine ⟨fun h ↦ ?_, unramifiedOfDegree_le_of_dvd hn.ne'⟩
  have := rank_dvd h
  rwa [finrank_unramifiedOfDegree p K Ω hm, finrank_unramifiedOfDegree p K Ω hn] at this

omit [IsAlgClosed Ω] in
/-- An intermediate field of an unramified extension is unramified. -/
theorem IsUnramified.of_le {E F : IntermediateField K Ω} [FiniteDimensional K E]
    [FiniteDimensional K F] (hF : IsUnramified p K F) (h : E ≤ F) : IsUnramified p K E := by
  letI : Algebra E F := (IntermediateField.inclusion h).toAlgebra
  haveI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower ℚ_[p] E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := e_mul_e (p := p) (K := K) (E := E) (L := F)
  unfold IsUnramified at hF ⊢
  rw [hF] at this
  exact Nat.eq_one_of_mul_eq_one_right this

omit [IsAlgClosed Ω] in
/-- Every unramified intermediate field is contained in `K_n` for any multiple `n` of its degree.
-/
theorem IsUnramified.le_unramifiedOfDegree {E : IntermediateField K Ω} [FiniteDimensional K E]
    (h : IsUnramified p K E) {n : ℕ} (hn : n ≠ 0) (hdvd : Module.finrank K E ∣ n) :
    E ≤ unramifiedOfDegree p K Ω n :=
  (PadicField.eq_unramifiedOfDegree E h).le.trans (unramifiedOfDegree_le_of_dvd hn hdvd)

/-- The compositum of two unramified extensions is unramified. -/
theorem IsUnramified.sup {E F : IntermediateField K Ω} [FiniteDimensional K E]
    [FiniteDimensional K F] (hE : IsUnramified p K E) (hF : IsUnramified p K F) :
    IsUnramified p K (E ⊔ F : IntermediateField K Ω) := by
  have h0 : Module.finrank K E * Module.finrank K F ≠ 0 :=
    mul_ne_zero Module.finrank_pos.ne' Module.finrank_pos.ne'
  refine (isUnramified_unramifiedOfDegree p K Ω
    (Module.finrank K E * Module.finrank K F)).of_le (sup_le ?_ ?_)
  · exact hE.le_unramifiedOfDegree h0 (dvd_mul_right _ _)
  · exact hF.le_unramifiedOfDegree h0 (dvd_mul_left _ _)

omit [IsAlgClosed Ω] in
/-- If the inertia degree of a finite `L / K` inside `Ω` is `n`, then `K_n ≤ L`. -/
theorem unramifiedOfDegree_le_of_f_eq (L : IntermediateField K Ω) [FiniteDimensional K L] {n : ℕ}
    (h : f p K L = n) : unramifiedOfDegree p K Ω n ≤ L := by
  have hn : 0 < n := h ▸ f_pos
  have hq : q p L = q p K ^ n := by rw [q_eq_pow_f (K := K), h]
  set T : Set Ω := (fun x : L ↦ (x : Ω)) '' teichmullerSet p L
  have hT : T ⊆ (X ^ q p K ^ n - X : K[X]).rootSet Ω := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_rootSet_X_pow_sub_X (one_lt_q_pow hn), ← hq]
    exact congrArg (fun y : L ↦ (y : Ω)) (teichmullerSet_pow_q hx)
  have hTcard : T.ncard = q p K ^ n := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, teichmullerSet,
      ncard_range, ← hq, q]
    exact fun a b hab ↦ Teichmuller.teichmuller_injective (Integers.ext hab)
  have heq : T = (X ^ q p K ^ n - X : K[X]).rootSet Ω :=
    Set.eq_of_subset_of_ncard_le hT
      (by rw [hTcard]; exact ncard_rootSet_X_pow_sub_X_le (one_lt_q_pow hn))
      (rootSet_finite _ _)
  rw [unramifiedOfDegree_def]
  refine IntermediateField.adjoin_le_iff.2 (heq ▸ ?_)
  rintro _ ⟨x, -, rfl⟩
  exact x.2

omit [IsAlgClosed Ω] in
/-- The inertia degree is multiplicative along `K ⊆ E ⊆ F` for intermediate fields. -/
theorem f_dvd_f_of_le {E F : IntermediateField K Ω} [FiniteDimensional K E]
    [FiniteDimensional K F] (h : E ≤ F) : f p K E ∣ f p K F := by
  letI : Algebra E F := (IntermediateField.inclusion h).toAlgebra
  haveI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower ℚ_[p] E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ⟨_, (f_mul_f (p := p) (K := K) (E := E) (L := F)).symm⟩

omit [IsAlgClosed Ω] in
/-- `K_{f(L/K)}` is the maximal unramified subextension of a finite `L / K` inside `Ω`. -/
theorem IsUnramified.le_unramifiedOfDegree_f {E L : IntermediateField K Ω} [FiniteDimensional K E]
    [FiniteDimensional K L] (hE : IsUnramified p K E) (h : E ≤ L) :
    E ≤ unramifiedOfDegree p K Ω (f p K L) := by
  refine hE.le_unramifiedOfDegree f_pos.ne' ?_
  rw [← hE.f_eq]
  exact f_dvd_f_of_le h

end PadicField

end


-- LCPadicFieldMaxUnramified
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file PadicField/MaxUnramified.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# The maximal unramified extension and its Frobenius

Let `K` be a field finite over `ℚ_[p]` and `Ω` an algebraically closed extension of `K`.

## Main definitions

* `PadicField.maxUnramified p K Ω`: the maximal unramified extension `K^ur = ⨆ n, K_n` of `K`
  inside `Ω`.
* `PadicField.frobUr p K Ω : Gal(K^ur / K)`: the arithmetic Frobenius of `K^ur`.

## Main results

* `PadicField.frob_unramifiedOfDegree_apply`: the Frobenius of `K_n` acts as `x ↦ x ^ q` on the
  roots of `X ^ (q ^ n) - X`.
* `PadicField.frob_unramifiedOfDegree_inclusion`: compatibility of the Frobenii of `K_m ⊆ K_n`.
* `PadicField.mem_maxUnramified_iff`: `x ∈ K^ur ↔ ∃ n > 0, x ∈ K_n`.
* `PadicField.isGalois_maxUnramified`: `K^ur / K` is Galois.
* `PadicField.IsUnramified.le_maxUnramified`: every finite unramified `E ⊆ Ω` lies in `K^ur`.
* `PadicField.frobUr_apply`: `frobUr` restricts to `frob` on each `K_n`.
* `PadicField.exists_eq_frobUr_pow`: every `σ ∈ Gal(K^ur / K)` agrees on `K_n` with a power of
  `frobUr`; hence `PadicField.dense_zpowers_frobUr`: the powers of `frobUr` are dense for the
  Krull topology.
* `PadicField.gal_maxUnramified_mul_comm`: `Gal(K^ur / K)` is abelian.
* `PadicField.exists_restrict_eq`: restriction `Gal(K^ur / K) → Gal(K_n / K)` is surjective.
-/

open Polynomial IsLocalRing IntermediateField

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω]
  [IsAlgClosed Ω]

section General

variable {L : Type*} [Field L] [Algebra ℚ_[p] L] [Algebra K L] [IsScalarTower ℚ_[p] K L]
  [FiniteDimensional ℚ_[p] L]

omit [IsAlgClosed Ω] in
/-- The Frobenius of an unramified `L / K` acts as `x ↦ x ^ q_K` on roots of `X ^ q_L - X`. -/
theorem frob_apply_of_pow_eq (h : IsUnramified p K L) {x : L} (hx : x ^ q p L = x) :
    frob h x = x ^ q p K := by
  have hnrm : nrm p L x ≤ 1 := by
    have h1 := congrArg (nrm p L) hx
    rw [nrm_pow] at h1
    by_contra! hlt
    have := lt_self_pow₀ hlt (one_lt_q p L)
    linarith
  have hy : Integers.mk x hnrm ^ Teichmuller.Q (𝒪 p L) = Integers.mk x hnrm := by
    ext; simp only [Integers.coe_pow, Integers.coe_mk]; exact hx
  have h1 : (frob h • Integers.mk x hnrm) ^ Teichmuller.Q (𝒪 p L) =
      frob h • Integers.mk x hnrm := by
    rw [← smul_pow', hy]
  have h2 : (Integers.mk x hnrm ^ q p K) ^ Teichmuller.Q (𝒪 p L) =
      Integers.mk x hnrm ^ q p K := by
    rw [← pow_mul, mul_comm, pow_mul, hy]
  have := Teichmuller.eq_of_pow_card_eq_self h1 h2
    (by rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact frob_spec h _)
  exact congrArg (fun z : 𝒪 p L ↦ (z : L)) this

end General

/-- The Frobenius of `K_n` acts as `x ↦ x ^ q` on roots of `X ^ (q ^ n) - X`. -/
theorem frob_unramifiedOfDegree_apply {n : ℕ} (hn : 0 < n) (x : unramifiedOfDegree p K Ω n)
    (hx : (x : Ω) ^ q p K ^ n = x) :
    frob (isUnramified_unramifiedOfDegree p K Ω n) x = x ^ q p K := by
  refine frob_apply_of_pow_eq _ (Subtype.ext ?_)
  rw [q_eq_pow_f (K := K), (isUnramified_unramifiedOfDegree p K Ω n).f_eq,
    finrank_unramifiedOfDegree p K Ω hn, IntermediateField.coe_pow]
  exact hx

/-- Compatibility of the Frobenii: the Frobenius of `K_n` restricts to that of `K_m ⊆ K_n`. -/
theorem frob_unramifiedOfDegree_inclusion {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : unramifiedOfDegree p K Ω m ≤ unramifiedOfDegree p K Ω n)
    (x : unramifiedOfDegree p K Ω m) :
    (frob (isUnramified_unramifiedOfDegree p K Ω n) (inclusion h x) : Ω) =
      frob (isUnramified_unramifiedOfDegree p K Ω m) x := by
  obtain ⟨k, rfl⟩ := (unramifiedOfDegree_le_iff hm hn).1 h
  let φ₁ : unramifiedOfDegree p K Ω m →ₐ[K] Ω := (unramifiedOfDegree p K Ω (m * k)).val.comp
    ((frob (isUnramified_unramifiedOfDegree p K Ω (m * k))).toAlgHom.comp (inclusion h))
  let φ₂ : unramifiedOfDegree p K Ω m →ₐ[K] Ω := (unramifiedOfDegree p K Ω m).val.comp
    (frob (isUnramified_unramifiedOfDegree p K Ω m)).toAlgHom
  have key : ∀ z : unramifiedOfDegree p K Ω m, (z : Ω) ^ q p K ^ m = z →
      (frob (isUnramified_unramifiedOfDegree p K Ω (m * k)) (inclusion h z) : Ω) =
        frob (isUnramified_unramifiedOfDegree p K Ω m) z := by
    intro z hz
    have hz' : ((inclusion h z : unramifiedOfDegree p K Ω (m * k)) : Ω) ^ q p K ^ (m * k) =
        (inclusion h z : unramifiedOfDegree p K Ω (m * k)) := by
      rw [coe_inclusion]; exact pow_pow_mul_eq_self hz k
    rw [frob_unramifiedOfDegree_apply hm _ hz, frob_unramifiedOfDegree_apply hn _ hz',
      IntermediateField.coe_pow, IntermediateField.coe_pow, coe_inclusion]
  have : φ₁ = φ₂ := by
    refine algHom_ext_of_eq_adjoin K (unramifiedOfDegree_def p K Ω m) fun y hy ↦ ?_
    simp only [φ₁, φ₂, AlgHom.comp_apply, coe_val, AlgEquiv.coe_algHom]
    exact key _ ((mem_rootSet_X_pow_sub_X (one_lt_q_pow hm)).1 hy)
  have := DFunLike.congr_fun this x
  simpa only [φ₁, φ₂, AlgHom.comp_apply, coe_val, AlgEquiv.coe_algHom] using this

/-! ### The maximal unramified extension -/

omit [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω] [IsAlgClosed Ω] in
variable (p K Ω) in
/-- The maximal unramified extension `K^ur` of `K` inside `Ω`. -/
noncomputable def maxUnramified : IntermediateField K Ω := ⨆ n, unramifiedOfDegree p K Ω n

omit [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω] [IsAlgClosed Ω] in
variable (p K Ω) in
theorem unramifiedOfDegree_le_maxUnramified (n : ℕ) :
    unramifiedOfDegree p K Ω n ≤ maxUnramified p K Ω :=
  le_iSup (fun n ↦ unramifiedOfDegree p K Ω n) n

omit [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω] [IsAlgClosed Ω] in
variable (p K Ω) in
theorem directed_unramifiedOfDegree_succ :
    Directed (· ≤ ·) fun n : ℕ ↦ unramifiedOfDegree p K Ω (n + 1) := fun i j ↦
  ⟨i * j + i + j, unramifiedOfDegree_le_of_dvd (by omega) ⟨j + 1, by ring⟩,
    unramifiedOfDegree_le_of_dvd (by omega) ⟨i + 1, by ring⟩⟩

omit [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω] [IsAlgClosed Ω] in
variable (p K Ω) in
theorem maxUnramified_eq_iSup_succ :
    maxUnramified p K Ω = ⨆ n : ℕ, unramifiedOfDegree p K Ω (n + 1) := by
  refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun n ↦ le_iSup _ (n + 1))
  rcases n with _ | n
  · rw [unramifiedOfDegree_zero]; exact bot_le
  · exact le_iSup (fun n : ℕ ↦ unramifiedOfDegree p K Ω (n + 1)) n

omit [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω] [IsAlgClosed Ω] in
theorem mem_maxUnramified_iff {x : Ω} :
    x ∈ maxUnramified p K Ω ↔ ∃ n, 0 < n ∧ x ∈ unramifiedOfDegree p K Ω n := by
  rw [maxUnramified_eq_iSup_succ, ← SetLike.mem_coe,
    coe_iSup_of_directed (directed_unramifiedOfDegree_succ p K Ω), Set.mem_iUnion]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, n.succ_pos, hn⟩, fun ⟨n, hn, hx⟩ ↦ ⟨n - 1, ?_⟩⟩
  rwa [Nat.sub_add_cancel hn]

omit [IsAlgClosed Ω] in
/-- Every finite unramified subextension of `Ω / K` is contained in `K^ur`. -/
theorem IsUnramified.le_maxUnramified {E : IntermediateField K Ω} [FiniteDimensional K E]
    (h : IsUnramified p K E) : E ≤ maxUnramified p K Ω :=
  (PadicField.eq_unramifiedOfDegree E h).le.trans (unramifiedOfDegree_le_maxUnramified p K Ω _)

omit [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω] in
instance normal_maxUnramified : Normal K (maxUnramified p K Ω) :=
  IntermediateField.normal_iSup K Ω _

omit [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω] in
/-- `K^ur / K` is Galois. -/
instance isGalois_maxUnramified : IsGalois K (maxUnramified p K Ω) := by
  haveI := charZero p K
  exact ⟨⟩

/-! ### The Frobenius of `K^ur` -/

variable (p K Ω) in
/-- The Frobenius of `K_(n+1)`, viewed as a map into `K^ur` (auxiliary). -/
noncomputable def frobUrAux (n : ℕ) :
    (unramifiedOfDegree p K Ω (n + 1)).toSubalgebra →ₐ[K] maxUnramified p K Ω :=
  (inclusion (unramifiedOfDegree_le_maxUnramified p K Ω (n + 1))).comp
    (frob (isUnramified_unramifiedOfDegree p K Ω (n + 1))).toAlgHom

theorem frobUrAux_apply (n : ℕ) (x : unramifiedOfDegree p K Ω (n + 1)) :
    (frobUrAux p K Ω n x : Ω) = frob (isUnramified_unramifiedOfDegree p K Ω (n + 1)) x := by
  rfl

variable (p K Ω) in
/-- The Frobenius of `K^ur`, as an algebra homomorphism (auxiliary). -/
noncomputable def frobUrHom : maxUnramified p K Ω →ₐ[K] maxUnramified p K Ω :=
  Subalgebra.iSupLift (fun n : ℕ ↦ (unramifiedOfDegree p K Ω (n + 1)).toSubalgebra)
    (fun i j ↦ by
      obtain ⟨k, hi, hj⟩ := directed_unramifiedOfDegree_succ p K Ω i j
      exact ⟨k, hi, hj⟩)
    (frobUrAux p K Ω)
    (fun i j h ↦ by
      ext x
      simp only [AlgHom.comp_apply]
      rw [frobUrAux_apply, frobUrAux_apply]
      exact (frob_unramifiedOfDegree_inclusion i.succ_pos j.succ_pos h x).symm)
    (maxUnramified p K Ω).toSubalgebra
    (by
      rw [maxUnramified_eq_iSup_succ,
        toSubalgebra_iSup_of_directed (directed_unramifiedOfDegree_succ p K Ω)])

variable (p K Ω) in
/-- The arithmetic Frobenius `Frob ∈ Gal(K^ur / K)`. -/
noncomputable def frobUr : maxUnramified p K Ω ≃ₐ[K] maxUnramified p K Ω :=
  AlgEquiv.ofBijective (frobUrHom p K Ω) (Algebra.IsAlgebraic.algHom_bijective _)

/-- `frobUr` restricts to the Frobenius of `K_n` on `K_n`. -/
theorem frobUr_apply {n : ℕ} (hn : 0 < n) {x : Ω} (hx : x ∈ unramifiedOfDegree p K Ω n) :
    (frobUr p K Ω ⟨x, unramifiedOfDegree_le_maxUnramified p K Ω n hx⟩ : Ω) =
      frob (isUnramified_unramifiedOfDegree p K Ω n) ⟨x, hx⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [frobUr, AlgEquiv.ofBijective_apply, frobUrHom]
  exact (congrArg Subtype.val (Subalgebra.iSupLift_mk
    (K := fun n : ℕ ↦ (unramifiedOfDegree p K Ω (n + 1)).toSubalgebra) (f := frobUrAux p K Ω)
    (T := (maxUnramified p K Ω).toSubalgebra) (i := m)
    (x := (⟨x, hx⟩ : (unramifiedOfDegree p K Ω (m + 1)).toSubalgebra))
    (hx := unramifiedOfDegree_le_maxUnramified p K Ω _ hx))).trans
    (frobUrAux_apply m ⟨x, hx⟩)

/-- `frobUr ^ k` restricts to `frob ^ k` on `K_n`. -/
theorem frobUr_pow_apply {n : ℕ} (hn : 0 < n) (k : ℕ) (x : maxUnramified p K Ω)
    (hx : (x : Ω) ∈ unramifiedOfDegree p K Ω n) :
    ((frobUr p K Ω ^ k) x : Ω) =
      ((frob (isUnramified_unramifiedOfDegree p K Ω n) ^ k) ⟨x, hx⟩ : Ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    set w := (frob (isUnramified_unramifiedOfDegree p K Ω n) ^ k) ⟨x, hx⟩
    have hy : (frobUr p K Ω ^ k) x = ⟨w, unramifiedOfDegree_le_maxUnramified p K Ω n w.2⟩ :=
      Subtype.ext ih
    rw [pow_succ', AlgEquiv.mul_apply, hy, frobUr_apply hn, pow_succ', AlgEquiv.mul_apply]

/-- `frobUr ^ k` maps `K_n` into itself. -/
theorem frobUr_pow_mem {n : ℕ} (hn : 0 < n) (k : ℕ) {x : maxUnramified p K Ω}
    (hx : (x : Ω) ∈ unramifiedOfDegree p K Ω n) :
    ((frobUr p K Ω ^ k) x : Ω) ∈ unramifiedOfDegree p K Ω n := by
  rw [frobUr_pow_apply hn k x hx]
  exact Subtype.prop _

/-- Every element of `Gal(K^ur / K)` agrees on `K_n` with a power of `frobUr`. -/
theorem exists_eq_frobUr_pow (σ : maxUnramified p K Ω ≃ₐ[K] maxUnramified p K Ω) {n : ℕ}
    (hn : 0 < n) : ∃ k : ℕ, ∀ x : maxUnramified p K Ω,
      (x : Ω) ∈ unramifiedOfDegree p K Ω n → σ x = (frobUr p K Ω ^ k) x := by
  have h := isUnramified_unramifiedOfDegree p K Ω n
  let ρ : unramifiedOfDegree p K Ω n →ₐ[K] Ω := (maxUnramified p K Ω).val.comp
    (σ.toAlgHom.comp (inclusion (unramifiedOfDegree_le_maxUnramified p K Ω n)))
  have hρ : ∀ y, ρ y ∈ (unramifiedOfDegree p K Ω n).toSubalgebra := by
    intro y
    have hint : IsIntegral K (ρ y) := (Algebra.IsIntegral.isIntegral y).map ρ
    refine hint.mem_intermediateField_of_minpoly_splits ?_
    rw [minpoly.algHom_eq ρ ρ.injective y]
    exact Normal.splits inferInstance y
  let τ : unramifiedOfDegree p K Ω n →ₐ[K] unramifiedOfDegree p K Ω n :=
    ρ.codRestrict (unramifiedOfDegree p K Ω n).toSubalgebra hρ
  let τ' := AlgEquiv.ofBijective τ (Algebra.IsAlgebraic.algHom_bijective τ)
  have hmem : τ' ∈ Submonoid.powers (frob h) := by
    rw [mem_powers_iff_mem_zpowers, zpowers_frob]
    exact Subgroup.mem_top _
  obtain ⟨k, hk⟩ := hmem
  have hk' : frob h ^ k = τ' := hk
  refine ⟨k, fun x hx ↦ Subtype.ext ?_⟩
  rw [frobUr_pow_apply hn k x hx, hk']
  rfl

omit [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω] in
/-- A finite subextension of `K^ur / K` is contained in some `K_n`. -/
theorem exists_le_unramifiedOfDegree (E : IntermediateField K (maxUnramified p K Ω))
    [FiniteDimensional K E] :
    ∃ n, 0 < n ∧ ∀ x ∈ E, ((x : maxUnramified p K Ω) : Ω) ∈ unramifiedOfDegree p K Ω n := by
  classical
  let b := Module.finBasis K E
  have h : ∀ i, ∃ n, 0 < n ∧
      (((b i : E) : maxUnramified p K Ω) : Ω) ∈ unramifiedOfDegree p K Ω n :=
    fun i ↦ mem_maxUnramified_iff.1 (b i : maxUnramified p K Ω).2
  choose N hN hmem using h
  have hpos : 0 < ∏ i, N i := Finset.prod_pos fun i _ ↦ hN i
  refine ⟨∏ i, N i, hpos, ?_⟩
  let ψ : E →ₗ[K] Ω := (maxUnramified p K Ω).val.toLinearMap.comp E.val.toLinearMap
  have hspan : (⊤ : Submodule K E) ≤
      (unramifiedOfDegree p K Ω (∏ i, N i)).toSubalgebra.toSubmodule.comap ψ := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact unramifiedOfDegree_le_of_dvd hpos.ne' (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      (hmem i)
  intro x hx
  exact hspan (Submodule.mem_top (x := ⟨x, hx⟩))

open scoped Topology in
/-- The powers of `frobUr` are dense in `Gal(K^ur / K)` for the Krull topology. -/
theorem dense_zpowers_frobUr :
    Dense (Subgroup.zpowers (frobUr p K Ω) :
      Set (maxUnramified p K Ω ≃ₐ[K] maxUnramified p K Ω)) := by
  intro σ
  rw [mem_closure_iff_nhds]
  intro t ht
  have h1 : (fun τ ↦ σ * τ) ⁻¹' t ∈ 𝓝 (1 : maxUnramified p K Ω ≃ₐ[K] maxUnramified p K Ω) := by
    have he : Continuous (fun τ => σ * τ) := continuous_const.mul continuous_id
    apply he.continuousAt.preimage_mem_nhds
    simpa using ht
  obtain ⟨E, hE, hEt⟩ := (krullTopology_mem_nhds_one_iff K _ _).1 h1
  obtain ⟨n, hn, hEn⟩ := exists_le_unramifiedOfDegree E
  obtain ⟨k, hk⟩ := exists_eq_frobUr_pow σ hn
  refine ⟨frobUr p K Ω ^ k, ?_, Subgroup.pow_mem _ (Subgroup.mem_zpowers _) k⟩
  have : σ⁻¹ * frobUr p K Ω ^ k ∈ E.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [AlgEquiv.mul_apply, ← hk x (hEn x hx), AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  simpa using hEt this

/-- `Gal(K^ur / K)` is abelian. -/
theorem gal_maxUnramified_mul_comm (σ τ : maxUnramified p K Ω ≃ₐ[K] maxUnramified p K Ω) :
    σ * τ = τ * σ := by
  ext x
  obtain ⟨n, hn, hx⟩ := mem_maxUnramified_iff.1 x.2
  obtain ⟨a, ha⟩ := exists_eq_frobUr_pow σ hn
  obtain ⟨b, hb⟩ := exists_eq_frobUr_pow τ hn
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hb x hx, ha x hx, ha _ (frobUr_pow_mem hn b hx),
    hb _ (frobUr_pow_mem hn a hx), ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← pow_add,
    ← pow_add, add_comm]

/-- Restriction `Gal(K^ur / K) → Gal(K_n / K)` is surjective. -/
theorem exists_restrict_eq {n : ℕ} (hn : 0 < n)
    (τ : unramifiedOfDegree p K Ω n ≃ₐ[K] unramifiedOfDegree p K Ω n) :
    ∃ σ : maxUnramified p K Ω ≃ₐ[K] maxUnramified p K Ω, ∀ (x : maxUnramified p K Ω)
      (hx : (x : Ω) ∈ unramifiedOfDegree p K Ω n), (σ x : Ω) = τ ⟨x, hx⟩ := by
  have hmem : τ ∈ Submonoid.powers (frob (isUnramified_unramifiedOfDegree p K Ω n)) := by
    rw [mem_powers_iff_mem_zpowers, zpowers_frob]
    exact Subgroup.mem_top _
  obtain ⟨k, rfl⟩ := hmem
  exact ⟨frobUr p K Ω ^ k, frobUr_pow_apply hn k⟩

end PadicField

end


-- LCPadicFieldAbsoluteInertia
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file PadicField/AbsoluteInertia.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# The absolute inertia group and the unramified quotient

Let `K` be a field finite over `ℚ_[p]` and `Ω` an algebraic closure of `K` (an algebraically
closed, algebraic extension). We assume `[Algebra.IsAlgebraic ℚ_[p] Ω]`, so that the canonical
absolute value `nrm p Ω` is defined on `Ω`; this is equivalent to `Algebra.IsAlgebraic K Ω`
(`PadicField.isAlgebraic_of_tower`, `PadicField.isAlgebraic_tower_top`). The hypothesis is phrased
over `ℚ_[p]` because an instance deriving it from `Algebra.IsAlgebraic K Ω` could not find `K`.

## Main definitions

* `PadicField.absInertia p K Ω`: the inertia subgroup `I_K` of `Gal(Ω/K)`, consisting of the
  automorphisms acting trivially on residues: `‖σ x - x‖ < 1` whenever `‖x‖ ≤ 1`.
* `PadicField.unramifiedQuotientEquiv`: `Gal(Ω/K) ⧸ I_K ≃* Gal(K^ur/K)`, induced by restriction.
* `PadicField.arithFrob p K Ω`: the arithmetic Frobenius in `Gal(Ω/K) ⧸ I_K`.

## Main results

* `PadicField.absInertia_eq`: `I_K = Gal(Ω/K^ur)`.
* `PadicField.absInertia_normal`: `I_K` is normal.
* `PadicField.arithFrob_spec`, `PadicField.mk_eq_arithFrob_iff`: a lift `σ` of `arithFrob`
  is characterised by `‖σ x - x ^ q‖ < 1` for all `‖x‖ ≤ 1`.

## Implementation notes

The key approximation lemma is `PadicField.exists_teichmuller_approx`: every `x ∈ Ω` with
`‖x‖ ≤ 1` is congruent modulo the maximal ideal to a root `ω` of `X ^ (q ^ n) - X` for some
`n > 0` (the Teichmüller representative of the residue of `x` in `K(x)`), hence to an element of
`K_n ⊆ K^ur`. Conversely, roots of `X ^ (q ^ n) - X` are determined by their residues
(`PadicField.eq_of_pow_eq_self_of_natCast_mem`), so inertia fixes them.
-/

open Polynomial IsLocalRing IntermediateField

namespace PadicField

section LocalRing

/-- In a local ring, two roots of `X ^ N - X` congruent modulo the maximal ideal are equal,
provided `N` lies in the maximal ideal. -/
theorem eq_of_pow_eq_self_of_natCast_mem {R : Type*} [CommRing R] [IsLocalRing R] {N : ℕ}
    (hN : (N : R) ∈ maximalIdeal R) {x y : R} (hx : x ^ N = x) (hy : y ^ N = y)
    (hxy : x - y ∈ maximalIdeal R) : x = y := by
  have hres : residue R x = residue R y := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact hxy
  set s := ∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i)
  have hgeom : s * (x - y) = x ^ N - y ^ N := (Commute.all x y).geom_sum₂_mul N
  rw [hx, hy] at hgeom
  have hs : s ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp only [s, map_sum, map_mul, map_pow, hres]
    rw [Finset.sum_congr rfl fun i hi ↦ by
      rw [← pow_add, Nat.add_sub_cancel' (by simp at hi; omega)]]
    have hN0 : residue R (N : R) = 0 := (residue_eq_zero_iff _).2 hN
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← map_natCast (residue R), hN0,
      zero_mul]
  have hunit : IsUnit (1 - s) := by
    rw [← IsLocalRing.not_mem_maximalIdeal]
    intro h
    exact (maximalIdeal.isMaximal R).ne_top
      ((Ideal.eq_top_iff_one _).2 (by simpa using add_mem h hs))
  have : (1 - s) * (x - y) = 0 := by rw [sub_mul, one_mul, hgeom, sub_self]
  rw [← sub_eq_zero]
  exact (hunit.mul_right_eq_zero).1 this

end LocalRing

variable {p : ℕ} [hp : Fact p.Prime]

section Basic

variable {L : Type*} [Field L] [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L]

/-- An element which is a root of `X ^ N - X` with `N ≥ 2` has norm `≤ 1`. -/
theorem nrm_le_one_of_pow_eq_self {N : ℕ} (hN : 1 < N) {x : L} (hx : x ^ N = x) :
    nrm p L x ≤ 1 := by
  have h1 := congrArg (nrm p L) hx
  rw [nrm_pow] at h1
  by_contra! hlt
  have := lt_self_pow₀ hlt hN
  linarith

/-- `‖a ^ n - b ^ n‖ ≤ ‖a - b‖` for `‖a‖, ‖b‖ ≤ 1`. -/
theorem nrm_pow_sub_pow_le {a b : L} (ha : nrm p L a ≤ 1) (hb : nrm p L b ≤ 1) (n : ℕ) :
    nrm p L (a ^ n - b ^ n) ≤ nrm p L (a - b) := by
  rw [← (Commute.all a b).geom_sum₂_mul n, nrm_mul]
  refine mul_le_of_le_one_left (nrm_nonneg _) (nrm_sum_le _ _ zero_le_one fun i _ ↦ ?_)
  rw [nrm_mul, nrm_pow, nrm_pow]
  exact mul_le_one₀ (pow_le_one₀ (nrm_nonneg _) ha) (pow_nonneg (nrm_nonneg _) _)
    (pow_le_one₀ (nrm_nonneg _) hb)

end Basic

variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω]

variable (p K Ω) in
/-- An algebraic extension of a field finite over `ℚ_[p]` is algebraic over `ℚ_[p]`. -/
theorem isAlgebraic_of_tower [Algebra.IsAlgebraic K Ω] : Algebra.IsAlgebraic ℚ_[p] Ω :=
  Algebra.IsAlgebraic.trans ℚ_[p] K Ω

variable (p K Ω) in
omit [FiniteDimensional ℚ_[p] K] in
/-- An extension algebraic over `ℚ_[p]` is algebraic over `K`. -/
theorem isAlgebraic_tower_top [Algebra.IsAlgebraic ℚ_[p] Ω] : Algebra.IsAlgebraic K Ω :=
  Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K

variable [Algebra.IsAlgebraic ℚ_[p] Ω]

/-- The residue cardinality `q` of `K` has norm `< 1` in `Ω`. -/
theorem nrm_natCast_q_lt_one : nrm p Ω (q p K : Ω) < 1 := by
  have h := Teichmuller.natCast_Q_mem_maximalIdeal (R := 𝒪 p K)
  rw [Integers.mem_maximalIdeal_iff, Integers.coe_eq_algebraMap, map_natCast] at h
  rw [← map_natCast (algebraMap K Ω), nrm_algebraMap_tower]
  exact h

theorem nrm_natCast_q_pow_lt_one {n : ℕ} (hn : 0 < n) : nrm p Ω ((q p K ^ n : ℕ) : Ω) < 1 := by
  rw [Nat.cast_pow, nrm_pow]
  exact pow_lt_one₀ (nrm_nonneg _) nrm_natCast_q_lt_one hn.ne'

variable (p K Ω) in
/-- The (absolute) inertia group `I_K ≤ Gal(Ω/K)`: automorphisms acting trivially on the residues
of integral elements. -/
noncomputable def absInertia : Subgroup (Ω ≃ₐ[K] Ω) where
  carrier := {σ | ∀ x : Ω, nrm p Ω x ≤ 1 → nrm p Ω (σ x - x) < 1}
  one_mem' x _ := by simp
  mul_mem' {σ τ} hσ hτ x hx := by
    have hτx : nrm p Ω (τ x) ≤ 1 := by rwa [nrm_algEquiv_tower]
    have : σ (τ x) - x = (σ (τ x) - τ x) + (τ x - x) := by ring
    rw [AlgEquiv.mul_apply, this]
    exact (nrm_add_le_max _ _).trans_lt (max_lt (hσ _ hτx) (hτ x hx))
  inv_mem' {σ} hσ x hx := by
    have hy : nrm p Ω (σ⁻¹ x) ≤ 1 := by rwa [nrm_algEquiv_tower]
    have : σ⁻¹ x - x = -(σ (σ⁻¹ x) - σ⁻¹ x) := by
      rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]; ring
    rw [this, nrm_neg]
    exact hσ _ hy

omit [FiniteDimensional ℚ_[p] K] in
theorem mem_absInertia_iff (σ : Ω ≃ₐ[K] Ω) :
    σ ∈ absInertia p K Ω ↔ ∀ x : Ω, nrm p Ω x ≤ 1 → nrm p Ω (σ x - x) < 1 := Iff.rfl

/-- The inertia group is normal. -/
instance absInertia_normal : (absInertia p K Ω).Normal where
  conj_mem σ hσ τ x hx := by
    have hy : nrm p Ω (τ⁻¹ x) ≤ 1 := by rwa [nrm_algEquiv_tower]
    have : (τ * σ * τ⁻¹) x - x = τ (σ (τ⁻¹ x) - τ⁻¹ x) := by
      rw [map_sub, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv,
        AlgEquiv.apply_symm_apply]
    rw [this, nrm_algEquiv_tower]
    exact hσ _ hy

/-- Inertia fixes every root of `X ^ (q ^ n) - X`. -/
theorem absInertia_apply_eq_of_pow_eq {σ : Ω ≃ₐ[K] Ω} (hσ : σ ∈ absInertia p K Ω) {n : ℕ}
    (hn : 0 < n) {x : Ω} (hx : x ^ q p K ^ n = x) : σ x = x := by
  have hN : 1 < q p K ^ n := one_lt_q_pow hn
  have hx1 : nrm p Ω x ≤ 1 := nrm_le_one_of_pow_eq_self hN hx
  have hy1 : nrm p Ω (σ x) ≤ 1 := by rwa [nrm_algEquiv_tower]
  have h := eq_of_pow_eq_self_of_natCast_mem (R := 𝒪 p Ω) (N := q p K ^ n)
    (x := Integers.mk (σ x) hy1) (y := Integers.mk x hx1) ?_ ?_ ?_ ?_
  · exact congrArg (fun z : 𝒪 p Ω ↦ (z : Ω)) h
  · rw [Integers.mem_maximalIdeal_iff, Integers.coe_eq_algebraMap, map_natCast]
    exact nrm_natCast_q_pow_lt_one hn
  · ext; simp only [Integers.coe_pow, Integers.coe_mk, ← map_pow, hx]
  · ext; simp only [Integers.coe_pow, Integers.coe_mk, hx]
  · rw [Integers.mem_maximalIdeal_iff, Integers.coe_sub, Integers.coe_mk, Integers.coe_mk]
    exact hσ x hx1

/-- **Teichmüller approximation.** Every `x ∈ Ω` with `‖x‖ ≤ 1` is congruent modulo the maximal
ideal to a root of `X ^ (q ^ n) - X` for some `n > 0`. -/
theorem exists_teichmuller_approx {x : Ω} (hx : nrm p Ω x ≤ 1) :
    ∃ n, 0 < n ∧ ∃ ω : Ω, ω ^ q p K ^ n = ω ∧ nrm p Ω (x - ω) < 1 := by
  haveI := isAlgebraic_tower_top p K Ω
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  set L := K⟮x⟯
  haveI : FiniteDimensional K L := adjoin.finiteDimensional hint
  set x' : L := AdjoinSimple.gen K x
  have hx' : nrm p L x' ≤ 1 := by
    rw [← nrm_algebraMap_tower (L := Ω), AdjoinSimple.algebraMap_gen]; exact hx
  set X := Integers.mk x' hx'
  set ω := Teichmuller.teichmuller (𝒪 p L) (residue _ X)
  refine ⟨f p K L, f_pos, ((ω : 𝒪 p L) : L), ?_, ?_⟩
  · have h := Teichmuller.teichmuller_pow_Q (residue _ X)
    have h' : ((ω : 𝒪 p L) : L) ^ q p L = (ω : L) := by
      rw [← Integers.coe_pow]; exact congrArg _ h
    rw [← q_eq_pow_f (K := K), ← IntermediateField.coe_pow, h']
  · have h : X - ω ∈ maximalIdeal (𝒪 p L) := by
      rw [← residue_eq_zero_iff, map_sub, Teichmuller.residue_teichmuller, sub_self]
    rw [Integers.mem_maximalIdeal_iff, Integers.coe_sub, Integers.coe_mk,
      ← nrm_algebraMap_tower (L := Ω), map_sub, AdjoinSimple.algebraMap_gen] at h
    exact h

/-- Every `x ∈ Ω` with `‖x‖ ≤ 1` is congruent modulo the maximal ideal to an element of
`K^ur` of norm `≤ 1`. -/
theorem exists_maxUnramified_approx {x : Ω} (hx : nrm p Ω x ≤ 1) :
    ∃ y ∈ maxUnramified p K Ω, nrm p Ω y ≤ 1 ∧ nrm p Ω (x - y) < 1 := by
  obtain ⟨n, hn, ω, hω, hxω⟩ := exists_teichmuller_approx (K := K) hx
  exact ⟨ω, unramifiedOfDegree_le_maxUnramified p K Ω n
    (mem_unramifiedOfDegree_of_pow_eq hn hω), nrm_le_one_of_pow_eq_self (one_lt_q_pow hn) hω,
    hxω⟩

/-- **Inertia is the Galois group over `K^ur`.** -/
theorem absInertia_eq : absInertia p K Ω = (maxUnramified p K Ω).fixingSubgroup := by
  refine le_antisymm ?_ fun σ hσ x hx ↦ ?_
  · rw [← IntermediateField.le_iff_le]
    refine iSup_le fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [unramifiedOfDegree_zero]; exact bot_le
    rw [unramifiedOfDegree_def]
    refine adjoin_le_iff.2 fun x hx ↦ ?_
    rw [mem_rootSet_X_pow_sub_X (one_lt_q_pow hn)] at hx
    exact (mem_fixedField_iff _ _).2 fun σ hσ ↦ absInertia_apply_eq_of_pow_eq hσ hn hx
  · obtain ⟨y, hy, -, hxy⟩ := exists_maxUnramified_approx (K := K) hx
    have hσy : σ y = y := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ y hy
    have : σ x - x = σ (x - y) - (x - y) := by rw [map_sub, hσy]; ring
    rw [this]
    refine (nrm_sub_le_max _ _).trans_lt (max_lt ?_ hxy)
    rwa [nrm_algEquiv_tower]

variable [IsAlgClosed Ω]

variable (p K Ω) in
omit [FiniteDimensional ℚ_[p] K] in
include p in
/-- An algebraically closed field algebraic over `ℚ_[p]` is normal over `K`. -/
theorem normal_of_isAlgClosed : Normal K Ω :=
  haveI := isAlgebraic_tower_top p K Ω
  normal_iff.2 fun x ↦ ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits_codomain _⟩

theorem ker_restrictNormalHom_maxUnramified :
    (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) (maxUnramified p K Ω)).ker =
      absInertia p K Ω := by
  rw [restrictNormalHom_ker, absInertia_eq]

variable (p K Ω) in
/-- The unramified quotient: `Gal(Ω/K) ⧸ I_K ≃* Gal(K^ur/K)`, induced by restriction. -/
noncomputable def unramifiedQuotientEquiv :
    (Ω ≃ₐ[K] Ω) ⧸ absInertia p K Ω ≃*
      (maxUnramified p K Ω ≃ₐ[K] maxUnramified p K Ω) :=
  haveI := normal_of_isAlgClosed p K Ω
  (QuotientGroup.quotientMulEquivOfEq ker_restrictNormalHom_maxUnramified.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (AlgEquiv.restrictNormalHom_surjective Ω))

theorem unramifiedQuotientEquiv_mk (σ : Ω ≃ₐ[K] Ω) (x : maxUnramified p K Ω) :
    (unramifiedQuotientEquiv p K Ω (QuotientGroup.mk σ) x : Ω) = σ x :=
  AlgEquiv.restrictNormalHom_apply _ σ x

variable (p K Ω) in
/-- The arithmetic Frobenius modulo inertia: the element of `Gal(Ω/K) ⧸ I_K` corresponding to
`frobUr`. -/
noncomputable def arithFrob : (Ω ≃ₐ[K] Ω) ⧸ absInertia p K Ω :=
  (unramifiedQuotientEquiv p K Ω).symm (frobUr p K Ω)

theorem unramifiedQuotientEquiv_arithFrob :
    unramifiedQuotientEquiv p K Ω (arithFrob p K Ω) = frobUr p K Ω :=
  MulEquiv.apply_symm_apply _ _

/-- A lift of the arithmetic Frobenius acts as `x ↦ x ^ q` on the roots of
`X ^ (q ^ n) - X`. -/
theorem arithFrob_apply_of_pow_eq {σ : Ω ≃ₐ[K] Ω} (hσ : QuotientGroup.mk σ = arithFrob p K Ω)
    {n : ℕ} (hn : 0 < n) {y : Ω} (hy : y ^ q p K ^ n = y) : σ y = y ^ q p K := by
  have hyn := mem_unramifiedOfDegree_of_pow_eq (p := p) (K := K) (Ω := Ω) hn hy
  have h := unramifiedQuotientEquiv_mk σ ⟨y, unramifiedOfDegree_le_maxUnramified p K Ω n hyn⟩
  rw [hσ, unramifiedQuotientEquiv_arithFrob, frobUr_apply hn hyn,
    frob_unramifiedOfDegree_apply hn _ hy] at h
  rw [← h]
  rfl

/-- **Arithmetic Frobenius modulo inertia.** Every lift `σ` of `arithFrob` satisfies
`‖σ x - x ^ q‖ < 1` for all `x ∈ Ω` with `‖x‖ ≤ 1`. -/
theorem arithFrob_spec {σ : Ω ≃ₐ[K] Ω} (hσ : QuotientGroup.mk σ = arithFrob p K Ω) {x : Ω}
    (hx : nrm p Ω x ≤ 1) : nrm p Ω (σ x - x ^ q p K) < 1 := by
  obtain ⟨n, hn, ω, hω, hxω⟩ := exists_teichmuller_approx (K := K) hx
  have hω1 : nrm p Ω ω ≤ 1 := nrm_le_one_of_pow_eq_self (one_lt_q_pow hn) hω
  have hσω := arithFrob_apply_of_pow_eq hσ hn hω
  have : σ x - x ^ q p K = σ (x - ω) - (x ^ q p K - ω ^ q p K) := by
    rw [map_sub, hσω]; ring
  rw [this]
  refine (nrm_sub_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rwa [nrm_algEquiv_tower]
  · exact (nrm_pow_sub_pow_le hx hω1 _).trans_lt hxω

/-- **Uniqueness of the arithmetic Frobenius modulo inertia.** -/
theorem mk_eq_arithFrob_iff (σ : Ω ≃ₐ[K] Ω) :
    QuotientGroup.mk σ = arithFrob p K Ω ↔
      ∀ x : Ω, nrm p Ω x ≤ 1 → nrm p Ω (σ x - x ^ q p K) < 1 := by
  refine ⟨fun hσ x hx ↦ arithFrob_spec hσ hx, fun h ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (arithFrob p K Ω)
  rw [← hτ, eq_comm, QuotientGroup.eq]
  intro x hx
  have hτx := arithFrob_spec hτ hx
  have : (τ⁻¹ * σ) x - x = τ⁻¹ ((σ x - x ^ q p K) - (τ x - x ^ q p K)) := by
    rw [AlgEquiv.mul_apply, map_sub, map_sub, map_sub, AlgEquiv.aut_inv,
      AlgEquiv.symm_apply_apply]
    ring
  rw [this, nrm_algEquiv_tower]
  exact (nrm_sub_le_max _ _).trans_lt (max_lt (h x hx) hτx)

end PadicField

end


-- LCFieldFrobenius
section




/-! # Comparing the Frobenius conditions under a view of the finite extension -/
noncomputable section
namespace BUFM.LocalNorm
open Primes PositiveBG Reduction PositiveBG.PlaceRing.DirectArtin
open AlgebraicUnits PadicField IsLocalRing
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
universe u

variable {K M : Type u} [Field K] [Field M] [Algebra K M]

abbrev rangeEquiv (J : FieldView K M) : M ≃ₐ[K] J.subfield.fieldRange :=
  AlgEquiv.ofInjective J.subfield J.subfield.injective

theorem lift_back (J : FieldView K M)
    (σ : AlgebraicClosure K ≃ₐ[J.subfield.fieldRange] AlgebraicClosure K) :
    ∃ γ : GK M, J.emb γ = σ.restrictScalars K := by
  apply (J.mem_range _).mpr
  intro a
  exact σ.commutes (rangeEquiv J a)

theorem change_automorphism (J : FieldView K M)
    (σ : AlgebraicClosure K ≃ₐ[J.subfield.fieldRange] AlgebraicClosure K)
    (γ : GK M) (hγ : J.emb γ = σ.restrictScalars K) (z : AlgebraicClosure M) :
    J.e.symm (actOn γ z) = σ (J.e.symm z) := by
  have h := J.compat γ (J.e.symm z)
  rw [hγ, J.e.apply_symm_apply] at h
  exact J.e.symm_apply_eq.mpr h.symm

variable {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]
  {S : Type u} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [IsAdicComplete (maximalIdeal S) S] [Algebra K (FractionRing S)]

theorem towerIntegral (E : IntermediateField K (AlgebraicClosure K)) :
    IsScalarTower ℤ_[p] ℚ_[p] E := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  exact congrArg (algebraMap K E) (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] K a)

theorem transfer (J : FieldView K (FractionRing S)) [FiniteDimensional K J.subfield.fieldRange]
    (hi : letI := ((rangeEquiv J).toRingHom.comp (algebraMap S (FractionRing S))).toAlgebra
          IsIntegralClosure S ℤ_[p] J.subfield.fieldRange)
    (σ : AlgebraicClosure K ≃ₐ[J.subfield.fieldRange] AlgebraicClosure K)
    (hσ : QuotientGroup.mk σ = arithFrob p J.subfield.fieldRange (AlgebraicClosure K)) :
    ∃ γ : LocalGroup S, J.emb γ = σ.restrictScalars K ∧
      ResiduePower S γ (Nat.card (ResidueField S)) := by
  obtain ⟨γ, hγ⟩ := lift_back J σ
  letI := ((rangeEquiv J).toRingHom.comp (algebraMap S (FractionRing S))).toAlgebra
  haveI := towerIntegral (p := p) J.subfield.fieldRange
  haveI : IsIntegralClosure S ℤ_[p] J.subfield.fieldRange := hi
  haveI : Algebra.IsAlgebraic ℚ_[p] (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ_[p] K (AlgebraicClosure K)
  refine ⟨γ,hγ,?_⟩
  rw [← q_model p J.subfield.fieldRange S]
  refine residue_of_bound (p := p) J.e.symm.toRingEquiv.toRingHom ?_ ?_
  · intro a
    exact (nrm_algebraMap_tower (p := p) (L := AlgebraicClosure K)
      (algebraMap S J.subfield.fieldRange a)).trans_le
      (integral_bounded p J.subfield.fieldRange S a)
  · intro x hx
    change nrm p _ (J.e.symm (actOn γ x) - J.e.symm x ^ _) < 1
    rw [change_automorphism J σ γ hγ]
    exact arithFrob_spec hσ hx

end BUFM.LocalNorm
end




end


-- LCReciprocitySecondInequality
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file Reciprocity/SecondInequality.lean.
Local changes include the imports, Lean syntax and proofs.
-/



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# The second inequality and unramified norm groups

* `PadicField.index_normGroup_le`: for an abelian extension `L/K` of fields finite over `ℚ_[p]`,
  `[Kˣ : N_{L/K} Lˣ] ≤ [L : K]` (induction along a cyclic tower, using the class field axiom).
* `PadicField.normGroup_of_isUnramified`: for an unramified `L/K` of degree `n`, the norm group
  is `{x | n ∣ v x}`; in particular every unit of `K` is the norm of a unit of `L`
  (`PadicField.exists_norm_eq_of_isUnramified`).
-/

set_option linter.unusedSectionVars false

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]

/-- Index of the image of a subgroup under a homomorphism. -/
theorem index_map_le_mul {G G' : Type*} [Group G] [Group G'] (f : G →* G') (H : Subgroup G)
    (hH : H.index ≠ 0) : (H.map f).index ≤ f.range.index * H.index := by
  have hle : H.map f ≤ f.range := by
    rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩
  rw [← Subgroup.relindex_mul_index hle, mul_comm]
  refine Nat.mul_le_mul_left _ ?_
  rw [MonoidHom.range_eq_map, ← Subgroup.relindex_comap, Subgroup.comap_map_eq,
    Subgroup.relindex_top_right]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hH) (Subgroup.index_dvd_of_le le_sup_left)

/-- Norm groups in a tower. -/
theorem normGroup_tower {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra E L]
    [Algebra K L] [IsScalarTower K E L] [FiniteDimensional K E] [FiniteDimensional E L] :
    normGroup K L = (normGroup E L).map (Units.map (Algebra.norm K : E →* K)) := by
  ext x
  simp only [normGroup, Subgroup.mem_map, MonoidHom.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨Units.map (Algebra.norm E : L →* E) y, ⟨y, rfl⟩, Units.ext ?_⟩
    simp [Algebra.norm_norm]
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, Units.ext (by simp [Algebra.norm_norm])⟩

/-- The image of a finite-index subgroup under a homomorphism with finite-index range has finite
index. -/
theorem index_map_ne_zero {G G' : Type*} [Group G] [Group G'] (f : G →* G') (H : Subgroup G)
    (hH : H.index ≠ 0) (hr : f.range.index ≠ 0) : (H.map f).index ≠ 0 := by
  have hle : H.map f ≤ f.range := by
    rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩
  rw [← Subgroup.relindex_mul_index hle]
  refine mul_ne_zero ?_ hr
  rw [MonoidHom.range_eq_map, ← Subgroup.relindex_comap, Subgroup.comap_map_eq,
    Subgroup.relindex_top_right]
  exact fun h ↦ hH (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_dvd_of_le le_sup_left))

/-- **The second inequality** (with finiteness): for an abelian extension `L/K`,
`0 < [Kˣ : N Lˣ] ≤ [L : K]`. -/
theorem index_normGroup_pos_le {K L : Type*} [Field K] [Field L] [Algebra ℚ_[p] K]
    [Algebra ℚ_[p] L] [Algebra K L] [IsScalarTower ℚ_[p] K L] [FiniteDimensional ℚ_[p] K]
    [FiniteDimensional ℚ_[p] L] [IsAbelianGalois K L] :
    0 < (normGroup K L).index ∧ (normGroup K L).index ≤ Module.finrank K L := by
  haveI := finiteDimensional_tower (p := p) K L
  -- strong induction on the degree
  induction h : Module.finrank K L using Nat.strong_induction_on generalizing L with
  | _ n ih =>
  by_cases hbot : ∀ g : L ≃ₐ[K] L, g = 1
  · -- trivial Galois group: `L = K`
    have hn : Module.finrank K L = 1 := by
      rw [← card_aut_nat, Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b ↦ (hbot a).trans (hbot b).symm⟩, ⟨1⟩⟩
    rw [← h, hn]
    -- every element of `K` is a norm
    have h1 : (normGroup K L).index = 1 := by
      refine Subgroup.index_eq_one.2 (eq_top_iff.2 fun x _ ↦ ?_)
      have hrank := hn
      obtain ⟨y, hy⟩ : ∃ y : Lˣ, Algebra.norm K (y : L) = x := by
        refine ⟨Units.map (algebraMap K L : K →* L) x, ?_⟩
        simp [Algebra.norm_algebraMap, hrank]
      exact ⟨y, Units.ext hy⟩
    rw [h1]
    exact ⟨one_pos, le_rfl⟩
  · obtain ⟨g, hg⟩ := not_forall.1 hbot
    set H := Subgroup.zpowers g
    set E := IntermediateField.fixedField H
    have hHE : E.fixingSubgroup = H := IntermediateField.fixingSubgroup_fixedField H
    -- `L/E` is cyclic
    haveI : IsCyclic (L ≃ₐ[E] L) := by
      haveI : IsCyclic H := H.isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, rfl⟩
      rw [← hHE] at this
      exact isCyclic_of_surjective (IntermediateField.fixingSubgroupEquiv E).toMonoidHom
        (IntermediateField.fixingSubgroupEquiv E).surjective
    haveI : IsGalois E L := inferInstance
    have hEL : 1 < Module.finrank E L := by
      rw [← card_aut_nat]
      rw [← Nat.card_congr (IntermediateField.fixingSubgroupEquiv E).toEquiv, hHE]
      exact (Subgroup.one_lt_card_iff_ne_bot _).2 fun h' ↦ hg (by
        have : g ∈ H := Subgroup.mem_zpowers g
        rw [h'] at this; exact this)
    have hEK : Module.finrank K E < n := by
      rw [← h, ← Module.finrank_mul_finrank K E L]
      exact lt_mul_of_one_lt_right Module.finrank_pos hEL
    have ihE := ih _ hEK (L := E) inferInstance rfl
    have hcyc := index_normGroup_of_isCyclic (p := p) (K := E) (L := L)
    rw [normGroup_tower (E := E)]
    refine ⟨Nat.pos_of_ne_zero (index_map_ne_zero _ _ (by rw [hcyc]; exact Module.finrank_pos.ne')
      ihE.1.ne'), ?_⟩
    calc ((normGroup E L).map (Units.map (Algebra.norm K : E →* K))).index
        ≤ (Units.map (Algebra.norm K : E →* K)).range.index * (normGroup E L).index :=
          index_map_le_mul _ _ (by rw [hcyc]; exact Module.finrank_pos.ne')
      _ ≤ Module.finrank K E * Module.finrank E L := by
          rw [hcyc]
          exact Nat.mul_le_mul_right _ ihE.2
      _ = n := by rw [Module.finrank_mul_finrank K E L, h]

/-- **The second inequality**: for an abelian extension `L/K`, `[Kˣ : N Lˣ] ≤ [L : K]`. -/
theorem index_normGroup_le {K L : Type*} [Field K] [Field L] [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
    [Algebra K L] [IsScalarTower ℚ_[p] K L] [FiniteDimensional ℚ_[p] K]
    [FiniteDimensional ℚ_[p] L] [IsAbelianGalois K L] :
    (normGroup K L).index ≤ Module.finrank K L :=
  (index_normGroup_pos_le (p := p)).2

/-- Norm groups of abelian extensions have finite index. -/
theorem index_normGroup_ne_zero {K L : Type*} [Field K] [Field L] [Algebra ℚ_[p] K]
    [Algebra ℚ_[p] L] [Algebra K L] [IsScalarTower ℚ_[p] K L] [FiniteDimensional ℚ_[p] K]
    [FiniteDimensional ℚ_[p] L] [IsAbelianGalois K L] : (normGroup K L).index ≠ 0 :=
  (index_normGroup_pos_le (p := p)).1.ne'

section Unramified

variable {K L : Type*} [Field K] [Field L] [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
  [Algebra K L] [IsScalarTower ℚ_[p] K L] [FiniteDimensional ℚ_[p] K]
  [FiniteDimensional ℚ_[p] L]

variable (p K) in
/-- The subgroup `{x | n ∣ v x}` of `Kˣ`. -/
noncomputable def vDvd (n : ℕ) : Subgroup Kˣ where
  carrier := {x | (n : ℤ) ∣ v p (x : K)}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Units.val_mul] at *
    rw [v_mul a.ne_zero b.ne_zero]; exact dvd_add ha hb
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_setOf_eq, Units.val_inv_eq_inv_val] at *
    rw [v_inv a.ne_zero]; exact (dvd_neg).2 ha

theorem mem_vDvd {n : ℕ} {x : Kˣ} : x ∈ vDvd p K n ↔ (n : ℤ) ∣ v p (x : K) := Iff.rfl

theorem index_vDvd {n : ℕ} (hn : n ≠ 0) : (vDvd p K n).index = n := by
  haveI : NeZero n := ⟨hn⟩
  let φ : Kˣ →* Multiplicative (ZMod n) :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((v p (x : K) : ℤ) : ZMod n)
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [Units.val_mul, v_mul a.ne_zero b.ne_zero, Int.cast_add, ofAdd_add] }
  have hker : φ.ker = vDvd p K n := by
    ext x
    rw [MonoidHom.mem_ker, mem_vDvd]
    change Multiplicative.ofAdd ((v p (x : K) : ℤ) : ZMod n) = 1 ↔ _
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hsurj : Function.Surjective φ := by
    intro z
    have hπ := uniformizer_spec (p := p) (K := K)
    refine ⟨Units.mk0 _ (zpow_ne_zero (Multiplicative.toAdd z).val hπ.ne_zero), ?_⟩
    change Multiplicative.ofAdd (((v p ((uniformizer p K) ^ ((Multiplicative.toAdd z).val : ℤ))
      : ℤ)) : ZMod n) = z
    rw [v_zpow hπ.ne_zero, hπ, mul_one]
    simp
  rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

theorem normGroup_le_vDvd (h : IsUnramified p K L) :
    normGroup K L ≤ vDvd p K (Module.finrank K L) := by
  rintro _ ⟨y, rfl⟩
  rw [mem_vDvd]
  change (Module.finrank K L : ℤ) ∣ v p (Algebra.norm K (y : L))
  rw [v_norm y.ne_zero, h.f_eq]
  exact dvd_mul_right _ _

/-- The norm group of an unramified extension of degree `n` is `{x | n ∣ v x}`. -/
theorem normGroup_of_isUnramified (h : IsUnramified p K L) :
    normGroup K L = vDvd p K (Module.finrank K L) := by
  haveI := finiteDimensional_tower (p := p) K L
  haveI := isGalois_of_isUnramified h
  haveI := isCyclic_gal h
  have hn : Module.finrank K L ≠ 0 := Module.finrank_pos.ne'
  have hle := normGroup_le_vDvd h
  have hidx := Subgroup.relindex_mul_index hle
  rw [index_vDvd hn, index_normGroup_of_isCyclic (p := p)] at hidx
  have h1 : (normGroup K L).relindex (vDvd p K (Module.finrank K L)) = 1 := by
    have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn) (hidx.trans (one_mul _).symm)
    exact this
  exact le_antisymm hle (Subgroup.relindex_eq_one.1 h1)

/-- In an unramified extension every unit is the norm of a unit. -/
theorem exists_norm_eq_of_isUnramified (h : IsUnramified p K L) (u : Kˣ)
    (hu : nrm p K (u : K) = 1) :
    ∃ y : Lˣ, nrm p L (y : L) = 1 ∧ Algebra.norm K (y : L) = u := by
  haveI := finiteDimensional_tower (p := p) K L
  haveI := isGalois_of_isUnramified h
  have hmem : u ∈ normGroup K L := by
    rw [normGroup_of_isUnramified h, mem_vDvd, (nrm_eq_one_iff_v_eq_zero u.ne_zero).1 hu]
    exact dvd_zero _
  obtain ⟨y, hy⟩ := mem_normGroup.1 hmem
  refine ⟨y, ?_, hy⟩
  rw [nrm_eq_one_iff_v_eq_zero y.ne_zero]
  have h1 := v_norm (K := K) (p := p) y.ne_zero
  rw [hy, (nrm_eq_one_iff_v_eq_zero u.ne_zero).1 hu, h.f_eq] at h1
  have hn : (Module.finrank K L : ℤ) ≠ 0 := by
    exact_mod_cast Module.finrank_pos.ne'
  exact (mul_eq_zero.1 h1.symm).resolve_left hn

end Unramified

end PadicField

end
