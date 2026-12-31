import CoreBatch18201
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import CoreBatch18192


-- LCReciprocityAbelian
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file Reciprocity/Abelian.lean.
Local changes include the imports, Lean syntax and proofs.
-/





set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# Local reciprocity for finite abelian extensions

Let `L ⊆ Ω` be a finite abelian extension of `K`. The cyclic subextensions `E ⊆ L` separate the
points of `Gal(L/K)` (characters of a finite abelian group), so restriction
`res : Gal(L/K) → ∏_E Gal(E/K)` is injective. The product `Φ = (cycRec E)_E` of the cyclic
reciprocity maps takes the Neukirch values `N_{Σ/K} π_Σ` (for Frobenius lifts `τ` in
`L ⊔ K_s`) to `res(τ|_L)`; these generate, so `res(Gal(L/K)) ≤ Φ(Kˣ)`. Comparing with the second
inequality `[Kˣ : N Lˣ] ≤ [L : K]` gives `Φ(Kˣ) = res(Gal(L/K))` and `ker Φ = N_{L/K} Lˣ`.

## Main definitions and results

* `PadicField.abRec L : Kˣ →* Gal(L/K)`: the reciprocity map, characterised by
  `abRec L x |_E = cycRec E x` for all cyclic `E ⊆ L` (`PadicField.resHom_abRec`);
* `PadicField.ker_abRec : (abRec L).ker = normGroup K L` and `PadicField.abRec_surjective`,
  i.e. **local reciprocity** `Kˣ / N_{L/K} Lˣ ≃ Gal(L/K)` (`PadicField.abRecEquiv`);
* `PadicField.resHom_abRec_of_le`: compatibility with restriction to abelian `L' ⊆ L`.
-/

set_option linter.unusedSectionVars false

open IntermediateField


namespace PadicField

/-- In a finite abelian group, every `g ≠ 1` lies outside some subgroup with cyclic quotient. -/
theorem exists_isCyclic_quotient {G : Type*} [Group G] [IsMulCommutative G] [Finite G] {g : G}
    (hg : g ≠ 1) : ∃ H : Subgroup G, g ∉ H ∧ IsCyclic (G ⧸ H) := by
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hg
  refine ⟨φ.ker, fun h ↦ hφ h, ?_⟩
  exact isCyclic_of_subgroup_isDomain ((Units.coeHom ℂ).comp (QuotientGroup.kerLift φ))
    (fun _ _ h ↦ QuotientGroup.kerLift_injective φ (Units.ext h))

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω]
  [IsAlgClosed Ω]

section CycSub

variable (L : IntermediateField K Ω) [FiniteDimensional K L]

/-- The cyclic subextensions of `L`. -/
def CycSub : Type _ := {E : IntermediateField K Ω // E ≤ L ∧ IsGalois K E ∧ IsCyclic (E ≃ₐ[K] E)}

variable {L}

instance CycSub.finiteDimensional (E : CycSub L) : FiniteDimensional K E.1 :=
  FiniteDimensional.of_injective (inclusion E.2.1).toLinearMap (inclusion E.2.1).injective

instance CycSub.isGalois (E : CycSub L) : IsGalois K E.1 := E.2.2.1
instance CycSub.isCyclic (E : CycSub L) : IsCyclic (E.1 ≃ₐ[K] E.1) := E.2.2.2

omit [IsAlgClosed Ω] in
theorem finite_cycSub [IsGalois K L] : Finite (CycSub L) := by
  haveI : Finite (IntermediateField K L) :=
    Field.finite_intermediateField_of_exists_primitive_element K L
      (Field.exists_primitive_element K L)
  refine Finite.of_injective (fun E : CycSub L ↦ restrict E.2.1) fun E E' h ↦ ?_
  apply Subtype.ext
  have := congrArg lift h
  simpa only [lift_restrict] using this

variable (L) in
/-- Restriction to all cyclic subextensions. -/
noncomputable def resCyc : (L ≃ₐ[K] L) →* ∀ E : CycSub L, E.1 ≃ₐ[K] E.1 :=
  Pi.monoidHom fun E ↦ resHom E.2.1

theorem resCyc_apply (σ : L ≃ₐ[K] L) (E : CycSub L) : resCyc L σ E = resHom E.2.1 σ := rfl

/-- The cyclic subextensions separate `Gal(L/K)`. -/
theorem resCyc_injective [IsAbelianGalois K L] : Function.Injective (resCyc L) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  by_contra hne
  obtain ⟨H, hσH, hcyc⟩ := exists_isCyclic_quotient hne
  set E := lift (fixedField H)
  let εE : fixedField H ≃ₐ[K] E := liftAlgEquiv _
  haveI : IsGalois K E := IsGalois.of_algEquiv εE
  haveI : IsCyclic (E ≃ₐ[K] E) :=
    isCyclic_of_surjective ((AlgEquiv.autCongr εE).toMonoidHom.comp
      (IsGalois.normalAutEquivQuotient H).toMonoidHom)
      ((AlgEquiv.autCongr εE).surjective.comp (IsGalois.normalAutEquivQuotient H).surjective)
  have h1 : resHom (lift_le (fixedField H)) σ = 1 := congrFun hσ ⟨E, lift_le _, inferInstance,
    inferInstance⟩
  apply hσH
  rw [← fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have h2 := resHom_apply (lift_le (fixedField H)) σ ⟨x, (mem_lift x).2 hx⟩
  rw [h1, AlgEquiv.one_apply] at h2
  exact Subtype.ext h2.symm

variable (p L) in
/-- The product of the cyclic reciprocity maps. -/
noncomputable def recCyc : Kˣ →* ∀ E : CycSub L, E.1 ≃ₐ[K] E.1 :=
  Pi.monoidHom fun E ↦ cycRec p E.1

theorem recCyc_apply (x : Kˣ) (E : CycSub L) : recCyc p L x E = cycRec p E.1 x := rfl

end CycSub

/-- The fixed field of a Frobenius lift `τ ∈ Gal(D/K)` (acting on the maximal unramified
subextension `K_s` of `D` as the Frobenius) has inertia degree one. -/
theorem f_fixedField_frobLift {D : IntermediateField K Ω} [FiniteDimensional K D] {s : ℕ}
    (hs : 0 < s) (hfD : f p K D = s) (hsD : unramifiedOfDegree p K Ω s ≤ D) (τ : D ≃ₐ[K] D)
    (hτ : resHom hsD τ = frobT p K Ω s) : f p K (fixedField (Subgroup.zpowers τ)) = 1 := by
  set Fx := fixedField (Subgroup.zpowers τ)
  haveI : FiniteDimensional K (lift Fx) :=
    LinearEquiv.finiteDimensional (liftAlgEquiv Fx).toLinearEquiv
  have hfM : f p K (lift Fx) = f p K Fx := (f_eq_of_algEquiv (liftAlgEquiv Fx)).symm
  obtain ⟨m, hmdef⟩ : ∃ m, m = f p K (lift Fx) := ⟨_, rfl⟩
  have hKm : unramifiedOfDegree p K Ω m ≤ lift Fx := unramifiedOfDegree_le_of_f_eq _ hmdef.symm
  have hm0 : 0 < m := hmdef ▸ f_pos
  have hms : m ∣ s := by
    have := f_dvd_f_of_le (p := p) (hKm.trans (lift_le Fx))
    rwa [(isUnramified_unramifiedOfDegree p K Ω m).f_eq, finrank_unramifiedOfDegree p K Ω hm0,
      hfD] at this
  have hKmKs : unramifiedOfDegree p K Ω m ≤ unramifiedOfDegree p K Ω s :=
    unramifiedOfDegree_le_of_dvd hs.ne' hms
  have h1 : frobT p K Ω m = 1 := by
    ext x
    rw [← frob_unramifiedOfDegree_inclusion hm0 hs hKmKs x]
    have h2 := resHom_apply hsD τ (inclusion hKmKs x)
    rw [hτ] at h2
    rw [show frob (isUnramified_unramifiedOfDegree p K Ω s) = frobT p K Ω s from rfl, h2]
    have := (mem_lift (inclusion hsD (inclusion hKmKs x))).1 (hKm x.2)
      ⟨τ, Subgroup.mem_zpowers τ⟩
    exact congrArg Subtype.val this
  have := orderOf_frob (isUnramified_unramifiedOfDegree p K Ω m)
  rw [show frob (isUnramified_unramifiedOfDegree p K Ω m) = frobT p K Ω m from rfl, h1,
    orderOf_one, finrank_unramifiedOfDegree p K Ω hm0] at this
  rw [← hfM, ← hmdef, ← this]

section Abelian

variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L]

/-- Restrictions of elements of `Gal(L/K)` to the cyclic subextensions are values of the cyclic
reciprocity maps. -/
theorem resCyc_mem_range (σ : L ≃ₐ[K] L) : resCyc L σ ∈ (recCyc p L).range := by
  classical
  haveI := finite_cycSub (L := L)
  haveI := Fintype.ofFinite (CycSub L)
  set s₀ := ∏ E : CycSub L, cycDeg p E.1
  have hs₀ : 0 < s₀ := Finset.prod_pos fun E _ ↦ cycDeg_pos E.1
  haveI : IsGalois K (unramifiedOfDegree p K Ω s₀) :=
    isGalois_of_isUnramified (isUnramified_unramifiedOfDegree p K Ω s₀)
  obtain ⟨D, hDdef⟩ : ∃ D, D = L ⊔ unramifiedOfDegree p K Ω s₀ := ⟨_, rfl⟩
  haveI : FiniteDimensional K D := hDdef ▸ inferInstance
  haveI : IsGalois K D := hDdef ▸ inferInstance
  obtain ⟨s, hsdef⟩ : ∃ s, s = f p K D := ⟨_, rfl⟩
  have hs : 0 < s := hsdef ▸ f_pos
  have hKs : unramifiedOfDegree p K Ω s ≤ D := unramifiedOfDegree_le_of_f_eq D hsdef.symm
  have hLD : L ≤ D := hDdef ▸ le_sup_left
  have hs₀s : s₀ ∣ s := by
    have := f_dvd_f_of_le (p := p)
      (show unramifiedOfDegree p K Ω s₀ ≤ D from hDdef ▸ le_sup_right)
    rwa [(isUnramified_unramifiedOfDegree p K Ω s₀).f_eq, finrank_unramifiedOfDegree p K Ω hs₀,
      ← hsdef] at this
  have key : ∀ τ : D ≃ₐ[K] D, resHom hKs τ = frobT p K Ω s →
      resCyc L (resHom hLD τ) ∈ (recCyc p L).range := by
    intro τ hτ
    have hf := f_fixedField_frobLift hs hsdef.symm hKs τ hτ
    have hπ := uniformizer_spec (p := p) (K := fixedField (Subgroup.zpowers τ))
    have hπ0 : Algebra.norm K (uniformizer p (fixedField (Subgroup.zpowers τ))) ≠ 0 :=
      Algebra.norm_ne_zero_iff.2 hπ.ne_zero
    refine ⟨Units.mk0 _ hπ0, funext fun E ↦ ?_⟩
    rw [recCyc_apply, resCyc_apply, resHom_trans]
    exact cycRec_norm_frobLift E.1 hs
      ((Finset.dvd_prod_of_mem _ (Finset.mem_univ E)).trans hs₀s) D (E.2.1.trans hLD) hKs τ hτ hf
      _ hπ hπ0
  obtain ⟨φ, hφ⟩ := resHom_surjective hKs (frobT p K Ω s)
  obtain ⟨g, rfl⟩ := resHom_surjective hLD σ
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1
    ((zpowers_frob (isUnramified_unramifiedOfDegree p K Ω s)).symm ▸ Subgroup.mem_top
      (resHom hKs g))
  obtain ⟨a, ha⟩ : ∃ a, a = g * φ ^ (-j) * φ := ⟨_, rfl⟩
  have h1 : resHom hKs a = frobT p K Ω s := by
    rw [ha, map_mul, map_mul, map_zpow, hφ, ← hj, zpow_neg, mul_inv_cancel, one_mul]
  have hg : g = a * φ⁻¹ * φ ^ j := by
    rw [ha, mul_inv_cancel_right, zpow_neg, inv_mul_cancel_right]
  set F := (resCyc L).comp (resHom hLD)
  have hF : ∀ τ, resHom hKs τ = frobT p K Ω s → F τ ∈ (recCyc p L).range := key
  change F g ∈ _
  rw [hg, map_mul, map_mul, map_inv, map_zpow]
  exact mul_mem (mul_mem (hF _ h1) (inv_mem (hF φ hφ))) (zpow_mem (hF φ hφ) j)

theorem normGroup_le_ker_recCyc : normGroup K L ≤ (recCyc p L).ker := by
  intro x hx
  rw [MonoidHom.mem_ker]
  refine funext fun E ↦ ?_
  change cycRec p E.1 x = 1
  rw [cycRec_eq_one_iff]
  exact normGroup_le_of_algHom (inclusion E.2.1) hx

theorem card_range_resCyc : Nat.card (resCyc L).range = Module.finrank K L := by
  rw [← Nat.card_congr (MonoidHom.ofInjective (resCyc_injective (L := L))).toEquiv,
    card_aut_nat]

/-- The image of the cyclic reciprocity maps is the image of the Galois group. -/
theorem range_recCyc_and_ker :
    (recCyc p L).range = (resCyc L).range ∧ (recCyc p L).ker = normGroup K L := by
  haveI := finite_cycSub (L := L)
  have hle : (resCyc L).range ≤ (recCyc p L).range := by
    rintro _ ⟨σ, rfl⟩; exact resCyc_mem_range L σ
  have hN := normGroup_le_ker_recCyc (p := p) L
  have h1 : Module.finrank K L ≤ (recCyc p L).ker.index := by
    rw [Subgroup.index_ker, ← card_range_resCyc L]
    exact Subgroup.card_le_of_le hle
  have h2 := index_normGroup_le (p := p) (K := K) (L := L)
  have h3 := Subgroup.relindex_mul_index hN
  have h5 : (normGroup K L).relindex (recCyc p L).ker = 1 := by
    have h6 : (recCyc p L).ker.index ∣ (normGroup K L).index := Subgroup.index_dvd_of_le hN
    have h7 : (recCyc p L).ker.index = (normGroup K L).index :=
      le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero (index_normGroup_ne_zero (p := p))) h6)
        (h2.trans h1)
    rw [h7] at h3
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (index_normGroup_ne_zero (p := p)))
      (h3.trans (one_mul _).symm)
  have hker : (recCyc p L).ker = normGroup K L :=
    le_antisymm (Subgroup.relindex_eq_one.1 h5) hN
  refine ⟨(Subgroup.eq_of_le_of_card_ge hle ?_).symm, hker⟩
  rw [card_range_resCyc, ← Subgroup.index_ker, hker]
  exact h2

variable (p) in
/-- **The local reciprocity map** of a finite abelian `L ⊆ Ω`. -/
noncomputable def abRec : Kˣ →* (L ≃ₐ[K] L) :=
  (MonoidHom.ofInjective (resCyc_injective (L := L))).symm.toMonoidHom.comp
    ((recCyc p L).codRestrict (resCyc L).range fun x ↦
      (range_recCyc_and_ker (p := p) L).1 ▸ ⟨x, rfl⟩)

theorem resCyc_abRec (x : Kˣ) : resCyc L (abRec p L x) = recCyc p L x := by
  have := (MonoidHom.ofInjective (resCyc_injective (L := L))).apply_symm_apply
    ⟨recCyc p L x, (range_recCyc_and_ker (p := p) L).1 ▸ ⟨x, rfl⟩⟩
  exact congrArg Subtype.val this

/-- `abRec L` restricts to the cyclic reciprocity maps. -/
theorem resHom_abRec (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    [IsCyclic (E ≃ₐ[K] E)]
    (hE : E ≤ L) (x : Kˣ) : resHom hE (abRec p L x) = cycRec p E x :=
  congrFun (resCyc_abRec L x) ⟨E, hE, inferInstance, inferInstance⟩

/-- Uniqueness: `abRec L x` is the only automorphism restricting to `cycRec E x` on every cyclic
`E ⊆ L`. -/
theorem eq_abRec_iff (x : Kˣ) (σ : L ≃ₐ[K] L) :
    σ = abRec p L x ↔ ∀ E : CycSub L, resHom E.2.1 σ = cycRec p E.1 x := by
  constructor
  · rintro rfl E; exact congrFun (resCyc_abRec L x) E
  · intro h
    refine resCyc_injective (L := L) ?_
    rw [resCyc_abRec]
    exact funext h

theorem ker_abRec : (abRec p L).ker = normGroup K L := by
  rw [← (range_recCyc_and_ker (p := p) L).2]
  ext x
  simp only [MonoidHom.mem_ker]
  rw [← (resCyc_injective (L := L)).eq_iff, map_one, resCyc_abRec]

theorem abRec_surjective : Function.Surjective (abRec p L) := by
  intro σ
  obtain ⟨x, hx⟩ : resCyc L σ ∈ (recCyc p L).range :=
    (range_recCyc_and_ker (p := p) L).1 ▸ ⟨σ, rfl⟩
  refine ⟨x, resCyc_injective (L := L) ?_⟩
  rw [resCyc_abRec, hx]

variable (p) in
/-- **Local reciprocity**: `Kˣ / N_{L/K} Lˣ ≃ Gal(L/K)` for finite abelian `L ⊆ Ω`. -/
noncomputable def abRecEquiv : Kˣ ⧸ normGroup K L ≃* (L ≃ₐ[K] L) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_abRec (p := p) L).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (abRec_surjective (p := p) L))

/-- Compatibility with restriction to abelian subextensions. -/
theorem resHom_abRec_of_le (L' : IntermediateField K Ω) [FiniteDimensional K L']
    [IsAbelianGalois K L'] (h : L' ≤ L) (x : Kˣ) :
    resHom h (abRec p L x) = abRec p L' x := by
  rw [eq_abRec_iff]
  intro E
  rw [resHom_trans]
  exact resHom_abRec (p := p) L E.1 (E.2.1.trans h) x

/-- For cyclic `L`, `abRec L = cycRec L`. -/
theorem abRec_eq_cycRec [IsCyclic (L ≃ₐ[K] L)] (x : Kˣ) : abRec p L x = cycRec p L x := by
  have := resHom_abRec (p := p) L L le_rfl x
  rw [← this]
  ext y
  rw [resHom_apply]
  rfl

end Abelian

end PadicField

end


-- LCReciprocityArtin
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file Reciprocity/Artin.lean.
Local changes include the imports, Lean syntax and proofs.
-/



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# The Artin map `Kˣ → Gal(K^ab/K)`

`K^ab ⊆ Ω` (`PadicField.maxAbelian`) is the union of the finite abelian subextensions of `Ω/K`.
The local reciprocity maps `abRec L` are compatible with restriction, hence glue to the
**Artin map** `PadicField.artin : Kˣ →* Gal(K^ab/K)`.

* `PadicField.artin_apply`: on a finite abelian `L`, `artin x` acts as `abRec L x`;
* `PadicField.artin_apply_eq_self_iff`: `artin x` fixes `L` iff `x ∈ N_{L/K} Lˣ`;
* `PadicField.ker_artin`: the kernel is the intersection of all norm groups;
* `PadicField.artin_uniformizer_apply`, `PadicField.mk_eq_arithFrob_of_artin`: uniformisers act
  on `K^ur` as the arithmetic Frobenius, i.e. map to `arithFrob` modulo inertia;
* `PadicField.artin_unit_mem_absInertia`: units act trivially on `K^ur` (they map into inertia),
  and `PadicField.exists_unit_abRec_eq`: at every finite abelian level, units map onto the
  inertia subgroup `Gal(L / L ∩ K^ur)`.
-/

set_option linter.unusedSectionVars false

open IntermediateField


namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω]
  [IsAlgClosed Ω]

omit [IsAlgClosed Ω] in
/-- The compositum of two abelian extensions is abelian. -/
theorem isAbelianGalois_sup (L₁ L₂ : IntermediateField K Ω) [FiniteDimensional K L₁]
    [FiniteDimensional K L₂] [IsAbelianGalois K L₁] [IsAbelianGalois K L₂] :
    IsAbelianGalois K (L₁ ⊔ L₂ : IntermediateField K Ω) where
  is_comm := ⟨fun σ τ ↦ by
    have h := eq_one_of_resHom_eq_one rfl (le_sup_left : L₁ ≤ L₁ ⊔ L₂)
      (le_sup_right : L₂ ≤ L₁ ⊔ L₂) (σ * τ * (τ * σ)⁻¹)
      (by rw [map_mul, map_inv, map_mul, map_mul, mul_comm (resHom _ σ), mul_inv_cancel])
      (by rw [map_mul, map_inv, map_mul, map_mul, mul_comm (resHom _ σ), mul_inv_cancel])
    exact mul_inv_eq_one.1 h⟩

variable (K Ω) in
/-- The finite abelian subextensions of `Ω / K`. -/
def AbFin : Type _ :=
  {L : IntermediateField K Ω // FiniteDimensional K L ∧ IsAbelianGalois K L}

instance AbFin.finiteDimensional (L : AbFin K Ω) : FiniteDimensional K L.1 := L.2.1
instance AbFin.isAbelianGalois (L : AbFin K Ω) : IsAbelianGalois K L.1 := L.2.2

instance : Nonempty (AbFin K Ω) :=
  by
    refine ⟨⟨⊥, inferInstance, { is_comm := ⟨?_⟩ }⟩⟩
    intro σ τ
    apply AlgEquiv.ext
    intro x
    obtain ⟨a, ha⟩ := (IntermediateField.mem_bot.mp x.property)
    have hax : algebraMap K (⊥ : IntermediateField K Ω) a = x := Subtype.ext ha
    rw [← hax, AlgEquiv.commutes, AlgEquiv.commutes]

omit [IsAlgClosed Ω] in
theorem directed_abFin : Directed (· ≤ ·) fun L : AbFin K Ω ↦ L.1 := fun L₁ L₂ ↦
  ⟨⟨L₁.1 ⊔ L₂.1, inferInstance, isAbelianGalois_sup L₁.1 L₂.1⟩, le_sup_left, le_sup_right⟩

variable (K Ω) in
/-- The maximal abelian extension `K^ab` of `K` inside `Ω`. -/
noncomputable def maxAbelian : IntermediateField K Ω := ⨆ L : AbFin K Ω, L.1

omit [IsAlgClosed Ω] in
theorem le_maxAbelian (L : AbFin K Ω) : L.1 ≤ maxAbelian K Ω :=
  le_iSup (fun L : AbFin K Ω ↦ L.1) L

omit [IsAlgClosed Ω] in
theorem mem_maxAbelian_iff {x : Ω} : x ∈ maxAbelian K Ω ↔ ∃ L : AbFin K Ω, x ∈ L.1 := by
  rw [maxAbelian, ← SetLike.mem_coe, coe_iSup_of_directed directed_abFin, Set.mem_iUnion]
  rfl

omit [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω] in
instance normal_maxAbelian : Normal K (maxAbelian K Ω) :=
  IntermediateField.normal_iSup K Ω _

include hp in
/-- `K^ab / K` is Galois. -/
theorem isGalois_maxAbelian : IsGalois K (maxAbelian K Ω) := by
  haveI := charZero p K
  exact ⟨⟩

variable (p) in
/-- The local reciprocity map of `L`, viewed as a map into `K^ab` (auxiliary). -/
noncomputable def artinAux (x : Kˣ) (L : AbFin K Ω) :
    L.1.toSubalgebra →ₐ[K] maxAbelian K Ω :=
  (inclusion (le_maxAbelian L)).comp (abRec p L.1 x).toAlgHom

theorem artinAux_apply (x : Kˣ) (L : AbFin K Ω) (y : L.1) :
    (artinAux p x L y : Ω) = abRec p L.1 x y := rfl

variable (p) in
/-- The Artin map as an algebra homomorphism (auxiliary). -/
noncomputable def artinHom (x : Kˣ) : maxAbelian K Ω →ₐ[K] maxAbelian K Ω :=
  Subalgebra.iSupLift (fun L : AbFin K Ω ↦ L.1.toSubalgebra)
    (fun L₁ L₂ ↦ by
      obtain ⟨L, h1, h2⟩ := directed_abFin L₁ L₂
      exact ⟨L, h1, h2⟩)
    (artinAux p x)
    (fun L₁ L₂ h ↦ by
      ext y
      simp only [AlgHom.comp_apply]
      rw [artinAux_apply, artinAux_apply, ← resHom_abRec_of_le L₂.1 L₁.1 h x, resHom_apply]
      rfl)
    (maxAbelian K Ω).toSubalgebra
    (by rw [maxAbelian, toSubalgebra_iSup_of_directed directed_abFin])

theorem artinHom_apply (x : Kˣ) (L : AbFin K Ω) (y : Ω) (hy : y ∈ L.1) :
    (artinHom p x ⟨y, le_maxAbelian L hy⟩ : Ω) = abRec p L.1 x ⟨y, hy⟩ := by
  simp only [artinHom]
  exact (congrArg Subtype.val (Subalgebra.iSupLift_mk
    (K := fun L : AbFin K Ω ↦ L.1.toSubalgebra) (f := artinAux p x)
    (T := (maxAbelian K Ω).toSubalgebra) (i := L)
    (x := (⟨y, hy⟩ : L.1.toSubalgebra)) (hx := le_maxAbelian L hy))).trans
    (artinAux_apply x L ⟨y, hy⟩)

variable (p) in
/-- The Artin map on elements. -/
noncomputable def artinEquiv (x : Kˣ) : maxAbelian K Ω ≃ₐ[K] maxAbelian K Ω :=
  AlgEquiv.ofBijective (artinHom p x) (Algebra.IsAlgebraic.algHom_bijective _)

theorem artinEquiv_apply (x : Kˣ) (L : AbFin K Ω) (y : Ω) (hy : y ∈ L.1) :
    (artinEquiv p x ⟨y, le_maxAbelian L hy⟩ : Ω) = abRec p L.1 x ⟨y, hy⟩ :=
  artinHom_apply x L y hy

variable (p K Ω) in
/-- **The Artin map** `Kˣ → Gal(K^ab / K)`. -/
noncomputable def artin : Kˣ →* (maxAbelian K Ω ≃ₐ[K] maxAbelian K Ω) where
  toFun := artinEquiv p
  map_one' := by
    ext ⟨y, hy⟩
    obtain ⟨L, hyL⟩ := mem_maxAbelian_iff.1 hy
    rw [artinEquiv_apply 1 L y hyL, map_one]
    rfl
  map_mul' x x' := by
    ext ⟨y, hy⟩
    obtain ⟨L, hyL⟩ := mem_maxAbelian_iff.1 hy
    rw [artinEquiv_apply _ L y hyL, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    set z := abRec p L.1 x' ⟨y, hyL⟩
    have h1 : artinEquiv p x' ⟨y, hy⟩ = ⟨z, le_maxAbelian L z.2⟩ :=
      Subtype.ext (artinEquiv_apply x' L y hyL)
    rw [h1, artinEquiv_apply x L z z.2]

/-- On a finite abelian `L`, the Artin map acts as `abRec L`. -/
theorem artin_apply (x : Kˣ) (L : IntermediateField K Ω) [FiniteDimensional K L]
    [IsAbelianGalois K L] (y : Ω) (hy : y ∈ L) :
    (artin p K Ω x ⟨y, le_maxAbelian ⟨L, inferInstance, inferInstance⟩ hy⟩ : Ω) =
      abRec p L x ⟨y, hy⟩ :=
  artinEquiv_apply x ⟨L, inferInstance, inferInstance⟩ y hy

/-- `artin x` fixes a finite abelian `L` iff `x` is a norm from `L`. -/
theorem artin_apply_eq_self_iff (x : Kˣ) (L : IntermediateField K Ω) [FiniteDimensional K L]
    [IsAbelianGalois K L] :
    (∀ y : maxAbelian K Ω, (y : Ω) ∈ L → artin p K Ω x y = y) ↔ x ∈ normGroup K L := by
  rw [← ker_abRec (p := p) L, MonoidHom.mem_ker]
  constructor
  · intro h
    ext ⟨y, hy⟩
    have := congrArg Subtype.val (h ⟨y, le_maxAbelian ⟨L, inferInstance, inferInstance⟩ hy⟩ hy)
    rw [artin_apply x L y hy] at this
    exact this
  · intro h ⟨y, hy'⟩ hy
    apply Subtype.ext
    rw [artin_apply x L y hy, h]
    rfl

/-- The kernel of the Artin map is the intersection of all norm groups of finite abelian
extensions. -/
theorem mem_ker_artin_iff (x : Kˣ) :
    x ∈ (artin p K Ω).ker ↔ ∀ L : AbFin K Ω, x ∈ normGroup K L.1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h L
    rw [← artin_apply_eq_self_iff (p := p)]
    intro y _
    rw [h]; rfl
  · intro h
    ext ⟨y, hy⟩
    obtain ⟨L, hyL⟩ := mem_maxAbelian_iff.1 hy
    have := (artin_apply_eq_self_iff (p := p) x L.1).2 (h L) ⟨y, hy⟩ hyL
    rw [this]
    rfl

end PadicField

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω]
  [IsAlgClosed Ω]

omit [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω] [IsAlgClosed Ω] in
theorem resHom_self {E : IntermediateField K Ω} [Normal K E] (σ : E ≃ₐ[K] E) :
    resHom (le_refl E) σ = σ := by
  rw [resHom_eq_iff]; intro x; rfl

instance isGalois_unramifiedOfDegree (n : ℕ) : IsGalois K (unramifiedOfDegree p K Ω n) :=
  isGalois_of_isUnramified (isUnramified_unramifiedOfDegree p K Ω n)

instance isCyclic_unramifiedOfDegree (n : ℕ) :
    IsCyclic (unramifiedOfDegree p K Ω n ≃ₐ[K] unramifiedOfDegree p K Ω n) :=
  isCyclic_gal (isUnramified_unramifiedOfDegree p K Ω n)

instance isAbelianGalois_unramifiedOfDegree (n : ℕ) :
    IsAbelianGalois K (unramifiedOfDegree p K Ω n) := .of_isCyclic K _

/-- Uniformisers act on `K_n` as the Frobenius. -/
theorem cycRec_unramified_of_v_eq_one {n : ℕ} (hn : 0 < n) (x : Kˣ) (hx : v p (x : K) = 1) :
    cycRec p (unramifiedOfDegree p K Ω n) x = frobT p K Ω n := by
  set s := n * cycDeg p (unramifiedOfDegree p K Ω n)
  have hs : 0 < s := Nat.mul_pos hn (cycDeg_pos _)
  have hns : unramifiedOfDegree p K Ω n ≤ unramifiedOfDegree p K Ω s :=
    unramifiedOfDegree_le_of_dvd hs.ne' (dvd_mul_right _ _)
  set D := unramifiedOfDegree p K Ω s
  set τ := frobT p K Ω s
  have hfD : f p K D = s := by
    rw [(isUnramified_unramifiedOfDegree p K Ω s).f_eq, finrank_unramifiedOfDegree p K Ω hs]
  have hf := f_fixedField_frobLift hs hfD le_rfl τ (resHom_self τ)
  set Fx := fixedField (Subgroup.zpowers τ)
  -- `Fix τ = K`
  have hdeg : Module.finrank K Fx = 1 := by
    have h1 := Module.finrank_mul_finrank K Fx D
    rw [finrank_fixedField_eq_card, ← Nat.card_eq_fintype_card, Nat.card_zpowers, orderOf_frob,
      finrank_unramifiedOfDegree p K Ω hs] at h1
    exact (Nat.mul_eq_right hs.ne').1 h1
  have he : e p K Fx = 1 := by
    have := e_mul_f (p := p) (K := K) (L := Fx)
    rw [hdeg] at this
    exact Nat.eq_one_of_mul_eq_one_right this
  set π : Fx := algebraMap K Fx x
  have hπ : v p π = 1 := by rw [v_algebraMap, he, hx]; rfl
  have hNπ : Algebra.norm K π = x := by
    rw [Algebra.norm_algebraMap, hdeg, pow_one]
  have hπ0 : Algebra.norm K π ≠ 0 := by rw [hNπ]; exact x.ne_zero
  have h := cycRec_norm_frobLift (unramifiedOfDegree p K Ω n) hs (dvd_mul_left _ _) D hns le_rfl τ
    (resHom_self τ) hf π hπ hπ0
  have hu : Units.mk0 _ hπ0 = x := Units.ext hNπ
  rw [hu] at h
  rw [h]
  exact resHom_frobT hn hs hns

/-- The reciprocity map of `K_n` is `x ↦ Frob ^ v(x)`. -/
theorem cycRec_unramified {n : ℕ} (hn : 0 < n) (x : Kˣ) :
    cycRec p (unramifiedOfDegree p K Ω n) x = frobT p K Ω n ^ v p (x : K) := by
  have := monoidHom_ext_of_v_eq_one (p := p) (φ := cycRec p (unramifiedOfDegree p K Ω n))
    (ψ := (zpowersHom _ (frobT p K Ω n)).comp (vMul p K)) fun x hx ↦ by
      rw [cycRec_unramified_of_v_eq_one hn x hx]
      simp [vMul, hx]
  exact DFunLike.congr_fun this x

theorem unramifiedOfDegree_le_maxAbelian (n : ℕ) :
    unramifiedOfDegree p K Ω n ≤ maxAbelian K Ω :=
  le_maxAbelian ⟨_, inferInstance, inferInstance⟩

/-- `K^ur ⊆ K^ab`. -/
theorem maxUnramified_le_maxAbelian : maxUnramified p K Ω ≤ maxAbelian K Ω :=
  iSup_le fun n ↦ unramifiedOfDegree_le_maxAbelian n

/-- The Artin map acts on `K_n` as `Frob ^ v(x)`. -/
theorem artin_apply_unramified {n : ℕ} (hn : 0 < n) (x : Kˣ) (y : Ω)
    (hy : y ∈ unramifiedOfDegree p K Ω n) :
    (artin p K Ω x ⟨y, unramifiedOfDegree_le_maxAbelian n hy⟩ : Ω) =
      ((frobT p K Ω n ^ v p (x : K)) ⟨y, hy⟩ : Ω) := by
  rw [artin_apply x _ y hy, abRec_eq_cycRec, cycRec_unramified hn]

/-- **Uniformisers act on `K^ur` as the arithmetic Frobenius.** -/
theorem artin_apply_maxUnramified_of_v_eq_one (x : Kˣ) (hx : v p (x : K) = 1)
    (y : maxUnramified p K Ω) :
    (artin p K Ω x ⟨y, maxUnramified_le_maxAbelian y.2⟩ : Ω) = frobUr p K Ω y := by
  obtain ⟨n, hn, hyn⟩ := (mem_maxUnramified_iff (p := p) (K := K) (Ω := Ω)).1 y.2
  rw [artin_apply_unramified hn x (y : Ω) hyn, hx, zpow_one]
  exact (frobUr_apply hn hyn).symm

/-- **Units act trivially on `K^ur`.** -/
theorem artin_apply_maxUnramified_of_v_eq_zero (x : Kˣ) (hx : v p (x : K) = 0)
    (y : maxUnramified p K Ω) :
    (artin p K Ω x ⟨y, maxUnramified_le_maxAbelian y.2⟩ : Ω) = y := by
  obtain ⟨n, hn, hyn⟩ := (mem_maxUnramified_iff (p := p) (K := K) (Ω := Ω)).1 y.2
  rw [artin_apply_unramified hn x (y : Ω) hyn, hx, zpow_zero]
  rfl

/-- **Uniformisers map to the arithmetic Frobenius modulo inertia**: every extension `σ` of
`artin x` (`v(x) = 1`) to `Ω` satisfies `σ ≡ Frob (mod I_K)`. -/
theorem mk_eq_arithFrob_of_artin [Algebra.IsAlgebraic ℚ_[p] Ω] (x : Kˣ) (hx : v p (x : K) = 1)
    (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ y : maxAbelian K Ω, σ y = artin p K Ω x y) :
    (QuotientGroup.mk σ : (Ω ≃ₐ[K] Ω) ⧸ absInertia p K Ω) = arithFrob p K Ω := by
  apply (unramifiedQuotientEquiv p K Ω).injective
  rw [unramifiedQuotientEquiv_arithFrob]
  ext y
  rw [unramifiedQuotientEquiv_mk, ← artin_apply_maxUnramified_of_v_eq_one x hx y]
  exact hσ ⟨y, maxUnramified_le_maxAbelian y.2⟩

/-- **Units map into inertia**: every extension `σ` of `artin u` (`u` a unit) to `Ω` lies in the
absolute inertia group. -/
theorem mem_absInertia_of_artin [Algebra.IsAlgebraic ℚ_[p] Ω] (x : Kˣ) (hx : v p (x : K) = 0)
    (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ y : maxAbelian K Ω, σ y = artin p K Ω x y) : σ ∈ absInertia p K Ω := by
  rw [absInertia_eq, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  rw [hσ ⟨y, maxUnramified_le_maxAbelian hy⟩]
  exact artin_apply_maxUnramified_of_v_eq_zero x hx ⟨y, hy⟩

/-- **Units map onto inertia at every finite abelian level**: an element of `Gal(L/K)` fixing
`L ∩ K^ur` is `abRec L u` for a unit `u`. -/
theorem exists_unit_abRec_eq (L : IntermediateField K Ω) [FiniteDimensional K L]
    [IsAbelianGalois K L] (σ : L ≃ₐ[K] L) (hσ : ∀ y : L, (y : Ω) ∈ maxUnramified p K Ω → σ y = y) :
    ∃ u : Kˣ, v p (u : K) = 0 ∧ abRec p L u = σ := by
  obtain ⟨x, rfl⟩ := abRec_surjective (p := p) L σ
  set n := f p K L
  have hn : 0 < n := f_pos
  have hnL : unramifiedOfDegree p K Ω n ≤ L := unramifiedOfDegree_le_of_f_eq L rfl
  have h1 : resHom hnL (abRec p L x) = 1 := by
    rw [resHom_eq_iff]
    intro y
    have := hσ (inclusion hnL y) (unramifiedOfDegree_le_maxUnramified p K Ω n y.2)
    rw [this]; rfl
  rw [resHom_abRec_of_le L _ hnL, abRec_eq_cycRec, cycRec_unramified hn,
    ← orderOf_dvd_iff_zpow_eq_one, orderOf_frob, finrank_unramifiedOfDegree p K Ω hn] at h1
  obtain ⟨k, hk⟩ := h1
  have hπ := uniformizer_spec (p := p) (K := L)
  set y : Kˣ := Units.map (Algebra.norm K : L →* K) (Units.mk0 _ hπ.ne_zero)
  have hy : v p (y : K) = n := by
    change v p (Algebra.norm K (uniformizer p L)) = n
    rw [v_norm hπ.ne_zero, hπ, mul_one]
  have hyN : abRec p L y = 1 := by
    rw [← MonoidHom.mem_ker, ker_abRec]
    exact ⟨_, rfl⟩
  refine ⟨x * y ^ (-k), ?_, ?_⟩
  · rw [Units.val_mul, Units.val_zpow_eq_zpow_val, v_mul x.ne_zero (zpow_ne_zero _ y.ne_zero),
      v_zpow y.ne_zero, hy, hk]
    ring
  · rw [map_mul, map_zpow, hyN, one_zpow, mul_one]

end PadicField

end


-- LCReciprocityFrobLiftPow
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file Reciprocity/FrobLiftPow.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# Neukirch's formula for Frobenius lifts of higher degree

For `τ ∈ Gal(D/K)` acting on `K_s` as `Frob^k` and with fixed field `Σ` of inertia degree `k`,
`cycRec L (N_{Σ/K} π) = τ|_L` for every uniformiser `π` of `Σ`
(`PadicField.cycRec_norm_frobLift_pow`), provided `s` is divisible by the degree of the level
`(cycEmb L).level k`.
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

/-- **Neukirch's formula for Frobenius lifts of degree `k`** at an adapted level. -/
theorem rho_norm_frobLift_pow (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] {N : ℕ} (hΛ : Λ.Adapted L N) {k : ℕ} (hk : 0 < k)
    (hkM : Module.finrank K Λ.M * k ∣ Λ.t) (hkL : Module.finrank K L * k ∣ Λ.t)
    (D : IntermediateField K Ω) [FiniteDimensional K D] [IsGalois K D] (hLD : L ≤ D)
    (hUD : Λ.U ≤ D) (τ : D ≃ₐ[K] D) (hτ : resHom hUD τ = frob Λ.isUnramified_U ^ k)
    (hf : f p K (fixedField (Subgroup.zpowers τ)) = k)
    (π : fixedField (Subgroup.zpowers τ)) (hπ : v p π = 1) (hπ0 : Algebra.norm K π ≠ 0) :
    resHom hΛ.le_F (Λ.rho (Units.mk0 _ hπ0)) = resHom hLD τ := by
  obtain ⟨A, hA⟩ : ∃ A, A = L ⊔ Λ.U := ⟨_, rfl⟩
  haveI : FiniteDimensional K A := hA ▸ inferInstance
  haveI : IsGalois K A := hA ▸ inferInstance
  have hLA : L ≤ A := hA ▸ le_sup_left
  have hUA : Λ.U ≤ A := hA ▸ le_sup_right
  have hAD : A ≤ D := hA ▸ sup_le hLD hUD
  have hAF : A ≤ Λ.F := hA ▸ sup_le hΛ.le_F Λ.U_le
  have hkt : k ∣ Λ.t := (Dvd.intro_left _ rfl).trans hkM
  set τA := resHom hAD τ
  have hτA : resHom hUA τA = frob Λ.isUnramified_U ^ k := by
    rw [resHom_trans]; exact hτ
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
  -- `K_k ⊆ Fix(τ_A)`
  have hkS : k ∣ f p K (fixedField (Subgroup.zpowers τA)) := by
    have hkU : unramifiedOfDegree p K Ω k ≤ Λ.U := unramifiedOfDegree_le_of_dvd Λ.pos.ne' hkt
    let κ : unramifiedOfDegree p K Ω k →ₐ[K] fixedField (Subgroup.zpowers τA) :=
      { toFun := fun x ↦ ⟨inclusion hUA (inclusion hkU x), by
          rintro ⟨_, i, rfl⟩
          refine zpow_apply_eq_of_apply_eq ?_ i
          apply Subtype.ext
          have h2 := resHom_apply hUA τA (inclusion hkU x)
          have h3 : (frob Λ.isUnramified_U ^ k) (inclusion hkU x) = inclusion hkU x :=
            frob_pow_apply_of_mem hk hkt Λ.pos (inclusion hkU x) x.2
          rw [hτA, h3] at h2
          exact h2.symm⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have h := f_dvd_of_algHom (p := p) κ
    rwa [(isUnramified_unramifiedOfDegree p K Ω k).f_eq, finrank_unramifiedOfDegree p K Ω hk] at h
  have hfA : f p K (fixedField (Subgroup.zpowers τA)) = k := by
    have h1 := f_dvd_of_algHom (p := p) j
    rw [hf] at h1
    exact Nat.dvd_antisymm h1 hkS
  obtain ⟨πS, hπS, hNπS⟩ := exists_norm_eq_of_algHom j (hfA.trans hf.symm) π hπ
  have hπS0 : Algebra.norm K πS ≠ 0 := by rw [hNπS]; exact hπ0
  have hcore := rho_norm_fixedField Λ L hΛ.pos hΛ.dvd hΛ.le hΛ.le_F A hA hLA hUA hAF hk hkM hkL
    τA hτA πS hπS hπS0
  have hu : Units.mk0 _ hπS0 = Units.mk0 _ hπ0 := Units.ext hNπS
  rw [← hu, hcore, resHom_trans]

end StdLevel

variable (p) in
/-- The unramified degree of the level `(cycEmb L).level k`. -/
noncomputable def cycDegPow (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] (k : ℕ) (hk : 0 < k) : ℕ :=
  ((cycEmb p L).level k hk).t

/-- **Neukirch's formula for `cycRec` and Frobenius lifts of degree `k`**: let `D ⊇ L ⊔ K_s` be
finite Galois, `cycDegPow L k ∣ s`, `τ ∈ Gal(D/K)` acting on `K_s` as `Frob^k` with fixed field
`Σ` of inertia degree `k`. Then `cycRec L (N_{Σ/K} π) = τ|_L` for every uniformiser `π` of
`Σ`. -/
theorem cycRec_norm_frobLift_pow (L : IntermediateField K Ω) [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] {k : ℕ} (hk : 0 < k) {s : ℕ} (hs0 : 0 < s)
    (hs : cycDegPow p L k hk ∣ s) (D : IntermediateField K Ω) [FiniteDimensional K D]
    [IsGalois K D] (hLD : L ≤ D) (hsD : unramifiedOfDegree p K Ω s ≤ D) (τ : D ≃ₐ[K] D)
    (hτ : resHom hsD τ = frobT p K Ω s ^ k) (hf : f p K (fixedField (Subgroup.zpowers τ)) = k)
    (π : fixedField (Subgroup.zpowers τ)) (hπ : v p π = 1) (hπ0 : Algebra.norm K π ≠ 0) :
    cycRec p L (Units.mk0 _ hπ0) = resHom hLD τ := by
  set E := cycEmb p L
  set Λ := E.level k hk
  have hΛ := E.level_adapted k hk
  have hUs : Λ.U ≤ unramifiedOfDegree p K Ω s := unramifiedOfDegree_le_of_dvd hs0.ne' hs
  have hτU : resHom (hUs.trans hsD) τ = frob Λ.isUnramified_U ^ k := by
    rw [← resHom_trans hUs hsD, hτ, map_pow]
    congr 1
    exact resHom_frobT Λ.pos hs0 hUs
  have hkM : Module.finrank K Λ.M * k ∣ Λ.t := by
    change Module.finrank K E.M * k ∣ Module.finrank K E.M * (E.s * (E.s.factorial * k))
    exact Nat.mul_dvd_mul_left _ ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  rw [cycRec_eq_of_adapted L Λ hΛ ((dvd_mul_right _ _).trans (E.dvd_level_t k hk))]
  exact StdLevel.rho_norm_frobLift_pow Λ L hΛ hk hkM (E.dvd_level_t k hk) D hLD (hUs.trans hsD)
    τ hτU hf π hπ hπ0

end PadicField

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω]
  [IsAlgClosed Ω]

/-- `cycRec_norm_frobLift_pow` for an arbitrary unit `y` with `y = N_{Σ/K} π`. -/
theorem cycRec_norm_frobLift_pow' (L : IntermediateField K Ω) [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] {k : ℕ} (hk : 0 < k) {s : ℕ} (hs0 : 0 < s)
    (hs : cycDegPow p L k hk ∣ s) (D : IntermediateField K Ω) [FiniteDimensional K D]
    [IsGalois K D] (hLD : L ≤ D) (hsD : unramifiedOfDegree p K Ω s ≤ D) (τ : D ≃ₐ[K] D)
    (hτ : resHom hsD τ = frobT p K Ω s ^ k) (hf : f p K (fixedField (Subgroup.zpowers τ)) = k)
    (π : fixedField (Subgroup.zpowers τ)) (hπ : v p π = 1) (y : Kˣ)
    (hy : (y : K) = Algebra.norm K π) : cycRec p L y = resHom hLD τ := by
  have hπ0 : Algebra.norm K π ≠ 0 := hy ▸ y.ne_zero
  have : y = Units.mk0 _ hπ0 := Units.ext hy
  rw [this]
  exact cycRec_norm_frobLift_pow L hk hs0 hs D hLD hsD τ hτ hf π hπ hπ0

end PadicField

end


-- LCReciprocityBaseChange
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file Reciprocity/BaseChange.lean.
Local changes include the imports, Lean syntax and proofs.
-/



set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# Unramified extensions under base change

Let `K' ⊆ Ω` be a finite extension of `K` with inertia degree `f' = f(K'/K)`; we use `K'` as a
new base field.

* `PadicField.unramifiedOfDegree_le_baseChange`: `K_{f' m} ⊆ K'_m`;
* `PadicField.resHom_frob_baseChange`: an automorphism acting on `K'_m` as the Frobenius of
  `K'` acts on `K_{f' m}` as `Frob_K ^ f'`.
-/

set_option linter.unusedSectionVars false

open IntermediateField Polynomial

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω]
  [IsAlgClosed Ω]
include hp in
/-- Every finite `E ⊆ Ω` lies in a finite Galois extension `D ⊆ Ω` of `K`. -/
theorem exists_isGalois_le (E : IntermediateField K Ω) [FiniteDimensional K E] :
    ∃ D : IntermediateField K Ω, FiniteDimensional K D ∧ IsGalois K D ∧ E ≤ D := by
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let b := Module.finBasis K E
  have hint : ∀ i, IsIntegral K (b i : Ω) := fun i ↦ (IsIntegral.of_finite K (b i)).map E.val
  set P : K[X] := ∏ i, minpoly K (b i : Ω)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ minpoly.ne_zero (hint i)
  set D := adjoin K (P.rootSet Ω)
  haveI : IsSplittingField K D P := adjoin_rootSet_isSplittingField (IsAlgClosed.splits_codomain _)
  haveI : FiniteDimensional K D := IsSplittingField.finiteDimensional D P
  haveI : Normal K D := Normal.of_isSplittingField P
  have hb : ∀ i, (b i : Ω) ∈ D := fun i ↦ subset_adjoin _ _ ((mem_rootSet_of_ne hP).2 (by
    rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval K _)))
  refine ⟨D, inferInstance, ⟨⟩, fun y hy ↦ ?_⟩
  have h2 := congrArg (fun z : E ↦ (z : Ω)) (b.sum_repr ⟨y, hy⟩)
  simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] at h2
  rw [← h2]
  exact D.sum_mem fun i _ ↦ D.smul_mem (hb i)

variable (K' : IntermediateField K Ω) [FiniteDimensional K K']

theorem q_baseChange : q p K' = q p K ^ f p K K' := q_eq_pow_f

/-- `K_{f' m} ⊆ K'_m`. -/
theorem unramifiedOfDegree_le_baseChange {m : ℕ} (hm : 0 < m) :
    unramifiedOfDegree p K Ω (f p K K' * m) ≤
      (unramifiedOfDegree p K' Ω m).restrictScalars K := by
  have hfm : 0 < f p K K' * m := Nat.mul_pos f_pos hm
  rw [unramifiedOfDegree_def p K Ω]
  refine adjoin_le_iff.2 fun x hx ↦ ?_
  rw [SetLike.mem_coe, mem_restrictScalars]
  rw [mem_rootSet_X_pow_sub_X (one_lt_q_pow hfm)] at hx
  refine mem_unramifiedOfDegree_of_pow_eq hm ?_
  rwa [q_baseChange, ← pow_mul]

/-- On roots of `X^(q^(f' m)) - X`, the Frobenius of `K'_m` acts as `x ↦ x ^ (q ^ f')`. -/
theorem frob_baseChange_apply {m : ℕ} (hm : 0 < m) (x : unramifiedOfDegree p K' Ω m)
    (hx : (x : Ω) ^ q p K ^ (f p K K' * m) = x) :
    (frobT p K' Ω m x : Ω) = (x : Ω) ^ q p K ^ f p K K' := by
  rw [frobT, frob_unramifiedOfDegree_apply hm x (by rwa [q_baseChange, ← pow_mul]),
    q_baseChange, IntermediateField.coe_pow]

/-- `Frob_K ^ k` acts on roots of `X^(q^n) - X` as `x ↦ x ^ (q ^ k)`. -/
theorem frobT_pow_apply_of_pow_eq {n : ℕ} (hn : 0 < n) (k : ℕ) (x : unramifiedOfDegree p K Ω n)
    (hx : (x : Ω) ^ q p K ^ n = x) :
    ((frobT p K Ω n ^ k) x : Ω) = (x : Ω) ^ q p K ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hy : (((frobT p K Ω n ^ k) x : unramifiedOfDegree p K Ω n) : Ω) ^ q p K ^ n =
        ((frobT p K Ω n ^ k) x : Ω) := by
      rw [ih, ← pow_mul, mul_comm, pow_mul, hx]
    rw [pow_succ', AlgEquiv.mul_apply, frobT, frob_unramifiedOfDegree_apply hn _ hy]
    rw [IntermediateField.coe_pow, ih, ← pow_mul, ← pow_succ]

/-- `K'_m = K' ⊔ K_{f' m}` (as extensions of `K`). -/
theorem restrictScalars_unramifiedOfDegree {m : ℕ} (hm : 0 < m) :
    (unramifiedOfDegree p K' Ω m).restrictScalars K =
      K' ⊔ unramifiedOfDegree p K Ω (f p K K' * m) := by
  have hfm : 0 < f p K K' * m := Nat.mul_pos f_pos hm
  rw [unramifiedOfDegree_def p K' Ω, restrictScalars_adjoin_eq_sup,
    unramifiedOfDegree_def p K Ω]
  congr 2
  ext x
  rw [mem_rootSet_X_pow_sub_X (one_lt_q_pow hm), mem_rootSet_X_pow_sub_X (one_lt_q_pow hfm),
    q_baseChange, ← pow_mul]

/-- An automorphism of `D ⊇ K'` over `K'`, viewed as an automorphism over `K`. -/
noncomputable def autRestrict {D : IntermediateField K Ω} (h : K' ≤ D)
    (τ : extendScalars h ≃ₐ[K'] extendScalars h) : D ≃ₐ[K] D :=
  τ.restrictScalars K

theorem autRestrict_apply {D : IntermediateField K Ω} (h : K' ≤ D)
    (τ : extendScalars h ≃ₐ[K'] extendScalars h) (x : D) :
    ((autRestrict K' h τ x : D) : Ω) = ((τ x : extendScalars h) : Ω) := rfl

/-- An automorphism acting on `K'_m` as the Frobenius of `K'` acts on `K_{f' m}` as
`Frob_K ^ f'`. -/
theorem resHom_frob_baseChange {D : IntermediateField K Ω} (h : K' ≤ D) {m : ℕ} (hm : 0 < m)
    (hmD : unramifiedOfDegree p K' Ω m ≤ extendScalars h)
    (hKD : unramifiedOfDegree p K Ω (f p K K' * m) ≤ D)
    (τ : extendScalars h ≃ₐ[K'] extendScalars h) (hτ : resHom hmD τ = frobT p K' Ω m) :
    resHom hKD (autRestrict K' h τ) = frobT p K Ω (f p K K' * m) ^ f p K K' := by
  have hfm : 0 < f p K K' * m := Nat.mul_pos f_pos hm
  rw [resHom_eq_iff]
  let φ₁ : unramifiedOfDegree p K Ω (f p K K' * m) →ₐ[K] Ω :=
    D.val.comp ((autRestrict K' h τ).toAlgHom.comp (inclusion hKD))
  let φ₂ : unramifiedOfDegree p K Ω (f p K K' * m) →ₐ[K] Ω :=
    (unramifiedOfDegree p K Ω (f p K K' * m)).val.comp
      (frobT p K Ω (f p K K' * m) ^ f p K K').toAlgHom
  have key : φ₁ = φ₂ := by
    refine algHom_ext_of_eq_adjoin K (unramifiedOfDegree_def p K Ω _) fun z hz ↦ ?_
    rw [mem_rootSet_X_pow_sub_X (one_lt_q_pow hfm)] at hz
    have hzK : z ∈ unramifiedOfDegree p K Ω (f p K K' * m) :=
      mem_unramifiedOfDegree_of_pow_eq hfm hz
    have hzK' : z ∈ unramifiedOfDegree p K' Ω m := unramifiedOfDegree_le_baseChange K' hm hzK
    simp only [φ₁, φ₂, AlgHom.comp_apply, coe_val, AlgEquiv.coe_algHom]
    have h1 := resHom_apply hmD τ ⟨z, hzK'⟩
    rw [hτ, frob_baseChange_apply K' hm _ hz] at h1
    rw [frobT_pow_apply_of_pow_eq hfm _ ⟨z, hzK⟩ hz]
    exact h1.symm
  intro x
  exact DFunLike.congr_fun key x

end PadicField

end


-- LCReciprocityNormCompat
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file Reciprocity/NormCompat.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# Compatibility of reciprocity with norms

Let `K' ⊆ Ω` be a finite (not necessarily Galois) extension of `K`. For a cyclic `E/K`, the
compositum `E K'` is cyclic over `K'` (`PadicField.baseChange`), and for `x ∈ K'ˣ`
`cycRec_{K'} (E K') x |_E = cycRec_K E (N_{K'/K} x)` (`PadicField.cycRec_baseChange`).

Proof: both sides are homomorphisms `K'ˣ → Gal(E/K)` trivial on `N_{E K'/K'}`; they agree on the
Neukirch values `N_{Σ/K'} π` of Frobenius lifts `τ` over `K'`, since `τ`, viewed over `K`, is a
Frobenius lift of degree `f(K'/K)` with the same fixed field `Σ`; and these values generate
modulo the norm group.
-/

set_option linter.unusedSectionVars false

open IntermediateField


namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω]
  [IsAlgClosed Ω]
variable (K' : IntermediateField K Ω) [FiniteDimensional K K']

/-- The norm `K'ˣ → Kˣ`. -/
noncomputable abbrev normU : K'ˣ →* Kˣ := Units.map (Algebra.norm K : K' →* K)

section BaseChange

variable (E : IntermediateField K Ω)

/-- The compositum `E K'`, as an extension of `K'` (irreducible, to keep unification cheap). -/
noncomputable irreducible_def baseChange : IntermediateField K' Ω :=
  extendScalars (le_sup_right : K' ≤ E ⊔ K')

theorem mem_baseChange {x : Ω} : x ∈ baseChange K' E ↔ x ∈ E ⊔ K' := by
  rw [baseChange_def]; exact Iff.rfl

theorem restrictScalars_baseChange : (baseChange K' E).restrictScalars K = E ⊔ K' := by
  ext x; rw [mem_restrictScalars, mem_baseChange]

theorem le_baseChange : E ≤ (baseChange K' E).restrictScalars K := by
  rw [restrictScalars_baseChange]; exact le_sup_left

theorem le_baseChange' : K' ≤ (baseChange K' E).restrictScalars K := by
  rw [restrictScalars_baseChange]; exact le_sup_right

variable [FiniteDimensional K E]

instance baseChange_finiteDimensional_K : FiniteDimensional K (baseChange K' E) := by
  rw [baseChange_def]
  exact (inferInstance : FiniteDimensional K (E ⊔ K' : IntermediateField K Ω))

instance baseChange_finiteDimensional : FiniteDimensional K' (baseChange K' E) :=
  FiniteDimensional.right K K' (baseChange K' E)

variable [IsGalois K E]

/-- `E K' / K'` is Galois (for any finite `K'/K`). -/
instance baseChange_isGalois : IsGalois K' (baseChange K' E) := by
  obtain ⟨P, hP⟩ := Normal.exists_isSplittingField K E
  have halg : ∀ x ∈ P.rootSet Ω, IsAlgebraic K x := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := Polynomial.mem_rootSet'.1 hx
    exact ⟨P, fun h ↦ h1 (by simp [h]), h2⟩
  have hE : adjoin K (P.rootSet Ω) = E := by
    apply IntermediateField.toSubalgebra_injective
    rw [adjoin_algebraic_toSubalgebra halg,
      Polynomial.IsSplittingField.adjoin_rootSet_eq_range E P E.val, IntermediateField.range_val]
  have h1 : (baseChange K' E).restrictScalars K =
      (adjoin K' (P.rootSet Ω)).restrictScalars K := by
    rw [restrictScalars_baseChange, restrictScalars_adjoin_eq_sup, hE, sup_comm]
  have h2 : baseChange K' E = adjoin K' (P.rootSet Ω) := restrictScalars_injective K h1
  have h3 : P.rootSet Ω = (P.map (algebraMap K K')).rootSet Ω := by
    ext x
    rw [Polynomial.mem_rootSet', Polynomial.mem_rootSet', Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq, Polynomial.aeval_map_algebraMap]
  haveI : Polynomial.IsSplittingField K' (adjoin K' (P.rootSet Ω)) (P.map (algebraMap K K')) := by
    rw [h3]
    exact adjoin_rootSet_isSplittingField (IsAlgClosed.splits_codomain _)
  haveI : Normal K' (adjoin K' (P.rootSet Ω)) :=
    Normal.of_isSplittingField (P.map (algebraMap K K'))
  haveI : Algebra.IsSeparable K' (adjoin K' (P.rootSet Ω)) := by
    rw [isSeparable_adjoin_iff_isSeparable]
    intro x hx
    have hxE : x ∈ E := hE ▸ subset_adjoin K _ hx
    apply IsSeparable.tower_top K' (F := K)
    change Polynomial.Separable (minpoly K (E.val ⟨x, hxE⟩))
    rw [minpoly.algHom_eq E.val E.val.injective]
    exact Algebra.IsSeparable.isSeparable K _
  rw [h2]
  exact ⟨⟩

section Galois

variable [IsGalois K K']

instance baseChange_isGalois_K : IsGalois K (baseChange K' E) := by
  rw [baseChange_def]
  exact (inferInstance : IsGalois K (E ⊔ K' : IntermediateField K Ω))

instance baseChange_normal_K : Normal K ((baseChange K' E).restrictScalars K) :=
  (inferInstance : Normal K (baseChange K' E))

end Galois

/-- Restriction `Gal(E K'/K') → Gal(E/K)`. -/
noncomputable def resBaseChange :
    (baseChange K' E ≃ₐ[K'] baseChange K' E) →* (E ≃ₐ[K] E) :=
  (resHom (le_baseChange K' E)).comp
    { toFun := fun σ ↦
        (σ.restrictScalars K : (baseChange K' E).restrictScalars K ≃ₐ[K] _)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

theorem resBaseChange_apply (σ : baseChange K' E ≃ₐ[K'] baseChange K' E) (y : E) :
    (resBaseChange K' E σ y : Ω) = (σ ⟨y, le_baseChange K' E y.2⟩ : Ω) :=
  resHom_apply _ _ y

theorem resBaseChange_injective : Function.Injective (resBaseChange K' E) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  set F := lift (fixedField (Subgroup.zpowers σ))
  have hEF : E ≤ F.restrictScalars K := fun y hy ↦ by
    change (⟨y, le_baseChange K' E hy⟩ : baseChange K' E).1 ∈ F
    refine (mem_lift _).2 ?_
    have h1 := resBaseChange_apply K' E σ ⟨y, hy⟩
    rw [hσ, AlgEquiv.one_apply] at h1
    rintro ⟨_, i, rfl⟩
    exact zpow_apply_eq_of_apply_eq (Subtype.ext h1.symm) i
  have hK'F : K' ≤ F.restrictScalars K := fun y hy ↦ F.algebraMap_mem ⟨y, hy⟩
  ext a
  have ha : (a : Ω) ∈ F := sup_le hEF hK'F ((mem_baseChange K' E).1 a.2)
  rw [AlgEquiv.one_apply]
  exact congrArg Subtype.val ((mem_lift a).1 ha ⟨σ, Subgroup.mem_zpowers σ⟩)

instance baseChange_isCyclic [IsCyclic (E ≃ₐ[K] E)] :
    IsCyclic (baseChange K' E ≃ₐ[K'] baseChange K' E) :=
  isCyclic_of_injective _ (resBaseChange_injective K' E)

end BaseChange

section Main

variable (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
  [IsCyclic (E ≃ₐ[K] E)]

/-- The fixed field of `τ` over `K'` agrees with the fixed field of `τ` over `K`. -/
noncomputable def fixedFieldEquiv {D : IntermediateField K Ω} (h : K' ≤ D)
    (τ : extendScalars h ≃ₐ[K'] extendScalars h) :
    fixedField (Subgroup.zpowers τ) ≃ₐ[K] fixedField (Subgroup.zpowers (autRestrict K' h τ)) :=
  AlgEquiv.ofBijective
    { toFun := fun a ↦ ⟨a.1, by
        have ha : autRestrict K' h τ a.1 = a.1 := a.2 ⟨τ, Subgroup.mem_zpowers τ⟩
        rintro ⟨_, i, rfl⟩
        exact zpow_apply_eq_of_apply_eq ha i⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
    ⟨fun a b hab ↦ by
        apply Subtype.ext; apply Subtype.ext
        exact congrArg (fun z ↦ ((z.1 : extendScalars h) : Ω)) hab,
      fun b ↦ ⟨⟨b.1, by
        have hb : τ b.1 = b.1 := b.2 ⟨autRestrict K' h τ, Subgroup.mem_zpowers _⟩
        rintro ⟨_, i, rfl⟩
        exact zpow_apply_eq_of_apply_eq hb i⟩, rfl⟩⟩

theorem f_fixedField_autRestrict {D : IntermediateField K Ω} (h : K' ≤ D)
    [FiniteDimensional K D] [FiniteDimensional K' (extendScalars h)]
    (τ : extendScalars h ≃ₐ[K'] extendScalars h) :
    f p K (fixedField (Subgroup.zpowers (autRestrict K' h τ))) =
      f p K K' * f p K' (fixedField (Subgroup.zpowers τ)) := by
  haveI : IsScalarTower ℚ_[p] K (fixedField (Subgroup.zpowers τ)) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply ℚ_[p] K' (fixedField (Subgroup.zpowers τ)),
        IsScalarTower.algebraMap_apply K K' (fixedField (Subgroup.zpowers τ)),
        IsScalarTower.algebraMap_apply ℚ_[p] K K']
  rw [← f_eq_of_algEquiv (fixedFieldEquiv K' h τ), f_mul_f]

theorem v_fixedFieldEquiv {D : IntermediateField K Ω} (h : K' ≤ D)
    [FiniteDimensional K D] [FiniteDimensional K' (extendScalars h)]
    (τ : extendScalars h ≃ₐ[K'] extendScalars h) (a : fixedField (Subgroup.zpowers τ)) :
    v p (fixedFieldEquiv K' h τ a) = v p a := by
  haveI : IsScalarTower ℚ_[p] K (fixedField (Subgroup.zpowers τ)) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply ℚ_[p] K' (fixedField (Subgroup.zpowers τ)),
        IsScalarTower.algebraMap_apply K K' (fixedField (Subgroup.zpowers τ)),
        IsScalarTower.algebraMap_apply ℚ_[p] K K']
  exact v_algEquiv _ a

theorem norm_fixedFieldEquiv {D : IntermediateField K Ω} (h : K' ≤ D)
    [FiniteDimensional K D] [FiniteDimensional K' (extendScalars h)]
    (τ : extendScalars h ≃ₐ[K'] extendScalars h) (a : fixedField (Subgroup.zpowers τ)) :
    Algebra.norm K (fixedFieldEquiv K' h τ a) = Algebra.norm K (Algebra.norm K' a) := by
  haveI : Module.Free K' (fixedField (Subgroup.zpowers τ)) := Module.Free.of_divisionRing _ _
  rw [Algebra.norm_eq_of_algEquiv, Algebra.norm_norm]

/-- Norms from `E K'` to `K'` have norms to `K` in `N_{E/K} Eˣ`. -/
theorem normU_mem_normGroup (z : K'ˣ) (hz : z ∈ normGroup K' (baseChange K' E)) :
    normU K' z ∈ normGroup K E := by
  haveI : Module.Free K' (baseChange K' E) := Module.Free.of_divisionRing _ _
  obtain ⟨w, hw⟩ := (mem_normGroup_iff).1 hz
  let ι : E →ₐ[K] baseChange K' E :=
    { toFun := fun y ↦ ⟨y, le_baseChange K' E y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  refine normGroup_le_of_algHom ι ((mem_normGroup_iff).2 ⟨w, ?_⟩)
  change Algebra.norm K ((w : baseChange K' E)) = Algebra.norm K (z : K')
  rw [← hw, Algebra.norm_norm]

/-- Neukirch values of Frobenius lifts over `K'` (auxiliary for `cycRec_baseChange`). -/
theorem exists_norm_frobLift_baseChange {D : IntermediateField K Ω} [FiniteDimensional K D]
    [IsGalois K D] (hK'D : K' ≤ D) (hED : E ≤ D)
    (hfin : FiniteDimensional K' (extendScalars hK'D)) (hgal : IsGalois K' (extendScalars hK'D))
    {s : ℕ} (hs : 0 < s) (hsdef : f p K' (extendScalars hK'D) = s)
    (hKs : unramifiedOfDegree p K' Ω s ≤ extendScalars hK'D)
    (hdeg₁ : cycDeg p (baseChange K' E) ∣ s)
    (hdeg : cycDegPow p E (f p K K') f_pos ∣ f p K K' * s)
    (τ₁ : extendScalars hK'D ≃ₐ[K'] extendScalars hK'D) (hτ₁ : resHom hKs τ₁ = frobT p K' Ω s) :
    ∃ y : K'ˣ, cycRec p (baseChange K' E) y =
        resHom (fun _ hy ↦ (sup_le hED hK'D : E ⊔ K' ≤ D) ((mem_baseChange K' E).1 hy) :
          baseChange K' E ≤ _) τ₁ ∧
      cycRec p E (normU K' y) = resBaseChange K' E (cycRec p (baseChange K' E) y) := by
  have hE₁D₁ : baseChange K' E ≤ extendScalars hK'D :=
    fun y hy ↦ (sup_le hED hK'D : E ⊔ K' ≤ D) ((mem_baseChange K' E).1 hy)
  have h3 : ∀ τ : extendScalars hK'D ≃ₐ[K'] extendScalars hK'D,
      resHom hED (autRestrict K' hK'D τ) = resBaseChange K' E (resHom hE₁D₁ τ) := by
    intro τ
    ext z
    rw [resBaseChange_apply, resHom_apply, resHom_apply]
    rfl
  haveI := hfin
  haveI := hgal
  set f' := f p K K'
  have hf' : 0 < f' := f_pos
  have hKfsD : unramifiedOfDegree p K Ω (f' * s) ≤ D := fun y hy ↦
    hKs (unramifiedOfDegree_le_baseChange K' hs hy)
  have hf₁ := f_fixedField_frobLift hs hsdef hKs τ₁ hτ₁
  set Fx := fixedField (Subgroup.zpowers τ₁)
  haveI : Module.Free K' Fx := Module.Free.of_divisionRing _ _
  have hπ := uniformizer_spec (p := p) (K := Fx)
  have hπ0 : Algebra.norm K' (uniformizer p Fx) ≠ 0 := Algebra.norm_ne_zero_iff.2 hπ.ne_zero
  have h1 := @cycRec_norm_frobLift p _ K' _ _ _ Ω _ _ _ _ _ (baseChange K' E)
    (baseChange_finiteDimensional K' E) (baseChange_isGalois K' E) (baseChange_isCyclic K' E)
    s hs hdeg₁ _ hfin hgal hE₁D₁ hKs τ₁ hτ₁ hf₁ _ hπ hπ0
  refine ⟨Units.mk0 _ hπ0, h1, ?_⟩
  -- over `K`
  have hτK : resHom hKfsD (autRestrict K' hK'D τ₁) = frobT p K Ω (f' * s) ^ f' :=
    resHom_frob_baseChange K' hK'D hs hKs hKfsD τ₁ hτ₁
  have hfK : f p K (fixedField (Subgroup.zpowers (autRestrict K' hK'D τ₁))) = f' := by
    rw [f_fixedField_autRestrict K' hK'D τ₁, hf₁, mul_one]
  have hπ' : v p (fixedFieldEquiv K' hK'D τ₁ (uniformizer p Fx)) = 1 := by
    rw [v_fixedFieldEquiv]; exact hπ
  have hNπ' : Algebra.norm K (fixedFieldEquiv K' hK'D τ₁ (uniformizer p Fx)) =
      Algebra.norm K (Algebra.norm K' (uniformizer p Fx)) := by
    rw [norm_fixedFieldEquiv]
  have h2 := cycRec_norm_frobLift_pow' E hf' (Nat.mul_pos hf' hs) hdeg D hED hKfsD _ hτK hfK _
    hπ' (normU K' (Units.mk0 _ hπ0)) hNπ'.symm
  exact h2.trans ((h3 τ₁).trans (congrArg (resBaseChange K' E) h1.symm))

set_option maxHeartbeats 1000000 in
-- The proof unifies reciprocity maps over the bases `K` and `K'`, whose definitions are expensive
-- to unfold; this exceeds the default heartbeat limit.
/-- **Norm compatibility of the cyclic reciprocity maps**: for `x ∈ K'ˣ`,
`cycRec_{K'} (E K') x |_E = cycRec_K E (N_{K'/K} x)`. -/
theorem cycRec_baseChange (x : K'ˣ) :
    resBaseChange K' E (cycRec p (baseChange K' E) x) = cycRec p E (normU K' x) := by
  classical
  set f' := f p K K'
  have hf' : 0 < f' := f_pos
  obtain ⟨φ, hφ⟩ : ∃ φ : K'ˣ →* (E ≃ₐ[K] E),
      φ = (resBaseChange K' E).comp (cycRec p (baseChange K' E)) := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K'ˣ →* (E ≃ₐ[K] E), ψ = (cycRec p E).comp (normU K') := ⟨_, rfl⟩
  suffices hφψ : φ = ψ by
    have := DFunLike.congr_fun hφψ x
    rw [hφ, hψ] at this
    exact this
  haveI : Module.Free K' (baseChange K' E) := Module.Free.of_divisionRing _ _
  have hN₁ := @cycRec_norm_frobLift p _ K' _ _ _ Ω _ _ _ _ _ (baseChange K' E) _ _ _
  have hker₁ := cycRec_eq_one_iff (p := p) (K := K') (Ω := Ω) (baseChange K' E)
  have hcyc₁ := cycDeg_pos (p := p) (K := K') (Ω := Ω) (baseChange K' E)
  -- the Frobenius-lift data
  set s₀ := cycDeg p (baseChange K' E) * cycDegPow p E f' hf'
  have hs₀ : 0 < s₀ := Nat.mul_pos hcyc₁ (StdLevel.pos _)
  obtain ⟨K'', hK''fin, hK''gal, hK'K''⟩ := exists_isGalois_le (p := p) K'
  obtain ⟨D, hDdef⟩ : ∃ D, D = E ⊔ (K'' ⊔ unramifiedOfDegree p K Ω (f' * s₀)) := ⟨_, rfl⟩
  haveI : FiniteDimensional K D := hDdef ▸ inferInstance
  haveI : IsGalois K D := hDdef ▸ inferInstance
  have hK'D : K' ≤ D := hK'K''.trans (hDdef ▸ le_sup_left.trans le_sup_right)
  have hED : E ≤ D := hDdef ▸ le_sup_left
  haveI : FiniteDimensional K (extendScalars hK'D) := (inferInstance : FiniteDimensional K D)
  haveI : FiniteDimensional K' (extendScalars hK'D) :=
    FiniteDimensional.right K K' (extendScalars hK'D)
  haveI : IsGalois K (extendScalars hK'D) := (inferInstance : IsGalois K D)
  haveI : IsGalois K' (extendScalars hK'D) :=
    IsGalois.tower_top_of_isGalois K K' (extendScalars hK'D)
  obtain ⟨s, hsdef⟩ : ∃ s, s = f p K' (extendScalars hK'D) := ⟨_, rfl⟩
  have hs : 0 < s := hsdef ▸ f_pos
  have hKs : unramifiedOfDegree p K' Ω s ≤ extendScalars hK'D :=
    unramifiedOfDegree_le_of_f_eq (extendScalars hK'D) hsdef.symm
  have hs₀s : s₀ ∣ s := by
    have h1 : unramifiedOfDegree p K' Ω s₀ ≤ (extendScalars hK'D) := by
      intro y hy
      have : y ∈ (unramifiedOfDegree p K' Ω s₀).restrictScalars K := hy
      rw [restrictScalars_unramifiedOfDegree K' hs₀] at this
      change y ∈ D
      rw [hDdef]
      exact (sup_le_sup_right hK'K'' _ |>.trans
        (le_sup_right : K'' ⊔ unramifiedOfDegree p K Ω (f' * s₀) ≤ _)) this
    have := f_dvd_f_of_le (p := p) h1
    rwa [(isUnramified_unramifiedOfDegree p K' Ω s₀).f_eq,
      finrank_unramifiedOfDegree p K' Ω hs₀, ← hsdef] at this
  have hE₁D₁ : baseChange K' E ≤ (extendScalars hK'D) := fun y hy ↦
    (sup_le hED hK'D : E ⊔ K' ≤ D) ((mem_baseChange K' E).1 hy)
  have hKfsD : unramifiedOfDegree p K Ω (f' * s) ≤ D := fun y hy ↦
    hKs (unramifiedOfDegree_le_baseChange K' hs hy)
  have key : ∀ τ₁ : extendScalars hK'D ≃ₐ[K'] extendScalars hK'D,
      resHom hKs τ₁ = frobT p K' Ω s →
      ∃ y : K'ˣ, cycRec p (baseChange K' E) y = resHom hE₁D₁ τ₁ ∧ ψ y = φ y := by
    intro τ₁ hτ₁
    obtain ⟨y, h1, h2⟩ := exists_norm_frobLift_baseChange K' E hK'D hED inferInstance
      inferInstance hs hsdef.symm hKs
      ((dvd_mul_right _ _).trans hs₀s) ((dvd_mul_left _ _).trans (hs₀s.trans (dvd_mul_left _ _)))
      τ₁ hτ₁
    refine ⟨y, h1, ?_⟩
    subst hφ hψ
    exact h2
  -- the subgroup where `φ` and `ψ` agree
  have hker : (cycRec p (baseChange K' E)).ker ≤ MonoidHom.eqLocus φ ψ := by
    intro z hz
    rw [MonoidHom.mem_ker, hker₁] at hz
    subst hφ hψ
    change resBaseChange K' E (cycRec p (baseChange K' E) z) = cycRec p E (normU K' z)
    exact (congrArg (resBaseChange K' E) ((hker₁ z).2 hz)).trans ((map_one _).trans
      ((cycRec_eq_one_iff E _).2 (normU_mem_normGroup K' E z hz)).symm)
  -- the Frobenius lifts generate
  have hrange : ∀ σ : baseChange K' E ≃ₐ[K'] baseChange K' E,
      ∃ h ∈ MonoidHom.eqLocus φ ψ, cycRec p (baseChange K' E) h = σ := by
    intro σ
    obtain ⟨φ₀, hφ₀⟩ := resHom_surjective hKs (frobT p K' Ω s)
    obtain ⟨g, rfl⟩ := resHom_surjective hE₁D₁ σ
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1
      ((zpowers_frob (isUnramified_unramifiedOfDegree p K' Ω s)).symm ▸ Subgroup.mem_top
        (resHom hKs g))
    obtain ⟨a, ha⟩ : ∃ a, a = g * φ₀ ^ (-j) * φ₀ := ⟨_, rfl⟩
    have h1 : resHom hKs a = frobT p K' Ω s := by
      rw [ha, map_mul, map_mul, map_zpow, hφ₀, ← hj, zpow_neg, mul_inv_cancel, one_mul]
    have hg : g = a * φ₀⁻¹ * φ₀ ^ j := by
      rw [ha, mul_inv_cancel_right, zpow_neg, inv_mul_cancel_right]
    obtain ⟨ya, hya, hya'⟩ := key a h1
    obtain ⟨yφ, hyφ, hyφ'⟩ := key φ₀ hφ₀
    refine ⟨ya * yφ⁻¹ * yφ ^ j, ?_, ?_⟩
    · exact mul_mem (mul_mem hya'.symm (inv_mem hyφ'.symm)) (zpow_mem hyφ'.symm j)
    · rw [map_mul, map_mul, map_inv, map_zpow, hya, hyφ, hg, map_mul, map_mul, map_inv, map_zpow]
  refine MonoidHom.ext fun z ↦ ?_
  obtain ⟨h, hH, hh⟩ := hrange (cycRec p (baseChange K' E) z)
  have hzh : z * h⁻¹ ∈ (cycRec p (baseChange K' E)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hh, mul_inv_cancel]
  have := mul_mem (hker hzh) hH
  rw [inv_mul_cancel_right] at this
  exact this

end Main

section Abelian

variable (L : IntermediateField K Ω) [FiniteDimensional K L]
  [IsAbelianGalois K L]

instance baseChange_isAbelianGalois : IsAbelianGalois K' (baseChange K' L) where
  is_comm := ⟨fun σ τ ↦ resBaseChange_injective K' L (by
    rw [map_mul, map_mul, mul_comm])⟩

theorem baseChange_mono {E : IntermediateField K Ω} (h : E ≤ L) :
    baseChange K' E ≤ baseChange K' L :=
  fun _ hy ↦ (mem_baseChange K' L).2 (sup_le_sup_right h K' ((mem_baseChange K' E).1 hy))

/-- **Norm compatibility of the local reciprocity maps**: for finite abelian `L/K` and `x ∈ K'ˣ`,
`abRec_{K'} (L K') x |_L = abRec_K L (N_{K'/K} x)`. -/
theorem abRec_baseChange (x : K'ˣ) :
    resBaseChange K' L (abRec p (baseChange K' L) x) = abRec p L (normU K' x) := by
  rw [eq_abRec_iff (p := p)]
  intro E
  have hE := baseChange_mono K' L E.2.1
  have h1 := resHom_abRec (p := p) (baseChange K' L) (baseChange K' E.1) hE x
  have h2 := cycRec_baseChange (p := p) K' E.1 x
  rw [← h2, ← h1]
  rw [resHom_eq_iff]
  intro y
  rw [resBaseChange_apply, resBaseChange_apply, resHom_apply]
  rfl

end Abelian

section Artin

theorem maxAbelian_le_baseChange : maxAbelian K Ω ≤ (maxAbelian K' Ω).restrictScalars K := by
  intro y hy
  obtain ⟨L, hyL⟩ := mem_maxAbelian_iff.1 hy
  exact le_maxAbelian ⟨baseChange K' L.1, inferInstance, inferInstance⟩
    (le_baseChange K' L.1 hyL)

/-- **Norm compatibility of the Artin map** for a finite `K'/K`:
`artin_{K'}(x)|_{K^ab} = artin_K(N_{K'/K} x)`. -/
theorem artin_baseChange (x : K'ˣ) (y : maxAbelian K Ω) :
    (artin p K' Ω x ⟨y, maxAbelian_le_baseChange K' y.2⟩ : Ω) =
      (artin p K Ω (normU K' x) y : Ω) := by
  obtain ⟨L, hyL⟩ := mem_maxAbelian_iff.1 y.2
  have h1 := artin_apply (p := p) x (baseChange K' L.1) y (le_baseChange K' L.1 hyL)
  have h2 := artin_apply (p := p) (normU K' x) L.1 y hyL
  rw [h1]
  change _ = ((artin p K Ω (normU K' x) ⟨y, _⟩ : maxAbelian K Ω) : Ω)
  rw [h2, ← abRec_baseChange, resBaseChange_apply]

end Artin

end PadicField

end
