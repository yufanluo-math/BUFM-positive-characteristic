import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Norm.Basic
import Mathlib.FieldTheory.KrullTopology
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Coset.Card


-- LCClassFieldAxiomHilbert90
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file ClassFieldAxiom/Hilbert90.lean.
Local changes include the imports, Lean syntax and proofs.
-/




set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 3800
set_option linter.unusedSectionVars false

/-!
# Hilbert 90 for cyclic extensions, in arbitrary universes

Mathlib's `BUFM.Hilbert.exists_div_of_norm_eq_one` is stated for fields in `Type`. We deduce the
universe-polymorphic version from Noether's theorem
`BUFM.Hilbert.isMulOneCoboundary_of_isMulOneCocycle_of_aut_to_units` by writing down the cocycle
`σ ^ i ↦ x · σ x ⋯ σ^(i-1) x` explicitly.
-/

/-
Copyright (c) 2023 Amelia Livingston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Amelia Livingston
-/
namespace BUFM.Hilbert
def IsMulOneCocycle {G M : Type*} [Group G] [CommGroup M] [MulAction G M] (f : G → M) : Prop :=
  ∀ g h : G, f (g * h) = g • f h * f g
def IsMulOneCoboundary {G M : Type*} [Group G] [CommGroup M] [MulAction G M] (f : G → M) : Prop :=
  ∃ x : M, ∀ g : G, g • x / x = f g
namespace Hilbert90

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Given `f : Aut_K(L) → Lˣ`, the sum `∑ f(φ) • φ` for `φ ∈ Aut_K(L)`, as a function `L → L`. -/
noncomputable def aux (f : (L ≃ₐ[K] L) → Lˣ) : L → L :=
  Finsupp.linearCombination L (fun φ : L ≃ₐ[K] L ↦ (φ : L → L))
    (Finsupp.equivFunOnFinite.symm (fun φ => (f φ : L)))

theorem aux_ne_zero (f : (L ≃ₐ[K] L) → Lˣ) : aux f ≠ 0 :=
/- the set `Aut_K(L)` is linearly independent in the `L`-vector space `L → L`, by Dedekind's
linear independence of characters -/
  have : LinearIndependent L (fun (f : L ≃ₐ[K] L) => (f : L → L)) :=
    LinearIndependent.comp (ι' := L ≃ₐ[K] L)
      (linearIndependent_monoidHom L L) (fun f => f)
      (fun x y h => by ext; exact DFunLike.ext_iff.1 h _)
  have h := linearIndependent_iff.1 this
    (Finsupp.equivFunOnFinite.symm (fun φ => (f φ : L)))
  fun H => Units.ne_zero (f 1) (DFunLike.ext_iff.1 (h H) 1)

end Hilbert90
section
open Hilbert90
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Noether's generalization of Hilbert's Theorem 90: given a finite extension of fields and a
function `f : Aut_K(L) → Lˣ` satisfying `f(gh) = g(f(h)) * f(g)` for all `g, h : Aut_K(L)`, there
exists `β : Lˣ` such that `g(β)/β = f(g)` for all `g : Aut_K(L).` -/
theorem isMulOneCoboundary_of_isMulOneCocycle_of_aut_to_units
    (f : (L ≃ₐ[K] L) → Lˣ) (hf : IsMulOneCocycle f) :
    IsMulOneCoboundary f := by
/- Let `z : L` be such that `∑ f(h) * h(z) ≠ 0`, for `h ∈ Aut_K(L)` -/
  obtain ⟨z, hz⟩ : ∃ z, aux f z ≠ 0 :=
    not_forall.1 (fun H => aux_ne_zero f <| funext <| fun x => H x)
  have : aux f z = ∑ h, f h * h z := by simp [aux, Finsupp.linearCombination, Finsupp.sum_fintype]
/- Let `β = (∑ f(h) * h(z))⁻¹.` -/
  use (Units.mk0 (aux f z) hz)⁻¹
  intro g
/- Then the equality follows from the hypothesis that `f` is a 1-cocycle. -/
  simp only [IsMulOneCocycle, IsMulOneCoboundary, AlgEquiv.smul_units_def,
    map_inv, div_inv_eq_mul, inv_mul_eq_iff_eq_mul, Units.ext_iff, this,
    Units.val_mul, Units.coe_map, Units.val_mk0, MonoidHom.coe_coe] at hf ⊢
  simp_rw [map_sum, map_mul, Finset.sum_mul, mul_assoc, mul_comm _ (f _ : L), ← mul_assoc, ← hf g]
  exact eq_comm.1 (Fintype.sum_bijective (fun i => g * i)
    (Group.mulLeft_bijective g) _ _ (fun i => rfl))

end

end BUFM.Hilbert

namespace PadicField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- The partial norms `x · σ x ⋯ σ ^ (i - 1) x`. -/
noncomputable def partialNorm (σ : L ≃ₐ[K] L) (x : Lˣ) (i : ℕ) : Lˣ :=
  ∏ j ∈ Finset.range i, Units.map ((σ ^ j : L ≃ₐ[K] L) : L →* L) x

omit [FiniteDimensional K L] in
theorem partialNorm_add (σ : L ≃ₐ[K] L) (x : Lˣ) (a b : ℕ) :
    partialNorm σ x (a + b) =
      partialNorm σ x a * Units.map ((σ ^ a : L ≃ₐ[K] L) : L →* L) (partialNorm σ x b) := by
  simp only [partialNorm, Finset.prod_range_add, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  ext
  simp [pow_add, AlgEquiv.mul_apply]

/-- Hilbert's Theorem 90 for cyclic extensions: if `σ` generates `Gal(L/K)` and the product of
the conjugates of `x` is `1`, then `x = σ y / y`. -/
theorem exists_div_of_prod_eq_one (σ : L ≃ₐ[K] L) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (x : Lˣ) (hx : partialNorm σ x (orderOf σ) = 1) :
    ∃ y : Lˣ, Units.map (σ : L →* L) y / y = x := by
  classical
  set n := orderOf σ
  have hn : 0 < n := orderOf_pos σ
  -- periodicity
  have hper : ∀ i, partialNorm σ x (i % n) = partialNorm σ x i := by
    intro i
    conv_rhs => rw [← Nat.mod_add_div i n]
    rw [partialNorm_add]
    suffices partialNorm σ x (n * (i / n)) = 1 by rw [this, map_one, mul_one]
    induction i / n with
    | zero => simp [partialNorm]
    | succ k ih =>
      rw [mul_add, mul_one, partialNorm_add, ih, one_mul, hx, map_one]
  have hpow : ∀ g : L ≃ₐ[K] L, ∃ k : ℕ, σ ^ k = g := fun g ↦
    (mem_powers_iff_mem_zpowers.2 (hσ g))
  let k : (L ≃ₐ[K] L) → ℕ := fun g ↦ (hpow g).choose
  have hk : ∀ g, σ ^ k g = g := fun g ↦ (hpow g).choose_spec
  have hwd : ∀ a b : ℕ, σ ^ a = σ ^ b → partialNorm σ x a = partialNorm σ x b := by
    intro a b hab
    rw [← hper a, ← hper b, pow_eq_pow_iff_modEq.1 hab]
  let f : (L ≃ₐ[K] L) → Lˣ := fun g ↦ partialNorm σ x (k g)
  have hf : BUFM.Hilbert.IsMulOneCocycle f := by
    intro g h
    simp only [f, AlgEquiv.smul_units_def]
    have h1 : σ ^ k (g * h) = σ ^ (k g + k h) := by rw [hk, pow_add, hk, hk]
    rw [hwd _ _ h1, partialNorm_add, mul_comm]
    congr 2
    rw [hk]
  obtain ⟨β, hβ⟩ := BUFM.Hilbert.isMulOneCoboundary_of_isMulOneCocycle_of_aut_to_units f hf
  refine ⟨β, ?_⟩
  have := hβ σ
  rw [AlgEquiv.smul_units_def] at this
  rw [this]
  simp only [f]
  have h1 : σ ^ k σ = σ ^ 1 := by rw [hk, pow_one]
  rw [hwd _ _ h1]
  simp only [partialNorm, Finset.range_one, Finset.prod_singleton, pow_zero]
  ext
  rfl

end PadicField


end


-- LCFiniteExtensions
section



open Polynomial IntermediateField

/-! # Finite extensions of finite fields from fixed points of Frobenius -/
noncomputable section
namespace PadicField
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
open scoped Classical

def fieldPoly (k : Type*) [Field k] [Finite k] (n : ℕ) : k[X] :=
  X ^ (Nat.card k) ^ n - X

theorem extension_rank (k : Type*) [Field k] [Finite k] (n : ℕ) (hn : 0 < n) :
    Module.finrank k (fieldPoly k n).SplittingField = n := by
  letI := Fintype.ofFinite k
  obtain ⟨r,hr,d,hprime,hcard⟩ := FiniteField.card' k
  letI : Fact r.Prime := ⟨hprime⟩
  let q := Nat.card k
  have hq : 1 < q := Finite.one_lt_card
  have hc : q ^ n = r ^ ((d : ℕ) * n) := by
    rw [pow_mul, ← hcard]
    simp [q,Nat.card_eq_fintype_card]
  have hd : r ∣ q ^ n := hc.symm ▸ dvd_pow (dvd_refl r) (mul_pos d.2 hn).ne'
  let P := fieldPoly k n
  let E := P.SplittingField
  haveI : CharP E r := (Algebra.charP_iff k E r).mp hr
  let F := iterateFrobenius E r ((d : ℕ) * n)
  have hf (x : E) : F x = x ^ q ^ n := by
    rw [hc]
    rfl
  let B : Subalgebra k E := {
    (F.eqLocus (RingHom.id E)) with
    algebraMap_mem' := by
      intro a
      change F (algebraMap k E a) = algebraMap k E a
      rw [hf, ←map_pow]
      exact congrArg _ (by simpa only [q,Nat.card_eq_fintype_card] using FiniteField.pow_card_pow n a)
  }
  have hp : P ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ hn.ne' hq
  have hB : P.rootSet E = (B : Set E) := by
    ext x
    rw [mem_rootSet_of_ne hp]
    change aeval x (X ^ q ^ n - X : k[X]) = 0 ↔ F x = x
    rw [_root_.map_sub,aeval_X_pow,aeval_X,sub_eq_zero,hf]
  have ht : B = ⊤ := by
    apply top_unique
    rw [← show Algebra.adjoin k (P.rootSet E) = ⊤ from SplittingField.adjoin_rootSet P]
    exact Algebra.adjoin_le (by rw [hB])
  have hm : Fintype.card (P.rootSet E) = P.natDegree :=
    card_rootSet_eq_natDegree (galois_poly_separable r _ hd) (SplittingField.splits P)
  have he : P.natDegree = q ^ n :=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq k hn.ne' hq
  have hE : P.rootSet E = Set.univ := by rw [hB, ht]; rfl
  apply Nat.pow_right_injective (a:=q) hq
  exact (Module.natCard_eq_pow_finrank (K:=k) (V:=E)).symm.trans
    (by rw [←Set.ncard_univ E, ←hE, ←Set.Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hm, he])

theorem rank_dvd {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {E F : IntermediateField k Ω} (h : E ≤ F) :
    Module.finrank k E ∣ Module.finrank k F := by
  letI : Algebra E F := (IntermediateField.inclusion h).toAlgebra
  letI : IsScalarTower k E F := .of_algebraMap_eq (fun _ => rfl)
  exact dvd_of_mul_right_eq _ (Module.finrank_mul_finrank k E F)

theorem ncard_range {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    (Set.range f).ncard = Nat.card α := by
  rw [←Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ]

end PadicField
end

end


-- LCGaloisCosetNorm
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file Galois/CosetNorm.lean.
Local changes include the imports, Lean syntax and proofs.
-/






set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 3800
set_option linter.unusedSectionVars false

/-!
# Norms as products over coset representatives

Let `F / K` be a finite Galois extension and `E` an intermediate field. The norm `N_{E/K}(y)` of
`y ∈ E` is the product of the conjugates `τ y` over all `K`-embeddings `τ : E → F`
(`IntermediateField.algebraMap_norm_eq_prod_algHom`). Since every such embedding is the
restriction of an automorphism of `F`, uniquely determined modulo `Gal(F/E)`, we get
`N_{E/K}(y) = ∏_{r ∈ R} r y` for any set `R` of left coset representatives of `Gal(F/E)` in
`Gal(F/K)`.

## Main results

* `IntermediateField.algebraMap_norm_eq_prod_algHom`: `N_{E/K}(y) = ∏_{τ : E → F} τ y`.
* `IntermediateField.bijOn_restrict_of_bijOn_mk`: a set of left coset representatives of
  `E.fixingSubgroup` maps bijectively onto `E →ₐ[K] F` by restriction.
* `IntermediateField.algebraMap_norm_eq_prod_of_bijOn`: `N_{E/K}(y) = ∏_{r ∈ R} r y`.
* `IntermediateField.algebraMap_norm_eq_prod_of_fixedField`: the same for `E = fixedField H`
  and `R` a set of representatives of `Gal(F/K) ⧸ H`.
* `Subgroup.bijOn_mk_of_injOn_of_card_eq`: an injective-mod-`H` finset of `H.index` elements is a
  set of representatives.
-/

open Polynomial

namespace Subgroup

/-- A finset of `H.index` elements which are pairwise distinct modulo `H` is a set of left coset
representatives. -/
theorem bijOn_mk_of_injOn_of_card_eq {G : Type*} [Group G] {H : Subgroup G} [H.FiniteIndex]
    {R : Finset G} (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) R)
    (hcard : R.card = H.index) :
    Set.BijOn (QuotientGroup.mk : G → G ⧸ H) R Set.univ := by
  classical
  refine ⟨Set.mapsTo_univ _ _, hinj, ?_⟩
  haveI : Fintype (G ⧸ H) := Fintype.ofFinite _
  have himg : R.image (QuotientGroup.mk : G → G ⧸ H) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hcard, Subgroup.index, Nat.card_eq_fintype_card]
  intro x _
  have hx : x ∈ R.image (QuotientGroup.mk : G → G ⧸ H) := himg ▸ Finset.mem_univ x
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
  exact ⟨r, hr, rfl⟩

end Subgroup

namespace IntermediateField

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (E : IntermediateField K F)

/-- The restriction of an automorphism of `F` to an intermediate field `E`, as an embedding. -/
def restrictAlgHom (σ : F ≃ₐ[K] F) : E →ₐ[K] F := (σ : F →ₐ[K] F).comp E.val

@[simp]
theorem restrictAlgHom_apply (σ : F ≃ₐ[K] F) (y : E) : E.restrictAlgHom σ y = σ (y : F) := rfl

theorem restrictAlgHom_eq_iff (σ τ : F ≃ₐ[K] F) :
    E.restrictAlgHom σ = E.restrictAlgHom τ ↔
      (QuotientGroup.mk σ : (F ≃ₐ[K] F) ⧸ E.fixingSubgroup) = QuotientGroup.mk τ := by
  rw [QuotientGroup.eq, mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    have := DFunLike.congr_fun h ⟨x, hx⟩
    simp only [restrictAlgHom_apply] at this
    rw [AlgEquiv.mul_apply, ← this, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  · intro h
    ext y
    have := h y y.2
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] at this
    simp only [restrictAlgHom_apply]
    exact this.symm

/-- Every `K`-embedding of `E` into a normal extension `F` is the restriction of an automorphism
of `F`. -/
theorem exists_restrictAlgHom_eq [Normal K F] (τ : E →ₐ[K] F) :
    ∃ σ : F ≃ₐ[K] F, E.restrictAlgHom σ = τ :=
  ⟨AlgEquiv.ofBijective (τ.liftNormal F) (Algebra.IsAlgebraic.algHom_bijective _), by
    ext y; exact τ.liftNormal_commutes F y⟩

/-- A set of left coset representatives of `Gal(F/E)` maps bijectively onto the `K`-embeddings
`E → F` by restriction. -/
theorem bijOn_restrict_of_bijOn_mk [Normal K F] {R : Set (F ≃ₐ[K] F)}
    (hR : Set.BijOn (QuotientGroup.mk : _ → (F ≃ₐ[K] F) ⧸ E.fixingSubgroup) R Set.univ) :
    Set.BijOn E.restrictAlgHom R Set.univ := by
  refine ⟨Set.mapsTo_univ _ _, fun r hr s hs h ↦ hR.injOn hr hs
    ((E.restrictAlgHom_eq_iff r s).1 h), fun τ _ ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := E.exists_restrictAlgHom_eq τ
  obtain ⟨r, hr, hrσ⟩ := hR.surjOn (Set.mem_univ (QuotientGroup.mk σ))
  exact ⟨r, hr, (E.restrictAlgHom_eq_iff r σ).2 hrσ⟩

variable [FiniteDimensional K F] [IsGalois K F]

/-- For `F / K` finite Galois and `E` an intermediate field, the composition with an embedding of
`F` into an algebraically closed field is a bijection on `K`-embeddings of `E`. -/
theorem bijective_comp_algHom {A : Type*} [Field A] [Algebra K A] [IsAlgClosed A]
    (ι : F →ₐ[K] A) : Function.Bijective fun τ : E →ₐ[K] F ↦ ι.comp τ := by
  haveI : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E F
  have hinj : Function.Injective fun τ : E →ₐ[K] F ↦ ι.comp τ := fun τ₁ τ₂ h ↦ by
    ext y
    exact ι.injective (DFunLike.congr_fun h y)
  refine ⟨hinj, ?_⟩
  intro τ
  have ext : ∃ u : F →ₐ[K] A, ∀ x : E, u (x:F) = τ x := by
    letI : Algebra E A := τ.toRingHom.toAlgebra
    letI : IsScalarTower K E A := .of_algebraMap_eq (fun a => (τ.commutes a).symm)
    let j : F →ₐ[E] A := IsAlgClosed.lift
    exact ⟨j.restrictScalars K, fun x => j.commutes x⟩
  obtain ⟨u,hu⟩ := ext
  letI : Algebra F A := ι.toRingHom.toAlgebra
  letI : IsScalarTower K F A := .of_algebraMap_eq (fun a => (ι.commutes a).symm)
  refine ⟨E.restrictAlgHom (u.restrictNormal' F), ?_⟩
  ext x
  exact (u.restrictNormal_commutes F (x : F)).trans (hu x)

/-- For `F / K` finite Galois, the norm of `y ∈ E` is the product of its images under all
`K`-embeddings `E → F`. -/
theorem algebraMap_norm_eq_prod_algHom [Fintype (E →ₐ[K] F)] (y : E) :
    algebraMap K F (Algebra.norm K y) = ∏ τ : E →ₐ[K] F, τ y := by
  haveI : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E F
  let ι := IsScalarTower.toAlgHom K F (AlgebraicClosure F)
  apply (algebraMap F (AlgebraicClosure F)).injective
  rw [map_prod, ← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings]
  exact (Fintype.prod_bijective _ (E.bijective_comp_algHom ι) _ _ fun τ ↦ rfl).symm

/-- **Norms as products over coset representatives.** If `R` is a set of left coset
representatives of `Gal(F/E)` in `Gal(F/K)`, then `N_{E/K}(y) = ∏_{r ∈ R} r y`. -/
theorem algebraMap_norm_eq_prod_of_bijOn {R : Finset (F ≃ₐ[K] F)}
    (hR : Set.BijOn (QuotientGroup.mk : _ → (F ≃ₐ[K] F) ⧸ E.fixingSubgroup) R Set.univ)
    (y : E) : algebraMap K F (Algebra.norm K y) = ∏ r ∈ R, r (y : F) := by
  classical
  haveI : Fintype (E →ₐ[K] F) := Fintype.ofFinite _
  have h := E.bijOn_restrict_of_bijOn_mk hR
  rw [E.algebraMap_norm_eq_prod_algHom y]
  symm
  refine Finset.prod_nbij E.restrictAlgHom (fun _ _ ↦ Finset.mem_univ _) h.injOn
    (by rw [Finset.coe_univ]; exact h.surjOn) fun r _ ↦ rfl

/-- **Norms as products over coset representatives**, for `E` the fixed field of a subgroup `H`:
if `R` maps bijectively onto `Gal(F/K) ⧸ H`, then `N_{E/K}(y) = ∏_{r ∈ R} r y`. (This applies
in particular when `Gal(F/K)` is abelian, where left and right cosets agree.) -/
theorem algebraMap_norm_eq_prod_of_fixedField (H : Subgroup (F ≃ₐ[K] F))
    {R : Finset (F ≃ₐ[K] F)}
    (hR : Set.BijOn (QuotientGroup.mk : _ → (F ≃ₐ[K] F) ⧸ H) R Set.univ)
    (y : fixedField H) : algebraMap K F (Algebra.norm K y) = ∏ r ∈ R, r (y : F) := by
  refine (fixedField H).algebraMap_norm_eq_prod_of_bijOn ?_ y
  rwa [fixingSubgroup_fixedField]

/-- Variant of `algebraMap_norm_eq_prod_of_fixedField` with the hypothesis that `R` has
`[Gal(F/K) : H]` elements, pairwise distinct modulo `H`. -/
theorem algebraMap_norm_eq_prod_of_injOn (H : Subgroup (F ≃ₐ[K] F)) {R : Finset (F ≃ₐ[K] F)}
    (hinj : Set.InjOn (QuotientGroup.mk : _ → (F ≃ₐ[K] F) ⧸ H) R) (hcard : R.card = H.index)
    (y : fixedField H) : algebraMap K F (Algebra.norm K y) = ∏ r ∈ R, r (y : F) :=
  algebraMap_norm_eq_prod_of_fixedField H (Subgroup.bijOn_mk_of_injOn_of_card_eq hinj hcard) y

end IntermediateField




end
