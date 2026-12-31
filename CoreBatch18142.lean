import LCCoefficients
import CoreBatch18140
import CoreBatch10123
import CoreBatch10918


-- LCPadicFieldExtension
section

/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file PadicField/Extension.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# Rings of integers in an extension of finite extensions of `ℚ_[p]`

Let `L/K` be an extension of fields finite over `ℚ_[p]` (with compatible `ℚ_[p]`-structures).
We construct the algebra `𝒪 p K → 𝒪 p L` and show:

* `𝒪 p L` is the integral closure of `𝒪 p K` in `L` (`IsIntegralClosure`), hence a finite
  `𝒪 p K`-module;
* the algebra map is local, and the maximal ideal of `𝒪 p L` lies over that of `𝒪 p K`;
* `K`-automorphisms of `L` preserve the absolute value and act on `𝒪 p L`.
-/

open Polynomial

namespace PadicField

variable (p : ℕ) [hp : Fact p.Prime]

theorem charZero (K : Type*) [Field K] [Algebra ℚ_[p] K] : CharZero K :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective

variable {p}
variable (K L : Type*) [Field K] [Field L] [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
  [Algebra K L] [IsScalarTower ℚ_[p] K L]

section Algebraic

variable [Algebra.IsAlgebraic ℚ_[p] K] [Algebra.IsAlgebraic ℚ_[p] L]

namespace Integers

/-- The ring homomorphism `𝒪 p K →+* 𝒪 p L` induced by `K → L`. -/
noncomputable def mapTower : 𝒪 p K →+* 𝒪 p L where
  toFun x := mk (algebraMap K L x) (by rw [nrm_algebraMap_tower]; exact nrm_coe_le_one x)
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' x y := by ext; simp
  map_mul' x y := by ext; simp

noncomputable instance : Algebra (𝒪 p K) (𝒪 p L) := (mapTower K L).toAlgebra

variable {K L}

@[simp]
theorem coe_algebraMap (x : 𝒪 p K) :
    ((algebraMap (𝒪 p K) (𝒪 p L) x : 𝒪 p L) : L) = algebraMap K L (x : K) := rfl

instance : IsScalarTower (𝒪 p K) (𝒪 p L) L := .of_algebraMap_eq' rfl

instance : FaithfulSMul (𝒪 p K) (𝒪 p L) := by
  rw [faithfulSMul_iff_algebraMap_injective]
  intro x y h
  have := congrArg (fun z : 𝒪 p L ↦ (z : L)) h
  simp only [coe_algebraMap] at this
  exact ext ((algebraMap K L).injective this)

variable (K L) in
/-- `𝒪 p L` is the integral closure of `𝒪 p K` in `L`. -/
instance isIntegralClosure : IsIntegralClosure (𝒪 p L) (𝒪 p K) L where
  algebraMap_injective' := coe_injective
  isIntegral_iff {x} := by
    constructor
    · rintro ⟨f, hf, hroot⟩
      refine ⟨mk x ?_, rfl⟩
      refine nrm_le_one_of_monic_root (f.map (algebraMap (𝒪 p K) L)) (hf.map _) ?_ fun i ↦ ?_
      · rw [aeval_def, eval₂_map]; exact hroot
      · rw [coeff_map, IsScalarTower.algebraMap_apply (𝒪 p K) K L, nrm_algebraMap_tower]
        exact nrm_coe_le_one _
    · rintro ⟨y, rfl⟩
      set x : L := (y : L)
      have hx : nrm p L x ≤ 1 := nrm_coe_le_one y
      have hcoeff := nrm_le_coeff hx
      set P : L[X] := (minpoly ℚ_[p] x).map (algebraMap ℚ_[p] L)
      have hlift : P ∈ lifts (algebraMap (𝒪 p K) L) := by
        rw [lifts_iff_coeff_lifts]
        intro n
        refine ⟨mk (algebraMap ℚ_[p] K ((minpoly ℚ_[p] x).coeff n)) ?_, ?_⟩
        · rw [nrm_algebraMap]; exact hcoeff n
        · simp only [P, coeff_map, IsScalarTower.algebraMap_apply (𝒪 p K) K L]
          exact (IsScalarTower.algebraMap_apply ℚ_[p] K L _).symm
      have hmonic : P.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
      obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hlift hmonic
      refine ⟨q, hqm, ?_⟩
      rw [eval₂_eq_eval_map, hq, eval_map, ← aeval_def, minpoly.aeval]

end Integers

omit [Algebra.IsAlgebraic ℚ_[p] K] in
/-- `K`-automorphisms of `L` preserve the absolute value. -/
theorem nrm_algEquiv_tower (σ : L ≃ₐ[K] L) (x : L) : nrm p L (σ x) = nrm p L x :=
  nrm_map ((σ.restrictScalars ℚ_[p]).toAlgHom) x

omit [Algebra.IsAlgebraic ℚ_[p] K] in
/-- `K`-algebra maps between extensions preserve the absolute value. -/
theorem nrm_algHom_tower {M : Type*} [Field M] [Algebra ℚ_[p] M] [Algebra.IsAlgebraic ℚ_[p] M]
    [Algebra K M] [IsScalarTower ℚ_[p] K M] (σ : L →ₐ[K] M) (x : L) :
    nrm p M (σ x) = nrm p L x :=
  nrm_map (σ.restrictScalars ℚ_[p]) x

namespace Integers

/-- The action of `Gal(L/K)` on `𝒪 p L`. -/
noncomputable instance : MulSemiringAction (L ≃ₐ[K] L) (𝒪 p L) where
  smul σ x := mk (σ (x : L)) (by rw [nrm_algEquiv_tower]; exact nrm_coe_le_one x)
  one_smul x := by ext; rfl
  mul_smul σ τ x := by ext; rfl
  smul_zero σ := by ext; change σ 0 = 0; simp
  smul_add σ x y := by ext; change σ (x + y : L) = σ x + σ y; simp
  smul_one σ := by ext; change σ 1 = 1; simp
  smul_mul σ x y := by ext; change σ (x * y : L) = σ x * σ y; simp

variable {K L}

omit [Algebra.IsAlgebraic ℚ_[p] K] in
@[simp]
theorem coe_smul (σ : L ≃ₐ[K] L) (x : 𝒪 p L) : ((σ • x : 𝒪 p L) : L) = σ (x : L) := rfl

instance : SMulCommClass (L ≃ₐ[K] L) (𝒪 p K) (𝒪 p L) where
  smul_comm σ a x := by
    ext
    change σ (algebraMap K L (a : K) * (x : L)) = algebraMap K L (a : K) * σ (x : L)
    simp

theorem algebraMap_mem_maximalIdeal_iff {x : 𝒪 p K} :
    algebraMap (𝒪 p K) (𝒪 p L) x ∈ IsLocalRing.maximalIdeal (𝒪 p L) ↔
      x ∈ IsLocalRing.maximalIdeal (𝒪 p K) := by
  rw [mem_maximalIdeal_iff, mem_maximalIdeal_iff, coe_algebraMap, nrm_algebraMap_tower]

instance : IsLocalHom (algebraMap (𝒪 p K) (𝒪 p L)) where
  map_nonunit x hx := by
    rw [isUnit_iff_nrm_eq_one] at hx ⊢
    rwa [coe_algebraMap, nrm_algebraMap_tower] at hx

theorem comap_maximalIdeal :
    (IsLocalRing.maximalIdeal (𝒪 p L)).comap (algebraMap (𝒪 p K) (𝒪 p L)) =
      IsLocalRing.maximalIdeal (𝒪 p K) := by
  ext x; simp only [Ideal.mem_comap, algebraMap_mem_maximalIdeal_iff]

instance : (IsLocalRing.maximalIdeal (𝒪 p L)).LiesOver (IsLocalRing.maximalIdeal (𝒪 p K)) :=
  ⟨comap_maximalIdeal.symm⟩

end Integers

end Algebraic

section Finite

variable [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] L]

omit [FiniteDimensional ℚ_[p] K] in
include p in
theorem finiteDimensional_tower : FiniteDimensional K L :=
  FiniteDimensional.right ℚ_[p] K L

namespace Integers

/-- `𝒪 p L` is a finite `𝒪 p K`-module. -/
instance moduleFinite : Module.Finite (𝒪 p K) (𝒪 p L) := by
  haveI := finiteDimensional_tower (p := p) K L
  haveI := charZero p K
  exact IsIntegralClosure.finite (𝒪 p K) K L (𝒪 p L)

theorem maximalIdeal_ne_bot : IsLocalRing.maximalIdeal (𝒪 p K) ≠ ⊥ :=
  IsDiscreteValuationRing.not_a_field _

end Integers

end Finite

end PadicField

end


-- ChLogs
section



noncomputable section
namespace BUFM.Cheb
open NumberField Module
open scoped NumberField Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
universe u
variable {K : Type u} [Field K] [NumberField K]
open BUFM.PositiveBG BUFM.PositiveBG.PrimeSums
open Filter Set
open scoped Topology nonZeroDivisors
variable {L : Type u} [Field L] [NumberField L] {G : Type u} [CommGroup G] [Finite G]
    {S : Finset (Place K)} {T : Finset (Place L)}
    {ρ : (Ideal (𝓞 K))⁰ →* G}
    {χ : G →* ℂˣ}


theorem character_sum [Fintype G] (χ : G →* ℂˣ) (h : χ ≠ 1) :
    (∑ x : G, (χ x : ℂ)) = 0 := by
  have hp : ∃ x : G, (χ x : ℂ) ≠ 1 := by
    by_contra! e
    exact h (MonoidHom.ext fun x ↦ Units.ext (e x))
  obtain ⟨y,hy⟩ := hp
  have h' : (χ y : ℂ) * (∑ x : G, (χ x : ℂ)) = ∑ x : G, (χ x : ℂ) := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft y) _ _ (fun x ↦ by
      change _ = (χ (y * x) : ℂ)
      rw [map_mul,Units.val_mul])
  exact Classical.byContradiction fun hn ↦ hy ((mul_eq_right₀ hn).mp h')

theorem character_count (G : Type u) [CommGroup G] [Finite G] [IsCyclic G]
    [Fintype (G →* ℂˣ)] : Fintype.card (G →* ℂˣ) = Nat.card G := by
  letI := Fintype.ofFinite G
  have eq : ((Fintype.card (G →* ℂˣ) : ℕ) : ℂ) = (Fintype.card G : ℂ) := by
    calc
      _ = ∑ x : G, ∑ ψ : G →* ℂˣ, (ψ x : ℂ) := by
        rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
        · simp
        · exact fun x _ hx ↦ c_orth x hx
      _ = ∑ ψ : G →* ℂˣ, ∑ x : G, (ψ x : ℂ) := Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
        · simp
        · exact fun ψ _ hψ ↦ character_sum ψ hψ
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast eq

theorem high_summable (K : Type u) [Field K] [NumberField K] :
    Summable (high (K:=K)) := by
  let U := {v : Place K | ¬ (Primes.norm v).Prime}
  have hu : Summable (U.indicator fun v ↦ weight v 1) :=
    (summable_subtype_iff_indicator (s := U) (f := fun v ↦ weight v 1)).mp
      (summable_absNorm_rpow_neg_of_not_prime (K:=K) (s:=1) (by norm_num))
  apply hu.congr
  intro v
  by_cases hp : (Primes.norm v).Prime
  · simp [U,Set.indicator,high,hp]
  · simp [U,Set.indicator,high,hp,pure,weight]

def reader (ρ : (Ideal (𝓞 K))⁰ →* G) (S : Finset (Place K)) :
    Outside (↑S : Set (Place K)) → G := fun v ↦ value ρ v.val

def wave (ρ : (Ideal (𝓞 K))⁰ →* G) (S : Finset (Place K)) (χ : G →* ℂˣ) :=
  linear (atChar (reader ρ S) χ)

theorem sum_wave [IsCyclic G] [Fintype (G →* ℂˣ)]
    (ρ : (Ideal (𝓞 K))⁰ →* G) (S : Finset (Place K)) {s : ℝ} (hs : 1 < s) :
    ∑ χ, wave ρ S χ s = ((Nat.card G : ℂ) * ↑(splitSum (reader ρ S) s)) := by
  have hw := sum_term (g:=reader ρ S) 1 hs
  rw [character_count] at hw
  have h' (v : Outside (↑S : Set (Place K))) :
      test (reader ρ S) 1 v s = (selected (reader ρ S) s v : ℂ) := by
    unfold test selected;split
    · rfl
    · exact Complex.ofReal_zero.symm
  rw [splitSum,Complex.ofReal_tsum]
  simpa only [PrimeSums.term,inv_one,map_one,Units.val_one,one_mul,h',wave] using hw

theorem NonzeroLimit.mul {f g : ℝ → ℂ} (h : NonzeroLimit f) (h' : NonzeroLimit g) :
    NonzeroLimit fun s ↦ f s * g s := by
  obtain ⟨x,hx,hf⟩ := h
  obtain ⟨y,hy,hg⟩ := h'
  exact ⟨_,mul_ne_zero hx hy,hf.mul hg⟩

theorem Limit.mul {f g : ℝ → ℂ} (h : Limit f) (h' : Limit g) :
    Limit fun s ↦ f s * g s := by
  obtain ⟨x,hf⟩ := h
  obtain ⟨y,hg⟩ := h'
  exact ⟨_,hf.mul hg⟩

theorem NonzeroLimit.limit {f : ℝ → ℂ} (h : NonzeroLimit f) : Limit f := by
  obtain ⟨c,_,hc⟩ := h
  exact ⟨c,hc⟩

theorem expTail {S : Set (Place K)} {a : Outside S → ℂ} (ha : ∀ v, ‖a v‖ = 1) :
    NonzeroLimit (fun s ↦ Complex.exp (-tailSum a s)) := by
  obtain ⟨c,hc⟩ := of_right (tail_continuous ha)
  exact ⟨_,Complex.exp_ne_zero _,(Complex.continuous_exp.tendsto _).comp hc.neg⟩

theorem exp_linear {S : Set (Place K)} {a : Outside S → ℂ} (ha : ∀ v, ‖a v‖ = 1)
    {s : ℝ} (hs : 1 < s) {l : ℂ} (h : HasProd (euler a s) l) :
    l * Complex.exp (-tailSum a s) = Complex.exp (linear a s) := by
  rw [h.unique (euler_prod ha hs), ← Complex.exp_add,add_neg_cancel_right]

theorem wave_prod (ρ : (Ideal (𝓞 K))⁰ →* G) (S : Finset (Place K)) (χ : G →* ℂˣ)
    {s : ℝ} (hs : 1 < s) :
    HasProd (euler (atChar (reader ρ S) χ) s) (LSeries ρ χ S s) :=
  LSeries_hasProd ρ (c_unit χ) S hs

theorem exp_first (T : Finset (Place L)) :
    NonzeroLimit (polar (fun s ↦ Complex.exp (↑(firstSum T s)))) := by
  let a := fun _ : Outside (↑T : Set (Place L)) ↦ (1:ℂ)
  have ha : ∀ v, ‖a v‖ = 1 := fun _ ↦ norm_one
  apply ((omit_residue T).mul (expTail ha)).congr
  intro s hs
  have h : HasProd (euler a s) (Dirichlet (omitZeta T) s) := has_omit T hs
  rw [polar,polar,mul_assoc,exp_linear ha hs h]
  have e : linear a s = (firstSum T s : ℂ) := by
    rw [linear,firstSum,Complex.ofReal_tsum]
    exact tsum_congr (fun v ↦ by rw [atom]; exact one_mul _)
  rw [e]

def waveScaled (ρ : (Ideal (𝓞 K))⁰ →* G) (S : Finset (Place K)) (χ : G →* ℂˣ) (s : ℝ) :=
  (if χ = 1 then (s : ℂ) - 1 else 1) * LSeries ρ χ S s

def response (ρ : (Ideal (𝓞 K))⁰ →* G) (S : Finset (Place K)) (χ : G →* ℂˣ) (s : ℝ) :=
  (if χ = 1 then (s : ℂ) - 1 else 1) * Complex.exp (wave ρ S χ s)

theorem response_eq (ρ : (Ideal (𝓞 K))⁰ →* G) (S : Finset (Place K)) (χ : G →* ℂˣ)
    {s : ℝ} (hs : 1 < s) :
    waveScaled ρ S χ s * Complex.exp (-tailSum (atChar (reader ρ S) χ) s) =
      response ρ S χ s := by
  rw [waveScaled,mul_assoc,exp_linear (c_unit' _ _) hs (wave_prod ρ S χ hs)]
  rfl

theorem response_limit (h : ∀ χ : G →* ℂˣ, χ ≠ 1 → Limit (LSeries ρ χ S))
    (χ : G →* ℂˣ) : Limit (response ρ S χ) := by
  have hs : Limit (waveScaled ρ S χ) := by
    by_cases hχ : χ = 1
    · subst χ
      exact (principal_pole ρ S).limit.congr (by intro s _; simp [waveScaled,polar])
    · exact (h χ hχ).congr (by intro s _; simp [waveScaled,hχ])
  exact (hs.mul (expTail (c_unit' (reader ρ S) χ)).limit).congr
    (fun s hs ↦ response_eq ρ S χ hs)

theorem prod_response [IsCyclic G] [Fintype (G →* ℂˣ)]
    (ρ : (Ideal (𝓞 K))⁰ →* G) (S : Finset (Place K)) {s : ℝ} (hs : 1 < s) :
    ∏ χ, response ρ S χ s =
      ((s : ℂ) - 1) * Complex.exp (↑((Nat.card G : ℝ) * splitSum (reader ρ S) s)) := by
  unfold response
  rw [Finset.prod_mul_distrib,← Complex.exp_sum,sum_wave ρ S hs,
    Complex.ofReal_mul,Complex.ofReal_natCast]
  congr 1
  rw [Finset.prod_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp
  · intro χ _ hχ
    exact if_neg hχ

theorem product_nonzero [IsCyclic G] [Fintype (G →* ℂˣ)]
    (h : ∀ χ : G →* ℂˣ, χ ≠ 1 → Limit (LSeries ρ χ S))
    (f : AboveMap (reader ρ S) T) :
    NonzeroLimit (fun s ↦ ∏ χ, response ρ S χ s) := by
  have hp := Limit.prod (t:=Finset.univ) (f:=response ρ S) (fun χ _ ↦ response_limit h χ)
  apply drop_exp (H:=fun _ ↦ 1) (B:=highSum T) (exp_first T) hp ⟨1,tendsto_const_nhds⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [polar,prod_response ρ S hs,norm_one,mul_one,norm_mul,norm_mul,
    Complex.norm_exp,Complex.norm_exp,Complex.ofReal_re,Complex.ofReal_re,
    mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [add_comm]
  exact Real.exp_le_exp.mpr (prime_bound f (high_summable L) hs)

theorem nonprincipal [IsCyclic G]
    (h : ∀ χ : G →* ℂˣ, χ ≠ 1 → Limit (LSeries ρ χ S))
    (f : AboveMap (reader ρ S) T) (hχ : χ ≠ 1) :
    NonzeroLimit (LSeries ρ χ S) := by
  letI : Finite (G →* ℂˣ) := (BUFM.Kummer.bound_characters G ℂ).1
  letI := Fintype.ofFinite (G →* ℂˣ)
  obtain ⟨c,hc⟩ := h χ hχ
  refine ⟨c,?_,hc⟩
  rintro rfl
  obtain ⟨a,ha,hta⟩ := product_nonzero h f
  obtain ⟨b,hb⟩ := Limit.prod (t:=Finset.univ.erase χ) (f:=response ρ S)
    (fun ψ _ ↦ response_limit h ψ)
  obtain ⟨d,_,hd⟩ := expTail (c_unit' (reader ρ S) χ)
  have hχ' : Tendsto (response ρ S χ) (𝓝[>] 1) (𝓝 ((0 : ℂ) * d)) := by
    apply (hc.mul hd).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa only [waveScaled,if_neg hχ,one_mul] using response_eq ρ S χ hs
  have hprod : Tendsto (fun s ↦ ∏ ψ, response ρ S ψ s) (𝓝[>] 1) (𝓝 (0*d*b)) := by
    apply (hχ'.mul hb).congr'
    exact Eventually.of_forall (fun s ↦ Finset.mul_prod_erase _ (fun ψ ↦ response ρ S ψ s)
      (Finset.mem_univ χ))
  exact ha (by simpa only [zero_mul] using tendsto_nhds_unique hta hprod)

theorem hit [IsCyclic G]
    (h : ∀ χ : G →* ℂˣ, χ ≠ 1 → Limit (LSeries ρ χ S))
    (f : AboveMap (reader ρ S) T) (t : G) :
    ∃ v : Outside (↑S : Set (Place K)), reader ρ S v = t ∧ (Primes.norm v.val).Prime := by
  apply cyclic_hit (g:=reader ρ S) _ _ t
  · obtain ⟨c,hc,h'⟩ := principal_pole ρ S
    refine ⟨LSeries ρ 1 S,c,hc,?_,h'⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact wave_prod ρ S 1 hs
  · intro χ hχ
    obtain ⟨c,hc,h'⟩ := nonprincipal h f hχ
    refine ⟨LSeries ρ χ S,c,hc,?_,?_⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact wave_prod ρ S χ hs
    · simpa only [Pi.one_apply,one_mul] using h'

end BUFM.Cheb
end


end
