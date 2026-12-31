import CoreBatch18135


-- LCPadicFieldIntegers
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file PadicField/Integers.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 3800
set_option linter.unusedSectionVars false

/-!
# Valuation and ring of integers of a finite extension of `ℚ_[p]`

For a field `K` finite over `ℚ_[p]` we define

* `PadicField.valuation p K : Valuation K ℝ≥0`, the valuation given by the canonical absolute value;
* `PadicField.integers p K : ValuationSubring K`, the closed unit ball, and its type synonym
  `PadicField.Integers p K` (notation `𝒪 p K`), which is a discrete valuation ring;
* `PadicField.v p x : ℤ`, the normalised valuation (`v π = 1` for a uniformiser `π`).

The value group is discrete because `‖x‖ ^ [K : ℚ_[p]]! ∈ p ^ ℤ`
(`PadicField.nrm_pow_expo`).
-/

open Polynomial NNReal

namespace PadicField

variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [Algebra ℚ_[p] K]

section Discrete

variable [FiniteDimensional ℚ_[p] K]

/-- A common multiple of the degrees of all elements of `K` over `ℚ_[p]`, namely `[K : ℚ_[p]]!`.
-/
noncomputable def expo : ℕ := (Module.finrank ℚ_[p] K).factorial

omit [FiniteDimensional ℚ_[p] K] in
theorem expo_pos : 0 < expo p K := Nat.factorial_pos _

variable {p K}

theorem exists_nrm_pow_expo_eq {x : K} (hx : x ≠ 0) :
    ∃ m : ℤ, nrm p K x ^ expo p K = (p : ℝ) ^ (-m) := by
  let y := Algebra.norm ℚ_[p] x
  have hy : y ≠ 0 := mt Algebra.norm_eq_zero_iff.mp hx
  obtain ⟨c, hc⟩ : Module.finrank ℚ_[p] K ∣ expo p K :=
    Nat.dvd_factorial Module.finrank_pos le_rfl
  refine ⟨y.valuation * c, ?_⟩
  rw [hc, pow_mul, ← norm_product, Padic.norm_eq_zpow_neg_valuation hy,
    ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

open scoped Classical in
variable (p) in
/-- The (unnormalised) additive valuation: `‖x‖ ^ expo = p ^ (- wval x)`. -/
noncomputable def wval (x : K) : ℤ :=
  if hx : x = 0 then 0 else (exists_nrm_pow_expo_eq (p := p) hx).choose

theorem nrm_pow_expo {x : K} (hx : x ≠ 0) :
    nrm p K x ^ expo p K = (p : ℝ) ^ (-wval p x) := by
  rw [wval, dif_neg hx]
  exact (exists_nrm_pow_expo_eq (p := p) hx).choose_spec

theorem one_lt_p_real : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

theorem zpow_p_injective : Function.Injective fun m : ℤ ↦ (p : ℝ) ^ m :=
  zpow_right_injective₀ (by exact_mod_cast hp.out.pos) one_lt_p_real.ne'

theorem wval_eq_iff {x : K} (hx : x ≠ 0) (m : ℤ) :
    wval p x = m ↔ nrm p K x ^ expo p K = (p : ℝ) ^ (-m) := by
  rw [nrm_pow_expo hx]
  constructor
  · rintro rfl; rfl
  · intro h; simpa using zpow_p_injective h

theorem wval_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : wval p (x * y) = wval p x + wval p y := by
  rw [wval_eq_iff (mul_ne_zero hx hy), nrm_mul, mul_pow, nrm_pow_expo hx, nrm_pow_expo hy,
    ← zpow_add₀ (by exact_mod_cast hp.out.ne_zero), neg_add]

@[simp]
theorem wval_one : wval p (1 : K) = 0 := by
  rw [wval_eq_iff one_ne_zero]; simp

theorem wval_inv {x : K} (hx : x ≠ 0) : wval p x⁻¹ = -wval p x := by
  have := wval_mul (p := p) hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, wval_one] at this
  linarith

theorem wval_pow {x : K} (hx : x ≠ 0) (n : ℕ) : wval p (x ^ n) = n * wval p x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, wval_mul (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem wval_zpow {x : K} (hx : x ≠ 0) (n : ℤ) : wval p (x ^ n) = n * wval p x := by
  rcases n with n | n
  · simpa using wval_pow hx n
  · rw [zpow_negSucc, wval_inv (pow_ne_zero _ hx), wval_pow hx, Int.negSucc_eq]; push_cast; ring

theorem wval_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : wval p (x / y) = wval p x - wval p y := by
  rw [div_eq_mul_inv, wval_mul hx (inv_ne_zero hy), wval_inv hy, sub_eq_add_neg]

theorem nrm_le_one_iff_wval_nonneg {x : K} (hx : x ≠ 0) : nrm p K x ≤ 1 ↔ 0 ≤ wval p x := by
  rw [← pow_le_one_iff_of_nonneg (nrm_nonneg x) (expo_pos p K).ne', nrm_pow_expo hx,
    zpow_le_one_iff_right₀ one_lt_p_real]
  omega

theorem nrm_lt_one_iff_wval_pos {x : K} (hx : x ≠ 0) : nrm p K x < 1 ↔ 0 < wval p x := by
  rw [← pow_lt_one_iff_of_nonneg (nrm_nonneg x) (expo_pos p K).ne', nrm_pow_expo hx,
    zpow_lt_one_iff_right₀ one_lt_p_real]
  omega

theorem nrm_eq_one_iff_wval_eq_zero {x : K} (hx : x ≠ 0) : nrm p K x = 1 ↔ wval p x = 0 := by
  rw [wval_eq_iff hx]; simp [pow_eq_one_iff_of_nonneg (nrm_nonneg x) (expo_pos p K).ne']

theorem nrm_le_iff_wval_le {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    nrm p K x ≤ nrm p K y ↔ wval p y ≤ wval p x := by
  have hy' : 0 < nrm p K y := nrm_pos_iff.2 hy
  rw [← div_le_one hy', ← nrm_div, nrm_le_one_iff_wval_nonneg (div_ne_zero hx hy), wval_div hx hy]
  omega

theorem nrm_lt_iff_wval_lt {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    nrm p K x < nrm p K y ↔ wval p y < wval p x := by
  rw [← not_le, nrm_le_iff_wval_le hy hx, not_le]

@[simp]
theorem wval_natCast_p : wval p (p : K) = expo p K := by
  have hp0 : (p : K) ≠ 0 := by
    have : (p : K) = algebraMap ℚ_[p] K p := by simp
    rw [this, map_ne_zero_iff _ (algebraMap ℚ_[p] K).injective]
    exact_mod_cast hp.out.ne_zero
  rw [wval_eq_iff hp0]
  have : (p : K) = algebraMap ℚ_[p] K p := by simp
  rw [this, nrm_algebraMap, padicNormE.norm_p, inv_pow, ← zpow_natCast, zpow_neg]

theorem natCast_p_ne_zero : (p : K) ≠ 0 := by
  intro h
  have := wval_natCast_p (p := p) (K := K)
  rw [h, wval, dif_pos rfl] at this
  exact (expo_pos p K).ne' (by exact_mod_cast this.symm)

end Discrete

section Valuation

variable [Algebra.IsAlgebraic ℚ_[p] K]

/-- The valuation `K → ℝ≥0` given by the canonical absolute value. -/
noncomputable def valuation : Valuation K ℝ≥0 where
  toFun x := ⟨nrm p K x, nrm_nonneg x⟩
  map_zero' := by simp only [map_zero]; rfl
  map_one' := by simp only [map_one]; rfl
  map_mul' x y := by simp only [map_mul]; rfl
  map_add_le_max' x y := by
    change nrm p K (x + y) ≤ max (nrm p K x) (nrm p K y)
    exact nrm_add_le_max x y

variable {p K} in
@[simp]
theorem coe_valuation (x : K) : (valuation p K x : ℝ) = nrm p K x := rfl

/-- The ring of integers, as a valuation subring: the closed unit ball. -/
noncomputable def integers : ValuationSubring K := (valuation p K).valuationSubring

variable {p K} in
theorem mem_integers {x : K} : x ∈ integers p K ↔ nrm p K x ≤ 1 := by
  rw [integers, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]; rfl

/-- The ring of integers of `K`, as a type. -/
def Integers : Type _ := integers p K

@[inherit_doc] scoped notation "𝒪" => PadicField.Integers

namespace Integers

noncomputable instance : CommRing (𝒪 p K) := inferInstanceAs (CommRing (integers p K))
instance : IsDomain (𝒪 p K) := inferInstanceAs (IsDomain (integers p K))
noncomputable instance {L : Type*} [Ring L] [Algebra K L] : Algebra (𝒪 p K) L :=
  Algebra.compHom L (integers p K).toSubring.subtype
instance {L : Type*} [Ring L] [Algebra K L] : IsScalarTower (𝒪 p K) K L :=
  .of_algebraMap_eq' rfl

instance : IsFractionRing (𝒪 p K) K := inferInstanceAs (IsFractionRing (integers p K) K)
instance : ValuationRing (𝒪 p K) := inferInstanceAs (ValuationRing (integers p K))
instance : IsLocalRing (𝒪 p K) := inferInstanceAs (IsLocalRing (integers p K))
instance : IsIntegrallyClosed (𝒪 p K) :=
  inferInstanceAs (IsIntegrallyClosed (integers p K))

variable {p K}

/-- The underlying element of `K`. -/
noncomputable abbrev val (x : 𝒪 p K) : K := algebraMap (𝒪 p K) K x

noncomputable instance : CoeHead (𝒪 p K) K := ⟨val⟩

theorem coe_eq_algebraMap (x : 𝒪 p K) : (x : K) = algebraMap (𝒪 p K) K x := rfl

@[ext]
theorem ext {x y : 𝒪 p K} (h : (x : K) = y) : x = y := Subtype.ext h

theorem coe_injective : Function.Injective (algebraMap (𝒪 p K) K) := fun _ _ h ↦ ext h

theorem nrm_coe_le_one (x : 𝒪 p K) : nrm p K (x : K) ≤ 1 := mem_integers.1 (Subtype.prop x)

/-- Build an element of `𝒪 p K` from an element of norm `≤ 1`. -/
noncomputable def mk (x : K) (hx : nrm p K x ≤ 1) : 𝒪 p K := ⟨x, mem_integers.2 hx⟩

@[simp]
theorem coe_mk (x : K) (hx : nrm p K x ≤ 1) : ((mk x hx : 𝒪 p K) : K) = x := rfl

@[simp] theorem coe_zero : ((0 : 𝒪 p K) : K) = 0 := rfl
@[simp] theorem coe_one : ((1 : 𝒪 p K) : K) = 1 := rfl
@[simp] theorem coe_add (x y : 𝒪 p K) : ((x + y : 𝒪 p K) : K) = x + y := rfl
@[simp] theorem coe_mul (x y : 𝒪 p K) : ((x * y : 𝒪 p K) : K) = x * y := rfl
@[simp] theorem coe_neg (x : 𝒪 p K) : ((-x : 𝒪 p K) : K) = -x := rfl
@[simp] theorem coe_sub (x y : 𝒪 p K) : ((x - y : 𝒪 p K) : K) = x - y := rfl
@[simp] theorem coe_pow (x : 𝒪 p K) (n : ℕ) : ((x ^ n : 𝒪 p K) : K) = (x : K) ^ n := rfl

@[simp]
theorem coe_eq_zero_iff {x : 𝒪 p K} : (x : K) = 0 ↔ x = 0 :=
  ⟨fun h ↦ ext h, fun h ↦ h ▸ rfl⟩

theorem isUnit_iff_nrm_eq_one {x : 𝒪 p K} : IsUnit x ↔ nrm p K (x : K) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    set a : K := ((u : 𝒪 p K) : K)
    set b : K := (((u⁻¹ : Units (𝒪 p K)) : 𝒪 p K) : K)
    have h1 : nrm p K a ≤ 1 := nrm_coe_le_one _
    have h2 : nrm p K b ≤ 1 := nrm_coe_le_one _
    have h3 : nrm p K a * nrm p K b = 1 := by
      rw [← nrm_mul]
      simp only [a, b, ← coe_mul, Units.mul_inv, coe_one, nrm_one]
    nlinarith [nrm_nonneg (p := p) a, nrm_nonneg (p := p) b]
  · intro h
    have hx : (x : K) ≠ 0 := by intro h0; rw [h0] at h; simp at h
    refine isUnit_of_mul_eq_one _ (mk (p:=p) (x : K)⁻¹ (by rw [nrm_inv, h, inv_one])) ?_
    ext; simp [hx]

theorem mem_maximalIdeal_iff {x : 𝒪 p K} :
    x ∈ IsLocalRing.maximalIdeal (𝒪 p K) ↔ nrm p K (x : K) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_nrm_eq_one]
  exact ⟨fun h ↦ lt_of_le_of_ne (nrm_coe_le_one x) h, fun h ↦ h.ne⟩

end Integers

end Valuation

end PadicField





end


-- LCPadicFieldUniformizer
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file PadicField/Uniformizer.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 3800
set_option linter.unusedSectionVars false

/-!
# Normalised valuation, uniformisers, and `𝒪 p K` is a discrete valuation ring

The values `wval p x` of nonzero elements form a nonzero subgroup of `ℤ`; we let `valGen p K` be its
positive generator, and define the normalised valuation `v p x = wval p x / valGen p K`.
A uniformiser is an element `π` with `v p π = 1`.

## Main results

* `PadicField.v_mul`, `PadicField.v_inv`, ...: `v` is a homomorphism on `Kˣ`.
* `PadicField.exists_uniformizer`: uniformisers exist.
* `PadicField.eq_zpow_mul_unit`: `x = π ^ v x * u` with `‖u‖ = 1`.
* `PadicField.Integers.isDiscreteValuationRing`: `𝒪 p K` is a DVR.
-/

open Polynomial

namespace PadicField

variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

theorem exists_wval_pos : ∃ k : ℕ, 0 < k ∧ ∃ x : K, x ≠ 0 ∧ wval p x = k :=
  ⟨expo p K, expo_pos p K, p, natCast_p_ne_zero, wval_natCast_p⟩

open scoped Classical in
/-- The positive generator of the value group `wval p (Kˣ) ⊆ ℤ`. -/
noncomputable def valGen : ℕ := Nat.find (exists_wval_pos p K)

theorem valGen_pos : 0 < valGen p K := by
  classical
  exact (Nat.find_spec (exists_wval_pos p K)).1

open scoped Classical in
theorem valGen_le {k : ℕ} (hk : 0 < k) {x : K} (hx : x ≠ 0) (hw : wval p x = k) :
    valGen p K ≤ k :=
  Nat.find_min' (exists_wval_pos p K) ⟨hk, x, hx, hw⟩

variable {p K}

theorem exists_wval_eq_valGen : ∃ x : K, x ≠ 0 ∧ wval p x = valGen p K := by
  classical
  exact (Nat.find_spec (exists_wval_pos p K)).2

theorem valGen_dvd_wval {x : K} (hx : x ≠ 0) : (valGen p K : ℤ) ∣ wval p x := by
  classical
  obtain ⟨π, hπ0, hπ⟩ := exists_wval_eq_valGen (p := p) (K := K)
  have hg : (0 : ℤ) < valGen p K := by exact_mod_cast valGen_pos p K
  set q := wval p x / valGen p K
  set r := wval p x % valGen p K
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hg.ne'
  have hrg : r < valGen p K := Int.emod_lt_of_pos _ hg
  have hy : x / π ^ q ≠ 0 := div_ne_zero hx (zpow_ne_zero _ hπ0)
  have hwy : wval p (x / π ^ q) = r := by
    rw [wval_div hx (zpow_ne_zero _ hπ0), wval_zpow hπ0, hπ]
    have := Int.emod_def (wval p x) (valGen p K)
    linear_combination -this
  rcases hr0.lt_or_eq with hr | hr
  · exfalso
    have := valGen_le p K (k := r.toNat) (by omega) hy (by rw [hwy]; omega)
    omega
  · exact Int.dvd_of_emod_eq_zero hr.symm

variable (p) in
/-- The normalised valuation, with `v p π = 1` for a uniformiser `π` (and `v p 0 = 0`). -/
noncomputable def v (x : K) : ℤ := wval p x / valGen p K

theorem wval_eq_v_mul {x : K} (hx : x ≠ 0) : wval p x = v p x * valGen p K := by
  rw [v, Int.ediv_mul_cancel (valGen_dvd_wval hx)]

theorem v_eq_iff {x : K} (hx : x ≠ 0) (n : ℤ) : v p x = n ↔ wval p x = n * valGen p K := by
  have hg : (valGen p K : ℤ) ≠ 0 := by exact_mod_cast (valGen_pos p K).ne'
  rw [wval_eq_v_mul hx]
  exact ⟨fun h ↦ by rw [h], fun h ↦ mul_right_cancel₀ hg h⟩

theorem v_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : v p (x * y) = v p x + v p y := by
  rw [v_eq_iff (mul_ne_zero hx hy), wval_mul hx hy, wval_eq_v_mul hx, wval_eq_v_mul hy]; ring

@[simp]
theorem v_one : v p (1 : K) = 0 := by simp [v]

theorem v_inv {x : K} (hx : x ≠ 0) : v p x⁻¹ = -v p x := by
  rw [v_eq_iff (inv_ne_zero hx), wval_inv hx, wval_eq_v_mul hx]; ring

theorem v_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : v p (x / y) = v p x - v p y := by
  rw [div_eq_mul_inv, v_mul hx (inv_ne_zero hy), v_inv hy, sub_eq_add_neg]

theorem v_pow {x : K} (hx : x ≠ 0) (n : ℕ) : v p (x ^ n) = n * v p x := by
  rw [v_eq_iff (pow_ne_zero _ hx), wval_pow hx, wval_eq_v_mul hx]; ring

theorem v_zpow {x : K} (hx : x ≠ 0) (n : ℤ) : v p (x ^ n) = n * v p x := by
  rw [v_eq_iff (zpow_ne_zero _ hx), wval_zpow hx, wval_eq_v_mul hx]; ring

theorem nrm_le_one_iff_v_nonneg {x : K} (hx : x ≠ 0) : nrm p K x ≤ 1 ↔ 0 ≤ v p x := by
  have hg : (0 : ℤ) < valGen p K := by exact_mod_cast valGen_pos p K
  rw [nrm_le_one_iff_wval_nonneg hx, wval_eq_v_mul hx]
  exact ⟨fun h ↦ nonneg_of_mul_nonneg_left h hg, fun h ↦ mul_nonneg h hg.le⟩

theorem nrm_lt_one_iff_v_pos {x : K} (hx : x ≠ 0) : nrm p K x < 1 ↔ 0 < v p x := by
  have hg : (0 : ℤ) < valGen p K := by exact_mod_cast valGen_pos p K
  rw [nrm_lt_one_iff_wval_pos hx, wval_eq_v_mul hx]
  exact ⟨fun h ↦ pos_of_mul_pos_left h hg.le, fun h ↦ mul_pos h hg⟩

theorem nrm_eq_one_iff_v_eq_zero {x : K} (hx : x ≠ 0) : nrm p K x = 1 ↔ v p x = 0 := by
  rw [nrm_eq_one_iff_wval_eq_zero hx, wval_eq_v_mul hx]
  have hg : (valGen p K : ℤ) ≠ 0 := by exact_mod_cast (valGen_pos p K).ne'
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h hg
  · intro h; rw [h, zero_mul]

theorem nrm_le_iff_v_le {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    nrm p K x ≤ nrm p K y ↔ v p y ≤ v p x := by
  have hg : (0 : ℤ) < valGen p K := by exact_mod_cast valGen_pos p K
  rw [nrm_le_iff_wval_le hx hy, wval_eq_v_mul hx, wval_eq_v_mul hy]
  exact mul_le_mul_right hg

theorem nrm_lt_iff_v_lt {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    nrm p K x < nrm p K y ↔ v p y < v p x := by
  rw [← not_le, nrm_le_iff_v_le hy hx, not_le]

/-- The absolute value is determined by the valuation. -/
theorem nrm_eq_iff_v_eq {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    nrm p K x = nrm p K y ↔ v p x = v p y := by
  rw [le_antisymm_iff, le_antisymm_iff, nrm_le_iff_v_le hx hy, nrm_le_iff_v_le hy hx, and_comm]

variable (p K) in
/-- A uniformiser of `K`: an element of normalised valuation one. -/
def IsUniformizer (π : K) : Prop := v p π = 1

theorem IsUniformizer.ne_zero {π : K} (h : IsUniformizer p K π) : π ≠ 0 := by
  rintro rfl; simp [IsUniformizer, v, wval] at h

variable (p K) in
theorem exists_uniformizer : ∃ π : K, IsUniformizer p K π := by
  obtain ⟨π, hπ0, hπ⟩ := exists_wval_eq_valGen (p := p) (K := K)
  exact ⟨π, (v_eq_iff hπ0 1).2 (by rw [hπ]; ring)⟩

variable (p K) in
/-- A chosen uniformiser of `K`. -/
noncomputable def uniformizer : K := (exists_uniformizer p K).choose

theorem uniformizer_spec : IsUniformizer p K (uniformizer p K) :=
  (exists_uniformizer p K).choose_spec

theorem IsUniformizer.nrm_lt_one {π : K} (h : IsUniformizer p K π) : nrm p K π < 1 := by
  rw [nrm_lt_one_iff_v_pos h.ne_zero, h]; exact one_pos

/-- Every nonzero element is a power of a uniformiser times a unit. -/
theorem eq_zpow_mul_unit {π : K} (hπ : IsUniformizer p K π) {x : K} (hx : x ≠ 0) :
    ∃ u : K, nrm p K u = 1 ∧ x = π ^ v p x * u := by
  refine ⟨x / π ^ v p x, ?_, ?_⟩
  · have h0 : π ^ v p x ≠ 0 := zpow_ne_zero _ hπ.ne_zero
    rw [nrm_eq_one_iff_v_eq_zero (div_ne_zero hx h0), v_div hx h0, v_zpow hπ.ne_zero, hπ]
    ring
  · rw [mul_div_cancel₀ _ (zpow_ne_zero _ hπ.ne_zero)]

theorem v_natCast_p : v p (p : K) = expo p K / valGen p K := by
  rw [v, wval_natCast_p]

namespace Integers

variable (p K)

/-- A uniformiser, as an element of `𝒪 p K`. -/
noncomputable def ϖ : 𝒪 p K :=
  mk (uniformizer p K) uniformizer_spec.nrm_lt_one.le

variable {p K}

@[simp]
theorem coe_ϖ : ((ϖ p K : 𝒪 p K) : K) = uniformizer p K := rfl

theorem irreducible_ϖ : Irreducible (ϖ p K) := by
  have hπ := uniformizer_spec (p := p) (K := K)
  refine ⟨fun h ↦ ?_, fun a b hab ↦ ?_⟩
  · rw [isUnit_iff_nrm_eq_one, coe_ϖ] at h
    exact hπ.nrm_lt_one.ne h
  · have ha : (a : K) ≠ 0 := by
      rintro h; rw [coe_eq_zero_iff] at h; subst h
      have := congrArg (fun x : 𝒪 p K ↦ (x : K)) hab
      simp only [coe_ϖ, coe_zero, zero_mul] at this
      exact hπ.ne_zero this
    have hb : (b : K) ≠ 0 := by
      rintro h; rw [coe_eq_zero_iff] at h; subst h
      have := congrArg (fun x : 𝒪 p K ↦ (x : K)) hab
      simp only [coe_ϖ, coe_zero, mul_zero] at this
      exact hπ.ne_zero this
    have hv : v p (a : K) + v p (b : K) = 1 := by
      rw [← v_mul ha hb, ← coe_mul, ← hab, coe_ϖ]; exact hπ
    have hva := (nrm_le_one_iff_v_nonneg ha).1 (nrm_coe_le_one a)
    have hvb := (nrm_le_one_iff_v_nonneg hb).1 (nrm_coe_le_one b)
    rcases (show v p (a : K) = 0 ∨ v p (b : K) = 0 by omega) with h | h
    · left; rw [isUnit_iff_nrm_eq_one, nrm_eq_one_iff_v_eq_zero ha]; exact h
    · right; rw [isUnit_iff_nrm_eq_one, nrm_eq_one_iff_v_eq_zero hb]; exact h

theorem associated_ϖ_pow {x : 𝒪 p K} (hx : x ≠ 0) :
    Associated (ϖ p K ^ (v p (x : K)).toNat) x := by
  have hx' : (x : K) ≠ 0 := fun h ↦ hx (coe_eq_zero_iff.1 h)
  have hπ := uniformizer_spec (p := p) (K := K)
  obtain ⟨u, hu, hxu⟩ := eq_zpow_mul_unit hπ hx'
  have hv := (nrm_le_one_iff_v_nonneg hx').1 (nrm_coe_le_one x)
  have hunit : IsUnit (mk u hu.le : 𝒪 p K) := by rw [isUnit_iff_nrm_eq_one]; exact hu
  refine ⟨hunit.unit, ext ?_⟩
  simp only [IsUnit.unit_spec, coe_mul, coe_pow, coe_ϖ, coe_mk]
  rw [← zpow_natCast, Int.toNat_of_nonneg hv]
  exact hxu.symm

instance isDiscreteValuationRing : IsDiscreteValuationRing (𝒪 p K) :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨ϖ p K, irreducible_ϖ, fun hx ↦ ⟨_, associated_ϖ_pow hx⟩⟩

theorem v_coe_nonneg (x : 𝒪 p K) : 0 ≤ v p (x : K) := by
  by_cases hx : (x : K) = 0
  · simp [hx, v, wval]
  · exact (nrm_le_one_iff_v_nonneg hx).1 (nrm_coe_le_one x)

theorem dvd_iff_v_le {a b : 𝒪 p K} (ha : a ≠ 0) :
    a ∣ b ↔ b = 0 ∨ v p (a : K) ≤ v p (b : K) := by
  have ha' : (a : K) ≠ 0 := fun h ↦ ha (coe_eq_zero_iff.1 h)
  constructor
  · rintro ⟨c, rfl⟩
    by_cases hc : c = 0
    · left; simp [hc]
    · right
      have hc' : (c : K) ≠ 0 := fun h ↦ hc (coe_eq_zero_iff.1 h)
      rw [coe_mul, v_mul ha' hc']
      linarith [v_coe_nonneg c]
  · rintro (rfl | h)
    · exact dvd_zero a
    · by_cases hb : b = 0
      · rw [hb]; exact dvd_zero a
      have hb' : (b : K) ≠ 0 := fun h ↦ hb (coe_eq_zero_iff.1 h)
      refine ⟨mk ((b : K) / a) ?_, ext ?_⟩
      · rw [nrm_le_one_iff_v_nonneg (div_ne_zero hb' ha'), v_div hb' ha']; linarith
      · simp [mul_div_cancel₀ _ ha']

theorem maximalIdeal_eq_span : IsLocalRing.maximalIdeal (𝒪 p K) = Ideal.span {ϖ p K} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 irreducible_ϖ

theorem v_ϖ : v p ((ϖ p K : 𝒪 p K) : K) = 1 := uniformizer_spec

theorem mem_maximalIdeal_pow_iff {x : 𝒪 p K} (n : ℕ) :
    x ∈ IsLocalRing.maximalIdeal (𝒪 p K) ^ n ↔ x = 0 ∨ (n : ℤ) ≤ v p (x : K) := by
  have hϖ : (ϖ p K : 𝒪 p K) ≠ 0 := irreducible_ϖ.ne_zero
  rw [maximalIdeal_eq_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    dvd_iff_v_le (pow_ne_zero _ hϖ), coe_pow,
    v_pow (fun h ↦ hϖ (coe_eq_zero_iff.1 h)), v_ϖ, mul_one]

end Integers

end PadicField



end


-- LCPadicFieldComplete
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file PadicField/Complete.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

/-!
# Completeness and Hensel's lemma

A field `K` finite over `ℚ_[p]` is complete for its absolute value (it is finite dimensional over
the complete field `ℚ_[p]`). We record this in the elementary form needed later
(`PadicField.exists_limit`: geometrically convergent sequences have limits), and deduce that
`𝒪 p K` is `𝔪`-adically complete, hence Henselian (`PadicField.Integers.henselianLocalRing`).
-/

open Polynomial IsLocalRing

namespace PadicField

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

theorem nrm_sub_le_of_le_geometric {x : ℕ → K} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (hx : ∀ n, nrm p K (x (n + 1) - x n) ≤ r ^ n) {m n : ℕ} (hmn : n ≤ m) :
    nrm p K (x m - x n) ≤ r ^ n := by
  induction m, hmn using Nat.le_induction with
  | base => simpa using pow_nonneg hr0 n
  | succ m hnm ih =>
    have : x (m + 1) - x n = (x (m + 1) - x m) + (x m - x n) := by ring
    rw [this]
    exact (nrm_add_le_max _ _).trans
      (max_le ((hx m).trans (pow_le_pow_of_le_one hr0 hr hnm)) ih)

/-- Completeness of `K`: a sequence whose successive differences are bounded by a geometric
sequence with ratio `< 1` converges, with the same bounds for the distance to the limit. -/
theorem exists_limit {x : ℕ → K} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (hx : ∀ n, nrm p K (x (n + 1) - x n) ≤ r ^ n) :
    ∃ y : K, ∀ n, nrm p K (y - x n) ≤ r ^ n := by
  letI : NormedField K := (nrm p K).toNormedField
  letI := nrmAlgebra p K
  haveI : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  have hdist : ∀ n, dist (x n) (x (n + 1)) ≤ 1 * r ^ n := by
    intro n
    rw [one_mul, dist_comm]
    exact hx n
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r 1 hr hdist)
  refine ⟨y, fun n ↦ ?_⟩
  have hlim : Filter.Tendsto (fun m ↦ nrm p K (x m - x n)) Filter.atTop
      (nhds (nrm p K (y - x n))) := by
    have := (hy.sub_const (x n)).norm
    exact this
  refine le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨n, fun m hm ↦ ?_⟩)
  exact nrm_sub_le_of_le_geometric hr0 hr.le hx hm

namespace Integers

theorem mem_maximalIdeal_pow_iff_nrm (x : 𝒪 p K) (n : ℕ) :
    x ∈ maximalIdeal (𝒪 p K) ^ n ↔ nrm p K (x : K) ≤ nrm p K (uniformizer p K) ^ n := by
  rw [mem_maximalIdeal_pow_iff]
  have hπ := uniformizer_spec (p := p) (K := K)
  by_cases hx : x = 0
  · simp [hx, pow_nonneg (nrm_nonneg _)]
  have hx' : (x : K) ≠ 0 := fun h ↦ hx (coe_eq_zero_iff.1 h)
  rw [← nrm_pow, nrm_le_iff_v_le hx' (pow_ne_zero _ hπ.ne_zero), v_pow hπ.ne_zero, hπ, mul_one]
  simp [hx]

theorem smul_top_eq (n : ℕ) :
    (maximalIdeal (𝒪 p K) ^ n • ⊤ : Submodule (𝒪 p K) (𝒪 p K)) =
      maximalIdeal (𝒪 p K) ^ n := by
  rw [smul_eq_mul, Ideal.mul_top]

instance isAdicComplete : IsAdicComplete (maximalIdeal (𝒪 p K)) (𝒪 p K) where
  haus' x hx := by
    by_contra h
    have hx' : (x : K) ≠ 0 := fun h' ↦ h (coe_eq_zero_iff.1 h')
    obtain ⟨n, hn⟩ := exists_nat_gt (v p (x : K))
    have := hx n
    rw [SModEq.sub_mem, sub_zero, smul_top_eq, mem_maximalIdeal_pow_iff] at this
    rcases this with h0 | h0
    · exact h h0
    · omega
  prec' f hf := by
    have hπ := uniformizer_spec (p := p) (K := K)
    set r := nrm p K (uniformizer p K)
    have hr0 : 0 ≤ r := nrm_nonneg _
    have hr1 : r < 1 := hπ.nrm_lt_one
    have hstep : ∀ n, nrm p K ((f (n + 1) : K) - f n) ≤ r ^ n := by
      intro n
      have := hf (Nat.le_succ n)
      rw [SModEq.sub_mem, smul_top_eq, ← neg_mem_iff, neg_sub, mem_maximalIdeal_pow_iff_nrm,
        coe_sub] at this
      exact this
    obtain ⟨y, hy⟩ := exists_limit (x := fun n ↦ (f n : K)) hr0 hr1 hstep
    have hy1 : nrm p K y ≤ 1 := by
      have : y = (y - f 0) + f 0 := by ring
      rw [this]
      exact (nrm_add_le_max _ _).trans (max_le ((hy 0).trans (by simp)) (nrm_coe_le_one _))
    refine ⟨mk y hy1, fun n ↦ ?_⟩
    rw [SModEq.sub_mem, smul_top_eq, ← neg_mem_iff, neg_sub, mem_maximalIdeal_pow_iff_nrm,
      coe_sub, coe_mk]
    exact hy n

/-- Hensel's lemma holds in `𝒪 p K`. -/
instance henselianLocalRing : HenselianLocalRing (𝒪 p K) where
  is_henselian f hf a₀ h₁ h₂ :=
    (IsAdicComplete.henselianRing (𝒪 p K) (maximalIdeal (𝒪 p K))).is_henselian f hf a₀ h₁
      (h₂.map _)

end Integers

end PadicField

end
