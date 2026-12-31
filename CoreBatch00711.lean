import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.Basic
import CoreBatch00676
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.Roots


-- AxProducts
section




/-! # Bounds on elementary symmetric functions over an ultrametric field -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


variable {E : Type v} [NormedField E] {R : ℝ}

theorem prod_le (s : Multiset E) (h : ∀ z ∈ s, ‖z‖ ≤ R) (hR : 0 ≤ R) :
    ‖s.prod‖ ≤ R ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
    exact mul_le_mul (h z (by simp)) (ih (fun y hy ↦ h y (Multiset.mem_cons_of_mem hy)))
      (norm_nonneg _) hR

theorem prod_lt (s : Multiset E) (h : ∀ z ∈ s, R < ‖z‖) (hR : 0 < R)
    (hs : 0 < s.card) : R ^ s.card < ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | cons z s ih =>
    rw [Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
    have hz := h z (by simp)
    by_cases he : s = 0
    · simpa [he] using hz
    have hp := ih (fun y hy ↦ h y (Multiset.mem_cons_of_mem hy))
      (Multiset.card_pos.mpr he)
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hz (pow_pos hR _))
      (mul_le_mul_of_nonneg_left hp.le (norm_nonneg z))

theorem norm_sum [IsUltrametricDist E] (s : Multiset E)
    (h : ∀ z ∈ s, ‖z‖ ≤ R) (hR : 0 ≤ R) : ‖s.sum‖ ≤ R := by
  induction s using Multiset.induction_on with
  | empty => simpa using hR
  | cons z s ih =>
    rw [Multiset.sum_cons]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h z (by simp)) (ih fun y hy ↦ h y (Multiset.mem_cons_of_mem hy)))

theorem esymm_le [IsUltrametricDist E] (s : Multiset E) (h : ∀ z ∈ s, ‖z‖ ≤ R)
    (hR : 0 ≤ R) (d : ℕ) : ‖s.esymm d‖ ≤ R ^ d := by
  apply norm_sum _ _ (pow_nonneg hR _)
  intro z hz
  obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hz
  obtain ⟨ht,hc⟩ := Multiset.mem_powersetCard.mp ht
  rw [← hc]
  exact prod_le t (fun z hz ↦ h z (Multiset.mem_of_le ht hz)) hR

end BUFM.FixedField
end

end


-- AxTranslate
section



/-! # Factoring the translated polynomial in a larger field -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open Polynomial
variable {K : Type u} [Field K] {E : Type v} [NormedField E]
    {f : K[X]} {x : E} {R : ℝ} {σ : K →+* E}

theorem hasse_map {S : Type*} [Field S] (σ : K →+* S) (f : K[X]) (j : ℕ) :
    (hasseDeriv j f).map σ = hasseDeriv j (f.map σ) := by
  ext n
  rw [coeff_map,hasseDeriv_coeff,hasseDeriv_coeff,coeff_map,map_mul,map_natCast]

theorem translate (σ : K →+* E) (x : E) (s : Multiset K) :
    taylor x (((s.map fun a ↦ X - C a).prod : K[X]).map σ) =
      ((s.map (fun a ↦ σ a - x)).map fun b ↦ X - C b).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,taylor_mul,ih,
      Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_sub,map_X,
      map_C,map_sub,taylor_X,taylor_C,C_sub]
    simp [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]

theorem translated_bound [IsUltrametricDist E] (hf : f.Monic)
    (hs : f.roots.card = f.natDegree)
    (hR : 0 ≤ R) (h : ∀ y ∈ f.roots, ‖σ y - x‖ ≤ R) (hj : j ≤ f.natDegree) :
    ‖((hasseDeriv j f).map σ).eval x‖ ≤ R ^ (f.natDegree - j) := by
  have ht := translate σ x f.roots
  rw [prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf hs] at ht
  have hk : j ≤ (f.roots.map fun y ↦ σ y - x).card := by rwa [Multiset.card_map,hs]
  rw [hasse_map,← taylor_coeff,ht,Multiset.prod_X_sub_C_coeff _ hk,Multiset.card_map,
    hs,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  apply esymm_le _ _ hR
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
  exact h y hy

end BUFM.FixedField
end

end


-- AxRoot
section



/-! # The product formula locates an individual root -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open Polynomial
variable {K : Type u} [Field K] {E : Type v} [NormedField E]
    {f : K[X]} {x : E} {R : ℝ} {σ : K →+* E}

theorem evaluated_product (σ : K →+* E) (x : E) (s : Multiset K) :
    (((s.map fun a ↦ X - C a).prod : K[X]).map σ).eval x =
      (s.map fun y ↦ x - σ y).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,eval_mul,ih]
    simp

theorem evaluation (σ : K →+* E) (x : E) (hs : f.roots.card = f.natDegree) :
    (f.map σ).eval x =
      σ f.leadingCoeff * (f.roots.map fun y ↦ x - σ y).prod := by
  have he := congrArg (fun g : K[X] ↦ (g.map σ).eval x)
    (C_leadingCoeff_mul_prod_multiset_X_sub_C hs)
  dsimp only at he
  rw [Polynomial.map_mul,map_C,eval_mul,eval_C,evaluated_product] at he
  exact he.symm

theorem near_root [IsAlgClosed K] (hf : 0 < f.natDegree) (hR : 0 < R)
    (h : ‖(f.map σ).eval x‖ ≤ ‖σ f.leadingCoeff‖ * R^f.natDegree) :
    ∃ y ∈ f.roots, ‖σ y - x‖ ≤ R := by
  have hs := splits_iff_card_roots.mp (IsAlgClosed.splits f)
  rw [evaluation σ x hs,norm_mul] at h
  have hz : 0 < ‖σ f.leadingCoeff‖ := norm_pos_iff.mpr
    ((map_ne_zero_iff _ σ.injective).mpr (leadingCoeff_ne_zero.mpr
      (ne_zero_of_natDegree_gt hf)))
  by_contra! he
  apply not_lt_of_ge (le_of_mul_le_mul_left h hz)
  have hr : (f.roots.map fun y ↦ x - σ y).card = f.natDegree :=
    (Multiset.card_map _ _).trans hs
  rw [← hr]
  apply prod_lt _ _ hR (by rwa [hr])
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
  rw [norm_sub_rev]
  exact he y hy

end BUFM.FixedField
end

end


-- AxStep
section



/-! # One step of the uniform approximation -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open Polynomial
variable {K : Type u} [Field K] {E : Type v} [NormedField E]
    {f : K[X]} {x : E} {R : ℝ} {σ : K →+* E}

/-- A bound only on natural numbers with at most one factor of p. -/
def digitBound (E : Type v) [NormedField E] (p : ℕ) :=
  ∀ b : ℕ, 0 < b → padicValNat p b ≤ 1 → 1 ≤ ‖(b : E)‖ * (p:ℝ)

theorem hasse_leading [CharZero K] (hf : f.Monic) (hj : j ≤ f.natDegree) :
    (hasseDeriv j f).leadingCoeff = (f.natDegree.choose j : K) := by
  rw [leadingCoeff,natDegree_hasseDeriv,hasseDeriv_coeff,Nat.sub_add_cancel hj,
    ← leadingCoeff,hf.leadingCoeff,mul_one]

theorem derivative_step [IsAlgClosed K] [CharZero K] [IsUltrametricDist E]
    (hpE : digitBound E p) {ε : ℝ} (hε : 0 < ε)
    (hf : f.Monic) (hn : 1 < f.natDegree)
    (ha : ∀ z ∈ f.roots, ‖σ z - x‖ ≤ radius p ε f.natDegree) :
    ∃ j : ℕ, 0 < j ∧ j < f.natDegree ∧
      ∃ y ∈ (hasseDeriv j f).roots, ‖σ y - x‖ ≤ radius p ε (f.natDegree - j) := by
  obtain ⟨j,hj,hj',he,hc⟩ := order_exists p hn
  have hs := splits_iff_card_roots.mp (IsAlgClosed.splits f)
  have hd := Nat.sub_pos_of_lt hj'
  refine ⟨j,hj,hj',near_root (by rwa [natDegree_hasseDeriv]) (radius_pos hε p _) ?_⟩
  rw [hasse_leading hf hj'.le,map_natCast,natDegree_hasseDeriv]
  refine (translated_bound hf hs (radius_pos hε p _).le ha hj'.le).trans ?_
  have hl := hpE _ (Nat.choose_pos hj'.le) hc
  have hr := radius_step hε hd (Nat.sub_add_cancel hj'.le) he
  exact le_trans (le_mul_of_one_le_left (pow_nonneg (radius_pos hε p _).le _) hl)
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr (norm_nonneg _))

end BUFM.FixedField
end

end


-- AdicBound
section



/-! # Recovering adic divisibility from a bounded embedding -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


variable {R : Type u} [CommRing R] {E : Type v} [NormedField E]
  (φ : R →+* E) {π : R} (hp₀ : 0 < ‖φ π‖) (hp₁ : ‖φ π‖ < 1)
  (fac : ∀ a : R, a ≠ 0 → ∃ (n : ℕ) (u : Rˣ), a = π ^ n * u)
  (hb : ∀ a : R, ‖φ a‖ ≤ 1)

include hb in
theorem unit_norm (a : Rˣ) : ‖φ a‖ = 1 := by
  apply le_antisymm (hb a)
  calc
    (1 : ℝ) = ‖φ a‖ * ‖φ (a⁻¹ : Rˣ)‖ := by rw [← norm_mul,← map_mul,a.mul_inv,map_one,norm_one]
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (hb _)

include fac hp₀ in
theorem not_zero {a : R} (ha : a ≠ 0) : φ a ≠ 0 := by
  obtain ⟨n,u,rfl⟩ := fac a ha
  rw [map_mul,map_pow]
  exact mul_ne_zero (pow_ne_zero n (norm_pos_iff.mp hp₀)) (u.isUnit.map φ).ne_zero

include fac hb hp₀ hp₁ in
theorem divides_of_bound {a b : R} (h : ‖φ a‖ ≤ ‖φ b‖) : b ∣ a := by
  by_cases ha : a = 0
  · rw [ha]; exact dvd_zero _
  have hb' : b ≠ 0 := fun he ↦ by
    rw [he,map_zero,norm_zero] at h
    exact not_lt_of_ge h (norm_pos_iff.mpr (not_zero φ hp₀ fac ha))
  obtain ⟨n,u,rfl⟩ := fac a ha
  obtain ⟨m,v,rfl⟩ := fac b hb'
  rw [map_mul,map_mul,map_pow,map_pow,norm_mul,norm_mul,norm_pow,norm_pow,
    unit_norm φ hb,unit_norm φ hb,mul_one,mul_one] at h
  have hmn : m ≤ n := le_of_not_gt fun e ↦ (not_lt_of_ge h) (pow_lt_pow_right_of_lt_one₀ hp₀ hp₁ e)
  have hs : π^m * v.val ∣ π^m := ⟨↑(v⁻¹), by rw [mul_assoc,v.mul_inv,mul_one]⟩
  exact hs.trans
    (dvd_mul_of_dvd_left (pow_dvd_pow _ hmn) _)

end BUFM.FixedField
end

end


-- AdicLimits
section



/-! # A complete valuation ring has closed image -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


variable {R : Type u} [CommRing R] {E : Type v} [NormedField E]
  (φ : R →+* E) {π : R} (hp₀ : 0 < ‖φ π‖) (hp₁ : ‖φ π‖ < 1)
  (fac : ∀ a : R, a ≠ 0 → ∃ (n : ℕ) (u : Rˣ), a = π ^ n * u)
  (hb : ∀ a : R, ‖φ a‖ ≤ 1)

variable [IsUltrametricDist E]

omit [Fact p.Prime] in
theorem near_pair (x y z : E) (t : ℝ) (ha : ‖x - z‖ ≤ t) (hb : ‖y - z‖ ≤ t) :
    ‖x - y‖ ≤ t := by
  rw [← sub_add_sub_cancel x z y]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ha (by rw [norm_sub_rev];exact hb))

include fac hb hp₀ hp₁ in
theorem closed_ring [IsAdicComplete (Ideal.span {π}) R] :
    IsClosed (Set.range φ) := by
  apply isClosed_of_closure_subset
  intro x hx
  have ht (n : ℕ) : ∃ a : R, ‖φ a - x‖ ≤ ‖φ π‖^n := by
    obtain ⟨z,⟨a,rfl⟩,he⟩ := Metric.mem_closure_iff.mp hx (‖φ π‖^n) (pow_pos hp₀ n)
    rw [dist_eq_norm,norm_sub_rev] at he
    exact ⟨a,he.le⟩
  choose a ha using ht
  have h (m n : ℕ) (hm : m ≤ n) : π^m ∣ a m - a n := by
    apply divides_of_bound φ hp₀ hp₁ fac hb
    rw [map_pow,map_sub,norm_pow]
    exact near_pair _ _ x _ (ha m)
      ((ha n).trans (pow_le_pow_of_le_one hp₀.le hp₁.le hm))
  obtain ⟨y,hy⟩ := IsPrecomplete.prec' (I:=Ideal.span {π}) a (by
    intro m n hmn
    simpa only [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] using h m n hmn)
  have hn (n : ℕ) : ‖φ y - x‖ ≤ ‖φ π‖^n := by
    have e : π^n ∣ a n - y := by
      simpa only [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] using hy n
    obtain ⟨b,hb'⟩ := e
    apply near_pair _ _ (φ (a n)) _
    · rw [norm_sub_rev,← map_sub,hb',map_mul,map_pow,norm_mul,norm_pow]
      exact mul_le_of_le_one_right (by positivity) (hb b)
    · rw [norm_sub_rev];exact ha n
  have hh : ‖φ y - x‖ ≤ 0 :=
    ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hp₀.le hp₁) hn
  exact ⟨y,sub_eq_zero.mp (norm_le_zero_iff.mp hh)⟩

end BUFM.FixedField
end

end


-- AdicFractions
section



/-! # Closed image of a fraction field -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


variable {R : Type u} [CommRing R] {E : Type v} [NormedField E]
  (φ : R →+* E) {π : R} (hp₀ : 0 < ‖φ π‖) (hp₁ : ‖φ π‖ < 1)
  (fac : ∀ a : R, a ≠ 0 → ∃ (n : ℕ) (u : Rˣ), a = π ^ n * u)
  (hb : ∀ a : R, ‖φ a‖ ≤ 1)

variable [IsUltrametricDist E]

variable [Nontrivial R] {K : Type t} [Field K] [Algebra R K] [IsFractionRing R K]
  (τ : K →+* E) (hτ : ∀ a, τ (algebraMap R K a) = φ a)

include fac hb hp₀ hp₁ hτ

omit [IsUltrametricDist E] in
theorem integral_value (z : K) (h : ‖τ z‖ ≤ 1) : τ z ∈ Set.range φ := by
  obtain ⟨a,b,hb',rfl⟩ := IsFractionRing.div_surjective (A:=R) z
  rw [map_div₀,hτ,hτ,norm_div] at h
  have hne : φ b ≠ 0 := not_zero φ hp₀ fac (nonZeroDivisors.ne_zero hb')
  obtain ⟨c,hc⟩ := divides_of_bound φ hp₀ hp₁ fac hb
    (by simpa using (div_le_iff₀ (norm_pos_iff.mpr hne)).mp h)
  refine ⟨c,?_⟩
  rw [map_div₀,hτ,hτ,hc,map_mul,mul_div_cancel_left₀ _ hne]

theorem closed_fractions [IsAdicComplete (Ideal.span {π}) R] :
    IsClosed (Set.range τ) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨y,⟨b,rfl⟩,hb'⟩ := Metric.mem_closure_iff.mp hx 1 zero_lt_one
  rw [dist_eq_norm,norm_sub_rev] at hb'
  have hs : x - τ b ∈ closure (Set.range φ) := by
    refine Metric.mem_closure_iff.mpr ?_
    intro ε hε
    obtain ⟨y,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp hx (min ε 1) (lt_min hε zero_lt_one)
    rw [dist_eq_norm,norm_sub_rev,lt_min_iff] at ha
    refine ⟨τ (a-b),integral_value φ hp₀ hp₁ fac hb τ hτ _ ?_,?_⟩
    · rw [map_sub]
      exact near_pair _ _ x _ ha.2.le hb'.le
    · rw [dist_eq_norm,norm_sub_rev,map_sub,sub_sub_sub_cancel_right]
      exact ha.1
  rw [(closed_ring φ hp₀ hp₁ fac hb).closure_eq] at hs
  obtain ⟨z,hz⟩ := hs
  exact ⟨algebraMap R K z + b, by rw [map_add,hτ,hz,sub_add_cancel]⟩

end BUFM.FixedField
end

end


-- SenDepth
section






/-! # Real depth inequalities on an ultrametric field -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]

/-- Used only on nonzero arguments. -/
def depth (x : C) : ℝ := -Real.log ‖x‖

/-- Unlike `depth`, this predicate assigns every lower bound to zero. -/
def Deep (r : ℝ) (x : C) := ‖x‖ ≤ Real.exp (-r)

variable {x y : C} {r s : ℝ}

theorem depth_norm (h : ‖x‖ = ‖y‖) : depth x = depth y := by rw [depth,depth,h]

@[simp] theorem depth_one : depth (1:C) = 0 := by simp [depth]

theorem depth_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    depth (x*y) = depth x + depth y := by
  rw [depth,depth,depth,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]
  ring

theorem depth_div (hx : x ≠ 0) (hy : y ≠ 0) :
    depth (x/y) = depth x - depth y := by
  rw [depth,depth,depth,norm_div,Real.log_div (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]
  ring

theorem depth_pow (x : C) (n : ℕ) : depth (x^n) = n * depth x := by
  rw [depth,depth,norm_pow,Real.log_pow]; ring

theorem depth_zpow (x : C) (k : ℤ) : depth (x^k) = k * depth x := by
  rw [depth,depth,norm_zpow,Real.log_zpow]; ring

theorem depth_prod {ι : Type v} (S : Finset ι) {f : ι → C} (hf : ∀ i ∈ S, f i ≠ 0) :
    depth (∏ i ∈ S, f i) = ∑ i ∈ S, depth (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,depth_mul (hf a (by simp))
      (Finset.prod_ne_zero_iff.mpr (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

theorem depth_exp (hx : x ≠ 0) : Real.exp (-depth x) = ‖x‖ := by
  rw [depth,neg_neg,Real.exp_log (norm_pos_iff.mpr hx)]

theorem depth_gt (hx : x ≠ 0) : 0 < depth x ↔ ‖x‖ < 1 := by
  rw [← depth_exp hx, ← Real.exp_zero, Real.exp_lt_exp,neg_lt_zero]

theorem depth_lt (hx : x ≠ 0) (hy : y ≠ 0) : depth x < depth y ↔ ‖y‖ < ‖x‖ := by
  rw [← depth_exp hy,← depth_exp hx,Real.exp_lt_exp,neg_lt_neg_iff]

theorem depth_eq (hx : x ≠ 0) (hy : y ≠ 0) : depth x = depth y ↔ ‖x‖ = ‖y‖ :=
  ⟨fun h ↦ by rw [← depth_exp hy,← depth_exp hx,h],depth_norm⟩

namespace Deep

theorem zero (r : ℝ) : Deep r (0:C) := by
  rw [Deep,norm_zero]; exact (Real.exp_pos _).le

theorem iff (hx : x ≠ 0) : Deep r x ↔ r ≤ depth x := by
  rw [Deep,← depth_exp hx,Real.exp_le_exp,neg_le_neg_iff]

theorem le (h : Deep r x) (hx : x ≠ 0) : r ≤ depth x := (iff hx).mp h

theorem self (x : C) : Deep (depth x) x := by
  by_cases h : x = 0
  · rw [h]; exact zero _
  exact (iff h).mpr le_rfl

theorem mono (h : Deep r x) (h' : s ≤ r) : Deep s x :=
  le_trans h (Real.exp_le_exp.mpr (neg_le_neg h'))

theorem neg (h : Deep r x) : Deep r (-x) := by rwa [Deep,norm_neg]

theorem mul (h : Deep r x) (k : Deep s y) : Deep (r+s) (x*y) := by
  rw [Deep,norm_mul,neg_add,Real.exp_add]
  exact mul_le_mul h k (norm_nonneg _) (Real.exp_pos _).le

theorem pow (h : Deep r x) (n : ℕ) : Deep ((n:ℝ)*r) (x^n) := by
  rw [Deep,norm_pow,← mul_neg,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

theorem div (h : Deep r x) (y : C) : Deep (r-depth y) (x/y) := by
  by_cases hz : y = 0
  · rw [hz,div_zero];exact zero _
  by_cases he : x = 0
  · rw [he,zero_div];exact zero _
  rw [iff (div_ne_zero he hz),depth_div he hz]
  exact sub_le_sub_right (h.le he) _
end Deep

variable [IsUltrametricDist C]
namespace Deep

theorem add (h : Deep r x) (k : Deep r y) : Deep r (x+y) :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)

theorem sub (h : Deep r x) (k : Deep r y) : Deep r (x-y) := by
  rw [sub_eq_add_neg];exact h.add k.neg

theorem sum {ι : Type v} (S : Finset ι) {f : ι → C} (h : ∀ i ∈ S, Deep r (f i)) :
    Deep r (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

theorem eq_norm (h : Deep r (x-y)) (hy : y ≠ 0) (hr : depth y < r) :
    ‖x‖ = ‖y‖ := by
  have hxy : ‖x-y‖ < ‖y‖ := by
    refine lt_of_le_of_lt h ?_
    rw [← depth_exp hy,Real.exp_lt_exp,neg_lt_neg_iff]; exact hr
  apply le_antisymm
  · exact (show ‖x‖ ≤ max ‖x-y‖ ‖y‖ by
      simpa using IsUltrametricDist.norm_add_le_max (x-y) y).trans (max_le hxy.le le_rfl)
  · by_contra! h'
    have hb : ‖y‖ ≤ max ‖x-y‖ ‖x‖ := by
      simpa [norm_sub_rev y x] using IsUltrametricDist.norm_add_le_max (y-x) x
    exact not_lt.mpr hb (max_lt hxy h')
end Deep

end BUFM.Sen
end

end


-- InertialScalars
section




/-! # A discrete invariant field with full residue lifts -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]

def invariants (ρ : G → C ≃+* C) (U : OpenSubgroup G) : Subfield C where
  carrier := {x | ∀ g ∈ U, ρ g x = x}
  one_mem' g _ := map_one _
  zero_mem' g _ := map_zero _
  add_mem' ha hb g hg := (map_add _ _ _).trans (congrArg₂ (·+·) (ha g hg) (hb g hg))
  mul_mem' ha hb g hg := (map_mul _ _ _).trans (congrArg₂ (·*·) (ha g hg) (hb g hg))
  neg_mem' ha g hg := (map_neg _ _).trans (congrArg Neg.neg (ha g hg))
  inv_mem' _ ha g hg := (map_inv₀ _ _).trans (congrArg Inv.inv (ha g hg))

structure Action (G : Type v) (C : Type u) [Group G] [TopologicalSpace G] [NormedField C] where
  act : G → C ≃+* C
  unit : ∀ x, act 1 x = x
  comp : ∀ g h x, act (g*h) x = act g (act h x)
  norm : ∀ g x, ‖act g x‖ = ‖x‖
  detect : ∀ U : OpenSubgroup G, ∀ g, (∀ x ∈ invariants act U, act g x = x) → g ∈ U
  lift : ∀ x : C, ‖x‖ = 1 → ∃ y : C, (∀ g, act g y = y) ∧ ‖y-x‖ < 1
  small : ∃ x : C, (∀ g, act g x = x) ∧ x ≠ 0 ∧ 0 < depth x
  gap : ∀ U : OpenSubgroup G, ∃ d : ℝ, 0 < d ∧
    ∀ x ∈ invariants act U, x ≠ 0 → 0 < depth x → d ≤ depth x

namespace Action
variable (A : Action G C) {U V : OpenSubgroup G} {g h : G} {x y : C}

abbrev K (U : OpenSubgroup G) := invariants A.act U

theorem fix (hx : x ∈ A.K U) (hg : g ∈ U) : A.act g x = x := hx g hg

theorem of_le (h : U ≤ V) : A.K V ≤ A.K U := fun _ hx g hg ↦ hx g (h hg)

theorem eq_depth (g : G) (x : C) : depth (A.act g x) = depth x :=
  depth_norm (A.norm _ _)

theorem sep (hx : x ∈ A.K U) (hy : y ∈ A.K U) (hx' : x ≠ 0) (hy' : y ≠ 0)
    (hlt : depth x < depth y) {d : ℝ} (hd : ∀ z ∈ A.K U, z ≠ 0 → 0 < depth z → d ≤ depth z) :
    depth x+d ≤ depth y := by
  have h := hd (y/x) (div_mem hy hx) (div_ne_zero hy' hx')
    (by rw [depth_div hy' hx'];linarith)
  rw [depth_div hy' hx'] at h
  linarith

/-- The first positive value in the fixed field of U. -/
theorem first (U : OpenSubgroup G) :
    ∃ x ∈ A.K U, x ≠ 0 ∧ 0 < depth x ∧
      ∀ y ∈ A.K U, y ≠ 0 → 0 < depth y → depth x ≤ depth y := by
  obtain ⟨d,hd,h⟩ := A.gap U
  obtain ⟨z,hz,hz',hz''⟩ := A.small
  obtain ⟨n,hn⟩ := exists_nat_gt (depth z/d)
  have hb : ∃ n : ℕ, ∃ y ∈ A.K U, y ≠ 0 ∧ 0 < depth y ∧ depth y < (n:ℝ)*d :=
    ⟨n,z,fun g _ ↦ hz g,hz',hz'',(div_lt_iff₀ hd).mp hn⟩
  obtain ⟨x,hx,hx',hx'',hxn⟩ := Nat.find_spec hb
  refine ⟨x,hx,hx',hx'',?_⟩
  intro y hy hy' hy''
  by_contra! hlt
  have hxy := A.sep hy hx hy' hx' hlt h
  have hn0 : 0 < Nat.find hb := by
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle,Nat.cast_zero,zero_mul] at hxn
    exact not_le.mpr hx'' hxn.le
  apply Nat.find_min hb (Nat.sub_lt hn0 Nat.one_pos)
  refine ⟨y,hy,hy',hy'',?_⟩
  rw [Nat.cast_sub hn0,Nat.cast_one,sub_mul,one_mul]
  linarith

def pi (U : OpenSubgroup G) := (A.first U).choose

abbrev step (U : OpenSubgroup G) := depth (A.pi U)

theorem pi_mem (U : OpenSubgroup G) : A.pi U ∈ A.K U := (A.first U).choose_spec.1

theorem pi_ne (U : OpenSubgroup G) : A.pi U ≠ 0 := (A.first U).choose_spec.2.1

theorem step_pos (U : OpenSubgroup G) : 0 < A.step U := (A.first U).choose_spec.2.2.1

theorem minimal (hx : x ∈ A.K U) (hne : x ≠ 0) (hp : 0 < depth x) :
    A.step U ≤ depth x := (A.first U).choose_spec.2.2.2 x hx hne hp

theorem improvement (hx : x ∈ A.K U) (hy : y ∈ A.K U)
    (hx' : x ≠ 0) (hy' : y ≠ 0) (hlt : depth x < depth y) :
    depth x+A.step U ≤ depth y :=
  A.sep hx hy hx' hy' hlt (fun _ hz ↦ A.minimal hz)

theorem exponent (hx : x ∈ A.K U) (hx' : x ≠ 0) :
    ∃ k : ℤ, depth x = (k:ℝ)*A.step U := by
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico (A.step_pos U) (depth x) 0
  rw [Set.mem_Ico,zero_add,zsmul_eq_mul] at hk
  refine ⟨k,?_⟩
  by_contra hne
  have h := A.minimal (U:=U) (div_mem hx ((A.K U).zpow_mem (A.pi_mem U) k))
    (div_ne_zero hx' (zpow_ne_zero _ (A.pi_ne U)))
    (by rw [depth_div hx' (zpow_ne_zero _ (A.pi_ne U)),depth_zpow]
        exact lt_of_le_of_ne hk.1 (Ne.symm (sub_ne_zero.mpr hne)))
  rw [depth_div hx' (zpow_ne_zero _ (A.pi_ne U)),depth_zpow] at h
  exact not_le.mpr hk.2 h

theorem exponent_nat (hx : x ∈ A.K U) (hx' : x ≠ 0) (h0 : 0 ≤ depth x) :
    ∃ n : ℕ, depth x = (n:ℝ)*A.step U := by
  obtain ⟨k,hk⟩ := A.exponent hx hx'
  have h : 0 ≤ k := Int.cast_nonneg.mp
    (nonneg_of_mul_nonneg_left (hk ▸ h0 : 0 ≤ (k:ℝ) * A.step U) (A.step_pos U))
  exact ⟨k.toNat, by rw [← Int.cast_natCast,Int.toNat_of_nonneg h,hk]⟩

end BUFM.Sen.Action
end

end


-- InertialDigits
section


/-! # Peeling a fixed scalar at any nonzero depth -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}

theorem leading (hx : x ≠ 0) (hy : y ≠ 0) (he : depth x = depth y) :
    ∃ c : C, (∀ g, A.act g c = c) ∧ c ≠ 0 ∧ depth c = 0 ∧
      (x-c*y = 0 ∨ depth x < depth (x-c*y)) := by
  have h1 : ‖x/y‖ = 1 := by rw [norm_div,(depth_eq hx hy).mp he,div_self (norm_ne_zero_iff.mpr hy)]
  obtain ⟨c,hc,hs⟩ := A.lift (x/y) h1
  have h2 : ‖c‖ = 1 := by
    by_cases h : c-x/y = 0
    · rw [sub_eq_zero.mp h,h1]
    have he' := (depth_gt h).mpr hs
    refine (Deep.eq_norm (Deep.self _) (div_ne_zero hx hy) ?_).trans h1
    rw [depth_div hx hy,he,sub_self];exact he'
  refine ⟨c,hc,norm_ne_zero_iff.mp (by rw [h2];exact one_ne_zero),by simp [depth,h2],?_⟩
  by_cases h : x-c*y = 0
  · exact .inl h
  refine .inr ((depth_lt hx h).mpr ?_)
  have he' : x-c*y = (x/y-c)*y := by rw [sub_mul,div_mul_cancel₀ _ hy]
  rw [he',norm_mul,norm_sub_rev,(depth_eq hx hy).mp he]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hy) hs

theorem leading_fixed (hx : x ∈ A.K U) (hx' : x ≠ 0)
    (hy : y ∈ A.K U) (hy' : y ≠ 0) (he : depth x = depth y) :
    ∃ c : C, (∀ g, A.act g c = c) ∧ c ≠ 0 ∧ depth c = 0 ∧
      Deep (depth x+A.step U) (x-c*y) := by
  obtain ⟨c,hc,hc',hd,h⟩ := A.leading hx' hy' he
  refine ⟨c,hc,hc',hd,?_⟩
  rcases eq_or_ne (x-c*y) 0 with hz|hz
  · rw [hz];exact Deep.zero _
  exact (Deep.iff hz).mpr (A.improvement hx
    (sub_mem hx (mul_mem (show c ∈ A.K U from fun g _ ↦ hc g) hy)) hx' hz (h.resolve_left hz))

theorem digit (hx : x ∈ A.K U) (hx' : x ≠ 0) :
    ∃ (k : ℤ) (c : C), (∀ g, A.act g c = c) ∧ c ≠ 0 ∧ depth c = 0 ∧
      depth x = depth (A.pi U ^ k) ∧ Deep (depth x + A.step U) (x-c*A.pi U^k) := by
  obtain ⟨k,hk⟩ := A.exponent hx hx'
  have h : depth x = depth (A.pi U ^ k) := by rw [depth_zpow]; exact hk
  obtain ⟨c,hc,hc',hd,he⟩ := A.leading_fixed hx hx'
    ((A.K U).zpow_mem (A.pi_mem U) k) (zpow_ne_zero _ (A.pi_ne U)) h
  exact ⟨k,c,hc,hc',hd,h,he⟩

/-- Arbitrarily accurate approximations suffice. The subgroup of proposed
approximants need only support subtraction of the next digit. -/
theorem approximate (U : OpenSubgroup G) (P : C → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (step : ∀ x ∈ A.K U, x ≠ 0 →
      ∃ y ∈ A.K U, P y ∧ Deep (depth x+A.step U) (x-y))
    (hx : x ∈ A.K U) (r : ℝ) : ∃ y, P y ∧ Deep r (x-y) := by
  by_cases h : x = 0
  · exact ⟨0,zero,by rw [h,sub_self];exact Deep.zero _⟩
  suffices ∀ n : ℕ, ∃ y ∈ A.K U, P y ∧ Deep (depth x+(n:ℝ)*A.step U) (x-y) by
    obtain ⟨n,hn⟩ := exists_nat_ge ((r-depth x)/A.step U)
    obtain ⟨y,_,hy,h'⟩ := this n
    exact ⟨y,hy,h'.mono (by linarith [(div_le_iff₀ (A.step_pos U)).mp hn])⟩
  intro n
  induction n with
  | zero =>
    exact ⟨0,zero_mem _,zero,by simpa using Deep.self x⟩
  | succ n ih =>
    obtain ⟨y,hy,hP,hr⟩ := ih
    rcases eq_or_ne (x-y) 0 with hz|hz
    · exact ⟨y,hy,hP,by rw [hz];exact Deep.zero _⟩
    obtain ⟨z,hz',hzP,hzD⟩ := step _ (sub_mem hx hy) hz
    refine ⟨y+z,add_mem hy hz',add _ _ hP hzP,?_⟩
    rw [← sub_sub,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact hzD.mono (add_le_add (hr.le hz) le_rfl)

end BUFM.Sen.Action
end

end


-- UniformRate
section


/-! # The displacement of a uniformizer bounds every relative displacement -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}

def Slow (g : G) (a : ℝ) (x : C) := Deep (depth x+a) (A.act g x-x)

variable {A}

theorem slow_zero (A : Action G C) (g : G) (a : ℝ) : A.Slow g a 0 := by
  rw [Slow,map_zero,sub_self]; exact Deep.zero _

theorem slow_fixed (e : A.act g x = x) (a : ℝ) : A.Slow g a x := by
  rw [Slow,e,sub_self];exact Deep.zero _

namespace Slow

theorem mono (h : A.Slow g a x) (hab : b ≤ a) : A.Slow g b x :=
  Deep.mono h (add_le_add le_rfl hab)

theorem mul (hx : A.Slow g a x) (hy : A.Slow g a y) : A.Slow g a (x*y) := by
  by_cases hz : x = 0
  · rw [hz,zero_mul];exact slow_zero _ _ _
  by_cases hw : y = 0
  · rw [hw,mul_zero];exact slow_zero _ _ _
  rw [Slow,map_mul,depth_mul hz hw,
    show A.act g x*A.act g y-x*y = A.act g x*(A.act g y-y)+(A.act g x-x)*y by ring]
  apply Deep.add
  · simpa [A.eq_depth,add_assoc] using Deep.mul (Deep.self (A.act g x)) hy
  · simpa [add_assoc,add_comm a (depth y)] using Deep.mul hx (Deep.self y)

theorem inv (hx : A.Slow g a x) : A.Slow g a x⁻¹ := by
  by_cases hz : x = 0
  · rw [hz,inv_zero];exact slow_zero _ _ _
  have hs : A.act g x ≠ 0 := (map_ne_zero _).mpr hz
  have h := (Deep.neg hx).div (A.act g x*x)
  rw [depth_mul hs hz,A.eq_depth,show -(A.act g x - x)/(A.act g x*x) =
    (A.act g x)⁻¹ - x⁻¹ by field_simp <;> ring] at h
  rw [Slow,map_inv₀,← one_div,depth_div one_ne_zero hz,depth_one,one_div]
  exact h.mono (by linarith)

theorem pow (hx : A.Slow g a x) (n : ℕ) : A.Slow g a (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact slow_fixed (map_one _) _
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem zpow (hx : A.Slow g a x) (k : ℤ) : A.Slow g a (x^k) := by
  cases k with
  | ofNat n => rw [Int.ofNat_eq_coe,zpow_natCast]; exact hx.pow _
  | negSucc n => rw [zpow_negSucc];exact (hx.pow _).inv

theorem comp (h₁ : A.Slow g a x) (h₂ : A.Slow h a x) : A.Slow (g*h) a x := by
  rw [Slow,A.comp,← sub_add_sub_cancel (A.act g (A.act h x)) (A.act g x) x,← map_sub]
  exact Deep.add (by rw [Deep,A.norm]; exact h₂) h₁

theorem iter (h₁ : A.Slow g a x) (n : ℕ) : A.Slow (g^n) a x := by
  induction n with
  | zero => rw [pow_zero];exact slow_fixed (A.unit _) _
  | succ n ih => rw [pow_succ];exact ih.comp h₁

theorem combine (h₁ : A.Slow g a x) (h₂ : A.Slow g b (y-x)) (hxy : depth x=depth y)
    (he : Deep (depth y+a-b) (y-x)) : A.Slow g a y := by
  by_cases hz : y-x = 0
  · rw [sub_eq_zero.mp hz];exact h₁
  change Deep (depth x+a) _ at h₁
  rw [hxy] at h₁
  rw [Slow,show A.act g y-y=(A.act g (y-x)-(y-x))+(A.act g x-x) by rw [map_sub];ring]
  exact (Deep.mono h₂ (show depth y+a ≤ depth (y-x)+b by linarith [he.le hz])).add h₁

end Slow

variable (A)

theorem unrestricted (g : G) (x : C) : A.Slow g 0 x := by
  rw [Slow,add_zero]
  have h := Deep.self (A.act g x)
  rw [A.eq_depth] at h
  exact h.sub (Deep.self _)

theorem from_parameter (hy : y ∈ A.K U) (hy' : y ≠ 0) (hs : depth y = A.step U)
    (h : A.Slow g a y) (hx : x ∈ A.K U) : A.Slow g a x := by
  obtain ⟨n,hn⟩ := exists_nat_ge (a / A.step U)
  have hab := (div_le_iff₀ (A.step_pos U)).mp hn
  clear hn
  induction n generalizing x a with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hab
    exact (A.unrestricted g x).mono hab
  | succ n ih =>
    rcases eq_or_ne x 0 with hz|hz
    · rw [hz];exact slow_zero _ _ _
    obtain ⟨k,hk⟩ := A.exponent hx hz
    have he : depth x = depth (y^k) := by rw [depth_zpow,hs,hk]
    obtain ⟨c,hc,hc',hd,hr⟩ := A.leading_fixed hx hz
      ((A.K U).zpow_mem hy k) (zpow_ne_zero _ hy') he
    have ht := (slow_fixed (hc g) a).mul (h.zpow k)
    have hm : c*y^k ∈ A.K U :=
      mul_mem (show c ∈ A.K U from fun z _ ↦ hc z) ((A.K U).zpow_mem hy k)
    refine ht.combine (ih (a:=a-A.step U) (h.mono (by linarith [A.step_pos U]))
      (sub_mem hx hm) ?_) ?_ ?_
    · rw [Nat.cast_succ,add_mul,one_mul] at hab;linarith
    · rw [depth_mul hc' (zpow_ne_zero _ hy'),hd,zero_add,he]
    · exact hr.mono (by linarith)

end BUFM.Sen.Action
end

end


-- RelativeDisplacement
section


/-! # Normalized displacement and its behavior under composition -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false

/-- The value at the identity coset is replaced by a cutoff in finite sums. -/
def t (U : OpenSubgroup G) (g : G) :=
  depth (A.act g (A.pi U) - A.pi U) - A.step U

theorem detects (U : OpenSubgroup G) (g : G) :
    A.act g (A.pi U) = A.pi U ↔ g ∈ U := by
  refine ⟨fun h ↦ A.detect U g (fun x hx ↦ ?_),fun h ↦ A.fix (A.pi_mem U) h⟩
  by_contra hne
  have h₁ := A.from_parameter (A.pi_mem U) (A.pi_ne U) rfl
    (slow_fixed h (depth (A.act g x-x) - depth x+1)) hx
  have h₂ := Deep.le h₁ (sub_ne_zero.mpr hne)
  linarith

theorem diff_ne (hg : g ∉ U) : A.act g (A.pi U)-A.pi U ≠ 0 :=
  sub_ne_zero.mpr (mt (A.detects U g).mp hg)

theorem rate (hx : x ∈ A.K U) (g : G) : A.Slow g (A.t U g) x := by
  apply A.from_parameter (A.pi_mem U) (A.pi_ne U) rfl _ hx
  rw [Slow,t,show depth (A.pi U) + (depth (A.act g (A.pi U)-A.pi U) - A.step U) =
    depth (A.act g (A.pi U)-A.pi U) by unfold step;ring]
  exact Deep.self _

theorem le_t (hg : g ∉ U) (h : A.Slow g a (A.pi U)) : a ≤ A.t U g := by
  unfold t step
  linarith [Deep.le h (A.diff_ne hg)]

theorem nonneg (hg : g ∉ U) : 0 ≤ A.t U g :=
  A.le_t hg (A.unrestricted g _)

theorem t_param (hg : g ∉ U) (hx : x ∈ A.K U) (hx' : x ≠ 0)
    (he : depth x = A.step U) : depth (A.act g x-x) = A.step U + A.t U g := by
  have ne : A.act g x - x ≠ 0 := by
    intro hz
    apply hg
    apply (A.detects U g).mp
    by_contra h'
    have h := A.from_parameter hx hx' he
      (slow_fixed (sub_eq_zero.mp hz) (A.t U g+1)) (A.pi_mem U)
    linarith [A.le_t hg h]
  apply le_antisymm
  · have h : A.Slow g (depth (A.act g x-x) - depth x) x := by
      rw [Slow,show depth x + (depth (A.act g x-x) - depth x) = depth (A.act g x-x) by ring]
      exact Deep.self _
    linarith [A.le_t hg (A.from_parameter hx hx' he h (A.pi_mem U))]
  · rw [← he];exact Deep.le (A.rate hx g) ne

theorem depth_diff (U : OpenSubgroup G) (g : G) :
    depth (A.act g (A.pi U)-A.pi U) = A.step U + A.t U g := by unfold t;ring

theorem t_right (U : OpenSubgroup G) (g : G) (hh : h ∈ U) :
    A.t U (g*h) = A.t U g := by
  rw [t,t,A.comp,A.fix (A.pi_mem U) hh]

theorem t_same (he : g⁻¹*h ∈ U) : A.t U h = A.t U g := by
  simpa using A.t_right U g he

theorem t_inv (U : OpenSubgroup G) (g : G) : A.t U g⁻¹ = A.t U g := by
  unfold t
  congr 1
  apply depth_norm
  rw [← A.norm g (A.act g⁻¹ (A.pi U) - A.pi U),map_sub,← A.comp,mul_inv_cancel,A.unit,norm_sub_rev]

theorem t_comp (hne : g*h ∉ U) :
    min (A.t U g) (A.t U h) ≤ A.t U (g*h) :=
  A.le_t hne (((A.rate (A.pi_mem U) g).mono (min_le_left _ _)).comp
    ((A.rate (A.pi_mem U) h).mono (min_le_right _ _)))

theorem t_pow {n : ℕ} (hne : g^n ∉ U) : A.t U g ≤ A.t U (g^n) :=
  A.le_t hne ((A.rate (A.pi_mem U) g).iter n)

theorem t_rotate (hh : h ∉ U) (hne : g*h ∉ U)
    (hlt : A.t U h ≤ A.t U g) (hle : A.t U (g*h) ≤ A.t U g) : A.t U (g*h) = A.t U h := by
  have hb := A.t_comp hne
  have hx : g⁻¹*(g*h) ∉ U := by simpa using hh
  have hu := A.t_comp hx
  rw [A.t_inv,inv_mul_cancel_left,min_eq_right hle] at hu
  exact le_antisymm hu ((min_eq_right hlt) ▸ hb)

end BUFM.Sen.Action
end

end


-- InertialPowers
section



/-! # Powers of a uniformizer span over every lower fixed field -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false

variable {e : ℕ}

theorem closed (U : OpenSubgroup G) : IsClosed (A.K U : Set C) := by
  have he : (A.K U : Set C) = ⋂ g ∈ U, {x | A.act g x = x} := by
    ext x
    change (∀ g ∈ U, A.act g x = x) ↔ _
    simp only [Set.mem_iInter,Set.mem_setOf_eq]
  rw [he]
  exact isClosed_iInter (fun g ↦ isClosed_iInter (fun _ ↦ isClosed_eq
    (AddMonoidHomClass.isometry_of_norm _ (A.norm g)).continuous continuous_id))

def valued (U : OpenSubgroup G) : NontriviallyNormedField (A.K U) :=
  .ofNormNeOne ⟨⟨A.pi U,A.pi_mem U⟩,fun h ↦ A.pi_ne U (congrArg Subtype.val h),
    ((depth_gt (A.pi_ne U)).mp (A.step_pos U)).ne⟩

theorem degree_positive (he : A.step W = (e:ℝ)*A.step U) : 0 < e := by
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at he
  exact (A.step_pos W).ne' he

theorem digit_index (he : A.step W = (e:ℝ)*A.step U) (hx : x ∈ A.K U)
    (hne : x ≠ 0) :
    ∃ (a : ℤ) (i : Fin e), depth x = depth (A.pi W ^ a * A.pi U ^ i.val) := by
  obtain ⟨m,hm⟩ := A.exponent hx hne
  have hp : (0:ℤ) < e := by exact_mod_cast A.degree_positive he
  have hr := Int.emod_nonneg m hp.ne'
  let i : Fin e := ⟨(m%e).toNat,by have := Int.emod_lt_of_pos m hp;omega⟩
  refine ⟨m/e,i,?_⟩
  rw [depth_mul (zpow_ne_zero _ (A.pi_ne W)) (pow_ne_zero _ (A.pi_ne U)),depth_pow,depth_zpow,hm]
  change _ = _ * A.step W + _ * A.step U
  have hi : (i.val:ℝ) = ((m%(e:ℤ):ℤ):ℝ) := by
    change ((m%(e:ℤ)).toNat:ℝ) = _
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hr]
  have hi' := congrArg (Int.cast (R:=ℝ)) (Int.ediv_add_emod' m (e:ℤ))
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast] at hi'
  rw [hi,he,← mul_assoc,← add_mul,hi']

theorem span [CompleteSpace C] (h : U ≤ W) (he : A.step W = (e:ℝ)*A.step U)
    (hx : x ∈ A.K U) :
    x ∈ Submodule.span (A.K W) (Set.range (fun i : Fin e ↦ A.pi U ^ i.val)) := by
  letI := A.valued W
  letI : CompleteSpace (A.K W) := (A.closed W).completeSpace_coe
  let P := Submodule.span (A.K W) (Set.range (fun i : Fin e ↦ A.pi U ^ i.val))
  haveI : FiniteDimensional (A.K W) P := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  apply P.closed_of_finiteDimensional.closure_eq.le
  refine Metric.mem_closure_iff.mpr (fun ε hε ↦ ?_)
  refine (A.approximate U (· ∈ P) (zero_mem _) (fun _ _ ↦ add_mem)
    (fun z hz hz' ↦ ?_) hx (-Real.log (ε/2))).elim ?_
  swap
  · rintro y ⟨hy,hr⟩
    refine ⟨y,hy,?_⟩
    rw [dist_eq_norm]
    rw [Deep,neg_neg,Real.exp_log (half_pos hε)] at hr
    exact hr.trans_lt (half_lt_self hε)
  obtain ⟨m,i,hi⟩ := A.digit_index he hz hz'
  have hw := (A.K W).zpow_mem (A.pi_mem W) m
  have hw' := mul_mem (A.of_le h hw) (pow_mem (A.pi_mem U) i.val)
  obtain ⟨c,hc,_,_,h'⟩ := A.leading_fixed hz hz' hw'
    (mul_ne_zero (zpow_ne_zero _ (A.pi_ne _)) (pow_ne_zero _ (A.pi_ne _))) hi
  have hc' : c ∈ A.K W := fun g _ ↦ hc g
  refine ⟨_,mul_mem (A.of_le h hc') hw',?_,h'⟩
  rw [← mul_assoc]
  exact P.smul_mem (⟨_,mul_mem hc' hw⟩:A.K W) (Submodule.subset_span ⟨i,rfl⟩)

end BUFM.Sen.Action
end

end


-- PowerRemainder
section



/-! # Prime powers and the first term of a small perturbation -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable [IsUltrametricDist C] {x y : C} {r s : ℝ} {p n : ℕ}
set_option linter.unusedSectionVars false

theorem integral_iff : Deep 0 x ↔ ‖x‖ ≤ 1 := by simp [Deep]

theorem whole (C : Type u) [NormedField C] [IsUltrametricDist C] (k : ℕ) :
    Deep 0 (k:C) := integral_iff.mpr (IsUltrametricDist.norm_natCast_le_one C k)

theorem coprime_norm (hp : ‖(p:C)‖ < 1) (h : p.Coprime n) : ‖(n:C)‖ = 1 := by
  apply le_antisymm (IsUltrametricDist.norm_natCast_le_one _ _)
  by_contra! hlt
  obtain ⟨a,b,he⟩ := h.isCoprime
  have he' := congrArg (Int.castRingHom C) he
  simp only [map_add,map_mul,map_one,Int.coe_castRingHom,Int.cast_natCast] at he'
  have hr := IsUltrametricDist.norm_add_le_max ((a:C) * p) ((b:C) * n)
  rw [he',norm_one,norm_mul,norm_mul] at hr
  apply not_lt.mpr hr
  exact max_lt ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one C a)).trans_lt hp)
    ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one C b)).trans_lt hlt)

theorem two_terms (hx : Deep r x) (hr : 0 ≤ r) (n : ℕ) :
    Deep (r+r) ((x+1)^n-1-n*x) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul,sub_self,sub_zero]; exact Deep.zero _
  | succ n ih =>
    have h₁ : Deep 0 (x+1) := (hx.mono hr).add (by simpa using Deep.self (1:C))
    have h₂ := (ih.mul h₁)
    have h₃ := (whole C n).mul (hx.mul hx)
    rw [add_zero] at h₂
    rw [zero_add] at h₃
    rw [pow_succ,Nat.cast_succ,
      show (x+1)^n*(x+1)-1-((n:C)+1)*x = ((x+1)^n-1-n*x)*(x+1)+n*(x*x) by ring]
    exact h₂.add h₃

theorem power_move (hx : x ≠ 0) (hr : 0 < depth x) (hn : ‖(n:C)‖ = 1) :
    (x+1)^n-1 ≠ 0 ∧ depth ((x+1)^n-1) = depth x := by
  have hn' : (n:C) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have h := (two_terms (Deep.self x) hr.le n).eq_norm (mul_ne_zero hn' hx)
    (by rw [depth_mul hn' hx,show depth (n:C) = 0 by simp [depth,hn]];linarith)
  rw [norm_mul,hn,one_mul] at h
  exact ⟨norm_ne_zero_iff.mp (by rw [h];exact norm_ne_zero_iff.mpr hx),depth_norm h⟩

theorem prime_reduction (hp : p.Prime) (hs : ‖(p:C)‖ < 1)
    (hx : ‖x‖ ≤ 1) (h : ‖x^p-1‖ < 1) : ‖x-1‖ < 1 := by
  have h0 : Deep 0 (x-1) :=
    (integral_iff.mpr hx).sub (by simpa using Deep.self (1:C))
  let z := ∑ i ∈ Finset.Ioo 0 p, (x-1)^i * (1:C)^(p-i) * ↑(p.choose i / p)
  have hz : Deep 0 z := by
    refine Deep.sum _ (fun i _ ↦ ?_)
    rw [one_pow,mul_one]
    simpa only [mul_zero,add_zero] using (h0.pow i).mul (whole C (p.choose i/p))
  have he : x^p = (x-1)^p + 1 + (p:C)*z := by
    simpa only [sub_add_cancel,one_pow,z] using add_pow_prime_eq hp (x-1) (1:C)
  have hb : ‖(p:C)*z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (integral_iff.mp hz)).trans_lt hs
  by_contra! h'
  have hle : 1 ≤ ‖(x-1)^p‖ := by rw [norm_pow];exact one_le_pow₀ h'
  rw [show (x-1)^p = (x^p-1) + -((p:C)*z) by rw [he];ring] at hle
  exact not_lt.mpr hle ((IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt h (by rwa [norm_neg])))

end BUFM.Sen
end

end


-- FiniteSheetsSen
section




/-! # Transversals between two open subgroups -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {G : Type v} [Group G] [TopologicalSpace G]
variable {U V W : OpenSubgroup G} {g h x y : G}

/-- Left cosets, with no normality assumption. -/
abbrev q (U : OpenSubgroup G) (g : G) : G ⧸ U.toSubgroup := g

theorem qe : q U g = q U h ↔ g⁻¹*h ∈ U := QuotientGroup.eq

theorem q1 : q U g = q U 1 ↔ g ∈ U := by
  rw [eq_comm,qe,inv_one,one_mul]

theorem qshift (x : G) : q U (x*g) = q U (x*h) ↔ q U g = q U h := by
  rw [qe,qe,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem qright (g : G) (hh : h ∈ U) : q U (g*h) = q U g := by
  simpa using (qshift (U:=U) g (g:=h) (h:=1)).mpr (q1.mpr hh)

theorem qup (hu : U ≤ V) (he : q U g = q U h) : q V g = q V h :=
  qe.mpr (hu (qe.mp he))

structure Sheet (U W : OpenSubgroup G) where
  le : U ≤ W
  pts : Finset G
  sub : ∀ g ∈ pts, g ∈ W
  inj : Set.InjOn (q U) pts
  hit : ∀ g ∈ W, ∃ h ∈ pts, q U h = q U g

namespace Sheet

def choose [CompactSpace G] [ContinuousMul G] (e : U ≤ W) : Sheet U W := by
  let T : Set (G ⧸ U.toSubgroup) := (q U) '' (W : Set G)
  letI : Fintype T := (Set.toFinite T).fintype
  have h : ∀ x : T, ∃ y ∈ W, q U y = x.val := fun x ↦ x.property
  choose f hf fe using h
  refine ⟨e,Finset.univ.image f,?_,?_,?_⟩
  · intro g hg
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hg
    exact hf x
  · intro x hx y hy he
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
    rw [fe,fe] at he
    exact congrArg f (Subtype.ext he)
  · intro g hg
    let z : T := ⟨_,g,hg,rfl⟩
    exact ⟨f z,Finset.mem_image_of_mem f (Finset.mem_univ z),fe z⟩

variable (S : Sheet U W)

include S in
theorem pos : 0 < S.pts.card := by
  obtain ⟨g,hg,_⟩ := S.hit 1 (one_mem W)
  exact Finset.card_pos.mpr ⟨g,hg⟩

def rep (g : G) := if h : g ∈ W then (S.hit g h).choose else 1

theorem rep_mem (hg : g ∈ W) : S.rep g ∈ S.pts := by
  rw [rep,dif_pos hg];exact (S.hit _ hg).choose_spec.1

theorem rep_eq (hg : g ∈ W) : q U (S.rep g) = q U g := by
  rw [rep,dif_pos hg];exact (S.hit _ hg).choose_spec.2

theorem prod_translate {M : Type w} [CommMonoid M] (hg : g ∈ W) (f : G → M)
    (hf : ∀ x y, q U x = q U y → f x = f y) :
    ∏ x ∈ S.pts, f (g*x) = ∏ x ∈ S.pts, f x := by
  let m := fun x ↦ S.rep (g*x)
  have hm : Set.MapsTo m S.pts S.pts := fun x hx ↦ S.rep_mem (mul_mem hg (S.sub x hx))
  have hi : Set.InjOn m S.pts := by
    intro x hx y hy he
    apply S.inj hx hy
    rw [← qshift g,← S.rep_eq (mul_mem hg (S.sub x hx)),← S.rep_eq (mul_mem hg (S.sub y hy))]
    exact congrArg (q U) he
  exact Finset.prod_nbij m (fun _ hx ↦ hm hx) hi
    (Finset.surjOn_of_injOn_of_card_le m hm hi le_rfl)
    (fun _ hx ↦ hf _ _ (S.rep_eq (mul_mem hg (S.sub _ hx))).symm)

end Sheet

end BUFM.Sen
end

end


-- ParameterIndex
section




/-! # Value group index and distinct conjugates over fixed fields -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable [CompleteSpace C] (S : Sheet U W)

theorem same_act (hx : x ∈ A.K U) (h' : q U g = q U h) : A.act g x = A.act h x := by
  have he := congrArg (A.act g) (A.fix hx (qe.mp h'))
  rw [← A.comp,mul_inv_cancel_left] at he;exact he.symm

theorem param_inj : Set.InjOn (fun g ↦ A.act g (A.pi U)) S.pts := by
  intro g hg h hh he
  apply S.inj hg hh
  apply qe.mpr
  rw [← A.detects,A.comp,← show A.act g (A.pi U) = A.act h (A.pi U) from he,
    ← A.comp,inv_mul_cancel,A.unit]

theorem many_conjugates {e : ℕ} (he : A.step W = (e:ℝ)*A.step U) :
    S.pts.card ≤ e := by
  have hp := A.degree_positive he
  have hm := A.span S.le he (pow_mem (A.pi_mem U) e)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (A.K W)).mp hm
  change ∑ i : Fin e, (c i : C)*(A.pi U)^i.val = A.pi U^e at hc
  let P : Polynomial C := ∑ i : Fin e, Polynomial.C (c i : C) * Polynomial.X ^ i.val
  have hd : P.natDegree ≤ e-1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
  let f : Polynomial C := Polynomial.X ^ e - P
  have hf : f.natDegree = e := by
    unfold f
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt,Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_pow];omega
  have hn : f ≠ 0 := fun h ↦ by rw [h,Polynomial.natDegree_zero] at hf;omega
  refine (Finset.card_le_card_of_injOn (t:=f.roots.toFinset) _
    (fun g hg ↦ ?_) (A.param_inj S)).trans
    ((Multiset.toFinset_card_le f.roots).trans ((Polynomial.card_roots' f).trans hf.le))
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot.def]
  have hz := congrArg (A.act g) hc
  rw [map_sum,map_pow] at hz
  simp only [map_mul,map_pow,show ∀ i, A.act g (c i : C) = (c i : C) from
    fun i ↦ A.fix (c i).property (S.sub _ hg)] at hz
  change Polynomial.evalRingHom (A.act g (A.pi U)) f = 0
  simp only [f,P,map_sub,map_pow,map_sum,map_mul,Polynomial.coe_evalRingHom,
    Polynomial.eval_C,Polynomial.eval_X]
  exact sub_eq_zero.mpr hz.symm

theorem norm_mem (hx : x ∈ A.K U) : (∏ i ∈ S.pts, A.act i x) ∈ A.K W := by
  intro g hg
  rw [map_prod]
  simp only [← A.comp]
  exact S.prod_translate hg (fun i ↦ A.act i x) (fun _ _ ↦ A.same_act hx)

theorem prod_nonzero (hx : x ≠ 0) : (∏ i ∈ S.pts, A.act i x) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ (map_ne_zero _).mpr hx)

theorem norm_depth (hx : x ≠ 0) :
    depth (∏ i ∈ S.pts, A.act i x) = S.pts.card * depth x := by
  rw [depth_prod _ (fun _ _ ↦ (map_ne_zero _).mpr hx)]
  simp [A.eq_depth]

theorem index : A.step W = (S.pts.card:ℝ) * A.step U := by
  obtain ⟨e,he⟩ := A.exponent_nat (A.of_le S.le (A.pi_mem W)) (A.pi_ne W) (A.step_pos W).le
  apply le_antisymm
  · have h := A.minimal (A.norm_mem S (A.pi_mem U)) (A.prod_nonzero S (A.pi_ne U))
      (by rw [A.norm_depth S (A.pi_ne _)]
          exact mul_pos (Nat.cast_pos.mpr S.pos) (A.step_pos _))
    rw [A.norm_depth S (A.pi_ne _)] at h;exact h
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (A.many_conjugates S he))
      (A.step_pos _).le).trans he.ge

end BUFM.Sen.Action
end

end
