import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 2800
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PoleProof.Fox
universe u v w
open scoped Classical
open Function Finset Matrix PadicInt
variable {G : Type u} [Group G] [Fintype G] {I : Type v} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    {σ : G →* G}

def Regular (σ : G →* G) (r x : G) : ℕ :=
  Nat.card {y : G // x * σ y = y * r}

def Class (σ : G →* G) (f : G → R) : Prop :=
  ∀ x y, f (y⁻¹ * x * σ y) = f x

theorem weight (f : G → R) (h : Class σ f) (x : G) :
    ∑ r : G, (Regular σ r x : R) * f r = Fintype.card G * f x := by
  have e (r : G) : (Regular σ r x : R) =
      ∑ y : G, if y⁻¹ * x * σ y = r then (1:R) else 0 := by
    have h' (y : G) : y⁻¹ * x * σ y = r ↔ x * σ y = y * r := by
      rw [mul_assoc,inv_mul_eq_iff_eq_mul]
    simp only [Regular,h',Nat.card_eq_fintype_card,Fintype.card_subtype,
      ←Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [e,sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  simp [h _ _,h]

theorem matrix_class (ρ : G →* Matrix I I R) (H : Matrix I I R)
    (h : ∀ g, ρ (σ g) * H = H * ρ g) :
    Class σ (fun g => (ρ g * H).trace) := by
  intro x y
  dsimp only
  rw [map_mul,map_mul,mul_assoc,h,mul_assoc,←mul_assoc (ρ x),Matrix.trace_mul_comm,
    mul_assoc,←map_mul,mul_inv_cancel,map_one,mul_one]


end BUFM.PoleProof.Fox
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 2800
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PoleProof.Fox
universe u v w
open scoped Classical
open Function Finset Matrix PadicInt
variable {G : Type u} [Group G] [Fintype G] {I : Type v} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    {σ : G →* G}

theorem recognized (w : G → ℤ_[p]) (h : ∀ r, ∑ x, w x * (Regular σ r x : ℤ_[p]) = 0)
    (f : G → ℤ_[p]) (hf : Class σ f) :
    ∑ x, w x * f x = 0 := by
  have hc : (Fintype.card G : ℤ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hc
  rw [mul_zero,Finset.mul_sum]
  have e (x : G) : Fintype.card G * (w x * f x) =
      ∑ r, w x * Regular σ r x * f r := by
    rw [mul_left_comm,←weight _ hf,Finset.mul_sum]
    simp only [mul_assoc]
  simp only [e]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,h,zero_mul,sum_const_zero]

theorem torsion (w : G → ℤ_[p]) (h : ∀ r, ∑ x, w x * (Regular σ r x : ℤ_[p]) = 0)
    (n : ℕ) (f : G → ZMod (p^n)) (hf : Class σ f) :
    ∑ x, toZModPow n (w x) * f x = 0 := by
  let b := fun x => ((f x).val : ℤ_[p])
  have hb : Class σ b := by intro x y; unfold b; rw [hf]
  have he := congrArg (toZModPow n) (recognized w h b hb)
  simpa only [map_sum,map_mul,map_zero,b,map_natCast,ZMod.natCast_zmod_val] using he


end BUFM.PoleProof.Fox
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 2800
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PoleProof.Fox
universe u v w
open scoped Classical
open Function Finset Matrix PadicInt
variable {G : Type u} [Group G] [Fintype G] {I : Type v} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    {σ : G →* G}

variable {S : Type*} [Fintype S] {J : Type*} [Fintype J]

def Sample (q : ℕ) (C : J → G → R) (t : S → G) (f : G → R) : Prop :=
  ∑ j, f (t j) = (q:R) * (f 1 - ∑ i, ∑ g, C i g * f g)

def residual (q : ℕ) (C : J → G → R) (t : S → G) (x : G) :=
  (∑ j, if t j = x then (1:R) else 0) -
    (q:R) * ((if 1 = x then (1:R) else 0) - ∑ i, C i x)

theorem sample_iff (q : ℕ) (C : J → G → R) (t : S → G) (f : G → R) :
    Sample q C t f ↔ ∑ x, residual q C t x * f x = 0 := by
  have e : (∑ x, (∑ j, if t j = x then (1:R) else 0) * f x) = ∑ j, f (t j) := by
    simp only [sum_mul,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_comm]
    simp
  have e' : (∑ x, (∑ i, C i x) * f x) = ∑ i, ∑ g, C i g * f g := by
    simp only [sum_mul]
    rw [Finset.sum_comm]
  simp only [residual,sub_mul,Finset.sum_sub_distrib,e,mul_assoc,←Finset.mul_sum,e']
  simp [Sample,ite_mul,sub_eq_zero]

theorem sample_mod (q : ℕ) (C : J → G → ℤ_[p]) (t : S → G) (n : ℕ)
    (h : ∀ r, Sample q C t (fun x => (Regular σ r x : ℤ_[p])))
    (f : G → ZMod (p^n)) (hf : Class σ f) :
    Sample q (fun i x => toZModPow n (C i x)) t f := by
  rw [sample_iff]
  have hm := torsion (residual q C t) (fun r => (sample_iff _ _ _ _).mp (h r)) n f hf
  simpa only [residual,map_sub,map_mul,map_sum,map_natCast,apply_ite (toZModPow n),map_one,map_zero]
    using hm


end BUFM.PoleProof.Fox
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 2800
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PoleProof.Fox
universe u v w
open scoped Classical
open Function Finset Matrix PadicInt
variable {G : Type u} [Group G] [Fintype G] {I : Type v} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    {σ : G →* G}

variable {S : Type*} [Fintype S] {J : Type*} [Fintype J]

def applyAt (ρ : G →* Matrix I I R) (z : G → R) : Matrix I I R :=
  ∑ g, z g • ρ g

theorem sample_matrix (q : ℕ) (C : J → G → ℤ_[p]) (t : S → G) (n : ℕ)
    (h : ∀ r, Sample q C t (fun x => (Regular σ r x : ℤ_[p])))
    (ρ : G →* Matrix I I (ZMod (p^n))) (H : Matrix I I (ZMod (p^n)))
    (hH : ∀ g, ρ (σ g) * H = H * ρ g) :
    ∑ j, (ρ (t j) * H).trace =
      q * (H.trace - ∑ i, (applyAt ρ (fun g => toZModPow n (C i g)) * H).trace) := by
  have he := sample_mod q C t n h _ (matrix_class ρ H hH)
  simpa only [Sample,applyAt,Matrix.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,
    smul_eq_mul,map_one,one_mul] using he


end BUFM.PoleProof.Fox
end

#print axioms BUFM.PoleProof.Fox.sample_matrix
