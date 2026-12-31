import SymmetricLine
import CoreBatch00604
import Mathlib.Analysis.Calculus.Deriv.Pow





/-! # Diagonal weights and the upper unipotent differential -/

noncomputable section
namespace BUFM.PositiveBG.DeligneSL.Strings
open Module
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
variable {d : ℕ}

open Chains

def eigen (a : ℂˣ) (d i : ℕ) : ℂ := a.val ^ (2*i) * a.inv ^ d

theorem units_mul (a : ℂˣ) (j : ℕ) : a.val ^ j * a.inv ^ j = 1 := by
  rw [← mul_pow,Units.val_inv,one_pow]

theorem eval_torus (d : ℕ) (a : ℂˣ) (x y : ℂ) (i : Fin (d+1)) :
    symmPower d (torus a) (curve d x y) i = eigen a d i.val * curve d x y i := by
  have h : eigen a d i.val = a.val ^ i.val * a.inv ^ (d-i.val) := by
    have he : d = i.val + (d-i.val) := by omega
    unfold eigen
    conv_lhs => arg 2; arg 2; rw [he]
    rw [two_mul,pow_add,pow_add,mul_assoc,← mul_assoc _ (a.inv ^ i.val),
      units_mul,one_mul]
  rw [h,on_curve]
  simp [curve,X,Y,torus,mul_pow]
  ring

theorem torus_line (a : ℂˣ) (v : Line d) (i : Fin (d+1)) :
    symmPower d (torus a) v i = eigen a d i.val * v i := by
  obtain ⟨c,rfl⟩ := expand v
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    eval_torus,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem diff_curve (d : ℕ) (x y : ℂ) (i : Fin (d+1)) :
    HasDerivAt (fun z : ℂ ↦ symmPower d (upper z) (curve d x y) i)
      (step (curve d x y) i) 0 := by
  have hu (z : ℂ) : symmPower d (upper z) (curve d x y) i = curve d (x+z*y) y i := by
    simp [on_curve,X,Y,upper]
  simp_rw [hu]
  cases i using Fin.cases with
  | zero =>
    simp only [step_zero,curve,Fin.val_zero,pow_zero]
    exact hasDerivAt_const _ _
  | succ i =>
    have h : HasDerivAt (fun z : ℂ ↦ x+z*y) y 0 := by
      simpa only [one_mul] using ((hasDerivAt_id' (0 : ℂ)).mul_const y).const_add x
    rw [step_succ]
    simp only [curve,Fin.val_succ,Fin.coe_castSucc]
    have ha := (((h.pow (i.val+1)).mul_const (y ^ (d-(i.val+1)))).div_const (fact (i.val+1)))
    convert ha using 1
    have he : d-i.val = d-(i.val+1)+1 := by omega
    have hn : (i.val : ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero i.val)
    simp only [he,pow_succ,zero_mul,add_zero,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,fact_next]
    field_simp [fact_ne,hn]
    ring

theorem diff_line (v : Line d) (i : Fin (d+1)) :
    HasDerivAt (fun z : ℂ ↦ symmPower d (upper z) v i) (step v i) 0 := by
  obtain ⟨a,rfl⟩ := expand v
  have hs : step (∑ j : Fin (d+1), a j • curve d (j.val : ℂ) 1) i =
      ∑ j : Fin (d+1), a j * step (curve d (j.val : ℂ) 1) i := by
    cases i using Fin.cases <;> simp [Finset.sum_apply]
  rw [hs]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact HasDerivAt.sum fun j _ ↦ (diff_curve d _ _ i).const_mul _

end BUFM.PositiveBG.DeligneSL.Strings
end
