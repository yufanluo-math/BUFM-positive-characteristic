import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Algebra.Hom



/-! # Periodic elements in filtration zero -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v w
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 180000
variable {K : Type u} {R : Type v} {D : Type w} [Field K] [CommRing R] [IsDomain R]
    [Algebra K R] [Field D] {f : ℕ}
    {φ : R →ₐ[K] R} {r : R →+* D} {U : Subring D} {x w : R}

def RationalFixed (φ : R →ₐ[K] R) (r : R →+* D) (U : Subring D) : Prop :=
  ∀ x : R, r x ∈ U → φ x=x → ∃ c : K, x=algebraMap K R c

def Bounded (φ : R →ₐ[K] R) (r : R →+* D) (U : Subring D) (x : R) : Prop :=
  ∀ i : ℕ, r ((φ^i) x) ∈ U

theorem Bounded.mul (hx : Bounded φ r U x) (hw : Bounded φ r U w) :
    Bounded φ r U (x*w) := by
  intro i
  rw [map_mul,map_mul]
  exact U.mul_mem (hx i) (hw i)

theorem cyclic_sum (φ : R →ₐ[K] R) (hf : 0<f) (hx : (φ^f) x=x) :
    φ (∑ i ∈ Finset.range f,(φ^i) x) = ∑ i ∈ Finset.range f,(φ^i) x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  rw [map_sum,Finset.sum_range_succ,Finset.sum_range_succ' (fun i ↦ (φ^i) x),pow_zero,AlgHom.one_apply]
  have hh (j : ℕ) : φ ((φ^j) x)=(φ^(j+1)) x := by rw [pow_succ',AlgHom.mul_apply]
  simp only [hh,hx,add_comm]

theorem cyclic_prod (φ : R →ₐ[K] R) (hf : 0<f) (hx : (φ^f) x=x) :
    φ (∏ i ∈ Finset.range f,(φ^i) x) = ∏ i ∈ Finset.range f,(φ^i) x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  rw [map_prod,Finset.prod_range_succ,Finset.prod_range_succ' (fun i ↦ (φ^i) x),pow_zero,AlgHom.one_apply]
  have hh (j : ℕ) : φ ((φ^j) x)=(φ^(j+1)) x := by rw [pow_succ',AlgHom.mul_apply]
  simp only [hh,hx,mul_comm]

theorem periodic_unit (h : RationalFixed φ r U) (hf : 0 < f)
    (hx : (φ^f) x=x) (hu : Bounded φ r U x) (hn : x≠0) : IsUnit x := by
  let y := ∏ i ∈ Finset.range f,(φ^i) x
  have hy : r y ∈ U := by
    rw [show y = ∏ i ∈ Finset.range f,(φ^i) x from rfl,map_prod]
    exact U.prod_mem fun i _ ↦ hu i
  obtain ⟨c,hc⟩ := h y hy (cyclic_prod φ hf hx)
  have hn' : y≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi hi'
    have he : (φ^(f-i)) ((φ^i) x)=x := by
      rw [←AlgHom.mul_apply,←pow_add,Nat.sub_add_cancel (Finset.mem_range.mp hi).le,hx]
    rw [hi',map_zero] at he
    exact hn he.symm
  have h' : IsUnit y := by
    rw [hc] at hn' ⊢
    exact (isUnit_iff_ne_zero.mpr (show c ≠ 0 from fun he ↦ hn' (by rw [he,map_zero]))).map (algebraMap K R)
  have ht := (IsUnit.prod_iff.mp h') 0 (Finset.mem_range.mpr hf)
  rwa [pow_zero,AlgHom.one_apply] at ht

theorem periodic_action (h : RationalFixed φ r U) (hf : 0 < f)
    (hx : (φ^f) x=x) (hu : Bounded φ r U x)
    (hw : (φ^f) w=w) (hb : Bounded φ r U w)
    (hi : Function.Injective (fun i : Fin f ↦ (φ^i.val) w))
    (g : R →ₐ[K] R) (hg : ∀ n : ℕ, g ((φ^n) w)=(φ^n) w) : g x=x := by
  let v := fun i : Fin f ↦ g ((φ^i.val) x) - (φ^i.val) x
  have hv : v=0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
    intro l
    let y := x*w^l.val
    have hy : (φ^f) y=y := by rw [show y=x*w^l.val from rfl,map_mul,map_pow,hx,hw]
    have ht : r (∑ i ∈ Finset.range f,(φ^i) y) ∈ U := by
      rw [map_sum]
      apply U.sum_mem
      intro i _
      unfold y
      rw [map_mul,map_pow,map_mul,map_pow]
      exact U.mul_mem (hu i) (U.pow_mem (hb i) _)
    obtain ⟨c,hc⟩ := h _ ht (cyclic_sum φ hf hy)
    have hc' : g (∑ i ∈ Finset.range f,(φ^i) y) - ∑ i ∈ Finset.range f,(φ^i) y = 0 := by
      rw [hc,g.commutes,sub_self]
    rw [←Fin.sum_univ_eq_sum_range,map_sum,←Finset.sum_sub_distrib] at hc'
    convert hc' using 1
    apply Finset.sum_congr rfl
    intro i _
    unfold y v
    rw [sub_mul,map_mul,map_pow,map_mul,map_pow,hg]
  exact sub_eq_zero.mp (show g x - x=0 by
    have h₀ := congrFun hv ⟨0,hf⟩
    simpa only [v,pow_zero,AlgHom.one_apply,Pi.zero_apply] using h₀)

end BUFM.Periods.DivisionTower
end
