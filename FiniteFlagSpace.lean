import SeparatedSums
import Mathlib.LinearAlgebra.FiniteDimensional.Basic




/-! # The span of flag coefficients is finite dimensional -/
noncomputable section
namespace BUFM.DefiniteWeight
open Matrix
universe u
set_option maxHeartbeats 490000
variable {n : ℕ}

theorem corner_products (i : Fin n) :
    Separated (fun x y : GL (Fin n) ℂ ↦ (block i (x*y).val).det) := by
  refine Separated.det (fun x y : GL (Fin n) ℂ ↦ block i (x*y).val) (fun j k ↦ ?_)
  simp only [block,Units.val_mul,submatrix_apply,Matrix.mul_apply]
  exact Separated.sum _ (fun l (x y : GL (Fin n) ℂ) ↦ x.val (initial i j) l * y.val l (initial i k))
    (fun _ ↦ Separated.simple _ _)

theorem full_block (i : Fin n) (he : ¬ i.val+1 < n) (g : GL (Fin n) ℂ) :
    (block i g.val).det = g.val.det := by
  let e : Fin (i.val + 1) ≃ Fin n :=
    Equiv.ofBijective (initial i) ⟨initial_inj i,fun j ↦
      ⟨⟨j.val,lt_of_lt_of_le j.isLt (not_lt.mp he)⟩,rfl⟩⟩
  exact Matrix.det_submatrix_equiv_self e g.val

theorem powered_corner {a : Fin n → ℤ} (ha : Antitone a) (i : Fin n) :
    Separated (fun x y : GL (Fin n) ℂ ↦ (block i (x*y).val).det ^ gap a i) := by
  by_cases he : i.val+1 < n
  · have e := (corner_products i).pow (gap a i).toNat
    simp_rw [← zpow_natCast,Int.toNat_of_nonneg (gap_nonneg ha i he)] at e
    exact e
  simp_rw [full_block i he,Units.val_mul,Matrix.det_mul,mul_zpow]
  exact Separated.simple _ _

theorem vector_products {a : Fin n → ℤ} (ha : Antitone a) :
    Separated (fun x y : GL (Fin n) ℂ ↦ vector a (x*y)) :=
  Separated.prod Finset.univ (fun (i : Fin n) (x y : GL (Fin n) ℂ) ↦ (block i (x*y).val).det ^ gap a i) (powered_corner ha)

theorem finite_translates {T : Type u} [Fintype T] {a : T → Fin n → ℤ} (ha : ∀ t, Antitone (a t)) :
    Module.Finite (ULift.{u} ℂ) (coefficients a) := by
  have hs : Separated (fun x y : Places T n ↦ (highest a (x*y)).down) :=
    Separated.prod Finset.univ (fun (t : T) (x y : Places T n) ↦ vector (a t) (x t * y t))
      (fun t ↦ (vector_products (ha t)).pull (fun x : Places T n ↦ x t) (fun y : Places T n ↦ y t))
  obtain ⟨I,hI,l,r,eq⟩ := hs
  let up : ℂ ≃+* ULift.{u} ℂ := ULift.ringEquiv.symm
  let R : I → Places T n → ULift.{u} ℂ := fun i y ↦ up (r i y)
  let S := Submodule.span (ULift.{u} ℂ) (Set.range R)
  have h : coefficients a ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    have e : (fun y ↦ highest a (x*y)) = ∑ i, up (l i x) • R i := by
      funext y
      change up (highest a (x*y)).down = _
      have ex : (highest a (x*y)).down = ∑ i, l i x * r i y := eq x y
      rw [ex,map_sum,Finset.sum_apply]
      exact Finset.sum_congr rfl (fun i _ ↦ map_mul up _ _)
    change (fun y ↦ highest a (x*y)) ∈ S
    rw [e]
    exact S.sum_mem fun i _ ↦ S.smul_mem _
      (Submodule.subset_span (Set.mem_range_self i))
  haveI : Module.Finite (ULift.{u} ℂ) S :=
    Module.Finite.span_of_finite _ (Set.finite_range R)
  exact Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

end BUFM.DefiniteWeight
end
