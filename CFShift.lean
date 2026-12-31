import CFScalar


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
open BUFM.Periods.DivisionTower
variable {k : Type v} {K D : Type u} {R : Type w} [Field k] [Field K] [CommRing R] [IsDomain R]
    [Field D] [Algebra k R] [Algebra k K]
    {σ : K ≃ₐ[k] K} {φ : R →ₐ[k] R} {j : K →ₐ[k] R} {r : R →+* D} {H : Subring D}
    {t : D} {a : K} {x : R} {m n : ℕ} {v : K → ℚ}

theorem shifted {b : Rˣ} {c : kˣ} (h : φ b.val = algebraMap k R c.val*b.val) (d : ℤ) :
    φ (b^d).val = algebraMap k R (c.val ^ d)*(b^d).val := by
  let f := Units.map φ.toRingHom.toMonoidHom
  let g := Units.map (algebraMap k R).toMonoidHom
  have he : f b = g c * b := Units.ext h
  change (f (b^d)).val = _
  rw [map_zpow,he,mul_zpow,←map_zpow,Units.val_mul,←Units.val_zpow_eq_zpow_val]
  rfl

theorem shift_image (r : R →+* D) (b : Rˣ) (d : ℤ) :
    r (b^d).val = (r b.val)^d := by
  change ((Units.map r.toMonoidHom) (b^d)).val = _
  rw [map_zpow,Units.val_zpow_eq_zpow_val]
  rfl

theorem shifted_line {b : Rˣ} {c : kˣ} {u : k}
    (h : φ b.val = algebraMap k R c.val*b.val) (d : ℤ) (hx : φ x = algebraMap k R u*x)
    (ht : r b.val=t) (hu : Clean H (r x)) :
    ∃ s : R, φ s = s * algebraMap k R (u * c.val^d) ∧ Clean H (t^(-d)*r s) := by
  refine ⟨x * (b^d).val,?_,?_⟩
  · rw [map_mul,hx,shifted h,map_mul]; ring
  rw [map_mul,shift_image,←ht,zpow_neg,mul_comm (r x),←mul_assoc,
    inv_mul_cancel₀ (zpow_ne_zero d (b.isUnit.map r).ne_zero),one_mul]
  exact hu
#print axioms shifted_line
end BUFM.Periods.FilteredDescent
end
