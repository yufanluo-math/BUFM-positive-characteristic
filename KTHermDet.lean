import KTHermSpecialize
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Jacquet.Transpose.DefiniteForm
open scoped Classical
open Function
universe u v w

open Module Matrix
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {A X₁ Y₁ : Matrix ι ι K}

open BUFM.PositiveBG.Hermitian BUFM.PositiveBG.Hermitian.Twisted
variable {σ : K ≃+* K} {g : GL ι K}

variable {x y z : ι → K} {i j : ι} {S : Finset ι}

open scoped ComplexOrder
variable {G H : Matrix ι ι ℂ} {P : GL ι ℂ} {a b : ι → ℂ}

open BUFM.Jacquet.Transpose.Regular

theorem value_positive {u : UnitsAt g} (h : g.val.charpoly.Separable)
    (hp : ∀ e : AdjoinRoot g.val.charpoly →+* ℂ, 0 < e u.val) (f : K →+* ℂ) :
    0 < f (unitsAt g u).val.det := by
  obtain ⟨a,ha,hr,P,hP⟩ := special_values h f
  let e (i) := AdjoinRoot.lift f (a i) (hr i)
  let b (i) := e i u.val
  let H := ((realize g.val u.val).map f)
  have he : H * P.val = P.val * diagonal b := by
    ext i j
    rw [Matrix.mul_diagonal,mul_comm]
    exact congrFun (specialized hP hr u.val j) i
  have hv := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm P.val.det] at hv
  have hd := mul_right_cancel₀ (det_ne_zero_of_left_inverse P.inv_val) hv
  rw [f.map_det]
  change 0 < H.det
  rw [hd,Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ ↦ hp (e i)

#print axioms value_positive
end BUFM.Jacquet.Transpose.DefiniteForm
end
