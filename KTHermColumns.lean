import KTHermEval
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

def update (x r : ι → K) (i : ι) : Matrix ι ι K :=
  Matrix.of fun k ↦ (if k = i then 0 else coord k) + x k • r

lemma apply_update (x r : ι → K) (i j : ι) :
    ((update x r i) *ᵥ y) j = (if j = i then 0 else y j) + x j * (r ⬝ᵥ y) := by
  change ((if j = i then 0 else coord j) + x j • r) ⬝ᵥ y = _
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
  split
  · rw [zero_dotProduct]
  rw [coord,single_dotProduct,one_mul]

lemma update_det {r : ι → K} (hx : x i ≠ 0) (hr : r i = 1) :
    (update x r i).det ≠ 0 := by
  intro he
  obtain ⟨y,hy,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have hs := congrFun h i
  rw [apply_update,if_pos rfl,zero_add,Pi.zero_apply] at hs
  have hz := (mul_eq_zero.mp hs).resolve_left hx
  have he' (j) (hj : j ≠ i) : y j = 0 := by
    have e := congrFun h j
    rwa [apply_update,if_neg hj,hz,mul_zero,add_zero,Pi.zero_apply] at e
  have hd : y = Pi.single i (y i) := funext fun j ↦ by
    by_cases hj : j = i
    · subst j; simp
    simp [hj,he' j hj]
  have hi : y i = 0 := by
    conv at hz => lhs; rhs; rw [hd]
    rwa [dotProduct_single,hr,one_mul] at hz
  apply hy
  rw [hd,hi,Pi.single_zero]

lemma update_first {r : ι → K} (hr : r i = 1) :
    (update x r i).col i = x := by
  ext j
  change ((if j = i then 0 else coord j) + x j • r : ι → K) i = _
  by_cases h : j = i
  · simp [h,hr]
  simp [h,coord,Ne.symm h,hr]

lemma update_other {r : ι → K} (h : j ≠ i) :
    (update x r i).col j = coord j + r j • x := by
  ext k
  change ((if k = i then 0 else coord k) + x k • r : ι → K) j = _
  rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  split
  · next he => rw [he]; simp [coord,h.symm]
  simp [coord,Pi.single_apply,eq_comm]

#print axioms update_det
end BUFM.Jacquet.Transpose.DefiniteForm
end
