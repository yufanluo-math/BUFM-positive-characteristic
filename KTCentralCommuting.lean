import KTCentralSimple
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Jacquet.Transpose.Regular
open scoped Classical
open IsLocalRing Polynomial
universe u v w

open Module Matrix
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {A X₁ Y₁ : Matrix ι ι K}


theorem of_diagonal {a : ι → K} (hi : Function.Injective a)
    (h : diagonal a * A = A * diagonal a) : A = diagonal (fun i ↦ A i i) := by
  ext i j
  by_cases hij : i = j
  · subst j; rw [diagonal_apply_eq]
  have e := congrArg (fun X : Matrix ι ι K ↦ X i j) h
  dsimp only at e
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (A i j)] at e
  rw [diagonal_apply_ne _ hij]
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr e))).resolve_left
    (sub_ne_zero.mpr (hi.ne hij))

theorem diagonal_conjugate {a : ι → K} {p : GL ι K} (hi : Function.Injective a)
    (he : A * p.val = p.val * diagonal a)
    (hx : A * X₁ = X₁ * A) :
    ∃ b : ι → K, X₁ * p.val = p.val * diagonal b := by
  let B := p.inv * X₁ * p.val
  have hb : p.val * B = X₁ * p.val := by
    rw [show B = _ from rfl,← mul_assoc,← mul_assoc,p.val_inv,one_mul]
  refine ⟨fun i ↦ B i i,?_⟩
  suffices B = diagonal (fun i ↦ B i i) by rw [← this,hb]
  apply of_diagonal hi
  apply p.isUnit.mul_right_inj.mp
  rw [← mul_assoc,← he,mul_assoc,hb,← mul_assoc,hx,mul_assoc,he,
    ← mul_assoc,← hb,mul_assoc]

theorem commuting_closed [IsAlgClosed K] (ha : A.charpoly.Separable)
    (hx : A * X₁ = X₁ * A) (hy : A * Y₁ = Y₁ * A) :
    X₁ * Y₁ = Y₁ * X₁ := by
  obtain ⟨a,hi,p,he⟩ := diagonalize ha
  obtain ⟨b,hb⟩ := diagonal_conjugate hi he hx
  obtain ⟨c,hc⟩ := diagonal_conjugate hi he hy
  apply p.isUnit.mul_left_inj.mp
  rw [mul_assoc,hc,← mul_assoc,hb,mul_assoc,mul_assoc Y₁,hb,← mul_assoc Y₁,hc,mul_assoc,
    Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  simp only [mul_comm]

theorem commuting (ha : A.charpoly.Separable)
    (hx : A * X₁ = X₁ * A) (hy : A * Y₁ = Y₁ * A) :
    X₁ * Y₁ = Y₁ * X₁ := by
  let φ := algebraMap K (AlgebraicClosure K)
  apply Matrix.map_injective φ.injective
  simp only [Matrix.map_mul]
  have h : (A.map φ).charpoly.Separable := by
    rw [Matrix.charpoly_map,Polynomial.separable_map]
    exact ha
  exact commuting_closed h (by rw [← Matrix.map_mul,← Matrix.map_mul,hx])
    (by rw [← Matrix.map_mul,← Matrix.map_mul,hy])

theorem abelian {g x y : GL ι K} (hg : g.val.charpoly.Separable)
    (hx : x*g = g*x) (hy : y*g = g*y) : x*y = y*x :=
  Units.ext (commuting hg (congrArg Units.val hx.symm) (congrArg Units.val hy.symm))

#print axioms abelian
end BUFM.Jacquet.Transpose.Regular
end
