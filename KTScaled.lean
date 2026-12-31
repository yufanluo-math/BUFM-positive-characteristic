import KTImplicit
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Block
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Jacquet.Transpose.Regular
open scoped Classical
open IsLocalRing Polynomial
universe u v w

open Matrix
variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] [LinearOrder ι]
  {π : R} {r : ι → ℕ} {A : Matrix ι ι R}


def scaled (π : R) (r : ι → ℕ) (A : Matrix ι ι R) (i : ι) : Matrix ι ι R[X] :=
  Matrix.of fun a b ↦ (if a = b then C (π ^ (r i - r a)) * X else 0) -
    C (π ^ (r a - r i) * A a b)

lemma factor (π : R) (r : ι → ℕ) (A : Matrix ι ι R) (i : ι) (z : R) :
    (diagonal (fun j ↦ π ^ r j) * A).charpoly.eval (π ^ r i * z) =
      (∏ j, π ^ min (r i) (r j)) * (scaled π r A i).det.eval z := by
  let d := fun j ↦ π ^ min (r i) (r j)
  let f := evalRingHom (π ^ r i * z)
  let g := evalRingHom z
  change f (det _) = (∏ j, d j) * g (det _)
  rw [f.map_det,g.map_det,← det_diagonal,← det_mul]
  apply congrArg det
  ext a b
  have he : d a * π ^ (r i - r a) = π ^ r i := by
    rw [show d a = _ from rfl,← pow_add,show min (r i) (r a) + (r i - r a) = r i by omega]
  have he' : d a * π ^ (r a - r i) = π ^ r a := by
    rw [show d a = _ from rfl,← pow_add,show min (r i) (r a) + (r a - r i) = r a by omega]
  simp only [diagonal_mul,f,g,Matrix.map_apply,Matrix.charmatrix_apply,coe_evalRingHom,
    eval_sub,eval_C,scaled,of_apply,mul_sub,← mul_assoc,he']
  by_cases e : a = b
  · subst b; simp [mul_sub,← mul_assoc,he,he']
  · simp [e,mul_sub,← mul_assoc,he,he']

section
variable [IsLocalRing R]
abbrev residual (π : R) (r : ι → ℕ) (A : Matrix ι ι R) (i j : ι) :=
  ((scaled π r A i) j j).map (residue R)

lemma simple (hπ : residue R π = 0) (hr : StrictAnti r)
    (hu : ∀ i, IsUnit (A i i)) (hl : ∀ i j, j < i → residue R (A i j) = 0) (i : ι) :
    (scaled π r A i).det.eval (A i i) ∈ maximalIdeal R ∧
    IsUnit (derivative (scaled π r A i).det |>.eval (A i i)) := by
  let f := residue R
  let B := scaled π r A i
  let t := f (A i i)
  have h (a b : ι) (h : b < a) : ((B a b).map f) = 0 := by
    simp [B,scaled,Ne.symm h.ne,f,hl a b h]
  have he : B.det.map f = ∏ j, residual π r A i j := by
    rw [← coe_mapRingHom,RingHom.map_det]
    exact Matrix.det_of_upperTriangular (fun a b h' ↦ h a b h')
  have hi : residual π r A i i = X - C t := by
    simp [residual,scaled,t,f]
  have hn (j : ι) (hj : j ≠ i) : (residual π r A i j).eval t ≠ 0 := by
    rcases lt_or_gt_of_ne hj with h' | h'
    · have hd := hr h'
      simpa [residual,scaled,hπ,Nat.sub_eq_zero_of_le hd.le,
        Nat.sub_pos_of_lt hd |>.ne',t,f] using ((residue_ne_zero_iff_isUnit _).mpr (hu i))
    · have hd := hr h'
      simpa [residual,scaled,hπ,Nat.sub_eq_zero_of_le hd.le,
        Nat.sub_pos_of_lt hd |>.ne',t,f] using ((residue_ne_zero_iff_isUnit _).mpr (hu j))
  let P := ∏ j ∈ Finset.univ.erase i, residual π r A i j
  have hp : P.eval t ≠ 0 := by
    rw [show P = _ from rfl,eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ hn j (Finset.mem_erase.mp hj).1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hi] at he
  change B.det.eval (A i i) ∈ maximalIdeal R ∧ IsUnit (B.det.derivative.eval (A i i))
  rw [← residue_eq_zero_iff,← residue_ne_zero_iff_isUnit,← eval₂_hom,← eval₂_hom,
    eval₂_eq_eval_map,eval₂_eq_eval_map,← derivative_map]
  change (B.det.map f).eval t = 0 ∧ ((B.det.map f).derivative).eval t ≠ 0
  rw [he]
  change ((X - C t) * P).eval t = 0 ∧ (derivative ((X - C t) * P)).eval t ≠ 0
  simpa [derivative_mul] using hp

theorem root [IsAdicComplete (maximalIdeal R) R] (hπ : residue R π = 0) (hr : StrictAnti r)
    (hu : ∀ i, IsUnit (A i i)) (hl : ∀ i j, j < i → residue R (A i j) = 0) (i : ι) :
    ∃ z : R, IsUnit z ∧ (diagonal (fun j ↦ π ^ r j) * A).charpoly.eval (π ^ r i * z) = 0 := by
  obtain ⟨he,hd⟩ := simple hπ hr hu hl i
  obtain ⟨z,hz,hz'⟩ := implicit _ _ he hd
  refine ⟨z,?_,?_⟩
  · rw [← residue_ne_zero_iff_isUnit,hz',residue_ne_zero_iff_isUnit]
    exact hu i
  · rw [factor,hz,mul_zero]

#print axioms root
end
end BUFM.Jacquet.Transpose.Regular
end
