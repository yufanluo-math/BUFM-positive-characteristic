import PencilAverage



/-! Inversion by an involution and covariance from opposite Fourier coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Matrix Finset
variable {E : Type u} {R S : Type*} [CommRing R] [CommRing S] [Field E]
  {W I : Type v} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {G : Type w} [CommGroup G] [Fintype G]

namespace Fourier

variable {A : G → Matrix W W E} {c : I → G →* E}
    (B : Table A c) {J C : Matrix W W E}

theorem Table.decongr (B : Table A c) {X Y : Matrix W W E}
    (h : B.Uᵀ * X * B.U = B.Uᵀ * Y * B.U) : X = Y := by
  have e := congrArg (fun M ↦ B.Lᵀ * M * B.L) h
  dsimp only at e
  simp only [Matrix.mul_assoc,B.ul,Matrix.mul_one] at e
  rwa [←Matrix.mul_assoc,←Matrix.mul_assoc,← Matrix.transpose_mul,B.ul,Matrix.transpose_one,
    Matrix.one_mul,Matrix.one_mul] at e

theorem Table.invariance (h : ∀ g, (A g)ᵀ * J * A g = J) (g : G) :
    spectrumAt c g * (B.Uᵀ * J * B.U) * spectrumAt c g = B.Uᵀ * J * B.U := by
  have el : spectrumAt c g * B.Uᵀ = B.Uᵀ * (A g)ᵀ := by
    rw [←Matrix.transpose_mul,B.eigen,Matrix.transpose_mul,Matrix.diagonal_transpose]
    rfl
  have er : B.U * spectrumAt c g = A g * B.U := (B.eigen g).symm
  rw [Matrix.mul_assoc B.Uᵀ J,←Matrix.mul_assoc _ B.Uᵀ,el,
      Matrix.mul_assoc _ _ (spectrumAt c g), Matrix.mul_assoc J B.U,er]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (A g)ᵀ J,←Matrix.mul_assoc ((A g)ᵀ * J), h]

include B in
theorem anti (h : ∀ g, (A g)ᵀ * J * A g = J)
    (hj : Jᵀ = -J) (hC : C * C = 1) (hA : ∀ g, C * A g = A g⁻¹ * C)
    (ha : ∀ g, A g * A g⁻¹ = 1) : Cᵀ * J * C = -J := by
  let F := B.Uᵀ * (J * C) * B.U
  have hc (g : G) : (A g)ᵀ * J = J * A g⁻¹ := by
    rw [← h g,Matrix.mul_assoc _ (A g),ha,Matrix.mul_one,h]
  have he (g : G) : F * spectrumAt c g = spectrumAt c g * F := by
    have el : spectrumAt c g * B.Uᵀ = B.Uᵀ * (A g)ᵀ := by
      rw [←Matrix.transpose_mul,B.eigen,Matrix.transpose_mul,Matrix.diagonal_transpose]
      rfl
    have er : B.U * spectrumAt c g = A g * B.U := (B.eigen g).symm
    rw [show F = B.Uᵀ * (J * C) * B.U from rfl,Matrix.mul_assoc _ B.U,er,
      ← Matrix.mul_assoc (spectrumAt c g),← Matrix.mul_assoc (spectrumAt c g),el]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (A g)ᵀ J,hc,← Matrix.mul_assoc C (A g),hA]
    simp only [Matrix.mul_assoc]
  have ho (i j : I) (hne : i ≠ j) : F i j = 0 := by
    apply of_not_not
    intro hF
    apply hne
    apply B.sep
    ext g
    have e := congrArg (fun M ↦ M i j) (he g)
    simp only [spectrumAt,Matrix.mul_diagonal,Matrix.diagonal_mul] at e
    exact mul_right_cancel₀ hF (e.symm.trans (mul_comm _ _))
  have hs : Fᵀ = F := by
    ext i j
    rw [Matrix.transpose_apply]
    by_cases he : i = j
    · subst j; rfl
    rw [ho i j he,ho j i (Ne.symm he)]
  have htc : (J*C)ᵀ = J*C := by
    apply B.decongr
    unfold F at hs
    rwa [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      ← Matrix.mul_assoc] at hs
  rw [Matrix.transpose_mul,hj,Matrix.mul_neg] at htc
  have htc := congrArg Neg.neg htc
  rw [neg_neg] at htc
  rw [htc,Matrix.neg_mul,Matrix.mul_assoc,hC,Matrix.mul_one]

def coeff (t : G → E) (w : G →* E) := ∑ g, t g * w g⁻¹

theorem Table.recovered (t : G → E) :
    recover A t * B.U = B.U * diagonal (fun i ↦ coeff t (c i)) := by
  rw [recover,Matrix.sum_mul]
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_mul,B.eigen,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_diagonal,coeff,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

include B in
theorem similitude (h : ∀ g, (A g)ᵀ * J * A g = J)
    (t : G → E) (a : E)
    (ha : ∀ i j, (∀ g, c i g * c j g = 1) → coeff t (c i) * coeff t (c j) = a) :
    (recover A t)ᵀ * J * recover A t = a • J := by
  let F := B.Uᵀ * J * B.U
  apply B.decongr
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.transpose_mul,B.recovered,
    Matrix.transpose_mul,Matrix.diagonal_transpose,Matrix.mul_assoc _ (recover A t),
    B.recovered,Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J B.U,← Matrix.mul_assoc B.Uᵀ (J * B.U)]
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  simp only [←Matrix.mul_assoc B.Uᵀ J]
  change coeff t (c i) * (F i j * coeff t (c j)) = a * F i j
  rw [← mul_assoc,mul_right_comm,mul_assoc,← mul_assoc]
  by_cases hz : F i j = 0
  · rw [hz,mul_zero,mul_zero]
  rw [ha i j]
  intro g
  have e := congrArg (fun M ↦ M i j) (B.invariance h g)
  simp only [spectrumAt,Matrix.mul_diagonal,Matrix.diagonal_mul] at e
  apply mul_right_cancel₀ hz
  rw [one_mul,mul_right_comm]
  exact e

end Fourier
end BUFM.PoleProof
end

