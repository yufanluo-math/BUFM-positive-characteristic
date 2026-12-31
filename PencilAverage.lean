import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring





/-! Matrix Fourier inversion for multiplicity-free finite abelian actions. -/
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

structure Table (A : G → Matrix W W E) (c : I → G →* E) where
  U : Matrix W I E
  L : Matrix I W E
  ul : U * L = 1
  lu : L * U = 1
  eigen : ∀ g, A g * U = U * diagonal (fun i ↦ c i g)
  sep : Injective c

variable {A : G → Matrix W W E} {c : I → G →* E}

theorem orthogonal (hc : Injective c) (i j : I) :
    ∑ g, c i g * c j g⁻¹ = if i = j then (Fintype.card G:E) else 0 := by
  split
  · subst j
    simp only [← map_mul,mul_inv_cancel,map_one,sum_const,card_univ,nsmul_eq_mul,mul_one]
  next h =>
    by_contra hn
    apply h
    apply hc
    ext g
    apply mul_right_cancel₀ hn
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x ↦ ?_
    change c i g * (c i x * c j x⁻¹) = c j g * (c i (g*x) * c j (g*x)⁻¹)
    rw [map_mul,mul_inv_rev,map_mul]
    have e : c j g * c j g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    calc
      _ = (c i g * (c i x * c j x⁻¹)) * (c j g * c j g⁻¹) := by rw [e,mul_one]
      _ = _ := by ring

def spectrumAt (c : I → G →* E) (g : G) := diagonal (fun i ↦ c i g)

theorem diagonal_average (hc : Injective c) (Z : Matrix I I E) :
    ∑ g, spectrumAt c g * Z * spectrumAt c g⁻¹ =
    ∑ g, (Z * spectrumAt c g).trace • spectrumAt c g⁻¹ := by
  ext i j
  simp only [Matrix.sum_apply,spectrumAt,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply]
  calc
    _ = Z i j * ∑ g, c i g * c j g⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun g _ ↦ by ring)
    _ = _ := by
      rw [orthogonal hc]
      by_cases h : i = j
      · subst j
        simp only [if_pos rfl,Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal,Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc,←Finset.mul_sum]
        simp only [if_true,orthogonal hc]
        simp
      simp [h]

theorem Table.deconjugate (B : Table A c) {X Y : Matrix W W E}
    (h : B.L * X * B.U = B.L * Y * B.U) : X = Y := by
  have e := congrArg (fun M ↦ B.U * M * B.L) h
  dsimp only at e
  simp only [Matrix.mul_assoc,B.ul,Matrix.mul_one] at e
  rwa [←Matrix.mul_assoc,←Matrix.mul_assoc,B.ul,Matrix.one_mul,Matrix.one_mul] at e

theorem Table.eigenLeft (B : Table A c) (g : G) :
    B.L * A g = spectrumAt c g * B.L := by
  calc
    _ = B.L * A g * (B.U * B.L) := by rw [B.ul,Matrix.mul_one]
    _ = _ := by
      rw [← Matrix.mul_assoc,Matrix.mul_assoc B.L (A g),B.eigen,
        ←Matrix.mul_assoc B.L B.U,B.lu,Matrix.one_mul]
      rfl

theorem Table.trace (B : Table A c) (X : Matrix W W E) (g : G) :
    (X * A g).trace = (B.L * X * B.U * spectrumAt c g).trace := by
  rw [Matrix.mul_assoc B.L X,←Matrix.mul_assoc B.L,Matrix.mul_assoc (B.L * X),
    spectrumAt,←B.eigen,Matrix.mul_assoc B.L X,Matrix.trace_mul_comm B.L]
  simp only [Matrix.mul_assoc,B.ul,Matrix.mul_one]

def averaging (A : G → Matrix W W R) (X : Matrix W W R) :=
  ∑ g, A g * X * A g⁻¹

def recover (A : G → Matrix W W R) (t : G → R) :=
  ∑ g, t g • A g⁻¹

theorem Table.average (B : Table A c) (X : Matrix W W E) :
    averaging A X = recover A (fun g ↦ (X * A g).trace) := by
  apply B.deconjugate
  rw [averaging,recover,Matrix.mul_sum,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_mul]
  refine Eq.trans ?_ ((diagonal_average B.sep (B.L * X * B.U)).trans ?_)
  · refine Finset.sum_congr rfl (fun g _ ↦ ?_)
    simp only [←Matrix.mul_assoc,B.eigenLeft]
    rw [Matrix.mul_assoc _ (A g⁻¹),B.eigen]
    simp only [Matrix.mul_assoc,spectrumAt]
  · refine Finset.sum_congr rfl (fun g _ ↦ ?_)
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc B.L (A g⁻¹),B.eigen,
      ← Matrix.mul_assoc B.L B.U,B.lu,Matrix.one_mul,B.trace]
    rfl

end Fourier
end BUFM.PoleProof
end

