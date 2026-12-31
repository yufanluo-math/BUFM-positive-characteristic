import CoreBatch00298
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group
import Mathlib.Data.Fintype.Pigeonhole

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
noncomputable section
open scoped Classical
namespace BUFM.PositiveBG.Hermitian.Twisted
open Matrix
universe u v
variable {F : Type u} [CommRing F] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {σ : F ≃+* F}

section
def dagger (σ : F ≃+* F) (g : GL ι F) : GL ι F :=
  ⟨adj σ g.val,adj σ g.inv,by rw [← adj_mul,Units.inv_val,adj_one],
    by rw [← adj_mul,Units.val_inv,adj_one]⟩

lemma dagger_mul (σ : F ≃+* F) (g h : GL ι F) :
    dagger σ (g * h) = dagger σ h * dagger σ g :=
  Units.ext adj_mul

lemma dag2 (hσ : Function.Involutive σ) (g : GL ι F) :
    dagger σ (dagger σ g) = g :=
  Units.ext (adj_adj hσ _)

lemma dagger_inv (σ : F ≃+* F) (g : GL ι F) :
    dagger σ (g⁻¹) = (dagger σ g)⁻¹ := rfl

lemma unitary (σ : F ≃+* F) (g : GL ι F) :
    g ∈ subgroup σ ι ↔ dagger σ g = g⁻¹ :=
  ⟨fun h ↦ Units.ext (membership.mp h).symm,
   fun h ↦ membership.mpr (congrArg Units.val h.symm)⟩

def norm (σ : F ≃+* F) (d : GL ι F) : GL ι F := d * (dagger σ d)⁻¹

def action (σ : F ≃+* F) (g d : GL ι F) : GL ι F := g * d * dagger σ g

theorem norm_action (hσ : Function.Involutive σ) (g d : GL ι F) :
    norm σ (action σ g d) = g * norm σ d * g⁻¹ := by
  unfold norm action
  rw [dagger_mul,dagger_mul,dag2 hσ,_root_.mul_inv_rev,_root_.mul_inv_rev]
  group

theorem norm_eq {d γ : GL ι F} :
    norm σ d = γ ↔ γ * dagger σ d = d := by
  unfold norm
  rw [eq_comm,eq_mul_inv_iff_mul_eq]

end
section
variable {F : Type u} [Field F] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {σ : F ≃+* F}

open Polynomial

lemma eval_rev (A : Matrix ι ι F) (x : F) :
    Polynomial.eval x A.charpolyRev = det (1 - x • A) := by
  rw [Matrix.charpolyRev,← coe_evalRingHom,RingHom.map_det]
  have : (1 - (X : F[X]) • A.map C).map (Polynomial.eval x) = 1 - x • A := by
    ext i j
    rcases eq_or_ne i j with hij | hij <;> simp [hij,Matrix.one_apply] <;> exact _root_.mul_comm _ _
  congr

lemma rev_ne_zero (A : Matrix ι ι F) : A.charpolyRev ≠ 0 := by
  intro h
  have H : Polynomial.eval 0 A.charpolyRev = 1 := Matrix.eval_charpolyRev
  simp [h] at H

variable [CharZero F]

/-- A common affine pencil is invertible on any finite set. -/
theorem regular_pencil {b : F} (hb : σ b ≠ b) (S : Finset (Matrix ι ι F)) :
    ∃ a : F, ∀ A ∈ S, IsUnit (a • (1 : Matrix ι ι F) + σ a • A) := by
  let u (m : ℕ) := b + (m : F)
  have hu (m : ℕ) : u m ≠ 0 := by
    intro he
    have h : σ (u m) = u m := by rw [he,map_zero]
    unfold u at h
    rw [map_add,map_natCast] at h
    exact hb (add_right_cancel h)
  let f (m : ℕ) := -(σ (u m)) / u m
  have hf : Function.Injective f := by
    intro m n he
    have h := (div_eq_div_iff (hu m) (hu n)).mp he
    unfold u at h
    rw [map_add,map_natCast,map_add,map_natCast] at h
    have hp : ((m : F) - n) * (σ b - b) = 0 := by
      calc
        _ = -(σ b + (m : F)) * (b + n) - (-(σ b + (n : F)) * (b + m)) := by ring
        _ = 0 := sub_eq_zero.mpr h
    exact Nat.cast_injective (R:=F) (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right
      (sub_ne_zero.mpr hb)))
  let B := S.biUnion (fun A ↦ A.charpolyRev.roots.toFinset)
  obtain ⟨k,hk⟩ : ∃ k, f k ∉ B := by
    by_contra! hn
    obtain ⟨x,y,hxy,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i ↦ (⟨f i,hn i⟩ : ↥B))
    exact hxy (hf (congrArg Subtype.val he))
  refine ⟨u k,fun A hA ↦ ?_⟩
  have hm : (1 - f k • A).det ≠ 0 := by
    rw [← eval_rev]
    intro h
    exact hk (Finset.mem_biUnion.mpr ⟨A,hA,Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (rev_ne_zero A)).mpr h)⟩)
  rw [show u k • (1 : Matrix ι ι F) + σ (u k) • A = u k • ((1 : Matrix ι ι F) - f k • A) by
    rw [smul_sub,smul_smul,show u k * f k = -σ (u k) from mul_div_cancel₀ _ (hu k),
      neg_smul,sub_neg_eq_add]]
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_smul]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (hu k)) hm)

#print axioms regular_pencil
end

end BUFM.PositiveBG.Hermitian.Twisted
end
