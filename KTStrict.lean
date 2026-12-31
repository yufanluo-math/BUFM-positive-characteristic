import KTScaled
import Mathlib.FieldTheory.Separable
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

variable [IsLocalRing R] [IsDomain R]

theorem unequal (hπ : residue R π = 0) (hp : π ≠ 0)
    {a b : R} (hb : IsUnit b) {s t : ℕ} (h : t < s) :
    π ^ s * a ≠ π ^ t * b := by
  intro he
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_lt h
  rw [hd,add_assoc,pow_add,mul_assoc] at he
  have hx := congrArg (residue R) (mul_left_cancel₀ (pow_ne_zero _ hp) he)
  rw [map_mul,map_pow,hπ,zero_pow (Nat.succ_ne_zero _),zero_mul] at hx
  exact ((residue_ne_zero_iff_isUnit _).mpr hb) hx.symm

theorem factored [IsAdicComplete (maximalIdeal R) R]
    {F : Type w} [Field F] (f : R →+* F) (hf : Function.Injective f)
    (hπ : residue R π = 0) (hp : π ≠ 0) (hr : StrictAnti r)
    (hu : ∀ i, IsUnit (A i i)) (hl : ∀ i j, j < i → residue R (A i j) = 0) :
    ∃ z : ι → R, (∀ i, IsUnit (z i)) ∧
      Function.Injective (fun i ↦ f (π ^ r i * z i)) ∧
      (diagonal (fun j ↦ π ^ r j) * A).charpoly.map f =
        ∏ i, (X - C (f (π ^ r i * z i))) := by
  choose z hz hroot using root hπ hr hu hl
  have hi : Function.Injective (fun i ↦ f (π ^ r i * z i)) := by
    intro i j h
    have he := hf h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact False.elim (unequal hπ hp (hz j) (hr h') he)
    · exact h'
    · exact False.elim (unequal hπ hp (hz i) (hr h') he.symm)
  refine ⟨z,hz,hi,eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _)
    ((Matrix.charpoly_monic _).map _) ?_ ?_⟩
  · apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hi)
    intro i
    rw [dvd_iff_isRoot,IsRoot,eval_map,eval₂_hom,hroot,map_zero]
  · rw [(Matrix.charpoly_monic _).natDegree_map,Matrix.charpoly_natDegree_eq_dim,
      natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C _)]
    simp only [natDegree_X_sub_C]
    simp

theorem distinct [IsAdicComplete (maximalIdeal R) R]
    {F : Type w} [Field F] (f : R →+* F) (hf : Function.Injective f)
    (hπ : residue R π = 0) (hp : π ≠ 0) (hr : StrictAnti r)
    (hu : ∀ i, IsUnit (A i i)) (hl : ∀ i j, j < i → residue R (A i j) = 0) :
    ((diagonal (fun j ↦ π ^ r j) * A).charpoly.map f).Separable := by
  obtain ⟨z,_,hi,h⟩ := factored f hf hπ hp hr hu hl
  rw [h,separable_prod_X_sub_C_iff]
  exact hi

#print axioms distinct
end BUFM.Jacquet.Transpose.Regular
end
