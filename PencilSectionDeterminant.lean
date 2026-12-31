import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp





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
namespace Section
variable {D L R I : Type u} [Field D] [Field L] [CommRing R] [Fintype I] [DecidableEq I]
    {O : Subring D} {A : Matrix I I D} {x : I → D}

def integral (O : Subring D) (A : Matrix I I D) := ∀ i j, A i j ∈ O

theorem integral.lift (h : integral O A) :
    ∃ B : Matrix I I O, O.subtype.mapMatrix B = A := by
  exact ⟨Matrix.of (fun i j ↦ ⟨A i j,h i j⟩),rfl⟩

theorem integral.det (h : integral O A) : A.det ∈ O := by
  obtain ⟨B,rfl⟩ := h.lift
  rw [← RingHom.map_det]
  exact B.det.property

theorem integral.adjugate (h : integral O A) : integral O A.adjugate := by
  obtain ⟨B,rfl⟩ := h.lift
  rw [← RingHom.map_adjugate]
  exact fun i j ↦ (B.adjugate i j).property

theorem integral.apply (h : integral O A) (hx : ∀ i, x i ∈ O) : ∀ i, (A *ᵥ x) i ∈ O := by
  intro i
  rw [Matrix.mulVec,dotProduct]
  exact O.sum_mem fun j _ ↦ O.mul_mem (h i j) (hx j)

theorem integral.test (h : integral O A) (hn : A.det ≠ 0) (hi : A.det⁻¹ ∈ O) :
    (∀ i, (A *ᵥ x) i ∈ O) ↔ ∀ i, x i ∈ O := by
  refine ⟨fun hx i ↦ ?_,h.apply⟩
  have hv := O.mul_mem hi (h.adjugate.apply hx i)
  rwa [mulVec_mulVec,adjugate_mul,smul_mulVec_assoc,one_mulVec,Pi.smul_apply,smul_eq_mul,
    ← mul_assoc,inv_mul_cancel₀ hn,one_mul] at hv

variable (j : R →+* D) (φ : R →+* R) (τ : I → Rˣ) (M X : Matrix I I R)

def quotientDet : R := M.det * (∏ i, ((τ i)⁻¹).val)

theorem quotient_fixed (hM : M.map φ = M * X)
    (hτ : (diagonal fun i ↦ (τ i).val).map φ = (diagonal fun i ↦ (τ i).val) * X) :
    φ (quotientDet τ M) = quotientDet τ M := by
  have h₁ : quotientDet τ M * (∏ i, (τ i).val) = M.det := by
    rw [quotientDet,mul_assoc,← Finset.prod_mul_distrib]
    simp only [Units.inv_mul,Finset.prod_const_one,mul_one]
  have h₂ : φ M.det = M.det * X.det := by
    rw [RingHom.map_det]
    change (M.map φ).det = _
    rw [hM,det_mul]
  have h₃ : φ (∏ i, (τ i).val) = (∏ i, (τ i).val) * X.det := by
    rw [← det_diagonal,RingHom.map_det]
    change ((diagonal fun i ↦ (τ i).val).map φ).det = _
    rw [hτ,det_mul]
  have hu : IsUnit (∏ i, (τ i).val) := by
    refine isUnit_iff_exists_inv.mpr ⟨∏ i, ((τ i)⁻¹).val,?_⟩
    rw [← Finset.prod_mul_distrib]
    simp only [Units.mul_inv,Finset.prod_const_one]
  apply (hu.map φ).mul_right_cancel
  rw [← _root_.map_mul,h₁,h₂,h₃,← mul_assoc,h₁]

variable (t : D) (w : I → ℤ) (i : L →+* D) (U : Matrix I I L)
    (ht : t ≠ 0)
    (hM : M.map φ = M * X)
    (hτ : (diagonal fun i ↦ (τ i).val).map φ = (diagonal fun i ↦ (τ i).val) * X)

/-- Matrix of period columns normalized by the putative Hodge degrees. -/
def normalized : Matrix I I D :=
  M.map j * U.map i * diagonal fun k ↦ t ^ (-w k)

include ht in
theorem normalized_det {z : I → D}
    (hz : ∀ l, j (τ l).val = z l * t ^ w l) :
    (normalized j M t w i U).det = j (quotientDet τ M) * (∏ l, z l) * i U.det := by
  have he : (∏ l, t ^ (-w l)) = j (∏ l, ((τ l)⁻¹).val) * ∏ l, z l := by
    rw [_root_.map_prod,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun l _ ↦ ?_)
    have h : j ((τ l)⁻¹).val * (z l * t ^ w l) = 1 := by
      rw [← hz,← _root_.map_mul,Units.inv_mul,_root_.map_one]
    rw [zpow_neg]
    exact (eq_inv_of_mul_eq_one_left (by rw [mul_assoc,h])).symm
  rw [normalized,det_mul,det_diagonal,he,det_mul,quotientDet,_root_.map_mul,
    RingHom.map_det,RingHom.map_det]
  change (M.map j).det * (U.map i).det * _ = (M.map j).det * _ * _ * (U.map i).det
  ring

include ht hM hτ in
theorem normalized_test
    (hM' : IsUnit M.det) (hU : U.det ≠ 0) (hi : ∀ a, i a ∈ O)
    (hz : ∀ l, ∃ z : D, j (τ l).val = z * t ^ w l ∧ z ∈ O ∧ z⁻¹ ∈ O)
    (hfixed : ∀ a : R, φ a = a → j a ∈ O → (j a)⁻¹ ∈ O)
    (hN : integral O (normalized j M t w i U)) :
    (∀ l, (normalized j M t w i U *ᵥ x) l ∈ O) ↔ ∀ l, x l ∈ O := by
  choose z hz hz₀ hz₁ using hz
  have he := normalized_det j τ M t w i U ht hz
  have hq : IsUnit (quotientDet τ M) := by
    apply hM'.mul
    refine isUnit_iff_exists_inv.mpr ⟨∏ l, (τ l).val,?_⟩
    rw [← Finset.prod_mul_distrib]
    simp only [Units.inv_mul,Finset.prod_const_one]
  have hq₀ : j (quotientDet τ M) ≠ 0 := (hq.map j).ne_zero
  have hz₀' : (∏ l, z l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ by
    have h := ((τ l).isUnit.map j).ne_zero
    rw [hz] at h
    exact left_ne_zero_of_mul h
  have hz₁' : (∏ l, z l)⁻¹ ∈ O := by
    rw [← Finset.prod_inv_distrib]
    exact O.prod_mem fun _ _ ↦ hz₁ _
  have hi₀ : i U.det ≠ 0 := (map_ne_zero i).mpr hU
  have hi₁ : (i U.det)⁻¹ ∈ O := by rw [← map_inv₀];exact hi _
  have hqn : j (quotientDet τ M) ∈ O := by
    have h := O.mul_mem (O.mul_mem hN.det hi₁) hz₁'
    rwa [he,mul_assoc _ (i U.det),mul_inv_cancel₀ hi₀,mul_one,
      mul_assoc,mul_inv_cancel₀ hz₀',mul_one] at h
  apply hN.test
  · rw [he]
    exact mul_ne_zero (mul_ne_zero hq₀ hz₀') hi₀
  rw [he,mul_inv,mul_inv]
  exact O.mul_mem (O.mul_mem
    (hfixed _ (quotient_fixed φ τ M X hM hτ) hqn) hz₁') hi₁

#print axioms normalized_test

theorem normalized_integral
    (hs : ∀ a b, t ^ (-w b) * ((M.map j * U.map i) a b) ∈ O) :
    integral O (normalized j M t w i U) := by
  intro a b
  rw [normalized,Matrix.mul_diagonal,mul_comm]
  exact hs a b

include ht in
theorem normalized_mul (a : ℤ) (y : I → D) :
    normalized j M t w i U *ᵥ (fun l ↦ t ^ (-(a-w l)) * y l) =
      (t ^ (-a)) • (M.map j *ᵥ (U.map i *ᵥ y)) := by
  have he : diagonal (fun k ↦ t ^ (-w k)) *ᵥ (fun l ↦ t ^ (-(a-w l)) * y l) =
      (t^(-a)) • y := by
    funext l
    rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul,← mul_assoc,← zpow_add₀ ht]
    congr 2
    ring
  rw [normalized,← mulVec_mulVec,he,mulVec_smul,mulVec_mulVec]

include ht in
theorem normalized_filtration
    (hu : ∀ y : I → D, (∀ l, (normalized j M t w i U *ᵥ y) l ∈ O) ↔ ∀ l, y l ∈ O)
    (a : ℤ) (y : I → D) :
    (∀ l, t ^ (-a) * (M.map j *ᵥ (U.map i *ᵥ y)) l ∈ O) ↔
    ∀ l, t ^ (-(a-w l)) * y l ∈ O := by
  have h := hu (fun l ↦ t ^ (-(a-w l)) * y l)
  rw [normalized_mul j M t w i U ht] at h
  exact h

end Section
end BUFM.PoleProof
end

