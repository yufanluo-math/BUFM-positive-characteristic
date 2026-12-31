import KTEigenPieces
import KTRelativeClass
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

open BUFM.PositiveBG.Hermitian BUFM.PositiveBG.Hermitian.Twisted
variable {σ : K ≃+* K} {g : GL ι K}

open scoped ComplexOrder ComplexConjugate
variable (hσ : Function.Involutive σ) (hg : g ∈ subgroup σ ι) (h : g.val.charpoly.Separable)

theorem form_positive (hK : genuine σ) (u : GL ι K) (f : K →+* ℂ)
    (x : ι → ℂ) (hx : x ≠ 0) :
    0 < star x ⬝ᵥ ((form σ u).val.map f) *ᵥ x := by
  let t := dagger σ u⁻¹
  let M := t.val.map f
  have hf : Mᴴ = (u⁻¹).val.map f := by
    have e : M = ((u⁻¹).val.map f)ᴴ := Matrix.ext (fun i j ↦ hK f ((u⁻¹).val j i))
    rw [e,Matrix.conjTranspose_conjTranspose]
  have hM : (form σ u).val.map f = Mᴴ * M := by
    rw [form,action,mul_one,Units.val_mul,Matrix.map_mul,hf]
  have he : star x ⬝ᵥ ((form σ u).val.map f) *ᵥ x = star (M *ᵥ x) ⬝ᵥ M *ᵥ x := by
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hM]
  rw [he,Matrix.dotProduct_star_self_pos_iff]
  intro hv
  have hy := congrArg (((t⁻¹).val.map f).mulVec) hv
  unfold M at hy
  rw [Matrix.mulVec_mulVec,← Matrix.map_mul,← Units.val_mul,inv_mul_cancel,Units.val_one,
    Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mulVec,Matrix.mulVec_zero] at hy
  exact hx hy

theorem positive_embeddings {a : UnitsAt g} (hK : genuine σ) (u : GL ι K)
    (hu : unitsAt g a = form σ u) (e : AdjoinRoot g.val.charpoly →+* ℂ) :
    0 < (e a.val).re := by
  obtain ⟨x,hx,he⟩ := scalar_vector e
  let f := e.comp (AdjoinRoot.of g.val.charpoly)
  have hv := form_positive hK u f x hx
  rw [← hu] at hv
  change 0 < star x ⬝ᵥ ((realize g.val a.val).map f) *ᵥ x at hv
  rw [he,dotProduct_smul,smul_eq_mul,Complex.pos_iff] at hv
  have hz := Complex.pos_iff.mp (Matrix.dotProduct_star_self_pos_iff.mpr hx)
  have h₁ := hv.1
  rw [Complex.mul_re,← hz.2,mul_zero,sub_zero] at h₁
  exact pos_of_mul_pos_left h₁ hz.1.le

#print axioms positive_embeddings
end BUFM.Jacquet.Transpose.Regular
end
