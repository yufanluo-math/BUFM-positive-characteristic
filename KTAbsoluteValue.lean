import KTCentralStar
import Mathlib.NumberTheory.NumberField.Embeddings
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

theorem abs_root {B : Matrix ι ι ℂ} (hB : Bᴴ * B = 1) {z : ℂ}
    (hz : B.charpoly.eval z = 0) : star z * z = 1 := by
  obtain ⟨x,hx⟩ := vector_of_root hz
  obtain ⟨h1,h2⟩ := Module.End.hasEigenvector_iff.mp hx
  have h3 : B *ᵥ x = z • x := Module.End.mem_eigenspace_iff.mp h1
  have he : star (B *ᵥ x) ⬝ᵥ B *ᵥ x = star x ⬝ᵥ x := by
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,mulVec_mulVec,hB,one_mulVec]
  rw [h3,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc] at he
  exact mul_right_cancel₀ (mt dotProduct_star_self_eq_zero.mp h2) (he.trans (one_mul _).symm)

def genuine (σ : K ≃+* K) := ∀ (e : K →+* ℂ) x, e (σ x) = star (e x)
include hg in
theorem root_circle (hK : genuine σ) (e : AdjoinRoot g.val.charpoly →+* ℂ) :
    star (e (AdjoinRoot.root g.val.charpoly)) * e (AdjoinRoot.root g.val.charpoly) = 1 := by
  let f := e.comp (AdjoinRoot.of g.val.charpoly)
  have he : (g.val.map f)ᴴ * g.val.map f = 1 := by
    have hf : (g.val.map f)ᴴ = (adj σ g.val).map f :=
      Matrix.ext (fun i j ↦ (hK f (g.val j i)).symm)
    have he : adj σ g.val * g.val = 1 := hg
    rw [hf,← Matrix.map_mul,he,Matrix.map_one _ (map_zero f) (map_one f)]
  apply abs_root he
  rw [Matrix.charpoly_map,Polynomial.eval_map,← Polynomial.hom_eval₂,
    AdjoinRoot.eval₂_root,map_zero]

#print axioms root_circle
end BUFM.Jacquet.Transpose.Regular
end
