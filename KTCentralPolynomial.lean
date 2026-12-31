import KTCentralInterpolation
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


theorem descend {L : Type w} [Field L] [Algebra K L]
    (f : L →ₗ[K] K) (A : Matrix ι ι K) (p : L[X]) :
    ∃ q : K[X], aeval A q = (aeval (A.map (algebraMap K L)) p).map f := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p',hp'⟩ := hp
    obtain ⟨q',hq'⟩ := hq
    refine ⟨p'+q',?_⟩
    rw [map_add,hp',hq',map_add]
    ext i j
    rw [Matrix.add_apply,Matrix.map_apply,Matrix.map_apply,Matrix.map_apply,Matrix.add_apply,map_add]
  | monomial n b =>
    refine ⟨monomial n (f b),?_⟩
    rw [aeval_monomial,aeval_monomial,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc,smul_mul_assoc,one_mul,one_mul]
    have he : (A.map (algebraMap K L)) ^ n = (A ^ n).map (algebraMap K L) :=
      (map_pow ((algebraMap K L).mapMatrix) A n).symm
    rw [he]
    ext i j
    rw [Matrix.smul_apply,Matrix.map_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,smul_eq_mul,
      mul_comm _ (algebraMap _ _ _),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem centralizer (h : A.charpoly.Separable) (hx : A * X₁ = X₁ * A) :
    ∃ p : K[X], aeval A p = X₁ := by
  let f := algebraMap K (AlgebraicClosure K)
  have hi : (A.map f).charpoly.Separable := by
    rw [Matrix.charpoly_map,separable_map]
    exact h
  obtain ⟨p,hp⟩ := polynomial_closed (X₁:=X₁.map f) hi
    (by rw [← Matrix.map_mul,← Matrix.map_mul,hx])
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap K (AlgebraicClosure K))
    (LinearMap.ker_eq_bot.mpr f.injective)
  obtain ⟨q,hq⟩ := descend r A p
  refine ⟨q,?_⟩
  rw [hq,hp]
  ext i j
  exact DFunLike.congr_fun hr (X₁ i j)

#print axioms centralizer
end BUFM.Jacquet.Transpose.Regular
end
