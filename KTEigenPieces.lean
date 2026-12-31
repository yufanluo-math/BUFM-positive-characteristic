import KTAbsoluteValue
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

theorem acts_scalar (e : AdjoinRoot A.charpoly →+* ℂ)
    {x : ι → ℂ} (hx : (A.map (e.comp (AdjoinRoot.of A.charpoly))) *ᵥ x =
      e (AdjoinRoot.root A.charpoly) • x) (a : AdjoinRoot A.charpoly) :
    ((realize A a).map (e.comp (AdjoinRoot.of A.charpoly))) *ᵥ x = e a • x := by
  let f := e.comp (AdjoinRoot.of A.charpoly)
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective a
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro c
    have hc : realize A (AdjoinRoot.mk A.charpoly (C c)) =
        algebraMap K (Matrix ι ι K) c := (realize A).commutes c
    have hd : (algebraMap K (Matrix ι ι K) c).map f = diagonal (fun _ ↦ f c) := by
      ext i j
      by_cases h : i = j
      · subst j; simp [Matrix.algebraMap_eq_diagonal]
      simp [Matrix.algebraMap_eq_diagonal,h]
    rw [hc,hd]
    exact funext fun i ↦ Matrix.mulVec_diagonal _ _ i
  · intro q r hq hr
    rw [map_add,map_add,Matrix.map_add _ (map_add f),Matrix.add_mulVec,hq,hr,
      map_add,add_smul]
  intro n c hn
  rw [pow_succ,← mul_assoc,map_mul,map_mul,Matrix.map_mul,← Matrix.mulVec_mulVec,
    AdjoinRoot.mk_X,realize_root,hx,Matrix.mulVec_smul,hn,map_mul e,mul_comm (e _),MulAction.mul_smul]

theorem scalar_vector (e : AdjoinRoot A.charpoly →+* ℂ) :
    ∃ x : ι → ℂ, x ≠ 0 ∧ ∀ a : AdjoinRoot A.charpoly,
      ((realize A a).map (e.comp (AdjoinRoot.of A.charpoly))) *ᵥ x = e a • x := by
  let f := e.comp (AdjoinRoot.of A.charpoly)
  have h : (A.map f).charpoly.eval (e (AdjoinRoot.root A.charpoly)) = 0 := by
    rw [Matrix.charpoly_map,Polynomial.eval_map,← Polynomial.hom_eval₂,
      AdjoinRoot.eval₂_root,map_zero]
  obtain ⟨x,hx⟩ := vector_of_root h
  obtain ⟨he,hz⟩ := Module.End.hasEigenvector_iff.mp hx
  exact ⟨x,hz,acts_scalar e (Module.End.mem_eigenspace_iff.mp he)⟩

#print axioms scalar_vector
end BUFM.Jacquet.Transpose.Regular
end
