import KTCentralStar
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


variable {F : Type w} [Field F]
def rootMap (A : Matrix ι ι K) (f : K →+* F) :
    AdjoinRoot A.charpoly →+* AdjoinRoot (A.map f).charpoly :=
  Ideal.Quotient.lift (Ideal.span {A.charpoly})
    ((AdjoinRoot.mk _).comp (Polynomial.mapRingHom f)) fun _ ha ↦ by
      obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [RingHom.comp_apply,map_mul,Polynomial.coe_mapRingHom,← Matrix.charpoly_map,
        map_mul,AdjoinRoot.mk_self,zero_mul]

theorem rootMap_mk (A : Matrix ι ι K) (f : K →+* F) (p : K[X]) :
    rootMap A f (AdjoinRoot.mk A.charpoly p) = AdjoinRoot.mk _ (p.map f) := rfl

theorem rootMap_root (A : Matrix ι ι K) (f : K →+* F) :
    rootMap A f (AdjoinRoot.root A.charpoly) = AdjoinRoot.root (A.map f).charpoly := by
  rw [← AdjoinRoot.mk_X,rootMap_mk,Polynomial.map_X,AdjoinRoot.mk_X]

theorem rootMap_scalar (A : Matrix ι ι K) (f : K →+* F) (c : K) :
    rootMap A f (algebraMap K _ c) = algebraMap F _ (f c) := by
  change rootMap A f (AdjoinRoot.mk _ (C c)) = AdjoinRoot.mk _ (C (f c))
  rw [rootMap_mk,Polynomial.map_C]

theorem rootMap_realize (A : Matrix ι ι K) (f : K →+* F) (x : AdjoinRoot A.charpoly) :
    realize (A.map f) (rootMap A f x) = (realize A x).map f := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [rootMap_mk,realize_mk,realize_mk]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add,map_add,map_add,hp,hq,Matrix.map_add f (map_add f)]
  | monomial n c =>
    rw [Polynomial.map_monomial,← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_mul,aeval_C,aeval_C,map_pow,map_pow,
      aeval_X,aeval_X,Matrix.map_mul,← RingHom.mapMatrix_apply f (A ^ n),map_pow,RingHom.mapMatrix_apply]
    congr 1
    ext i j
    change Matrix.scalar ι (f c) i j = f (Matrix.scalar ι c i j)
    by_cases e : i = j <;> simp [Matrix.scalar_apply,Matrix.diagonal_apply,e]

#print axioms rootMap_realize
end BUFM.Jacquet.Transpose.Regular
end
