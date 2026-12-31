import KTRootMap
import KTFactors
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


universe r s
variable {F : Type w} [Field F] {U : Type r} [Field U] [Algebra K U]
    {V : Type s} [Field V] {f : K →+* F} {ξ : F →+* V} {e : U →+* V}

def rootLift (A : Matrix ι ι K) (k : AdjoinRoot A.charpoly →ₐ[K] U)
    (hc : ξ.comp f = e.comp (algebraMap K U)) :
    AdjoinRoot (A.map f).charpoly →+* V :=
  AdjoinRoot.lift ξ (e (k (AdjoinRoot.root A.charpoly))) (by
    rw [Matrix.charpoly_map,Polynomial.eval₂_map,hc,← Polynomial.hom_eval₂]
    rw [← Polynomial.aeval_def,Polynomial.aeval_algHom_apply,AdjoinRoot.aeval_eq,
      AdjoinRoot.mk_self,map_zero,map_zero])

theorem rootLift_root (k : AdjoinRoot A.charpoly →ₐ[K] U)
    (hc : ξ.comp f = e.comp (algebraMap K U)) :
    rootLift A k hc (AdjoinRoot.root (A.map f).charpoly) = e (k (AdjoinRoot.root A.charpoly)) :=
  AdjoinRoot.lift_root _

theorem rootLift_scalar (k : AdjoinRoot A.charpoly →ₐ[K] U)
    (hc : ξ.comp f = e.comp (algebraMap K U)) (x : F) :
    rootLift A k hc (algebraMap F _ x) = ξ x :=
  AdjoinRoot.lift_of _

theorem rootLift_map (k : AdjoinRoot A.charpoly →ₐ[K] U)
    (hc : ξ.comp f = e.comp (algebraMap K U)) (x : AdjoinRoot A.charpoly) :
    rootLift A k hc (rootMap A f x) = e (k x) := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [rootMap_mk,rootLift,AdjoinRoot.lift_mk,Polynomial.eval₂_map,hc,
    ← Polynomial.hom_eval₂,← AdjoinRoot.aeval_eq,← Polynomial.aeval_algHom_apply,aeval_def]

#print axioms rootLift_map
end BUFM.Jacquet.Transpose.Regular
end
