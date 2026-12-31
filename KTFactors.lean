import KTRegularAlgebra
import Mathlib.RingTheory.Artinian.Module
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

abbrev Factors (A : Matrix ι ι K) := MaximalSpectrum (AdjoinRoot A.charpoly)

abbrev Piece (I : Factors A) := AdjoinRoot A.charpoly ⧸ I.asIdeal

scoped instance finiteRoot : Module.Finite K (AdjoinRoot A.charpoly) :=
  (AdjoinRoot.powerBasis A.charpoly_monic.ne_zero).finite

scoped instance artinianRoot : IsArtinianRing (AdjoinRoot A.charpoly) :=
  IsArtinianRing.of_finite K _

scoped instance fieldPiece (I : Factors A) : Field (Piece I) :=
  Ideal.Quotient.field _

scoped instance numberPiece [NumberField K] (I : Factors A) : NumberField (Piece I) :=
  NumberField.of_module_finite K _

theorem reduced (h : A.charpoly.Separable) : IsReduced (AdjoinRoot A.charpoly) := by
  constructor
  rintro x ⟨n,he⟩
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← map_pow,AdjoinRoot.mk_eq_zero] at he
  exact AdjoinRoot.mk_eq_zero.mpr (h.squarefree.isRadical n f he)

def splitRing (h : A.charpoly.Separable) :
    AdjoinRoot A.charpoly ≃+* ∀ I : Factors A, Piece I :=
  letI := reduced h
  IsArtinianRing.equivPi _

def project (I : Factors A) : AdjoinRoot A.charpoly →ₐ[K] Piece I :=
  Ideal.Quotient.mkₐ K I.asIdeal

theorem splitRing_apply (h : A.charpoly.Separable) (x : AdjoinRoot A.charpoly) (I : Factors A) :
    splitRing h x I = project I x := rfl

def splitAlgebra (h : A.charpoly.Separable) :
    AdjoinRoot A.charpoly ≃ₐ[K] ∀ I : Factors A, Piece I :=
  { splitRing h with
    commutes' := fun c ↦ funext fun I ↦ (project I).commutes c }

#print axioms splitAlgebra
end BUFM.Jacquet.Transpose.Regular
end
