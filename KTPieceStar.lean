import KTAbsoluteConj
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
variable [NumberField K] (hK : genuine σ) (I : Factors g.val)

include hK in
theorem descends (x : AdjoinRoot g.val.charpoly) (hx : x ∈ I.asIdeal) :
    project I (involution hσ hg h x) = 0 := by
  let e : Piece I →+* ℂ := Classical.arbitrary _
  apply e.injective
  have hz : project I x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hi := absolute_conj hσ hg h hK (e.comp (project I).toRingHom) x
  change e (project I (involution hσ hg h x)) = star (e (project I x)) at hi
  rw [hi,hz,map_zero,star_zero]

def partialStar : Piece I →+* Piece I :=
  Ideal.Quotient.lift I.asIdeal
    ((project I).toRingHom.comp (involution hσ hg h).toRingHom)
    (descends hσ hg h hK I)

theorem partialStar_conj (e : Piece I →+* ℂ) (z : Piece I) :
    e (partialStar hσ hg h hK I z) = star (e z) := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact absolute_conj hσ hg h hK (e.comp (project I).toRingHom) x

theorem partialStar_twice : Function.Involutive (partialStar hσ hg h hK I) := by
  let e : Piece I →+* ℂ := Classical.arbitrary _
  intro x
  apply e.injective
  rw [partialStar_conj,partialStar_conj,star_star]

def pieceStar : Piece I ≃+* Piece I :=
  RingEquiv.ofBijective (partialStar hσ hg h hK I) (partialStar_twice hσ hg h hK I).bijective

theorem genuine_pieceStar : genuine (pieceStar hσ hg h hK I) :=
  partialStar_conj hσ hg h hK I

theorem pieceStar_conjugate (x : AdjoinRoot g.val.charpoly) :
    pieceStar hσ hg h hK I (project I x) = project I (involution hσ hg h x) := rfl

theorem pieceStar_scalar (a : K) :
    pieceStar hσ hg h hK I (algebraMap K (Piece I) a) = algebraMap K (Piece I) (σ a) := by
  rw [← (project I).commutes a,pieceStar_conjugate,involution_scalar,(project I).commutes]

#print axioms pieceStar_scalar
end BUFM.Jacquet.Transpose.Regular
end
