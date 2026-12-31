import KTAbsoluteValue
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

open scoped ComplexOrder ComplexConjugate
variable (hσ : Function.Involutive σ) (hg : g ∈ subgroup σ ι) (h : g.val.charpoly.Separable)

theorem equal_roots {P : K[X]} {e f : AdjoinRoot P →+* ℂ}
    (hc : ∀ x, e (algebraMap K (AdjoinRoot P) x) = f (algebraMap K (AdjoinRoot P) x))
    (he : e (AdjoinRoot.root P) = f (AdjoinRoot.root P)) : e = f := by
  have h : e.comp (AdjoinRoot.mk P) = f.comp (AdjoinRoot.mk P) :=
    Polynomial.ringHom_ext hc he
  exact RingHom.ext fun x ↦ by
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
    exact DFunLike.congr_fun h p

theorem absolute_conj (hK : genuine σ) (e : AdjoinRoot g.val.charpoly →+* ℂ)
    (x : AdjoinRoot g.val.charpoly) : e (involution hσ hg h x) = star (e x) := by
  have he : e.comp (involution hσ hg h).toRingHom = (starRingEnd ℂ).comp e := by
    apply equal_roots
    · intro a
      change e (involution hσ hg h _) = star (e _)
      rw [involution_scalar hg h hσ]
      exact hK (e.comp (algebraMap K _)) a
    · have hv := root_circle hg hK e
      apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hv)
      change e (involution hσ hg h _) * _ = star (e _) * _
      rw [← map_mul,involution_root,hv,map_one]
  exact DFunLike.congr_fun he x

#print axioms absolute_conj
end BUFM.Jacquet.Transpose.Regular
end
