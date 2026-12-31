import KTHermPositive
import KTHermEliminate
import KTAbsoluteConj
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Jacquet.Transpose.DefiniteForm
open scoped Classical
open Function
universe u v w

open Module Matrix
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {A X₁ Y₁ : Matrix ι ι K}

open BUFM.PositiveBG.Hermitian BUFM.PositiveBG.Hermitian.Twisted
variable {σ : K ≃+* K} {g : GL ι K}

variable {x y z : ι → K} {i j : ι} {S : Finset ι}

open scoped ComplexOrder
variable {G H : Matrix ι ι ℂ} {P : GL ι ℂ} {a b : ι → ℂ}

open BUFM.Jacquet.Transpose.Regular

theorem form_discriminant (P : GL ι K) : Discriminant σ (form σ P).val := by
  refine ⟨(P⁻¹).val.det,?_⟩
  rw [form,action,mul_one,Units.val_mul,Matrix.det_mul]
  exact congrArg ((P⁻¹).val.det * ·) (adj_det _)

theorem criterion [Nonempty (K →+* ℂ)] (hK : genuine σ) (hσ : Involutive σ)
    (hB : Binary σ) (hg : g ∈ subgroup σ ι) (h : g.val.charpoly.Separable)
    {u : UnitsAt g} (he : bar hσ hg h u = u) :
    (∃ x, unitsAt g u = form σ x) ↔
      Discriminant σ (unitsAt g u).val ∧ ∀ e : AdjoinRoot g.val.charpoly →+* ℂ, 0 < e u.val := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨hx.symm ▸ (form_discriminant x),fun e ↦ Complex.pos_iff.mpr ⟨positive_embeddings hK x hx e,?_⟩⟩
    have hh : Star.star (e u.val) = e u.val := by
      rw [← absolute_conj hσ hg h hK]
      exact congrArg e (congrArg Units.val he)
    have hr := congrArg Complex.im hh
    change -(e u.val).im = (e u.val).im at hr
    linarith
  rintro ⟨hd,hp⟩
  have ha := congrArg Units.val (bar_apply hσ hg h u)
  rw [he] at ha
  exact represent hσ hB (at_all hK hg h ha.symm hp) hd

#print axioms criterion
end BUFM.Jacquet.Transpose.DefiniteForm
end
