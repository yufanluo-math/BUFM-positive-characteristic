import KTHermSpecialize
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

theorem at_all (hK : genuine σ) (hg : g ∈ subgroup σ ι) (h : g.val.charpoly.Separable)
    {u : UnitsAt g} (he : adj σ (unitsAt g u).val = (unitsAt g u).val)
    (hp : ∀ e : AdjoinRoot g.val.charpoly →+* ℂ, 0 < e u.val) :
    Positive σ (unitsAt g u).val := by
  refine ⟨he,?_⟩
  intro x hx f
  have hu : (g.val.map f)ᴴ * g.val.map f = 1 := by
    have hf : (g.val.map f)ᴴ = (adj σ g.val).map f :=
      Matrix.ext fun i j ↦ (hK f (g.val j i)).symm
    have h₁ : adj σ g.val * g.val = 1 := hg
    rw [hf,← Matrix.map_mul,h₁,Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨a,ha,hr,P,hP⟩ := special_values h f
  let e (i) := AdjoinRoot.lift f (a i) (hr i)
  have hz (i) : star (a i) * a i = 1 := by
    have hv := root_circle hg hK (e i)
    rw [AdjoinRoot.lift_root] at hv
    exact hv
  have hn : f ∘ x ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨i,(map_ne_zero f).mpr hi⟩
  rw [image_eval hK]
  exact (Complex.pos_iff.mp (positive_family hu hP ha hz (specialized hP hr u.val)
    (fun i ↦ hp (e i)) _ hn)).1

#print axioms at_all
end BUFM.Jacquet.Transpose.DefiniteForm
end
