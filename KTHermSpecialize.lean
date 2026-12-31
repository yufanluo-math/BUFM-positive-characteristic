import KTHermAbsolute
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

lemma special_values (h : A.charpoly.Separable) (f : K →+* ℂ) :
    ∃ a : ι → ℂ, Injective a ∧ (∀ i, A.charpoly.eval₂ f (a i) = 0) ∧
      ∃ P : GL ι ℂ, A.map f * P.val = P.val * diagonal a := by
  let G := A.map f
  have hg : G.charpoly.Separable := by rw [show G = A.map f from rfl,Matrix.charpoly_map]; exact h.map
  have he := (Polynomial.card_rootSet_eq_natDegree_iff_of_splits G.charpoly_monic.ne_zero
    (K:=ℂ) (IsAlgClosed.splits G.charpoly)).mpr hg
  rw [Matrix.charpoly_natDegree_eq_dim] at he
  let e := Fintype.equivOfCardEq he.symm
  let a := fun i ↦ (e i).val
  have hi : Function.Injective a := Subtype.val_injective.comp e.injective
  have hr (i) : G.charpoly.eval (a i) = 0 := by
    simpa only [Polynomial.coe_aeval_eq_eval] using (Polynomial.mem_rootSet.mp (e i).prop).2
  refine ⟨a,hi,fun i ↦ ?_,eigenbasis hi hr⟩
  rw [← Polynomial.eval_map,← Matrix.charpoly_map]
  exact hr i

theorem specialized {f : K →+* ℂ} (h : A.map f * P.val = P.val * diagonal a)
    (ha : ∀ i, A.charpoly.eval₂ f (a i) = 0) (t : AdjoinRoot A.charpoly) (i : ι) :
    ((realize A t).map f) *ᵥ P.val.col i = AdjoinRoot.lift f (a i) (ha i) t • P.val.col i := by
  let e := AdjoinRoot.lift f (a i) (ha i)
  have hf : e.comp (AdjoinRoot.of A.charpoly) = f :=
    RingHom.ext (fun _ ↦ AdjoinRoot.lift_of (ha i))
  have he : A.map (e.comp (AdjoinRoot.of A.charpoly)) *ᵥ P.val.col i =
      e (AdjoinRoot.root A.charpoly) • P.val.col i := by
    rw [hf,AdjoinRoot.lift_root,eigen_column h]
  have hv := acts_scalar e he t
  rw [hf] at hv
  exact hv

theorem image_eval (hK : genuine σ) (f : K →+* ℂ) :
    f (eval σ A x x) = star (f ∘ x) ⬝ᵥ A.map f *ᵥ (f ∘ x) := by
  rw [eval,f.map_dotProduct]
  exact congrArg₂ dotProduct (funext fun i ↦ hK f (x i))
    (funext fun i ↦ f.map_dotProduct (A i) x)

#print axioms specialized
end BUFM.Jacquet.Transpose.DefiniteForm
end
