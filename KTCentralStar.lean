import KTRegularAlgebra
import KTMatch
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


variable (hg : g ∈ subgroup σ ι) (h : g.val.charpoly.Separable)
include hg h in
theorem preserved (a : AdjoinRoot g.val.charpoly) :
    ∃ b, realize g.val b = adj σ (realize g.val a) := by
  have he := congrArg (adj σ) (realize_commute (x:=a))
  rw [adj_mul,adj_mul] at he
  have hu : adj σ g.val = (g⁻¹).val :=
    congrArg Units.val ((unitary σ g).mp hg)
  rw [hu] at he
  have he' : Commute (g⁻¹).val (adj σ (realize g.val a)) := he.symm
  change _ ∈ (realize g.val).range
  rw [realize_range h,Subalgebra.mem_centralizer_iff]
  rintro _ rfl
  simpa only [inv_inv] using he'.units_inv_left.eq

def conjugate (a : AdjoinRoot g.val.charpoly) (hg : g ∈ subgroup σ ι)
    (h : g.val.charpoly.Separable) := (preserved hg h a).choose

theorem conjugate_eq (a : AdjoinRoot g.val.charpoly) :
    realize g.val (conjugate a hg h) = adj σ (realize g.val a) :=
  (preserved hg h a).choose_spec

theorem twice (hσ : Function.Involutive σ) :
    Function.Involutive (fun a ↦ conjugate a hg h) := by
  intro a
  apply realize_injective h
  dsimp only
  rw [conjugate_eq,conjugate_eq,adj_adj hσ]

def involution (hσ : Function.Involutive σ) (hg : g ∈ subgroup σ ι)
    (h : g.val.charpoly.Separable) :
    AdjoinRoot g.val.charpoly ≃+* AdjoinRoot g.val.charpoly where
  toFun a := conjugate a hg h
  invFun a := conjugate a hg h
  left_inv := twice hg h hσ
  right_inv := twice hg h hσ
  map_add' a b := by
    apply realize_injective h
    rw [conjugate_eq,map_add,map_add,conjugate_eq,conjugate_eq]
    ext i j
    exact map_add σ _ _
  map_mul' a b := by
    apply realize_injective h
    rw [conjugate_eq,map_mul,adj_mul,mul_comm (conjugate a hg h),map_mul,conjugate_eq,conjugate_eq]

variable (hσ : Function.Involutive σ)
theorem involution_apply (a : AdjoinRoot g.val.charpoly) :
    realize g.val (involution hσ hg h a) = adj σ (realize g.val a) :=
  conjugate_eq hg h a

theorem involution_scalar (a : K) :
    involution hσ hg h (algebraMap K (AdjoinRoot g.val.charpoly) a) =
      algebraMap K (AdjoinRoot g.val.charpoly) (σ a) := by
  apply realize_injective h
  rw [involution_apply,AlgHom.commutes,AlgHom.commutes]
  ext i j
  by_cases e : i = j
  · subst j; simp [adj,Matrix.algebraMap_eq_diagonal]
  simp [adj,Matrix.algebraMap_eq_diagonal,e,Ne.symm e]

theorem involution_root :
    involution hσ hg h (AdjoinRoot.root g.val.charpoly) * AdjoinRoot.root g.val.charpoly = 1 := by
  apply realize_injective h
  rw [map_mul,involution_apply,realize_root,map_one]
  exact hg

#print axioms involution_root
end BUFM.Jacquet.Transpose.Regular
end
