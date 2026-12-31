import KTKernelPolynomial
import Mathlib.RingTheory.AdjoinRoot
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


def realize (A : Matrix ι ι K) : AdjoinRoot A.charpoly →ₐ[K] Matrix ι ι K :=
  Ideal.Quotient.liftₐ (Ideal.span {A.charpoly}) (aeval A) fun _ hp ↦ by
    obtain ⟨p,rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul,Matrix.aeval_self_charpoly,zero_mul]

lemma realize_mk (A : Matrix ι ι K) (p : K[X]) :
    realize A (AdjoinRoot.mk A.charpoly p) = aeval A p := rfl

lemma realize_root (A : Matrix ι ι K) :
    realize A (AdjoinRoot.root A.charpoly) = A :=
  aeval_X A

theorem realize_injective (h : A.charpoly.Separable) :
    Function.Injective (realize A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [realize_mk,annihilator h,AdjoinRoot.mk_eq_zero]
  exact id

theorem realize_commute {x : AdjoinRoot A.charpoly} :
    A * realize A x = realize A x * A := by
  conv => lhs; arg 1; rw [← realize_root A]
  conv => rhs; arg 2; rw [← realize_root A]
  rw [← map_mul,← map_mul,mul_comm]

theorem realize_range (h : A.charpoly.Separable) :
    (realize A).range = Subalgebra.centralizer K {A} := by
  ext x
  rw [Subalgebra.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff,forall_eq]
  constructor
  · rintro ⟨a,rfl⟩
    exact realize_commute
  intro hx
  obtain ⟨p,hp⟩ := centralizer h hx
  exact ⟨AdjoinRoot.mk _ p,hp⟩

def regularEquiv (h : A.charpoly.Separable) :
    AdjoinRoot A.charpoly ≃ₐ[K] ↥(Subalgebra.centralizer K {A}) :=
  AlgEquiv.ofBijective ((realize A).codRestrict _ (by
    intro x
    rw [← realize_range h]
    exact ⟨x,rfl⟩)) (by
      refine ⟨fun x y he ↦ realize_injective h (congrArg Subtype.val he),?_⟩
      intro x
      have hx : x.val ∈ (realize A).range := by rw [realize_range h];exact x.prop
      obtain ⟨a,ha⟩ := hx
      exact ⟨a,Subtype.ext ha⟩)

#print axioms regularEquiv
end BUFM.Jacquet.Transpose.Regular
end
