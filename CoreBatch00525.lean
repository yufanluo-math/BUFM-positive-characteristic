import CoreBatch00122
import CoreBatch00117
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Positive.FlagCoset


-- Positive.ProductsOverAClosedFieldAndIdempotentsOverACompleteRing
section








/-! # Splitting the closed fibre and lifting each idempotent -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open Polynomial IsLocalRing BUFM.Patch.CompleteAlgebra
open scoped TensorProduct
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 390000
theorem split_closed_field (k C : Type u) [Field k] [IsAlgClosed k]
    [CommRing C] [Algebra k C] [Algebra.Etale k C] :
    ∃ (I : Type u) (_ : Fintype I), Nonempty (C ≃ₐ[k] (I → k)) := by
  obtain ⟨I,hI,D,hD,aD,e,h⟩ := (Algebra.Etale.iff_exists_algEquiv_prod k C).mp inferInstance
  letI := Fintype.ofFinite I
  refine ⟨I,inferInstance,⟨e.trans (AlgEquiv.piCongrRight fun i ↦ ?_)⟩⟩
  haveI := (h i).1
  refine (AlgEquiv.ofBijective (Algebra.ofId k (D i)) ?_).symm
  exact IsAlgClosed.ringHom_bijective_of_isIntegral (algebraMap k (D i))
    (Algebra.IsIntegral.isIntegral (R:=k) (A:=D i))

variable {R B : Type u} [CommRing R] [CommRing B]

open Polynomial in
theorem lift_projector (J : Ideal B) [IsAdicComplete J B]
    (e : B ⧸ J) (h : e*e = e) : ∃ y : B, y*y = y ∧ Ideal.Quotient.mk J y = e := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective e
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact ⟨x,hB.elim _ _,rfl⟩
  let f : B[X] := X^2 - X
  have hm : f.Monic := monic_X_pow_sub (by rw [degree_X]; norm_num)
  have h0 : f.eval x ∈ J := by
    rw [show f = _ from rfl,eval_sub,eval_pow,eval_X,pow_two,← Ideal.Quotient.eq,map_mul,h]
  have hd : IsUnit ((Ideal.Quotient.mk J) (eval x (derivative f))) := by
    rw [show f = _ from rfl,derivative_sub,derivative_X_pow,derivative_X]
    simp only [Nat.cast_ofNat,eval_sub,eval_mul,eval_C,eval_pow,eval_X,
      eval_one,map_sub,map_mul,map_pow,map_one,map_ofNat]
    norm_num
    refine isUnit_iff_exists_inv.mpr ⟨2 * Ideal.Quotient.mk J x - 1,?_⟩
    rw [show (Ideal.Quotient.mk J) (2:B) = 2 by
      rw [one_add_one_eq_two.symm,map_add,map_one,one_add_one_eq_two]]
    linear_combination 4 * h
  obtain ⟨y,hy,hx⟩ := HenselianRing.is_henselian (I:=J) f hm x h0 hd
  change f.eval y = 0 at hy
  rw [show f = _ from rfl,eval_sub,eval_pow,eval_X,pow_two,sub_eq_zero] at hy
  rw [← Ideal.Quotient.eq] at hx
  exact ⟨y,hy,hx⟩
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting

end
end


-- Positive.CompletenessAlongTheClosedFibreOfAFiniteAlgebra
section


/-! # Completeness at the extended maximal ideal and reduction by tensor product -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open Polynomial IsLocalRing BUFM.Patch.CompleteAlgebra
open scoped TensorProduct
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 390000
variable {R B : Type u} [CommRing R] [CommRing B]
variable [IsLocalRing R] [Algebra R B]
theorem mapped_ideal_le [Module.Finite R B] :
    (maximalIdeal R).map (algebraMap R B) ≤ (⊥ : Ideal B).jacobson := by
  refine le_sInf fun J hJ ↦ Ideal.map_le_iff_le_comap.mpr ?_
  haveI : J.IsMaximal := hJ.2
  exact (IsLocalRing.eq_maximalIdeal
    (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R:=R) J)).ge

theorem complete_fibre [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [Module.Finite R B] : IsAdicComplete ((maximalIdeal R).map (algebraMap R B)) B := by
  haveI := IsNoetherianRing.of_finite R B
  haveI := IsHausdorff.of_le_jacobson _ B (mapped_ideal_le (R:=R) (B:=B))
  haveI := extend_prec (S:=B) (I:=maximalIdeal R)
  exact IsAdicComplete.mk

def specialEquiv (R B : Type u) [CommRing R] [CommRing B] [IsLocalRing R] [Algebra R B] :
    B ⧸ (maximalIdeal R).map (algebraMap R B) ≃+* (ResidueField R ⊗[R] B) :=
  (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (maximalIdeal R)).toRingEquiv.trans
    (Algebra.TensorProduct.comm R B (ResidueField R)).toRingEquiv

theorem special_value (x : B) :
    specialEquiv R B (Ideal.Quotient.mk _ x) = (1 : ResidueField R) ⊗ₜ[R] x := by
  change Algebra.TensorProduct.comm R B (ResidueField R)
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (maximalIdeal R)
      (Ideal.Quotient.mk _ x)) = _
  rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk]
  rfl
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting

end
end


-- Positive.IdempotentsInTheTensorProductWithTheResidueField
section


/-! # Lifting an idempotent of a closed fibre and detecting zero -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open Polynomial IsLocalRing BUFM.Patch.CompleteAlgebra
open scoped TensorProduct
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 390000
variable {R B : Type u} [CommRing R] [CommRing B]
variable [IsLocalRing R] [Algebra R B]
variable [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [Module.Finite R B]
theorem lift_special (e : ResidueField R ⊗[R] B) (h : e*e = e) :
    ∃ x : B, x*x = x ∧ (1 : ResidueField R) ⊗ₜ[R] x = e := by
  let J := (maximalIdeal R).map (algebraMap R B)
  haveI := complete_fibre (R:=R) (B:=B)
  let f := specialEquiv R B
  obtain ⟨x,hx,hx'⟩ := lift_projector J (f.symm e) (by rw [← map_mul,h])
  refine ⟨x,hx,?_⟩
  rw [← special_value,hx']
  exact f.apply_symm_apply _

omit [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] in
theorem zero_projector (e : B) (he : e*e = e) (h : (1 : ResidueField R) ⊗ₜ[R] e = 0) :
    e = 0 := by
  have hm : e ∈ (maximalIdeal R).map (algebraMap R B) := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    apply (specialEquiv R B).injective
    rw [special_value,map_zero,h]
  obtain ⟨z,hz⟩ := Ideal.mem_jacobson_iff.mp (mapped_ideal_le hm) (-1)
  rw [Ideal.mem_bot,sub_eq_zero] at hz
  have h' := congrArg (· * e) hz
  change (z * -1 * e + z) * e = 1 * e at h'
  rw [add_mul,mul_assoc _ e e,he,mul_neg_one,neg_mul,neg_add_cancel,one_mul] at h'
  exact h'.symm
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting

end
end


-- Positive.LiftingAllThePrimitiveProjectorsOfAClosedFibre
section


/-! # Lifting a basis of orthogonal idempotents through the closed fibre -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open Polynomial IsLocalRing BUFM.Patch.CompleteAlgebra
open scoped TensorProduct
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 390000
variable {R B : Type u} [CommRing R] [CommRing B]
variable [IsLocalRing R] [Algebra R B]
variable [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [Module.Finite R B]
theorem split_basis [Module.Flat R B] {I : Type u} [Fintype I]
    (e : (ResidueField R ⊗[R] B) ≃ₐ[ResidueField R] (I → ResidueField R)) :
    ∃ b : Basis I R B, (∀ i, b i * b i = b i) ∧ ∀ i j, i ≠ j → b i * b j = 0 := by
  classical
  let a := (Pi.basisFun (ResidueField R) I).map e.symm.toLinearEquiv
  have ha (i : I) : e (a i) = Pi.single i 1 := by simp [a]
  have hid (i : I) : a i * a i = a i := by
    apply e.injective
    rw [map_mul,ha]
    funext j
    by_cases h : j = i <;> simp [Pi.single_apply,h]
  choose x hx he using fun i ↦ lift_special (a i) (hid i)
  have hl : LinearIndependent R x := by
    apply Module.IsLocalRing.linearIndependent_of_flat
    rw [show (⇑((TensorProduct.mk R (ResidueField R) B) 1) ∘ x) = ⇑a by
          funext i; exact he i]
    exact a.linearIndependent
  have hu := span_eq_top_of_tmul_eq_basis x a he
  refine ⟨Basis.mk hl hu.ge,?_,?_⟩
  · simpa only [Basis.coe_mk] using hx
  · intro i j hij
    simp only [Basis.coe_mk]
    apply zero_projector (R:=R)
    · rw [mul_mul_mul_comm,hx,hx]
    · apply e.injective
      rw [← one_mul (1 : ResidueField R),← Algebra.TensorProduct.tmul_mul_tmul,
        he,he,map_mul,map_zero,ha,ha]
      funext l
      by_cases h : l = i
      · subst l
        simp [Pi.single_apply,hij]
      · simp [Pi.single_apply,h]
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting

end
end


-- Positive.TheProductAlgebraOfAnOrthogonalBasis
section


/-! # An orthogonal idempotent basis presents a product algebra -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open Polynomial IsLocalRing BUFM.Patch.CompleteAlgebra
open scoped TensorProduct
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 390000
variable {R B : Type u} [CommRing R] [CommRing B]
variable [Algebra R B]
def algebraOfBasis {I : Type u} [Fintype I] (b : Basis I R B)
    (h : ∀ i, b i * b i = b i) (hg : ∀ i j, i ≠ j → b i * b j = 0) :
    (I → R) ≃ₐ[R] B := by
  classical
  have hmul (x y : I → R) :
      b.equivFun.symm (x * y) = b.equivFun.symm x * b.equivFun.symm y := by
    rw [Basis.equivFun_symm_apply, Basis.equivFun_symm_apply,
      Basis.equivFun_symm_apply,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum,Finset.sum_eq_single i]
    · rw [Pi.mul_apply,smul_mul_assoc,mul_smul_comm,h,mul_smul]
    · intro j _ hji
      rw [smul_mul_assoc,mul_smul_comm,hg i j (Ne.symm hji),smul_zero,smul_zero]
    · simp
  refine AlgEquiv.ofLinearEquiv b.equivFun.symm ?_ hmul
  obtain ⟨x,hx⟩ := b.equivFun.symm.surjective 1
  have hs := hmul 1 x
  rw [one_mul,hx,mul_one] at hs
  exact hs.symm
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting

end
end


-- Positive.BaseChangeOfAFiniteEtaleCoverOfACompleteStrictLocalRing
section


/-! # A finite étale cover of a complete strictly local scheme splits after every base change -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open Polynomial IsLocalRing BUFM.Patch.CompleteAlgebra
open scoped TensorProduct
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 390000
variable {R B : Type u} [CommRing R] [CommRing B]
variable [IsLocalRing R] [Algebra R B]
variable [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [Module.Finite R B]
theorem split_strictly_local [IsAlgClosed (ResidueField R)] [Module.Flat R B]
    [Algebra.Etale R B] :
    ∃ (I : Type u) (_ : Fintype I), Nonempty (B ≃ₐ[R] (I → R)) := by
  obtain ⟨I,hI,⟨e⟩⟩ := split_closed_field (ResidueField R) (ResidueField R ⊗[R] B)
  obtain ⟨b,h,hg⟩ := split_basis (R:=R) (B:=B) e
  exact ⟨I,hI,⟨(algebraOfBasis b h hg).symm⟩⟩

theorem split_any_base [IsAlgClosed (ResidueField R)] [Module.Flat R B]
    [Algebra.Etale R B] (T : Type u) [CommRing T] [Algebra R T] :
    ∃ (I : Type u) (_ : Fintype I), Nonempty ((T ⊗[R] B) ≃ₐ[T] (I → T)) := by
  classical
  obtain ⟨I,hI,⟨e⟩⟩ := split_strictly_local (R:=R) (B:=B)
  let f := Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T) e
  let g := Algebra.TensorProduct.piRight R T T (fun _ : I ↦ R)
  let h := AlgEquiv.piCongrRight fun _ : I ↦ Algebra.TensorProduct.rid R T T
  exact ⟨I,hI,⟨(f.trans g).trans h⟩⟩
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting

end
end


-- Positive.MapsOutOfAProductToADomain
section





/-! # Every map from a finite product to a domain selects a factor -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Split
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 320000
variable {R S D A : Type u} [CommRing R] [CommRing S] [CommRing D] [CommRing A]
    {I : Type u} [Fintype I]
theorem at_factor [IsDomain D] (f : (I → S) →+* D) :
    ∃ i, ∀ x, f x = f (fun _ ↦ x i) := by
  classical
  have he : ∃ i, f (Pi.single i 1) ≠ 0 := by
    by_contra! h
    have hs := congrArg f (Finset.univ_sum_single (1 : I → S))
    simp only [map_sum,Pi.one_apply,h,Finset.sum_const_zero,map_one] at hs
    exact zero_ne_one hs
  obtain ⟨i,hi⟩ := he
  refine ⟨i,fun x ↦ mul_right_cancel₀ hi ?_⟩
  rw [← map_mul,← map_mul]
  congr 1
  funext j
  by_cases h : j = i <;> simp [Pi.single_apply,h]
end BUFM.PositiveBG.LinePaths.Split

end
end


-- Positive.LiftingAndSeparatingThePointsOfASplitCover
section


/-! # Lifting and distinguishing branches on a split cover -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Split
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 320000
variable {R S D A : Type u} [CommRing R] [CommRing S] [CommRing D] [CommRing A]
    {I : Type u}
variable [Algebra R S] [Algebra R A] [Algebra R D]
def branch (e : S ⊗[R] A ≃ₐ[S] (I → S)) (i : I) : A →ₐ[R] S :=
  (Pi.evalAlgHom R (fun _ : I ↦ S) i).comp
    ((e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight)

theorem branch_at (e : S ⊗[R] A ≃ₐ[S] (I → S)) (i : I) (x : A) :
    branch e i x = e (1 ⊗ₜ[R] x) i := rfl

theorem at_scalar (e : S ⊗[R] A ≃ₐ[S] (I → S)) (x : S) :
    e (x ⊗ₜ[R] (1:A)) = fun _ ↦ x :=
  e.commutes x

theorem at_tensor (e : S ⊗[R] A ≃ₐ[S] (I → S)) (s : S) (a : A) (i : I) :
    e (s ⊗ₜ[R] a) i = s * branch e i a := by
  rw [show s ⊗ₜ[R] a = (s ⊗ₜ[R] (1:A)) * (1 ⊗ₜ[R] a) by
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul],map_mul,at_scalar]
  rfl

section
variable [Fintype I]
theorem lift_index [IsDomain D] (e : S ⊗[R] A ≃ₐ[S] (I → S))
    (f : S →ₐ[R] D) (x : A →ₐ[R] D) : ∃ i, x = f.comp (branch e i) := by
  let y := Algebra.TensorProduct.lift f x (fun _ _ ↦ Commute.all _ _)
  let z := y.toRingHom.comp e.symm.toRingEquiv.toRingHom
  obtain ⟨i,hi⟩ := at_factor z
  refine ⟨i,AlgHom.ext fun a ↦ ?_⟩
  have ht := hi (e (1 ⊗ₜ[R] a))
  change y (e.symm (e (1 ⊗ₜ[R] a))) = y (e.symm fun _ ↦ branch e i a) at ht
  rw [← at_scalar e (branch e i a), e.symm_apply_apply,e.symm_apply_apply] at ht
  simpa only [y,Algebra.TensorProduct.lift_tmul,map_one,one_mul,mul_one,AlgHom.comp_apply]
    using ht
end

theorem index_unique [Nontrivial D] (e : S ⊗[R] A ≃ₐ[S] (I → S))
    (f : S →ₐ[R] D) {i j : I} (h : f.comp (branch e i) = f.comp (branch e j)) :
    i = j := by
  have hx (x : S ⊗[R] A) : f (e x i) = f (e x j) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s a =>
      rw [at_tensor,at_tensor,map_mul,map_mul]
      exact congrArg (f s * ·) (DFunLike.congr_fun h a)
    | add x y hx hy =>
      rw [map_add, Pi.add_apply, Pi.add_apply, map_add, map_add,hx,hy]
  by_contra hne
  have hn := hx (e.symm (Pi.single i 1))
  rw [e.apply_symm_apply] at hn
  simp [Pi.single_apply,Ne.symm hne] at hn
end BUFM.PositiveBG.LinePaths.Split

end
end


-- Positive.AlgebraicPathsForCoversTrivialOverTwoDomains
section


/-! # Natural comparison of the points of two split base changes -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Split
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 320000
variable {R S D A : Type u} [CommRing R] [CommRing S] [CommRing D] [CommRing A]
variable [Algebra R S] [Algebra R A] [Algebra R D]
theorem compare [IsDomain S] [IsDomain D]
    (h : ∃ (I : Type u) (_ : Fintype I), Nonempty (S ⊗[R] A ≃ₐ[S] (I → S)))
    (f : S →ₐ[R] D) :
    Function.Bijective (fun x : A →ₐ[R] S ↦ f.comp x) := by
  obtain ⟨I,hi,⟨e⟩⟩ := h
  constructor
  · intro x y hxy
    obtain ⟨i,rfl⟩ := lift_index e (AlgHom.id R S) x
    obtain ⟨j,rfl⟩ := lift_index e (AlgHom.id R S) y
    have he : i = j := index_unique e f hxy
    rw [he]
  · intro x
    obtain ⟨i,he⟩ := lift_index e f x
    exact ⟨branch e i, he.symm⟩

def trivialOver (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] : Prop :=
  ∃ (I : Type u) (_ : Fintype I), Nonempty (S ⊗[R] A ≃ₐ[S] (I → S))

def points [IsDomain S] [IsDomain D] (h : trivialOver R S A) (f : S →ₐ[R] D) :
    (A →ₐ[R] S) ≃ (A →ₐ[R] D) := Equiv.ofBijective _ (compare h f)

theorem backward [IsDomain S] [IsDomain D] {B : Type u} [CommRing B] [Algebra R B]
    (h : trivialOver R S A) (g : trivialOver R S B) (f : S →ₐ[R] D)
    (u : B →ₐ[R] A) (x : A →ₐ[R] D) :
    (points g f).symm (x.comp u) = ((points h f).symm x).comp u := by
  apply (points g f).injective
  rw [Equiv.apply_symm_apply]
  change x.comp u = ((points h f) ((points h f).symm x)).comp u
  rw [Equiv.apply_symm_apply]

variable {Ω k : Type u} [CommRing Ω] [CommRing k] [Algebra R Ω] [Algebra R k]
    [IsDomain Ω] [IsDomain k] [IsDomain S] [IsDomain D]
def through_disc (j : S →ₐ[R] D) (i : Ω →ₐ[R] D) (p : S →ₐ[R] k)
    (h : trivialOver R Ω A) (g : trivialOver R S A) :
    (A →ₐ[R] Ω) ≃ (A →ₐ[R] k) :=
  ((points h i).trans (points g j).symm).trans (points g p)

theorem natural {B : Type u} [CommRing B] [Algebra R B]
    (j : S →ₐ[R] D) (i : Ω →ₐ[R] D) (p : S →ₐ[R] k)
    (h : trivialOver R Ω A) (g : trivialOver R S A)
    (h' : trivialOver R Ω B) (g' : trivialOver R S B)
    (u : B →ₐ[R] A) (x : A →ₐ[R] Ω) :
    through_disc j i p h' g' (x.comp u) = (through_disc j i p h g x).comp u := by
  exact congrArg (fun z ↦ p.comp z) (backward g g' j u (i.comp x))
end BUFM.PositiveBG.LinePaths.Split

end
end


-- Positive.ACommonFieldForTheDiscAndTheGeometricGenericPoint
section


/-! # A common overfield for the disc and the geometric generic point -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Split
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 320000
theorem common_field {R S Ω : Type u} [CommRing R] [CommRing S] [IsDomain S]
    [Field Ω] [Algebra R Ω] [Algebra.IsAlgebraic R Ω] [FaithfulSMul R Ω]
    [Algebra R S] (h : Function.Injective (algebraMap R S)) :
    ∃ (D : Type u) (_ : Field D) (_ : Algebra R D),
      Nonempty (S →ₐ[R] D) ∧ Nonempty (Ω →ₐ[R] D) := by
  let D := AlgebraicClosure (FractionRing S)
  let j := (algebraMap (FractionRing S) D).comp (algebraMap S (FractionRing S))
  have hj : Function.Injective j :=
    (algebraMap (FractionRing S) D).injective.comp (IsFractionRing.injective S _)
  letI aRD := (j.comp (algebraMap R S)).toAlgebra
  letI : SMul R D := aRD.toSMul
  haveI : FaithfulSMul R D := (faithfulSMul_iff_algebraMap_injective R D).mpr (hj.comp h)
  exact ⟨D,inferInstance,inferInstance,⟨{ j with commutes' := fun _ ↦ rfl }⟩,⟨IsAlgClosed.lift⟩⟩
end BUFM.PositiveBG.LinePaths.Split

end
end


-- Positive.SuccessiveDivisionAtARationalPointOfACurve
section





/-! # Successive division at a rational point of a smooth curve -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch
open scoped PowerSeries Classical
open PowerSeries IsLocalRing IsDiscreteValuationRing
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 410000
variable {k A : Type u} [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
structure RationalPoint (k A : Type u) [Field k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] where
  c : k →+* A
  full : Function.Surjective ((residue A).comp c)
  t : A
  regular : Irreducible t

namespace RationalPoint
variable (P : RationalPoint k A)

def value : A →+* k :=
  (RingEquiv.ofBijective ((residue A).comp P.c)
    ⟨((residue A).comp P.c).injective,P.full⟩).symm.toRingHom.comp (residue A)

theorem value_c (r : k) : P.value (P.c r) = r :=
  (RingEquiv.ofBijective ((residue A).comp P.c)
    ⟨((residue A).comp P.c).injective,P.full⟩).symm_apply_apply r

theorem residue_value (x : A) : residue A (P.c (P.value x)) = residue A x :=
  (RingEquiv.ofBijective ((residue A).comp P.c)
    ⟨((residue A).comp P.c).injective,P.full⟩).apply_symm_apply (residue A x)

theorem divides (x : A) : P.t ∣ x - P.c (P.value x) := by
  rw [← Ideal.mem_span_singleton,← P.regular.maximalIdeal_eq,← residue_eq_zero_iff,
    map_sub,residue_value,sub_self]

def tail (x : A) := (P.divides x).choose

theorem tail_spec (x : A) : x - P.c (P.value x) = P.t * P.tail x :=
  (P.divides x).choose_spec

theorem step (x : A) : x = P.c (P.value x) + P.t * P.tail x := by
  rw [← tail_spec,add_sub_cancel]

end RationalPoint
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch

end
end


-- Positive.ExpansionCoefficientsInAnArbitraryUniformizer
section


/-! # Expansion coefficients in an arbitrary uniformizer -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch
open scoped PowerSeries Classical
open PowerSeries IsLocalRing IsDiscreteValuationRing
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 410000
variable {k A : Type u} [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
namespace RationalPoint
variable (P : RationalPoint k A)
theorem tail_add (x y : A) : P.tail (x+y) = P.tail x + P.tail y := by
  apply mul_left_cancel₀ P.regular.ne_zero
  rw [mul_add,← tail_spec,← tail_spec,← tail_spec,map_add,map_add,add_sub_add_comm]

theorem tail_mul (x y : A) :
    P.tail (x*y) = P.tail x * y + P.c (P.value x) * P.tail y := by
  apply mul_left_cancel₀ P.regular.ne_zero
  rw [mul_add,← mul_assoc,mul_left_comm P.t (P.c _),← tail_spec,← tail_spec,← tail_spec,
    map_mul,map_mul,sub_mul,mul_sub,sub_add_sub_cancel]

theorem tail_c (r : k) : P.tail (P.c r) = 0 := by
  apply mul_left_cancel₀ P.regular.ne_zero
  rw [← tail_spec,value_c,mul_zero,sub_self]

theorem value_zero_iff (a : A) : P.value a = 0 ↔ a ∈ maximalIdeal A := by
  rw [← residue_eq_zero_iff,← P.residue_value a]
  exact (map_eq_zero_iff _ ((residue A).comp P.c).injective).symm

theorem tail_t : P.tail P.t = 1 := by
  have ht : P.value P.t = 0 := by
    rw [P.value_zero_iff,P.regular.maximalIdeal_eq,Ideal.mem_span_singleton]
  apply mul_left_cancel₀ P.regular.ne_zero
  rw [← tail_spec,ht,map_zero,sub_zero,mul_one]

def digit : ℕ → A → k
  | 0, x => P.value x
  | n+1, x => digit n (P.tail x)

def seriesAt (x : A) : k⟦X⟧ := PowerSeries.mk fun n ↦ P.digit n x

theorem seriesAt_const (x : A) : constantCoeff k (P.seriesAt x) = P.value x := by
  rw [← coeff_zero_eq_constantCoeff,seriesAt,coeff_mk,digit]

theorem seriesAt_succ (x : A) (n : ℕ) :
    coeff k (n+1) (P.seriesAt x) = coeff k n (P.seriesAt (P.tail x)) := by
  rw [seriesAt,seriesAt,coeff_mk,coeff_mk,digit]

theorem seriesAt_add (x y : A) :
    P.seriesAt (x+y) = P.seriesAt x + P.seriesAt y := by
  ext n
  rw [map_add]
  induction n generalizing x y with
  | zero => rw [coeff_zero_eq_constantCoeff,seriesAt_const,seriesAt_const,seriesAt_const,map_add]
  | succ n ih => rw [seriesAt_succ,seriesAt_succ,seriesAt_succ,tail_add,ih]

theorem seriesAt_zero : P.seriesAt 0 = 0 := by
  have h := P.seriesAt_add 0 0
  rw [zero_add] at h
  exact add_left_cancel ((add_zero _).trans h).symm

theorem seriesAt_c (r : k) : P.seriesAt (P.c r) = C k r := by
  ext n
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff,seriesAt_const,value_c,constantCoeff_C]
  | succ n => rw [seriesAt_succ,tail_c,seriesAt_zero,map_zero,coeff_C,if_neg (Nat.succ_ne_zero _)]
end RationalPoint

end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch

end
end


-- Positive.TheInjectiveTaylorHomomorphismOfACurveAtAPoint
section


/-! # The injective Taylor homomorphism of a curve at a point -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch
open scoped PowerSeries Classical
open PowerSeries IsLocalRing IsDiscreteValuationRing
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 410000
variable {k A : Type u} [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
namespace RationalPoint
variable (P : RationalPoint k A)
theorem expansion_step (x : A) :
    P.seriesAt x = P.seriesAt (P.tail x) * X + C k (P.value x) := by
  have ht : (PowerSeries.mk fun i ↦ coeff k (i+1) (P.seriesAt x)) =
      P.seriesAt (P.tail x) := by
    ext n
    rw [coeff_mk,seriesAt_succ]
  exact (eq_shift_mul_X_add_const _).trans (by rw [ht,seriesAt_const])

theorem expansion_product (x y : A) :
    P.seriesAt x * P.seriesAt y =
      (P.seriesAt (P.tail x) * P.seriesAt y +
        P.seriesAt (P.c (P.value x)) * P.seriesAt (P.tail y)) * X +
        C k (P.value (x*y)) := by
  rw [seriesAt_c,map_mul,map_mul,add_mul,add_assoc,
    mul_assoc (C k _),← mul_add,← P.expansion_step y,
    mul_right_comm,← add_mul,← P.expansion_step x]

theorem seriesAt_mul (x y : A) :
    P.seriesAt (x*y) = P.seriesAt x * P.seriesAt y := by
  ext n
  induction n generalizing x y with
  | zero => rw [coeff_zero_eq_constantCoeff,map_mul,seriesAt_const,seriesAt_const,seriesAt_const,map_mul]
  | succ n ih =>
    rw [seriesAt_succ,tail_mul,seriesAt_add,map_add,ih (P.tail x) y,ih (P.c (P.value x)) (P.tail y),P.expansion_product x y,map_add,
      coeff_C,if_neg (Nat.succ_ne_zero _),add_zero]
    rw [← pow_one (X : k⟦X⟧),coeff_mul_X_pow,map_add]

def taylor : A →+* k⟦X⟧ where
  toFun := P.seriesAt
  map_one' := by simpa using P.seriesAt_c 1
  map_zero' := P.seriesAt_zero
  map_add' := P.seriesAt_add
  map_mul' := P.seriesAt_mul

theorem taylor_c (r : k) : P.taylor (P.c r) = C k r := P.seriesAt_c r

theorem taylor_t : P.taylor P.t = X := by
  have hz : P.value P.t = 0 := by
    rw [P.value_zero_iff,P.regular.maximalIdeal_eq,Ideal.mem_span_singleton]
  change P.seriesAt P.t = X
  rw [P.expansion_step,P.tail_t,hz,show P.seriesAt 1 = 1 from P.taylor.map_one,
    map_zero,add_zero,one_mul]

theorem taylor_injective : Function.Injective P.taylor := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hn
  obtain ⟨n,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn P.regular
  rw [map_mul,map_pow,P.taylor_t] at hx
  exact (mul_ne_zero (u.isUnit.map P.taylor).ne_zero (pow_ne_zero _ X_ne_zero)) hx

theorem moved (s : A ≃+* A) : ∃ u : Aˣ, s P.t = u.val * P.t := by
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.associated_of_irreducible A P.regular
    (P.regular.map s)
  exact ⟨u,hu.symm.trans (mul_comm _ _)⟩
end RationalPoint

end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch

end
end


-- Positive.TheStabilizerOfASubspaceContainsTheAlgebraicClosure
section


/-! # Invariance of any subspace under Zariski closure -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 1800000

variable {G : Type w} [Group G] {r : G →* GL ι k}
    {Q : Type v} [CommGroup Q] {χ : G →* Q}

theorem linear_equation_on_hull (a : A ∈ hull H) (Y : Matrix ι ι k)
    (v : ι → k) (h : ∀ x ∈ H, Y *ᵥ (x.val *ᵥ v) = 0) :
    Y *ᵥ (A.val *ᵥ v) = 0 := by
  open MvPolynomial in
    let T : Matrix ι ι (Pol ι k) := C.mapMatrix Y * genericMatrix false
    let w : ι → Pol ι k := C ∘ v
    have he (x : GL ι k) (i : ι) :
        plug x ((T *ᵥ w) i) = (Y *ᵥ (x.val *ᵥ v)) i := by
      have e₀ : (plug x).mapMatrix (C.mapMatrix Y) = Y := by
        ext i j
        exact MvPolynomial.aeval_C (coords x) _
      have e₁ : plug x ∘ w = v := funext fun j ↦ MvPolynomial.aeval_C (coords x) _
      rw [RingHom.map_mulVec]
      change ((plug x).mapMatrix T *ᵥ (plug x ∘ w)) i = _
      rw [e₁,show (plug x).mapMatrix T = _ from map_mul (plug x).mapMatrix _ _,
        e₀,eval_direct,mulVec_mulVec]
    funext i
    rw [← he]
    exact (show Satisfies H A from a) _ (fun x hx ↦ (he x i).trans (congrFun (h x hx) i))

end BUFM.SingleBlock

end

noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 1800000

variable {G : Type w} [Group G] {r : G →* GL ι k}
    {Q : Type v} [CommGroup Q] {χ : G →* Q}

theorem Invariant.on_hull (h : Invariant H W) : Invariant (hull H) W := by
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
  let Z := W.subtype.comp l - LinearMap.id
  have he (v : ι → k) : v ∈ W ↔ LinearMap.toMatrix' Z *ᵥ v = 0 := by
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
    change v ∈ W ↔ (l v).val - v = 0
    rw [sub_eq_zero]
    exact ⟨fun hv ↦ congrArg Subtype.val (LinearMap.congr_fun hl ⟨v,hv⟩),
      fun e ↦ e ▸ (l v).property⟩
  intro A hA v hv
  apply (he _).mpr
  exact linear_equation_on_hull hA _ v fun x hx ↦ (he _).mp (h x hx v hv)

end BUFM.SingleBlock

end
end


-- Positive.TheClosureOfAFiniteIndexSubgroupHasFiniteIndex
section


/-! # The finite translates of the closure cover the algebraic group -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 1800000

variable {G : Type w} [Group G] {r : G →* GL ι k}
    {Q : Type v} [CommGroup Q] {χ : G →* Q}

theorem finite_union_of_cosets {δ : Type v} [Fintype δ]
    (d : δ → GL ι k) (c : ∀ x ∈ H, ∃ i, (d i)⁻¹ * x ∈ S)
    (a : A ∈ hull H) : ∃ i, (d i)⁻¹ * A ∈ hull S := by
  classical
  by_contra! neg
  have h (i : δ) : ∃ p ∈ equations S, plug ((d i)⁻¹ * A) p ≠ 0 := by
    by_contra! h₀
    exact neg i h₀
  choose p hp hn using h
  choose q hq using fun i ↦ ((morph_const ((d i)⁻¹)).mul morph_id).pull (p i)
  have h₀ : (∏ i, q i) ∈ equations H := by
    intro x hx
    obtain ⟨i,hi⟩ := c x hx
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((hq i x).trans (hp i _ hi))
  have e := (show Satisfies H A from a) _ h₀
  rw [map_prod] at e
  exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ (hq i A).trans_ne (hn i)) e

end BUFM.SingleBlock

end

noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 1800000

variable {G : Type w} [Group G] {r : G →* GL ι k}
    {Q : Type v} [CommGroup Q] {χ : G →* Q}

theorem finite_index_in_closure (r : G →* GL ι k) (V : Subgroup G) [V.FiniteIndex] :
    (hull (V.map r)).relindex (hull r.range) ≠ 0 := by
  classical
  letI : Fintype (G ⧸ V) := Subgroup.fintypeQuotientOfFiniteIndex
  let d : (G ⧸ V) → hull r.range :=
    fun i ↦ ⟨r i.out,le_hull _ ⟨_,rfl⟩⟩
  have h : ∀ x ∈ r.range, ∃ i : G ⧸ V, (d i).val⁻¹ * x ∈ V.map r := by
    rintro _ ⟨x,rfl⟩
    refine ⟨↑x,((↑x : G ⧸ V).out)⁻¹ * x,?_,?_⟩
    · exact QuotientGroup.eq.mp (Quotient.out_eq _)
    · rw [map_mul,map_inv]
  let T := (hull (V.map r)).subgroupOf (hull r.range)
  have hsur : Function.Surjective (fun i : G ⧸ V ↦ (↑(d i) : hull r.range ⧸ T)) := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨i,hi⟩ := finite_union_of_cosets (fun i ↦ (d i).val) h x.property
    exact ⟨i,QuotientGroup.eq.mpr hi⟩
  haveI := Finite.of_surjective _ hsur
  exact Subgroup.index_ne_zero_of_finite (H:=T)

end BUFM.SingleBlock

end
end


-- Positive.TheIdentityComponentInsideTheClosureOfEveryFiniteIndexSubgroup
section


/-! # The identity component and its commutators -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 1800000

variable {G : Type w} [Group G] {r : G →* GL ι k}
    {Q : Type v} [CommGroup Q] {χ : G →* Q}

theorem restrict_connected (hc : hull H = H) (ht : Connected H)
    (h : H ≤ hull r.range) (V : Subgroup G) [V.FiniteIndex] :
    H ≤ hull (V.map r) := by
  let S := hull (V.map r)
  have he : hull (S ⊓ H) = S ⊓ H := by
    refine le_antisymm (le_inf ?_ ?_) (le_hull _)
    · exact (hull_mono inf_le_left).trans (hull_closed _).le
    · exact (hull_mono inf_le_right).trans hc.le
  have hi : (S ⊓ H).relindex H ≠ 0 := by
    rw [Subgroup.inf_relindex_right]
    exact mt (Subgroup.relindex_eq_zero_of_le_right h) (finite_index_in_closure r V)
  exact (ht _ inf_le_right he hi).trans inf_le_left

/-- The identity component in the form of the largest connected closed subgroup. -/
structure IdentityPart (r : G →* GL ι k) (H : Subgroup (GL ι k)) : Prop where
  inside : H ≤ hull r.range
  closed : hull H = H
  connected : Connected H
  largest : ∀ S ≤ hull r.range, hull S = S → Connected S → S ≤ H

theorem identity_part (r : G →* GL ι k) : ∃ H, IdentityPart r H := by
  obtain ⟨N,_,_,h⟩ := minimal_hull r
  exact ⟨hull (N.map r),hull_mono (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩), hull_closed _, connected_hull h,
    fun _ he hc ht ↦ restrict_connected hc ht he N⟩

end BUFM.SingleBlock

end

noncomputable section
namespace BUFM.SingleBlock
open Matrix Module
universe u v w
variable {k : Type u} [Field k] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A M P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
set_option maxHeartbeats 1800000

variable {G : Type w} [Group G] {r : G →* GL ι k}
    {Q : Type v} [CommGroup Q] {χ : G →* Q}

theorem IdentityPart.normalized (h : IdentityPart r H) : r.range ≤ H.normalizer := by
  obtain ⟨N,hn,_,hp⟩ := minimal_hull r
  have he : H = hull (N.map r) := by
    refine le_antisymm (restrict_connected h.closed h.connected h.inside N) ?_
    refine h.largest _ (hull_mono ?_) (hull_closed _) (connected_hull hp)
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  rw [he]
  exact (SingleBlock.normalized _ _).trans hull_normalizer

theorem IdentityPart.derived (h : IdentityPart r H)
    (χ : G →* Q) (V : Subgroup G) [V.FiniteIndex] :
    ⁅H,H⁆ ≤ hull ((V ⊓ χ.ker).map r) := by
  have e := restrict_connected h.closed h.connected h.inside V
  exact (Subgroup.commutator_mono e e).trans (abelian_hull χ r V)

end BUFM.SingleBlock

end
end
