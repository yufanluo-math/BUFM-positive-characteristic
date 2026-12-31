import LabelledTriangularity
import CoreBatch10877
import CoreBatch10822

/-! # Uniform regularity at every embedding of every sufficiently close auxiliary specialization -/


set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

namespace Label
open Matrix Module
open SinglePlace.Hodge SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open SinglePlace.Hodge.TensorLabel
open BUFM.Motion.Raise
universe u₁
variable {ℓ : ℕ} [Fact ℓ.Prime] {E J : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {κ : ℤ_[ℓ] →+* E} (D : Cp.{0} ℓ) (e : E ≃+* A ℓ)
   (he : ∀ z, e (κ z) = TateFixed.base ℓ z)
   (ha : SinglePlace.AlgebraicAt κ)
   [Fintype J] [LinearOrder J] {I : Type u₁} [Fintype I] [DecidableEq I]
   (τ : AlgebraicClosure H →+* E)
   (s : GK H →* GL J E) (d : ℤ)
open BUFM.Periods.Weil.RationalDescent.HodgeProjection
open SinglePlace.Hodge.TensorLabel.Weights

attribute [local instance] completeScalars

theorem at_label
    (hv : Vanishing D) (hf : Leading.Fixed D)
    (h : labelled_triangle (I:=I) D e τ s) :
    FiniteDimensional E (invariantSpace (surface D e he ha) τ s d) ∧
      finrank E (invariantSpace (surface D e he ha) τ s d) ≤ 1 := by
  obtain ⟨n,hn,ht⟩ := h
  let B := surface D e he ha
  apply one_dimensional
  intro x y hy
  have hne : y.val ≠ 0 := fun h ↦ hy (Subtype.ext h)
  have hy₀ := projected_ne B τ y.property hne
  obtain ⟨S,hx⟩ := projected_line B τ x.property
  obtain ⟨T,hy'⟩ := projected_line B τ y.property
  obtain ⟨c,hc⟩ := slot D e he ha τ s d hv hf hn ht hx hy' hy₀
  refine ⟨c,Subtype.ext (sub_eq_zero.mp ?_)⟩
  change x.val - c • y.val = 0
  by_contra hnz
  apply projected_ne B τ ((invariantSpace B τ s d).sub_mem x.property
    ((invariantSpace B τ s d).smul_mem c y.property)) hnz
  let P := project (coordinate B τ) (ι:=J)
  change P (reverse (x.val - c • y.val)) = 0
  have hk : P (reverse (c • y.val)) = B.i c • P (reverse y.val) :=
    projected_smul (coordinate B τ) c y.val
  have hr : reverse (x.val - c • y.val) = reverse x.val - reverse (c • y.val) :=
    map_sub (TensorProduct.comm _ _ _) _ _
  change P (reverse x.val) = B.i c • P (reverse y.val) at hc
  rw [hr,map_sub,hk,hc,sub_self]

end Label

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

namespace Label
open Matrix Module
open SinglePlace.Hodge SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open SinglePlace.Hodge.TensorLabel
open BUFM.Motion.Raise
universe u₁
variable {ℓ : ℕ} [Fact ℓ.Prime] {E J : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {κ : ℤ_[ℓ] →+* E} (D : Cp.{0} ℓ) (e : E ≃+* A ℓ)
   (he : ∀ z, e (κ z) = TateFixed.base ℓ z)
   (ha : SinglePlace.AlgebraicAt κ)
   [Fintype J] [LinearOrder J] {I : Type u₁} [Fintype I] [DecidableEq I]
   (τ : AlgebraicClosure H →+* E)
   (s : GK H →* GL J E) (d : ℤ)

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (a : Γ ≃ₜ* Aut (fibre U)) (q : Path U ht)
    (ρ : Γ →* Matrix I I ℚ_[ℓ]) (j : ℚ_[ℓ] →+* E)


variable [CompactSpace Γ] (p : Path U (initial k m))
  (R : (k →+* A ℓ) → Γ →* Matrix I I ℚ_[ℓ])
  (w : (k →+* A ℓ) → I → ℕ)

theorem coefficient_field (hj : ∀ z, j (algebraMap ℤ_[ℓ] ℚ_[ℓ] z) = κ z)
    (ha : SinglePlace.AlgebraicAt κ) :
    ∃ e : E ≃+* A ℓ, ∀ z, e (κ z) = TateFixed.base ℓ z := by
  letI := κ.toAlgebra
  letI := j.toAlgebra
  letI : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E :=
    IsScalarTower.of_algebraMap_eq fun z ↦ (hj _).symm
  haveI : Algebra.IsAlgebraic ℤ_[ℓ] E := ha
  haveI : Algebra.IsAlgebraic ℚ_[ℓ] E :=
    Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ])
  haveI : IsAlgClosure ℚ_[ℓ] E := ⟨inferInstance,inferInstance⟩
  let δ := IsAlgClosure.equiv ℚ_[ℓ] E (A ℓ)
  refine ⟨δ.toRingEquiv,fun z ↦ ?_⟩
  rw [← hj]
  exact δ.commutes _

theorem regular_specialization (hj : ∀ z, j (algebraMap ℤ_[ℓ] ℚ_[ℓ] z) = κ z)
    (ha : SinglePlace.AlgebraicAt κ) (hv : Vanishing D)
    (hc : ∀ i, diagonal (viewpoint i) a p (R i))
    (hi : ∀ i, inertial_law (e:=viewpoint i) (a:=a) (p:=p) (ρ:=R i) (n:=w i))
    (hn : ∀ i, Function.Injective (w i))
    (hs : ∀ i, ∃ N, around (viewpoint i) D a p (R i) (w i) N) :
    ∃ N : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra k H]
      {t : H} {ht : t^m ≠ 1}, Close ℓ N t → ∀ q : Path U ht, ∀ s : GK H →* GL J E,
      (∀ i, subsystem s a q (R i) j) → LocalGround.regular κ s := by
  obtain ⟨N,hN⟩ := simultaneous (J:=J) D a j p R w hc hi hn hs
  obtain ⟨e,he⟩ := coefficient_field j hj ha
  have h₀ (z) : e (j (algebraMap ℤ_[ℓ] ℚ_[ℓ] z)) = TateFixed.base ℓ z := by rw [hj,he]
  refine ⟨N,?_⟩
  intro H _ _ _ t ht hh q s h
  apply LocalGround.regular_of_distinct
  refine ⟨surface D e he ha,fun τ d ↦ ?_⟩
  exact at_label D e he ha τ s d hv (fun L _ ↦ FixedField.fixed D L) (hN hh q s h e h₀ τ)

end Label

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.Label.at_label

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.Label.regular_specialization

