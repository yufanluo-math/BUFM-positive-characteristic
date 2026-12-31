import LabelledRegularity
import GeometricFlags
import CoreBatch10399

/-! # Regular labelled multiplicities and a stable full flag at a common depth -/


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

open SinglePlace SinglePlace.OrdinaryGrading SinglePlace.Potential
variable {V : Curves.Valuation.{u} ℓ} [CharZero V.D] (κ₀ : ℤ_[ℓ] →+* V.D)

theorem narrow {N M : ℕ} (h : Close ℓ N t) (hM : M ≤ N) : Close ℓ M t := by
  intro v hv
  obtain ⟨_,a,b,ha,hb,he⟩ := h v hv
  refine ⟨pow_ne_zero _ (by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero),
    (ℓ : OK H)^(N-M)*a,b,Ideal.mul_mem_left _ _ ha,hb,?_⟩
  rw [he]
  change _ = _ * (OK H).val ((ℓ : OK H)^(N-M)*a)
  rw [map_mul,map_pow,map_natCast,← mul_assoc,← pow_add,Nat.add_sub_of_le hM]
  rfl

theorem coefficient_identity (z : ℤ_[ℓ]) :
    closureScalar κ₀ (algebraMap ℤ_[ℓ] ℚ_[ℓ] z) =
      ((Coefficient.base V).comp ((OrderedFlag.inc V).comp κ₀)) z := by
  unfold closureScalar Crystalline.rationalScalar
  rw [RingHom.comp_apply, IsFractionRing.lift_algebraMap]
  rfl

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

open SinglePlace SinglePlace.OrdinaryGrading SinglePlace.Potential
variable {V : Curves.Valuation.{u} ℓ} [CharZero V.D] (κ₀ : ℤ_[ℓ] →+* V.D)

def ordinary_regular (r : GK H →* GL J V.D) :=
  LocalLines (Coefficient.base V) r ∧
    LocalGround.regular ((Coefficient.base V).comp ((OrderedFlag.inc V).comp κ₀))
      (scalarExtension (Coefficient.base V) r)

theorem uniform_pair (hv : Vanishing D)
    (hc : ∀ i, diagonal (viewpoint i) a p (R i))
    (hi : ∀ i, inertial_law (e:=viewpoint i) (a:=a) (p:=p) (ρ:=R i) (n:=w i))
    (hn : ∀ i, Function.Injective (w i))
    (hs : ∀ i, ∃ N, around (viewpoint i) D a p (R i) (w i) N) :
    ∃ N : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra k H]
      {t : H} {ht : t^m ≠ 1}, Close ℓ N t → ∀ q : Path U ht, ∀ r : GK H →* GL J V.D,
      (∀ i, arithmetic_cut (closureScalar κ₀) (Coefficient.base V) r a q (R i)) →
        ordinary_regular κ₀ r := by
  obtain ⟨N,hN⟩ := local_lines (J:=J) D (closureScalar κ₀) (Coefficient.base V) a p R w hc hs
  obtain ⟨M,hM⟩ := regular_specialization (J:=J) D a (closureScalar κ₀) p R w
    (coefficient_identity κ₀) (SinglePlace.closed_point κ₀) hv hc hi hn hs
  refine ⟨max N M,?_⟩
  intro H _ _ _ t ht hh q r h
  exact ⟨hN (narrow hh (le_max_left _ _)) q r h,
    hM (narrow hh (le_max_right _ _)) q (scalarExtension _ r) h⟩

end Label

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.Label.uniform_pair

