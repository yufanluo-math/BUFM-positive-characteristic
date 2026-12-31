import OriginEigenbasis
import ProjectedRegularity

/-! # Rank-one criteria along the full orbit of the projector -/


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

namespace AbovePrime
open SinglePlace.Hodge.TateFixed Inertial
open Crystalline.Rational OverUnramified
open IsLocalRing
variable {ℓ : ℕ} [hl : Fact ℓ.Prime]
  (e : AlgebraicClosure k →+* A ℓ)

open Matrix
universe u₁ u₂
variable {I : Type u₁} [Fintype I] [DecidableEq I] {W : Type u₂} [Fintype W] [DecidableEq W]
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  (a : Γ ≃ₜ* Aut (fibre U)) (p : Path U (initial k m))
  (ρ : Γ →* Matrix W W ℚ_[ℓ])

open Label

theorem product_minors {E : Type v} [Field E] {J : Type w} {n : I → ℕ}
    {B : Matrix I W E} (h : minors n B) (A : Matrix W J E) : minors n (B*A) := by
  intro i j hij k l
  simp only [Matrix.mul_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [mul_mul_mul_comm,h i j hij,mul_mul_mul_comm]

theorem scalar_minors {E : Type v} [Field E] {F : Type w} [Field F] {n : I → ℕ}
    {B : Matrix I W E} (h : minors n B) (j : E →+* F) : minors n (B.map j) := by
  intro i r hir k l
  simp only [Matrix.map_apply,← map_mul,h i r hir k l]

end AbovePrime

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

namespace AbovePrime
open SinglePlace.Hodge.TateFixed Inertial
open Crystalline.Rational OverUnramified
open IsLocalRing
variable {ℓ : ℕ} [hl : Fact ℓ.Prime]
  (e : AlgebraicClosure k →+* A ℓ)

open Matrix
universe u₁ u₂
variable {I : Type u₁} [Fintype I] [DecidableEq I] {W : Type u₂} [Fintype W] [DecidableEq W]
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  (a : Γ ≃ₜ* Aut (fibre U)) (p : Path U (initial k m))
  (ρ : Γ →* Matrix W W ℚ_[ℓ])

open Label
namespace Spectrum
variable {a p ρ} {z : Primes.Frobenius k} (T : Spectrum a p ρ I z)
  {E J : Type u} [Field E] [Fintype J] [LinearOrder J] (j : ℚ_[ℓ] →+* E)
  (q : Path U ht) (s : GK H →* GL J E)

def ranks (P : Matrix W W ℚ_[ℓ]) : Prop :=
  ∀ g : Γ, ∃ Q : Matrix W W ℚ_[ℓ], Q * ρ g = ρ g * P ∧
    minors T.weight (T.Y * Q * T.X)

theorem before {P Q : Matrix W W ℚ_[ℓ]} {g : Γ}
    (he : Q * ρ g = ρ g * P) (hm : minors T.weight (T.Y * Q * T.X))
    (B : Matrix W J E) (hb : j.mapMatrix P * B = B) :
    minors T.weight (j.mapMatrix (T.representation g) * (T.Y.map j * B)) := by
  have hc : T.representation g * T.Y = T.Y * ρ g := by
    change T.Y * ρ g * T.X * T.Y = _
    rw [Matrix.mul_assoc,T.XY,Matrix.mul_one]
  have h₁ : (T.Y * Q * T.X) * (T.representation g * T.Y) = (T.Y * ρ g) * P := by
    rw [hc,← Matrix.mul_assoc,Matrix.mul_assoc (T.Y*Q),T.XY,Matrix.mul_one]
    rw [Matrix.mul_assoc,he,Matrix.mul_assoc]
  have h₂ : j.mapMatrix (T.representation g) * T.Y.map j = (T.Y * ρ g).map j := by
    rw [← hc,Matrix.map_mul]
    rfl
  have ht' := product_minors (scalar_minors hm j) ((T.representation g * T.Y).map j * B)
  rw [← Matrix.mul_assoc,← Matrix.map_mul,h₁,
    Matrix.map_mul,Matrix.mul_assoc,← RingHom.mapMatrix_apply,hb] at ht'
  rw [← Matrix.mul_assoc,h₂]
  exact ht'

end Spectrum

end AbovePrime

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

namespace AbovePrime
open SinglePlace.Hodge.TateFixed Inertial
open Crystalline.Rational OverUnramified
open IsLocalRing
variable {ℓ : ℕ} [hl : Fact ℓ.Prime]
  (e : AlgebraicClosure k →+* A ℓ)

open Matrix
universe u₁ u₂
variable {I : Type u₁} [Fintype I] [DecidableEq I] {W : Type u₂} [Fintype W] [DecidableEq W]
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  (a : Γ ≃ₜ* Aut (fibre U)) (p : Path U (initial k m))
  (ρ : Γ →* Matrix W W ℚ_[ℓ])

open Label
namespace Spectrum
variable {a p ρ} {z : Primes.Frobenius k} (T : Spectrum a p ρ I z)
  {E J : Type u} [Field E] [Fintype J] [LinearOrder J] (j : ℚ_[ℓ] →+* E)
  (q : Path U ht) (s : GK H →* GL J E)

def in_image (P : Matrix W W ℚ_[ℓ]) : Prop :=
  ∃ B : Matrix W J E, Function.Injective B.mulVec ∧ j.mapMatrix P * B = B ∧
    ∀ g, B * (s g).val = j.mapMatrix (ρ (Paths.via a q g)) * B

theorem carries_projected (P : Matrix W W ℚ_[ℓ]) (hr : T.ranks P)
    (h : in_image (a:=a) (ρ:=ρ) j q s P) :
    Label.cut_system s a q T.representation j T.weight := by
  obtain ⟨B,hb,hp,hB⟩ := h
  refine ⟨T.Y.map j * B,?_,?_,fun g ↦ ?_⟩
  · intro x y he
    rw [← mulVec_mulVec,← mulVec_mulVec] at he
    have hh := congrArg (T.X.map j).mulVec he
    rw [mulVec_mulVec _ (T.X.map j) (T.Y.map j),mulVec_mulVec _ (T.X.map j) (T.Y.map j),← Matrix.map_mul,T.XY,
      Matrix.map_one _ (map_zero _) (map_one _),one_mulVec,one_mulVec] at hh
    exact hb hh
  · intro g
    obtain ⟨Q,hQ,hm⟩ := hr g
    exact before T j hQ hm B hp
  · have h₁ : j.mapMatrix (T.representation (Paths.via a q g)) * T.Y.map j =
        T.Y.map j * j.mapMatrix (ρ (Paths.via a q g)) := by
      change (T.Y * ρ (Paths.via a q g) * T.X).map j * _ = _ * (ρ (Paths.via a q g)).map j
      rw [← Matrix.map_mul,Matrix.mul_assoc,T.XY,Matrix.mul_one,Matrix.map_mul]
    rw [Matrix.mul_assoc,hB,← Matrix.mul_assoc,← h₁,Matrix.mul_assoc]

end Spectrum

end AbovePrime

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end




#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.AbovePrime.Spectrum.before

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.AbovePrime.Spectrum.carries_projected

