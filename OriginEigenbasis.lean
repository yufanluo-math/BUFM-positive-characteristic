import LabelledTriangularity
import CoreBatch00269
import CoreBatch10414
import CoreBatch10448

/-! # Realizing a prescribed local embedding and its diagonal character data -/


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

def localize (j : H →+* A ℓ) : OK H →+* Inertial.O ℓ :=
  (j.comp (OK H).val.toRingHom).codRestrict _ fun x ↦
    (show IsIntegral ℤ_[ℓ] (j x.val) from
      (show IsIntegral ℤ (j x.val) from
        IsIntegral.map j.toIntAlgHom (show IsIntegral ℤ x.val from x.property)).tower_top)

def root : RootIdeal k :=
  (maximalIdeal (Inertial.O ℓ)).comap (localize e)

def baseMap := e.comp (algebraMap k (AlgebraicClosure k))

def place : Place k := by
  let P := (maximalIdeal (Inertial.O ℓ)).comap (localize (baseMap e))
  refine ⟨P,Ideal.comap_isPrime _ _,?_⟩
  have h : (ℓ : OK k) ∈ P := by
    change localize (baseMap e) (ℓ:OK k) ∈ maximalIdeal _
    rw [map_natCast]
    exact Inertial.p_mem _
  intro hz
  rw [hz,Ideal.mem_bot] at h
  exact (show (ℓ:OK k) ≠ 0 by exact_mod_cast hl.out.ne_zero) h

theorem above : Above (root e) (place e) := by
  refine ⟨Ideal.comap_isPrime _ _,fun x ↦ ?_⟩
  constructor
  · intro hx
    have h : IsIntegral ℤ (algebraMap k (AlgebraicClosure k) x.val) :=
      (show IsIntegral ℤ x.val from x.property).algebraMap
    exact ⟨⟨_,h⟩,hx,rfl⟩
  · rintro ⟨b,hb,he⟩
    have h : localize (baseMap e) x = localize e b := Subtype.ext (congrArg e he.symm)
    change localize (baseMap e) x ∈ maximalIdeal _
    rw [h]
    exact hb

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

theorem under_place : Primes.below (place e) = ℓ := by
  let P := (place e).val
  letI : P.IsPrime := (place e).property.1
  have h : (ℓ : (OK k) ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P)]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change localize (baseMap e) (ℓ:OK k) ∈ maximalIdeal _
    rw [map_natCast]
    exact Inertial.p_mem _
  letI := (CharP.charP_iff_prime_eq_zero hl.out).mpr h
  exact ringChar.eq ((OK k) ⧸ P) ℓ

def witness : Primes.Frobenius k :=
  ⟨place e,root e,_,(IntegralLevels.frobenius (place e) (root e) (above e)).choose_spec⟩

theorem inside (g : localGroup e) : atEmbedding e g ∈ decomp (root e) := by
  intro x
  have h : localize e (applyInt (atEmbedding e g) x) = onIntegral g.val (localize e x) :=
    Subtype.ext (embedding_apply e g x.val).symm
  change localize e (applyInt (atEmbedding e g) x) ∈ maximalIdeal _ ↔
    localize e x ∈ maximalIdeal _
  rw [h,mem_maximalIdeal,mem_nonunits_iff,mem_maximalIdeal,mem_nonunits_iff]
  exact not_congr (isUnit_map_iff _ _)

theorem inert (g : localGroup e) (hg : Inertia g.val) :
    atEmbedding e g ∈ inertia (root e) := by
  intro x
  obtain ⟨y,hy,he⟩ := hg (localize e x)
  let z := applyInt (atEmbedding e g) x - x
  refine ⟨z,?_,rfl⟩
  have h : localize e z = y := by
    apply Subtype.ext
    change e (actOn (atEmbedding e g) x.val - x.val) = y.val
    rw [he,map_sub,← embedding_apply]
    rfl
  change localize e z ∈ maximalIdeal _
  rwa [h]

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

structure Spectrum (I : Type u₁) [Fintype I] [DecidableEq I] (z : Primes.Frobenius k) where
  X : Matrix W I ℚ_[ℓ]
  Y : Matrix I W ℚ_[ℓ]
  XY : X * Y = 1
  YX : Y * X = 1
  weight : I → ℕ
  factors : ∀ (g : decomp z.w) (i : I), ∃ c : ℚ_[ℓ], c ≠ 0 ∧
    (g.val ∈ Primes.inertia z.w → c = (↑(epsilon k ℓ g.val).val : ℚ_[ℓ]) ^ weight i) ∧
    ∀ j, (ρ (Paths.via a p g.val) * X) j i * c = X j i

namespace Spectrum
variable {a p ρ} {z : Primes.Frobenius k} (T : Spectrum a p ρ I z)

def representation : Γ →* Matrix I I ℚ_[ℓ] where
  toFun g := T.Y * ρ g * T.X
  map_one' := by rw [map_one,Matrix.mul_one,T.YX]
  map_mul' g h := by
    rw [map_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T.X,T.XY,Matrix.one_mul]

theorem entry (g : decomp z.w) (i : I) :
    ∃ c : ℚ_[ℓ], c ≠ 0 ∧
      (g.val ∈ Primes.inertia z.w → c = (↑(epsilon k ℓ g.val).val : ℚ_[ℓ]) ^ T.weight i) ∧
      ∀ j, T.representation (Paths.via a p g.val) j i * c = (1 : Matrix I I ℚ_[ℓ]) j i := by
  obtain ⟨c,hc,h₁,h₂⟩ := T.factors g i
  refine ⟨c,hc,h₁,fun j ↦ ?_⟩
  change (T.Y * ρ (Paths.via a p g.val) * T.X) j i * c = _
  rw [Matrix.mul_assoc,Matrix.mul_apply,Finset.sum_mul,← T.YX,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc,h₂ k]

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

namespace Spectrum
variable {a p ρ} (T : Spectrum a p ρ I (witness e))

theorem diagonal_at : diagonal e a p T.representation := by
  intro g i j h
  obtain ⟨c,hc,_,ht⟩ := T.entry ⟨atEmbedding e g,inside e g⟩ j
  exact (mul_eq_zero.mp ((ht i).trans (Matrix.one_apply_ne h))).resolve_right hc

theorem at_inertia :
    inertial_law (e:=e) (a:=a) (p:=p) (ρ:=T.representation) (n:=T.weight) := by
  intro g h i
  obtain ⟨c,_,hc,ht⟩ := T.entry ⟨atEmbedding e g,inside e g⟩ i
  have he : c = (↑(χ g.val).val : ℚ_[ℓ])^T.weight i := by
    rw [character_embedding e g]
    exact hc (inert e g h)
  rw [← he,mul_comm]
  exact (ht i).trans (Matrix.one_apply_eq i)

variable {e}
theorem continuous (hρ : ∀ i j, Continuous fun g ↦ ρ g i j) (i j : I) :
    Continuous fun g ↦ T.representation g i j := by
  change Continuous fun g ↦ (T.Y * ρ g * T.X) i j
  simp only [Matrix.mul_apply]
  apply continuous_finset_sum
  intro k _
  exact Continuous.mul (continuous_finset_sum _ fun l _ ↦ continuous_const.mul (hρ l _))
    continuous_const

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

namespace Spectrum
variable {a p ρ} {z : Primes.Frobenius k} (T : Spectrum a p ρ I z)
  {E J : Type u} [Field E] [Fintype J] [LinearOrder J] (j : ℚ_[ℓ] →+* E)
  (q : Path U ht) (s : GK H →* GL J E)

theorem carries (h : Label.subsystem s a q ρ j) :
    Label.subsystem s a q T.representation j := by
  obtain ⟨B,hb,hB⟩ := h
  refine ⟨T.Y.map j * B,?_,fun g ↦ ?_⟩
  · intro x y he
    rw [← mulVec_mulVec,← mulVec_mulVec] at he
    have hh := congrArg (T.X.map j).mulVec he
    rw [mulVec_mulVec _ (T.X.map j) (T.Y.map j),mulVec_mulVec _ (T.X.map j) (T.Y.map j),← Matrix.map_mul,T.XY,
      Matrix.map_one _ (map_zero _) (map_one _),one_mulVec,one_mulVec] at hh
    exact hb hh
  · have h₁ : j.mapMatrix (T.representation (Paths.via a q g)) * T.Y.map j =
        T.Y.map j * j.mapMatrix (ρ (Paths.via a q g)) := by
      change (T.Y * ρ (Paths.via a q g) * T.X).map j * _ = _ * (ρ (Paths.via a q g)).map j
      rw [← Matrix.map_mul,Matrix.mul_assoc,T.XY,Matrix.mul_one,Matrix.map_mul]
    rw [Matrix.mul_assoc,hB,← Matrix.mul_assoc,← h₁,Matrix.mul_assoc]

end Spectrum

end AbovePrime

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end





#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.AbovePrime.inside

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.AbovePrime.inert

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.AbovePrime.Spectrum.at_inertia

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.AbovePrime.Spectrum.carries

