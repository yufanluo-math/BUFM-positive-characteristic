import CoreBatch10032
import CoreBatch10033
import CoreBatch10031
import CoreBatch00464
import CoreBatch10021
import BUFM.IntegerSupport
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Polynomial.Content


-- Positive.AReciprocalAtAPoleIsANonzeroParameterInTheMaximalIdeal
section


/-! # The reciprocal of the chosen parameter at a pole -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Unramified
open IsLocalRing
open scoped PowerSeries
variable {K : Type u} [Field K] {v : Place K} {w : RootIdeal K} {t : K}

variable (D : Strict v w)

theorem Strict.pole (h : Small v 1 t) :
    ∃ z ∈ maximalIdeal D.A, D.b z = D.j (algebraMap K (AlgebraicClosure K) t⁻¹) ∧
      D.b z ≠ 0 := by
  obtain ⟨ht,a,b,ha,hb,he⟩ := h
  have hu : IsUnit (D.e b) := by
    rw [← residue_ne_zero_iff_isUnit,Ne,residue_eq_zero_iff,D.center]
    exact hb
  let z : D.A := D.e a * ↑(hu.unit⁻¹)
  have hh : z * D.e b = D.e a := by
    change D.e a * ↑(hu.unit⁻¹) * ↑hu.unit = _
    rw [mul_assoc,Units.inv_mul,mul_one]
  refine ⟨z,Ideal.mul_mem_right _ _ ((D.center a).mpr ha),?_⟩
  have hn := (hu.map D.b).ne_zero
  have hz : D.b z = D.j (algebraMap K (AlgebraicClosure K) t⁻¹) := by
    apply mul_right_cancel₀ hn
    rw [← map_mul,hh,D.agrees,D.agrees,← map_mul,← map_mul]
    have H : t⁻¹ * b.val = a.val := by
      rw [one_mul] at he
      rw [he,← mul_assoc,inv_mul_cancel₀ ht,one_mul]
    rw [H]
  refine ⟨hz,?_⟩
  rw [hz,_root_.map_ne_zero,_root_.map_ne_zero]
  exact inv_ne_zero ht

end Unramified
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.FixedCoefficientsGiveAnInertiaInvariantPointOfThePuncturedDisc
section


/-! # Extending the evaluation and computing the fixed image -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace SeriesPoint
open scoped PowerSeries
variable {A : Type u} [CommRing A] {I : Ideal A} {a : A}
    {E : Type u} [Field E] {b : A →+* E}

/-- Evaluation on the localized series ring has values in the
fraction field of the chosen copy of the coefficient ring. -/
theorem punctured_eval [IsAdicComplete I A] (ha : a ∈ I) (hne : b a ≠ 0) :
    ∃ f : Punctured A →+* E,
      (∀ x, f (algebraMap A⟦X⟧ (Punctured A) (PowerSeries.C A x)) = b x) ∧
      f (parameter A (Punctured A)) = b a ∧
      ∀ σ : E →+* E, (∀ x, σ (b x) = b x) → ∀ z, σ (f z) = f z := by
  obtain ⟨g,hc,hx⟩ := evaluate ha
  have inv : IsUnit ((b.comp g) PowerSeries.X) := by
    rw [RingHom.comp_apply,hx]
    exact isUnit_iff_ne_zero.mpr hne
  let f : Punctured A →+* E := IsLocalization.Away.lift PowerSeries.X inv
  have he (z : A⟦X⟧) : f (algebraMap A⟦X⟧ (Punctured A) z) = b (g z) :=
    IsLocalization.Away.lift_eq _ _ _
  refine ⟨f,fun x ↦ ?_,?_,fun σ hs ↦ ?_⟩
  · rw [he,hc]
  · exact (he _).trans (congrArg b hx)
  have hd : σ.comp f = f := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : A⟦X⟧))
    apply RingHom.ext
    intro z
    simp only [RingHom.comp_apply,he,hs]
  exact DFunLike.congr_fun hd

end SeriesPoint
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.EvaluationOnThePuncturedDiscAtAnAlgebraicPole
section



/-! # Every element of the specified inertia group lifts over the evaluated disc -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Unramified
open IsLocalRing
open scoped PowerSeries
variable {K : Type u} [Field K] {v : Place K} {w : RootIdeal K} {t : K}

variable (D : Strict v w)

theorem Strict.value (h : Small v 1 t) :
    ∃ u : Punctured D.A →+* D.E,
      (∀ x, u (algebraMap D.A⟦X⟧ (Punctured D.A) (PowerSeries.C D.A x)) = D.b x) ∧
      u (parameter D.A (Punctured D.A)) = D.j (algebraMap K (AlgebraicClosure K) t⁻¹) ∧
      ∀ g : inertia w, ∃ σ : D.E →+* D.E,
        (∀ x, σ (D.j x) = D.j (actOn g.val x)) ∧ ∀ z, σ (u z) = u z := by
  obtain ⟨_,ha,he,hn⟩ := D.pole h
  obtain ⟨f,hc,hz,hf⟩ := SeriesPoint.punctured_eval ha hn
  refine ⟨f,hc,hz.trans he,fun g ↦ ?_⟩
  obtain ⟨σ,hs,hm⟩ := D.lift g
  exact ⟨σ,hs,hf σ hm⟩

end Unramified
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheTwoDescriptionsOfTheGeometricPointAtTheSection
section


/-! # Evaluation on the integral coordinate ring agrees with evaluation on the disc -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace OpenLine
open IsLocalRing
open scoped PowerSeries
variable {A : Type u} [CommRing A] [IsLocalRing A] {m p : ℕ} {R : Type u} [CommRing R]
    {L : Type u} [Field L] {E : Type u} [Field E] [Algebra (Punctured A) E]
    {i : R →+* L} {u₀ : L} {e : R →+* A} {j : L →+* E}
    {V : Type u} [CommRing V] [Algebra (Base R m p) V] {α : V →+* L}

def Constants (e : R →+* A) (i : R →+* L) (j : L →+* E) : Prop :=
  ∀ a, j (i a) = algebraMap (Punctured A) E
    (algebraMap A⟦X⟧ (Punctured A) (PowerSeries.C A (e a)))

structure Over (i : R →+* L) (u₀ : L) (α : V →+* L) (m p : ℕ)
    [Algebra (Base R m p) V] : Prop where
  scalar : ∀ a, α (algebraMap (Base R m p) V (ofPoly m p (C a))) = i a
  parameter_value : α (algebraMap (Base R m p) V (ofPoly m p X)) = u₀

theorem respect (h : ¬ ringChar (ResidueField A) ∣ m*p)
    (h₁ : Constants e i j) (h₂ : Over i u₀ α m p)
    (hz : algebraMap (Punctured A) E (parameter A (Punctured A)) = j u₀⁻¹) :
    (j.comp α).comp (algebraMap (Base R m p) V) =
      (algebraMap (Punctured A) E).comp (mapToDisc e h) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R m p))
  apply Polynomial.ringHom_ext
  · intro a
    change j (α (algebraMap _ _ (ofPoly m p (C a)))) =
      algebraMap _ _ (mapToDisc e h (ofPoly m p (C a)))
    rw [h₂.scalar,disc_C,h₁ a]
  · change j (α (algebraMap _ _ (ofPoly m p X))) =
      algebraMap _ _ (mapToDisc e h (ofPoly m p X))
    have h₃ := congrArg (algebraMap (Punctured A) E) (disc_inverse e h)
    rw [map_mul,map_one,hz,map_inv₀] at h₃
    rw [h₂.parameter_value,← inv_eq_of_mul_eq_one_right h₃,inv_inv]

end OpenLine
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheActionOnAnAlgebraicSectionSurvivesTheExtensionOfTheTargetField
section



/-! # The completed section and the action of inertia -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting

namespace OpenLine
open IsLocalRing
open scoped PowerSeries
variable {A : Type u} [CommRing A] [IsLocalRing A] {m p : ℕ} {R : Type u} [CommRing R]
    {L : Type u} [Field L] {E : Type u} [Field E] [Algebra (Punctured A) E]
    {i : R →+* L} {u₀ : L} {e : R →+* A} {j : L →+* E}
    {V : Type u} [CommRing V] [Algebra (Base R m p) V] {α : V →+* L}

open Pullback
variable [Algebra (Base R m p) (Punctured A)]
    [Algebra (Base R m p) E] [IsScalarTower (Base R m p) (Punctured A) E]
    {G : Type u} [Group G] [Finite G] {r : G →* (V →ₐ[Base R m p] V)}

theorem algebraic_point (h : ¬ ringChar (ResidueField A) ∣ m*p)
    (hc : algebraMap (Base R m p) (Punctured A) = mapToDisc e h)
    (h₁ : Constants e i j) (h₂ : Over i u₀ α m p)
    (hz : algebraMap (Punctured A) E (parameter A (Punctured A)) = j u₀⁻¹) :
    ∃ b : V →ₐ[Base R m p] E, ∀ x, b x = j (α x) := by
  have eq := respect h h₁ h₂ hz
  rw [← hc,← IsScalarTower.algebraMap_eq] at eq
  exact ⟨{ j.comp α with commutes' := DFunLike.congr_fun eq },fun _ ↦ rfl⟩

omit [IsLocalRing A] in
theorem algebraic_motion (t : Regular r) (b : V →ₐ[Base R m p] E)
    (hb : ∀ x, b x = j (α x)) (g : G)
    (τ : L → L) (σ : E →ₐ[Punctured A] E)
    (hσ : ∀ x, σ (j x) = j (τ x)) (hτ : ∀ x, τ (α x) = α (r g x)) :
    σ.comp ((coordinates (S:=Punctured A) t b).label 1) =
      (coordinates (S:=Punctured A) t b).label g := by
  apply motion
  intro x
  rw [hb,hσ,hτ,hb]

end OpenLine
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheRegularTorsorOverTheGoodIntegralLineAndItsAlgebraicFibre
section



/-! # One integral regular cover and a marked point of an arithmetic fibre -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace OpenLine
open Pullback Unramified IsLocalRing
open scoped PowerSeries
variable {R G : Type u} [CommRing R] [Group G] {m p : ℕ}
    {K : Type u} [Field K] {v : Place K} {w : RootIdeal K} {t : K}
    {s : GK K →* G} {a : G} {i : R →+* OK K}

/-- A single affine regular cover of the integral open line. -/
structure Torsor (R : Type u) [CommRing R] (m p : ℕ) (G : Type u) [Group G] where
  V : Type u
  [ring : CommRing V]
  [algebra : Algebra (Base R m p) V]
  [finite : Module.Finite (Base R m p) V]
  [flat : Module.Flat (Base R m p) V]
  [etale : Algebra.Etale (Base R m p) V]
  r : G →* (V →ₐ[Base R m p] V)
  regular : Regular r

attribute [instance] Torsor.ring Torsor.algebra Torsor.finite Torsor.flat Torsor.etale

def atConstants (i : R →+* OK K) : R →+* AlgebraicClosure K :=
  (algebraMap K (AlgebraicClosure K)).comp ((OK K).subtype.comp i)

def Torsor.marked (U : Torsor R m p G) (i : R →+* OK K) (t : K)
    (s : GK K →* G) : Prop :=
  ∃ α : U.V →+* AlgebraicClosure K,
    Over (atConstants i) (algebraMap K (AlgebraicClosure K) t) α m p ∧
    ∀ g : GK K, ∀ x, actOn g (α x) = α (U.r (s g) x)

end OpenLine
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.EvaluatingAMorphismAlongASpecifiedGeometricPath
section




/-! # Evaluating a map of arithmetic covers after transport to a section -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K] [NumberField L]
    [Algebra L N] [FiniteDimensional L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {m p : ℕ} {Γ G : Type u} [Group Γ] [TopologicalSpace Γ] [Group G]
    {U : Base L m} {B : CoverOn U} {W : FieldView L H} {Q : FieldView L N} {Z : FieldView H K}
    {t : H} {ht : t ^ m ≠ 1}
namespace Path
variable {C : CoverOn U} (e : Path U ht)

omit [NumberField L] in
theorem map_value (f : B ⟶ C) (x : (fibre U).obj B) (a : C.A) :
    e.atPoint C ((fibre U).map f x) a =
      e.atPoint B x ((show C.A →ₐ[U.R] B.A from f) a) := by
  rw [e.natural]
  rfl

omit [NumberField L] in
theorem on_coordinate (x : (fibre U).obj B) :
    e.atPoint B x (algebraMap U.R B.A (algebraMap L[X] U.R Polynomial.X)) =
      algebraMap H (AlgebraicClosure H) t := by
  exact ((B.coordinate ht) (e.atPoint B x)).prop

theorem on_extension (he : e.Over W) (f : B ⟶ constant U N)
    (x : (fibre U).obj B) (h : (fibre U).map f x = chart U N Q.subfield) (a : N) :
    e.atPoint B x ((show (constant U N).A →ₐ[U.R] B.A from f) ((1:U.R) ⊗ₜ[L] a)) =
      W.e (Q.subfield a) := by
  rw [← e.map_value,h]
  exact he N Q.subfield a

end Path

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.AMarkedGenericPointOfTheIntegralRegularCover
section


/-! # The generic fibre over the prescribed field of constants -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K] [NumberField L]
    [Algebra L N] [FiniteDimensional L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {m p : ℕ} {Γ G : Type u} [Group Γ] [TopologicalSpace Γ] [Group G]
    {U : Base L m} {B : CoverOn U} {W : FieldView L H} {Q : FieldView L N} {Z : FieldView H K}
    {t : H} {ht : t ^ m ≠ 1}
/-- A realization of the restriction of the integral cover to the
characteristic-zero line, viewed over the smaller field. -/
structure Realization (U : Base L m) (T : OpenLine.Torsor (OK N) m p G) where
  B : CoverOn U
  f : T.V →+* B.A
  c : B ⟶ constant U N
  r : G → (B ⟶ B)
  scalar : ∀ a : OK N,
    f (algebraMap (OpenLine.Base (OK N) m p) T.V (OpenLine.ofPoly m p (Polynomial.C a))) =
      (show (constant U N).A →ₐ[U.R] B.A from c) ((1:U.R) ⊗ₜ[L] a.val)
  coordinate : f (algebraMap (OpenLine.Base (OK N) m p) T.V (OpenLine.ofPoly m p Polynomial.X)) =
    algebraMap U.R B.A (algebraMap L[X] U.R Polynomial.X)
  equivariant : ∀ g y, f (T.r g y) = (show B.A →ₐ[U.R] B.A from r g) (f y)

variable {T : OpenLine.Torsor (OK N) m p G}

/-- A single marked geometric generic point, over the fixed embedding of the constants. -/
structure Mark (Q : FieldView L N) (D : Realization U T) where
  x : (fibre U).obj D.B
  over : (fibre U).map D.c x = chart U N Q.subfield

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheAbsoluteIntegersHaveTheGeometricFieldAsFractionField
section





/-! # The integrally closed ring of absolute integers inside the chosen closure -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace GoodFibre
open LinePaths.GeometricLine.Orbits IsLocalRing
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {g : GK K}

theorem absolute_fractions (K : Type u) [Field K] [NumberField K] :
    IsFractionRing (AInt K) (AlgebraicClosure K) := by
  letI := NumberField.isAlgebraic K
  letI := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  letI : Algebra.IsAlgebraic ℤ (AlgebraicClosure K) :=
    ⟨fun x ↦ (IsFractionRing.isAlgebraic_iff ℤ ℚ _).mpr (Algebra.IsAlgebraic.isAlgebraic x)⟩
  exact integralClosure.isFractionRing_of_algebraic
    (fun x h ↦ Int.cast_eq_zero.mp h)

theorem absolute_normal (K : Type u) [Field K] [NumberField K] :
    IsIntegrallyClosed (AInt K) := by
  letI := absolute_fractions K
  rw [isIntegrallyClosed_iff (AlgebraicClosure K)]
  intro x hx
  exact ⟨⟨x,isIntegral_trans (R:=ℤ) x hx⟩,rfl⟩


end GoodFibre
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.InertiaFixesResiduesAfterLocalizingTheAbsoluteIntegers
section


/-! # Inertial congruences persist after localization at the chosen prime -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace GoodFibre
open LinePaths.GeometricLine.Orbits IsLocalRing
variable {K R : Type u} [Field K] [CommRing R] [IsLocalRing R] [Algebra (AInt K) R]
    {w : RootIdeal K} [w.IsPrime] [IsLocalization.AtPrime R w]
    {g : GK K}

theorem congruent (R : Type u) [CommRing R] [IsLocalRing R] [Algebra (AInt K) R]
    [IsLocalization.AtPrime R w] (h : InertiaAt w g) (x : AInt K) :
    residue R (algebraMap (AInt K) R (applyInt g x)) =
      residue R (algebraMap (AInt K) R x) := by
  rw [← sub_eq_zero,← map_sub,← map_sub,residue_eq_zero_iff,
    IsLocalization.AtPrime.to_map_mem_maximal_iff R w]
  exact Ideal.Quotient.eq.mp (inert_eq.mp h x)

variable [Algebra R (AlgebraicClosure K)] [IsScalarTower (AInt K) R (AlgebraicClosure K)]
    [IsFractionRing R (AlgebraicClosure K)]

theorem same_residue (h : InertiaAt w g) (x y : R)
    (he : actOn g (algebraMap R (AlgebraicClosure K) x) = algebraMap R (AlgebraicClosure K) y) :
    residue R x = residue R y := by
  obtain ⟨⟨a,s⟩,ha⟩ := IsLocalization.surj w.primeCompl x
  have hy : y * algebraMap (AInt K) R (applyInt g s.val) =
      algebraMap (AInt K) R (applyInt g a) := by
    apply IsFractionRing.injective R (AlgebraicClosure K)
    rw [map_mul,← he,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    change _ * actOn g (algebraMap (AInt K) _ s.val) = actOn g (algebraMap (AInt K) _ a)
    rw [← map_mul,IsScalarTower.algebraMap_apply (AInt K) R,← map_mul,ha,
      ← IsScalarTower.algebraMap_apply]
  have hs : residue R (algebraMap (AInt K) R s.val) ≠ 0 := by
    rw [Ne,residue_eq_zero_iff,IsLocalization.AtPrime.to_map_mem_maximal_iff R w]
    exact s.property
  apply mul_right_cancel₀ hs
  rw [← map_mul,ha,← congruent R h s.val,← map_mul,hy,congruent R h a]


end GoodFibre
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.SeparationOfFiniteEtalePointsByASingleGeometricReduction
section


/-! # Coincidence on the closed fibre forces coincidence over the fraction field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace GoodFibre
open LinePaths.GeometricLine.Orbits IsLocalRing
variable {R B V E : Type u} [CommRing B] [CommRing V] [Algebra B V] [Algebra.Etale B V]
    [Field E] [Algebra B E] [CommRing R] [IsLocalRing R] [Algebra R E] [IsFractionRing R E]
    {x y : V →ₐ[B] E}

theorem separate (R : Type u) [CommRing R] [IsLocalRing R] [Algebra R E] [IsFractionRing R E]
    (hx : ∀ c, ∃ a : R, algebraMap R E a = x c)
    (hxy : ∀ c, ∃ a b : R, algebraMap R E a = x c ∧ algebraMap R E b = y c ∧
      residue R a = residue R b) : x = y := by
  have hr : ∀ d : V ⊗[B] V, ∃ a b : R, algebraMap R E a = atPair x x d ∧
      algebraMap R E b = atPair x y d ∧ residue R a = residue R b := by
    intro d
    induction d using TensorProduct.induction_on with
    | zero => exact ⟨0,0,by simp⟩
    | tmul c d =>
      obtain ⟨z,hz⟩ := hx c
      obtain ⟨a,b,ha,hb,he⟩ := hxy d
      exact ⟨z*a,z*b,by simp only [map_mul,hz,ha,hb,he,atPair_tmul,and_self]⟩
    | add c d hc hd =>
      obtain ⟨a,b,ha,hb,he⟩ := hc
      obtain ⟨f,g,hf,hg,hh⟩ := hd
      exact ⟨a+f,b+g,by simp only [map_add,ha,hb,hf,hg,he,hh,and_self]⟩
  by_contra h
  obtain ⟨d,hd⟩ := diagonal (R:=B) (A:=V) (Ω:=E)
  obtain ⟨a,b,ha,hb,he⟩ := hr d
  rw [hd,if_pos rfl] at ha
  rw [hd,if_neg h] at hb
  have h₁ : a = 1 := IsFractionRing.injective R E (ha.trans (map_one _).symm)
  have h₀ : b = 0 := IsFractionRing.injective R E (hb.trans (map_zero _).symm)
  rw [h₁,h₀,map_one,map_zero] at he
  exact one_ne_zero he


end GoodFibre
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.AnEtalePointOverAnIntegralBaseHasTrivialInertia
section



/-! # An integral base point forces inertia to fix every point of a finite étale cover -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace GoodFibre
open LinePaths.GeometricLine.Orbits IsLocalRing
variable {K B V : Type u} [Field K] [CommRing B] [CommRing V] [Algebra B V]
    [Module.Finite B V] [Algebra.Etale B V] {w : RootIdeal K} [w.IsPrime] {g : GK K}

theorem fixed_over (R : Type u) [CommRing R] [IsLocalRing R] [Algebra (AInt K) R]
    [IsLocalization.AtPrime R w] [Algebra R (AlgebraicClosure K)]
    [IsScalarTower (AInt K) R (AlgebraicClosure K)] [IsFractionRing R (AlgebraicClosure K)]
    [IsIntegrallyClosed R] [Algebra B R] [Algebra B (AlgebraicClosure K)]
    [IsScalarTower B R (AlgebraicClosure K)]
    (hg : InertiaAt w g) (x y : V →ₐ[B] AlgebraicClosure K)
    (he : ∀ a, actOn g (x a) = y a) : x = y := by
  have ha : ∀ z : V →ₐ[B] AlgebraicClosure K, ∀ a, ∃ r : R, algebraMap R _ r = z a := by
    intro z a
    exact IsIntegrallyClosed.isIntegral_iff.mp
      (((Algebra.IsIntegral.isIntegral (R:=B) a).map z).tower_top (A:=R))
  apply GoodFibre.separate R (ha x)
  intro a
  obtain ⟨r,hr⟩ := ha x a
  obtain ⟨s,hs⟩ := ha y a
  exact ⟨r,s,hr,hs,same_residue hg r s (by rw [hr,hs,he])⟩


end GoodFibre
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.FromASectionOnTheAlgebraicFibreToTheCompletedFibre
section


/-! # The completed section of the pullback with its inertia action -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace OpenLine
open Pullback Unramified IsLocalRing
open scoped PowerSeries
variable {R G : Type u} [CommRing R] [Group G] {m p : ℕ}
    {K : Type u} [Field K] {v : Place K} {w : RootIdeal K} {t : K}
    {s : GK K →* G} {a : G} {i : R →+* OK K}

variable [Finite G]

theorem Torsor.sectionPoint (U : Torsor R m p G) (D : Strict v w)
    [Algebra (Base R m p) (Punctured D.A)]
    (hq : ¬ ringChar (ResidueField D.A) ∣ m*p)
    (hi : algebraMap (Base R m p) (Punctured D.A) = mapToDisc (D.e.comp i) hq)
    (h : Small v 1 t) (hm : U.marked i t s) :
    ∃ _u : Algebra (Punctured D.A) D.E,
      Nonempty (AtSection (parameter D.A (Punctured D.A))
        (deck (Punctured D.A) U.r) t (s.comp (inertia w).subtype) D.j) := by
  obtain ⟨α,ha,hmv⟩ := hm
  obtain ⟨u,hc,hz,he⟩ := D.value h
  letI : Algebra (Punctured D.A) D.E := u.toAlgebra
  letI : Algebra (Base R m p) D.E :=
    (u.comp (algebraMap (Base R m p) (Punctured D.A))).toAlgebra
  letI : IsScalarTower (Base R m p) (Punctured D.A) D.E :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have heq : Constants (D.e.comp i) (atConstants i) D.j := by
    intro x
    exact (D.agrees (i x)).symm.trans (hc _).symm
  have hu : algebraMap (Punctured D.A) D.E (parameter D.A (Punctured D.A)) =
      D.j ((algebraMap K (AlgebraicClosure K) t)⁻¹) := by rw [← map_inv₀]; exact hz
  obtain ⟨b,hb⟩ := algebraic_point hq hi heq ha hu
  refine ⟨u.toAlgebra,?_⟩
  refine ⟨⟨coordinates U.regular b,?_,?_⟩⟩
  · rw [map_inv₀]
    exact hu
  intro g
  obtain ⟨σ,hσ,hs⟩ := he g
  let τ : D.E →ₐ[Punctured D.A] D.E := {σ with commutes' := hs}
  exact ⟨τ,hσ,algebraic_motion U.regular b hb (s g.val) (actOn g.val) τ hσ (hmv g.val)⟩

end OpenLine
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.ExtensionOfTheLaurentSeriesFieldAtTheGeometricPuncture
section


/-! # Extending the constants in the Laurent series field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Branch
open scoped PowerSeries
variable {C₀ C₁ : Type u} [Field C₀] [Field C₁] {d : ℕ}

abbrev Laurent (C₀ : Type u) [Field C₀] := FractionRing C₀⟦X⟧

def z (C₀ : Type u) [Field C₀] : Laurent C₀ :=
  algebraMap C₀⟦X⟧ (Laurent C₀) PowerSeries.X

def scalar (C₀ : Type u) [Field C₀] : C₀ →+* Laurent C₀ :=
  (algebraMap C₀⟦X⟧ (Laurent C₀)).comp (PowerSeries.C C₀)

theorem z_ne (C₀ : Type u) [Field C₀] : z C₀ ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero

theorem equation_irreducible (C₀ : Type u) [Field C₀] (hd : d ≠ 0) :
    Irreducible (equation d (z C₀)) :=
  irreducible_radical (Laurent C₀) PowerSeries.X_irreducible hd

def extend (b : C₀ →+* C₁) : Laurent C₀ →+* Laurent C₁ :=
  IsFractionRing.lift (g:=(algebraMap C₁⟦X⟧ (Laurent C₁)).comp (PowerSeries.map b))
    ((IsFractionRing.injective _ _).comp (PowerSeries.map_injective _ b.injective))

theorem extend_series (b : C₀ →+* C₁) (s : C₀⟦X⟧) :
    extend b (algebraMap _ _ s) = algebraMap C₁⟦X⟧ _ (PowerSeries.map b s) :=
  IsFractionRing.lift_algebraMap _ _

theorem extend_z (b : C₀ →+* C₁) : extend b (z C₀) = z C₁ := by
  rw [z,extend_series,PowerSeries.map_X]
  rfl

theorem extend_scalar (b : C₀ →+* C₁) (x : C₀) :
    extend b (scalar C₀ x) = scalar C₁ (b x) := by
  rw [scalar,RingHom.comp_apply,extend_series,PowerSeries.map_C]
  rfl

end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.ReductionOfAPrimitiveRelationAtTheLaurentParameter
section



/-! # An algebraic relation with nonzero reduction at the parameter -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Branch
open scoped PowerSeries
variable {C E : Type u} [Field C] [Field E] {b : C →+* E}
theorem primitive_reduces {P : C⟦X⟧[X]} (h : P.IsPrimitive) :
    P.map (PowerSeries.constantCoeff C) ≠ 0 := by
  intro e
  apply (PowerSeries.X_irreducible (R:=C)).not_isUnit
  apply h
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [PowerSeries.X_dvd_iff,← Polynomial.coeff_map,e,coeff_zero]

theorem primitive_relation (b : C →+* E) {x : E⟦X⟧}
    {P : C⟦X⟧[X]} (hn : P ≠ 0) (hp : P.eval₂ (PowerSeries.map b) x = 0) :
    ∃ Q : C⟦X⟧[X], Q.map (PowerSeries.constantCoeff C) ≠ 0 ∧
      Q.eval₂ (PowerSeries.map b) x = 0 := by
  letI := Classical.arbitrary (NormalizedGCDMonoid C⟦X⟧)
  exact ⟨P.primPart, primitive_reduces P.isPrimitive_primPart,
    Polynomial.eval₂_primPart_eq_zero (PowerSeries.map_injective b b.injective) hn hp⟩


end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.AlgebraicPowerSeriesHaveConstantTermOverTheClosedField
section


/-! # The constant coefficient of a series algebraic over the small coefficient field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Branch
open scoped PowerSeries
variable {C E : Type u} [Field C] [Field E] {b : C →+* E}
theorem root_in_base [IsAlgClosed C] (b : C →+* E) {x : E} {P : C[X]}
    (hn : P ≠ 0) (h : P.eval₂ b x = 0) : ∃ y, b y = x := by
  letI := b.toAlgebra
  have hx : IsAlgebraic C x := ⟨P,hn,h⟩
  let F := IntermediateField.adjoin C ({x} : Set E)
  letI : Algebra.IsAlgebraic C F := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  have h₁ : x ∈ F := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic F] at h₁
  exact h₁

theorem constant_in_base [IsAlgClosed C] (b : C →+* E) {x : E⟦X⟧}
    {P : C⟦X⟧[X]} (hn : P ≠ 0) (hp : P.eval₂ (PowerSeries.map b) x = 0) :
    ∃ y, b y = PowerSeries.constantCoeff E x := by
  obtain ⟨Q,hQ,e⟩ := primitive_relation b hn hp
  apply root_in_base b hQ
  have he : b.comp (PowerSeries.constantCoeff C) =
      (PowerSeries.constantCoeff E).comp (PowerSeries.map b) := by
    ext f
    simp only [RingHom.comp_apply,← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map]
  rw [Polynomial.eval₂_map,he,← Polynomial.hom_eval₂,e,map_zero]


end Branch
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end
