import CoreBatch10454
import CoreBatch10049
import CoreBatch10025
import CoreBatch00756
import CoreBatch10452
import CoreBatch10446
import CoreBatch10453


-- Positive.RestrictionOfIntegralCoversToTheLineOverItsGroundField
section




/-! # Restriction to the generic fibre over the ground field -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace GroundLine
open GoodFibre Polynomial
variable {K H : Type u} [Field K] [Field H] [NumberField K] [NumberField H] [Algebra K H]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base K m} {t : H} {ht : t^m ≠ 1}
    {P : PointedLine K m} {v : Place H} {l : RootIdeal H} {g : GK H}

variable (U : Base K m) (p : ℕ) [NeZero p]

def polynomial : (OK K)[X] →+* U.R :=
  (algebraMap K[X] U.R).comp (Polynomial.mapRingHom (algebraMap (OK K) K))

theorem disc_unit : IsUnit (polynomial U (OpenLine.denominator (OK K) m p)) := by
  have hx : polynomial U X = algebraMap K[X] U.R X := by simp [polynomial]
  rw [OpenLine.denominator,map_mul,map_natCast,map_sub,map_pow,map_one,hx]
  apply IsUnit.mul
  · have hu : IsUnit (↑(m*p : ℕ) : K) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne m) (NeZero.ne p)))
    simpa only [map_natCast] using hu.map (algebraMap K U.R)
  · simpa only [map_sub,map_pow,map_one] using
      IsLocalization.Away.algebraMap_isUnit (S:=U.R) ((X:K[X])^m-1)

def scalar : OpenLine.Base (OK K) m p →+* U.R :=
  IsLocalization.Away.lift _ (disc_unit U p)

theorem on_poly (a : (OK K)[X]) :
    scalar U p (OpenLine.ofPoly m p a) = polynomial U a :=
  IsLocalization.Away.lift_eq _ _ _

end GroundLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheMorphismOfIntegralOpenLinesInducedByAChangeOfConstants
section



/-! # Changing the constant field of the integral open line -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

variable [NumberField N] [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

def changeOK (L N : Type u) [Field L] [Field N] [Algebra L N] : OK L →+* OK N :=
  ((algebraMap L N).comp (OK L).subtype).codRestrict (OK N)
    (fun a ↦ IsIntegral.map (Algebra.ofId L N) (show IsIntegral ℤ a.val from a.prop))

def integralMap (L N : Type u) [Field L] [Field N] [Algebra L N] (m p : ℕ) :
    OpenLine.Base (OK L) m p →+* OpenLine.Base (OK N) m p := by
  let f := (OpenLine.ofPoly (R:=OK N) m p).comp (Polynomial.mapRingHom (changeOK L N))
  have hu : IsUnit (f (OpenLine.denominator (OK L) m p)) := by
    have h : (Polynomial.mapRingHom (changeOK L N)) (OpenLine.denominator (OK L) m p) =
        OpenLine.denominator (OK N) m p := by simp [OpenLine.denominator]
    unfold f
    rw [RingHom.comp_apply,h]
    exact IsLocalization.Away.algebraMap_isUnit _ 
  exact IsLocalization.Away.lift _ hu

omit [NumberField L] [NumberField N] [FiniteDimensional L N] [NeZero m] [Fact p.Prime] in
theorem integralMap_poly (a : (OK L)[X]) :
    integralMap L N m p (OpenLine.ofPoly m p a) =
      OpenLine.ofPoly m p (a.map (changeOK L N)) := by
  unfold integralMap OpenLine.ofPoly
  rw [IsLocalization.Away.lift_eq]
  rfl

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheCommutativeSquareForIntegralAndGenericChangesOfConstants
section



/-! # Compatibility of the two changes of constants -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

variable [NumberField N] [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

theorem same_generic_maps (U : Base L m) (N : Type u) [Field N] [Algebra L N]
    [FiniteDimensional L N] :
    (scalarMap U N p).comp (integralMap L N m p) =
      (algebraMap U.R (GeometricPoint.constant U N).A).comp (GroundLine.scalar U p) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (OpenLine.denominator (OK L) m p))
  apply Polynomial.ringHom_ext
  · intro a
    change scalarMap U N p (integralMap L N m p (OpenLine.ofPoly m p (C a))) =
      algebraMap U.R _ (GroundLine.scalar U p (OpenLine.ofPoly m p (C a)))
    rw [integralMap_poly,Polynomial.map_C,scalar_poly,polynomial_constant,GroundLine.on_poly]
    simp only [GroundLine.polynomial,RingHom.comp_apply,Polynomial.coe_mapRingHom,
      Polynomial.map_C]
    have hc : algebraMap L[X] U.R (Polynomial.C ((algebraMap (OK L) L) a)) =
        algebraMap L U.R a.val := (IsScalarTower.algebraMap_apply L L[X] U.R a.val).symm
    rw [hc]
    change (1:U.R) ⊗ₜ[L] algebraMap L N a.val =
      algebraMap L U.R a.val ⊗ₜ[L] (1:N)
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  change scalarMap U N p (integralMap L N m p (OpenLine.ofPoly m p X)) =
    algebraMap U.R _ (GroundLine.scalar U p (OpenLine.ofPoly m p X))
  rw [integralMap_poly,Polynomial.map_X,scalar_poly,polynomial_variable,GroundLine.on_poly]
  simp [GroundLine.polynomial]

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.UnramifiedPointsOfEveryIntegralCoverAtAGoodSection
section


/-! # Good sections have trivial inertia on arbitrary integral covers -/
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
open GoodPencil OpenLine
open scoped nonZeroDivisors
variable {A K G : Type u} [CommRing A] [Field K] [NumberField K] [Group G] [Finite G]
    {v : Place K} {w : RootIdeal K} {m p : ℕ} {t : K}
    {i : A →+* OK K} {U : Torsor A m p G} {s : GK K →* G} {g : GK K}

theorem equal_of_inertia {V : Type u} [CommRing V] [Algebra (OpenLine.Base A m p) V]
    [Module.Finite (OpenLine.Base A m p) V] [Algebra.Etale (OpenLine.Base A m p) V]
    {α β : V →+* AlgebraicClosure K}
    (hα : Over (atConstants i) (algebraMap K (AlgebraicClosure K) t) α m p)
    (hβ : Over (atConstants i) (algebraMap K (AlgebraicClosure K) t) β m p)
    (r : ReductionAt v t m) (hp : v ∉ atPrime K p)
    (hw : Above w v) (hg : InertiaAt w g) (he : ∀ a, actOn g (α a) = β a) :
    α = β := by
  letI : w.IsPrime := hw.1
  let R := Localization.AtPrime w
  let B := OpenLine.Base A m p
  let E := AlgebraicClosure K
  letI := absolute_fractions K
  letI := absolute_normal K
  letI := isIntegrallyClosed_of_isLocalization R w.primeCompl w.primeCompl_le_nonZeroDivisors
  letI := IsLocalization.localizationAlgebraOfSubmonoidLe R E w.primeCompl
    (nonZeroDivisors (AInt K)) w.primeCompl_le_nonZeroDivisors
  letI := IsLocalization.localization_isScalarTower_of_submonoid_le R E w.primeCompl
    (nonZeroDivisors (AInt K)) w.primeCompl_le_nonZeroDivisors
  letI := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization w.primeCompl R E
  obtain ⟨f,hf⟩ := lift_base R hw r hp hα
  letI := f.toAlgebra
  letI := (α.comp (algebraMap B V)).toAlgebra
  letI : IsScalarTower B R E := IsScalarTower.of_algebraMap_eq' hf
  have hb : β.comp (algebraMap B V) = α.comp (algebraMap B V) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (denominator A m p))
    exact Polynomial.ringHom_ext (fun a ↦ (hβ.scalar a).trans (hα.scalar a).symm)
      (hβ.parameter_value.trans hα.parameter_value.symm)
  let x : V →ₐ[B] E := { α with commutes' := fun _ ↦ rfl }
  let y : V →ₐ[B] E := { β with commutes' := DFunLike.congr_fun hb }
  exact congrArg AlgHom.toRingHom (fixed_over R hg x y he)


end GoodFibre
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.ASectionPointRestrictsToTheOriginalIntegralAlgebra
section



/-! # Reading a point on the generic base change as a point of the integral cover -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace GroundLine
open GoodFibre Polynomial
variable {K H : Type u} [Field K] [Field H] [NumberField K] [NumberField H] [Algebra K H]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base K m} {t : H} {ht : t^m ≠ 1}
    {P : PointedLine K m} {v : Place H} {l : RootIdeal H} {g : GK H}
variable {V : Type u} [CommRing V] [Algebra (OpenLine.Base (OK K) m p) V]
    [Module.Finite (OpenLine.Base (OK K) m p) V] [Module.Flat (OpenLine.Base (OK K) m p) V]
    [Algebra.Etale (OpenLine.Base (OK K) m p) V]

variable (U p V) in
def changeBase : CoverOn U := by
  let B := OpenLine.Base (OK K) m p
  letI := (scalar U p).toAlgebra
  exact ⟨U.R ⊗[B] V⟩

variable (U p V) in
def rightMap : V →+* (changeBase p U V).A := by
  let B := OpenLine.Base (OK K) m p
  letI := (scalar U p).toAlgebra
  exact (Algebra.TensorProduct.includeRight (R:=B) (A:=U.R) (B:=V)).toRingHom

def restrict (x : (changeBase p U V).fibre ht) : V →+* AlgebraicClosure H :=
  letI := (U.evaluate ht).toRingHom.toAlgebra
  x.toRingHom.comp (rightMap p U V)

omit [NumberField H] in
theorem on_base (x : (changeBase p U V).fibre ht) (a : OpenLine.Base (OK K) m p) :
    restrict x (algebraMap (OpenLine.Base (OK K) m p) V a) =
      U.evaluate ht (scalar U p a) := by
  let B := OpenLine.Base (OK K) m p
  letI := (scalar U p).toAlgebra
  letI := (U.evaluate ht).toRingHom.toAlgebra
  have he : rightMap p U V (algebraMap B V a) =
      algebraMap U.R (changeBase p U V).A (scalar U p a) := by
    change (1:U.R) ⊗ₜ[B] (algebraMap B V a) = (algebraMap B U.R a) ⊗ₜ[B] (1:V)
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      TensorProduct.tmul_smul,TensorProduct.smul_tmul']
  exact (congrArg x he).trans (x.commutes _)

end GroundLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheSectionPointOnTheOriginalAlgebraDeterminesTheEntirePoint
section


/-! # A tensor product point is determined by its values on the integral model -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace GroundLine
open GoodFibre Polynomial
variable {K H : Type u} [Field K] [Field H] [NumberField K] [NumberField H] [Algebra K H]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base K m} {t : H} {ht : t^m ≠ 1}
    {P : PointedLine K m} {v : Place H} {l : RootIdeal H} {g : GK H}
variable {V : Type u} [CommRing V] [Algebra (OpenLine.Base (OK K) m p) V]
    [Module.Finite (OpenLine.Base (OK K) m p) V] [Module.Flat (OpenLine.Base (OK K) m p) V]
    [Algebra.Etale (OpenLine.Base (OK K) m p) V]

omit [NumberField H] in
theorem determines (x y : (changeBase p U V).fibre ht) (e : restrict x = restrict y) :
    x = y := by
  let B := OpenLine.Base (OK K) m p
  letI := (scalar U p).toAlgebra
  letI := (U.evaluate ht).toRingHom.toAlgebra
  change (U.R ⊗[B] V →ₐ[U.R] AlgebraicClosure H) at x y
  change x = y
  have h : ∀ a : V, x ((1 : U.R) ⊗ₜ[B] a) = y ((1 : U.R) ⊗ₜ[B] a) :=
    fun a ↦ DFunLike.congr_fun e a
  letI : Algebra B (AlgebraicClosure H) := Algebra.compHom _ (algebraMap B U.R)
  letI : IsScalarTower B U.R (AlgebraicClosure H) := IsScalarTower.of_algebraMap_eq' rfl
  apply Algebra.TensorProduct.ext'
  intro a b
  have hh : a ⊗ₜ[B] b = a • ((1:U.R) ⊗ₜ[B] b) := by
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [hh,map_smul,map_smul,h]

end GroundLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheCoordinatesOfASectionPointDetermineItsReduction
section


/-! # The two equations defining the algebraic section over the ground field -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace GroundLine
open GoodFibre Polynomial
variable {K H : Type u} [Field K] [Field H] [NumberField K] [NumberField H] [Algebra K H]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base K m} {t : H} {ht : t^m ≠ 1}
    {P : PointedLine K m} {v : Place H} {l : RootIdeal H} {g : GK H}
variable {V : Type u} [CommRing V] [Algebra (OpenLine.Base (OK K) m p) V]
    [Module.Finite (OpenLine.Base (OK K) m p) V] [Module.Flat (OpenLine.Base (OK K) m p) V]
    [Algebra.Etale (OpenLine.Base (OK K) m p) V]

omit [NumberField H] in
theorem coordinates (x : (changeBase p U V).fibre ht) :
    OpenLine.Over (OpenLine.atConstants (PlaceRing.Split.basic K H))
      (algebraMap H (AlgebraicClosure H) t) (restrict x) m p := by
  constructor
  · intro c
    rw [on_base,on_poly,polynomial,RingHom.comp_apply,coe_mapRingHom,map_C]
    change U.evaluate ht (algebraMap K[X] U.R (algebraMap K K[X] c.val)) = _
    rw [← IsScalarTower.algebraMap_apply,(U.evaluate ht).commutes]
    exact IsScalarTower.algebraMap_apply K H (AlgebraicClosure H) c.val
  · rw [on_base,on_poly,polynomial,RingHom.comp_apply,coe_mapRingHom,map_X,U.evaluate_X]

theorem fixed (r : GoodPencil.ReductionAt v t m) (hp : v ∉ atPrime H p)
    (hl : Above l v) (hg : InertiaAt l g) (x : (changeBase p U V).fibre ht) : move g x = x := by
  apply determines
  exact (equal_of_inertia (coordinates x) (coordinates (move g x)) r hp hl hg
    (fun _ ↦ rfl)).symm

end GroundLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.SpecializationThroughTheChosenPathAtAnIntegralPoint
section


/-! # The chosen path identifies the inertial action with the trivial permutation -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace GroundLine
open GoodFibre Polynomial
variable {K H : Type u} [Field K] [Field H] [NumberField K] [NumberField H] [Algebra K H]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base K m} {t : H} {ht : t^m ≠ 1}
    {P : PointedLine K m} {v : Place H} {l : RootIdeal H} {g : GK H}
variable {V : Type u} [CommRing V] [Algebra (OpenLine.Base (OK K) m p) V]
    [Module.Finite (OpenLine.Base (OK K) m p) V] [Module.Flat (OpenLine.Base (OK K) m p) V]
    [Algebra.Etale (OpenLine.Base (OK K) m p) V]

theorem along (P : PointedLine K m) (W : FieldView K H) (ht : t^m ≠ 1)
    (r : GoodPencil.ReductionAt v t m) (hp : v ∉ atPrime H p)
    (hl : Above l v) (hg : InertiaAt l g)
    (x : (fibre (chosen K m)).obj (changeBase p (chosen K m) V)) :
    P.identify (P.sections.path W t ht g) • x = x := by
  let e := P.paths.along W t ht
  have he : P.identify (P.sections.path W t ht g) = e.sectionMap g :=
    Paths.along_path P.identify e _
  rw [he]
  apply (e.atPoint _).injective
  exact (e.acting g x).trans (fixed r hp hl hg (e.atPoint _ x))

end GroundLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.FiniteLisseSheavesInCoordinatesOverTheGroundField
section



/-! # Finite étale models of the vector sheaves suffice for triviality at good places -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace GroundLine
open GoodFibre Polynomial
variable {K H : Type u} [Field K] [Field H] [NumberField K] [NumberField H] [Algebra K H]
    {m p : ℕ} [NeZero m] [Fact p.Prime] {U : Base K m} {t : H} {ht : t^m ≠ 1}
    {P : PointedLine K m} {v : Place H} {l : RootIdeal H} {g : GK H}
open Matrix CharacterPair CharacterPair.Monodromy GoodPencil
variable {W : Type u} [Fintype W] [DecidableEq W] {ρ : P.Γ →* Matrix W W ℤ_[p]}

def integralModels (P : PointedLine K m) (ρ : P.Γ →* Matrix W W ℤ_[p]) : Prop :=
  let B := OpenLine.Base (OK K) m p
  ∀ n : ℕ, 0 < n → ∃ (V : Type u) (_ : CommRing V) (_ : Algebra B V)
    (_ : Module.Finite B V) (_ : Module.Flat B V) (_ : Algebra.Etale B V)
    (e : (W → ZMod (p^n)) ≃ (fibre (chosen K m)).obj (changeBase p (chosen K m) V)),
      ∀ γ x, P.identify γ • e x = e (Monodromy.reduced ρ n γ *ᵥ x)

theorem integralModels.trivial (h : integralModels P ρ)
    (Y : FieldView K H) (ht : t^m ≠ 1) (r : ReductionAt v t m) (hp : v ∉ atPrime H p)
    (hl : Above l v) (hg : InertiaAt l g) :
    ρ (P.sections.path Y t ht g) = 1 := by
  apply Monodromy.detects ρ
  intro n
  apply Monodromy.antitone ρ (Nat.le_succ n)
  obtain ⟨V,a,b,f,u,c,e,he⟩ := h _ (Nat.succ_pos n)
  rw [MonoidHom.mem_ker]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [one_mulVec]
  apply e.injective
  rw [← he]
  exact along P Y ht r hp hl hg _

end GroundLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.EveryGoodIntegralSpecializationIsUnramifiedAwayFromTheCoefficients
section


/-! # The exceptional set is uniform in the precision -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace GroundLine
open GoodFibre Polynomial
variable {K H : Type u} [Field K] [Field H] [NumberField K] [NumberField H] [Algebra K H]
    {m p : ℕ} [NeZero m] [Fact p.Prime] {U : Base K m} {t : H} {ht : t^m ≠ 1}
    {P : PointedLine K m} {v : Place H} {l : RootIdeal H} {g : GK H}
open Matrix CharacterPair CharacterPair.Monodromy GoodPencil
variable {W : Type u} [Fintype W] [DecidableEq W] {ρ : P.Γ →* Matrix W W ℤ_[p]}

open SinglePlace

theorem integralModels.atGood (h : integralModels P ρ)
    (Y : FieldView K H) (ht : t^m ≠ 1) :
    AtGood fun z : Frobenius H ↦
      ∀ w, Above w z.v → ∀ g, InertiaAt w g → ρ (P.sections.path Y t ht g) = 1 := by
  obtain ⟨S,hS,hs⟩ := outside_finite t ht
  refine ⟨S ∪ atPrime H p,hS.union (atPrime_finite H p),?_⟩
  intro z hz w hw g hg
  obtain ⟨r⟩ := hs z (fun h ↦ hz (.inl h))
  exact h.trivial Y ht r (fun h ↦ hz (.inr h)) hw hg

end GroundLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheEvenPencilFromTheLisseSheafAndTheFixedPointFormula
section



/-! # Deriving the inertia clause of the even pencil from its integral lattice -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

attribute [local instance] Sheaf.atPrimeField Sheaf.residueField

namespace PrimeAction
variable (T : PrimeAction G p) (Z : LinePaths π m)

def fixedFormula (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      AtGood fun z : Frobenius L ↦
        ∀ h : ReductionAt z.v x m,
          Nonempty (Hypersurface.Geometric.Formula false m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) (T.rational (Z.path Y x hx z.φ⁻¹))
            (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))))


open LinePaths.GeometricLine.Base.GeometricPoint

theorem fixedFormula.good [NumberField K] {hω : IsPrimitiveRoot ω m} {P : PointedLine K m}
    {G : Loops C P.pr} (T : PrimeAction G p)
    (h : T.fixedFormula P.sections hω) (a : GroundLine.integralModels P T.s) :
    T.geometricGood P.sections hω := by
  intro L _ _ _ Y hL x hx
  exact (a.atGood Y hx).pair (h Y hL x hx)

end PrimeAction
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.TransverseLefschetzForTheTwistWithReversal
section



/-! # The fixed point formula on a real section with coordinate reversal -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

attribute [local instance] Sheaf.atPrimeField Sheaf.residueField

namespace PrimeAction
variable (T : PrimeAction G p) (Z : LinePaths π m)


def transverseTrace (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      AtGood fun z : Frobenius L ↦
        ∀ h : ReductionAt z.v x m,
          Nonempty (Hypersurface.Geometric.TransverseTrace false m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) (T.rational (Z.path Y x hx z.φ⁻¹))
            (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))))


theorem transverseTrace.fixed {hω : IsPrimitiveRoot ω m}
    (h : T.transverseTrace Z hω) : T.fixedFormula Z hω := by
  intro L _ _ _ Y hL x hx
  obtain ⟨S,hS,e⟩ := h Y hL x hx
  refine ⟨S,hS,?_⟩
  intro z hz a
  letI := res_finite z.v
  refine Hypersurface.Geometric.TransverseTrace.toFormula (e z hz a) ?_
  intro d hd g
  exact Hypersurface.Twist.reversed_projective (down z) a.value hd g

end PrimeAction
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.TheReversedFibreAtAllExplicitSmoothReductionsOfTheRealPencil
section



/-! # Projective functoriality for the twist with reversal -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

attribute [local instance] Sheaf.atPrimeField Sheaf.residueField

namespace PrimeAction
variable (T : PrimeAction G p) (Z : LinePaths π m)


def smoothTrace (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      ∀ z : Frobenius L, z.v ∉ atPrime L p →
        ∀ h : ReductionAt z.v x m,
          Nonempty (Hypersurface.Geometric.Intersection m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) (T.rational (Z.path Y x hx z.φ⁻¹))
            (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))))



theorem smoothTrace.trace {hω : IsPrimitiveRoot ω m}
    (h : T.smoothTrace Z hω) : T.transverseTrace Z hω := by
  intro L _ _ _ Y hL x hx
  refine ⟨_,atPrime_finite L p,?_⟩
  intro z hp a
  exact Hypersurface.Geometric.Intersection.trace (h Y hL x hx z hp a) (fun _ _ ↦ rfl)

end PrimeAction
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end
