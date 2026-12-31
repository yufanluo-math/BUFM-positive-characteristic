import CoreBatch10004
import CoreBatch10041
import CoreBatch10033
import CoreBatch10021
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.Localization.LocalizationLocalization


-- Positive.TheAlgebraicSectionPointObtainedFromTheGenericMark
section



/-! # Construction of a marked algebraic point from a geometric path -/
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
    {T : OpenLine.Torsor (OK N) m p G} {D : Realization U T}
namespace Mark
variable (x : Mark Q D) (e : Path U ht)
def atSection (Z : FieldView H K) : T.V →+* AlgebraicClosure K :=
  letI := (U.evaluate ht).toRingHom.toAlgebra
  Z.e.toRingEquiv.toRingHom.comp ((e.atPoint D.B x.x).toRingHom.comp D.f)

omit [Algebra N K] in
theorem atSection_value (Z : FieldView H K) (y : T.V) :
    x.atSection e Z y = Z.e (e.atPoint D.B x.x (D.f y)) := rfl

theorem lies_over (he : e.Over W) (hz : FieldView.Rigidity.Constants Q W Z) :
    OpenLine.Over (OpenLine.atConstants (PlaceRing.Split.basic N K))
      (algebraMap K (AlgebraicClosure K) (algebraMap H K t)) (x.atSection e Z) m p := by
  constructor
  · intro a
    rw [atSection_value,D.scalar,e.on_extension he D.c x.x x.over,hz a.val]
    rfl
  · rw [atSection_value,D.coordinate,e.on_coordinate,Z.e.commutes]
    rfl

end Mark
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.ReadingTheFullSectionActionOnThePointOfAnIntegralCover
section


/-! # Arithmetic action obtained from the one geometric generic fibre -/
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
    {T : OpenLine.Torsor (OK N) m p G} {D : Realization U T}
namespace Mark
variable (x : Mark Q D) (e : Path U ht)
omit [Algebra N K] in
theorem action (g : GK K) (a : G)
    (h : e.sectionMap (Z.emb g) • x.x = (fibre U).map (D.r a) x.x) (y : T.V) :
    actOn g (x.atSection e Z y) = x.atSection e Z (T.r a y) := by
  rw [atSection_value,atSection_value,← Z.compat,← e.evaluate,h,e.map_value,D.equivariant]

theorem marked (he : e.Over W) (hz : FieldView.Rigidity.Constants Q W Z)
    (s : GK K →* G)
    (h : ∀ g, e.sectionMap (Z.emb g) • x.x = (fibre U).map (D.r (s g)) x.x) :
    T.marked (PlaceRing.Split.basic N K) (algebraMap H K t) s :=
  ⟨x.atSection e Z,x.lies_over e he hz,fun g ↦ x.action e g (s g) (h g)⟩

end Mark
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.OneMonodromyComparisonOnTheGenericPointOfTheRegularCover
section


/-! # A generic comparison for a subgroup of the arithmetic fundamental group -/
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
    [NeZero m] {T : OpenLine.Torsor (OK N) m p G} {P : PointedLine L m}
    {D : Realization (chosen L m) T} {J : Subgroup P.Γ} {ρ : J →* G}
def Mark.monodromy (P : PointedLine L m) {J : Subgroup P.Γ} (ρ : J →* G)
    (x : Mark Q D) : Prop :=
  ∀ a : J, P.identify a.val • x.x = (fibre (chosen L m)).map (D.r (ρ a)) x.x

variable [NumberField H]

theorem Mark.specialize {x : Mark Q D} (h : x.monodromy P ρ)
    (hz : FieldView.Rigidity.Constants Q W Z) (ht : t^m ≠ 1)
    (σ : GK K →* J) (hs : ∀ g, (σ g).val = P.sections.path W t ht (Z.emb g)) :
    T.marked (PlaceRing.Split.basic N K) (algebraMap H K t) (ρ.comp σ) := by
  let e := P.paths.along W t ht
  apply x.marked e (P.paths.compatible W t ht) hz
  intro g
  have he : P.identify (σ g).val = e.sectionMap (Z.emb g) := by
    rw [hs]
    exact Paths.along_path P.identify e _
  rw [← he]
  exact h (σ g)

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheHomomorphismToTheLineOverTheCMConstants
section


/-! # Coordinates on the characteristic-zero line after extension of constants -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
open Polynomial
namespace IntegralLine
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} {G : Type u} [Group G]
variable (U : Base L m)
def coefficient (N : Type u) [Field N] [Algebra L N] [FiniteDimensional L N] :
    OK N →+* (constant U N).A :=
  (Algebra.TensorProduct.includeRight (R:=L) (A:=U.R) (B:=N)).toRingHom.comp (OK N).subtype

def polynomialMap (N : Type u) [Field N] [Algebra L N] [FiniteDimensional L N] :
    (OK N)[X] →+* (constant U N).A :=
  Polynomial.eval₂RingHom (coefficient U N)
    (algebraMap U.R (constant U N).A (algebraMap L[X] U.R X))

theorem polynomial_constant (a : OK N) :
    polynomialMap U N (C a) = (1:U.R) ⊗ₜ[L] a.val := by
  rw [polynomialMap,coe_eval₂RingHom,eval₂_C]
  rfl

theorem polynomial_variable (N : Type u) [Field N] [Algebra L N] [FiniteDimensional L N] :
    polynomialMap U N X = algebraMap U.R (constant U N).A (algebraMap L[X] U.R X) := by
  rw [polynomialMap,coe_eval₂RingHom,eval₂_X]

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheIntegralDenominatorBecomesAUnitOnTheGeometricLine
section


/-! # Invertibility of the integral denominator on the generic fibre -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
open Polynomial
namespace IntegralLine
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} {G : Type u} [Group G]
variable (U : Base L m)
variable (N : Type u) [Field N] [Algebra L N] [FiniteDimensional L N]
variable (p : ℕ) [NeZero m] [NeZero p]

theorem denominator_unit :
    IsUnit (polynomialMap U N (OpenLine.denominator (OK N) m p)) := by
  rw [OpenLine.denominator,map_mul,map_natCast,map_sub,map_pow,map_one,polynomial_variable]
  apply IsUnit.mul
  · have hu : IsUnit ((↑(m*p : ℕ)) : L) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne m) (NeZero.ne p)))
    simpa only [map_natCast] using hu.map (algebraMap L (constant U N).A)
  · have hu := IsLocalization.Away.algebraMap_isUnit (S:=U.R) ((X:L[X])^m - 1)
    simpa only [map_sub,map_pow,map_one] using hu.map (algebraMap U.R (constant U N).A)

def scalarMap : OpenLine.Base (OK N) m p →+* (constant U N).A :=
  IsLocalization.Away.lift (OpenLine.denominator (OK N) m p) (denominator_unit U N p)

theorem scalar_poly (q : (OK N)[X]) :
    scalarMap U N p (OpenLine.ofPoly m p q) = polynomialMap U N q :=
  IsLocalization.Away.lift_eq _ _ _

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.ExtendingARegularCoverOverTheConstantExtensionOfTheLine
section


/-! # Finite flat and étale base change followed by restriction of scalars -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
variable {L : Type u} [Field L] {m : ℕ} {U : Base L m}
    {R V : Type u} [CommRing R] [CommRing V] [Algebra R V]
    (C : CoverOn U) [Algebra R C.A]
local instance onTensor : Algebra U.R (C.A ⊗[R] V) :=
  Algebra.compHom _ (algebraMap U.R C.A)
local instance line_tower : IsScalarTower U.R C.A (C.A ⊗[R] V) :=
  IsScalarTower.of_algebraMap_eq' rfl

variable (R V) [Module.Finite R V] [Module.Flat R V] [Algebra.Etale R V]

def onLine : CoverOn U := by
  let A := C.A ⊗[R] V
  letI : Module.Finite U.R A := Module.Finite.trans C.A A
  letI : Module.Flat U.R A := Module.Flat.trans U.R C.A A
  letI : Algebra.Etale U.R A := Algebra.Etale.comp U.R C.A A
  exact ⟨A⟩

def toConstant : onLine R V C ⟶ C :=
  IsScalarTower.toAlgHom U.R C.A (C.A ⊗[R] V)

def along : V →+* (onLine R V C).A :=
  (Algebra.TensorProduct.includeRight (R:=R) (A:=C.A) (B:=V)).toRingHom

def deck (a : V →ₐ[R] V) : onLine R V C ⟶ onLine R V C :=
  (Algebra.TensorProduct.map (AlgHom.id C.A C.A) a).restrictScalars U.R

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheBaseChangedCoordinatesAndRightActionOnTheGenericFibre
section


/-! # Scalars and deck transformations in the generic pullback -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
variable {L : Type u} [Field L] {m : ℕ} {U : Base L m}
    {R V : Type u} [CommRing R] [CommRing V] [Algebra R V]
    (C : CoverOn U) [Algebra R C.A]
variable [Module.Finite R V] [Module.Flat R V] [Algebra.Etale R V]

theorem along_base (a : R) :
    along R V C (algebraMap R V a) =
      (show C.A →ₐ[U.R] (onLine R V C).A from toConstant R V C) (algebraMap R C.A a) := by
  change (1:C.A) ⊗ₜ[R] (algebraMap R V a) = (algebraMap R C.A a) ⊗ₜ[R] (1:V)
  rw [Algebra.algebraMap_eq_smul_one,TensorProduct.tmul_smul,
    TensorProduct.smul_tmul',Algebra.smul_def,mul_one]

theorem along_coordinate (a : U.R) :
    (show C.A →ₐ[U.R] (onLine R V C).A from toConstant R V C) (algebraMap U.R C.A a) =
    algebraMap U.R (onLine R V C).A a :=
  (show C.A →ₐ[U.R] (onLine R V C).A from toConstant R V C).commutes _

theorem along_equivariant (a : V →ₐ[R] V) (z : V) :
    along R V C (a z) =
      (show (onLine R V C).A →ₐ[U.R] (onLine R V C).A from deck R V C a) (along R V C z) := by
  change (1:C.A) ⊗ₜ[R] a z =
    Algebra.TensorProduct.map (AlgHom.id C.A C.A) a ((1:C.A) ⊗ₜ[R] z)
  rw [Algebra.TensorProduct.map_tmul,map_one]

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheCanonicalGenericRealizationOfAnIntegralCover
section


/-! # Canonical restriction of a regular integral cover to the characteristic-zero line -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
open Polynomial
namespace IntegralLine
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} {G : Type u} [Group G]
variable (U : Base L m)
variable [NeZero m] [NeZero p]

def realize (T : OpenLine.Torsor (OK N) m p G) : Realization U T := by
  letI := (scalarMap U N p).toAlgebra
  let R := OpenLine.Base (OK N) m p
  let E := constant U N
  refine {
    B := onLine R T.V E
    f := along R T.V E
    c := toConstant R T.V E
    r := fun a ↦ deck R T.V E (T.r a)
    scalar := ?_
    coordinate := ?_
    equivariant := fun a z ↦ along_equivariant E (T.r a) z
  }
  · intro a
    refine (along_base (V:=T.V) E _).trans ?_
    change (show E.A →ₐ[U.R] _ from toConstant R T.V E)
      (scalarMap U N p (OpenLine.ofPoly m p (C a))) = _
    rw [scalar_poly,polynomial_constant]
  · refine (along_base (V:=T.V) E _).trans ?_
    change (show E.A →ₐ[U.R] _ from toConstant R T.V E)
      (scalarMap U N p (OpenLine.ofPoly m p X)) = _
    rw [scalar_poly,polynomial_variable]
    exact along_coordinate (R:=R) (V:=T.V) E _

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheGenericRingMapOnTheIntegralPuncturedLine
section





/-! # The generic point of the integral line and its two coordinates -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}

def coord (U : Base L m) : U.Ω :=
  algebraMap U.R U.Ω (algebraMap L[X] U.R X)

def atBase (U : Base L m) (Q : FieldView L N) (p : ℕ) [NeZero p] :
    OpenLine.Base (OK N) m p →+* U.Ω :=
  (common U Q.subfield).toRingHom.comp (scalarMap U N p)

theorem base_constant (x : OK N) :
    atBase U Q p (OpenLine.ofPoly m p (C x)) = U.embed (Q.subfield x.val) := by
  rw [atBase,RingHom.comp_apply,scalar_poly,polynomial_constant]
  exact common_apply Q.subfield _

theorem base_coordinate : atBase U Q p (OpenLine.ofPoly m p X) = coord U := by
  rw [atBase,RingHom.comp_apply,scalar_poly,polynomial_variable]
  exact (common U Q.subfield).commutes _

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheCoordinateIsTranscendentalOverTheNumberField
section


/-! # Transcendence of the geometric coordinate and compatibility on the base field -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}

def polynomial (U : Base L m) := (algebraMap U.R U.Ω).comp (algebraMap L[X] U.R)

theorem polynomial_injective (U : Base L m) : Function.Injective (polynomial U) := by
  letI := (Orbits.coordinate L U).2.1
  exact (FaithfulSMul.algebraMap_injective U.R U.Ω).comp
    (IsLocalization.injective U.R
      (powers_le_nonZeroDivisors_of_noZeroDivisors (polynomial_nonzero L m)))

omit [NeZero m] [NumberField L] in
theorem agrees_base (U : Base L m) (a : L) :
    U.embed (algebraMap L _ a) = polynomial U (C a) := by
  change algebraMap U.overConstants U.Ω
    ((1:U.R) ⊗ₜ[L] (algebraMap L (AlgebraicClosure L) a)) =
      algebraMap U.R U.Ω (algebraMap L[X] U.R (algebraMap L L[X] a))
  rw [← IsScalarTower.algebraMap_apply L L[X] U.R,
    IsScalarTower.algebraMap_apply U.R U.overConstants U.Ω]
  change _ = algebraMap U.overConstants U.Ω
    ((algebraMap L U.R a) ⊗ₜ[L] (1:AlgebraicClosure L))
  apply congrArg (algebraMap U.overConstants U.Ω)
  rw [Algebra.algebraMap_eq_smul_one,TensorProduct.tmul_smul,
    TensorProduct.smul_tmul',Algebra.smul_def,mul_one]

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TranscendenceAfterAdjoiningAllAlgebraicConstants
section


/-! # The coordinate remains transcendental over the algebraic closure of the constants -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}

theorem closed_injective (U : Base L m) :
    Function.Injective (Polynomial.eval₂RingHom U.embed (coord U)) := by
  letI := U.embed.toAlgebra
  letI := (U.embed.comp (algebraMap L (AlgebraicClosure L))).toAlgebra
  letI : IsScalarTower L (AlgebraicClosure L) U.Ω := IsScalarTower.of_algebraMap_eq' rfl
  have e : (aeval (coord U) : L[X] →ₐ[L] U.Ω).toRingHom = polynomial U := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C]
      exact agrees_base U a
    · exact aeval_X _
  have ht : Transcendental L (coord U) := by
    rw [transcendental_iff_injective]
    exact show Function.Injective (aeval (coord U) : L[X] →ₐ[L] U.Ω).toRingHom from
      e.symm ▸ polynomial_injective U
  exact transcendental_iff_injective.mp
    ((Algebra.IsIntegral.transcendental_iff L (AlgebraicClosure L)).mp ht)

theorem integral_polynomial (U : Base L m) (Q : FieldView L N) (p : ℕ) [NeZero p] :
    Function.Injective ((atBase U Q p).comp (OpenLine.ofPoly m p)) := by
  let j : OK N →+* AlgebraicClosure L := Q.subfield.toRingHom.comp (OK N).subtype
  have he : (atBase U Q p).comp (OpenLine.ofPoly m p) =
      (Polynomial.eval₂RingHom U.embed (coord U)).comp (Polynomial.mapRingHom j) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,RingHom.comp_apply,base_constant,Polynomial.coe_mapRingHom j,
        Polynomial.map_C,coe_eval₂RingHom,eval₂_C]
      rfl
    · rw [RingHom.comp_apply,RingHom.comp_apply,base_coordinate,Polynomial.coe_mapRingHom j,
        map_X,coe_eval₂RingHom,eval₂_X]
  rw [he]
  exact (closed_injective U).comp (Polynomial.map_injective j
    (Q.subfield.injective.comp Subtype.val_injective))

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.IntegrallyClosedPolynomialRingsLocallyAtPrimesOfADedekindBase
section





/-! # The localization of a Dedekind domain at any prime has normal polynomial ring -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
open scoped nonZeroDivisors
variable (R : Type u) [CommRing R] [IsDomain R] [IsDedekindDomain R]

theorem prime_polynomial_normal (p : Ideal R) [p.IsPrime] :
    IsIntegrallyClosed (Localization.AtPrime p)[X] := by
  let A := Localization.AtPrime p
  letI h : IsPrincipalIdealRing A := by
    by_cases hf : IsField A
    · letI := hf.toField
      infer_instance
    · letI : IsDiscreteValuationRing A :=
        ((IsDiscreteValuationRing.TFAE A hf).out 0 2).mpr (inferInstance : IsDedekindDomain A)
      infer_instance
  change IsIntegrallyClosed A[X]
  infer_instance

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.PolynomialNormalityByContractingThePrimeAndLocalizingTwice
section


/-! # The polynomial ring over a Dedekind domain is integrally closed -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
open scoped nonZeroDivisors
variable (R : Type u) [CommRing R] [IsDomain R] [IsDedekindDomain R]

theorem polynomial_normal : IsIntegrallyClosed R[X] := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro P _ _
  let p := P.comap (C : R →+* R[X])
  let A := Localization.AtPrime p
  let T := Localization.AtPrime P
  let M := p.primeCompl.map (C : R →+* R[X])
  have h : M ≤ P.primeCompl := by
    rintro _ ⟨a,ha,rfl⟩
    exact ha
  letI := prime_polynomial_normal R p
  letI := (Polynomial.mapRingHom (algebraMap R A)).toAlgebra
  letI : IsLocalization M A[X] := Polynomial.isLocalization p.primeCompl A
  letI := IsLocalization.localizationAlgebraOfSubmonoidLe A[X] T M P.primeCompl h
  letI := IsLocalization.localization_isScalarTower_of_submonoid_le A[X] T M P.primeCompl h
  letI := IsLocalization.isLocalization_of_submonoid_le A[X] T M P.primeCompl h
  apply isIntegrallyClosed_of_isLocalization T (P.primeCompl.map (algebraMap R[X] A[X]))
  rintro _ ⟨a,ha,rfl⟩
  apply mem_nonZeroDivisors_of_ne_zero
  exact (map_ne_zero_iff _ (IsLocalization.injective A[X] (h.trans
    P.primeCompl_le_nonZeroDivisors))).mpr (nonZeroDivisors.coe_ne_zero
    ⟨a,P.primeCompl_le_nonZeroDivisors ha⟩)

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.NormalityAndFaithfulnessOfTheIntegralCoordinateRing
section



/-! # The integral open line is normal and its geometric generic point is faithful -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open NumberField Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}

theorem faithful (U : Base L m) (Q : FieldView L N) (p : ℕ) [NeZero p] :
    Function.Injective (atBase U Q p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  let S := Submonoid.powers (OpenLine.denominator (OK N) m p)
  obtain ⟨⟨x,s⟩,he⟩ := IsLocalization.surj S a
  have hx : x = 0 := by
    apply integral_polynomial U Q p
    change atBase U Q p (algebraMap _ _ x) = _
    rw [← he,map_mul,ha,zero_mul,map_zero]
  rw [hx,map_zero] at he
  exact (IsLocalization.map_units (OpenLine.Base (OK N) m p) s).mul_left_eq_zero.mp he

omit [NeZero m] [NeZero p] in
theorem base_normal (N : Type u) [Field N] [NumberField N] (m p : ℕ) [NeZero m] [NeZero p] :
    IsIntegrallyClosed (OpenLine.Base (OK N) m p) := by
  letI : IsDedekindDomain (OK N) := inferInstanceAs (IsDedekindDomain (𝓞 N))
  letI := polynomial_normal (OK N)
  have h : OpenLine.denominator (OK N) m p ≠ 0 := by
    have hu := X_pow_sub_C_ne_zero (NeZero.pos m) (1 : OK N)
    rw [map_one] at hu
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne m) (NeZero.ne p))) hu
  exact isIntegrallyClosed_of_isLocalization (OpenLine.Base (OK N) m p)
    (Submonoid.powers (OpenLine.denominator (OK N) m p))
    (powers_le_nonZeroDivisors_of_noZeroDivisors h)

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.GeometricClosureIsAlgebraicOverIntegralPolynomials
section



/-! # Algebraicity over polynomials with integer coefficients -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}

open scoped nonZeroDivisors PlaceRing

omit [NumberField L] [NeZero m] in
theorem algebraic_poly (U : Base L m) :
    letI := (polynomial U).toAlgebra
    Algebra.IsAlgebraic L[X] U.Ω := by
  letI := (polynomial U).toAlgebra
  letI : IsScalarTower L[X] U.R U.Ω := IsScalarTower.of_algebraMap_eq' rfl
  letI := IsLocalization.isAlgebraic U.R (Submonoid.powers ((X : L[X])^m - 1))
  exact Algebra.IsAlgebraic.trans L[X] U.R U.Ω

def fromIntegers (L : Type u) [Field L] := Polynomial.mapRingHom (algebraMap (OK L) L)

omit [NeZero m] in
theorem algebraic_integers (U : Base L m) :
    letI := ((polynomial U).comp (fromIntegers L)).toAlgebra
    Algebra.IsAlgebraic (OK L)[X] U.Ω := by
  letI := (fromIntegers L).toAlgebra
  letI := (polynomial U).toAlgebra
  letI := ((polynomial U).comp (fromIntegers L)).toAlgebra
  letI : IsScalarTower (OK L)[X] L[X] U.Ω := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsLocalization ((nonZeroDivisors (OK L)).map C) L[X] :=
    Polynomial.isLocalization (nonZeroDivisors (OK L)) L
  letI := IsLocalization.isAlgebraic L[X] ((nonZeroDivisors (OK L)).map C)
  letI := algebraic_poly U
  exact Algebra.IsAlgebraic.trans (OK L)[X] L[X] U.Ω

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheSameGeometricClosureOverTheIntegralOpenLine
section


/-! # Algebraicity at the generic point on the integral model -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}

def ground (L N : Type u) [Field L] [Field N] [Algebra L N] (m p : ℕ) :=
  (OpenLine.ofPoly m p).comp (Polynomial.mapRingHom (PlaceRing.Split.basic L N))

theorem ground_commutes (U : Base L m) (Q : FieldView L N) (p : ℕ) [NeZero p] :
    (atBase U Q p).comp (ground L N m p) = (polynomial U).comp (fromIntegers L) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [ground, fromIntegers, RingHom.comp_apply, coe_mapRingHom, map_C, base_constant]
    change U.embed (Q.subfield (algebraMap L N a.val)) = polynomial U (C a.val)
    rw [Q.subfield.commutes,agrees_base]
  · simp only [ground, fromIntegers, RingHom.comp_apply, coe_mapRingHom, map_X, base_coordinate]
    rfl

theorem algebraic (U : Base L m) (Q : FieldView L N) (p : ℕ) [NeZero p] :
    letI := (atBase U Q p).toAlgebra
    Algebra.IsAlgebraic (OpenLine.Base (OK N) m p) U.Ω := by
  letI := ((polynomial U).comp (fromIntegers L)).toAlgebra
  letI := (ground L N m p).toAlgebra
  letI := (atBase U Q p).toAlgebra
  letI : IsScalarTower (OK L)[X] (OpenLine.Base (OK N) m p) U.Ω :=
    IsScalarTower.of_algebraMap_eq' (ground_commutes U Q p).symm
  letI := algebraic_integers U
  apply Algebra.IsAlgebraic.extendScalars (R:=(OK L)[X])
  intro a b hab
  have he := congrArg (atBase U Q p) hab
  change ((atBase U Q p).comp (ground L N m p)) a =
    ((atBase U Q p).comp (ground L N m p)) b at he
  rw [ground_commutes] at he
  exact ((polynomial_injective U).comp
    (Polynomial.map_injective (algebraMap (OK L) L) Subtype.val_injective)) he

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end
