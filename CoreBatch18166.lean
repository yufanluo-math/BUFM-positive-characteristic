import CoreBatch10149
import CoreBatch18118
import CoreBatch10180
import CoreBatch10150


-- PencilLineExtension
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
set_option maxRecDepth 4200
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical nonZeroDivisors
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity Function
universe u v

namespace PurityModel
open Polynomial
variable {L : Type u} [Field L] [NumberField L] {m p : ℕ} [NeZero m] [NeZero p]
    (U : Base L m)

open scoped NumberField

theorem dedekind (L : Type u) [Field L] [NumberField L] : IsDedekindDomain (OK L) :=
  integralClosure.isDedekindDomain ℤ ℚ L

theorem fractions (L : Type u) [Field L] [NumberField L] : IsFractionRing (OK L) L :=
  inferInstanceAs (IsFractionRing (𝓞 L) L)

theorem nonzero (L : Type u) [Field L] [NumberField L] (m p : ℕ) [NeZero m] [NeZero p] :
    OpenLine.denominator (OK L) m p ≠ 0 := by
  have hu : IsUnit (GroundLine.polynomial (chosen L m)
      (OpenLine.denominator (OK L) m p)) := GroundLine.disc_unit _ _
  intro h
  rw [h,map_zero] at hu
  exact not_isUnit_zero hu

theorem domain (L : Type u) [Field L] [NumberField L] (m p : ℕ) [NeZero m] [NeZero p] :
    IsDomain (OpenLine.Base (OK L) m p) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (OK L)[X]
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (nonzero L m p)))

abbrev constantSet (L : Type u) [Field L] (m p : ℕ) : Submonoid (OpenLine.Base (OK L) m p) :=
  (((OK L)⁰.map C).map (OpenLine.ofPoly m p))

theorem scalar (p : ℕ) [NeZero p] :
    letI := (GroundLine.scalar U p).toAlgebra
    Injective (GroundLine.scalar U p) ∧ IsLocalization (constantSet L m p) U.R := by
  letI := (GroundLine.scalar U p).toAlgebra
  haveI := fractions L
  letI := (mapRingHom (algebraMap (OK L) L)).toAlgebra
  haveI := Polynomial.isLocalization (OK L)⁰ L
  have hu : IsUnit (((m*p : ℕ) : L[X])) := by
    have hc : IsUnit (((m*p : ℕ) : L)) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne m) (NeZero.ne p)))
    simpa only [map_natCast] using hc.map C
  let d := OpenLine.denominator (OK L) m p
  have ha : Associated (X^m - 1) (algebraMap (OK L)[X] L[X] d) := by
    change Associated _ (d.map (algebraMap (OK L) L))
    unfold d OpenLine.denominator
    rw [Polynomial.map_mul, Polynomial.map_natCast, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X]
    obtain ⟨u,hu⟩ := hu
    exact ⟨u,by rw [hu,mul_comm]⟩
  haveI : IsLocalization.Away (algebraMap (OK L)[X] L[X] d) U.R :=
    IsLocalization.Away.of_associated ha
  exact localization_square ((OK L)⁰.map C) d
    (Polynomial.map_injective _ (IsFractionRing.injective (OK L) L))
    (IsLocalization.injective U.R (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_of_ne_zero (polynomial_nonzero L m)))) (GroundLine.on_poly U p)
end PurityModel
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
set_option maxRecDepth 4200
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical nonZeroDivisors
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity Function
universe u v

namespace PurityModel
open Polynomial
variable {L : Type u} [Field L] [NumberField L] {m p : ℕ} [NeZero m] [NeZero p]
    (U : Base L m)

variable {U} {X : Type u}

def admissible (U : Base L m) (p : ℕ) [NeZero p] (ρ : (U.Ω ≃ₐ[U.R] U.Ω) →* Equiv.Perm X) :
    Prop :=
  letI := (GroundLine.scalar U p).toAlgebra
  letI := Algebra.compHom U.Ω (GroundLine.scalar U p)
  haveI : IsScalarTower (OpenLine.Base (OK L) m p) U.R U.Ω :=
    IsScalarTower.of_algebraMap_eq' rfl
  Test (OpenLine.ofPoly (R := OK L) m p) ρ

def verticallyGood (p : ℕ) [NeZero p] (A : CoverOn U) : Prop :=
  letI := (GroundLine.scalar U p).toAlgebra
  letI := Algebra.compHom U.Ω (GroundLine.scalar U p)
  haveI : IsScalarTower (OpenLine.Base (OK L) m p) U.R U.Ω :=
    IsScalarTower.of_algebraMap_eq' rfl
  GoodReduction (S := U.R) (OpenLine.ofPoly (R := OK L) m p) A.A U.Ω

abbrev modelType (U : Base L m) (p : ℕ) [NeZero p] (ρ : (U.Ω ≃ₐ[U.R] U.Ω) →* Equiv.Perm X) :=
  letI := (GroundLine.scalar U p).toAlgebra
  IntegralModel (OpenLine.Base (OK L) m p) ρ

theorem admissible.realize [Finite X] {ρ : (U.Ω ≃ₐ[U.R] U.Ω) →* Equiv.Perm X}
    (h : admissible U p ρ) : Nonempty (modelType U p ρ) := by
  obtain ⟨_,hΩ,h₀⟩ := Orbits.coordinate L U
  obtain ⟨hA,ht,hg⟩ := Orbits.fraction (R:=U.R) (Ω:=U.Ω)
  let F := FractionRing U.R
  haveI : CharZero U.Ω := (RingHom.charZero_iff
    (FaithfulSMul.algebraMap_injective U.R U.Ω)).mp inferInstance
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap F U.Ω).injective).mpr inferInstance
  haveI := IsAlgClosure.isGalois F U.Ω
  let R := OpenLine.Base (OK L) m p
  haveI := domain L m p
  haveI := dedekind L
  letI := (GroundLine.scalar U p).toAlgebra
  letI := Algebra.compHom U.Ω (GroundLine.scalar U p)
  haveI : IsScalarTower R U.R F := inferInstance
  haveI : IsScalarTower R U.R U.Ω := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R F U.Ω := IsScalarTower.of_algebraMap_eq fun r =>
    IsScalarTower.algebraMap_apply U.R F U.Ω (GroundLine.scalar U p r)
  obtain ⟨hi,hlo⟩ := scalar U p
  haveI : IsFractionRing R F :=
    (Fractional.localization (B := U.R) (constantSet L m p)).descend hi
  exact Test.realize (K := F) (nonzero L m p) h

theorem modelType.admissible {ρ : (U.Ω ≃ₐ[U.R] U.Ω) →* Equiv.Perm X}
    (D : modelType U p ρ) : admissible U p ρ := by
  letI := (GroundLine.scalar U p).toAlgebra
  letI := Algebra.compHom U.Ω (GroundLine.scalar U p)
  haveI : IsScalarTower (OpenLine.Base (OK L) m p) U.R U.Ω :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact D.test (OpenLine.ofPoly (R := OK L) m p)

theorem vertical_iff (p : ℕ) [NeZero p] (A : CoverOn U) :
    verticallyGood p A ↔ admissible U p (postcompose (S := U.R) A.A) := by
  letI := (GroundLine.scalar U p).toAlgebra
  letI := Algebra.compHom U.Ω (GroundLine.scalar U p)
  haveI : IsScalarTower (OpenLine.Base (OK L) m p) U.R U.Ω :=
    IsScalarTower.of_algebraMap_eq' rfl
  haveI := (scalar U p).2
  exact good_iff (S := U.R) (OpenLine.ofPoly (R := OK L) m p)
end PurityModel
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
set_option maxRecDepth 4200
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical nonZeroDivisors
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity Function
universe u v

namespace PurityModel
open Polynomial
variable {L : Type u} [Field L] [NumberField L] {m p : ℕ} [NeZero m] [NeZero p]
    (U : Base L m)

open GenericSets

variable {U} {A B : CoverOn U}

theorem equiv_of_generic (η : points A ≃ points B)
    (he : ∀ g x, η (GenericSets.move A g x) = GenericSets.move B g (η x)) :
    Nonempty (B.A ≃ₐ[U.R] A.A) := by
  obtain ⟨f,hf⟩ := GenericSets.full η he
  obtain ⟨g,hg⟩ := GenericSets.full (X := B) (Y := A) η.symm
    (fun t y => by
      apply η.injective
      rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply])
  have e1 : f ≫ g = 𝟙 A := GenericSets.faithful (fun x => by
    change onArrow g (onArrow f x) = x
    rw [hf, hg, Equiv.symm_apply_apply])
  have e2 : g ≫ f = 𝟙 B := GenericSets.faithful (fun y => by
    change onArrow f (onArrow g y) = y
    rw [hg,hf, Equiv.apply_symm_apply])
  exact ⟨AlgEquiv.ofAlgHom (show B.A →ₐ[U.R] A.A from f) g e1 e2⟩

/-- An integral finite étale extension with a specified isomorphism of the
entire generic cover over the open line. -/
structure Extension (p : ℕ) [NeZero p] (A : CoverOn U) where
  V : Type u
  [ring : CommRing V]
  [alg : Algebra (OpenLine.Base (OK L) m p) V]
  [finite : Module.Finite (OpenLine.Base (OK L) m p) V]
  [flat : Module.Flat (OpenLine.Base (OK L) m p) V]
  [etale : Algebra.Etale (OpenLine.Base (OK L) m p) V]
  iso : (GroundLine.changeBase p U V).A ≃ₐ[U.R] A.A

attribute [instance] Extension.ring Extension.alg Extension.finite Extension.flat Extension.etale

theorem verticallyGood.extension (h : verticallyGood p A) : Nonempty (Extension p A) := by
  letI := (GroundLine.scalar U p).toAlgebra
  haveI := finite_fibre A
  obtain ⟨D⟩ := ((vertical_iff p A).mp h).realize
  let B := GroundLine.changeBase p U D.A
  let η : points A ≃ points B := D.η
  have he (g : group U) (x : points A) : η (GenericSets.move A g x) = GenericSets.move B g (η x) :=
    AlgHom.ext fun a => D.equivariant g x a
  obtain ⟨e⟩ := equiv_of_generic η he
  exact ⟨⟨D.A,e⟩⟩

theorem Extension.good (D : Extension p A) : verticallyGood p A := by
  letI := (GroundLine.scalar U p).toAlgebra
  apply (vertical_iff p A).mpr
  let ρ := postcompose (S := U.R) (E := U.Ω) A.A
  let T : modelType U p ρ :=
    { A := D.V
      η := D.iso.symm.arrowCongr AlgEquiv.refl
      equivariant := fun _ _ _ => rfl }
  exact T.admissible

theorem vertical_extension_iff : verticallyGood p A ↔ Nonempty (Extension p A) :=
  ⟨verticallyGood.extension,fun ⟨D⟩ => D.good⟩
end PurityModel
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end


end


-- PencilLevelResult
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
set_option maxRecDepth 4200
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical nonZeroDivisors
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity Function
universe u v

namespace PurityModel
open Polynomial
variable {L : Type u} [Field L] [NumberField L] {m p : ℕ} [NeZero m] [Fact p.Prime]
    (U : Base L m)

open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open BUFM.Singular BUFM.Singular.LocalSystem BUFM.Singular.Fermat
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {J W : Type u} [Fintype J] {β : AlgebraicClosure L →+* ℂ}
    {F : Frame m J W} {n a : ℕ}
    {A B : CoverOn (chosen L m)}

def transportZero (e : B.A ≃ₐ[(chosen L m).R] A.A) : A.atZero ≃ B.atZero :=
  letI := ((chosen L m).evaluate (initial L m)).toRingHom.toAlgebra
  e.symm.arrowCongr AlgEquiv.refl

def pull (e : B.A ≃ₐ[(chosen L m).R] A.A) (x : Point (Compass.baseMap β) A) :
    Point (Compass.baseMap β) B where
  value := x.value.comp e.toAlgHom.toRingHom
  over a := by
    change x.value (e (algebraMap (chosen L m).R B.A (algebraMap L (chosen L m).R a))) = _
    rw [e.commutes]
    exact x.over a

theorem pull_continuous (e : B.A ≃ₐ[(chosen L m).R] A.A) : Continuous (pull (β := β) e) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro b
  exact Point.at_element (e b)

theorem pull_project (e : B.A ≃ₐ[(chosen L m).R] A.A) (x : Point (Compass.baseMap β) A) :
    PencilCheck.complexProjection β B (pull e x) = PencilCheck.complexProjection β A x := by
  apply Subtype.ext
  exact congrArg x.value (e.commutes (Meridians.ComplexPoints.parameter (chosen L m)))

def pullZero (e : B.A ≃ₐ[(chosen L m).R] A.A)
    (x : Cuts.Fibre (PencilCheck.complexProjection β A) 0) :
    Cuts.Fibre (PencilCheck.complexProjection β B) 0 :=
  ⟨pull e x.val, (congrArg Subtype.val (pull_project e x.val)).trans x.2⟩

theorem pull_complexZero (e : B.A ≃ₐ[(chosen L m).R] A.A) (x : A.atZero) :
    pullZero e (PencilCheck.complexZero β x) =
      PencilCheck.complexZero β (transportZero e x) := by
  apply Subtype.ext
  exact Point.ext (fun _ => rfl)

theorem transport_loops {j : ModSheet n (Fibre m J) (m-3) ≃ A.atZero}
    (hj : PencilCheck.equivariant β F n j) (e : B.A ≃ₐ[(chosen L m).R] A.A) :
    PencilCheck.equivariant β F n (j.trans (transportZero e)) := by
  intro i v
  have h := (partition.{u} m).transport
    ((Compass.analytic_on (Compass.baseMap β) A).1)
    ((Compass.analytic_on (Compass.baseMap β) B).1)
    (Equiv.refl _) (Equiv.refl _) (pull e) (pull_continuous e)
    (pull_project e) (pullZero e) (fun _ => rfl) i (PencilCheck.complexZero β (j v))
  rw [hj i v,pull_complexZero,pull_complexZero] at h
  exact h
end PurityModel
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
set_option maxRecDepth 4200
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical nonZeroDivisors
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity Function
universe u v

namespace PurityModel
open Polynomial
variable {L : Type u} [Field L] [NumberField L] {m p : ℕ} [NeZero m] [Fact p.Prime]
    (U : Base L m)

open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open BUFM.Singular BUFM.Singular.LocalSystem BUFM.Singular.Fermat
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {J W : Type u} [Fintype J] {β : AlgebraicClosure L →+* ℂ}
    {F : Frame m J W} {n a : ℕ}
    {A B : CoverOn (chosen L m)}

/-- An arithmetic cover of the ordinary characteristic-zero line. For its
integral extension it suffices to test inertia only at generic residue points. -/
structure RationalLevel (β : AlgebraicClosure L →+* ℂ) (F : Frame m J W)
    (p : ℕ) [Fact p.Prime] (a : ℕ) where
  cover : CoverOn (chosen L m)
  comparison : ModSheet (p^a) (Fibre m J) (m-3) ≃ cover.atZero
  loops : PencilCheck.equivariant β F (p^a) comparison
  inertia : verticallyGood p cover

def RationalLevel.extend (C : RationalLevel β F p a) : PencilCheck.Level β F p a :=
  let D := C.inertia.extension.some
  { V := D.V
    comparison := C.comparison.trans (transportZero D.iso)
    loops := transport_loops C.loops D.iso }

def restrict (C : PencilCheck.Level β F p a) : RationalLevel β F p a :=
  { cover := GroundLine.changeBase p (chosen L m) C.V
    comparison := C.comparison
    loops := C.loops
    inertia := (show Extension p (GroundLine.changeBase p (chosen L m) C.V)
      from ⟨C.V, AlgEquiv.refl⟩).good }

theorem at_one_level : Nonempty (RationalLevel β F p a) ↔ Nonempty (PencilCheck.Level β F p a) :=
  ⟨fun ⟨C⟩ => ⟨C.extend⟩,fun ⟨C⟩ => ⟨restrict C⟩⟩

def RationalLevels (β : AlgebraicClosure L →+* ℂ) (F : Frame m J W)
    (p : ℕ) [Fact p.Prime] := ∀ a : ℕ, 0 < a → RationalLevel β F p a

def RationalLevels.extend (C : RationalLevels β F p) : PencilCheck.Levels β F p :=
  fun a h => (C a h).extend

theorem all_levels : Nonempty (RationalLevels β F p) ↔ Nonempty (PencilCheck.Levels β F p) :=
  ⟨fun ⟨C⟩ => ⟨C.extend⟩,fun ⟨C⟩ => ⟨fun a h => restrict (C a h)⟩⟩
end PurityModel
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
set_option maxRecDepth 4200
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical nonZeroDivisors
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity Function
universe u v

namespace PurityModel
open Polynomial
variable {L : Type u} [Field L] [NumberField L] {m p : ℕ} [NeZero m] [Fact p.Prime]
    (U : Base L m)

open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open BUFM.Singular BUFM.Singular.LocalSystem BUFM.Singular.Fermat
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {J W : Type u} [Fintype J] {β : AlgebraicClosure L →+* ℂ}
    {F : Frame m J W} {n a : ℕ}
    {A B : CoverOn (chosen L m)}

open BUFM.PositiveBG.Based

variable (P : PointedLine L m) (H : Meridians.ComplexPoints.Comparison L m)

include P in
theorem simultaneous_lift (i : RootIndex.{u} m) :
    ∃ σ : (chosen L m).Ω ≃ₐ[(chosen L m).R] (chosen L m).Ω,
      ∀ (A : CoverOn (chosen L m)) (x : (fibre (chosen L m)).obj A) a,
        σ (x.down a) = (H.realize.act i A x).down a := by
  let g := P.identify.symm (H.realize.loop i)
  let E := P.equivalence GenericSets.affine_sites
  obtain ⟨σ,hσ⟩ := E.realize g
  refine ⟨σ,fun A x a => ?_⟩
  let z := (P.paths.fromZero A).symm x
  have h := E.agrees_all hσ A z a
  change σ (Equiv.ulift (P.paths.fromZero A z) a) =
    Equiv.ulift (P.paths.fromZero A
      (pullback (fibre (chosen L m)) P.identify (P.paths.fromZero A) g z)) a at h
  rw [transform,show P.paths.fromZero A z = x from (P.paths.fromZero A).apply_symm_apply x,
    show P.identify g = H.realize.loop i from P.identify.apply_symm_apply _] at h
  exact h

def turn (P : PointedLine L m) (H : Meridians.ComplexPoints.Comparison L m) (i : RootIndex.{u} m) :=
  (simultaneous_lift P H i).choose

end PurityModel
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
set_option maxRecDepth 4200
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical nonZeroDivisors
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity Function
universe u v

namespace PurityModel
open Polynomial
variable {L : Type u} [Field L] [NumberField L] {m p : ℕ} [NeZero m] [Fact p.Prime]
    (U : Base L m)

open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open BUFM.Singular BUFM.Singular.LocalSystem BUFM.Singular.Fermat
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {J W : Type u} [Fintype J] {β : AlgebraicClosure L →+* ℂ}
    {F : Frame m J W} {n a : ℕ}
    {A B : CoverOn (chosen L m)}

theorem rebase_turn {b c : L →+* ℂ} (e : b = c)
    (h₁ : IsCoveringMap (Point.project (B:=A) (b:=b) (Compass.roots m)))
    (h₂ : IsCoveringMap (Point.project (B:=A) (b:=c) (Compass.roots m)))
    (X : Type u)
    (l : X ≃ Cuts.Fibre (Point.project (B:=A) (b:=b) (Compass.roots m)) 0)
    (j : X → Cuts.Fibre (Point.project (B:=A) (b:=c) (Compass.roots m)) 0)
    (hj : ∀ x a, (l x).val.value a = (j x).val.value a)
    (i : RootIndex.{u} m) (x : X) :
    (partition.{u} m).meridian h₂ (Equiv.refl _) i (j x) =
      j ((partition.{u} m).meridian h₁ l i x) := by
  subst c
  exact (partition.{u} m).transport h₁ h₂ l (Equiv.refl _) id continuous_id
    (fun _ => rfl) j (fun x => Point.ext (hj x)) i x

abbrev analyticView (P : PointedLine L m) (β : AlgebraicClosure L →+* ℂ) (hm : 2 < m) :=
  Compass.standard P (Compass.analytic β m) hm

theorem turn_at_zero (P : PointedLine L m) (β : AlgebraicClosure L →+* ℂ) (hm : 2 < m)
    (i : RootIndex.{u} m) (x : (fibre (chosen L m)).obj A) :
    (partition.{u} m).meridian ((Compass.analytic_on (Compass.baseMap β) A).1)
      (Equiv.refl _) i (PencilCheck.complexZero β (P.paths.zero.atPoint A x)) =
      PencilCheck.complexZero β (P.paths.zero.atPoint A ((analyticView P β hm).realize.act i A x)) := by
  let H := analyticView P β hm
  exact rebase_turn (A := A) (Compass.position P (Compass.analytic β m) hm).ground_eq
    (H.covers A) _ _ (Equiv.ulift.symm.trans (H.origin A))
    (fun y => PencilCheck.complexZero β (P.paths.zero.atPoint A (Equiv.ulift.symm y)))
    (fun y => Compass.positioned P (Compass.analytic β m) hm A (Equiv.ulift.symm y)) i x.down
end PurityModel
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
set_option maxRecDepth 4200
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical nonZeroDivisors
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity Function
universe u v

namespace PurityModel
open Polynomial
variable {L : Type u} [Field L] [NumberField L] {m p : ℕ} [NeZero m] [Fact p.Prime]
    (U : Base L m)

open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open BUFM.Singular BUFM.Singular.LocalSystem BUFM.Singular.Fermat
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {J W : Type u} [Fintype J] {β : AlgebraicClosure L →+* ℂ}
    {F : Frame m J W} {n a : ℕ}
    {A B : CoverOn (chosen L m)}

theorem zero_inj (β : AlgebraicClosure L →+* ℂ) (A : CoverOn (chosen L m)) :
    Injective (PencilCheck.complexZero β (A := A)) := by
  letI := ((chosen L m).evaluate (initial L m)).toRingHom.toAlgebra
  intro x y h
  exact AlgHom.ext fun a => β.injective (congrArg
    (fun z : Cuts.Fibre (PencilCheck.complexProjection β A) 0 => z.val.value a) h)

def rotation (F : Frame m J W) (n : ℕ) (i : RootIndex.{u} m) :=
  (partition.{u} m).meridian (F.atlas.modCover n (m-3)) (PencilCheck.modBase F n) i

abbrev arithGroup (L : Type u) [Field L] (m : ℕ) [NeZero m] :=
  (chosen L m).Ω ≃ₐ[(chosen L m).R] (chosen L m).Ω

structure GaloisLevel (P : PointedLine L m) (β : AlgebraicClosure L →+* ℂ) (hm : 2 < m)
    (F : Frame m J W) (p : ℕ) [Fact p.Prime] (a : ℕ) where
  [finite : Finite (ModSheet (p^a) (Fibre m J) (m-3))]
  ρ : arithGroup L m →* Equiv.Perm (ModSheet (p^a) (Fibre m J) (m-3))
  extendible : admissible (chosen L m) p ρ
  turns : ∀ i, ρ (turn P (analyticView P β hm) i) = rotation F (p^a) i

variable {P : PointedLine L m} {hm : 2 < m} {X : Type u}
    {ρ : arithGroup L m →* Equiv.Perm X}

def genericMark (A : CoverOn (chosen L m)) (j : X ≃ A.atZero)
    (P : PointedLine L m) : X ≃ (A.A →ₐ[(chosen L m).R] (chosen L m).Ω) :=
  (j.trans (P.paths.fromZero A)).trans Equiv.ulift

def originMark (A : CoverOn (chosen L m))
    (j : X ≃ (A.A →ₐ[(chosen L m).R] (chosen L m).Ω))
    (P : PointedLine L m) : X ≃ A.atZero :=
  (j.trans Equiv.ulift.symm).trans (P.paths.zero.atPoint A)

theorem turn_formula {A : CoverOn (chosen L m)}
    (j : X ≃ (A.A →ₐ[(chosen L m).R] (chosen L m).Ω))
    (hj : ∀ (g : arithGroup L m) x a, j (ρ g x) a = g (j x a))
    (P : PointedLine L m) (β : AlgebraicClosure L →+* ℂ) (hm : 2 < m)
    (i : RootIndex.{u} m) (x : X) :
    (partition.{u} m).meridian ((Compass.analytic_on (Compass.baseMap β) A).1)
      (Equiv.refl _) i (PencilCheck.complexZero β (originMark A j P x)) =
      PencilCheck.complexZero β (originMark A j P (ρ (turn P (analyticView P β hm) i) x)) := by
  let H := analyticView P β hm
  let e := j.trans (Equiv.ulift.{u+1,u}).symm
  have h : e (ρ (turn P H i) x) = H.realize.act i A (e x) := by
    apply Equiv.ulift.injective
    exact AlgHom.ext fun a => (hj _ _ _).trans ((simultaneous_lift P H i).choose_spec A (e x) a)
  exact (turn_at_zero P β hm i (e x)).trans
    (congrArg (fun z => PencilCheck.complexZero β (P.paths.zero.atPoint A z)) h.symm)

end PurityModel
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
set_option maxRecDepth 4200
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical nonZeroDivisors
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity Function
universe u v

namespace PurityModel
open Polynomial
variable {L : Type u} [Field L] [NumberField L] {m p : ℕ} [NeZero m] [Fact p.Prime]
    (U : Base L m)

open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open BUFM.Singular BUFM.Singular.LocalSystem BUFM.Singular.Fermat
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {J W : Type u} [Fintype J] {β : AlgebraicClosure L →+* ℂ}
    {F : Frame m J W} {n a : ℕ}
    {A B : CoverOn (chosen L m)}

variable {P : PointedLine L m} {hm : 2 < m} {X : Type u}

def GaloisLevel.extend (C : GaloisLevel P β hm F p a) : PencilCheck.Level β F p a := by
  haveI := C.finite
  letI := (GroundLine.scalar (chosen L m) p).toAlgebra
  let D := C.extendible.realize.some
  let A := GroundLine.changeBase p (chosen L m) D.A
  refine { V := D.A
           comparison := originMark A D.η P
           loops := ?_ }
  intro i v
  have h := turn_formula (A := A) (ρ := C.ρ) D.η D.equivariant P β hm i v
  rw [C.turns] at h
  exact h

def induce (A : CoverOn (chosen L m))
    (j : X ≃ (A.A →ₐ[(chosen L m).R] (chosen L m).Ω)) : arithGroup L m →* Equiv.Perm X where
  toFun g := j.symm.permCongr (postcompose A.A g)
  map_one' := by ext v; change j.symm (j v) = v; exact j.symm_apply_apply v
  map_mul' g h := by
    ext v
    change j.symm (postcompose A.A g (postcompose A.A h (j v))) =
      j.symm (postcompose A.A g (j (j.symm _)))
    rw [Equiv.apply_symm_apply]
    rfl

theorem induce_formula (A : CoverOn (chosen L m))
    (j : X ≃ (A.A →ₐ[(chosen L m).R] (chosen L m).Ω))
    (g : arithGroup L m) (x : X) (a : A.A) :
    j (induce A j g x) a = g (j x a) := by
  change j (j.symm (postcompose A.A g (j x))) a = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem origin_generic (A : CoverOn (chosen L m)) (P : PointedLine L m)
    (j : X ≃ A.atZero) : originMark A (genericMark A j P) P = j := by
  ext v
  exact (P.paths.zero.atPoint A).apply_symm_apply (j v)

def actionOf (P : PointedLine L m) (hm : 2 < m) (C : PencilCheck.Level β F p a) :
    GaloisLevel P β hm F p a := by
  letI := (GroundLine.scalar (chosen L m) p).toAlgebra
  let A := GroundLine.changeBase p (chosen L m) C.V
  let j := genericMark A C.comparison P
  haveI := finite_fibre A
  let ρ := induce A j
  let D : modelType (chosen L m) p ρ :=
    { A := C.V
      η := j
      equivariant := induce_formula A j }
  refine { finite := Finite.of_injective j j.injective
           ρ := ρ
           extendible := D.admissible
           turns := ?_ }
  intro i
  apply Equiv.ext
  intro v
  apply C.comparison.injective
  apply zero_inj β A
  have h := turn_formula (A := A) (ρ := ρ) j (induce_formula A j) P β hm i v
  unfold j at h
  rw [origin_generic] at h
  exact h.symm.trans (C.loops i v)

end PurityModel
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
set_option maxRecDepth 4200
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical nonZeroDivisors
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity Function
universe u v

namespace PurityModel
open Polynomial
variable {L : Type u} [Field L] [NumberField L] {m p : ℕ} [NeZero m] [Fact p.Prime]
    (U : Base L m)

open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open BUFM.Singular BUFM.Singular.LocalSystem BUFM.Singular.Fermat
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {J W : Type u} [Fintype J] {β : AlgebraicClosure L →+* ℂ}
    {F : Frame m J W} {n a : ℕ}
    {A B : CoverOn (chosen L m)}

variable {P : PointedLine L m} {hm : 2 < m}

theorem actionOf_eq (D : GaloisLevel P β hm F p a) :
    (actionOf P hm D.extend).ρ = D.ρ := by
  letI := (GroundLine.scalar (chosen L m) p).toAlgebra
  haveI := D.finite
  let T := D.extendible.realize.some
  let A := GroundLine.changeBase p (chosen L m) T.A
  let j := genericMark A D.extend.comparison P
  have hj : j = T.η := by
    apply Equiv.ext
    intro x
    change Equiv.ulift (P.paths.fromZero A
        (P.paths.zero.atPoint A (Equiv.ulift.symm (T.η x)))) = T.η x
    exact congrArg Equiv.ulift ((P.paths.zero.atPoint A).symm_apply_apply _)
  change induce A j = D.ρ
  rw [hj]
  apply MonoidHom.ext
  intro g
  apply Equiv.ext
  intro x
  apply T.η.injective
  exact AlgHom.ext fun a => (induce_formula A T.η g x a).trans (T.equivariant g x a).symm

def GaloisLevels (P : PointedLine L m) (β : AlgebraicClosure L →+* ℂ) (hm : 2 < m)
    (F : Frame m J W) (p : ℕ) [Fact p.Prime] := ∀ a : ℕ, 0 < a → GaloisLevel P β hm F p a

def GaloisLevels.extend (D : GaloisLevels P β hm F p) : PencilCheck.Levels β F p :=
  fun a h => (D a h).extend

theorem all_from_action_iff (P : PointedLine L m) (hm : 2 < m) :
    Nonempty (GaloisLevels P β hm F p) ↔ Nonempty (PencilCheck.Levels β F p) :=
  ⟨fun ⟨D⟩ => ⟨D.extend⟩, fun ⟨D⟩ => ⟨fun a h => actionOf P hm (D a h)⟩⟩

end PurityModel
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end




end


-- PencilTaylorLevelResult
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
set_option maxRecDepth 4200
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical nonZeroDivisors
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity Function
universe u v

namespace PurityModel
open Polynomial
variable {L : Type u} [Field L] [NumberField L] {m p : ℕ} [NeZero m] [NeZero p]
    (U : Base L m)

open scoped NumberField

theorem maximal_nonzero (v : Ideal (OK L)) (hv : v.IsMaximal) : v ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hv (NumberField.RingOfIntegers.not_isField L)

theorem finite_residue (v : Ideal (OK L)) (hv : v.IsMaximal) : Finite (OK L ⧸ v) := by
  let Q : Ideal (𝓞 L) := v
  exact Q.finiteQuotientOfFreeOfNeBot (maximal_nonzero v hv)

theorem zero_valid (m p : ℕ) [NeZero m] (v : Ideal (OK L)) (_ : v.IsMaximal)
    (h : (OpenLine.denominator (OK L) m p).map (Ideal.Quotient.mk v) ≠ 0) :
    (OpenLine.denominator (OK L) m p).coeff 0 ∉ v := by
  intro hx
  rw [←Ideal.Quotient.eq_zero_iff_mem,coeff_zero_eq_eval_zero,OpenLine.denominator,
    eval_mul,eval_natCast,eval_sub,eval_pow,eval_X,zero_pow (NeZero.ne m),eval_one,
    zero_sub,mul_neg,mul_one,map_neg,map_natCast,neg_eq_zero] at hx
  apply h
  rw [OpenLine.denominator,Polynomial.map_mul,Polynomial.map_natCast]
  have ht := congrArg (C : (OK L ⧸ v) →+* (OK L ⧸ v)[X]) hx
  rw [map_natCast,map_zero] at ht
  rw [ht,zero_mul]

variable {U}

def taylorBounded (p : ℕ) [NeZero p] (A : CoverOn U) : Prop :=
  let F := FractionRing U.R
  let R := OpenLine.Base (OK L) m p
  letI := (GroundLine.scalar U p).toAlgebra
  letI : Algebra R F := inferInstance
  ∃ _ : Algebra F U.Ω, ∃ _ : IsScalarTower U.R F U.Ω, IsAlgClosure F U.Ω ∧
    Taylor.bounded R F U.R A.A U.Ω (Submonoid.powers (OpenLine.denominator (OK L) m p))

theorem taylor_iff (p : ℕ) [NeZero p] (A : CoverOn U) :
    taylorBounded p A ↔ verticallyGood p A := by
  rw [vertical_iff]
  obtain ⟨_,hΩ,h₀⟩ := Orbits.coordinate L U
  let F := FractionRing U.R
  let R := OpenLine.Base (OK L) m p
  haveI := domain L m p
  haveI := dedekind L
  letI := (GroundLine.scalar U p).toAlgebra
  letI := Algebra.compHom U.Ω (GroundLine.scalar U p)
  haveI : IsScalarTower R U.R F := inferInstance
  haveI : IsScalarTower R U.R U.Ω := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨hi,hlo⟩ := scalar U p
  haveI : IsFractionRing R F :=
    (Fractional.localization (B := U.R) (constantSet L m p)).descend hi
  haveI : IsLocalization (((OK L)⁰.map C).map (algebraMap (OK L)[X] R)) U.R := hlo
  haveI := finite_fibre A
  haveI : CharZero U.Ω := (RingHom.charZero_iff
    (FaithfulSMul.algebraMap_injective U.R U.Ω)).mp inferInstance
  suffices hw : ∀ [Algebra F U.Ω] [IsScalarTower U.R F U.Ω] [IsAlgClosure F U.Ω],
      Taylor.bounded R F U.R A.A U.Ω (Submonoid.powers (OpenLine.denominator (OK L) m p)) ↔
        admissible U p (postcompose (S:=U.R) (E:=U.Ω) A.A) by
    constructor
    · rintro ⟨_,_,_,h⟩
      exact hw.mp h
    · intro h
      obtain ⟨hA,ht,hg⟩ := Orbits.fraction (R:=U.R) (Ω:=U.Ω)
      exact ⟨hA,ht,hg, hw.mpr h⟩
  intro _ _ _
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap F U.Ω).injective).mpr inferInstance
  haveI := IsAlgClosure.isGalois F U.Ω
  haveI : IsScalarTower R F U.Ω := IsScalarTower.of_algebraMap_eq fun r =>
    IsScalarTower.algebraMap_apply U.R F U.Ω (GroundLine.scalar U p r)
  exact Taylor.bounded_iff (R:=R) (K:=F) (nonzero L m p)
    maximal_nonzero finite_residue (zero_valid m p)

end PurityModel
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
set_option maxRecDepth 4200
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical nonZeroDivisors
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity Function
universe u v

namespace PurityModel
open Polynomial
variable {L : Type u} [Field L] [NumberField L] {m p : ℕ} [NeZero m] [Fact p.Prime]
    (U : Base L m)

open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open BUFM.Singular BUFM.Singular.LocalSystem BUFM.Singular.Fermat
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {J W : Type u} [Fintype J] {β : AlgebraicClosure L →+* ℂ}
    {F : Frame m J W} {n a : ℕ}
    {A B : CoverOn (chosen L m)}

structure TaylorLevel (β : AlgebraicClosure L →+* ℂ) (F : Frame m J W)
    (p : ℕ) [Fact p.Prime] (a : ℕ) where
  cover : CoverOn (chosen L m)
  comparison : ModSheet (p^a) (Fibre m J) (m-3) ≃ cover.atZero
  loops : PencilCheck.equivariant β F (p^a) comparison
  expansion : taylorBounded p cover

def TaylorLevel.extend (T : TaylorLevel β F p a) : PencilCheck.Level β F p a :=
  (show RationalLevel β F p a from
    ⟨T.cover, T.comparison, T.loops, (taylor_iff p _).mp T.expansion⟩).extend

def TaylorLevels (β : AlgebraicClosure L →+* ℂ) (F : Frame m J W)
    (p : ℕ) [Fact p.Prime] := ∀ a : ℕ, 0 < a → TaylorLevel β F p a

def TaylorLevels.extend (T : TaylorLevels β F p) : PencilCheck.Levels β F p :=
  fun a h => (T a h).extend

theorem taylor_levels_iff :
    Nonempty (TaylorLevels β F p) ↔ Nonempty (PencilCheck.Levels β F p) := by
  refine ⟨fun ⟨T⟩ => ⟨T.extend⟩,?_⟩
  rintro ⟨C⟩
  refine ⟨fun a h => ?_⟩
  let T := restrict (C a h)
  exact ⟨T.cover,T.comparison,T.loops,(taylor_iff p _).mpr T.inertia⟩

end PurityModel
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end



end


-- PencilRHMarking
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

open Module
variable {A : CoverOn (chosen L m)} {e : L →+* ℂ} (β : AlgebraicClosure L →+* ℂ)
    (b : Basis X (chosen L m).R A.A)

theorem over (x : Point e A) (z : ℂ) (h : x.coord = z) (hz : z^m ≠ 1)
    (r : (chosen L m).R) :
    x.value (algebraMap (chosen L m).R A.A r) = Coords.value m _ e z hz r := by
  have hc (a : L) : (x.value.comp (algebraMap (chosen L m).R A.A))
      (algebraMap L[X] (chosen L m).R (Polynomial.C a)) = e a := by
    have he : algebraMap L[X] (chosen L m).R (Polynomial.C a) =
        algebraMap L (chosen L m).R a :=
      (IsScalarTower.algebraMap_apply L L[X] (chosen L m).R a).symm
    rw [he]
    exact x.over a
  exact DFunLike.congr_fun (Coords.value_of m _ e z hz _ hc h) r

theorem injective : Injective (PencilCheck.complexZero β (A:=A)) := by
  intro i j h
  apply (A.coordinate (initial L m)).injective
  apply Subtype.ext
  apply AlgHom.ext
  intro z
  exact β.injective (congrArg (fun y => y.val.value z) h)

theorem rational (h : Fibres.Split
    (Fibres.table b (Coords.value m (chosen L m).R (RingHom.id L) 0 (initial L m)))) :
    ∃ j : X → A.atZero,
      (∀ x i, (PencilCheck.complexZero β (j x)).val.value (b i) = Fibres.delta x i) ∧
      ∀ x r, (A.coordinate (initial L m) (j x)).val r ∈
        Set.range (algebraMap L (AlgebraicClosure L)) := by
  obtain ⟨φ,hφ,hd,-,-⟩ := Fibres.point_mark _ _ h
  let a := algebraMap L (AlgebraicClosure L)
  let g (x : X) : A.A →ₐ[L] AlgebraicClosure L := {
    a.comp (φ x) with
    commutes' := by
      intro y
      change a (φ x (algebraMap (chosen L m).R A.A
        (algebraMap L (chosen L m).R y))) = a y
      have he : algebraMap L[X] (chosen L m).R (Polynomial.C y) =
          algebraMap L (chosen L m).R y :=
        (IsScalarTower.algebraMap_apply L L[X] (chosen L m).R y).symm
      rw [hφ,←he,Coords.value_poly,Polynomial.eval₂_C]
      rfl }
  have he (x : X) : g x (algebraMap (chosen L m).R A.A
      (algebraMap L[X] (chosen L m).R Polynomial.X)) = a 0 := by
    change a (φ x (algebraMap (chosen L m).R A.A
      (algebraMap L[X] (chosen L m).R Polynomial.X))) = _
    rw [hφ,Coords.value_poly,Polynomial.eval₂_X]
  let j := fun x => (A.coordinate (initial L m)).symm ⟨g x,he x⟩
  refine ⟨j,?_,?_⟩
  · intro x i
    change β ((A.coordinate (initial L m) ((A.coordinate (initial L m)).symm ⟨g x,he x⟩)).val
      (b i)) = _
    rw [Equiv.apply_symm_apply]
    change β (a (φ x (b i))) = _
    rw [hd]
    simp only [Fibres.delta]
    split <;> simp
  · intro x r
    unfold j
    rw [Equiv.apply_symm_apply]
    exact ⟨_,rfl⟩

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

open Module
variable {A : CoverOn (chosen L m)} {e : L →+* ℂ} (β : AlgebraicClosure L →+* ℂ)
    (b : Basis X (chosen L m).R A.A)

abbrev CPoint (β : AlgebraicClosure L →+* ℂ) (A : CoverOn (chosen L m)) :=
  Cuts.Fibre (PencilCheck.complexProjection β A) 0

def RationalMark (j : X ≃ A.atZero) : Prop :=
  ∀ x r, (A.coordinate (initial L m) (j x)).val r ∈
    Set.range (algebraMap L (AlgebraicClosure L))

theorem marked (h : Fibres.Split
    (Fibres.table b (Coords.value m (chosen L m).R (RingHom.id L) 0 (initial L m)))) :
    ∃ j : X ≃ A.atZero, RationalMark j ∧
      (∀ x i, (PencilCheck.complexZero β (j x)).val.value (b i) = Fibres.delta x i) ∧
      Bijective (PencilCheck.complexZero β (A:=A)) := by
  obtain ⟨j,hj,hk⟩ := rational β b h
  let f := fun x => PencilCheck.complexZero β (j x)
  let ρ := Coords.value m (chosen L m).R (Compass.baseMap β) 0 (Coords.origin m _)
  have hc (x : CPoint β A) (r : (chosen L m).R) :
      x.val.value (algebraMap (chosen L m).R A.A r) = ρ r :=
    over x.val 0 x.prop (Coords.origin m _) r
  have hs : Fibres.Split (Fibres.table b ρ) := by
    apply Fibres.split_iff.mpr
    intro i
    have he := Fibres.char_sol b _ _ (hc (f i))
    rw [show (fun j => (f i).val.value (b j)) = Fibres.delta i from funext (hj i)] at he
    exact he
  have hi : Injective j := by
    intro i k e
    apply Fibres.delta_inj ℂ
    funext t
    rw [←hj,←hj,e]
  have hf : Surjective f := by
    intro z
    obtain ⟨i,hi⟩ := Fibres.all_delta hs (Fibres.char_sol b _ _ (hc z))
    refine ⟨i,Subtype.ext (Point.ext fun r => ?_)⟩
    exact DFunLike.congr_fun (Fibres.char_ext b (hc (f i)) (hc z)
      (fun t => (hj i t).trans (congrFun hi t).symm)) r
  have hj' : Surjective j := by
    intro z
    obtain ⟨i,h⟩ := hf (PencilCheck.complexZero β z)
    exact ⟨i,injective β h⟩
  refine ⟨Equiv.ofBijective j ⟨hi,hj'⟩,hk,hj,injective β,?_⟩
  intro z
  obtain ⟨i,h⟩ := hf z
  exact ⟨j i,h⟩

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

open Module
variable {A : CoverOn (chosen L m)} {e : L →+* ℂ} (β : AlgebraicClosure L →+* ℂ)
    (b : Basis X (chosen L m).R A.A)

variable (m) in
def angle (i : RootIndex.{u} m) : Index m := rootIndex m _ (Compass.roots _ i)

theorem numbers (j : Index m) : ∃ i : RootIndex.{u} m, angle m i = j := by
  have h : j.val ∈ Set.range (Compass.ray.{u} m) := by
    by_contra hn
    exact regularValues.{u} m j.val hn (pow_index j)
  obtain ⟨i,hi⟩ := h
  exact ⟨i,Subtype.ext hi⟩

def indexEquiv (m : ℕ) [NeZero m] : RootIndex.{u} m ≃ Index m :=
  Equiv.ofBijective (angle m)
    ⟨fun _ _ h => (Compass.separated m).1 (congrArg Subtype.val h),numbers⟩

abbrev C (m : ℕ) [NeZero m] := (partition.{u} m).central
abbrev D (i : RootIndex.{u} m) := (partition.{u} m).outer i

theorem center (z : C.{u} m) (i : Index m) :
    (z.val/i.val).re < 1 ∨ (z.val/i.val).im ≠ 0 := by
  obtain ⟨j,rfl⟩ := numbers.{u} i
  exact z.prop j

theorem horizon (i : RootIndex.{u} m) : D i ∈ 𝓝 (cross (angle m i) 0) := by
  apply ((partition.{u} m).side i).opened.mem_nhds
  change (2 + ((0:ℝ):ℂ) * Complex.I) * Compass.ray m i ∈ Radial.cone _ _
  simpa using (Compass.separated m).axis (r:=2) one_lt_two i

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

open Module
variable {A : CoverOn (chosen L m)} {e : L →+* ℂ} (β : AlgebraicClosure L →+* ℂ)
    (b : Basis X (chosen L m).R A.A)

abbrev Law (m : ℕ) (X : Type u) := ∀ z : ℂ, z^m ≠ 1 → Fibres.Table X ℂ

structure Read (m : ℕ) {X : Type u} [Fintype X] (t : Law m X) (E : Set ℂ) (f : E → X → ℂ) :
    Prop where
  continuous : Continuous f
  sol : ∀ (z : E) (hz : z.val ^ m ≠ 1), Fibres.Solution (t z.val hz) (f z)

def Connection (t : Law m X) (i : RootIndex.{u} m) (x y : X) : Prop :=
  ∃ (f : C.{u} m → X → ℂ) (g : D i → X → ℂ) (h : C.{u} m → X → ℂ),
    Read m t _ f ∧ Read m t _ g ∧ Read m t _ h ∧
    f ⟨0,(partition.{u} m).base⟩ = Fibres.delta x ∧
    h ⟨0,(partition.{u} m).base⟩ = Fibres.delta y ∧
    (∀ z : (partition.{u} m).lower i, g ⟨z.val,((partition.{u} m).lower_subset i z.prop).2⟩ =
      f ⟨z.val,((partition.{u} m).lower_subset i z.prop).1⟩) ∧
    ∀ z : (partition.{u} m).upper i, g ⟨z.val,((partition.{u} m).upper_subset i z.prop).2⟩ =
      h ⟨z.val,((partition.{u} m).upper_subset i z.prop).1⟩

def actual : Law m X :=
  fun z hz => Fibres.table b (Coords.value m _ (Compass.baseMap β) z hz)

def row {E : Set ℂ} (s : Sheet (PencilCheck.complexProjection β A) E) :
    E → X → ℂ := fun z i => (s.f z).value (b i)

theorem reading {E : Set ℂ} (s : Sheet (PencilCheck.complexProjection β A) E) :
    Read m (actual β b) _ (row β b s) := by
  refine ⟨continuous_pi fun i => (Point.at_element (b i)).comp s.f.continuous,?_⟩
  intro z hz
  exact Fibres.char_sol b _ _ (over _ _ (s.over z) _)

def Acts (j : X ≃ A.atZero) (k : RootIndex.{u} m → X → X) : Prop :=
  ∀ i x, (partition.{u} m).meridian ((Compass.analytic_on (Compass.baseMap β) A).1)
    (Equiv.refl _) i (PencilCheck.complexZero β (j x)) =
      PencilCheck.complexZero β (j (k i x))

theorem acts_conn (j : X ≃ A.atZero)
    (hj : ∀ x i, (PencilCheck.complexZero β (j x)).val.value (b i) = Fibres.delta x i)
    {k : RootIndex.{u} m → X → X} (hc : Acts β j k) (i : RootIndex.{u} m) (x : X) :
    Connection (actual β b) i x (k i x) := by
  let P := partition.{u} m
  let hp := (Compass.analytic_on (Compass.baseMap β) A).1
  let u (a : X) := P.mark hp (Equiv.refl _) (PencilCheck.complexZero β (j a))
  obtain ⟨v,h₁,h₂⟩ := (P.meridian_iff hp (Equiv.refl _) i _ _).mp (hc i x)
  have at_zero (a : X) : row β b (u a) ⟨0,P.base⟩ = Fibres.delta a := by
    funext y
    unfold row u
    rw [P.at_origin]
    exact hj a y
  refine ⟨_,_,_,reading β b (u x),reading β b v,reading β b (u (k i x)),
    at_zero _,at_zero _,?_,?_⟩
  · intro z
    exact congrArg (fun t => fun a => t.value (b a)) (h₁.everywhere hp
      (P.below i).isPreconnected (P.lower_subset i) z).symm
  · intro z
    exact congrArg (fun t => fun a => t.value (b a)) (h₂.everywhere hp
      (P.above i).isPreconnected (P.upper_subset i) z).symm

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

open Module
variable {A : CoverOn (chosen L m)} {e : L →+* ℂ} (β : AlgebraicClosure L →+* ℂ)
    (b : Basis X (chosen L m).R A.A)

theorem action (h : Fibres.Split
    (Fibres.table b (Coords.value m (chosen L m).R (RingHom.id L) 0 (initial L m)))) :
    ∃ (k : RootIndex.{u} m → X → X) (j : X ≃ A.atZero),
      RationalMark j ∧ Acts β j k ∧ ∀ i x, Connection (actual β b) i x (k i x) := by
  obtain ⟨j,hj,he,hf⟩ := marked β b h
  let E := j.trans (Equiv.ofBijective (PencilCheck.complexZero β (A:=A)) hf)
  let ρ := (partition.{u} m).meridian ((Compass.analytic_on (Compass.baseMap β) A).1)
    (Equiv.refl _)
  let k i x := E.symm (ρ i (E x))
  have hk : Acts β j k := fun i x => (E.apply_symm_apply (ρ i (E x))).symm
  exact ⟨k,j,hj,hk,acts_conn β b j he hk⟩

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end


end


-- PencilRHMeridians
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

open Module
variable {σ : Index m → Equiv.Perm X} {Z : Finset ℂ} {S U : Type u}
    [CommRing S] [Algebra (Polynomial (Coeff Z)) S]
    [IsLocalization.Away ((Polynomial.X : Polynomial (Coeff Z))^m-1) S]
    [CommRing U] [Algebra S U] {b : Basis X S U}
    (P : Template σ Z S U b)

def special (m : ℕ) [NeZero m] (b : Basis X S U)
    (α : Coeff Z →+* ℂ) [IsLocalization.Away ((Polynomial.X : Polynomial (Coeff Z))^m-1) S] :
    Law m X := fun z hz => Fibres.table b (Coords.value m S α z hz)

variable (α : ℕ → Coeff Z →+* ℂ)

theorem gather {E : Set ℂ} (he : Patch (baseSet.{u} m) E)
    {g : ℕ → E → X → ℂ} (h : ∀ n, Read m (special m b (α n)) E (g n)) :
    Template.Sections m b α E g :=
  ⟨fun z => regularValues.{u} m z.val (he.inside z.prop),fun n => (h n).continuous,
    fun n z => (h n).sol z _⟩

include P in
theorem eventually_same
    (ha : ∀ x, Tendsto (fun n => α n x) atTop (𝓝 (x:ℂ)))
    (k : ℕ → RootIndex.{u} m → X → X)
    (hk : ∀ n i x, Connection (special m b (α n)) i x (k n i x)) :
    ∀ᶠ n in atTop, ∀ i x, k n i x = σ (angle m i) x := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun x => ?_
  choose f g h hf hg hh hs he hl hu using fun n => hk n i x
  let F := partition.{u} m
  letI : SimplyConnectedSpace (C.{u} m) := F.main.simply
  refine P.cycle α ha center F.base _ (horizon i) x (fun n => k n i x)
    (gather α F.main hf) (gather α (F.side i) hg) (gather α F.main hh)
    hs he ?_ ?_
  · intro z hz
    have e : z.val ∈ F.lower i := ⟨z.prop,hz⟩
    exact ⟨(F.lower_subset i e).1,fun n => hl n ⟨z.val,e⟩⟩
  · intro z hz
    have e : z.val ∈ F.upper i := ⟨z.prop,hz⟩
    exact ⟨(F.upper_subset i e).1,fun n => hu n ⟨z.val,e⟩⟩

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

open Module
variable {σ : Index m → Equiv.Perm X} {Z : Finset ℂ} {S U : Type u}
    [CommRing S] [Algebra (Polynomial (Coeff Z)) S]
    [IsLocalization.Away ((Polynomial.X : Polynomial (Coeff Z))^m-1) S]
    [CommRing U] [Algebra S U] {b : Basis X S U}
    (P : Template σ Z S U b)

variable [Algebra.FormallyEtale S U]

theorem extends_base (e : L →+* ℂ) :
    ∃ β : AlgebraicClosure L →+* ℂ, Compass.baseMap β = e := by
  letI := e.toAlgebra
  let j : AlgebraicClosure L →ₐ[L] ℂ := IsAlgClosed.lift
  exact ⟨j.toRingHom,RingHom.ext fun x => j.commutes x⟩

include P in
theorem realizeOne (e : L →+* ℂ) (f : Coeff Z →+* L) :
    ∃ (k : RootIndex.{u} m → X → X) (β : AlgebraicClosure L →+* ℂ)
      (A : CoverOn (chosen L m)) (j : X ≃ A.atZero),
      Compass.baseMap β = e ∧ RationalMark j ∧ Acts β j k ∧
      ∀ i x, Connection (special m b (e.comp f)) i x (k i x) := by
  obtain ⟨β,rfl⟩ := extends_base e
  obtain ⟨B,_,_,_,_,_,b₀,h₀,h₁⟩ := P.specialize (chosen L m).R (Compass.baseMap β) f
  let A : CoverOn (chosen L m) := ⟨B⟩
  obtain ⟨k,j,hj,hk,hc⟩ := action (A:=A) β b₀ h₀
  have he : actual (A:=A) β b₀ = special m b ((Compass.baseMap β).comp f) :=
    funext fun z => funext (h₁ z)
  rw [he] at hc
  exact ⟨k,β,A,j,rfl,hj,hk,hc⟩

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical Topology
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.RH BUFM.PoleProof.RH.Cover.Radial Function Filter Set
universe u v
namespace Realization
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine.SeparateLevels
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

def HasAction (β : AlgebraicClosure L →+* ℂ) (K : IntermediateField L (AlgebraicClosure L))
    (k : RootIndex.{u} m → X → X) : Prop :=
  ∃ _ : NumberField K, ∃ (e : AlgebraicClosure K →+* ℂ)
      (A : CoverOn (chosen K m)) (j : X ≃ A.atZero),
    Compass.baseMap e = β.comp K.val.toRingHom ∧ RationalMark j ∧ Acts e j k

theorem meridians (β : AlgebraicClosure L →+* ℂ) (τ : RootIndex.{u} m → Equiv.Perm X) :
    ∃ K : IntermediateField L (AlgebraicClosure L), FiniteDimensional L K ∧
      HasAction β K (fun i x => τ i x) := by
  let σ := fun i => τ ((indexEquiv m).symm i)
  obtain ⟨Z,S,_,_,_,U,_,_,he,b,⟨P⟩⟩ := template σ
  obtain ⟨K,hK,f,hf⟩ := Numbers.sequence L β Z
  let e (n : ℕ) := β.comp (K n).val.toRingHom
  let α := fun n => (e n).comp (f n)
  have hn (n : ℕ) : ∃ k : RootIndex.{u} m → X → X, HasAction β (K n) k ∧
      ∀ i x, Connection (special m b (α n)) i x (k i x) := by
    letI : FiniteDimensional L (K n) := hK n
    letI : NumberField (K n) := NumberField.of_module_finite L _
    obtain ⟨k,e',A,j,h₀,h₁,h₂,h₃⟩ := realizeOne P (e n) (f n)
    exact ⟨k,⟨inferInstance,e',A,j,h₀,h₁,h₂⟩,h₃⟩
  choose k hk hc using hn
  obtain ⟨n,hn⟩ := (eventually_same P α hf k hc).exists
  have heq : k n = fun i x => τ i x := by
    funext i x
    rw [hn]
    change τ ((indexEquiv m).symm ((indexEquiv m) i)) x = _
    rw [Equiv.symm_apply_apply]
  exact ⟨K n,hK n,heq ▸ hk n⟩

end Realization
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end


end
