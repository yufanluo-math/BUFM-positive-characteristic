import CoreBatch18132
import PencilOrigin
import CoreBatch18162
import ChInfinite
import CoreBatch10707
import CoreBatch19250
import CoreBatch19274


-- PencilOdd
section



/-! The two arithmetic sheaf requirements with the Fermat family and the
pole comparison supplied. The arithmetic assertions are unchanged. -/
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 4400000

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle

inductive ArithmeticOddData (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves

    (atTwo : Hypersurface.Charts.RelativePencil (OK L) D.m 2 → ∃ (Y₀ : PencilCheck.Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U 2),
        let C₀ := Y₀.cover.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        PencilCheck.compatible (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddMapsOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c)
    (atSplit :
      let hC := BUFM.PoleProof.origin (oddDegree D).le (slot_count (admissible D e).injective)
        hz (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective
      ∃ b : ℕ,
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      Hypersurface.Charts.RelativePencil (OK L) D.m ℓ →
      ∃ (Y₀ : PencilCheck.Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U ℓ),
        let C₀ := Y₀.cover.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        PencilCheck.compatible (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddMapsOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c ∧
        oddStalkSingle Ω ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ ((hC.origin).marked (slot_count (admissible D e).injective)) c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def ArithmeticOdd (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      ArithmeticOddData T hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e


theorem ArithmeticOdd.restore {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : ArithmeticOdd hF hD T H) :
    PencilCheckOddReduced hF hD T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  have h₂ := (oddDegree D).le
  have hc := slot_count (admissible D e).injective
  exact .sheaves t ⟨BUFM.PoleProof.gradedTerms h₂ hc N,BUFM.PoleProof.gradedSequence h₂ hc N,
    BUFM.PoleProof.action h₂ hc N,BUFM.PoleProof.origin h₂ hc hz
       (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective,w⟩



end CharacterPair
end BUFM.PositiveBG
end

end


-- PencilRestoreOdd
section




/-! The odd pencil using diagonal commutation and linearity only at split Frobenius. -/
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 4400000

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle

inductive SplitOddData (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves

    (atTwo : Hypersurface.Charts.RelativePencil (OK L) D.m 2 → ∃ (Y₀ : PencilCheck.Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U 2),
        let C₀ := Y₀.cover.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BUFM.PoleProof.Fermat.tests (oddOrigin hD D e)
          (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddMapsOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c)
    (atSplit :
      let hC := BUFM.PoleProof.origin (oddDegree D).le (slot_count (admissible D e).injective)
        hz (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective
      ∃ b : ℕ,
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      Hypersurface.Charts.RelativePencil (OK L) D.m ℓ →
      ∃ (Y₀ : PencilCheck.Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U ℓ),
        let C₀ := Y₀.cover.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BUFM.PoleProof.Fermat.tests (oddOrigin hD D e)
          (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddMapsOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c ∧
        oddStalkSingle Ω ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ ((hC.origin).marked (slot_count (admissible D e).injective)) c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def SplitOdd (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      SplitOddData T hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e



set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 920000

theorem SplitOdd.restore {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : SplitOdd hF hD T H) :
    PencilCheckOddReduced hF hD T H := by
  apply ArithmeticOdd.restore
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  let Y := oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)
  let o := BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd
  have hc : Chebotarev L := (BUFM.Theorem13.chebotarev L).quotients
  refine .sheaves ?_ ?_
  · intro h
    obtain ⟨Y₀,he,ht,hu⟩ := t h
    have hp : ¬ 2 ∣ D.m := by have ho := D.odd; rw [Nat.odd_iff] at ho; omega
    let C₀ := Y₀.cover.betti (oddOrigin hD D e) o
    exact ⟨Y₀,BUFM.PoleProof.Fermat.odd_compatible Q hz (oddOrigin hD D e) Y C₀ o
      hc hr hn d hp rfl rfl ht he,ht,hu⟩
  obtain ⟨b,hb⟩ := w
  refine ⟨b,?_⟩
  intro ℓ hℓ hb' h₁ h₂ h
  obtain ⟨Y₀,he,ht,hu⟩ := hb ℓ hb' h₁ h₂ h
  have hp : ¬ ℓ ∣ D.m := by
    intro hd
    have hf := hℓ.out.one_lt
    have := Nat.le_of_dvd (show 0 < ℓ-1 by omega) (hd.trans h₂)
    omega
  let C₀ := Y₀.cover.betti (oddOrigin hD D e) o
  exact ⟨Y₀,BUFM.PoleProof.Fermat.odd_compatible Q hz (oddOrigin hD D e) Y C₀ o
    hc hr hn d hp rfl rfl ht he,ht,hu⟩



end CharacterPair
end BUFM.PositiveBG
end

end


-- PencilAssembleOdd
section



/-! The arithmetic action at zero is a prescribed permutation. -/
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 4400000

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle

inductive ExplicitOddData (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves

    (atTwo : Hypersurface.Charts.RelativePencil (OK L) D.m 2 → ∃ (Y₀ : PencilCheck.Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U 2),
        let C₀ := Y₀.cover.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BUFM.PoleProof.Fermat.oddExplicit Q hz (oddOrigin hD D e)
          (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c)
    (atSplit :
      let hC := BUFM.PoleProof.origin (oddDegree D).le (slot_count (admissible D e).injective)
        hz (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective
      ∃ b : ℕ,
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      Hypersurface.Charts.RelativePencil (OK L) D.m ℓ →
      ∃ (Y₀ : PencilCheck.Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U ℓ),
        let C₀ := Y₀.cover.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BUFM.PoleProof.Fermat.oddExplicit Q hz (oddOrigin hD D e)
          (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c ∧
        oddStalkSingle Ω ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ ((hC.origin).marked (slot_count (admissible D e).injective)) c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def ExplicitOdd (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      ExplicitOddData T hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e



set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 920000

theorem ExplicitOdd.restore {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : ExplicitOdd hF hD T H) :
    PencilCheckOddReduced hF hD T H := by
  apply SplitOdd.restore
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  let Y := oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)
  let o := BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd
  have hc : Chebotarev L := (BUFM.Theorem13.chebotarev L).quotients
  have hv := markedRotations e hz Y.projective (oddIndex e) Y.U
    (oddMark_normalization hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) Y.agrees
  refine .sheaves ?_ ?_
  · intro h
    obtain ⟨Y₀,he,hu⟩ := t h
    have hp : ¬ 2 ∣ D.m := by have ho := D.odd; rw [Nat.odd_iff] at ho; omega
    let C₀ := Y₀.cover.betti (oddOrigin hD D e) o
    obtain ⟨hs',c⟩ := BUFM.PoleProof.Fermat.odd_assemble Q hz (oddOrigin hD D e) Y C₀ o
      hc hr hn d hp hv he
    exact ⟨Y₀,hs',BUFM.PoleProof.Fermat.odd_geometric Q hz (oddOrigin hD D e) Y C₀ o
      hr d hp he c (hu c),hu⟩
  obtain ⟨b,hb⟩ := w
  refine ⟨b,?_⟩
  intro ℓ hℓ hb' h₁ h₂ h
  obtain ⟨Y₀,he,hu⟩ := hb ℓ hb' h₁ h₂ h
  have hp : ¬ ℓ ∣ D.m := by
    intro hd
    have hf := hℓ.out.one_lt
    have := Nat.le_of_dvd (show 0 < ℓ-1 by omega) (hd.trans h₂)
    omega
  let C₀ := Y₀.cover.betti (oddOrigin hD D e) o
  obtain ⟨hs',c⟩ := BUFM.PoleProof.Fermat.odd_assemble Q hz (oddOrigin hD D e) Y C₀ o
    hc hr hn d hp hv he
  exact ⟨Y₀,hs',BUFM.PoleProof.Fermat.odd_geometric Q hz (oddOrigin hD D e) Y C₀ o
    hr d hp he c (hu c).1,hu⟩



end CharacterPair
end BUFM.PositiveBG
end

end


-- PencilHodgeModel
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open Ground Ground.Projective
open RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    {m : ℕ} [NeZero m] {s : ι → ZMod m} (h₂ : 2 ≤ m)
    (hc : Fintype.card (Slots s) = m) (j : N →+* K) {x : K} (hx : x^m ≠ 1)

def coordinatesAt :
    letI := (atSection j hx).toAlgebra
    (K ⊗[Line N m] (family h₂ hc N).V) ≃ₗ[K] (Characters (Slots s) m → K) :=
  letI := (atSection j hx).toAlgebra
  extend K (coordinates (grade h₂ hc) (spectrum N) (symmetry s N).subtype)

theorem actionAt :
    letI := (atSection j hx).toAlgebra
    ∀ z v t, coordinatesAt h₂ hc j hx (((family h₂ hc N).ρ z).baseChange K v) t =
      Diamond.value (label j t.val) z.val * coordinatesAt h₂ hc j hx v t := by
  letI := (atSection j hx).toAlgebra
  intro z v t
  let U := coordinates (grade h₂ hc) (spectrum N) (symmetry s N).subtype
  have h := extend_line K U ((family h₂ hc N).ρ z) t (spectrum N t z.val)
    (fun y ↦ full_coordinates _ _ _ z.val y t) v
  have e : algebraMap (Line N m) K (spectrum N t z.val) = Diamond.value (label j t.val) z.val :=
    DFunLike.congr_fun (at_base j hx) (Diamond.value (label (RingHom.id N) t.val) z.val)
  rw [e] at h
  exact h

theorem degreeAt :
    letI := (atSection j hx).toAlgebra
    ∀ i v t, coordinatesAt h₂ hc j hx (((family h₂ hc N).d i).baseChange K v) t =
      if i = Ground.index t then coordinatesAt h₂ hc j hx v t else 0 := by
  letI := (atSection j hx).toAlgebra
  intro i v t
  let U := coordinates (grade h₂ hc) (spectrum N) (symmetry s N).subtype
  refine extend_projection K U ((family h₂ hc N).d i) t _ ?_ v
  intro y
  have e := projection_coordinates (grade h₂ hc) (spectrum N)
    (symmetry s N).subtype i y t
  rw [grade_index] at e
  exact e

end HodgeColumn
end BUFM.PoleProof
end

end


-- PencilHodgeOdd
section




set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)
omit [DecidableEq ι] [NumberField N] in
theorem count : Fintype.card (Characters (Slots (labels D e)) D.m) = Fintype.card O.W := by
  let j : N →+* Cplx.{u} := std.symm.toRingHom.comp O.j
  have hd := label_bijective (α:=Slots (labels D e)) j (anchor_primitive hz)
  have hm := O.ranks.multiplicities hd Characters.val all_survivors
  obtain ⟨U,L,hU,hL,_⟩ := hm.matrices (hd.injective.comp (fun _ _ h ↦ Characters.ext h))
  have eU : toLin' U ∘ₗ toLin' L = LinearMap.id := by rw [←toLin'_mul,hU,toLin'_one]
  have eL : toLin' L ∘ₗ toLin' U = LinearMap.id := by rw [←toLin'_mul,hL,toLin'_one]
  have h := (LinearEquiv.ofLinear (toLin' U) (toLin' L) eU eL).finrank_eq
  simpa only [finrank_pi] using h

def galois (a : stabilizer s) : Matrix O.W O.W C.C :=
  ((emb C).comp (algebraMap ℚ_[p] (TateFixed.A p))).mapMatrix
    ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (ρ (atEmbedding s a)))

def weightFrame : Prop :=
  ∃ B : Basis (Characters (Slots (labels D e)) D.m) C.C (O.W → C.C),
    (∀ (z : symmetry (labels D e) N) t,
      (Int.castRingHom C.C).mapMatrix (O.a z.val) *ᵥ B t =
        valuesOnK C s (Diamond.value (label (algebraMap N K) t.val) z.val) • B t) ∧
    ∀ (a : stabilizer s) t, galois O ρ C s a *ᵥ (TateFixed.operation C a.val ∘ B t) =
      Inertial.factor C a.val (-Ground.index t) • B t

/-- Comparison on homogeneous numerators in the Jacobian ring of the
actual smooth fibre. Only annihilation of partial derivatives, spanning,
equivariance, and the pole-order comparison are required. -/
def residues (x : K) : Prop :=
  letI := (valuesOnK C s).toAlgebra
  ∃ U : ∀ q : ℕ, MvPolynomial.homogeneousSubmodule (Slots (labels D e)) K (q*D.m) →ₗ[K] (O.W → C.C),
    Sand.Descends x U ∧ Sand.Spans U ∧
    (∀ (z : symmetry (labels D e) N) q, q ≤ D.m-2 → ∀ P Q,
      Q.val = Residue.substitute (Sand.scaleAt (algebraMap N K) z.val) P.val →
      (Int.castRingHom C.C).mapMatrix (O.a z.val) *ᵥ U q P = U q Q) ∧
    ∀ (a : stabilizer s) q, q ≤ D.m-2 → ∀ P, galois O ρ C s a *ᵥ
      (TateFixed.operation C a.val ∘ U q P) =
      Inertial.factor C a.val (-((D.m:ℤ)-2-q)) • U q P

include hx in
theorem frame_of_residues (h : residues O ρ C s x) : weightFrame O ρ C s := by
  letI := (valuesOnK C s).toAlgebra
  obtain ⟨U,hd,hs,hz',hg⟩ := h
  have hm := slot_count (admissible D e).injective
  obtain ⟨B,hB⟩ := Sand.period_basis hm U hx hd hs (count O)
  refine ⟨B,?_,?_⟩
  · intro z t
    rw [hB]
    exact Sand.period_scale hm U (algebraMap N K) z.val z.property _ (hz' z) t
  intro a t
  rw [hB]
  exact Sand.period_tate hm U _ (TateFixed.operation C a.val).toRingHom
    (fun r ↦ Inertial.factor C a.val (-r)) (hg a) t
theorem point_hodge (h₂ : 2 ≤ D.m)
    (hc : Fintype.card (Slots (labels D e)) = D.m)
    (Y : Relative (labels D e) N)
    (hY : Y.C = family h₂ hc N) (h : weightFrame O ρ C s) :
    IntegralStalk.pointHodge O ρ Y hx C s := by
  letI := (atSection (algebraMap N K) hx).toAlgebra
  letI := (valuesOnK C s).toAlgebra
  obtain ⟨B,hd,hg⟩ := h
  let T := coordinatesAt h₂ hc (algebraMap N K) hx
  unfold IntegralStalk.pointHodge
  dsimp only
  rw [hY]
  refine ⟨period T B,?_,?_⟩
  · intro z v
    exact equivariant T B _ _ _ (actionAt h₂ hc (algebraMap N K) hx z) (hd z) v
  intro a j v
  exact tate T B (galois O ρ C s a) (TateFixed.operation C a.val).toRingHom
    (fun r ↦ Inertial.factor C a.val (-r)) Ground.index
    (fixes_values C s a) (hg a) _ (degreeAt h₂ hc (algebraMap N K) hx) j v



end HodgeColumn
end BUFM.PoleProof
end

end


-- PencilSectionPeriod
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace Section

variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    (w : I → ℤ)

def levels (E : Type u) [Field E] (j : ℤ) : Submodule E (I → E) where
  carrier x := ∀ i, w i < j → x i = 0
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hx hy i hi ↦ by rw [Pi.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' := fun _ _ hx i hi ↦ by rw [Pi.smul_apply,hx i hi,smul_zero]

variable (L : (W → E) ≃ₗ[E] (V → E)) (T : (V → E) ≃ₗ[E] (I → E))

def steps (j : ℤ) : Submodule E (W → E) :=
  (levels w E j).comap (L.trans T).toLinearMap

theorem mem_steps {j : ℤ} {x : W → E} :
    x ∈ steps w L T j ↔ ∀ i, w i < j → T (L x) i = 0 := Iff.rfl

theorem decreasing : Antitone (steps w L T) := by
  intro j k h x hx i hi
  exact hx i (hi.trans_le h)

def point (g : A →+* E) (B : HodgeAction H V A) (j : ℤ) :
    steps w L T j →ₗ[E] LinearMap.range (g.mapMatrix (B.d j)).mulVecLin :=
  (g.mapMatrix (B.d j)).mulVecLin.rangeRestrict.comp
    (L.toLinearMap.comp (steps w L T j).subtype)

variable (hg : ∀ j y i, T (g.mapMatrix (B.d j) *ᵥ y) i = if j = w i then T y i else 0)
include hg

theorem point_surjective (j : ℤ) : Surjective (point w L T g B j) := by
  rintro ⟨y,⟨x,rfl⟩⟩
  refine ⟨⟨L.symm (g.mapMatrix (B.d j) *ᵥ x),?_⟩,?_⟩
  · rw [mem_steps]
    intro i hi
    rw [L.apply_symm_apply,hg,if_neg (by omega)]
  apply Subtype.ext
  change g.mapMatrix (B.d j) *ᵥ L (L.symm _) = g.mapMatrix (B.d j) *ᵥ x
  rw [L.apply_symm_apply,mulVec_mulVec,← _root_.map_mul,B.square]

theorem point_kernel (j : ℤ) :
    Filtered.nextPart (steps w L T) j = LinearMap.ker (point w L T g B j) := by
  ext x
  rw [LinearMap.mem_ker,Subtype.ext_iff]
  change x.val ∈ steps w L T (j+1) ↔ g.mapMatrix (B.d j) *ᵥ L x.val = 0
  rw [mem_steps,← T.injective.eq_iff,map_zero,funext_iff]
  simp only [hg,Pi.zero_apply]
  constructor
  · intro h i
    split
    · exact h _ (by omega)
    rfl
  intro h i hi
  by_cases he : j = w i
  · simpa only [he,if_pos] using h i
  exact x.prop i (by omega)

variable (ha : ∀ z x, L (a z *ᵥ x) = g.mapMatrix (B.a z) *ᵥ L x)
include ha

theorem stable (j : ℤ) (z : H) (x : W → E) (hx : x ∈ steps w L T j) :
    a z *ᵥ x ∈ steps w L T j := by
  rw [mem_steps] at hx ⊢
  intro i hi
  have hzero : g.mapMatrix (B.d (w i)) *ᵥ L x = 0 := by
    apply T.injective
    rw [map_zero]
    funext k
    rw [hg,Pi.zero_apply]
    split
    · exact hx _ (by omega)
    rfl
  have h' := hg (w i) (g.mapMatrix (B.a z) *ᵥ L x) i
  rw [if_pos rfl] at h'
  rw [ha,← h',
    mulVec_mulVec,← _root_.map_mul,B.comm,_root_.map_mul,← mulVec_mulVec,hzero,mulVec_zero,
    map_zero,Pi.zero_apply]

def comparison : Filtered.Comparison a B g where
  fil := steps w L T
  decreasing := decreasing w L T
  stable := stable w L T hg ha
  graded j := (Submodule.quotEquivOfEq _ _ (point_kernel w L T hg j)).trans
    ((point w L T g B j).quotKerEquivOfSurjective (point_surjective w L T hg j))
  natural := by
    intro j z x hx
    change g.mapMatrix (B.d j) *ᵥ L (a z *ᵥ x) =
      g.mapMatrix (B.a z) *ᵥ (g.mapMatrix (B.d j) *ᵥ L x)
    rw [ha,mulVec_mulVec,mulVec_mulVec,← _root_.map_mul,← _root_.map_mul,B.comm]

end Section
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace Section

open TensorProduct
variable {K R D I : Type u} [Field K] [CommRing R] [Field D] [Fintype I] [DecidableEq I]
    {k : Type} [Field k] [Algebra k R] [Algebra K R] [Algebra K D]

section
variable {l : Type v} [Field l] [Algebra l R]
    {R' : Type u} [CommRing R'] [Algebra l R']

def coord (l : Type v) [Field l] (R : Type u) [CommRing R] [Algebra l R] (I : Type u)
    [Fintype I] [DecidableEq I] :
    (R ⊗[l] (I → l)) ≃ₗ[R] (I → R) := piScalarRight l R R I

theorem coord_tmul (a : R) (v : I → l) (i : I) :
    coord l R I (a ⊗ₜ[l] v) i = algebraMap l R (v i) * a := by
  simp only [coord,piScalarRight_apply,piScalarRightHom_tmul,Algebra.smul_def]

theorem expansion (x : R ⊗[l] (I → l)) :
    (∑ i, coord l R I x i ⊗ₜ[l] Pi.single i (1:l)) = x := by
  apply (coord l R I).injective
  rw [map_sum]
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · rw [coord_tmul,Pi.single_eq_same,_root_.map_one,one_mul]
  · intro i _ h
    rw [coord_tmul,Pi.single_eq_of_ne (Ne.symm h),_root_.map_zero,zero_mul]
  exact fun h ↦ (h (mem_univ _)).elim

end
section
variable {l : Type} [Field l] [Algebra l R] {R' : Type u} [CommRing R'] [Algebra l R']

theorem coord_component (x : R ⊗[l] (I → l)) (i : I) :
    coord l R I x i = Trivialization.component R (LinearMap.proj i) x := by
  induction x with
  | zero => simp
  | tmul a v => rw [coord_tmul,component_tmul]; rfl
  | add x y hx hy => rw [map_add,map_add,Pi.add_apply,hx,hy]

theorem coord_push (j : R →ₐ[l] R') (x : R ⊗[l] (I → l)) (i : I) :
    coord l R' I (push j x) i = j (coord l R I x i) := by
  rw [coord_component,coord_component,component_push]

theorem tensor_step [Algebra l D] {Λ : ℤ → Set D} {a : ℤ} (ho : Subring D) (t : D)
    (hs : Λ a = {x | t^(-a) * x ∈ ho})
    (h : ∀ z, algebraMap l D z ∈ ho) (x : D ⊗[l] (I → l)) :
    Trivialization.step Λ a x ↔ ∀ i, coord l D I x i ∈ Λ a := by
  constructor
  · intro hx i
    rw [coord_component]
    exact hx _
  intro hx f
  rw [hs] at hx ⊢
  rw [← expansion x,map_sum,Set.mem_setOf_eq,Finset.mul_sum]
  refine ho.sum_mem fun i _ ↦ ?_
  rw [component_tmul,mul_left_comm]
  exact ho.mul_mem (h _) (hx _)
end

end Section
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace Section

open TensorProduct
variable {K R D I : Type u} [Field K] [CommRing R] [Field D] [Fintype I] [DecidableEq I]
    {k : Type} [Field k] [Algebra k R] [Algebra K R] [Algebra K D]

variable {w : I → ℤ}
    (j : K →ₐ[K] D) (O : Subring D) (t : D) (ht : t ≠ 0) (ht' : t ∈ O)
    {Λ : ℤ → Set D} (hΛ : ∀ a, Λ a = {x | t^(-a) * x ∈ O})
    (hK : ∀ z, algebraMap K D z ∈ O)

theorem coord_scalar (y : K ⊗[K] (I → K)) (i : I) :
    coord K D I (push j y) i = algebraMap K D (TensorProduct.lid K (I → K) y i) := by
  induction y with
  | zero => simp [push]
  | tmul b v =>
    have hj : j b = algebraMap K D b := j.commutes b
    rw [push, TensorProduct.map_tmul,AlgHom.toLinearMap_apply,LinearMap.id_apply,
      lid_tmul,coord_tmul, Pi.smul_apply,smul_eq_mul,_root_.map_mul,hj,mul_comm]
  | add a b ha hb =>
    unfold push at *
    rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,ha,hb,_root_.map_add]

include ht ht' hΛ hK in
theorem input_step (w : I → ℤ) (a : ℤ) (x : D ⊗[K] (I → K)) :
    x ∈ periodStep j Λ (extendSteps (levels w K)) a ↔
      ∀ i, coord K D I x i ∈ Λ (a-w i) := by
  constructor
  · intro hx i
    rw [hΛ,Set.mem_setOf_eq]
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n,b,hb,v,hv,rfl⟩ := hy
      rw [map_smul,Pi.smul_apply,smul_eq_mul,coord_scalar]
      by_cases h : w i < n
      · have he : TensorProduct.lid K (I → K) v i = 0 := hv i h
        rw [he,_root_.map_zero,mul_zero,mul_zero]
        exact O.zero_mem
      have h₀ : (w i - n).toNat = (w i - n : ℤ) := by omega
      have e : t ^ (-(a-w i)) = t ^ (-(a-n)) * t ^ (w i - n).toNat := by
        rw [← zpow_natCast,h₀,← zpow_add₀ ht]
        congr 1
        ring
      rw [e,mul_mul_mul_comm]
      rw [hΛ,Set.mem_setOf_eq] at hb
      exact O.mul_mem hb (O.mul_mem (O.pow_mem ht' _) (hK _))
    | zero => rw [map_zero,Pi.zero_apply,mul_zero];exact O.zero_mem
    | add x y _ _ hx hy =>
      rw [map_add,Pi.add_apply,mul_add]
      exact O.add_mem hx hy
    | smul c x _ hx =>
      rw [← IsScalarTower.algebraMap_smul D c x,map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm]
      exact O.mul_mem (hK _) hx
  intro h
  rw [← expansion x]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ?_
  refine ⟨w i,_,h i,(1:K) ⊗ₜ[K] Pi.single i (1:K),?_,?_⟩
  · intro k hk
    change TensorProduct.lid K (I → K) (_ ⊗ₜ[K] _) k = _
    rw [lid_tmul,one_smul,Pi.single_eq_of_ne (show k ≠ i from fun e ↦ by subst k; omega)]
  rw [push,TensorProduct.map_tmul,AlgHom.toLinearMap_apply,_root_.map_one,LinearMap.id_apply,
    TensorProduct.smul_tmul',smul_eq_mul,mul_one]

end Section
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace Section

open TensorProduct
variable {K R D I : Type u} [Field K] [CommRing R] [Field D] [Fintype I] [DecidableEq I]
    {k : Type} [Field k] [Algebra k R] [Algebra K R] [Algebra K D]

variable (τ : I → Rˣ)

def twist : (I → R) ≃ₗ[R] (I → R) where
  toFun x i := (τ i).val * x i
  invFun x i := ((τ i)⁻¹).val * x i
  map_add' x y := funext fun i ↦ mul_add _ _ _
  map_smul' c x := funext fun i ↦ mul_left_comm _ _ _
  left_inv x := funext fun i ↦ by dsimp;rw [← mul_assoc,Units.inv_mul,one_mul]
  right_inv x := funext fun i ↦ by dsimp;rw [← mul_assoc,Units.mul_inv,one_mul]

def columns (K : Type u) [Field K] [Algebra K R] (k : Type) [Field k] [Algebra k R] :
    (R ⊗[K] (I → K)) ≃ₗ[R] (R ⊗[k] (I → k)) :=
  (coord K R I).trans ((twist τ).trans (coord k R I).symm)

theorem column (x : R ⊗[K] (I → K)) (i : I) :
    coord k R I (columns τ K k x) i = (τ i).val * coord K R I x i := by
  rw [columns,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem frobenius (φ : R →ₐ[k] R) (hφ : ∀ z, φ (algebraMap K R z) = algebraMap K R z)
    {b : I → K} (hτ : ∀ i, φ (τ i).val = algebraMap K R (b i) * (τ i).val)
    (x : I → K) :
    value (columns τ K k) (diagonal b *ᵥ x) = push φ (value (columns τ K k) x) := by
  apply (coord k R I).injective
  funext i
  rw [coord_push,value,value,column,column,coord_tmul,coord_tmul,
    mulVec_diagonal,_root_.map_mul,_root_.map_mul,mul_one,mul_one,hφ,hτ]
  ring

theorem column_over (i : R →ₐ[K] D) (x : D ⊗[K] (I → K)) (r : I) :
    letI := scalarRing i k
    coord k D I (InvariantBasis.scalarExtension i (columns τ K k) x) r =
      i (τ r).val * coord K D I x r := by
  letI := scalarRing i k
  induction x with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,hx,hy,mul_add]
  | tmul a x =>
    have h : a ⊗ₜ[K] x = a • push i ((1:R) ⊗ₜ[K] x) := by
      rw [push,TensorProduct.map_tmul,AlgHom.toLinearMap_apply,_root_.map_one,
        LinearMap.id_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    conv_lhs => rw [h]
    rw [map_smul,InvariantBasis.scalarExtension_push,map_smul,Pi.smul_apply,smul_eq_mul,
      coord_push,column,coord_tmul,coord_tmul,mul_one]
    change a * i ((τ r).val * algebraMap K R (x r)) = _
    rw [_root_.map_mul,i.commutes]
    ring

theorem filtration (i : R →ₐ[K] D) (j : K →ₐ[K] D)
    (O : Subring D) (t : D) (ht : t ≠ 0) (ht' : t ∈ O)
    (hK : ∀ z, algebraMap K D z ∈ O)
    (hk : ∀ z, i (algebraMap k R z) ∈ O)
    {Λ : ℤ → Set D} (hΛ : ∀ a, Λ a = {x | t^(-a) * x ∈ O})
    (w : I → ℤ)
    (hτ : ∀ r, ∃ z : D, i (τ r).val = z * t ^ w r ∧ z ∈ O ∧ z⁻¹ ∈ O)
    (a : ℤ) (x : D ⊗[K] (I → K)) :
    letI := scalarRing i k
    x ∈ periodStep j Λ (extendSteps (levels w K)) a ↔
      Trivialization.step Λ a (InvariantBasis.scalarExtension i (columns τ K k) x) := by
  letI := scalarRing i k
  rw [input_step j O t ht ht' hΛ hK,tensor_step O t (hΛ a) (l:=k) hk]
  refine forall_congr' fun r ↦ ?_
  obtain ⟨z,hz,hu,hu'⟩ := hτ r
  have hn : z ≠ 0 := by
    intro e
    rw [e,zero_mul] at hz
    exact (isUnit_iff_ne_zero.mp ((τ r).isUnit.map i)) hz
  rw [column_over,hz,hΛ,hΛ, Set.mem_setOf_eq,Set.mem_setOf_eq,
    show -(a-w r) = -a+w r by ring,zpow_add₀ ht]
  generalize coord K D I x r = y
  constructor
  · intro h
    rw [show t ^ (-a) * (z * t ^ w r * y) = z * (t ^ (-a) * t ^ w r * y) by ring]
    exact O.mul_mem hu h
  intro h
  have he : z⁻¹ * (t ^ (-a) * (z * t ^ w r * y)) = t ^ (-a) * t ^ w r * y := by
    rw [mul_left_comm,← mul_assoc z⁻¹,← mul_assoc z⁻¹,inv_mul_cancel₀ hn,one_mul,mul_assoc]
  rw [← he]
  exact O.mul_mem hu' h

end Section
end BUFM.PoleProof
end



end


-- PencilSectionGeometry
section




set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace Section

open AtCoefficient.PrimitiveDescent
variable {p m : ℕ} [Fact p.Prime] [NeZero m]
    {J L N ι : Type u} [Fintype J] [Field L] [Field N] [Fintype ι]
    (b : PrimeField.{u} p →+* L) (f : N →+* L) (hs : m ∣ p-1)

include hs in
theorem scalar_of_finite (x : Lˣ) (hx : x^m = 1) :
    ∃ z : (PrimeField.{u} p)ˣ, b z.val = x.val := by
  obtain ⟨a,ha⟩ := AtCoefficient.split_primitive hs
  let j := (AtCoefficient.PrimitiveDescent.down.{u} p).symm.toRingHom.comp
    (algebraMap ℤ_[p] ℚ_[p])
  have hi : Injective j := (AtCoefficient.PrimitiveDescent.down p).symm.injective.comp
    (IsFractionRing.injective _ _)
  have h := ha.map_of_injective (f:=j) hi
  obtain ⟨k,_,hk⟩ := (h.map_of_injective b.injective).eq_pow_of_pow_eq_one
    (show x.val ^ m = 1 by rw [← Units.val_pow_eq_pow_val,hx,Units.val_one])
  exact ⟨(Units.mk0 _ (h.ne_zero (NeZero.ne m))) ^ k, by
    rw [Units.val_pow_eq_pow_val,_root_.map_pow];exact hk⟩

include hs in
theorem lift_character (t : Characters J m) :
    ∃ χ : (J → rootsOfUnity m N) →* (PrimeField.{u} p)ˣ,
      ∀ z, b (χ z).val = Diamond.value (label f t.val) z := by
  have hz (z : J → rootsOfUnity m N) : z^m = 1 := by
    funext i
    rw [Pi.pow_apply]
    exact Subtype.ext (z i).property
  choose y hy using fun z ↦ scalar_of_finite b hs (label f t.val z)
    (by rw [← _root_.map_pow,hz,_root_.map_one])
  refine ⟨⟨⟨y,?_⟩,?_⟩,hy⟩
  · apply Units.ext
    apply b.injective
    rw [hy,Units.val_one,_root_.map_one,Units.val_one,_root_.map_one]
  intro x z
  change y (x*z) = y x * y z
  apply Units.ext
  apply b.injective
  rw [hy,Units.val_mul,_root_.map_mul b,hy,hy,_root_.map_mul,Units.val_mul]

def character (t : Characters J m) :=
  (lift_character b f hs t).choose

theorem character_eq (t : Characters J m) (z : J → rootsOfUnity m N) :
    b (character b f hs t z).val = Diamond.value (label f t.val) z :=
  (lift_character b f hs t).choose_spec z

end Section
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace Section

variable {A E H V W I : Type u} [CommRing A] [Field E] [CommGroup H]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {a : H →* Matrix W W E} {B : HodgeAction H V A} {g : A →+* E}
    (w : I → ℤ)

variable (χ : I → H →* Eˣ)

def rep : H →* Matrix I I E where
  toFun z := diagonal fun i ↦ (χ i z).val
  map_one' := by simp only [_root_.map_one,Units.val_one,diagonal_one]
  map_mul' x y := by simp only [_root_.map_mul,Units.val_mul,diagonal_mul_diagonal]

def gradedModel : HodgeAction H I E where
  a := rep χ
  d j := diagonal fun i ↦ if j = w i then 1 else 0
  square j := by
    rw [diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    split <;> simp
  comm j z := by
    change diagonal _ * diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp only [mul_comm]

def gradedComparison :
    Filtered.Comparison (rep χ) (gradedModel w χ) (RingHom.id E) :=
  comparison w (LinearEquiv.refl _ _) (LinearEquiv.refl _ _)
    (fun j y i ↦ by
      change (diagonal (fun i ↦ if j = w i then (1:E) else 0) *ᵥ y) i = if j = w i then y i else 0
      rw [mulVec_diagonal]
      split <;> simp) (fun _ _ ↦ rfl)

theorem graded_fil : (gradedComparison w χ).fil = levels w E := by
  funext j
  ext x
  rfl

end Section
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace Section

open AtCoefficient.PrimitiveDescent
attribute [local instance] PeriodField.fieldBase
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B}
    {I : Type u} [Fintype I] [DecidableEq I]
    (P : PeriodField.{u} D) (W : P.Parameter)

theorem rational (τ : I → (ULift.{u} B.R)ˣ)
    (w : I → ℤ) (b : I → PrimeField.{u} p)
    (hφ : ∀ r, onPeriodRing D (τ r).val =
      RationalPoint.constants p (ULift.{u} B.R) (b r) * (τ r).val)
    (hτ : ∀ r, ∃ z : P.Y, crystalline P (τ r).val = z * W.t ^ w r ∧ z ∈ W.O ∧ z⁻¹ ∈ W.O) :
    RationalPoint.single P W (diagonal b) (levels w (PrimeField.{u} p)) := by
  letI := RationalPoint.base P
  letI := RationalPoint.scalars.{u} B
  letI : Module (PrimeField.{u} p) (ULift.{u} B.R) := Algebra.toModule
  refine ⟨I → ℚ_[p],inferInstance,inferInstance,inferInstance,columns τ _ _,?_,?_⟩
  · exact Section.frobenius τ (onPeriodRing D) (fun z ↦ (onPeriodRing D).commutes (AtCoefficient.PrimitiveDescent.down p z)) hφ
  exact Section.filtration τ (RationalPoint.embedding P) (RationalPoint.localMap P)
    W.O.toSubring W.t W.nz W.positive
    (fun z ↦ by
      change crystalline P (algebraMap ℚ_[p] _ (AtCoefficient.PrimitiveDescent.down p z)) ∈ W.O
      rw [(crystalline P).commutes]
      exact W.O.algebraMap_mem _)
    (fun z ↦ by
      change crystalline P (algebraMap ℚ_[p] _ z) ∈ W.O
      rw [(crystalline P).commutes]
      exact W.O.algebraMap_mem _)
    (fun _ ↦ rfl) w hτ

def rationalValue (u : ℤ_[p]ˣ) (k : ℤ) : PrimeField.{u} p :=
  (AtCoefficient.PrimitiveDescent.down p).symm (Ordinary.eigenvalue u k.toNat)

theorem rationalValue_ne (u : ℤ_[p]ˣ) (k : ℤ) : rationalValue.{u} u k ≠ 0 := by
  have hp : (p:ℚ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact (map_ne_zero _).mpr (mul_ne_zero (u.isUnit.map (algebraMap _ _)).ne_zero
    (pow_ne_zero _ hp))

attribute [local instance] Ground.LogField.base

theorem rational_tate (Ω : Ground.Rings.{u}) (H : Ω.base.rings.BaseLaws)
    (hu : Ordinary.eigenUnits Ω p)
    (w : I → ℤ) (hw : ∀ i, 0 ≤ w i) (u : I → ℤ_[p]ˣ) :
    RationalPoint.single (Ω.family.field p) (Ω.family.order p)
      (diagonal fun i ↦ rationalValue.{u} (u i) (w i)) (levels w _) := by
  let Z := Ω.base.rings
  let X := Ω.atPrime p
  choose b hb _ hz hz' using hu
  let d := fun i ↦ b (u i) * (Z.t p)^(w i).toNat
  let τ : I → (ULift.{u} (Z.cris p).R)ˣ :=
    fun i ↦ Units.map ULift.ringEquiv.symm.toMonoidHom (d i)
  refine rational X.period X.parameter τ w _ ?_ ?_
  · intro r
    have h := Ordinary.tate_eigen (p:=p) (D:=Z.periods.log p) (t:=Z.t p) (b:=b (u r)) (d:=(w r).toNat) (H.tate p).frobenius (hb (u r))
    change ULift.up (Z.φ p (d r).val) = ULift.up
      (algebraMap ℚ_[p] _ (AtCoefficient.PrimitiveDescent.down p (rationalValue (u r) (w r))) *
        (d r).val)
    rw [rationalValue,RingEquiv.apply_symm_apply]
    exact congrArg ULift.up h
  intro r
  refine ⟨X.V.ι (b (u r)).val,?_,hz _,?_⟩
  · change X.V.inclusion (Polynomial.C (ULift.up (d r).val)) =
      X.V.ι (b (u r)).val * (X.V.ι (Z.t p).val)^w r
    rw [X.V.constant_copy,← Int.toNat_of_nonneg (hw r),zpow_natCast]
    simp only [d,Int.toNat_natCast,Units.val_mul,Units.val_pow_eq_pow_val,
      _root_.map_mul,_root_.map_pow]
  have he : X.V.ι ((b (u r))⁻¹).val = (X.V.ι (b (u r)).val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← _root_.map_mul,Units.inv_mul,_root_.map_one]
  rw [← he]
  exact hz' _



end Section
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace Section

open AtCoefficient.PrimitiveDescent
variable {p m : ℕ} [Fact p.Prime] [NeZero m]
    {J L N ι : Type u} [Fintype J] [Field L] [Field N] [Fintype ι]
    (b : PrimeField.{u} p →+* L) (f : N →+* L) (hs : m ∣ p-1)

variable [DecidableEq ι] {s : ι → ZMod m} (hc : Fintype.card (Slots s) = m)
    (h₂ : 2 ≤ m) {Ω : Ground.Rings.{u}} (H : Ω.base.rings.BaseLaws)
    (hu : Ordinary.eigenUnits Ω p)
    (u : Characters (Slots s) m → ℤ_[p]ˣ)

def crystal : SingleCrystal Ω p s N where
  W := Characters (Slots s) m
  a := rep (character b f hs)
  φ := diagonal fun t ↦ rationalValue (u t) (Ground.index t)
  invertible := by
    rw [Matrix.isUnit_diagonal,isUnit_iff_exists_inv]
    refine ⟨fun t ↦ (rationalValue (u t) (Ground.index t))⁻¹,?_⟩
    exact funext fun t ↦ mul_inv_cancel₀ (rationalValue_ne (u t) (Ground.index t))
  commute := by
    intro z
    change diagonal _ * diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp only [mul_comm]
  J := Characters (Slots s) m
  U := gradedModel Ground.index (character b f hs)
  comparison := gradedComparison Ground.index (character b f hs)
  periods := by
    rw [graded_fil]
    refine rational_tate Ω H hu Ground.index ?_ u
    intro t
    rw [← grade_index h₂ hc]
    exact Int.natCast_nonneg _

theorem match_zero :
    (crystal b f hs hc h₂ H hu u).compared.localMatch b f (action h₂ hc N) := by
  letI := (atZero N m).toAlgebra
  letI := f.toAlgebra
  letI := b.toAlgebra
  let I := Characters (Slots s) m
  let W : (I → PrimeField.{u} p) ≃ₗ[PrimeField.{u} p] (I → PrimeField.{u} p) :=
    LinearEquiv.refl _ _
  let R := compare h₂ hc N L
  let U := extend L W
  refine ⟨U.trans R.symm,?_,?_⟩
  · intro z x
    apply R.injective
    rw [LinearEquiv.trans_apply,R.apply_symm_apply]
    funext t
    have h := compare_action h₂ hc (E:=L) z (R.symm (U x)) t
    change U (((rep (character b f hs (J:=Slots s)) z).mulVecLin).baseChange L x) t =
      R (Ground.Projective.FermatRank.ScalarChange.change (action h₂ hc N) L z (R.symm (U x))) t
    rw [h,R.apply_symm_apply]
    refine (extend_line L W _ t (character b f hs t z).val
      (fun y ↦ mulVec_diagonal _ y t) x).trans ?_
    exact congrArg (· * U x t) (character_eq b f hs t z)
  intro k x
  apply R.injective
  rw [LinearEquiv.trans_apply,R.apply_symm_apply]
  funext t
  have h := compare_degree h₂ hc (E:=L) k (R.symm (U x)) t
  change U (((gradedModel Ground.index (character b f hs (J:=Slots s))).d k).mulVecLin.baseChange L x) t =
    R ((((family h₂ hc N).d k).baseChange N).baseChange L (R.symm (U x))) t
  rw [h,R.apply_symm_apply]
  refine extend_projection L W _ t _ ?_ x
  intro y
  change (diagonal (fun i ↦ if k = Ground.index i then (1:PrimeField.{u} p) else 0) *ᵥ y) t = _
  rw [mulVec_diagonal]
  split <;> simp [W]


end Section
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace Section

variable {A L V I W : Type u} [CommRing A] [Field L] [AddCommGroup V] [Module A V]
    [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] (g : A →+* L)
    (B : Basis W A V) (U : V ≃ₗ[A] (I → A)) (f : Module.End A V)

def decode : letI := g.toAlgebra
    (W → L) ≃ₗ[L] (L ⊗[A] V) :=
  letI := g.toAlgebra
  (Algebra.TensorProduct.basis L B).equivFun.symm

theorem decode_apply (x : W → L) :
    letI := g.toAlgebra
    decode g B (g.mapMatrix (LinearMap.toMatrix B B f) *ᵥ x) =
      f.baseChange L (decode g B x) := by
  letI := g.toAlgebra
  let b := Algebra.TensorProduct.basis L B
  have h (y : L ⊗[A] V) : g.mapMatrix (LinearMap.toMatrix B B f) *ᵥ b.equivFun y =
      b.equivFun (f.baseChange L y) := by
    change (LinearMap.toMatrix B B f).map (algebraMap A L) *ᵥ _ = _
    rw [← LinearMap.toMatrix_baseChange]
    exact LinearMap.toMatrix_mulVec_repr b b _ _
  change b.equivFun.symm _ = f.baseChange L (b.equivFun.symm _)
  rw [LinearEquiv.symm_apply_eq,← h,b.equivFun.apply_symm_apply]

def encode : (W → L) ≃ₗ[L] (I → L) :=
  letI := g.toAlgebra
  (decode g B).trans (extend L U)

theorem encode_apply (x : W → L) (i : I) (a : A) (h : ∀ y, U (f y) i = a * U y i) :
    encode g B U (g.mapMatrix (LinearMap.toMatrix B B f) *ᵥ x) i =
      g a * encode g B U x i := by
  letI := g.toAlgebra
  rw [encode,LinearEquiv.trans_apply,decode_apply]
  exact extend_line L U f i a h _

theorem encode_project (x : W → L) (i : I) (p : Prop) [Decidable p]
    (h : ∀ y, U (f y) i = if p then U y i else 0) :
    encode g B U (g.mapMatrix (LinearMap.toMatrix B B f) *ᵥ x) i =
      if p then encode g B U x i else 0 := by
  letI := g.toAlgebra
  rw [encode,LinearEquiv.trans_apply,decode_apply]
  exact extend_projection L U f i p h _

end Section
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace Section

open Sand MvPolynomial
variable {W J L : Type u} [Field L] [CharZero L] [Fintype W] [Fintype J]
    {m q : ℕ} [NeZero m]
    (U : ∀ q : ℕ, homogeneousSubmodule J L (q*m) →ₗ[L] (W → L))
    (T : Basis (Characters J m) L (W → L))
    {x : L} (hx : x^m ≠ 1) (hd : Sand.Descends x U)
    (hm : Fintype.card J = m) (he : ∀ z, T z = period hm U z)

def pieces (j : ℤ) : Submodule L (W → L) :=
  (levels Ground.index L j).comap T.equivFun.toLinearMap

def poleFiltration (j : ℤ) : Submodule L (W → L) :=
  Submodule.span L {x | ∃ q ≤ m-2, j ≤ (m:ℤ)-2-q ∧ ∃ P, U q P = x}

theorem basis_mem (z : Characters J m) {j : ℤ} (h : j ≤ Ground.index z) :
    T z ∈ pieces T j := by
  intro i hi
  change T.equivFun (T z) i = 0
  have hn : i ≠ z := by intro e;subst i; omega
  simp [Basis.equivFun_apply,hn,Ne.symm hn]

include hm he in
theorem pieces_le (j : ℤ) : pieces T j ≤ poleFiltration U j := by
  intro y hy
  rw [← T.equivFun.symm_apply_apply y,Basis.equivFun_symm_apply]
  refine Submodule.sum_mem _ fun z _ ↦ ?_
  by_cases hz : Ground.index z < j
  · rw [show T.equivFun y z = 0 from hy z hz,zero_smul]
    exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨_,(poleDegree_spec hm z).1,by rw [← (poleDegree_spec hm z).2.2];omega,
    monomialClass L (term hm z),(he z).symm⟩

include hm he hd hx in
theorem layers_le {j : ℤ} (hq : q ≤ m-2) (hj : j ≤ (m:ℤ)-2-q)
    (P : homogeneousSubmodule J L (q*m)) : U q P ∈ pieces T j := by
  let C := Sand.coordinates m q x (J:=J)
  let Q := ∑ z : Terms J m q, C P z • monomialClass L z
  have he' : C Q = C P := by
    dsimp only [Q,C]
    rw [map_sum]
    funext z
    simp only [map_smul,coordinates_basis,Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
    simp [smul_eq_mul]
  have hc : IsUnit (m:L) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne m))
  have hu := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hx))
  have hp : (P-Q).val ∈ gradient J m x :=
    (coordinates_kernel x hm hu hc (P-Q)).mp (show C (P-Q) = 0 by rw [map_sub,he',sub_self])
  have h := hd q hq (P-Q) hp
  rw [map_sub,sub_eq_zero] at h
  rw [h]
  dsimp only [Q]
  rw [map_sum]
  refine Submodule.sum_mem _ fun z _ ↦ ?_
  have hq' : poleDegree hm z.val = q :=
    Nat.eq_of_mul_eq_mul_right (NeZero.pos m) ((poleDegree_spec hm z.val).2.1.symm.trans z.prop)
  rw [map_smul,← period_at hm U z,← he]
  refine Submodule.smul_mem _ _ (basis_mem T _ ?_)
  rw [(poleDegree_spec hm z.val).2.2,hq']
  exact hj

include hm he hd hx in
theorem realizes : pieces T = poleFiltration U := by
  funext j
  refine le_antisymm (pieces_le U T hm he _) (Submodule.span_le.mpr ?_)
  rintro _ ⟨q,hq,hj,P,rfl⟩
  exact layers_le U T hx hd hm he hq hj _

end Section
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace Section

variable {W V K L N ι : Type u} [Field K] [Field L] [Field N] [Algebra N K]
    [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {m : ℕ} [NeZero m] {s : ι → ZMod m}
    (hc : Fintype.card (Slots s) = m) (h₂ : 2 ≤ m)
    (A : (symmetry s N) →* Matrix W W L)
    (B : Basis V (Line N m) (family h₂ hc N).V)
    (f : K →+* L) {x : K} (hx : x^m ≠ 1)
    (T : Basis (Characters (Slots s) m) L (W → L))


theorem real_section (z : symmetry s N) (y : V → L) (i : Characters (Slots s) m) :
    encode (f.comp (atSection (algebraMap N K) hx)) B (coordinates (grade h₂ hc) (spectrum N) (symmetry s N).subtype) ((f.comp (atSection (algebraMap N K) hx)).mapMatrix (((family h₂ hc N).matrices B).a z) *ᵥ y) i =
      Diamond.value (label (f.comp (algebraMap N K)) i.val) z.val * encode (f.comp (atSection (algebraMap N K) hx)) B (coordinates (grade h₂ hc) (spectrum N) (symmetry s N).subtype) y i := by
  have h := encode_apply (f.comp (atSection (algebraMap N K) hx)) B (coordinates (grade h₂ hc) (spectrum N) (symmetry s N).subtype) ((family h₂ hc N).ρ z) y i (spectrum N i z.val)
    (fun v ↦ full_coordinates _ _ _ z.val v i)
  have he : (f.comp (atSection (algebraMap N K) hx)) (spectrum N i z.val) = Diamond.value (label (f.comp (algebraMap N K)) i.val) z.val :=
    congrArg f (DFunLike.congr_fun (at_base (algebraMap N K) hx)
      (Diamond.value (label (RingHom.id N) i.val) z.val))
  rw [he] at h
  exact h

theorem grade_section (j : ℤ) (y : V → L) (i : Characters (Slots s) m) :
    encode (f.comp (atSection (algebraMap N K) hx)) B (coordinates (grade h₂ hc) (spectrum N) (symmetry s N).subtype) ((f.comp (atSection (algebraMap N K) hx)).mapMatrix (((family h₂ hc N).matrices B).d j) *ᵥ y) i =
      if j = Ground.index i then encode (f.comp (atSection (algebraMap N K) hx)) B (coordinates (grade h₂ hc) (spectrum N) (symmetry s N).subtype) y i else 0 := by
  refine encode_project (f.comp (atSection (algebraMap N K) hx)) B (coordinates (grade h₂ hc) (spectrum N) (symmetry s N).subtype) ((family h₂ hc N).d j) y i _ ?_
  intro v
  have h := projection_coordinates (grade h₂ hc) (spectrum N) (symmetry s N).subtype j v i
  rw [grade_index] at h
  exact h

variable (hT : ∀ z i, A z *ᵥ T i = Diamond.value (label (f.comp (algebraMap N K)) i.val) z.val • T i)

include hT in
theorem basis_action (z : symmetry s N) (y : W → L) (i : Characters (Slots s) m) :
    T.equivFun (A z *ᵥ y) i =
      Diamond.value (label (f.comp (algebraMap N K)) i.val) z.val * T.equivFun y i := by
  obtain ⟨v,rfl⟩ := T.equivFun.symm.surjective y
  let c := fun t : Characters (Slots s) m ↦ Diamond.value (label (f.comp (algebraMap N K)) t.val) z.val
  have h : A z *ᵥ T.equivFun.symm v = T.equivFun.symm (fun t ↦ c t * v t) := by
    rw [Basis.equivFun_symm_apply,Basis.equivFun_symm_apply]
    change (A z).mulVecLin _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mulVecLin_apply,mulVec_smul,hT,smul_smul,mul_comm]
  rw [h,T.equivFun.apply_symm_apply,T.equivFun.apply_symm_apply]

def deRham (hT : ∀ z i, A z *ᵥ T i = Diamond.value (label (f.comp (algebraMap N K)) i.val) z.val • T i) :
    Filtered.Comparison A ((family h₂ hc N).matrices B) (f.comp (atSection (algebraMap N K) hx)) := by
  let U := encode (f.comp (atSection (algebraMap N K) hx)) B (coordinates (grade h₂ hc) (spectrum N) (symmetry s N).subtype)
  refine comparison Ground.index (T.equivFun.trans U.symm) U
    (grade_section hc h₂ B f hx) ?_
  intro z y
  apply U.injective
  funext i
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,U.apply_symm_apply,
    basis_action A f T hT]
  have h := real_section hc h₂ B f hx z (U.symm (T.equivFun y)) i
  rw [h,U.apply_symm_apply]

end Section
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace Section

variable {W V K L N ι : Type u} [Field K] [Field L] [Field N] [Algebra N K]
    [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {m : ℕ} [NeZero m] {s : ι → ZMod m}
    (hc : Fintype.card (Slots s) = m) (h₂ : 2 ≤ m)
    (A : (symmetry s N) →* Matrix W W L)
    (B : Basis V (Line N m) (family h₂ hc N).V)
    (f : K →+* L) {x : K} (hx : x^m ≠ 1)
    (T : Basis (Characters (Slots s) m) L (W → L))


abbrev mapsAt (s : ι → ZMod m) (L W : Type u) [Field L] :=
  ∀ q : ℕ, MvPolynomial.homogeneousSubmodule (Slots s) L (q*m) →ₗ[L] (W → L)

def lifted (A : (symmetry s N) →* Matrix W W L) (f : N →+* L)
    (x : L) (U : mapsAt s L W) : Prop :=
  Sand.Descends x U ∧ Sand.Spans U ∧
    ∀ (z : symmetry s N) q, q ≤ m-2 → ∀ P Q,
      Q.val = Residue.substitute (Sand.scaleAt f z.val) P.val → A z *ᵥ U q P = U q Q

variable [CharZero L]
include hx in
theorem deRham_raw (hW : Fintype.card (Characters (Slots s) m) = Fintype.card W)
    (U : mapsAt s L W) (hU : lifted A (f.comp (algebraMap N K)) (f x) U)
    (C : Graded (Line N m) (symmetry s N)) (hC : C = family h₂ hc N)
    (B₁ : Basis V (Line N m) C.V) :
    ∃ Q : Filtered.Comparison A (C.matrices B₁) (f.comp (atSection (algebraMap N K) hx)), Q.fil = poleFiltration U := by
  subst C
  have hx' : (f x)^m ≠ 1 := fun e ↦ hx (f.injective (by rw [_root_.map_pow,e,_root_.map_one]))
  obtain ⟨T₁,hT₁⟩ := Sand.period_basis hc U hx' hU.1 hU.2.1 hW
  have hT : ∀ z i, A z *ᵥ T₁ i = Diamond.value (label (f.comp (algebraMap N K)) i.val) z.val • T₁ i := by
    intro z i
    rw [hT₁]
    exact Sand.period_scale hc U (f.comp (algebraMap N K)) z.val z.prop _ (hU.2.2 z) i
  refine ⟨deRham hc h₂ A B₁ f hx T₁ hT,?_⟩
  rw [← realizes U T₁ hx' hU.1 hc hT₁]
  let V' := encode (f.comp (atSection (algebraMap N K) hx)) B₁ (coordinates (grade h₂ hc) (spectrum N) (symmetry s N).subtype)
  change steps Ground.index (T₁.equivFun.trans V'.symm) V' = pieces T₁
  funext j
  ext y
  rw [mem_steps,LinearEquiv.trans_apply,V'.apply_symm_apply]
  rfl

end Section
end BUFM.PoleProof
end


end
