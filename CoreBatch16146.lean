import CoreBatch16143
import CoreBatch10463
import CoreBatch16133
import CoreBatch16141
import HodgeTerms


-- RelativePencilPaths
section



/-! # The two pencils over their integral base -/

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


inductive OddRelativePencilPaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (hb : ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz).Katz (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral)
    (atTwo : Hypersurface.Charts.RelativePencil (OK L) D.m 2 → ∃ (C₀ : BettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.basis (oddOrigin hD D e) 2),
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddAtlasOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddAtlasTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : BUFM.Singular.Central.Fourier.AtPole (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      Hypersurface.Charts.RelativePencil (OK L) D.m ℓ →
      ∃ (C₀ : BettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.basis (oddOrigin hD D e) ℓ),
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddAtlasOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddAtlasTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c ∧
        oddStalkLocalPeriods ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ ((hC.origin).marked (slot_count (admissible D e).injective)) c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddRelativePencil (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddRelativePencilPaths hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e




theorem OddRelativePencil.poles {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddRelativePencil hF hD T H) :
    OddFromGradedPoles hF hD T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  obtain ⟨C,r,hC,b,hw⟩ := w
  refine .sheaves hb (t (Hypersurface.Charts.family _ _ _)) ⟨C,r,hC,b,?_⟩
  intro ℓ _ hℓ hk hd
  exact hw ℓ hℓ hk hd (Hypersurface.Charts.family _ _ _)

end CharacterPair
end BUFM.PositiveBG
end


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

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 14000000

open Dwork.DualPair.Integral.NodalOrbit Dwork.Fermat

inductive EvenRelativePencilPaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) (hm : 2 < m) : Prop
  | sheaves
    (s : Circles.residualImage ht.choose_spec.1 ((evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.ranked ht.choose_spec.1) (Fintype.card ι) (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U.integral)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      Hypersurface.Charts.RelativePencil (OK K) m p →
      ∃ (C₀ : BettiCovers (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.L.j (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U.integral (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U.basis (evenOrigin hD m hm ho) p),
        BettiCovers.natural (evenOrigin hD m hm ho) C₀ (BUFM.Singular.Central.evenLabels m) (RingHom.id (AlgebraicClosure K)) ∧
        (∀ a ha, BettiLevel.reversed (evenOrigin hD m hm ho) (C₀ a ha) (Circles.Nodal.reverseSlots (Circles.Nodal.coordinates m))) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        T.fullAtlasOrigin (RingHom.id _) ((evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.entire ht.choose_spec.1).a ∧
        ∀ c : T.Tower, evenAtlasTrace (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T ht.choose_spec.1 c ∧
        evenStalkLocalPeriods (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T M ht.choose_spec.1 (Fintype.card ι) c)

def EvenRelativePencil (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ hm : 2 < m, 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      EvenRelativePencilPaths hF hD M m K ι ht dim ho he hm

theorem EvenRelativePencil.atlas {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {M : Rational.Models} (e : EvenRelativePencil hF hD M) :
    EvenFromAtlas hF hD M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  refine .sheaves s ?_
  intro p _ hp hm'
  exact t p hp hm' (Hypersurface.Charts.family _ _ _)

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- FiniteSheetsPaths
section



/-! # Finite homology coverings in both Dwork comparisons -/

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


inductive OddFiniteSheetsPaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (hb : ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz).Katz (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral)
    (atTwo : Hypersurface.Charts.RelativePencil (OK L) D.m 2 → ∃ (Y₀ : FiniteBettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U 2),
        let C₀ := Y₀.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddAtlasOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddAtlasTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : BUFM.Singular.Central.Fourier.AtPole (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      Hypersurface.Charts.RelativePencil (OK L) D.m ℓ →
      ∃ (Y₀ : FiniteBettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U ℓ),
        let C₀ := Y₀.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddAtlasOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddAtlasTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c ∧
        oddStalkLocalPeriods ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ ((hC.origin).marked (slot_count (admissible D e).injective)) c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFiniteSheets (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddFiniteSheetsPaths hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e




theorem OddFiniteSheets.relative {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFiniteSheets hF hD T H) :
    OddRelativePencil hF hD T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  obtain ⟨C,r,hC,b,hw⟩ := w
  refine .sheaves hb ?_ ⟨C,r,hC,b,?_⟩
  · intro h
    obtain ⟨Y₀,t₀⟩ := t h
    exact ⟨Y₀.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd),t₀⟩
  · intro ℓ _ hℓ hk hd h
    obtain ⟨Y₀,t₀⟩ := hw ℓ hℓ hk hd h
    exact ⟨Y₀.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd),t₀⟩

end CharacterPair
end BUFM.PositiveBG
end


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

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 14000000

open Dwork.DualPair.Integral.NodalOrbit Dwork.Fermat

inductive EvenFiniteSheetsPaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) (hm : 2 < m) : Prop
  | sheaves
    (s : Circles.residualImage ht.choose_spec.1 ((evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.ranked ht.choose_spec.1) (Fintype.card ι) (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U.integral)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      Hypersurface.Charts.RelativePencil (OK K) m p →
      ∃ (Y₀ : FiniteBettiCovers (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.L.j (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U p),
        let C₀ := Y₀.betti (evenOrigin hD m hm ho) (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        BettiCovers.natural (evenOrigin hD m hm ho) C₀ (BUFM.Singular.Central.evenLabels m) (RingHom.id (AlgebraicClosure K)) ∧
        (∀ a ha, BettiLevel.reversed (evenOrigin hD m hm ho) (C₀ a ha) (Circles.Nodal.reverseSlots (Circles.Nodal.coordinates m))) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        T.fullAtlasOrigin (RingHom.id _) ((evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.entire ht.choose_spec.1).a ∧
        ∀ c : T.Tower, evenAtlasTrace (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T ht.choose_spec.1 c ∧
        evenStalkLocalPeriods (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T M ht.choose_spec.1 (Fintype.card ι) c)

def EvenFiniteSheets (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ hm : 2 < m, 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      EvenFiniteSheetsPaths hF hD M m K ι ht dim ho he hm

theorem EvenFiniteSheets.relative {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {M : Rational.Models} (e : EvenFiniteSheets hF hD M) :
    EvenRelativePencil hF hD M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  refine .sheaves s ?_
  intro p _ hp hm' h
  obtain ⟨Y₀,t₀⟩ := t p hp hm' h
  exact ⟨Y₀.betti (evenOrigin hD m hm ho) (BUFM.Singular.Central.Orientation.odd_degree hm ho),t₀⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- FermatExtension
section


/-! # A nonzero restricted character contains a full Fermat character -/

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

open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Bundle Hodge PlaceRing RealCohomology.LocalParameter
open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
open Hodge.TateFixed TateFixed.Inertial
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
set_option maxHeartbeats 3500000

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
variable {V : OddValues L O}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {s₁ : Compass.AnalyticAt β D.m}
    {X : Compass.Integral D.m O.W}

namespace Operators
open Meridians.Analytic.Radial



theorem diagonal_restriction {V I k : Type u} [Field k] [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] {G : Type u} (r : G → Matrix V V k)
    (d : G → I → k) (U : Matrix V I k) (B : Matrix I V k)
    (hU : U * B = 1) (hB : B * U = 1) (hr : ∀ g, r g * U = U * diagonal (d g))
    (χ : G → k) (v : V → k) (hv : v ≠ 0) (he : ∀ g, r g *ᵥ v = χ g • v) :
    ∃ i, ∀ g, d g i = χ g := by
  have h : B *ᵥ v ≠ 0 := by
    intro h
    apply hv
    rw [← one_mulVec v,← hU,← mulVec_mulVec,h,mulVec_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨i,fun g ↦ ?_⟩
  have e : diagonal (d g) *ᵥ (B *ᵥ v) = χ g • (B *ᵥ v) := by
    calc
      _ = B *ᵥ ((U * diagonal (d g)) *ᵥ (B *ᵥ v)) := by
        rw [mulVec_mulVec _ B,← Matrix.mul_assoc,hB,Matrix.one_mul]
      _ = _ := by
        rw [← hr,← mulVec_mulVec,mulVec_mulVec _ U,hU,one_mulVec,he,mulVec_smul]
  apply mul_right_cancel₀ (show (B *ᵥ v) i ≠ 0 from hi)
  simpa only [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] using congrFun e i

open Control.Adeles.Pieces SinglePlace.Middle

omit [NumberField N] [DecidableEq ι] in
theorem extends_to_Fermat (O : Operators e hz) (a : Slots (labels D e) → ZMod D.m)
    (h : Nontrivial (O.rawCharacter a)) :
    ∃ b : Characters (Slots (labels D e)) D.m, ∃ c : ZMod D.m,
      ∀ i, b.val i = a i + c := by
  let f := std.symm.toRingHom.comp O.j
  have hd := label_bijective (α:=Slots (labels D e)) f (anchor_primitive hz)
  obtain ⟨U,B,hU,hB,hm⟩ := (O.ranks.multiplicities hd Characters.val
    all_survivors).matrices (hd.injective.comp (fun _ _ e ↦ Characters.ext e))
  obtain ⟨v,hv⟩ := exists_ne (0 : O.rawCharacter a)
  have he : ∀ z : symmetry (labels D e) N,
      (bettiAt Cplx.{u} O.a z.val) *ᵥ v.val =
        f (coordinate (labels D e) N a z).val • v.val := by
    intro z
    have hv' : v.val ∈ O.rawCharacter a := v.property
    unfold rawCharacter at hv'
    rw [Submodule.mem_iInf] at hv'
    exact Module.End.mem_eigenspace_iff.mp (hv' z)
  obtain ⟨b,hb⟩ := diagonal_restriction
    (fun z : symmetry (labels D e) N ↦ bettiAt Cplx.{u} O.a z.val)
    (fun z i ↦ Diamond.value (label f (Characters.val i)) z.val)
    U B hU hB (fun z ↦ hm z.val)
    (fun z ↦ f (coordinate (labels D e) N a z).val)
    v.val (fun e ↦ hv (Subtype.ext e)) he
  refine ⟨b,?_⟩
  letI : Nonempty (Slots (labels D e)) := ⟨Sum.inl O.i⟩
  apply (translation_iff (separates (RingHom.id N).injective (anchor_primitive hz))
    (eval_add (RingHom.id N))).mp
  intro z hz'
  let y : symmetry (labels D e) N := ⟨z,hz'⟩
  apply f.injective
  have e' := Integral.Diagonal.eval (RingHom.id N) a y
  change f (tupleChar _ b.val y.val) = f (tupleChar _ a y.val)
  rw [← e']
  exact hb y

end Operators
end CharacterPair
end BUFM.PositiveBG
end

end


-- FermatRepresentative
section


/-! # Representatives with the repeated entry at zero -/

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

open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Bundle Hodge PlaceRing RealCohomology.LocalParameter
open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
open Hodge.TateFixed TateFixed.Inertial
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
set_option maxHeartbeats 3500000

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
variable {V : OddValues L O}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {s₁ : Compass.AnalyticAt β D.m}
    {X : Compass.Integral D.m O.W}

namespace Operators
open Meridians.Analytic.Radial



section
variable {I : Type u} [Fintype I] {m : ℕ} [NeZero m] {a : I → ZMod m}

theorem repeat_of_omission (hc : Fintype.card I = m)
    (c : ZMod m) (h : ∀ i, a i + c ≠ 0) : (multiple a).Nonempty := by
  by_contra hh
  have hi : Function.Injective a := by
    intro i j hij
    by_contra hne
    exact hh ⟨a i,i,j,hne,rfl,hij.symm⟩
  have hf := (Fintype.bijective_iff_injective_and_card a).mpr
    ⟨hi,by rw [hc,ZMod.card]⟩
  obtain ⟨i,hi⟩ := hf.surjective (-c)
  exact h i (by rw [hi,neg_add_cancel])

theorem unique_translation (he : (multiple a).Nonempty) (hs : (multiple a).Subsingleton) :
    ∃! j : ZMod m, multiple (fun i ↦ a i + j) = {0} := by
  obtain ⟨x,hx⟩ := he
  have hm : ∀ j, x + j ∈ multiple (fun i ↦ a i + j) := by
    obtain ⟨i,k,hik,hi,hk⟩ := hx
    intro j
    exact ⟨i,k,hik,congrArg (· + j) hi,congrArg (· + j) hk⟩
  refine ⟨-x,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨i,k,hik,hi,hk⟩
      have hy : a i = x :=
        hs (show a i ∈ multiple a from
          ⟨i,k,hik,rfl,add_right_cancel (hk.trans hi.symm)⟩) hx
      show y = 0
      exact hi.symm.trans ((congrArg (· + -x) hy).trans (add_neg_cancel x))
    · rintro (hy : y = 0)
      rw [hy,← add_neg_cancel x]
      exact hm (-x)
  · intro j hj
    have hj' := hm j
    rw [hj] at hj'
    exact eq_neg_of_add_eq_zero_left ((add_comm j x).trans hj')

omit [NeZero m] in
theorem translated_balanced (hc : Fintype.card I = m) (h : (∑ i, a i) = 0)
    (j : ZMod m) : (∑ i, (a i + j)) = 0 := by
  rw [Finset.sum_add_distrib,h,zero_add,Finset.sum_const,Finset.card_univ,hc,
    nsmul_eq_mul,ZMod.natCast_self,zero_mul]
end

omit [NumberField N] [DecidableEq ι] in
theorem raw_translation (O : Operators e hz) (a : Slots (labels D e) → ZMod D.m) (j : ZMod D.m) :
    O.rawCharacter (fun i ↦ a i + j) = O.rawCharacter a := by
  letI : Nonempty (Slots (labels D e)) := ⟨Sum.inl O.i⟩
  have h := (translation_iff (separates (RingHom.id N).injective (anchor_primitive hz))
    (eval_add (RingHom.id N)) (u:=fun i ↦ a i + j) (v:=a)).mpr ⟨j,fun _ ↦ rfl⟩
  have hc : coordinate (labels D e) N (fun i ↦ a i + j) = coordinate (labels D e) N a := by
    apply MonoidHom.ext
    intro z
    apply Units.ext
    apply (RingHom.id N).injective
    rw [Integral.Diagonal.eval,Integral.Diagonal.eval]
    exact h z.val z.property
  unfold rawCharacter
  rw [hc]

end Operators
end CharacterPair
end BUFM.PositiveBG
end

end


-- KatzAtZero
section



/-! # Katz's criterion with the repeated value normalized to zero -/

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

open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Bundle Hodge PlaceRing RealCohomology.LocalParameter
open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
open Hodge.TateFixed TateFixed.Inertial
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
set_option maxHeartbeats 3500000

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
variable {V : OddValues L O}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {s₁ : Compass.AnalyticAt β D.m}
    {X : Compass.Integral D.m O.W}

namespace Operators
open Meridians.Analytic.Radial



omit [NumberField N] [DecidableEq ι] in
theorem unique_zero_tuple (O : Operators e hz) (a : Slots (labels D e) → ZMod D.m)
    (h : Nontrivial (O.rawCharacter a)) (hs : (multiple a).Subsingleton) :
    ∃! j : ZMod D.m, multiple (fun i ↦ a i + j) = {0} := by
  obtain ⟨b,c,he⟩ := O.extends_to_Fermat a h
  exact unique_translation (repeat_of_omission (slot_count (admissible D e).injective)
    c (fun i ↦ by rw [← he]; exact b.prop.1 i)) hs

/-- Katz, Lemma 10.1, on the representative with zeros repeated. -/
def KatzAtZero (O : Operators e hz) (X : Compass.Integral D.m O.W) : Prop :=
  ∀ z : ↥(slit (Compass.ray.{u} D.m)), 1 < ‖z.val‖ →
    ∀ M : GL O.W ℤ, X.CircleAt z M.val →
    ∀ a : Slots (labels D e) → ZMod D.m, (∑ i, a i) = 0 →
      multiple a = {0} →
      Nontrivial (O.rawCharacter a) →
      ∀ T : Module.End Cplx.{u} (O.rawCharacter a),
        (∀ v : O.rawCharacter a, (T v).val =
          (Int.castRingHom Cplx.{u}).mapMatrix M.val *ᵥ v.val) →
        JordanChain (T - 1)



omit [NumberField N] [DecidableEq ι] in
theorem KatzAtZero.katz (hb : O.KatzAtZero X) : O.Katz X := by
  intro z hz' M hM a ha hs ht
  have hs' : (multiple a).Subsingleton := by simpa using hs 0
  obtain ⟨j,hj,_⟩ := O.unique_zero_tuple a ht hs'
  have h := hb z hz' M hM (fun i ↦ a i + j)
    (translated_balanced (slot_count (admissible D e).injective) ha j) hj
  let P : Submodule Cplx.{u} (O.W → Cplx.{u}) → Prop := fun V ↦ Nontrivial V →
    ∀ T : Module.End Cplx.{u} V, (∀ v : V, (T v).val =
      (Int.castRingHom Cplx.{u}).mapMatrix M.val *ᵥ v.val) → JordanChain (T - 1)
  exact (congrArg P (O.raw_translation a j)).mp h ht

end Operators
end CharacterPair
end BUFM.PositiveBG
end

end


-- ZeroTuplePaths
section



/-! # The odd pencil via the normalized character at infinity -/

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


inductive OddZeroTuplePaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (hb : ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz).KatzAtZero (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral)
    (atTwo : Hypersurface.Charts.RelativePencil (OK L) D.m 2 → ∃ (Y₀ : FiniteBettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U 2),
        let C₀ := Y₀.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddAtlasOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddAtlasTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : BUFM.Singular.Central.Fourier.AtPole (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      Hypersurface.Charts.RelativePencil (OK L) D.m ℓ →
      ∃ (Y₀ : FiniteBettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U ℓ),
        let C₀ := Y₀.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddAtlasOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddAtlasTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c ∧
        oddStalkLocalPeriods ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ ((hC.origin).marked (slot_count (admissible D e).injective)) c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddZeroTuple (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddZeroTuplePaths hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e





theorem OddZeroTuple.sheets {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddZeroTuple hF hD T H) :
    OddFiniteSheets hF hD T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  exact .sheaves hb.katz t w

end CharacterPair
end BUFM.PositiveBG
end

end


-- HodgeTermPaths
section



/-! # The odd pencil from the cohomology of the relative differential forms -/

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


inductive OddHodgeTermsPaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (hb : ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz).KatzAtZero (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral)
    (atTwo : Hypersurface.Charts.RelativePencil (OK L) D.m 2 → ∃ (Y₀ : FiniteBettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U 2),
        let C₀ := Y₀.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddAtlasOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddAtlasTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c)
    (atSplit : ∃ (P : Fin (D.m-1) → Piece (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (s : Piece.sequence P),
      let C := Piece.graded P s
      ∃ (r : FermatRank.ScalarChange.Full C)
      (hC : BUFM.Singular.Central.Fourier.AtPole (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      Hypersurface.Charts.RelativePencil (OK L) D.m ℓ →
      ∃ (Y₀ : FiniteBettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U ℓ),
        let C₀ := Y₀.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddAtlasOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddAtlasTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c ∧
        oddStalkLocalPeriods ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ ((hC.origin).marked (slot_count (admissible D e).injective)) c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddHodgeTerms (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddHodgeTermsPaths hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e





theorem OddHodgeTerms.tuples {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddHodgeTerms hF hD T H) :
    OddZeroTuple hF hD T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  obtain ⟨P,s,w⟩ := w
  exact .sheaves hb t ⟨Piece.graded P s,w⟩

end CharacterPair
end BUFM.PositiveBG
end

end
