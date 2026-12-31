import CoreBatch16132
import CoreBatch16133
import CoreBatch16135
import CoreBatch16124


-- EvenOrientationPaths
section



/-! # Classical topology and the remaining comparison data in even rank -/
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

abbrev evenOrigin (hD : BUFM.Singular.Central.FermatTopology.{u}) (m : ℕ) [NeZero m] (hm : 2 < m) (ho : Odd m) :
    BUFM.Singular.Central.Orientation m (Circles.EvenFrame.Coordinates.{u} m) :=
  BUFM.Singular.Central.oriented hD hm ho ((Fintype.card_congr (Circles.Nodal.coordinates m)).symm.trans (Fintype.card_fin _))

inductive EvenOrientationPaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) (hm : 2 < m) : Prop
  | sheaves
    (s : Circles.fromLoops ht.choose_spec.1 ((evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.ranked ht.choose_spec.1) (Fintype.card ι) (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U.integral)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (T : Levels (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.L.j (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U.integral p),
        T.fermatRationalZero (RingHom.id _) ((evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.entire ht.choose_spec.1).a (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.L.Q.val ∧
        (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.overBase T ∧
        evenRationalPoints (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T ht.choose_spec.1 ∧
        evenWithLocalPowers (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T M ht.choose_spec.1 (Fintype.card ι))

def EvenFromOrientation (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ hm : 2 < m, 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      EvenOrientationPaths hF hD M m K ι ht dim ho he hm

theorem EvenFromOrientation.fermat {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}

    {M : Rational.Models} (e : EvenFromOrientation hF hD M) : EvenFromFermat hF M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact .sheaves ((evenOrigin hD m hm ho).middle hm ho)
    ((evenOrigin hD m hm ho).sphere hm ho
      ((Fintype.card_congr (Circles.Nodal.coordinates m)).symm.trans (Fintype.card_fin _)))
    s t

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- OddOrientationPaths
section



/-! # Classical topology and the remaining comparison data in odd rank -/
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

set_option maxHeartbeats 14000000

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle

abbrev oddOrigin (hD : BUFM.Singular.Central.FermatTopology.{u}) (D : Numbers) (e : ι ≃ Index D.r) :
    BUFM.Singular.Central.Orientation D.m (Slots (labels D e)) :=
  BUFM.Singular.Central.oriented hD (oddDegree D) D.odd (slot_count (admissible D e).injective)

inductive OddOrientationPaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (hb : ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz).AtInfinity (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral)
    (atTwo : ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral 2),
        oddRationalZero ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        oddRationalPoints ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : BUFM.Singular.Central.Fourier.AtZero (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral ℓ),
        oddRationalZero ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        oddRationalPoints ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        oddOverLocalFields ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ (hC.marked (slot_count (admissible D e).injective)))

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromOrientation (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddOrientationPaths hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e


theorem OddFromOrientation.fermat {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}

    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromOrientation hF hD T H) : OddFromFermat hF T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  exact .sheaves ((oddOrigin hD D e).middle (oddDegree D) D.odd)
    ((oddOrigin hD D e).sphere (oddDegree D) D.odd (slot_count (admissible D e).injective))
    hb t w

end CharacterPair
end BUFM.PositiveBG
end

end


-- TorsionTraces
section




/-! # The trace tests at the origin, separated from the Betti comparisons -/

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

open Hypersurface RealCohomology.IntegralPencil.PrimeAction
open Geometric PadicInt
attribute [local instance] Middle.movingResidue Middle.fullResidue
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 720000

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {X : Compass.Integral D.m O.W}
    {T : Levels β X p}

def oddTraceZero (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) : Prop :=
  ∀ a ha, ∀ z : Frobenius N, z.v ∉ atPrime N p → ∀ hv : z.v ∉ atPrime N D.m,
      O.rationalZero ((T a ha).columns (Q.emb z.φ⁻¹)) hv

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}

open Hypersurface Completions
open GoodPencil
open Geometric
open scoped BigOperators

variable {r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ} {φ : K →+* AlgebraicClosure L}
    {J : Matrix W W ℤ} {T : Levels β V p}

namespace Levels
def fullTraceZero (T : Levels β V p) (φ : K →+* AlgebraicClosure L)
    (r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ) : Prop :=
  ∀ a ha, ∀ z : Frobenius L, z.v ∉ Reduction.atPrime L p → z.v ∉ Reduction.atPrime L m →
      fixesRoots m z.φ⁻¹ →
        FixedWord.formula p a m (Primes.norm z.v) 0 (residueAction z φ)
          ((T a ha).columns z.φ⁻¹) (fun t ↦ r₁ t)

end Levels
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

end


-- EvenCohomologyPaths
section


/-! # Finite singular comparison in even rank -/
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

inductive EvenCohomologyPaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) (hm : 2 < m) : Prop
  | sheaves
    (s : Circles.fromLoops ht.choose_spec.1 ((evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.ranked ht.choose_spec.1) (Fintype.card ι) (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U.integral)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (C₀ : BettiCovers (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.L.j (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U.integral (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U.basis (evenOrigin hD m hm ho) p),
        BettiCovers.natural (evenOrigin hD m hm ho) C₀ (BUFM.Singular.Central.evenLabels m) (RingHom.id (AlgebraicClosure K)) ∧
        (∀ a ha, BettiLevel.reversed (evenOrigin hD m hm ho) (C₀ a ha) (Circles.Nodal.reverseSlots (Circles.Nodal.coordinates m))) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        T.fullTraceZero (RingHom.id _) ((evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.entire ht.choose_spec.1).a ∧
        evenRationalPoints (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T ht.choose_spec.1 ∧
        evenWithLocalPowers (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T M ht.choose_spec.1 (Fintype.card ι))

def EvenFromCohomology (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ hm : 2 < m, 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      EvenCohomologyPaths hF hD M m K ι ht dim ho he hm

theorem EvenFromCohomology.oriented {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}

    {M : Rational.Models} (e : EvenFromCohomology hF hD M) : EvenFromOrientation hF hD M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  refine .sheaves s ?_
  intro p _ hp hm'
  obtain ⟨C₀,hc,hj,hz,hy,hw⟩ := t p hp hm'
  obtain ⟨B,hB⟩ := BettiCovers.recover (evenOrigin hD m hm ho) C₀ (BUFM.Singular.Central.evenLabels m)
    (RingHom.id _) ht.choose_spec.1 (BUFM.Singular.Central.Orientation.odd_degree hm ho) hc
  refine ⟨BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree hm ho),⟨B,fun a ha ↦ ?_⟩,?_,hy,hw⟩
  · obtain ⟨ha₁,ha₂,ha₃⟩ := hB a ha
    exact ⟨ha₁,ha₂,ha₃,hz a ha⟩
  · intro a ha
    exact BettiLevel.reversal_formula (evenOrigin hD m hm ho) (C₀ a ha) (BUFM.Singular.Central.Orientation.odd_degree hm ho)
      (Circles.Nodal.reverseSlots (Circles.Nodal.coordinates m)) BUFM.Singular.Central.inverseSlots (hj a ha)

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- OddCohomologyPaths
section


/-! # Finite singular comparison in odd rank -/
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

set_option maxHeartbeats 14000000

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle

inductive OddCohomologyPaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (hb : ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz).AtInfinity (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral)
    (atTwo : ∃ (C₀ : BettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.basis (oddOrigin hD D e) 2),
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddTraceZero ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        oddRationalPoints ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : BUFM.Singular.Central.Fourier.AtZero (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (C₀ : BettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.basis (oddOrigin hD D e) ℓ),
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddTraceZero ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        oddRationalPoints ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        oddOverLocalFields ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ (hC.marked (slot_count (admissible D e).injective)))

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromCohomology (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddCohomologyPaths hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e


theorem OddFromCohomology.oriented {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}

    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromCohomology hF hD T H) : OddFromOrientation hF hD T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  refine .sheaves hb ?_ ?_
  · obtain ⟨C₀,hc,hz₀,hy⟩ := t
    obtain ⟨B,hB⟩ := BettiCovers.recover (oddOrigin hD D e) C₀ (Equiv.refl _)
      Q.subfield.toRingHom hz (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd) hc
    refine ⟨BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd),⟨B,fun a ha ↦ ?_⟩,hy⟩
    obtain ⟨ha₁,ha₂,ha₃⟩ := hB a ha
    exact ⟨ha₁,ha₂,ha₃,hz₀ a ha⟩
  obtain ⟨C,r,hC,b,hw⟩ := w
  refine ⟨C,r,hC,b,?_⟩
  intro ℓ _ hℓ hk hd
  obtain ⟨C₀,hc,hz₀,hy,hw⟩ := hw ℓ hℓ hk hd
  obtain ⟨B,hB⟩ := BettiCovers.recover (oddOrigin hD D e) C₀ (Equiv.refl _)
    Q.subfield.toRingHom hz (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd) hc
  refine ⟨BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd),⟨B,fun a ha ↦ ?_⟩,hy,hw⟩
  obtain ⟨ha₁,ha₂,ha₃⟩ := hB a ha
  exact ⟨ha₁,ha₂,ha₃,hz₀ a ha⟩

end CharacterPair
end BUFM.PositiveBG
end

end


-- KatzReduction
section



/-! # Local monodromy at infinity on the original Dwork pencil -/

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
set_option maxHeartbeats 1950000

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


/-- The implication (3) to (2) of Katz, Lemma 10.1. -/
def Katz (O : Operators e hz) (X : Compass.Integral D.m O.W) : Prop :=
  ∀ z : ↥(slit (Compass.ray.{u} D.m)), 1 < ‖z.val‖ →
    ∀ M : GL O.W ℤ, X.CircleAt z M.val →
    ∀ a : Slots (labels D e) → ZMod D.m, (∑ i, a i) = 0 →
      (∀ j : ZMod D.m, (multiple (fun i ↦ a i + j)).Subsingleton) →
      Nontrivial (O.rawCharacter a) →
      ∀ T : Module.End Cplx.{u} (O.rawCharacter a),
        (∀ v : O.rawCharacter a, (T v).val =
          (Int.castRingHom Cplx.{u}).mapMatrix M.val *ᵥ v.val) →
        JordanChain (T - 1)

omit [NumberField N] in
theorem generated_turns (hv : X.Acts O.circleMatrix) :
    ∀ i, ∃ w, ∀ x, X.turn i x = O.integral w *ᵥ x := by
  intro i
  refine ⟨inverseZero ^ i.val * atOne * inverseZero ^ (-i).val,fun x ↦ ?_⟩
  rw [map_mul,map_mul,map_pow,map_pow,at_zero,one]
  exact hv i x

omit [NumberField N] in
theorem Katz.full (b : O.Katz X) (hv : X.Acts O.circleMatrix) (u : O.OneTurn) :
    O.AtInfinity X := by
  intro z h
  obtain ⟨w,hw⟩ := X.circle_generated O.integral (generated_turns hv) z h
  refine ⟨O.integral w,hw,?_⟩
  intro a ha hr hn
  let T : Module.End Cplx.{u} (O.rawCharacter a) :=
    (Matrix.toLin' ((Int.castRingHom Cplx.{u}).mapMatrix (O.integral w))).restrict
      (preserves_raw u w a)
  have ht : JordanChain (T - 1) := b z h (read O.B O.C w) hw a ha hr hn T (fun _ ↦ rfl)
  exact ⟨T,fun _ ↦ rfl,ht.nil,ht.line⟩

end Operators
end CharacterPair
end BUFM.PositiveBG
end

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

open RealCohomology.Descent RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 2250000

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle

theorem MarkedKatz {N : Type u} [Field N] [NumberField N] {D : Numbers}
    {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r)
    {ζ : N} (hz : IsPrimitiveRoot ζ D.m)
    (V : RealCohomology.Descent.ProjectiveBetti.Lattice N (Slots (labels D e)) D.m)
    (j : ι) (U : OddFrame.Frame e V)
    (hV : V.j ζ⁻¹ = ComplexPoints.Compass.unit D.m)
    (ha : U.lattice.Matches V.j (ProjectiveBetti.pull V.action))
    (hc : BUFM.Dwork.DualPair.Integral.NodalOrbit.SphereDuality U V.Q.val)
    (hb : ((OddFrame.project U j).ops hz).Katz U.integral) :
    ((OddFrame.project U j).ops hz).AtInfinity U.integral := by
  let O := (OddFrame.project U j).ops hz
  have hv : U.integral.Acts O.circleMatrix :=
    (OddFrame.rotates U j hz ha hV).all O.period U.meridian
  have pc : OddFrame.pairing U := ⟨BUFM.Singular.Cell.Horn.sphere_class _,hc.intersection⟩
  have u : O.OneTurn := (OddFrame.fibre U j hz ha (pc.disk j).node).toLocal.one.variation.turn

  exact hb.full hv u

end CharacterPair
end BUFM.PositiveBG
end

end


-- ResidualImagePaths
section



/-! # The image theorem for the reduced symplectic local system -/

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

namespace Circles
open RealOrder RealOrder.ReductionMap RealOrder.ReductionMap.Residual
open Based Nodal
variable [CharZero K]

open Meridians.ComplexPoints

namespace Reduction
variable {R : Type u} [CommRing R] {W : Type u} [Fintype W] [DecidableEq W]

/-- The monodromy on the projected space at one residue prime. -/
def surjectiveTransport (T : Compass.Integral m W) (Q : GL W ℤ)
    (Z : Matrix W W R) : Prop :=
  ∀ f : Image Z ≃ₗ[R] Image Z,
    (∀ x y : Image Z, (f x).val ⬝ᵥ (formAt R Q).val *ᵥ (f y).val =
        x.val ⬝ᵥ (formAt R Q).val *ᵥ y.val) →

    ∃ (γ : C(unitInterval,Compass.Plane.{u} m)) (h₀ : (γ 0).val = 0) (h₁ : (γ 1).val = 0),
      ∀ x : Image Z, T.onScalars γ h₀ h₁ x.val = (f x).val

theorem surjectiveTransport.matrices {T : Compass.Integral m W} {Q : GL W ℤ}
    {Z : Matrix W W R} (h : surjectiveTransport T Q Z)
    {b : ZMod m → GL W ℤ} (hv : T.Acts fun i ↦ (b i).val) : realizesAll T Q Z := by
  intro f hf
  obtain ⟨γ,h₀,h₁,hf⟩ := h f hf
  obtain ⟨A,ha,he⟩ := T.integral_return γ h₀ h₁ hv
  exact ⟨A.val,ha,fun x ↦ (T.extends_return γ h₀ h₁ he x.val).symm.trans (hf x)⟩

end Reduction

/-- Surjectivity of monodromy of the projected local system at individual
residue primes, expressed by based loops on the punctured complex line. -/
def residualImage (hω : IsPrimitiveRoot ω m) (X : RealLabels.RankedFermat C)
    (n : ℕ) (T : Compass.Integral m C.W) : Prop :=
  ∀ J : Ideal (real m ω X.j), J.IsMaximal → J ≠ ⊥ → Finite ((real m ω X.j) ⧸ J) →
    ∀ l, Nat.Prime l → 2 < l → ¬ l ∣ m → CharP ((real m ω X.j) ⧸ J) l →
      Reduction.surjectiveTransport T C.Q (bar (projection hω X n) J)


end Circles
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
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

inductive EvenImagePaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) (hm : 2 < m) : Prop
  | sheaves
    (s : Circles.residualImage ht.choose_spec.1 ((evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.ranked ht.choose_spec.1) (Fintype.card ι) (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U.integral)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (C₀ : BettiCovers (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.L.j (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U.integral (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U.basis (evenOrigin hD m hm ho) p),
        BettiCovers.natural (evenOrigin hD m hm ho) C₀ (BUFM.Singular.Central.evenLabels m) (RingHom.id (AlgebraicClosure K)) ∧
        (∀ a ha, BettiLevel.reversed (evenOrigin hD m hm ho) (C₀ a ha) (Circles.Nodal.reverseSlots (Circles.Nodal.coordinates m))) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        T.fullTraceZero (RingHom.id _) ((evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.entire ht.choose_spec.1).a ∧
        evenRationalPoints (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T ht.choose_spec.1 ∧
        evenWithLocalPowers (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T M ht.choose_spec.1 (Fintype.card ι))

def EvenFromImage (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ hm : 2 < m, 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      EvenImagePaths hF hD M m K ι ht dim ho he hm



theorem image_marked [CharZero K] (G : BUFM.Singular.Central.EvenMarking m K)
    (hω : IsPrimitiveRoot ω m) (n : ℕ)
    (s : Circles.residualImage hω (G.reversal.ranked hω) n G.U.integral) :
    Circles.fromLoops hω (G.reversal.ranked hω) n G.U.integral := by
  obtain ⟨b,hv,_,_⟩ := Circles.EvenFrame.loops (Y:=G.reversal) G.U hω G.acts
  intro J hj hn hf l hl h₂ h₃ hc
  exact (s J hj hn hf l hl h₂ h₃ hc).matrices hv

theorem EvenFromImage.cohomology {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}

    {M : Rational.Models} (e : EvenFromImage hF hD M) : EvenFromCohomology hF hD M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho

  exact .sheaves (image_marked (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho))
    ht.choose_spec.1 _ s) t

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- StalkTrace
section



/-! # A single pullback at the reconstructed stalk, for all finite precisions -/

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

open Hypersurface RealCohomology.IntegralPencil.PrimeAction
open Geometric PadicInt
attribute [local instance] Middle.movingResidue Middle.fullResidue
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 720000

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {X : Compass.Integral D.m O.W}
    {T : Levels β X p}

def Operators.fermatLift (O : Operators e hz) {p : ℕ} [Fact p.Prime] {a : ℕ} (A : Matrix O.W O.W (ZMod (p^a)))
    {v : Place N} (hv : v ∉ atPrime N D.m) : Prop := by
  haveI := res_max v
  exact FixedWord.origin p a D.m (Primes.norm v)
    (0 : AlgebraicClosure (residueAt v))
    (Hypersurface.diagonal (m:=D.m) (I:=Slots (labels D e))) A
    (fun z ↦ O.a (matchRoots (PositiveBG.Orientation.tag_primitive hz hv) (anchor_primitive hz) ∘ z))

def Operators.smoothTrace (O : Operators e hz) {β t : K} {v : Place K} {p : ℕ} [Fact p.Prime]
    (hb : IsPrimitiveRoot β D.m) (r : ReductionAt v t D.m) (A : Matrix O.W O.W ℤ_[p]) :
    Prop := by
  haveI := res_max v
  exact FixedWord.lefschetz p D.m (Primes.norm v) r.geometric
    (fun z : Diagonal.symmetry (labels D e) _ ↦ Hypersurface.diagonal z.val) A
    (fun z ↦ O.a (matchRoots (PositiveBG.Orientation.tag_primitive hb r.good)
        (anchor_primitive hz) ∘ z.val))

def oddFermatLift (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) : Prop :=
  ∀ a ha, ∀ z : Frobenius N, z.v ∉ atPrime N p → ∀ hv : z.v ∉ atPrime N D.m,
      O.fermatLift ((T a ha).columns (Q.emb z.φ⁻¹)) hv

def oddStalkTrace (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) (c : T.Tower) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      let η := Between.chosenPath w t ht
      letI := matrixOrder ι
      let ht' := hz.map_of_injective (algebraMap N K).injective
      ∀ z : Frobenius K, z.v ∉ atPrime K p →
        ∀ r : ReductionAt z.v (algebraMap H K t) D.m,
          O.smoothTrace ht' r (c.stalk η (Q'.emb z.φ⁻¹))




theorem oddFermatLift.trace (h : oddFermatLift O Q T) : oddTraceZero O Q T := by
  intro a ha z hp hv
  haveI := res_max z.v
  have hl := Hypersurface.slot_dimension D
  have ho := D.odd
  have hn : Odd (D.m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  exact FixedWord.origin.reduce (h a ha z hp hv) hn

omit [NumberField N] in
theorem oddStalkTrace.rational (c : T.Tower) (h : oddStalkTrace O Q T c) :
    oddRationalPoints O Q T := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx η ht' f hp r a ha
  haveI := res_max f.v
  have hl := Hypersurface.slot_dimension D
  have ho := D.odd
  have hn : Odd (D.m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  exact FixedWord.lefschetz.reduce (h w Q' hH hK hs z hx f hp r) hn
    (Matrix.ext fun i j ↦ c.entries η (Q'.emb f.φ⁻¹) a ha i j)
end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}

open Hypersurface Completions
open GoodPencil
open Geometric
open scoped BigOperators

variable {r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ} {φ : K →+* AlgebraicClosure L}
    {J : Matrix W W ℤ} {T : Levels β V p}

namespace Levels
def fullFermatLift (T : Levels β V p) (φ : K →+* AlgebraicClosure L)
    (r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ) : Prop :=
  ∀ a ha, ∀ z : Frobenius L, z.v ∉ Reduction.atPrime L p → z.v ∉ Reduction.atPrime L m →
      fixesRoots m z.φ⁻¹ →
        FixedWord.origin p a m (Primes.norm z.v) 0 (residueAction z φ)
          ((T a ha).columns z.φ⁻¹) (fun t ↦ r₁ t)


theorem fullFermatLift.trace (hm : 2 < m) (ho : Odd m) (h : T.fullFermatLift φ r₁) :
    T.fullTraceZero φ r₁ := by
  intro a ha z hp hv hf
  have hn : Odd (m-2) := by
    rw [Nat.odd_iff] at ho ⊢
    omega
  exact FixedWord.origin.reduce (h a ha z hp hv hf) hn
end Levels
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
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

attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
open PadicInt
open ComplexPoints
open Levels.Transport
variable [NumberField K] {β : AlgebraicClosure K →+* ℂ} {X : Compass.Integral m C.W} {T : Levels β X p}


def evenStalkTrace {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
    (hω : IsPrimitiveRoot ω m) (c : T.Tower) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      let η := Between.chosenPath Y x hx
      ∀ z : Frobenius L, z.v ∉ atPrime L p →
        ∀ h : ReductionAt z.v x m,
          Hypersurface.Geometric.FixedWord.lefschetz p m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) (c.stalk η z.φ⁻¹)
            (fun g ↦ C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))



theorem evenStalkTrace.rational (hn : Odd (m-2)) {hω : IsPrimitiveRoot ω m}
    (c : T.Tower) (h : evenStalkTrace (C:=C) T hω c) : evenRationalPoints (C:=C) T hω := by
  intro L _ _ _ Y hr t ht η f hp r a ha
  exact Hypersurface.Geometric.FixedWord.lefschetz.reduce (h Y hr t ht f hp r) hn
    (Matrix.ext fun i j ↦ c.entries η f.φ⁻¹ a ha i j)

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- KatzCover
section


/-! # The odd system with the Jordan form at infinity -/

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


inductive OddKatzPaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (hb : ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz).Katz (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral)
    (atTwo : ∃ (C₀ : BettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.basis (oddOrigin hD D e) 2),
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddTraceZero ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        oddRationalPoints ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : BUFM.Singular.Central.Fourier.AtZero (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (C₀ : BettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.basis (oddOrigin hD D e) ℓ),
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddTraceZero ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        oddRationalPoints ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        oddOverLocalFields ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ (hC.marked (slot_count (admissible D e).injective)))

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromKatz (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddKatzPaths hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e



theorem OddFromKatz.cohomology {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}

    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromKatz hF hD T H) : OddFromCohomology hF hD T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e

  let G := oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)
  exact .sheaves (MarkedKatz e hz G.projective (oddIndex e) G.U
    (oddMark_normalization hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) G.agrees
    ((oddOrigin hD D e).sphere (oddDegree D) D.odd (slot_count (admissible D e).injective)) hb) t w

end CharacterPair
end BUFM.PositiveBG
end

end
