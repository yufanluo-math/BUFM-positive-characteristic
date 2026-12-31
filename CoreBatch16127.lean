import CoreBatch16126
import CoreBatch16101
import CoreBatch00699
import CoreBatch00682
import CoreBatch00683
import CoreBatch00721


-- BettiPaths
section



/-! # Betti return maps on the marked Fermat hypersurface in both parities -/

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


inductive OddBettiPaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (s : ComplexPoints.Compass.AnalyticAt (ComplexPoints.Compass.geometric
      (hz.map_of_injective Q.subfield.injective)) D.m) (Y : OnProjective e N)
    (X : ComplexPoints.Compass.Integral D.m (Y.ops hz).W)
    (hd : X.Rotates (Y.ops hz).B.val)
    (hc : ∀ v, X.turn 0 v = (Y.ops hz).C.val *ᵥ v)
    (hb : (Y.ops hz).AtInfinity X)
    (hp : (Y.ops hz).FermatFibre)
    (atTwo : ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X 2) (c : T.Tower),
        oddAtZero (Y.ops hz) Q T ∧
        oddAtPoints (Y.ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : FermatRank.ScalarChange.marked (Y.ops hz).j C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X ℓ) (c : T.Tower),
        oddAtZero (Y.ops hz) Q T ∧
        oddAtPoints (Y.ops hz) Q T ∧
        oddStalkPeriods (Y.ops hz) Q c R₀ H₀ h₀ P₀ hC)


theorem OddBettiPaths.residues (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddBettiPaths R₀ H₀ h₀ P₀ Q hr hn d hz e →
    OddResiduePaths R₀ H₀ h₀ P₀ Q hr hn d hz e := by
  rintro ⟨s,Y,X,hd,hc,hb,hp,t,w⟩
  exact .sheaves s Y X hd hc hb hp.toLocal t w

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromBetti (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddBettiPaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromBetti.residues {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromBetti T H) : OddFromResidues T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddBettiPaths.residues _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e)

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


inductive EvenBettiPaths (P : ReciprocitySystem.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K)
    (X : ComplexPoints.Compass.Integral m Y.betti.W)
    (s₁ : ComplexPoints.Compass.AnalyticAt Y.L.j m) (b : ZMod m → GL Y.betti.W ℤ)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hv : X.Acts (fun i ↦ (b i).val))
    (hr : ∃ z : rootsOfUnity m (AlgebraicClosure K), Y.L.j z.val.val = ComplexPoints.Compass.unit m ∧
      X.Rotates ((Y.ranked hω).a (Circles.middle z)))
    (hn : Circles.FermatDisc (Y.ranked hω) (b 0))
    (s : Circles.fromLoops hω (Y.ranked hω) (Fintype.card ι) X)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (T : Levels Y.L.j X p) (c : T.Tower),
        T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val ∧
        Y.overBase T ∧
        evenAtPoints (C:=Y.betti) T hω ∧
        evenStalkPeriods (C:=Y.betti) c P M hω (Fintype.card ι))

def EvenFromBetti (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenBettiPaths Q.family.inertiaSystem M m K ι ht dim ho he


theorem EvenFromBetti.residues {M : Rational.Models} (e : EvenFromBetti.{u} M) :
    EvenFromResidues.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ,Y,X,s₁,b,hω,hv,hrot,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ,.sheaves Y X s₁ b hω hv hrot hnod.toSeparated s t⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- CoverPaths
section



/-! # Both systems without any analytic comparison hypothesis on covers -/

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


inductive OddCoverPaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (Y : OnProjective e N)
    (X : ComplexPoints.Compass.Integral D.m (Y.ops hz).W)
    (hd : X.Rotates (Y.ops hz).B.val)
    (hc : ∀ v, X.turn 0 v = (Y.ops hz).C.val *ᵥ v)
    (hb : (Y.ops hz).AtInfinity X)
    (hp : (Y.ops hz).FermatFibre)
    (atTwo : ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X 2) (c : T.Tower),
        oddAtZero (Y.ops hz) Q T ∧
        oddAtPoints (Y.ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : FermatRank.ScalarChange.marked (Y.ops hz).j C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X ℓ) (c : T.Tower),
        oddAtZero (Y.ops hz) Q T ∧
        oddAtPoints (Y.ops hz) Q T ∧
        oddStalkPeriods (Y.ops hz) Q c R₀ H₀ h₀ P₀ hC)


theorem OddCoverPaths.betti (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddCoverPaths R₀ H₀ h₀ P₀ Q hr hn d hz e →
    OddBettiPaths R₀ H₀ h₀ P₀ Q hr hn d hz e := by
  rintro ⟨Y,X,hd,hc,hb,hp,t,w⟩
  exact .sheaves (ComplexPoints.Compass.analytic _ _) Y X hd hc hb hp t w

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromCovers (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddCoverPaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromCovers.betti {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromCovers T H) : OddFromBetti T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddCoverPaths.betti _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e)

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


inductive EvenCoverPaths (P : ReciprocitySystem.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K)
    (X : ComplexPoints.Compass.Integral m Y.betti.W)
    (b : ZMod m → GL Y.betti.W ℤ)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hv : X.Acts (fun i ↦ (b i).val))
    (hr : ∃ z : rootsOfUnity m (AlgebraicClosure K), Y.L.j z.val.val = ComplexPoints.Compass.unit m ∧
      X.Rotates ((Y.ranked hω).a (Circles.middle z)))
    (hn : Circles.FermatDisc (Y.ranked hω) (b 0))
    (s : Circles.fromLoops hω (Y.ranked hω) (Fintype.card ι) X)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (T : Levels Y.L.j X p) (c : T.Tower),
        T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val ∧
        Y.overBase T ∧
        evenAtPoints (C:=Y.betti) T hω ∧
        evenStalkPeriods (C:=Y.betti) c P M hω (Fintype.card ι))

def EvenFromCovers (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenCoverPaths Q.family.inertiaSystem M m K ι ht dim ho he


theorem EvenFromCovers.betti {M : Rational.Models} (e : EvenFromCovers.{u} M) :
    EvenFromBetti.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ,Y,X,b,hω,hv,hrot,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ,.sheaves Y X (ComplexPoints.Compass.analytic _ _) b hω hv hrot hnod s t⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- OddMonodromy
section



/-! # The diagonal law and the return with the integral marking of the odd pencil -/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 430000
namespace NodalOrbit
variable {I E V : Type u} [Field E] [AddCommGroup V] [Module E V]
open Fermat Matching Diagonal Control.Adeles.Pieces
variable {O ι : Type u} [CommRing O] [Fintype ι] {m : ℕ} [NeZero m]

open BUFM.Singular.Fermat
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
variable {s : ι → ZMod m} {W : Type u} [Fintype W] [DecidableEq W] {R : Type u} [Field R] {j : R →+* ℂ}
    {A : (Slots s → rootsOfUnity m R) →* Matrix W W ℤ}

theorem on_symmetry (D : PencilCharts.Frame m (Slots s) W) (h : D.lattice.Matches j A)
    (a : E ≃+* ℂ) (z : symmetry s R) :
    BUFM.Singular.operator (D.lattice.extended E)
      (asContinuous (diag (pull a (a.symm.toRingHom.comp j) z))) =
        ((Int.castRingHom E).mapMatrix (A z.val)).toLin' := by
  have e : coeff a (a.symm.toRingHom.comp j) z = BUFM.Singular.Pencil.Lattice.coefficients j z.val := by
    apply Subtype.ext
    funext i
    exact a.apply_symm_apply _
  unfold pull
  rw [e]
  exact h.extended E z.val

end NodalOrbit
end BUFM.Dwork.DualPair.Integral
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

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 14000000

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle



open ComplexPoints.Compass
namespace OddFrame

abbrev Frame (e : ι ≃ Index D.r) (Y : RealCohomology.Descent.ProjectiveBetti.Lattice
    N (Slots (labels D e)) D.m) :=
  PencilCharts.Frame D.m (Slots (labels D e)) Y.W

variable {Y : RealCohomology.Descent.ProjectiveBetti.Lattice N (Slots (labels D e)) D.m}

def project (T : Frame e Y) (i : ι) : OnProjective e N := ⟨Y,i,T.matrix⟩

def node (T : Frame e Y) (i : ι) : Prop :=
  let o : Slots (labels D e) := Sum.inl i
  OrdinaryChart o Cplx.{u} →
    Integral.NodalOrbit.Splitting.Separated D.m o (Integral.NodalOrbit.Splitting.coordinates o std) →
    Nonempty (GeometricComparison T (Integral.NodalOrbit.inventory o std) Y.Q.val)

omit [NumberField N] in
theorem fibre (T : Frame e Y) (i : ι) (hz : IsPrimitiveRoot ζ D.m)
    (h : T.lattice.Matches Y.j (ProjectiveBetti.pull Y.action)) (n : node T i) :
    ((project T i).ops hz).FermatFibre := by
  intro hc hs
  obtain ⟨C⟩ := n hc hs
  exact ⟨C.marked Cplx.{u} (Integral.NodalOrbit.Splitting.chartCatalogue _ std).injective,fun z ↦ Integral.NodalOrbit.on_symmetry T h std z⟩

omit [NumberField N] in
theorem rotates (T : Frame e Y) (i : ι) (hz : IsPrimitiveRoot ζ D.m)
    (h : T.lattice.Matches Y.j (ProjectiveBetti.pull Y.action))
    (hi : Y.j ζ⁻¹ = unit D.m) : T.integral.Rotates ((project T i).ops hz).B.val := by
  let x := deck (labels D e) i (anchor_primitive hz)
  apply T.rotates (Sum.inl i)
  refine h.one_coordinate (primitive D.m).pow_eq_one (Sum.inl i) (x:=x) ?_ ?_
  · dsimp only [x,deck]
    rw [Pi.mulSingle_eq_same]
    exact hi
  intro j hj
  exact Pi.mulSingle_eq_of_ne hj _

end OddFrame
end CharacterPair
end BUFM.PositiveBG
end

end


-- EvenMonodromy
section


/-! # Reversal and all the integral meridians in the even pencil -/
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

namespace Circles


open ComplexPoints.Compass
namespace EvenFrame

abbrev Coordinates (m : ℕ) := Slots (Nodal.full.{u} m)

def onSlots (m : ℕ) [NeZero m] (K : Type u) [Field K] :
    (Coordinates.{u} m → rootsOfUnity m (AlgebraicClosure K)) →*
      (Fin m → rootsOfUnity m (AlgebraicClosure K)) where
  toFun z := z ∘ Nodal.coordinates m
  map_one' := rfl
  map_mul' _ _ := rfl

variable (Y : Reversal m K)
abbrev Frame (Y : Reversal m K) := PencilCharts.Frame m (Coordinates.{u} m) Y.L.W
abbrev fullAction (Y : Reversal m K) := (onFinite Y.L).comp (onSlots m K)

variable {Y} (T : Frame Y)

def acts (T : Frame Y) : Prop := T.lattice.Matches Y.L.j (fullAction Y)

abbrev reverse (m : ℕ) [NeZero m] :=
  BUFM.Singular.Fermat.perm m (Nodal.reverseSlots (Nodal.coordinates.{u} m))

def flip (T : Frame Y) : Prop :=
  ∀ v, BUFM.Singular.push (m-3) (asContinuous (reverse.{u} m)) (T.basis v) =
    T.basis (Y.J *ᵥ v)

def node (T : Frame Y) : Prop :=
  let o := Nodal.coordinates.{u} m (Mirror.center m)
  OrdinaryChart o Cplx.{u} →
    NodalOrbit.Splitting.Separated m o (NodalOrbit.Splitting.coordinates o std) →
    ∃ h : GeometricComparison T (NodalOrbit.inventory o std) Y.L.Q.val,
      ∀ z, z ∈ h.A.U ↔ reverse.{u} m z ∈ h.A.U

theorem disc (hω : IsPrimitiveRoot ω m)
    (h : acts T) (f : flip T) (n : node T) :
    FermatDisc (Y.ranked hω) T.matrix := by
  intro hc hs
  obtain ⟨C,e⟩ := n hc hs
  refine ⟨C.marked Cplx.{u} (NodalOrbit.Splitting.chartCatalogue _ std).injective,fun z ↦ NodalOrbit.on_symmetry T h std z,?_,e⟩
  exact T.lattice.integer_operator Cplx.{u} (asContinuous (reverse.{u} m)) Y.J f

theorem rotates (z : rootsOfUnity m (AlgebraicClosure K))
    (h : acts T) (hz : Y.L.j z.val.val = unit m) :
    T.integral.Rotates (onFinite Y.L (middle z)) := by
  let e := Nodal.coordinates.{u} m
  let x : Coordinates.{u} m → rootsOfUnity m (AlgebraicClosure K) := middle z ∘ e.symm
  have he : fullAction Y x = onFinite Y.L (middle z) := by
    apply congrArg (onFinite Y.L)
    funext i
    exact congrArg (middle z) (e.symm_apply_apply i)
  rw [←he]
  apply T.rotates (e (Mirror.center m))
  refine BUFM.Singular.Pencil.Lattice.Matches.one_coordinate h (primitive m).pow_eq_one _
    (x:=x) ?_ ?_
  · change Y.L.j (middle z (e.symm (e (Mirror.center m)))).val.val = _
    rw [e.symm_apply_apply]
    simpa only [middle,Mirror.center,if_pos rfl] using hz
  intro j hj
  have hne : (e.symm j).val ≠ m / 2 := by
    intro he
    have h' : e.symm j = Mirror.center m := Fin.ext he
    exact hj (e.symm_apply_eq.mp h')
  exact if_neg hne

theorem loops (hω : IsPrimitiveRoot ω m) (h : acts T) :
    ∃ (b : ZMod m → GL Y.betti.W ℤ),
      T.integral.Acts (fun i ↦ (b i).val) ∧ b 0 = T.matrix ∧
      ∃ z : rootsOfUnity m (AlgebraicClosure K), Y.L.j z.val.val = unit m ∧
        T.integral.Rotates ((Y.ranked hω).a (middle z)) := by
  obtain ⟨z,hz⟩ := BUFM.Singular.Pencil.Lattice.find_root Y.L.j hω (primitive m).pow_eq_one
  have hr := rotates T z h hz
  have hm : middle z ^ m = 1 := by
    funext i
    rw [Pi.pow_apply]
    exact Subtype.ext ((mem_rootsOfUnity _ _).mp (middle z i).property)
  have hp : (onFinite Y.L (middle z)) ^ m = 1 := by
    rw [←map_pow,hm,map_one]
  obtain ⟨b,hv,e⟩ := T.conjugates ((onFinite Y.L).toHomUnits (middle z)) hr hp
  exact ⟨b,hv,e,z,hz,hr⟩

end EvenFrame
end Circles
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- BundlePaths
section



/-! # The two systems on the integral homology covering of the projective pencil -/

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


inductive OddBundlePaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (V : RealCohomology.Descent.ProjectiveBetti.Lattice N (Slots (labels D e)) D.m)
    (i : ι) (U : OddFrame.Frame e V)
    (hV : V.j ζ⁻¹ = ComplexPoints.Compass.unit D.m)
    (ha : U.lattice.Matches V.j (ProjectiveBetti.pull V.action))
    (hc : OddFrame.node U i)
    (hb : ((OddFrame.project U i).ops hz).AtInfinity U.integral)
    (atTwo : ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) U.integral 2) (c : T.Tower),
        oddAtZero ((OddFrame.project U i).ops hz) Q T ∧
        oddAtPoints ((OddFrame.project U i).ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : FermatRank.ScalarChange.marked ((OddFrame.project U i).ops hz).j C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) U.integral ℓ) (c : T.Tower),
        oddAtZero ((OddFrame.project U i).ops hz) Q T ∧
        oddAtPoints ((OddFrame.project U i).ops hz) Q T ∧
        oddStalkPeriods ((OddFrame.project U i).ops hz) Q c R₀ H₀ h₀ P₀ hC)


theorem OddBundlePaths.covers (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddBundlePaths R₀ H₀ h₀ P₀ Q hr hn d hz e →
    OddCoverPaths R₀ H₀ h₀ P₀ Q hr hn d hz e := by
  rintro ⟨V,i,U,hV,ha,hc,hb,t,w⟩
  exact .sheaves (OddFrame.project U i) U.integral (OddFrame.rotates U i hz ha hV)
    U.meridian hb (OddFrame.fibre U i hz ha hc) t w

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromBundles (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddBundlePaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromBundles.covers {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromBundles T H) : OddFromCovers T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddBundlePaths.covers _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e)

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


inductive EvenBundlePaths (P : ReciprocitySystem.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K)
    (U : Circles.EvenFrame.Frame Y)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (ha : Circles.EvenFrame.acts U) (hf : Circles.EvenFrame.flip U)
    (hn : Circles.EvenFrame.node U)
    (s : Circles.fromLoops hω (Y.ranked hω) (Fintype.card ι) U.integral)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (T : Levels Y.L.j U.integral p) (c : T.Tower),
        T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val ∧
        Y.overBase T ∧
        evenAtPoints (C:=Y.betti) T hω ∧
        evenStalkPeriods (C:=Y.betti) c P M hω (Fintype.card ι))

def EvenFromBundles (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenBundlePaths Q.family.inertiaSystem M m K ι ht dim ho he


theorem EvenFromBundles.covers {M : Rational.Models} (e : EvenFromBundles.{u} M) :
    EvenFromCovers.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ,Y,U,hω,ha,hf,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  obtain ⟨b,hv,e₀,hrot⟩ := Circles.EvenFrame.loops U hω ha
  refine ⟨Q,hQ,.sheaves Y U.integral b hω hv hrot ?_ s t⟩
  rw [e₀]
  exact Circles.EvenFrame.disc U hω ha hf hnod

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- HomologyEven
section



/-! # Coordinate reversal in the marked even pencil -/

noncomputable section
namespace BUFM.Singular.Central
open Matrix Fermat
open scoped Classical
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 440000
universe u v w

open BUFM.PositiveBG.RealCohomology.IntegralPencil
open Circles
variable {m : ℕ} [NeZero m] {K : Type u} [Field K]

def evenLabels (m : ℕ) [NeZero m] :
    EvenFrame.Coordinates.{u} m ≃ ULift.{u} (Fin m) :=
  (Nodal.coordinates m).symm.trans Equiv.ulift.symm

abbrev EvenMarking (m : ℕ) [NeZero m] (K : Type u) [Field K] :=
  Marking (AlgebraicClosure K) m (evenLabels.{u} m)

theorem inverseSlots (i : EvenFrame.Coordinates.{u} m) :
    Nodal.reverseSlots (Nodal.coordinates m)
      (Nodal.reverseSlots (Nodal.coordinates m) i) = i := by
  obtain ⟨k,rfl⟩ := (Nodal.coordinates m).surjective i
  rw [Nodal.reverse_on,Nodal.reverse_on,Fin.rev_rev]

namespace Marking
variable (D : EvenMarking m K)

theorem onFinite_apply (z : Fin m → rootsOfUnity m (AlgebraicClosure K)) :
    onFinite D.projective z =
      diagonalAction D.U.basis D.j (z ∘ (Nodal.coordinates m).symm) :=
  projectiveAction_apply D.U.basis D.j (evenLabels m) (z ∘ Equiv.ulift)

theorem even_flip (z : Fin m → rootsOfUnity m (AlgebraicClosure K)) :
    let A : Matrix D.projective.W D.projective.W ℤ := reverseMatrix D.U.basis (Nodal.reverseSlots (Nodal.coordinates m))
    onFinite D.projective z * A = A * onFinite D.projective (z ∘ Fin.rev) := by
  dsimp only
  rw [onFinite_apply,onFinite_apply,reverseMatrix_flip _ _ _ inverseSlots]
  have h : (z ∘ (Nodal.coordinates.{u} m).symm) ∘ Nodal.reverseSlots (Nodal.coordinates m) =
      (z ∘ Fin.rev) ∘ (Nodal.coordinates m).symm := by
    funext i
    obtain ⟨k,rfl⟩ := (Nodal.coordinates m).surjective i
    simp only [Function.comp_apply,Nodal.reverse_on,Equiv.symm_apply_apply]
  rw [h]

def reversal : Reversal m K where
  L := D.projective
  J := reverseMatrix D.U.basis (Nodal.reverseSlots (Nodal.coordinates m))
  flip := D.even_flip
  involution := reverseMatrix_involution _ _ inverseSlots
  cup := D.monomial ⟨fun _ ↦ 1,fun _ ↦ one_pow _⟩ (Nodal.reverseSlots (Nodal.coordinates m))

theorem acts : EvenFrame.acts (Y:=D.reversal) D.U := by
  intro z v
  change _ = D.U.basis (onFinite D.projective (z ∘ Nodal.coordinates m) *ᵥ v)
  rw [onFinite_apply,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  exact matrix_apply D.U.basis (geometric D.j z) v

theorem flip : EvenFrame.flip (Y:=D.reversal) D.U := by
  intro v
  exact matrix_apply D.U.basis (symmetryMap m (Nodal.reverseSlots (Nodal.coordinates m))) v

end Marking

end BUFM.Singular.Central
end

end


-- FermatMiddle
section




/-! # Betti data from the actual integral perfect pairing -/

noncomputable section
namespace BUFM.Singular.Central
open Matrix Fermat
open scoped Classical
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 440000
universe u v w

open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
variable {J α : Type u} [Fintype J] [Fintype α] {m : ℕ} [NeZero m]
    {K : Type u} [Field K] {e : J ≃ α}

structure Middle (m : ℕ) [NeZero m] (J : Type u) [Fintype J] where
  D : Duality (Fibre m J) (m-3)
  preserves : ∀ (a : Root m J) (s : Equiv.Perm J), D.intersection.Preserved (transform a s)

namespace Middle
variable (X : Middle m J)
open Fourier

abbrev frame (hc : Fintype.card J = m) :
    PencilCharts.Frame m J (Duality.index (Fibre m J) (m-3)) :=
  ⟨hc,X.D.basis⟩

def marking (e : J ≃ α) (h : Chenevert.{u}) (hc : Fintype.card J = m)
    (hm : 2 < m) (ho : Odd m) {ζ : K} (hz : IsPrimitiveRoot ζ m) (j : K →+* ℂ) :
    Marking K m e where
  W := Duality.index (Fibre m J) (m-3)
  U := X.frame hc
  j := j
  P := X.D.intersection
  preserves := X.preserves
  ranks := homology_dimensions hz j e X.D.basis h hm ho hc _ _

end Middle

end BUFM.Singular.Central
end

end


-- CriticalNodes
section



/-! # Exhaustion of the critical points above the first puncture -/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical
open Matrix BUFM.Singular
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
universe u
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 490000
variable {m : ℕ} [NeZero m] {I J W : Type u}
    [Fintype J] [Fintype W] [DecidableEq W]


open BUFM.Singular.Fermat BUFM.Control.Adeles.Pieces

open BUFM.Transport.Hypersurface Pencil
variable {o : J} {d : I → Root m J} (h : CompleteList o d) (hc : Fintype.card J = m)
local notation "Y₀" => Pencil.Variety id m J

def centreRaw (o : J) (hc : Fintype.card J = m) : Raw id m J :=
  ⟨(1,fun _ ↦ 1),by
    intro he
    exact one_ne_zero (congrFun he o),by simp [hc]⟩

def centre (o : J) (hc : Fintype.card J = m) := point (centreRaw o hc)

include h hc in
theorem normalized_nodes (q : Raw id m J) (hp : q.val.1 = 1)
    (hg : partials m q.val.1 q.val.2 = 0) :
    ∃ i, point q = diagonalBlock h i (centre o hc) := by
  let x := q.val.2
  have hx : x ≠ 0 := q.property.1
  have hi (i : J) : x i ^ m = ∏ j, x j := by
    have H := euler_coordinate m q.val.1 x i
    have h0 : partials m q.val.1 x = 0 := hg
    rw [h0,Pi.zero_apply,mul_zero,hp,one_mul] at H
    exact sub_eq_zero.mp H.symm
  have hn : (∏ j, x j) ≠ 0 := by
    intro he
    apply hx
    funext i
    change x i = 0
    by_contra hne
    exact pow_ne_zero m hne ((hi i).trans he)
  have ho : x o ≠ 0 := fun e ↦ hn ((hi o).symm.trans (by rw [e,zero_pow (NeZero.ne m)]))
  let z : Root m J := ⟨fun i ↦ (x o)⁻¹ * x i,fun i ↦ by
    rw [mul_pow,inv_pow,hi,hi,inv_mul_cancel₀ hn]⟩
  have hz : z.val o = 1 := inv_mul_cancel₀ ho
  have hπ : ∏ i, z.val i = 1 := by
    change ∏ i, (x o)⁻¹ * x i = 1
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,hc,inv_pow,hi,inv_mul_cancel₀ hn]
  obtain ⟨i,ei⟩ := h.full z hz hπ
  refine ⟨i,Quotient.sound (show similar q
    (actRaw (d i) (Equiv.refl _) (h.product i) (centreRaw o hc)) from
    ⟨hp,_,inv_ne_zero ho,fun j ↦ ?_⟩)⟩
  change (d i).val j * 1 = _
  rw [mul_one,←ei]

include h hc in
theorem node_injective (hd : Function.Injective d) :
    Function.Injective (fun i ↦ diagonalBlock h i (centre o hc)) := by
  intro i j e
  obtain ⟨_,a,_,f⟩ : similar
      (actRaw (d i) (Equiv.refl _) (h.product i) (centreRaw o hc))
      (actRaw (d j) (Equiv.refl _) (h.product j) (centreRaw o hc)) := Quotient.exact e
  change ∀ k, (d j).val k * 1 = a * ((d i).val k * 1) at f
  simp only [mul_one] at f
  have g := f o
  rw [h.anchor i,h.anchor j,mul_one] at g
  apply hd
  exact Subtype.ext (funext fun k ↦ by rw [f,←g,one_mul])


end BUFM.Dwork.DualPair.Integral.NodalOrbit
end
end


-- PatchToBall
section





/-! # From one open quadratic normal form to a closed Morse block and all exterior maps -/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical
open Matrix BUFM.Singular
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
universe u
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 490000
variable {m : ℕ} [NeZero m] {I J W : Type u}
    [Fintype J] [Fintype W] [DecidableEq W]


open BUFM.Singular.Fermat BUFM.Control.Adeles.Pieces


open BUFM.Singular.Pair.Rotation
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open PencilCharts Filter Set Topology
variable {o : J} {d : I → Root m J} (h : CompleteList o d) (hc : Fintype.card J = m)
local notation "E₀" => EuclideanSpace ℝ (Fin (m-1))
local notation "Y₀" => Pencil.Variety id m J

abbrev LocalForm (m : ℕ) (J : Type u) [Fintype J] :=
  QuadraticPatch (EuclideanSpace ℝ (Fin (m-1))) (Pencil.parameter id m J)

theorem block_involutive {s : Equiv.Perm J} (hs : Function.Involutive s) :
    Function.Involutive (blockPermutation m s) := by
  intro x
  obtain ⟨q,rfl⟩ := (Pencil.quotient id m J).surjective x
  let a : Root m J := ⟨fun _ ↦ 1,fun _ ↦ one_pow _⟩
  have ha : ∏ i, a.val i = 1 := by simp [a]
  change Pencil.point (Pencil.actRaw a s ha (Pencil.actRaw a s ha q)) = Pencil.point q
  apply congrArg Pencil.point
  refine Subtype.ext (Prod.ext rfl (funext fun j ↦ ?_))
  change 1 * (1 * q.val.2 (s (s j))) = q.val.2 j
  rw [hs,one_mul,one_mul]

theorem diagonal_injective (i : I) : Function.Injective (diagonalBlock h i) :=
  (Pencil.diagonalAction id (d i) (h.product i)).injective

theorem diagonal_open (i : I) : IsOpenMap (diagonalBlock h i) :=
  (Pencil.diagonalAction id (d i) (h.product i)).isOpenMap

theorem diagonal_over (i : I) (y : Y₀) :
    Pencil.parameter id m J (diagonalBlock h i y) = Pencil.parameter id m J y :=
  Pencil.act_parameter (d i) (Equiv.refl _) (h.product i) y

include hc in
theorem from_patch [Finite I] (hd : Function.Injective d) (P : LocalForm m J)
    (hz : P.f 0 = centre o hc) :
    ∃ B : PencilBall h, ∀ s : Equiv.Perm J, Function.Involutive s →
      P.Preserves (blockPermutation m s) → B.preserved s := by
  letI : T2Space Y₀ := Pencil.separated hc
  have hinj : Function.Injective (fun i ↦ diagonalBlock h i (P.f 0)) := by
    rw [hz]
    exact node_injective h hc hd
  obtain ⟨b,hb⟩ := P.exists_room _ hinj
  have hopen := P.deleted_open hb (diagonal_open h)
  have hn : Pencil.CoversCritical m J (P.deleted (diagonalBlock h) b) := by
    intro q he hg
    obtain ⟨i,eq⟩ := normalized_nodes h hc q he hg
    refine mem_iUnion.mpr ⟨i,_,⟨0,?_,rfl⟩,?_⟩
    · exact show size (0:E₀ × E₀) < b by rw [size_zero];exact hb.pos
    rw [hz,eq]
  have ha := Pencil.uniform_advance hc hopen hn
  have hsmall : ∀ᶠ r in 𝓝[>] (0:ℝ), r < b :=
    (gt_mem_nhds hb.pos : ∀ᶠ r in 𝓝 (0:ℝ), r < b).filter_mono nhdsWithin_le_nhds
  obtain ⟨_,⟨C,rfl⟩,ha',hsmall'⟩ := ((sufficiently_small.{u} m).and (ha.and hsmall)).exists
  let s := QuadraticPatch.Scale.choose C.small.1 hsmall'
  let A := P.family hb s (diagonal_injective h) (diagonal_open h) (diagonal_over h)
  have he : Pencil.SmallEnough hc A.holes C.radius := by
    rw [show A.holes = _ from P.family_holes hb s (diagonal_injective h) (diagonal_open h) (diagonal_over h)]
    exact ha'
  refine ⟨⟨C,A.chart.ball,A.apart,A.finish hc he⟩,fun σ ht he ↦ ?_⟩
  exact P.stable hb s he (block_involutive ht)
    (fun y ↦ Pencil.act_parameter ⟨fun _ ↦ 1,fun _ ↦ one_pow _⟩ σ (by simp) y)


end BUFM.Dwork.DualPair.Integral.NodalOrbit
end
end


-- QuadraticBall
section



/-! # The distinguished critical point and its quadratic chart -/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical
open Matrix BUFM.Singular
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
universe u
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 490000
variable {m : ℕ} [NeZero m] {I J W : Type u}
    [Fintype J] [Fintype W] [DecidableEq W]


open BUFM.Singular.Fermat BUFM.Control.Adeles.Pieces


open BUFM.Singular.Pair.Rotation
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open PencilCharts Filter Set Topology
variable {o : J} {d : I → Root m J} (h : CompleteList o d) (hc : Fintype.card J = m)
local notation "E₀" => EuclideanSpace ℝ (Fin (m-1))
local notation "Y₀" => Pencil.Variety id m J

open Pencil.LogChart

theorem patch_centre (o : J) (hc : Fintype.card J = m)
    (F : Pencil.LogChart.Frame m (Off o)) (e : Off o ≃ Fin (m-1)) :
    (F.patch hc e).f 0 = centre o hc := by
  have h : F.recover e 0 = 0 := by
    rw [Pencil.LogChart.Frame.recover,flat_zero]
    simpa only [Pencil.LogChart.at_zero] using F.inverse F.core_zero
  let u : Off o → ℂ := fun _ ↦ 1
  have hu : u ∈ torus (Off o) := fun _ ↦ one_ne_zero
  have he : (F.patch hc e).f 0 = Pencil.point (graph o m u hu) := by
    change F.mapPoint e 0 = _
    rw [Pencil.LogChart.Frame.mapPoint,h,ray_zero]
    exact affine_on o m hu
  have hp := (F.patch hc e).over _ (F.patch hc e).origin
  rw [he] at hp
  have h₀ : quad (0:E₀ × E₀) = 0 := by
    apply Complex.ext <;> simp [quad,value]
  rw [h₀,sub_zero] at hp
  rw [he,centre]
  refine congrArg Pencil.point (Subtype.ext (Prod.ext hp (funext fun j ↦ ?_)))
  change insertAt o u j = 1
  by_cases hj : j = o
  · rw [hj,anchor]
  exact dif_neg hj

theorem at_centre (o : J) (hc : Fintype.card J = m) :
    ∃ P : LocalForm m J, P.f 0 = centre o hc ∧
      ∀ σ : Equiv.Perm J, σ o = o → P.Preserves (blockPermutation m σ) := by
  have hn : Fintype.card (Off o) = m-1 := by
    have h := (Pencil.LogChart.Frame.outside_card o).trans hc
    omega
  let e := Fintype.equivFinOfCardEq hn
  obtain ⟨F⟩ := chart_exists (m:=m) (D:=Off o)
  exact ⟨F.patch hc e,patch_centre o hc F e,fun _ hs ↦ F.preserves hc e hs⟩

include hc in
theorem quadratic_ball [Finite I] (hd : Function.Injective d) :
    ∃ B : PencilBall h, ∀ s : Equiv.Perm J, Function.Involutive s → s o = o →
      B.preserved s := by
  obtain ⟨P,hz,hp⟩ := at_centre o hc
  obtain ⟨B,hB⟩ := from_patch h hc hd P hz
  exact ⟨B,fun s hs he ↦ hB s hs (hp s he)⟩


end BUFM.Dwork.DualPair.Integral.NodalOrbit
end
end


-- OneBlock
section


/-! # The local comparison from one Morse block and the intersection form -/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical
open Matrix BUFM.Singular
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
universe u
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 490000
variable {m : ℕ} [NeZero m] {I J W : Type u}
    [Fintype J] [Fintype W] [DecidableEq W]


open BUFM.Singular.Fermat BUFM.Control.Adeles.Pieces

open BUFM.Singular.Pair.Rotation
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open PencilCharts
variable {o : J} {d : I → Root m J} (h : CompleteList o d)
local notation "E₀" => EuclideanSpace ℝ (Fin (m-1))
local notation "X₀" => BUFM.Singular.Fermat.Fibre m J
local notation "Y₀" => Pencil.Variety id m J


namespace PencilBall
variable {h} (B : PencilBall h) {D : PencilCharts.Frame m J W} {Q : Matrix W W ℤ}

def geometry (B : PencilBall h) (hm : 2 < m)
    (hs : Pair.SphereClass (m-3)) (hq : Intersection D Q) : GeometricComparison D h Q := by
  let K := Pair.standardHemisphere hm
  let A := B.block.pieces (B.translated D.card) B.apart
  let P := B.block.charts (B.translated D.card) B.apart K
  let ω := K.2.orientation hs
  refine ⟨ω,hs,B.circle,A,P,?_,?_⟩
  · exact B.block.collar (B.translated D.card)
      (fun i y ↦ Pencil.act_parameter (d i) (Equiv.refl _) (h.product i) y) B.apart K B.outside
  exact hq A.U A.closed P.patch P.boundary ω

theorem invariant (hm : 2 < m) (hs : Pair.SphereClass (m-3)) (hq : Intersection D Q)
    {s : Equiv.Perm J} (e : B.preserved s) (x : X₀) :
    x ∈ (B.geometry hm hs hq).A.U ↔ perm m s x ∈ (B.geometry hm hs hq).A.U :=
  B.stable D.card e x

end PencilBall

end BUFM.Dwork.DualPair.Integral.NodalOrbit
end
end


-- DiskComparison
section



/-! # Geometry over the disk for the two integral systems -/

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



open ComplexPoints.Compass
namespace OddFrame

variable {Y : RealCohomology.Descent.ProjectiveBetti.Lattice N (Slots (labels D e)) D.m}

def disk (T : Frame e Y) (i : ι) : Prop :=
  BUFM.Singular.Pair.SphereClass (D.m-3) ∧ Intersection T Y.Q.val ∧
  (let o : Slots (labels D e) := Sum.inl i
   OrdinaryChart o Cplx.{u} →
    Integral.NodalOrbit.Splitting.Separated D.m o (Integral.NodalOrbit.Splitting.coordinates o std) →
    Nonempty (PencilBall (Integral.NodalOrbit.inventory o std)))

omit [NumberField N] in
theorem disk.node {T : Frame e Y} {i : ι} (a : disk T i) : node T i := by
  obtain ⟨hs,hq,g⟩ := a
  intro u v
  obtain ⟨B⟩ := g u v
  exact ⟨B.geometry (Hypersurface.slot_dimension D) hs hq⟩

end OddFrame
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

namespace Circles


open ComplexPoints.Compass
namespace EvenFrame


variable {Y : Reversal m K}

def disk (T : Frame Y) : Prop :=
  BUFM.Singular.Pair.SphereClass (m-3) ∧ Intersection T Y.L.Q.val ∧
  (let o := Nodal.coordinates.{u} m (Mirror.center m)
   OrdinaryChart o Cplx.{u} →
    NodalOrbit.Splitting.Separated m o (NodalOrbit.Splitting.coordinates o std) →
    ∃ B : PencilBall (NodalOrbit.inventory o std),
      B.preserved (Nodal.reverseSlots (Nodal.coordinates.{u} m)))

theorem disk.node {T : Frame Y} (a : disk T) (hm : 2 < m) : node T := by
  obtain ⟨hs,hq,g⟩ := a
  intro u v
  obtain ⟨B,hf⟩ := g u v
  exact ⟨B.geometry hm hs hq, B.invariant hm hs hq hf⟩

end EvenFrame
end Circles
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- DiskPaths
section



/-! # Separating the oriented intersection form from the local quadratic charts -/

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


inductive OddDiskPaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (V : RealCohomology.Descent.ProjectiveBetti.Lattice N (Slots (labels D e)) D.m)
    (i : ι) (U : OddFrame.Frame e V)
    (hV : V.j ζ⁻¹ = ComplexPoints.Compass.unit D.m)
    (ha : U.lattice.Matches V.j (ProjectiveBetti.pull V.action))
    (hc : OddFrame.disk U i)
    (hb : ((OddFrame.project U i).ops hz).AtInfinity U.integral)
    (atTwo : ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) U.integral 2) (c : T.Tower),
        oddAtZero ((OddFrame.project U i).ops hz) Q T ∧
        oddAtPoints ((OddFrame.project U i).ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : FermatRank.ScalarChange.marked ((OddFrame.project U i).ops hz).j C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) U.integral ℓ) (c : T.Tower),
        oddAtZero ((OddFrame.project U i).ops hz) Q T ∧
        oddAtPoints ((OddFrame.project U i).ops hz) Q T ∧
        oddStalkPeriods ((OddFrame.project U i).ops hz) Q c R₀ H₀ h₀ P₀ hC)


open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromDisks (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddDiskPaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromDisks.bundles {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromDisks T H) : OddFromBundles T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨V,j,U,hV,ha,hc,hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  exact .sheaves V j U hV ha hc.node hb t w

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


inductive EvenDiskPaths (P : ReciprocitySystem.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K)
    (U : Circles.EvenFrame.Frame Y)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (ha : Circles.EvenFrame.acts U) (hf : Circles.EvenFrame.flip U)
    (hn : Circles.EvenFrame.disk U)
    (s : Circles.fromLoops hω (Y.ranked hω) (Fintype.card ι) U.integral)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (T : Levels Y.L.j U.integral p) (c : T.Tower),
        T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val ∧
        Y.overBase T ∧
        evenAtPoints (C:=Y.betti) T hω ∧
        evenStalkPeriods (C:=Y.betti) c P M hω (Fintype.card ι))

def EvenFromDisks (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenDiskPaths Q.family.inertiaSystem M m K ι ht dim ho he


theorem EvenFromDisks.bundles {M : Rational.Models} (e : EvenFromDisks.{u} M) :
    EvenFromBundles.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ,Y,U,hω,ha,hf,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ,.sheaves Y U hω ha hf (hnod.node hm) s t⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end
