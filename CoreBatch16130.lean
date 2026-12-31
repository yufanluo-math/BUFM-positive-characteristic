import CoreBatch16127
import CoreBatch00668
import CoreBatch00708
import CoreBatch16126
import CoreBatch00673
import CoreBatch16119
import CoreBatch16118


-- PairingComparison
section




/-! # Recovering the entire nodal input from the intersection form -/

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

def pairing (T : Frame e Y) : Prop :=
  BUFM.Singular.Pair.SphereClass (D.m-3) ∧ Intersection T Y.Q.val

omit [NumberField N] in
theorem pairing.disk {T : Frame e Y} (a : pairing T) (i : ι) : disk T i := by
  refine ⟨a.1,a.2,?_⟩
  intro _ _ _
  let o : Slots (labels D e) := Sum.inl i
  have hd : Function.Injective (Integral.NodalOrbit.label o std) :=
    fun _ _ h ↦ (Integral.NodalOrbit.Splitting.chartCatalogue o std).injective (congrArg Subtype.val h)
  letI := BUFM.Singular.Fermat.Root.finite_index hd
  obtain ⟨B,_⟩ := quadratic_ball (Integral.NodalOrbit.inventory o std) T.card hd
  exact ⟨B⟩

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

def pairing (T : Frame Y) : Prop :=
  BUFM.Singular.Pair.SphereClass (m-3) ∧ Intersection T Y.L.Q.val

theorem pairing.disk {T : Frame Y} (a : pairing T) (ho : Odd m) : disk T := by
  refine ⟨a.1,a.2,?_⟩
  intro _ _ _
  let e := Nodal.coordinates.{u} m
  let o := e (Mirror.center m)
  have hd : Function.Injective (NodalOrbit.label o std) :=
    fun _ _ h ↦ (NodalOrbit.Splitting.chartCatalogue o std).injective (congrArg Subtype.val h)
  letI := BUFM.Singular.Fermat.Root.finite_index hd
  obtain ⟨B,hB⟩ := quadratic_ball (NodalOrbit.inventory o std) T.card hd
  refine ⟨B,hB (Nodal.reverseSlots e) ?_ (Nodal.reversed_center e ho)⟩
  intro x
  obtain ⟨i,rfl⟩ := e.surjective x
  change Nodal.reverseSlots e (Nodal.reverseSlots e (e i)) = _
  rw [Nodal.reverse_on,Nodal.reverse_on,Fin.rev_rev]

end EvenFrame
end Circles
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- PairingPaths
section



/-! # Two geometric comparisons with no local monodromy premise at the first puncture -/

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


inductive OddPairingPaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (V : RealCohomology.Descent.ProjectiveBetti.Lattice N (Slots (labels D e)) D.m)
    (i : ι) (U : OddFrame.Frame e V)
    (hV : V.j ζ⁻¹ = ComplexPoints.Compass.unit D.m)
    (ha : U.lattice.Matches V.j (ProjectiveBetti.pull V.action))
    (hc : OddFrame.pairing U)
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

def OddFromPairing (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddPairingPaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromPairing.disks {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromPairing T H) : OddFromDisks T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨V,j,U,hV,ha,hc,hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  exact .sheaves V j U hV ha (hc.disk j) hb t w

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


inductive EvenPairingPaths (P : ReciprocitySystem.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K)
    (U : Circles.EvenFrame.Frame Y)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (ha : Circles.EvenFrame.acts U) (hf : Circles.EvenFrame.flip U)
    (hn : Circles.EvenFrame.pairing U)
    (s : Circles.fromLoops hω (Y.ranked hω) (Fintype.card ι) U.integral)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (T : Levels Y.L.j U.integral p) (c : T.Tower),
        T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val ∧
        Y.overBase T ∧
        evenAtPoints (C:=Y.betti) T hω ∧
        evenStalkPeriods (C:=Y.betti) c P M hω (Fintype.card ι))

def EvenFromPairing (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenPairingPaths Q.family.inertiaSystem M m K ι ht dim ho he


theorem EvenFromPairing.disks {M : Rational.Models} (e : EvenFromPairing.{u} M) :
    EvenFromDisks.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ,Y,U,hω,ha,hf,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ,.sheaves Y U hω ha hf (hnod.disk ho) s t⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- DegreePaths
section



/-! # The two pencils with the fundamental sphere class computed on chains -/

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


inductive OddDegreePaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (V : RealCohomology.Descent.ProjectiveBetti.Lattice N (Slots (labels D e)) D.m)
    (i : ι) (U : OddFrame.Frame e V)
    (hV : V.j ζ⁻¹ = ComplexPoints.Compass.unit D.m)
    (ha : U.lattice.Matches V.j (ProjectiveBetti.pull V.action))
    (hc : BUFM.Dwork.DualPair.Integral.NodalOrbit.Intersection U V.Q.val)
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

def OddFromDegree (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddDegreePaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromDegree.pairing {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromDegree T H) : OddFromPairing T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨V,j,U,hV,ha,hc,hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  exact .sheaves V j U hV ha ⟨BUFM.Singular.Cell.Horn.sphere_class _,hc⟩ hb t w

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


inductive EvenDegreePaths (P : ReciprocitySystem.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K)
    (U : Circles.EvenFrame.Frame Y)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (ha : Circles.EvenFrame.acts U) (hf : Circles.EvenFrame.flip U)
    (hn : BUFM.Dwork.DualPair.Integral.NodalOrbit.Intersection U Y.L.Q.val)
    (s : Circles.fromLoops hω (Y.ranked hω) (Fintype.card ι) U.integral)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (T : Levels Y.L.j U.integral p) (c : T.Tower),
        T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val ∧
        Y.overBase T ∧
        evenAtPoints (C:=Y.betti) T hω ∧
        evenStalkPeriods (C:=Y.betti) c P M hω (Fintype.card ι))

def EvenFromDegree (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenDegreePaths Q.family.inertiaSystem M m K ι ht dim ho he


theorem EvenFromDegree.pairing {M : Rational.Models} (e : EvenFromDegree.{u} M) :
    EvenFromPairing.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ,Y,U,hω,ha,hf,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ,.sheaves Y U hω ha hf ⟨BUFM.Singular.Cell.Horn.sphere_class _,hnod⟩ s t⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- SphericalDuality
section




/-! # Alexander duality on embedded spheres gives the Thom coordinate -/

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


local notation "X₀" => BUFM.Singular.Fermat.Fibre m J

/-- Integral duality for compact embedded spheres. In the middle dimension
the universal coefficient evaluation on a sphere is an isomorphism.
The displayed identity is the restriction square evaluated on a class.
This condition makes no reference to normal charts or disk classes. -/
def SphereDuality (D : PencilCharts.Frame m J W) (Q : Matrix W W ℤ) : Prop :=
  ∀ j : C(VanishingSphere m,X₀), Function.Injective j →
    ∃ δ : Pair.Relative (Set.range j)ᶜ (m-3) ≃+ (H (VanishingSphere m) (m-3) →+ ℤ),
    ∀ (v : W → ℤ) (z : H (VanishingSphere m) (m-3)),
      δ (Pair.restrict (Set.range j)ᶜ (m-3) (D.lattice.basis v)) z =
        Q.toBilin' v (D.lattice.basis.symm (push (m-3) j z))

theorem SphereDuality.intersection {D : PencilCharts.Frame m J W} {Q : Matrix W W ℤ}
    (h : SphereDuality D Q) : Intersection D Q := by
  intro U hU P hP ω
  obtain ⟨δ,hδ⟩ := h P.central P.central_inj
  obtain ⟨τ,ht,he⟩ := P.from_support hU hP (δ.trans (Cell.evalOne ω))
  refine ⟨τ,ht,fun v ↦ ?_⟩
  rw [he]
  exact hδ v (ω 1)


end BUFM.Dwork.DualPair.Integral.NodalOrbit
end
end


-- DualityPaths
section



/-! # The two pencils with the middle-dimensional duality pairing -/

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


inductive OddDualityPaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (V : RealCohomology.Descent.ProjectiveBetti.Lattice N (Slots (labels D e)) D.m)
    (i : ι) (U : OddFrame.Frame e V)
    (hV : V.j ζ⁻¹ = ComplexPoints.Compass.unit D.m)
    (ha : U.lattice.Matches V.j (ProjectiveBetti.pull V.action))
    (hc : BUFM.Dwork.DualPair.Integral.NodalOrbit.SphereDuality U V.Q.val)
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

def OddFromDuality (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddDualityPaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromDuality.degree {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromDuality T H) : OddFromDegree T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨V,j,U,hV,ha,hc,hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  exact .sheaves V j U hV ha hc.intersection hb t w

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


inductive EvenDualityPaths (P : ReciprocitySystem.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K)
    (U : Circles.EvenFrame.Frame Y)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (ha : Circles.EvenFrame.acts U) (hf : Circles.EvenFrame.flip U)
    (hn : BUFM.Dwork.DualPair.Integral.NodalOrbit.SphereDuality U Y.L.Q.val)
    (s : Circles.fromLoops hω (Y.ranked hω) (Fintype.card ι) U.integral)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (T : Levels Y.L.j U.integral p) (c : T.Tower),
        T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val ∧
        Y.overBase T ∧
        evenAtPoints (C:=Y.betti) T hω ∧
        evenStalkPeriods (C:=Y.betti) c P M hω (Fintype.card ι))

def EvenFromDuality (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenDualityPaths Q.family.inertiaSystem M m K ι ht dim ho he


theorem EvenFromDuality.degree {M : Rational.Models} (e : EvenFromDuality.{u} M) :
    EvenFromDegree.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ,Y,U,hω,ha,hf,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ,.sheaves Y U hω ha hf hnod.intersection s t⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- IndividualPaths
section




/-! # Independent finite étale covers in the two pencils -/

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

inductive OddIndividualPaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (V : RealCohomology.Descent.ProjectiveBetti.Lattice N (Slots (labels D e)) D.m)
    (i : ι) (U : OddFrame.Frame e V)
    (hV : V.j ζ⁻¹ = ComplexPoints.Compass.unit D.m)
    (ha : U.lattice.Matches V.j (ProjectiveBetti.pull V.action))
    (hc : BUFM.Dwork.DualPair.Integral.NodalOrbit.SphereDuality U V.Q.val)
    (hb : ((OddFrame.project U i).ops hz).AtInfinity U.integral)
    (atTwo : ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) U.integral 2),
        oddAtZero ((OddFrame.project U i).ops hz) Q T ∧
        oddAtPoints ((OddFrame.project U i).ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : FermatRank.ScalarChange.marked ((OddFrame.project U i).ops hz).j C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) U.integral ℓ),
        oddAtZero ((OddFrame.project U i).ops hz) Q T ∧
        oddAtPoints ((OddFrame.project U i).ops hz) Q T ∧
        oddFinitePeriods ((OddFrame.project U i).ops hz) Q T R₀ H₀ h₀ P₀ hC)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromIndividualCovers (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddIndividualPaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromIndividualCovers.duality {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromIndividualCovers T H)
    (E : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) : OddFromDuality T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨V,j,U,hV,ha,hc,hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  let O := (OddFrame.project U j).ops hz
  have hv : U.integral.Acts O.circleMatrix :=
    (OddFrame.rotates U j hz ha hV).all O.period U.meridian
  obtain ⟨T₂,H₂,J₂⟩ := t
  have h₂ : ¬2 ∣ D.m := fun he ↦ Nat.not_even_iff_odd.mpr D.odd (even_iff_two_dvd.mpr he)
  have c₂ := H₂.tower hr hn d hv (E L) h₂
  obtain ⟨C,r,hC,b,hb'⟩ := w
  refine .sheaves V j U hV ha hc hb ⟨T₂,c₂,H₂,J₂⟩ ⟨C,r,hC,b,?_⟩
  intro ℓ hl hℓ hi hj
  obtain ⟨Y,H,J,F⟩ := hb' ℓ hℓ hi hj
  have hu : ¬ℓ ∣ D.m := by
    intro he
    have he' : ℓ ∣ ℓ-1 := he.trans hj
    have := Nat.le_of_dvd (show 0 < ℓ-1 by omega) he'
    omega
  have u := H.tower hr hn d hv (E L) hu
  exact ⟨Y,u,H,J,F.stalk u⟩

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

inductive EvenIndividualPaths (P : ReciprocitySystem.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K)
    (U : Circles.EvenFrame.Frame Y)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (ha : Circles.EvenFrame.acts U) (hf : Circles.EvenFrame.flip U)
    (hn : BUFM.Dwork.DualPair.Integral.NodalOrbit.SphereDuality U Y.L.Q.val)
    (s : Circles.fromLoops hω (Y.ranked hω) (Fintype.card ι) U.integral)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (T : Levels Y.L.j U.integral p),
        T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val ∧
        Y.overBase T ∧
        evenAtPoints (C:=Y.betti) T hω ∧
        evenFinitePeriods (C:=Y.betti) T P M hω (Fintype.card ι))

def EvenFromIndividualCovers (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenIndividualPaths Q.family.inertiaSystem M m K ι ht dim ho he

theorem EvenFromIndividualCovers.duality {M : Rational.Models} (e : EvenFromIndividualCovers.{u} M)
    (E : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) :
    EvenFromDuality.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ,Y,U,hω,ha,hf,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  obtain ⟨b,hv,_,_⟩ := Circles.EvenFrame.loops U hω ha
  refine ⟨Q,hQ,.sheaves Y U hω ha hf hnod s ?_⟩
  intro p hp hp₂ hpm
  obtain ⟨T,z,u,v,w⟩ := t p hp₂ hpm
  have c := Y.tower hω hr ht hm hv (E K) hpm z u
  exact ⟨T,c,z,u,v,w.stalk c⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- OddFibreCentral
section




/-! # The product-one symmetries of a specialized odd pencil -/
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
set_option maxHeartbeats 17000000

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
variable {V : OddValues L O}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {s₁ : Compass.AnalyticAt β D.m}
    {X : Compass.Integral D.m O.W}

open Levels.Transport

open Ground.Projective FermatRank.ScalarChange
variable {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} (Hc : marked j₀ C₀ r₀)


variable {T : Levels β X p}
open Meridians

theorem oddAtZero.fibre_symmetries
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (hv : X.Acts O.circleMatrix) (E : Chebotarev L) (hp : ¬p ∣ D.m)
    (h : oddAtZero O Q T) (u : O.OneTurn)
    [Algebra L K] [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K)
    (hs : FieldView.Rigidity.Constants Q w Q') {t : H} {ht : t ^ D.m ≠ 1}
    (η : Between w t ht) (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    (hρ : ∀ g, T.inFibre η (Q'.emb g) (ρ g)) :
    IntegralStalk.centralSymmetry O ρ := by
  let P := (generic_gives_all GenericSets.affine_sites).line L D.m
  let s := Compass.analytic β D.m
  have c := h.tower hr hn d hv E hp
  obtain ⟨Z,hZ⟩ := odd_at_origin Q hr hn d O (h.separate hr hn d c.addition)
  obtain ⟨A,hA⟩ := Levels.realize P s (Hypersurface.slot_dimension D) hv E O.ranks (anchor_primitive hz) hp hZ.1
  change Levels.Transport.marks T s (Hypersurface.slot_dimension D) P A at hA
  intro g a
  apply hA.fibre_commutes hv (X:=O.a a.val) (fun i ↦ u.central i a) η (Q'.emb g) (hρ g).entries
  intro b hb x
  refine (T b hb).covariance (h.choose_spec b hb).2.2.1 (z:=a.val) (w:=a.val) ?_ x
  intro i
  let z : N := (a.val i).val.val
  change actOn (w.emb (Q'.emb g)) (Q.subfield z) = Q.subfield z
  apply w.e.injective
  apply Q'.e.injective
  rw [w.compat, Q'.compat, hs z,AlgEquiv.commutes]

end CharacterPair
end BUFM.PositiveBG
end

end


-- OddAtCompletions
section



/-! # Chosen Hodge–Tate and crystalline comparisons for the odd pencil -/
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
open PlaceRing RealCohomology.LocalParameter
def IntegralStalk.oneSmooth (O₁ : Operators e hz) (ρ : GK K →* Matrix O₁.W O₁.W ℤ_[p])
    (B : Rational.Models) (x : K) : Prop :=
  ∀ (v : atPrime K p) (a : O v.val), atField v.val x = into (O v.val) a → IsUnit (a^D.m-1) →
    Rational.Completion.oneBasis ρ (B p) v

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
set_option maxHeartbeats 17000000

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
variable {V : OddValues L O}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {s₁ : Compass.AnalyticAt β D.m}
    {X : Compass.Integral D.m O.W}

open Levels.Transport

open Ground.Projective FermatRank.ScalarChange
variable {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} (Hc : marked j₀ C₀ r₀)


def oddAtCompletions (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) (R₀ : Kummer.CrystallineRings)
    (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris) (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Hc : marked j₀ C₀ r₀) : Prop :=
  let Y := FermatRank.family hz C₀ (Hc.complex.formula hz j₀ C₀)
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      let η := Between.chosenPath w t ht
      letI := matrixOrder ι
      have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
        rw [← map_pow]
        exact fun h ↦ ht ((algebraMap H K).injective (h.trans (map_one _).symm))
      ∀ ρ : GK K →* Matrix O.W O.W ℤ_[p],
      (∀ g, T.inFibre η (Q'.emb g) (ρ g)) →
      (∀ j : K →+* TateFixed.A p, ∃ s : AlgebraicClosure K →+* TateFixed.A p,
        (∀ a : K, s (algebraMap K _ a) = j a) ∧
        IntegralStalk.pointHodge O ρ Y ht' (liftCompletion (standardCp p)) s) ∧
      IntegralStalk.oneSmooth O ρ R₀.cris (algebraMap H K t) ∧
        IntegralStalk.pointGraded O ρ R₀ H₀ h₀ P₀ Hc ht'

variable {T : Levels β X p} {R₀ H₀ h₀ P₀ Hc}


theorem oddAtCompletions.all
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (hv : X.Acts O.circleMatrix) (E : Chebotarev L) (hp : ¬p ∣ D.m)
    (h : oddAtZero O Q T) (u : O.OneTurn)
    (e : oddAtCompletions O Q T R₀ H₀ h₀ P₀ Hc) :
    oddFinitePeriods O Q T R₀ H₀ h₀ P₀ Hc := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx
  dsimp only
  intro ρ hρ
  obtain ⟨a,b,c⟩ := e w Q' hH hK hs z hx ρ hρ
  refine ⟨?_,fun v r h₁ h₂ ↦ (b v r h₁ h₂).every,c⟩
  intro τ
  obtain ⟨s,he,hs'⟩ := a (τ.comp (algebraMap K _))
  have ec := h.fibre_symmetries hr hn d hv E hp u w Q' hs (Between.chosenPath w z hx) ρ hρ
  exact hs'.aligned _ ec he

end CharacterPair
end BUFM.PositiveBG
end

end


-- ChosenCompletions
section



/-! # A choice of completion at each good prime and one extension per embedding -/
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

inductive OddCompletionPaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (V : RealCohomology.Descent.ProjectiveBetti.Lattice N (Slots (labels D e)) D.m)
    (i : ι) (U : OddFrame.Frame e V)
    (hV : V.j ζ⁻¹ = ComplexPoints.Compass.unit D.m)
    (ha : U.lattice.Matches V.j (ProjectiveBetti.pull V.action))
    (hc : BUFM.Dwork.DualPair.Integral.NodalOrbit.SphereDuality U V.Q.val)
    (hb : ((OddFrame.project U i).ops hz).AtInfinity U.integral)
    (atTwo : ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) U.integral 2),
        oddAtZero ((OddFrame.project U i).ops hz) Q T ∧
        oddAtPoints ((OddFrame.project U i).ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : FermatRank.ScalarChange.marked ((OddFrame.project U i).ops hz).j C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) U.integral ℓ),
        oddAtZero ((OddFrame.project U i).ops hz) Q T ∧
        oddAtPoints ((OddFrame.project U i).ops hz) Q T ∧
        oddAtCompletions ((OddFrame.project U i).ops hz) Q T R₀ H₀ h₀ P₀ hC)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromCompletions (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddCompletionPaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromCompletions.covers {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromCompletions T H)
    (E : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) : OddFromIndividualCovers T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨V,j,U,hV,ha,hc,hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  let O := (OddFrame.project U j).ops hz
  have hv : U.integral.Acts O.circleMatrix :=
    (OddFrame.rotates U j hz ha hV).all O.period U.meridian
  have pc : OddFrame.pairing U := ⟨BUFM.Singular.Cell.Horn.sphere_class _,hc.intersection⟩
  have u : O.OneTurn := (OddFrame.fibre U j hz ha (pc.disk j).node).toLocal.one.variation.turn
  obtain ⟨C,r,hC,b,hb'⟩ := w
  refine .sheaves V j U hV ha hc hb t ⟨C,r,hC,b,?_⟩
  intro ℓ hl hℓ hi hj
  obtain ⟨Y,H,J,F⟩ := hb' ℓ hℓ hi hj
  have hu : ¬ℓ ∣ D.m := by
    intro he
    have he' : ℓ ∣ ℓ-1 := he.trans hj
    have := Nat.le_of_dvd (show 0 < ℓ-1 by omega) he'
    omega
  exact ⟨Y,H,J,F.all hr hn d hv (E L) hu H u⟩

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

inductive EvenCompletionPaths (P : ReciprocitySystem.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K)
    (U : Circles.EvenFrame.Frame Y)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (ha : Circles.EvenFrame.acts U) (hf : Circles.EvenFrame.flip U)
    (hn : BUFM.Dwork.DualPair.Integral.NodalOrbit.SphereDuality U Y.L.Q.val)
    (s : Circles.fromLoops hω (Y.ranked hω) (Fintype.card ι) U.integral)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (T : Levels Y.L.j U.integral p),
        T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val ∧
        Y.overBase T ∧
        evenAtPoints (C:=Y.betti) T hω ∧
        evenAtCompletions (C:=Y.betti) T P M hω (Fintype.card ι))

def EvenFromCompletions (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenCompletionPaths Q.family.inertiaSystem M m K ι ht dim ho he

theorem EvenFromCompletions.covers {M : Rational.Models} (e : EvenFromCompletions.{u} M)
     :
    EvenFromIndividualCovers.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ,Y,U,hω,ha,hf,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  refine ⟨Q,hQ,.sheaves Y U hω ha hf hnod s ?_⟩
  intro p hp hp₂ hpm
  obtain ⟨T,z,u,v,w⟩ := t p hp₂ hpm
  exact ⟨T,z,u,v,w.all⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end
