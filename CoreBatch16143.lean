import CoreBatch16141
import CoreBatch16124
import CoreBatch16135


-- CanonicalFibrePeriods
section


/-! # The period comparisons of the same continuous stalk as the traces -/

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

def oddStalkLocalPeriods (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) (R₀ : Kummer.CrystallineRings)
    (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris) (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Hc : marked j₀ C₀ r₀) (c : T.Tower) : Prop :=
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
      let ρ := (c.stalk η).comp Q'.emb
      (∀ j : K →+* TateFixed.A p, ∃ s : AlgebraicClosure K →+* TateFixed.A p,
        (∀ a : K, s (algebraMap K _ a) = j a) ∧
        IntegralStalk.pointHodge O ρ Y ht' (liftCompletion (standardCp p)) s) ∧
      IntegralStalk.nonzeroSmooth O ρ R₀.cris (algebraMap H K t) ∧
        IntegralStalk.pointSection O ρ R₀ H₀ h₀ P₀ Hc ht'

variable {T : Levels β X p} {R₀ H₀ h₀ P₀ Hc}


omit [DecidableEq ι] in
theorem oddStalkLocalPeriods.localFields (c : T.Tower) (h : oddStalkLocalPeriods O Q T R₀ H₀ h₀ P₀ Hc c) :
    oddOverLocalFields O Q T R₀ H₀ h₀ P₀ Hc := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx
  dsimp only
  intro ρ hρ
  let η := Between.chosenPath w z hx
  have he : ρ = (c.stalk η).comp Q'.emb :=
    MonoidHom.ext fun g ↦ Levels.fibre_unique (hρ g) (c.agrees η (Q'.emb g))
  subst ρ
  exact h w Q' hH hK hs z hx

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

open LinePaths.GeometricLine.Base CategoryTheory
open Specialization.RadicalCover.Generic.Splitting
variable [NumberField K] {P : PointedLine K m} {U₀ : Circles C P.pr}
    {F : FermatCoefficients C p} {a : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Untwisted PrimeAction Induction LocalParameter DirectArtin

open Descent.TwistedTrace
attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
open PrimeAction

variable {Z₀ : EvenValues C} {B₀ : AllCoordinates C}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure K →+* ℂ} {s₁ : Compass.AnalyticAt β m}
    {X : Compass.Integral m C.W} {ht : 2 < m} {b₀ : ZMod m → GL C.W ℤ}

open Levels.Transport


open SinglePlace.BaseChange.Satake.Cuspidal
open Descent.ProjectiveBetti Meridians Dwork.Fermat
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 740000
def evenStalkLocalPeriods {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
     (M : Rational.Models)
    (hω : IsPrimitiveRoot ω m) (n : ℕ) (c : T.Tower) :
    Prop :=
  m ∣ p-1 →
    let V := (fixedLattice.{u} p).valn
    haveI := (fixedLattice.{u} p).char
    let κ := (fixedLattice.{u} p).identify
    let j := fieldChoice p K
    let A := (C.stalk (world V)).projector hω (Betti.chosenAt j hω) n
    ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1),
    let η := Between.chosenPath Y x hx
    let ρ := c.stalk η
    pointPole ρ m x κ.toRingHom A n ∧
    (∀ v : atPrime L p, (atField v.val x)^m ≠ 1 →
      ∀ a : O v.val, atField v.val x = into (O v.val) a → IsUnit (a^m-1) →
      Rational.Completion.oneBasis ρ (M p) v) ∧
    (∀ (z : Place L) (hz : Primes.below z = p), (atField z x)^m ≠ 1 →
      ∀ a : O z, atField z x = into (O z) a → a ∈ IsLocalRing.maximalIdeal (O z) →
      ∃ (w : RootIdeal L) (hw : Above w z),
        powerFlag ρ m κ.toRingHom A n ⟨z,w,hz,hw⟩)


theorem evenStalkLocalPeriods.localFields {T : Levels β X p} {hω : IsPrimitiveRoot ω m}
    {M : Rational.Models} {n : ℕ} (c : T.Tower) (h : evenStalkLocalPeriods (C:=C) T M hω n c) :
    evenWithLocalPowers (C:=C) T M hω n := by
  intro hd
  dsimp only
  intro L _ _ _ Y hr x hx ρ hρ
  let η := Between.chosenPath Y x hx
  have he : ρ = c.stalk η := MonoidHom.ext fun g ↦ Levels.fibre_unique (hρ g) (c.agrees η g)
  subst ρ
  exact h hd Y hr x hx

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- MarkedStalks
section




/-! # Reconstructing both integral stalks before comparing the moving fibres -/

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

set_option maxHeartbeats 4400000

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle



theorem markedRotations {N : Type u} [Field N] [NumberField N] {D : Numbers}
    {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r)
    {ζ : N} (hz : IsPrimitiveRoot ζ D.m)
    (V : RealCohomology.Descent.ProjectiveBetti.Lattice N (Slots (labels D e)) D.m)
    (j : ι) (U : OddFrame.Frame e V)
    (hV : V.j ζ⁻¹ = ComplexPoints.Compass.unit D.m)
    (ha : U.lattice.Matches V.j (ProjectiveBetti.pull V.action)) :
    U.integral.Acts ((OddFrame.project U j).ops hz).circleMatrix := by
  let O := (OddFrame.project U j).ops hz
  exact (OddFrame.rotates U j hz ha hV).all O.period U.meridian

theorem reconstructOdd (hF : BUFM.Singular.Central.Fourier.Chenevert.{u})
    (hD : BUFM.Singular.Central.FermatTopology.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) (E : Chebotarev L) {p : ℕ} [Fact p.Prime] (hp : ¬p ∣ D.m)
    (C₀ : BettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.basis (oddOrigin hD D e) p)
    (hc : BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom)
    (hz₀ : let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
       oddTraceZero ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T) :
    (BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)).Tower := by
  let G := oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)
  let O := (OddFrame.project (Y:=G.projective) G.U (oddIndex e)).ops hz
  let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
  have hv := markedRotations e hz G.projective (oddIndex e) G.U
    (oddMark_normalization hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) G.agrees
  have ht : oddRationalZero O Q T := by
    obtain ⟨B,hB⟩ := BettiCovers.recover (oddOrigin hD D e) C₀ (Equiv.refl _)
      Q.subfield.toRingHom hz (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd) hc
    refine ⟨B,fun a ha ↦ ?_⟩
    obtain ⟨ha₁,ha₂,ha₃⟩ := hB a ha
    exact ⟨ha₁,ha₂,ha₃,hz₀ a ha⟩
  exact ht.counts.test.tower hr hn d hv E hp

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


theorem reconstructEven (hF : BUFM.Singular.Central.Fourier.Chenevert.{u})
    (hD : BUFM.Singular.Central.FermatTopology.{u})
    {m : ℕ} [Fact m.Prime] {K : Type u} [Field K] [NumberField K]
    (hm : 2 < m) (hr : RealBase K) (ht : RootTrace m K) (ho : Odd m)
    (E : Chebotarev K) {p : ℕ} [Fact p.Prime] (hp : ¬p ∣ m)
    (C₀ : BettiCovers (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.L.j (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U.integral (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U.basis (evenOrigin hD m hm ho) p)
    (hc : BettiCovers.natural (evenOrigin hD m hm ho) C₀ (BUFM.Singular.Central.evenLabels m) (RingHom.id (AlgebraicClosure K)))
    (hj : (∀ a ha, BettiLevel.reversed (evenOrigin hD m hm ho) (C₀ a ha) (Circles.Nodal.reverseSlots (Circles.Nodal.coordinates m))))
    (hz₀ : let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree hm ho)
       T.fullTraceZero (RingHom.id _) ((evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.entire ht.choose_spec.1).a) :
    (BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree hm ho)).Tower := by
  let G := evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)
  let Y := G.reversal
  let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree hm ho)
  obtain ⟨b,hv,_,_⟩ := Circles.EvenFrame.loops (Y:=G.reversal) G.U ht.choose_spec.1 G.acts
  have hz : T.fermatRationalZero (RingHom.id _) (Y.entire ht.choose_spec.1).a Y.L.Q.val := by
    obtain ⟨B,hB⟩ := BettiCovers.recover (evenOrigin hD m hm ho) C₀ (BUFM.Singular.Central.evenLabels m)
      (RingHom.id _) ht.choose_spec.1 (BUFM.Singular.Central.Orientation.odd_degree hm ho) hc
    refine ⟨B,fun a ha ↦ ?_⟩
    obtain ⟨ha₁,ha₂,ha₃⟩ := hB a ha
    exact ⟨ha₁,ha₂,ha₃,hz₀ a ha⟩
  have hj' : Y.overBase T := by
    intro a ha
    exact BettiLevel.reversal_formula (evenOrigin hD m hm ho) (C₀ a ha)
      (BUFM.Singular.Central.Orientation.odd_degree hm ho)
      (Circles.Nodal.reverseSlots (Circles.Nodal.coordinates m)) BUFM.Singular.Central.inverseSlots (hj a ha)
  have hodd : Odd (m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  exact Y.tower ht.choose_spec.1 hr ht hm hv E hp (hz.counts hodd).test hj'

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- FibreComparisonPaths
section



/-! # One integral stalk at all the moving fibres of the pencils -/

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


inductive OddCanonicalFibrePaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (hb : ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz).Katz (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral)
    (atTwo : ∃ (C₀ : BettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.basis (oddOrigin hD D e) 2),
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddFermatLift ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddStalkTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : BUFM.Singular.Central.Fourier.AtZero (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (C₀ : BettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.basis (oddOrigin hD D e) ℓ),
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddFermatLift ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddStalkTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c ∧
        oddStalkLocalPeriods ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ (hC.marked (slot_count (admissible D e).injective)) c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromCanonicalFibres (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddCanonicalFibrePaths hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e




theorem OddFromCanonicalFibres.katz {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}

    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromCanonicalFibres hF hD T H)
    (E : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) : OddFromKatz hF hD T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e


  refine .sheaves hb ?_ ?_
  · obtain ⟨C₀,hc,hz₀,hy⟩ := t
    have h₂ : ¬2 ∣ D.m := fun he ↦ Nat.not_even_iff_odd.mpr D.odd (even_iff_two_dvd.mpr he)
    have u := reconstructOdd hF hD Q hr hn d hz e (E L) h₂ C₀ hc hz₀.trace
    exact ⟨C₀,hc,hz₀.trace,oddStalkTrace.rational u (hy u)⟩
  obtain ⟨C,r,hC,b,hw⟩ := w
  refine ⟨C,r,hC,b,?_⟩
  intro ℓ _ hℓ hk hd
  obtain ⟨C₀,hc,hz₀,hy⟩ := hw ℓ hℓ hk hd
  have hp : ¬ℓ ∣ D.m := by
    intro hm
    have h := Nat.le_of_dvd (show 0 < ℓ-1 by omega) (hm.trans hd)
    omega
  have u := reconstructOdd hF hD Q hr hn d hz e (E L) hp C₀ hc hz₀.trace
  obtain ⟨hf,hp'⟩ := hy u
  exact ⟨C₀,hc,hz₀.trace,oddStalkTrace.rational u hf,oddStalkLocalPeriods.localFields u hp'⟩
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

inductive EvenCanonicalFibrePaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models)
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
        T.fullFermatLift (RingHom.id _) ((evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.entire ht.choose_spec.1).a ∧
        ∀ c : T.Tower, evenStalkTrace (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T ht.choose_spec.1 c ∧
        evenStalkLocalPeriods (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T M ht.choose_spec.1 (Fintype.card ι) c)

def EvenFromCanonicalFibres (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ hm : 2 < m, 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      EvenCanonicalFibrePaths hF hD M m K ι ht dim ho he hm

theorem EvenFromCanonicalFibres.image {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}

    {M : Rational.Models} (e : EvenFromCanonicalFibres hF hD M)
    (E : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) : EvenFromImage hF hD M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho



  refine .sheaves s ?_
  intro p _ hp hm'
  obtain ⟨C₀,hc,hj,hz,hy⟩ := t p hp hm'
  have hodd : Odd (m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  have u := reconstructEven hF hD hm hr ht ho (E K) hm' C₀ hc hj (hz.trace hm ho)
  obtain ⟨hf,hp'⟩ := hy u
  exact ⟨C₀,hc,hj,hz.trace hm ho,evenStalkTrace.rational hodd u hf,evenStalkLocalPeriods.localFields u hp'⟩
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- SmoothStalk
section



/-! # Trace tests using smooth and finite étale charts at all good reductions -/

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

def Operators.atlasOrigin (O : Operators e hz) {p : ℕ} [Fact p.Prime] {a : ℕ} (A : Matrix O.W O.W (ZMod (p^a)))
    {v : Place N} (hv : v ∉ atPrime N D.m) : Prop := by
  haveI := res_max v
  exact FixedWord.smoothOrigin p a D.m (Primes.norm v)
    (0 : AlgebraicClosure (residueAt v))
    (Hypersurface.diagonal (m:=D.m) (I:=Slots (labels D e))) A
    (fun z ↦ O.a (matchRoots (PositiveBG.Orientation.tag_primitive hz hv) (anchor_primitive hz) ∘ z))

def Operators.atlasMoving (O : Operators e hz) {β t : K} {v : Place K} {p : ℕ} [Fact p.Prime]
    (hb : IsPrimitiveRoot β D.m) (r : ReductionAt v t D.m) (A : Matrix O.W O.W ℤ_[p]) :
    Prop := by
  haveI := res_max v
  exact FixedWord.smoothPullbacks p D.m (Primes.norm v) r.geometric
    (fun z : Diagonal.symmetry (labels D e) _ ↦ Hypersurface.diagonal z.val) A
    (fun z ↦ O.a (matchRoots (PositiveBG.Orientation.tag_primitive hb r.good)
        (anchor_primitive hz) ∘ z.val))

def oddAtlasOrigin (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) : Prop :=
  ∀ a ha, ∀ z : Frobenius N, z.v ∉ atPrime N p → ∀ hv : z.v ∉ atPrime N D.m,
      O.atlasOrigin ((T a ha).columns (Q.emb z.φ⁻¹)) hv

def oddAtlasTrace (O : Operators e hz)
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
          O.atlasMoving ht' r (c.stalk η (Q'.emb z.φ⁻¹))




theorem oddAtlasOrigin.lift (h : oddAtlasOrigin O Q T) : oddFermatLift O Q T := by
  intro a ha z hp hv
  haveI := res_max z.v
  exact FixedWord.smoothOrigin.old (h a ha z hp hv)

omit [NumberField N] in
theorem oddAtlasTrace.stalk (c : T.Tower) (h : oddAtlasTrace O Q T c) :
    oddStalkTrace O Q T c := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx η ht' f hp r
  haveI := res_max f.v
  exact FixedWord.smoothPullbacks.old (h w Q' hH hK hs z hx f hp r)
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
def fullAtlasOrigin (T : Levels β V p) (φ : K →+* AlgebraicClosure L)
    (r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ) : Prop :=
  ∀ a ha, ∀ z : Frobenius L, z.v ∉ Reduction.atPrime L p → z.v ∉ Reduction.atPrime L m →
      fixesRoots m z.φ⁻¹ →
        FixedWord.smoothOrigin p a m (Primes.norm z.v) 0 (residueAction z φ)
          ((T a ha).columns z.φ⁻¹) (fun t ↦ r₁ t)


theorem fullAtlasOrigin.lift (h : T.fullAtlasOrigin φ r₁) :
    T.fullFermatLift φ r₁ := by
  intro a ha z hp hv hf
  exact FixedWord.smoothOrigin.old (h a ha z hp hv hf)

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


def evenAtlasTrace {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
    (hω : IsPrimitiveRoot ω m) (c : T.Tower) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      let η := Between.chosenPath Y x hx
      ∀ z : Frobenius L, z.v ∉ atPrime L p →
        ∀ h : ReductionAt z.v x m,
          Hypersurface.Geometric.FixedWord.smoothPullbacks p m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) (c.stalk η z.φ⁻¹)
            (fun g ↦ C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))



theorem evenAtlasTrace.stalk {hω : IsPrimitiveRoot ω m} (c : T.Tower)
    (h : evenAtlasTrace (C:=C) T hω c) : evenStalkTrace (C:=C) T hω c := by
  intro L _ _ _ Y hr t ht η f hp r
  exact Hypersurface.Geometric.FixedWord.smoothPullbacks.old (h Y hr t ht f hp r)

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- SmoothPencilPaths
section



/-! # Both pencils via the smooth affine charts -/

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


inductive OddAtlasPaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (hb : ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz).Katz (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral)
    (atTwo : ∃ (C₀ : BettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.basis (oddOrigin hD D e) 2),
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddAtlasOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddAtlasTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : BUFM.Singular.Central.Fourier.AtZero (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (C₀ : BettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.basis (oddOrigin hD D e) ℓ),
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddAtlasOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddAtlasTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c ∧
        oddStalkLocalPeriods ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ (hC.marked (slot_count (admissible D e).injective)) c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromAtlas (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddAtlasPaths hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e




theorem OddFromAtlas.canonical {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromAtlas hF hD T H) :
    OddFromCanonicalFibres hF hD T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  refine .sheaves hb ?_ ?_
  · obtain ⟨C₀,hc,hz₀,hy⟩ := t
    exact ⟨C₀,hc,hz₀.lift,fun u ↦ oddAtlasTrace.stalk u (hy u)⟩
  obtain ⟨C,r,hC,b,hw⟩ := w
  refine ⟨C,r,hC,b,?_⟩
  intro ℓ _ hℓ hk hd
  obtain ⟨C₀,hc,hz₀,hy⟩ := hw ℓ hℓ hk hd
  exact ⟨C₀,hc,hz₀.lift,fun u ↦ ⟨oddAtlasTrace.stalk u (hy u).1,(hy u).2⟩⟩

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

inductive EvenAtlasPaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models)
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
        T.fullAtlasOrigin (RingHom.id _) ((evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.entire ht.choose_spec.1).a ∧
        ∀ c : T.Tower, evenAtlasTrace (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T ht.choose_spec.1 c ∧
        evenStalkLocalPeriods (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T M ht.choose_spec.1 (Fintype.card ι) c)

def EvenFromAtlas (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ hm : 2 < m, 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      EvenAtlasPaths hF hD M m K ι ht dim ho he hm

theorem EvenFromAtlas.canonical {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {M : Rational.Models} (e : EvenFromAtlas hF hD M) :
    EvenFromCanonicalFibres hF hD M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  refine .sheaves s ?_
  intro p _ hp hm'
  obtain ⟨C₀,hc,hj,hz,hy⟩ := t p hp hm'
  exact ⟨C₀,hc,hj,hz.lift,fun u ↦ ⟨evenAtlasTrace.stalk u (hy u).1,(hy u).2⟩⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- GradedPolePaths
section



/-! # The odd pencil via graded residues -/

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


inductive OddGradedPolePaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (hb : ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz).Katz (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral)
    (atTwo : ∃ (C₀ : BettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.basis (oddOrigin hD D e) 2),
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddAtlasOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddAtlasTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : BUFM.Singular.Central.Fourier.AtPole (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (C₀ : BettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.basis (oddOrigin hD D e) ℓ),
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddAtlasOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddAtlasTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c ∧
        oddStalkLocalPeriods ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ ((hC.origin).marked (slot_count (admissible D e).injective)) c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromGradedPoles (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddGradedPolePaths hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e




theorem OddFromGradedPoles.atlas {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromGradedPoles hF hD T H) :
    OddFromAtlas hF hD T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  obtain ⟨C,r,hC,b,hw⟩ := w
  exact .sheaves hb t ⟨C,r,hC.origin,b,hw⟩

end CharacterPair
end BUFM.PositiveBG
end

end
