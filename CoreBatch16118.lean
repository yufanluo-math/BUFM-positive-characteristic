import CoreBatch16114
import CoreBatch16105
import CoreBatch16116
import CoreBatch16112
import CoreBatch00693


-- StalkPeriods
section




/-! # Testing the periods of the constructed representation on a fixed path -/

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


def oddStalkPeriods (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] {T : Levels β X p} (c : T.Tower) (R₀ : Kummer.CrystallineRings)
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
      let ρ := (c.stalk η).comp Q'.emb
      (∀ s : AlgebraicClosure K →+* TateFixed.A p,
        IntegralStalk.pointHodge O ρ Y ht' (liftCompletion (standardCp p)) s) ∧
      IntegralStalk.pointSmooth O ρ R₀.cris (algebraMap H K t) ∧
        IntegralStalk.pointGraded O ρ R₀ H₀ h₀ P₀ Hc ht'



variable {T : Levels β X p} {R₀ H₀ h₀ P₀ Hc}

omit [DecidableEq ι] in
theorem oddStalkPeriods.graded {c : T.Tower} (h : oddStalkPeriods O Q c R₀ H₀ h₀ P₀ Hc) :
    OddGradedFibre O Q T R₀ H₀ h₀ P₀ Hc := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx
  let η := Between.chosenPath w z hx
  refine ⟨η,fun ρ hρ ↦ ?_⟩
  have he : ρ = (c.stalk η).comp Q'.emb := MonoidHom.ext fun g ↦
    (hρ g).unique (c.entries η (Q'.emb g))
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

def evenStalkPeriods {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] {T : Levels β X p} (c : T.Tower)
     (D : ReciprocitySystem.{u}) (M : Rational.Models)
    (hω : IsPrimitiveRoot ω m) (n : ℕ) :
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
      pointCompletion ρ M v) ∧
    (∀ v : PointAt L p, (atField v.v x)^m ≠ 1 →
      ∀ a : O v.v, atField v.v x = into (O v.v) a → a ∈ IsLocalRing.maximalIdeal (O v.v) →
      pointFlag ρ m D κ.toRingHom A n v)



theorem evenStalkPeriods.periods {T : Levels β X p} {D : ReciprocitySystem.{u}}
    {M : Rational.Models} {hω : IsPrimitiveRoot ω m} {n : ℕ} {c : T.Tower}
    (h : evenStalkPeriods (C:=C) c D M hω n) :
    EvenPeriodFibre (C:=C) T D M hω n := by
  intro hd
  dsimp only
  intro L _ _ _ Y hr x hx
  let η := Between.chosenPath Y x hx
  refine ⟨η,fun ρ hρ ↦ ?_⟩
  have he : ρ = c.stalk η := MonoidHom.ext fun g ↦ (hρ g).unique (c.entries η g)
  subst ρ
  exact h hd Y hr x hx

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- FinitePeriods
section


/-! # Period comparisons expressed solely in terms of labelled finite fibres -/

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

def oddFinitePeriods (O : Operators e hz)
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
      (∀ s : AlgebraicClosure K →+* TateFixed.A p,
        IntegralStalk.pointHodge O ρ Y ht' (liftCompletion (standardCp p)) s) ∧
      IntegralStalk.pointSmooth O ρ R₀.cris (algebraMap H K t) ∧
        IntegralStalk.pointGraded O ρ R₀ H₀ h₀ P₀ Hc ht'

variable {T : Levels β X p} {R₀ H₀ h₀ P₀ Hc}

omit [DecidableEq ι] in

theorem oddFinitePeriods.stalk (c : T.Tower)
    (h : oddFinitePeriods O Q T R₀ H₀ h₀ P₀ Hc) :
    oddStalkPeriods O Q c R₀ H₀ h₀ P₀ Hc := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx
  let η := Between.chosenPath w z hx
  exact h w Q' hH hK hs z hx ((c.stalk η).comp Q'.emb) (fun g ↦ c.agrees η (Q'.emb g))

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

def evenFinitePeriods {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
     (D : ReciprocitySystem.{u}) (M : Rational.Models)
    (hω : IsPrimitiveRoot ω m) (n : ℕ) :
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
    ∀ ρ : GK L →* Matrix C.W C.W ℤ_[p],
    (∀ g, T.inFibre η g (ρ g)) →
    pointPole ρ m x κ.toRingHom A n ∧
    (∀ v : atPrime L p, (atField v.val x)^m ≠ 1 →
      ∀ a : O v.val, atField v.val x = into (O v.val) a → IsUnit (a^m-1) →
      pointCompletion ρ M v) ∧
    (∀ v : PointAt L p, (atField v.v x)^m ≠ 1 →
      ∀ a : O v.v, atField v.v x = into (O v.v) a → a ∈ IsLocalRing.maximalIdeal (O v.v) →
      pointFlag ρ m D κ.toRingHom A n v)

theorem evenFinitePeriods.stalk {T : Levels β X p} {D : ReciprocitySystem.{u}}
    {M : Rational.Models} {hω : IsPrimitiveRoot ω m} {n : ℕ} (c : T.Tower)
    (h : evenFinitePeriods (C:=C) T D M hω n) :
    evenStalkPeriods (C:=C) c D M hω n := by
  intro hd
  dsimp only
  intro L _ _ _ Y hr x hx
  let η := Between.chosenPath Y x hx
  exact h hd Y hr x hx (c.stalk η) (c.agrees η)
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- CupPermutations
section


/-! # Recovering addition on a single cover from its cup pairing -/

noncomputable section
open Matrix
namespace BUFM.PositiveBG
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

/-- A bijection admitting a multiplier for a perfect pairing is additive,
also in characteristic two and over the nonreduced coefficient rings. -/
theorem additive_of_multiplier {R : Type*} [CommRing R] (J : GL W R)
    (σ : Equiv.Perm (W → R)) (c : R)
    (h : ∀ v w, σ v ⬝ᵥ (J.val *ᵥ σ w) = c * (v ⬝ᵥ (J.val *ᵥ w)))
    (x y : W → R) : σ (x+y) = σ x + σ y := by
  funext i
  obtain ⟨w,hw⟩ := σ.surjective ((J⁻¹).val *ᵥ Pi.single i 1)
  have he : J.val *ᵥ σ w = Pi.single i 1 := by
    rw [hw,mulVec_mulVec,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mulVec]
  have ha : σ (x+y) ⬝ᵥ (J.val *ᵥ σ w) = (σ x + σ y) ⬝ᵥ (J.val *ᵥ σ w) := by
    rw [add_dotProduct,h,h,h,add_dotProduct,mul_add]
  rw [he,dotProduct_single,dotProduct_single,mul_one,mul_one] at ha
  exact ha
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


namespace Level
variable (T : Level β V p a)

theorem cupFunction.permutation {J : Matrix W W ℤ} (h : T.cupFunction J)
    (g : GK L) (v w : W → ZMod (p^a)) :
    (T.origin g v) ⬝ᵥ ((Int.castRingHom _).mapMatrix J *ᵥ (T.origin g w)) =
      toZModPow a ((epsilon L p g)^((2:ℤ)-m)).val *
        (v ⬝ᵥ ((Int.castRingHom _).mapMatrix J *ᵥ w)) := by
  by_cases ha : a = 0
  · subst a
    letI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  haveI : Fact (1 < p^a) := ⟨one_lt_pow₀ (Fact.out : Nat.Prime p).one_lt ha⟩
  obtain ⟨z,hz,n,x,y,d,H⟩ := h
  let c := toZModPow a (epsilon L p g).val
  let u := MulSemiringAction.toRingAut (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)
    (AlgebraicClosure L) g
  have hg : actOn g z = z^c.val := CyclotomicCharacter.spec p u z (n:=a) hz.pow_eq_one
  have e := congrArg (actOn g) (H v w 1)
  simp only [one_pow,mul_one,ZMod.val_one,pow_one,map_sum,map_mul,map_pow,hg] at e
  have t := H (T.origin g v) (T.origin g w) c
  simp only [zero_eval] at t
  have q := e.symm.trans t
  rw [← pow_mul] at q
  have eq := distinguish hz (NeZero.pos _) q
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at eq
  exact readTwist (NeZero.pos m) _ _ _ eq


theorem cupFunction.linear {J : GL W ℤ} (h : T.cupFunction J.val)
    (g : GK L) : T.linear g := by
  have ha := additive_of_multiplier
    (GeneralLinearGroup.map (Int.castRingHom (ZMod (p^a))) J) (T.origin g)
    (toZModPow a ((epsilon L p g)^((2:ℤ)-m)).val) (h.permutation T g)
  let f := (AddMonoidHom.mk' (T.origin g) ha).toZModLinearMap (p^a)
  have hf (v) : T.origin g v = LinearMap.toMatrix' f *ᵥ v := by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  intro v
  unfold columns
  rw [Recovered.columns_of_matrix hf]
  exact hf v

end Level
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

end


-- RegularOperators
section



/-! # Descent to actual coordinates of the integral cover at zero -/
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


open BUFM.FiniteInterpolation

def baseScalars (C : U.CoverOn) : L →+* C.A := (algebraMap U.R C.A).comp (algebraMap L U.R)

omit [NumberField L] in
theorem on_scalars (C : U.CoverOn) (x : C.atZero) (k : L) :
    x (baseScalars C k) = algebraMap L (AlgebraicClosure L) k := by
  letI := (U.evaluate (initial L m)).toRingHom.toAlgebra
  rw [baseScalars,RingHom.comp_apply,AlgHom.commutes]
  exact (U.evaluate (initial L m)).commutes k

namespace Level
variable (T : Level β V p a)

theorem regular_operator {G : Type u} [Finite G] {I : Type v}
    (ξ : G → I → AlgebraicClosure L) (hi : Function.Injective ξ)
    (A : G → Matrix W W ℤ)
    (h : ∀ (g : GK L) (z : G), ∃ w, (∀ i, actOn g (ξ z i) = ξ w i) ∧
      ∀ v, T.origin g ((Int.castRingHom _).mapMatrix (A z) *ᵥ v) =
        (Int.castRingHom _).mapMatrix (A w) *ᵥ T.origin g v) :
    T.restrictedOperators ξ A := by
  let U := chosen L m
  let C := GroundLine.changeBase p U T.V
  letI := (U.evaluate (initial L m)).toRingHom.toAlgebra
  letI := Fintype.ofFinite G
  let S := G × (W → ZMod (p^a))
  letI : Fintype S := inferInstanceAs (Fintype (G × (W → ZMod (p^a))))
  let x : S → C.A ⊕ I → AlgebraicClosure L :=
    fun z ↦ Sum.elim (T.zero z.2) (ξ z.1)
  have hx : Function.Injective x := by
    intro z w e
    apply Prod.ext
    · exact hi (funext fun i ↦ congrFun e (.inr i))
    · exact T.zero.injective (points_equal fun b ↦ congrFun e (.inl b))
  intro b
  let f : S → AlgebraicClosure L :=
    fun z ↦ T.zero ((Int.castRingHom _).mapMatrix (A z.1) *ᵥ z.2) b
  have he (g : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) (z : S) :
      ∃ w, (∀ i, g (x z i) = x w i) ∧ g (f z) = f w := by
    obtain ⟨t,ht,hw⟩ := h g z.1
    refine ⟨(t,T.origin g z.2),?_,?_⟩
    · rintro (c|i)
      · exact (T.zero_eval g z.2 c).symm
      exact ht i
    · change actOn g (T.zero _ b) = T.zero ((Int.castRingHom _).mapMatrix (A t) *ᵥ _) b
      rw [← zero_eval,hw]
  obtain ⟨Q,hQ⟩ := equivariant hx he
  refine ⟨parameters (baseScalars C) Q,fun z v ↦ ?_⟩
  exact ((substitute (baseScalars C) Q (T.zero v).toRingHom (ξ z)
    (on_scalars C (T.zero v))).trans (hQ (z,v))).symm

end Level

end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

end


-- TateValues
section


/-! # The evaluation of a Tate-twisted pairing on copies of a root of unity -/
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


open BUFM.FiniteInterpolation

namespace Level

omit [NeZero m] in
theorem eval_product {E : Type*} [Field E] {z : E} {d : ℕ}
    (hz : IsPrimitiveRoot z d) (c k : ZMod d) :
    (z^c.val)^k.val = z^(c*k).val := by
  rw [← pow_mul,ZMod.val_mul]
  have h := pow_mod_orderOf z (c.val * k.val)
  rw [← hz.eq_orderOf] at h
  exact h.symm

theorem twist_identity (u : ℤ_[p]ˣ) (x k : ZMod (p^a)) :
    toZModPow a u.val * (x * k^(m-1)) =
      toZModPow a ((u^((2:ℤ)-m)).val) * x * (toZModPow a u.val * k)^(m-1) := by
  have e : (u^((2:ℤ)-m)).val * u.val^(m-1) = u.val := by
    rw [← Units.val_pow_eq_pow_val,← Units.val_mul,← zpow_natCast,← _root_.zpow_add,
      show ((2:ℤ)-m) + ((m-1:ℕ):ℤ) = 1 by have := NeZero.pos m; omega,_root_.zpow_one]
  have he := congrArg (toZModPow a) e
  rw [map_mul,map_pow] at he
  rw [mul_pow]
  conv => lhs; lhs; rw [← he]
  ac_rfl

theorem power_move (g : GK L) (z : AlgebraicClosure L) (hz : IsPrimitiveRoot z (p^a))
    (k : ZMod (p^a)) :
    actOn g (z^k.val) = z^(toZModPow a (epsilon L p g).val * k).val := by
  let u := MulSemiringAction.toRingAut (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)
    (AlgebraicClosure L) g
  have hg : actOn g z = z^(toZModPow a (epsilon L p g).val).val :=
    CyclotomicCharacter.spec p u z (n:=a) hz.pow_eq_one
  rw [map_pow,hg,eval_product hz]

end Level

end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

end


-- RegularCup
section


/-! # Galois descent of the finite cup product to an equation on the cover -/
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


open BUFM.FiniteInterpolation

namespace Level
variable (T : Level β V p a)

def gramValue (J : Matrix W W ℤ) (v w : W → ZMod (p^a)) :=
  v ⬝ᵥ ((Int.castRingHom _).mapMatrix J *ᵥ w)

theorem regular_cup (J : Matrix W W ℤ)
    (h : ∀ (g : GK L) v w, gramValue J (T.origin g v) (T.origin g w) =
      toZModPow a ((epsilon L p g)^((2:ℤ)-m)).val * gramValue J v w) :
    T.cupFunction J := by
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure L) (p^a)
  let U := chosen L m
  let C := GroundLine.changeBase p U T.V
  letI := (U.evaluate (initial L m)).toRingHom.toAlgebra
  let I := (W → ZMod (p^a)) × (W → ZMod (p^a)) × ZMod (p^a)
  letI : Fintype I := inferInstanceAs
    (Fintype ((W → ZMod (p^a)) × (W → ZMod (p^a)) × ZMod (p^a)))
  let x : I → C.A ⊕ C.A ⊕ Unit → AlgebraicClosure L :=
    fun t ↦ inputs (T.zero t.1).toRingHom (T.zero t.2.1).toRingHom (z^t.2.2.val)
  have hx : Function.Injective x := by
    intro u v e
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact T.zero.injective (points_equal fun c ↦ congrFun e (.inl c))
    · exact T.zero.injective (points_equal fun c ↦ congrFun e (.inr (.inl c)))
    · exact ZMod.val_injective _ (hz.pow_inj u.2.2.val_lt v.2.2.val_lt
        (congrFun e (.inr (.inr ()))))
  let f : I → AlgebraicClosure L :=
    fun t ↦ z^(gramValue J t.1 t.2.1 * t.2.2^(m-1)).val
  have he (g : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) (t : I) :
      ∃ b, (∀ i, g (x t i) = x b i) ∧ g (f t) = f b := by
    refine ⟨(T.origin g t.1,T.origin g t.2.1,toZModPow a (epsilon L p g).val * t.2.2),?_,?_⟩
    · rintro (b|b|_)
      · exact (T.zero_eval g t.1 b).symm
      · exact (T.zero_eval g t.2.1 b).symm
      exact power_move g z hz t.2.2
    · change actOn g (z^(gramValue J t.1 t.2.1 * t.2.2^(m-1)).val) =
        z^(gramValue J (T.origin g t.1) (T.origin g t.2.1) *
          (toZModPow a (epsilon L p g).val * t.2.2)^(m-1)).val
      rw [power_move _ _ hz,h,twist_identity]
  obtain ⟨Q,hQ⟩ := equivariant hx he
  obtain ⟨n,u,v,d,hd⟩ := expansion (E:=AlgebraicClosure L) (baseScalars C) Q
  refine ⟨z,hz,n,u,v,d,fun r s k ↦ ?_⟩
  exact (hd (T.zero r).toRingHom (T.zero s).toRingHom (z^k.val)
    (on_scalars C (T.zero r))).trans (hQ (r,s,k))

end Level

end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

end


-- CrystallineTransport
section


/-! # Transport of an invariant crystalline basis at a fixed completion -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
open OrderedFlag RationalPeriods
namespace Completion
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {v : PointAt K p}


variable {P : Place K} {l w : RootIdeal K} {h : Primes.below P = p}
    {hl : Above l P} {hw : Above w P}
    (d : Position (p:=p) (K:=K) ⟨P,l,h,hl⟩) (b : Position (p:=p) (K:=K) ⟨P,w,h,hw⟩)

/-- The same local element acts on both copies of the completed field. -/
theorem intertwining :
    ∃ δ : G p, ∀ g : Chart.Loc P, b.i.push g * δ = δ * d.i.push g := by
  obtain ⟨δ,hδ⟩ := d.align_local b 1
  refine ⟨δ,?_⟩
  intro g
  apply AlgEquiv.ext
  intro x
  obtain ⟨x,rfl⟩ := d.i.e.surjective x
  change b.i.push g (δ (d.i.e x)) = δ (d.i.push g (d.i.e x))
  rw [hδ,b.i.push_apply,d.i.push_apply,hδ]
  rfl

variable {B : Model p}

theorem localBasis.shift {r : Chart.Loc P → Matrix ι ι ℚ_[p]}
    (H : localBasis B d r) : localBasis B b r := by
  obtain ⟨δ,hδ⟩ := intertwining d b
  obtain ⟨Y,hY⟩ := H
  let f := (B.σ δ).toRingEquiv.toRingHom
  let j := algebraMap ℚ_[p] B.R
  refine ⟨GeneralLinearGroup.map f Y,?_⟩
  intro g
  let u := (B.σ (d.i.push g)).toRingEquiv.toRingHom
  let v₁ := (B.σ (b.i.push g)).toRingEquiv.toRingHom
  have e : v₁.mapMatrix (f.mapMatrix Y.val) = f.mapMatrix (u.mapMatrix Y.val) := by
    ext i j
    have eq := congrArg B.σ (hδ g)
    rw [map_mul,map_mul] at eq
    exact DFunLike.congr_fun eq (Y.val i j)
  have fixed : f.mapMatrix (j.mapMatrix (r g)) = j.mapMatrix (r g) := by
    ext i d
    exact (B.σ δ).commutes _
  change j.mapMatrix (r g) * v₁.mapMatrix (f.mapMatrix Y.val) = f.mapMatrix Y.val
  rw [e,← fixed,← map_mul]
  exact congrArg f.mapMatrix (hY g)

theorem localBasis.transport (ρ : GK K →* Matrix ι ι ℤ_[p])
    (H : localBasis B d (fun g ↦ (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (ρ (localMap d g)))) :
    localBasis B b (fun g ↦ (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (ρ (localMap b g))) := by
  obtain ⟨s,hs⟩ := d.C.conjugating b.C
  refine localBasis.integral_change (U:=ρ.toHomUnits s) (d:=b) (B:=B)
    (r:=fun g ↦ ρ (localMap d g)) (r':=fun g ↦ ρ (localMap b g)) ?_
    (localBasis.shift d b (r:=fun g ↦ (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (ρ (localMap d g))) H)
  intro g
  change ρ s * ρ (localMap d g) = ρ (localMap b g) * ρ s
  rw [← map_mul,← map_mul]
  exact congrArg ρ (hs g)

end Completion
end BUFM.PositiveBG.Crystalline.Rational
end

end


-- OneGoodPrime
section


/-! # One crystalline comparison at a good prime -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
open OrderedFlag RationalPeriods
namespace Completion
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {v : PointAt K p}


variable (ρ : GK K →* Matrix ι ι ℤ_[p]) (B : Model p) (z : atPrime K p)

def oneBasis : Prop :=
  ∃ (w : RootIdeal K) (hw : Above w z.val) (d : Position (point z w hw)),
    localBasis B d (fun σ ↦ (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (ρ (localMap d σ)))

variable {ρ B z}

theorem oneBasis.every (h : oneBasis ρ B z) (w : RootIdeal K) (hw : Above w z.val) :
    let d := position (point z w hw)
    localBasis B d (fun σ ↦ (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (ρ (localMap d σ))) := by
  obtain ⟨l,hl,d,hd⟩ := h
  exact localBasis.transport d (position (point z w hw)) ρ hd

end Completion
end BUFM.PositiveBG.Crystalline.Rational
end

end


-- EvenAtCompletions
section



/-! # Good primes of the even pencil -/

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

def evenAtCompletions {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
     (D : ReciprocitySystem.{u}) (M : Rational.Models)
    (hω : IsPrimitiveRoot ω m) (n : ℕ) :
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
    ∀ ρ : GK L →* Matrix C.W C.W ℤ_[p],
    (∀ g, T.inFibre η g (ρ g)) →
    pointPole ρ m x κ.toRingHom A n ∧
    (∀ v : atPrime L p, (atField v.val x)^m ≠ 1 →
      ∀ a : O v.val, atField v.val x = into (O v.val) a → IsUnit (a^m-1) →
      Rational.Completion.oneBasis ρ (M p) v) ∧
    (∀ v : PointAt L p, (atField v.v x)^m ≠ 1 →
      ∀ a : O v.v, atField v.v x = into (O v.v) a → a ∈ IsLocalRing.maximalIdeal (O v.v) →
      pointFlag ρ m D κ.toRingHom A n v)



theorem evenAtCompletions.all {T : Levels β X p} {D : ReciprocitySystem.{u}}
    {M : Rational.Models} {hω : IsPrimitiveRoot ω m} {n : ℕ}
    (h : evenAtCompletions (C:=C) T D M hω n) :
    evenFinitePeriods (C:=C) T D M hω n := by
  intro hd
  dsimp only
  intro L _ _ _ Y hr x hx
  intro ρ hρ
  obtain ⟨a,b,c⟩ := h hd Y hr x hx ρ hρ
  exact ⟨a,fun v h₁ r h₂ h₃ ↦ (b v h₁ r h₂ h₃).every,c⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- OpenInertialKernel
section


/-! # Detecting an inertial character on an open subgroup of units -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes Reduction Topology
open scoped Classical
universe u v
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 420000
variable {K : Type u} [Field K] [NumberField K] {z : Place K} {w : RootIdeal K}
    {G : Type v} [CommGroup G]

namespace Symbol
variable (A : Symbol z w) (U : OpenSubgroup (inertia w))

/-- A character trivial on some open subgroup of inertia kills the kernel
of the inverse local symbol, even without a topology on its target. -/
theorem kernel_of_open (hw : Above w z) (f : decomp w →* G)
    (hf : ∀ g ∈ U, f (AtCoefficient.incl w g) = 1) :
    A.δ.ker ≤ (f.comp (AtCoefficient.incl w)).ker := by
  let I := AtCoefficient.incl w
  let N := (f.comp I).ker
  have hopen : IsOpen (N : Set (inertia w)) :=
    N.isOpen_of_openSubgroup (U:=U) (fun i hi ↦ MonoidHom.mem_ker.mpr (hf i hi))
  haveI := compact_inertia w
  haveI : T2Space (GK K) := inferInstanceAs (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have hc : IsClosed (N.map I : Set (decomp w)) := by
    have hI : Continuous I := continuous_subtype_val.subtype_mk _
    exact hI.isClosedMap _ (N.isClosed_of_isOpen hopen)
  have hm : commutator (decomp w) ≤ N.map I := by
    intro g hg
    have hi : g ∈ (proj w).ker := MonoidHom.mem_ker.mpr
      ((QuotientGroup.eq_one_iff _).mpr ((commutator (decomp w)).le_topologicalClosure hg))
    let i : inertia w := ⟨g.val,kernel_inertia hw hi⟩
    exact ⟨i,Abelianization.commutator_subset_ker f hg,rfl⟩
  intro x hx
  have h : onInertia w x = 1 := by
    rw [← A.value,MonoidHom.mem_ker.mp hx,map_one,map_one]
  have he : I x ∈ (commutator (decomp w)).topologicalClosure :=
    (QuotientGroup.eq_one_iff _).mp h
  obtain ⟨i,hi,he⟩ := Subgroup.topologicalClosure_minimal _ hm hc he
  obtain rfl : i = x := Subtype.ext (congrArg (fun a : decomp w ↦ a.val) he)
  exact hi

def openUnits : OpenSubgroup (O z)ˣ where
  toSubgroup := U.toSubgroup.map A.δ
  isOpen' := by
    apply A.quotient.isOpen_preimage.mp
    exact Subgroup.isOpen_of_openSubgroup ((U.toSubgroup.map A.δ).comap A.δ)
      (U:=U) (fun i hi ↦ ⟨i,hi,rfl⟩)

theorem on_openUnits (hw : Above w z) (f : decomp w →* G)
    (hf : ∀ g ∈ U, f (AtCoefficient.incl w g) = 1)
    (g : inertia w) (hg : A.δ g ∈ A.openUnits U) :
    f (AtCoefficient.incl w g) = 1 := by
  obtain ⟨i,hi,he⟩ := hg
  have h : g * i⁻¹ ∈ A.δ.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  have k : f (AtCoefficient.incl w (g*i⁻¹)) = 1 :=
    MonoidHom.mem_ker.mp (A.kernel_of_open U hw f hf h)
  rw [map_mul,map_inv,map_mul,map_inv,hf i hi,inv_one,mul_one] at k
  exact k

end Symbol
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

end


-- OpenPowerLaw
section


/-! # Recovering the labelled unit formula from a power on open inertia -/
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


namespace PrimeAction
variable {L : Type u} [Field L] [NumberField L] {W : Type u} [Fintype W] [DecidableEq W]
    {v : PointAt L p} {κ : ℤ_[p] →+* V.D} {n : ℕ}
    {D₀ : Matrix W W (world V)} {ρ : GK L →* Matrix W W ℤ_[p]}

variable {E : Type u} [Field E] (i : ℤ_[p] →+* E)

def inertiaPower (v : PointAt L p) (b : ℤ) : decomp v.w →* Eˣ :=
  ((Units.map i.toMonoidHom).comp ((epsilon L p).comp (decomp v.w).subtype)) ^ b

omit [NumberField L] in
theorem inertiaPower_apply (b : ℤ) (t : inertia v.w) :
    (inertiaPower i v b (AtCoefficient.incl v.w t)).val =
      i (epsilon L p t.val).val ^ b := by
  change ((Units.map i.toMonoidHom (epsilon L p t.val)) ^ b).val = _
  rw [Units.val_zpow_eq_zpow_val]
  rfl

variable [CharZero E] [IsAlgClosed E]

theorem local_power {P : DirectArtin.Family.{u}} (h : CyclotomicNorm P.inertiaSystem)
    (χ : decomp v.w →* Eˣ) (b : ℤ) (U : OpenSubgroup (inertia v.w))
    (ht : ∀ t ∈ U, (χ (AtCoefficient.incl v.w t)).val =
      i (epsilon L p t.val).val ^ b)
    (g : inertia v.w) (hg : (reciprocity v P.inertiaSystem).δ g ∈
        (P.atPlace v.v v.w v.above).openUnits U) :
    (χ (AtCoefficient.incl v.w g)).val =
      labels v i ((reciprocity v P.inertiaSystem).δ g) b := by
  let χ₀ := inertiaPower i v b
  have hf : ∀ t ∈ U, (χ / χ₀) (AtCoefficient.incl v.w t) = 1 := by
    intro t ht'
    exact div_eq_one.mpr (Units.ext ((ht t ht').trans (inertiaPower_apply i b t).symm))
  have he : χ (AtCoefficient.incl v.w g) = χ₀ (AtCoefficient.incl v.w g) :=
    div_eq_one.mp ((P.atPlace v.v v.w v.above).on_openUnits U v.above (χ / χ₀) hf g hg)
  rw [he,product_formula,h v,OrdinaryGrading.coeff,IsFractionRing.lift_algebraMap]
  exact inertiaPower_apply i b g

end PrimeAction
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- EvenProjector
section


/-! # Arithmetic stability of the real projector before choosing a frame on its image -/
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


omit [NumberField K] in
theorem Betti.commute_projector {E : Type u} [Field E]
    (f : ℤ_[p] →+* E) (hω : IsPrimitiveRoot ω m) {a : Eˣ} (ha : IsPrimitiveRoot a m)
    {n : ℕ} (dim : n + 2 < m) (ht : RootTrace m K) (g : GK K)
    {Z : Matrix C.W C.W ℤ_[p]}
    (hJ : Z * (Int.castRingHom _).mapMatrix C.J = (Int.castRingHom _).mapMatrix C.J * Z)
    (hd : ∀ d b, Coordinates g d b →
       Z * (Int.castRingHom _).mapMatrix (C.a d) = (Int.castRingHom _).mapMatrix (C.a b) * Z) :
    f.mapMatrix Z * (C.stalk E).projector hω a n =
      (C.stalk E).projector hω a n * f.mapMatrix Z := by
  have hi (M : Matrix C.W C.W ℤ) :
      f.mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix M) = (Int.castRingHom E).mapMatrix M :=
    Matrix.ext fun i j ↦ map_intCast f (M i j)
  have h (d b : diagonals m (AlgebraicClosure K)) (e : Coordinates g d b) :
      f.mapMatrix Z * (C.stalk E).ρ d = (C.stalk E).ρ b * f.mapMatrix Z := by
    have he := congrArg f.mapMatrix (hd d b e)
    rw [map_mul,map_mul,hi,hi] at he
    exact he
  have hj : f.mapMatrix Z * (C.stalk E).J = (C.stalk E).J * f.mapMatrix Z := by
    have he := congrArg f.mapMatrix hJ
    rw [map_mul,map_mul,hi] at he
    exact he
  have hv : ∃ δ : ℤ, ∀ d, f.mapMatrix Z * (C.stalk E).ρ d =
      (C.stalk E).ρ (if δ = 1 then d else d⁻¹) * f.mapMatrix Z := by
    rcases IntegralPencil.coordinates ht g with h₀|h₁
    · exact ⟨1,fun d ↦ by rw [if_pos rfl]; exact h _ _ (h₀ d)⟩
    exact ⟨-1,fun d ↦ by rw [if_neg (by decide)]; exact h _ _ (h₁ d)⟩
  obtain ⟨δ,hδ⟩ := hv
  have ht : (C.stalk E).projector hω a n = (C.flipData hω ha dim).idempotent :=
    (C.flipData hω ha dim).real_sum (Mirror.evaluation hω ha)
  rw [ht]
  exact (C.flipData hω ha dim).stable (f.mapMatrix Z) hj hδ

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- OpenPowerFlag
section


/-! # The ordinary flag with parallel cyclotomic exponents -/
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


namespace PrimeAction
variable {L : Type u} [Field L] [NumberField L] {W : Type u} [Fintype W] [DecidableEq W]
    {v : PointAt L p} {κ : ℤ_[p] →+* V.D} {n : ℕ}
    {D₀ : Matrix W W (world V)} {ρ : GK L →* Matrix W W ℤ_[p]}

def powerFlag (ρ : GK L →* Matrix W W ℤ_[p]) (m : ℕ) (κ : ℤ_[p] →+* V.D)
    (A : Matrix W W (world V)) (n : ℕ) (v : PointAt L p) : Prop :=
  let i := (base V).comp ((inc V).comp κ)
  ∃ (H : Summand.Flag A (fun g : decomp v.w ↦ pointFull ρ κ (degree m n) g.val) n)
    (U : OpenSubgroup (inertia v.w)), ∀ a : Fin n, ∀ g ∈ U,
      (H.χ a (AtCoefficient.incl v.w g)).val =
        i (epsilon L p g.val).val ^ ((a.val : ℤ) + 1 - n)

omit [NeZero m] in
theorem powerFlag.units [CharZero V.D] {P : DirectArtin.Family.{u}}
    (hP : CyclotomicNorm P.inertiaSystem) (h : powerFlag ρ m κ D₀ n v) :
    pointFlag ρ m P.inertiaSystem κ D₀ n v := by
  obtain ⟨H,U,hU⟩ := h
  refine ⟨H,(P.atPlace v.v v.w v.above).openUnits U,?_⟩
  intro a y hy g he
  subst y
  exact local_power _ hP (H.χ a) _ U (hU a) g hy

end PrimeAction
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- MovePowerFlag
section


/-! # Conjugation of ordinary flags at a fixed finite place -/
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


namespace PrimeAction
variable {L : Type u} [Field L] [NumberField L] {W : Type u} [Fintype W] [DecidableEq W]
    {v : PointAt L p} {κ : ℤ_[p] →+* V.D} {n : ℕ}
    {D₀ : Matrix W W (world V)} {ρ : GK L →* Matrix W W ℤ_[p]}


open SinglePlace.BaseChange.Satake.Cuspidal

def _root_.BUFM.PositiveBG.RealCohomology.IntegralPencil.Summand.Flag.restrict
    {E G H : Type u} [Field E] [Group G] [Group H] {A : Matrix W W E} {R : G → Matrix W W E}
    (F : Summand.Flag A R n) (t : H →* G) : Summand.Flag A (fun g ↦ R (t g)) n where
  T g := F.T (t g)
  applied g := F.applied (t g)
  H := F.H
  decreasing := F.decreasing
  dimension := F.dimension
  stable j g := F.stable j (t g)
  χ a := (F.χ a).comp t
  lines j g := F.lines j (t g)

omit [NeZero m] in
theorem powerFlag.move {x : Place L} {l w : RootIdeal L} {hx : below x = p}
    {hl : Above l x} {hw : Above w x}
    (d : LocalWD.Change l w)
    (e : ((toWorld V).comp κ).mapMatrix (ρ d.s) * D₀ =
      D₀ * ((toWorld V).comp κ).mapMatrix (ρ d.s))
    (h : powerFlag ρ m κ D₀ n ⟨x,l,hx,hl⟩) :
    powerFlag ρ m κ D₀ n ⟨x,w,hx,hw⟩ := by
  let f := (toWorld V).comp κ
  let U := GeneralLinearGroup.map f (ρ.toHomUnits d.s)
  let b := degree m n
  have eρ (g : decomp w) : U.val * pointFull ρ κ b (d.onD g).val =
      pointFull ρ κ b g.val * U.val := by
    change f.mapMatrix (ρ d.s) * f.mapMatrix _ = f.mapMatrix _ * f.mapMatrix (ρ d.s)
    rw [← map_mul,← map_mul,Matrix.mul_smul,Matrix.smul_mul,← map_mul,← map_mul,← d.onD_formula]
    have hc := congrArg (epsilon L p) (d.onD_formula g)
    rw [map_mul,map_mul,mul_comm] at hc
    rw [mul_left_cancel hc]
  obtain ⟨F,N,hN⟩ := h
  refine ⟨(F.restrict d.onD).conjugate (U:=U) e eρ,
    OpenSubgroup.comap d.onI d.continuous N,?_⟩
  intro a g hg
  have he : epsilon L p (d.onI g).val = epsilon L p g.val := by
    have hc := congrArg (epsilon L p) (d.onD_formula (AtCoefficient.incl w g))
    rw [map_mul,map_mul,mul_comm] at hc
    exact (mul_left_cancel hc).symm
  have h := hN a (d.onI g) (OpenSubgroup.mem_comap.mp hg)
  rw [he] at h
  exact h

end PrimeAction
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- ScalarColumns
section


/-! # Scalar extension of a subspace in fixed coordinates -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered
open Matrix Module
open scoped Classical TensorProduct
open BUFM.Periods.Weil.RationalDescent Trivialization
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
namespace Columns
variable {L F : Type u} [Field L] [Field F] (i : L →+* F)
    {W V : Type u} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]


def over (D : Submodule L (W → L)) : Submodule F (W → F) :=
  Submodule.span F ((fun x ↦ i ∘ x) '' (D : Set (W → L)))

omit [Fintype W] [DecidableEq W] in
theorem over_mono {D D' : Submodule L (W → L)} (h : D ≤ D') :
    over i D ≤ over i D' := Submodule.span_mono (Set.image_mono h)

omit [DecidableEq W] in
theorem tensor_model (D : Submodule L (W → L)) :
    letI := i.toAlgebra
    over i D = (D.baseChange F).map (Copies.vectors L F W).toLinearMap := by
  letI := i.toAlgebra
  rw [over,generators,Submodule.map_span,Set.image_image]
  apply congrArg (Submodule.span F)
  apply congrArg (fun f : (W → L) → W → F ↦ Set.image f (D : Set (W → L)))
  ext x j
  simp only [Function.comp_apply,LinearEquiv.coe_coe,TensorProduct.mk_apply,
    Copies.vectors_tmul,mul_one]
  rfl

omit [DecidableEq W] in
theorem dimension (D : Submodule L (W → L)) :
    finrank F (over i D) = finrank L D := by
  letI := i.toAlgebra
  rw [tensor_model,LinearEquiv.finrank_map_eq,Stages.absolute_rank]

omit [DecidableEq W] in
theorem full : over i (⊤ : Submodule L (W → L)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [dimension,finrank_top,finrank_pi_fintype,finrank_pi_fintype]
  simp only [finrank_self]

omit [DecidableEq W] [DecidableEq V] [Fintype V] in
theorem image (M : Matrix V W L) (D : Submodule L (W → L)) :
    (over i D).map (M.map i).mulVecLin = over i (D.map M.mulVecLin) := by
  rw [over,over,Submodule.map_span,Submodule.map_coe,Set.image_image,Set.image_image]
  exact congrArg (Submodule.span F) (congrArg (fun f ↦ Set.image f (D : Set (W → L)))
    (funext fun x ↦ (funext (i.map_mulVec M x)).symm))

omit [DecidableEq W] [DecidableEq V] in
theorem range (M : Matrix V W L) :
    LinearMap.range (M.map i).mulVecLin = over i (LinearMap.range M.mulVecLin) := by
  have h := image i M ⊤
  rw [full,Submodule.map_top,Submodule.map_top] at h
  exact h

omit [DecidableEq W] in
theorem flag {K : Type u} [Field K] [Algebra K L]
    (D : Submodule L (L ⊗[K] (W → K))) :
    over i (Copies.flag (RingHom.id L) D) = Copies.flag i D := by
  have hd : Copies.flag (RingHom.id L) D = D.map (Copies.vectors K L W).toLinearMap := by
    change Submodule.span L ((Copies.vectors K L W).toLinearMap '' (D : Set _)) = _
    rw [← Submodule.map_coe,Submodule.span_eq]
  letI := i.toAlgebra
  rw [hd,tensor_model]
  exact (Copies.same_flag (F:=F) D).symm

end Columns
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered
end

end
