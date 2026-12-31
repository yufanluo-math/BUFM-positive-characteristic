import CoreBatch16118
import CoreBatch16119
import CoreBatch16130
import CoreBatch16116
import CoreBatch16124
import CoreBatch16127
import CoreBatch16101


-- EvenFibreProjector
section




/-! # Stability under the action on a marked fibre of the even pencil -/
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


open Descent.ProjectiveBetti Meridians Dwork.Fermat
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 720000

theorem Reversal.fibre_projector [Fact m.Prime]
    (Y : Reversal m K) (hω : IsPrimitiveRoot ω m)
    {X : Compass.Integral m Y.betti.W} {T : Levels Y.L.j X p}
    {b : ZMod m → GL Y.betti.W ℤ} (hr : RealBase K) (ht : RootTrace m K) (hm : 2 < m)
    (hv : X.Acts (fun i ↦ (b i).val)) (E : Chebotarev K) (hp : ¬p ∣ m)
    (h : T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val)
    (hJ : Y.overBase T) (u : (Circles.onBetti Y.betti b).Geometric)
    {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {w : FieldView K L} {t : L} {ht' : t ^ m ≠ 1}
    (η : Between w t ht') (g : GK L) {R : Matrix Y.betti.W Y.betti.W ℤ_[p]}
    (he : T.inFibre η g R)
    {F : Type u} [Field F] (f : ℤ_[p] →+* F) {a : Fˣ} (ha : IsPrimitiveRoot a m)
    {n : ℕ} (dim : n + 2 < m) :
    f.mapMatrix R * (Y.betti.stalk F).projector hω a n =
      (Y.betti.stalk F).projector hω a n * f.mapMatrix R := by
  let P := (generic_gives_all GenericSets.affine_sites).line K m
  let s := Compass.analytic Y.L.j m
  have c := Y.tower hω hr ht hm hv E hp h hJ
  have hs : Fintype.card (ULift.{u} (Fin m)) = m := by simp
  obtain ⟨Z,hZ⟩ := even_at_origin hr ht Y hω (h.separate hs c.addition) hJ
  obtain ⟨A,hA⟩ := Levels.realize P s hm hv E (Y.entire hω).ranks
    (Betti.chosen_primitive hω) hp hZ.1
  change marks T s hm P A at hA
  refine Betti.commute_projector (C:=Y.betti) f hω ha dim ht (w.emb g) ?_ ?_
  · refine hA.fibre_commutes hv (fun i ↦ u.reversal i) η g he.entries ?_
    intro l hl v
    exact (T l hl).covariance (z:=⟨()⟩) (w:=⟨()⟩) (hJ l hl) (fun i ↦ i.elim) v
  intro d r H
  refine hA.fibre_covariance hv (fun i ↦ u.natural i r) η g he.entries ?_
  intro l hl v
  exact (T l hl).covariance (z:=d.val ∘ Equiv.ulift) (w:=r.val ∘ Equiv.ulift)
    (h.choose_spec l hl).2.2.1 (fun i ↦ H i.down) v

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- OneOrdinaryPrime
section



/-! # A single ordinary flag over a chosen prolongation -/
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
def evenWithLocalPowers {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
     (M : Rational.Models)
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
    (∀ (z : Place L) (hz : Primes.below z = p), (atField z x)^m ≠ 1 →
      ∀ a : O z, atField z x = into (O z) a → a ∈ IsLocalRing.maximalIdeal (O z) →
      ∃ (w : RootIdeal L) (hw : Above w z),
        powerFlag ρ m κ.toRingHom A n ⟨z,w,hz,hw⟩)

theorem evenWithLocalPowers.comparisons [Fact m.Prime]
    (Y : Reversal m K) (hω : IsPrimitiveRoot ω m)
    {X : Compass.Integral m Y.betti.W} {T : Levels Y.L.j X p}
    {b : ZMod m → GL Y.betti.W ℤ} (hr : RealBase K) (ht : RootTrace m K) (hm : 2 < m)
    (hv0 : X.Acts (fun i ↦ (b i).val)) (E : Chebotarev K) (hp : ¬p ∣ m)
    (h : T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val)
    (hJ : Y.overBase T) (u : (Circles.onBetti Y.betti b).Geometric)
    {P : DirectArtin.Family.{u}} {M : Rational.Models} {n : ℕ} (dim : n+2 < m)
    (hP : CyclotomicNorm P.inertiaSystem)
    (ha : evenWithLocalPowers (C:=Y.betti) T M hω n) :
    evenAtCompletions (C:=Y.betti) T P.inertiaSystem M hω n := by
  let V := (fixedLattice.{u} p).valn
  haveI := (fixedLattice.{u} p).char
  let κ := (fixedLattice.{u} p).identify
  intro hd
  dsimp only
  intro L _ _ _ W hL t ht' ρ hρ
  obtain ⟨a,b,c⟩ := ha hd W hL t ht' ρ hρ
  refine ⟨a,b,?_⟩
  rintro ⟨z,w,hz,hw⟩ hv r he hr'
  obtain ⟨l,hl,hF⟩ := c z hz hv r he hr'
  let d := (LocalWD.change hw).comp (LocalWD.change hl).inv
  have hg := Y.fibre_projector hω hr ht hm hv0 E hp h hJ u
    (Between.chosenPath W t ht') d.s (hρ d.s) ((toWorld V).comp κ.toRingHom)
    (Betti.primitiveAt (fieldChoice p K) hω) dim
  exact (powerFlag.move (hw:=hw) d hg hF).units hP

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- IndependentPowerPaths
section


/-! # A geometric ordinary condition independent of any reciprocity choices -/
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

inductive EvenPowerPaths (M : Rational.Models)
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
        evenWithLocalPowers (C:=Y.betti) T M hω (Fintype.card ι))

def EvenFromPowers (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      EvenPowerPaths M m K ι ht dim ho he

theorem EvenFromPowers.completions {M : Rational.Models} (e : EvenFromPowers.{u} M)
    (E : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K)
    {Q : LocalSymbols.{u}} (hQ : Q.SingleField) (hP : CyclotomicNorm Q.family.inertiaSystem) :
    EvenFromCompletions.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Y,U,hω,ha,hf,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  obtain ⟨b,hv,e₀,hrot⟩ := Circles.EvenFrame.loops U hω ha
  have hd : Circles.EvenFrame.pairing U :=
    ⟨BUFM.Singular.Cell.Horn.sphere_class _,hnod.intersection⟩
  have hn₀ : Circles.FermatDisc (Y.ranked hω) (b 0) := by
    rw [e₀]
    exact Circles.EvenFrame.disc U hω ha hf ((hd.disk ho).node hm)
  have hn₁ := (hn₀.toSeparated.one hω).all hω
  have hg := (Circles.from_rotation Y hω U.integral (Circles.onBetti Y.betti b) hv hrot hn₁).geometric hω ho
  refine ⟨Q,hQ,.sheaves Y U hω ha hf hnod s ?_⟩
  intro p hp hp₂ hpm
  obtain ⟨T,z,u,v,w⟩ := t p hp₂ hpm
  exact ⟨T,z,u,v,w.comparisons Y hω hr ht hm hv (E K) hpm z u hg dim hP⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- EvenGeometricPaths
section



/-! # The even pencil assessed on geometric fixed points -/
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

inductive EvenGeometricPaths (M : Rational.Models)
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
        T.fermatCountZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val ∧
        Y.overBase T ∧
        evenCountPoints (C:=Y.betti) T hω ∧
        evenWithLocalPowers (C:=Y.betti) T M hω (Fintype.card ι))

def EvenFromProjectiveCounts (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      EvenGeometricPaths M m K ι ht dim ho he


theorem EvenFromProjectiveCounts.powers {M : Rational.Models} (e : EvenFromProjectiveCounts.{u} M) :
    EvenFromPowers.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Y,U,hω,ha,hf,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  refine .sheaves Y U hω ha hf hnod s ?_
  intro p hp hp₂ hpm
  obtain ⟨T,z,u,v,w⟩ := t p hp₂ hpm
  exact ⟨T,z.test,u,v.test,w⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- EvenTracePaths
section



/-! # Rational comparison in even rank -/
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

inductive EvenTracePaths (M : Rational.Models)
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
        T.fermatRationalZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val ∧
        Y.overBase T ∧
        evenRationalPoints (C:=Y.betti) T hω ∧
        evenWithLocalPowers (C:=Y.betti) T M hω (Fintype.card ι))

def EvenFromRationalTraces (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      EvenTracePaths M m K ι ht dim ho he


theorem EvenFromRationalTraces.counts {M : Rational.Models} (e : EvenFromRationalTraces.{u} M) :
    EvenFromProjectiveCounts.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Y,U,hω,ha,hf,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  refine .sheaves Y U hω ha hf hnod s ?_
  intro p hp hp₂ hpm
  obtain ⟨T,z,u,v,w⟩ := t p hp₂ hpm
  have hd : Odd (m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  exact ⟨T,z.counts hd,u,v.counts hd,w⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- EvenMarkedPaths
section



/-! # Homological input in even rank -/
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

inductive EvenMarkedPaths (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (G : BUFM.Singular.Central.EvenMarking m K)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hn : BUFM.Dwork.DualPair.Integral.NodalOrbit.SphereDuality G.U G.reversal.L.Q.val)
    (s : Circles.fromLoops hω (G.reversal.ranked hω) (Fintype.card ι) G.U.integral)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (T : Levels G.reversal.L.j G.U.integral p),
        T.fermatRationalZero (RingHom.id _) (G.reversal.entire hω).a G.reversal.L.Q.val ∧
        G.reversal.overBase T ∧
        evenRationalPoints (C:=G.reversal.betti) T hω ∧
        evenWithLocalPowers (C:=G.reversal.betti) T M hω (Fintype.card ι))

def EvenFromHomology (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      EvenMarkedPaths M m K ι ht dim ho he


theorem EvenFromHomology.realize {M : Rational.Models} (e : EvenFromHomology.{u} M) :
    EvenFromRationalTraces.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨G,hω,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact .sheaves G.reversal G.U hω G.acts G.flip hnod s t

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- FermatEven
section



/-! # Normalized marking in even rank -/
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


open BUFM.Singular.Central.Fourier

abbrev EvenMiddle (m : ℕ) [NeZero m] :=
    BUFM.Singular.Central.Middle m (Circles.EvenFrame.Coordinates.{u} m)

def evenMark (hF : Chenevert.{u}) [NumberField K] (ht : RootTrace m K) (hm : 2 < m)
    (ho : Odd m) (X : EvenMiddle.{u} m) : BUFM.Singular.Central.EvenMarking m K :=
  X.marking _ hF ((Fintype.card_congr (Circles.Nodal.coordinates m)).symm.trans
    (Fintype.card_fin _)) hm ho ht.choose_spec.1 (ComplexPoints.Compass.geometric ht.choose_spec.1)

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- EvenFermatPaths
section


/-! # A duality input in even rank -/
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

inductive EvenFermatPaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) (hm : 2 < m) : Prop
  | sheaves
    (X : EvenMiddle.{u} m)
    (hn : BUFM.Dwork.DualPair.Integral.NodalOrbit.SphereDuality (evenMark hF ht hm ho X).U (evenMark hF ht hm ho X).reversal.L.Q.val)
    (s : Circles.fromLoops ht.choose_spec.1 ((evenMark hF ht hm ho X).reversal.ranked ht.choose_spec.1) (Fintype.card ι) (evenMark hF ht hm ho X).U.integral)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (T : Levels (evenMark hF ht hm ho X).reversal.L.j (evenMark hF ht hm ho X).U.integral p),
        T.fermatRationalZero (RingHom.id _) ((evenMark hF ht hm ho X).reversal.entire ht.choose_spec.1).a (evenMark hF ht hm ho X).reversal.L.Q.val ∧
        (evenMark hF ht hm ho X).reversal.overBase T ∧
        evenRationalPoints (C:=(evenMark hF ht hm ho X).reversal.betti) T ht.choose_spec.1 ∧
        evenWithLocalPowers (C:=(evenMark hF ht hm ho X).reversal.betti) T M ht.choose_spec.1 (Fintype.card ι))

def EvenFromFermat (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ hm : 2 < m, 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      EvenFermatPaths hF M m K ι ht dim ho he hm

theorem EvenFromFermat.homology {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {M : Rational.Models} (e : EvenFromFermat hF M) : EvenFromHomology.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨X,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact .sheaves (evenMark hF ht hm ho X) ht.choose_spec.1 hnod s t

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- SmoothOutsideZero
section




/-! # Only the good points with nonzero reduction need a separate period basis -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

open PlaceRing RealCohomology.LocalParameter

open PrimitiveDescent
set_option maxHeartbeats 19000000

open Ground
open Hodge.TateFixed
variable (Y : Ground.Family (labels D e) N) {x : K} (ht : x ^ D.m ≠ 1)

open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)

variable (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open scoped TensorProduct
open Ground.Projective TateFixed.Inertial
variable (O₁ : Operators e hz) (ρ : GK K →* Matrix O₁.W O₁.W ℤ_[p])

open Ground.Projective FermatRank.ScalarChange
variable {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} (Hc : marked j₀ C₀ r₀)


open SinglePlace.OrdinaryGrading

def nonzeroSmooth (B : Rational.Models) (x : K) : Prop :=
  ∀ (v : atPrime K p) (a : O v.val), atField v.val x = into (O v.val) a →
    a ∉ maximalIdeal (O v.val) → IsUnit (a^D.m-1) →
    Rational.Completion.oneBasis ρ (B p) v

variable {R₀ H₀ h₀ P₀ ht Hc}
omit [DecidableEq ι] in
theorem pointSection.smooth (h : pointSection O₁ ρ R₀ H₀ h₀ P₀ Hc ht)
    (b : nonzeroSmooth O₁ ρ R₀.cris x) : oneSmooth O₁ ρ R₀.cris x := by
  intro v a ha hu
  by_cases hm : a ∈ maximalIdeal (O v.val)
  · obtain ⟨w,hw⟩ := prime_above v.val
    have hu' : IsUnit (1 - a ^ D.m) := by simpa only [neg_sub] using hu.neg
    obtain ⟨X,hX⟩ := h v a ha hm hu' w hw
    let w₀ : PointAt K p := ⟨v.val,w,(not_iff_not.mp Primes.below_ne).mpr v.property,hw⟩
    letI : IsDomain (PlaceRing.O w₀.v) := (SinglePlace.OrdinaryGrading.integral w₀).domain
    letI : Field (localField w₀) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral w₀).domain
    letI := structureMap w₀
    let d := position w₀
    refine ⟨w,hw,d,?_⟩
    let r := ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix).toMonoidHom.comp (ρ.comp (decomp w).subtype)
    exact (Rational.Completion.transport_basis _ (h₀ p) d (fun g ↦ r g)).mpr
      (ReferenceLabel.sectionFirst.basis (L:=localField w₀) (localPeriods (h₀ p) d) r (completionOver d (h₀ p)) _ (P₀ w₀) _ _ X hX)
  · exact b v a ha hm hu

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG
end

end


-- OddOverLocalFields
section


/-! # Specializations of the odd pencil with comparisons over the original completed field -/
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

def oddOverLocalFields (O : Operators e hz)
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
      IntegralStalk.nonzeroSmooth O ρ R₀.cris (algebraMap H K t) ∧
        IntegralStalk.pointSection O ρ R₀ H₀ h₀ P₀ Hc ht'

variable {T : Levels β X p} {R₀ H₀ h₀ P₀ Hc}

omit [DecidableEq ι] in
theorem oddOverLocalFields.completions
    (h : oddOverLocalFields O Q T R₀ H₀ h₀ P₀ Hc) :
    oddAtCompletions O Q T R₀ H₀ h₀ P₀ Hc := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx
  dsimp only
  intro ρ hρ
  obtain ⟨a,b,c⟩ := h w Q' hH hK hs z hx ρ hρ
  exact ⟨a,c.smooth O ρ b,c.graded O ρ⟩

end CharacterPair
end BUFM.PositiveBG
end

end


-- LocalFieldPaths
section



/-! # Odd covers with the primitive comparisons over the completion -/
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

inductive OddLocalFieldPaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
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
        oddOverLocalFields ((OddFrame.project U i).ops hz) Q T R₀ H₀ h₀ P₀ hC)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromLocalFields (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddLocalFieldPaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromLocalFields.completions {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromLocalFields T H) : OddFromCompletions T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨V,j,U,hV,ha,hc,hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  obtain ⟨C,r,hC,b,hb'⟩ := w
  refine .sheaves V j U hV ha hc hb t ⟨C,r,hC,b,?_⟩
  intro ℓ hl hℓ hi hj
  obtain ⟨Y,H,J,F⟩ := hb' ℓ hℓ hi hj
  exact ⟨Y,H,J,F.completions⟩

end CharacterPair
end BUFM.PositiveBG
end

end


-- OddGeometricPaths
section



/-! # The odd pencil assessed on geometric fixed points -/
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

inductive OddGeometricPaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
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
        oddCountZero ((OddFrame.project U i).ops hz) Q T ∧
        oddCountPoints ((OddFrame.project U i).ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : FermatRank.ScalarChange.marked ((OddFrame.project U i).ops hz).j C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) U.integral ℓ),
        oddCountZero ((OddFrame.project U i).ops hz) Q T ∧
        oddCountPoints ((OddFrame.project U i).ops hz) Q T ∧
        oddOverLocalFields ((OddFrame.project U i).ops hz) Q T R₀ H₀ h₀ P₀ hC)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromProjectiveCounts (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddGeometricPaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e


theorem OddFromProjectiveCounts.localFields {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromProjectiveCounts T H) : OddFromLocalFields T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨V,j,U,hV,ha,hc,hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  obtain ⟨T₂,H₂,J₂⟩ := t
  obtain ⟨C,r,hC,b,hb'⟩ := w
  refine .sheaves V j U hV ha hc hb ⟨T₂,H₂.test,J₂.test⟩ ⟨C,r,hC,b,?_⟩
  intro ℓ hl hℓ hi hj
  obtain ⟨Y,H,J,F⟩ := hb' ℓ hℓ hi hj
  exact ⟨Y,H.test,J.test,F⟩

end CharacterPair
end BUFM.PositiveBG
end

end


-- OddTracePaths
section



/-! # Rational comparison in odd rank -/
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

inductive OddTracePaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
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
        oddRationalZero ((OddFrame.project U i).ops hz) Q T ∧
        oddRationalPoints ((OddFrame.project U i).ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : FermatRank.ScalarChange.marked ((OddFrame.project U i).ops hz).j C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) U.integral ℓ),
        oddRationalZero ((OddFrame.project U i).ops hz) Q T ∧
        oddRationalPoints ((OddFrame.project U i).ops hz) Q T ∧
        oddOverLocalFields ((OddFrame.project U i).ops hz) Q T R₀ H₀ h₀ P₀ hC)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromRationalTraces (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddTracePaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e


theorem OddFromRationalTraces.counts {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromRationalTraces T H) : OddFromProjectiveCounts T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨V,j,U,hV,ha,hc,hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  obtain ⟨T₂,H₂,J₂⟩ := t
  obtain ⟨C,r,hC,b,hb'⟩ := w
  refine .sheaves V j U hV ha hc hb ⟨T₂,H₂.counts,J₂.counts⟩ ⟨C,r,hC,b,?_⟩
  intro ℓ hl hℓ hi hj
  obtain ⟨Y,H,J,F⟩ := hb' ℓ hℓ hi hj
  exact ⟨Y,H.counts,J.counts,F⟩

end CharacterPair
end BUFM.PositiveBG
end

end


-- OddMarkedPaths
section



/-! # Homological input in odd rank -/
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

inductive OddMarkedPaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (G : BUFM.Singular.Central.Marking N D.m (Equiv.refl (Slots (labels D e))))
    (i : ι)
    (hV : G.j ζ⁻¹ = ComplexPoints.Compass.unit D.m)
    (hc : BUFM.Dwork.DualPair.Integral.NodalOrbit.SphereDuality G.U G.projective.Q.val)
    (hb : ((OddFrame.project (Y:=G.projective) G.U i).ops hz).AtInfinity G.U.integral)
    (atTwo : ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) G.U.integral 2),
        oddRationalZero ((OddFrame.project (Y:=G.projective) G.U i).ops hz) Q T ∧
        oddRationalPoints ((OddFrame.project (Y:=G.projective) G.U i).ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : FermatRank.ScalarChange.marked ((OddFrame.project (Y:=G.projective) G.U i).ops hz).j C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) G.U.integral ℓ),
        oddRationalZero ((OddFrame.project (Y:=G.projective) G.U i).ops hz) Q T ∧
        oddRationalPoints ((OddFrame.project (Y:=G.projective) G.U i).ops hz) Q T ∧
        oddOverLocalFields ((OddFrame.project (Y:=G.projective) G.U i).ops hz) Q T R₀ H₀ h₀ P₀ hC)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromHomology (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddMarkedPaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e


theorem OddFromHomology.realize {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromHomology T H) : OddFromRationalTraces T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨G,j,hV,hc,hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  exact .sheaves G.projective j G.U hV G.agrees hc hb t w

end CharacterPair
end BUFM.PositiveBG
end

end


-- FermatOdd
section



/-! # Normalized marking in odd rank -/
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


open BUFM.Singular.Central.Fourier
open ComplexPoints.Compass

abbrev OddMiddle (D : Numbers) (e : ι ≃ Index D.r) :=
    BUFM.Singular.Central.Middle D.m (Slots (labels D e))

abbrev oddIndex (e : ι ≃ Index D.r) : ι := e.symm (.inl 0)

omit [DecidableEq ι] in
theorem oddDegree (D : Numbers) : 2 < D.m := by
  have h : 100 * (2*D.r+5) + 100 < D.m := D.size
  omega

def oddMark (hF : Chenevert.{u}) (Q : FieldView L N) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) (X : OddMiddle D e) :
    BUFM.Singular.Central.Marking N D.m (Equiv.refl (Slots (labels D e))) :=
  X.marking _ hF (slot_count (admissible D e).injective) (oddDegree D) D.odd hz
    ((ComplexPoints.Compass.geometric (hz.map_of_injective Q.subfield.injective)).comp
      Q.subfield.toRingHom)

theorem oddMark_normalization (hF : Chenevert.{u}) (Q : FieldView L N)
    (hz : IsPrimitiveRoot ζ D.m) (e : ι ≃ Index D.r) (X : OddMiddle D e) :
    (oddMark hF Q hz e X).j ζ⁻¹ = ComplexPoints.Compass.unit D.m := by
  change ComplexPoints.Compass.geometric (hz.map_of_injective Q.subfield.injective)
    (Q.subfield ζ⁻¹) = _
  rw [map_inv₀]
  exact ComplexPoints.Compass.normalization (hz.map_of_injective Q.subfield.injective)

end CharacterPair
end BUFM.PositiveBG
end

end
