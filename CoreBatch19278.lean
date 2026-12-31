import JActualBridge
import CoreBatch10564
import CoreBatch19274
import CoreBatch19239
import PencilSpectrumApply
import CoreBatch10296


-- JAlternative
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 290000
variable {p : ℕ} [Fact p.Prime]
open BUFM.Periods.Truncated
namespace Radicals.Tilt
open IsLocalRing
attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants
namespace Division.Fontaine.LT
open BUFM.PositiveBG.Specialization.NormExtension UniformSpace
open BUFM.Periods.DivisionTower
open Fundamental BUFM.Periods

attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image
attribute [local instance] wint aint
open BUFM.Periods.FilteredDescent BUFM.Periods.SeriesRing
set_option maxHeartbeats 4800000
set_option maxRecDepth 6800

open BUFM.Periods.Specializations Filter

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
attribute [local instance] crystallineAlg cpBase perAlg
set_option maxHeartbeats 5900000
set_option maxRecDepth 10500
variable (Z : Frobenii) (hs : RationalSen.tensorCriterion) (hs' : senRational)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p)
    (h : Tilt.input (packageOf.{u} Z))

attribute [local instance] domain_actual
theorem rational_alternative (p : ℕ) [Fact p.Prime] :
    Specializations.Ray.Alternative.{0,0,u,v} (actualData.{u} Z hs hs' hf h p).ray := by
  haveI := continuous_p p
  intro I inst α v hr
  exact (actualBridge.{u} Z hs hs' hf h p).alternative (image (p:=p)) (small_p p)
    (Nat.cast_ne_zero.mpr (NeZero.ne _)) (algebraic p) (unbounded_degree p)
    (alg p) (fun x hx ↦ ⟨⟨x,integral_of_norm ((image _).mp hx)⟩,rfl⟩) (fun {_} _ α v h ↦ disk_alternative α v h) α v hr


end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- PencilWittSmooth
section




set_option autoImplicit false
set_option Elab.async false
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
open BUFM.PoleProof.Ordinary
open Rational.Logarithm.Change

def filteredPeriods {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
     (M : Ground.Rings.{u})
    (hω : IsPrimitiveRoot ω m) (n : ℕ) (c : T.Tower) :
    Prop :=
  ∀ hd : m ∣ p-1,
    let V := (fixedLattice.{u} p).valn
    haveI := (fixedLattice.{u} p).char
    let κ := (fixedLattice.{u} p).identify
    let j := fieldChoice p K
    let A₀ := rational_cut C (closureScalar (V:=V) κ.toRingHom) hd hω (Betti.primitiveAt j hω) n
    ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1),
    let η := Between.chosenPath Y x hx
    let ρ := c.stalk η
    (∀ v : atPrime L p, (atField v.val x)^m ≠ 1 →
      ∀ a : O v.val, atField v.val x = into (O v.val) a → IsUnit (a^m-1) →
      Rational.Completion.oneBasis ρ (M.base.rings.cris p) v) ∧
    (∀ (z : Place L) (hz : Primes.below z = p), (atField z x)^m ≠ 1 →
      ∀ a : O z, atField z x = into (O z) a → a ∈ IsLocalRing.maximalIdeal (O z) →
      ∃ (w : RootIdeal L) (hw : Above w z),
        let v : PointAt L p := ⟨z,w,hz,hw⟩
        ∃ x : Rational.Position v, ordinaryPeriods (M.atPrime p) (degree m n) n x.lift A₀ (localMatrix ρ v))


theorem filtered_restore [Fact m.Prime] (Y : Reversal m K) (U₁ : Circles.EvenFrame.Frame Y)
    (hω : IsPrimitiveRoot ω m) (hr : RealBase K) (ht : RootTrace m K) (hm : 2 < m)
    (ho : Odd m) {n : ℕ} (dim : n+2 < m)
    (ha₀ : Circles.EvenFrame.acts U₁) (hnod : Circles.FermatDisc (Y.ranked hω) U₁.matrix)
    (E : Chebotarev K) (hp : ¬p ∣ m)
    {T : Levels Y.L.j U₁.integral p} (c : T.Tower)
    (h : T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val)
    (hJ : Y.overBase T) {M : Ground.Rings.{u}}
    (hM : M.base.rings.BaseLaws) (heig : eigenUnits M p)
    (hlocal : filteredPeriods (C:=Y.betti) T M hω n c) :
    smoothPeriods (C:=Y.betti) T M.base.rings.cris hω n c := by
  intro hm'
  dsimp only
  intro L _ _ _ w hr' x hx
  let V := (fixedLattice.{u} p).valn
  haveI := (fixedLattice.{u} p).char
  let κ := (fixedLattice.{u} p).identify
  obtain ⟨hs,hf⟩ := hlocal hm' w hr' x hx
  refine ⟨hs,?_⟩
  intro z hz hz' a ha h₀
  obtain ⟨b,hb,u,hu⟩ := hf z hz hz' a ha h₀
  refine ⟨b,hb,?_⟩
  let j := fieldChoice p K
  let e := closureScalar κ.toRingHom
  have he := rational_cut_map Y.betti e hm' hω (Betti.primitiveAt j hω) n
  erw [← he]
  apply ordinary_power hM heig u hu
  intro g
  erw [he]
  exact BUFM.PoleProof.Pole.point_stable Y U₁ hω hr ht hm ho dim ha₀ hnod E hp c h hJ
    κ.toRingHom j w hx g.val


end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- PencilWittEven
section


/-! The even pencil from smooth crystalline periods on the marked integral sheaf. -/
set_option Elab.async false
set_option autoImplicit false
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

open Rational.Logarithm.Change
open BUFM.PoleProof.Ordinary
inductive FilteredEvenData (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Ground.Rings.{u})
    (m : ℕ) [Fact m.Prime] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) (hm : 2 < m) : Prop
  | sheaves
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      Hypersurface.Charts.RelativePencil (OK K) m p →
      ∃ (Y₀ : PencilCheck.Levels (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.L.j (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U p),
        let C₀ := Y₀.cover.betti (evenOrigin hD m hm ho) (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        BUFM.PoleProof.Fermat.evenExplicit (evenOrigin hD m hm ho)
          (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree hm ho) ht ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        ∀ c : T.Tower, evenMapsTrace (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T ht.choose_spec.1 c ∧
        filteredPeriods (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T M ht.choose_spec.1 (Fintype.card ι) c)

def FilteredEven (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Ground.Rings.{u}) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ hm : 2 < m, 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      FilteredEvenData hF hD M m K ι ht dim ho he hm


set_option synthInstance.maxHeartbeats 920000

theorem FilteredEven.restore {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {M : Ground.Rings.{u}} (hM : M.base.rings.BaseLaws) (heig : ∀ p : ℕ, ∀ [Fact p.Prime], eigenUnits M p)
    (X : FilteredEven hF hD M) :
    PencilCheckEvenReduced hF hD M.base.rings.cris := by
  apply ExplicitEven.restore
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨t⟩ := X (ι:=ι) hm hn he hr ht dim ho
  refine .sheaves ?_
  intro p hpr h₂ hpm h
  obtain ⟨Y₀,hx,hu⟩ := t p h₂ hpm h
  let Y := evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)
  let o := BUFM.Singular.Central.Orientation.odd_degree hm ho
  let C₀ := Y₀.cover.betti (evenOrigin hD m hm ho) o
  have hc : Chebotarev K := (BUFM.Theorem13.chebotarev K).quotients
  obtain ⟨_,hv,_,_⟩ := Circles.EvenFrame.loops (Y:=Y.reversal) Y.U ht.choose_spec.1 Y.acts
  obtain ⟨hs,c⟩ := BUFM.PoleProof.Fermat.even_assemble (evenOrigin hD m hm ho) Y C₀ o
    hc hr ht hm hpm hv hx

  let O := evenOrigin hD m hm ho
  let T := BettiCovers.levels C₀ o
  have hmaps := BUFM.PoleProof.Fermat.even_geometric O Y C₀ o hr ht hm ho hpm hx c (hu c).1
  obtain ⟨hc₀,hj⟩ := BUFM.PoleProof.Fermat.even_compatible O Y C₀ o hc hr ht hm ho hpm rfl hmaps hs
  have hnat := PencilCheck.compatible.natural O C₀ (BUFM.Singular.Central.evenLabels m) (RingHom.id _) hm hc₀
  have hz₀ := hmaps.charts.lift.trace hm ho
  have hz : T.fermatRationalZero (RingHom.id _) (Y.reversal.entire ht.choose_spec.1).a Y.reversal.L.Q.val := by
    obtain ⟨B,hB⟩ := BettiCovers.recover O C₀ (BUFM.Singular.Central.evenLabels m)
      (RingHom.id _) ht.choose_spec.1 o hnat
    refine ⟨B,fun a ha ↦ ?_⟩
    obtain ⟨ha₁,ha₂,ha₃⟩ := hB a ha
    exact ⟨ha₁,ha₂,ha₃,hz₀ a ha⟩
  have hj' : Y.reversal.overBase T := by
    intro a ha
    exact BettiLevel.reversal_formula O (C₀ a ha) o
      (Circles.Nodal.reverseSlots (Circles.Nodal.coordinates m)) BUFM.Singular.Central.inverseSlots (hj a ha)
  have hodd : Odd (m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  have hsd : SphereDuality Y.U Y.reversal.L.Q.val :=
    O.sphere hm ho ((Fintype.card_congr (Circles.Nodal.coordinates m)).symm.trans (Fintype.card_fin _))
  have hpair : Circles.EvenFrame.pairing (Y:=Y.reversal) Y.U :=
    ⟨BUFM.Singular.Cell.Horn.sphere_class _,hsd.intersection⟩
  have hdisc := Circles.EvenFrame.disc (Y:=Y.reversal) Y.U ht.choose_spec.1 Y.acts
    Y.flip ((hpair.disk ho).node hm)
  refine ⟨Y₀,hx,fun c' ↦ ⟨(hu c').1,?_⟩⟩
  apply smooth_restore Y.reversal Y.U ht.choose_spec.1 hr ht hm ho he dim Y.acts hdisc hc hpm
    c' (hz.counts hodd).test hj'
  exact filtered_restore Y.reversal Y.U ht.choose_spec.1 hr ht hm ho dim Y.acts hdisc hc hpm
    c' (hz.counts hodd).test hj' hM (heig _) (hu c').2

open SinglePlace.Hodge.TateFixed.Inertial LocalModel.ScalarPeriods.FieldData
open Ground.Radicals
theorem FilteredEven.tilt {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {C : Tilt.Package.{u}} {hs : RationalSen.tensorCriterion}
    {hf : ∀ p : ℕ, ∀ [Fact p.Prime], completedFixed p} {h : Tilt.input C}
    (hM : (Tilt.full C hs hf h).base.rings.BaseLaws)
    (X : FilteredEven hF hD (Tilt.full C hs hf h)) :
    PencilCheckEvenReduced hF hD (Tilt.full C hs hf h).base.rings.cris :=
  FilteredEven.restore (hF:=hF) (hD:=hD) hM (fun _ _ ↦ tilt_eigen C hs hf h) X



end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- PencilSpectrumCompare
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
open Matrix Finset Module BUFM.PositiveBG BUFM.Primes
open RealCohomology RealCohomology.Transvection
open IntegralPencil IntegralPencil.RealLabels
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace SinglePlace.Middle Control.Adeles.Pieces
open Mirror Transvection.Slice Descent.ProjectiveBetti
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
namespace MirrorArithmetic
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 520000
variable {K E L : Type u} [Field K] [CharZero K] [Field E] [Field L] [CharZero L]
    {m n : ℕ} [NeZero m] (Y : IntegralPencil.Reversal m K)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (ho : Odd m) (he : Even n) (hd : n+2 < m)

open Ordinary RealCohomology.Untwisted
open Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed
variable {p : ℕ} [Fact p.Prime] [IsAlgClosed L]
    {Γ : Type u} [Group Γ] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
    (X : Ground.DeRham.{u} D t) (μ : Γ →* G p)
    (A : Matrix Y.L.W Y.L.W ℚ_[p]) (R : Γ →* Matrix Y.L.W Y.L.W ℚ_[p])

abbrev Residue (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ULift.{u} (ZMod p))

/-- A comparison in the full primitive cohomology group with the
twisted Frobenius traces of the special fibre. -/
def fermatCrystal (n : ℕ) : Prop :=
  ∃ Φ : Matrix Y.L.W Y.L.W ℚ_[p],
    ambientCrystal X (degree m n) n μ A Φ R ∧
    (∀ g, Commute Φ (Fourier.act ℚ_[p] (pull Y.L.action) g)) ∧
    ∃ ρ : rootsOfUnity m (AlgebraicClosure K) ≃* rootsOfUnity m (Residue.{u} p),
      ∀ g, (Φ * Fourier.act ℚ_[p] (pull Y.L.action) g).trace =
        (Fermat.middle p (Fermat.change _ ρ g) : ℚ_[p])

include ho he hd in
theorem ordinary_from_traces (j : AlgebraicClosure K →+* L) (b : ℚ_[p] →+* L)
    (hA : A.map b = (Y.betti.stalk L).projector hω (Betti.chosenAt j hω) n)
    (hp : m ∣ p-1) (h : fermatCrystal Y X μ A R n) :
    ordinaryPeriods X (degree m n) n μ A R := by
  obtain ⟨Φ,hΦ,hc,ρ,ht⟩ := h
  have h₀ : actionAt Y ρ p = Φ :=
    Fermat.fermatEnd_unique Y.L hω (cardinal_unit ℚ_[p] _ _ _) ρ p hc ht
  subst Φ
  have hcard : Fintype.card (ULift.{u} (ZMod p)) = p := by
    rw [Fintype.card_ulift,ZMod.card]
  obtain ⟨z,V,U,hU,hV,hs⟩ := scalar_columns Y hω ho he hd ρ j b
    (ULift.ringEquiv : ULift.{u} (ZMod p) ≃+* ZMod p)
    (algebraMap _ (Residue.{u} p)) (by rw [hcard];exact hp) hA (hΦ.commutes X)
  have hw : degree m n = Mirror.width m n := by
    unfold degree Mirror.width
    omega
  rw [← hw] at hs
  exact hΦ.columns X hU hV hs



end MirrorArithmetic
end BUFM.PoleProof
end

end


-- PencilSpectrumSmooth
section



set_option autoImplicit false
set_option Elab.async false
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
open BUFM.PoleProof.Ordinary
open Rational.Logarithm.Change

open BUFM.PoleProof.MirrorArithmetic

def ambientPeriods (B₁ : Reversal m K) {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m B₁.betti.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
     (M : Ground.Rings.{u})
    (hω : IsPrimitiveRoot ω m) (n : ℕ) (c : T.Tower) :
    Prop :=
  ∀ hd : m ∣ p-1,
    let V := (fixedLattice.{u} p).valn
    haveI := (fixedLattice.{u} p).char
    let κ := (fixedLattice.{u} p).identify
    let j := fieldChoice p K
    let A₀ := rational_cut B₁.betti (closureScalar (V:=V) κ.toRingHom) hd hω (Betti.primitiveAt j hω) n
    ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1),
    let η := Between.chosenPath Y x hx
    let ρ := c.stalk η
    ∀ (z : Place L) (hz : Primes.below z = p), (atField z x)^m ≠ 1 →
      ∀ a : O z, atField z x = into (O z) a → IsUnit (a^m-1) →
      ∃ (w : RootIdeal L) (hw : Above w z),
        let v : PointAt L p := ⟨z,w,hz,hw⟩
        ∃ y : Rational.Position v,
          if a ∈ IsLocalRing.maximalIdeal (O z) then
            fermatCrystal B₁ (M.atPrime p) y.lift A₀ (localMatrix ρ v) n
          else crystalFrame (M.base.rings.cris p) y.lift (localMatrix ρ v)

theorem ambient_restore (Y : Reversal m K) {M : Ground.Rings.{u}}
    {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m Y.betti.W} {T : Levels β X p}
    (hω : IsPrimitiveRoot ω m) {n : ℕ} (ho : Odd m) (he : Even n) (hd : n+2 < m)
    (c : T.Tower) (h : ambientPeriods Y T M hω n c) :
    filteredPeriods (C:=Y.betti) T M hω n c := by
  intro hp
  dsimp only
  intro L _ _ _ w hr x hx
  let V := (fixedLattice.{u} p).valn
  haveI := (fixedLattice.{u} p).char
  let κ := (fixedLattice.{u} p).identify
  let j := fieldChoice p K
  let e := closureScalar κ.toRingHom
  have hA := rational_cut_map Y.betti e hp hω (Betti.primitiveAt j hω) n
  constructor
  · intro z hz a ha hu
    obtain ⟨w',hw',y,hy⟩ := h hp w hr x hx _ ((not_iff_not.mp Primes.below_ne).mpr z.property) hz a ha hu
    refine ⟨w',hw',y,?_⟩
    apply frame_basis y
    split at hy
    · obtain ⟨_,⟨N,_,hN,_⟩,_⟩ := hy
      exact ⟨N,hN⟩
    exact hy
  intro z hz hz' a ha h₀
  obtain ⟨w',hw',y,hy⟩ := h hp w hr x hx z hz hz' a ha (unit_at_zero h₀)
  rw [if_pos h₀] at hy
  refine ⟨w',hw',y,?_⟩
  exact ordinary_from_traces Y hω ho he hd (M.atPrime p) y.lift _ _ j e hA hp hy


end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- PencilSpectrumEven
section



/-! The even pencil from marked integral covers, moving traces, and
the unprojected crystalline comparison at smooth sections. -/
set_option autoImplicit false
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

open Rational.Logarithm.Change
open BUFM.PoleProof.Ordinary
inductive AmbientEvenData (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Ground.Rings.{u})
    (m : ℕ) [Fact m.Prime] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) (hm : 2 < m) : Prop
  | sheaves
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      Hypersurface.Charts.RelativePencil (OK K) m p →
      ∃ (Y₀ : PencilCheck.Levels (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.L.j (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U p),
        let C₀ := Y₀.cover.betti (evenOrigin hD m hm ho) (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        BUFM.PoleProof.Fermat.evenExplicit (evenOrigin hD m hm ho)
          (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree hm ho) ht ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        ∀ c : T.Tower, evenMapsTrace (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T ht.choose_spec.1 c ∧
        ambientPeriods (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal T M ht.choose_spec.1 (Fintype.card ι) c)

def AmbientEven (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Ground.Rings.{u}) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ hm : 2 < m, 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      AmbientEvenData hF hD M m K ι ht dim ho he hm


set_option synthInstance.maxHeartbeats 920000

theorem AmbientEven.filtered {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}} {M : Ground.Rings.{u}}
    (X : AmbientEven hF hD M) : FilteredEven hF hD M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨t⟩ := X (ι:=ι) hm hn he hr ht dim ho
  refine .sheaves ?_
  intro p hpr h₂ hpm h
  obtain ⟨Y₀,hx,hu⟩ := t p h₂ hpm h
  let Y := evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)
  refine ⟨Y₀,hx,fun c ↦ ⟨(hu c).1,?_⟩⟩
  exact ambient_restore Y.reversal ht.choose_spec.1 ho he dim c (hu c).2

open SinglePlace.Hodge.TateFixed.Inertial LocalModel.ScalarPeriods.FieldData
open Ground.Radicals
theorem AmbientEven.tilt {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {C : Tilt.Package.{u}} {hs : RationalSen.tensorCriterion}
    {hf : ∀ p : ℕ, ∀ [Fact p.Prime], completedFixed p} {h : Tilt.input C}
    (hM : (Tilt.full C hs hf h).base.rings.BaseLaws)
    (X : AmbientEven hF hD (Tilt.full C hs hf h)) :
    PencilCheckEvenReduced hF hD (Tilt.full C hs hf h).base.rings.cris :=
  FilteredEven.tilt (hF:=hF) (hD:=hD) hM X.filtered


end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- PencilResidueEven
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
open Matrix Finset Module BUFM.PositiveBG BUFM.Primes
open RealCohomology RealCohomology.Transvection
open IntegralPencil IntegralPencil.RealLabels
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace SinglePlace.Middle Control.Adeles.Pieces
open Mirror Transvection.Slice Descent.ProjectiveBetti
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
namespace MirrorArithmetic
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 520000
variable {K E L : Type u} [Field K] [CharZero K] [Field E] [Field L] [CharZero L]
    {m n : ℕ} [NeZero m] (Y : IntegralPencil.Reversal m K)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (ho : Odd m) (he : Even n) (hd : n+2 < m)

open Ordinary RealCohomology.Untwisted
open Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed
attribute [local instance] Ground.LogField.base
variable {p : ℕ} [Fact p.Prime]
    {Γ : Type u} [Group Γ] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
    (X : Ground.DeRham.{u} D t) (μ : Γ →* G p)
    (A : Matrix Y.L.W Y.L.W ℚ_[p]) (R : Γ →* Matrix Y.L.W Y.L.W ℚ_[p])
    [Algebra K L]

/-- Comparison at a smooth section reducing to the split Fermat point,
with homogeneous residue lifts on the actual smooth generic fibre. -/
def residueCrystal (x : L) : Prop :=
  ∃ Φ : Matrix Y.L.W Y.L.W ℚ_[p],
    (∃ M : GL Y.L.W B.R,
      M.val.map D.φ.toRingHom = M.val * Φ.map (algebraMap ℚ_[p] B.R) ∧
      (∀ g, (R g).map (algebraMap ℚ_[p] B.R) *
        M.val.map (B.σ (μ g)).toRingEquiv.toRingHom = M.val) ∧
      Commute (A.map (algebraMap ℚ_[p] B.R)) M.val ∧
      ∃ (E : Type u) (_ : Field E) (b : ℚ_[p] →+* E) (j : E →+* X.V.Y),
        (∀ z, j (b z) = X.V.ι (algebraMap ℚ_[p] _ z)) ∧ (∀ z, j z ∈ X.O) ∧
        ∃ (κ : AlgebraicClosure K →+* E) (i : L →+* E),
          κ.comp (algebraMap K (AlgebraicClosure K)) = i.comp (algebraMap K L) ∧
          filteredResidues Y κ j (i x) X.O.toSubring (X.V.ι t.val) (M.val.map X.V.ι)) ∧
    (∀ g, Commute Φ (Fourier.act ℚ_[p] (pull Y.L.action) g)) ∧
    ∃ ρ : rootsOfUnity m (AlgebraicClosure K) ≃* rootsOfUnity m (Residue.{u} p),
      ∀ g, (Φ * Fourier.act ℚ_[p] (pull Y.L.action) g).trace =
        (Fermat.middle p (Fermat.change _ ρ g) : ℚ_[p])

include ho he hd in
theorem residue_ambient {x : L} (hx : x^m ≠ 1)
    [CharZero E] (f : ℚ_[p] →+* E) {a : Eˣ} (ha : IsPrimitiveRoot a m)
    (hp : m ∣ p-1) (hA : A.map f = (Y.betti.stalk E).projector hω a n)
    (h : residueCrystal Y X μ A R x) : fermatCrystal Y X μ A R n := by
  obtain ⟨Φ,⟨M,hφ,hg,hc,E',_,b,j,hj,hO,κ,i,_,hr⟩,heq,htr⟩ := h
  refine ⟨Φ,⟨M,hφ,hg,hc,E',_,b,j,hj,hO,?_⟩,heq,htr⟩
  obtain ⟨a',ha',he'⟩ := move_cut hω f b Y.betti ha hp hA
  haveI := charZero_of_injective_ringHom b.injective
  have hv : (A.map b).map j = (A.map (algebraMap ℚ_[p] B.R)).map X.V.ι :=
    Matrix.ext fun _ _ ↦ hj _
  have hm : Commute ((A.map b).map j) (M.val.map X.V.ι) := by
    rw [hv]
    exact hc.map X.V.ι.mapMatrix
  have hw : degree m n = Mirror.width m n := by unfold degree Mirror.width; omega
  rw [hw]
  refine hodge_on_cut Y hω ho he hd ha' κ j ?_ hO X.positive
    (t.isUnit.map X.V.ι).ne_zero hm he' hr
  intro he
  exact hx (i.injective (by rw [_root_.map_pow,he,_root_.map_one]))



end MirrorArithmetic
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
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
open BUFM.PoleProof.Ordinary
open Rational.Logarithm.Change

open BUFM.PoleProof.MirrorArithmetic

def residuePeriods (B₁ : Reversal m K) {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m B₁.betti.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
     (M : Ground.Rings.{u})
    (hω : IsPrimitiveRoot ω m) (n : ℕ) (c : T.Tower) :
    Prop :=
  ∀ hd : m ∣ p-1,
    let V := (fixedLattice.{u} p).valn
    haveI := (fixedLattice.{u} p).char
    let κ := (fixedLattice.{u} p).identify
    let j := fieldChoice p K
    let A₀ := rational_cut B₁.betti (closureScalar (V:=V) κ.toRingHom) hd hω (Betti.primitiveAt j hω) n
    ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1),
    let η := Between.chosenPath Y x hx
    let ρ := c.stalk η
    ∀ (z : Place L) (hz : Primes.below z = p), (atField z x)^m ≠ 1 →
      ∀ a : O z, atField z x = into (O z) a → IsUnit (a^m-1) →
      ∃ (w : RootIdeal L) (hw : Above w z),
        let v : PointAt L p := ⟨z,w,hz,hw⟩
        ∃ y : Rational.Position v,
          if a ∈ IsLocalRing.maximalIdeal (O z) then
            residueCrystal B₁ (M.atPrime p) y.lift A₀ (localMatrix ρ v) x
          else crystalFrame (M.base.rings.cris p) y.lift (localMatrix ρ v)


theorem residue_restore (Y : Reversal m K) {M : Ground.Rings.{u}}
    {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m Y.betti.W} {T : Levels β X p}
    (hω : IsPrimitiveRoot ω m) {n : ℕ} (ho : Odd m) (he : Even n) (hd : n+2 < m)
    (c : T.Tower) (h : residuePeriods Y T M hω n c) :
    ambientPeriods Y T M hω n c := by
  intro hp
  dsimp only
  intro L _ _ _ w hr x hx z hz h₀ a ha hu
  let V := (fixedLattice.{u} p).valn
  haveI := (fixedLattice.{u} p).char
  let κ := (fixedLattice.{u} p).identify
  let j := fieldChoice p K
  let e := closureScalar κ.toRingHom
  have hA := rational_cut_map Y.betti e hp hω (Betti.primitiveAt j hω) n
  obtain ⟨w',hw',y,hy⟩ := h hp w hr x hx z hz h₀ a ha hu
  refine ⟨w',hw',y,?_⟩
  split
  · rename_i h'
    rw [if_pos h'] at hy
    exact residue_ambient Y hω ho he hd (M.atPrime p) y.lift _ _ hx e
      (Betti.primitiveAt j hω) hp hA hy
  · rename_i h'
    rw [if_neg h'] at hy
    exact hy



end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

set_option autoImplicit false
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

open Rational.Logarithm.Change
open BUFM.PoleProof.Ordinary
inductive ResidueEvenData (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Ground.Rings.{u})
    (m : ℕ) [Fact m.Prime] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) (hm : 2 < m) : Prop
  | sheaves
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      Hypersurface.Charts.RelativePencil (OK K) m p →
      ∃ (Y₀ : PencilCheck.Levels (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.L.j (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U p),
        let C₀ := Y₀.cover.betti (evenOrigin hD m hm ho) (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        BUFM.PoleProof.Fermat.evenExplicit (evenOrigin hD m hm ho)
          (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree hm ho) ht ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        ∀ c : T.Tower, evenMapsTrace (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T ht.choose_spec.1 c ∧
        residuePeriods (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal T M ht.choose_spec.1 (Fintype.card ι) c)

def ResidueEven (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Ground.Rings.{u}) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ hm : 2 < m, 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      ResidueEvenData hF hD M m K ι ht dim ho he hm


set_option synthInstance.maxHeartbeats 920000

theorem ResidueEven.ambient {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}} {M : Ground.Rings.{u}}
    (X : ResidueEven hF hD M) : AmbientEven hF hD M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨t⟩ := X (ι:=ι) hm hn he hr ht dim ho
  refine .sheaves ?_
  intro p hpr h₂ hpm h
  obtain ⟨Y₀,hx,hu⟩ := t p h₂ hpm h
  let Y := evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)
  refine ⟨Y₀,hx,fun c ↦ ⟨(hu c).1,?_⟩⟩
  exact residue_restore Y.reversal ht.choose_spec.1 ho he dim c (hu c).2

open SinglePlace.Hodge.TateFixed.Inertial LocalModel.ScalarPeriods.FieldData
open Ground.Radicals
theorem ResidueEven.tilt {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {C : Tilt.Package.{u}} {hs : RationalSen.tensorCriterion}
    {hf : ∀ p : ℕ, ∀ [Fact p.Prime], completedFixed p} {h : Tilt.input C}
    (hM : (Tilt.full C hs hf h).base.rings.BaseLaws)
    (X : ResidueEven hF hD (Tilt.full C hs hf h)) :
    PencilCheckEvenReduced hF hD (Tilt.full C hs hf h).base.rings.cris :=
  AmbientEven.tilt (hF:=hF) (hD:=hD) hM X.ambient


end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end
