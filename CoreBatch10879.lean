import Lean
import Verify
import CoreBatch10878


-- LocalPeriodDimensions
section





/-!
# Period spaces of representations over completions

The crystalline dimension and the stable filtration may be stated on
the absolute group of the completed field. The same change of group applies
to the crystalline comparison on the full even pencil.
-/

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
open scoped TensorProduct
namespace Completion
variable {V : Curves.Valuation.{u} p} [CharZero V.D]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {v : PointAt K p}

/-- Restriction on the chosen prolongation from the absolute group of the completion. -/
def localMap (d : Position v) : Chart.Loc v.v →* GK K :=
  (decomp _).subtype.comp (d.C.onto v.above).toMonoidHom

theorem action_on_global (d : Position v) (σ : Chart.Loc v.v) (z : AlgebraicClosure K) :
    d.i.push σ (d.globalMap z) = d.globalMap (actOn (localMap d σ) z) := by
  have he := d.onGlobal (d.C.onto v.above σ) z
  have h : d.lift (d.C.onto v.above σ) = d.i.push σ := by
    change d.i.push ((d.C.onto v.above).symm _) = _
    rw [ContinuousMulEquiv.symm_apply_apply]
  rw [h] at he
  exact he

theorem lift_at (d : Position v) (σ : Chart.Loc v.v) :
    d.lift (d.C.onto v.above σ) = d.i.push σ := by
  change d.i.push ((d.C.onto v.above).symm _) = _
  rw [ContinuousMulEquiv.symm_apply_apply]

theorem image (d : Position v) : (localMap d).range = decomp v.w := by
  ext g
  constructor
  · rintro ⟨t,rfl⟩
    exact (d.C.onto v.above t).property
  · intro hg
    obtain ⟨t,ht⟩ := (d.C.onto v.above).surjective ⟨g,hg⟩
    exact ⟨t,congrArg Subtype.val ht⟩

end Completion
end BUFM.PositiveBG.Crystalline.Rational
end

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
open scoped TensorProduct
namespace Completion
variable {V : Curves.Valuation.{u} p} [CharZero V.D]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {v : PointAt K p}

open BUFM.Periods.Weil.RationalDescent
variable (B : Model p) (d : Position v)
    {W : Type u} [AddCommGroup W] [Module ℚ_[p] W]

/-- Dimension of the crystalline periods over the unramified ground field.
The defining fixed-vector condition uses only the local absolute Galois group. -/
def fullDimension (r : Chart.Loc v.v → W →ₗ[ℚ_[p]] W) : Prop :=
  letI : Module (ULift.{u} (unramified d.i.F)) ((ULift.{u} B.R) ⊗[ℚ_[p]] W) :=
    Module.compHom _ (onField B d).toRingHom
  ∃ S : Submodule (ULift.{u} (unramified d.i.F)) ((ULift.{u} B.R) ⊗[ℚ_[p]] W),
    (∀ x, x ∈ S ↔ ∀ σ, operate (action B (d.i.push σ)).toAlgHom (r σ) x = x) ∧
      finrank (ULift.{u} (unramified d.i.F)) S = finrank ℚ_[p] W

theorem reindex (h : Laws B) (r : decomp v.w → W →ₗ[ℚ_[p]] W)
    (x : ULift.{u} B.R ⊗[ℚ_[p]] W) :
    x ∈ (localPeriods h d).invariantsUnder r ↔
    ∀ σ, operate (action B (d.i.push σ)).toAlgHom (r (d.C.onto v.above σ)) x = x := by
  constructor
  · intro hx σ
    rw [← lift_at]
    exact hx (d.C.onto v.above σ)
  · intro hx g
    obtain ⟨σ,rfl⟩ := (d.C.onto v.above).surjective g
    have hs := hx σ
    rw [← lift_at] at hs
    exact hs

end Completion
end BUFM.PositiveBG.Crystalline.Rational
end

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
open scoped TensorProduct
namespace Completion
variable {V : Curves.Valuation.{u} p} [CharZero V.D]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {v : PointAt K p}

open BUFM.Periods.Weil.RationalDescent
variable (B : Model p) (d : Position v)
    {W : Type u} [AddCommGroup W] [Module ℚ_[p] W]

theorem fullDimension_iff (h : Laws B) (r : decomp v.w → W →ₗ[ℚ_[p]] W) :
    fullDimension B d (fun σ ↦ r (d.C.onto v.above σ)) ↔
    finrank (localPeriods h d).F ((localPeriods h d).invariantsUnder r) = finrank ℚ_[p] W := by
  letI : Module (ULift.{u} (unramified d.i.F)) ((ULift.{u} B.R) ⊗[ℚ_[p]] W) :=
    Module.compHom _ (onField B d).toRingHom
  let T : Submodule (ULift.{u} (unramified d.i.F)) ((ULift.{u} B.R) ⊗[ℚ_[p]] W) :=
    (localPeriods h d).invariantsUnder r
  constructor
  · rintro ⟨S,hS,dim⟩
    have he : S = T := Submodule.ext (fun x ↦ (hS x).trans (reindex B d h r x).symm)
    subst S
    exact dim
  · exact fun he ↦ ⟨T,reindex B d h r,he⟩

end Completion
end BUFM.PositiveBG.Crystalline.Rational
end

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
open scoped TensorProduct
namespace Completion
variable {V : Curves.Valuation.{u} p} [CharZero V.D]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {v : PointAt K p}

def point (z : atPrime K p) (w : RootIdeal K) (hw : Above w z.val) : PointAt K p :=
  ⟨z.val,w,(not_iff_not.mp Primes.below_ne).mpr z.property,hw⟩

def isCrystalline (M : Models) (κ : ℤ_[p] →+* V.D) (r : GK K →* GL ι V.D) : Prop :=
  letI := (rationalScalar κ).toAlgebra
  ∀ (z : atPrime K p) (w : RootIdeal K) (hw : Above w z.val),
    let d := position (point z w hw)
    fullDimension (M p) d (fun σ ↦
      ((inc V).mapMatrix (r (localMap d σ)).val).mulVecLin.restrictScalars ℚ_[p])

theorem isCrystalline_iff (M : Models) (h : Valid M) (κ : ℤ_[p] →+* V.D)
    (r : GK K →* GL ι V.D) :
    isCrystalline M κ r ↔ crystallineDimension (theory M h) κ (fun g ↦ (r g).val) := by
  letI := (rationalScalar κ).toAlgebra
  apply forall_congr'
  intro z
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hw
  exact fullDimension_iff (M p) (position (point z w hw)) (h p)
    (fun g ↦ ((inc V).mapMatrix (r g.val).val).mulVecLin.restrictScalars ℚ_[p])

end Completion
end BUFM.PositiveBG.Crystalline.Rational
end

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
open scoped TensorProduct
namespace Completion
variable {V : Curves.Valuation.{u} p} [CharZero V.D]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {v : PointAt K p}

open SinglePlace.Potential
variable {E : Type u} [Field E]

def hasLines (j : FractionRing V.D →+* E) (r : GK K →* GL ι V.D) : Prop :=
  ∀ (z : atPrime K p) (w : RootIdeal K) (hw : Above w z.val),
    ByLines ((scalarExtension j r).comp (localMap (position (point z w hw))))

omit [CharZero V.D] in
theorem hasLines_iff (j : FractionRing V.D →+* E) (r : GK K →* GL ι V.D) :
    hasLines j r ↔ LocalLines j r := by
  apply forall_congr'
  intro z
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hw
  let d := position (point z w hw)
  constructor
  · rintro ⟨U,h0,htop,hs,hq⟩
    refine ⟨U,h0,htop,?_,hq⟩
    intro l hl g x hx
    obtain ⟨σ,hσ⟩ := (d.C.onto (point z w hw).above).surjective g
    change (scalarExtension j r g.val).val *ᵥ x ∈ U l
    rw [← hσ]
    exact hs l hl σ x hx
  · rintro ⟨U,h0,htop,hs,hq⟩
    exact ⟨U,h0,htop,fun l hl σ ↦ hs l hl (d.C.onto (point z w hw).above σ),hq⟩

end Completion
end BUFM.PositiveBG.Crystalline.Rational
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace
open Matrix Module IsLocalRing Reduction Primes Completions
open Specialization AuxiliaryPrime Coefficient CyclicTower OrderedFlag Dwork.Hecke
open Induction SingleBlock Reduction.Avoidance Dwork.Binary
open AtCoefficient CutAt Crystalline
namespace Potential
open BaseChange BaseChange.Satake.Cuspidal BaseChange.Satake.Cuspidal.LocalWD
open BaseChange.OrdinaryDual BaseChange.OrdinaryDual.OrdinaryPair PlaceRing
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 465000
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {E₀ : ArtinInputs.{u}} {W : LocalWD.Polar.Spectra.{u}}
    {Z : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity Z}
    {Φ : RationalTheory.{u}}
    {r : GK K →* GL ι V.D} {C : AlgebraicField K}
    {c : Closure V.D ≃+* Cplx.{u}} {π : (W.systems K (Fintype.card ι)).Rep}
    {a : Highest.Weight K (Fintype.card ι)}
    {t : GK K →* GL ι (Closure V.D)}
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {P₁ : DirectArtin.Family.{u}} {U : LocalWD.Polar.Operations W P₁.weilSystem}
    {D₀ : RawSystems P₁}


variable {E L : Type u} [Field E] [Field L] [CharZero E] [IsAlgClosed E]
    {κ : ℤ_[p] →+* V.D} {j : FractionRing V.D →+* E}
open BUFM.Periods.Weil.Splitting
variable {G : Type u} [Group G]

open LargeResidual LargeResidual.CompactSylow

open Hodge.TensorLabel.Weights
open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData
/-- BLGGT14, Theorem 4.5.1, for a single member with the two CM fields equal. -/
def OverCompletions (M : Rational.Models) (W : LocalWD.Polar.Spectra.{u}) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K H : Type u} [Field K] [NumberField K]
    [Field H] [NumberField H] [Algebra H K]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {Q : FieldView H K}
    {r : GK K →* GL ι V.D},
    let κ := (Coefficient.canonical p V.D).exists.choose
    RealBase H → Nonreal K → finrank H K = 2 →
    0 < Fintype.card ι → 2 < p →
    ∀ m : ℕ, 0 < m → IsGreatest (sectionSizes
      ((sylowPart (GK K) p).map (geometric (LargeResidual.reduction r)))) m → 2*(m+1) ≤ p →
    FiniteRamification r →
    LocalCoefficients κ (base V) →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ p) →
    (∀ F : FieldView K (cyclotomicField K p),
      let H' := ((geometric (LargeResidual.reduction r)).comp F.emb).range
      Finite H' ∧ Simple H' ∧ Simple ((scalarExtension (base V) r).comp F.emb).range) →
    Simple (scalarExtension (base V) r).range →
    Rational.Completion.isCrystalline M κ r →
    Hodge.TensorLabel.LocalGround.regular ((base V).comp ((inc V).comp κ)) (scalarExtension (base V) r) → Rational.Completion.hasLines (base V) r →
    ∀ C : AlgebraicField K, FiniteDimensional K C → IsGalois K C →
    ∀ D : Coefficient.Comparison V.D, Crystalline.AtComparison κ D →
    (∃ (d : ℤ) (χ : GK H →* V.Dˣ),
      (∀ g, χ g = (Units.map κ.toMonoidHom (epsilon H p g)) ^ (-d)) ∧
      Polarization.TotallyOdd D Q.emb (scalarExtension (base V) r) (Polarization.extended χ)) →
      PolarizedOver W r D C



theorem OverCompletions.restrict {M : Rational.Models} (a : OverCompletions M W)
    (h : Rational.Valid M) : WithLocalWeights (Rational.theory M h) W := by
  intro p hp K H _ _ _ _ _ V _ ι _ _ Q r κ hK hi hd hn hp' m hm hm' hb
    hr hκ ho hres hsimple hx hR ht C he hg D hc hD
  exact a (Q:=Q) (r:=r) hK hi hd hn hp' m hm hm' hb hr hκ ho hres hsimple
    ((Rational.Completion.isCrystalline_iff M h κ r).mpr hx) hR
    ((Rational.Completion.hasLines_iff _ r).mpr ht) C he hg D hc hD

end Potential
end BUFM.PositiveBG.SinglePlace
end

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
open scoped TensorProduct
namespace Completion
variable {V : Curves.Valuation.{u} p} [CharZero V.D]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {v : PointAt K p}

/-- Comparison on the rational crystalline ring itself at a completion. -/
def localBasis (B : Model p) (d : Position v) (r : Chart.Loc v.v → Matrix ι ι ℚ_[p]) : Prop :=
  ∃ Y : GL ι B.R, ∀ σ, (algebraMap ℚ_[p] B.R).mapMatrix (r σ) *
    (B.σ (d.i.push σ)).toRingEquiv.toRingHom.mapMatrix Y.val = Y.val

theorem transport_basis (B : Model p) (h : Laws B) (d : Position v)
    (r : decomp v.w → Matrix ι ι ℚ_[p]) :
    localBasis B d (fun σ ↦ r (d.C.onto v.above σ)) ↔
      (localPeriods h d).invariantBasis r := by
  let e := copy.{u} ℚ_[p] B.R
  constructor
  · rintro ⟨Y,hY⟩
    refine ⟨GeneralLinearGroup.map e.symm.toRingEquiv.toRingHom Y,?_⟩
    intro g
    obtain ⟨σ,rfl⟩ := (d.C.onto v.above).surjective g
    change (algebraMap ℚ_[p] (ULift.{u} B.R)).mapMatrix (r (d.C.onto v.above σ)) *
      (action B (d.lift (d.C.onto v.above σ))).toRingEquiv.toRingHom.mapMatrix _ = _
    rw [lift_at]
    have he := congrArg e.symm.toRingEquiv.toRingHom.mapMatrix (hY σ)
    rw [map_mul] at he
    exact he
  · rintro ⟨Y,hY⟩
    refine ⟨GeneralLinearGroup.map e.toRingEquiv.toRingHom Y,?_⟩
    intro σ
    have he := hY (d.C.onto v.above σ)
    change (algebraMap ℚ_[p] (ULift.{u} B.R)).mapMatrix (r (d.C.onto v.above σ)) *
      (action B (d.lift (d.C.onto v.above σ))).toRingEquiv.toRingHom.mapMatrix _ = _ at he
    rw [lift_at] at he
    have hm := congrArg e.toRingEquiv.toRingHom.mapMatrix he
    rw [map_mul] at hm
    exact hm

end Completion
end BUFM.PositiveBG.Crystalline.Rational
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

open Untwisted
variable {W : Curves.Valuation.{u} p} [CharZero V.D] [CharZero W.D]
    {hω : IsPrimitiveRoot ω m} (f : V.D ≃+* W.D) (j : AlgebraicClosure K →+* world V)

variable [NumberField K]


namespace PrimeAction
variable (T : PrimeAction G p)
    {L : Type u} [Field L] [NumberField L] [Algebra K L]
    (Z : LinePaths π m) (Y : FieldView K L) (x : L) (hx : x^m ≠ 1)
    {P : DirectArtin.Family.{u}}

variable {u : (world V)ˣ} {hu : IsPrimitiveRoot u m}


open Induction LocalParameter

open DirectArtin



def atCompletion (M : Rational.Models) (v : atPrime L p) : Prop :=
  ∀ (w : RootIdeal L) (hw : Above w v.val),
    let d := Rational.position (Rational.Completion.point v w hw)
    Rational.Completion.localBasis (M p) d (fun σ ↦
      (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (T.s (Z.path Y x hx (Rational.Completion.localMap d σ))))

omit [NumberField K] in
theorem atCompletion_iff (M : Rational.Models) (h : Rational.Valid M) (v : atPrime L p) :
    T.atCompletion Z Y x hx M v ↔ T.smoothBasis Z Y x hx (Rational.theory M h) v := by
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hw
  exact Rational.Completion.transport_basis (M p) (h p)
    (Rational.position (Rational.Completion.point v w hw))
    (fun g ↦ (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (T.s (Z.path Y x hx g.val)))

end PrimeAction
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

open Untwisted
variable {W : Curves.Valuation.{u} p} [CharZero V.D] [CharZero W.D]
    {hω : IsPrimitiveRoot ω m} (f : V.D ≃+* W.D) (j : AlgebraicClosure K →+* world V)

variable [NumberField K]


namespace PrimeAction
variable (T : PrimeAction G p)
    {L : Type u} [Field L] [NumberField L] [Algebra K L]
    (Z : LinePaths π m) (Y : FieldView K L) (x : L) (hx : x^m ≠ 1)
    {P : DirectArtin.Family.{u}}

variable {u : (world V)ˣ} {hu : IsPrimitiveRoot u m}


open Induction LocalParameter

open DirectArtin


def completedComparison (T : PrimeAction G p)
    (P : ReciprocitySystem.{u}) (M : Rational.Models) (Z : LinePaths π m)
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
    T.pole Z Y x hx κ.toRingHom A n ∧
    (∀ v : atPrime L p, (atField v.val x)^m ≠ 1 →
      ∀ a : O v.val, atField v.val x = into (O v.val) a → IsUnit (a^m-1) →
      T.atCompletion Z Y x hx M v) ∧
    (∀ v : PointAt L p, (atField v.v x)^m ≠ 1 →
      ∀ a : O v.v, atField v.v x = into (O v.v) a → a ∈ IsLocalRing.maximalIdeal (O v.v) →
      T.ordinaryWeightZero Z Y x hx P κ.toRingHom A n v)


theorem completedComparison.restrict {M : Rational.Models} (h : Rational.Valid M)
    (hω : IsPrimitiveRoot ω m) (n : ℕ) (c : T.completedComparison A M Z hω n) :
    T.openUnitComparison A (Rational.theory M h) Z hω n := by
  haveI := (fixedLattice.{u} p).char
  intro hp
  dsimp only
  intro L _ _ _ Y hr x hx
  obtain ⟨hu,hs,hg⟩ := c hp Y hr x hx
  exact ⟨hu,fun v hv a ha hm ↦ (T.atCompletion_iff Z Y x hx M h v).mp (hs v hv a ha hm),hg⟩

end PrimeAction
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
inductive EvenCompletedData (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (C : Betti m K) (U : Circles C (s₀.line K m).pr)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (X : RealLabels.RankedFermat C)
    (hd : Circles.NodalPresentation X U)
    (s : Circles.full_prime_images hω X (Fintype.card ι) U)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ T : EvenCovariant (s₀.line K m) U p,
          let X := T.full.system ((hd.deck hω ho).geometric ho)
          (((hd.deck hω ho).geometric ho).prime X).integral.action.smoothTrace (s₀.line K m).sections hω ∧
          (((hd.deck hω ho).geometric ho).prime X).integral.action.completedComparison P M (s₀.line K m).sections hω (Fintype.card ι))

theorem EvenCompletedData.restrict (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u})
    (M : Rational.Models) (h : Rational.Valid M)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) :
    EvenCompletedData P s₀ M m K ι ht dim ho he →
    EvenCovariantData P s₀ (Rational.theory M h) m K ι ht dim ho he := by
  rintro ⟨C,U,hω,X,hd,s,H⟩
  refine .sheaves C U hω X hd s ?_
  intro p _ hp hm
  obtain ⟨Z,hZ,c⟩ := H p hp hm
  exact ⟨Z,hZ,PrimeAction.completedComparison.restrict _ _ h hω _ c⟩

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
def EvenOverCompletions (s₀ : AllPoints.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenCompletedData Q.family.inertiaSystem s₀ M m K ι ht dim ho he


theorem EvenOverCompletions.restrict {s₀ : AllPoints.{u}} {M : Rational.Models}
    (e : EvenOverCompletions s₀ M) (h : Rational.Valid M) :
    EvenRationalFibre s₀ (Rational.theory M h) := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ.1,EvenCompletedData.restrict _ _ _ h _ _ _ _ _ _ _ hQ.2⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Theorems.{u})
    (Λ : Published.correspondenceAt d.fields) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.fields Λ W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.fields Λ W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.fields Λ W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ (Tilt.full P hs hf (Tilt.Division.recover hx)).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.PeriodComparisons (Tilt.full P hs hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.fields Λ W).core.transferForGivenSymbols)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment (Published.withFiniteData d.fields Λ W).core.packets.spectrum ∧
      LocalWD.Polar.ReferenceWithLocalWeights (Tilt.base P.F).rings.periods (Published.withFiniteData d.fields Λ W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddSheaves (Tilt.full P hs hf (Tilt.Division.recover hx)) hP.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.fields Λ W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenOverCompletions.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_local_period_dimensions : Boston.Inertial.{u,u} :=
  torsion_from_finite_abelian_extensions d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A.restrict S T₀ g c' a₀ r e.restrict M

theorem away_from_local_period_dimensions : Boston.FiniteImage.{u,u} :=
  away_from_finite_abelian_extensions d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A.restrict S T₀ g c' a₀ r e.restrict M

theorem statements_from_local_period_dimensions : Boston.FullResults.{u} :=
  statements_from_finite_abelian_extensions d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A.restrict S T₀ g c' a₀ r e.restrict M

theorem witt_from_local_period_dimensions : Deformation.FullWittCorollary.{u} :=
  witt_from_finite_abelian_extensions d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A.restrict S T₀ g c' a₀ r e.restrict M

end BUFM.PositiveBG

end


end


-- ProjectiveHodgeModules
section





/-!
# A relative graded module and its Hodge--Tate specializations

A finite projective module on the open line is free. Choose one basis,
use the Fermat eigenlines at zero, and apply the homogeneous comparison
on the fibre at every specialization. The grading is allowed to move.
-/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

omit [NeZero m] in
theorem pid (N : Type u) [Field N] (m : ℕ) : IsPrincipalIdealRing (Line N m) := by
  constructor
  intro J
  let a := algebraMap N[X] (Line N m)
  obtain ⟨x,hx⟩ := (IsPrincipalIdealRing.principal (J.comap a)).principal
  have he : (J.comap a).map a = J :=
    IsLocalization.map_comap (Submonoid.powers (X ^ m - 1 : N[X])) _ J
  refine ⟨⟨a x,?_⟩⟩
  rw [← he,hx]
  change Ideal.map a (Ideal.span {x}) = Ideal.span {a x}
  rw [Ideal.map_span, Set.image_singleton]

theorem faithful {A V : Type u} [CommRing A] [IsDomain A] [AddCommGroup V] [Module A V]
    [Module.Projective A V] : NoZeroSMulDivisors A V := by
  obtain ⟨i,hi⟩ := Module.Projective.out (R:=A) (P:=V)
  constructor
  intro a x hx
  have he : a • i x = 0 := by rw [← map_smul,hx,map_zero]
  rcases smul_eq_zero.mp he with h|h
  · exact Or.inl h
  exact Or.inr (hi.injective (h.trans (map_zero i).symm))

theorem free (N : Type u) [Field N] (m : ℕ) [NeZero m] (V : Type u)
    [AddCommGroup V] [Module (Line N m) V] [Module.Projective (Line N m) V] [Module.Finite (Line N m) V] :
    Module.Free (Line N m) V := by
  haveI := lineDomain N m
  haveI := pid N m
  haveI : NoZeroSMulDivisors (Line N m) V := faithful
  exact Module.free_of_finite_type_torsion_free'

end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

variable {A H I : Type u} [CommRing A] [CommGroup H] [Fintype I] [DecidableEq I]

/-- The finite projective graded cohomology module, its degree projections
and the action of the product-one diagonal group. -/
structure Graded (A H : Type u) [CommRing A] [CommGroup H] where
  V : Type u
  [add : AddCommGroup V]
  [module : Module A V]
  [finite : Module.Finite A V]
  [proj : Module.Projective A V]
  ρ : H →* Module.End A V
  d : ℤ → Module.End A V
  sq : ∀ j, d j * d j = d j
  disjoint : ∀ j k, j ≠ k → d j * d k = 0
  commute : ∀ j g, d j * ρ g = ρ g * d j

attribute [instance] Graded.add Graded.module Graded.finite Graded.proj
namespace Graded

variable (C : Graded A H) (b : Basis W A C.V)

def matrices : HodgeAction H W A where
  a := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp C.ρ
  d j := LinearMap.toMatrixAlgEquiv b (C.d j)
  square j := by rw [← map_mul,C.sq]
  comm j g := by
    change _ * LinearMap.toMatrixAlgEquiv b (C.ρ g) = LinearMap.toMatrixAlgEquiv b (C.ρ g) * _
    rw [← map_mul,← map_mul,C.commute]

theorem separate : Specialization.separate (C.matrices b) := by
  intro j k h
  change LinearMap.toMatrixAlgEquiv b _ * LinearMap.toMatrixAlgEquiv b _ = 0
  rw [← map_mul,C.disjoint j k h,map_zero]
end Graded

end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

variable {A H I : Type u} [CommRing A] [CommGroup H] [Fintype I] [DecidableEq I]

theorem eigen_matrix {V : Type u} [AddCommGroup V] [Module E V]
    (b : Basis W E V) (u : I → V) (f : Module.End E V) (l : I → E)
    (h : ∀ i, f (u i) = l i • u i) :
    LinearMap.toMatrix b b f * b.toMatrix u = b.toMatrix u * diagonal l := by
  ext i j
  rw [Matrix.mul_diagonal,Basis.toMatrix_apply]
  change (LinearMap.toMatrix b b f *ᵥ (b.repr (u j))) i = _
  rw [LinearMap.toMatrix_mulVec_repr,h,map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]

theorem specialized_matrix {V : Type u} [AddCommGroup V] [Module A V] [Algebra A E]
    (b : Basis W A V) (u : I → E ⊗[A] V) (f : Module.End A V) (l : I → E)
    (h : ∀ i, f.baseChange E (u i) = l i • u i) :
    (algebraMap A E).mapMatrix (LinearMap.toMatrixAlgEquiv b f) *
      (Algebra.TensorProduct.basis E b).toMatrix u =
    (Algebra.TensorProduct.basis E b).toMatrix u * diagonal l := by
  have hm := eigen_matrix (Algebra.TensorProduct.basis E b) u (f.baseChange E) l h
  rw [LinearMap.toMatrix_baseChange] at hm
  exact hm

end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

variable {A H I : Type u} [CommRing A] [CommGroup H] [Fintype I] [DecidableEq I]

namespace Graded
variable (C : Graded A H)

structure AtFibre (g : A →+* E) (χ : I → H →* Eˣ) (w : I → ℤ) where
  basis : letI := g.toAlgebra
          Basis I E (E ⊗[A] C.V)
  eigen : letI := g.toAlgebra
          ∀ z i, (C.ρ z).baseChange E (basis i) = (χ i z).val • basis i
  degree : letI := g.toAlgebra
           ∀ j i, (C.d j).baseChange E (basis i) = (if w i = j then (1:E) else 0) • basis i

def split (g : A →+* E) (χ : I → H →* Eˣ) (w : I → ℤ)
    (u : C.AtFibre g χ w) (b : Basis W A C.V) :
    Split (C.matrices b) g (RingHom.id E) χ w := by
  letI := g.toAlgebra
  let b₀ := Algebra.TensorProduct.basis E b
  exact
    { U := b₀.toMatrix u.basis
      L := u.basis.toMatrix b₀
      ul := Basis.toMatrix_mul_toMatrix_flip b₀ u.basis
      lu := Basis.toMatrix_mul_toMatrix_flip u.basis b₀
      eigen z := specialized_matrix b u.basis (C.ρ z) _ (u.eigen z)
      degrees j := specialized_matrix b u.basis (C.d j) _ (u.degree j) }
end Graded

end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

variable {A H I : Type u} [CommRing A] [CommGroup H] [Fintype I] [DecidableEq I]

structure Relative (s : ι → ZMod m) (N : Type u) [Field N] where
  C : Graded (Line N m) (symmetry s N)
  zero : C.AtFibre (atZero N m)
    (fun t : Characters (Slots s) m ↦ coordinate s N t.val) index

namespace Relative
variable (R : Relative s N)

def basis : Basis (ULift.{u} (Fin (finrank (Line N m) R.C.V))) (Line N m) R.C.V := by
  haveI := lineDomain N m
  haveI := free N m R.C.V
  exact (Module.finBasis (Line N m) R.C.V).reindex Equiv.ulift.symm

def coordinates : Family s N where
  W := ULift.{u} (Fin (finrank (Line N m) R.C.V))
  B := R.C.matrices R.basis
  fermat := R.C.split _ _ _ R.zero R.basis
  separate := R.C.separate R.basis

end Relative

end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace Transport
variable {V I : Type u} [AddCommGroup V] [Module K V] [Fintype I] [DecidableEq I]
    [Algebra K E] (b : Basis I K V)

def fromCoordinates (b : Basis I K V) (E : Type u) [Field E] [Algebra K E] :
    (I → E) ≃ₗ[E] E ⊗[K] V :=
  (Algebra.TensorProduct.basis E b).equivFun.symm

omit [DecidableEq I] in
theorem expansion (v : I → E) : fromCoordinates b E v = ∑ i, v i • (1 ⊗ₜ[K] b i) := by
  rw [fromCoordinates,Basis.equivFun_symm_apply]
  simp only [Algebra.TensorProduct.basis_apply]

theorem matrix (f : Module.End K V) (v : I → E) :
    fromCoordinates b E ((algebraMap K E).mapMatrix (LinearMap.toMatrix b b f) *ᵥ v) =
      ∑ i, v i • (1 ⊗ₜ[K] f (b i)) := by
  let u := Algebra.TensorProduct.basis E b
  have ht : (algebraMap K E).mapMatrix (LinearMap.toMatrix b b f) =
      LinearMap.toMatrix u u (f.baseChange E) := (LinearMap.toMatrix_baseChange E f b b).symm
  have ha : (algebraMap K E).mapMatrix (LinearMap.toMatrix b b f) *ᵥ v =
      u.equivFun ((f.baseChange E) (fromCoordinates b E v)) := by
    rw [ht]
    have h := LinearMap.toMatrix_mulVec_repr u u (f.baseChange E) (u.equivFun.symm v)
    rw [← Basis.equivFun_apply,LinearEquiv.apply_symm_apply,← Basis.equivFun_apply] at h
    exact h
  rw [ha]
  change u.equivFun.symm (u.equivFun _) = _
  rw [LinearEquiv.symm_apply_apply, expansion,map_sum]
  simp only [map_smul,LinearMap.baseChange_tmul]

end Transport
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace Transport
variable {V I : Type u} [AddCommGroup V] [Module K V] [Fintype I] [DecidableEq I]
    [Algebra K E] (b : Basis I K V)

def conjugate (M : Matrix W W E) (σ : E ≃+* E) : (W → E) →+ (W → E) where
  toFun v := M *ᵥ (σ ∘ v)
  map_zero' := by rw [show σ ∘ (0 : W → E) = 0 from funext (fun _ ↦ map_zero σ),mulVec_zero]
  map_add' x y := by
    rw [show σ ∘ (x+y) = σ ∘ x + σ ∘ y from funext (fun _ ↦ map_add σ _ _), mulVec_add]

omit [DecidableEq W] in
theorem conjugate_smul (M : Matrix W W E) (σ : E ≃+* E) (c : E) (v : W → E) :
    conjugate M σ (c • v) = σ c • conjugate M σ v := by
  change M *ᵥ (σ ∘ (c • v)) = σ c • M *ᵥ (σ ∘ v)
  rw [show σ ∘ (c • v) = σ c • (σ ∘ v) from funext (fun _ ↦ map_mul σ _ _),mulVec_smul]

omit [DecidableEq W] in
theorem natural (f : Module.End K V) (M : Matrix W W E) (L : E ⊗[K] V ≃ₗ[E] (W → E))
    (h : ∀ x : V, M *ᵥ L (1 ⊗ₜ[K] x) = L (1 ⊗ₜ[K] f x)) (v : I → E) :
    M *ᵥ L (fromCoordinates b E v) =
      L (fromCoordinates b E ((algebraMap K E).mapMatrix (LinearMap.toMatrix b b f) *ᵥ v)) := by
  rw [matrix,expansion,map_sum,map_sum]
  change M.mulVecLin (∑ i, L (v i • (1 ⊗ₜ[K] b i))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [map_smul,map_smul,map_smul]
  exact congrArg (v i • ·) (h (b i))

end Transport
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace Transport
variable {V I : Type u} [AddCommGroup V] [Module K V] [Fintype I] [DecidableEq I]
    [Algebra K E] (b : Basis I K V)

omit [DecidableEq W] in
theorem on_piece (f : Module.End K V) (M : Matrix W W E) (L : E ⊗[K] V ≃ₗ[E] (W → E))
    (σ : E ≃+* E) (c : E)
    (h : ∀ x : V, conjugate M σ (L (1 ⊗ₜ[K] f x)) = c • L (1 ⊗ₜ[K] f x)) (v : I → E) :
    conjugate M σ (L (fromCoordinates b E
        ((algebraMap K E).mapMatrix (LinearMap.toMatrix b b f) *ᵥ v))) =
      L (fromCoordinates b E ((c • (algebraMap K E).mapMatrix
        (LinearMap.toMatrix b b f)) *ᵥ (σ ∘ v))) := by
  rw [smul_mulVec_assoc,map_smul,map_smul,matrix,matrix,map_sum,map_sum,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [map_smul L,map_smul L,conjugate_smul,h,smul_comm]
  rfl

omit [DecidableEq I] in
theorem mulVec_sum_left (s : Finset ℤ) (a : ℤ → Matrix I I E) (v : I → E) :
    (∑ i ∈ s, a i) *ᵥ v = ∑ i ∈ s, a i *ᵥ v := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,zero_mulVec]
  | @insert j t hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj,add_mulVec,ih]

end Transport
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace Transport
variable {V I : Type u} [AddCommGroup V] [Module K V] [Fintype I] [DecidableEq I]
    [Algebra K E] (b : Basis I K V)

omit [DecidableEq W] in
theorem on_all (s : Finset ℤ) (f : ℤ → Module.End K V)
    (total : ∑ j ∈ s, (algebraMap K E).mapMatrix (LinearMap.toMatrix b b (f j)) = 1)
    (M : Matrix W W E) (L : E ⊗[K] V ≃ₗ[E] (W → E))
    (σ : E ≃+* E) (c : ℤ → E)
    (h : ∀ (j : ℤ) (x : V),
      conjugate M σ (L (1 ⊗ₜ[K] f j x)) = c j • L (1 ⊗ₜ[K] f j x)) (v : I → E) :
    M *ᵥ (σ ∘ L (fromCoordinates b E v)) =
      L (fromCoordinates b E ((∑ j ∈ s, c j • (algebraMap K E).mapMatrix
        (LinearMap.toMatrix b b (f j))) *ᵥ (σ ∘ v))) := by
  let P (j : ℤ) := (algebraMap K E).mapMatrix (LinearMap.toMatrix b b (f j))
  have he : v = (∑ j ∈ s, P j) *ᵥ v := (congrArg (· *ᵥ v) total).trans (one_mulVec v) |>.symm
  change conjugate M σ (L (fromCoordinates b E v)) = _
  conv_lhs => rw [he,mulVec_sum_left,map_sum,map_sum,map_sum]
  rw [mulVec_sum_left,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ on_piece b (f j) M L σ (c j) (h j) v)

end Transport
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace Relative
variable (Y : Relative s N) (ht : t ^ m ≠ 1) (τ : K →+* E)

def sectionBasis :
    letI := (atSection ρ ht).toAlgebra
    Basis Y.coordinates.W K (K ⊗[Line N m] Y.C.V) :=
  letI := (atSection ρ ht).toAlgebra
  Algebra.TensorProduct.basis K Y.basis

omit [DecidableEq ι] in
theorem at_operator (z : symmetry s N) :
    letI := (atSection ρ ht).toAlgebra
    LinearMap.toMatrix (Y.sectionBasis ρ ht) (Y.sectionBasis ρ ht)
        ((Y.C.ρ z).baseChange K) =
      Y.coordinates.operator ρ ht z := by
  letI := (atSection ρ ht).toAlgebra
  exact LinearMap.toMatrix_baseChange K (Y.C.ρ z) Y.basis Y.basis

omit [DecidableEq ι] in
theorem at_degree (j : ℤ) :
    letI := (atSection ρ ht).toAlgebra
    LinearMap.toMatrix (Y.sectionBasis ρ ht) (Y.sectionBasis ρ ht)
        ((Y.C.d j).baseChange K) =
      Y.coordinates.projector ρ ht j := by
  letI := (atSection ρ ht).toAlgebra
  exact LinearMap.toMatrix_baseChange K (Y.C.d j) Y.basis Y.basis

end Relative
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace Relative
variable (Y : Relative s N) (ht : t ^ m ≠ 1) (τ : K →+* E)

omit [DecidableEq ι] in
theorem total :
    letI := (atSection ρ ht).toAlgebra
    ∑ j ∈ Family.indices s, τ.mapMatrix
        (LinearMap.toMatrix (Y.sectionBasis ρ ht) (Y.sectionBasis ρ ht)
          ((Y.C.d j).baseChange K)) = 1 := by
  letI := (atSection ρ ht).toAlgebra
  have h := Y.coordinates.twist_trivial ρ ht τ
  unfold Family.twist Family.part at h
  simp only [one_smul] at h
  simpa only [Y.at_degree ρ ht] using h

end Relative
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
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

open PlaceRing

set_option maxHeartbeats 19000000

open Ground
open Hodge.TateFixed
variable (Y : Ground.Family (labels D e) N) {x : K} (ht : x ^ D.m ≠ 1)


open TateFixed.Inertial
variable (R : Cp.{u} p) (s : AlgebraicClosure K →+* TateFixed.A p)


open scoped TensorProduct
open Ground.Projective
variable (D₀ : Ground.Projective.Relative (labels D e) N)

/-- The Hodge--Tate comparison on the actual fibre of the graded module.
Equivariance is tested on each homogeneous piece over its field of definition. -/
def fibreHodge (T : IntegralStalk X δ p) (J : Path δ pr Q')
    (D₀ : Ground.Projective.Relative (labels D e) N) {x : K} (ht : x ^ D.m ≠ 1)
    (C : Cp.{u} p) (s : AlgebraicClosure K →+* TateFixed.A p) : Prop :=
  letI := (atSection (algebraMap N K) ht).toAlgebra
  letI := (valuesOnK C s).toAlgebra
  let V := K ⊗[Line N D.m] D₀.C.V
  ∃ U : (C.C ⊗[K] V) ≃ₗ[C.C] (X.W → C.C),
    (∀ (z : symmetry (labels D e) N) (v : V),
      (Int.castRingHom C.C).mapMatrix (X.a z.val) *ᵥ U (1 ⊗ₜ[K] v) =
        U (1 ⊗ₜ[K] (D₀.C.ρ z).baseChange K v)) ∧
    ∀ (a : stabilizer s) (j : ℤ) (v : V),
      let y := (D₀.C.d j).baseChange K v
      ((emb C).comp (algebraMap ℚ_[p] (TateFixed.A p))).mapMatrix
        (T.matrixAt (J.inside (atEmbedding s a))) *ᵥ
        (TateFixed.operation C a.val ∘ U (1 ⊗ₜ[K] y)) =
          Inertial.factor C a.val (-j) • U (1 ⊗ₜ[K] y)

end IntegralStalk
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

open PlaceRing

set_option maxHeartbeats 19000000

open Ground
open Hodge.TateFixed
variable (Y : Ground.Family (labels D e) N) {x : K} (ht : x ^ D.m ≠ 1)


open TateFixed.Inertial
variable (R : Cp.{u} p) (s : AlgebraicClosure K →+* TateFixed.A p)


open scoped TensorProduct
open Ground.Projective
variable (D₀ : Ground.Projective.Relative (labels D e) N)

omit [NumberField L] [NumberField H] [NumberField N] [Algebra L N] [Algebra L H] in
theorem fibreHodge.specialize (h : T.fibreHodge J D₀ ht R s) :
    Nonempty (T.GradedIsomorphism J D₀.coordinates ht R s) := by
  letI := (atSection (algebraMap N K) ht).toAlgebra
  letI := (valuesOnK R s).toAlgebra
  let b := D₀.sectionBasis (algebraMap N K) ht
  obtain ⟨U,hU,hg⟩ := h
  refine ⟨(Transport.fromCoordinates b R.C).trans U,?_,?_⟩
  · intro z v
    have hn := Transport.natural b ((D₀.C.ρ z).baseChange K)
      ((Int.castRingHom R.C).mapMatrix (X.a z.val)) U (hU z) v
    unfold b at hn
    rw [D₀.at_operator] at hn
    exact hn
  · intro a v
    let M := ((emb R).comp (algebraMap ℚ_[p] (TateFixed.A p))).mapMatrix
        (T.matrixAt (J.inside (atEmbedding s a)))
    have hh := Transport.on_all b (Ground.Family.indices (labels D e))
      (fun j ↦ (D₀.C.d j).baseChange K)
      (D₀.total (algebraMap N K) ht (valuesOnK R s))
      M U (TateFixed.operation R a.val) (fun j ↦ Inertial.factor R a.val (-j)) (hg a) v
    unfold b at hh
    simp only [Relative.at_degree] at hh
    exact hh

end IntegralStalk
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

open PlaceRing

set_option maxHeartbeats 19000000

open Ground
open Hodge.TateFixed
variable (Y : Ground.Family (labels D e) N) {x : K} (ht : x ^ D.m ≠ 1)


open TateFixed.Inertial
variable (R : Cp.{u} p) (s : AlgebraicClosure K →+* TateFixed.A p)


open scoped TensorProduct
open Ground.Projective
variable (D₀ : Ground.Projective.Relative (labels D e) N)

def smoothFibres (B : Rational.Models) (x : K) : Prop :=
  ∀ (v : atPrime K p) (a : O v.val), atField v.val x = into (O v.val) a → IsUnit (a^D.m-1) →
    ∀ (w : RootIdeal K) (hw : Above w v.val),
      let d := Rational.position (Rational.Completion.point v w hw)
      Rational.Completion.localBasis (B p) d
        (fun σ ↦ T.matrixAt (J.inside (Rational.Completion.localMap d σ)))

omit [NumberField L] [NumberField H] [NumberField N] [Algebra L N] [Algebra L H] [Algebra N K] in
theorem smoothFibres.restrict {B : Rational.Models} (h : Rational.Valid B)
    (hs : T.smoothFibres J B x) :
    T.overSmoothIntegers J (Rational.theory B h) x := by
  intro v a he hu w hw
  exact (Rational.Completion.transport_basis (B p) (h p)
    (Rational.position (Rational.Completion.point v w hw))
    (fun g ↦ T.matrixAt (J.inside g.val))).mp (hs v a he hu w hw)

end IntegralStalk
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


open TateFixed.Inertial
def bundlePeriods (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) (Y : Ground.Projective.Relative (labels D e) N) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
        rw [← map_pow]
        exact fun h ↦ ht ((algebraMap H K).injective (h.trans (map_one _).symm))
      (∀ s : AlgebraicClosure K →+* TateFixed.A p,
        T.fibreHodge J Y ht' (liftCompletion (standardCp p)) s) ∧
      T.smoothFibres J R₀.cris (algebraMap H K t) ∧
        ∀ {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
          {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m),
        T.fixedCrystal J R₀ H₀ h₀ P₀ κ hx Y.coordinates ht'


omit [NumberField N] in
theorem bundlePeriods.restrict {Y : Ground.Projective.Relative (labels D e) N}
    {T : IntegralStalk X (quadraticSign Q d) p}
    {hn : Nonreal N} {P : LinePaths pr D.m}
    (h : T.bundlePeriods R₀ H₀ h₀ P₀ hn P Y) :
    T.fixedPeriods R₀ H₀ h₀ P₀ hn P Y.coordinates := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hr hdeg hs t ht
  obtain ⟨hY,hF,hG⟩ := h w Q' hr hdeg hs t ht
  exact ⟨fun s ↦ fibreHodge.specialize _ _ _ _ _ _ (hY s),
    smoothFibres.restrict _ _ h₀ hF,hG⟩

end IntegralStalk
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
inductive OddBundle (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves (R : RootLoops (s₀.line L D.m).pr D.m) (O : Operators e hz) (hb : O.boundaryInvariants)
    (hp : O.LocalVariation)
    (hi : oneBasedCircuit Q d (s₀.line L D.m) R)
    (atTwo : ∃ F : OddCovariant (s₀.line L D.m) R O Q 2, F.full.fermatFibre.atFermat ∧
      let X := F.full.covers.levels
      ((hp.turn.comparison X).compared hr hn d).stalk.smoothSections hn (s₀.line L D.m).sections)
    (atSplit : ∃ (D₀ : Integral.Diagonal.Ground.Projective.Relative (labels D e) N) (b : ℕ), ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ F : OddCovariant (s₀.line L D.m) R O Q ℓ, F.full.fermatFibre.atFermat ∧
          let T := F.full.covers.levels
          ((hp.turn.comparison T).compared hr hn d).stalk.smoothSections hn (s₀.line L D.m).sections ∧
          ((hp.turn.comparison T).compared hr hn d).stalk.bundlePeriods R₀ H₀ h₀ P₀ hn (s₀.line L D.m).sections D₀)

theorem OddBundle.restrict (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddBundle R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e →
      OddCovariantData R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e := by
  rintro ⟨R,O,hb,hp,hi,h₂,D₀,b,hb'⟩
  refine .sheaves R O hb hp hi h₂ ⟨D₀.coordinates,b,?_⟩
  intro ℓ _ hl h₁ h₂'
  obtain ⟨F,hf,hs,hg⟩ := hb' ℓ hl h₁ h₂'
  exact ⟨F,hf,hs,IntegralStalk.bundlePeriods.restrict _ _ _ _ hg⟩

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

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
def WithRelativeBundle (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) 
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ s₀ : AllPoints.{u},
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddBundle F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) s₀ Q hr hn d hz e



theorem WithRelativeBundle.specialize {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : WithRelativeBundle T H) : OddSheaves T H := by
  intro H₀ h₀ m hs i c d₀ s₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddBundle.restrict _ _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ s₀ Q hr hn d D ζ hz e)

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Theorems.{u})
    (Λ : Published.correspondenceAt d.fields) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.fields Λ W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.fields Λ W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.fields Λ W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ (Tilt.full P hs hf (Tilt.Division.recover hx)).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.PeriodComparisons (Tilt.full P hs hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.fields Λ W).core.transferForGivenSymbols)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment (Published.withFiniteData d.fields Λ W).core.packets.spectrum ∧
      LocalWD.Polar.ReferenceWithLocalWeights (Tilt.base P.F).rings.periods (Published.withFiniteData d.fields Λ W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.WithRelativeBundle (Tilt.full P hs hf (Tilt.Division.recover hx)) hP.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.fields Λ W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenOverCompletions.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_projective_hodge_modules : Boston.Inertial.{u,u} :=
  torsion_from_local_period_dimensions d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e M

theorem away_from_projective_hodge_modules : Boston.FiniteImage.{u,u} :=
  away_from_local_period_dimensions d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e M

theorem statements_from_projective_hodge_modules : Boston.FullResults.{u} :=
  statements_from_local_period_dimensions d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e M

theorem witt_from_projective_hodge_modules : Deformation.FullWittCorollary.{u} :=
  witt_from_local_period_dimensions d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e M

end BUFM.PositiveBG

end


end
