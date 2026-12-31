import CoreBatch10800
import Packed743.B0084
import CoreBatch10447
import Packed743.B0038
import Extended755.E116
import CoreBatch10751
import CoreBatch10750


-- Extended755.E101
section



/-! # The coefficient place comparison with a single lift -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}


open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000

/-- In the CM case the local period comparison is required for one
chosen arithmetic lift at each prime of the algebraic closure. -/
structure AttachmentsAtOneLift (Φ : Rational.PeriodRings) (W : Spectra.{u}) (P₁ : DirectArtin.Family.{u})
    : Prop where
  real : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (π : (W.systems N (Fintype.card ι)).Rep),
    RealBase N → π = (W.systems N _).dual π →
    ∀ a : Highest.Weight N (Fintype.card ι), Highest.OfWeight (W.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      ∃ t : GK N →* GL ι (Closure V.D), AtReference P₁.weilSystem W π c t ∧
        Hodge.TensorLabel.weights (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t
          (Highest.numbers a) ∧
        (a = 0 → OrdinaryComparison W P₁ π c t)
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (W.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι)),
    ∀ _ : CM Q, Infinity.AlgebraicPair W P₁.weilSystem π → Highest.OfWeight (W.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      ∃ t : GK N →* GL ι (Closure V.D), AtReference P₁.weilSystem W π c t ∧
        Hodge.TensorLabel.weights (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t (Highest.numbers a) ∧
        OnePeriodLift Φ P₁.weilSystem W π c t

theorem AttachmentsAtOneLift.all (h : AttachmentsAtOneLift Φ W P₁)
    (hΦ : Rational.StableLaws Φ) : GaloisAttachments Φ W P₁ where
  real := h.real
  cm := by
    intro L N ι _ _ _ _ _ _ _ Q π a hQ hp hw p _ V _ c
    obtain ⟨t,ht,hh,hc⟩ := h.cm (ι:=ι) Q π a hQ hp hw V c
    exact ⟨t,ht,hh,hc.all (hΦ.ops p)⟩

theorem GaloisAttachments.one (h : GaloisAttachments Φ W P₁) :
    AttachmentsAtOneLift Φ W P₁ where
  real := h.real
  cm := by
    intro L N ι _ _ _ _ _ _ _ Q π a hQ hp hw p _ V _ c
    obtain ⟨t,ht,hh,hc⟩ := h.cm (ι:=ι) Q π a hQ hp hw V c
    exact ⟨t,ht,hh,hc.one⟩

end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Extended755.E117
section




/-! # The global coefficient representation over one finite extension of the rational field. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}


open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil


open Rational.Logarithm.Change.AttachedParameter
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000


open WD.SingleLift.OpenMonodromy.LocalFormula
theorem tower_for_entries {X F : Type u} [Field X] [Field F] [Algebra ℚ_[p] X]
    [Algebra X F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] X]
    (h : algebraMap ℚ_[p] F = (algebraMap X F).comp (algebraMap ℚ_[p] X))
    (M : IntermediateField X F) [FiniteDimensional X M] :
    ∃ E : IntermediateField ℚ_[p] F, FiniteDimensional ℚ_[p] E ∧ ∀ x ∈ M, x ∈ E := by
  haveI : IsScalarTower ℚ_[p] X F :=
    IsScalarTower.of_algebraMap_eq (R:=ℚ_[p]) (S:=X) (A:=F) fun x ↦ DFunLike.congr_fun h x
  exact ⟨M.restrictScalars ℚ_[p],FiniteDimensional.trans ℚ_[p] X M,fun _ hx ↦ hx⟩

/-- All entries over the entire number field fit into a single finite
extension of the rational coefficient field. The topology is the one
from the coefficient comparison. -/
theorem AtReference.global_field (ht : AtReference R W π c t) :
    letI := fieldStructure V
    ∃ E : IntermediateField ℚ_[p] (Closure V.D), FiniteDimensional ℚ_[p] E ∧
      ∀ g i j, indexed t g i j ∈ E := by
  letI := fieldStructure V
  let κ := (Coefficient.canonical p V.D).exists.choose
  letI := (rationalScalar κ).toAlgebra
  haveI := finite_extension κ
  have hκ : algebraMap ℚ_[p] (Closure V.D) =
      (algebraMap (FractionRing V.D) (Closure V.D)).comp (rationalScalar κ) := by
    apply IsFractionRing.ringHom_ext (A:=ℤ_[p])
    intro x
    change OrdinaryGrading.coeff (Rational.onCoefficients κ)
        (algebraMap ℤ_[p] ℚ_[p] x) =
      Coefficient.base V (rationalScalar κ (algebraMap ℤ_[p] ℚ_[p] x))
    rw [show rationalScalar κ (algebraMap ℤ_[p] ℚ_[p] x) =
      algebraMap V.D (FractionRing V.D) (κ x) from
        IsFractionRing.lift_algebraMap
          (g:=(algebraMap V.D (FractionRing V.D)).comp κ)
          ((IsFractionRing.injective V.D (FractionRing V.D)).comp (Coefficient.injective κ)) x]
    exact IsFractionRing.lift_algebraMap (Coefficient.injective (Rational.onCoefficients κ)) x
  obtain ⟨M,hM,hm⟩ := Hodge.TensorLabel.fraction_field (γ:=c) (t:=t) ht.continuous
  obtain ⟨E,hE,hME⟩ := tower_for_entries (X:=FractionRing V.D) (F:=Closure V.D) hκ M
  exact ⟨E,hE,fun g i j ↦ hME _ (hm g ((Fintype.equivFin ι).symm i)
    ((Fintype.equivFin ι).symm j))⟩

end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}


open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil


open Rational.Logarithm.Change.AttachedParameter
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000


open WD.SingleLift.OpenMonodromy.LocalFormula

theorem over_chosen_coefficients {H F : Type u} [Group H] [Field F] [Algebra ℚ_[p] F]
    {n : ℕ} (q : H →* Matrix (Fin n) (Fin n) F)
    (E : IntermediateField ℚ_[p] F) (hm : ∀ g i j, q g i j ∈ E) :
    ∃ r : H →* Matrix (Fin n) (Fin n) E, E.val.toRingHom.mapMatrix.toMonoidHom.comp r = q := by
  let m : H → Matrix (Fin n) (Fin n) E := fun g ↦ Matrix.of (fun i j ↦ ⟨q g i j,hm g i j⟩)
  let f : Matrix (Fin n) (Fin n) E →+* Matrix (Fin n) (Fin n) F := E.val.toRingHom.mapMatrix
  have h (g) : f (m g) = q g := rfl
  have hf : Function.Injective f := by
    intro A B hAB
    apply Matrix.ext
    intro i j
    exact Subtype.ext (congrArg (fun C : Matrix (Fin n) (Fin n) F ↦ C i j) hAB)
  have hmul (a b) : m (a*b) = m a * m b := hf (by rw [h,map_mul q,map_mul f,h,h])
  let r : H →* Matrix (Fin n) (Fin n) E :=
    { toFun := m
      map_one' := hf (by rw [h,map_one,map_one])
      map_mul' := hmul }
  exact ⟨r, DFunLike.ext _ _ h⟩

end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Extended755.E102
section




/-! # Recovery of the attachments from scalar compatibility -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open SinglePlace SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open Crystalline Rational.Logarithm Rational.OverUnramified
open Rational.Logarithm.Change LocalModel.ScalarPeriods.FieldData
open BaseChange.Satake.Cuspidal
universe u
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 770000
variable {F : Shared.Family.{u}}

/-- The change of lift needs the scalar action and the Frobenius identities.
No local-global comparison is involved in their compatibility. -/
theorem period_laws_of_residues (h : F.base.FrobeniusLaws)
    (r : Shared.ResidueTests F) (hs : senRational) :
    Rational.StableLaws F.base.rings.periods := by
  have L : F.base.Laws := by
    refine ⟨?_,?_,?_,h.witt,h.frobenius,h.galois⟩
    · intro p _
      exact ((F.order p).asPeriods hs (r.ax p)).crystalline_domain
    · intro p _
      exact ⟨((F.order p).asPeriods hs (r.ax p)).tate_scalar
        ((F.order p).asValuation hs (r.ax p)) _ (r.period p), h.t p,h.commute p⟩
    · intro p _ x hx
      exact ((F.order p).asPeriods hs (r.ax p)).fixed_semistable x hx
  exact L.base.all

theorem attachments_of_residues {W : LocalWD.Polar.Spectra.{u}}
    {Q : PlaceRing.DirectArtin.Family.{u}} (h : F.base.FrobeniusLaws)
    (r : Shared.ResidueTests F) (hs : senRational)
    (A : LocalWD.Polar.AttachmentsAtOneLift F.base.rings.periods W Q) :
    LocalWD.Polar.GaloisAttachments F.base.rings.periods W Q :=
  A.all (period_laws_of_residues h r hs)

end BUFM.PositiveBG

end
end


-- Extended755.E118
section



/-! # One choice of a prolongation and a lift at each coefficient place. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}


open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil


open Rational.Logarithm.Change.AttachedParameter
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000


open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule
/-- One prolongation and one lift for each place dividing the coefficient prime.
The coefficient field of the comparison may be enlarged. No representation
of the global group over the comparison field is prescribed here. -/
def ReferencePeriods (Φ : Rational.PeriodRings) (R : LocalWeil.Reciprocity P)
    (W : Spectra.{u}) (π : (W.systems K (Fintype.card ι)).Rep)
    (c : Coefficient.Comparison V.D) (t : GK K →* GL ι (Closure V.D)) : Prop :=
  letI := fieldStructure V
  ∀ (v : Place K) (e₀ : Primes.below v = p) (E : IntermediateField ℚ_[p] (Closure V.D)),
    FiniteDimensional ℚ_[p] E →
    (∀ (g : decomp (reference v).w) i j, indexed t g.val i j ∈ E) →
    ∃ (a : GK K) (ha : IsFrobenius (reference v).w v a),
      let y := replaceLift (reference v) ha
      ∃ L : PeriodModule (Φ.log p) y e₀ ((indexed t).comp (decomp y.w).subtype),
        E ≤ L.E ∧ L.periodTraces (complexAction R c.j ((W.systems K _).finitePart π) y)

theorem ReferencePeriods.all (h : ReferencePeriods Φ R W π c t)
    (ht : AtReference R W π c t) (hΦ : (Φ.log p).Compatible) :
    PeriodTraceTest Φ R W π c t := by
  letI := fieldStructure V
  obtain ⟨E,hE,hEt⟩ := ht.global_field
  intro z e₀
  obtain ⟨a,ha,L,hEL,hL⟩ := h z.v e₀ E hE (fun g i j ↦ hEt g.val i j)
  obtain ⟨r,hr⟩ := over_chosen_coefficients (indexed t) L.E
    (fun g i j ↦ hEL (hEt g i j))
  let y := replaceLift (reference z.v) ha
  have hz : IsFrobenius y.w y.v (pulled z).φ := (pulled z).frob
  refine traces_over_prolongation (z:=z) (q:=indexed t) (e₀:=e₀)
    (L.replace hz) r R c.j ((W.systems K _).finitePart π) hr hΦ ?_
  intro i j hj hjn A hA
  obtain ⟨k,hk⟩ := translate_power (z:=y) hz i j
  have htest := (L.implements_replace hΦ hz hk A).mp hA
  exact (hL k j hj hjn A htest).trans (congrArg Matrix.trace
    (complex_translate R c.j ((W.systems K _).finitePart π) hz hk)).symm

end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Extended755.E119
section



/-! # A single local comparison per place in the two attachment theorems. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}


open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil


open Rational.Logarithm.Change.AttachedParameter
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000


open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule
/-- The rational comparisons in the CM case need only be constructed at the reference prolongations. -/
structure AttachmentsWithReferencePeriods (Φ : Rational.PeriodRings) (W : Spectra.{u}) (P₁ : DirectArtin.Family.{u})
    : Prop where
  real : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (π : (W.systems N (Fintype.card ι)).Rep),
    RealBase N → π = (W.systems N _).dual π →
    ∀ a : Highest.Weight N (Fintype.card ι), Highest.OfWeight (W.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      ∃ t : GK N →* GL ι (Closure V.D), AtReference P₁.weilSystem W π c t ∧
        Hodge.TensorLabel.weights (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t
          (Highest.numbers a) ∧
        (a = 0 → OrdinaryComparison W P₁ π c t)
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (W.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι)),
    ∀ _ : CM Q, Infinity.AlgebraicPair W P₁.weilSystem π → Highest.OfWeight (W.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      ∃ t : GK N →* GL ι (Closure V.D), AtReference P₁.weilSystem W π c t ∧
        Hodge.TensorLabel.weights (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t (Highest.numbers a) ∧
        ReferencePeriods Φ P₁.weilSystem W π c t

theorem AttachmentsWithReferencePeriods.all (h : AttachmentsWithReferencePeriods Φ W P₁)
    (hΦ : Rational.StableLaws Φ) : GaloisAttachments Φ W P₁ where
  real := h.real
  cm := by
    intro L N ι _ _ _ _ _ _ _ Q π a hQ hp hw p _ V _ c
    obtain ⟨t,ht,hh,hc⟩ := h.cm (ι:=ι) Q π a hQ hp hw V c
    exact ⟨t,ht,hh,hc.all ht (hΦ.ops p)⟩


end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Extended755.E309
section



/-! # One Galois representation before the separate comparison tests -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}


open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil


open Rational.Logarithm.Change.AttachedParameter
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000


open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule
open PlaceRing.DirectArtin

/-- The representation is fixed before the comparison witnesses are chosen.
Its local parameters, its ordinary comparison and its period test may
be stated using separately normalized maps. -/
structure ReferenceAttachmentsWithSeparateMaps (Φ : Rational.PeriodRings) (W : Spectra.{u})
    : Prop where
  real : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (π : (W.systems N (Fintype.card ι)).Rep),
    RealBase N → π = (W.systems N _).dual π →
    ∀ a : Highest.Weight N (Fintype.card ι), Highest.OfWeight (W.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      ∃ t : GK N →* GL ι (Closure V.D),
        (WithSeparateMaps fun Q' ↦ AtReference Q'.family.weilSystem W π c t) ∧
        Hodge.TensorLabel.weights (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t
          (Highest.numbers a) ∧
        (a = 0 → WithSeparateMaps fun Q' ↦ OrdinaryComparison W Q'.family π c t)
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (W.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι)),
    ∀ _ : CM Q, (WithSeparateMaps fun Q' ↦ Infinity.AlgebraicPair W Q'.family.weilSystem π) →
       Highest.OfWeight (W.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      ∃ t : GK N →* GL ι (Closure V.D),
        (WithSeparateMaps fun Q' ↦ AtReference Q'.family.weilSystem W π c t) ∧
        Hodge.TensorLabel.weights (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t (Highest.numbers a) ∧
        WithSeparateMaps fun Q' ↦ ReferencePeriods Φ Q'.family.weilSystem W π c t
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}


open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil


open Rational.Logarithm.Change.AttachedParameter
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000


open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule
open PlaceRing.DirectArtin

theorem ReferenceAttachmentsWithSeparateMaps.fixed {Q' : LocalSymbols.{u}} (N : Q'.FiniteNorm)
    (D : ReferenceAttachmentsWithSeparateMaps Φ W) : AttachmentsWithReferencePeriods Φ W Q'.family where
  real := by
    intro K i _ _ _ _ π hr hπ a ha p _ V _ c
    obtain ⟨t,h1,h2,h3⟩ := D.real (ι:=i) π hr hπ a ha V c
    refine ⟨t,?_,h2,fun e ↦ ?_⟩
    · simpa only [WithSeparateMaps.iff N] using h1
    · simpa only [WithSeparateMaps.iff N] using h3 e
  cm := by
    intro L K i _ _ _ _ _ _ _ Q π a h hπ ha p _ V _ c
    obtain ⟨t,h1,h2,h3⟩ := D.cm (ι:=i) Q π a h
      (by simpa only [WithSeparateMaps.iff N] using hπ) ha V c
    refine ⟨t,?_,h2,?_⟩
    · simpa only [WithSeparateMaps.iff N] using h1
    · simpa only [WithSeparateMaps.iff N] using h3
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}


open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil


open Rational.Logarithm.Change.AttachedParameter
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000


open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule
open PlaceRing.DirectArtin

theorem ReferenceAttachmentsWithSeparateMaps.iff {Q' : LocalSymbols.{u}} (N : Q'.FiniteNorm) :
    ReferenceAttachmentsWithSeparateMaps Φ W ↔ AttachmentsWithReferencePeriods Φ W Q'.family := by
  have hN := LocalSymbols.singleField_iff.mpr N
  refine ⟨ReferenceAttachmentsWithSeparateMaps.fixed N,fun D ↦ ⟨?_,?_⟩⟩
  · intro K i _ _ _ _ π hr hπ a ha p _ V _ c
    obtain ⟨t,h1,h2,h3⟩ := D.real (ι:=i) π hr hπ a ha V c
    exact ⟨t,⟨Q',hN,h1⟩,h2,fun e ↦ ⟨Q',hN,h3 e⟩⟩
  · intro L K i _ _ _ _ _ _ _ Q π a h hπ ha p _ V _ c
    simp only [WithSeparateMaps.iff N] at hπ
    obtain ⟨t,h1,h2,h3⟩ := D.cm (ι:=i) Q π a h hπ ha V c
    exact ⟨t,⟨Q',hN,h1⟩,h2,⟨Q',hN,h3⟩⟩
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Extended755.E297
section



/-! # Local normalization after the choice of the Lubin–Tate comparison -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Module IsLocalRing Reduction PositiveBG
universe u
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 700000
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open Crystalline Rational.AtLabel Rational.Logarithm Rational.OverUnramified Rational.RationalLT
open Rational.Logarithm.Change LocalModel.ScalarPeriods.FieldData Rational.Logarithm.LocalCrystal
open LocalIndices.Roster.CMFactors
namespace LocalIndices.Roster.CMFactors
namespace SplitComparison
namespace AtPrime
variable {p : ℕ} [Fact p.Prime]


/-- The Lubin–Tate period is allowed to use a symbol chosen after
the field, its comparison and the prime element have been specified. -/
def separatePeriod (Φ : Rational.PeriodRings)
    (P : LocalModel.ScalarPeriods.{u} (Φ.log p)) (W : P.ValuationData) : Prop :=
  ∀ (V : Curves.Valuation.{u} p) [CharZero V.D]
    [TopologicalSpace V.D] [CompactSpace V.D] [T2Space V.D] [IsTopologicalRing V.D]
    (κ : ℤ_[p] →+* V.D),
    letI := (rationalScalar κ).toAlgebra
    ∀ [FiniteDimensional ℚ_[p] (FractionRing V.D)]
    (i : FractionRing V.D →ₐ[ℚ_[p]] Hodge.TateFixed.A p)
    (j : Coefficient.Closure V.D ≃+* Hodge.TateFixed.A p)
    (d : LocalGroup V.D →* Hodge.TateFixed.G p),
    (∀ x, j (algebraMap (FractionRing V.D) (Coefficient.Closure V.D) x) = i x) →
    (∀ g x, d g (j x) = j (g x)) →
    ∀ (a : V.D) (ha : Irreducible a),
      WithLocalMap V.D fun C ↦ ∀ (X : LocalUnit V.D C a ha),
      let f := Nat.log p (Nat.card (ResidueField V.D))
      StructuralFactor.overUnramified W i d X.dual (parameterUnit a ha) f

theorem separatePeriod.fixed {Φ : Rational.PeriodRings}
    {P : LocalModel.ScalarPeriods.{u} (Φ.log p)} {W : P.ValuationData}
    (h : separatePeriod Φ P W) {Q : LocalSymbols.{u}} (N : Q.FiniteNorm) :
    relativePeriod Φ Q P W := by
  intro V _ _ _ _ _ κ
  letI := (rationalScalar κ).toAlgebra
  intro _ i j d hi hd a ha
  exact (h V κ i j d hi hd a ha).atSystem N
end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Module IsLocalRing Reduction PositiveBG
universe u
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 700000
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open Crystalline Rational.AtLabel Rational.Logarithm Rational.OverUnramified Rational.RationalLT
open Rational.Logarithm.Change LocalModel.ScalarPeriods.FieldData Rational.Logarithm.LocalCrystal
open LocalIndices.Roster.CMFactors
namespace LocalIndices.Roster.CMFactors
namespace SplitComparison
namespace AtPrime
variable {p : ℕ} [Fact p.Prime]


def TestsWithSeparateSymbols (F : Shared.Family.{u}) : Prop :=
  Shared.injections F ∧ Shared.ResidueTests F ∧
  ∀ (p : ℕ) [Fact p.Prime] (hs : senRational) (hf : completedFixed p),
    let Y := (F.order p).asPeriods hs hf
    let V₀ := (F.order p).asValuation hs hf
    (∀ {V : Curves.Valuation.{u} p} [CharZero V.D] (γ : Coefficient.Comparison V.D),
      solutionTestAt F.base.rings.periods Y V₀ γ) ∧ separatePeriod F.base.rings.periods Y V₀

theorem TestsWithSeparateSymbols.fixed {Q : LocalSymbols.{u}} {F : Shared.Family.{u}}
    (h : TestsWithSeparateSymbols F) (N : Q.FiniteNorm) :
    TestsWithColmezFontaineMonodromy Q F := by
  refine ⟨h.1,h.2.1,?_⟩
  intro p _ hs hf
  have t := h.2.2 p hs hf
  exact ⟨t.1,t.2.fixed N⟩
end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end
end


-- Extended755.E305
section



/-! # Equivalence of the period and lifting statements for any normalized system -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 270000

namespace FixedResidue
open Primes NormSymbol PositiveBG.PlaceRing.DirectArtin
attribute [local instance] local_top

namespace UnitType

theorem Theorem.separate {p : ℕ} [Fact p.Prime] {P : LocalSymbols.{u}} (N : P.FiniteNorm)
    (h : Theorem P p) : Separate.{u} p := by
  intro A ι _ _ _ _ _ _ _ _ _ _ ℓ _ V _ _ _ _ _ a q hp hℓ hne ha hq hm hr χ hc hd
  exact ⟨P.localMap V.D,N.prime_test,h hp hℓ hne ha hq hm hr χ hc hd⟩
end UnitType
end FixedResidue
end BUFM.TameGeometry.MatrixTheorem

end

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Module IsLocalRing Reduction PositiveBG
universe u
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 700000
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open Crystalline Rational.AtLabel Rational.Logarithm Rational.OverUnramified Rational.RationalLT
open Rational.Logarithm.Change LocalModel.ScalarPeriods.FieldData Rational.Logarithm.LocalCrystal
open LocalIndices.Roster.CMFactors
namespace LocalIndices.Roster.CMFactors
namespace SplitComparison
namespace AtPrime
variable {p : ℕ} [Fact p.Prime]


theorem relativePeriod.separate {Φ : Rational.PeriodRings} {Q : LocalSymbols.{u}}
    {P : LocalModel.ScalarPeriods.{u} (Φ.log p)} {W : P.ValuationData}
    (N : Q.FiniteNorm) (h : relativePeriod Φ Q P W) : separatePeriod Φ P W := by
  intro V _ _ _ _ _ κ
  letI := (rationalScalar κ).toAlgebra
  intro _ i j d hi hd a ha
  exact ⟨Q.localMap V.D,N.prime_test,h V κ i j d hi hd a ha⟩

theorem TestsWithSeparateSymbols.iff {Q : LocalSymbols.{u}} {F : Shared.Family.{u}}
    (N : Q.FiniteNorm) : TestsWithSeparateSymbols F ↔ TestsWithColmezFontaineMonodromy Q F := by
  refine ⟨fun h ↦ h.fixed N,?_⟩
  intro h
  refine ⟨h.1,h.2.1,?_⟩
  intro p _ hs hf
  have t := h.2.2 p hs hf
  exact ⟨t.1,relativePeriod.separate N t.2⟩
end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end
end
