import CoreBatch10741
import Packed743.B0060
import CoreBatch00269
import CoreBatch10745
import Packed743.B0059
import CoreBatch10757


-- Extended755.E098
section



/-! # The geometric iterate on the original comparison module -/
set_option autoImplicit false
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

open IntermediateField
open Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open scoped TensorProduct
open Periods.Weil.Splitting.Spectral.CharacterPeriods


namespace Logarithm
open Polynomial
variable {B : Model p} (D : Logarithm B) {F : Type u} [Field F]

open Filter Topology BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Constants
open scoped Polynomial

open BUFM.Periods.Weil
namespace Change
open OverUnramified

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {z : Frobenius K} {e₀ : Primes.below z.v = p}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁} {g : LocalWeil.group z}

variable {D} {n : ℕ} {s : decomp z.w →* Matrix (Fin n) (Fin n) F}


open BUFM.Periods.LocalComparison.Descent
set_option maxHeartbeats 6750000


open BUFM.Jacquet RationalDescent RationalDescent.CoordinateComparison
open Periods.Weil.Splitting.Spectral.Unprojected ComparisonMaps
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed


open ModuleComparison BUFM.Isobaric
open scoped TensorProduct
namespace AttachedParameter
variable [Algebra ℚ_[p] F] {ρ : LocalWeil.group z →* Matrix (Fin n) (Fin n) F}
namespace PeriodModule
variable {L : PeriodModule D z e₀ s}
open Periods.Weil.RationalDescent.CompareActions
open LocalWeil
variable (L : PeriodModule D z e₀ s)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {a : GK K}

/-- The field of definition, the unramified constants, the vector space,
the descent action and the comparison are all unchanged. -/
def replace (ha : IsFrobenius z.w z.v a) :
    PeriodModule D (replaceLift z ha) e₀ s where
  E := L.E
  K₀ := L.K₀
  j := L.j
  V := L.V
  t := L.t
  realizes := L.realizes
  e := L.e
  act := L.act
  move := L.move
  φ := L.φ
  coefficients := L.coefficients
  openKernel := L.openKernel
  galois := L.galois
  frob := L.frob

theorem geo_power (h : D.Compatible) (j : ℕ) (x : L.V) :
    L.geo^[j] x = L.move (geometric z ^ j) (L.φ^[degree z p * j] x) := by
  induction j with
  | zero => simp only [pow_zero,Nat.mul_zero,Function.iterate_zero, id_eq, L.move_one h]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,geo,Function.comp_apply,
      ← L.move_power h _ _,← L.move_mul h,pow_succ',Nat.mul_succ,
      Nat.add_comm,Function.iterate_add_apply]

end PeriodModule
end AttachedParameter
end Change
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Extended755.E099
section


/-! # The operator on the same vector space after changing the lift -/
set_option autoImplicit false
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

open IntermediateField
open Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open scoped TensorProduct
open Periods.Weil.Splitting.Spectral.CharacterPeriods


namespace Logarithm
open Polynomial
variable {B : Model p} (D : Logarithm B) {F : Type u} [Field F]

open Filter Topology BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Constants
open scoped Polynomial

open BUFM.Periods.Weil
namespace Change
open OverUnramified

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {z : Frobenius K} {e₀ : Primes.below z.v = p}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁} {g : LocalWeil.group z}

variable {D} {n : ℕ} {s : decomp z.w →* Matrix (Fin n) (Fin n) F}


open BUFM.Periods.LocalComparison.Descent
set_option maxHeartbeats 6750000


open BUFM.Jacquet RationalDescent RationalDescent.CoordinateComparison
open Periods.Weil.Splitting.Spectral.Unprojected ComparisonMaps
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed


open ModuleComparison BUFM.Isobaric
open scoped TensorProduct
namespace AttachedParameter
variable [Algebra ℚ_[p] F] {ρ : LocalWeil.group z →* Matrix (Fin n) (Fin n) F}
namespace PeriodModule
variable {L : PeriodModule D z e₀ s}
open Periods.Weil.RationalDescent.CompareActions
open LocalWeil
variable (L : PeriodModule D z e₀ s)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {a : GK K}

theorem geometric_translate (ha : IsFrobenius z.w z.v a)
    {i k : Primes.inertia z.w} {j : ℕ}
    (e : LocalWeil.incl z i * geometricLift z ha ^ j =
      LocalWeil.incl z k * (LocalWeil.frob z)⁻¹ ^ j) :
    AtCoefficient.incl z.w i * (show decomp z.w from geometric (replaceLift z ha)) ^ j =
      AtCoefficient.incl z.w k * geometric z ^ j := by
  let q := Subgroup.inclusion (LocalWeil.inside z)
  have b := congrArg q e
  rw [map_mul,map_mul,map_pow,map_pow] at b
  exact b

theorem implements_replace (h : D.Compatible) (ha : IsFrobenius z.w z.v a)
    {i k : Primes.inertia z.w} {j : ℕ}
    (e : LocalWeil.incl z i * geometricLift z ha ^ j =
      LocalWeil.incl z k * (LocalWeil.frob z)⁻¹ ^ j) (A : End F L.Part) :
    (L.replace ha).implements i j A ↔ L.implements k j A := by
  have hh := geometric_translate ha e
  unfold implements
  apply forall_congr'
  intro x
  rw [(L.replace ha).geo_power h,L.geo_power h,← (L.replace ha).move_mul h,
    ← L.move_mul h]
  change A (Component.read F L.act x) = Component.read F L.act
    (L.move (AtCoefficient.incl z.w i * (show decomp z.w from geometric (replaceLift z ha)) ^ j)
      (L.φ^[degree z p * j] x)) ↔ _
  rw [hh]

end PeriodModule
end AttachedParameter
end Change
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Extended755.E100
section





/-! # Independence of the chosen arithmetic lift in the two trace formulas -/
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

variable {n : ℕ} {F : Type u} [Field F] {a : GK K} {z : Frobenius K}

theorem complex_translate (R : LocalWeil.Reciprocity P) (b : ℂ ≃+* F) (Y : LocalWD.Family K n)
    (ha : IsFrobenius z.w z.v a) {i k : inertia z.w} {j : ℕ}
    (e : LocalWeil.incl z i * geometricLift z ha ^ j =
      LocalWeil.incl z k * (frob z)⁻¹ ^ j) :
    complexAction R b Y (replaceLift z ha)
      (LocalWeil.incl (replaceLift z ha) i * (frob (replaceLift z ha))⁻¹ ^ j) =
    complexAction R b Y z (LocalWeil.incl z k * (frob z)⁻¹ ^ j) := by
  rw [← e]
  unfold complexAction
  simp only [MonoidHom.comp_apply,map_mul,map_pow,Y.inertia_replace R ha,Y.geometric_replace R ha]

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

/-- One arithmetic lift at each prolongation over the coefficient prime.
The choice may depend on the representation and its place. -/
def OnePeriodLift (Φ : Rational.PeriodRings) (R : LocalWeil.Reciprocity P)
    (W : Spectra.{u}) (π : (W.systems K (Fintype.card ι)).Rep)
    (c : Coefficient.Comparison V.D) (t : GK K →* GL ι (Closure V.D)) : Prop :=
  letI := fieldStructure V
  ∀ (v : Place K) (w : RootIdeal K), Above w v → ∀ e₀ : Primes.below v = p,
    ∃ (a : GK K) (ha : IsFrobenius w v a),
      let y : Frobenius K := ⟨v,w,a,ha⟩
      ∃ (L : PeriodModule (Φ.log p) y e₀ ((indexed t).comp (decomp w).subtype)),
        L.periodTraces (complexAction R c.j ((W.systems K _).finitePart π) y)

theorem PeriodTraceTest.one (h : PeriodTraceTest Φ R W π c t) :
    OnePeriodLift Φ R W π c t :=
  by
    intro v w hw e₀
    obtain ⟨a,ha⟩ := IntegralLevels.frobenius v w hw
    exact ⟨a,ha,h ⟨v,w,a,ha⟩ e₀⟩

theorem OnePeriodLift.all (h : OnePeriodLift Φ R W π c t)
    (hΦ : (Φ.log p).Compatible) : PeriodTraceTest Φ R W π c t := by
  letI := fieldStructure V
  intro z e₀
  obtain ⟨a,ha,L,ht⟩ := h z.v z.w z.frob.1 e₀
  let y := replaceLift z ha
  have hz : IsFrobenius y.w y.v z.φ := z.frob
  refine ⟨L.replace hz,?_⟩
  intro i j hj hjn A hA
  obtain ⟨k,hk⟩ := translate_power (z:=y) hz i j
  have htest := (L.implements_replace hΦ hz hk A).mp hA
  exact (ht k j hj hjn A htest).trans (congrArg Matrix.trace
    (complex_translate R c.j ((W.systems K _).finitePart π) hz hk)).symm

end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Extended755.E112
section




/-! # The pulled back lift and the corresponding complex traces. -/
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
variable {n : ℕ} {F : Type u} [Field F] (z : Frobenius K)

/-- Conjugate both the prime and the lift back to the distinguished
prolongation. This need not be the lift chosen there originally. -/
def pulled : Frobenius K :=
  replaceLift (reference z.v) ((bridge z).frobenius (reference z.v).frob.1 z.frob)

theorem pulled_geometric :
    (bridge z).onD (Rational.Logarithm.Change.ModuleComparison.geometric z) =
      Rational.Logarithm.Change.ModuleComparison.geometric (pulled z) := by
  apply Subtype.ext
  let a := (bridge z).s
  change a⁻¹ * z.φ⁻¹ * a = (a⁻¹ * z.φ * a)⁻¹
  group

theorem pulled_action (R : LocalWeil.Reciprocity P) (b : ℂ ≃+* F) (Y : LocalWD.Family K n)
    (i : inertia z.w) (j : ℕ) :
    complexAction R b Y (pulled z)
        (LocalWeil.incl (pulled z) ((bridge z).onI i) * (frob (pulled z))⁻¹ ^ j) =
      complexAction R b Y z (LocalWeil.incl z i * (frob z)⁻¹ ^ j) := by
  have he := bridge_representation R Y z (LocalWeil.incl z i * (frob z)⁻¹ ^ j)
  rw [map_mul,map_pow,back_inertia,back_lift,map_mul,map_pow] at he
  have hii : Y.representation R (pulled z) (LocalWeil.incl (pulled z) ((bridge z).onI i)) =
      Y.representation R (reference z.v) (LocalWeil.incl (reference z.v) ((bridge z).onI i)) :=
    Y.inertia_replace R _ _
  have hff := Y.geometric_replace R (z:=reference z.v)
    ((bridge z).frobenius (reference z.v).frob.1 z.frob)
  change Y.representation R (pulled z) (frob (pulled z))⁻¹ = _ at hff
  unfold complexAction
  simp only [MonoidHom.comp_apply]
  rw [← he,map_mul (Y.representation R (pulled z)),map_pow,hii,hff]

end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Extended755.E113
section



/-! # The simultaneous change of the Galois and Frobenius actions on the period algebra. -/
set_option autoImplicit false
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

open IntermediateField
open Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open scoped TensorProduct
open Periods.Weil.Splitting.Spectral.CharacterPeriods


namespace Logarithm
open Polynomial
variable {B : Model p} (D : Logarithm B) {F : Type u} [Field F]

open Filter Topology BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Constants
open scoped Polynomial

open BUFM.Periods.Weil
namespace Change
open OverUnramified

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {z : Frobenius K} {e₀ : Primes.below z.v = p}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁} {g : LocalWeil.group z}

variable {D} {n : ℕ} {s : decomp z.w →* Matrix (Fin n) (Fin n) F}


open BUFM.Periods.LocalComparison.Descent
set_option maxHeartbeats 6750000


open BUFM.Jacquet RationalDescent RationalDescent.CoordinateComparison
open Periods.Weil.Splitting.Spectral.Unprojected ComparisonMaps
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed


open ModuleComparison BUFM.Isobaric
open scoped TensorProduct
namespace AttachedParameter
variable [Algebra ℚ_[p] F] {ρ : LocalWeil.group z →* Matrix (Fin n) (Fin n) F}
namespace PeriodModule
variable {L : PeriodModule D z e₀ s}
open Periods.Weil.RationalDescent.CompareActions
open LocalWeil
variable (L : PeriodModule D z e₀ s)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000


open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar

open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy.LocalFormula
/-- The rational logarithmic action gives a change of coordinates
on the semistable period algebra, also for an arbitrary local automorphism. -/
theorem local_one (h : D.Compatible) :
    copyOp.{u} (Logarithm.Change.act D 1) = AlgHom.id ℚ_[p] _ := by
  apply AlgHom.ext
  intro x
  apply (down B).injective
  rw [down_copy,AlgHom.id_apply]
  exact (Kummer.onPolynomial h).one _

theorem local_mul (h : D.Compatible) (x y : G p) :
    copyOp.{u} (Logarithm.Change.act D (x*y)) =
      (copyOp (Logarithm.Change.act D x)).comp (copyOp (Logarithm.Change.act D y)) := by
  apply AlgHom.ext
  intro v
  apply (down B).injective
  rw [AlgHom.comp_apply,down_copy,down_copy,down_copy]
  exact (Kummer.onPolynomial h).mul _ _ _

def localShift (h : D.Compatible) (δ : G p) : bSt.{u} B ≃ₐ[ℚ_[p]] bSt.{u} B :=
  AlgEquiv.ofAlgHom (copyOp (Logarithm.Change.act D δ)) (copyOp (Logarithm.Change.act D δ⁻¹))
    (by rw [← local_mul h,mul_inv_cancel,local_one h])
    (by rw [← local_mul h,inv_mul_cancel,local_one h])

theorem localShift_frob (h : D.Compatible) (δ : G p) :
    (copyOp (frobenius D)).comp (localShift.{u} h δ).toAlgHom =
      (localShift.{u} h δ).toAlgHom.comp (copyOp (frobenius D)) := by
  change (copyOp (frobenius D)).comp (copyOp (Logarithm.Change.act D δ)) =
    (copyOp (Logarithm.Change.act D δ)).comp (copyOp (frobenius D))
  apply AlgHom.ext
  intro v
  apply (down B).injective
  rw [AlgHom.comp_apply,AlgHom.comp_apply,down_copy,down_copy,down_copy,down_copy]
  exact (DFunLike.congr_fun (rational_commutes h _) _).symm

end PeriodModule
end AttachedParameter
end Change
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational

end

set_option autoImplicit false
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

open IntermediateField
open Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open scoped TensorProduct
open Periods.Weil.Splitting.Spectral.CharacterPeriods


namespace Logarithm
open Polynomial
variable {B : Model p} (D : Logarithm B) {F : Type u} [Field F]

open Filter Topology BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Constants
open scoped Polynomial

open BUFM.Periods.Weil
namespace Change
open OverUnramified

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {z : Frobenius K} {e₀ : Primes.below z.v = p}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁} {g : LocalWeil.group z}

variable {D} {n : ℕ} {s : decomp z.w →* Matrix (Fin n) (Fin n) F}


open BUFM.Periods.LocalComparison.Descent
set_option maxHeartbeats 6750000


open BUFM.Jacquet RationalDescent RationalDescent.CoordinateComparison
open Periods.Weil.Splitting.Spectral.Unprojected ComparisonMaps
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed


open ModuleComparison BUFM.Isobaric
open scoped TensorProduct
namespace AttachedParameter
variable [Algebra ℚ_[p] F] {ρ : LocalWeil.group z →* Matrix (Fin n) (Fin n) F}
namespace PeriodModule
variable {L : PeriodModule D z e₀ s}
open Periods.Weil.RationalDescent.CompareActions
open LocalWeil
variable (L : PeriodModule D z e₀ s)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000


open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar

open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy.LocalFormula

/-- Relate both choices of local embeddings by the very same
period-algebra automorphism for all elements of the decomposition group. -/
theorem localShift_conjugates (h : D.Compatible) (z : Frobenius K) (e₀ : Primes.below z.v = p) :
    ∃ δ : G p, ∀ g : decomp z.w,
      (σ D z e₀ g).comp (localShift.{u} h δ).toAlgHom =
        (localShift.{u} h δ).toAlgHom.comp (σ D (pulled z) e₀ ((bridge z).onD g)) := by
  let d := position (localPoint (pulled z) e₀)
  let b := position (localPoint z e₀)
  obtain ⟨δ,_,hδ⟩ := Position.compatible_change d b (bridge z)
  refine ⟨δ,fun g ↦ ?_⟩
  change (copyOp (Logarithm.Change.act D (b.lift g))).comp (copyOp (Logarithm.Change.act D δ)) =
    (copyOp (Logarithm.Change.act D δ)).comp (copyOp (Logarithm.Change.act D (d.lift ((bridge z).onD g))))
  rw [← local_mul h,← local_mul h,hδ g]
  rfl

end PeriodModule
end AttachedParameter
end Change
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Extended755.E108
section


/-! # Changing the coordinates of the global representation -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 380000
namespace CompareActions
variable (k : Type v) [Field k] {H E ι : Type u} [Field E] [Algebra k E]
    [Group H] [Fintype ι] [DecidableEq ι] (r : H →* Matrix ι ι E)

def matrixChange (g : H) : (ι → E) ≃ₗ[k] (ι → E) where
  toLinearMap := matrixOp k r g
  invFun := matrixOp k r g⁻¹
  left_inv x := by
    change matrixOp k r g⁻¹ (matrixOp k r g x) = _
    rw [← Module.End.mul_apply,← matrix_product,inv_mul_cancel,matrix_one,Module.End.one_apply]
  right_inv x := by
    change matrixOp k r g (matrixOp k r g⁻¹ x) = _
    rw [← Module.End.mul_apply,← matrix_product,mul_inv_cancel,matrix_one,Module.End.one_apply]

theorem matrixChange_scalars (g : H) (b : E) (x : ι → E) :
    scalarOp k ι b (matrixChange k r g x) =
      matrixChange k r g (scalarOp k ι b x) :=
  LinearMap.congr_fun (matrix_scalar k r g b).symm x

theorem matrixChange_conjugate {g y z : H} (h : y * g = g * z) (x : ι → E) :
    matrixOp k r y (matrixChange k r g x) =
      matrixChange k r g (matrixOp k r z x) := by
  change matrixOp k r y (matrixOp k r g x) = matrixOp k r g (matrixOp k r z x)
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← matrix_product,← matrix_product,h]

end CompareActions
end BUFM.Periods.Weil.RationalDescent

end
end


-- Extended755.E114
section



/-! # Restriction and conjugation in one coefficient field. -/
set_option autoImplicit false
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

open IntermediateField
open Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open scoped TensorProduct
open Periods.Weil.Splitting.Spectral.CharacterPeriods


namespace Logarithm
open Polynomial
variable {B : Model p} (D : Logarithm B) {F : Type u} [Field F]

open Filter Topology BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Constants
open scoped Polynomial

open BUFM.Periods.Weil
namespace Change
open OverUnramified

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {z : Frobenius K} {e₀ : Primes.below z.v = p}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁} {g : LocalWeil.group z}

variable {D} {n : ℕ} {s : decomp z.w →* Matrix (Fin n) (Fin n) F}


open BUFM.Periods.LocalComparison.Descent
set_option maxHeartbeats 6750000


open BUFM.Jacquet RationalDescent RationalDescent.CoordinateComparison
open Periods.Weil.Splitting.Spectral.Unprojected ComparisonMaps
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed


open ModuleComparison BUFM.Isobaric
open scoped TensorProduct
namespace AttachedParameter
variable [Algebra ℚ_[p] F] {ρ : LocalWeil.group z →* Matrix (Fin n) (Fin n) F}
namespace PeriodModule
variable {L : PeriodModule D z e₀ s}
open Periods.Weil.RationalDescent.CompareActions
open LocalWeil

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000


open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar

open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy.LocalFormula

variable {q : GK K →* Matrix (Fin n) (Fin n) F}
    (M : PeriodModule D (pulled z) e₀ (q.comp (decomp (pulled z).w).subtype))
    (r : GK K →* Matrix (Fin n) (Fin n) M.E)
/-- Express the field of definition without any choice of a basis
for the filtered period module. -/
def GlobalForm : Prop := M.E.val.toRingHom.mapMatrix.toMonoidHom.comp r = q

theorem GlobalForm.restricted (hr : M.GlobalForm r) (g : decomp (pulled z).w) :
    r g.val = M.t g := by
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  exact congrArg (fun c : Matrix (Fin n) (Fin n) F ↦ c i j)
    ((DFunLike.congr_fun (show _ = q from hr) g.val).trans (DFunLike.congr_fun M.realizes g).symm)

def basisChange :=
  matrixChange ℚ_[p] (BUFM.Isobaric.reorder Equiv.ulift.{u}.symm r) (bridge z).s

theorem basisChange_action (hr : M.GlobalForm r) (g : decomp z.w)
    (x : ULift.{u} (Fin n) → M.E) :
    matrixOp ℚ_[p] (BUFM.Isobaric.reorder Equiv.ulift.{u}.symm
      (r.comp (decomp z.w).subtype)) g (M.basisChange r x) =
    M.basisChange r (matrixOp ℚ_[p] (BUFM.Isobaric.reorder Equiv.ulift.{u}.symm M.t)
      ((bridge z).onD g) x) := by
  have eq := matrixChange_conjugate ℚ_[p] (BUFM.Isobaric.reorder Equiv.ulift.{u}.symm r)
    ((bridge z).onD_formula g) x
  unfold matrixOp BUFM.Isobaric.reorder at eq ⊢
  simp only [MonoidHom.comp_apply] at eq ⊢
  rw [GlobalForm.restricted M r hr] at eq
  exact eq

end PeriodModule
end AttachedParameter
end Change
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Extended755.E115
section



/-! # Changing the prolongation in the semistable comparison. -/
set_option autoImplicit false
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

open IntermediateField
open Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open scoped TensorProduct
open Periods.Weil.Splitting.Spectral.CharacterPeriods


namespace Logarithm
open Polynomial
variable {B : Model p} (D : Logarithm B) {F : Type u} [Field F]

open Filter Topology BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Constants
open scoped Polynomial

open BUFM.Periods.Weil
namespace Change
open OverUnramified

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {z : Frobenius K} {e₀ : Primes.below z.v = p}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁} {g : LocalWeil.group z}

variable {D} {n : ℕ} {s : decomp z.w →* Matrix (Fin n) (Fin n) F}


open BUFM.Periods.LocalComparison.Descent
set_option maxHeartbeats 6750000


open BUFM.Jacquet RationalDescent RationalDescent.CoordinateComparison
open Periods.Weil.Splitting.Spectral.Unprojected ComparisonMaps
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed


open ModuleComparison BUFM.Isobaric
open scoped TensorProduct
namespace AttachedParameter
variable [Algebra ℚ_[p] F] {ρ : LocalWeil.group z →* Matrix (Fin n) (Fin n) F}
namespace PeriodModule
variable {L : PeriodModule D z e₀ s}
open Periods.Weil.RationalDescent.CompareActions
open LocalWeil

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 88000


open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar

open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy.LocalFormula

variable {q : GK K →* Matrix (Fin n) (Fin n) F}
    (M : PeriodModule D (pulled z) e₀ (q.comp (decomp (pulled z).w).subtype))
    (r : GK K →* Matrix (Fin n) (Fin n) M.E)

variable (hr : M.GlobalForm r) (h : D.Compatible) (δ : G p)
    (hc : ∀ g : decomp z.w,
      (σ D z e₀ g).comp (localShift.{u} h δ).toAlgHom =
        (localShift.{u} h δ).toAlgHom.comp (σ D (pulled z) e₀ ((bridge z).onD g)))
/-- Transport the comparison and retain the coefficient action on the same space. -/
theorem shift_coefficients (a : M.E) :
    letI := ((localShift.{u} h δ).toAlgHom.comp M.j).toAlgebra
    Intertwines (changeConstants M.j M.e (localShift h δ) (M.basisChange r))
      (AlgHom.id ℚ_[p] _) (scalarOp ℚ_[p] _ a) (M.act a) := by
    exact changeConstants_intertwines M.j M.e (localShift h δ) (M.basisChange r)
      (ρ:=AlgHom.id ℚ_[p] _) (γ:=AlgHom.id ℚ_[p] _)
      (m:=scalarOp ℚ_[p] _ a) (l:=scalarOp ℚ_[p] _ a) (U:=M.act a)
      (fun _ ↦ rfl)
      (matrixChange_scalars ℚ_[p] (BUFM.Isobaric.reorder Equiv.ulift.{u}.symm r)
        (bridge z).s a) (M.coefficients a)

end PeriodModule
end AttachedParameter
end Change
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational

end

set_option autoImplicit false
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

open IntermediateField
open Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open scoped TensorProduct
open Periods.Weil.Splitting.Spectral.CharacterPeriods


namespace Logarithm
open Polynomial
variable {B : Model p} (D : Logarithm B) {F : Type u} [Field F]

open Filter Topology BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Constants
open scoped Polynomial

open BUFM.Periods.Weil
namespace Change
open OverUnramified

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {z : Frobenius K} {e₀ : Primes.below z.v = p}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁} {g : LocalWeil.group z}

variable {D} {n : ℕ} {s : decomp z.w →* Matrix (Fin n) (Fin n) F}


open BUFM.Periods.LocalComparison.Descent
set_option maxHeartbeats 6750000


open BUFM.Jacquet RationalDescent RationalDescent.CoordinateComparison
open Periods.Weil.Splitting.Spectral.Unprojected ComparisonMaps
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed


open ModuleComparison BUFM.Isobaric
open scoped TensorProduct
namespace AttachedParameter
variable [Algebra ℚ_[p] F] {ρ : LocalWeil.group z →* Matrix (Fin n) (Fin n) F}
namespace PeriodModule
variable {L : PeriodModule D z e₀ s}
open Periods.Weil.RationalDescent.CompareActions
open LocalWeil

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 88000


open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar

open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy.LocalFormula

variable {q : GK K →* Matrix (Fin n) (Fin n) F}
    (M : PeriodModule D (pulled z) e₀ (q.comp (decomp (pulled z).w).subtype))
    (r : GK K →* Matrix (Fin n) (Fin n) M.E)

variable (hr : M.GlobalForm r) (h : D.Compatible) (δ : G p)
    (hc : ∀ g : decomp z.w,
      (σ D z e₀ g).comp (localShift.{u} h δ).toAlgHom =
        (localShift.{u} h δ).toAlgHom.comp (σ D (pulled z) e₀ ((bridge z).onD g)))
include hr hc in
theorem shift_galois (g : decomp z.w) :
    letI := ((localShift.{u} h δ).toAlgHom.comp M.j).toAlgebra
    Intertwines (changeConstants M.j M.e (localShift h δ) (M.basisChange r))
      (σ D z e₀ g)
      (matrixOp ℚ_[p] (BUFM.Isobaric.reorder Equiv.ulift.{u}.symm
        (r.comp (decomp z.w).subtype)) g)
      (M.move ((bridge z).onD g)) := by
    exact changeConstants_intertwines M.j M.e (localShift h δ) (M.basisChange r)
      (ρ:=σ D (pulled z) e₀ ((bridge z).onD g)) (γ:=σ D z e₀ g)
      (m:=matrixOp ℚ_[p] (BUFM.Isobaric.reorder Equiv.ulift.{u}.symm M.t)
        ((bridge z).onD g))
      (l:=matrixOp ℚ_[p] (BUFM.Isobaric.reorder Equiv.ulift.{u}.symm
        (r.comp (decomp z.w).subtype)) g)
      (U:=M.move ((bridge z).onD g))
      (fun x ↦ DFunLike.congr_fun (hc g) x) (M.basisChange_action r hr g)
      (M.galois ((bridge z).onD g))

end PeriodModule
end AttachedParameter
end Change
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational

end

set_option autoImplicit false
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

open IntermediateField
open Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open scoped TensorProduct
open Periods.Weil.Splitting.Spectral.CharacterPeriods


namespace Logarithm
open Polynomial
variable {B : Model p} (D : Logarithm B) {F : Type u} [Field F]

open Filter Topology BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Constants
open scoped Polynomial

open BUFM.Periods.Weil
namespace Change
open OverUnramified

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {z : Frobenius K} {e₀ : Primes.below z.v = p}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁} {g : LocalWeil.group z}

variable {D} {n : ℕ} {s : decomp z.w →* Matrix (Fin n) (Fin n) F}


open BUFM.Periods.LocalComparison.Descent
set_option maxHeartbeats 6750000


open BUFM.Jacquet RationalDescent RationalDescent.CoordinateComparison
open Periods.Weil.Splitting.Spectral.Unprojected ComparisonMaps
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed


open ModuleComparison BUFM.Isobaric
open scoped TensorProduct
namespace AttachedParameter
variable [Algebra ℚ_[p] F] {ρ : LocalWeil.group z →* Matrix (Fin n) (Fin n) F}
namespace PeriodModule
variable {L : PeriodModule D z e₀ s}
open Periods.Weil.RationalDescent.CompareActions
open LocalWeil

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 88000


open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar

open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy.LocalFormula

variable {q : GK K →* Matrix (Fin n) (Fin n) F}
    (M : PeriodModule D (pulled z) e₀ (q.comp (decomp (pulled z).w).subtype))
    (r : GK K →* Matrix (Fin n) (Fin n) M.E)

variable (hr : M.GlobalForm r) (h : D.Compatible) (δ : G p)
    (hc : ∀ g : decomp z.w,
      (σ D z e₀ g).comp (localShift.{u} h δ).toAlgHom =
        (localShift.{u} h δ).toAlgHom.comp (σ D (pulled z) e₀ ((bridge z).onD g)))
theorem shift_frob :
    letI := ((localShift.{u} h δ).toAlgHom.comp M.j).toAlgebra
    Intertwines (changeConstants M.j M.e (localShift h δ) (M.basisChange r))
      (copyOp (frobenius D)) LinearMap.id M.φ :=
  changeConstants_intertwines M.j M.e (localShift h δ) (M.basisChange r)
    (ρ:=copyOp (frobenius D)) (γ:=copyOp (frobenius D))
    (m:=LinearMap.id) (l:=LinearMap.id) (U:=M.φ)
    (fun x ↦ DFunLike.congr_fun (localShift_frob h δ) x) (fun _ ↦ rfl) M.frob

end PeriodModule
end AttachedParameter
end Change
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational

end

set_option autoImplicit false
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

open IntermediateField
open Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open scoped TensorProduct
open Periods.Weil.Splitting.Spectral.CharacterPeriods


namespace Logarithm
open Polynomial
variable {B : Model p} (D : Logarithm B) {F : Type u} [Field F]

open Filter Topology BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Constants
open scoped Polynomial

open BUFM.Periods.Weil
namespace Change
open OverUnramified

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {z : Frobenius K} {e₀ : Primes.below z.v = p}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁} {g : LocalWeil.group z}

variable {D} {n : ℕ} {s : decomp z.w →* Matrix (Fin n) (Fin n) F}


open BUFM.Periods.LocalComparison.Descent
set_option maxHeartbeats 6750000


open BUFM.Jacquet RationalDescent RationalDescent.CoordinateComparison
open Periods.Weil.Splitting.Spectral.Unprojected ComparisonMaps
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed


open ModuleComparison BUFM.Isobaric
open scoped TensorProduct
namespace AttachedParameter
variable [Algebra ℚ_[p] F] {ρ : LocalWeil.group z →* Matrix (Fin n) (Fin n) F}
namespace PeriodModule
variable {L : PeriodModule D z e₀ s}
open Periods.Weil.RationalDescent.CompareActions
open LocalWeil

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 88000


open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar

open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy.LocalFormula

variable {q : GK K →* Matrix (Fin n) (Fin n) F}
    (M : PeriodModule D (pulled z) e₀ (q.comp (decomp (pulled z).w).subtype))
    (r : GK K →* Matrix (Fin n) (Fin n) M.E)

variable (hr : M.GlobalForm r) (h : D.Compatible) (δ : G p)
    (hc : ∀ g : decomp z.w,
      (σ D z e₀ g).comp (localShift.{u} h δ).toAlgHom =
        (localShift.{u} h δ).toAlgHom.comp (σ D (pulled z) e₀ ((bridge z).onD g)))
include hr h hc in
/-- The comparison over a different prolongation. Both maps in the
period comparison are transported, while the coefficient space is fixed. -/
def changed : PeriodModule D z e₀ (q.comp (decomp z.w).subtype) where
  E := M.E
  K₀ := M.K₀
  j := (localShift.{u} h δ).toAlgHom.comp M.j
  V := M.V
  t := r.comp (decomp z.w).subtype
  realizes := congrArg (fun f : GK K →* Matrix (Fin n) (Fin n) F ↦
    f.comp (decomp z.w).subtype) (show _ = q from hr)
  e := changeConstants M.j M.e (localShift h δ) (M.basisChange r)
  act := M.act
  move := fun g ↦ M.move ((bridge z).onD g)
  φ := M.φ
  coefficients := M.shift_coefficients r h δ
  openKernel := by
    have hd : Tendsto (bridge z).onD (𝓝 1) (𝓝 1) :=
      by simpa only [map_one] using (bridge z).onD_continuous.tendsto 1
    exact hd.eventually M.openKernel
  galois := M.shift_galois r hr h δ hc
  frob := M.shift_frob r h δ

end PeriodModule
end AttachedParameter
end Change
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational

end
end
