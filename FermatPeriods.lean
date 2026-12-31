import CoreBatch10883
import FermatNumerical
import CoreBatch10397





/-! # The crystalline comparison at the rational point of the Fermat family -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open IntermediateField
open scoped Classical
universe u v w
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 460000
variable {p : ℕ} [Fact p.Prime] {B : Model p}
    {D : Logarithm B} {L : IntermediateField ℚ_[p] (A p)}
namespace Logarithm.Change

open SinglePlace.Induction
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
    (d : Position v) (hB : Laws B) (h : FixedLaws D)

open Kummer CharacterPair.IntegralStalk
variable (T : CrystallineRings) (hT : T.BaseLaws) (h₀ : Valid T.cris)

open SinglePlace.OrdinaryGrading AtCoefficient.PrimitiveDescent

open BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Trivialization
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open scoped TensorProduct
namespace Shared
attribute [local instance] PeriodField.fieldBase
variable (P : PeriodField.{u} D) (W : P.Parameter)
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 850000
open FilteredTest Polynomial

open FermatGround
namespace RationalPoint

def constants (p : ℕ) [Fact p.Prime] (R : Type v) [CommRing R] [Algebra ℚ_[p] R] :
    PrimeField.{u} p →ₐ[ℚ_[p]] R :=
  { __ := (algebraMap ℚ_[p] R).comp (AtCoefficient.PrimitiveDescent.down p).toRingHom
    commutes' := fun _ ↦ rfl }

def base (P : PeriodField.{u} D) : Algebra (PrimeField.{u} p) P.Y :=
  ((crystalline P).comp (constants p (ULift.{u} B.R))).toRingHom.toAlgebra

def scalars (B : Model p) : Algebra (PrimeField.{u} p) (ULift.{u} B.R) :=
  (constants p (ULift.{u} B.R)).toRingHom.toAlgebra

def embedding :
    letI := base P
    letI := scalars.{u} B
    ULift.{u} B.R →ₐ[PrimeField.{u} p] P.Y :=
  letI := base P
  letI := scalars.{u} B
  { __ := (crystalline P).toRingHom
    commutes' := fun _ ↦ rfl }

def localMap :
    letI := base P
    PrimeField.{u} p →ₐ[PrimeField.{u} p] P.Y :=
  letI := base P
  Algebra.ofId _ _

theorem on_constants (y : PrimeField.{u} p) :
    letI := base P
    localMap P y = P.ι (constants p (A p) y) := by
  change crystalline P (algebraMap ℚ_[p] (ULift.{u} B.R) y.down) =
    P.ι (algebraMap ℚ_[p] (A p) y.down)
  rw [AlgHom.commutes,AlgHom.commutes]

theorem polynomial_constants (x : PrimeField.{u} p) :
    copyOp (frobenius D) (Polynomial.C (constants p (ULift.{u} B.R) x)) =
      Polynomial.C (constants p (ULift.{u} B.R) x) := by
  rw [restrict_frobenius]
  exact congrArg Polynomial.C ((onPeriodRing D).commutes x.down)

theorem fundamental_equality :
    Trivialization.fundamental (onPeriodRing D) (crystalline P) (step P W) := by
  intro z
  have hc := W.crystalline z
  rw [restrict_frobenius, Polynomial.C_inj] at hc
  change onPeriodRing D z = z ∧ W.t ^ (-(0:ℤ)) * crystalline P z ∈ W.O ↔ _
  rw [neg_zero,zpow_zero,one_mul]
  exact hc

theorem rational_test (H : LocalCriterion P W) :
    letI := base P
    letI := scalars.{u} B
    criterionByComparison (onPeriodRing D) (embedding P) (localMap P)
      (step P W) (AlgEquiv.refl : PrimeField.{u} p ≃ₐ[ℚ_[p]] _) (degree p) := by
  letI := base P
  letI := scalars.{u} B
  let b : PrimeField.{u} p →ₐ[ℚ_[p]] A p := constants p (A p)
  let j : PrimeField.{u} p →ₐ[ℚ_[p]] ULift.{u} B.R := constants p _
  let i : Polynomial (ULift.{u} B.R) →ₐ[PrimeField.{u} p] P.Y :=
    { __ := P.j
      commutes' := fun _ ↦ rfl }
  have hb (y : PrimeField.{u} p) : b y ∈ maximalUnramified p ↔
      ∃ x, (AlgHom.id ℚ_[p] (PrimeField.{u} p)) x = y :=
    ⟨fun _ ↦ ⟨y,rfl⟩, fun _ ↦ (maximalUnramified p).algebraMap_mem y.down⟩
  have hq := H b (AlgHom.id _ _) j AlgEquiv.refl hb
    (polynomial_constants (D:=D))
  have hc : (Polynomial.C.comp j.toRingHom).toAlgebra =
      (inferInstance : Algebra (PrimeField.{u} p) (Polynomial (ULift.{u} B.R))) :=
    Algebra.algebra_ext _ _ (fun x ↦ (Polynomial.algebraMap_apply x).symm)
  rw [hc] at hq
  have H' := hq i (localMap P) (fun _ ↦ rfl) (on_constants P)
  have hv : degree p (1 : PrimeField.{u} p) = 0 := by
    have he := degree_mul p (1:PrimeField.{u} p) 1 one_ne_zero one_ne_zero
    rw [one_mul] at he
    exact add_eq_left.mp he.symm
  letI : NoZeroSMulDivisors ℕ (ULift.{u} B.R) := by
    constructor
    intro n a hn
    by_cases h0 : n = 0
    · exact Or.inl h0
    have hu : IsUnit (n : ULift.{u} B.R) := by
      rw [← map_natCast (algebraMap ℚ_[p] (ULift.{u} B.R))]
      exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr h0)).map _
    rw [nsmul_eq_mul] at hn
    exact Or.inr (hu.mul_left_cancel (hn.trans (mul_zero _).symm))
  exact FilteredTest.crystalline (R:=ULift.{u} B.R) (i:=embedding P) (j:=i)
    (φ:=onPeriodRing D) (Fact.out : p.Prime).two_le hv
    (fun _ ↦ rfl) (restrict_frobenius D) H'

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- The crystalline and filtered de Rham comparison isomorphisms on the full
rational fibre. The rational representation is existentially quantified. -/
def comparison (φ : Matrix I I (PrimeField.{u} p))
    (F : ℤ → Submodule (PrimeField.{u} p) (I → PrimeField.{u} p)) : Prop :=
  letI := base P
  letI := scalars.{u} B
  letI : Module (PrimeField.{u} p) (ULift.{u} B.R) := Algebra.toModule
  ∃ U : (ULift.{u} B.R ⊗[PrimeField.{u} p] (I → PrimeField.{u} p)) →
      (ULift.{u} B.R ⊗[PrimeField.{u} p] (I → PrimeField.{u} p)),
    (∀ x y, U (x+y) = U x + U y) ∧
    (∀ a x, U (a ⊗ₜ[PrimeField.{u} p] x) =
      onPeriodRing D a ⊗ₜ[PrimeField.{u} p] φ.mulVecLin x) ∧
    Trivialization.split (onPeriodRing D) (crystalline P) (embedding P) (step P W)
      U (periodStep (localMap P) (step P W) (extendSteps F)) ⊤

theorem weak (H : LocalCriterion P W)
    {φ : Matrix I I (PrimeField.{u} p)} {F : ℤ → Submodule (PrimeField.{u} p) (I → PrimeField.{u} p)}
    {r : ℕ} (hi : IsUnit φ) (hF : Antitone F) (h₀ : F 0 = ⊤) (hr : F ((r:ℤ)+1) = ⊥)
    (hc : comparison P W φ F) :
    BUFM.Dwork.DualPair.Integral.Bundle.Filtered.Origin.Admissible r
      (fun j ↦ BUFM.Dwork.DualPair.Integral.Bundle.Filtered.Origin.rational
        (AtCoefficient.PrimitiveDescent.down p) (F j))
      ((AtCoefficient.PrimitiveDescent.down p).toRingHom.mapMatrix φ).mulVecLin := by
  letI := base P
  letI := scalars.{u} B
  obtain ⟨U,ha,hm,Y,ag,md,fd,f,g,hfg⟩ := hc
  have hinj : Function.Injective φ.mulVecLin := Matrix.mulVec_injective_iff_isUnit.mpr hi
  have he := rational_test P W H _ φ.mulVecLin (extendSteps F) hinj (map_add _)
    (fun a x ↦ map_smul φ.mulVecLin a x) (extend_anti hF)
    ⟨0,extend_zero h₀⟩ ⟨_,extend_end hr⟩ U ha hm
  apply FermatGround.admissible hF h₀ hr
  apply he.mpr
  obtain ⟨S,hS,_,hb,_⟩ := Canonical.of_basis (Y:=Y) (u:=f) (w:=g) (i:=embedding P)
    (j:=crystalline P) (fun _ ↦ rfl) (fundamental_equality P W) hfg
  exact ⟨S,hS,hb⟩

end RationalPoint
end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational
