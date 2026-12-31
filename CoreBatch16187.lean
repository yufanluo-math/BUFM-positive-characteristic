import CoreBatch16110
import CoreBatch10903
import LocalUnitGraph
import CoreBatch10201
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import CoreBatch10929
import CoreBatch10755
import CoreBatch10358
import BUFM.NormalTransfer
import CoreBatch00360
import Mathlib.RingTheory.Ideal.Cotangent
import CoreBatch10902
import CoreBatch10465
import CoreBatch10479
import CoreBatch00707
import JrRecBorel


-- PeriodCoordinates
section


/-! # The action on a finite sum representing a Lubin–Tate period -/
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
open Polynomial PeriodMinors
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {H : Type u} [Group H] {d : H →* G p} {r : H →* Mˣ}
namespace LocalCrystal

open RationalLT Change Change.LocalModel Change.LocalModel.ScalarPeriods Change.LocalModel.ScalarPeriods.FieldData
variable {P : ScalarPeriods.{u} D} {W : P.ValuationData}
    {i : M →ₐ[ℚ_[p]] Hodge.TateFixed.A p}

open OverUnramified
variable {a : maximalUnramified p} {z : M} {f : ℕ} 

namespace StructuralFactor
open Algebra.TensorProduct

variable {T : Type u} [CommRing T] [Algebra ℚ_[p] T]
    {q : constants B M →ₐ[ℚ_[p]] T}
    {π : Mˣ} {α : T}

namespace Coordinates

/-- An embedding after arithmetic Frobenius on the residue field. -/
def residueIndex (i s : M →ₐ[ℚ_[p]] A p) (j : ℕ) : Prop :=
  ∀ (x : M) (u v : Inertial.O p), u.val = s x → v.val = i x →
    residue _ u = residue _ v ^ (p^j)

/-- Teichmüller lifts, including the generator 1 when the residue field has order two. -/
theorem index_on_root (hf : 0 < f) (hz : IsPrimitiveRoot z (p^f-1))
    {s : M →ₐ[ℚ_[p]] A p} {j : ℕ} (h : residueIndex i s j) :
    s z = (i z)^(p^j) := by
  obtain ⟨hn,hc⟩ := order_prime_to_residue (p:=p) hf
  have hu : (s z)^(p^f-1) = 1 := by rw [← map_pow,hz.pow_eq_one,map_one]
  have hv : (i z)^(p^f-1) = 1 := by rw [← map_pow,hz.pow_eq_one,map_one]
  let u : Inertial.O p := ⟨s z,IsIntegral.of_pow (R:=ℤ_[p]) hn (by rw [hu]; exact isIntegral_one)⟩
  let v : Inertial.O p := ⟨i z,IsIntegral.of_pow (R:=ℤ_[p]) hn (by rw [hv]; exact isIntegral_one)⟩
  have hv' : v^(p^f-1) = 1 := Subtype.ext hv
  have e : u = v^(p^j) := by
    apply uniqueRoot hn hc (Subtype.ext hu)
    · rw [← pow_mul,mul_comm,pow_mul,hv',one_pow]
    · rw [map_pow]
      exact h z u v rfl rfl
  exact congrArg Subtype.val e

theorem index_unique [FiniteDimensional ℚ_[p] M] (hz : IsPrimitiveRoot z (p^f-1))
    {s : M →ₐ[ℚ_[p]] A p} (j : Fin f) (hj : s z = (i z)^(p^j.val))
    {k : Fin f} (hk : residueIndex i s k.val) : j = k := by
  have hf : 0 < f := Nat.zero_lt_of_lt j.isLt
  exact (label_exponent hf hz i s).unique hj (index_on_root hf hz hk)

theorem action_pure (g : G p) (x : M) (b : B.R) :
    constantAction M B g (x ⊗ₜ[ℚ_[p]] (ULift.up b : ULift.{u} B.R)) =
      x ⊗ₜ[ℚ_[p]] ULift.up (B.σ g b) := by
  simp only [constantAction,PeriodMinors.over,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    ScalarExtension.extend,Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
  rfl

theorem power_pure (D : Logarithm B) (x : M) (b : B.R) (n : ℕ) :
    power (constantFrobenius D M) n (x ⊗ₜ[ℚ_[p]] (ULift.up b : ULift.{u} B.R)) =
      x ⊗ₜ[ℚ_[p]] ULift.up ((D.φ : B.R → B.R)^[n] b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power,RingHom.comp_apply,ih,Function.iterate_succ_apply']
    simp only [constantFrobenius,PeriodMinors.over,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      ScalarExtension.extend,Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
    rfl

def realize (q : constants B M →ₐ[ℚ_[p]] T) {n : ℕ} (x : Fin n → M) (b : Fin n → B.R) : T :=
  ∑ a, q (x a ⊗ₜ[ℚ_[p]] (ULift.up (b a) : ULift.{u} B.R))

end Coordinates
end StructuralFactor
end LocalCrystal
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational
end

end


-- LubinLeading
section


/-! # From one leading coefficient per embedding to every relative period test -/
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
open Polynomial PeriodMinors
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {H : Type u} [Group H] {d : H →* G p} {r : H →* Mˣ}
namespace LocalCrystal

open RationalLT Change Change.LocalModel Change.LocalModel.ScalarPeriods Change.LocalModel.ScalarPeriods.FieldData
variable {P : ScalarPeriods.{u} D} {W : P.ValuationData}
    {i : M →ₐ[ℚ_[p]] Hodge.TateFixed.A p}

open OverUnramified
variable {a : maximalUnramified p} {z : M} {f : ℕ} 

namespace StructuralFactor
open Algebra.TensorProduct

variable {T : Type u} [CommRing T] [Algebra ℚ_[p] T]
    {q : constants B M →ₐ[ℚ_[p]] T}
    {π : Mˣ} {α : T}

namespace Coordinates

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open BUFM.PositiveBG.SinglePlace.Hodge

/-- The specified coefficient has nonzero residue. No choice of a lift of the residue
field is needed. -/
def leading (W : P.ValuationData) (m : ℤ) (b : P.Y) : Prop :=
  letI := rationalOver P.j
  letI := cpBase (standardCp p)
  ∃ u : W.O, W.θ u ≠ 0 ∧ b = W.t ^ m * u.val

theorem leading.order {m : ℤ} {b : P.Y} (h : leading W m b) :
    b ∈ W.filtration m ∧ b ∉ W.filtration (m + 1) := by
  letI := rationalOver P.j
  letI := cpBase (standardCp p)
  obtain ⟨a,ha,rfl⟩ := h
  constructor
  · change W.t ^ (-m) * (W.t ^ m * a.val) ∈ W.O
    rw [← mul_assoc,← zpow_add₀ W.nz,neg_add_cancel,zpow_zero,one_mul]
    exact a.property
  · intro ht
    let b : W.O := ⟨W.t ^ (-(m+1)) * (W.t ^ m * a.val),ht⟩
    have e : a = (⟨W.t,W.positive⟩ : W.O) * b := by
      apply Subtype.ext
      change a.val = W.t * (W.t ^ (-(m+1)) * (W.t ^ m * a.val))
      rw [← mul_assoc,← mul_assoc]
      conv => rhs; lhs; lhs; lhs; rw [← zpow_one W.t]
      rw [← zpow_add₀ W.nz,← zpow_add₀ W.nz,show 1 + -(m+1) + m = 0 by omega,
        zpow_zero,one_mul]
    exact ha (by rw [e,map_mul,W.zero,zero_mul])

variable {n : ℕ} {x : Fin n → M} {b : Fin n → B.R}

def evaluate (P : ScalarPeriods.{u} D) (s : M →ₐ[ℚ_[p]] A p)
    (x : Fin n → M) (b : Fin n → B.R) (j : ℕ) : P.Y :=
  letI := rationalOver P.j
  ∑ a, P.ι (s (x a)) * P.j (C (ULift.up ((D.φ : B.R → B.R)^[j] (b a))))

/-- The Lubin–Tate period written as a sum of pure tensors. The character is covariant. -/
structure Equations (W : P.ValuationData) (i : M →ₐ[ℚ_[p]] A p)
    (d : H →* G p) (χ : H →* Mˣ) (π : Mˣ) (f : ℕ)
    (q : constants B M →ₐ[ℚ_[p]] T) (x : Fin n → M) (b : Fin n → B.R) : Prop where
  unit : IsUnit (realize q x b)
  galois : ∀ g, realize q x (fun a ↦ B.σ (d g) (b a)) =
    q (algebraMap M (constants B M) (χ g).val) * realize q x b
  frobenius : realize q x (fun a ↦ (D.φ : B.R → B.R)^[f] (b a)) =
    q (algebraMap M (constants B M) π.val) * realize q x b
  labelled : ∀ s : M →ₐ[ℚ_[p]] A p, ∃ j : Fin f, residueIndex i s j.val ∧
    leading W (labelOrder i s) (evaluate P s x b j.val)

theorem Equations.tensor [FiniteDimensional ℚ_[p] M]
    (h : Equations W i d r π f q x b) (hz : IsPrimitiveRoot z (p^f-1)) :
    TensorPeriod W i d r⁻¹ π f z q (realize q x b) := by
  refine ⟨h.unit,?_,?_,?_⟩
  · intro g σ hσ
    have e : σ (realize q x b) = realize q x (fun a ↦ B.σ (d g) (b a)) := by
      unfold realize
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ (hσ _).trans (congrArg q (action_pure _ _ _))
    rw [e,h.galois,← mul_assoc,← map_mul,← map_mul]
    change q (algebraMap M (constants B M) (((r g)⁻¹).val * (r g).val)) * _ = _
    rw [show ((r g)⁻¹).val * (r g).val = 1 from (r g).inv_val,map_one,map_one,one_mul]
  · intro φ hφ
    refine Eq.trans ?_ h.frobenius
    unfold realize
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (hφ _).trans (congrArg q (power_pure _ _ _ _))
  · intro s j hj ι hι
    obtain ⟨k,hk,he⟩ := h.labelled s
    obtain rfl := index_unique hz j hj hk
    have eq : ι (realize q x b) = evaluate P s x b j.val := by
      letI := rationalOver P.j
      unfold realize evaluate
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hι,power_pure,readAt_tmul]
    rw [eq]
    exact he.order

end Coordinates
end StructuralFactor
end LocalCrystal
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational
end

end


-- SingleLubin
section



/-! # The local period with the reciprocity map fixed in advance -/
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
open Polynomial PeriodMinors
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {H : Type u} [Group H] {d : H →* G p} {r : H →* Mˣ}
namespace LocalCrystal

open RationalLT Change Change.LocalModel Change.LocalModel.ScalarPeriods Change.LocalModel.ScalarPeriods.FieldData
variable {P : ScalarPeriods.{u} D} {W : P.ValuationData}
    {i : M →ₐ[ℚ_[p]] Hodge.TateFixed.A p}

open OverUnramified
variable {a : maximalUnramified p} {z : M} {f : ℕ} 

namespace StructuralFactor
open Algebra.TensorProduct

variable {T : Type u} [CommRing T] [Algebra ℚ_[p] T]
    {q : constants B M →ₐ[ℚ_[p]] T}
    {π : Mˣ} {α : T}

namespace Coordinates

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open BUFM.PositiveBG.SinglePlace.Hodge

/-- One period, in the relative tensor product. -/
def one (W : P.ValuationData) (i : M →ₐ[ℚ_[p]] A p) (d : H →* G p)
    (χ : H →* Mˣ) (π : Mˣ) (f : ℕ) : Prop :=
  letI := overField B i
  letI := field_tower B i
  let q := mapOfCompatibleSMul (GroundField i) ℚ_[p] M (ULift.{u} B.R)
  ∃ (n : ℕ) (x : Fin n → M) (b : Fin n → B.R), Equations W i d χ π f q x b

theorem one.for_all_roots [FiniteDimensional ℚ_[p] M] (h : one W i d r π f) :
    overUnramified W i d r⁻¹ π f := by
  letI := overField B i
  letI := field_tower B i
  let q := mapOfCompatibleSMul (GroundField i) ℚ_[p] M (ULift.{u} B.R)
  obtain ⟨n,x,b,h⟩ := h
  exact ⟨realize q x b, fun _ hz ↦ h.tensor hz⟩

end Coordinates
end StructuralFactor
end LocalCrystal
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational
end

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
open Ground.Radicals Tilt.InertialTensors


open DirectArtin.FiniteComparison.FiniteExtensions.Independent
open StructuralFactor.Coordinates

def singlePeriod (F : EveryField.{u}) (Φ : Rational.PeriodRings)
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
      ∃ X : LocalUnit V.D (F V.D).symbol a ha,
      let f := Nat.log p (Nat.card (ResidueField V.D))
      one W i d ((unitsInto V.D).comp (X.χ.comp (NormSymbol.projection _))) (parameterUnit a ha) f

theorem singlePeriod.separate {F : EveryField.{u}} {Φ : Rational.PeriodRings}
    {P : LocalModel.ScalarPeriods.{u} (Φ.log p)} {W : P.ValuationData}
    (h : singlePeriod F Φ P W) : separatePeriod Φ P W := by
  intro V _ _ _ _ _ κ
  letI := (rationalScalar κ).toAlgebra
  intro _ i j d hi hd a ha
  obtain ⟨X,hX⟩ := h V κ i j d hi hd a ha
  refine ⟨(F V.D).symbol,(F V.D).prime,fun Y ↦ ?_⟩
  rw [(F V.D).unit_dual Y X]
  exact hX.for_all_roots

structure CoordinateComparison (F : EveryField.{u}) (hs : senRational)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p) (T : Ground.Rings.{u}) : Prop where
  criterion : ∀ (p : ℕ) [Fact p.Prime], Shared.NumericalCriterion (T.family.field p) (T.family.order p)
  lubinTate : ∀ (p : ℕ) [Fact p.Prime],
    let Y := (T.family.order p).asPeriods hs (hf p)
    let V₀ := (T.family.order p).asValuation hs (hf p)
    singlePeriod F T.family.base.rings.periods Y V₀

theorem CoordinateComparison.inputs {F : EveryField.{u}} {hs : senRational}
    {hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p} {T : Ground.Rings.{u}}
    (h : CoordinateComparison F hs hf T) : NumericalInputs T where
  criterion := h.criterion
  lubinTate p _ _ _ := (h.lubinTate p).separate

end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- ProjectedLubin
section



/-! # The period for the intrinsic unit projection -/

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
open Ground.Radicals Tilt.InertialTensors


open DirectArtin.FiniteComparison.FiniteExtensions.Independent
open StructuralFactor.Coordinates

/-- The character is constructed from the norm maps and the prime element. -/
def normalizedUnit (F : EveryField.{u}) (V : Curves.Valuation.{u} p) [CharZero V.D]
    [TopologicalSpace V.D] [CompactSpace V.D] [T2Space V.D] [IsTopologicalRing V.D]
    (a : V.D) (ha : Irreducible a) : LocalUnit V.D (F V.D).symbol a ha :=
  Classical.choice (UnitProjection.exists_character (F V.D).symbol (F V.D).dense ha)

def normalizedPeriod (F : EveryField.{u}) (Φ : Rational.PeriodRings)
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
      let X := normalizedUnit F V a ha
      let f := Nat.log p (Nat.card (ResidueField V.D))
      one W i d ((unitsInto V.D).comp (X.χ.comp (NormSymbol.projection _))) (parameterUnit a ha) f

theorem normalizedPeriod.to_single {F : EveryField.{u}} {Φ : Rational.PeriodRings}
    {P : LocalModel.ScalarPeriods.{u} (Φ.log p)} {W : P.ValuationData}
    (h : normalizedPeriod F Φ P W) : singlePeriod F Φ P W := by
  intro V _ _ _ _ _ κ
  letI := (rationalScalar κ).toAlgebra
  intro _ i j d hi hd a ha
  exact ⟨normalizedUnit F V a ha,h V κ i j d hi hd a ha⟩

structure ProjectedComparison (F : EveryField.{u}) (hs : senRational)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p) (T : Ground.Rings.{u}) : Prop where
  criterion : ∀ (p : ℕ) [Fact p.Prime], Shared.NumericalCriterion (T.family.field p) (T.family.order p)
  lubinTate : ∀ (p : ℕ) [Fact p.Prime],
    let Y := (T.family.order p).asPeriods hs (hf p)
    let V₀ := (T.family.order p).asValuation hs (hf p)
    normalizedPeriod F T.family.base.rings.periods Y V₀

theorem ProjectedComparison.full {F : EveryField.{u}} {hs : senRational}
    {hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p} {T : Ground.Rings.{u}}
    (h : ProjectedComparison F hs hf T) : CoordinateComparison F hs hf T where
  criterion := h.criterion
  lubinTate p _ := normalizedPeriod.to_single (h.lubinTate p)

end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

#print axioms BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.ProjectedComparison.full

end


-- IntegralResidueLabels
section



/-! # The residue label is intrinsic at every embedding of the coefficient field -/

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
open Polynomial PeriodMinors
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {H : Type u} [Group H] {d : H →* G p} {r : H →* Mˣ}
namespace LocalCrystal

open RationalLT Change Change.LocalModel Change.LocalModel.ScalarPeriods Change.LocalModel.ScalarPeriods.FieldData
variable {P : ScalarPeriods.{u} D} {W : P.ValuationData}
    {i : M →ₐ[ℚ_[p]] Hodge.TateFixed.A p}

open OverUnramified
variable {a : maximalUnramified p} {z : M} {f : ℕ} 

namespace StructuralFactor
open Algebra.TensorProduct

variable {T : Type u} [CommRing T] [Algebra ℚ_[p] T]
    {q : constants B M →ₐ[ℚ_[p]] T}
    {π : Mˣ} {α : T}

namespace Coordinates

section Integers

variable {O₀ F : Type u} [CommRing O₀] [Field F] [Algebra ℤ_[p] O₀]
    [Algebra ℤ_[p] F] [Algebra O₀ F] [IsScalarTower ℤ_[p] O₀ F]
    [IsIntegralClosure O₀ ℤ_[p] F]

/-- The integral embedding used before passing to residues. -/
def integralLabel (O₀ : Type u) [CommRing O₀] [Algebra ℤ_[p] O₀] [Algebra O₀ F]
    [IsScalarTower ℤ_[p] O₀ F] [IsIntegralClosure O₀ ℤ_[p] F]
    (a : F →ₐ[ℤ_[p]] Hodge.TateFixed.A p) : O₀ →+* Inertial.O p where
  toFun x := ⟨a (algebraMap O₀ F x), (isIntegral_algHom_iff a a.injective).mpr
    ((IsIntegralClosure.isIntegral_iff (A := O₀)).mpr ⟨x,rfl⟩)⟩
  map_one' := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)

theorem integralLabel.local_map [IsLocalRing O₀] (a : F →ₐ[ℤ_[p]] Hodge.TateFixed.A p) :
    IsLocalHom (integralLabel O₀ a) := by
  let j := integralLabel O₀ a
  letI := j.toAlgebra
  haveI : IsScalarTower ℤ_[p] O₀ (Inertial.O p) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    apply Subtype.ext
    change algebraMap ℤ_[p] (Hodge.TateFixed.A p) x =
      a (algebraMap O₀ F (algebraMap ℤ_[p] O₀ x))
    rw [← IsScalarTower.algebraMap_apply,a.commutes]
  haveI : Algebra.IsIntegral O₀ (Inertial.O p) :=
    ⟨fun x ↦ IsIntegral.tower_top (R := ℤ_[p])
      (Algebra.IsIntegral.isIntegral (R := ℤ_[p]) x)⟩
  have hm : (maximalIdeal (Inertial.O p)).comap j = maximalIdeal O₀ :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)
  refine ⟨fun x h ↦ ?_⟩
  by_contra hn
  have hx : x ∈ maximalIdeal O₀ := hn
  rw [← hm] at hx
  exact (show ¬ IsUnit (j x) from hx) h

theorem residueLabel (O₀ : Type u) [CommRing O₀] [IsLocalRing O₀]
    [Algebra ℤ_[p] O₀] [Algebra O₀ F] [IsScalarTower ℤ_[p] O₀ F]
    [IsIntegralClosure O₀ ℤ_[p] F] [Finite (ResidueField O₀)] [CharP (ResidueField O₀) p]
    (i s : F →ₐ[ℤ_[p]] Hodge.TateFixed.A p) :
    ∃ j : Fin (Nat.log p (Nat.card (ResidueField O₀))),
      ∀ (x : F) (u v : Inertial.O p), u.val = s x → v.val = i x →
        residue _ u = residue _ v ^ (p ^ j.val) := by
  letI := integralLabel.local_map (O₀ := O₀) i
  letI := integralLabel.local_map (O₀ := O₀) s
  obtain ⟨j,hj⟩ := CoefficientLabels.residue_exponent (p := p)
    (ResidueField.map (integralLabel O₀ i)) (ResidueField.map (integralLabel O₀ s))
  refine ⟨j, fun x u v hu hv ↦ ?_⟩
  have hi : IsIntegral ℤ_[p] (i x) := by rw [← hv]; exact v.property
  obtain ⟨y,rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := O₀)).mp
    ((isIntegral_algHom_iff i i.injective).mp hi)
  have h := hj (residue O₀ y)
  rw [ResidueField.map_residue,ResidueField.map_residue] at h
  rw [show u = integralLabel O₀ s y from Subtype.ext hu,
      show v = integralLabel O₀ i y from Subtype.ext hv]
  exact h

end Integers

theorem exists_residueIndex (V : Curves.Valuation.{u} p) [CharZero V.D] (κ : ℤ_[p] →+* V.D) :
    letI := (rationalScalar κ).toAlgebra
    ∀ i s : FractionRing V.D →ₐ[ℚ_[p]] Hodge.TateFixed.A p,
      ∃ j : Fin (Nat.log p (Nat.card (ResidueField V.D))), residueIndex i s j.val := by
  letI := (rationalScalar κ).toAlgebra
  letI := κ.toAlgebra
  haveI : IsScalarTower ℤ_[p] ℚ_[p] (FractionRing V.D) :=
    IsScalarTower.of_algebraMap_eq (R:=ℤ_[p]) (S:=ℚ_[p]) (A:=FractionRing V.D) fun x ↦
      (IsFractionRing.lift_algebraMap (g:=(algebraMap V.D (FractionRing V.D)).comp κ)
        ((IsFractionRing.injective V.D (FractionRing V.D)).comp (Coefficient.injective κ)) x).symm
  haveI : Module.Finite ℤ_[p] V.D := Coefficient.finite_scalar_map κ
  haveI : IsIntegralClosure V.D ℤ_[p] (FractionRing V.D) :=
    IsIntegralClosure.of_isIntegrallyClosed _ _ _
  intro i s
  exact residueLabel V.D (i.restrictScalars ℤ_[p]) (s.restrictScalars ℤ_[p])

end Coordinates
end StructuralFactor
end LocalCrystal
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational
end


end


-- LabelledPeriodTensor
section



/-! # A single tensor with the labelled orders of a Lubin–Tate period -/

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
open Polynomial PeriodMinors
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {H : Type u} [Group H] {d : H →* G p} {r : H →* Mˣ}
namespace LocalCrystal

open RationalLT Change Change.LocalModel Change.LocalModel.ScalarPeriods Change.LocalModel.ScalarPeriods.FieldData
variable {P : ScalarPeriods.{u} D} {W : P.ValuationData}
    {i : M →ₐ[ℚ_[p]] Hodge.TateFixed.A p}

open OverUnramified
variable {a : maximalUnramified p} {z : M} {f : ℕ} 

namespace StructuralFactor
open Algebra.TensorProduct

variable {T : Type u} [CommRing T] [Algebra ℚ_[p] T]
    {q : constants B M →ₐ[ℚ_[p]] T}
    {π : Mˣ} {α : T}

namespace Coordinates

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open BUFM.PositiveBG.SinglePlace.Hodge

def admitsOrders (W : P.ValuationData) : Prop :=
  ∀ x : P.Y, x ≠ 0 → ∃ m : ℤ, leading W m x

theorem decreasing (W : P.ValuationData) : Antitone W.filtration := by
  letI := rationalOver P.j
  intro a b hab x hx
  change W.t ^ (-b) * x ∈ W.O at hx
  change W.t ^ (-a) * x ∈ W.O
  have hs : W.t ^ (b-a) ∈ W.O := by
    rw [← Int.toNat_of_nonneg (sub_nonneg.mpr hab),zpow_natCast]
    exact W.O.pow_mem W.positive _
  have ht := W.O.mul_mem hs hx
  rwa [← mul_assoc,← zpow_add₀ W.nz,show b-a + -b = -a by omega] at ht

theorem admitsOrders.exact_order (H : admitsOrders W) {m : ℤ} {x : P.Y}
    (hx : x ∈ W.filtration m ∧ x ∉ W.filtration (m + 1)) : leading W m x := by
  have hn : x ≠ 0 := by
    rintro rfl
    apply hx.2
    letI := rationalOver P.j
    change W.t ^ (-(m+1)) * 0 ∈ W.O
    rw [mul_zero]
    exact W.O.zero_mem
  obtain ⟨n,h⟩ := H x hn
  have he : m = n := by
    rcases lt_trichotomy m n with hl|he|hl
    · exact False.elim (hx.2 (decreasing W (show m + 1 ≤ n by omega) h.order.1))
    · exact he
    · exact False.elim (h.order.2 (decreasing W (show n + 1 ≤ m by omega) hx.1))
  exact he.symm ▸ h

def pureSum {n : ℕ} (x : Fin n → M) (b : Fin n → B.R) : constants B M :=
  ∑ j, x j ⊗ₜ[ℚ_[p]] (ULift.up (b j) : ULift.{u} B.R)

theorem exists_pureSum (z : constants B M) :
    ∃ (n : ℕ) (x : Fin n → M) (b : Fin n → B.R), z = pureSum (B:=B) x b := by
  obtain ⟨s,hs⟩ := TensorProduct.exists_finset z
  let e := (Fintype.equivFin (↥s)).symm
  refine ⟨_,fun j ↦ (e j).val.1,fun j ↦ (e j).val.2.down,?_⟩
  rw [hs,← Finset.sum_attach]
  exact (e.sum_comp (fun a : ↥s ↦ a.val.1 ⊗ₜ[ℚ_[p]] a.val.2)).symm

variable {n : ℕ} {x : Fin n → M} {b : Fin n → B.R}

theorem relative_sum : q (pureSum (B:=B) x b) = realize q x b := by
  rw [pureSum,map_sum]
  rfl

theorem relative_action (g : G p) :
    q (constantAction M B g (pureSum (B:=B) x b)) =
      realize q x (fun a ↦ B.σ g (b a)) := by
  simp only [pureSum,map_sum,action_pure,realize]

theorem relative_power (D : Logarithm B) (j : ℕ) :
    q (power (constantFrobenius D M) j (pureSum (B:=B) x b)) =
      realize q x (fun a ↦ (D.φ : B.R → B.R)^[j] (b a)) := by
  simp only [pureSum,map_sum,power_pure,realize]

theorem relative_embedding (P : ScalarPeriods.{u} D) (s : M →ₐ[ℚ_[p]] A p) (j : ℕ) :
    readAt P s (power (constantFrobenius D M) j (pureSum (B:=B) x b)) =
      evaluate P s x b j := by
  letI := rationalOver P.j
  simp only [pureSum,map_sum,power_pure,readAt_tmul,evaluate]

/-- The element over the maximal unramified subfield is written as the image of
a single element over the rational field. Its labelled orders are filtration
statements. No choices of tensor coordinates or leading coefficients enter. -/
structure LabelledPeriod (W : P.ValuationData) (i : M →ₐ[ℚ_[p]] A p)
    (d : H →* G p) (χ : H →* Mˣ) (π : Mˣ) (f : ℕ)
    (q : constants B M →ₐ[ℚ_[p]] T) (z : constants B M) : Prop where
  unit : IsUnit (q z)
  galois : ∀ g, q (constantAction M B (d g) z) =
    q (algebraMap M (constants B M) (χ g).val) * q z
  frobenius : q (power (constantFrobenius D M) f z) =
    q (algebraMap M (constants B M) π.val) * q z
  orders : ∀ (s : M →ₐ[ℚ_[p]] A p) (j : Fin f), residueIndex i s j.val →
    let y := readAt P s (power (constantFrobenius D M) j.val z)
    y ∈ W.filtration (labelOrder i s) ∧ y ∉ W.filtration (labelOrder i s + 1)

theorem LabelledPeriod.coordinates (ho : admitsOrders W)
    (hi : ∀ s, ∃ j : Fin f, residueIndex i s j.val)
    (h : LabelledPeriod W i d r π f q (pureSum (B:=B) x b)) :
    Equations W i d r π f q x b := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [← relative_sum]
    exact h.unit
  · intro g
    simpa only [relative_action,relative_sum] using h.galois g
  · simpa only [relative_power,relative_sum] using h.frobenius
  · intro s
    obtain ⟨j,hj⟩ := hi s
    exact ⟨j,hj,by
      rw [← relative_embedding]
      exact ho.exact_order (h.orders s j hj)⟩

def tensorPeriod (W : P.ValuationData) (i : M →ₐ[ℚ_[p]] A p) (d : H →* G p)
    (χ : H →* Mˣ) (π : Mˣ) (f : ℕ) : Prop :=
  letI := overField B i
  letI := field_tower B i
  let q := mapOfCompatibleSMul (GroundField i) ℚ_[p] M (ULift.{u} B.R)
  ∃ z, LabelledPeriod W i d χ π f q z

theorem tensorPeriod.one_period (ho : admitsOrders W)
    (hi : ∀ s, ∃ j : Fin f, residueIndex i s j.val)
    (h : tensorPeriod W i d r π f) : one W i d r π f := by
  letI := overField B i
  letI := field_tower B i
  obtain ⟨z,hz⟩ := h
  obtain ⟨n,x,b,rfl⟩ := exists_pureSum z
  exact ⟨n,x,b,hz.coordinates ho hi⟩

end Coordinates
end StructuralFactor
end LocalCrystal
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational
end


end


-- JrRecDuality
section




/-! # Assembly of the finite arithmetic duality input -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open AlgebraicUnits AlgebraicUnits.Chart
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000


open Sites Module SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading

/-- Local Euler characteristic at an arbitrary finite extension of ℚ_ℓ,
written without denominators. -/
def LocalEuler.{a} : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (F : Type a) [Field F] [Algebra ℚ_[l] F]
    [FiniteDimensional ℚ_[l] F] (p : ℕ) [Fact p.Prime] (b : ℕ), 0 < b →
    ∀ (M : Type a) [AddCommGroup M] [Finite M] (A : Action (GK F) M),
      IsLocallyConstant A → (∀ x, p^b • x = (0 : M)) →
      Nat.card (Segment.HOne A) =
        Nat.card (invariants A) * Nat.card (HTwo A) *
          Nat.card M ^ (if l = p then finrank ℚ_[l] F else 0)

theorem LocalEuler.completed (E : LocalEuler.{u}) (K : Type u) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] : CompletedEuler K p := by
  intro v b hb M _ _ A ha hm
  let l := Primes.below v
  letI : Fact l.Prime := ⟨RationalSet.prime v⟩
  obtain ⟨w,hw⟩ := Reduction.prime_above v
  let t : PointAt K l := ⟨v,w,rfl,hw⟩
  letI := structureMap t
  haveI := SinglePlace.OrdinaryGrading.finite t
  have h := E l (localField t) p b hb M A ha hm
  have hd : finrank ℚ_[l] (localField t) = Sites.degree v := local_degree t
  rw [hd,two_order] at h
  obtain ⟨r,hr⟩ := primary_order hm
  rw [hr,normalized_finite,←hr]
  exact h

/-- The standard finite-coefficient inputs. A single Brauer invariant
at a completion is used for all p. No Artin symbol is included. -/
structure Duality.{a} : Prop where
  localEuler : LocalEuler.{a}
  globalEuler : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
    Liu.Formula K p
  dimension : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
    Poitou.LocalDimension K p
  poitou : ∀ (K : Type a) [Field K] [NumberField K],
    ∃ I : ∀ v : Place K, Poitou.LocalInvariant v, ∀ (p : ℕ) [Fact p.Prime], Poitou.Terminal I p
  compactDual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime], CompactDual.At K p

theorem Duality.kernel (H : Duality.{u}) (d : FiniteReciprocity.{u}) (K : Type u)
    [Field K] [NumberField K] : Published.KernelPairings d K := by
  obtain ⟨I,hI⟩ := H.poitou K
  exact {
    finite := fun p _ ↦ H.localEuler.completed K p
    global := fun p _ ↦ Liu.ordinary (H.globalEuler K p)
    three := fun _ p _ ↦ Poitou.real_injective (H.dimension K p) (hI p) (H.compactDual K p)
    exactness := ⟨Poitou.chosen d I,fun _ p _ ↦ Poitou.per_place d I (Poitou.two (hI p))⟩
    cups := fun _ p _ ↦ CompactDual.detects (H.compactDual K p) }

end BUFM.PositiveBG.Journal
end

#print axioms BUFM.PositiveBG.Journal.Duality.kernel

end


-- JrRecEGA
section



/-! # Affine applications of the regularity and finiteness statements of EGA IV -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Geometry.Fibres.Change
open IsLocalRing
open scoped TensorProduct
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 340000

/-- Geometrically regular formal fibres at all primes. -/
def GRing (A : Type u) [CommRing A] : Prop :=
  ∀ (P : Ideal A) [P.IsPrime],
    let D := Localization.AtPrime P
    TensorFibres (algebraMap D (AdicCompletion (maximalIdeal D) D))

def Normal (A : Type u) [CommRing A] : Prop :=
  ∀ (P : Ideal A) [P.IsPrime], NormalLocal (Localization.AtPrime P)

/-- EGA IV.4, 17.5.2 over a field. EGA IV.2, 6.8.3(i), 7.4.5,
7.4.6, 6.14.1 and the complete local case of 7.6.5. -/
structure EGA.{a} : Prop where
  field : ∀ (k D : Type a) [Field k] [CommRing D] [Algebra k D] [Algebra.Smooth k D]
    (P : Ideal D) [P.IsPrime], RegularLocal (Localization.AtPrime P)
  compose : ∀ {B D F : Type a} [CommRing B] [CommRing D] [CommRing F]
    [IsNoetherianRing B] [IsNoetherianRing D] [IsNoetherianRing F]
    (f : B →+* D) (g : D →+* F), Flat f → TensorFibres f → Flat g → TensorFibres g →
      TensorFibres (g.comp f)
  complete : ∀ (A : Type a) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A], GRing A
  finiteType : ∀ (A B : Type a) [CommRing A] [CommRing B] [IsNoetherianRing A]
    [Algebra A B] [Algebra.FiniteType A B], GRing A → GRing B
  adic : ∀ (A : Type a) [CommRing A] [IsNoetherianRing A], GRing A →
    ∀ J : Ideal A, TensorFibres (algebraMap A (AdicCompletion J A))
  normal : ∀ {B D : Type a} [CommRing B] [CommRing D]
    [IsNoetherianRing B] [IsNoetherianRing D] (f : B →+* D),
    Normal B → Flat f → TensorFibres f → Normal D
  japanese : ∀ (A : Type a) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] (B : Type a) [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] [IsDomain B] (L : Type a) [Field L]
    [Algebra (FractionRing B) L] [Algebra B L] [IsScalarTower B (FractionRing B) L]
    [FiniteDimensional (FractionRing B) L], Module.Finite B (integralClosure B L)

theorem normal_at {A : Type u} [CommRing A] (h : NormalLocal A) : Normal A := by
  obtain ⟨_,_,_⟩ := h
  intro P _
  exact ⟨inferInstance,inferInstance,
    isIntegrallyClosed_of_isLocalization _ _ P.primeCompl_le_nonZeroDivisors⟩

theorem at_closed {A : Type u} [CommRing A] [IsLocalRing A] (h : Normal A) : NormalLocal A := by
  let P := maximalIdeal A
  letI : IsLocalization P.primeCompl A :=
    IsLocalization.at_units _ (fun x hx ↦ by_contra fun he ↦ hx he)
  exact (h P).transfer (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) A).toRingEquiv

theorem EGA.classicalMaps (h : EGA.{u}) : ClassicalMaps.{u} where
  smooth := by
    intro A D _ _ ad _ _
    unfold TensorFibres
    rw [show (algebraMap A D).toAlgebra = ad from Algebra.algebra_ext _ _ (fun _ ↦ rfl)]
    intro E _ k _ N _
    letI := k.toAlgebra
    let e := (Algebra.TensorProduct.comm A E D).toRingEquiv
    exact transfer_fibre e N (h.field E (E ⊗[A] D) _)
  compose := h.compose
  excellent := by
    intro A B _ _ _ _ _ _ _ J
    haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
    intro E _ k hk N _
    exact h.adic B (h.finiteType A B (h.complete A)) J k hk N
  normal := fun f hb hf ht ↦ at_closed (h.normal f (normal_at hb) hf ht)

theorem EGA.normalize (h : EGA.{u}) : Canonical.Nagata.{u} := by
  intro A _ _ _ _ _
  exact h.japanese A A (FractionRing A)

end BUFM.Geometry.Fibres.Change
end
#print axioms BUFM.Geometry.Fibres.Change.EGA.classicalMaps
#print axioms BUFM.Geometry.Fibres.Change.EGA.normalize

end


-- JrRecRegular
section




/-! # The cotangent criterion and localization of regular local rings -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Geometry.EmbeddingDimension
open IsLocalRing Module Parameters
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 270000

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

abbrev rank (A : Type u) [CommRing A] [IsLocalRing A] :=
  finrank (ResidueField A) (CotangentSpace A)

theorem generates_iff {d : ℕ} (v : Fin d → maximalIdeal A) :
    Submodule.span (ResidueField A) (Set.range ((maximalIdeal A).toCotangent ∘ v)) = ⊤ ↔
      maximalIdeal A = equations ((maximalIdeal A).subtype ∘ v) := by
  rw [Set.range_comp,CotangentSpace.span_image_eq_top_iff,
    ← (Submodule.map_injective_of_injective (Submodule.injective_subtype (maximalIdeal A))).eq_iff,
    Submodule.map_span,Submodule.map_top,Submodule.range_subtype,← Set.range_comp]
  exact eq_comm

theorem generators (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ∃ v : Fin (rank A) → A, maximalIdeal A = equations v := by
  let b := Module.finBasis (ResidueField A) (CotangentSpace A)
  choose v hv using fun i ↦ (maximalIdeal A).toCotangent_surjective (b i)
  refine ⟨_,(generates_iff v).mp ?_⟩
  rw [show (maximalIdeal A).toCotangent ∘ v = b from funext hv]
  exact b.span_eq

theorem rank_le {d : ℕ} {v : Fin d → A} (h : maximalIdeal A = equations v) :
    rank A ≤ d := by
  let w : Fin d → maximalIdeal A := fun i ↦ ⟨v i,h.ge (Ideal.subset_span ⟨i,rfl⟩)⟩
  have hw := (generates_iff w).mpr h
  have ht : finrank (ResidueField A)
      (Submodule.span (ResidueField A) (Set.range ((maximalIdeal A).toCotangent ∘ w))) ≤
      Fintype.card (Fin d) := finrank_range_le_card _
  rwa [hw,finrank_top,Fintype.card_fin] at ht

theorem dim_le (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ringKrullDim A ≤ rank A := by
  obtain ⟨v,hv⟩ := generators A
  have hm : maximalIdeal A ∈ (equations v).minimalPrimes := by
    rw [← hv]
    exact ⟨⟨inferInstance,le_rfl⟩,fun _ h _ ↦ h.2⟩
  have h := HeightBound.height (rank A) v (maximalIdeal A) hm
  rwa [localization_max (maximalIdeal A) le_rfl] at h

theorem criterion (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    RegularLocal A ↔ ringKrullDim A = rank A := by
  constructor
  · rintro ⟨_,inst,d,hd,v,hv⟩
    have he : inst = (inferInstance : IsLocalRing A) := Subsingleton.elim _ _
    refine le_antisymm (dim_le A) ?_
    rw [hd]
    exact Nat.cast_le.mpr (rank_le hv)
  intro h
  exact ⟨inferInstance,inferInstance,rank A,h,generators A⟩

/-- Auslander–Buchsbaum, Theorem 1.11 in embedding-dimension form. -/
def Localization.{a} : Prop :=
  ∀ (A : Type a) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    ringKrullDim A = rank A → ∀ (P : Ideal A) [P.IsPrime],
      ringKrullDim (_root_.Localization.AtPrime P) = rank (_root_.Localization.AtPrime P)

theorem Localization.regular (h : Localization.{u}) : FlatCut.LocalizationRegular.{u} := by
  intro R _ hr P _
  haveI := hr.1
  obtain ⟨i,_⟩ := hr.2
  haveI : IsNoetherianRing (_root_.Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  exact (criterion _).mpr (h R ((criterion R).mp hr) P)

end BUFM.Geometry.EmbeddingDimension
end
#print axioms BUFM.Geometry.EmbeddingDimension.Localization.regular

end


-- JrRecThorne
section


/-! # Transport of the two component statements in Thorne, Proposition 3.16 -/
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 310000
namespace FixedResidue
open Primes NormSymbol PositiveBG.PlaceRing.DirectArtin
attribute [local instance] local_top
namespace UnitType

open FiniteComparison.FiniteExtensions.Independent

/-- One object as in Proposition 3.16 for each applicable type.
No compatibility of objects or of presentations is assumed. -/
def Thorne (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {A ι : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
    [CharP (ResidueField A) p] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    [TopologicalSpace V.D] [CompactSpace V.D] [T2Space V.D] [IsTopologicalRing V.D]
    {a : A} {q : ℕ},
    PadicIntegers p A → PadicIntegers ℓ V.D → ℓ ≠ p →
    Irreducible a → IsPrimePow q → q ≡ 1 [MOD p] → Nat.card (ResidueField V.D) = q →
    ∀ (χ : ι → V.Dˣ →* Aˣ),
    (∀ i, IsLocallyConstant (χ i) ∧ (∀ u, residue A (χ i u) = 1) ∧ (Set.range (χ i)).Finite) →
    ((∀ i, χ i = 1) ∨ Function.Injective χ) →
    ∀ (C : CompleteSymbol V.D), C.PrimeTest →
    ∃ X : Yoneda.Source A, Presented C χ X ∧
      (∀ P ∈ minimalPrimes X.R, ringKrullDim (X.R ⧸ P) = (↑(Fintype.card ι ^ 2)) + 1 ∧
        CharZero (X.R ⧸ P)) ∧
      ((∀ i, χ i = 1) → UniqueLift X.R (X.l a)) ∧
      (Function.Injective χ → IrreducibleSpectrum X.R)

theorem Thorne.components {p : ℕ} [Fact p.Prime] (H : Thorne.{u} p)
    (d : FiniteReciprocity.{u}) : Components d p := by
  intro A ι _ _ _ _ _ _ _ _ _ _ ℓ _ V _ _ _ _ _ a q ha hv hne hu hq he hn χ hχ X hX
  by_cases h : (∀ i, χ i = 1) ∨ Function.Injective χ
  case neg => exact ⟨fun e ↦ (h e).elim,fun e ↦ (h (.inl e)).elim,fun e ↦ (h (.inr e)).elim⟩
  let C := (d V.D).finiteLaws.symbol
  obtain ⟨Y,hY,hw,hr,hi⟩ := H ha hv hne hu hq he hn χ hχ h C (d V.D).finiteLaws.prime
  obtain ⟨φ,hφ⟩ := arithmetic_lift (A:=V.D) ℓ
  obtain ⟨T⟩ := PositiveBG.Published.deriveTame.localTame ℓ V.D φ hφ
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=(ResidueField V.D)ˣ)
  obtain ⟨r⟩ := residue_coordinate T g rfl
  obtain ⟨η,hη,he'⟩ := compatible_characters (χ:=χ) r hg C hne (fun i ↦ (hχ i).2)
  let ψ := characters r η
  have hψ (i) : IsLocallyConstant (ψ i) := (smooth_characters r hη i).1
  have hm : character C hψ = χ := by
    funext i
    apply MonoidHom.ext
    intro u
    obtain ⟨x,_,hx⟩ := inertia_for_unit C u
    rw [value hψ C i hx,show ψ i x = _ from he' i x u hx,inv_inv]
  have natural (Z : Yoneda.Source A) (hz : Presented C χ Z) :
      Natural Z.l (fun x ↦ ResiduePower V.D x 1) ψ :=
    presented hψ C (by rw [hm]; exact hz)
  obtain ⟨f,hf⟩ := Yoneda.representing_iso (X:=X) (Y:=Y) (natural X hX) (natural Y hY)
  have h₀ : Whole Y.R (Y.l a) (Fintype.card ι ^ 2) := by
    intro P hP
    obtain ⟨hd,hc⟩ := hw P hP
    refine ⟨hd,fun e ↦ ?_⟩
    have hp : a ∣ (p : A) := by
      rw [← Ideal.mem_span_singleton,← (IsDiscreteValuationRing.irreducible_iff_uniformizer a).mp hu,
        ← residue_eq_zero_iff,map_natCast,CharP.cast_eq_zero]
    have hp' := Ideal.Quotient.eq_zero_iff_mem.mpr (P.mem_of_dvd (map_dvd Y.l hp) e)
    rw [map_natCast,map_natCast] at hp'
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp'
  rw [← hf a]
  exact ⟨fun _ ↦ Yoneda.whole f h₀,fun e ↦ Yoneda.unique_lift f (hr e),
    fun e ↦ Yoneda.irreducible f (hi e)⟩

end UnitType
end FixedResidue
end BUFM.TameGeometry.MatrixTheorem
end
#print axioms BUFM.TameGeometry.MatrixTheorem.FixedResidue.UnitType.Thorne.components

end


-- JrRecTop
section


/-! # The two local-cohomology assertions used in positive dimension -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Geometry.Parameters.Punctured.Cohomology
open IsLocalRing CategoryTheory CategoryTheory.Limits ModuleCat
open scoped ZeroObject
universe u
set_option maxHeartbeats 2000000

/-- Brodmann and Rung (1.5) and (1.6), applied to the module A. -/
structure BrodmannRung.{a} : Prop where
  above : ∀ (A : Type a) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
    [IsAdicComplete (maximalIdeal A) A] (I : Ideal A), 0 < ringKrullDim (A ⧸ I) →
      ∀ i : ℕ, ringKrullDim A ≤ i → IsZero ((localCohomology I i).obj (ModuleCat.of A A))
  infinite : ∀ (A : Type a) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (d : ℕ), 0 < d → ringKrullDim A = d →
    ¬ Module.Finite A ((localCohomology (maximalIdeal A) d).obj (ModuleCat.of A A))

theorem BrodmannRung.top (h : BrodmannRung.{u}) : TopDegree.{u} where
  vanish := by
    intro A _ _ _ _ _ d hd I hi
    exact (trivial _).mp (h.above A I hi d hd.le)
  nonzero := by
    intro A _ _ _ d hd he
    by_contra hn
    haveI := not_nontrivial_iff_subsingleton.mp hn
    apply h.infinite A d hd he
    exact Module.Finite.of_surjective (0 : A →ₗ[A] groups (maximalIdeal A) d)
      (fun y ↦ ⟨0,Subsingleton.elim _ _⟩)

end BUFM.Geometry.Parameters.Punctured.Cohomology
end
#print axioms BUFM.Geometry.Parameters.Punctured.Cohomology.BrodmannRung.top

end


-- JrRecSupport
section












/-! # From the individual journal statements to the arithmetic support fields -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes TameGeometry Geometry
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open SingleBlock.Components.Algebraic
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 390000

/-- Source statements independent of any choices of local reciprocity maps. -/
structure Support.{a} : Prop where
  count : ∀ (K : Type a) [Field K] [NumberField K], IntegralLevels.ClassCount K
  rank : RationalRank
  pairings : Duality.{a}
  power : NikolovSegal.{a}
  borel : BorelSpringer.{a}
  semisimple : Steinberg.{a}
  regular : EmbeddingDimension.Localization.{a}
  ega : Fibres.Change.EGA.{a}
  cohomology : Parameters.Punctured.Cohomology.BrodmannRung.{a}
  framed : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.UnitType.Thorne.{a} p
  products : TensorCompletion.LemmaThreeDVR.{a}

theorem Support.arithmetic (h : Support.{u}) (d : FiniteReciprocity.{u}) :
    Published.SupportArithmetic d where
  split := fun K _ _ ↦ (h.count K).density
  localGen := h.rank.generators
  dual := h.pairings.kernel d
  powers := NikolovSegal.powers h.power
  borel := structural h.borel h.semisimple
  regular := h.regular.regular
  series := h.ega.classicalMaps
  cohomology := h.cohomology.top
  normalize := h.ega.normalize
  old := fun p _ ↦ MatrixTheorem.FixedResidue.UnitType.Thorne.components (h.framed p) d
  products := h.products.products

end BUFM.PositiveBG.Journal
end
#print axioms BUFM.PositiveBG.Journal.Yoshida.finite
#print axioms BUFM.PositiveBG.Journal.Fesenko.finite
#print axioms BUFM.PositiveBG.Journal.Labute.localPresentation
#print axioms BUFM.PositiveBG.Journal.Support.arithmetic

end


-- JrRecLimSupport
section



/-! The support input with compact duality taken at the cochain level. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes TameGeometry Geometry
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open SingleBlock.Components.Algebraic
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 390000

structure BarDuality.{a} : Prop where
  localEuler : LocalEuler.{a}
  globalEuler : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
    Liu.Formula K p
  dimension : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
    Poitou.LocalDimension K p
  poitou : ∀ (K : Type a) [Field K] [NumberField K],
    ∃ I : ∀ v : Place K, Poitou.LocalInvariant v, ∀ (p : ℕ) [Fact p.Prime], Poitou.Terminal I p
  compactDual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime], CompactDual.Bar.Printed451 K p

theorem BarDuality.toDuality (H : BarDuality.{u}) : Duality.{u} where
  localEuler := H.localEuler
  globalEuler := H.globalEuler
  dimension := H.dimension
  poitou := H.poitou
  compactDual := fun K _ _ p _ ↦ CompactDual.Bar.published (H.compactDual K p)

structure BarSupport.{a} : Prop where
  count : ∀ (K : Type a) [Field K] [NumberField K], IntegralLevels.ClassCount K
  rank : RationalRank
  pairings : BarDuality.{a}
  power : NikolovSegal.{a}
  borel : BorelSpringer.{a}
  semisimple : Steinberg.{a}
  regular : EmbeddingDimension.Localization.{a}
  ega : Fibres.Change.EGA.{a}
  cohomology : Parameters.Punctured.Cohomology.BrodmannRung.{a}
  framed : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.UnitType.Thorne.{a} p
  products : TensorCompletion.LemmaThreeDVR.{a}

theorem BarSupport.toSupport (H : BarSupport.{u}) : Support.{u} where
  count := H.count
  rank := H.rank
  pairings := H.pairings.toDuality
  power := H.power
  borel := H.borel
  semisimple := H.semisimple
  regular := H.regular
  ega := H.ega
  cohomology := H.cohomology
  framed := H.framed
  products := H.products

theorem BarSupport.arithmetic (h : BarSupport.{u}) (d : FiniteReciprocity.{u}) :
    Published.SupportArithmetic d :=
  h.toSupport.arithmetic d

end BUFM.PositiveBG.Journal
end

#print axioms BUFM.PositiveBG.Journal.BarSupport.arithmetic

end


-- JrRecCesLocal
section


/-! Local degree-two to degree-zero duality with the Tate norm at a
real place.  The norm dies prior to taking any Brauer invariant. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.Poitou
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 490000
open CompactDual.Bar
namespace Ces

variable {G M N : Type u} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [AddCommGroup N] {A : Action G M} {D : Action G N}
    {s : Option G} {c : G}

def normMap (B : Action G M) (s : Option G) : M →+ M :=
  match s with
  | none => 0
  | some g => AddMonoidHom.mk' (fun x ↦ x + B g x)
    (by intro x y; simp only [map_add]; abel)

omit [TopologicalSpace G] in
theorem norm_invariant (B : Action G M) (hs : ∀ c, s = some c → Involution c) :
    (normMap B s).range ≤ invariants B := by
  rintro _ ⟨x,rfl⟩
  apply (mem_invariants _).mpr
  intro g
  cases s with
  | none => exact map_zero _
  | some c =>
    have hc := hs c rfl
    change B g (x + B c x) = x + B c x
    rcases hc.split g with rfl|rfl
    · rw [map_one,AddMonoid.End.one_apply]
    rw [map_add,←CompactSupport.act_mul,hc.square,map_one,AddMonoid.End.one_apply,add_comm]

abbrev LocalZero (B : Action G M) (s : Option G) :=
  coho (normMap B s).range (invariants B)

abbrev zeroClass (B : Action G M) (s : Option G) :=
  cl (normMap B s).range (invariants B)

omit [TopologicalSpace G] in
theorem unmodified (B : Action G M) : Function.Injective (zeroClass B none) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x,hx⟩ := (zero_iff z).mp hz
  exact Subtype.ext hx.symm

theorem norm_boundary [T2Space G] (hc : Involution c)
    (z : ZTwo A) (y : M) (hy : y + A c y = AtReal.entry c z) :
    qTwo A z = 0 := by
  haveI : Finite G := has_finite hc
  haveI : DiscreteTopology G := inferInstance
  unfold AtReal.entry at hy
  apply (zero_iff _).mpr
  let b : G → M := fun g ↦ z.val 1 1 + if g = 1 then 0 else y
  refine ⟨b,IsLocallyConstant.of_discrete _,?_⟩
  funext g k
  rcases hc.split g with rfl|rfl
  · simp [left_unit z.property.2,d₁,b]
  rcases hc.split k with rfl|rfl
  · rw [right_unit z.property.2]
    simp [d₁,b,hc.ne]
  simp only [d₁,b,hc.square,if_pos,if_neg hc.ne,add_zero,map_add]
  rw [sub_eq_iff_eq_add.mp hy.symm]
  abel

def evaluate (y : invariants (dual A D)) : ZTwo A →+ ZTwo D where
  toFun x := by
    refine ⟨fun g h ↦ y.val (x.val g h),x.property.1.comp y.val,?_⟩
    intro g h k
    have t := congrArg y.val (show d₂ A x.val g h k = 0 from x.property.2 g h k)
    rw [d₂,map_sub,map_add,map_sub,map_zero,inv_equivariant] at t
    exact t
  map_zero' := Subtype.ext (funext fun _ ↦ funext fun _ ↦ map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ funext fun _ ↦ map_add _ _ _)

theorem evaluate_boundaries (y : invariants (dual A D))
    (x : ZTwo A) (hx : qTwo _ x = 0) : qTwo D (evaluate y x) = 0 := by
  obtain ⟨t,ht,he⟩ := (zero_iff x).mp hx
  apply (zero_iff _).mpr
  refine ⟨y.val ∘ t,ht.comp y.val,?_⟩
  funext g h
  change y.val (x.val g h) = _
  rw [he,d₁,map_sub,map_add,inv_equivariant]
  rfl

def evalClass (y : invariants (dual A D)) : HTwo A →+ HTwo D :=
  descent (qTwo A) (onto _ _) ((qTwo D).comp (evaluate y)) (evaluate_boundaries y)

theorem evalClass_on (y : invariants (dual A D)) (x : ZTwo A) :
    evalClass y (qTwo A x) = qTwo D (evaluate y x) := by
  rw [evalClass,descent_apply]
  rfl

theorem eval_norm [T2Space G] (hc : Involution c) (y : invariants (dual A D))
    (f : M →+ N) (hy : f + (dual A D c f) = y.val) (x : HTwo A) :
    evalClass y x = 0 := by
  obtain ⟨z,rfl⟩ := onto _ _ x
  rw [evalClass_on]
  apply norm_boundary hc _ (f (AtReal.entry c z))
  have he : AtReal.entry c (evaluate y z) = y.val (AtReal.entry c z) := by
    rw [AtReal.entry,AtReal.entry,map_sub,inv_equivariant]
    rfl
  rw [he,←hy,AddMonoidHom.add_apply]
  have h := dual_eval A D c f (AtReal.entry c z)
  rw [entry_fixed hc z] at h
  rw [h]


def evaluation (x : HTwo A) : invariants (dual A D) →+ HTwo D :=
  AddMonoidHom.mk' (fun y ↦ evalClass y x) (by
    intro y z
    obtain ⟨a,rfl⟩ := onto _ _ x
    change evalClass (y+z) (qTwo A a) = evalClass y (qTwo A a) + evalClass z (qTwo A a)
    rw [evalClass_on,evalClass_on,evalClass_on,←map_add]
    exact congrArg (qTwo D) (Subtype.ext rfl))

variable [T2Space G] (hs : ∀ c, s = some c → Involution c)

include hs in
theorem vanishes (x : HTwo A) (y : invariants (dual A D))
    (hy : zeroClass (dual A D) s y = 0) : evaluation x y = 0 := by
  obtain ⟨f,hf⟩ := (zero_iff y).mp hy
  cases s with
  | none =>
    have h : y = 0 := Subtype.ext hf.symm
    exact h ▸ map_zero _
  | some c => exact eval_norm (hs c rfl) y f hf x

def localCup (A : Action G M) (D : Action G N) :
    HTwo A →+ (LocalZero (dual A D) s →+ HTwo D) :=
  AddMonoidHom.mk' (fun x ↦ descent (zeroClass (dual A D) s) (onto _ _)
    (evaluation x) (vanishes hs x)) (by
      intro x z
      apply AddMonoidHom.ext
      intro y
      obtain ⟨y,rfl⟩ := onto _ _ y
      rw [AddMonoidHom.add_apply,descent_apply,descent_apply,descent_apply]
      exact map_add (evalClass y) x z)

theorem localCup_value (x : HTwo A) (y : invariants (dual A D)) :
    localCup hs A D x (zeroClass (dual A D) s y) = evalClass y x :=
  descent_apply _ _ _ _ _

end Ces
end BUFM.PositiveBG.Journal.Poitou
end

#print axioms BUFM.PositiveBG.Journal.Poitou.Ces.eval_norm
#print axioms BUFM.PositiveBG.Journal.Poitou.Ces.localCup_value

end


-- JrRecCesGlobal
section


/-! The adelic product, its restriction to global fixed classes, and
the last Poitou–Tate arrow. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.Poitou
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 490000
open CompactDual.Bar
namespace Ces

variable {G U M N : Type u} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [AddCommGroup N] {A : Action G M} {D : Action G N}
    (Ω : Places G U) (s : Splice Ω)

abbrev localDual (A : Action G M) (D : Action G N) (v : U) :=
  dual (A.comp (Ω.i v)) (D.comp (Ω.i v))

def restrict (A : Action G M) (D : Action G N) (v : U) :
    invariants (dual A D) →+ invariants (localDual Ω A D v) :=
  (invariants (dual A D)).subtype.codRestrict _ (by
    intro y
    apply (mem_invariants _).mpr
    intro g
    apply AddMonoidHom.ext
    intro m
    change dual (A.comp (Ω.i v)) (D.comp (Ω.i v)) g y.val m = y.val m
    rw [dual_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
      ←inv_equivariant, map_inv, CompactSupport.act_inv])

abbrev TateZero (A : Action G M) (D : Action G N) :=
  ∀ v, LocalZero (localDual Ω A D v) (s v)

def locZero (A : Action G M) (D : Action G N) :
    invariants (dual A D) →+ TateZero Ω s A D where
  toFun y v := zeroClass _ _ (restrict Ω A D v y)
  map_zero' := by funext v; rw [map_zero,map_zero]; rfl
  map_add' x y := by funext v; rw [map_add,map_add]; rfl

theorem loc_injective (A : Action G M) (D : Action G N)
    {v : U} (hv : s v = none) : Function.Injective (locZero Ω s A D) := by
  intro x y h
  have h' : zeroClass _ (s v) (restrict Ω A D v x) =
      zeroClass _ (s v) (restrict Ω A D v y) := congrFun h v
  rw [hv] at h'
  have e := unmodified _ h'
  exact Subtype.ext (congrArg (fun t : invariants (localDual Ω A D v) ↦ t.val) e)

variable [∀ v, T2Space (Ω.D v)]
  (hs : ∀ v c, s v = some c → Involution c)

def products (A : Action G M) (D : Action G N) :
    LTwo A Ω →+ (TateZero Ω s A D →+ LTwo D Ω) where
  toFun x :=
    { toFun y v := localCup (hs v) (A.comp (Ω.i v)) (D.comp (Ω.i v)) (x v) (y v)
      map_zero' := funext fun _ ↦ map_zero _
      map_add' _ _ := funext fun _ ↦ map_add _ _ _ }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    funext v
    change localCup (hs v) _ _ 0 (y v) = 0
    rw [map_zero]
    rfl
  map_add' x z := by
    apply AddMonoidHom.ext
    intro y
    funext v
    change localCup (hs v) _ _ (x v + z v) (y v) = _
    rw [map_add]
    rfl

theorem restriction_product (x : LTwo A Ω) (y : invariants (dual A D)) :
    products Ω s hs A D x (locZero Ω s A D y) = FinalArrow.productEval y Ω x := by
  funext v
  change localCup (hs v) _ _ (x v) (zeroClass _ _ (restrict Ω A D v y)) =
    FinalArrow.onClasses y Ω v (x v)
  rw [localCup_value]
  obtain ⟨a,ha⟩ := onto _ _ (x v)
  rw [←ha]
  exact (evalClass_on _ a).trans (FinalArrow.onClasses_mk y v a).symm

def adelic (t : LTwo D Ω →+ CompactSupport.Circle) (A : Action G M) :
    LTwo A Ω →+ (TateZero Ω s A D →+ CompactSupport.Circle) :=
  AddMonoidHom.mk' (fun x ↦ t.comp (products Ω s hs A D x)) (by
    intro x y
    apply AddMonoidHom.ext
    intro z
    simp only [map_add,AddMonoidHom.comp_apply,AddMonoidHom.add_apply])

theorem restriction_pair (t : LTwo D Ω →+ CompactSupport.Circle)
    (x : LTwo A Ω) (y : invariants (dual A D)) :
    adelic Ω s hs t A x (locZero Ω s A D y) = FinalArrow.pairing t A x y :=
  congrArg t (restriction_product Ω s hs x y)


theorem last_arrow (t : LTwo D Ω →+ CompactSupport.Circle) (A : Action G M)
    (hv : ∃ v, s v = none)
    (hp : Function.Surjective (adelic Ω s hs t A))
    (ho : ∀ x, x ∈ (locTwo A Ω).range ↔
      ∀ y ∈ (locZero Ω s A D).range, adelic Ω s hs t A x y = 0) :
    Function.Exact (locTwo A Ω) (FinalArrow.pairing t A) ∧
    Function.Surjective (FinalArrow.pairing t A) := by
  constructor
  · rw [AddMonoidHom.exact_iff]
    ext x
    rw [ho,AddMonoidHom.mem_ker]
    symm
    constructor
    · intro hx
      apply AddMonoidHom.ext
      intro y
      exact (restriction_pair Ω s hs t x y).symm.trans (hx _ ⟨y,rfl⟩)
    intro hx y hy
    obtain ⟨z,rfl⟩ := hy
    exact (restriction_pair Ω s hs t x z).trans (DFunLike.congr_fun hx z)
  intro f
  obtain ⟨v,hv⟩ := hv
  obtain ⟨g,hg⟩ :=
    (Module.Baer.of_divisible CompactSupport.Circle).extension_property_addMonoidHom
      (locZero Ω s A D) (loc_injective Ω s A D hv) f
  obtain ⟨x,rfl⟩ := hp g
  exact ⟨x,AddMonoidHom.ext fun y ↦
    (restriction_pair Ω s hs t x y).symm.trans (DFunLike.congr_fun hg y)⟩

end Ces
end BUFM.PositiveBG.Journal.Poitou
end

#print axioms BUFM.PositiveBG.Journal.Poitou.Ces.last_arrow

end
