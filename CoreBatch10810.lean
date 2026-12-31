import CoreBatch10760
import Packed743.B0064
import Packed743.B0037
import CoreBatch00561


-- Extended755.E029
section



/-! # Translation of every filtration step by a power of the Tate period -/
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
theorem parameter_product : Canonical.multiplicative (step P W) := by
  intro a b x y hx hy
  change W.t ^ (-(a+b)) * (x*y) ∈ W.O
  have hm := W.O.mul_mem (show W.t ^ (-a) * x ∈ W.O from hx)
    (show W.t ^ (-b) * y ∈ W.O from hy)
  rw [show -(a+b) = -a + -b by omega,zpow_add₀ W.nz,mul_mul_mul_comm]
  exact hm

theorem parameter_shift : Canonical.shiftsToZero (step P W) := by
  intro a
  refine ⟨W.t ^ (-a),?_,fun z hz ↦ ?_⟩
  · change W.t ^ (-(-a)) * W.t ^ (-a) ∈ W.O
    rw [← zpow_add₀ W.nz,neg_add_cancel,zpow_zero]
    exact W.O.one_mem
  · change W.t ^ (-(0:ℤ)) * (W.t ^ (-a)*z) ∈ W.O at hz
    rw [neg_zero,zpow_zero,one_mul] at hz
    exact hz
end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational

end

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
def comparisonAtZero (ha : agrees P) : Prop :=
  letI : IsDomain (PlaceRing.O v.v) := (SinglePlace.OrdinaryGrading.integral v).domain
  letI : Field (localField v) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral v).domain
  letI := structureMap v
  letI := overConstants d hB P
  letI := (completionOver d hB).toRingHom.toAlgebra
  letI := ((localPeriods hB d).j.comp
    (AlgEquiv.refl : (localPeriods hB d).F ≃ₐ[ℚ_[p]] _).toAlgHom).toRingHom.toAlgebra
  criterionAtZero (R:=(localPeriods hB d).R) (onPeriodRing D) (overPeriod d hB P) (overLocal d hB P ha)
    (step P W) (constantOperator d hB h) (degree p)

theorem comparisonAtZero.full (ha : agrees P)
    (hc : comparisonAtZero d hB h P W ha) : comparison d hB h P W ha := by
  letI : IsDomain (PlaceRing.O v.v) := (SinglePlace.OrdinaryGrading.integral v).domain
  letI : Field (localField v) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral v).domain
  letI := structureMap v
  letI := overConstants d hB P
  letI := (completionOver d hB).toRingHom.toAlgebra
  letI := ((localPeriods hB d).j.comp
    (AlgEquiv.refl : (localPeriods hB d).F ≃ₐ[ℚ_[p]] _).toAlgHom).toRingHom.toAlgebra
  exact criterionAtZero.full hc (parameter_product P W) (parameter_shift P W)
end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational

end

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
def crystallineAtZero (F : Family.{u}) (m : Matches F)
    (H : F.base.rings.BaseLaws) (h : Valid F.base.rings.cris) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K] (v : PointAt K p),
    comparisonAtZero (position v) (h p) (H.all.stable p) (F.field p) (F.order p) (m.unramified p)

theorem crystallineAtZero.full {F : Family.{u}} {m : Matches F}
    {H : F.base.rings.BaseLaws} {h : Valid F.base.rings.cris}
    (c : crystallineAtZero F m H h) : crystallineComparison F m H h := by
  intro p _ K _ _ v
  exact comparisonAtZero.full _ _ _ _ _ _ (c v)
end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Extended755.E032
section



/-! # The crystalline criterion on one period ring at every finite completion -/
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
def fundamentalSurjection : Prop :=
  ∀ x : P.Y, ∃ z, onPeriodRing D z = z ∧ x - crystalline P z ∈ W.O

theorem fundamentalSurjection.on_field (he : fundamentalSurjection P W) :
  letI := overConstants d hB P
  letI := ((localPeriods hB d).j.comp
    (AlgEquiv.refl : (localPeriods hB d).F ≃ₐ[ℚ_[p]] _).toAlgHom).toRingHom.toAlgebra
  Canonical.scalarSurjection (R:=(localPeriods hB d).R) (onPeriodRing D) (overPeriod d hB P) (step P W) := by
  intro a
  obtain ⟨z,hz,hx⟩ := he a
  refine ⟨z,hz,?_⟩
  change W.t ^ (-(0:ℤ)) * (a-crystalline P z) ∈ W.O
  rwa [neg_zero,zpow_zero,one_mul]

theorem zeroth_subring :
  letI := overConstants d hB P
  letI := ((localPeriods hB d).j.comp
    (AlgEquiv.refl : (localPeriods hB d).F ≃ₐ[ℚ_[p]] _).toAlgHom).toRingHom.toAlgebra
  letI := scalarRing (overPeriod d hB P) ℚ_[p]
    ∃ O : Subalgebra ℚ_[p] P.Y, step P W 0 = (O : Set P.Y) := by
  refine ⟨W.O,?_⟩
  ext x
  change W.t ^ (-(0:ℤ)) * x ∈ W.O ↔ x ∈ W.O
  rw [neg_zero,zpow_zero,one_mul]
end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational

end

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
def crystalIso (ha : agrees P) : Prop :=
  letI : IsDomain (PlaceRing.O v.v) := (SinglePlace.OrdinaryGrading.integral v).domain
  letI : Field (localField v) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral v).domain
  letI := structureMap v
  letI := overConstants d hB P
  letI := (completionOver d hB).toRingHom.toAlgebra
  letI := ((localPeriods hB d).j.comp
    (AlgEquiv.refl : (localPeriods hB d).F ≃ₐ[ℚ_[p]] _).toAlgHom).toRingHom.toAlgebra
  criterionByComparison (R:=(localPeriods hB d).R) (onPeriodRing D) (overPeriod d hB P) (overLocal d hB P ha)
    (step P W) (constantOperator d hB h) (degree p)

theorem crystalIso.at_zero (hp : fundamentalSurjection P W) (ha : agrees P)
    (hc : crystalIso d hB h P W ha) : comparisonAtZero d hB h P W ha := by
  letI : IsDomain (PlaceRing.O v.v) := (SinglePlace.OrdinaryGrading.integral v).domain
  letI : Field (localField v) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral v).domain
  letI := structureMap v
  letI := overConstants d hB P
  letI := (completionOver d hB).toRingHom.toAlgebra
  letI := ((localPeriods hB d).j.comp
    (AlgEquiv.refl : (localPeriods hB d).F ≃ₐ[ℚ_[p]] _).toAlgHom).toRingHom.toAlgebra
  exact criterionByComparison.at_zero hc (zeroth_subring d hB P W) (parameter_product P W)
    (fundamentalSurjection.on_field d hB P W hp)
end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational

end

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
def scalarAndCrystals (F : Family.{u}) (m : Matches F)
    (H : F.base.rings.BaseLaws) (h : Valid F.base.rings.cris) : Prop :=
  (∀ (p : ℕ) [Fact p.Prime], fundamentalSurjection (F.field p) (F.order p)) ∧
  ∀ {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K] (v : PointAt K p),
    crystalIso (position v) (h p) (H.all.stable p) (F.field p) (F.order p) (m.unramified p)

theorem scalarAndCrystals.full {F : Family.{u}} {m : Matches F}
    {H : F.base.rings.BaseLaws} {h : Valid F.base.rings.cris}
    (c : scalarAndCrystals F m H h) : crystallineComparison F m H h := by
  apply crystallineAtZero.full
  intro p _ K _ _ v
  exact crystalIso.at_zero _ _ _ _ _ (c.1 p) _ (c.2 v)
end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Extended755.E355
section



/-! # The embedded polynomial ring from a transcendental logarithm -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace Ground
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B}

/-- A realization of the crystalline ring and the logarithm of a system
of roots of the uniformizer. The algebra structure on the field is
induced by the crystalline inclusion. -/
structure LogField (B : Model p) where
  Y : Type u
  [field : Field Y]
  ι : B.R →+* Y
  x : Y
  free : letI := ι.toAlgebra
         Transcendental B.R x

attribute [instance] LogField.field

def LogField.polynomial (V : LogField.{u} B) : B.R[X] →+* V.Y :=
  eval₂RingHom V.ι V.x

def LogField.inclusion (V : LogField.{u} B) : rawRing.{u} B →+* V.Y :=
  V.polynomial.comp (down B).toRingEquiv.toRingHom

theorem LogField.faithful (V : LogField.{u} B) :
    Function.Injective V.inclusion := by
  letI := V.ι.toAlgebra
  have h : Function.Injective V.polynomial := transcendental_iff_injective.mp V.free
  exact h.comp (down B).injective
end Ground
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace Ground
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B}

variable (V : LogField.{u} B)

theorem LogField.constants (a : B.R) : V.polynomial (C a) = V.ι a :=
  eval₂_C _ _

theorem LogField.logarithm : V.polynomial X = V.x :=
  eval₂_X _ _

theorem LogField.constant_copy (a : B.R) :
    V.inclusion (C (ULift.up a)) = V.ι a := by
  change V.polynomial (down B (C (ULift.up a))) = V.ι a
  rw [down_C,V.constants]

theorem LogField.on_scalars (a : ℚ_[p]) :
    letI := rationalOver V.inclusion
    V.ι (algebraMap ℚ_[p] B.R a) = algebraMap ℚ_[p] V.Y a := by
  exact (V.constant_copy _).symm

theorem LogField.on_polynomials (g : G p) (ρ : V.Y →+* V.Y)
    (h : ∀ a, ρ (V.ι a) = V.ι (B.σ g a))
    (hx : ρ V.x = V.x + V.ι (D.c g)) (P : rawRing.{u} B) :
    ρ (V.inclusion P) = V.inclusion (copyOp (act D g) P) := by
  have e : ρ.comp V.polynomial = V.polynomial.comp (act D g).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      change ρ (V.polynomial (C a)) = V.polynomial (act D g (C a))
      rw [act_constant,V.constants,V.constants,h]
    · change ρ (V.polynomial X) = V.polynomial (act D g X)
      rw [act_X,map_add,V.logarithm,V.constants,hx]
  change ρ (V.polynomial (down B P)) = V.polynomial (down B _)
  rw [down_copy]
  exact DFunLike.congr_fun e (down B P)
end Ground
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
end
end


-- Extended755.E356
section



/-! # The discrete valuation ring, residue map and Galois action -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace Ground
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B}
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral.Unprojected

def LogField.base (V : LogField.{u} B) : Algebra ℚ_[p] V.Y :=
  rationalOver V.inclusion

attribute [local instance] LogField.base

/-- Ring data before the algebraic closure is embedded. -/
structure DeRham (D : Logarithm B) (t : B.Rˣ) where
  V : LogField.{u} B
  ρ : G p →* (V.Y ≃ₐ[ℚ_[p]] V.Y)
  onC : ∀ g a, ρ g (V.ι a) = V.ι (B.σ g a)
  onX : ∀ g, ρ g V.x = V.x + V.ι (D.c g)
  O : Subalgebra ℚ_[p] V.Y
  [valuation : IsDiscreteValuationRing O]
  [complete : IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [fractions : IsFractionRing O V.Y]
  θ : letI := cpBase (standardCp p)
      O →ₐ[ℚ_[p]] (standardCp p).C
  onto : Function.Surjective θ
  positive : V.ι t.val ∈ O
  generator : RingHom.ker θ = Ideal.span {⟨V.ι t.val,positive⟩}
  onPlus : letI := cpBase (standardCp p)
           ∀ g (x : O), ∃ y : O,
             y.val = ρ g x.val ∧ auto (standardCp p) g (θ x) = θ y
  onTate : ∀ g, B.σ g t.val = algebraMap ℚ_[p] B.R (χ g).val * t.val
  constants : ∀ a, D.φ a = a → V.ι a ∈ O → ∃ c : ℚ_[p], algebraMap ℚ_[p] B.R c = a
end Ground
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
end
end


-- Extended755.E357
section


/-! # The canonical equivariant lift of the algebraic closure -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace Ground
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B}
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral.Unprojected
attribute [local instance] LogField.base DeRham.valuation DeRham.complete DeRham.fractions
attribute [local instance] cpBase
variable {t : B.Rˣ} (H : DeRham.{u} D t)

def residueEmbedding (p : ℕ) [Fact p.Prime] :
    A p →ₐ[ℚ_[p]] (standardCp p).C :=
  ⟨emb (standardCp p),fun _ ↦ rfl⟩

theorem DeRham.unique_section :
    ∃! u : A p →ₐ[ℚ_[p]] H.O, ∀ a, H.θ (u a) = emb (standardCp p) a :=
  AlgebraicSection.lift_complete H.O H.θ H.onto (residueEmbedding p)

def DeRham.canonical : A p →ₐ[ℚ_[p]] H.O :=
  H.unique_section.exists.choose

theorem DeRham.at_residue (a : A p) :
    H.θ (H.canonical a) = emb (standardCp p) a :=
  H.unique_section.exists.choose_spec a

theorem DeRham.natural (g : G p) (a : A p) :
    H.ρ g (H.canonical a).val = (H.canonical (g a)).val :=
  AlgebraicSection.equivariant H.O H.θ (residueEmbedding p) H.canonical H.at_residue
    (H.ρ g).toAlgHom g.toAlgHom (auto (standardCp p) g) (H.onPlus g)
    (on_base (standardCp p) g) a
end Ground
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
end
end


-- Extended755.E358
section


/-! # Construction of the filtered field and the common Tate parameter -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace Ground
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B}
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral.Unprojected
attribute [local instance] LogField.base DeRham.valuation DeRham.complete DeRham.fractions
attribute [local instance] cpBase
variable {t : B.Rˣ} (H : DeRham.{u} D t)

def DeRham.period : PeriodField.{u} D where
  Y := H.V.Y
  j := H.V.inclusion
  inclusion := H.V.faithful
  ι := H.O.val.comp H.canonical
  ρ := H.ρ
  onRing g := H.V.on_polynomials (D:=D) g (H.ρ g).toRingEquiv.toRingHom (H.onC g) (H.onX g)
  onClosure := H.natural

def DeRham.uniformizer : H.O := ⟨H.V.ι t.val,H.positive⟩

theorem DeRham.uniformizer_ne_zero : H.V.ι t.val ≠ 0 :=
  (t.isUnit.map H.V.ι).ne_zero

theorem DeRham.zero : H.θ H.uniformizer = 0 := by
  apply RingHom.mem_ker.mp
  rw [H.generator]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem DeRham.tate (g : G p) :
    H.ρ g (H.V.ι t.val) = algebraMap ℚ_[p] H.V.Y (χ g).val * H.V.ι t.val := by
  rw [H.onC,H.onTate,map_mul]
  exact congrArg (· * H.V.ι t.val) (H.V.on_scalars _)
end Ground
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace Ground
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B}
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral.Unprojected
attribute [local instance] LogField.base DeRham.valuation DeRham.complete DeRham.fractions
attribute [local instance] cpBase
variable {t : B.Rˣ} (H : DeRham.{u} D t)

theorem DeRham.fixed (z : ULift.{u} B.R) :
    copyOp (frobenius D) (C z) = C z ∧ H.V.inclusion (C z) ∈ H.O ↔
      ∃ c : ℚ_[p], algebraMap ℚ_[p] (ULift.{u} B.R) c = z := by
  obtain ⟨a⟩ := z
  rw [H.V.constant_copy,← (down B).injective.eq_iff,down_copy,down_C,frobenius_C,C_inj]
  constructor
  · intro h
    obtain ⟨c,hc⟩ := H.constants a h.1 h.2
    exact ⟨c,congrArg ULift.up hc⟩
  · rintro ⟨c,hc⟩
    have e : algebraMap ℚ_[p] B.R c = a := congrArg ULift.down hc
    rw [← e,AlgHom.commutes]
    exact ⟨rfl,(H.V.on_scalars c).symm ▸ H.O.algebraMap_mem c⟩

def DeRham.parameter : H.period.Parameter where
  O := H.O
  θ := H.θ
  t := H.V.ι t.val
  nz := H.uniformizer_ne_zero
  positive := H.positive
  zero := H.zero
  closure a := ⟨H.canonical a,rfl,H.at_residue a⟩
  equivariant := H.onPlus
  tate := H.tate
  crystalline := H.fixed
  order := AlgebraicSection.order H.O H.θ H.onto H.generator
end Ground
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
end
end


-- Extended755.E361
section



/-! # One crystalline ring, one complete discrete valuation ring and the exact sequence -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace Ground
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B}
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral.Unprojected
attribute [local instance] LogField.base DeRham.valuation DeRham.complete DeRham.fractions
attribute [local instance] cpBase
variable {t : B.Rˣ}

/-- Residues from the crystalline ring and the last map of the filtered
fundamental exact sequence in degree zero. -/
structure RightExact (H : DeRham.{u} D t) : Prop where
  residues : ScalarApproximation.representsResidues H.V.ι H.O H.θ
  onto : ∀ a : B.R, ∃ b, H.V.ι b ∈ H.O ∧ D.φ b - b = a

theorem RightExact.correct {H : DeRham.{u} D t} (h : RightExact H) (x : H.V.Y) :
    ∃ z : B.R, D.φ z = z ∧ x - H.V.ι z ∈ H.O :=
  ScalarApproximation.frobenius_fixed H.V.ι H.O H.θ t H.positive H.generator h.residues
    (AlgebraicSection.order H.O H.θ H.onto H.generator) D.φ.toRingHom h.onto x

theorem RightExact.on_period_field {H : DeRham.{u} D t} (h : RightExact H)
    (x : H.period.Y) :
    ∃ z : ULift.{u} B.R, onPeriodRing D z = z ∧
      x - Shared.crystalline H.period z ∈ H.parameter.O := by
  obtain ⟨z,hz,he⟩ := h.correct x
  refine ⟨ULift.up z,congrArg ULift.up hz,?_⟩
  let xx : H.V.Y := x
  change xx - H.V.inclusion (C (ULift.up z)) ∈ H.O
  rw [H.V.constant_copy]
  exact he
end Ground
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace Ground
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B}
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral.Unprojected
attribute [local instance] LogField.base DeRham.valuation DeRham.complete DeRham.fractions
attribute [local instance] cpBase
variable {t : B.Rˣ}

/-- One crystalline system and one complete discrete valuation field
for each rational prime. -/
structure Rings.{a} where
  base : OverUnramified.Constants.System
  atPrime : ∀ (p : ℕ) [Fact p.Prime],
    DeRham.{a} (base.rings.periods.log p) (base.rings.t p)

def Rings.family (T : Rings.{u}) : Shared.Family.{u} where
  base := T.base
  field p := (T.atPrime p).period
  order p := (T.atPrime p).parameter

theorem Rings.same_period (T : Rings.{u}) (p : ℕ) [Fact p.Prime] :
    (T.family.order p).t =
      Shared.crystalline (T.family.field p) (localTateUnit.{u} T.base.rings p).val :=
  ((T.atPrime p).V.constant_copy (T.base.rings.t p).val).symm

def Rings.filteredExact (T : Rings.{u}) :=
  ∀ (p : ℕ) [Fact p.Prime], RightExact (T.atPrime p)
end Ground
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
end
end


-- Extended755.E362
section



/-! # The scalar surjection from the degree zero fundamental sequence -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
universe u v w
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000
namespace Ground
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B}
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral.Unprojected
attribute [local instance] LogField.base DeRham.valuation DeRham.complete DeRham.fractions
attribute [local instance] cpBase
variable {t : B.Rˣ}
open Shared LocalModel.ScalarPeriods.FieldData SinglePlace.Induction

variable (T : Rings.{u})

theorem Rings.fundamental (h : T.filteredExact) (p : ℕ) [Fact p.Prime] :
    Shared.fundamentalSurjection (T.family.field p) (T.family.order p) :=
  (h p).on_period_field

def Rings.crystals (m : Shared.Matches T.family) (H : T.base.rings.BaseLaws)
    (h : Valid T.base.rings.cris) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K] (v : PointAt K p),
    Shared.crystalIso (position v) (h p) (H.all.stable p)
      (T.family.field p) (T.family.order p) (m.unramified p)

theorem Rings.crystals.withScalar {T : Rings.{u}} {m : Shared.Matches T.family}
    {H : T.base.rings.BaseLaws} {h : Valid T.base.rings.cris}
    (c : T.crystals m H h) (d : T.filteredExact) :
    Shared.scalarAndCrystals T.family m H h :=
  ⟨T.fundamental d,c⟩
end Ground
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change
end
end
