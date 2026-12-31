import CoreBatch16111
import CoreBatch00721
import CoreBatch16183
import CoreBatch19106
import CoreBatch19107
import CoreBatch10915


-- FractionInertia
section



/-! # The Galois action on the algebraic intersection of the crystalline fraction field -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 560000
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
attribute [local instance] cpBase

open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt

attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

open BUFM.Periods.GhostLifts

namespace Fontaine
open BUFM.Periods

attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image

open BUFM.Periods.ResidueIndex
namespace Gauss

def algebraicPart (σ : A p →ₐ[ℚ_[p]] FieldOfPeriods p) :
    IntermediateField ℚ_[p] (A p) :=
  ((fractions p).comap σ.toRingHom).toIntermediateField fun a ↦ by
    change σ (algebraMap ℚ_[p] _ a) ∈ fractions p
    rw [σ.commutes]
    exact crystalline (base_in_cris a)

theorem inside_fraction (σ : A p →ₐ[ℚ_[p]] FieldOfPeriods p) {a : A p}
    (ha : σ a ∈ fractions p) (g : G p) (hg : Inertia g) :
    g a = a :=
  algebraic_inertia (L:=algebraicPart σ) ((order p).comap σ.toRingHom) g hg a ha

theorem unramified (σ : A p →ₐ[ℚ_[p]] FieldOfPeriods p) {a : A p}
    (b c : Bcris p) (hc : c.val ≠ 0) (he : σ a * c.val = b.val) (g : G p) (hg : Inertia g) :
    g a = a :=
  inside_fraction σ (ratio (a:=b) (b:=c) hc he) g hg

end Gauss
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- RawScalarExtension
section





/-! # Scalar extension using the unramified part of each finite subfield -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 560000
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
attribute [local instance] cpBase

open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt

attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

open BUFM.Periods.GhostLifts

namespace Fontaine
open BUFM.Periods

attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image

open BUFM.Periods.ResidueIndex
namespace Gauss

/-- Lifting the algebraic residue field only needs the complete local ring
and the equivariant residue map. -/
theorem compatible {Z : CrystallineRings} (D : RawField.{u} Z p) :
    ∃ σ : A p →ₐ[ℚ_[p]] D.V.Y, ∀ (g : G p) a, D.ρ g (σ a) = σ (g a) := by
  obtain ⟨i,hi,_⟩ := AlgebraicSection.lift_complete D.O D.θ D.onto (residueEmbedding p)
  refine ⟨D.O.val.comp i,fun g a ↦ ?_⟩
  exact AlgebraicSection.equivariant D.O D.θ (residueEmbedding p) i hi
    (D.ρ g).toAlgHom g.toAlgHom (auto (standardCp p) g) (D.onPlus g)
    (on_base (standardCp p) g) a

theorem inertia_normal (p : ℕ) [Fact p.Prime] :
    (Inertial.subgroup p).Normal := by
  constructor
  intro n hn g
  have h := OverUnramified.conjugate_mem g⁻¹ (g:=n) hn
  rw [inv_inv] at h
  exact h

theorem from_ratio (D : Tilt.Package.{u}) (p : ℕ) [Fact p.Prime]
    (h : ∀ (σ : A p →ₐ[ℚ_[p]] (D.atPrime p).V.Y) (a : A p)
      (b c : (D.F.crystal p).R), (D.atPrime p).V.ι c ≠ 0 →
      σ a * (D.atPrime p).V.ι c = (D.atPrime p).V.ι b →
      ∀ g : G p, Inertia g → g a = a) :
    BUFM.FixedField.onFinite (D.atPrime p).V.ι
      (InertialTensors.onInertia D p) ℚ_[p] := by
  haveI := inertia_normal p
  obtain ⟨σ,hσ⟩ := compatible (D.atPrime p)
  refine BUFM.FixedField.finite_of_ratios σ (Inertial.subgroup p)
    (InertialTensors.onInertia D p) (fun g a ↦ hσ g.val a)
    (D.atPrime p).V.ι (D.atPrime p).V.injective
    (algebraMap ℚ_[p] (D.F.crystal p).R)
    (fun a ↦ ((D.atPrime p).V.on_scalars a).trans (σ.commutes a).symm) ?_
  exact fun a b c hc he g ↦ h σ a b c hc he g.val g.prop

end Gauss
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- InternalBaseChange
section


/-! # The finite crystalline base-change theorem for the constructed period ring -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 560000
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
attribute [local instance] cpBase

open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt

attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants

namespace Division

open BUFM.PositiveBG.Specialization.NormExtension UniformSpace

open BUFM.Periods.GhostLifts

namespace Fontaine
open BUFM.Periods

attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image

open BUFM.Periods.ResidueIndex
namespace Gauss

variable (M : Frobenii)

def descended (σ : A p →ₐ[ℚ_[p]] (ambient.{u} M p).Y) :
    A p →ₐ[ℚ_[p]] FieldOfPeriods p :=
  ⟨(carried M p).symm.toRingHom.comp σ.toRingHom, fun a ↦ by
    change (carried M p).symm (σ (algebraMap ℚ_[p] (A p) a)) = baseMap p a
    rw [σ.commutes,←carries_scalar M,(carried M p).symm_apply_apply]⟩

theorem local_ratio (σ : A p →ₐ[ℚ_[p]] (ambient.{u} M p).Y) (a : A p)
    (b c : Bcris p) (hc : carried M p c.val ≠ 0)
    (he : σ a * carried M p c.val = carried M p b.val) :
    ∀ g : G p, Inertia g → g a = a := by
  have h : c.val ≠ 0 := fun e ↦ hc (by rw [e,map_zero])
  apply unramified (descended M σ) b c h
  apply (carried M p).injective
  rw [map_mul]
  change carried M p ((carried M p).symm (σ a)) * _ = _
  rw [RingEquiv.apply_symm_apply]
  exact he

theorem finite_extension : InertialTensors.finite_base_change (packageOf.{u} M) := by
  intro p _
  apply from_ratio
  intro σ a b c hc he
  exact local_ratio M (p:=p) σ a b c hc he

end Gauss
end Fontaine
end Division
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- JrAutoHCLine
section


/-! # Recovering the restriction of a torus parameter from equivalent modules -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open Duality
namespace HC
variable {r : Bool}

variable {V W : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
  [AddCommGroup W] [Module Coefficient.{u} W]
  {D : GLAction.{u} r n V} {E : GLAction.{u} r n W}
  {χ η : torus r →* ℂˣ}

def expLine (z : ℂˣ) (t : ℝ) : ℂˣ :=
  Units.mk0 (Complex.exp ((t : ℂ) * Complex.log z.val)) (Complex.exp_ne_zero _)

theorem expLine_cont (z : ℂˣ) : Continuous (expLine z) := by
  have h : Continuous (fun t : ℝ ↦ (expLine z t).val) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  apply Units.continuous_iff.mpr
  refine ⟨h,?_⟩
  simp only [Units.val_inv_eq_inv_val]
  exact h.inv₀ (fun t ↦ (expLine z t).ne_zero)

theorem expLine_zero (z : ℂˣ) : expLine z 0 = 1 := by
  apply Units.ext
  simp [expLine]

theorem expLine_one (z : ℂˣ) : expLine z 1 = z := by
  apply Units.ext
  simp [expLine,Complex.exp_log z.ne_zero]

theorem expLine_add (z : ℂˣ) (t u : ℝ) : expLine z (t + u) = expLine z t * expLine z u := by
  apply Units.ext
  simp [expLine,add_mul,Complex.exp_add]

def torusLine (r : Bool) (n : ℕ) (z : ℂˣ) : Line.{u} r n where
  path t := (1,(reduceWeil r (expLine z t)).val)
  field t e := Prod.ext (map_one (GeneralLinearGroup.map _)) ((reduceWeil r _).property e)
  cont := by
    apply continuous_const.prodMk
    cases r
    · exact expLine_cont z
    exact (expLine_cont z).mul (continuous_bar.comp (expLine_cont z))
  start := by simp [expLine_zero]
  add t s := by simp [expLine_add]

theorem related.projected (h : related (outer D χ) (outer E η)) (hn : Nontrivial V)
    (hχ : Continuous χ) (hη : Continuous η) :
    χ.comp (reduceWeil r) = η.comp (reduceWeil r) := by
  apply MonoidHom.ext
  intro z
  apply Units.ext
  have he := line_eq (torusLine.{u} r n z) hχ hη (h.deriv_eq hn _) 1
  change (χ (reduceWeil r (expLine z 1))).val = (η (reduceWeil r (expLine z 1))).val at he
  rw [expLine_one] at he
  exact he

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoHCComparison
section


/-! # Invariance under change of a Harish-Chandra model and parameter representative -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open Duality
namespace HC
variable {r : Bool}

variable {V W U : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
  [AddCommGroup W] [Module Coefficient.{u} W]
  [AddCommGroup U] [Module Coefficient.{u} U]
  {D : Operators.{u} r n V} {E : Operators.{u} r n W} {F : Operators.{u} r n U}

theorem related.refl (D : Operators.{u} r n V) : related D D :=
  ⟨LinearEquiv.refl _ _,fun _ _ ↦ rfl⟩

theorem related.symm (h : related D E) : related E D := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f.symm,fun d y ↦ f.injective ?_⟩
  rw [f.apply_symm_apply,hf,f.apply_symm_apply]

theorem related.trans (h : related D E) (k : related E F) : related D F := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ⟨f.trans g,fun d x ↦ (congrArg g (hf d x)).trans (hg d _)⟩

theorem related.pre (h : related D E) (l : Test.{u} r n → Test.{u} r n) :
    related (D ∘ l) (E ∘ l) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun d x ↦ hf (l d) x⟩

theorem related.irred (h : related D E) (hs : irreducible D) : irreducible E := by
  obtain ⟨f,hf⟩ := h
  haveI := hs.1
  refine ⟨f.symm.surjective.nontrivial,fun A hA ↦ ?_⟩
  have he := hs.2 (A.comap f.toLinearMap) fun d x hx ↦ by
    change f (D d x) ∈ A
    rw [hf]
    exact hA d _ hx
  rcases he with ht|ht
  · left
    rw [Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨x,rfl⟩ := f.surjective y
    have hx : x ∈ A.comap f.toLinearMap := hy
    rw [ht,Submodule.mem_bot] at hx
    rw [hx,map_zero]
  right
  rw [Submodule.eq_top_iff']
  intro y
  obtain ⟨x,rfl⟩ := f.surjective y
  change x ∈ A.comap f.toLinearMap
  rw [ht]
  exact Submodule.mem_top

end HC

namespace Duality
variable {P Q R : ℂˣ → Dual n}

theorem equivalent.refl (P : ℂˣ → Dual n) : equivalent P P :=
  ⟨1,fun _ ↦ (one_mul _).trans (mul_one _).symm⟩

theorem equivalent.symm (h : equivalent P Q) : equivalent Q P := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M⁻¹,fun z ↦ ?_⟩
  apply mul_left_cancel (a := M)
  rw [mul_inv_cancel_left,← mul_assoc,hM,mul_inv_cancel_right]

theorem equivalent.trans (h : equivalent P Q) (k : equivalent Q R) : equivalent P R := by
  obtain ⟨M,hM⟩ := h
  obtain ⟨N,hN⟩ := k
  refine ⟨N*M,fun z ↦ ?_⟩
  rw [mul_assoc,hM,← mul_assoc,hN,mul_assoc]

theorem equivalent.move {P Q : ℂˣ →* Dual n} (h : equivalent P Q) (r : Bool)
    (d : Operation) (b : Bool) (hb : b = true → r = false) :
    equivalent (dualProjection r d b P) (dualProjection r d b Q) := by
  obtain ⟨M,hM⟩ := h
  refine ⟨act d M,fun z ↦ ?_⟩
  rw [dualProjection_eq _ _ _ _ hb,dualProjection_eq _ _ _ _ hb,← compose,← compose,hM]

end Duality

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoHCPair
section


/-! # The Archimedean correspondence for a direct product in factor coordinates -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open Duality
namespace HC
variable {r : Bool}

/-- Real and complex local Langlands for the first general linear factor.
The displayed parameter is the restriction of the full parameter to ℂˣ. -/
structure Table.{a} (r : Bool) (n : ℕ) where
  gl : ∀ {V : Type a} [AddCommGroup V] [Module Coefficient.{a} V],
    GLAction.{a} r n V → ArchParameter n → Prop
  simple : ∀ {V : Type a} [AddCommGroup V] [Module Coefficient.{a} V]
    (D : GLAction.{a} r n V) (P : ArchParameter n), gl D P → simpleGL D
  real : ∀ {V : Type a} [AddCommGroup V] [Module Coefficient.{a} V]
    (D : GLAction.{a} r n V) (P : ArchParameter n), gl D P → r = true →
      RealWeil.extendsToReal P
  unique : ∀ {V W : Type a} [AddCommGroup V] [Module Coefficient.{a} V]
    [AddCommGroup W] [Module Coefficient.{a} W]
    (D : GLAction.{a} r n V) (E : GLAction.{a} r n W) (P Q : ArchParameter n),
    gl D P → gl E Q → relatedGL D E →
    ∃ M : GL (Fin n) ℂ, ∀ z, M * matrix P z = matrix Q z * M

namespace Table
variable (B : Table.{u} r n)

/-- The correspondence of a direct product, formed component by
component, using the usual reciprocity normalization for a torus. -/
def paired {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
    (D : Operators.{u} r n V) (P : ℂˣ →* Dual n) : Prop :=
  ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module Coefficient.{u} W)
    (E : GLAction.{u} r n W) (Q : ArchParameter n) (χ : torus r →* ℂˣ),
      B.gl E Q ∧ Continuous χ ∧ related D (outer E χ) ∧ equivalent P (localProduct Q χ)

def packets : Packets.{u} r n where
  represents := B.paired
  simple := by
    rintro V _ _ D P ⟨W,_,_,E,Q,χ,hg,_,hr,_⟩
    exact hr.symm.irred ((B.simple E Q hg).outer χ)
  unique := by
    rintro V W _ _ _ _ D E P Q ⟨X,_,_,F,R,χ,hF,hχ,hr,hpr⟩
      ⟨Y,_,_,G,S,η,hG,hη,hs,hqs⟩ he
    have h := hr.symm.trans (he.trans hs)
    obtain ⟨M,hM⟩ := B.unique F G R S hF hG h.restrict
    have hχ₀ := h.projected (B.simple F R hF).1 hχ hη
    refine hpr.trans (equivalent.trans ?_ hqs.symm)
    refine ⟨(M,1),fun z ↦ Prod.ext (hM z) ?_⟩
    change 1 * χ.comp (reduceWeil r) z = η.comp (reduceWeil r) z * 1
    rw [one_mul,mul_one,hχ₀]

def single : Local.{u} r n where
  packets := B.packets
  gl := B.gl
  real := B.real
  product := by
    intro V _ _ D P h χ hχ _
    exact ⟨V,_,_,D,P,χ,h,hχ,related.refl _,equivalent.refl _⟩

end Table

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoHCPairMove
section


/-! # Pinned automorphisms on a direct product -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open Duality
namespace HC
variable {r : Bool}

namespace Table
variable (B : Table.{u} r n)

/-- The image of a product packet under a pinned automorphism,
recorded on one exterior tensor product. Parameters are restricted
to the complex Weil group after applying the transpose. -/
def automorphism : Prop :=
  ∀ (a : Operation) (b : Bool), (a ≠ .fixed ∨ b = true) → (b = true → r = false) →
    Pinned.{u} n a (Duality.transpose a) b →
    ∀ {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
      (D : GLAction.{u} r n V) (P : ArchParameter n), B.gl D P →
        ∀ χ : torus r →* ℂˣ, Continuous χ →
          B.paired (outer D χ ∘ Test.move a b)
            (dualProjection r (Duality.transpose a) b (localProduct P χ))

theorem natural (ha : B.automorphism) : B.packets.natural := by
  rintro a b he hb hp V _ _ D P ⟨W,_,_,E,Q,χ,hg,hχ,hr,hpr⟩
  obtain ⟨X,_,_,F,R,η,hF,hη,hEq,hQ⟩ := ha a b he hb hp E Q hg χ hχ
  exact ⟨X,_,_,F,R,η,hF,hη,(hr.pre _).trans hEq,(hpr.move _ _ _ hb).trans hQ⟩

end Table

end HC

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoRealCorrespondence
section


/-! # Real and complex parameters on algebraic restricted tensor factors -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open Duality

/-- Local Langlands in factor coordinates and the local factors in
the algebraic restricted tensor decomposition. All dependencies
on the signature and the common choice of component are explicit. -/
def RealCorrespondence (A : InfinityData.{u}) : Prop :=
  ∀ {r : ℕ} (hn : 1 < r), ∃ B : ∀ t : Bool, HC.Table.{u} t r,
    (∀ t, (B t).automorphism) ∧
    ∀ {F : Type u} [Field F] [NumberField F] (X : IntegralSpace F r)
      (hx : OnUnitarySpectrum X.read), X.read.Smooth → X.read.UniformBounds →
      X.read.commonIdeal → CompactFamily.finiteAtType X.read → ∀ v : InfinitePlace F,
        ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module Coefficient.{u} V)
          (D : HC.GLAction.{u} (atReal (base v)) r V),
          HC.split X (base v) D ∧ (B (atReal (base v))).gl D (A.component hn X hx v)

namespace RealCorrespondence
variable {A : InfinityData.{u}}

theorem archimedean (H : RealCorrespondence A) : Archimedean A := by
  intro r hn
  obtain ⟨B,hB,h⟩ := H hn
  exact ⟨fun t ↦ (B t).single,fun t ↦ (B t).natural (hB t),h⟩

theorem spectrum (H : RealCorrespondence A) (G : Admissibility.{u}) :
    A.characters.SpectrumLaws := Archimedean.spectrum (archimedean H) G

end RealCorrespondence

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoShottonLevel
section


/-! # The compact open adelic subgroup for spherical descent -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K']
  {J : FieldView K K'} {E : Arithmetic.{u}}
  {C₀ : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
  {Q : Roster C₀ (ULift.{u} (Fin n)) J}
  [Nonempty (ULift.{u} (Fin n))] {v : Place K} {y : Place K'}
  {P : RationalChart Q} {Ξ : InertDecompositions Q}
  {W : FiniteVector Q} {C : Collection Y}
  {Ω : Set (DiscreteClass K')} {Z : Partition Ω n}

open Schur DescentPrime

open LocalLanglands.SmoothDual
namespace GlobalTransfer

variable {S : Set (Place K)} {ℓ : ℕ}

/-- The level and local hypotheses of the spherical descent, on the
finite adelic group itself. -/
structure ShottonLevel (Q : Roster C₀ (ULift.{u} (Fin n)) J) (S : Set (Place K)) (ℓ : ℕ) where
  prime : ℓ.Prime
  odd : 2 < ℓ
  splitAbove : ∀ v : Place K, Primes.below v = ℓ → Completions.SplitAt J v
  finite : S.Finite
  split : ∀ v ∈ S, Completions.SplitAt J v
  away : ∀ v ∈ S, Primes.below v ≠ ℓ
  U : Subgroup Q.B.H
  compact : IsCompact (U : Set Q.B.H)
  opened : IsOpen (U : Set Q.B.H)
  product : ∀ g, g ∈ U ↔ ∀ v, Q.B.ev v g ∈ U.map (Q.B.ev v)
  integral : ∀ v, U.map (Q.B.ev v) ≤ Q.B.K v
  hyperspecial : ∀ v ∉ S, U.map (Q.B.ev v) = Q.B.K v
  auxiliary : ∃ v ∈ S, ∀ g ∈ U.map (Q.B.ev v), orderOf g ≠ ℓ

def levelAtAdeles (D : GoodLevel Q S ℓ) : ShottonLevel Q S ℓ where
  prime := D.prime
  odd := D.odd
  splitAbove := D.splitAbove
  finite := D.finite
  split := D.split
  away := D.away
  U := level D
  compact := D.compact.image Q.B.into_open.continuous
  opened := Q.B.into_open.isOpenMap _ D.opened
  product := product D
  integral v := by
    rw [local_image]
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  hyperspecial _ := spherical_image D
  auxiliary := no_torsion D

end GlobalTransfer

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoConjugateCusp
section



/-! # Conjugate self-duality on the global cuspidal space -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

namespace GlobalTransfer

variable {A : CuspidalModel.Family Y.factors} {π τ : cusp Y K n} {s : K ≃ₐ[ℚ] K}

/-- The two pullbacks occur in one and the same global cuspidal summand. -/
def dualPair (A : CuspidalModel.Family Y.factors) (π : cusp Y K n) (s : K ≃ₐ[ℚ] K) : Prop :=
   ∃ τ : cusp Y K n, (A.cusps.π π).byDual (A.cusps.π τ) ∧
     (A.cusps.π π).byMove (A.cusps.π τ) s

theorem pair_at (h : (A.cusps.π π).byDual (A.cusps.π τ)) :
    LocalFactorsOfCusps.paired (F:=Y.factors.all K n) π τ := by
  obtain ⟨σ,h⟩ := h
  let F := Y.factors.all K n
  exact fun v ↦ dual_local (F.simple π v) (F.simple τ v)
      (A.cusps.models.tensor π v) (A.cusps.models.tensor τ v) σ.surjective h

theorem move_at (h : (A.cusps.π π).byMove (A.cusps.π τ) s) :
    (Y.factors.all K n).viaAutomorphism s π τ := by
  letI := s.symm.toRingEquiv.toRingHom.toAlgebra
  let hf : ∀ x, s.symm x = algebraMap K K x := fun _ ↦ rfl
  obtain ⟨σ,h⟩ := h
  let F := Y.factors.all K n
  intro w
  exact change_local s.symm hf (Polar.place_of_inverse s w).1 _ (relabel_integers s w)
    (F.simple π _) (F.simple τ w) (A.cusps.models.tensor π _) (A.cusps.models.tensor τ w)
    σ.surjective h

theorem identify_contragredient (l : LocalClassification Y) (m : HeckeIndependence A)
    (h : (A.cusps.π π).byDual (A.cusps.π τ)) :
    (Y.packets.spectrum.systems K n).dual π = τ := by
  let F := Y.factors.all K n
  have hp := pair_at (A:=A) (π:=π) (τ:=τ) h
  have hw := (A.laws.fourier π).localize
  have ht := dual_unramified_class (Y.system.data K n)
    (π:=π) (τ:=τ) (fun v ↦ (LocalFactorsOfCusps.paired.gives (F:=F) hp
      (degreeOneLaw.isomorphic l.1) (hw.generic (A.cusps.models.tensor π v))).identify l.2.1)
  exact Independence.recover (m.traces l) π ht.fits

theorem identify_automorphism (l : LocalClassification Y) (m : HeckeIndependence A)
    (h : (A.cusps.π π).byMove (A.cusps.π τ) s) :
    (Y.packets.spectrum.systems K n).move s π = τ := by
  let F := Y.factors.all K n
  have hp := move_at (A:=A) (π:=π) (τ:=τ) (s:=s) h
  have ht := LocalFactorsOfCusps.viaAutomorphism.good F l.1 hp
  exact Independence.recover (m.traces l) π ht.fits

theorem dualPair.iff (l : LocalClassification Y) (m : HeckeIndependence A) :
    dualPair A π s ↔ (Y.packets.spectrum.systems K n).move s π =
      (Y.packets.spectrum.systems K n).dual π := by
  constructor
  · rintro ⟨τ,hd,hm⟩
    exact (identify_automorphism (π:=π) (τ:=τ) l m hm).trans
      (identify_contragredient (π:=π) (τ:=τ) l m hd).symm
  intro hx
  letI := s.symm.toRingEquiv.toRingHom.toAlgebra
  let hf : ∀ x, s.symm x = algebraMap K K x := fun _ ↦ rfl
  obtain ⟨τ,σ,hτ⟩ := A.laws.dual π
  obtain ⟨ρ,g,_,hρ⟩ := A.laws.fields π s.symm hf
  have e : ρ = τ :=
    (identify_automorphism (π:=π) (τ:=ρ) (s:=s) l m ⟨g,hρ⟩).symm.trans
      (hx.trans (identify_contragredient (π:=π) (τ:=τ) l m ⟨σ,hτ⟩))
  subst ρ
  exact ⟨τ,⟨σ,hτ⟩,⟨g,hρ⟩⟩

end GlobalTransfer

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoSmoothConjugation
section


/-! # Conjugate self-duality on genuine smooth duals -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

namespace GlobalTransfer

variable {A : CuspidalModel.Family Y.factors} {π : cusp Y K n} {s : K ≃ₐ[ℚ] K}

/-- Place by place, including the ramified places, this gives the
ordinary smooth contragredient transported across the completion. -/
def finiteDual (Y : CuspidalData.{u}) (π : cusp Y K n) (s : K ≃ₐ[ℚ] K) : Prop :=
  let F := Y.factors.all K n
  ∀ v : Place K, matchesAlong (x:=Conjugation.moved s.toRingEquiv v) (y:=v)
    (over_moved s v).ring (F.space π (Conjugation.moved s.toRingEquiv v))
      (model (F.space π v))

theorem dualPair.on_finite (hG : LocalLanglands.SmoothDual.GelfandKazhdan.{u})
    (h : dualPair A π s) : finiteDual Y π s := by
  let F := Y.factors.all K n
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,F.positive π⟩⟩⟩
  obtain ⟨τ,hd,hm⟩ := h
  intro w
  obtain ⟨e,he⟩ := LocalLanglands.SmoothDual.inner hG (F.space π w) (F.simple π w)
  obtain ⟨g,hg⟩ := pair_at (A:=A) (π:=π) (τ:=τ) hd w
  obtain ⟨f,hf⟩ := move_at (A:=A) (π:=π) (τ:=τ) (s:=s) hm w
  refine ⟨(e.symm.trans g).trans f,fun t x ↦ ?_⟩
  have hinv : e.symm ((model (F.space π w)).r t x) =
      (contragredientModel (F.space π w)).r t (e.symm x) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply,he,LinearEquiv.apply_symm_apply]
  simp only [LinearEquiv.trans_apply]
  exact (congrArg (fun y ↦ f (g y)) hinv).trans
    ((congrArg f (hg t (e.symm x))).trans (hf t (g (e.symm x))))

end GlobalTransfer

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoRecoverConjugation
section


/-! # Recognition of the global dual from its finite smooth factors -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

namespace GlobalTransfer
variable {A : CuspidalModel.Family Y.factors} {π : cusp Y K n} {s : K ≃ₐ[ℚ] K}

/-- Recovery of the global equality from the local contragredients,
without assuming compatibility between Satake representatives. -/
theorem finiteDual.global (hG : LocalLanglands.SmoothDual.GelfandKazhdan.{u})
    (l : LocalClassification Y) (m : HeckeIndependence A)
    (h : finiteDual Y π s) : dualPair A π s := by
  let F := Y.factors.all K n
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,F.positive π⟩⟩⟩
  obtain ⟨τ,σ,hτ⟩ := A.laws.dual π
  have hp : F.viaAutomorphism s π τ := by
    intro w
    obtain ⟨e,he⟩ := LocalLanglands.SmoothDual.inner hG (F.space π w) (F.simple π w)
    obtain ⟨g,hg⟩ := pair_at (A:=A) (π:=π) (τ:=τ) ⟨σ,hτ⟩ w
    obtain ⟨f,hf⟩ := h w
    refine ⟨(g.symm.trans e).trans f,fun t x ↦ ?_⟩
    have hinv : g.symm ((F.space τ w).r t x) =
        (contragredientModel (F.space π w)).r t (g.symm x) := by
      apply g.injective
      rw [LinearEquiv.apply_symm_apply,hg,LinearEquiv.apply_symm_apply]
    simp only [LinearEquiv.trans_apply]
    exact (congrArg (fun y ↦ f (e y)) hinv).trans
      ((congrArg f (he t (g.symm x))).trans (hf t (e (g.symm x))))
  have ht := LocalFactorsOfCusps.viaAutomorphism.good F l.1 hp
  apply (dualPair.iff l m).mpr
  exact (Independence.recover (m.traces l) π ht.fits).trans
    (identify_contragredient (π:=π) (τ:=τ) l m ⟨σ,hτ⟩).symm

theorem finiteDual.iff (hG : LocalLanglands.SmoothDual.GelfandKazhdan.{u})
    (l : LocalClassification Y) (m : HeckeIndependence A) :
    finiteDual Y π s ↔ dualPair A π s :=
  ⟨finiteDual.global hG l m,dualPair.on_finite hG⟩

end GlobalTransfer

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoDescent
section


/-! # Spherical descent from an adelic level -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K']
  {J : FieldView K K'} {E : Arithmetic.{u}}
  {C₀ : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
  {Q : Roster C₀ (ULift.{u} (Fin n)) J}
  [Nonempty (ULift.{u} (Fin n))] {v : Place K} {y : Place K'}
  {P : RationalChart Q} {Ξ : InertDecompositions Q}
  {W : FiniteVector Q} {C : Collection Y}
  {Ω : Set (DiscreteClass K')} {Z : Partition Ω n}

open Schur DescentPrime

open LocalLanglands.SmoothDual
namespace GlobalTransfer

/-- Spherical descent for a regular algebraic conjugate self-dual
cuspidal representation with a fixed hyperspecial family away from S.
No condition at a place in S occurs in the conclusion. -/
def descent (P : RationalChart Q) (Y : CuspidalData.{u}) (A : CuspidalModel.Family Y.factors)
    (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) : Prop :=
  ∀ {S : Set (Place K)} {ℓ : ℕ}, ∀ D : ShottonLevel Q S ℓ, CM J →
  ∀ (π : cusp Y K' n), algebraic Y π →
  ∀ (s : K' ≃ₐ[ℚ] K'), ActsAsConjugation s → dualPair A π s → finiteDual Y π s →
  (∀ y : Place K', Reduction.below K y ∉ S →
    HasFixed ((Y.factors.all K' n).space π y).compact.act) →
  ∃ (V : Representation Q) (C : Components V) (μ : Emb K → Fin n → ℤ),
    (∀ i, Antitone (μ i)) ∧ modular P V μ ∧
    ∀ v ∉ S, HasFixed ((C.part v).r.comp (D.U.map (Q.B.ev v)).subtype) ∧
      if hs : Completions.SplitAt J v then
        linkedSpaces (v:=selectedPrime J v) ((Y.factors.all K' n).space π (selectedPrime J v))
          (sourceAt E hs (C.part v))
      else ∀ (y : Place K'), Reduction.below K y = v →
        sphericalPair Ξ v hs (C.part v) y ((Y.factors.all K' n).space π y)

omit [Nonempty (ULift.{u} (Fin n))] in
theorem descent.shotton {A : CuspidalModel.Family Y.factors}
    (h : descent P Y A Ξ E) (hG : LocalLanglands.SmoothDual.GelfandKazhdan.{u})
    (l : LocalClassification Y) (m : HeckeIndependence A) : shotton P Y Ξ E := by
  intro S ℓ hL hc π ha s hs hd hp
  let D := levelAtAdeles hL
  have hπ : dualPair A π s := (dualPair.iff l m).mpr hd
  obtain ⟨V,C,a,ha,hV,hv⟩ := h D hc π ha s hs hπ ((finiteDual.iff hG l m).mpr hπ) hp
  refine ⟨C.vector,a,ha,hV.occurs C,?_⟩
  intro v h
  obtain ⟨hf,ht⟩ := hv v h
  rw [D.hyperspecial v h] at hf
  refine ⟨hf,?_⟩
  by_cases hi : Completions.SplitAt J v
  · rw [dif_pos hi] at ht ⊢
    exact ht
  rw [dif_neg hi] at ht ⊢
  intro y hy
  exact (ht y hy).invariant (C.unique (C.occurs v))

end GlobalTransfer

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoPublishedTransfer
section



/-! # Identification of local products with the published spectral inputs -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
open Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K']
  {J : FieldView K K'} {E : Arithmetic.{u}}
  {C₀ : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
  {Q : Roster C₀ (ULift.{u} (Fin n)) J}
  [Nonempty (ULift.{u} (Fin n))] {v : Place K} {y : Place K'}
  {P : RationalChart Q} {Ξ : InertDecompositions Q}
  {W : FiniteVector Q} {C : Collection Y}
  {Ω : Set (DiscreteClass K')} {Z : Partition Ω n}

open SignedSatake.Reflection

def publishedAt (P : RationalChart Q) (Y : CuspidalData.{u}) (A : CuspidalModel.Family Y.factors) (μ : DiscreteSpectrum.{u})
    (E : Arithmetic.{u})
    (M₀ : ∀ v : Place K, ¬ Completions.SplitAt J v → Hyperbolic.Model (Q.B.K v) (n / 2)) : Prop :=
  let M : WittModels Q := ⟨M₀,fun v hv ↦ (M₀ v hv).decompositions⟩
  let Ξ := M.elementary.haar.count.original
  GlobalTransfer.strong P μ Ξ E ∧ GlobalTransfer.descent P Y A Ξ E

/-- Representation-theoretic inputs at finite and infinite places. -/
def PublishedTransfer (Y : CuspidalData.{u}) {E : Arithmetic.{u}} (B : Definite.BorelTheorem E)
    (A : CuspidalModel.Family Y.factors) : Prop :=
  Schur.BorelWeil ∧ ∃ (_C : AtAll Y) (μ : DiscreteSpectrum.{u}), discreteSpectrum Y μ ∧
    ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
      (J : FieldView K K') (f : Eligible J),
      letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
      ∀ n : ℕ, ∀ hn : 0 < n,
        letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
        ∀ b : Nonempty (Definite.Setup J), publishedAt
          (FiniteVector.standardRational (n:=n) B b.some.valid (Definite.plain b.some.real)) Y A μ E (Definite.standard_model B (Definite.plain b.some.real) b.some.valid n)


theorem PublishedTransfer.definite {B : Definite.BorelTheorem E} {A : CuspidalModel.Family Y.factors}
    (G : PublishedTransfer Y B A)
    (hF : restrictionLaw Y.correspondence)
    (hG : LocalLanglands.SmoothDual.GelfandKazhdan.{u})
    (hD : LocalLanglands.SmoothDual.DualLaw Y.correspondence)
    (E₀ : ArtinInputs.{u}) (ht : respectsIsomorphisms Y.correspondence)
    (hχ : LocalCharacter.Compatible Y.correspondence) (m : HeckeIndependence A) :
    DefiniteTransfer Y B := by
  obtain ⟨bw,C,μ,mw,h⟩ := G
  let R := C.rings ht
  have l := Length.localClassification (Y:=Y) R.val hF hG hD E₀ ht hχ
  refine ⟨bw,R,μ,Length.discreteSpectrum.residual mw C ht,?_⟩
  intro K K' _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  intro b
  obtain ⟨hs,hd⟩ := h J f n hn b
  exact ⟨hs.all_realizations ⟨f.real,f.imaginary,f.quadratic⟩,hd.shotton hG l m⟩

theorem PublishedTransfer.speh {E₁ : Arithmetic.{u}} {A : CuspidalModel.Family Y.factors}
    (G : PublishedTransfer Y (Definite.ReferenceClassNumber.borel (Definite.Adelic.class_numbers E₁)) A)
    (hF : restrictionLaw Y.correspondence)
    (hG : LocalLanglands.SmoothDual.GelfandKazhdan.{u})
    (hD : LocalLanglands.SmoothDual.DualLaw Y.correspondence)
    (E₀ : ArtinInputs.{u}) (ht : respectsIsomorphisms Y.correspondence)
    (hχ : LocalCharacter.Compatible Y.correspondence)
    (m : HeckeIndependence A) : SpehTransfer E₁ Y A :=
  (G.definite hF hG hD E₀ ht hχ m).speh hF hG hD E₀ ht hχ m

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end
