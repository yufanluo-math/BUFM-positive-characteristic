import CoreBatch16121
import CoreBatch16120
import CoreBatch00582
import CoreBatch10925
import CoreBatch00606
import CoreBatch00599
import CoreBatch16122


-- ClassicalLaws
section



/-! # Analytic inputs restricted to smooth, bounded cusp forms of rank at least two -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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
namespace UnitaryParameters

structure ClassicalLaws (A : UnitaryParameters.{u}) : Prop where
  finiteness : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    1 < n → X.Smooth → X.UniformBounds → X.Infinitesimal → (∀ x : X.V, ZeroMeans x.val) →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) →
    ∀ L : FiniteLevel K n, TypeFiniteness X.discrete.toMinimal.toInvariant.rotate
      (FixSpace (X.discrete.toMinimal.space.action.comp L.product.subtype))
  whittaker : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    1 < n → X.Smooth → X.UniformBounds → X.Infinitesimal → (∀ x : X.V, ZeroMeans x.val) →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) → X.Nonvanishing
  conjugate : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n)
    (h : OnUnitarySpectrum X) (s : Emb K) (w : ℂˣ),
    (A.parameters X h s).trace (LocalType.Logarithm.bar w) =
      (A.parameters X h (mate s)).trace w
  determinant : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n)
    (ω : Idelic K →* ℂˣ) (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1) (s : Emb K) (w : ℂˣ),
      (ω (1,infiniteFactor s w)).val =
        LinearMap.det ((A.parameters X ⟨ω,h,hu⟩ s).act w)
  tensor : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X Y : ClassicalSpace K n)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y) (χ : ClassChar K),
    IsUnitary χ → X.twist χ = Y → ∀ (s : Emb K) (w : ℂˣ),
      (A.parameters Y hy s).trace w = twistAt χ s w * (A.parameters X hx s).trace w
  places : ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {n : ℕ} (X : ClassicalSpace K n) (Y : ClassicalSpace L n)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b),
    X.transport f hf = Y → ∀ (s : Emb L) (w : ℂˣ),
      (A.parameters Y hy s).trace w =
        (A.parameters X hx (s.comp f.toAlgHom)).trace w


variable {A : UnitaryParameters.{u}}

theorem ClassicalLaws.compact (p : A.ClassicalLaws) (X : ClassicalSpace K n)
    (h : OnUnitarySpectrum X) (L : FiniteLevel K n) :
    TypeFiniteness X.discrete.toMinimal.toInvariant.rotate
      (FixSpace (X.discrete.toMinimal.space.action.comp L.product.subtype)) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt X.positive) with e|he
  · have hn : n = 1 := e.symm
    subst n
    exact X.one_types L
  obtain ⟨ω,hω,hu⟩ := h
  exact p.finiteness X he (X.smooth_of_central hω) (X.bounded_of_unitary hω hu)
    X.infinitesimal X.integrals ω hω hu L

theorem ClassicalLaws.period (p : A.ClassicalLaws) (X : ClassicalSpace K n)
    (h : OnUnitarySpectrum X) : X.Nonvanishing := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt X.positive) with e|he
  · have hn : n = 1 := e.symm
    subst n
    exact X.one_nonvanishing
  obtain ⟨ω,hω,hu⟩ := h
  exact p.whittaker X he (X.smooth_of_central hω) (X.bounded_of_unitary hω hu)
    X.infinitesimal X.integrals ω hω hu

theorem ClassicalLaws.unitary (p : A.ClassicalLaws) : A.Laws where
  multiplicity X _ _ ω h hu _ hD hd L := (p.compact X ⟨ω,h,hu⟩ L).finite hD hd
  nonvanishing X _ _ ω h hu := p.period X ⟨ω,h,hu⟩
  conjugate := p.conjugate
  determinant := p.determinant
  tensor := p.tensor
  places := p.places

end UnitaryParameters

end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG

end

end


-- FourierSeparation
section




/-! # The vanishing implication in the global Fourier expansion -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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



namespace AdditiveBox

theorem nontrivial (K : Type u) [Field K] [NumberField K] :
    ∃ z, (traceCharacter K).phase z ≠ 1 := by
  obtain ⟨v,_⟩ := RationalSet.exists_place K 2
  by_contra! he
  apply psiAt_nontrivial v
  apply MonoidHom.ext
  intro a
  have h := he (0,insertEntry v a.toAdd)
  change (traceCharacter K).ρ 0 * (traceCharacter K).ψ (insertEntry v a.toAdd) = 1 at h
  rw [(traceCharacter K).zeroR,one_mul] at h
  exact Units.ext (ULift.ext _ _ h)

theorem unitary (K : Type u) [Field K] [NumberField K] :
    ∀ z, ‖(traceCharacter K).phase z‖ = 1 :=
  (traceCharacter K).unit_phase (compact_box K) (covers K)

end AdditiveBox

namespace ClassicalSpace

/-- Only the zero-test in the expansion is used. Allowing all
rational matrices in the premise includes every embedded GL(n-1)
representative, without choosing a section of the orbit set.
There is no normalizing constant in the test. -/
def Separation (X : ClassicalSpace K n) : Prop :=
  let D := (traceCharacter K).unipotent n
  ∃ μ : Measure D.Domain, IsLocallyFiniteMeasure μ ∧ D.Invariant μ ∧
    ∀ (x : X.V) (g : Point K n), (∀ γ : GL (Ix.{u} n) K,
      (∫ z, X.periods.descend x (rational γ * g) z ∂μ) = 0) → value x.val g = 0

theorem Separation.period {X : ClassicalSpace K n} (hs : X.Separation) : X.Nonvanishing := by
  obtain ⟨μ,hμ,hi,he⟩ := hs
  obtain ⟨x,g,hg⟩ := nonzero_value X.discrete.toMinimal
  obtain ⟨γ,hγ⟩ := not_forall.mp (mt (he x g) hg)
  exact FormTests.PeriodData.Forms.normalize (AdditiveBox.quotient_compact K n) μ hi x
    (rational γ * g) hγ

end ClassicalSpace

open Unitarize
namespace UnitaryParameters

structure ExpansionLaws (A : UnitaryParameters.{u}) : Prop where
  finiteness : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    1 < n → X.Smooth → X.UniformBounds → X.Infinitesimal → (∀ x : X.V, ZeroMeans x.val) →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) →
    ∀ L : FiniteLevel K n, TypeFiniteness X.discrete.toMinimal.toInvariant.rotate
      (FixSpace (X.discrete.toMinimal.space.action.comp L.product.subtype))
  expansion : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    1 < n → X.Smooth → X.UniformBounds → X.Infinitesimal → (∀ x : X.V, ZeroMeans x.val) →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) →
      (∀ z, ‖(traceCharacter K).phase z‖ = 1) → (∃ z, (traceCharacter K).phase z ≠ 1) →
      X.Separation
  conjugate : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n)
    (h : OnUnitarySpectrum X) (s : Emb K) (w : ℂˣ),
    (A.parameters X h s).trace (LocalType.Logarithm.bar w) =
      (A.parameters X h (mate s)).trace w
  determinant : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n)
    (ω : Idelic K →* ℂˣ) (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1) (s : Emb K) (w : ℂˣ),
      (ω (1,infiniteFactor s w)).val =
        LinearMap.det ((A.parameters X ⟨ω,h,hu⟩ s).act w)
  tensor : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X Y : ClassicalSpace K n)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y) (χ : ClassChar K),
    IsUnitary χ → X.twist χ = Y → ∀ (s : Emb K) (w : ℂˣ),
      (A.parameters Y hy s).trace w = twistAt χ s w * (A.parameters X hx s).trace w
  places : ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {n : ℕ} (X : ClassicalSpace K n) (Y : ClassicalSpace L n)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b),
    X.transport f hf = Y → ∀ (s : Emb L) (w : ℂˣ),
      (A.parameters Y hy s).trace w =
        (A.parameters X hx (s.comp f.toAlgHom)).trace w

theorem ExpansionLaws.full {A : UnitaryParameters.{u}} (p : A.ExpansionLaws) :
    A.ClassicalLaws where
  finiteness := p.finiteness
  whittaker X hn hs hb hz hm ω hω hu :=
    (p.expansion X hn hs hb hz hm ω hω hu (AdditiveBox.unitary _)
      (AdditiveBox.nontrivial _)).period
  conjugate := p.conjugate
  determinant := p.determinant
  tensor := p.tensor
  places := p.places

end UnitaryParameters


end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- FullCompactType
section




/-! # One finite-dimensional type for the entire maximal compact group -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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


open BUFM.CompactProduct
namespace CompactFamily

abbrev J (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  unitary K n × FiniteLevel.Basics K n

def inside : J K n →* Point K n :=
  (unitary K n).subtype.prodMap (FiniteLevel.Basics K n).subtype

theorem continuous_inside : Continuous (inside : J K n → Point K n) :=
  (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)

variable (X : ClassicalSpace K n)

/-- Finiteness for vectors in images of a single finite-dimensional
continuous representation of the full maximal compact group. -/
def FixedTypes : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module Coefficient.{u} E] [FiniteDimensional Coefficient.{u} E]
    (b : J K n →* Module.End Coefficient.{u} E),
    (∀ (z : E) (l : E →ₗ[Coefficient.{u}] Coefficient.{u}),
      Continuous (fun k ↦ (l (b k z)).down)) →
    ∀ (z₀ : E) (W : Submodule Coefficient.{u} X.V),
      (∀ x ∈ W, ∃ T : E →ₗ[Coefficient.{u}] X.V, T z₀ = x ∧
        ∀ k z g, value (T (b k z)).val g = value (T z).val (g * inside k)) →
        FiniteDimensional Coefficient.{u} W

def row (x : X.V) (g : Point K n) (k : J K n) := value x.val (g * inside k)

def atAdele (g : Point K n) : X.V →ₗ[Coefficient.{u}] Coefficient.{u} where
  toFun x := value x.val g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem row_mem (L : FiniteLevel K n) {I : Type u} (c : FiniteLevel.Basics K n → I)
    (hc : ∀ x y, c x = c y → x.val⁻¹ * y.val ∈ L.product)
    (B : Submodule Coefficient.{u} (unitary K n → Coefficient.{u})) (x : X.V)
    (ht : x ∈ FixSpace (X.discrete.toMinimal.space.action.comp L.product.subtype))
    (hb : ∀ l : X.V →ₗ[Coefficient.{u}] Coefficient.{u},
      (fun a ↦ l (X.discrete.toMinimal.toInvariant.rotate a x)) ∈ B)
    (g : Point K n) : row X x g ∈ columns B c := by
  refine ⟨(X.vector x).1.continuous.comp (continuous_const.mul continuous_inside),?_,?_⟩
  · intro p
    have h := hb (atAdele X (g * inside p))
    have eq (a : unitary K n) : row X x g (p*(a,1)) =
        atAdele X (g * inside p) (X.discrete.toMinimal.toInvariant.rotate a x) := by
      rw [row,map_mul,← mul_assoc]
      change x.val ((g * inside p).1 * a.val) ((g * inside p).2 * 1) = _
      rw [mul_one]
      rfl
    simpa only [eq] using h
  intro b a y z ey
  let q : L.product := ⟨y.val⁻¹ * z.val,hc y z ey⟩
  have h := congrArg (fun w : X.V ↦ w.val (g.1 * a.val) (g.2 * (b.val*y.val))) (ht q)
  change x.val _ (g.2 * (b.val*y.val) * (y.val⁻¹*z.val)) =
    x.val _ (g.2 * (b.val*y.val)) at h
  rw [mul_assoc,mul_assoc b.val,← mul_assoc y.val,mul_inv_cancel,one_mul] at h
  exact h.symm

variable {X} {E : Submodule Coefficient.{u} (J K n → Coefficient.{u})}
  {x : X.V} (hx : ∀ g, row X x g ∈ E)

def fromDual : Dual Coefficient.{u} E →ₗ[Coefficient.{u}] Form K n where
  toFun l a b := l ⟨row X x (a,b),hx (a,b)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lands [FiniteDimensional Coefficient.{u} E] (l : Dual Coefficient.{u} E) :
    fromDual hx l ∈ X.V := by
  have h : ⊤ ≤ X.V.comap (fromDual hx) := by
    rw [← BUFM.CompactProduct.span E]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact X.discrete.toMinimal.toInvariant.finite k.2.val _
      (X.discrete.toMinimal.toInvariant.compact k.1.val k.1.property _ x.property)
  exact h (show l ∈ (⊤ : Submodule Coefficient.{u} _) from trivial)

def realize [FiniteDimensional Coefficient.{u} E] :
    Dual Coefficient.{u} E →ₗ[Coefficient.{u}] X.V :=
  (fromDual hx).codRestrict _ (lands hx)

theorem recovers [FiniteDimensional Coefficient.{u} E] :
    realize hx (atPoint E 1) = x := by
  apply Subtype.ext
  funext a b
  change value x.val ((a,b)*inside 1) = _
  rw [map_one,mul_one]
  rfl

theorem intertwines [FiniteDimensional Coefficient.{u} E] (h : LeftStable E)
    (k : J K n) (l : Dual Coefficient.{u} E) (g : Point K n) :
    value (realize hx (representation h k l)).val g = value (realize hx l).val (g * inside k) := by
  change l (left h k ⟨row X x g,hx g⟩) = l ⟨row X x (g * inside k),hx _⟩
  apply congrArg l
  apply Subtype.ext
  funext a
  change value x.val (g*inside (k*a)) = value x.val (g*inside k*inside a)
  rw [map_mul,mul_assoc]

theorem of_fixedTypes (h : FixedTypes X) (L : FiniteLevel K n) :
    TypeFiniteness X.discrete.toMinimal.toInvariant.rotate
      (FixSpace (X.discrete.toMinimal.space.action.comp L.product.subtype)) := by
  intro B hB W hW hw
  obtain ⟨I,hi,c,hc⟩ := L.codes
  let E := columns B c
  haveI : FiniteDimensional Coefficient.{u} E := BUFM.CompactProduct.finite B c
  haveI : FiniteDimensional Coefficient.{u} (Dual Coefficient.{u} E) := by infer_instance
  have hs : LeftStable E := stable B c
  apply h _ (representation hs) (matrix_coefficients hs (fun f ↦ f.property.1)) (atPoint E 1) W
  intro x hx'
  have hx := row_mem X L c hc B x (hW hx') (hw x hx')
  exact ⟨realize hx,recovers hx,intertwines hx hs⟩

end CompactFamily


end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- MaximalLaws
section



/-! # The analytic hypotheses with one compact group at all places -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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
namespace UnitaryParameters


structure MaximalLaws (A : UnitaryParameters.{u}) : Prop where
  finiteness : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    1 < n → X.Smooth → X.UniformBounds → X.Infinitesimal → (∀ x : X.V, ZeroMeans x.val) →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) →
      CompactFamily.FixedTypes X
  expansion : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    1 < n → X.Smooth → X.UniformBounds → X.Infinitesimal → (∀ x : X.V, ZeroMeans x.val) →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) →
      (∀ z, ‖(traceCharacter K).phase z‖ = 1) → (∃ z, (traceCharacter K).phase z ≠ 1) →
      X.Separation
  conjugate : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n)
    (h : OnUnitarySpectrum X) (s : Emb K) (w : ℂˣ),
    (A.parameters X h s).trace (LocalType.Logarithm.bar w) =
      (A.parameters X h (mate s)).trace w
  determinant : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n)
    (ω : Idelic K →* ℂˣ) (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1) (s : Emb K) (w : ℂˣ),
      (ω (1,infiniteFactor s w)).val =
        LinearMap.det ((A.parameters X ⟨ω,h,hu⟩ s).act w)
  tensor : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X Y : ClassicalSpace K n)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y) (χ : ClassChar K),
    IsUnitary χ → X.twist χ = Y → ∀ (s : Emb K) (w : ℂˣ),
      (A.parameters Y hy s).trace w = twistAt χ s w * (A.parameters X hx s).trace w
  places : ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {n : ℕ} (X : ClassicalSpace K n) (Y : ClassicalSpace L n)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b),
    X.transport f hf = Y → ∀ (s : Emb L) (w : ℂˣ),
      (A.parameters Y hy s).trace w =
        (A.parameters X hx (s.comp f.toAlgHom)).trace w


theorem MaximalLaws.full {A : UnitaryParameters.{u}} (p : A.MaximalLaws) : A.ExpansionLaws where
  finiteness X hn hs hb hz hm ω hω hu := CompactFamily.of_fixedTypes
    (p.finiteness X hn hs hb hz hm ω hω hu)
  expansion := p.expansion
  conjugate := p.conjugate
  determinant := p.determinant
  tensor := p.tensor
  places := p.places

end UnitaryParameters


end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- IntegralCusps
section



/-! # The same cuspidal subspaces defined by ordinary constant terms -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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



/-- A subspace of actual functions, using only the normalized integral on
the explicit additive quotient for the cuspidality condition. -/
structure IntegralSpace (K : Type u) [Field K] [NumberField K] (n : ℕ) where
  V : Piece K n
  positive : 0 < n
  minimal : Minimal V
  left : ∀ x ∈ V, Left x
  regular : ∀ x ∈ V, RegularVector x
  vanishing : ∀ x, ∀ h : x ∈ V, StandardRadical.Vanishing (left x h) (regular x h).1.continuous

def IntegralSpace.read (Y : IntegralSpace K n) : ClassicalSpace K n where
  V := Y.V
  positive := Y.positive
  discrete :=
    { toMinimal := Y.minimal
      left := Y.left
      cusp := fun x h ↦ (StandardRadical.iff_cusp _ _).mpr (Y.vanishing x h) }
  regular := Y.regular

def ClassicalSpace.ordinary (X : ClassicalSpace K n) : IntegralSpace K n where
  V := X.V
  positive := X.positive
  minimal := X.discrete.toMinimal
  left := X.discrete.left
  regular := X.regular
  vanishing x h := (StandardRadical.iff_cusp _ _).mp (X.discrete.cusp x h)

def ordinarySpaces (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    ClassicalSpace K n ≃ IntegralSpace K n where
  toFun := ClassicalSpace.ordinary
  invFun := IntegralSpace.read
  left_inv _ := rfl
  right_inv _ := rfl

open Unitarize
namespace UnitaryParameters

structure IntegralLaws (A : UnitaryParameters.{u}) : Prop where
  finiteness : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    1 < n → X.Smooth → X.UniformBounds → X.Infinitesimal → X.Vanishing →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) →
      CompactFamily.FixedTypes X
  expansion : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    1 < n → X.Smooth → X.UniformBounds → X.Infinitesimal → X.Vanishing →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) →
      (∀ z, ‖(traceCharacter K).phase z‖ = 1) → (∃ z, (traceCharacter K).phase z ≠ 1) →
      X.Separation
  conjugate : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n)
    (h : OnUnitarySpectrum X) (s : Emb K) (w : ℂˣ),
    (A.parameters X h s).trace (LocalType.Logarithm.bar w) =
      (A.parameters X h (mate s)).trace w
  determinant : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n)
    (ω : Idelic K →* ℂˣ) (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1) (s : Emb K) (w : ℂˣ),
      (ω (1,infiniteFactor s w)).val =
        LinearMap.det ((A.parameters X ⟨ω,h,hu⟩ s).act w)
  tensor : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X Y : ClassicalSpace K n)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y) (χ : ClassChar K),
    IsUnitary χ → X.twist χ = Y → ∀ (s : Emb K) (w : ℂˣ),
      (A.parameters Y hy s).trace w = twistAt χ s w * (A.parameters X hx s).trace w
  places : ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {n : ℕ} (X : ClassicalSpace K n) (Y : ClassicalSpace L n)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b),
    X.transport f hf = Y → ∀ (s : Emb L) (w : ℂˣ),
      (A.parameters Y hy s).trace w =
        (A.parameters X hx (s.comp f.toAlgHom)).trace w

theorem IntegralLaws.full {A : UnitaryParameters.{u}} (p : A.IntegralLaws) : A.MaximalLaws where
  finiteness X hn hs hb hz hm := p.finiteness X hn hs hb hz (X.vanish hm)
  expansion X hn hs hb hz hm := p.expansion X hn hs hb hz (X.vanish hm)
  conjugate := p.conjugate
  determinant := p.determinant
  tensor := p.tensor
  places := p.places

end UnitaryParameters


end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- ArchAtPlace
section


/-! # One archimedean parameter at each place -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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
namespace ArchAtPlace
local notation "barC" => LocalType.Logarithm.bar

def base (v : InfinitePlace K) : Emb K := v.embedding.toRatAlgHom

def site (s : Emb K) := InfinitePlace.mk s.toRingHom

theorem site_mate (s : Emb K) : site (mate s) = site s :=
  InfinitePlace.mk_conjugate_eq s.toRingHom

theorem two (s : Emb K) : base (site s) = s ∨ base (site s) = mate s := by
  rcases InfinitePlace.embedding_mk_eq s.toRingHom with h|h
  · left; exact AlgHom.ext fun x ↦ DFunLike.congr_fun h x
  right
  exact AlgHom.ext fun x ↦ DFunLike.congr_fun h x

theorem isReal {s : Emb K} (h : mate s = s) : (site s).IsReal := by
  apply InfinitePlace.isReal_mk_iff.mpr
  apply ComplexEmbedding.isReal_iff.mpr
  exact congrArg AlgHom.toRingHom h

theorem twice_bar (w : ℂˣ) : barC (barC w) = w :=
  Units.ext (starRingEnd_self_apply w.val)

theorem continuous_bar : Continuous barC := by
  apply Units.continuous_iff.mpr
  exact ⟨Complex.continuous_conj.comp Units.continuous_val,
    Complex.continuous_conj.comp Units.continuous_coe_inv⟩

/-- The two defining relations involving j in the real Weil group. -/
def AtReal (r : ArchParameter n) : Prop :=
  ∃ j : Module.End ℂ (Columns n), j * j = r.act (-1) ∧
    ∀ w, j * r.act w = r.act (barC w) * j

theorem AtReal.trace {r : ArchParameter n} (h : AtReal r) (w : ℂˣ) :
    r.trace (barC w) = r.trace w := by
  obtain ⟨j,hj,hc⟩ := h
  have hi : IsUnit j := isUnit_mul_self_iff.mp
    (hj.symm ▸ (Group.isUnit (-1 : ℂˣ)).map r.act : IsUnit (j*j))
  obtain ⟨u,rfl⟩ := hi
  have he : r.act (barC w) = u.val * r.act w * u⁻¹.val := by
    rw [hc,mul_assoc,Units.mul_inv,mul_one]
  rw [ArchParameter.trace,he,LinearMap.trace_conj]
  rfl

/-- Both the choice of place and the decision on conjugation depend on
the embedding, and are independent of the space of forms. -/
def orient (s : Emb K) : ℂˣ →* ℂˣ :=
  if base (site s) = s then MonoidHom.id _ else barC

theorem continuous_orient (s : Emb K) : Continuous (orient s) := by
  unfold orient
  split
  · exact continuous_id
  exact continuous_bar

theorem component (s : Emb K) (w : ℂˣ) :
    infiniteFactor (base (site s)) (orient s w) = infiniteFactor s w := by
  unfold orient
  split
  next h => rw [h];rfl
  next h =>
    rw [arch_conjugation, (two s).resolve_left h,Infinity.twice]

def view (r : ArchParameter n) (s : Emb K) : ArchParameter n where
  act := r.act.comp (orient s)
  continuous v l := (r.continuous v l).comp (continuous_orient s)

theorem view_trace (r : ArchParameter n) (s : Emb K) (w : ℂˣ) :
    (view r s).trace w = r.trace (orient s w) := rfl

theorem conjugates (r : InfinitePlace K → ArchParameter n)
    (hr : ∀ v : InfinitePlace K, v.IsReal → AtReal (r v)) (s : Emb K) (w : ℂˣ) :
    (view (r (site s)) s).trace (barC w) = (view (r (site (mate s))) (mate s)).trace w := by
  rw [view_trace,view_trace,site_mate]
  by_cases he : mate s = s
  · have ht := hr (site s) (isReal he)
    rw [he]
    have h : base (site s) = s := (two s).elim id (fun e ↦ e.trans he)
    simp only [orient,if_pos h,MonoidHom.id_apply]
    exact ht.trace w
  unfold orient
  rw [site_mate]
  rcases two s with h|h
  · rw [if_pos h,if_neg (fun e ↦ he (e.symm.trans h))]
    rfl
  rw [if_neg (fun e ↦ he (h.symm.trans e)),if_pos h,twice_bar]
  rfl

end ArchAtPlace


end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- WeilAtInfinity
section


/-! # From normalized local Weil parameters to all embedding formulas -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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
namespace ArchAtPlace
local notation "barC" => LocalType.Logarithm.bar

/-- One change of frame for all complex Weil elements. -/
def Equivalent (r t : ArchParameter n) : Prop :=
  ∃ j : (Module.End ℂ (Columns n))ˣ, ∀ w, j.val * r.act w = t.act w * j.val

theorem Equivalent.trace {r t : ArchParameter n} (h : Equivalent r t) (w : ℂˣ) :
    t.trace w = r.trace w := by
  obtain ⟨u,hc⟩ := h
  have he : t.act w = u.val * r.act w * u⁻¹.val := by
    rw [hc,mul_assoc,Units.mul_inv,mul_one]
  rw [ArchParameter.trace,he,LinearMap.trace_conj]
  rfl

theorem site_base (v : InfinitePlace K) : site (base v) = v :=
  InfinitePlace.mk_embedding v

theorem one_orientation (v : InfinitePlace K) : orient (base v) = MonoidHom.id _ := by
  unfold orient
  rw [site_base, if_pos rfl]

theorem mate_comp (f : K ≃ₐ[ℚ] L) (s : Emb L) :
    mate (s.comp f.toAlgHom) = (mate s).comp f.toAlgHom :=
  AlgHom.ext fun _ ↦ rfl

/-- Choose the restriction of a normalized archimedean parameter to the
complex Weil group just once, in the coordinates of the given place. -/
structure System.{a} where
  localAt : ∀ {K : Type a} [Field K] [NumberField K] {n : ℕ} (X : IntegralSpace K n),
    OnUnitarySpectrum X.read → InfinitePlace K → ArchParameter n

namespace System

def embeddings (A : System.{u}) : UnitaryParameters.{u} where
  parameters X h s := view (A.localAt X.ordinary h (site s)) s

variable {A : System.{u}}

theorem at_base (A : System.{u}) (X : IntegralSpace K n) (h : OnUnitarySpectrum X.read)
    (v : InfinitePlace K) (w : ℂˣ) :
    (A.embeddings.parameters X.read h (base v)).trace w = (A.localAt X h v).trace w := by
  change (A.localAt X h (site (base v))).trace (orient (base v) w) = _
  rw [site_base,one_orientation]
  rfl

structure Laws (A : System.{u}) : Prop where
  finiteness : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    1 < n → X.Smooth → X.UniformBounds → X.Infinitesimal → X.Vanishing →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) →
      CompactFamily.FixedTypes X
  expansion : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    1 < n → X.Smooth → X.UniformBounds → X.Infinitesimal → X.Vanishing →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) →
      (∀ z, ‖(traceCharacter K).phase z‖ = 1) → (∃ z, (traceCharacter K).phase z ≠ 1) →
      X.Separation

  real : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : IntegralSpace K n)
    (h : OnUnitarySpectrum X.read) (v : InfinitePlace K), v.IsReal → AtReal (A.localAt X h v)
  determinant : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : IntegralSpace K n)
    (ω : Idelic K →* ℂˣ) (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1)
    (v : InfinitePlace K) (w : ℂˣ), (ω (1,infiniteFactor (base v) w)).val =
      LinearMap.det ((A.localAt X ⟨ω,h,hu⟩ v).act w)
  tensor : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X Y : IntegralSpace K n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read) (χ : ClassChar K),
    IsUnitary χ → X.read.twist χ = Y.read → ∀ v : InfinitePlace K,
      Equivalent (scalarTensor (A.localAt X hx v) (twistAt χ (base v))
        (continuous_twistAt _ _)) (A.localAt Y hy v)
  places : ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {n : ℕ} (X : IntegralSpace K n) (Y : IntegralSpace L n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b),
    X.read.transport f hf = Y.read → ∀ v : InfinitePlace L,
      Equivalent (A.embeddings.parameters X.read hx ((base v).comp f.toAlgHom))
        (A.localAt Y hy v)

theorem Laws.conjugate (p : A.Laws) (X : ClassicalSpace K n) (h : OnUnitarySpectrum X)
    (s : Emb K) (w : ℂˣ) :
    (A.embeddings.parameters X h s).trace (barC w) =
      (A.embeddings.parameters X h (mate s)).trace w :=
  conjugates (A.localAt X.ordinary h) (p.real X.ordinary h) s w

theorem Laws.change (p : A.Laws) [Algebra K L] (X : ClassicalSpace K n)
    (Y : ClassicalSpace L n) (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b) (he : X.transport f hf = Y)
    (s : Emb L) (w : ℂˣ) :
    (A.embeddings.parameters Y hy s).trace w =
      (A.embeddings.parameters X hx (s.comp f.toAlgHom)).trace w := by
  have H (v : InfinitePlace L) (z : ℂˣ) :
      (A.embeddings.parameters Y hy (base v)).trace z =
      (A.embeddings.parameters X hx ((base v).comp f.toAlgHom)).trace z :=
    (A.at_base Y.ordinary hy v z).trans
      ((p.places X.ordinary Y.ordinary hx hy f hf he v).trace z)
  rcases two s with h|h
  · simpa only [h] using H (site s) w
  have e := H (site s) (barC w)
  rw [h,← mate_comp,p.conjugate,p.conjugate,Infinity.twice,Infinity.twice] at e
  exact e

theorem Laws.twist (p : A.Laws) (X Y : ClassicalSpace K n)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y) (χ : ClassChar K)
    (hu : IsUnitary χ) (he : X.twist χ = Y) (s : Emb K) (w : ℂˣ) :
    (A.embeddings.parameters Y hy s).trace w =
      twistAt χ s w * (A.embeddings.parameters X hx s).trace w := by
  have ht := (p.tensor X.ordinary Y.ordinary hx hy χ hu he (site s)).trace (orient s w)
  rw [trace_scalarTensor] at ht
  have e : twistAt χ (base (site s)) (orient s w) = twistAt χ s w :=
    congrArg (fun b ↦ (χ.inf b).val) (component s w)
  rw [e] at ht
  exact ht

theorem Laws.full (p : A.Laws) : A.embeddings.IntegralLaws where
  finiteness := p.finiteness
  expansion := p.expansion
  conjugate := p.conjugate
  determinant X ω h hu s w := by
    rw [← component s w]
    exact p.determinant X.ordinary ω h hu (site s) (orient s w)
  tensor := p.twist
  places := p.change

end System
end ArchAtPlace


end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- AdelicFlowData
section





/-! # Specialization of the additive and unipotent calculations to the chosen adeles -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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
open FormTests FormTests.NumberBox
namespace AdditiveBox

open BUFM.Fourier
open BUFM.Fourier.Paired
open FormTests.SplitPhase (Mat Cells)

def datum (K : Type u) [Field K] [NumberField K] : BUFM.Fourier.Data K (Adeles K) where
  ι := entire K
  box := ⟨box K,compact_box K,covers K⟩
  closed := closed K
  χ := (traceCharacter K).phase
  cont := ((traceCharacter K).contR.comp continuous_fst).mul
    ((traceCharacter K).contS.comp continuous_snd)
  one := (traceCharacter K).diagonal_one
  add := (traceCharacter K).phase_add
  unit := unitary K
  separates _ h := annihilator h

theorem rational_eq (r : Mat K n) :
    parts _ _ n ((datum K).rational r) = rational r :=
  by
    letI := quotient_compact K n
    exact compare_rat (p:=traceCharacter K) rfl r

theorem rectangle (t : ℕ) (u : Point K n) :
    Radical {i | BUFM.Fourier.idx i < t} u ↔
      ∃ z : Cells.{u} n → Adeles K, parts _ _ n (rect t n z) = u := by
  rw [← rect_iff]
  unfold Radical OffBlock BUFM.Fourier.Off
  simp only [Set.mem_setOf_eq,not_lt]

variable {X : ClassicalSpace K n}
theorem continuous_translate (x : X.V) (g : Point K n) :
    Continuous (Paired.translate x g) :=
  (X.vector x).1.continuous.comp ((parts_cont n).mul continuous_const)

theorem stable_translate (x : X.V) (g : Point K n) :
    (datum K).Stable n (Paired.translate x g) := by
  intro r _ a
  unfold Paired.translate
  rw [map_mul,rational_eq,mul_assoc]
  exact congrArg ULift.down (X.discrete.left x.val x.property r _)

end AdditiveBox
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- DirectGenericity
section





/-! # Global Whittaker detection from the actual constant terms -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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
open FormTests FormTests.NumberBox
namespace AdditiveBox

open BUFM.Fourier BUFM.Fourier.Paired
open FormTests.SplitPhase (Mat Cells)

variable {X : ClassicalSpace K n}

theorem cusp_translate (hv : X.Vanishing) (x : X.V) (g : Point K n) :
    (datum K).Cusp n (Paired.translate x g) := by
  intro s h₀ hs
  let t : Set (Ix.{u} n) := {i | BUFM.Fourier.idx i < s}
  have h₁ : t.Nonempty := ⟨⟨⟨0,h₀.trans hs⟩⟩,h₀⟩
  have h₂ : tᶜ.Nonempty := ⟨⟨⟨s,hs⟩⟩,Nat.lt_irrefl s⟩
  let f := Paired.translate x g
  let P := (datum K).slab n s n
  have hP : P.Allowed f := (stable_translate (X:=X) x g).cut
    (continuous_translate (X:=X) x g) hs.le
  have hcuspidal : Cuspidal x.val :=
    (StandardRadical.iff_cusp _ _).mpr (hv x)
  funext y
  apply (hP.period y).by_samples
  · exact (hP.1.comp (P.cont.mul continuous_const)).mul P.cθ
  intro ε hε
  obtain ⟨m,u,hu,he⟩ := hcuspidal t h₁ h₂ (parts _ _ n y * g) 1 ε hε
  choose b hb using fun i ↦ (rectangle s _).mp (hu i)
  refine ⟨m,b,fun z ↦ ?_⟩
  have hz : Radical t (parts _ _ n (rect s n z)) := (rectangle _ _).mpr ⟨z,rfl⟩
  have hsum := he _ hz
  have eq (i : Fin (m+1)) :
      f (P.u (b i + z) * y) * P.θ (b i + z) =
      1 * (value x.val (u i * parts _ _ n (rect s n z) * (parts _ _ n y * g))).down := by
    rw [P.add]
    change eval x.val (parts _ _ n (rect s n (b i) * rect s n z * y) * g) * 1 = _
    rw [map_mul,map_mul,hb,mul_one,one_mul,mul_assoc _ (parts _ _ n y) g]
    rfl
  change ‖∑ i, f (P.u (b i + z) * y) * P.θ (b i + z)‖ < _
  simp only [eq]
  exact hsum

theorem direct (X : ClassicalSpace K n) (hv : X.Vanishing) : X.Separation := by
  let p := traceCharacter K
  letI := quotient_compact K n
  obtain ⟨μ,hμ,_,hi⟩ := p.right_probability (show IsClosed p.principal from closed K) n
  letI := hμ
  refine ⟨μ,inferInstance,hi,fun x g hx ↦ ?_⟩
  have h := BUFM.Fourier.Data.detection (M:=Paired.model p hi)
    X.positive (show ∃ a, (datum K).χ a ≠ 1 from nontrivial K)
    (continuous_translate (X:=X) x g) (stable_translate (X:=X) x g) (cusp_translate hv x g)
    (fun r ↦ read_period (D:=datum K) (p:=p) rfl rfl hi X.periods x g r (hx r))
  unfold Paired.translate at h
  rw [map_one, one_mul] at h
  exact ULift.ext _ _ h

end AdditiveBox
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- WeilConjugatePairs
section


/-! # Matching conjugate Weil characters, including all multiplicities -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u v w
set_option maxHeartbeats 8000000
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
namespace ArchAtPlace
local notation "barC" => LocalType.Logarithm.bar

namespace CharacterData

theorem matchIndex {I : Type v} {J : Type w} [Fintype I] [Fintype J]
    (x : I → (ℂˣ →* ℂ)) (y : J → (ℂˣ →* ℂ))
    (h : ∀ z, (∑ i, x i z) = ∑ j, y j z) :
    ∃ e : I ≃ J, ∀ i, y (e i) = x i := by
  have hm := character_multiset x y h
  have hcard (z : ℂˣ →* ℂ) : Fintype.card {i // x i = z} = Fintype.card {j // y j = z} := by
    have eq := congrArg (Multiset.count z) hm
    rw [Multiset.count_map,Multiset.count_map] at eq
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa only [Finset.card,Finset.filter_val,eq_comm] using eq
  let e := fun z ↦ Fintype.equivOfCardEq (hcard z)
  exact ⟨(Equiv.sigmaFiberEquiv x).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv y)),
    fun i ↦ (e (x i) ⟨i,rfl⟩).property⟩

/-- Use the given permutation on one side of each pair and its inverse on the
other. Each index carrying a fixed label can be fixed individually. -/
theorem matchInvolution {I : Type v} {A : Type w} (x : I → A) (b : A → A)
    (hb : Function.Involutive b) (e : Equiv.Perm I) (he : ∀ i, x (e i) = b (x i)) :
    ∃ σ : I → I, Function.Involutive σ ∧ ∀ i, x (σ i) = b (x i) := by
  letI : LinearOrder A := linearOrderOfSTO WellOrderingRel
  have hi (i : I) : x (e.symm i) = b (x i) := by
    have h := he (e.symm i)
    rw [e.apply_symm_apply] at h
    exact (hb _).symm.trans (congrArg b h.symm)
  let σ := fun i ↦ if x i < b (x i) then e i else if b (x i) < x i then e.symm i else i
  have hs (i : I) : x (σ i) = b (x i) := by
    rcases lt_trichotomy (x i) (b (x i)) with h|h|h
    · simpa only [σ,if_pos h] using he i
    · have h₁ : ¬x i < b (x i) := not_lt_of_ge h.ge
      have h₂ : ¬b (x i) < x i := not_lt_of_ge h.le
      simpa only [σ,if_neg h₁,if_neg h₂] using h
    · simpa only [σ,if_neg (not_lt_of_gt h),if_pos h] using hi i
  refine ⟨σ,fun i ↦ ?_,hs⟩
  change (if x (σ i) < b (x (σ i)) then e (σ i)
    else if b (x (σ i)) < x (σ i) then e.symm (σ i) else σ i) = i
  rw [hs,hb]
  rcases lt_trichotomy (x i) (b (x i)) with h|h|h
  · simp only [σ,if_neg (not_lt_of_gt h),if_pos h,e.symm_apply_apply]
  · have h₁ : ¬x i < b (x i) := not_lt_of_ge h.ge
    have h₂ : ¬b (x i) < x i := not_lt_of_ge h.le
    simp only [σ,if_neg h₁,if_neg h₂]
  · simp only [σ,if_pos h,if_neg (not_lt_of_gt h),e.apply_symm_apply]

theorem conjugatePairs (x : Fin n → (ℂˣ →* ℂ))
    (h : ∀ w, (∑ i, x i (barC w)) = ∑ i, x i w) :
    ∃ σ : Fin n → Fin n, Function.Involutive σ ∧ ∀ i w, x (σ i) w = x i (barC w) := by
  let b := fun f : ℂˣ →* ℂ ↦ f.comp barC
  have hb : Function.Involutive b := fun f ↦ MonoidHom.ext fun w ↦ congrArg f (twice_bar w)
  obtain ⟨e,he⟩ := matchIndex (fun i ↦ b (x i)) x h
  obtain ⟨σ,hσ,ht⟩ := matchInvolution x b hb e he
  exact ⟨σ,hσ,fun i w ↦ DFunLike.congr_fun (ht i) w⟩

def root (z : ℂ) : ℂ := (IsAlgClosed.exists_pow_nat_eq z (n:=2) (by decide)).choose

theorem root_square (z : ℂ) : root z * root z = z := by
  rw [← pow_two]
  exact (IsAlgClosed.exists_pow_nat_eq z (n:=2) (by decide)).choose_spec

end CharacterData
end ArchAtPlace
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- DirectSpectrum
section



/-! # The analytic hypotheses after direct detection of Whittaker periods -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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
namespace ArchAtPlace.System

variable {A : System.{u}}

structure SpectralLaws (A : System.{u}) : Prop where
  finiteness : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    1 < n → X.Smooth → X.UniformBounds → X.Infinitesimal → X.Vanishing →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) →
      CompactFamily.FixedTypes X
  real : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : IntegralSpace K n)
    (h : OnUnitarySpectrum X.read) (v : InfinitePlace K), v.IsReal → AtReal (A.localAt X h v)
  determinant : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : IntegralSpace K n)
    (ω : Idelic K →* ℂˣ) (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1)
    (v : InfinitePlace K) (w : ℂˣ), (ω (1,infiniteFactor (base v) w)).val =
      LinearMap.det ((A.localAt X ⟨ω,h,hu⟩ v).act w)
  tensor : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X Y : IntegralSpace K n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read) (χ : ClassChar K),
    IsUnitary χ → X.read.twist χ = Y.read → ∀ v : InfinitePlace K,
      Equivalent (scalarTensor (A.localAt X hx v) (twistAt χ (base v))
        (continuous_twistAt _ _)) (A.localAt Y hy v)
  places : ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {n : ℕ} (X : IntegralSpace K n) (Y : IntegralSpace L n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b),
    X.read.transport f hf = Y.read → ∀ v : InfinitePlace L,
      Equivalent (A.embeddings.parameters X.read hx ((base v).comp f.toAlgHom))
        (A.localAt Y hy v)



theorem SpectralLaws.laws (p : A.SpectralLaws) : A.Laws where
  finiteness := p.finiteness
  expansion := fun X _ _ _ _ hv _ _ _ _ _ ↦ AdditiveBox.direct X hv
  real := p.real
  determinant := p.determinant
  tensor := p.tensor
  places := p.places

end ArchAtPlace.System
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- DiagonalWeilParameters
section


/-! # Diagonal parameters and a real Weil operator from scalar characters -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u v w
set_option maxHeartbeats 8000000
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
namespace ArchAtPlace
local notation "barC" => LocalType.Logarithm.bar

namespace CharacterData

abbrev Row (n : ℕ) := Fin n → (ℂˣ →* ℂ)

def acts (r : ArchParameter n) (f : Row n) : Prop :=
  ∀ (w : ℂˣ) (x : Columns n) (i : Fin n), r.act w x i = f i w * x i

def diagonalOp (z : Fin n → ℂ) : Module.End ℂ (Columns n) where
  toFun x i := z i * x i
  map_add' x y := funext fun i ↦ mul_add _ _ _
  map_smul' a x := funext fun i ↦ mul_left_comm _ _ _

theorem coordinates (z : Fin n → ℂ) :
    LinearMap.toMatrix' (diagonalOp z) = Matrix.diagonal z := by
  ext i j
  rw [LinearMap.toMatrix'_apply,Matrix.diagonal_apply]
  change z i * (if i = j then 1 else 0) = _
  split <;> simp_all

def parameter (f : Fin n → LocalType.Logarithm.Character) : ArchParameter n where
  act :=
    { toFun := fun w ↦ diagonalOp (fun i ↦ (f i).χ w)
      map_one' := by
        apply LinearMap.ext
        intro x
        exact funext fun i ↦ by
          change (f i).χ 1 * x i = x i
          rw [map_one,one_mul]
      map_mul' := by
        intro a b
        apply LinearMap.ext
        intro x
        exact funext fun i ↦ by
          change (f i).χ (a*b) * x i = (f i).χ a * ((f i).χ b * x i)
          rw [map_mul,mul_assoc] }
  continuous v l := by
    apply l.continuous_of_finiteDimensional.comp
    exact continuous_pi fun i ↦ (f i).regular.mul continuous_const

theorem parameter_acts (f : Fin n → LocalType.Logarithm.Character) :
    acts (parameter f) (fun i ↦ (f i).χ) := fun _ _ _ ↦ rfl

variable {r t : ArchParameter n} {f g : Row n}

theorem acts.det (h : acts r f) (w : ℂˣ) :
    LinearMap.det (r.act w) = ∏ i, f i w := by
  have he : r.act w = diagonalOp (fun i ↦ f i w) :=
    LinearMap.ext fun x ↦ funext fun i ↦ h w x i
  rw [he,← LinearMap.det_toMatrix',coordinates,Matrix.det_diagonal]

theorem acts.trace (h : acts r f) (w : ℂˣ) : r.trace w = ∑ i, f i w := by
  have he : r.act w = diagonalOp (fun i ↦ f i w) :=
    LinearMap.ext fun x ↦ funext fun i ↦ h w x i
  rw [ArchParameter.trace,he,LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)),
    LinearMap.toMatrix_eq_toMatrix',coordinates,Matrix.trace_diagonal]

def permute (a : Equiv.Perm (Fin n)) : Module.End ℂ (Columns n) where
  toFun x i := x (a i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def basisChange (a : Equiv.Perm (Fin n)) : (Module.End ℂ (Columns n))ˣ where
  val := permute a
  inv := permute a.symm
  val_inv := LinearMap.ext fun x ↦ funext fun i ↦ congrArg x (a.symm_apply_apply i)
  inv_val := LinearMap.ext fun x ↦ funext fun i ↦ congrArg x (a.apply_symm_apply i)

theorem acts.equivalent (h : acts r f) (k : acts t g)
    (e : ∀ w, (∑ i, f i w) = ∑ i, g i w) : Equivalent r t := by
  obtain ⟨a,ha⟩ := matchIndex g f (fun w ↦ (e w).symm)
  refine ⟨basisChange a, fun w ↦ LinearMap.ext fun x ↦ funext fun i ↦ ?_⟩
  change r.act w x (a i) = t.act w (permute a x) i
  rw [h,k,ha]
  rfl

def realOperator (f : Row n) (σ : Fin n → Fin n) : Module.End ℂ (Columns n) where
  toFun x i := root (f i (-1)) * x (σ i)
  map_add' _ _ := funext fun i ↦ mul_add _ _ _
  map_smul' _ _ := funext fun i ↦ mul_left_comm _ _ _

theorem bar_minus : barC (-1) = -1 := by
  apply Units.ext
  change starRingEnd ℂ (-1 : ℂ) = -1
  rw [map_neg,map_one]

theorem acts.real (h : acts r f) (e : ∀ w, (∑ i, f i (barC w)) = ∑ i, f i w) :
    AtReal r := by
  obtain ⟨σ,hσ,ha⟩ := conjugatePairs f e
  refine ⟨realOperator f σ,?_,?_⟩
  · refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    change root (f i (-1)) * (root (f (σ i) (-1)) * x (σ (σ i))) = r.act (-1) x i
    rw [ha,bar_minus,hσ i,← mul_assoc,root_square,h]
  · intro w
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    change root (f i (-1)) * r.act w x (σ i) = r.act (barC w) (realOperator f σ x) i
    rw [h,h,ha]
    exact mul_left_comm _ _ _

end CharacterData
end ArchAtPlace
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end
