import CoreBatch16128
import CoreBatch00582
import CoreBatch00599
import CoreBatch16122
import CoreBatch00587
import CoreBatch10805


-- ScalarWeilLaws
section



/-! # Characters of the complex Weil group on the cuspidal spectrum -/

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

open CharacterData

/-- For each archimedean component choose just its complex Weil characters,
with repetitions. A change in the enumeration has no effect on a scalar test. -/
structure Characters.{a} where
  component : ∀ {K : Type a} [Field K] [NumberField K] {n : ℕ} (X : IntegralSpace K n),
    OnUnitarySpectrum X.read → InfinitePlace K → Fin n → LocalType.Logarithm.Character

namespace Characters
variable (A : Characters.{u})

def system : System.{u} where
  localAt X h v := parameter (A.component X h v)

def row (X : IntegralSpace K n) (hx : OnUnitarySpectrum X.read) (v : InfinitePlace K) :
    Row n := fun i ↦ (A.component X hx v i).χ

def oriented (X : IntegralSpace K n) (hx : OnUnitarySpectrum X.read) (s : Emb K) :
    Row n := fun i ↦ (A.row X hx (site s) i).comp (orient s)

theorem atPlace (X : IntegralSpace K n) (hx : OnUnitarySpectrum X.read) (v : InfinitePlace K) :
    acts (A.system.localAt X hx v) (A.row X hx v) := parameter_acts _

theorem atEmbedding (X : IntegralSpace K n) (hx : OnUnitarySpectrum X.read) (s : Emb K) :
    acts (A.system.embeddings.parameters X.read hx s) (A.oriented X hx s) :=
  fun _ _ _ ↦ rfl

theorem atTwist (X : IntegralSpace K n) (hx : OnUnitarySpectrum X.read) (v : InfinitePlace K)
    (η : ℂˣ →* ℂ) (he : Continuous η) :
    acts (scalarTensor (A.system.localAt X hx v) η he) (fun i ↦ η * A.row X hx v i) := by
  intro w x i
  change η w * (A.row X hx v i w * x i) = η w * A.row X hx v i w * x i
  exact (mul_assoc _ _ _).symm

structure ScalarLaws : Prop where
  finiteness : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    1 < n → X.Smooth → X.UniformBounds → X.Infinitesimal → X.Vanishing →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) →
      CompactFamily.FixedTypes X
  real : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : IntegralSpace K n)
    (h : OnUnitarySpectrum X.read) (v : InfinitePlace K), v.IsReal → ∀ w,
      (∑ i, A.row X h v i (barC w)) = ∑ i, A.row X h v i w
  determinant : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : IntegralSpace K n)
    (ω : Idelic K →* ℂˣ) (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1)
    (v : InfinitePlace K) (w : ℂˣ), (ω (1,infiniteFactor (base v) w)).val =
      ∏ i, A.row X ⟨ω,h,hu⟩ v i w
  tensor : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X Y : IntegralSpace K n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read) (χ : ClassChar K),
    IsUnitary χ → X.read.twist χ = Y.read → ∀ (v : InfinitePlace K) (w : ℂˣ),
      twistAt χ (base v) w * (∑ i, A.row X hx v i w) = ∑ i, A.row Y hy v i w
  places : ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {n : ℕ} (X : IntegralSpace K n) (Y : IntegralSpace L n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b),
    X.read.transport f hf = Y.read → ∀ (v : InfinitePlace L) (w : ℂˣ),
      (∑ i, A.oriented X hx ((base v).comp f.toAlgHom) i w) = ∑ i, A.row Y hy v i w

variable {A}

theorem ScalarLaws.spectral (p : A.ScalarLaws) : A.system.SpectralLaws where
  finiteness := p.finiteness
  real X h v hv := (A.atPlace X h v).real (p.real X h v hv)
  determinant X ω h hu v w :=
    (p.determinant X ω h hu v w).trans ((A.atPlace X ⟨ω,h,hu⟩ v).det w).symm
  tensor X Y hx hy χ hu he v := by
    apply (A.atTwist X hx v (twistAt χ (base v)) (continuous_twistAt _ _)).equivalent
      (A.atPlace Y hy v)
    intro w
    simpa only [Finset.mul_sum,MonoidHom.mul_apply] using p.tensor X Y hx hy χ hu he v w
  places X Y hx hy f hf he v :=
    (A.atEmbedding X hx ((base v).comp f.toAlgHom)).equivalent (A.atPlace Y hy v)
      (p.places X Y hx hy f hf he v)

theorem scalar_of_spectral (p : A.system.SpectralLaws) : A.ScalarLaws where
  finiteness := p.finiteness
  real X h v hv w := by
    rw [← (A.atPlace X h v).trace,← (A.atPlace X h v).trace]
    exact (p.real X h v hv).trace w
  determinant X ω h hu v w :=
    (p.determinant X ω h hu v w).trans ((A.atPlace X ⟨ω,h,hu⟩ v).det w)
  tensor X Y hx hy χ hu he v w := by
    rw [← (A.atPlace X hx v).trace,← (A.atPlace Y hy v).trace]
    have h := ((p.tensor X Y hx hy χ hu he v).trace w).symm
    rwa [trace_scalarTensor] at h
  places X Y hx hy f hf he v w := by
    rw [← (A.atEmbedding X hx ((base v).comp f.toAlgHom)).trace,← (A.atPlace Y hy v).trace]
    exact ((p.places X Y hx hy f hf he v).trace w).symm

end Characters
end ArchAtPlace
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- IrreducibleCompactTypes
section



/-! # The finite multiplicity statement for a single irreducible compact type -/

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


open BUFM.PositiveBG.CompactMultiplicity
variable (X : ClassicalSpace K n)

def simpleMultiplicity : Prop :=
  onSimple (atAdele X) (fun j : J K n ↦ fun g ↦ g * inside j)
    (fun f ↦ Continuous fun j ↦ (f j).down)

theorem simpleMultiplicity.fixed (h : simpleMultiplicity X) : FixedTypes X := by
  intro E _ _ _ b hb z W hw
  apply onSimple.evaluations _ _ _ h (b:=b) hb z W
  intro x hx
  obtain ⟨T,he,ht⟩ := hw x hx
  exact ⟨T,ht,he⟩

theorem atAdele_separates (v : X.V) (hv : ∀ g, atAdele X g v = 0) : v = 0 := by
  apply Subtype.ext
  funext a b
  exact hv (a,b)

theorem finite_from_evaluation {k G W I A : Type u} [Field k] [Group G]
    [AddCommGroup W] [Module k W] [AddCommGroup A] [Module k A]
    (v : I → W →ₗ[k] k) (s : G → I → I) (b : G →* Module.End k A) (z : A)
    (hf : Function.Injective (evaluation v s b z))
    (h : FiniteDimensional k (LinearMap.range (evaluation v s b z))) :
    FiniteDimensional k (intertwiners v s b) := by
  let f := evaluation v s b z
  letI := h
  have he : Function.Injective f.rangeRestrict := by
    intro T U e
    exact hf (congrArg (fun x : LinearMap.range f ↦ x.val) e)
  exact FiniteDimensional.of_injective (V₂:=LinearMap.range f) f.rangeRestrict he

theorem FixedTypes.simple (h : FixedTypes X) : simpleMultiplicity X := by
  intro E _ _ _ _ b hb hs
  obtain ⟨z,hz⟩ := exists_ne (0 : E)
  let r := fun j : J K n ↦ fun g : Point K n ↦ g * inside j
  let f := evaluation (atAdele X) r b z
  have hf : Function.Injective f := simple.inj _ _ hs hz (atAdele_separates X)
  have hir : FiniteDimensional Coefficient.{u} (LinearMap.range f) := by
    apply h E b hb z (LinearMap.range f)
    rintro _ ⟨T,rfl⟩
    exact ⟨T.val,rfl,T.property⟩
  exact finite_from_evaluation (atAdele X) r b z hf hir

end CompactFamily
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- IsotypicCusps
section




/-! # Single irreducible compact types and the scalar laws at infinity -/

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
namespace CompactFamily
open BUFM.PositiveBG.CompactMultiplicity
variable (X : ClassicalSpace K n)

def isotypic : Prop :=
  onVectors (atAdele X) (fun j : J K n ↦ fun g ↦ g * inside j)
    (fun f ↦ Continuous fun j ↦ (f j).down)

theorem isotypic.multiplicity (h : isotypic X) : simpleMultiplicity X :=
  onVectors.multiplicity _ _ _ h (atAdele_separates X)

theorem simpleMultiplicity.isotypic (h : simpleMultiplicity X) : isotypic X :=
  onSimple.vectors _ _ _ h

end CompactFamily
namespace ArchAtPlace
local notation "barC" => LocalType.Logarithm.bar

open CharacterData

namespace Characters
variable (A : Characters.{u})

structure SimpleLaws : Prop where
  finiteness : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    1 < n → X.Smooth → X.UniformBounds → X.Infinitesimal → X.Vanishing →
    ∀ ω : Idelic K →* ℂˣ, Central X.V ω → (∀ z, ‖(ω z).val‖ = 1) →
      CompactFamily.isotypic X
  real : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : IntegralSpace K n)
    (h : OnUnitarySpectrum X.read) (v : InfinitePlace K), v.IsReal → ∀ w,
      (∑ i, A.row X h v i (barC w)) = ∑ i, A.row X h v i w
  determinant : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : IntegralSpace K n)
    (ω : Idelic K →* ℂˣ) (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1)
    (v : InfinitePlace K) (w : ℂˣ), (ω (1,infiniteFactor (base v) w)).val =
      ∏ i, A.row X ⟨ω,h,hu⟩ v i w
  tensor : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X Y : IntegralSpace K n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read) (χ : ClassChar K),
    IsUnitary χ → X.read.twist χ = Y.read → ∀ (v : InfinitePlace K) (w : ℂˣ),
      twistAt χ (base v) w * (∑ i, A.row X hx v i w) = ∑ i, A.row Y hy v i w
  places : ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {n : ℕ} (X : IntegralSpace K n) (Y : IntegralSpace L n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b),
    X.read.transport f hf = Y.read → ∀ (v : InfinitePlace L) (w : ℂˣ),
      (∑ i, A.oriented X hx ((base v).comp f.toAlgHom) i w) = ∑ i, A.row Y hy v i w

variable {A}

theorem SimpleLaws.scalar (p : A.SimpleLaws) : A.ScalarLaws where
  finiteness X hd h₁ h₂ h₃ h₄ ω hc hu :=
    CompactFamily.simpleMultiplicity.fixed X (CompactFamily.isotypic.multiplicity X
      (p.finiteness X hd h₁ h₂ h₃ h₄ ω hc hu))
  real := p.real
  determinant := p.determinant
  tensor := p.tensor
  places := p.places

theorem simple_of_scalar (p : A.ScalarLaws) : A.SimpleLaws where
  finiteness X hd h₁ h₂ h₃ h₄ ω hc hu :=
    CompactFamily.simpleMultiplicity.isotypic X (CompactFamily.FixedTypes.simple X
      (p.finiteness X hd h₁ h₂ h₃ h₄ ω hc hu))
  real := p.real
  determinant := p.determinant
  tensor := p.tensor
  places := p.places

end Characters
end ArchAtPlace
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- IntegralCyclic
section




/-! # The three global inputs on spaces with their actual constant terms -/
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
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

variable {Z : UnitaryParameters.{u}}


def integralRestriction (Z : UnitaryParameters.{u}) : Prop :=
  ∀ {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [IsGalois F L] [IsCyclic (L ≃ₐ[F] L)] {n : ℕ} (X : IntegralSpace F n)
    (hX : OnUnitarySpectrum X.read), (finrank F L).Prime → noNormTwist L X.read →
    ∃ (Y : IntegralSpace L n) (hY : OnUnitarySpectrum Y.read),
      (∀ᶠ w in cofinite, restrictionAt (functions X.read) (functions Y.read) w) ∧
      ∀ (s : Emb L) (z : ℂˣ), (Z.parameters X.read hX (s.comp (IsScalarTower.toAlgHom ℚ F L))).trace z =
        (Z.parameters Y.read hY s).trace z



theorem integralRestriction.usual (h : integralRestriction Z) : restriction Z := by
  intro F L _ _ _ _ _ _ _ n X hX hp ht
  obtain ⟨Y,hY,e⟩ := h (L:=L) ((ordinarySpaces F n) X) hX hp ht
  exact ⟨Y.read,hY,e⟩

def integralDescent (Z : UnitaryParameters.{u}) : Prop :=
  ∀ {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D] [Algebra F D]
    [IsGalois F D] [IsCyclic (D ≃ₐ[F] D)] {n : ℕ} (X : IntegralSpace D n)
    (hX : OnUnitarySpectrum X.read), (finrank F D).Prime → distinctConjugates F X.read →
    ∃ (Y : IntegralSpace F (finrank F D * n)) (hY : OnUnitarySpectrum Y.read),
      (∀ (s : Emb F) (z : ℂˣ), (Z.parameters Y.read hY s).trace z =
        ∑ t : Emb D, if t.comp (IsScalarTower.toAlgHom ℚ F D) = s
          then (Z.parameters X.read hX t).trace z else 0) ∧
      (∀ᶠ w : Place D in cofinite, sumAtOrbits (functions X.read) (functions Y.read) w) ∧
      splitProduct X.read Y.read



theorem integralDescent.usual (h : integralDescent Z) : descent Z := by
  intro F D _ _ _ _ _ _ _ n X hX hp ht
  obtain ⟨Y,hY,e⟩ := h (F:=F) ((ordinarySpaces D n) X) hX hp ht
  exact ⟨Y.read,hY,e⟩

def integralSeparated.{a} : Prop :=
  ∀ {K I : Type a} [Field K] [NumberField K] [Fintype I]
    (d : I → ℕ) (π : ∀ i, IntegralSpace K (d i)),
    Function.Injective (fun i ↦ (⟨d i,π i⟩ : Σ n, IntegralSpace K n)) →
    ∀ S : Set (Place K), S.Finite →
    ∀ a : ∀ i, Place K → Ix.{a} (d i) → ℂ,
    (∀ i v, v ∉ S → (functions (π i).read).hecke v (a i v)) →
    ∀ c : I → ℂ, (∀ v ∉ S, ∀ m : ℕ, 0 < m →
      ∑ i, c i * ∑ j, a i v j ^ m = 0) →
      ∀ i, c i = 0




theorem integralSeparated.usual (h : integralSeparated.{u}) : separated.{u} := by
  intro F I _ _ _ d π hi
  have hs : Function.Injective
      (fun i ↦ (⟨d i,π i |>.ordinary⟩ : Σ n, IntegralSpace F n)) := by
    intro i j e
    apply hi
    exact congrArg (fun z : Σ n, IntegralSpace F n ↦
      (⟨z.1,z.2.read⟩ : Σ n, ClassicalSpace F n)) e
  exact h d (fun i ↦ (π i).ordinary) hs

end CyclicForms


end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- CuspMultiplicityHom
section



/-! # Multiplicity in the actual space of cusp forms -/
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
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

variable {Z : UnitaryParameters.{u}}


variable (X Y : IntegralSpace K n)

/-- Maps into the space of cusp forms with its finite translations, maximal
compact rotations and derived action.  The constant term is a Haar integral. -/
structure CuspMap (T : X.V →ₗ[Coefficient.{u}] Form K n) : Prop where
  left : ∀ x, Left (T x)
  regular : ∀ x, RegularVector (T x)
  cusp : ∀ x, StandardRadical.Vanishing (left x) (regular x).1.continuous
  finite : ∀ g x, T (X.minimal.space.action g x) = translate g (T x)
  compact : ∀ k x, T (X.minimal.rotate k x) = shift k.val (T x)
  derived : ∀ r x, Derivative r (T x) (T (X.minimal.direction r x))

def cuspHom :=
  Submodule.span Coefficient.{u} {T : X.V →ₗ[Coefficient.{u}] Form K n | CuspMap X T}

def multiplicityOne.{a} : Prop :=
  ∀ {K : Type a} [Field K] [NumberField K] {n : ℕ} (X : IntegralSpace K n),
    Admissibility X.minimal → Module.rank Coefficient.{a} (cuspHom X) ≤ 1

structure Commutes (e : X.V ≃ₗ[Coefficient.{u}] Y.V) : Prop where
  finite : ∀ g x, e (X.minimal.space.action g x) = Y.minimal.space.action g (e x)
  compact : ∀ k x, e (X.minimal.rotate k x) = Y.minimal.rotate k (e x)
  derived : ∀ r x, e (X.minimal.direction r x) = Y.minimal.direction r (e x)

theorem identity_map : X.V.subtype ∈ cuspHom X := by
  refine Submodule.subset_span (show CuspMap X X.V.subtype from ?_)
  exact ⟨fun x ↦ X.left _ x.prop,fun x ↦ X.regular _ x.prop,fun x ↦ X.vanishing _ x.prop,
    fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun r x ↦ (X.minimal.derive r x).choose_spec⟩

variable {X Y} {e : X.V ≃ₗ[Coefficient.{u}] Y.V}

theorem Commutes.inHom (h : Commutes X Y e) :
    Y.V.subtype.comp e.toLinearMap ∈ cuspHom X := by
  refine Submodule.subset_span (show CuspMap X (Y.V.subtype.comp e.toLinearMap) from ?_)
  refine ⟨fun x ↦ Y.left _ (e x).prop,fun x ↦ Y.regular _ (e x).prop,
    fun x ↦ Y.vanishing _ (e x).prop,?_,?_,?_⟩
  · exact fun g x ↦ congrArg Subtype.val (h.finite g x)
  · exact fun k x ↦ congrArg Subtype.val (h.compact k x)
  intro r x
  change Derivative r (e x).val (e (X.minimal.direction r x)).val
  rw [h.derived]
  exact (Y.minimal.derive r (e x)).choose_spec

theorem subtype_ne_zero (X : IntegralSpace K n) : X.V.subtype ≠ 0 := by
  intro he
  apply X.minimal.nonzero
  rw [← Submodule.range_subtype X.V,he,LinearMap.range_zero]

theorem Commutes.equal (h : Commutes X Y e) (m : multiplicityOne.{u})
    (a : Admissibility X.minimal) : X = Y := by
  have hn : Y.V.subtype.comp e.toLinearMap ≠ 0 := by
    intro he
    apply subtype_ne_zero Y
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact DFunLike.congr_fun he x
  have hv := BUFM.CuspMultiplicity.same_range (m X a) (identity_map X) h.inHom
    (subtype_ne_zero X) hn
  rw [Submodule.range_subtype, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    Submodule.range_subtype] at hv
  cases X
  cases Y
  congr

end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- CuspClassIndependence
section


/-! # Independence for pairwise inequivalent cusp forms -/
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
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

variable {Z : UnitaryParameters.{u}}


def Isomorphic (s t : Σ n, IntegralSpace K n) : Prop :=
  ∃ (n : ℕ) (X Y : IntegralSpace K n), s = ⟨n,X⟩ ∧ t = ⟨n,Y⟩ ∧
    ∃ e : X.V ≃ₗ[Coefficient.{u}] Y.V, Commutes X Y e

theorem integralAdmissible (U : Z.Laws) (X : IntegralSpace K n) : Admissibility X.minimal :=
  U.promote.admissible X.read X.read.integrals

theorem Isomorphic.eq {s t : Σ n, IntegralSpace K n} (h : Isomorphic s t)
    (U : Z.Laws) (m : multiplicityOne.{u}) : s = t := by
  obtain ⟨n,X,Y,rfl,rfl,e,he⟩ := h
  exact congrArg (fun W ↦ (⟨n,W⟩ : Σ n, IntegralSpace K n)) (he.equal m (integralAdmissible U X))

def classIndependence.{a} : Prop :=
  ∀ {K I : Type a} [Field K] [NumberField K] [Fintype I]
    (d : I → ℕ) (π : ∀ i, IntegralSpace K (d i)),
    (∀ i, Admissibility (π i).minimal) →
    Pairwise (fun i j ↦ ¬ Isomorphic (K:=K) ⟨d i,π i⟩ ⟨d j,π j⟩) →
    ∀ S : Set (Place K), S.Finite →
    ∀ a : ∀ i, Place K → Ix.{a} (d i) → ℂ,
    (∀ i v, v ∉ S → (functions (π i).read).hecke v (a i v)) →
    ∀ c : I → ℂ, (∀ v ∉ S, ∀ m : ℕ, 0 < m →
      ∑ i, c i * ∑ j, a i v j ^ m = 0) →
      ∀ i, c i = 0



structure GlobalIndependence.{a} : Prop where
  multiplicity : multiplicityOne.{a}
  independence : classIndependence.{a}

theorem GlobalIndependence.integral (m : GlobalIndependence.{u}) (U : Z.Laws) :
    integralSeparated.{u} := by
  intro K I _ _ _ d π hi
  apply m.independence d π (fun i ↦ integralAdmissible U (π i))
  intro i j hne h
  exact hne (hi (h.eq U m.multiplicity))

end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- SelectedNormTwist
section


/-! # A nontrivial character of the actual norm quotient -/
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
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

variable {Z : UnitaryParameters.{u}}


open PlaceRing.DirectArtin LocalWD.Infinity.Global

def finiteSymbol (P : LocalSymbols.{u}) (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L] [Algebra K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)],
    ∃ r, Artin P (FieldView.choose K L) r ∧ ∀ a, r (project K a) = 1 ↔ PrincipalNorm L a

variable [Algebra K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] {P : LocalSymbols.{u}}

omit [IsCyclic (L ≃ₐ[K] L)] in
theorem nonidentity (hp : (finrank K L).Prime) : ∃ s : L ≃ₐ[K] L, s ≠ 1 := by
  haveI : Nontrivial (L ≃ₐ[K] L) := Fintype.one_lt_card_iff_nontrivial.mp
    ((IsGalois.card_aut_eq_finrank K L).symm ▸ hp.one_lt)
  exact exists_ne 1

omit [Algebra K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] in
theorem splitClass (χ : classes K →* ℂˣ) (hc : Continuous χ) :
    ∃ D : ClassChar K, ∀ x, D.full x = χ (project K x) := by
  let ψ := χ.comp (project K)
  have hψ : Continuous ψ := hc.comp (project_cont K)
  let D : ClassChar K :=
    { fin := ψ.comp (MonoidHom.inl _ _)
      inf := ψ.comp (MonoidHom.inr _ _)
      cont := hψ.comp (continuous_id.prodMk continuous_const)
      arch := hψ.comp (continuous_const.prodMk continuous_id)
      principal := fun z ↦ by
        change ψ (SinglePlace.Induction.diagonal K z,1) * ψ (1,diagonalPart z) = 1
        rw [← map_mul,Prod.mk_mul_mk,mul_one,one_mul]
        exact (congrArg χ (project_principal z)).trans (map_one χ) }
  refine ⟨D,?_⟩
  rintro ⟨x,y⟩
  change ψ (x,1) * ψ (1,y) = ψ (x,y)
  rw [←map_mul,Prod.mk_mul_mk,mul_one,one_mul]

theorem selectTwist (hp : (finrank K L).Prime) (B : finiteSymbol P K) :
    ∃ D : ClassChar K, D.full ≠ 1 ∧ ∀ a, D.full a = 1 ↔ PrincipalNorm L a := by
  obtain ⟨r,hr,hk⟩ := B L
  obtain ⟨χ,hi⟩ := Step.faithful (L ≃ₐ[K] L)
  obtain ⟨D,hD⟩ := splitClass (χ.comp r) (hr.smooth.comp χ).continuous
  refine ⟨D,?_,fun a ↦ ?_⟩
  · intro ht
    obtain ⟨s,hs⟩ := nonidentity hp
    obtain ⟨x,hx⟩ := hr.onto s
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (LocalWD.Infinity.principal K).range x
    apply hs
    apply hi
    rw [← hx,map_one]
    exact (hD a).symm.trans (DFunLike.congr_fun ht a)
  rw [hD,MonoidHom.comp_apply,← hk]
  exact ⟨fun h ↦ hi (h.trans (map_one χ).symm),fun h ↦ (congrArg χ h).trans (map_one χ)⟩

end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- CyclicClassTests
section


/-! # The prime cyclic hypotheses on isomorphism classes -/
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
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

variable {Z : UnitaryParameters.{u}}


open PlaceRing.DirectArtin LocalWD.Infinity.Global

variable [Algebra K L] [IsGalois K L] {P : LocalSymbols.{u}}

def movesByCharacter (L : Type u) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (X : IntegralSpace K n) : Prop :=
  ∃ D : ClassChar K, D.full ≠ 1 ∧ (∀ a, D.full a = 1 ↔ PrincipalNorm L a) ∧
    ¬ Isomorphic (K:=K) ⟨n,ClassicalSpace.ordinary (X.read.twist D)⟩ ⟨n,X⟩

def movesByConjugation (K : Type u) [Field K] [NumberField K] [Algebra K L]
    (X : IntegralSpace L n) : Prop :=
  ∃ s : L ≃ₐ[K] L, s ≠ 1 ∧ ¬ Isomorphic (K:=L)
    ⟨n,(conjugate X.read (s.restrictScalars ℚ)).ordinary⟩ ⟨n,X⟩

theorem sameSpace {X Y : ClassicalSpace K n} (U : Z.Laws) (m : multiplicityOne.{u})
    (h : Isomorphic (K:=K) ⟨n,X.ordinary⟩ ⟨n,Y.ordinary⟩) : X = Y := by
  have he : X.ordinary = Y.ordinary := eq_of_heq (Sigma.mk.inj (h.eq U m)).2
  exact congrArg IntegralSpace.read he

theorem moves_twist [IsCyclic (L ≃ₐ[K] L)] (U : Z.Laws) (m : multiplicityOne.{u})
    (B : finiteSymbol P K) (hp : (finrank K L).Prime)
    {X : IntegralSpace K n} (h : noNormTwist L X.read) : movesByCharacter L X := by
  obtain ⟨D,ht,hk⟩ := selectTwist hp B
  refine ⟨D,ht,hk,fun he ↦ ht (h D (fun a b hab ↦ (hk a).mpr ?_)
    (sameSpace (X:=X.read.twist D) (Y:=X.read) U m he))⟩
  exact ⟨1,b,by rw [map_one,div_one]; exact hab⟩

theorem moves_conjugate (U : Z.Laws) (m : multiplicityOne.{u})
    (hp : (finrank K L).Prime) {X : IntegralSpace L n}
    (h : distinctConjugates K X.read) : movesByConjugation K X := by
  obtain ⟨s,hs⟩ := nonidentity hp
  exact ⟨s,hs,fun he ↦ hs (h s (sameSpace (X:=conjugate X.read (s.restrictScalars ℚ))
    (Y:=X.read) U m he))⟩

end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- CyclicClassLifting
section


/-! # Prime cyclic comparison on classes -/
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
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

variable {Z : UnitaryParameters.{u}}


open PlaceRing.DirectArtin LocalWD.Infinity.Global
variable {P : LocalSymbols.{u}}
def classRestriction (Z : UnitaryParameters.{u}) : Prop :=
  ∀ {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [IsGalois F L] [IsCyclic (L ≃ₐ[F] L)] {n : ℕ} (X : IntegralSpace F n)
    (hX : OnUnitarySpectrum X.read), (finrank F L).Prime → movesByCharacter L X →
    ∃ (Y : IntegralSpace L n) (hY : OnUnitarySpectrum Y.read),
      (∀ᶠ w in cofinite, restrictionAt (functions X.read) (functions Y.read) w) ∧
      ∀ (s : Emb L) (z : ℂˣ), (Z.parameters X.read hX (s.comp (IsScalarTower.toAlgHom ℚ F L))).trace z =
        (Z.parameters Y.read hY s).trace z

def classDescent (Z : UnitaryParameters.{u}) : Prop :=
  ∀ {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D] [Algebra F D]
    [IsGalois F D] [IsCyclic (D ≃ₐ[F] D)] {n : ℕ} (X : IntegralSpace D n)
    (hX : OnUnitarySpectrum X.read), (finrank F D).Prime → movesByConjugation F X →
    ∃ (Y : IntegralSpace F (finrank F D * n)) (hY : OnUnitarySpectrum Y.read),
      (∀ (s : Emb F) (z : ℂˣ), (Z.parameters Y.read hY s).trace z =
        ∑ t : Emb D, if t.comp (IsScalarTower.toAlgHom ℚ F D) = s
          then (Z.parameters X.read hX t).trace z else 0) ∧
      (∀ᶠ w : Place D in cofinite, sumAtOrbits (functions X.read) (functions Y.read) w) ∧
      splitProduct X.read Y.read

theorem classRestriction.integral (h : classRestriction Z)
    (U : Z.Laws) (m : multiplicityOne.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K], finiteSymbol P K) :
    integralRestriction Z := by
  intro F L _ _ _ _ _ _ _ n X hX hp hn
  exact h (L:=L) X hX hp (moves_twist U m (B F) hp hn)

theorem classDescent.integral (h : classDescent Z)
    (U : Z.Laws) (m : multiplicityOne.{u}) : integralDescent Z := by
  intro F L _ _ _ _ _ _ _ n X hX hp hn
  exact h (F:=F) X hX hp (moves_conjugate U m hp hn)

end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- ArchimedeanOrbit
section





/-! # Local comparison on the complex Weil group at one orientation -/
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

variable {A : System.{u}} [Algebra K L]

theorem mate_below (s : Emb L) :
    mate (s.comp (IsScalarTower.toAlgHom ℚ K L)) =
      (mate s).comp (IsScalarTower.toAlgHom ℚ K L) := AlgHom.ext fun _ ↦ rfl

def localRestriction (A : System.{u}) (X : IntegralSpace K n) (Y : IntegralSpace L n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read) : Prop :=
  ∀ v : InfinitePlace L, Equivalent
    (A.embeddings.parameters X.read hx ((base v).comp (IsScalarTower.toAlgHom ℚ K L)))
    (A.localAt Y hy v)

theorem localRestriction.all {X : IntegralSpace K n} {Y : IntegralSpace L n}
    {hx : OnUnitarySpectrum X.read} {hy : OnUnitarySpectrum Y.read}
    (h : localRestriction A X Y hx hy) (U : A.Laws) (s : Emb L) (w : ℂˣ) :
    (A.embeddings.parameters X.read hx (s.comp (IsScalarTower.toAlgHom ℚ K L))).trace w =
      (A.embeddings.parameters Y.read hy s).trace w := by
  have H (v : InfinitePlace L) (z : ℂˣ) :
      (A.embeddings.parameters X.read hx ((base v).comp (IsScalarTower.toAlgHom ℚ K L))).trace z =
      (A.embeddings.parameters Y.read hy (base v)).trace z :=
    ((A.at_base Y hy v z).trans ((h v).trace z)).symm
  rcases two s with hs|hs
  · simpa only [hs] using H (site s) w
  have e := H (site s) (barC w)
  rw [hs, ← mate_below,U.conjugate,U.conjugate,Infinity.twice,Infinity.twice] at e
  exact e

variable [IsGalois K L] {m : ℕ}

/-- At each upper place, the lifted lower parameter is isomorphic to
the direct sum of the conjugates. One change of basis works for every w. -/
def localOrbit (A : System.{u}) (X : IntegralSpace L n) (Y : IntegralSpace K m)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read) : Prop :=
  ∀ v : InfinitePlace L,
    ∃ e : Columns m ≃ₗ[ℂ] ((L ≃ₐ[K] L) → Columns n),
      ∀ (w : ℂˣ) (x : Columns m) (a : L ≃ₐ[K] L),
        e ((A.embeddings.parameters Y.read hy
          ((base v).comp (IsScalarTower.toAlgHom ℚ K L))).act w x) a =
        (A.embeddings.parameters X.read hx
          ((base v).comp (a.restrictScalars ℚ).toAlgHom)).act w (e x a)

variable {X : IntegralSpace L n} {Y : IntegralSpace K m}
    {hx : OnUnitarySpectrum X.read} {hy : OnUnitarySpectrum Y.read}

theorem localOrbit.at_base (h : localOrbit A X Y hx hy) (v : InfinitePlace L) (w : ℂˣ) :
    (A.embeddings.parameters Y.read hy ((base v).comp (IsScalarTower.toAlgHom ℚ K L))).trace w =
      ∑ a : L ≃ₐ[K] L, (A.embeddings.parameters X.read hx
        ((base v).comp (a.restrictScalars ℚ).toAlgHom)).trace w := by
  obtain ⟨e,he⟩ := h v
  exact BUFM.ArchOrbit.orbit e _ (fun a ↦ (A.embeddings.parameters X.read hx
    ((base v).comp (a.restrictScalars ℚ).toAlgHom)).act w) (he w)

theorem localOrbit.all (h : localOrbit A X Y hx hy) (U : A.Laws) (s : Emb L) (w : ℂˣ) :
    (A.embeddings.parameters Y.read hy (s.comp (IsScalarTower.toAlgHom ℚ K L))).trace w =
      ∑ a : L ≃ₐ[K] L, (A.embeddings.parameters X.read hx
        (s.comp (a.restrictScalars ℚ).toAlgHom)).trace w := by
  rcases two s with hs|hs
  · simpa only [hs] using h.at_base (site s) w
  have e := h.at_base (site s) (barC w)
  simp only [hs, ← mate_below, ← mate_comp, U.conjugate, Infinity.twice] at e
  exact e

theorem localOrbit.below (h : localOrbit A X Y hx hy) (U : A.Laws) (s : Emb K) (w : ℂˣ) :
    (A.embeddings.parameters Y.read hy s).trace w =
      ∑ t : Emb L, if t.comp (IsScalarTower.toAlgHom ℚ K L) = s
        then (A.embeddings.parameters X.read hx t).trace w else 0 := by
  obtain ⟨t,ht⟩ := CuspOrbit.extension_of_embedding (D:=L) s
  have hs : t.comp (IsScalarTower.toAlgHom ℚ K L) = s := AlgHom.ext ht
  rw [← hs,h.all U t]
  exact CuspOrbit.extensions_at_one _ t rfl (fun z ↦ (A.embeddings.parameters X.read hx z).trace w)

end ArchAtPlace
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- CyclicWeilParameters
section


/-! # Two cyclic lifting statements at archimedean places -/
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
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
variable {Z : ArchAtPlace.System.{u}}


open PlaceRing.DirectArtin LocalWD.Infinity.Global
variable {P : LocalSymbols.{u}}
def archRestriction (Z : ArchAtPlace.System.{u}) : Prop :=
  ∀ {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [IsGalois F L] [IsCyclic (L ≃ₐ[F] L)] {n : ℕ} (X : IntegralSpace F n)
    (hX : OnUnitarySpectrum X.read), (finrank F L).Prime → movesByCharacter L X →
    ∃ (Y : IntegralSpace L n) (hY : OnUnitarySpectrum Y.read),
      (∀ᶠ w in cofinite, restrictionAt (functions X.read) (functions Y.read) w) ∧
      localRestriction Z X Y hX hY

def archDescent (Z : ArchAtPlace.System.{u}) : Prop :=
  ∀ {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D] [Algebra F D]
    [IsGalois F D] [IsCyclic (D ≃ₐ[F] D)] {n : ℕ} (X : IntegralSpace D n)
    (hX : OnUnitarySpectrum X.read), (finrank F D).Prime → movesByConjugation F X →
    ∃ (Y : IntegralSpace F (finrank F D * n)) (hY : OnUnitarySpectrum Y.read),
      localOrbit Z X Y hX hY ∧
      (∀ᶠ w : Place D in cofinite, sumAtOrbits (functions X.read) (functions Y.read) w) ∧
      splitProduct X.read Y.read

theorem archRestriction.classes (h : archRestriction Z) (U : Z.Laws) :
    classRestriction Z.embeddings := by
  intro F L _ _ _ _ _ _ _ n X hX hp ht
  obtain ⟨Y,hY,w,hi⟩ := h (L:=L) X hX hp ht
  exact ⟨Y,hY,w,hi.all U⟩

theorem archDescent.classes (h : archDescent Z) (U : Z.Laws) :
    classDescent Z.embeddings := by
  intro F L _ _ _ _ _ _ _ n X hX hp ht
  obtain ⟨Y,hY,hi,w,b⟩ := h (F:=F) X hX hp ht
  exact ⟨Y,hY,hi.below U,w,b⟩

end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- CyclicSphericalMatrices
section




/-! # Spherical conjugacy classes on cusp spaces -/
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
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

variable {Z : UnitaryParameters.{u}}


open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary

abbrev ParameterMatrix.{a} (n : ℕ) := GL (Ix.{a} n) ℂ

def spherical (X : ClassicalSpace K n) (v : Place K) (M : ParameterMatrix.{u} n) : Prop :=
  OperatorTest.values complexLift.{u}.toRingHom (panel v)
    (ComplexRoots.root complexLift.{u}.toRingHom v) ((functions X).localAt v) M.val

variable {X : ClassicalSpace K n} {v : Place K} {M : ParameterMatrix.{u} n}

theorem spherical.roots (h : spherical X v M) {a : Ix.{u} n → ℂ}
    (ha : M.val.charpoly = (diagonal a).charpoly) : (functions X).hecke v a :=
  OperatorTest.to_diagonal complexLift.{u}.toRingHom ha h

theorem spherical.list (h : spherical X v M) :
    ∃ a : Ix.{u} n → ℂ, (functions X).hecke v a ∧ M.val.charpoly = (diagonal a).charpoly := by
  obtain ⟨a,ha⟩ := Patch.eigen_list M.val
  exact ⟨a,h.roots ha,ha⟩

theorem heckeMatrix {a : Ix.{u} n → ℂ} (h : (functions X).hecke v a) :
    ∃ M : ParameterMatrix.{u} n, spherical X v M ∧ ∀ j : ℕ,
      (M.val ^ j).trace = ∑ i, a i ^ j := by
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,X.positive⟩⟩⟩
  have hd := OperatorTest.determinant complexLift.{u}.toRingHom (a:=a) h
  let D := GeneralLinearGroup.mkOfDetNeZero (diagonal a) hd
  refine ⟨D,?_,fun j ↦ ?_⟩
  · exact OperatorTest.of_diagonal complexLift.{u}.toRingHom (M:=diagonal a) (a:=a) rfl h
  change ((diagonal a) ^ j).trace = _
  rw [diagonal_pow,trace_diagonal]
  rfl

variable [Algebra K L] {m : ℕ}

def powerAt (X : ClassicalSpace K n) (Y : ClassicalSpace L n) (w : Place L) : Prop :=
  ∃ A B, spherical X (Reduction.below K w) A ∧ spherical Y w B ∧
    B.val.charpoly = (A.val ^ residuePower K w).charpoly

def productPolynomial (X : ClassicalSpace L n) (Y : ClassicalSpace K m) (w : Place L) : Prop :=
  ∃ (A : ParameterMatrix.{u} m) (B : (L ≃ₐ[K] L) → ParameterMatrix.{u} n),
    spherical Y (Reduction.below K w) A ∧
    (∀ g, spherical X (Conjugation.moved g.symm.toRingEquiv w) (B g)) ∧
    (A.val ^ residuePower K w).charpoly = ∏ g, (B g).val.charpoly

theorem powerAt.test {Y : ClassicalSpace L n} {w : Place L} (h : powerAt X Y w) :
    restrictionAt (functions X) (functions Y) w := by
  obtain ⟨A,B,hA,hB,e⟩ := h
  obtain ⟨a,ha,hp⟩ := hA.list
  exact ⟨a,ha,hB.roots (e.trans (BUFM.SatakeOrbit.powered hp _))⟩

theorem productPolynomial.test {X : ClassicalSpace L n} {Y : ClassicalSpace K m}
    {w : Place L} (h : productPolynomial X Y w) :
    sumAtOrbits (functions X) (functions Y) w := by
  obtain ⟨A,B,hA,hB,e⟩ := h
  obtain ⟨a,ha,hp⟩ := hA.list
  choose b hb hq using fun g ↦ (hB g).list
  exact ⟨a,b,ha,hb,BUFM.SatakeOrbit.orbit_match hp hq e⟩

end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- CyclicMatrixTests
section


/-! # Cyclic lifting and independence from polynomial classes -/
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
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
variable {Z : ArchAtPlace.System.{u}}


open PlaceRing.DirectArtin LocalWD.Infinity.Global
variable {P : LocalSymbols.{u}}
def matrixRestriction (Z : ArchAtPlace.System.{u}) : Prop :=
  ∀ {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [IsGalois F L] [IsCyclic (L ≃ₐ[F] L)] {n : ℕ} (X : IntegralSpace F n)
    (hX : OnUnitarySpectrum X.read), (finrank F L).Prime → movesByCharacter L X →
    ∃ (Y : IntegralSpace L n) (hY : OnUnitarySpectrum Y.read),
      (∀ᶠ w in cofinite, powerAt X.read Y.read w) ∧
      localRestriction Z X Y hX hY

def matrixDescent (Z : ArchAtPlace.System.{u}) : Prop :=
  ∀ {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D] [Algebra F D]
    [IsGalois F D] [IsCyclic (D ≃ₐ[F] D)] {n : ℕ} (X : IntegralSpace D n)
    (hX : OnUnitarySpectrum X.read), (finrank F D).Prime → movesByConjugation F X →
    ∃ (Y : IntegralSpace F (finrank F D * n)) (hY : OnUnitarySpectrum Y.read),
      localOrbit Z X Y hX hY ∧
      (∀ᶠ w : Place D in cofinite, productPolynomial X.read Y.read w) ∧
      splitProduct X.read Y.read

theorem matrixRestriction.arch (h : matrixRestriction Z) : archRestriction Z := by
  intro F L _ _ _ _ _ _ _ n X hX hp ht
  obtain ⟨Y,hY,w,hi⟩ := h (L:=L) X hX hp ht
  exact ⟨Y,hY,w.mono fun _ e ↦ e.test,hi⟩

theorem matrixDescent.arch (h : matrixDescent Z) : archDescent Z := by
  intro F L _ _ _ _ _ _ _ n X hX hp ht
  obtain ⟨Y,hY,hi,w,b⟩ := h (F:=F) X hX hp ht
  exact ⟨Y,hY,hi,w.mono (fun _ e ↦ e.test),b⟩

def matrixIndependence.{a} : Prop :=
  ∀ {K I : Type a} [Field K] [NumberField K] [Fintype I]
    (d : I → ℕ) (π : ∀ i, IntegralSpace K (d i)),
    (∀ i, Admissibility (π i).minimal) →
    Pairwise (fun i j ↦ ¬ Isomorphic (K:=K) ⟨d i,π i⟩ ⟨d j,π j⟩) →
    ∀ S : Set (Place K), S.Finite →
    ∀ A : ∀ i, (Sᶜ : Set (Place K)) → ParameterMatrix.{a} (d i),
    (∀ i v, spherical (π i).read v.val (A i v)) →
    ∀ c : I → ℂ, (∀ (v : (Sᶜ : Set (Place K))) (m : ℕ), 0 < m →
      ∑ i, c i * ((A i v).val ^ m).trace = 0) →
      ∀ i, c i = 0

theorem matrixIndependence.classes (h : matrixIndependence.{u}) : classIndependence.{u} := by
  intro K I _ _ _ d π ha hi S hs a he c hc
  choose A hA htr using fun (i : I) (v : (Sᶜ : Set (Place K))) ↦
    heckeMatrix (X:=(π i).read) (he i v.val v.prop)
  refine h d π ha hi S hs A hA c (fun v m hm ↦ ?_)
  simp only [htr]
  exact hc v.val v.prop m hm

structure MatrixIndependence.{a} : Prop where
  multiplicity : multiplicityOne.{a}
  independence : matrixIndependence.{a}

theorem MatrixIndependence.global (m : MatrixIndependence.{u}) : GlobalIndependence.{u} :=
  ⟨m.multiplicity,matrixIndependence.classes m.independence⟩

end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end
