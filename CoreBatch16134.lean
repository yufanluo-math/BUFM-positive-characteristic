import CoreBatch16129
import CoreBatch16131
import CoreBatch00598


-- ProperCuspTypes
section



/-! # The classical finiteness theorem with all proper parabolics -/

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

namespace ClassicalSpace
variable (X : ClassicalSpace K n)

def properTerms : Prop := ∀ x : X.V, FlagRadical.allTerms x.val

theorem proper_iff : X.properTerms ↔ X.Vanishing := by
  unfold properTerms Vanishing
  exact forall_congr' fun x ↦ FlagRadical.equivalent
    (X.discrete.left _ x.property) (X.vector x).1.continuous

end ClassicalSpace

namespace ArchAtPlace
local notation "barC" => LocalType.Logarithm.bar

open CharacterData

namespace Characters
variable (A : Characters.{u})

structure ProperLaws : Prop where
  finiteness : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    1 < n → X.Smooth → X.UniformBounds → X.Infinitesimal → X.properTerms →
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

theorem ProperLaws.simple (p : A.ProperLaws) : A.SimpleLaws where
  finiteness X hd h₁ h₂ h₃ h₄ ω hc hu :=
    p.finiteness X hd h₁ h₂ h₃ (X.proper_iff.mpr h₄) ω hc hu
  real := p.real
  determinant := p.determinant
  tensor := p.tensor
  places := p.places

theorem proper_of_simple (p : A.SimpleLaws) : A.ProperLaws where
  finiteness X hd h₁ h₂ h₃ h₄ ω hc hu :=
    p.finiteness X hd h₁ h₂ h₃ (X.proper_iff.mp h₄) ω hc hu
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


-- FlagProbability
section





/-! # Existence of a full invariant quotient measure and simultaneous vanishing -/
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


open BUFM.VectorQuotient FormTests.Rectangle
namespace FlagRadical
open StandardRadical

namespace Flag
variable (b : Flag.{u} n)

theorem probability (K : Type u) [Field K] [NumberField K] :
    ∃ μ : Measure (b.quotient K), IsProbabilityMeasure μ ∧ μ.Regular ∧ b.invariant μ := by
  letI := b.compact_quotient K
  letI := b.hausdorff K
  obtain ⟨μ,hp,hr,hi⟩ := CentralMeans.exists_probability (b.deep (K:=K))
    (b.deep_zero K) b.step b.commute_mod (b.ends K) (b.project (1 : b.over K))
  exact ⟨μ,hp,hr,fun u ↦ hi u⁻¹⟩

end Flag
end FlagRadical

namespace ClassicalSpace
open FlagRadical
variable (X : ClassicalSpace K n)

/-- One invariant probability for the whole space of forms, all rational
conjugates of the given flag and all right translates. -/
def arithmetic : Prop :=
  ∀ b : Flag.{u} n, ∃ μ : Measure (b.quotient K),
    IsProbabilityMeasure μ ∧ μ.Regular ∧ b.invariant μ ∧
      ∀ (x : X.V) (a : GL (Ix.{u} n) K) (g : Point K n), b.integral a x.val g μ = 0

theorem to_arithmetic (h : X.properTerms) : X.arithmetic := by
  intro b
  obtain ⟨μ,hp,hr,hi⟩ := b.probability K
  letI := hp
  exact ⟨μ,hp,hr,hi,fun x a g ↦ FlagRadical.arithmetic_of_all
    (X.discrete.left _ x.property) (X.vector x).1.continuous (h x) b a g μ hi⟩

end ClassicalSpace

end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- ArithmeticCuspTypes
section


/-! # Classical compact type finiteness tested on actual arithmetic quotients -/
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

namespace Characters
variable (A : Characters.{u})

structure ArithmeticLaws : Prop where
  finiteness : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (X : ClassicalSpace K n),
    1 < n → X.Smooth → X.UniformBounds → X.Infinitesimal → X.arithmetic →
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

theorem ArithmeticLaws.proper (p : A.ArithmeticLaws) : A.ProperLaws where
  finiteness X hd h₁ h₂ h₃ h₄ ω hc hu :=
    p.finiteness X hd h₁ h₂ h₃ (X.to_arithmetic h₄) ω hc hu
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


-- SpecLawCentral
section


/-! # The complex Weil character of the central action

The restriction of the central character to a complex Weil group has a
canonical normalization, including the real-place norm. Its isomorphism
and twisting laws follow from the action on the functions themselves. -/
set_option Elab.async false
set_option autoImplicit false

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


namespace CentralColumn

def central (X : IntegralSpace K n) : Idelic K →* ℂˣ :=
  (ClassicalSpace.central X.read).choose

theorem action (X : IntegralSpace K n) : Central X.V (central X) :=
  (ClassicalSpace.central X.read).choose_spec

def entry (X : IntegralSpace K n) (s : Emb K) : LocalType.Logarithm.Character :=
  ⟨twistAt ((action X).split X.read.discrete) s,continuous_twistAt _ _⟩

theorem evaluate (X : IntegralSpace K n) {ω : Idelic K →* ℂˣ} (hω : Central X.V ω)
    (s : Emb K) (w : ℂˣ) :
    (entry X s).χ w = (ω (1,infiniteFactor s w)).val := by
  rw [← unique_central X.read (action X) hω]
  rfl

theorem real (X : IntegralSpace K n) {v : InfinitePlace K} (hv : v.IsReal) (w : ℂˣ) :
    (entry X (base v)).χ (barC w) = (entry X (base v)).χ w := by
  have h : mate (base v) = base v := by
    apply AlgHom.ext
    intro x
    exact DFunLike.congr_fun (InfinitePlace.conjugate_embedding_eq_of_isReal hv) x
  rw [evaluate X (action X),evaluate X (action X),arch_conjugation,h]

theorem twist (X Y : IntegralSpace K n) (χ : ClassChar K) (he : X.read.twist χ = Y.read)
    (s : Emb K) (w : ℂˣ) :
    twistAt χ s w ^ n * (entry X s).χ w = (entry Y s).χ w := by
  have ht := twisted_central (X:=X.read) (action X) χ
  rw [he] at ht
  rw [evaluate Y ht,evaluate X (action X),MonoidHom.mul_apply,MonoidHom.pow_apply,
    Units.val_mul,Units.val_pow_eq_pow_val]
  change (χ.inf (infiniteFactor s w)).val ^ n * _ =
    (χ.fin 1 * χ.inf (infiniteFactor s w)).val ^ n * _
  rw [map_one,one_mul]

theorem restrictCharacter [Algebra K L] (X : IntegralSpace K n)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b) :
    Central (X.read.transport f hf).V
      (reindex f hf ((action X).split X.read.discrete)).full := by
  let χ := reindex f hf ((action X).split X.read.discrete)
  have he (z : Ideles L) (w : LocalWD.Infinity.components L) : χ.full (z,w) =
      central X (restrictFinite f hf z,restrictInfinity f w) := by
    change central X (restrictFinite f hf z,1) * central X (1,restrictInfinity f w) = _
    rw [←map_mul,Prod.mk_mul_mk,mul_one,one_mul]
  change Central _ χ.full
  refine ⟨χ.full_cont,?_⟩
  intro a z x g
  obtain ⟨y,hy,ey⟩ := x.prop
  let d := Change.isomorphism (n:=n) f hf
  change d.pullback y = x.val at ey
  rw [← ey]
  let r := Units.map (restriction f).toMonoidHom a
  have ha : d.arch (scalar n a) = scalar n r := scalar_image (restriction f) a
  have hb : d.fin (scalar n z) = scalar n (restrictFinite f hf z) :=
    scalar_image (pullEquiv (placeMap f hf) (CuspidalModel.components f hf)).toRingHom z
  have hac : restrictInfinity f (coordinates a) = coordinates r := rfl
  change (1 : Coefficient.{u}) * y (d.arch (g.1 * scalar n a)) (d.fin (g.2 * scalar n z)) =
    _ * (1 * y (d.arch g.1) (d.fin g.2))
  rw [one_mul,one_mul,map_mul,map_mul,ha,hb,he,hac]
  exact (action X).action r (restrictFinite f hf z) ⟨y,hy⟩ (d.arch g.1,d.fin g.2)

theorem transport [Algebra K L] (X : IntegralSpace K n) (Y : IntegralSpace L n)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b) (he : X.read.transport f hf = Y.read)
    (s : Emb L) (w : ℂˣ) :
    (entry X (base (site (s.comp f.toAlgHom)))).χ (orient (s.comp f.toAlgHom) w) =
      (entry Y s).χ w := by
  have hr := restrictCharacter X f hf
  rw [he] at hr
  rw [evaluate X (action X),component,evaluate Y hr]
  let C := reindex f hf ((action X).split X.read.discrete)
  change twistAt ((action X).split X.read.discrete) (s.comp f.toAlgHom) w =
    (C.fin 1 * C.inf (infiniteFactor s w)).val
  rw [map_one,one_mul]
  exact (twistAt_reindex f hf ((action X).split X.read.discrete) s w).symm

end CentralColumn

end ArchAtPlace
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.ArchAtPlace.CentralColumn.real
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.ArchAtPlace.CentralColumn.twist
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.ArchAtPlace.CentralColumn.transport


end


-- SpecLawIdeal
section


/-! # A common ideal of codimension one on the space of cusp forms

A commutative algebra of central differential operators may have a
nonfaithful action. Its annihilator, computed before passing to its
image, is common to all the compact types. -/
set_option Elab.async false
set_option autoImplicit false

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

namespace ClassicalSpace
variable (X : ClassicalSpace K n)

/-- A commutative algebra acting through the derived operators, centrally
and compatibly with the full compact group at infinity. -/
def centralOperators {Z : Type u} [CommRing Z] [Algebra Coefficient.{u} Z]
    (ρ : Z →ₐ[Coefficient.{u}] Module.End Coefficient.{u} X.V) : Prop :=
  ∀ z : Z, ρ z ∈ X.differentialAlgebra ∧
    (∀ T ∈ X.differentialAlgebra, Commute (ρ z) T) ∧
    ∀ k, Commute (ρ z) (X.discrete.toMinimal.toInvariant.rotate k)

/-- The same ideal annihilates the entire space, independently of type. -/
def commonIdeal : Prop :=
  ∀ (Z : Type u) [CommRing Z] [Algebra Coefficient.{u} Z]
    (ρ : Z →ₐ[Coefficient.{u}] Module.End Coefficient.{u} X.V), X.centralOperators ρ →
    ∃ I : Ideal Z, FiniteDimensional Coefficient.{u} (Z ⧸ I) ∧
      finrank Coefficient.{u} (Z ⧸ I) = 1 ∧ ∀ z ∈ I, ∀ x : X.V, ρ z x = 0

theorem quotientCharacter {Z : Type u} [CommRing Z] [Algebra Coefficient.{u} Z]
    {ρ : Z →ₐ[Coefficient.{u}] Module.End Coefficient.{u} X.V}
    (hi : X.Infinitesimal) (h : X.centralOperators ρ) :
    Nonempty ((Z ⧸ RingHom.ker ρ) ≃ₐ[Coefficient.{u}] Coefficient.{u}) := by
  let I := RingHom.ker ρ
  have hn : (1 : Z ⧸ I) ≠ 0 := by
    intro he
    have hm : (1 : Z) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp he
    have h₁ : ρ 1 = 0 := hm
    rw [map_one] at h₁
    obtain ⟨x,g,hg⟩ := nonzero_value X.discrete.toMinimal
    have hx : x = 0 := DFunLike.congr_fun h₁ x
    exact hg (by rw [hx];rfl)
  letI : Nontrivial (Z ⧸ I) := ⟨1,0,hn⟩
  let f := Algebra.ofId Coefficient.{u} (Z ⧸ I)
  have hs : Function.Surjective f := by
    intro w
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨c,hc⟩ := hi _ (h z).1 (h z).2.1 (h z).2.2
    refine ⟨c,?_⟩
    change Ideal.Quotient.mk I (algebraMap Coefficient.{u} Z c) = _
    apply Ideal.Quotient.eq.mpr
    change ρ (algebraMap Coefficient.{u} Z c - z) = 0
    rw [map_sub,ρ.commutes,sub_eq_zero]
    exact LinearMap.ext (fun x ↦ (hc x).symm)
  exact ⟨(AlgEquiv.ofBijective f ⟨f.injective,hs⟩).symm⟩

theorem infinitesimal_common (hi : X.Infinitesimal) : X.commonIdeal := by
  intro Z _ _ ρ h
  obtain ⟨e⟩ := X.quotientCharacter hi h
  refine ⟨RingHom.ker ρ,FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective,
    e.toLinearEquiv.finrank_eq.trans (Module.finrank_self _),?_⟩
  intro z hz x
  exact DFunLike.congr_fun (show ρ z = 0 from hz) x

end ClassicalSpace

end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.ClassicalSpace.infinitesimal_common


end


-- CyclicCharacterSums
section



/-! # The archimedean comparison for cyclic restriction and descent -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u v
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
open CharacterData

variable {m : ℕ} {I : Type u} [Fintype I]

def orbitRows (e : (I × Fin n) ≃ Fin m) : Columns m ≃ₗ[ℂ] (I → Columns n) where
  toFun x a i := x (e (a,i))
  invFun y i := y (e.symm i).1 (e.symm i).2
  left_inv x := funext fun i ↦ congrArg x (e.apply_symm_apply i)
  right_inv y := funext fun a ↦ funext fun i ↦
    congrArg (fun k : I × Fin n ↦ y k.1 k.2) (e.symm_apply_apply (a,i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matchOrbit {r : ArchParameter m} {t : I → ArchParameter n}
    {f : Row m} {g : I → Row n} (hr : acts r f) (ht : ∀ a, acts (t a) (g a))
    (h : ∀ w, (∑ i, f i w) = ∑ a, ∑ i, g a i w) :
    ∃ e : Columns m ≃ₗ[ℂ] (I → Columns n),
      ∀ w x a, e (r.act w x) a = (t a).act w (e x a) := by
  obtain ⟨e,he⟩ := matchIndex (fun i : I × Fin n ↦ g i.1 i.2) f (fun w ↦ by
    rw [Fintype.sum_prod_type]
    exact (h w).symm)
  refine ⟨orbitRows e,fun w x a ↦ funext fun i ↦ ?_⟩
  change r.act w x (e (a,i)) = (t a).act w (orbitRows e x a) i
  rw [hr w,ht a w,he]
  rfl

variable {Z : ArchAtPlace.Characters.{u}}

def restrictionSums [Algebra K L] (Z : ArchAtPlace.Characters.{u})
    (X : IntegralSpace K n) (Y : IntegralSpace L n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read) : Prop :=
  ∀ (v : InfinitePlace L) (w : ℂˣ),
    (∑ i, Z.oriented X hx ((base v).comp (IsScalarTower.toAlgHom ℚ K L)) i w) =
      ∑ i, Z.row Y hy v i w

def orbitSums [Algebra K L] [IsGalois K L] (Z : ArchAtPlace.Characters.{u})
    (X : IntegralSpace L n) (Y : IntegralSpace K m)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read) : Prop :=
  ∀ (v : InfinitePlace L) (w : ℂˣ),
    (∑ i, Z.oriented Y hy ((base v).comp (IsScalarTower.toAlgHom ℚ K L)) i w) =
      ∑ a : L ≃ₐ[K] L, ∑ i, Z.oriented X hx ((base v).comp (a.restrictScalars ℚ).toAlgHom) i w

theorem restriction_iff [Algebra K L] {X : IntegralSpace K n} {Y : IntegralSpace L n}
    {hx : OnUnitarySpectrum X.read} {hy : OnUnitarySpectrum Y.read} :
    restrictionSums Z X Y hx hy ↔ localRestriction Z.system X Y hx hy := by
  constructor
  · intro h v
    exact (Z.atEmbedding X hx ((base v).comp (IsScalarTower.toAlgHom ℚ K L))).equivalent
      (Z.atPlace Y hy v) (h v)
  intro h v w
  rw [← (Z.atEmbedding X hx ((base v).comp (IsScalarTower.toAlgHom ℚ K L))).trace,
    ← (Z.atPlace Y hy v).trace]
  exact ((h v).trace w).symm

theorem orbit_iff [Algebra K L] [IsGalois K L] {X : IntegralSpace L n} {Y : IntegralSpace K m}
    {hx : OnUnitarySpectrum X.read} {hy : OnUnitarySpectrum Y.read} :
    orbitSums Z X Y hx hy ↔ localOrbit Z.system X Y hx hy := by
  constructor
  · intro h v
    exact matchOrbit (Z.atEmbedding Y hy ((base v).comp (IsScalarTower.toAlgHom ℚ K L)))
      (fun a : L ≃ₐ[K] L ↦ Z.atEmbedding X hx ((base v).comp (a.restrictScalars ℚ).toAlgHom))
      (h v)
  intro h v w
  rw [← (Z.atEmbedding Y hy ((base v).comp (IsScalarTower.toAlgHom ℚ K L))).trace, h.at_base]
  exact Finset.sum_congr rfl (fun a _ ↦
    (Z.atEmbedding X hx ((base v).comp (a.restrictScalars ℚ).toAlgHom)).trace w)

open PlaceRing.DirectArtin LocalWD.Infinity.Global
variable {P : LocalSymbols.{u}}
def scalarRestriction (Z : ArchAtPlace.Characters.{u}) : Prop :=
  ∀ {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [IsGalois F L] [IsCyclic (L ≃ₐ[F] L)] {n : ℕ} (X : IntegralSpace F n)
    (hX : OnUnitarySpectrum X.read), (finrank F L).Prime → movesByCharacter L X →
    ∃ (Y : IntegralSpace L n) (hY : OnUnitarySpectrum Y.read),
      (∀ᶠ w in cofinite, powerAt X.read Y.read w) ∧
      restrictionSums Z X Y hX hY

def scalarDescent (Z : ArchAtPlace.Characters.{u}) : Prop :=
  ∀ {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D] [Algebra F D]
    [IsGalois F D] [IsCyclic (D ≃ₐ[F] D)] {n : ℕ} (X : IntegralSpace D n)
    (hX : OnUnitarySpectrum X.read), (finrank F D).Prime → movesByConjugation F X →
    ∃ (Y : IntegralSpace F (finrank F D * n)) (hY : OnUnitarySpectrum Y.read),
      orbitSums Z X Y hX hY ∧
      (∀ᶠ w : Place D in cofinite, productPolynomial X.read Y.read w) ∧
      splitProduct X.read Y.read

theorem scalarRestriction.matrix (h : scalarRestriction Z) : matrixRestriction Z.system := by
  intro F L _ _ _ _ _ _ _ n X hX hp ht
  obtain ⟨Y,hY,w,hi⟩ := h (L:=L) X hX hp ht
  exact ⟨Y,hY,w,restriction_iff.mp hi⟩

theorem scalarDescent.matrix (h : scalarDescent Z) : matrixDescent Z.system := by
  intro F L _ _ _ _ _ _ _ n X hX hp ht
  obtain ⟨Y,hY,hi,w,b⟩ := h (F:=F) X hX hp ht
  exact ⟨Y,hY,orbit_iff.mp hi,w,b⟩

theorem scalarRestriction_iff : scalarRestriction Z ↔ matrixRestriction Z.system := by
  refine ⟨scalarRestriction.matrix,?_⟩
  intro h F L _ _ _ _ _ _ _ n X hX hp ht
  obtain ⟨Y,hY,w,hi⟩ := h (L:=L) X hX hp ht
  exact ⟨Y,hY,w,restriction_iff.mpr hi⟩

theorem scalarDescent_iff : scalarDescent Z ↔ matrixDescent Z.system := by
  refine ⟨scalarDescent.matrix,?_⟩
  intro h F L _ _ _ _ _ _ _ n X hX hp ht
  obtain ⟨Y,hY,hi,w,b⟩ := h (F:=F) X hX hp ht
  exact ⟨Y,hY,orbit_iff.mpr hi,w,b⟩

end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end
