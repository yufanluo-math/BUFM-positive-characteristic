import CoreBatch00575
import CoreBatch10459
import CoreBatch16117
import CoreBatch00587
import LevelCoefficients
import CoreBatch00582
import CoreBatch00576
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import CoreBatch10382


-- UnitaryBounds
section




/-! # A vector with unitary central character is bounded on the entire adelic group -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1400000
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


theorem archimedean_pivot (K : Type u) [Field K] [NumberField K] :
    FormTests.Pivot.Stable (realRing K) := by
  intro a b
  let t : realRing K := ⟨fun s ↦ if a.val s = 0 then 1 else 0,by
    intro s
    change (if a.val (mate s) = 0 then (1 : ℂ) else 0) =
      conj (if a.val s = 0 then 1 else 0)
    simp only [a.property s,map_eq_zero]
    split <;> simp⟩
  let c := a + t * (1-b*a)
  have he (s : Emb K) : c.val s ≠ 0 := by
    change a.val s + (if a.val s = 0 then 1 else 0) * (1-b.val s*a.val s) ≠ 0
    by_cases h : a.val s = 0 <;> simp [h]
  let d : realRing K := ⟨fun s ↦ (c.val s)⁻¹,by
    intro s
    change (c.val (mate s))⁻¹ = conj ((c.val s)⁻¹)
    rw [c.property s,map_inv₀]⟩
  have h : c*d = 1 := by
    apply Subtype.ext
    funext s
    exact mul_inv_cancel₀ (he s)
  exact ⟨t,isUnit_of_mul_eq_one _ _ h⟩

def ClassicalSpace.UniformBounds (X : ClassicalSpace K n) : Prop :=
  ∀ x : X.V, ∃ B : ℝ, ∀ g : Point K n, ‖(value x.val g).down‖ ≤ B

theorem ClassicalSpace.bounded_of_unitary (X : ClassicalSpace K n)
    {ω : Idelic K →* ℂˣ} (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1) :
    X.UniformBounds := by
  intro x
  obtain ⟨χ,c,_,_,hc⟩ := (X.vector x).1.growth
  refine FormTests.Pivot.bounded (ι:=Ix.{u} n) (archimedean_pivot K) (FormTests.Pivot.finite K)
    (fun g ↦ (value x.val g).down) χ c hc ?_
  intro a b p
  change ‖(value x.val (p * (Adelic.scalar n a,Adelic.scalar n b))).down‖ = ‖(value x.val p).down‖
  rw [h.action]
  change ‖(ω (b,coordinates a)).val * (value x.val p).down‖ = _
  rw [norm_mul,hu,one_mul]

end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG

end

end


-- ClassicalSmooth
section



/-! # Smoothness of the archimedean functions in the cuspidal model -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1750000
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


open scoped ContDiff
open BUFM.PositiveBG.SmoothTest

def placesModel (K : Type u) [Field K] [NumberField K] :
    AtPlaces (realRing K) (Emb K) where
  eval := evalAt
  mate := LocalWD.Infinity.mate
  invol := LocalWD.Infinity.twice
  conj_eval x := x.property
  fill f hf := ⟨⟨f,hf⟩,fun _ ↦ rfl⟩
  sep h := Subtype.ext (funext h)
  cont _ hf := continuous_induced_rng.mpr (continuous_pi hf)

namespace ClassicalSpace
variable (X : ClassicalSpace K n)

def sliceAt (b : FiniteGL K n) : Submodule ℝ (Factor K n → ℂ) where
  carrier := {f | ∃ x : X.V, (fun g ↦ (x.val g b).down) = f}
  zero_mem' := ⟨0,rfl⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,rfl⟩
  smul_mem' := by
    rintro r _ ⟨x,rfl⟩
    refine ⟨complexLift.{u} (r : ℂ) • x,?_⟩
    funext g
    change (r:ℂ) * (x.val g b).down = r • (x.val g b).down
    rw [Complex.real_smul]

theorem slice_tests {χ₀ : Idelic K →* ℂˣ} (h : Central X.V χ₀)
    (b : FiniteGL K n) : (placesModel K).Tests (X.sliceAt b) where
  cont := by
    rintro _ ⟨x,rfl⟩
    exact (X.vector x).1.continuous.comp (continuous_id.prodMk continuous_const)
  complex := by
    rintro _ ⟨x,rfl⟩ z
    exact ⟨complexLift.{u} z • x,rfl⟩
  central := by
    intro a
    refine ⟨(χ₀ (1,coordinates a)).val,?_⟩
    rintro _ ⟨x,rfl⟩ g
    have e := h.action a 1 x (g,b)
    rw [map_one,Prod.mk_mul_mk,mul_one] at e
    exact congrArg ULift.down e
  special := by
    intro p hp hd hf hi
    let r : Arc K n := ⟨p,hp,hd,fun s i j ↦ hf i j s,fun s i j ↦ hi i j s⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := X.discrete.toMinimal.toInvariant.derive r x
    exact ⟨_,⟨y,rfl⟩,fun g ↦ hy g b⟩

/-- A test by all smooth families of invertible archimedean matrices in
arbitrarily many real variables. -/
def Smooth : Prop :=
  ∀ (x : X.V) (b : FiniteGL K n) (m : ℕ) (p : (Fin m → ℝ) → Factor K n),
    (∀ i j s, ContDiff ℝ ∞ (fun t ↦ ((p t).val i j).val s)) →
    (∀ i j s, ContDiff ℝ ∞ (fun t ↦ (((p t)⁻¹).val i j).val s)) →
    ContDiff ℝ ∞ (fun t ↦ (x.val (p t) b).down)

theorem smooth_of_central {χ₀ : Idelic K →* ℂˣ} (h : Central X.V χ₀) : X.Smooth := by
  intro x b m p hp hi
  haveI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,X.positive⟩⟩⟩
  exact (placesModel K).smooth (X.slice_tests h b) p hp hi
    (fun g ↦ (x.val g b).down) ⟨x,rfl⟩

end ClassicalSpace

end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG

end

end


-- InvariantCenter
section


/-! # A common eigenvalue for each invariant central differential operator -/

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


namespace ClassicalSpace
variable (X : ClassicalSpace K n)

/-- The image of the algebra generated by the derived special-linear
action. The center of the group acts by a character, so derivatives in
the central directions only add scalars. -/
def differentialAlgebra : Subalgebra Coefficient.{u} (Module.End Coefficient.{u} X.V) :=
  Algebra.adjoin _ (Set.range X.discrete.toMinimal.toInvariant.direction)

theorem differential_finite (r : Arc K n) (g : FiniteGL K n) :
    Commute (X.discrete.toMinimal.toInvariant.direction r)
      (X.discrete.toMinimal.space.action g) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply uniqueDerivative (X.discrete.toMinimal.toInvariant.derive r
    (X.discrete.toMinimal.space.action g x)).choose_spec
  exact fun d b ↦ (X.discrete.toMinimal.toInvariant.derive r x).choose_spec d (b*g)

theorem differential_commutes (D : Module.End Coefficient.{u} X.V)
    (hD : D ∈ X.differentialAlgebra) (g : FiniteGL K n) :
    Commute D (X.discrete.toMinimal.space.action g) := by
  let W := Subalgebra.centralizer Coefficient.{u} (Set.range X.discrete.toMinimal.space.action)
  have hw : X.differentialAlgebra ≤ W := by
    apply Algebra.adjoin_le
    rintro _ ⟨r,rfl⟩
    apply (Subalgebra.mem_centralizer_iff _).mpr
    rintro _ ⟨a,rfl⟩
    exact (X.differential_finite r a).symm.eq
  exact ((Subalgebra.mem_centralizer_iff _).mp (hw hD) _ ⟨g,rfl⟩).symm

def Infinitesimal : Prop :=
  ∀ D ∈ X.differentialAlgebra, (∀ T ∈ X.differentialAlgebra, Commute D T) →
    (∀ k, Commute D (X.discrete.toMinimal.toInvariant.rotate k)) →
      ∃ c : Coefficient.{u}, ∀ x : X.V, D x = c • x

theorem infinitesimal : X.Infinitesimal := by
  intro D hD hZ hK
  obtain ⟨c,he⟩ := X.scalar D (X.differential_commutes D hD) hK
    (fun r ↦ hZ _ (Algebra.subset_adjoin ⟨r,rfl⟩))
  exact ⟨c,fun x ↦ by rw [he]; rfl⟩

end ClassicalSpace

end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG

end

end


-- RankOneCusp
section





/-! # The analytic conclusions in rank one -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1700000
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


namespace ClassicalSpace

variable (X : ClassicalSpace K 1)

def atIdentity : X.V →ₗ[Coefficient.{u}] Coefficient.{u} where
  toFun x := x.val 1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem one_injective : Function.Injective X.atIdentity := by
  obtain ⟨ω,hω⟩ := X.central
  intro x y h
  have e : value x.val (1,1) = value y.val (1,1) := h
  apply Subtype.ext
  funext a b
  obtain ⟨u,hu⟩ := FormTests.scalar_one a
  obtain ⟨v,hv⟩ := FormTests.scalar_one b
  change a = Adelic.scalar 1 u at hu
  change b = Adelic.scalar 1 v at hv
  have ht := hω.action u v x (1,1)
  rw [e,← hω.action u v y (1,1),Prod.mk_mul_mk,one_mul,one_mul] at ht
  rw [hu,hv]
  exact ht

theorem one_finite : FiniteDimensional Coefficient.{u} X.V :=
  FiniteDimensional.of_injective X.atIdentity X.one_injective

theorem one_types (L : FiniteLevel K 1) :
    TypeFiniteness X.discrete.toMinimal.toInvariant.rotate
      (FixSpace (X.discrete.toMinimal.space.action.comp L.product.subtype)) := by
  intro _ _ W _ _
  letI := X.one_finite
  infer_instance

theorem one_nonvanishing : X.Nonvanishing := by
  obtain ⟨x,g,hg⟩ := nonzero_value X.discrete.toMinimal
  exact (traceCharacter K).rank_one X.periods x g (fun he ↦ hg (ULift.ext _ _ he))

end ClassicalSpace

end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG

end

end


-- AdelicBox
section




/-! # Compactness of the exact quotient used by the global coefficient -/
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


open FormTests.NumberBox
namespace AdditiveBox

def arch (r : Row K → ℝ) : realRing K :=
  ⟨fun s ↦ expand r s.toRingHom, fun s ↦ compatible r s.toRingHom⟩

theorem arch_cont : Continuous (arch : (Row K → ℝ) → realRing K) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i ↦ continuous_expand i.toRingHom

def box (K : Type u) [Field K] [NumberField K] : Set (realRing K × CuspidalModel.FiniteRing K) :=
  (arch '' (Set.univ.pi fun _ : Row K ↦ Set.Icc (0 : ℝ) 1)) ×ˢ
    Set.range (FiniteUnits.inclusion K)

theorem compact_box (K : Type u) [Field K] [NumberField K] : IsCompact (box K) := by
  haveI (v : Place K) := FiniteUnits.compact_ring v
  exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image arch_cont).prod
    (isCompact_range (FiniteUnits.inclusion_open K).continuous)

theorem integral_range (t : CuspidalModel.FiniteRing K) (ht : t ∈ CuspidalModel.integral K) :
    t ∈ Set.range (FiniteUnits.inclusion K) := by
  refine ⟨fun v ↦ ⟨t (spectrum v),(integral_entry t v).mp (ht v)⟩,?_⟩
  exact FiniteAdeleRing.ext K fun _ ↦ rfl

theorem covers (K : Type u) [Field K] [NumberField K] : (traceCharacter K).Covers (box K) := by
  rintro ⟨x,y⟩
  obtain ⟨k,hk⟩ := mod_integers y
  let z := x - original K k
  obtain ⟨a,r,hr,he⟩ := subtract (fun s ↦ z.val s.toRatAlgHom)
    (fun s ↦ z.property s.toRatAlgHom)
  let b := algebraMap (𝓞 K) K a
  refine ⟨-(k+b),?_⟩
  change (x + original K (-(k+b)), y + adele K (-(k+b))) ∈ box K
  rw [map_neg,map_add,← sub_eq_add_neg,← sub_sub,map_neg,map_add,← sub_eq_add_neg,← sub_sub]
  constructor
  · refine ⟨r,fun i _ ↦ hr i,?_⟩
    exact Subtype.ext (funext fun s ↦ (he s.toRingHom).symm)
  apply integral_range
  refine sub_mem hk ?_
  intro v
  exact ⟨incl v.val a,(diagonal_integral v a).symm⟩

theorem quotient_compact (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    CompactSpace ((traceCharacter K).unipotent n).Domain :=
  (traceCharacter K).compact_domain (compact_box K) (covers K) n

end AdditiveBox
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- ClosedAdeles
section




/-! # The diagonal additive lattice, including separation of its quotients -/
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
open BUFM.VectorQuotient

abbrev Adeles (K : Type u) [Field K] [NumberField K] :=
  realRing K × CuspidalModel.FiniteRing K

def diag (K : Type u) [Field K] [NumberField K] : K →+ Adeles K :=
  (original K).toAddMonoidHom.prod (adele K).toAddMonoidHom

def small (K : Type u) [Field K] [NumberField K] : Set (Adeles K) :=
  {x | (∀ σ : Emb K, ‖x.1.val σ‖ < 1) ∧ x.2 ∈ Set.range (FiniteUnits.inclusion K)}

theorem small_open (K : Type u) [Field K] [NumberField K] : IsOpen (small K) := by
  haveI : Finite (Emb K) := inferInstance
  have h : IsOpen {x : Adeles K | ∀ σ : Emb K, ‖x.1.val σ‖ < 1} := by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun σ ↦
      isOpen_lt ((continuous_apply σ).comp (continuous_subtype_val.comp continuous_fst)).norm
        continuous_const
  exact h.inter ((FiniteUnits.inclusion_open K).isOpen_range.preimage continuous_snd)

theorem small_zero (K : Type u) [Field K] [NumberField K] : (0 : Adeles K) ∈ small K := by
  exact ⟨fun _ ↦ by change ‖(0:ℂ)‖ < 1; simp,
    ⟨fun _ ↦ 0,FiniteAdeleRing.ext K fun _ ↦ rfl⟩⟩

theorem no_small {x : K} (hx : diag K x ∈ small K) : x = 0 := by
  obtain ⟨a,rfl⟩ := integral_of_local (x:=x) hx.2
  have h (w : InfinitePlace K) : w a < 1 := by
    rw [← InfinitePlace.norm_embedding_eq]
    exact hx.1 w.embedding.toRatAlgHom
  by_cases ha : a = 0
  · rw [ha]
    rfl
  let w := Classical.arbitrary (InfinitePlace K)
  exact (not_le.mpr (h w) (InfinitePlace.one_le_of_lt_one (w:=w) ha (fun {_} _ ↦ h _))).elim

theorem discrete (K : Type u) [Field K] [NumberField K] :
    DiscreteTopology (diag K).range := by
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  have he : (Subtype.val : (diag K).range → _) ⁻¹' small K = {0} := by
    ext x
    change x.val ∈ small K ↔ x = 0
    constructor
    · intro hx
      apply Subtype.ext
      obtain ⟨a,ha⟩ := x.property
      rw [← ha] at hx ⊢
      rw [no_small hx,map_zero]
      rfl
    rintro rfl
    exact small_zero K
  rw [← he]
  exact (small_open K).preimage continuous_subtype_val

theorem closed (K : Type u) [Field K] [NumberField K] :
    IsClosed ((diag K).range : Set (Adeles K)) := by
  haveI := discrete K
  exact AddSubgroup.isClosed_of_discrete

theorem compact_space (K : Type u) [Field K] [NumberField K] (I : Type u) :
    CompactSpace (VectorQuotient.Space (diag K) I) :=
  VectorQuotient.compact (diag K) (compact_box K) (covers K) I

theorem hausdorff (K : Type u) [Field K] [NumberField K] (I : Type u) :
    T2Space (VectorQuotient.Space (diag K) I) :=
  VectorQuotient.separated (diag K) (closed K) I

end AdditiveBox


end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RectRadical
section




/-! # Rational points and the compact quotient of a maximal unipotent radical -/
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
namespace StandardRadical
open AdditiveBox
variable (s : Set (Ix.{u} n))

abbrev Points (K : Type u) [Field K] [NumberField K] :=
  Table s (Adeles K)

def push (x : Points s K) : Point K n :=
  (fill s (fun i ↦ (x i).1),fill s (fun i ↦ (x i).2))

def coordinatesOf (g : Point K n) : Points s K :=
  fun i ↦ (read s g.1 i, read s g.2 i)

theorem in_radical (x : Points s K) : Radical s (push s x) := ⟨support _ _,support _ _⟩

theorem recovers (u : Point K n) (hu : Radical s u) : push s (coordinatesOf s u) = u :=
  Prod.ext (fill_read s hu.1) (fill_read s hu.2)

theorem recovers_coords (x : Points s K) : coordinatesOf s (push s x) = x := by
  funext i
  exact Prod.ext (congrFun (read_fill s (fun a ↦ (x a).1)) i)
    (congrFun (read_fill s (fun a ↦ (x a).2)) i)

theorem plus (x y : Points s K) : push s (x+y) = push s x * push s y :=
  Prod.ext (FormTests.Rectangle.add s (fun i ↦ (x i).1) (fun i ↦ (y i).1))
    (FormTests.Rectangle.add s (fun i ↦ (x i).2) (fun i ↦ (y i).2))

theorem rational_push (x : Table s K) :
    push s (VectorQuotient.diagonal (AdditiveBox.diag K) (Grid s) x) = rational (fill s x) :=
  Prod.ext (natural s (original K) x).symm (natural s (adele K) x).symm

theorem continuous_push : Continuous (push s (K:=K)) := by
  exact ((cont s).comp (continuous_pi fun i ↦ continuous_fst.comp
    (continuous_apply i))).prodMk
    ((cont s).comp (continuous_pi fun i ↦ continuous_snd.comp (continuous_apply i)))

abbrev QuotientPoints (K : Type u) [Field K] [NumberField K] :=
  Multiplicative (VectorQuotient.Space (AdditiveBox.diag K) (Grid s))

theorem compact (K : Type u) [Field K] [NumberField K] : CompactSpace (QuotientPoints s K) :=
  AdditiveBox.compact_space K _

theorem t2 (K : Type u) [Field K] [NumberField K] : T2Space (QuotientPoints s K) :=
  AdditiveBox.hausdorff K _

def toQuotient (x : Points s K) : QuotientPoints s K :=
  Multiplicative.ofAdd (project (AdditiveBox.diag K) x)

theorem onto (y : QuotientPoints s K) :
    ∃ u : Point K n, Radical s u ∧ toQuotient s (coordinatesOf s u) = y := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective y.toAdd
  refine ⟨push s x,in_radical s x,?_⟩
  rw [recovers_coords]
  exact congrArg Multiplicative.ofAdd hx

theorem to_mul (x y : Points s K) :
    toQuotient s (x+y) = toQuotient s x * toQuotient s y :=
  congrArg Multiplicative.ofAdd (QuotientAddGroup.mk_add _ x y)

variable {x : Form K n}
theorem factor (hx : Left x) (hc : Continuous (FormTests.eval x)) (g : Point K n) :
    ∃ f : QuotientPoints s K → ℂ, Continuous f ∧
      ∀ z : Points s K, f (toQuotient s z) = (value x (push s z * g)).down := by
  have h (t : Table s K) (z : Points s K) :
      (value x (push s (VectorQuotient.diagonal (AdditiveBox.diag K) _ t + z) * g)).down =
      (value x (push s z * g)).down := by
    rw [plus,rational_push,mul_assoc,hx]
  obtain ⟨F,hF,eF⟩ := VectorQuotient.descend (AdditiveBox.diag K)
    (fun z : Points s K ↦ (value x (push s z * g)).down)
    (hc.comp ((continuous_push s).mul continuous_const)) h
  exact ⟨fun t ↦ F t.toAdd,hF,eF⟩

end StandardRadical


end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RectConstantTerm
section


/-! # The ordinary constant term of a left invariant continuous function -/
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
namespace StandardRadical
open AdditiveBox
variable (s : Set (Ix.{u} n))

variable {x : Form K n} (hx : Left x) (hc : Continuous (FormTests.eval x))

/-- Use the diagonal vector quotient and its mass-one Haar measure.
Off the radical the value of the rectangular projection is irrelevant. -/
def model (g : Point K n) : QuotientTest s x g :=
  let G := QuotientPoints s K
  letI : CompactSpace G := compact s K
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  { G := G
    group := inferInstanceAs (CommGroup G)
    topology := inferInstanceAs (TopologicalSpace G)
    top := inferInstanceAs (IsTopologicalGroup G)
    compact := inferInstanceAs (CompactSpace G)
    meas := borel G
    borel := ⟨rfl⟩
    measMul := inferInstanceAs (MeasurableMul G)
    μ := probability G
    prob := prob G
    haar := VectorQuotient.invariant G
    q := fun u ↦ toQuotient s (coordinatesOf s u)
    onto := onto s
    f := (factor s hx hc g).choose
    cont := (factor s hx hc g).choose_spec.1
    formula := by
      intro a ha b hb
      rw [← to_mul, (factor s hx hc g).choose_spec.2,plus,recovers s a ha,recovers s b hb] }

/-- This is the actual constant term, with no arbitrary quotient test. -/
def constantTerm (g : Point K n) : ℂ := (model s hx hc g).integral

theorem presentation (g : Point K n) :
    T2Space (model s hx hc g).G ∧
      ∀ z : Points s K, (model s hx hc g).f (toQuotient s z) =
        (value x (push s z * g)).down :=
  ⟨t2 s K,(factor s hx hc g).choose_spec.2⟩

def Vanishing : Prop := ∀ t : Set (Ix.{u} n), t.Nonempty → tᶜ.Nonempty →
    ∀ g, constantTerm t hx hc g = 0

theorem from_means (h : ZeroMeans x) : Vanishing hx hc :=
  fun t ht ht' g ↦ h t ht ht' g (model t hx hc g)

theorem iff_cusp : Cuspidal x ↔ Vanishing hx hc := by
  refine ⟨fun h ↦ from_means hx hc h.zero,?_⟩
  intro hz t ht ht' g a ε hε
  let Q := model t hx hc g
  have h0 : ∫ z, a * Q.f z ∂Q.μ = 0 := by
    rw [integral_const_mul,show ∫ z, Q.f z ∂Q.μ = 0 from hz t ht ht' g,mul_zero]
  obtain ⟨m,b,hb⟩ := CompactMean.small_sample (continuous_const.mul Q.cont) h0 hε
  choose r hr he using (fun i ↦ Q.onto (b i))
  refine ⟨m,r,hr,?_⟩
  intro u hu
  simpa only [CompactMean.sample,Q.formula _ (hr _) _ hu,he] using hb (Q.q u)

end StandardRadical

namespace ClassicalSpace
variable (X : ClassicalSpace K n)

def Vanishing : Prop := ∀ x : X.V, StandardRadical.Vanishing
  (X.discrete.left _ x.property) (X.vector x).1.continuous

theorem vanish (h : ∀ x : X.V, ZeroMeans x.val) : X.Vanishing :=
  fun x ↦ StandardRadical.from_means _ _ (h x)

end ClassicalSpace


end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- FiniteTraceDual
section


/-! # The finite trace character detects a nonzero adele after rational scaling -/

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

open scoped nonZeroDivisors
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits

local notation "F" => CuspidalModel.FiniteRing
local notation "𝒪f" => CuspidalModel.integral

theorem integral_mul {x y : F K} (hx : x ∈ 𝒪f K) (hy : y ∈ 𝒪f K) :
    x * y ∈ 𝒪f K := by
  intro v
  rw [map_mul]
  exact mul_mem (hx v) (hy v)

theorem integers (c : 𝓞 K) : adele K (algebraMap (𝓞 K) K c) ∈ 𝒪f K := by
  intro v
  rw [diagonal_integral]
  exact ⟨_,rfl⟩

theorem clear (z : F K) : ∃ b : K, b ≠ 0 ∧ adele K b * z ∈ 𝒪f K := by
  obtain ⟨a,ha⟩ := mod_integers z
  obtain ⟨c,d,hd,he⟩ := IsFractionRing.div_surjective (A:=𝓞 K) a
  let b := algebraMap (𝓞 K) K d
  have hb : b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr
    (nonZeroDivisors.ne_zero hd)
  have heq : b * a = algebraMap (𝓞 K) K c := by
    rw [← he,mul_div_cancel₀ _ hb]
  refine ⟨b,hb,?_⟩
  have hl := integral_mul (integers d) ha
  change adele K b * _ ∈ _ at hl
  rw [mul_sub,← map_mul,heq] at hl
  simpa only [sub_add_cancel] using add_mem hl (integers c)

theorem all_finite {z : F K} (hz : ∀ a : K, psi (adele K a * z) = 1) (r : F K) :
    psi (r * z) = 1 := by
  obtain ⟨b,hb,h⟩ := clear z
  obtain ⟨a,ha⟩ := mod_integers (r * adele K b⁻¹)
  have hd := integral_mul ha h
  have e : (r * adele K b⁻¹ - adele K a) * (adele K b * z) =
      r * z - adele K (a * b) * z := by
    rw [sub_mul,← mul_assoc, mul_assoc r,← map_mul,inv_mul_cancel₀ hb,map_one,mul_one,
      ← mul_assoc,← map_mul]
  rw [e] at hd
  have hd' := psi_add (r*z - adele K (a*b)*z) (adele K (a*b)*z)
  rwa [sub_add_cancel,psi_integral hd,hz,one_mul] at hd'

theorem finite_zero {z : F K} (hz : ∀ a : K, psi (adele K a * z) = 1) : z = 0 := by
  apply determine
  intro v
  rw [map_zero]
  by_contra h
  apply psiAt_nontrivial v
  apply MonoidHom.ext
  intro a
  let r := spike v (a.toAdd / atPlace v z)
  have he : r * z = spike v a.toAdd := by
    apply determine
    intro w
    rw [map_mul]
    unfold r
    rcases eq_or_ne w v with rfl|hne
    · rw [spike_here,spike_here,div_mul_cancel₀ _ h]
    rw [spike_away hne,spike_away hne,zero_mul]
  change psi (spike v a.toAdd) = 1
  rw [← he]
  exact all_finite hz _

end AdditiveBox
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- AdelicAnnihilator
section




/-! # The trace pairing separates the classes of the additive adelic quotient -/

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

local notation "𝒪f" => CuspidalModel.integral

def entire (K : Type u) [Field K] [NumberField K] : K →+* Adeles K :=
  (original K).prod (adele K)

def orth (z : Adeles K) : Prop :=
  ∀ a : K, (traceCharacter K).phase (entire K a * z) = 1

theorem orth.sub {z : Adeles K} (h : orth z) (c : K) : orth (z - entire K c) := by
  intro a
  have he := (traceCharacter K).phase_add (entire K a * (z-entire K c)) (entire K (a*c))
  have ht : (traceCharacter K).phase (entire K (a*c)) = 1 := (traceCharacter K).diagonal_one _
  rw [ht,mul_one,mul_sub,← map_mul,sub_add_cancel,h] at he
  rw [mul_sub,← map_mul]
  exact he.symm

theorem orth.arch {z : Adeles K} (h : orth z) (hi : z.2 ∈ 𝒪f K) :
    ∃ a : K, z.1 = original K a := by
  have H (i : Row K) : ∃ n : ℤ, (∑ s : Places K, z.1.val s * s (NumberField.integralBasis K i)) = n := by
    let t := NumberField.integralBasis K i
    have ht : adele K t ∈ 𝒪f K := by
      dsimp only [t]
      rw [NumberField.integralBasis_apply]
      exact integers _
    have hs : (traceCharacter K).ψ (adele K t * z.2) = 1 := by
      change (psi _).val.down = 1
      rw [psi_integral (integral_mul ht hi)]
      rfl
    have he := h t
    change (traceCharacter K).ρ (original K t * z.1) * (traceCharacter K).ψ
      (adele K t * z.2) = 1 at he
    rw [hs,mul_one,mul_comm] at he
    exact integer_of_exp he
  obtain ⟨a,ha⟩ := NumberBox.rational (x:=z.1.val) H
  exact ⟨a,Subtype.ext ha⟩

theorem orth.only_finite {z : Adeles K} (h : orth z) (hu : z.1 = 0) : z = 0 := by
  refine Prod.ext hu (finite_zero fun a ↦ ?_)
  have he := h a
  change (traceCharacter K).ρ (original K a * z.1) * finitePhase (adele K a * z.2) = 1 at he
  rw [hu,mul_zero,(traceCharacter K).zeroR,one_mul] at he
  exact Units.ext (ULift.ext _ _ he)

theorem annihilator {z : Adeles K} (h : orth z) : ∃ a, entire K a = z := by
  obtain ⟨a,ha⟩ := mod_integers z.2
  obtain ⟨b,hb⟩ := (h.sub a).arch ha
  have he := ((h.sub a).sub b).only_finite (by
    change (z - entire K a).1 - original K b = 0
    exact sub_eq_zero.mpr hb)
  rw [sub_sub,← map_add,sub_eq_zero] at he
  exact ⟨_,he.symm⟩

end AdditiveBox
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- FlagUnipotents
section


/-! # The first rectangular subgroup of a flag radical -/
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

/-- Any strictly increasing relabelling of the blocks starting with zero works. -/
structure Flag (n : ℕ) where
  block : Ix.{u} n → ℕ
  first : ∃ i, block i = 0
  later : ∃ i, block i ≠ 0

def Flag.start (b : Flag.{u} n) : Set (Ix.{u} n) := {i | b.block i = 0}

def Flag.upper (b : Flag.{u} n) {R : Type u} [CommRing R] (a : GL (Ix.{u} n) R) : Prop :=
  ∀ i j, b.block j ≤ b.block i → (a.val-1) i j = 0

def Flag.member (b : Flag.{u} n) (u : Point K n) : Prop :=
  b.upper u.1 ∧ b.upper u.2

namespace Flag
variable (b : Flag.{u} n) {R : Type u} [CommRing R]
  {a d : GL (Ix.{u} n) R}

theorem rectangular (h : OffBlock b.start d) : b.upper d := by
  intro i j hij
  apply h
  by_cases hi : i ∈ b.start
  · exact .inr (Nat.eq_zero_of_le_zero (hij.trans (le_of_eq hi)))
  · exact .inl hi

theorem product (ha : b.upper a) (hd : b.upper d) : b.upper (a*d) := by
  have he : (a*d).val - 1 = (a.val-1)*(d.val-1) + (a.val-1) + (d.val-1) := by
    rw [Units.val_mul,sub_mul,mul_sub,mul_one,one_mul]
    abel
  intro i j hij
  rw [he,Matrix.add_apply,Matrix.add_apply,ha i j hij,hd i j hij,add_zero,add_zero,
    mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases le_total (b.block k) (b.block i) with h | h
  · rw [ha i k h,zero_mul]
  · rw [hd k j (hij.trans h),mul_zero]

theorem mul {u v : Point K n} (hu : b.member u) (hv : b.member v) : b.member (u*v) :=
  ⟨b.product hu.1 hv.1,b.product hu.2 hv.2⟩

theorem includes (z : Points b.start K) : b.member (push b.start z) :=
  ⟨b.rectangular (in_radical b.start z).1,b.rectangular (in_radical b.start z).2⟩

/-- The first columns of the inverse are fixed, too. -/
def fixes (a : GL (Ix.{u} n) R) : Prop :=
  ∀ j ∈ b.start, ∀ i, a.val i j = (1 : Matrix _ _ R) i j

theorem fixed (ha : b.upper a) : b.fixes a :=
  fun j hj i ↦ sub_eq_zero.mp (ha i j (le_trans (le_of_eq hj) (Nat.zero_le _)))

theorem inv_fixed (ha : b.fixes a) : b.fixes a⁻¹ := by
  intro j hj i
  have he : (a⁻¹.val * (1 : Matrix (Ix.{u} n) (Ix.{u} n) R)) i j = (a⁻¹.val * a.val) i j := by
    rw [mul_apply,mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ha j hj k]
  rwa [mul_one,Units.inv_mul] at he

theorem conjugate (ha : b.fixes a) (hd : OffBlock b.start d) :
    OffBlock b.start (a*d*a⁻¹) := by
  have he : (a*d*a⁻¹).val - 1 = a.val * (d.val-1) * a⁻¹.val := by
    rw [Units.val_mul,Units.val_mul,mul_sub,mul_one,sub_mul,Units.mul_inv]
  have hv : ∀ i j, (i ∉ b.start ∨ j ∈ b.start) → (a.val * (d.val-1)) i j = 0 := by
    intro i j hij
    rw [mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases hij with hi | hj
    · by_cases hk : k ∈ b.start
      · have hik : i ≠ k := fun h ↦ hi (h ▸ hk)
        rw [ha k hk i,Matrix.one_apply_ne hik,zero_mul]
      · rw [hd k j (.inl hk),mul_zero]
    · rw [hd k j (.inr hj),mul_zero]
  intro i j hij
  rw [he,mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases hij with hi | hj
  · rw [hv i k (.inl hi),zero_mul]
  · by_cases hk : k = j
    · subst k
      rw [hv i j (.inr hj),zero_mul]
    rw [b.inv_fixed ha j hj k,Matrix.one_apply_ne hk,mul_zero]

theorem normal {u v : Point K n} (hu : b.member u) (hv : Radical b.start v) :
    Radical b.start (u*v*u⁻¹) :=
  ⟨b.conjugate (b.fixed hu.1) hv.1,b.conjugate (b.fixed hu.2) hv.2⟩

theorem normal_inv {u v : Point K n} (hu : b.member u) (hv : Radical b.start v) :
    Radical b.start (u⁻¹*v*u) := by
  have he : Radical b.start (u⁻¹*v*(u⁻¹)⁻¹) :=
    ⟨b.conjugate (b.inv_fixed (b.fixed hu.1)) hv.1,
      b.conjugate (b.inv_fixed (b.fixed hu.2)) hv.2⟩
  rwa [inv_inv] at he

end Flag

end FlagRadical
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- CountableAdelicBoxes
section



/-! # Second countability of the rectangular adelic quotients -/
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

open TopologicalSpace Topology Uniformity AdditiveBox

theorem local_countable (v : Place K) : SecondCountableTopology (FiniteUnits.integers v) := by
  letI : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  letI : Countable (WithVal ((spectrum v).valuation K)) :=
    (WithVal.equiv ((spectrum v).valuation K)).injective.countable
  haveI : Countable LocalIntegers.Valuesˣ :=
    ((WithZero.unitsWithZeroEquiv : LocalIntegers.Valuesˣ ≃* Multiplicative ℤ).toEquiv.trans
      Multiplicative.toAdd).injective.countable
  haveI : (𝓤 (fieldAt v)).IsCountablyGenerated :=
    (Valued.hasBasis_uniformity (fieldAt v) LocalIntegers.Values).isCountablyGenerated
  haveI : SeparableSpace (fieldAt v) := by
    change SeparableSpace (UniformSpace.Completion (WithVal ((spectrum v).valuation K)))
    infer_instance
  letI : SecondCountableTopology (fieldAt v) := UniformSpace.secondCountable_of_separable (fieldAt v)
  exact IsEmbedding.subtypeVal.secondCountableTopology

theorem countable_cover {G I H : Type u} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [Countable I] [TopologicalSpace H] [SecondCountableTopology H]
    {w : H → G} (hw : IsOpenEmbedding w) (d : I → G)
    (h : ∀ y : G, ∃ i, y - d i ∈ Set.range w) : SecondCountableTopology G := by
  let e (i : I) : H → G := (Homeomorph.addRight (d i)) ∘ w
  have he (i : I) : IsOpenEmbedding (e i) :=
    (Homeomorph.addRight (d i)).isOpenEmbedding.comp hw
  haveI (i : I) : SecondCountableTopology (Set.range (e i)) :=
    (he i).toIsEmbedding.toHomeomorph.symm.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U:=fun i ↦ Set.range (e i))
    (fun i ↦ (he i).isOpen_range)
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨i,z,hz⟩ := h y
  exact Set.mem_iUnion.mpr ⟨i,z,show w z + d i = y by rw [hz,sub_add_cancel]⟩

theorem finite_part (K : Type u) [Field K] [NumberField K] :
    SecondCountableTopology (CuspidalModel.FiniteRing K) := by
  haveI : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  haveI := countable_places K
  haveI := fun v : Place K ↦ local_countable v
  apply countable_cover (FiniteUnits.inclusion_open K) (adele K)
  intro t
  obtain ⟨a,ha⟩ := mod_integers t
  exact ⟨a,integral_range _ ha⟩

theorem points_countable (s : Set (Ix.{u} n)) (K : Type u) [Field K] [NumberField K] :
    SecondCountableTopology (Points s K) := by
  haveI := finite_part K
  haveI : Countable (Emb K) := inferInstance
  haveI : SecondCountableTopology (realRing K) :=
    (IsEmbedding.subtypeVal (p:=fun y ↦ y ∈ realRing K)).secondCountableTopology
  haveI : Countable (Grid s) := inferInstance
  haveI : SecondCountableTopology (Adeles K) := inferInstance
  change SecondCountableTopology (Grid s → Adeles K)
  infer_instance

theorem quotient_countable (s : Set (Ix.{u} n)) (K : Type u) [Field K] [NumberField K] :
    SecondCountableTopology (QuotientPoints s K) := by
  haveI := points_countable s K
  change SecondCountableTopology (BUFM.VectorQuotient.Space (AdditiveBox.diag K) (Grid s))
  infer_instance

end FlagRadical
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- FlagArithmetic
section



/-! # The adelic and rational groups of an arbitrary flag radical -/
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
open AdditiveBox Topology
variable (b : Flag.{u} n)
variable {R S : Type u} [CommRing R] [CommRing S] {d : GL (Ix.{u} n) R}

theorem upper_one : b.upper (1 : GL (Ix.{u} n) R) := by
  intro i j _
  rw [Units.val_one,sub_self,Matrix.zero_apply]

theorem upper_map (f : R →+* S) (hd : b.upper d) :
    b.upper (GeneralLinearGroup.map f d) := by
  intro i j h
  change f (d.val i j) - (1 : Matrix _ _ S) i j = 0
  have he : d.val i j = (1 : Matrix _ _ R) i j := sub_eq_zero.mp (hd i j h)
  rw [he,Matrix.one_apply,Matrix.one_apply,apply_ite f,map_one,map_zero,sub_self]

theorem upper_inv (hd : b.upper d) : b.upper d⁻¹ := by
  have hh : ∀ m : ℕ, ∀ i j, b.block j = m → b.block j ≤ b.block i →
      (d⁻¹.val - 1) i j = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i j hj hij
      have he : d⁻¹.val - 1 = -(d⁻¹.val * (d.val - 1)) := by
        rw [mul_sub,mul_one,Units.inv_mul,neg_sub]
      rw [he,Matrix.neg_apply,mul_apply,neg_eq_zero]
      apply Finset.sum_eq_zero
      intro k _
      rcases le_or_gt (b.block j) (b.block k) with he | he
      · rw [hd k j he, mul_zero]
      have hi : i ≠ k := fun e ↦ (not_lt.mpr (e ▸ hij : b.block j ≤ b.block k)) he
      have hz : d⁻¹.val i k = (1 : Matrix _ _ R) i k :=
        sub_eq_zero.mp (ih (b.block k) (he.trans_eq hj) i k rfl (he.le.trans hij))
      rw [hz,Matrix.one_apply_ne hi,zero_mul]
  exact fun i j hij ↦ hh _ i j rfl hij

def over (K : Type u) [Field K] [NumberField K] : Subgroup (Point K n) where
  carrier := {u | b.member u}
  one_mem' := ⟨b.upper_one,b.upper_one⟩
  mul_mem' := b.mul
  inv_mem' h := ⟨b.upper_inv h.1,b.upper_inv h.2⟩

def overK (K : Type u) [Field K] : Subgroup (GL (Ix.{u} n) K) where
  carrier := {u | b.upper u}
  one_mem' := b.upper_one
  mul_mem' := b.product
  inv_mem' := b.upper_inv

def diagonalMap (K : Type u) [Field K] [NumberField K] : b.overK K →* b.over K where
  toFun a := ⟨rational a.val,b.upper_map (original K) a.property,
    b.upper_map (adele K) a.property⟩
  map_one' := Subtype.ext (Prod.ext (map_one (GeneralLinearGroup.map (original K)))
    (map_one (GeneralLinearGroup.map (adele K))))
  map_mul' _ _ := Subtype.ext (Prod.ext (map_mul (GeneralLinearGroup.map (original K)) _ _)
    (map_mul (GeneralLinearGroup.map (adele K)) _ _))

abbrev lattice (K : Type u) [Field K] [NumberField K] : Subgroup (b.over K) :=
  (b.diagonalMap K).range

/-- Inversion identifies the left arithmetic quotient with this coset space. -/
abbrev quotient (K : Type u) [Field K] [NumberField K] := (b.over K) ⧸ (b.lattice K)

def project (u : b.over K) : b.quotient K := QuotientGroup.mk u⁻¹

theorem project_continuous (K : Type u) [Field K] [NumberField K] :
    Continuous (b.project (K:=K)) :=
  continuous_quotient_mk'.comp continuous_inv

theorem project_surjective (K : Type u) [Field K] [NumberField K] :
    Function.Surjective (b.project (K:=K)) := by
  intro t
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective t
  exact ⟨u⁻¹,congrArg (QuotientGroup.mk (s:=b.lattice K)) (inv_inv u)⟩

theorem project_eq (u v : b.over K) :
    b.project u = b.project v ↔ ∃ a : b.overK K, b.diagonalMap K a * v = u := by
  rw [project,project,QuotientGroup.eq,inv_inv]
  exact exists_congr fun a ↦ eq_mul_inv_iff_mul_eq

theorem project_left (a : b.overK K) (u : b.over K) :
    b.project (b.diagonalMap K a * u) = b.project u :=
  (b.project_eq _ _).mpr ⟨a,rfl⟩

theorem matrix_countable [TopologicalSpace R] [SecondCountableTopology R] :
    SecondCountableTopology (GL (Ix.{u} n) R) := by
  letI : SecondCountableTopology (Matrix (Ix.{u} n) (Ix.{u} n) R) :=
    inferInstanceAs (SecondCountableTopology (Ix.{u} n → Ix.{u} n → R))
  letI : SecondCountableTopology (MulOpposite (Matrix (Ix.{u} n) (Ix.{u} n) R)) :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

theorem group_countable (K : Type u) [Field K] [NumberField K] :
    SecondCountableTopology (b.over K) := by
  letI := finite_part K
  letI : Countable (Emb K) := inferInstance
  letI : SecondCountableTopology (realRing K) :=
    (IsEmbedding.subtypeVal (p:=fun y ↦ y ∈ realRing K)).secondCountableTopology
  letI : SecondCountableTopology (Factor K n) := matrix_countable
  letI : SecondCountableTopology (FiniteGL K n) := matrix_countable
  letI : SecondCountableTopology (Point K n) := inferInstance
  exact IsEmbedding.subtypeVal.secondCountableTopology

theorem space_countable (K : Type u) [Field K] [NumberField K] :
    SecondCountableTopology (b.quotient K) := by
  letI := b.group_countable K
  infer_instance
end Flag

end FlagRadical
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end
