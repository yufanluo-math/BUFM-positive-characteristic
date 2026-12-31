import JrAutoCentre
import CoreBatch16121


-- JrAutoCentralIdeal
section


/-! # Pulling back the annihilator to the acting center -/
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
theorem pullback_ideal {R C Z : Type u} [Field R] [CommRing C] [CommRing Z]
    [Algebra R C] [Algebra R Z] (f : Z →ₐ[R] C)
    (I : Ideal C) (hI : FiniteDimensional R (C ⧸ I)) :
    ∃ P : Ideal Z, FiniteDimensional R (Z ⧸ P) ∧
      ∀ m : ℕ, ∀ z ∈ P ^ m, f z ∈ I ^ m := by
  let b := (Ideal.Quotient.mkₐ R I).comp f
  let P := RingHom.ker b
  have hf : FiniteDimensional R (Z ⧸ P) := FiniteDimensional.of_injective
    (Ideal.kerLiftAlg b).toLinearMap (Ideal.kerLiftAlg_injective b)
  have hp : Ideal.map f P ≤ I := Ideal.map_le_iff_le_comap.mpr
    fun z hz ↦ show f z ∈ I from Ideal.Quotient.eq_zero_iff_mem.mp (show b z = 0 from hz)
  refine ⟨P,hf,fun m z hz ↦ ?_⟩
  have h := Ideal.mem_map_of_mem f hz
  rw [Ideal.map_pow] at h
  exact (pow_le_pow_left' hp m) h

def centralAlgebra (X : ClassicalSpace K n) {Z : Type u} [CommRing Z]
    [Algebra Coefficient.{u} Z] (ρ : Z →ₐ[Coefficient.{u}] Module.End Coefficient.{u} X.V) :=
  ∀ z, ρ z ∈ enveloping X ∧ (∀ D ∈ enveloping X, Commute (ρ z) D) ∧
    ∀ k, Commute (ρ z) (X.discrete.toMinimal.rotate k)

theorem central_annihilator (X : ClassicalSpace K n)
    {Z : Type u} [CommRing Z] [Algebra Coefficient.{u} Z]
    (ρ : Z →ₐ[Coefficient.{u}] Module.End Coefficient.{u} X.V)
    (h : centralAlgebra X ρ) (I : Ideal (biInvariant X))
    (hI : FiniteDimensional Coefficient.{u} (biInvariant X ⧸ I)) (m : ℕ)
    (V : Submodule Coefficient.{u} X.V)
    (he : ∀ z ∈ I ^ m, ∀ x ∈ V, z.val x = 0) :
    ∃ P : Ideal Z, FiniteDimensional Coefficient.{u} (Z ⧸ P) ∧
      ∀ z ∈ P ^ m, ∀ x ∈ V, ρ z x = 0 := by
  obtain ⟨f,hf⟩ := central_image X ρ h
  obtain ⟨P,hP,hf'⟩ := pullback_ideal f I hI
  refine ⟨P,hP,fun z hz x hx ↦ ?_⟩
  rw [← hf z]
  exact he _ (hf' m z hz) x hx

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.pullback_ideal
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.central_annihilator

end


-- JrAutoBasicOpen
section


/-! # The standard integral subgroup in the finite adelic topology -/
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
open IntegralFamily

theorem integral_open (K : Type u) [Field K] [NumberField K] :
    IsOpen (CuspidalModel.integral K : Set (CuspidalModel.FiniteRing K)) := by
  have h : (CuspidalModel.integral K : Set (CuspidalModel.FiniteRing K)) =
      Set.range (FiniteUnits.inclusion K) := by
    apply Set.Subset.antisymm
    · exact fun x hx ↦ AdditiveBox.integral_range x hx
    rintro _ ⟨x,rfl⟩ v
    exact (integral_entry _ v).mpr (x v).prop
  rw [h]
  exact (FiniteUnits.inclusion_open K).isOpen_range

theorem basic_open (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    IsOpen (FiniteLevel.Basics K n : Set (FiniteGL K n)) := by
  have h : ∀ᶠ g : FiniteGL K n in 𝓝 1,
      ∀ i j, g.val i j ∈ CuspidalModel.integral K := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    apply ((Units.continuous_val.matrix_elem i j).tendsto _).eventually
    apply (integral_open K).mem_nhds
    intro v
    rw [Units.val_one,Matrix.one_apply]
    split
    · exact ⟨1,(map_one _).trans (map_one _).symm⟩
    exact ⟨0,(map_zero _).trans (map_zero _).symm⟩
  apply Subgroup.isOpen_of_mem_nhds (g:=1)
  have hi : Tendsto (fun g : FiniteGL K n ↦ g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa only [inv_one] using (continuous_inv.tendsto (1 : FiniteGL K n))
  filter_upwards [h,hi.eventually h] with g hg hg'
  apply Subgroup.mem_iInf.mpr
  intro v
  change projection v n g ∈ compact v n
  apply BUFM.Isobaric.Chamber.hyp_iff.mpr
  constructor
  · exact fun i j ↦ hg i j v
  rw [← map_inv]
  exact fun i j ↦ hg' i j v

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.integral_open
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.basic_open

end


-- JrAutoProductTopology
section


/-! # Compactness and openness of an arbitrary level in the standard subgroup -/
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
open IntegralFamily

theorem product_topology (L : FiniteLevel K n) (hL : L.product ≤ FiniteLevel.Basics K n) :
    IsOpen (L.product : Set (FiniteGL K n)) ∧ IsCompact (L.product : Set (FiniteGL K n)) := by
  letI : ∀ v : Place K, TopologicalSpace (panel v).F := fun v ↦ (placeTopology v).top
  haveI : ∀ v : Place K, IsTopologicalRing (panel v).F := fun v ↦ (placeTopology v).ring
  haveI : ∀ v : Place K, CompactSpace (compact v n) :=
    fun v ↦ isCompact_iff_compactSpace.mp ((placeTopology v).compact_gl _)
  have hm : Continuous (mat (K:=K) (n:=n)) := by
    refine continuous_matrix fun i j ↦ (FiniteUnits.inclusion_open K).continuous.comp ?_
    apply continuous_pi
    intro v
    apply (intoIntegers_continuous v).comp
    apply continuous_induced_rng.mpr
    exact (Units.continuous_val.comp
      (continuous_subtype_val.comp (continuous_apply v))).matrix_elem i j
  have hj : Continuous (IntegralFamily.join (K:=K) (n:=n)) :=
    Units.continuous_iff.mpr ⟨hm,hm.comp continuous_inv⟩
  have hp (x : IntegralFamily.Family K n) (v : Place K) :
      projection v n (IntegralFamily.join x) = (x v).val := Units.ext (slice x v)
  have hi : Function.Injective (IntegralFamily.join (K:=K) (n:=n)) := by
    intro x y e
    funext v
    exact Subtype.ext ((hp x v).symm.trans ((congrArg (projection v n) e).trans (hp y v)))
  have hr : Set.range (IntegralFamily.join (K:=K) (n:=n)) =
      (FiniteLevel.Basics K n : Set (FiniteGL K n)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      apply Subgroup.mem_iInf.mpr
      intro v
      change projection v n (IntegralFamily.join x) ∈ compact v n
      rw [hp]
      exact (x v).prop
    exact fun x hx ↦ ⟨_,join_projection x (fun v ↦ Subgroup.mem_iInf.mp hx v)⟩
  have hj' : Topology.IsOpenEmbedding (IntegralFamily.join (K:=K) (n:=n)) :=
    ⟨(hj.isClosedEmbedding hi).toIsEmbedding,hr.symm ▸ basic_open K n⟩
  let S := {v : Place K | ¬ L.group v = compact v n}
  haveI : Finite S := (show S.Finite from eventually_cofinite.mp L.outside)
  let A (v : S) := {x : IntegralFamily.Family K n | (x v.val).val ∈ L.group v.val}
  have ho (v : S) : IsOpen (A v) :=
    (L.opened v.val).preimage (continuous_subtype_val.comp (continuous_apply v.val))
  have hc (v : S) : IsClosed (A v) :=
    ((L.group v.val).isClosed_of_isOpen (L.opened v.val)).preimage
      (continuous_subtype_val.comp (continuous_apply v.val))
  have e : (L.product : Set (FiniteGL K n)) = IntegralFamily.join '' (⋂ v : S, A v) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨a,rfl⟩ := (show x ∈ Set.range (IntegralFamily.join (K:=K) (n:=n)) by rw [hr]; exact hL hx)
      refine ⟨a,Set.mem_iInter.mpr fun v ↦ ?_,rfl⟩
      change (a v.val).val ∈ L.group v.val
      rw [← hp]
      exact Subgroup.mem_iInf.mp hx v.val
    rintro _ ⟨x,hx,rfl⟩
    apply Subgroup.mem_iInf.mpr
    intro v
    change projection v n (IntegralFamily.join x) ∈ L.group v
    rw [hp]
    by_cases h : L.group v = compact v n
    · rw [h]
      exact (x v).prop
    exact Set.mem_iInter.mp hx ⟨v,h⟩
  rw [e]
  exact ⟨hj'.isOpenMap _ (isOpen_iInter_of_finite ho),
    (isClosed_iInter hc).isCompact.image hj⟩

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.product_topology

end


-- JrAutoCofinal
section



/-! # Extending a given subgroup to a cofinal system of compact open products -/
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
open TopologicalSpace Topology

/-- A decreasing cofinal basis, indexed from level one by i ↦ i+1,
of compact open products in the standard maximal compact. -/
structure BasisAtFinite (κ : ℕ → FiniteLevel K n) : Prop where
  integral : ∀ i, (κ i).product ≤ FiniteLevel.Basics K n
  opened : ∀ i, IsOpen ((κ i).product : Set (FiniteGL K n))
  compact : ∀ i, IsCompact ((κ i).product : Set (FiniteGL K n))
  decreasing : ∀ i, (κ (i+1)).product ≤ (κ i).product
  cofinal : ∀ U ∈ 𝓝 (1 : FiniteGL K n), ∃ i, ((κ i).product : Set _) ⊆ U
  separates : ∀ x : FiniteGL K n, (∀ i, x ∈ (κ i).product) → x = 1

theorem complete_basis (L : FiniteLevel K n) (hL : L.product ≤ FiniteLevel.Basics K n) :
    ∃ κ : ℕ → FiniteLevel K n, κ 0 = L ∧ BasisAtFinite κ := by
  letI := FlagRadical.finite_part K
  letI : SecondCountableTopology (FiniteGL K n) := FlagRadical.Flag.matrix_countable
  obtain ⟨U,hU⟩ := (𝓝 (1 : FiniteGL K n)).exists_antitone_basis
  choose P hP using fun i ↦ IntegralFamily.basis (U i) (hU.mem i)
  let κ : ℕ → FiniteLevel K n := Nat.rec L (fun i A ↦ meet A (P i))
  have down (i : ℕ) : (κ (i+1)).product ≤ (κ i).product :=
    fun _ hg ↦ (mem_meet (J:=κ i) (L:=P i) hg).1
  have incl (i : ℕ) : (κ i).product ≤ FiniteLevel.Basics K n := by
    induction i with
    | zero => exact hL
    | succ i hi => exact (down i).trans hi
  have cofinal (V : Set (FiniteGL K n)) (hV : V ∈ 𝓝 1) :
      ∃ i, ((κ i).product : Set _) ⊆ V := by
    obtain ⟨i,hi⟩ := hU.mem_iff.mp hV
    exact ⟨i+1,fun g hg ↦ hi (hP i g (mem_meet (J:=κ i) (L:=P i) hg).2)⟩
  refine ⟨κ,rfl,incl,fun i ↦ (product_topology _ (incl i)).1,
    fun i ↦ (product_topology _ (incl i)).2,down,cofinal,?_⟩
  intro x hx
  by_contra hn
  obtain ⟨i,hi⟩ := cofinal {x}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm hn))
  exact hi (hx i) rfl

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.complete_basis

end


-- JrAutoGrobnerZunar
section


/-! # Grobner–Žunar admissibility at finite level and adelic compact types -/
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
open CompactMultiplicity

/-- The center acts simultaneously on the classical modules. At a
fixed finite level and a fixed ideal power, use the admissibility of
the smooth automorphic forms of uniform moderate growth (here d = 0),
restricted to their submodules. The group at infinity alone acts on
the level spaces. -/
def GrobnerZunar.{a} : Prop :=
  ∀ {F : Type a} [Field F] [NumberField F] {r : ℕ}, 1 < r →
    ∃ (Z : Type a) (_ : CommRing Z) (_ : Algebra Coefficient.{a} Z)
      (ρ : ∀ X : ClassicalSpace F r, Z →ₐ[Coefficient.{a}] Module.End Coefficient.{a} X.V),
      (∀ X, centralAlgebra X (ρ X)) ∧
      ∀ κ : ℕ → FiniteLevel F r, BasisAtFinite κ → ∀ (i : ℕ) (I : Ideal Z),
        FiniteDimensional Coefficient.{a} (Z ⧸ I) →
        ∀ X : ClassicalSpace F r, X.Smooth →
        (∀ D ∈ enveloping X, ∀ x ∈ atLevel X (κ i),
          D x ∈ atLevel X (κ i) ∧
          ∃ B : ℝ, ∀ g : Point F r, ‖(value (D x).val g).down‖ ≤ B) →
        (∀ z ∈ I ^ (i+1), ∀ x ∈ atLevel X (κ i), ρ X z x = 0) →
          onSimple (arch_eval X (κ i)) arch_right (fun f ↦ Continuous fun j ↦ (f j).down)

theorem GrobnerZunar.admissible (H : GrobnerZunar.{u}) (X : ClassicalSpace K n)
    (hn : 1 < n) (hs : X.Smooth) (hb : X.UniformBounds) (hi : X.commonIdeal) :
    ArchAdmissible X := by
  obtain ⟨Z,m,a,ρ,hρ,h⟩ := H (F:=K) hn
  letI := m
  letI := a
  obtain ⟨I,hI,he⟩ := central_ideal X hi
  intro L hL
  obtain ⟨κ,hk,hκ⟩ := complete_basis L hL
  obtain ⟨P,hP,hp⟩ := central_annihilator X (ρ X) (hρ X) I hI (0+1) (atLevel X (κ 0))
    (fun z hz x _ ↦ he (0+1) (Nat.succ_ne_zero _) z hz x)
  rw [← hk]
  exact h κ hκ 0 P hP X hs (fun D hd x hx ↦
    ⟨fixed_under_enveloping X _ D hd x hx,images_bounded X hb D x⟩) hp

theorem GrobnerZunar.types (H : GrobnerZunar.{u}) (X : ClassicalSpace K n)
    (hn : 1 < n) (hs : X.Smooth) (hb : X.UniformBounds) (hi : X.commonIdeal) :
    CompactFamily.finiteAtType X :=
  (H.admissible X hn hs hb hi).types

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.GrobnerZunar.admissible
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.GrobnerZunar.types

end


-- JrAutoProductGroup
section


/-! # The two rational involutions of GL times the multiplicative group -/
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
namespace Duality
universe v w
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
  {R : Type u} [CommRing R] {S : Type w} [CommRing S]

abbrev Pair (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R] := GL ι R × Rˣ

def centre (ι : Type v) [Fintype ι] [DecidableEq ι] : Rˣ →* GL ι R :=
  Units.map (Matrix.scalar ι).toMonoidHom

theorem central (z : Rˣ) (g : GL ι R) : g * centre ι z = centre ι z * g := by
  apply Units.ext
  exact (Matrix.scalar_commute z.val (fun _ ↦ Commute.all _ _) g.val).eq.symm

inductive Operation
| fixed
| tensor
| central
deriving DecidableEq

def transpose : Operation → Operation
| .fixed => .fixed
| .tensor => .central
| .central => .tensor

def act (a : Operation) (p : Pair ι R) : Pair ι R :=
  match a with
  | .fixed => p
  | .tensor => (p.1,GeneralLinearGroup.det p.1 / p.2)
  | .central => (centre ι p.2 * p.1,p.2⁻¹)

theorem twice (a : Operation) (p : Pair ι R) : act a (act a p) = p := by
  cases a with
  | fixed => rfl
  | tensor => simp [act]
  | central => simp [act,← mul_assoc]

theorem compose (a : Operation) (p q : Pair ι R) :
    act a (p * q) = act a p * act a q := by
  cases a with
  | fixed => rfl
  | tensor => simp [act,map_mul,div_mul_div_comm]
  | central =>
    simp only [act,Prod.fst_mul,Prod.snd_mul,map_mul,Prod.mk_mul_mk, mul_inv]
    rw [mul_assoc,mul_assoc,← mul_assoc p.1,central, mul_assoc]

def automorphism (a : Operation) : Pair ι R ≃* Pair ι R where
  toFun := act a
  invFun := act a
  left_inv := twice a
  right_inv := twice a
  map_mul' := compose a

def applyRing (f : R →+* S) (p : Pair ι R) : Pair ι S :=
  (GeneralLinearGroup.map f p.1,Units.map f.toMonoidHom p.2)

theorem natural (a : Operation) (f : R →+* S) (p : Pair ι R) :
    act a (applyRing f p) = applyRing f (act a p) := by
  cases a with
  | fixed => rfl
  | tensor =>
    have h : GeneralLinearGroup.det (GeneralLinearGroup.map f p.1) =
        Units.map f.toMonoidHom (GeneralLinearGroup.det p.1) :=
      Units.ext (RingHom.map_det f p.1.val).symm
    simp only [act,applyRing,h,map_div]
  | central =>
    have h : GeneralLinearGroup.map f (centre ι p.2) =
        centre ι (Units.map f.toMonoidHom p.2) := by
      apply Units.ext
      apply Matrix.ext
      intro i j
      change f (Matrix.scalar ι p.2.val i j) = Matrix.scalar ι (f p.2.val) i j
      simp [Matrix.scalar_apply,Matrix.diagonal_apply,apply_ite f]
    simp only [act,applyRing,map_mul,h,map_inv]

def cartan (p : Pair ι R) : Pair ι R := (Hermitian.dual p.1,p.2⁻¹)

theorem commutes_cartan (a : Operation) (p : Pair ι R) :
    act a (cartan p) = cartan (act a p) := by
  cases a with
  | fixed => rfl
  | tensor =>
    have h : GeneralLinearGroup.det (Hermitian.dual p.1) =
        (GeneralLinearGroup.det p.1)⁻¹ := by
      rw [← map_inv]
      exact Units.ext (Matrix.det_transpose _)
    simp [act,cartan,h,div_eq_mul_inv,mul_comm]
  | central =>
    have h : Hermitian.dual (centre ι p.2) = centre ι p.2⁻¹ := by
      rw [map_inv]
      apply Units.ext
      exact Matrix.diagonal_transpose (fun _ : ι ↦ (p.2⁻¹).val)
    simp only [cartan,act,map_mul,h]

end Duality

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.twice
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.natural
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Duality.commutes_cartan

end
