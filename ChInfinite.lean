import CoreBatch18132
import CoreBatch16155
import CoreBatch18142
import CoreBatch19102






/-! # Arithmetic Frobenius in every finite Galois extension of number fields
The cyclic step uses an elementary nonvanishing proof for finite class characters.
The descent uses the integral congruences from ChebCongruence. -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u v
set_option maxHeartbeats 4000000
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

open Rankin

open BUFM.PositiveBG.PrimeSums
namespace DegreeOne
open Primes.IntegralLevels
open scoped NumberField
open IntermediateField


open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NormClasses NormClasses.Fundamental CyclicBound
open Analytic

section
variable [Algebra K L] [IsGalois K L]

theorem hit_artin [IsCyclic (L ≃ₐ[K] L)]
    (d : EveryField.{u}) (hc : commutative K L) {r : classes K →* (L ≃ₐ[K] L)}
    (hr : IsLocallyConstant r) (hr' : Function.Surjective r) (hk : r.ker = classNorm K L)
    (t : L ≃ₐ[K] L) (P : Place K → Prop) (hp : ∀ᶠ v in Filter.cofinite, P v) :
    ∃ v : Place K, P v ∧ r (atPrimeClass v) = t ∧ (Primes.norm v).Prime := by
  letI : CommGroup (L ≃ₐ[K] L) := IsCyclic.commGroup
  obtain ⟨U,hU⟩ := finite_support hr
  let B := eventually_cofinite.mp hp
  let S := U ∪ B.toFinset
  have hs : Supported S r := fun v hv ↦ hU v (fun e ↦ hv (Finset.mem_union_left _ e))
  obtain ⟨T,⟨f⟩⟩ := Analytic.upper d hc (show CyclicBound.Normed L r from ⟨hr,hk⟩)
    (by rw [Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]) S
  obtain ⟨v,hv,hn⟩ := Cheb.hit (ρ:=idealMap r) (S:=S)
    (fun χ hχ ↦ Analytic.regular hr hr' hs hχ (c_unit χ)) f t
  refine ⟨v.val,?_,(at_pid r _).symm.trans hv,hn⟩
  exact Classical.byContradiction (fun h ↦ v.prop
    (Finset.mem_union_right _ (B.mem_toFinset.mpr h)))

theorem cyclic_arithmetic [IsCyclic (L ≃ₐ[K] L)]
    (d : EveryField.{u}) {A : LocalSymbols.{u}} (ha : NormClasses.ClassNormLaw A K)
    (σ : L ≃ₐ[K] L) (P : Place K → Prop) (hp : ∀ᶠ v in Filter.cofinite, P v) :
    ∃ v : Place K, P v ∧ (Primes.norm v).Prime ∧
      ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Ideal.under (𝓞 K) Q = v.val ∧
        ∀ x y : 𝓞 L, (y : L) = σ x → y - x ^ Primes.norm v ∈ Q := by
  let Z := FieldView.choose K L
  have hc : commutative K L := by
    letI : CommGroup (L ≃ₐ[K] L) := IsCyclic.commGroup
    exact fun _ _ ↦ mul_comm _ _
  obtain ⟨r,H,hk⟩ := Fundamental.ClassNormLaw.symbols ha L Z hc
  obtain ⟨v,hv,hh,hn⟩ := hit_artin d hc H.smooth H.onto hk σ⁻¹ P hp
  obtain ⟨w,g,hg,he⟩ := at_prime H v
  rw [hh,inv_inv] at he
  exact ⟨v,hv,hn,_,hg.1.1.comap (contract Z),contract_down Z hg.1,
    fun x y h ↦ contract_frob Z hg x y (by rw [he]; exact h)⟩

end

theorem descended_arithmetic {A : LocalSymbols.{u}} (d : EveryField.{u})
    (ha : ∀ F : Type u, ∀ [Field F] [NumberField F], NormClasses.ClassNormLaw A F)
    {E : Primes.IntegralLevels.Layer K} [FiniteDimensional K E] [IsGalois K E]
    (σ : E ≃ₐ[K] E) (M : IntermediateField K E) [IsCyclic (E ≃ₐ[M] E)]
    (τ : E ≃ₐ[M] E) (ht : ∀ x : E, τ x = σ x) :
    (primesFor E σ).Infinite := by
  intro hn
  haveI := NumberField.of_module_finite K E
  haveI := NumberField.of_module_finite K M
  have hp : ∀ᶠ v : Place M in Filter.cofinite, Reduction.below K v ∉ primesFor E σ := by
    exact Filter.eventually_cofinite.mpr
      (by simpa using (Reduction.above_finite (L:=M) hn))
  obtain ⟨v,hv,hp',Q,hQ,he,h⟩ := cyclic_arithmetic d (ha M) τ _ hp
  apply hv
  refine ⟨Q,hQ,?_,fun x ↦ ?_⟩
  · change Q.comap (algebraMap (𝓞 K) (𝓞 E)) =
      v.val.comap (algebraMap (𝓞 K) (𝓞 M))
    rw [← he,IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 M) (𝓞 E)]
    rfl
  · rw [prime_down K v hp']
    apply h
    rw [ht]
    exact algebraMap_galRestrict_apply (𝓞 K) σ x

theorem all_primes_arithmetic {A : LocalSymbols.{u}} (d : EveryField.{u})
    (ha : ∀ F : Type u, ∀ [Field F] [NumberField F], NormClasses.ClassNormLaw A F)
    (K : Type u) [Field K] [NumberField K] : InfiniteFrobenius K := by
  intro E _ _ σ
  let M := fixedField (Subgroup.zpowers σ)
  have he : M.fixingSubgroup = Subgroup.zpowers σ :=
    fixingSubgroup_fixedField (Subgroup.zpowers σ)
  haveI : IsCyclic M.fixingSubgroup := 
    M.fixingSubgroup.isCyclic_iff_exists_zpowers_eq_top.mpr ⟨σ,he.symm⟩
  haveI : IsCyclic (E ≃ₐ[M] E) :=
    isCyclic_of_surjective M.fixingSubgroupEquiv M.fixingSubgroupEquiv.surjective
  have hmem : σ ∈ M.fixingSubgroup := he.symm ▸ Subgroup.mem_zpowers σ
  exact descended_arithmetic d ha σ M (M.fixingSubgroupEquiv ⟨σ,hmem⟩) (fun _ ↦ rfl)


theorem unconditional (K : Type u) [Field K] [NumberField K] : InfiniteFrobenius K :=
  let d := Single.normalizedSymbols.complete.every
  all_primes_arithmetic d (NormClasses.FiniteArtin.toGlobal d (CyclicBound.global_transfer d)) K

end DegreeOne
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


namespace BUFM.Theorem13

theorem chebotarev.{u} (K : Type u) [Field K] [NumberField K] :
    Primes.IntegralLevels.InfiniteFrobenius K :=
  PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.DegreeOne.unconditional K


end BUFM.Theorem13
