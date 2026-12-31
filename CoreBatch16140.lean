import CoreBatch16134
import SpecLawSpectrum
import CoreBatch00243
import CoreBatch16121


-- JrAutoEuler
section



/-! # From the Jacquet–Shalika Euler functions to spherical matrices -/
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

/-- The functions on the disjoint union of the positive prime powers
appearing in Jacquet–Shalika II, §4.1, with the Satake roots listed
with multiplicity. -/
def frobeniusFunction (S : Set (Place K))
    (a : (Sᶜ : Set (Place K)) → Ix.{u} n → ℂ)
    (t : (Sᶜ : Set (Place K)) × {m : ℕ // 0 < m}) : ℂ :=
  ∑ j, a t.1 j ^ t.2.val

def JacquetShalika.{a} : Prop :=
  ∀ {F I : Type a} [Field F] [NumberField F] [Fintype I]
    (d : I → ℕ) (π : ∀ i, IntegralSpace F (d i)),
    (∀ i, Admissibility (π i).minimal) →
    Pairwise (fun i j ↦ ¬ Isomorphic (K:=F) ⟨d i,π i⟩ ⟨d j,π j⟩) →
    ∀ S : Set (Place F), S.Finite →
    ∀ a : ∀ i, (Sᶜ : Set (Place F)) → Ix.{a} (d i) → ℂ,
    (∀ i v, (functions (π i).read).hecke v.val (a i v)) →
    LinearIndependent ℂ (fun i ↦ frobeniusFunction S (a i))

theorem JacquetShalika.matrices (js : JacquetShalika.{u}) : matrixIndependence.{u} := by
  intro F I _ _ _ d π ha hi S hs M hM c hc
  choose a hh he using fun i v ↦ (hM i v).list
  apply Fintype.linearIndependent_iff.mp (js d π ha hi S hs a hh) c
  funext t
  rw [Finset.sum_apply]
  change (∑ i, c i * ∑ j, a i t.1 j ^ t.2.val) = 0
  refine Eq.trans (Finset.sum_congr rfl ?_) (hc t.1 t.2.val t.2.prop)
  intro i _
  letI : Nonempty (Ix.{u} (d i)) := ⟨⟨⟨0,(π i).positive⟩⟩⟩
  exact congrArg (c i * ·) (Patch.eigen_trace (he i t.1) t.2.val).symm

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.JacquetShalika.matrices

end


-- JrAutoConjugateRings
section


/-! # Composition on the actual local integer rings -/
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

abbrev onIntegers (s : K ≃ₐ[ℚ] K) := RingOfIntegers.mapRingEquiv s.toRingEquiv

def onPlaces (s : K ≃ₐ[ℚ] K) : Place K ≃ Place K :=
  letI := s.toRingEquiv.toRingHom.toAlgebra
  placeMap s (fun _ ↦ rfl)

variable {v w z : Place K} {s t : K ≃ₐ[ℚ] K}

theorem onPlaces_iff : onPlaces s v = w ↔ w.val.comap (onIntegers s) = v.val := by
  letI := s.toRingEquiv.toRingHom.toAlgebra
  have hf : ∀ x, s x = algebraMap K K x := fun _ ↦ rfl
  have hm : w.val.comap (onIntegers s) = (Reduction.below K w).val :=
    ideal_over_iso s hf rfl
  rw [hm,← Subtype.ext_iff]
  exact placeMap_spec s hf

theorem onPlaces_comp (e : onPlaces s v = w) (f : onPlaces t w = z) :
    onPlaces (t*s) v = z := by
  rw [onPlaces_iff,← onPlaces_iff.mp e,← onPlaces_iff.mp f]
  rfl

def onCompletion (s : K ≃ₐ[ℚ] K) {v w : Place K} (e : onPlaces s v = w) :
    O w ≃+* O v :=
  letI := s.toRingEquiv.toRingHom.toAlgebra
  CuspidalModel.components s (fun _ ↦ rfl) v w e

theorem onCompletion_spec (e : onPlaces s v = w) (a : 𝓞 K) :
    onCompletion s e (incl w.val (onIntegers s a)) = incl v.val a := by
  letI := s.toRingEquiv.toRingHom.toAlgebra
  have hf : ∀ x, s x = algebraMap K K x := fun _ ↦ rfl
  have h := (completion_over_iso s hf ((placeMap_spec s hf).mp e)).choose_spec a
  exact h

theorem onCompletion_comp (e : onPlaces s v = w) (f : onPlaces t w = z) :
    (onCompletion t f).trans (onCompletion s e) =
      onCompletion (t*s) (onPlaces_comp e f) := by
  letI := (t*s).toRingEquiv.toRingHom.toAlgebra
  apply complete_unique (x:=v) (y:=z)
  · intro a
    change onCompletion s e (onCompletion t f (incl z.val
      (onIntegers t (onIntegers s a)))) = _
    rw [onCompletion_spec,onCompletion_spec]
  exact fun a ↦ onCompletion_spec (onPlaces_comp e f) a

theorem onPlaces_id (v : Place K) : onPlaces 1 v = v := by
  rw [onPlaces_iff]
  rfl

theorem onCompletion_id (v : Place K) :
    onCompletion 1 (onPlaces_id v) = RingEquiv.refl _ := by
  letI := (1 : K ≃ₐ[ℚ] K).toRingEquiv.toRingHom.toAlgebra
  exact complete_unique (x:=v) (y:=v) (fun a ↦ onCompletion_spec (onPlaces_id v) a)
    (fun _ ↦ rfl)

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.onPlaces_comp
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.onCompletion_comp
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.onCompletion_id

end


-- JrAutoConjugatePoints
section


/-! # Composition of field changes on both adelic factors -/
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

variable {v w z : Place K} {s t : K ≃ₐ[ℚ] K}

theorem fractions_comp (r : O w ≃+* O v) (j : O z ≃+* O w)
    (a : FractionRing (O z)) :
    fractions (v:=v) (w:=z) (j.trans r) a =
      fractions (v:=v) (w:=w) r (fractions (v:=w) (w:=z) j a) := by
  obtain ⟨b,c,_,rfl⟩ := IsFractionRing.div_surjective (A:=O z) a
  simp only [map_div₀]
  have unit (x : O z) :
      fractions (v:=v) (w:=z) (j.trans r) (algebraMap _ (FractionRing (O z)) x) =
      fractions (v:=v) (w:=w) r (fractions (v:=w) (w:=z) j (algebraMap _ (FractionRing (O z)) x)) := by
    let h := IsFractionRing.ringEquivOfRingEquiv_algebraMap
      (K:=FractionRing (O z)) (L:=FractionRing (O v)) (j.trans r) x
    let h' := IsFractionRing.ringEquivOfRingEquiv_algebraMap
      (K:=FractionRing (O z)) (L:=FractionRing (O w)) j x
    let h'' := IsFractionRing.ringEquivOfRingEquiv_algebraMap
      (K:=FractionRing (O w)) (L:=FractionRing (O v)) r (j x)
    exact h.trans ((congrArg (fractions (v:=v) (w:=w) r) h').trans h'').symm
  exact congrArg₂ (· / ·) (unit b) (unit c)

theorem fractions_id (a : FractionRing (O v)) :
    fractions (v:=v) (w:=v) (RingEquiv.refl _) a = a := by
  obtain ⟨b,c,_,rfl⟩ := IsFractionRing.div_surjective (A:=O v) a
  simp only [map_div₀]
  have h (x : O v) := IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (K:=FractionRing (O v)) (L:=FractionRing (O v)) (RingEquiv.refl (O v)) x
  exact congrArg₂ (· / ·) (h b) (h c)

def onAdeles (s : K ≃ₐ[ℚ] K) :
    FiniteAdeleRing (𝓞 K) K ≃+* FiniteAdeleRing (𝓞 K) K :=
  pullEquiv (onPlaces s) (fun _ _ f ↦ onCompletion s f)

theorem onAdeles_at (x : FiniteAdeleRing (𝓞 K) K) (e : onPlaces s v = w) :
    atPlace v (onAdeles s x) =
      fractions (v:=v) (w:=w) (onCompletion s e) (atPlace w x) :=
  pull_value (fun _ _ f ↦ onCompletion s f) x e

theorem onAdeles_comp (s t : K ≃ₐ[ℚ] K) (x : FiniteAdeleRing (𝓞 K) K) :
    onAdeles (t*s) x = onAdeles s (onAdeles t x) := by
  apply determine
  intro v
  have e : onPlaces s v = onPlaces s v := rfl
  have f : onPlaces t (onPlaces s v) = onPlaces t (onPlaces s v) := rfl
  rw [onAdeles_at x (onPlaces_comp e f),onAdeles_at _ e,onAdeles_at _ f,
    ← onCompletion_comp,fractions_comp]

theorem onAdeles_id (x : FiniteAdeleRing (𝓞 K) K) :
    onAdeles (K:=K) 1 x = x := by
  apply determine
  intro v
  rw [onAdeles_at x (onPlaces_id v),onCompletion_id,fractions_id]

def atAut (s : K ≃ₐ[ℚ] K) : Change K K n :=
  letI := s.toRingEquiv.toRingHom.toAlgebra
  Change.isomorphism s (fun _ ↦ rfl)

theorem finite_comp (s t : K ≃ₐ[ℚ] K) (g : FiniteGL K n) :
    (atAut (t*s)).fin g = (atAut s).fin ((atAut t).fin g) := by
  apply Units.ext
  exact Matrix.ext fun i j ↦ onAdeles_comp s t (g.val i j)

theorem finite_id (g : FiniteGL K n) : (atAut 1).fin g = g := by
  apply Units.ext
  exact Matrix.ext fun i j ↦ onAdeles_id (g.val i j)

theorem arch_comp (s t : K ≃ₐ[ℚ] K) (g : Factor K n) :
    (atAut (t*s)).arch g = (atAut s).arch ((atAut t).arch g) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  funext u
  rfl

theorem arch_id (g : Factor K n) : (atAut 1).arch g = g := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  funext u
  rfl

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.finite_comp
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.finite_id
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.arch_comp
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.arch_id

end


-- JrAutoInfinity
section


/-! # Extracting the archimedean characters from one Weil representation -/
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

/-- Restriction of the archimedean parameter to the complex Weil group.
The rank-one part is already fixed by class field theory. -/
structure InfinityData.{a} where
  component : ∀ {F : Type a} [Field F] [NumberField F] {r : ℕ}, 1 < r →
    ∀ X : IntegralSpace F r, OnUnitarySpectrum X.read → InfinitePlace F → ArchParameter r

namespace InfinityData
variable (A : InfinityData.{u})

def characters : HigherCharacters.{u} where
  component hn X hx v := (A.component hn X hx v).terms

def system : ArchAtPlace.System.{u} where
  localAt {_F} _ _ {r} X hx v :=
    if hr : 1 < r then A.component hr X hx v else A.characters.all.system.localAt X hx v

theorem sum (X : IntegralSpace K n) (hx : OnUnitarySpectrum X.read)
    (v : InfinitePlace K) (w : ℂˣ) :
    (∑ i, A.characters.all.row X hx v i w) = (A.system.localAt X hx v).trace w := by
  by_cases hn : 1 < n
  · rw [A.characters.high hn]
    simp only [system,dif_pos hn]
    exact (A.component hn X hx v).sum w
  simp only [system,dif_neg hn]
  exact ((A.characters.all.atPlace X hx v).trace w).symm

theorem oriented (X : IntegralSpace K n) (hx : OnUnitarySpectrum X.read)
    (s : Emb K) (w : ℂˣ) :
    (∑ i, A.characters.all.oriented X hx s i w) =
      (A.system.embeddings.parameters X.read hx s).trace w :=
  A.sum X hx (site s) (orient s w)

theorem prod (hn : 1 < n) (X : IntegralSpace K n) (hx : OnUnitarySpectrum X.read)
    (v : InfinitePlace K) (w : ℂˣ) :
    (∏ i, A.characters.row hn X hx v i w) =
      LinearMap.det ((A.component hn X hx v).act w) :=
  (A.component hn X hx v).product w

end InfinityData

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.InfinityData.sum
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.InfinityData.oriented
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.InfinityData.prod

end


-- JrAutoBlocks
section



/-! # Euler polynomials of arbitrary sums of local constituents -/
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

section
variable {I α β : Type u} [Fintype I] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]

theorem charpoly_blocks [DecidableEq I] (M : I → Matrix β β ℂ) :
    (blockDiagonal' M).charpoly = ∏ i, (M i).charpoly := by
  letI := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  have hb := blockTriangular_blockDiagonal' M
  rw [charpoly,hb.charmatrix.det_fintype]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let f := fun b : β ↦ (⟨⟨i,b⟩,rfl⟩ : {x : Σ _ : I, β // x.fst = i})
  let e := Equiv.ofBijective f ⟨fun x y h ↦ eq_of_heq
    (Sigma.mk.inj (congrArg Subtype.val h)).2, by rintro ⟨⟨k,b⟩,rfl⟩; exact ⟨b,rfl⟩⟩
  rw [← charmatrix_toSquareBlock,← charpoly,← Isobaric.charpoly_submatrix e]
  congr 1
  exact Matrix.ext fun j k ↦ blockDiagonal'_apply_eq M i j k

omit [Fintype β] [Fintype I] [DecidableEq β] in
theorem charpoly_linear (M : Matrix α α ℂ) : (toLin' M).charpoly = M.charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℂ α),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

theorem charpoly_direct (M : Matrix α α ℂ) (N : I → Matrix β β ℂ)
    (e : (α → ℂ) ≃ₗ[ℂ] (I → β → ℂ))
    (h : ∀ x i, e (M *ᵥ x) i = N i *ᵥ e x i) :
    M.charpoly = ∏ i, (N i).charpoly := by
  let f := e.trans (LinearEquiv.piCurry ℂ (κ:=fun _ : I ↦ β) fun _ _ ↦ ℂ).symm
  have he : f.conj (toLin' M) = toLin' (blockDiagonal' N) := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := f.surjective v
    rw [LinearEquiv.conj_apply_apply,f.symm_apply_apply,toLin'_apply,toLin'_apply]
    funext ⟨i,j₀⟩
    change e (M *ᵥ x) i j₀ = (blockDiagonal' N *ᵥ f x) ⟨i,j₀⟩
    rw [h]
    simp [mulVec,dotProduct,Fintype.sum_sigma,blockDiagonal'_apply]
    rfl
  rw [← charpoly_blocks N,← charpoly_linear,← charpoly_linear (blockDiagonal' N),
    ← he,LinearEquiv.charpoly_conj]
end

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.charpoly_direct

end


-- JrAutoStabilizers
section


/-! # Prime-order stabilizers of the given cuspidal spaces -/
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

variable (X : ClassicalSpace K n)

theorem conjugate_comp (s t : K ≃ₐ[ℚ] K) :
    conjugate (conjugate X s) t = conjugate X (t*s) := by
  have h (x : Form K n) : (atAut t).pullback ((atAut s).pullback x) =
      (atAut (t*s)).pullback x := by
    funext g b
    change 1 * (1 * x ((atAut s).arch ((atAut t).arch g))
      ((atAut s).fin ((atAut t).fin b))) = 1 * x ((atAut (t*s)).arch g) ((atAut (t*s)).fin b)
    rw [finite_comp,arch_comp,one_mul]
  apply equal_spaces
  change (atAut t).image ((atAut s).image X.V) = (atAut (t*s)).image X.V
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(h x).symm⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨(atAut s).pullback x,⟨x,hx,rfl⟩,h x⟩

theorem conjugate_id : conjugate X 1 = X := by
  have h (x : Form K n) : (atAut 1).pullback x = x := by
    funext g b
    change 1 * x ((atAut 1).arch g) ((atAut 1).fin b) = x g b
    rw [finite_id,arch_id,one_mul]
  apply equal_spaces
  change (atAut 1).image X.V = X.V
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    change (atAut 1).pullback x ∈ X.V
    rwa [h]
  exact fun x hx ↦ ⟨x,hx,h x⟩


def cuspStabilizer (L : Type u) [Field L] [NumberField L] [Algebra L K]
    (X : ClassicalSpace K n) : Subgroup (K ≃ₐ[L] K) where
  carrier := {s | conjugate X (s.restrictScalars ℚ) = X}
  one_mem' := conjugate_id X
  mul_mem' := by
    intro s t hs ht
    change conjugate X (s.restrictScalars ℚ * t.restrictScalars ℚ) = X
    rw [← conjugate_comp,show conjugate X (t.restrictScalars ℚ) = X from ht]
    exact hs
  inv_mem' := by
    intro s hs
    have h := conjugate_comp X (s.restrictScalars ℚ) (s.restrictScalars ℚ)⁻¹
    rw [show conjugate X (s.restrictScalars ℚ) = X from hs,inv_mul_cancel,conjugate_id] at h
    exact h

theorem class_refl (π : IntegralSpace K n) :
    Isomorphic (K:=K) ⟨n,π⟩ ⟨n,π⟩ :=
  ⟨n,π,π,rfl,rfl,LinearEquiv.refl _ _,⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩⟩

variable [Algebra K L] [IsGalois K L]

theorem noSelfTwist (hp : (finrank K L).Prime) (π : IntegralSpace K n)
    (hm : movesByCharacter L π) : noNormTwist L π.read := by
  obtain ⟨D,_,hd,h⟩ := hm
  apply norm_test hp D hd
  intro he
  apply h
  rw [he]
  exact class_refl π

theorem stabilizer_bot (hp : (finrank K L).Prime) (π : IntegralSpace L n)
    (hm : movesByConjugation K π) : cuspStabilizer K π.read = ⊥ := by
  haveI : Fact (Nat.card (L ≃ₐ[K] L)).Prime :=
    ⟨by rw [Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]; exact hp⟩
  rcases (cuspStabilizer K π.read).eq_bot_or_eq_top_of_prime_card with h | h
  · exact h
  obtain ⟨s,_,hs⟩ := hm
  have he : conjugate π.read (s.restrictScalars ℚ) = π.read :=
    show s ∈ cuspStabilizer K π.read from h.symm ▸ Subgroup.mem_top s
  apply False.elim
  apply hs
  rw [he]
  exact class_refl π

theorem nonisomorphic_twists {Z : UnitaryParameters.{u}} (U : Z.Laws)
    (m : multiplicityOne.{u}) (hp : (finrank K L).Prime)
    (π : IntegralSpace K n) (hm : movesByCharacter L π)
    (D : ClassChar K) (hn : ∀ (a : Idelic K) (b : Idelic L), NormOf a b → D.full a = 1)
    (h : Isomorphic (K:=K) ⟨n,ClassicalSpace.ordinary (π.read.twist D)⟩ ⟨n,π⟩) :
    D.full = 1 :=
  noSelfTwist hp π hm D hn (sameSpace (X:=π.read.twist D) (Y:=π.read) U m h)

theorem nonisomorphic_conjugates {Z : UnitaryParameters.{u}} (U : Z.Laws)
    (m : multiplicityOne.{u}) (hp : (finrank K L).Prime)
    (π : IntegralSpace L n) (hm : movesByConjugation K π) :
    Pairwise fun a b : L ≃ₐ[K] L ↦ ¬ Isomorphic (K:=L)
      ⟨n,(conjugate π.read (a.restrictScalars ℚ)).ordinary⟩
      ⟨n,(conjugate π.read (b.restrictScalars ℚ)).ordinary⟩ := by
  intro a b hne h
  have hs := sameSpace (X:=conjugate π.read (a.restrictScalars ℚ))
    (Y:=conjugate π.read (b.restrictScalars ℚ)) U m h
  have hi : b⁻¹*a ∈ cuspStabilizer K π.read := by
    change conjugate π.read ((b.restrictScalars ℚ)⁻¹ * a.restrictScalars ℚ) = π.read
    rw [← conjugate_comp,hs,conjugate_comp,inv_mul_cancel,conjugate_id]
  rw [stabilizer_bot hp π hm,Subgroup.mem_bot] at hi
  exact hne (inv_mul_eq_one.mp hi).symm

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.conjugate_comp
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.noSelfTwist
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.stabilizer_bot
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.nonisomorphic_twists
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.nonisomorphic_conjugates

end


-- JrAutoBaseChange
section



/-! # Local parameter restriction and the two common scalar tests -/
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

variable {I : Type u} [Fintype I] [Algebra K L] {m : ℕ}

/-- The Frobenius at w acts on a restricted unramified parameter by
the residue-degree power. A single intertwiner compares it with the
direct sum of the upper local parameters. -/
def FrobeniusRestriction (X : IntegralSpace L n) (Y : IntegralSpace K m)
    (g : I → L ≃ₐ[K] L) (w : Place L) : Prop :=
  ∃ (M : ParameterMatrix.{u} m) (N : I → ParameterMatrix.{u} n),
    spherical Y.read (Reduction.below K w) M ∧
    (∀ i, spherical X.read (Conjugation.moved (g i).symm.toRingEquiv w) (N i)) ∧
    ∃ e : (Ix.{u} m → ℂ) ≃ₗ[ℂ] (I → Ix.{u} n → ℂ),
      ∀ x i, e ((M.val ^ residuePower K w) *ᵥ x) i = (N i).val *ᵥ e x i

/-- The two local consequences of strong base change needed for any
orbit length. The upper constituent and its lower lift are fixed in
both fields of the structure. -/
structure BaseChanged (A : InfinityData.{u}) (X : IntegralSpace L n) (Y : IntegralSpace K m)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read)
    (g : I → L ≃ₐ[K] L) : Prop where
  finite : ∀ᶠ w in cofinite, FrobeniusRestriction X Y g w
  infinity : ∀ v : InfinitePlace L,
    ∃ e : Columns m ≃ₗ[ℂ] (I → Columns n),
      ∀ (z : ℂˣ) (x : Columns m) (i : I), e ((A.system.embeddings.parameters Y.read hy
        ((base v).comp (IsScalarTower.toAlgHom ℚ K L))).act z x) i =
        (A.system.embeddings.parameters X.read hx
          ((base v).comp ((g i).restrictScalars ℚ).toAlgHom)).act z (e x i)

variable {A : InfinityData.{u}} {X : IntegralSpace L n} {Y : IntegralSpace K m}
    {hx : OnUnitarySpectrum X.read} {hy : OnUnitarySpectrum Y.read}
    {g : I → L ≃ₐ[K] L}

theorem BaseChanged.euler (h : BaseChanged A X Y hx hy g) :
    ∀ᶠ w : Place L in cofinite,
      ∃ (M : ParameterMatrix.{u} m) (N : I → ParameterMatrix.{u} n),
        spherical Y.read (Reduction.below K w) M ∧
        (∀ i, spherical X.read (Conjugation.moved (g i).symm.toRingEquiv w) (N i)) ∧
        (M.val ^ residuePower K w).charpoly = ∏ i, (N i).val.charpoly := by
  filter_upwards [h.finite] with w hw
  obtain ⟨M,N,hm,hn,e,he⟩ := hw
  exact ⟨M,N,hm,hn,charpoly_direct _ (fun i ↦ (N i).val) e he⟩

theorem BaseChanged.infinite (h : BaseChanged A X Y hx hy g)
    (v : InfinitePlace L) (z : ℂˣ) :
    (∑ j, A.characters.all.oriented Y hy ((base v).comp (IsScalarTower.toAlgHom ℚ K L)) j z) =
    ∑ i, ∑ j, A.characters.all.oriented X hx
      ((base v).comp ((g i).restrictScalars ℚ).toAlgHom) j z := by
  obtain ⟨e,he⟩ := h.infinity v
  simp only [A.oriented]
  exact BUFM.ArchOrbit.orbit e _ (fun i ↦ (A.system.embeddings.parameters X.read hx
    ((base v).comp ((g i).restrictScalars ℚ).toAlgHom)).act z) (he z)

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.BaseChanged.euler
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.BaseChanged.infinite

end


-- JrAutoFibres
section


/-! # From a local direct sum to the counted orbit tests -/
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
variable [Algebra K L] {A : InfinityData.{u}} {X : IntegralSpace L n}
    {Y : IntegralSpace K n} {hx : OnUnitarySpectrum X.read} {hy : OnUnitarySpectrum Y.read}

theorem BaseChanged.single (h : BaseChanged A X Y hx hy (fun _ : PUnit.{u+1} ↦ 1)) :
    (∀ᶠ w in cofinite, powerAt Y.read X.read w) ∧
    restrictionSums A.characters.all Y X hy hx := by
  constructor
  · filter_upwards [h.euler] with w hw
    obtain ⟨M,N,hm,hn,e⟩ := hw
    rw [Fintype.prod_unique] at e
    exact ⟨M,N default,hm,hn default,e.symm⟩
  intro v z
  have e := h.infinite v z
  conv_rhs at e => rw [Fintype.sum_unique]
  refine e.trans ?_
  change (∑ i, A.characters.all.oriented X hx (base v) i z) = _
  rw [A.oriented,A.sum,ArchAtPlace.System.at_base]

variable [IsGalois K L] {m : ℕ} {T : IntegralSpace K m} {ht : OnUnitarySpectrum T.read}

theorem BaseChanged.full (h : BaseChanged A X T hx ht (fun a : L ≃ₐ[K] L ↦ a)) :
    orbitSums A.characters.all X T hx ht ∧ (∀ᶠ w in cofinite, productPolynomial X.read T.read w) :=
  ⟨h.infinite,h.euler⟩

theorem trivial_decomposition {v : Place K} (h : Nat.card (Fibre L v) = finrank K L)
    (x : Fibre L v) (g : L ≃ₐ[K] L) (hg : Conjugation.moved g.symm.toRingEquiv x.val = x.val) :
    g = 1 := by
  haveI := Nat.finite_of_card_ne_zero (h.trans_ne Module.finrank_pos.ne')
  letI := Fintype.ofFinite (Fibre L v)
  rw [Nat.card_eq_fintype_card] at h
  have hb := (Fintype.bijective_iff_surjective_and_card (CuspOrbit.fibrePrime x)).mpr
    ⟨CuspOrbit.all_primes x,(IsGalois.card_aut_eq_finrank K L).trans h.symm⟩
  exact hb.injective (a₁:=g) (a₂:=1) (Subtype.ext hg)

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.BaseChanged.single
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.BaseChanged.full
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.trivial_decomposition

end


-- JrAutoOrders
section


/-! # The two stabilizers on isomorphism classes -/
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
def trivialCharacter (K : Type u) [Field K] [NumberField K] : ClassChar K :=
  ⟨1,1,continuous_const,continuous_const,fun _ ↦ one_mul _⟩

theorem trivial_twist (π : ClassicalSpace K n) :
    π.twist (trivialCharacter K) = π := by
  have hi (x : Form K n) : (Change.character (trivialCharacter K)).pullback x = x := by
    funext g b
    change ((Units.map complexLift.{u}.toMonoidHom ((1 : ℂˣ) * 1)).val) * x g b = x g b
    rw [mul_one,map_one,Units.val_one,one_mul]
  apply equal_spaces
  change (Change.character (trivialCharacter K)).image π.V = π.V
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    change (Change.character (trivialCharacter K)).pullback x ∈ π.V
    rwa [hi]
  exact fun x hx ↦ ⟨x,hx,hi x⟩

def twistGroup (L : Type u) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (π : IntegralSpace K n) : Set (ClassChar K) :=
  {D | (∀ (a : Idelic K) (b : Idelic L), NormOf a b → D.full a = 1) ∧
    Isomorphic (K:=K) ⟨n,ClassicalSpace.ordinary (π.read.twist D)⟩ ⟨n,π⟩}

def galoisGroup (K : Type u) [Field K] [NumberField K] [Algebra K L]
    (π : IntegralSpace L n) : Set (L ≃ₐ[K] L) :=
  {s | Isomorphic (K:=L) ⟨n,(conjugate π.read (s.restrictScalars ℚ)).ordinary⟩ ⟨n,π⟩}

variable [Algebra K L] [IsGalois K L] {Z : UnitaryParameters.{u}} (U : Z.Laws)
    (m : multiplicityOne.{u}) (hp : (finrank K L).Prime)
include U m hp

theorem delta (π : IntegralSpace K n) (hm : movesByCharacter L π) :
    Nat.card (twistGroup L π) = 1 := by
  have ht (z : Idelic K) : (trivialCharacter K).full z = 1 := mul_one _
  have e : twistGroup L π = {trivialCharacter K} := by
    ext D
    constructor
    · rintro ⟨ha,hb⟩
      have h := nonisomorphic_twists U m hp π hm D ha hb
      exact character_eq (fun z ↦ (DFunLike.congr_fun h z).trans (ht z).symm)
    intro h
    rw [show D = trivialCharacter K from h]
    refine ⟨fun a _ _ ↦ ht a,?_⟩
    rw [trivial_twist]
    exact class_refl π
  rw [e]
  exact Nat.card_unique

theorem gamma (π : IntegralSpace L n) (hm : movesByConjugation K π) :
    galoisGroup K π = {1} := by
  ext s
  have he : conjugate π.read ((1 : L ≃ₐ[K] L).restrictScalars ℚ) = π.read :=
    conjugate_id π.read
  constructor
  · intro hs
    change s = 1
    by_contra h
    apply nonisomorphic_conjugates U m hp π hm h
    rw [he]
    exact hs
  intro h
  change s = 1 at h
  change Isomorphic (K:=L) ⟨n,(conjugate π.read (s.restrictScalars ℚ)).ordinary⟩ ⟨n,π⟩
  rw [h,he]
  exact class_refl π

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.delta
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.gamma

end


-- JrAutoLocal
section


/-! # The local places in Henniart's strong cyclic base change theorem -/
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
variable {I : Type u} [Fintype I] [Algebra K L] {m : ℕ}

/-- The unramified Weil quotient is infinite cyclic, with Frobenius
normalized by the cardinality of the residue field. The top and bottom
archimedean representations are compared on the complex subgroup. -/
structure WeilBC (A : InfinityData.{u}) (X : IntegralSpace L n) (Y : IntegralSpace K m)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read)
    (g : I → L ≃ₐ[K] L) : Prop where
  unramified : ∀ᶠ w : Place L in cofinite,
    ∃ (v : Place K) (f : ℕ) (M : ParameterMatrix.{u} m) (N : I → ParameterMatrix.{u} n),
      Reduction.below K w = v ∧ Primes.norm w = Primes.norm v ^ f ∧
      spherical Y.read v M ∧
      (∀ i, spherical X.read (Conjugation.moved (g i).symm.toRingEquiv w) (N i)) ∧
      ∃ e : (Ix.{u} m → ℂ) ≃ₗ[ℂ] (I → Ix.{u} n → ℂ),
        ∀ (k : ℤ) x i, e ((M ^ ((f : ℤ)*k)).val *ᵥ x) i = (N i ^ k).val *ᵥ e x i
  archimedean : ∀ s : Emb L, ∃ e : Columns m ≃ₗ[ℂ] (I → Columns n),
    ∀ (z : ℂˣ) x i, e ((A.system.embeddings.parameters Y.read hy
      (s.comp (IsScalarTower.toAlgHom ℚ K L))).act z x) i =
      (A.system.embeddings.parameters X.read hx
        (s.comp ((g i).restrictScalars ℚ).toAlgHom)).act z (e x i)

theorem WeilBC.restrict {A : InfinityData.{u}} {X : IntegralSpace L n}
    {Y : IntegralSpace K m} {hx : OnUnitarySpectrum X.read} {hy : OnUnitarySpectrum Y.read}
    {g : I → L ≃ₐ[K] L} (h : WeilBC A X Y hx hy g) : BaseChanged A X Y hx hy g where
  finite := by
    filter_upwards [h.unramified] with w hw
    obtain ⟨v,f,M,N,rfl,hf,hm,hn,e,he⟩ := hw
    refine ⟨M,N,hm,hn,e,?_⟩
    rw [residuePower_eq hf]
    simpa only [mul_one,zpow_natCast,zpow_one,Units.val_pow_eq_pow_val] using he 1
  infinity v := h.archimedean (base v)

open LocalWD.SplitPair


/-- The split component of local base change. The restriction for a
trivial decomposition group is the identity on the lower local
parameter. The upper side is the normalized parabolic product. -/
def SplitComparison (X : IntegralSpace L n) (Y : IntegralSpace K m) : Prop :=
  ∀ (v : Place K) (x : Fibre L v),
    (∀ g : L ≃ₐ[K] L, Conjugation.moved g.symm.toRingEquiv x.val = x.val → g = 1) →
    ∃ (f : (panel x.val).F ≃+* (panel v).F)
      (U : (L ≃ₐ[K] L) → LocalSpace (panel x.val) (Ix.{u} n))
      (V : LocalSpace (panel v) (Ix.{u} m)),
      extendsBase (K:=K) (L:=L) (v:=v) (w:=x.val) x.property f ∧
      (∀ a, occursAt (functions (conjugate X.read (a.restrictScalars ℚ))) x.val (U a)) ∧
      occursAt (functions Y.read) v V ∧
      oneInduction (v:=x.val) U (onMatrices (v:=v) (y:=x.val) V (matrixIso f (Ix.{u} m)))

theorem SplitComparison.split [IsGalois K L] {X : IntegralSpace L n} {Y : IntegralSpace K m}
    (h : SplitComparison X Y) : splitProduct X.read Y.read := by
  intro v hv
  obtain ⟨x⟩ : Nonempty (Fibre L v) := Nat.card_pos_iff.mp
    (hv.symm ▸ (Module.finrank_pos : 0 < finrank K L)) |>.1
  exact ⟨x,h v x (trivial_decomposition hv x)⟩

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.WeilBC.restrict
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.SplitComparison.split

end


-- JrAutoHenniart
section


/-! # The two prime cyclic inputs from strong cyclic base change -/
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
/-- Henniart, BSMF 140 (2012), Theorems 1, 2 and 4, restricted
to prime cyclic extensions and stabilizers of order one. The same
unitary cusp occurs in the finite and archimedean assertions. -/
structure Henniart (A : InfinityData.{u}) : Prop where
  lift : ∀ {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D] [Algebra F D]
    [IsGalois F D] [IsCyclic (D ≃ₐ[F] D)] {r : ℕ} (Y : IntegralSpace F r)
    (hy : OnUnitarySpectrum Y.read), (finrank F D).Prime → Nat.card (twistGroup D Y) = 1 →
    ∃ (X : IntegralSpace D r) (hx : OnUnitarySpectrum X.read),
      WeilBC A X Y hx hy (fun _ : PUnit.{u+1} ↦ 1)
  descend : ∀ {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D] [Algebra F D]
    [IsGalois F D] [IsCyclic (D ≃ₐ[F] D)] {r : ℕ} (X : IntegralSpace D r)
    (hx : OnUnitarySpectrum X.read), (finrank F D).Prime → galoisGroup F X = {1} →
    ∃ (Y : IntegralSpace F (finrank F D * r)) (hy : OnUnitarySpectrum Y.read),
      WeilBC A X Y hx hy (fun a : D ≃ₐ[F] D ↦ a) ∧ SplitComparison X Y

variable {A : InfinityData.{u}}

theorem Henniart.restriction (H : Henniart A) (U : A.characters.SpectrumLaws)
    (m : multiplicityOne.{u}) : scalarRestriction A.characters.all := by
  intro F D _ _ _ _ _ _ _ r Y hy hp hm
  obtain ⟨X,hx,h⟩ := H.lift Y hy hp
    (delta U.arithmetic.proper.simple.scalar.spectral.laws.full.full.full.full.unitary m hp Y hm)
  exact ⟨X,hx,h.restrict.single⟩

theorem Henniart.descent (H : Henniart A) (U : A.characters.SpectrumLaws)
    (m : multiplicityOne.{u}) : scalarDescent A.characters.all := by
  intro F D _ _ _ _ _ _ _ r X hx hp hm
  obtain ⟨Y,hy,h,hs⟩ := H.descend X hx hp
    (gamma U.arithmetic.proper.simple.scalar.spectral.laws.full.full.full.full.unitary m hp X hm)
  exact ⟨Y,hy,h.restrict.full.1,h.restrict.full.2,hs.split⟩

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Henniart.restriction
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Henniart.descent

end


-- JrAutoApproximation
section



/-! # Weak approximation on the whole infinite idele group -/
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
open FormTests.NumberBox

theorem dense_infinite (K : Type u) [Field K] [NumberField K] :
    DenseRange (diagonalPart (K:=K)) := by
  intro z
  obtain ⟨r,hr⟩ := real_coords (K:=K) (fun s ↦ (z.val s.toRatAlgHom).val)
    (fun s ↦ z.property s.toRatAlgHom)
  choose q _ _ hq using (fun i ↦ Real.exists_seq_rat_strictMono_tendsto (r i))
  let a (j : ℕ) : K := ∑ i, (q i j : K) * integralBasis K i
  let b (j : ℕ) : Kˣ := if h : a j = 0 then 1 else Units.mk0 _ h
  have hb : Tendsto (fun j ↦ diagonalPart (b j)) atTop (𝓝 z) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro s
    have ht : Tendsto (fun j ↦ s (a j)) atTop (𝓝 (z.val s).val) := by
      have hn : Tendsto (fun j ↦ fun i ↦ (q i j : ℝ)) atTop (𝓝 r) :=
        tendsto_pi_nhds.mpr hq
      have h := ((continuous_expand s.toRingHom).tendsto r).comp hn
      rw [hr] at h
      simpa only [Function.comp_def,a,map_sum,map_mul,map_ratCast,FormTests.NumberBox.expand,
        Complex.ofReal_ratCast] using h
    apply Units.isEmbedding_val₀.tendsto_nhds_iff.mpr
    apply ht.congr'
    filter_upwards [ht.eventually_ne (z.val s).ne_zero] with j hj
    have hn : a j ≠ 0 := fun e ↦ hj (by rw [e,map_zero])
    change s (a j) = s (b j).val
    rw [show b j = Units.mk0 _ hn from dif_neg hn]
    rfl
  exact mem_closure_of_tendsto hb (Eventually.of_forall fun j ↦ ⟨b j,rfl⟩)

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.dense_infinite

end


-- JrAutoCentral
section


/-! # Central equivariance of cusp maps on the full idele group -/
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
variable {X : IntegralSpace K n} {T : X.V →ₗ[Coefficient.{u}] Form K n}
    {ω : Idelic K →* ℂˣ}

theorem finite_centre (t : CuspMap X T) (h : Central X.V ω)
    (z : Ideles K) (x : X.V) (g : Point K n) :
    FormTests.eval (T x) (g * centreMap K n (z,1)) =
      (ω (z,1)).val * FormTests.eval (T x) g := by
  have he := t.finite (scalarAtFinite n z) x
  rw [h.finite X.read.discrete z x, map_smul] at he
  change FormTests.eval (T x) (g * (Adelic.scalar n (fromInfinite 1),Adelic.scalar n z)) = _
  rw [map_one,map_one,Prod.mk_mul_mk,mul_one]
  exact congrArg (fun y : Form K n ↦ (y g.1 g.2).down) he.symm

theorem principal_centre (t : CuspMap X T) (h : Central X.V ω)
    (z : Ideles K) (a : Kˣ) (x : X.V) (g : Point K n) :
    FormTests.eval (T x) (g * centreMap K n (z,diagonalPart a)) =
      (ω (z,diagonalPart a)).val * FormTests.eval (T x) g := by
  let b := SinglePlace.Induction.diagonal K a
  let c : Idelic K := (b,diagonalPart a)
  have hc : centreMap K n c = rational (Adelic.scalar n a) := by
    unfold rational
    rw [scalar_image,scalar_image]
    exact Prod.ext (congrArg (Adelic.scalar n) (from_coordinates
      (Units.map (original K).toMonoidHom a))) rfl
  have e : (z,diagonalPart a) = (z / b,1) * c := by
    rw [show c = (b,diagonalPart a) from rfl,Prod.mk_mul_mk,one_mul,div_mul_cancel]
  rw [e,map_mul,map_mul,show ω c = 1 from h.trivial X.read.discrete a,mul_one,
    ← mul_assoc,centreMap_commute c,hc]
  exact (congrArg ULift.down (t.left x (Adelic.scalar n a)
    (g * centreMap K n (z / b,1)))).trans (finite_centre t h (z / b) x g)

theorem central_action (t : CuspMap X T) (h : Central X.V ω)
    (z : Idelic K) (x : X.V) (g : Point K n) :
    FormTests.eval (T x) (g * centreMap K n z) =
      (ω z).val * FormTests.eval (T x) g := by
  obtain ⟨b,a⟩ := z
  let f (w : LocalWD.Infinity.components K) := FormTests.eval (T x) (g * centreMap K n (b,w))
  let q (w : LocalWD.Infinity.components K) := (ω (b,w)).val * FormTests.eval (T x) g
  have hf : Continuous f := (t.regular x).1.continuous.comp (continuous_const.mul
    (centreMap_continuous.comp (continuous_const.prodMk continuous_id)))
  have hq : Continuous q := (Units.continuous_val.comp
    (h.continuous.comp (continuous_const.prodMk continuous_id))).mul continuous_const
  exact congrFun ((dense_infinite K).equalizer hf hq
    (funext fun d ↦ principal_centre t h b d x g)) a

theorem map_central (t : CuspMap X T) (h : Central X.V ω) :
    Central (LinearMap.range T) ω where
  continuous := h.continuous
  action a z x g := by
    obtain ⟨_,y,rfl⟩ := x
    have e := central_action t h (z,coordinates a) y g
    change FormTests.eval _ (g * (Adelic.scalar n (fromInfinite (coordinates a)),Adelic.scalar n z))
      = _ at e
    rw [from_coordinates] at e
    exact ULift.ext _ _ e

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.finite_centre
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.principal_centre
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.central_action
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.map_central

end
