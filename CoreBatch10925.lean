import CoreBatch10917


-- LevelCosets
section


/-! # Finitely many finite-adelic coset labels at a prescribed level -/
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

namespace FiniteLevel

def standard (K : Type u) [Field K] [NumberField K] (n : ℕ) : FiniteLevel K n where
  group v := (panel v).hyp (Ix.{u} n)
  opened v := by
    letI := (placeTopology v).top
    exact ((placeTopology v).open_gl (Ix.{u} n)).isOpen_range
  compact v := (placeTopology v).compact_gl _
  outside := Eventually.of_forall fun _ ↦ rfl

/-- A compact part of an ambient group meets finitely many cosets
of an open subgroup. No normality is required. -/
theorem local_codes {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (P H : Subgroup G) (hp : IsCompact (P : Set G)) (hh : IsOpen (H : Set G)) :
    ∃ (I : Type u) (_ : Finite I) (c : P → I),
      ∀ x y, c x = c y → x.val⁻¹ * y.val ∈ H := by
  let U (g : G) := (g⁻¹ * ·) ⁻¹' (H : Set G)
  obtain ⟨s,hs⟩ := hp.elim_finite_subcover U
    (fun g ↦ hh.preimage (continuous_const.mul continuous_id))
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x,by change x⁻¹ * x ∈ H; rw [inv_mul_cancel]; exact H.one_mem⟩)
  have h (x : P) : ∃ a : s, a.val⁻¹ * x.val ∈ H := by
    obtain ⟨a,h⟩ := Set.mem_iUnion.mp (hs x.property)
    obtain ⟨ha,hx⟩ := Set.mem_iUnion.mp h
    exact ⟨⟨a,ha⟩,hx⟩
  choose c hc using h
  refine ⟨s,inferInstance,c,?_⟩
  intro x y he
  have ht := hc x
  rw [he] at ht
  have h' := H.mul_mem (H.inv_mem ht) (hc y)
  rwa [_root_.mul_inv_rev,inv_inv,mul_assoc,← mul_assoc (c y).val,mul_inv_cancel,one_mul] at h'

abbrev Basics (K : Type u) [Field K] [NumberField K] (n : ℕ) := (standard K n).product

theorem codes (L : FiniteLevel K n) :
    ∃ (I : Type u) (_ : Finite I) (c : Basics K n → I),
      ∀ x y, c x = c y → x.val⁻¹ * y.val ∈ L.product := by
  let J := standard K n
  have h (v : Place K) :
      ∃ (I : Type u) (_ : Finite I) (c : J.group v → I),
        ∀ x y, c x = c y → x.val⁻¹ * y.val ∈ L.group v := by
    letI := (placeTopology v).top
    letI := (placeTopology v).ring
    exact local_codes (J.group v) (L.group v) (J.compact v) (L.opened v)
  choose I hI c hc using h
  let S := {v | ¬ L.group v = J.group v}
  haveI : Finite S := (show S.Finite from eventually_cofinite.mp L.outside)
  let lift (x : J.product) (v : Place K) : J.group v :=
    ⟨projection v n x.val,Subgroup.mem_iInf.mp x.property v⟩
  let d (x : J.product) (v : S) := c v.val (lift x v)
  refine ⟨∀ v : S, I v.val,inferInstance,d,?_⟩
  intro x y e
  apply Subgroup.mem_iInf.mpr
  intro v
  change projection v n (x.val⁻¹ * y.val) ∈ L.group v
  rw [map_mul,map_inv]
  by_cases hv : L.group v = J.group v
  · rw [hv]
    exact (J.group v).mul_mem ((J.group v).inv_mem (lift x v).property) (lift y v).property
  exact hc v (lift x v) (lift y v) (congrFun e ⟨v,hv⟩)

end FiniteLevel
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- FactorTransport
section


/-! # Changing all representatives in a single local induction -/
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


open SinglePlace.Induction.IdeleOrder


open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open LocalWD.SplitPair
variable {D : Type u} {v : Place K} {m : ℕ}

def occursAt (X : Space D K n) (v : Place K) (V : LocalSpace (panel v) (Ix.{u} n)) : Prop :=
  V.simple ∧ HasCopy (v:=v) X V

/-- An irreducible smooth subrepresentation of the one-place action
has the unique local isomorphism class. -/
theorem link_copy {X : Space D K n} (hX : X.simpleWithCommutant)
    {V T : LocalSpace (panel v) (Ix.{u} n)} (h : occursAt X v V) (k : occursAt X v T) :
    linkedSpaces (v:=v) V T := by
  obtain ⟨F⟩ := Space.separates hX h.1 h.2
  obtain ⟨G⟩ := Space.separates hX k.1 k.2
  have hi : (LinearMap.id : X.functions →ₗ[ULift.{u} ℂ] X.functions) ≠ 0 := by
    obtain ⟨x,hx⟩ := exists_ne (0 : X.functions)
    intro he
    exact hx (DFunLike.congr_fun he x)
  exact F.link G (isSimple h.1) (isSimple k.1) id Function.surjective_id
    LinearMap.id hi (fun _ _ ↦ rfl)

variable {I : Type u} [Fintype I]

theorem change_target {U : I → LocalSpace (panel v) (Ix.{u} n)}
    {V T : LocalSpace (panel v) (Ix.{u} m)}
    (h : oneInduction (v:=v) U V) (e : linkedSpaces (v:=v) V T) :
    oneInduction (v:=v) U T := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  obtain ⟨l,B,f,hf⟩ := h
  obtain ⟨g,hg⟩ := e
  letI := l
  exact ⟨l,B,f.trans g,fun t x ↦ (congrArg g (hf t x)).trans (hg t (f x))⟩

theorem change_field {w : Place L} (f : (panel w).F ≃+* (panel v).F)
    {V T : LocalSpace (panel v) (Ix.{u} m)} (e : linkedSpaces (v:=v) V T) :
    linkedSpaces (v:=w)
      (onMatrices V (matrixIso f (Ix.{u} m))) (onMatrices T (matrixIso f (Ix.{u} m))) := by
  obtain ⟨g,hg⟩ := e
  exact ⟨g,fun t x ↦ hg (matrixIso f (Ix.{u} m) t) x⟩

variable [Algebra K L] [IsGalois K L] {J : FieldView K L} {w : Place L}

/-- The equality on the two given integer rings determines the map on the fields. -/
def extendsBase (e : Reduction.below K w = v) (f : (panel w).F ≃+* (panel v).F) : Prop :=
  ∀ a : O v, f.symm (into (O v) a) = into (O w) (Split.onO e a)

theorem identify_field (E : Arithmetic.{u}) (hs : Completions.SplitAt J v)
    (e : Reduction.below K w = v) {f : (panel w).F ≃+* (panel v).F} (h : extendsBase e f) :
    f = Split.reverse E hs e := by
  have ht : f.symm.toRingHom = (Split.reverse E hs e).symm.toRingHom := by
    apply IsFractionRing.ringHom_ext (A:=O v) (K:=FractionRing (O v))
    intro x
    exact (h x).trans (split_integer E hs e x).symm
  have hr : f.symm = (Split.reverse E hs e).symm :=
    RingEquiv.ext fun x ↦ DFunLike.congr_fun ht x
  exact congrArg RingEquiv.symm hr

theorem count_split (E : Arithmetic.{u}) (hs : Completions.SplitAt J v) :
    Nat.card (Fibre L v) = finrank K L := by
  obtain ⟨e,_⟩ := hs.enumerate E rfl
  rw [Nat.card_congr e.symm,Nat.card_eq_fintype_card,Fintype.card_fin]

end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- SplitInduction
section


/-! # Local descent independent of all choices of smooth subrepresentations -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 800000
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


open SinglePlace.Induction.IdeleOrder


open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open LocalWD.SplitPair
variable {I D B : Type u} [Fintype I] {m : ℕ} [Algebra K L]

/-- One prime over v, one isomorphism over the integral base, and one
irreducible local copy from each of the indicated global spaces. -/
def productAt (v : Place K) (X : I → Space D L n) (Y : Space B K m) : Prop :=
  ∃ (x : Fibre L v) (f : (panel x.val).F ≃+* (panel v).F)
    (U : I → LocalSpace (panel x.val) (Ix.{u} n)) (V : LocalSpace (panel v) (Ix.{u} m)),
    extendsBase (K:=K) (L:=L) (v:=v) (w:=x.val) x.property f ∧ (∀ i, occursAt (X i) x.val (U i)) ∧ occursAt Y v V ∧
    oneInduction (v:=x.val) U (onMatrices (v:=v) (y:=x.val) V (matrixIso f (Ix.{u} m)))

variable [IsGalois K L] {J : FieldView K L} {v : Place K}

theorem productAt.choose_models {X : I → Space D L n} {Y : Space B K m}
    (h : productAt v X Y)
    (hX : ∀ i, (X i).simpleWithCommutant) (hY : Y.simpleWithCommutant)
    (R : ∀ x : Fibre L v, I → LocalSpace (panel x.val) (Ix.{u} n))
    (T : LocalSpace (panel v) (Ix.{u} m))
    (hR : ∀ (x : Fibre L v) i, occursAt (X i) x.val (R x i)) (hT : occursAt Y v T)
    (E : Arithmetic.{u}) (hs : Completions.SplitAt J v) :
    ∃ x : Fibre L v, oneInduction (v:=x.val) (R x) (overUpper (v:=v) (y:=x.val) E hs x.property T) := by
  obtain ⟨x,f,U,V,hf,hu,hv,hI⟩ := h
  have eq := identify_field (w:=x.val) (f:=f) E hs x.property hf
  subst f
  have hi : oneInduction (v:=x.val) (R x) (overUpper (v:=v) (y:=x.val) E hs x.property V) :=
    oneInduction.change_representatives (v:=x.val) (n:=n) (U:=U)
      (V:=overUpper (v:=v) (y:=x.val) E hs x.property V) hI (Z:=R x)
      (fun i ↦ link_copy (hX i) (hR x i) (hu i))
  exact ⟨x,change_target (v:=x.val) (n:=n) (m:=m) (U:=R x) hi
    (change_field (v:=v) (w:=x.val) (V:=V) (T:=T) (Split.reverse (w:=x.val) E hs x.property) (link_copy hY hv hT))⟩

end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end
