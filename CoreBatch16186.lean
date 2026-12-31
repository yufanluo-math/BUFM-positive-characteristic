import CoreBatch16184


-- JrAutoCenters
section


/-! # Reading both Euler polynomials from the same residual constituent -/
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

namespace StringOf
variable {C : Collection Y} {D : DiscreteClass K}
    (B : StringOf Y C D)

theorem quotient_at (v : Place K) :
    (table Y C v).quotients.quotient (StandardModule.string B.b (atCode Y B.π v)) (D.label v) := by
  let P := (C v).products
  change P.quotient (P.normalize (StandardModule.string B.b (atCode Y B.π v))) (D.label v)
  simp only [ProductsAt.normalize,StandardModule.string,List.map_map,List.map_ofFn]
  exact B.quotient v

theorem label (A : CuspidalModel.Family Y.factors) (v : Place K) :
    D.label v = ∑ j : Fin B.b, halfNormLabel Y.symbols.family.weilSystem v
      (StandardModule.weight B.b j) (atCode Y B.π v) :=
  (table Y C v).quotients.speh (table Y C v).rodier (productSeries.two (table Y C v).layers)
    B.length (atCode_genuine Y B.π v) (atCode_at C A B.π v (B.unitary v)) (B.quotient_at v)

theorem both_polynomials (A : CuspidalModel.Family Y.factors) (v : Place K) :
    (D.raw v).val.charpoly = blockPoly v B.b ((finite Y B.π).raw v) ∧
    ((D.raw v)⁻¹.valᵀ).charpoly = dualBlockPoly v B.b ((finite Y B.π).raw v) :=
  string_polynomials _ _ _ (B.label A v)

def center (A : CuspidalModel.Family Y.factors) (h : D.paired) : DiscreteCenter (catalog Y) K where
  a := B.a
  b := B.b
  pos := B.pos
  length := B.length
  center := B.π
  csd s hs := by
    filter_upwards [h s hs] with v hv
    obtain ⟨g,hg⟩ := hv
    let w := Conjugation.moved s.toRingEquiv v
    change blockPoly w B.b ((finite Y B.π).raw w) = dualBlockPoly v B.b ((finite Y B.π).raw v)
    rw [← (B.both_polynomials A w).1,← (B.both_polynomials A v).2]
    have e : D.raw w = g * Hermitian.dual (D.raw v) * g⁻¹ := hg
    rw [e]
    exact Discriminant.poly_conj g (Hermitian.dual (D.raw v)).val

end StringOf

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.StringOf.both_polynomials
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.StringOf.center

end


-- JrAutoPartition
section


/-! # Infinitesimal characters of discrete partitions and dominant weights -/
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

def dominantValues (a : Fin n → ℤ) (i : Fin n) : ℂ :=
  (a i : ℂ) + Isobaric.Ranks.exponent n i

theorem dominant_injective {a : Fin n → ℤ} (ha : Antitone a) :
    Function.Injective (dominantValues a) := by
  intro i j h
  have e : a i - (i.val : ℤ) = a j - (j.val : ℤ) := by
    have hc : (a i : ℂ) - (i.val : ℂ) = (a j : ℂ) - (j.val : ℂ) := by
      unfold dominantValues Isobaric.Ranks.exponent at h
      linear_combination h
    exact_mod_cast hc
  rcases le_total i j with hij|hji
  · have hh := ha hij
    omega
  have hh := ha hji
  omega

theorem match_values {I : Type u} [Fintype I] (f : I → ℂ) {a : Fin n → ℤ}
    (ha : Antitone a) (hN : Fintype.card I = n)
    (h : ∀ z : ℂ, (∏ i, (z - f i)) = ∏ j, (z - dominantValues a j)) :
    ∃ e : I ≃ Fin n, ∀ i, f i = dominantValues a (e i) := by
  have hhit (j : Fin n) : ∃ i, f i = dominantValues a j := by
    have h0 : (∏ i, (dominantValues a j - f i)) = 0 := by
      rw [h]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
    obtain ⟨i,_,he⟩ := Finset.prod_eq_zero_iff.mp h0
    exact ⟨i,(sub_eq_zero.mp he).symm⟩
  choose g hg using hhit
  have hi : Function.Injective g := fun i j he ↦
    dominant_injective ha ((hg i).symm.trans ((congrArg f he).trans (hg j)))
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hi,(Fintype.card_fin n).trans hN.symm⟩)
  exact ⟨e.symm,fun i ↦ (congrArg f (e.apply_symm_apply i).symm).trans (hg _)⟩

structure Partition (Ω : Set (DiscreteClass K)) (n : ℕ) where
  I : Type u
  [finite : Fintype I]
  member : I → DiscreteClass K
  valid : ∀ i, member i ∈ Ω
  csd : ∀ i, (member i).paired
  size : (∑ i, (member i).rank) = n

attribute [instance] Partition.finite

namespace Partition
variable {Ω : Set (DiscreteClass K)} (Z : Partition Ω n)

theorem nonempty (hn : 0 < n) : Nonempty Z.I := by
  by_contra h
  letI : IsEmpty Z.I := not_nonempty_iff.mp h
  have he := Z.size
  rw [Fintype.sum_empty] at he
  exact hn.ne he

def archimedean (a : Emb K → Fin n → ℤ) : Prop :=
  ∀ s, ∀ z : ℂ, (∏ i, ∏ j, (z - (Z.member i).inf s j)) =
    ∏ j, (z - dominantValues (a s) j)

end Partition

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.dominant_injective
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.match_values
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.Partition.nonempty

end


-- JrAutoResolve
section


/-! # One global choice of the centers of all discrete constituents -/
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

namespace Partition
variable {Ω : Set (DiscreteClass K)} {Z : Partition Ω n}
    {C : Collection Y} (A : CuspidalModel.Family Y.factors)

structure Resolution (Z : Partition Ω n) (Y : CuspidalData.{u}) (C : Collection Y) where
  string : ∀ i, StringOf Y C (Z.member i)
  unitary : ∀ i v, (C v).products.unitary ((Z.member i).label v)

def resolve {spectrum : ∀ (F : Type u) [Field F] [NumberField F], Set (DiscreteClass F)}
    (h : MoeglinWaldspurger Y C spectrum) (Z : Partition (spectrum K) n) :
    Resolution Z Y C where
  string i := (h _ (Z.valid i)).2.some
  unitary i := (h _ (Z.valid i)).1

namespace Resolution
variable (U : Resolution Z Y C)

def family (U : Resolution Z Y C) (A : CuspidalModel.Family Y.factors) :
    DiscreteFamily (catalog Y) K where
  I := Z.I
  block i := (U.string i).center A (Z.csd i)

theorem size : Fintype.card (U.family A).entries = n := by
  rw [Fintype.card_sigma]
  change (∑ i : Z.I, Fintype.card (Fin (U.string i).a × Fin (U.string i).b)) = n
  simp only [Fintype.card_prod,Fintype.card_fin,StringOf.rank]
  exact Z.size

theorem weights {a : Emb K → Fin n → ℤ} (ha : ∀ s, Antitone (a s)) (h : Z.archimedean a) :
    (U.family A).matchesWeight a := by
  intro s
  refine match_values (U.family A |>.inf s) (ha s) (U.size A) ?_
  intro z
  rw [← h s z,Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.prod_prod_type,(U.string i).infinitesimal,Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  rw [shift_eq]
  rfl

end Resolution

end Partition

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.Partition.Resolution.weights

end


-- JrAutoOccurs
section


/-! # From local occurrence of discrete products to equality of full classes -/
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

namespace Partition
variable {Ω : Set (DiscreteClass K)} {Z : Partition Ω n}
    {C : Collection Y} (A : CuspidalModel.Family Y.factors)

/-- A constituent of the normalized product of the discrete classes.
This does not impose irreducibility of the product. -/
def appears (Z : Partition Ω n) (Y : CuspidalData.{u}) (C : Collection Y)
    (v : Place K) (z : IrrepLabel v) : Prop :=
  0 < (C v).products.G.coefficient z (∏ i, (C v).products.G.simple ((Z.member i).label v))

namespace Resolution
variable (U : Resolution Z Y C)

theorem discrete (hn : 0 < n) {v : Place K} {z : IrrepLabel v} (h : Z.appears Y C v z) :
    discreteProduct (table Y C v) (U.family A) z := by
  haveI := Z.nonempty hn
  refine ⟨Z.nonempty hn,(fun i : Z.I ↦ (Z.member i).label v),?_,?_⟩
  · intro i
    exact ⟨atCode_genuine Y (U.string i).π v,atCode_at C A (U.string i).π v
      ((U.string i).unitary v),(Z.member i).valid v,(U.string i).quotient_at v⟩
  exact (C v).products.unitary_family (A:=Z.I) (fun i ↦ (Z.member i).label v) (fun i ↦ ⟨(Z.member i).valid v,U.unitary i v⟩) h

end Resolution

end Partition

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.Partition.Resolution.discrete

end


-- JrAutoSplit
section


/-! # Transporting actual local isomorphisms at a split projection -/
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

def sourceAt (E : Arithmetic.{u}) (hs : Completions.SplitAt J v) (U : localIrrep Q v) :=
  overUpper E hs (above_selected J v) (inChart hs U)

def identified (Y : CuspidalData.{u}) (C : Collection Y) (Z : Partition Ω n)
    (E : Arithmetic.{u}) (hs : Completions.SplitAt J v) (U : localIrrep Q v) : Prop :=
  ∃ V : LocalSpace (panel (selectedPrime J v)) (ULift.{u} (Fin n)), ∃ hV : V.simple,
    linkedSpaces (v:=selectedPrime J v) V (sourceAt E hs U) ∧
    Z.appears Y C (selectedPrime J v)
      (parameterCode ((Y.correspondence.atPlace (selectedPrime J v)).param V hV))

theorem identified.read (hi : respectsIsomorphisms Y.correspondence)
    (hQ : usualCharts Q) {hs : Completions.SplitAt J v} {U : localIrrep Q v}
    (h : identified Y C Z E hs U) :
    Z.appears Y C _ (selectedLabel Y.correspondence E hQ hs U) := by
  obtain ⟨V,hV,hg,he⟩ := h
  have hs' := overUpper_simple E hs (above_selected J v) (inChart_simple hQ hs U)
  have ht := code_of_label (hi hV hs' hg)
  rw [ht] at he
  exact he

theorem projected_polynomial (hi : respectsIsomorphisms Y.correspondence)
    (hQ : usualCharts Q) {hs : Completions.SplitAt J v} {U : localIrrep Q v}
    {π : cusp Y K' n}
    (h : linkedSpaces (v:=selectedPrime J v)
      ((Y.factors.all K' n).space π (selectedPrime J v)) (sourceAt E hs U)) :
    ((finite Y π).raw (selectedPrime J v)).val.charpoly =
      ((upperParam Y.correspondence E hQ hs U).r (frob (reference (selectedPrime J v)))⁻¹).val.charpoly := by
  let z := selectedPrime J v
  have hs' := overUpper_simple E hs (above_selected J v) (inChart_simple hQ hs U)
  have ht := code_of_label (hi ((Y.factors.all K' n).simple π z) hs' h)
  have e := (raw_code (v:=z) Y π).trans ht
  exact polynomial_of_code (P:=(finite Y π).localAt z)
    (D:=upperParam Y.correspondence E hQ hs U) e _

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.identified.read
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.projected_polynomial

end


-- JrAutoInert
section


/-! # Unramified base change of the Satake parameter at an inert place -/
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

/-- Unramified base change by restriction of the Satake conjugacy class.
The right side uses the product by its Frobenius translate. -/
def spherical (Ξ : InertDecompositions Q) (v : Place K) (hs : ¬ Completions.SplitAt J v)
    (U : localIrrep Q v) (y : Place K') (D : Parameter (reference y) n) : Prop :=
  D.unramified ∧ ∃ t : Twisted.Diag n,
    ((Ξ.chart v hs).A.principal (Twisted.component t)).Constituent U.r ∧
      ∃ e : (Fin n → ℂ) ≃ₗ[ℂ] (Twisted.Slots n → ℂ),
        ∀ x, e ((D.r (frob (reference y))⁻¹).val *ᵥ x) = Twisted.square t *ᵥ e x

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem spherical.polynomial {hs : ¬ Completions.SplitAt J v} {U : localIrrep Q v}
    {D : Parameter (reference y) n} (h : spherical Ξ v hs U y D) :
    ∃ t : Twisted.Diag n,
      ((Ξ.chart v hs).A.principal (Twisted.component t)).Constituent U.r ∧
      (D.r (frob (reference y))⁻¹).val.charpoly = (Twisted.square t).charpoly := by
  obtain ⟨_,t,ht,e,he⟩ := h
  refine ⟨t,ht,?_⟩
  have h' : e.conj (toLin' (D.r (frob (reference y))⁻¹).val) = toLin' (Twisted.square t) := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply,e.symm_apply_apply,toLin'_apply,toLin'_apply,he]
  rw [← polynomial_of_matrix,← polynomial_of_matrix (Twisted.square t),← h',
    LinearEquiv.charpoly_conj]

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem spherical.test {hs : ¬ Completions.SplitAt J v} {U : localIrrep Q v}
    {D : Parameter (reference y) n} (h : spherical Ξ v hs U y D)
    (hf : HasFixed (U.r.comp (Q.B.K v).subtype)) :
    normTest Ξ v U (D.r (frob (reference y))⁻¹).val.charpoly := by
  obtain ⟨t,ht,he⟩ := h.polynomial
  exact ⟨t,⟨hf,hs,ht⟩,he⟩

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.spherical.polynomial
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.spherical.test

end


-- JrAutoForward
section


/-! # The forward direction for definite unitary groups -/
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

/-- Strong base change in the forward direction. The same partition
of the discrete spectrum occurs at infinity, on every split projection,
and at each spherical inert place. -/
def forward (P : RationalChart Q) (Y : CuspidalData.{u}) (C : Collection Y)
    (Ω : Set (DiscreteClass K')) (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) : Prop :=
  ∀ W : FiniteVector Q, ClassicalAt P W →
    ∃ Z : Partition Ω n, Z.archimedean W.a ∧
      (∀ (v : Place K) (hs : Completions.SplitAt J v), identified Y C Z E hs (W.parts v)) ∧
      ∀ (y : Place K') (hs : ¬ Completions.SplitAt J (Reduction.below K y)),
        let v := Reduction.below K y
        HasFixed ((W.parts v).r.comp (Q.B.K v).subtype) →
        ∃ D : Parameter (reference y) n, spherical Ξ v hs (W.parts v) y D ∧
          Z.appears Y C y (parameterCode D)

theorem forward.transfer (A : CuspidalModel.Family Y.factors)
    (hi : respectsIsomorphisms Y.correspondence)
    {spectrum : ∀ (F : Type u) [Field F] [NumberField F], Set (DiscreteClass F)}
    (mw : MoeglinWaldspurger Y C spectrum)
    (hn : 0 < n) (hQ : usualCharts Q)
    (h : Length.forward P Y C (spectrum K') Ξ E) :
    productTransfer P Y (table Y C) Ξ E hQ := by
  intro W hw
  obtain ⟨Z,ha,hs,hb⟩ := h W hw
  let U := Partition.resolve mw Z
  refine ⟨U.family A,U.weights A W.dominant ha,?_,?_⟩
  · intro v hv
    exact U.discrete A hn ((hs v hv).read hi hQ)
  intro y hy _ hf
  obtain ⟨D,hd,he⟩ := hb y hy hf
  obtain ⟨t,ht,hp⟩ := hd.polynomial
  exact ⟨t,D,ht,hd.1,hp,U.discrete A hn he⟩

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.forward.transfer

end


-- JrAutoRegular
section


/-! # Local classification before global transfer and regularity of weight zero -/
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

theorem localClassification (C : Collection Y) (hF : restrictionLaw Y.correspondence)
    (hG : LocalLanglands.SmoothDual.GelfandKazhdan.{u})
    (hD : LocalLanglands.SmoothDual.DualLaw Y.correspondence)
    (E₀ : ArtinInputs.{u}) (ht : respectsIsomorphisms Y.correspondence)
    (hχ : LocalCharacter.Compatible Y.correspondence) : LocalClassification Y := by
  have hL : isoLevelLaw Y.correspondence := restrictionLaw.levels (T:=Y.correspondence) hF
  refine CompleteClassification.classify ⟨closeFieldsLaw.completed (isoLevelLaw.level hL E₀)
    (LocalLanglands.Level.existence Y.symbols.family.weilSystem),
    LocalLanglands.SmoothDual.comparison Y.correspondence ht hG hD,actualInduction,?_⟩
  intro N _ _ v
  exact ⟨(table Y C v).grothendieck.parabolic,
    LocalCharacter.inverse_formula (T:=Y.correspondence) hχ
      (Y.inductionFromParameters actualInduction) v⟩

def algebraic (Y : CuspidalData.{u}) (π : cusp Y K n) : Prop :=
  ∃ a : Emb K → Fin n → ℤ, (∀ s, Antitone (a s)) ∧
    (∀ s, Function.Injective (((catalog Y).cusps K n).infinitesimal π s)) ∧
      ((catalog Y).cusps K n).hasType π (fun s ↦ dominantValues (a s))

theorem algebraic_zero (π : cusp Y K n) (h : ((catalog Y).cusps K n).zero π) :
    algebraic Y π := by
  let a : Emb K → Fin n → ℤ := 0
  have he : ((catalog Y).cusps K n).hasType π (fun s ↦ dominantValues (a s)) := by
    intro s
    obtain ⟨e,he⟩ := h s
    exact ⟨e,fun i ↦ by simpa [a,dominantValues,Isobaric.Ranks.exponent] using he i⟩
  have ha (s : Emb K) : Antitone (a s) := fun _ _ _ ↦ le_rfl
  refine ⟨a,ha,?_,he⟩
  intro s i j hij
  obtain ⟨e,h⟩ := he s
  obtain ⟨x,rfl⟩ := e.surjective i
  obtain ⟨y,rfl⟩ := e.surjective j
  rw [h x,h y] at hij
  exact congrArg e (dominant_injective (ha s) hij)

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.localClassification
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.algebraic_zero

end


-- JrAutoGood
section


/-! # The level at the auxiliary prime in hyperspecial descent -/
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
open DescentPrime
variable {S : Set (Place K)} {ℓ : ℕ}

/-- Section 5.1.1 of Shotton. The local subgroups are taken inside
the chosen integral maximal compact subgroups. -/
structure GoodLevel (Q : Roster C₀ (ULift.{u} (Fin n)) J) (S : Set (Place K)) (ℓ : ℕ) where
  prime : ℓ.Prime
  odd : 2 < ℓ
  splitAbove : ∀ v : Place K, Primes.below v = ℓ → Completions.SplitAt J v
  finite : S.Finite
  split : ∀ v ∈ S, Completions.SplitAt J v
  away : ∀ v ∈ S, Primes.below v ≠ ℓ
  U : Subgroup (∀ v, Q.B.K v)
  compact : IsCompact (U : Set (∀ v, Q.B.K v))
  opened : IsOpen (U : Set (∀ v, Q.B.K v))
  product : ∀ g, g ∈ U ↔ ∀ v, g v ∈ U.map (Pi.evalMonoidHom _ v)
  hyperspecial : ∀ v ∉ S, U.map (Pi.evalMonoidHom _ v) = ⊤
  auxiliary : ∃ v ∈ S, ∀ g ∈ U.map (Pi.evalMonoidHom _ v), orderOf g ≠ ℓ

def goodLevel (Q : Roster C₀ (ULift.{u} (Fin n)) J) (h : DescentPrime.Admissible J S ℓ)
    (U : Subgroup (∀ v, Q.B.K v)) (hu : ProductLevel S ℓ U) : GoodLevel Q S ℓ where
  prime := h.prime
  odd := h.odd
  splitAbove v hv := (h.extra v hv).2
  finite := h.finite
  split := h.split
  away v hv e := (h.extra v e).1 hv

  U := U
  compact := hu.compact
  opened := hu.opened
  product := hu.product
  hyperspecial := hu.spherical
  auxiliary := by
    obtain ⟨v,hv,hg⟩ := hu.free
    refine ⟨v,hv,fun g hmem he ↦ ?_⟩
    have e : g ^ ℓ = 1 := by rw [← he,pow_orderOf_eq_one]
    rw [hg g hmem e,orderOf_one] at he
    have := h.odd
    omega

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.goodLevel

end


-- JrAutoShotton
section


/-! # From spherical descent on a full level to upper comparison -/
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
open DescentPrime
variable {S : Set (Place K)} {ℓ : ℕ}

/-- Shotton, Lemma 5.6, on the chosen hyperspecial levels.  The antecedent
uses equality of *global* cuspidal classes.  No infinity type is stipulated
for the preimage. -/
def hyperspecialDescent (P : RationalChart Q) (Y : CuspidalData.{u})
    (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) : Prop :=
  ∀ {S : Set (Place K)} {ℓ : ℕ}, GoodLevel Q S ℓ → CM J →
  ∀ (π : cusp Y K' n), algebraic Y π →
  ∀ (s : K' ≃ₐ[ℚ] K'), ActsAsConjugation s →
  (Y.packets.spectrum.systems K' n).move s π = (Y.packets.spectrum.systems K' n).dual π →
  (∀ y : Place K', Reduction.below K y ∉ S → ((finite Y π).localAt y).unramified) →
  ∃ W : FiniteVector Q, OccursAt P W ∧
    ∀ v ∉ S, HasFixed ((W.parts v).r.comp (Q.B.K v).subtype) ∧
      if hs : Completions.SplitAt J v then
        linkedSpaces (v:=selectedPrime J v) ((Y.factors.all K' n).space π (selectedPrime J v))
          (sourceAt E hs (W.parts v))
      else ∀ (y : Place K'), Reduction.below K y = v →
        spherical Ξ v hs (W.parts v) y ((finite Y π).localAt y)

theorem hyperspecialDescent.read (A : CuspidalModel.Family Y.factors) (l : LocalClassification Y)
    (m : HeckeIndependence A) (hQ : usualCharts Q) (h : hyperspecialDescent P Y Ξ E) :
    upperDescent P Y A Ξ E hQ := by
  intro S ℓ hS U hu π hcm hz hπ hp
  obtain ⟨s,hs⟩ := cm_involution hcm.real hcm.imaginary hcm.degree
  have hs' := (A.labels (W:=Y) l.compatible (m.traces (W:=Y) l) π s).mp (hπ s hs)
  obtain ⟨W,hw,hv⟩ := h (goodLevel Q hS U hu) hcm π (algebraic_zero (Y:=Y) π hz) s hs hs' hp
  refine ⟨W,hw.realize,fun v h ↦ (hv v h).1,?_⟩
  have hco : ∀ᶠ v : Place K in cofinite, v ∉ S := eventually_cofinite.mpr (by simpa using hS.finite)
  filter_upwards [hco] with v h
  obtain ⟨hf,hb⟩ := hv v h
  by_cases hv' : Completions.SplitAt J v
  · rw [dif_pos hv'] at hb ⊢
    exact projected_polynomial (Y:=Y) (π:=π) (hs:=hv') (degreeOneLaw.isomorphic l.1) hQ hb
  rw [dif_neg hv'] at hb ⊢
  intro y hy
  exact (hb y hy).test hf

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Length.hyperspecialDescent.read

end


-- JrAutoTransfer
section


/-! # The two definite base changes and the shared discrete spectrum -/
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

def transferAt (P : RationalChart Q) (Y : CuspidalData.{u}) (C : Collection Y)
    (Ω : Set (DiscreteClass K')) (E : Arithmetic.{u})
    (M₀ : ∀ v : Place K, ¬ Completions.SplitAt J v → Hyperbolic.Model (Q.B.K v) (n / 2)) : Prop :=
  let M : WittModels Q := ⟨M₀,fun v hv ↦ (M₀ v hv).decompositions⟩
  let Ξ := M.elementary.haar.count.original
  Length.forward P Y C Ω Ξ E ∧ hyperspecialDescent P Y Ξ E

/-- The three inputs are a local classification, the discrete spectrum,
and base change in the two directions.  The statements for the definite
group only concern actual integral models in the specified CM fields. -/
def Transfer (Y : CuspidalData.{u}) {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∃ (C : Collection Y) (spectrum : ∀ (F : Type u) [Field F] [NumberField F], Set (DiscreteClass F)),
    MoeglinWaldspurger Y C spectrum ∧
    ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
      (J : FieldView K K') (f : Eligible J),
      letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
      ∀ n : ℕ, ∀ hn : 0 < n,
        letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
        ∀ b : Nonempty (Definite.Setup J), transferAt
          (FiniteVector.standardRational (n:=n) B b.some.valid (Definite.plain b.some.real)) Y C
          (spectrum K') E (Definite.standard_model B (Definite.plain b.some.real) b.some.valid n)

theorem Transfer.product {B : Definite.BorelTheorem E} (G : Transfer Y B)
    (hF : restrictionLaw Y.correspondence)
    (hG : LocalLanglands.SmoothDual.GelfandKazhdan.{u})
    (hD : LocalLanglands.SmoothDual.DualLaw Y.correspondence)
    (E₀ : ArtinInputs.{u}) (ht : respectsIsomorphisms Y.correspondence)
    (hχ : LocalCharacter.Compatible Y.correspondence)
    {A : CuspidalModel.Family Y.factors} (m : HeckeIndependence A) :
    ∃ H : LocalProducts Y, productProjection Y H A B := by
  obtain ⟨C,Ω,mw,h⟩ := G
  have l := localClassification (Y:=Y) C hF hG hD E₀ ht hχ
  refine ⟨table Y C,?_⟩
  intro K K' _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  intro b
  obtain ⟨h1,h2⟩ := h J f n hn b
  have hQ := standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid
  exact ⟨Length.forward.transfer (Y:=Y) (spectrum:=Ω) A ht mw hn hQ h1,h2.read A l m hQ⟩

theorem Transfer.speh {E₁ : Arithmetic.{u}}
    (G : Transfer Y (Definite.ReferenceClassNumber.borel (Definite.Adelic.class_numbers E₁)))
    (hF : restrictionLaw Y.correspondence)
    (hG : LocalLanglands.SmoothDual.GelfandKazhdan.{u})
    (hD : LocalLanglands.SmoothDual.DualLaw Y.correspondence)
    (E₀ : ArtinInputs.{u}) (ht : respectsIsomorphisms Y.correspondence)
    (hχ : LocalCharacter.Compatible Y.correspondence)
    {A : CuspidalModel.Family Y.factors} (m : HeckeIndependence A) :
    SpehTransfer E₁ Y A :=
  ⟨hF,hG,hD,G.product hF hG hD E₀ ht hχ m⟩

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Transfer.product
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Transfer.speh

end


-- JrAutoRegularFunctions
section


/-! # Algebraicity of the flag minors including negative determinant powers -/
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
open BUFM.DefiniteWeight
namespace Schur
abbrev GLc (n : ℕ) := GL (Fin n) ℂ

/-- The coordinate algebra of the complex general linear group. -/
def regular (n : ℕ) : Subalgebra ℂ (GLc n → ℂ) := Algebra.adjoin ℂ
  (insert (fun x : GLc n ↦ x.val.det⁻¹)
    (Set.range fun ij : Fin n × Fin n ↦ fun x : GLc n ↦ x.val ij.1 ij.2))

theorem entry (i j : Fin n) : (fun x : GLc n ↦ x.val i j) ∈ regular n :=
  Algebra.subset_adjoin (Or.inr ⟨(i,j),rfl⟩)

theorem translate_entry (g : GLc n) (i j : Fin n) :
    (fun x : GLc n ↦ (g*x).val i j) ∈ regular n := by
  have e : (fun x : GLc n ↦ (g*x).val i j) =
      ∑ k, (fun _ : GLc n ↦ g.val i k) * (fun x : GLc n ↦ x.val k j) := by
    funext x
    simp [Matrix.mul_apply]
  rw [e]
  exact (regular n).sum_mem fun k _ ↦ (regular n).mul_mem
    ((regular n).algebraMap_mem _) (entry _ _)

theorem det {ι : Type} [Fintype ι] [DecidableEq ι] (M : GLc n → Matrix ι ι ℂ)
    (h : ∀ i j, (fun x ↦ M x i j) ∈ regular n) :
    (fun x ↦ (M x).det) ∈ regular n := by
  have e : (fun x ↦ (M x).det) = ∑ σ : Equiv.Perm ι,
      (fun _ : GLc n ↦ (Equiv.Perm.sign σ : ℂ)) * ∏ i, fun x ↦ M x (σ i) i := by
    funext x
    simp [Matrix.det_apply']
  rw [e]
  exact (regular n).sum_mem fun σ _ ↦ (regular n).mul_mem
    ((regular n).algebraMap_mem _) ((regular n).prod_mem fun i _ ↦ h _ _)

theorem block_regular (g : GLc n) (i : Fin n) :
    (fun x : GLc n ↦ (block i (g*x).val).det) ∈ regular n :=
  det (fun x ↦ block i (g*x).val) (fun _ _ ↦ translate_entry g _ _)

theorem translate_inverse (g : GLc n) :
    (fun x : GLc n ↦ (g*x).val.det⁻¹) ∈ regular n := by
  have h : (fun x : GLc n ↦ x.val.det⁻¹) ∈ regular n :=
    Algebra.subset_adjoin (Or.inl rfl)
  have e : (fun x : GLc n ↦ (g*x).val.det⁻¹) =
      (fun _ : GLc n ↦ g.val.det⁻¹) * (fun x ↦ x.val.det⁻¹) := by
    ext
    simp [Matrix.det_mul,mul_comm]
  rw [e]
  exact (regular n).mul_mem ((regular n).algebraMap_mem _) h

theorem powers {a : Fin n → ℤ} (ha : Antitone a) (g : GLc n) (i : Fin n) :
    (fun x : GLc n ↦ (block i (g*x).val).det ^ gap a i) ∈ regular n := by
  by_cases e : 0 ≤ gap a i
  · have h := (regular n).pow_mem (block_regular g i) (gap a i).toNat
    simpa only [Pi.pow_def,← zpow_natCast,Int.toNat_of_nonneg e] using h
  have hh : ¬ i.val+1 < n := fun hi ↦ e (gap_nonneg ha i hi)
  have h := (regular n).pow_mem (translate_inverse g) (-gap a i).toNat
  have he : 0 ≤ -gap a i := by omega
  simp_rw [full_block i hh]
  simpa only [Pi.pow_def,← zpow_natCast,Int.toNat_of_nonneg he,_root_.zpow_neg,_root_.inv_zpow,Pi.inv_def,inv_inv] using h

theorem regular_vector {a : Fin n → ℤ} (ha : Antitone a) (g : GLc n) :
    (fun x : GLc n ↦ vector a (g*x)) ∈ regular n := by
  have e : (fun x : GLc n ↦ vector a (g*x)) =
      ∏ i, (fun x : GLc n ↦ (block i (g*x).val).det ^ gap a i) := by
    ext
    simp [vector]
  rw [e]
  exact (regular n).prod_mem fun i _ ↦ powers ha g i

end Schur

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Schur.regular_vector

end
