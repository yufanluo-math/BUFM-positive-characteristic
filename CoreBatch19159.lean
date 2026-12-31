import CoreBatch19156
import CoreBatch19153
import CoreBatch19148
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Measure.Haar.Quotient


-- KMUniform
section



/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 470000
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


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}

theorem unitary_admissible (X : ClassicalSpace K n) (h : OnUnitarySpectrum X) :
    Admissibility X.discrete.toMinimal := by
  obtain ⟨ω,hc,hu⟩ := h
  have t := Adelic.Spectrum.finite_at_type X hc hu
  have he := CompactFamily.simpleMultiplicity.fixed X
    (CompactFamily.isotypic.multiplicity X ((CompactFamily.finiteAtType_iff X).mp t))
  exact ⟨X.smooth,X.compact_finite,fun _ hv hf L ↦
    (CompactFamily.of_fixedTypes he L).finite hv hf⟩

theorem MellinLaws.full (H : MellinLaws.{u}) : RankinSelberg.{u} := H.complete unitary_admissible

theorem MellinLaws.independence (H : MellinLaws.{u}) : matrixIndependence.{u} :=
  JacquetShalika.matrices H.full.independence


end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- KMSector
section



/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 460000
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


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Rankin.Chamber Rankin.Tests.Line
variable {m d : ℕ} {Y : ClassicalSpace K m} {S : Set (Place K)} {diag : Prop}

def Spherical (X : ClassicalSpace K n) (S : Set (Place K)) :=
  ∀ v : Good S, ∃ a, (functions X).hecke v.val a

def series (A : Seed X S) (B : Seed Y S) (f : ℝ → ℂ) : ℝ → ℂ :=
  Tests.Line.shift (sequence A B) height f

lemma series_swap (A : Seed X S) (B : Seed Y S) (f : ℝ → ℂ) :
    series A B f = series B A f := by
  unfold series sequence
  rw [min_comm n m]
  simp only [mul_comm (A.coefficient _)]

/-- This estimate permits an arbitrary unitary shift of the leading term.
The test is one compact kernel, independent of the Mellin parameter. -/
def Packet (X : ClassicalSpace K n) (Y : ClassicalSpace K m) (S : Set (Place K))
    (diag : Prop) : Prop :=
  ∃ (A : Seed X S) (B : Seed Y S) (f : ℝ → ℂ) (φ : ℝ → ℂ) (c : ℂ),
    CompactKernel f ∧ Tests.Line.Phase φ ∧ Oscillatory (series A B f) c φ ∧
    (¬diag → (∀ t, φ t = 1) → c = 0)

lemma Packet.swap (h : Packet X Y S diag) : Packet Y X S diag := by
  obtain ⟨A,B,f,φ,c,hf,hφ,hc,hd⟩ := h
  exact ⟨B,A,f,φ,c,hf,hφ,by rwa [series_swap],hd⟩

theorem Packet.mellin (h : Packet X Y S diag)
    (hX : Admissibility X.discrete.toMinimal)
    (hY : Admissibility Y.discrete.toMinimal)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (ha : Spherical X S) (hb : Spherical Y S) : Mellin X Y S diag := by
  letI := countable_good S
  obtain ⟨A,B,f,φ,c,hf,hφ,hc,hd⟩ := h
  have ht : ∀ᶠ s : ℝ in atTop, Summable fun l ↦
      sequence A B l * Tests.Line.weight s (height l) := by
    filter_upwards [eventually_gt_atTop (max (abscissa n) (abscissa m))] with s hs
    rw [←summand_weight]
    exact summable A B hX hY hx hy ha hb hs
  obtain ⟨F,C,hC,hF,hn,he⟩ := hf.isolate ht hφ hc hd
  exact Cancellation.mellin (A:=A) (B:=B)
    (fun x hx ↦ ⟨F,C,hC,hF,hn x hx,he⟩) hX hY hx hy ha hb

lemma prepared.center {X : IntegralSpace K n} (h : prepared X S) :
    Spherical (Estimate.normalize X) S := by
  choose a ha using h
  exact fun v ↦ ⟨_,Estimate.norm_hecke X S a ha v⟩

lemma Spherical.dual (ha : Spherical X S) : Spherical X.dual S := by
  intro v
  obtain ⟨a,ha⟩ := ha v
  exact ⟨_,Mirror.dual_hecke _ _ _ ha⟩

structure GeometricEstimates.{a} : Prop where
  same : ∀ {F : Type a} [Field F] [NumberField F] {r : ℕ}
    (X Y : IntegralSpace F r), Admissibility X.minimal → Admissibility Y.minimal →
    growth X = growth Y →
    ∀ S : Set (Place F), S.Finite → prepared X S → prepared Y S →
      Packet (Estimate.normalize X) (Estimate.normalize Y).dual S
        (Isomorphic (K:=F) ⟨r,X⟩ ⟨r,Y⟩)
  lower : ∀ {F : Type a} [Field F] [NumberField F] {r t : ℕ}
    (X : ClassicalSpace F r) (Y : ClassicalSpace F t), t < r →
    OnUnitarySpectrum X → OnUnitarySpectrum Y →
    Admissibility X.discrete.toMinimal → Admissibility Y.discrete.toMinimal →
    ∀ S : Set (Place F), S.Finite → Spherical X S → Spherical Y S → Packet X Y S False

lemma Packet.enlarge {other : Prop} (h : Packet X Y S diag) (he : diag → other) :
    Packet X Y S other := by
  obtain ⟨A,B,f,φ,c,hf,hφ,hc,hd⟩ := h
  exact ⟨A,B,f,φ,c,hf,hφ,hc,fun hn ↦ hd (hn ∘ he)⟩

theorem GeometricEstimates.mellin (H : GeometricEstimates.{u})
    (compact : ∀ {F : Type u} [Field F] [NumberField F] {r : ℕ} (X : ClassicalSpace F r),
      OnUnitarySpectrum X → Admissibility X.discrete.toMinimal) : MellinLaws.{u} := by
  constructor
  · intro F _ _ r X hX S hs hx
    have a := Estimate.norm_unitary X
    have b := norm_dual X
    exact ((H.same X X hX hX rfl S hs hx hx).enlarge (fun _ ↦ True.intro)).mellin
      (compact _ a) (compact _ b) a b hx.center hx.center.dual
  intro F _ _ r t X Y hX hY hn he S hs hx hy
  have a := Estimate.norm_unitary X
  have b := norm_dual Y
  have ax := compact _ a
  have ay := compact _ b
  apply Packet.mellin _ ax ay a b hx.center hy.center.dual
  rcases lt_trichotomy r t with h|h|h
  · exact (H.lower _ _ h b a ay ax S hs hy.center.dual hx.center).swap
  · subst t
    exact (H.same X Y hX hY he S hs hx hy).enlarge hn
  exact H.lower _ _ h a b ax ay S hs hx.center hy.center.dual


end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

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


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}

theorem GeometricEstimates.of_spectrum (H : GeometricEstimates.{u})
    (hG : LocalLanglands.SmoothDual.GelfandKazhdan.{u})
    {Z : HigherCharacters.{u}} (U : Z.SpectrumLaws) : MatrixIndependence.{u} :=
  (H.mellin unitary_admissible).of_spectrum hG U

theorem GeometricEstimates.independence (H : GeometricEstimates.{u}) :
    matrixIndependence.{u} := (H.mellin unitary_admissible).independence



end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- KMTopology
section




set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 14000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic

open AdditiveBox
scoped instance secondFinite : SecondCountableTopology (FiniteRing K) :=
  FlagRadical.finite_part K

scoped instance lcFinite : LocallyCompactSpace (FiniteRing K) :=
  (compact_int K).locallyCompactSpace_of_mem_nhds_of_addGroup ((open_int K).mem_nhds
    (show (0:FiniteRing K) ∈ O K from (O K).zero_mem))

scoped instance finiteMeas : MeasurableSpace (FiniteRing K) := borel _
scoped instance finiteBorel : BorelSpace (FiniteRing K) := ⟨rfl⟩
scoped instance (priority:=5000) realMeas : MeasurableSpace (realRing K) := borel _
scoped instance realBorel : BorelSpace (realRing K) := ⟨rfl⟩

section matrices
variable {R : Type v} [TopologicalSpace R] [CommRing R] [T2Space R] [IsTopologicalRing R]
variable {I : Type u} [Fintype I] [DecidableEq I]

scoped instance secondMatrix [SecondCountableTopology R] :
    SecondCountableTopology (Matrix I I R) := by
  change SecondCountableTopology (I → I → R)
  infer_instance

scoped instance lcMatrix [LocallyCompactSpace R] : LocallyCompactSpace (Matrix I I R) := by
  change LocallyCompactSpace (I → I → R)
  infer_instance

end matrices

section units
variable {M : Type v} [TopologicalSpace M] [Monoid M] [T2Space M] [ContinuousMul M]

scoped instance secondUnits [SecondCountableTopology M] : SecondCountableTopology Mˣ := by
  letI : SecondCountableTopology Mᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact (Units.isEmbedding_embedProduct (M:=M)).secondCountableTopology

scoped instance lcUnits [LocallyCompactSpace M] : LocallyCompactSpace Mˣ := by
  obtain ⟨s,hs,h⟩ := exists_compact_mem_nhds (1 : M)
  apply (compact_units_box hs hs).locallyCompactSpace_of_mem_nhds_of_group (x:=1)
  have c : ContinuousAt (fun x : Mˣ ↦ ((x⁻¹).val : M)) (1:Mˣ) :=
    (Units.continuous_val.comp continuous_inv).continuousAt
  have q : s ∈ 𝓝 (↑((1:Mˣ)⁻¹) : M) := by rw [inv_one,Units.val_one]; exact h
  exact inter_mem (Units.continuous_val.continuousAt (x:=(1:Mˣ)) h) (c.preimage_mem_nhds q)

scoped instance unitsMeas : MeasurableSpace Mˣ := borel _
scoped instance unitsBorel : BorelSpace Mˣ := ⟨rfl⟩

end units

abbrev Ambient (K : Type u) [Field K] [NumberField K] (n : ℕ) := GL (Ix.{u} n) (Adeles K)
abbrev Row (K : Type u) [Field K] [NumberField K] (n : ℕ) := Ix.{u} n → Adeles K

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox

scoped instance lcA : LocallyCompactSpace (Adeles K) := by
  change LocallyCompactSpace (realRing K × FiniteRing K)
  infer_instance

scoped instance borelA : BorelSpace (Adeles K) := by
  change BorelSpace (realRing K × FiniteRing K)
  infer_instance

scoped instance secondA : SecondCountableTopology (Adeles K) := by
  change SecondCountableTopology (realRing K × FiniteRing K)
  infer_instance

scoped instance lcRow : LocallyCompactSpace (Row K n) := by
  change LocallyCompactSpace (Ix.{u} n → Adeles K)
  infer_instance

scoped instance secondRow : SecondCountableTopology (Row K n) := by
  change SecondCountableTopology (Ix.{u} n → Adeles K)
  infer_instance

scoped instance borelRow : BorelSpace (Row K n) := by
  change BorelSpace (Ix.{u} n → Adeles K)
  infer_instance

scoped instance secondAmbient : SecondCountableTopology (Ambient K n) :=
  secondUnits (M:=Matrix (Ix n) (Ix n) (Adeles K))

scoped instance lcAmbient : LocallyCompactSpace (Ambient K n) :=
  lcUnits (M:=Matrix (Ix n) (Ix n) (Adeles K))

scoped instance borelAmbient : BorelSpace (Ambient K n) :=
  unitsBorel (M:=Matrix (Ix n) (Ix n) (Adeles K))

def add (K : Type u) [Field K] [NumberField K] (n : ℕ) : Measure (Row K n) := Measure.addHaar
def haar (K : Type u) [Field K] [NumberField K] (n : ℕ) : Measure (Ambient K n) := Measure.haar

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

end


-- KMScale
section

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 30000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Scale
open MeasureTheory MeasureTheory.Measure Filter Topology TopologicalSpace
open scoped Classical NNReal ENNReal
universe u v w
variable {A : Type u} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A]
set_option linter.unusedSectionVars false

def stretch (e : A ≃ₜ+ A) : ℝ≥0 :=
  addHaarScalarFactor ((addHaar (G:=A)).map e) addHaar

lemma stretch_pos (e : A ≃ₜ+ A) : 0 < stretch e :=
  addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

lemma scale (e : A ≃ₜ+ A) : (addHaar (G:=A)).map e = stretch e • addHaar :=
  isAddLeftInvariant_eq_smul _ _

lemma stretch_trans (e f : A ≃ₜ+ A) :
    stretch (e.trans f) = stretch e * stretch f := by
  have he : (addHaar (G:=A)).map (e.trans f) =
      stretch e • (addHaar (G:=A)).map f := by
    erw [show ⇑(e.trans f) = (f ∘ e) by rfl,←Measure.map_map
      f.continuous.measurable e.continuous.measurable,scale,Measure.map_smul]
    rfl
  simp only [stretch,he,addHaarScalarFactor_smul]
  rfl

lemma stretch_refl : stretch (ContinuousAddEquiv.refl A) = 1 := by
  simp only [stretch,show ⇑(ContinuousAddEquiv.refl A) = id by rfl, Measure.map_id,
    addHaarScalarFactor_self]

lemma stretch_symm (e : A ≃ₜ+ A) : stretch e.symm = (stretch e)⁻¹ := by
  apply mul_left_cancel₀ (stretch_pos e).ne'
  rw [←stretch_trans,ContinuousAddEquiv.self_trans_symm, stretch_refl,
      mul_inv_cancel₀ (stretch_pos e).ne']

lemma stretch_general (μ : Measure A) [μ.IsAddHaarMeasure] (e : A ≃ₜ+ A) :
    μ.map e = stretch e • μ := by
  have h := isAddLeftInvariant_eq_smul μ addHaar
  conv_lhs => rw [h,Measure.map_smul,scale,smul_comm]
  rw [←h]

def logShift (e : A ≃ₜ+ A) : ℝ := Real.log (stretch e : ℝ)

lemma exp_shift (e : A ≃ₜ+ A) : Real.exp (logShift e) = (stretch e : ℝ) :=
  Real.exp_log (stretch_pos e)

lemma logShift_refl : logShift (ContinuousAddEquiv.refl A) = 0 := by
  rw [logShift,stretch_refl,NNReal.coe_one,Real.log_one]

lemma logShift_trans (e f : A ≃ₜ+ A) :
    logShift (e.trans f) = logShift e + logShift f := by
  rw [logShift,stretch_trans,NNReal.coe_mul,
    Real.log_mul (show (stretch e : ℝ) ≠ 0 from (NNReal.coe_pos.mpr (stretch_pos e)).ne')
      (show (stretch f : ℝ) ≠ 0 from (NNReal.coe_pos.mpr (stretch_pos f)).ne')]
  rfl

lemma logShift_symm (e : A ≃ₜ+ A) : logShift e.symm = -logShift e := by
  rw [logShift,stretch_symm,NNReal.coe_inv,Real.log_inv]
  rfl

lemma integral_shift (μ : Measure A) [μ.IsAddHaarMeasure] (e : A ≃ₜ+ A)
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : A → E) :
    (∫ x, f (e x) ∂μ) = Real.exp (logShift e) • (∫ x, f x ∂μ) := by
  have hm : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [←hm.integral_map,stretch_general,integral_smul_nnreal_measure,exp_shift]
  rfl

end BUFM.PositiveBG.Rankin.Scale
end
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 30000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Scale
open MeasureTheory MeasureTheory.Measure Filter Topology TopologicalSpace
open scoped Classical NNReal ENNReal
universe u v w
variable {A : Type u} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A]
open Set

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
@[to_additive additive_window]
lemma window (Γ : Subgroup G) [DiscreteTopology Γ] (x : G) :
    ∃ U : Set G, IsOpen U ∧ x ∈ U ∧
      ∀ y : G, ∀ a b : Γ, a.val * y ∈ U → b.val * y ∈ U → a = b := by
  obtain ⟨O,hO,h⟩ := isOpen_induced_iff.mp (isOpen_discrete ({1} : Set Γ))
  have h1 : (1:G) ∈ O := show (1:Γ) ∈ Subtype.val ⁻¹' O from h.symm ▸ mem_singleton _
  have hxy : (fun p : G × G ↦ p.1 / p.2) ⁻¹' O ∈ 𝓝 (x,x) :=
    (continuous_fst.div' continuous_snd).continuousAt.preimage_mem_nhds
      (hO.mem_nhds (by simpa using h1))
  obtain ⟨U,V,hU,hx,hV,hy,e⟩ := mem_nhds_prod_iff'.mp hxy
  refine ⟨U ∩ V,hU.inter hV,⟨hx,hy⟩,fun y a b ha hb ↦ ?_⟩
  have h' : ↑a * y / (↑b * y) ∈ O := @e (a.val*y,b.val*y) ⟨ha.1,hb.2⟩
  rw [mul_div_mul_right_eq_div] at h'
  apply div_eq_one.mp
  change a / b ∈ ({1} : Set Γ)
  rw [←h]
  exact h'

@[to_additive additive_domain]
theorem domain (Γ : Subgroup G) [DiscreteTopology Γ] [Countable Γ] {C : Set G}
    (hC : MeasurableSet C) (h : ∀ x : G, ∃ a : Γ, a.val*x ∈ C) :
    ∃ D : Set G, D ⊆ C ∧ MeasurableSet D ∧ ∀ x : G, ∃! a : Γ, a.val*x ∈ D := by
  choose U ho hu he using window Γ
  obtain ⟨f,hf⟩ := isLindelof_univ.indexed_countable_subcover U ho
    (fun x _ ↦ mem_iUnion.mpr ⟨x,hu x⟩)
  let V (i : ℕ) := C ∩ U (f i)
  let W (i : ℕ) := ⋃ j < i, ⋃ a : Γ, (fun y : G ↦ a.val*y) ⁻¹' V j
  let D := ⋃ i, V i \ W i
  have hv (i : ℕ) : MeasurableSet (V i) := hC.inter (ho _).measurableSet
  have hw (i : ℕ) : MeasurableSet (W i) :=
    MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun a ↦
      (hv j).preimage (continuous_const.mul continuous_id).measurable
  refine ⟨D,iUnion_subset fun i x hx ↦ hx.1.1,
    MeasurableSet.iUnion (fun i ↦ (hv i).diff (hw i)),fun x ↦ ?_⟩
  have hy : ∃ i, ∃ a : Γ, a.val*x ∈ V i := by
    obtain ⟨a,ha⟩ := h x
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hf (mem_univ (a.val*x)))
    exact ⟨i,a,ha,hi⟩
  obtain ⟨a,ha⟩ := Nat.find_spec hy
  have hW (i : ℕ) (hi : Nat.find hy < i) (b : Γ) : b.val*x ∈ W i := by
    refine mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hi,mem_iUnion.mpr ⟨a/b,?_⟩⟩⟩
    change ↑(a/b) * (b.val*x) ∈ V _
    rwa [←mul_assoc,←Subgroup.coe_mul,div_mul_cancel]
  refine ⟨a,mem_iUnion.mpr ⟨_,ha,?_⟩,?_⟩
  · intro hw
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    obtain ⟨hji,hj⟩ := mem_iUnion.mp hj
    obtain ⟨g,hg⟩ := mem_iUnion.mp hj
    apply Nat.find_min hy hji
    exact ⟨g*a,by rw [Subgroup.coe_mul,mul_assoc];exact hg⟩
  intro b hb
  obtain ⟨i,hi,hni⟩ := mem_iUnion.mp hb
  have hi' : i = Nat.find hy := le_antisymm (le_of_not_gt fun hi ↦ hni (hW i hi b))
    (Nat.find_min' hy ⟨b,hi⟩)
  subst i
  exact he _ _ _ _ hi.2 ha.2

end BUFM.PositiveBG.Rankin.Scale
end
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 30000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Scale
open MeasureTheory MeasureTheory.Measure Filter Topology TopologicalSpace
open scoped Classical NNReal ENNReal
universe u v w
variable {A : Type u} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A]
open Set

lemma from_set (e : A ≃ₜ+ A) (μ : Measure A) [μ.IsAddHaarMeasure] {U : Set A}
    (hu : MeasurableSet U) (h₀ : μ U ≠ 0) (htop : μ U ≠ ⊤)
    {d : ℝ≥0} (h : μ (e ⁻¹' U) = d • μ U) : stretch e = d := by
  have h' : (μ.map e) U = d • μ U :=
    (Measure.map_apply (show Measurable e from e.continuous.measurable) hu).trans h
  rw [stretch_general,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,ENNReal.smul_def,smul_eq_mul]
    at h'
  exact ENNReal.coe_inj.mp ((ENNReal.mul_left_inj h₀ htop).mp h')

lemma preserve_lattice (Γ : AddSubgroup A) [DiscreteTopology Γ] [Countable Γ]
    {C : Set A} (hC : IsCompact C) (h : ∀ x : A, ∃ a : Γ, a.val+x ∈ C)
    (e : A ≃ₜ+ A) (he : ∀ x : A, e x ∈ Γ ↔ x ∈ Γ) : logShift e = 0 := by
  obtain ⟨D,hd,hD,p⟩ := additive_domain Γ hC.measurableSet h
  let μ := (addHaar (G:=A))
  have q : IsAddFundamentalDomain Γ D μ :=
    IsAddFundamentalDomain.mk' hD.nullMeasurableSet p
  let E : Γ ≃ Γ := {
    toFun := fun a ↦ ⟨e a.val,(he _).mpr a.property⟩
    invFun := fun b ↦ ⟨e.symm b.val,(he _).mp (by rw [e.apply_symm_apply];exact b.property)⟩
    left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply _)
    right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply _) }
  have r : IsAddFundamentalDomain Γ (e ⁻¹' D) μ := by
    apply IsAddFundamentalDomain.mk'
      (hD.preimage (show Measurable e from e.continuous.measurable)).nullMeasurableSet
    intro x
    apply (E.existsUnique_congr (q:=fun a ↦ a.val + e x ∈ D) ?_).mpr (p (e x))
    intro a
    change e (a.val+x) ∈ D ↔ e a.val + e x ∈ D
    rw [map_add]
  have h₀ : μ D ≠ 0 := q.measure_ne_zero (NeZero.ne _)
  have htop : μ D ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono hd) hC.measure_lt_top)
  have hs := from_set e μ hD h₀ htop (d:=1) (by rw [r.measure_eq q,one_smul])
  rw [logShift,hs,NNReal.coe_one,Real.log_one]


end BUFM.PositiveBG.Rankin.Scale
end

end


-- KMRows
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 35000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox Rankin.Scale
section
variable {R : Type v} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {I : Type u} [DecidableEq I] [Fintype I]
def move (g : GL I R) : (I → R) ≃ₜ+ (I → R) where
  toFun x := x ᵥ* g.val
  invFun x := x ᵥ* (g⁻¹).val
  map_add' x y := add_vecMul _ x y
  left_inv x := by dsimp only; rw [vecMul_vecMul,show g.val * (g⁻¹).val = 1 from g.val_inv,vecMul_one]
  right_inv x := by dsimp only; rw [vecMul_vecMul,show (g⁻¹).val * g.val = 1 from g.inv_val,vecMul_one]
  continuous_toFun := continuous_id.matrix_vecMul continuous_const
  continuous_invFun := continuous_id.matrix_vecMul continuous_const

lemma move_one : move (1 : GL I R) = ContinuousAddEquiv.refl _ :=
  ContinuousAddEquiv.ext fun x ↦ vecMul_one x

lemma move_mul (g h : GL I R) : move (g*h) = (move g).trans (move h) :=
  ContinuousAddEquiv.ext fun x ↦ (vecMul_vecMul x _ _).symm

lemma move_inv (g : GL I R) : move g⁻¹ = (move g).symm :=
  ContinuousAddEquiv.ext fun _ ↦ rfl

lemma move_cont : Continuous (fun p : GL I R × (I → R) ↦ move p.1 p.2) :=
  continuous_snd.matrix_vecMul (Units.continuous_val.comp continuous_fst)
end

set_option synthInstance.maxHeartbeats 100000 in
scoped instance (priority:=5000) t2Adeles : T2Space (Adeles K) := by
  change T2Space (realRing K × FiniteRing K)
  infer_instance

scoped instance (priority:=5000) t2Row : T2Space (Ix.{u} n → Adeles K) :=
  inferInstanceAs (T2Space (Ix.{u} n → Adeles K))

def level (g : Ambient K n) : ℝ := logShift (move g)
lemma level_add (g h : Ambient K n) : level (g*h) = level g + level h := by
  rw [level,move_mul,logShift_trans]
  rfl

lemma level_neg (g : Ambient K n) : level g⁻¹ = -level g := by
  rw [level,move_inv,logShift_symm]
  rfl

lemma level_one : level (1:Ambient K n) = 0 := by
  rw [level,move_one,logShift_refl]

def principal (K : Type u) [Field K] [NumberField K] (n : ℕ) : AddSubgroup (Row K n) :=
  AddSubgroup.pi Set.univ (fun _ ↦ (AdditiveBox.diag K).range)

lemma principal_iff (x : Row K n) :
    x ∈ principal K n ↔ ∃ a : Ix.{u} n → K, (entire K) ∘ a = x := by
  constructor
  · intro hx
    have he (i : Ix.{u} n) : ∃ a, entire K a = x i :=
      (AddSubgroup.mem_pi Set.univ).mp hx i trivial
    choose a ha using he
    exact ⟨a,funext ha⟩
  rintro ⟨a,rfl⟩
  exact (AddSubgroup.mem_pi Set.univ).mpr (fun i _ ↦ ⟨a i,rfl⟩)

scoped instance principal_countable : Countable (principal K n) := by
  letI : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  let p : (Ix.{u} n → K) → principal K n :=
    fun a ↦ ⟨_,(principal_iff _).mpr ⟨a,rfl⟩⟩
  apply Function.Surjective.countable (f:=p)
  intro x
  obtain ⟨a,ha⟩ := (principal_iff _).mp x.property
  exact ⟨a,Subtype.ext ha⟩

scoped instance principal_discrete : DiscreteTopology (principal K n) := by
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  let V : Set (Row K n) := Set.univ.pi (fun _ ↦ small K)
  have hV : IsOpen V := isOpen_set_pi Set.finite_univ fun i _ ↦ small_open K
  have he : (Subtype.val : principal K n → _) ⁻¹' V = {0} := by
    ext x
    change x.val ∈ V ↔ x = 0
    constructor
    · intro hx
      obtain ⟨a,ha⟩ := (principal_iff _).mp x.property
      apply Subtype.ext
      funext i
      change x.val i = 0
      have hi : AdditiveBox.diag K (a i) = x.val i := congrFun ha i
      have h' : AdditiveBox.diag K (a i) ∈ small K := by rw [hi]; exact hx i trivial
      rw [←hi,no_small h',map_zero]
    rintro rfl
    exact fun i _ ↦ small_zero K
  rw [←he]
  exact hV.preimage continuous_subtype_val

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox Rankin.Scale

def diagonalEmbedding (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    GL (Ix.{u} n) K →* Ambient K n := GeneralLinearGroup.map (entire K)

lemma stable {x : Row K n} (hx : x ∈ principal K n) (g : GL (Ix.{u} n) K) :
    move (diagonalEmbedding K n g) x ∈ principal K n := by
  obtain ⟨a,rfl⟩ := (principal_iff x).mp hx
  exact (principal_iff _).mpr ⟨a ᵥ* g.val,funext ((entire K).map_vecMul g.val a)⟩

lemma principal_cover (x : Row K n) :
    ∃ a : principal K n, a.val+x ∈ Set.univ.pi (fun _ ↦ box K) := by
  choose y hy using fun i ↦ covers K (x i)
  refine ⟨⟨_,(principal_iff _).mpr ⟨y,rfl⟩⟩,fun i _ ↦ ?_⟩
  change entire K (y i) + x i ∈ box K
  rw [add_comm]
  exact hy i

theorem level_rational (g : GL (Ix.{u} n) K) :
    level (diagonalEmbedding K n g) = 0 := by
  apply preserve_lattice (principal K n) (isCompact_univ_pi fun _ ↦ compact_box K) principal_cover
  intro x
  refine ⟨fun h ↦ ?_,fun h ↦ stable h g⟩
  have hh := stable h g⁻¹
  rw [map_inv,move_inv,ContinuousAddEquiv.symm_apply_apply] at hh
  exact hh


end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

end


-- KMFactors
section

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 30000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Scale
open MeasureTheory MeasureTheory.Measure Filter Topology TopologicalSpace
open scoped Classical NNReal ENNReal
universe u v w
variable {A : Type u} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A]
open Set
set_option linter.unusedSectionVars false

lemma from_cosets (e : A ≃ₜ+ A) {U : Set A} (hu : IsCompact U) (h₀ : U ∈ 𝓝 (0:A))
    {k : Type v} [Fintype k] (a : k → A)
    (h : ∀ x : A, e x ∈ U ↔ ∃ i, x + a i ∈ U)
    (uniq : ∀ (x : A) (i j : k), x + a i ∈ U → x + a j ∈ U → i = j) :
    stretch e = Fintype.card k := by
  let μ : Measure A := addHaar
  let V (i : k) := (fun x ↦ x + a i) ⁻¹' U
  have hm (i : k) : MeasurableSet (V i) :=
    hu.measurableSet.preimage (measurable_id.add measurable_const)
  have hd : Pairwise (Function.onFun Disjoint V) := by
    intro i j hne
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hne (uniq x i j hi hj)
  have he : e ⁻¹' U = ⋃ i, V i := by
    ext x
    rw [mem_iUnion]
    exact h x
  apply from_set e μ hu.measurableSet (measure_pos_of_mem_nhds _ h₀).ne' hu.measure_ne_top
  rw [he,measure_iUnion hd hm,tsum_fintype]
  simp only [V,measure_preimage_add_right,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ENNReal.smul_def,smul_eq_mul,ENNReal.coe_natCast]

lemma preimage (e : A ≃ₜ+ A) (μ : Measure A) [μ.IsAddHaarMeasure] {U : Set A}
    (hu : MeasurableSet U) : μ (e ⁻¹' U) = (stretch e : ℝ≥0∞) * μ U := by
  rw [←Measure.map_apply (show Measurable e from e.continuous.measurable) hu,
    stretch_general,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul]

variable {ι : Type v} [Fintype ι]

lemma coords (e : (ι → A) ≃ₜ+ (ι → A)) (f : ι → (A ≃ₜ+ A))
    (hf : ∀ x i, e x i = f i (x i)) : logShift e = ∑ i, logShift (f i) := by
  let μ : Measure A := addHaar
  let ν : Measure (ι → A) := Measure.pi (fun _ ↦ μ)
  obtain ⟨U,hU,h⟩ := exists_compact_mem_nhds (0:A)
  let V : Set (ι → A) := Set.univ.pi fun _ ↦ U
  have hm : IsCompact V := isCompact_univ_pi fun _ ↦ hU
  have hv : V ∈ 𝓝 (0 : ι → A) :=
    mem_of_superset ((isOpen_set_pi Set.finite_univ (fun _ _ ↦ isOpen_interior)).mem_nhds
      (fun _ _ ↦ mem_interior_iff_mem_nhds.mpr h)) (fun x hx j hj ↦ interior_subset (hx j hj))
  have he : e ⁻¹' V = Set.univ.pi (fun i ↦ f i ⁻¹' U) := by
    ext x
    change (∀ i ∈ Set.univ, e x i ∈ U) ↔ ∀ i ∈ Set.univ, f i (x i) ∈ U
    simp only [hf]
  have hh : stretch e = ∏ i, stretch (f i) := by
    apply from_set e ν hm.measurableSet (measure_pos_of_mem_nhds _ hv).ne' hm.measure_ne_top
    unfold ν
    rw [he,Measure.pi_pi,ENNReal.smul_def,smul_eq_mul,ENNReal.coe_finset_prod]
    unfold V
    rw [Measure.pi_pi,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ preimage _ _ hU.measurableSet
  rw [logShift,hh,NNReal.coe_prod,Real.log_prod]
  · rfl
  exact fun i _ ↦ (NNReal.coe_pos.mpr (stretch_pos (f i))).ne'

end BUFM.PositiveBG.Rankin.Scale
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox Rankin.Scale Control PlaceRing
variable {v : Place K}
section
variable (P : Panel.Place.{u}) (x : P.F)

def repr (i : P.K) : P.O := (P.onto i).choose

lemma red_repr (i : P.K) : P.red (repr P i) = i := (P.onto i).choose_spec

lemma add_integral (i : P.K) (h : x + (repr P i).val / P.π ∈ P.O) :
    x * P.π ∈ P.O := by
  have hh := P.O.mul_mem h P.integral
  rw [add_mul,div_mul_cancel₀ _ P.nonzero] at hh
  exact (P.O.add_mem_cancel_right (repr P i).property).mp hh

lemma add_iff (h : x * P.π ∈ P.O) (i : P.K) :
    x + (repr P i).val / P.π ∈ P.O ↔ P.red ⟨_,h⟩ + i = 0 := by
  nth_rw 2 [← red_repr P i]
  rw [←map_add,P.kernel]
  constructor
  · intro hi
    refine ⟨⟨_,hi⟩,?_⟩
    change x*P.π+(repr P i).val =
      P.π * (x + (repr P i).val / P.π)
    rw [mul_comm P.π,add_mul,div_mul_cancel₀ _ P.nonzero]
  rintro ⟨a,ha⟩
  change x*P.π+(repr P i).val = P.π*a.val at ha
  have he : x + (repr P i).val / P.π = a.val :=
    mul_right_cancel₀ P.nonzero (by rw [add_mul,div_mul_cancel₀ _ P.nonzero,ha,mul_comm])
  rw [he]
  exact a.property

end

def atFinite (v : Place K) (u : (panel v).Fˣ) : (Adeles K)ˣ where
  val := (1,(slot v u).val)
  inv := (1,(slot v u).inv)
  val_inv := Prod.ext (one_mul _) (slot v u).val_inv
  inv_val := Prod.ext (one_mul _) (slot v u).inv_val

def scaleUnit {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (u : Rˣ) : R ≃ₜ+ R where
  toFun x := x * u.val
  invFun x := x * u.inv
  map_add' x y := add_mul _ _ _
  left_inv x := by dsimp only; rw [mul_assoc,u.val_inv,mul_one]
  right_inv x := by dsimp only; rw [mul_assoc,u.inv_val,mul_one]
  continuous_toFun := continuous_id.mul continuous_const
  continuous_invFun := continuous_id.mul continuous_const

def liftAdelic (v : Place K) (i : (panel v).K) : Adeles K :=
  (0,oneFactor v (component v ((repr (panel v) i).val / (panel v).π)))

def localUniformizer (v : Place K) := scaleUnit (atFinite v (panel v).uniformizer)

lemma integral_all (x : FiniteRing K) :
    x ∈ Spectrum.O K ↔ ∀ w : Place K, atPlace w x ∈ (panel w).O := Iff.rfl

lemma uniformizer_test (x : Adeles K) (v : Place K) :
    (localUniformizer v x).2 ∈ Spectrum.O K ↔
      ∃ i, (x + liftAdelic v i).2 ∈ Spectrum.O K := by
  change x.2 * (oneFactor v (component v (panel v).π)) ∈ Spectrum.O K ↔
    ∃ i, x.2 + oneFactor v (component v ((repr (panel v) i).val / (panel v).π)) ∈ Spectrum.O K
  constructor
  · intro h
    have hv := (integral_all _).mp h v
    rw [map_mul,here] at hv
    refine ⟨-(panel v).red ⟨_,hv⟩,(integral_all _).mpr ?_⟩
    intro w
    rw [map_add]
    by_cases hw : w = v
    · subst w
      rw [here,add_iff _ _ hv,add_neg_cancel]
    rw [away hw]
    have ht := (integral_all _).mp h w
    rw [map_mul,away hw,mul_one] at ht
    exact (panel w).O.add_mem ht (panel w).O.one_mem
  rintro ⟨i,hi⟩
  apply (integral_all _).mpr
  intro w
  have ht := (integral_all _).mp hi w
  rw [map_mul]
  rw [map_add] at ht
  by_cases hw : w = v
  · subst w
    rw [here]
    rw [here] at ht
    exact add_integral _ _ _ ht
  rw [away hw,mul_one]
  rw [away hw] at ht
  exact ((panel w).O.add_mem_cancel_right (panel w).O.one_mem).mp ht

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox Rankin.Scale Control PlaceRing
open scoped NNReal
variable {v : Place K}

lemma uniformizer_unique (x : Adeles K) (v : Place K)
    {i j : (panel v).K} (hi : (x + liftAdelic v i).2 ∈ Spectrum.O K)
    (hj : (x + liftAdelic v j).2 ∈ Spectrum.O K) : i = j := by
  have h (t : (panel v).K) (ht : (x + liftAdelic v t).2 ∈ Spectrum.O K) :
      atPlace v x.2 + (repr (panel v) t).val / (panel v).π ∈ (panel v).O := by
    rw [←here v ((repr (panel v) t).val / (panel v).π),←map_add]
    exact (integral_all _).mp ht v
  have hk := add_integral _ _ _ (h i hi)
  exact add_left_cancel (((add_iff _ _ hk i).mp (h i hi)).trans
    ((add_iff _ _ hk j).mp (h j hj)).symm)

theorem level_uniformizer (v : Place K) :
    logShift (localUniformizer v) = Real.log (Primes.norm v : ℝ) := by
  obtain ⟨C,hC,h⟩ := exists_compact_mem_nhds (0:realRing K)
  let U := C ×ˢ (Spectrum.O K : Set (FiniteRing K))
  have hu : IsCompact U := hC.prod (compact_int K)
  have h0 : U ∈ 𝓝 (0:Adeles K) := prod_mem_nhds h
    ((open_int K).mem_nhds (show (0:FiniteRing K) ∈ Spectrum.O K from (Spectrum.O K).zero_mem))
  have hm (x : Adeles K) : localUniformizer v x ∈ U ↔ ∃ i, x + liftAdelic v i ∈ U := by
    change (x.1 * 1 ∈ C ∧ (localUniformizer v x).2 ∈ Spectrum.O K) ↔
        ∃ i, x.1 + 0 ∈ C ∧ (x + liftAdelic v i).2 ∈ Spectrum.O K
    rw [mul_one,uniformizer_test]
    simp only [add_zero,exists_and_left]
  have he := from_cosets (localUniformizer v) hu h0 (liftAdelic v) hm
    (fun x i j hi hj ↦ uniformizer_unique x v hi.2 hj.2)
  rw [logShift,he,PlaceRing.size,NNReal.coe_natCast]

lemma atFinite_pow (v : Place K) (k : ℕ) :
    logShift (scaleUnit (atFinite v ((panel v).uniformizer^k))) =
      k * Real.log (Primes.norm v : ℝ) := by
  let f (i : ℕ) := scaleUnit (atFinite v ((panel v).uniformizer^i))
  have h0 : f 0 = ContinuousAddEquiv.refl _ := by
    apply ContinuousAddEquiv.ext
    intro x
    change x * (1,(slot v ((panel v).uniformizer^0)).val) = x
    rw [pow_zero,map_one]
    exact mul_one _
  have hsucc (i : ℕ) : f (i+1) = (f i).trans (localUniformizer v) := by
    apply ContinuousAddEquiv.ext
    intro x
    change x * (1,(slot v ((panel v).uniformizer^(i+1))).val) =
      x * (1,(slot v ((panel v).uniformizer^i)).val) * (1,(slot v (panel v).uniformizer).val)
    rw [pow_succ,map_mul,Units.val_mul,mul_assoc]
    exact congrArg (x * ·) (Prod.ext (one_mul _).symm rfl)
  change logShift (f k) = _
  induction k with
  | zero => rw [h0,logShift_refl,Nat.cast_zero,zero_mul]
  | succ k ih =>
    rw [hsucc,logShift_trans,level_uniformizer,ih,Nat.cast_succ,add_mul,one_mul]


end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

end


-- KMSplit
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox Rankin.Scale Control PlaceRing
open BUFM.Fourier.Paired

section
variable {R S : Type u} [CommRing R] [CommRing S]

lemma joint_ext {M N : Matrix (Ix.{u} n) (Ix.{u} n) (R × S)}
    (ha : (RingHom.fst R S).mapMatrix M = (RingHom.fst R S).mapMatrix N)
    (hb : (RingHom.snd R S).mapMatrix M = (RingHom.snd R S).mapMatrix N) : M = N := by
  apply Matrix.ext
  intro i j
  exact Prod.ext (congrArg (fun x : Matrix _ _ R ↦ x i j) ha)
    (congrArg (fun x : Matrix _ _ S ↦ x i j) hb)

def joinMatrix (g : Matrix (Ix.{u} n) (Ix.{u} n) R) (h : Matrix (Ix.{u} n) (Ix.{u} n) S) :=
  Matrix.of fun i j ↦ (g i j,h i j)

lemma join_inv (g : GL (Ix.{u} n) R) (h : GL (Ix.{u} n) S) :
    joinMatrix g.val h.val * joinMatrix (g⁻¹).val (h⁻¹).val = 1 := by
  apply joint_ext
  · rw [map_mul,map_one]
    exact g.val_inv
  rw [map_mul,map_one]
  exact h.val_inv

def together (g : GL (Ix.{u} n) R × GL (Ix.{u} n) S) : GL (Ix.{u} n) (R × S) where
  val := joinMatrix g.1.val g.2.val
  inv := joinMatrix (g.1⁻¹).val (g.2⁻¹).val
  val_inv := join_inv g.1 g.2
  inv_val := by simpa only [inv_inv] using join_inv g.1⁻¹ g.2⁻¹

variable [TopologicalSpace R] [TopologicalSpace S] [IsTopologicalRing R] [IsTopologicalRing S]

lemma together_cont : Continuous (together (R:=R) (S:=S) (n:=n)) := by
  apply Units.continuous_iff.mpr
  constructor
  · apply continuous_matrix
    exact fun i j ↦ ((Units.continuous_val.comp continuous_fst).matrix_elem i j).prodMk
      ((Units.continuous_val.comp continuous_snd).matrix_elem i j)
  apply continuous_matrix
  exact fun i j ↦ ((Units.continuous_val.comp continuous_fst.inv).matrix_elem i j).prodMk
      ((Units.continuous_val.comp continuous_snd.inv).matrix_elem i j)

def exchange (R S : Type u) [CommRing R] [CommRing S] [TopologicalSpace R] [TopologicalSpace S]
    [IsTopologicalRing R] [IsTopologicalRing S] (n : ℕ) :
    GL (Ix.{u} n) (R × S) ≃ₜ* GL (Ix.{u} n) R × GL (Ix.{u} n) S where
  toFun := parts R S n
  invFun := together
  left_inv g := Units.ext (Matrix.ext fun i j ↦ Prod.ext rfl rfl)
  right_inv g := Prod.ext (Units.ext rfl) (Units.ext rfl)
  map_mul' := map_mul _
  continuous_toFun := parts_cont n
  continuous_invFun := together_cont
end

def split (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    Ambient K n ≃ₜ* Point K n := exchange (realRing K) (FiniteRing K) n

lemma split_rational (g : GL (Ix.{u} n) K) :
    split K n (diagonalEmbedding K n g) = rational g :=
  Prod.ext (Units.ext rfl) (Units.ext rfl)

def finitePart (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    FiniteGL K n →* Ambient K n :=
  (split K n).symm.toMonoidHom.comp (MonoidHom.inr _ _)

lemma finitePart_eq (g : FiniteGL K n) :
    (finitePart K n g).val = joinMatrix 1 g.val := rfl

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open Rankin.Scale Rankin.Minuscule Rankin.Chamber Control PlaceRing AdditiveBox
open CyclicForms.Journal.PrimeEval
variable {d : ℕ} {S : Set (Place K)}

lemma slot_here (v : Place K) (x : (panel v).Fˣ) : atPlace v (slot v x).val = x.val :=
  here _ _

lemma slot_away {v w : Place K} (h : w ≠ v) (x : (panel v).Fˣ) :
    atPlace w (slot v x).val = 1 := away h _

lemma one_torus (v : Place K) (x : Ix.{u} n → (panel v).Fˣ) :
    (onePlace v n ((panel v).fullTorus _ x)).val =
      Matrix.diagonal (fun i ↦ (slot v (x i)).val) := by
  change atOnePlace v ((panel v).fullTorus _ x).val = _
  apply matrix_by_place
  intro w
  conv_rhs => rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
  rcases eq_or_ne w v with rfl | h
  · rw [atOnePlace_eq, Panel.Place.torus_matrix]
    simp only [slot_here]
  rw [atOnePlace_ne h]
  simp only [slot_away h,diagonal_one]

lemma global_torus (v : Place K) (x : Ix.{u} n → (panel v).Fˣ) :
    (finitePart K n (onePlace v n ((panel v).fullTorus _ x))).val =
      Matrix.diagonal (fun i ↦ (atFinite v (x i)).val) := by
  rw [finitePart_eq,one_torus]
  apply joint_ext
  · conv_rhs => rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
    exact Matrix.diagonal_one.symm
  conv_rhs => rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
  rfl

lemma level_torus (v : Place K) (x : Ix.{u} n → (panel v).Fˣ) :
    level (finitePart K n (onePlace v n ((panel v).fullTorus _ x))) =
      ∑ i, logShift (scaleUnit (atFinite v (x i))) := by
  apply coords
  intro y i
  change (y ᵥ* (finitePart K n (onePlace v n ((panel v).fullTorus _ x))).val) i = _
  rw [global_torus,vecMul_diagonal]
  rfl

theorem level_direction (v : Place K) (l : Grid (Fin n)) :
    level (finitePart K n (onePlace v n (direction v l))) =
      Real.log (Primes.norm v : ℝ) * (degree l : ℝ) := by
  rw [direction,tor,level_torus]
  simp only [atFinite_pow,degree,Nat.cast_sum,mul_comm (Real.log _),Finset.sum_mul]
  exact Fintype.sum_equiv Equiv.ulift _ _ (fun _ ↦ rfl)

lemma level_adelic (hd : d ≤ n) (l : Exponents S d) (s : List (Good S)) :
    level (finitePart K n (adelic n l s)) =
      (s.map fun v ↦ Rankin.Euler.lengths S v * (degree (l v).val : ℝ)).sum := by
  induction s with
  | nil => simp [adelic,level_one]
  | cons v s ih =>
    have he : adelic n l (v::s) =
        onePlace v.val n (direction (n:=n) v.val (pad (l v).val)) * adelic n l s := rfl
    rw [he,map_mul,level_add,level_direction,pad_degree hd,ih]
    rfl

theorem level_height (hd : d ≤ n) (l : Exponents S d) :
    level (finitePart K n (adelic n l l.support.toList)) = height l := by
  rw [level_adelic hd,←List.sum_toFinset _ l.support.nodup_toList,Finset.toList_toFinset]
  rfl


end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

end


-- KMUnimodular
section

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 30000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Scale
open MeasureTheory MeasureTheory.Measure Filter Topology TopologicalSpace
open scoped Classical NNReal ENNReal
universe u v w
variable {A : Type u} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A]
open Set

lemma log_cont {X : Type v} [TopologicalSpace X] [LocallyCompactSpace X]
    (e : X → A ≃ₜ+ A)
    (hc : Continuous fun p : X × A ↦ e p.1 p.2)
    (hi : Continuous fun p : X × A ↦ (e p.1).symm p.2) :
    Continuous fun x ↦ logShift (e x) := by
  obtain ⟨⟨f,hf⟩,hC,h₀,hp⟩ := exists_continuous_nonneg_pos (0:A)
  let μ := addHaar (G:=A)
  have hn : (∫ y, f y ∂μ) ≠ 0 :=
    (hf.integral_pos_of_hasCompactSupport_nonneg_nonzero hC h₀ hp).ne'
  have h : Continuous fun x ↦ ∫ y, f (e x y) ∂μ := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    obtain ⟨U,hU,hx⟩ := exists_compact_mem_nhds x
    have hK := (hU.prod (show IsCompact (tsupport f) from hC)).image hi
    refine (continuousOn_integral_of_compact_support (μ:=μ) (s:=U) (f:=fun p y ↦ f (e p y)) hK (hf.comp hc).continuousOn ?_).continuousAt hx
    intro p y hp hy
    by_contra he
    exact hy ⟨(p,e p y),⟨hp,subset_tsupport _ he⟩,(e p).symm_apply_apply _⟩
  have eq : (fun x ↦ (∫ y, f (e x y) ∂μ) / (∫ y, f y ∂μ)) =
      fun x ↦ (stretch (e x) : ℝ) := by
    funext x
    rw [integral_shift,smul_eq_mul,mul_div_cancel_right₀ _ hn,exp_shift]
  apply Continuous.log
  · rw [←eq]
    exact h.div_const _
  exact fun x ↦ (NNReal.coe_pos.mpr (stretch_pos (e x))).ne'

lemma compact_zero {G : Type v} [Group G] [TopologicalSpace G] {L : G → ℝ}
    (hl : Continuous L) (hadd : ∀ x y, L (x*y) = L x + L y)
    (U : Subgroup G) (hU : IsCompact (U:Set G)) (g : G) (hg : g ∈ U) : L g = 0 := by
  obtain ⟨M,hM⟩ := (hU.image hl.abs).bddAbove
  have he (m : ℕ) : L (g^m) = (m:ℝ) * L g := by
    induction m with
    | zero =>
      rw [pow_zero,Nat.cast_zero,zero_mul]
      have h := hadd 1 1
      rw [one_mul] at h
      linarith
    | succ m ih => rw [pow_succ,hadd,ih,Nat.cast_succ,add_mul,one_mul]
  by_contra hn
  obtain ⟨m,hm⟩ := exists_nat_gt (M / |L g|)
  have h : |L (g^m)| ≤ M := hM ⟨_,U.pow_mem hg m,rfl⟩
  rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg m)] at h
  exact (not_lt_of_ge h) ((div_lt_iff₀ (abs_pos.mpr hn)).mp hm)

end BUFM.PositiveBG.Rankin.Scale
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Rankin.Pivot
open Matrix Finset
open scoped Classical
universe u v
variable {R : Type v} [CommRing R] {I : Type u} [Fintype I] [DecidableEq I]

/-- A two-entry stable range condition. -/
def Stable (R : Type v) [CommRing R] :=
  ∀ x y : R, ∃ r : R, IsUnit (x + r*(1-y*x))

def spike (i : I) (x : I → R) : Matrix I I R :=
  Matrix.of fun a b ↦ if a = i then x b else 0

lemma spike_mul (i : I) (x : I → R) (g : Matrix I I R) (a b : I) :
    (spike i x * g) a b = if a = i then ∑ k, x k * g k b else 0 := by
  by_cases h : a = i <;> simp [Matrix.mul_apply,spike,h]

lemma flip_mul (i : I) (x : I → R) (g : Matrix I I R) (a b : I) :
    ((spike i x)ᵀ * g) a b = x a * g i b := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · simp [spike]
  · exact fun k _ h ↦ by simp [spike,h]
  simp

lemma spike_nil (i : I) {x : I → R} (hx : x i = 0) : spike i x * spike i x = 0 := by
  ext a b
  rw [spike_mul,Matrix.zero_apply]
  split
  · apply sum_eq_zero
    intro k _
    by_cases h : k = i <;> simp [spike,h,hx]
  rfl

def shear (N : Matrix I I R) (h : N*N=0) : GL I R where
  val := 1+N
  inv := 1-N
  val_inv := by rw [mul_sub,mul_one,add_mul,one_mul,h]; abel
  inv_val := by rw [sub_mul,one_mul,mul_add,mul_one,h]; abel

def upper (i : I) {x : I → R} (hx : x i = 0) := shear _ (spike_nil i hx)
def lower (i : I) {x : I → R} (hx : x i = 0) :=
  shear (spike i x)ᵀ (by rw [←transpose_mul,spike_nil i hx,transpose_zero])

lemma upper_mul (i : I) {x : I → R} (hx : x i = 0) (g : GL I R) (a b : I) :
    (upper i hx * g).val a b =
      g.val a b + if a = i then ∑ k, x k * g.val k b else 0 := by
  change ((1+spike i x)*g.val) a b = _
  rw [add_mul,one_mul,Matrix.add_apply,spike_mul]

lemma lower_mul (i : I) {x : I → R} (hx : x i = 0) (g : GL I R) (a b : I) :
    (lower i hx * g).val a b = g.val a b + x a * g.val i b := by
  change ((1+(spike i x)ᵀ)*g.val) a b = _
  rw [add_mul,one_mul,Matrix.add_apply,flip_mul]

def diagonalGL : (I → Rˣ) →* GL I R where
  toFun t := {
    val := Matrix.diagonal (fun i ↦ (t i).val)
    inv := Matrix.diagonal (fun i ↦ (t i).inv)
    val_inv := by simp [Matrix.diagonal_mul_diagonal]
    inv_val := by simp [Matrix.diagonal_mul_diagonal] }
  map_one' := Units.ext diagonal_one
  map_mul' _ _ := Units.ext (Matrix.diagonal_mul_diagonal _ _).symm

def focus (i : I) (r : Rˣ) := diagonalGL (Pi.mulSingle i r)

lemma focus_mul (i : I) (r : Rˣ) (g : GL I R) (a b : I) :
    (focus i r * g).val a b = (if a = i then r.val else 1) * g.val a b := by
  rw [Units.val_mul,focus]
  change (Matrix.diagonal (fun k ↦ (Pi.mulSingle (f:=fun _ ↦ Rˣ) i r k).val) * g.val) a b = _
  rw [diagonal_mul]
  by_cases h : a = i 
  · subst a; simp
  simp [h]

lemma mul_focus (i : I) (r : Rˣ) (g : GL I R) (a b : I) :
    (g * focus i r).val a b = g.val a b * (if b = i then r.val else 1) := by
  rw [Units.val_mul,focus]
  change (g.val * Matrix.diagonal (fun k ↦ (Pi.mulSingle (f:=fun _ ↦ Rˣ) i r k).val)) a b = _
  rw [mul_diagonal]
  by_cases h : b = i 
  · subst b; simp
  simp [h]

end BUFM.PositiveBG.Rankin.Pivot
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Rankin.Pivot
open Matrix Finset
open scoped Classical
universe u v
variable {R : Type v} [CommRing R] {I : Type u} [Fintype I] [DecidableEq I]

def permute (σ : Equiv.Perm I) : Matrix I I R :=
  Matrix.of fun a b ↦ if σ a = b then 1 else 0

lemma perm_mul (σ : Equiv.Perm I) (g : Matrix I I R) (a b : I) :
    (permute (R:=R) σ * g) a b = g (σ a) b := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (σ a)]
  · simp [permute]
  · exact fun k _ h ↦ by simp [permute,h.symm]
  simp

lemma permute_mul_inv (σ : Equiv.Perm I) : permute (R:=R) σ * permute σ.symm = 1 := by
  ext i j
  rw [perm_mul]
  simp [permute,Matrix.one_apply]

def shuffle (R : Type v) [CommRing R] (σ : Equiv.Perm I) : GL I R :=
  ⟨permute σ,permute σ.symm,permute_mul_inv σ,permute_mul_inv σ.symm⟩

lemma exchange (i j : I) (z : Rˣ) :
    focus i z * shuffle R (Equiv.swap i j) = shuffle R (Equiv.swap i j) * focus j z := by
  apply Units.ext
  ext a b
  rw [focus_mul,mul_focus]
  change _ * permute _ a b = permute _ a b * _
  by_cases h : Equiv.swap i j a = b
  · subst b
    have he : Equiv.swap i j a = j ↔ a = i := by
      exact ⟨fun h ↦ (Equiv.swap i j).injective (h.trans (Equiv.swap_apply_left i j).symm),
        fun h ↦ h.symm ▸ Equiv.swap_apply_left i j⟩
    simp only [permute,Matrix.of_apply,if_true,he,mul_one,one_mul]
  simp [permute,h]

structure Character (φ : GL I R → ℝ) : Prop where
  add : ∀ x y, φ (x*y) = φ x + φ y

variable {φ : GL I R → ℝ} (h : Character φ)
include h

lemma Character.zero : φ 1 = 0 := by
  have he := h.add 1 1
  rw [one_mul] at he
  linarith

lemma Character.neg (g : GL I R) : φ g⁻¹ = -φ g := by
  have he := h.add g g⁻¹
  rw [mul_inv_cancel,h.zero] at he
  linarith

lemma Character.flip {g : GL I R} (e : GL I R) (he : e * g = g⁻¹ * e) : φ g = 0 := by
  have hh := congrArg φ he
  rw [h.add,h.add,h.neg] at hh
  linarith

lemma Character.upper (i : I) {x : I → R} (hx : x i = 0) : φ (upper i hx) = 0 := by
  apply h.flip (focus i (-1))
  apply Units.ext
  ext a b
  rw [focus_mul,mul_focus]
  change _ * (1+spike i x) a b = (1-spike i x) a b * _
  by_cases ha : a = i <;> by_cases hb : b = i
  · subst a; subst b; simp [spike,hx]
  · subst a; simp [spike,hb,Ne.symm hb,Matrix.one_apply]
  · subst b; simp [spike,ha,Matrix.one_apply]
  simp [spike,ha,hb]

lemma Character.lower (i : I) {x : I → R} (hx : x i = 0) : φ (lower i hx) = 0 := by
  apply h.flip (focus i (-1))
  apply Units.ext
  ext a b
  rw [focus_mul,mul_focus]
  change _ * (1+(spike i x)ᵀ) a b = (1-(spike i x)ᵀ) a b * _
  by_cases ha : a = i <;> by_cases hb : b = i
  · subst a; subst b; simp [spike,hx]
  · subst a; simp [spike,hb,Ne.symm hb,Matrix.one_apply]
  · subst b; simp [spike,ha,Matrix.one_apply]
  simp [spike,ha,hb]

lemma Character.diag_sum (u : I → Rˣ) :
    φ (diagonalGL u) = ∑ i, φ (focus i (u i)) := by
  have hprod (s : Finset I) :
      φ (diagonalGL (∏ i ∈ s, Pi.mulSingle i (u i))) = ∑ i ∈ s, φ (focus i (u i)) := by
    induction s using Finset.induction_on with
    | empty => simp [h.zero]
    | insert i s hi ih => rw [prod_insert hi,sum_insert hi,map_mul,h.add,ih]; rfl
  have he : ∏ i, Pi.mulSingle (f:=fun _ ↦ Rˣ) i (u i) = u := by
    funext j
    rw [Finset.prod_apply,prod_eq_single j]
    · simp
    · exact fun i _ hi ↦ Pi.mulSingle_eq_of_ne hi.symm _
    simp
  simpa only [he] using hprod univ

lemma Character.focus_zero (hC : ∀ t : Rˣ, φ (diagonalGL (fun _ ↦ t)) = 0)
    (i : I) (z : Rˣ) : φ (focus i z) = 0 := by
  have he (j : I) : φ (focus j z) = φ (focus i z) := by
    have hh := congrArg φ (exchange j i z)
    rw [h.add,h.add] at hh
    linarith
  have hh := hC z
  rw [h.diag_sum] at hh
  simp only [he,sum_const,card_univ,nsmul_eq_mul] at hh
  haveI : Nonempty I := ⟨i⟩
  exact (mul_eq_zero.mp hh).resolve_left (by positivity)

end BUFM.PositiveBG.Rankin.Pivot
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Rankin.Pivot
open Matrix Finset
open scoped Classical
universe u v
variable {R : Type v} [CommRing R] {I : Type u} [Fintype I] [DecidableEq I]

def Fixed (g : GL I R) (j : I) : Prop := ∀ a, g.val a j = if a = j then 1 else 0

lemma Fixed.act (f g : GL I R) {j : I} (h : Fixed g j) (a : I) :
    (f*g).val a j = f.val a j := by
  rw [Units.val_mul,Matrix.mul_apply,Finset.sum_eq_single j]
  · simp [h j]
  · exact fun i _ hi ↦ by rw [h i,if_neg hi,mul_zero]
  simp

lemma Fixed.inv {g : GL I R} {j : I} (h : Fixed g j) : Fixed g⁻¹ j := by
  intro a
  rw [←Fixed.act _ g h,inv_mul_cancel,Units.val_one,Matrix.one_apply]

lemma Fixed.comp {f g : GL I R} {j : I} (hf : Fixed f j) (hg : Fixed g j) :
    Fixed (f*g) j := fun a ↦ (Fixed.act _ _ hg a).trans (hf a)

variable {φ : GL I R → ℝ} (h : Character φ)
include h

lemma Character.pivot (hs : Stable R) (i : I) (g : GL I R) :
    ∃ f : GL I R, φ f = φ g ∧ IsUnit (f.val i i) ∧
      ∀ j, Fixed g j → j ≠ i → Fixed f j := by
  obtain ⟨r,hr⟩ := hs (g.val i i) ((g⁻¹).val i i)
  let u (k : I) := r * ((g⁻¹).val i k - if k = i then (g⁻¹).val i i else 0)
  have hu : u i = 0 := by simp [u]
  refine ⟨Pivot.upper i hu * g,by rw [h.add,h.upper,zero_add],?_,?_⟩
  · rw [upper_mul,if_pos rfl]
    have he : ∑ k, u k * g.val k i =
        r * (1 - (g⁻¹).val i i * g.val i i) := by
      simp only [u,mul_assoc,sub_mul,←Finset.mul_sum,Finset.sum_sub_distrib,←Matrix.mul_apply,
        show (g⁻¹).val * g.val = 1 from g.inv_val,Matrix.one_apply_eq]
      simp
    rwa [he]
  intro j hj hji
  apply Fixed.comp _ hj
  intro a
  have hz : u j = 0 := by
    simp only [u,hj.inv i,if_neg (Ne.symm hji),if_neg hji,sub_zero,mul_zero]
  change (1 + spike i u) a j = _
  simp [Matrix.one_apply,spike,hz]

lemma Character.column (hs : Stable R) (hC : ∀ t : Rˣ, φ (diagonalGL fun _ ↦ t) = 0)
    (i : I) (g : GL I R) :
    ∃ f : GL I R, φ f = φ g ∧ Fixed f i ∧ ∀ j, Fixed g j → j ≠ i → Fixed f j := by
  obtain ⟨a,ha,hu,hj⟩ := h.pivot hs i g
  obtain ⟨z,hz⟩ := hu
  let b := focus i z⁻¹ * a
  have hb : b.val i i = 1 := by
    unfold b
    rw [focus_mul,if_pos rfl,←hz]
    exact z.inv_val
  have hc (j : I) (hg : Fixed g j) (hji : j ≠ i) : Fixed b j := by
    apply Fixed.comp _ (hj j hg hji)
    intro k
    have h' := focus_mul i z⁻¹ 1 k j
    rw [mul_one,Units.val_one,Matrix.one_apply] at h'
    rw [h']
    by_cases hk : k = j
    · subst k; simp [hji]
    simp [hk]
  let u (k : I) := (if k = i then 1 else 0) - b.val k i
  have hu : u i = 0 := by simp [u,hb]
  refine ⟨Pivot.lower i hu * b,?_,?_,?_⟩
  · unfold b
    rw [h.add,h.lower,h.add,h.focus_zero hC,ha,zero_add,zero_add]
  · intro k
    rw [lower_mul,hb,mul_one]
    simp only [u]
    ring
  intro j hg hji
  apply Fixed.comp _ (hc j hg hji)
  intro k
  change (1+(spike i u)ᵀ) k j = _
  simp [spike,hji,Matrix.one_apply]

theorem Character.zero_of_scalar (hs : Stable R)
    (hC : ∀ t : Rˣ, φ (diagonalGL fun _ ↦ t) = 0) (g : GL I R) : φ g = 0 := by
  have H (s : Finset I) : ∃ f : GL I R, φ f = φ g ∧ ∀ i ∈ s, Fixed f i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨g,rfl,by simp⟩
    | insert i s hi ih =>
      obtain ⟨a,ha,hs'⟩ := ih
      obtain ⟨f,hf,hfi,hfj⟩ := h.column hs hC i a
      refine ⟨f,hf.trans ha,fun j hj ↦ ?_⟩
      rcases mem_insert.mp hj with rfl|hj
      · exact hfi
      exact hfj j (hs' j hj) (ne_of_mem_of_not_mem hj hi)
  obtain ⟨f,hf,h'⟩ := H univ
  have he : f = 1 := by
    apply Units.ext
    ext i j
    rw [h' j (mem_univ j) i,Units.val_one,Matrix.one_apply]
  rw [←hf,he,h.zero]


end BUFM.PositiveBG.Rankin.Pivot
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox Rankin.Pivot Control PlaceRing

lemma step_final (P : Panel.Place.{u}) (x y : P.F) (hx : x ∈ P.O) (hy : y ∈ P.O) :
    ∃ r t : P.F, r ∈ P.O ∧ t ∈ P.O ∧ (x + r * (1-y*x))*t = 1 := by
  let a : P.O := ⟨x,hx⟩
  let b : P.O := ⟨y,hy⟩
  have he : ∃ r : P.O, P.red (a + r*(1-b*a)) ≠ 0 := by
    by_cases h : P.red a = 0
    · exact ⟨1,by simp [h]⟩
    exact ⟨0,by simpa using h⟩
  obtain ⟨r,hr⟩ := he
  obtain ⟨t,ht⟩ := (P.unit _ hr).exists_right_inv
  exact ⟨r.val,t.val,r.property,t.property,congrArg Subtype.val ht⟩

lemma step_field (P : Panel.Place.{u}) (x y : P.F) :
    ∃ r t : P.F, r ∈ P.O ∧ (x ∈ P.O → y ∈ P.O → t ∈ P.O) ∧ (x + r*(1-y*x))*t = 1 := by
  by_cases h : x ∈ P.O ∧ y ∈ P.O
  · obtain ⟨r,t,hr,ht,e⟩ := step_final P x y h.1 h.2
    exact ⟨r,t,hr,fun _ _ ↦ ht,e⟩
  have hk (t : P.F) (hx : x ∈ P.O) (hy : y ∈ P.O) : t ∈ P.O := (h ⟨hx,hy⟩).elim
  by_cases he : x = 0
  · exact ⟨1,1,P.O.one_mem,hk _,by simp [he]⟩
  exact ⟨0,x⁻¹,P.O.zero_mem,hk _,by simp [he]⟩

lemma stable_real (K : Type u) [Field K] [NumberField K] : Stable (realRing K) := by
  intro x y
  let r : realRing K := ⟨fun s ↦ if x.val s = 0 then 1 else 0,by
    intro s
    simp only [x.property s,map_eq_zero_iff _ (starRingEnd ℂ).injective]
    by_cases h : x.val s = 0 <;> simp [h]⟩
  let z := x + r * (1-y*x)
  let t : realRing K := ⟨fun s ↦ (z.val s)⁻¹,fun s ↦ by dsimp only; rw [z.property s,map_inv₀]⟩
  refine ⟨r,isUnit_iff_exists_inv.mpr ⟨t,?_⟩⟩
  apply Subtype.ext
  funext s
  change z.val s * (z.val s)⁻¹ = 1
  apply mul_inv_cancel₀
  change x.val s + (if x.val s = 0 then 1 else 0) * (1-y.val s*x.val s) ≠ 0
  by_cases hx : x.val s = 0 <;> simp [hx]

lemma integral_image (v : Place K) (x : (panel v).F) (hx : x ∈ (panel v).O) :
    component v x ∈ HeightOneSpectrum.adicCompletionIntegers K (FiniteUnits.spectrum v) := by
  rw [← IntegralFamily.intoIntegers_val v (⟨x,hx⟩ : (panel v).O)]
  exact (IntegralFamily.intoIntegers v ⟨x,hx⟩).property

def stitch (a : ∀ v : Place K, (panel v).F)
    (h : ∀ᶠ i : HeightOneSpectrum (𝓞 K) in cofinite,
      a (FiniteUnits.place i) ∈ (panel (FiniteUnits.place i)).O) : FiniteRing K :=
  ⟨fun i ↦ component (FiniteUnits.place i) (a (FiniteUnits.place i)),
    h.mono fun i hi ↦ integral_image (FiniteUnits.place i) _ hi⟩

lemma stitch_at (a : ∀ v : Place K, (panel v).F) (h) (v : Place K) :
    atPlace v (stitch a h) = a v := (component v).symm_apply_apply _

lemma restricted (x : FiniteRing K) :
    ∀ᶠ i : HeightOneSpectrum (𝓞 K) in cofinite,
      atPlace (FiniteUnits.place i) x ∈ (panel (FiniteUnits.place i)).O :=
  x.property.mono (fun i hi ↦ (integral_entry x (FiniteUnits.place i)).mpr hi)

lemma stable_finite (K : Type u) [Field K] [NumberField K] : Stable (FiniteRing K) := by
  intro x y
  choose r t hr ht he using fun v ↦ step_field (panel v) (atPlace v x) (atPlace v y)
  let a := stitch r (Eventually.of_forall fun _ ↦ hr _)
  let b := stitch t ((restricted x).and (restricted y) |>.mono
    fun _ hi ↦ ht _ hi.1 hi.2)
  refine ⟨a,isUnit_iff_exists_inv.mpr ⟨b,determine (fun v ↦ ?_)⟩⟩
  unfold a b
  simp only [map_mul,map_add,map_sub,map_one,stitch_at]
  exact he v

theorem stable_adelic (K : Type u) [Field K] [NumberField K] : Stable (Adeles K) := by
  intro x y
  obtain ⟨r,hr⟩ := stable_real K x.1 y.1
  obtain ⟨s,hs⟩ := stable_finite K x.2 y.2
  obtain ⟨a,ha⟩ := hr.exists_right_inv
  obtain ⟨b,hb⟩ := hs.exists_right_inv
  exact ⟨(r,s),isUnit_iff_exists_inv.mpr ⟨(a,b),Prod.ext ha hb⟩⟩


end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Rankin.Pivot
open Matrix Finset
open scoped Classical
universe u v
variable {R : Type v} [CommRing R] {I : Type u} [Fintype I] [DecidableEq I]

open MeasureTheory MeasureTheory.Measure TopologicalSpace
lemma commute_scalar (r : Rˣ) (g : GL I R) :
    g * diagonalGL (fun _ ↦ r) = diagonalGL (fun _ ↦ r) * g := by
  apply Units.ext
  ext i j
  change (g.val * diagonal (fun _ : I ↦ r.val)) i j = (diagonal (fun _ : I ↦ r.val) * g.val) i j
  rw [diagonal_mul,mul_diagonal,mul_comm]

theorem right_invariant {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegular]
    (H : ∀ φ : G → ℝ, (∀ a b, φ (a*b) = φ a + φ b) →
        (∀ z, (∀ x, x*z = z*x) → φ z = 0) → ∀ g, φ g = 0) :
    μ.IsMulRightInvariant := by
  let φ (g : G) := Real.log (modularCharacterFun g : ℝ)
  have hp (g : G) : 0 < (modularCharacterFun g : ℝ) := modularCharacterFun_pos _
  have h (g k : G) : φ (g*k) = φ g + φ k := by
    unfold φ
    rw [modularCharacterFun_map_mul,NNReal.coe_mul,Real.log_mul (hp _).ne' (hp _).ne']
  have hc (z : G) (hz : ∀ x, x*z = z*x) : φ z = 0 := by
    unfold φ
    have he := modularCharacterFun_eq_haarScalarFactor μ z
    simp only [hz,map_mul_left_eq_self,haarScalarFactor_self] at he
    rw [he,NNReal.coe_one,Real.log_one]
  constructor
  intro g
  have he := H φ h hc g
  have hv : modularCharacterFun g = 1 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_one,←Real.exp_log (hp g),show Real.log _ = _ from he,Real.exp_zero]
  rw [map_right_mul_eq_modularCharacterFun_smul,hv,one_smul]

theorem unimodular [TopologicalSpace (GL I R)] [IsTopologicalGroup (GL I R)]
    [LocallyCompactSpace (GL I R)] [MeasurableSpace (GL I R)] [BorelSpace (GL I R)]
    [SecondCountableTopology (GL I R)] (hs : Stable R) (μ : Measure (GL I R))
    [μ.IsHaarMeasure] [μ.InnerRegular] : μ.IsMulRightInvariant :=
  right_invariant μ fun _ h hc ↦ (Character.mk h).zero_of_scalar hs (fun t ↦ hc _ (commute_scalar t))


end BUFM.PositiveBG.Rankin.Pivot
end

end
