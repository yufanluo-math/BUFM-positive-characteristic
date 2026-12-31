import CoreBatch10077
import CoreBatch19152
import CoreBatch16199
import CoreBatch19144


-- KMOverlap
section




/-! # Common cuspidal summands of two equal-degree products
This is a reduction, not an assertion of strong multiplicity one. -/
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

open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
open LocalLanglands.SmoothDual

/-- Two positive-rank products of spherical polynomials having equal
total rank and coinciding away from finitely many primes share at
least one cusp. No multiplicity equality is imposed. -/
def CommonSummand.{a} : Prop :=
  ∀ {F I : Type a} [Field F] [NumberField F] [Fintype I]
    (d : I → ℕ) (π : ∀ i, IntegralSpace F (d i)),
    (∀ i, Admissibility (π i).minimal) →
    Pairwise (fun i j ↦ ¬ Isomorphic (K:=F) ⟨d i,π i⟩ ⟨d j,π j⟩) →
    ∀ b c : I → ℕ, 0 < ∑ i, b i * d i →
    (∑ i, b i * d i) = (∑ i, c i * d i) →
    (∀ᶠ v : Place F in cofinite, ∃ M : ∀ i, ParameterMatrix.{a} (d i),
      (∀ i, spherical (π i).read v (M i)) ∧
      (∏ i, (M i).val.charpoly ^ b i) = ∏ i, (M i).val.charpoly ^ c i) →
    ∃ i, 0 < b i ∧ 0 < c i

theorem CommonSummand.independence (h : CommonSummand.{u})
    (H : ∀ (K : Type u) [Field K] [NumberField K], IntegralLevels.InfiniteFrobenius K) :
    matrixIndependence.{u} := by
  intro F I _ _ _ d π ha hi S hs A hA c hc k
  by_contra hk
  letI := infinitely_many_places (H F)
  obtain ⟨v₀,hv₀⟩ := hs.exists_not_mem
  choose a hh he using fun i v ↦ (hA i v).list
  have hn (i : I) (v : (Sᶜ : Set (Place F))) : ∀ j, a i v j ≠ 0 := by
    letI : Nonempty (Ix.{u} (d i)) := ⟨⟨⟨0,(π i).positive⟩⟩⟩
    have hd := OperatorTest.determinant complexLift.{u}.toRingHom (a:=a i v) (hh i v)
    rw [Matrix.det_diagonal] at hd
    exact fun j => Finset.prod_ne_zero_iff.mp hd j (Finset.mem_univ j)
  have ht (v : (Sᶜ : Set (Place F))) (m : ℕ) (hm : 0 < m) :
      ∑ i, c i * ∑ j, a i v j ^ m = 0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (hc v m hm)
    intro i _
    letI : Nonempty (Ix.{u} (d i)) := ⟨⟨⟨0,(π i).positive⟩⟩⟩
    exact congrArg (c i * ·) (Patch.eigen_trace (he i v) m).symm
  obtain ⟨b,w,hb,hd,hr,hp⟩ :=
    Rankin.Integral.product_relation (a := a) ⟨v₀,hv₀⟩ hn hk ht
  simp only [Ix,Fintype.card_ulift,Fintype.card_fin] at hr
  have hb' : 0 < ∑ i, b i * d i := Finset.sum_pos' (fun i _ => Nat.zero_le _)
    ⟨k,Finset.mem_univ k,Nat.mul_pos hb (π k).positive⟩
  have hp' : ∀ᶠ v : Place F in cofinite, ∃ M : ∀ i, ParameterMatrix.{u} (d i),
      (∀ i, spherical (π i).read v (M i)) ∧
      (∏ i, (M i).val.charpoly ^ b i) = ∏ i, (M i).val.charpoly ^ w i := by
    apply (show ∀ᶠ v : Place F in cofinite, v ∉ S from hs.eventually_cofinite_nmem).mono
    intro v hv
    let t : (Sᶜ : Set (Place F)) := ⟨v,hv⟩
    refine ⟨fun i => A i t,fun i => hA i t,?_⟩
    simp only [he,LocalBasis.diagonal_poly]
    exact hp t
  obtain ⟨i,hi,hj⟩ := h d π ha hi b w hb' hr hp'
  rcases hd i with e|e
  · exact hi.ne' e
  exact hj.ne' e

theorem multiplicity_from_duality (hG : GelfandKazhdan.{u}) {Z : HigherCharacters.{u}}
    (U : Z.SpectrumLaws) : multiplicityOne.{u} :=
  Shalika.multiplicity
    (Whittaker.shalika (Whittaker.finiteUniqueness hG) Whittaker.infinite_uniqueness)
    U.arithmetic.proper.simple.scalar.spectral.laws.full.full.full.full.unitary

theorem CommonSummand.matrices (h : CommonSummand.{u})
    (H : ∀ (K : Type u) [Field K] [NumberField K], IntegralLevels.InfiniteFrobenius K)
    (hG : GelfandKazhdan.{u}) {Z : HigherCharacters.{u}} (U : Z.SpectrumLaws) :
    MatrixIndependence.{u} :=
  ⟨multiplicity_from_duality hG U,h.independence H⟩

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- KMMellinLaws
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

lemma norm_dual (X : IntegralSpace K n) : OnUnitarySpectrum (Estimate.normalize X).dual := by
  obtain ⟨ω,hω,hu⟩ := Estimate.norm_unitary X
  refine ⟨_,Mirror.dual_central hω,fun x ↦ ?_⟩
  rw [MonoidHom.inv_apply,Units.val_inv_eq_inv_val,norm_inv,hu,inv_one]

/-- The archimedean and global unfolding input in terms of actual unitary
classical spaces and global functionals. -/
structure MellinLaws.{a} : Prop where
  self : ∀ {F : Type a} [Field F] [NumberField F] {r : ℕ} (X : IntegralSpace F r),
    Admissibility X.minimal → ∀ S : Set (Place F), S.Finite → prepared X S →
      Mellin (Estimate.normalize X) (Estimate.normalize X).dual S True
  cross : ∀ {F : Type a} [Field F] [NumberField F] {r t : ℕ}
    (X : IntegralSpace F r) (Y : IntegralSpace F t),
    Admissibility X.minimal → Admissibility Y.minimal →
    ¬ Isomorphic (K:=F) ⟨r,X⟩ ⟨t,Y⟩ → growth X = growth Y →
    ∀ S : Set (Place F), S.Finite → prepared X S → prepared Y S →
      Mellin (Estimate.normalize X) (Estimate.normalize Y).dual S False

theorem MellinLaws.complete (H : MellinLaws.{u})
    (compact : ∀ {F : Type u} [Field F] [NumberField F] {r : ℕ} (X : ClassicalSpace F r),
      OnUnitarySpectrum X → Admissibility X.discrete.toMinimal) : RankinSelberg.{u} := by
  apply Unfolding.full
  exact {
    self := fun X hX S hs hx ↦ (H.self X hX S hs hx).torus
      (compact _ (Estimate.norm_unitary X)) (compact _ (norm_dual X)) hx hx
    cross := fun X Y hX hY hn he S hs hx hy ↦ (H.cross X Y hX hY hn he S hs hx hy).torus
      (compact _ (Estimate.norm_unitary X)) (compact _ (norm_dual Y)) hx hy }

theorem MellinLaws.of_spectrum (H : MellinLaws.{u})
    (hG : LocalLanglands.SmoothDual.GelfandKazhdan.{u})
    {Z : HigherCharacters.{u}} (U : Z.SpectrumLaws) : MatrixIndependence.{u} := by
  have A := U.arithmetic.proper.simple.scalar.spectral.laws.full.full.full.full.unitary
  exact ⟨multiplicity_from_duality hG U,
    JacquetShalika.matrices (H.complete (fun X _ ↦ integralAdmissible A X.ordinary)).independence⟩


end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end
