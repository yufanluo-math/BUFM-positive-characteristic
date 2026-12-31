import CoreBatch10838
import CoreBatch16112
import CoreBatch00595
import CoreBatch00499
import CoreBatch00456
import ArchimedeanMinors
import FiniteFlagSpace
import CoreBatch00615


-- NormComparison
section



/-! # Inert local tests from actual twisted diagonal representatives -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 1120000
set_option synthInstance.maxHeartbeats 1120000
namespace DefiniteCatalogue
open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}
open LocalIndices LocalIndices.Roster
open CMFactors.CuspidalBlocks Completions
variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
open LocalWD.LinearLabels
open CMFactors.FullComponents.LocalFactors
open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}
variable {ι κ : Type u} [Fintype ι] [Fintype κ]
open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods
open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}
open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical
open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 1120000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


variable {Ξ : InertDecompositions Q}

def normTest (Ξ : InertDecompositions Q) (v : Place K) (M : localIrrep Q v)
    (p : Polynomial ℂ) : Prop :=
  ∃ t : Twisted.Diag n, ((∃ x, x ≠ 0 ∧ PairOperators.fixed M x) ∧
    ∃ hs : ¬ Completions.SplitAt J v,
      ((Ξ.chart v hs).A.principal (Twisted.component t)).Constituent M.r) ∧
    p = (Twisted.square t).charpoly

theorem normTest_iff (Ξ : InertDecompositions Q) (v : Place K) (M : localIrrep Q v)
    (p : Polynomial ℂ) : normTest Ξ v M p ↔
      ∃ a, Ξ.inert.torus.represents v M a ∧ p = standardPolynomial a := by
  constructor
  · rintro ⟨t,ht,hp⟩
    exact ⟨Twisted.component t,ht,hp.trans (Twisted.norm_poly _)⟩
  · rintro ⟨a,ha,hp⟩
    refine ⟨Twisted.choose a,?_,?_⟩
    · rw [Twisted.section_eq]
      exact ha
    · rw [Twisted.norm_poly,Twisted.section_eq,hp]

def normComparison (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) (T : LocalSupport.Bijections R₂)
    (hQ : usualCharts Q) (d : localSource Q) (s : Multiset (X.Term K')) : Prop :=
  ∀ᶠ y : Place K' in cofinite,
    let v := Reduction.below K y
    if hs : Completions.SplitAt J v then
      let z := selectedPrime J v
      let G := pull E hs (sourceParameter T hQ hs (d.parts v)) z (above_selected J v)
      let M := G.r (LocalWeil.frob (reference z))⁻¹
      euler s y = if y = z then M.val.charpoly else M⁻¹.val.charpoly
    else normTest Ξ v (d.parts v) (euler s y)

theorem normComparison_iff {s : Multiset (X.Term K')} :
    normComparison Ξ E T hQ d s ↔ weakPolynomials Ξ.inert.torus E T hQ d s := by
  unfold normComparison weakPolynomials
  simp only [normTest_iff]

def normList (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) (T : LocalSupport.Bijections R₂)
    (hQ : usualCharts Q) (d : localSource Q) (X : LocalWD.Catalogue.{u}) (y : Place K')
    (D : LocalWD.Parameter (reference y) n) : Prop :=
  ∃ (I : Type u) (_ : Fintype I) (g : I → X.Term K'),
    normComparison Ξ E T hQ d (Finset.univ.val.map g) ∧ Nonempty (Joined y g D)

theorem normList_iff :
    normList Ξ E T hQ d X y D ↔ individualList Ξ.inert.torus E T hQ d X y D := by
  unfold normList individualList
  simp only [normComparison_iff]

def normAtInert (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) (T : LocalSupport.Bijections R₂)
    (hQ : usualCharts Q) (d : localSource Q) (X : LocalWD.Catalogue.{u}) (y : Place K') : Prop :=
  ∃ (I : Type u) (_ : Fintype I) (g : I → X.Term K'),
    normComparison Ξ E T hQ d (Finset.univ.val.map g) ∧
    (∀ i, ((termData (g i)).localAt y).unramified) ∧
    normTest Ξ (Reduction.below K y) (d.parts (Reduction.below K y)) (euler (Finset.univ.val.map g) y)

theorem normAtInert_iff :
    normAtInert Ξ E T hQ d X y ↔ inertList Ξ.inert.torus E T hQ d X y := by
  unfold normAtInert inertList
  simp only [normComparison_iff,normTest_iff]
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- NormTransfers
section


/-! # Reading the two transfers on normalized principal series -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 1120000
set_option synthInstance.maxHeartbeats 1120000
namespace DefiniteCatalogue
open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}
open LocalIndices LocalIndices.Roster
open CMFactors.CuspidalBlocks Completions
variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
open LocalWD.LinearLabels
open CMFactors.FullComponents.LocalFactors
open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}
variable {ι κ : Type u} [Fintype ι] [Fintype κ]
open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods
open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}
open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical
open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 1120000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


variable {Ξ : InertDecompositions Q}

def normLists (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) (hQ : usualCharts Q) (d : localSource Q) : Prop :=
  (∃ Z : Published.CuspidalModel.Centers Y A K', Z.arch d.a ∧
     normComparison Ξ E Y.correspondence hQ d (Finset.univ.val.map (shiftedTerms Z))) ∧
    (∀ (v : Place K) (hs : Completions.SplitAt J v),
      normList Ξ E Y.correspondence hQ d Y.packets.spectrum.catalogue (selectedPrime J v)
        (SplitPair.pull E hs (sourceParameter Y.correspondence hQ hs (d.parts v)) _
          (above_selected J v))) ∧
    ∀ y : Place K', ¬ Completions.SplitAt J (Reduction.below K y) →
      HasFixed ((d.parts (Reduction.below K y)).r.comp (Q.B.K (Reduction.below K y)).subtype) →
      normAtInert Ξ E Y.correspondence hQ d Y.packets.spectrum.catalogue y

theorem normLists_iff :
    normLists Y A Ξ E hQ d ↔ placewiseLists Y A Ξ.inert.torus E hQ d := by
  unfold normLists placewiseLists
  simp only [normComparison_iff,normList_iff,normAtInert_iff]

def normDescent (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  let X := Y.packets.spectrum.catalogue
  ∀ {S : Set (Place K)} {ℓ : ℕ}, Admissible J S ℓ →
  ∀ U : Subgroup (∀ v, Q.B.K v), ProductLevel S ℓ U →
  ∀ π : (X.cusps K' n).Rep, CM J → (X.cusps K' n).zero π →
  (∀ s, ActsAsConjugation s → ConjugateDual A π s) →
  (∀ y : Place K', Reduction.below K y ∉ S → ((X.cusps K' n).finitePart π |>.localAt y).unramified) →
  ∃ d : localSource Q, (∀ v ∉ S, HasFixed ((d.parts v).r.comp (Q.B.K v).subtype)) ∧
    normComparison Ξ E Y.correspondence hQ d ({⟨n,π⟩} : Multiset (X.Term K')) ∧
    ∃ s : Multiset (X.Term K'), normComparison Ξ E Y.correspondence hQ d s ∧
      ∀ τ z, (s.map (infinitesimalFactor τ z)).prod = hcValue (d.a τ) z

theorem normDescent_iff :
    normDescent Y A Ξ E hQ ↔ twoComparisons Y A Ξ.inert.torus E hQ := by
  unfold normDescent twoComparisons
  simp only [normComparison_iff]
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- DecomposedTransfers
section


/-! # The transfer hypotheses on the valuation lattices at inert primes -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 1120000
set_option synthInstance.maxHeartbeats 1120000
namespace DefiniteCatalogue
open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}
open LocalIndices LocalIndices.Roster
open CMFactors.CuspidalBlocks Completions
variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
open LocalWD.LinearLabels
open CMFactors.FullComponents.LocalFactors
open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}
variable {ι κ : Type u} [Fintype ι] [Fintype κ]
open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods
open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}
open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical
open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 1120000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

def withDecompositions (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∃ I₀ : InertDecompositions Q,
    (∀ i : Copy.Spectrum Q, normLists Y A I₀ E hQ (localSource.ofCopy i.out)) ∧
      normDescent Y A I₀ E hQ


theorem withDecompositions.tests (h : withDecompositions Y A E hQ) :
    separateSources Y A E hQ := by
  obtain ⟨D,hf,hi⟩ := h
  exact ⟨D.inert,fun i ↦ normLists_iff.mp (hf i),normDescent_iff.mp hi⟩

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7900000
set_option synthInstance.maxHeartbeats 7900000

namespace DefiniteCatalogue

open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}

open LocalIndices LocalIndices.Roster

open CMFactors.CuspidalBlocks Completions

variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}

open LocalWD.LinearLabels

open CMFactors.FullComponents.LocalFactors

open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}

variable {ι κ : Type u} [Fintype ι] [Fintype κ]

open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
namespace Spherical

variable {T : LocalSupport.Bijections R₂} {B₀ : LocalTheorems.{u}}

open SatakeChoice Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

def byLocalDecomposition (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n,
      letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
      ∀ b : Nonempty (Definite.Setup J), withDecompositions Y A E
        (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)

def DecomposedTransfers (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors) : Prop :=
  LocalClassification Y ∧ ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E), byLocalDecomposition Y A H


theorem DecomposedTransfers.tests (h : DecomposedTransfers Y A) : TestedTransfers Y A := by
  refine ⟨h.1,?_⟩
  intro E H F L _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension F L := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  intro b
  exact (h.2 E H J f n hn b).tests

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- IntegralTransfers
section



/-! # The integral realization at the inert places -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 1120000
set_option synthInstance.maxHeartbeats 1120000
namespace DefiniteCatalogue
open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}
open LocalIndices LocalIndices.Roster
open CMFactors.CuspidalBlocks Completions
variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
open LocalWD.LinearLabels
open CMFactors.FullComponents.LocalFactors
open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}
variable {ι κ : Type u} [Fintype ι] [Fintype κ]
open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods
open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}
open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical
open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 1120000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

structure IntegralDecompositions (Q : Roster C (ULift.{u} (Fin n)) J) where
  chart : ∀ v : Place K, ¬ Completions.SplitAt J v →
    BUFM.PositiveBG.SignedSatake.IntegralChamber (Q.B.K v) (Fin (n / 2))

def IntegralDecompositions.original (D : IntegralDecompositions Q) : InertDecompositions Q where
  chart v h := (D.chart v h).chamber

def withIntegralModel (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∃ D : IntegralDecompositions Q,
    (∀ i : Copy.Spectrum Q, normLists Y A D.original E hQ (localSource.ofCopy i.out)) ∧
      normDescent Y A D.original E hQ

theorem withIntegralModel.decompositions (h : withIntegralModel Y A E hQ) :
    withDecompositions Y A E hQ := by
  obtain ⟨D,hf,hi⟩ := h
  exact ⟨D.original,hf,hi⟩

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7900000
set_option synthInstance.maxHeartbeats 7900000

namespace DefiniteCatalogue

open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}

open LocalIndices LocalIndices.Roster

open CMFactors.CuspidalBlocks Completions

variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}

open LocalWD.LinearLabels

open CMFactors.FullComponents.LocalFactors

open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}

variable {ι κ : Type u} [Fintype ι] [Fintype κ]

open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
namespace Spherical

variable {T : LocalSupport.Bijections R₂} {B₀ : LocalTheorems.{u}}

open SatakeChoice Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

def byIntegralModel (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n,
      letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
      ∀ b : Nonempty (Definite.Setup J), withIntegralModel Y A E
        (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)

def IntegralTransfers (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors) : Prop :=
  LocalClassification Y ∧ ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E), byIntegralModel Y A H


theorem IntegralTransfers.decomposed (h : IntegralTransfers Y A) : DecomposedTransfers Y A := by
  refine ⟨h.1,?_⟩
  intro E H F L _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension F L := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  intro b
  exact (h.2 E H J f n hn b).decompositions

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- DefiniteVectors
section



/-! Smooth finite representations on the definite group. -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
namespace DefiniteCatalogue
open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}
open LocalIndices LocalIndices.Roster
open CMFactors.CuspidalBlocks Completions
variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
open LocalWD.LinearLabels
open CMFactors.FullComponents.LocalFactors
open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}
variable {ι κ : Type u} [Fintype ι] [Fintype κ]
open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods
open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}
open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical
open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 4200000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


open BUFM.Control.Adeles.CompactPoints

structure FiniteVector (Q : Roster C (ULift.{u} (Fin n)) J) where
  a : (K' →ₐ[ℚ] ℂ) → Fin n → ℤ
  dominant : ∀ τ, Antitone (a τ)
  V : Periods.Irrep Q.model.H (ULift.{u} ℂ)
  parts : ∀ v, localIrrep Q v
  localMap : ∀ v, HasLocalMap (parts v).r (V.r.comp (Q.B.single v).inl)

namespace FiniteVector

def trivialWeight (W : FiniteVector Q) := ∀ τ i, W.a τ i = 0
def period (W : FiniteVector Q) := Periods.distinguished Q.model W.V

def ofCopy (V : Copy Q) : FiniteVector Q where
  a := 0
  dominant := fun _ _ _ _ ↦ le_rfl
  V := Periods.constituent V.property
  parts := chosenLocal V
  localMap := chosen_occurs V

theorem trivial_copy (V : Copy Q) : (ofCopy V).trivialWeight := fun _ _ ↦ rfl

theorem period_copy (V : Copy Q) : (ofCopy V).period := Periods.has_period V.property

theorem copy_of_period (W : FiniteVector Q) (hw : W.period) :
    ∃ V : Copy Q, ∀ v, occursLocally (W.parts v) V := by
  letI := Copy.point_free Q
  obtain ⟨P,a,f,hf⟩ := Periods.realizes (X:=W.V) hw
  have he : HasLocalMap W.V.r a.whole := by
    refine ⟨f.toLinearMap,?_,hf⟩
    intro h
    obtain ⟨x,hx⟩ := exists_ne (0 : W.V.space)
    apply hx
    apply f.injective
    rw [map_zero]
    exact LinearMap.congr_fun h x
  exact ⟨⟨P,a⟩,fun v ↦ he.through W.V.simple (Q.B.single v).inl (W.localMap v)⟩

def source (W : FiniteVector Q) (h : W.trivialWeight → W.period) : localSource Q where
  a := W.a
  dominant := W.dominant
  parts := W.parts
  scalar hz := (W.copy_of_period (h hz)).choose
  occurs hz := (W.copy_of_period (h hz)).choose_spec

end FiniteVector

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- CenterInfinitesimal
section


/-! The polynomial at infinity of the actual list of cuspidal factors. -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
namespace DefiniteCatalogue
open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}
open LocalIndices LocalIndices.Roster
open CMFactors.CuspidalBlocks Completions
variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
open LocalWD.LinearLabels
open CMFactors.FullComponents.LocalFactors
open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}
variable {ι κ : Type u} [Fintype ι] [Fintype κ]
open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods
open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}
open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical
open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 4200000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem shifted_arch (Z : Published.CuspidalModel.Centers Y A K') {a : (K' →ₐ[ℚ] ℂ) → Fin n → ℤ} (h : Z.arch a)
    (s : K' →ₐ[ℚ] ℂ) (z : ℂ) :
    ((Finset.univ.val.map (shiftedTerms Z)).map (infinitesimalFactor s z)).prod =
      hcValue (a s) z := by
  obtain ⟨e,he⟩ := h s
  have hp : (∏ b : Z.slots, (z - (Y.packets.spectrum.catalogue.cusps K' (Z.rank b.1.1)).infinitesimal
      (Z.row b.1) s b.2)) = hcValue (a s) z :=
    Fintype.prod_equiv e _ (fun i ↦ z - ((a s i : ℂ) + Isobaric.Ranks.exponent n i))
      fun b ↦ congrArg (z - ·) (he b)
  rw [Fintype.prod_sigma] at hp
  rw [Multiset.map_map]
  exact hp

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- DefiniteOccurrence
section


/-! The scalar part of the definite spectrum is recovered by a period. -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
namespace DefiniteCatalogue
open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}
open LocalIndices LocalIndices.Roster
open CMFactors.CuspidalBlocks Completions
variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
open LocalWD.LinearLabels
open CMFactors.FullComponents.LocalFactors
open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}
variable {ι κ : Type u} [Fintype ι] [Fintype κ]
open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods
open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}
open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical
open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 4200000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


namespace FiniteVector

variable {Ω : Set (FiniteVector Q)} {W : FiniteVector Q}

def appears (Ω : Set (FiniteVector Q)) (W : FiniteVector Q) :=
  (W.trivialWeight → W.period) ∧ (¬ W.trivialWeight → W ∈ Ω)

def appeared (h : appears Ω W) : localSource Q := W.source h.1

theorem appears_copy (Ω : Set (FiniteVector Q)) (V : Copy Q) :
    appears Ω (ofCopy V) :=
  ⟨fun _ ↦ period_copy V,fun h ↦ (h (trivial_copy V)).elim⟩

variable {Ξ : InertDecompositions Q}

def forward (Ω : Set (FiniteVector Q)) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors)
    (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∀ W : FiniteVector Q, ∀ hw : appears Ω W,
    normLists Y A Ξ E hQ (appeared hw)

theorem forward.onCopy (H : forward Ω Y A Ξ E hQ) (V : Copy Q) :
    normLists Y A Ξ E hQ (localSource.ofCopy V) :=
  H _ (appears_copy Ω V)

end FiniteVector

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- DefiniteWeightTransfer
section



/-! Apply forward transfer to the same representation that was obtained by spherical descent. -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
namespace DefiniteCatalogue
open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}
open LocalIndices LocalIndices.Roster
open CMFactors.CuspidalBlocks Completions
variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
open LocalWD.LinearLabels
open CMFactors.FullComponents.LocalFactors
open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}
variable {ι κ : Type u} [Fintype ι] [Fintype κ]
open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods
open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}
open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical
open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 4200000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


namespace FiniteVector
variable {Ω : Set (FiniteVector Q)} {Ξ : InertDecompositions Q}

def descent (Ω : Set (FiniteVector Q)) (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  let X := Y.packets.spectrum.catalogue
  ∀ {S : Set (Place K)} {ℓ : ℕ}, Admissible J S ℓ →
  ∀ U : Subgroup (∀ v, Q.B.K v), ProductLevel S ℓ U →
  ∀ π : (X.cusps K' n).Rep, CM J → (X.cusps K' n).zero π →
  (∀ s, ActsAsConjugation s → ConjugateDual A π s) →
  (∀ y : Place K', Reduction.below K y ∉ S → ((X.cusps K' n).finitePart π |>.localAt y).unramified) →
  ∃ W : FiniteVector Q, ∃ hw : appears Ω W,
    let d := appeared hw
    (∀ v ∉ S, HasFixed ((d.parts v).r.comp (Q.B.K v).subtype)) ∧
    normComparison Ξ E Y.correspondence hQ d ({⟨n,π⟩} : Multiset (X.Term K'))

theorem forward.weighted (H : forward Ω Y A Ξ E hQ)
    {W : FiniteVector Q} (hw : appears Ω W) :
    let X := Y.packets.spectrum.catalogue
    ∃ s : Multiset (X.Term K'), normComparison Ξ E Y.correspondence hQ (appeared hw) s ∧
      ∀ τ z, (s.map (infinitesimalFactor τ z)).prod = hcValue (W.a τ) z := by
  obtain ⟨Z,hz,hc⟩ := (H W hw).1
  exact ⟨Finset.univ.val.map (shiftedTerms Z),hc,shifted_arch Z hz⟩

theorem descent.onSameRepresentation (H : forward Ω Y A Ξ E hQ)
    (L : descent Ω Y A Ξ E hQ) : normDescent Y A Ξ E hQ := by
  intro S ℓ hS U hu π hcm h0 hπ hp
  obtain ⟨W,hw,hf,hg⟩ := L hS U hu π hcm h0 hπ hp
  exact ⟨appeared hw,hf,hg,H.weighted hw⟩

end FiniteVector

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- RationalWeightChart
section



/-! # The pair of actions of the rational unitary group

Use the diagonal map at the finite places and one extension of every
real embedding at infinity. The coefficient matrices are in the
ordering of the given model. -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
namespace DefiniteCatalogue
open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}
open LocalIndices LocalIndices.Roster
open CMFactors.CuspidalBlocks Completions
variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
open LocalWD.LinearLabels
open CMFactors.FullComponents.LocalFactors
open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}
variable {ι κ : Type u} [Fintype ι] [Fintype κ]
open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods
open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}
open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical
open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 4200000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector

local instance chartDecidable (n : ℕ) : DecidableEq (ULift.{u} (Fin n)) :=
  LinearOrder.toDecidableEq

structure RationalChart (Q : Roster C (ULift.{u} (Fin n)) J) where
  U : Type u
  [grp : Group U]
  finite : U →* Q.model.H
  matrix : U →* GL (ULift.{u} (Fin n)) K'
  image : finite.range = Q.model.Γ

attribute [instance] RationalChart.grp

omit [IsGalois K K'] in
def standardRational (H : Definite.BorelTheorem E) {ℓ : ℕ}
    (a : Admissible J ∅ ℓ) [Nonempty (ULift.{u} (Fin n))] (C : Primes.Catalogue
      (∅ : Set (Place K)) ↥(∅ : Set (Place K))) :
    RationalChart (Definite.standard H C a (ULift.{u} (Fin n))) := by
  letI := Definite.galois a
  let D := Definite.canonical E C a (ULift.{u} (Fin n))
  let G := Hermitian.subgroup (Definite.involution a).toRingEquiv (ULift.{u} (Fin n))
  exact ⟨G,D.diagonal,G.subtype,rfl⟩

def selected (K' : Type u) [Field K'] [NumberField K'] [Algebra K K'] (σ : K →ₐ[ℚ] ℂ) :
    K' →ₐ[ℚ] ℂ :=
  (NumberField.ComplexEmbedding.lift K' σ.toRingHom).toRatAlgHom

omit [IsGalois K K'] in
theorem selected_extends (σ : K →ₐ[ℚ] ℂ) (y : K) : selected K' σ (algebraMap K K' y) = σ y :=
  NumberField.ComplexEmbedding.lift_algebraMap_apply σ.toRingHom y

def realization (σ : K →ₐ[ℚ] ℂ) :
    GL (ULift.{u} (Fin n)) K' →* GL (Fin n) ℂ :=
  (Units.map (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.ulift.{u} : ULift.{u} (Fin n) ≃ Fin n)).toMonoidHom).comp
    (GeneralLinearGroup.map (selected K' σ).toRingHom)

def infinity (P : RationalChart Q) : P.U →* Places (K →ₐ[ℚ] ℂ) n where
  toFun g σ := realization σ (P.matrix g)
  map_one' := funext fun σ ↦ by
    change realization σ (P.matrix 1) = (1 : GL (Fin n) ℂ)
    rw [map_one,map_one]
  map_mul' g h := funext fun σ ↦ by
    change realization σ (P.matrix (g*h)) = realization σ (P.matrix g) * realization σ (P.matrix h)
    rw [map_mul,map_mul]

def labels (W : FiniteVector Q) (σ : K →ₐ[ℚ] ℂ) := W.a (selected K' σ)

def paired (W : FiniteVector Q) : Prop :=
  ∀ (τ τ' : K' →ₐ[ℚ] ℂ), τ ≠ τ' → (∀ z : K, τ (algebraMap K K' z) = τ' (algebraMap K K' z)) →
    ∀ i, W.a τ' i = -W.a τ (Fin.rev i)

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- DefiniteSpectrumTransfer
section


/-! One spectrum for both directions of definite transfer. -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
namespace DefiniteCatalogue
open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}
open LocalIndices LocalIndices.Roster
open CMFactors.CuspidalBlocks Completions
variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
open LocalWD.LinearLabels
open CMFactors.FullComponents.LocalFactors
open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}
variable {ι κ : Type u} [Fintype ι] [Fintype κ]
open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods
open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}
open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical
open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 4200000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


def withSpectrum (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∃ (D : IntegralDecompositions Q) (Ω : Set (FiniteVector Q)),
    FiniteVector.forward Ω Y A D.original E hQ ∧
    FiniteVector.descent Ω Y A D.original E hQ

theorem withSpectrum.integral (h : withSpectrum Y A E hQ) :
    withIntegralModel Y A E hQ := by
  obtain ⟨D,Ω,hf,hd⟩ := h
  exact ⟨D,fun i ↦ hf.onCopy i.out,hd.onSameRepresentation hf⟩

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7900000
set_option synthInstance.maxHeartbeats 7900000

namespace DefiniteCatalogue

open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}

open LocalIndices LocalIndices.Roster

open CMFactors.CuspidalBlocks Completions

variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}

open LocalWD.LinearLabels

open CMFactors.FullComponents.LocalFactors

open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}

variable {ι κ : Type u} [Fintype ι] [Fintype κ]

open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
namespace Spherical

variable {T : LocalSupport.Bijections R₂} {B₀ : LocalTheorems.{u}}

open SatakeChoice Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

def onDefiniteSpectrum (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n,
      letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
      ∀ b : Nonempty (Definite.Setup J), withSpectrum Y A E
        (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)

def SpectrumTransfers (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors) : Prop :=
  LocalClassification Y ∧ ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E), onDefiniteSpectrum Y A H


theorem SpectrumTransfers.integral (h : SpectrumTransfers Y A) :
    IntegralTransfers Y A := by
  refine ⟨h.1,?_⟩
  intro E H F L _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension F L := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  intro b
  exact (h.2 E H J f n hn b).integral

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- WeightedOccurrence
section



/-! # Algebraic weights and the rational period -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
namespace DefiniteCatalogue
open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}
open LocalIndices LocalIndices.Roster
open CMFactors.CuspidalBlocks Completions
variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
open LocalWD.LinearLabels
open CMFactors.FullComponents.LocalFactors
open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}
variable {ι κ : Type u} [Fintype ι] [Fintype κ]
open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods
open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}
open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical
open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 4200000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

abbrev Argument (K : Type u) [Field K] [NumberField K] (n : ℕ) := Places (K →ₐ[ℚ] ℂ) n

def OccursAt (P : RationalChart Q) (W : FiniteVector Q) : Prop :=
  W.paired ∧ ∃ L : W.V.space →ₗ[ULift.{u} ℂ] (Argument K n → ULift.{u} ℂ),
    L ≠ 0 ∧
    (∀ v, L v ∈ BUFM.DefiniteWeight.coefficients W.labels) ∧
    ∀ g : P.U, ∀ v y, L (W.V.r (P.finite g) v) (infinity P g * y) = L v y

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem OccursAt.period (h : OccursAt P W) (ha : W.trivialWeight) : W.period := by
  obtain ⟨_,L,hL,hm,h⟩ := h
  have ec (v : W.V.space) (g h : Argument K n) : L v g = L v h :=
    coefficient_constant (fun _ i ↦ ha _ i) (hm v) g h
  let l : W.V.space →ₗ[ULift.{u} ℂ] ULift.{u} ℂ :=
    (LinearMap.proj (1 : Argument K n)).comp L
  have hl : l ∈ Periods.invariants (T:=Q.model) W.V.r := by
    intro z hz v
    rw [← P.image] at hz
    obtain ⟨g,rfl⟩ := hz
    exact (ec _ 1 (infinity P g * 1)).trans (h g v 1)
  refine ⟨⟨l,hl⟩,fun he ↦ hL ?_⟩
  change l = 0 at he
  apply LinearMap.ext
  intro v
  funext g
  exact (ec v g 1).trans (LinearMap.congr_fun he v)

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem zero_occurs (P : RationalChart Q) (ha : W.trivialWeight) (h : W.period) :
    OccursAt P W := by
  obtain ⟨l,hne⟩ := h
  let L : W.V.space →ₗ[ULift.{u} ℂ] (Argument K n → ULift.{u} ℂ) :=
    LinearMap.pi fun _ ↦ l.val
  refine ⟨?_,L,?_,fun v ↦ constant_member (a:=W.labels) (fun _ i ↦ ha _ i) (l.val v),?_⟩
  · intro τ τ' _ _ i
    rw [ha,ha,neg_zero]
  · intro he
    apply hne
    exact LinearMap.ext (fun v ↦ congrArg (fun f : Argument K n → ULift.{u} ℂ ↦ f 1)
      (LinearMap.congr_fun he v))
  · intro g v y
    exact l.property _ (P.image ▸ (show P.finite g ∈ P.finite.range from ⟨g,rfl⟩)) v

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem zero_iff (P : RationalChart Q) (ha : W.trivialWeight) : OccursAt P W ↔ W.period :=
  ⟨fun h ↦ h.period ha,zero_occurs P ha⟩

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- HaarSpectrumTransfer
section



/-! One normalized Haar transform for both directions of definite transfer. -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
namespace DefiniteCatalogue
open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}
open LocalIndices LocalIndices.Roster
open CMFactors.CuspidalBlocks Completions
variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
open LocalWD.LinearLabels
open CMFactors.FullComponents.LocalFactors
open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}
variable {ι κ : Type u} [Fintype ι] [Fintype κ]
open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods
open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}
open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical
open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 4200000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


structure HaarDecompositions (Q : Roster C (ULift.{u} (Fin n)) J) where
  chart : ∀ v : Place K, ¬ Completions.SplitAt J v →
    BUFM.PositiveBG.SignedSatake.HaarChamber (Q.B.op v) (Q.B.cp v) (Fin (n / 2))

def HaarDecompositions.count (D : HaarDecompositions Q) : IntegralDecompositions Q where
  chart v h := (D.chart v h).data

def withHaar (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∃ (D : HaarDecompositions Q) (Ω : Set (FiniteVector Q)),
    FiniteVector.forward Ω Y A D.count.original E hQ ∧
    FiniteVector.descent Ω Y A D.count.original E hQ

theorem withHaar.spectrum (h : withHaar Y A E hQ) :
    withSpectrum Y A E hQ := by
  obtain ⟨D,Ω,hf,hd⟩ := h
  exact ⟨D.count,Ω,hf,hd⟩

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7900000
set_option synthInstance.maxHeartbeats 7900000

namespace DefiniteCatalogue

open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}

open LocalIndices LocalIndices.Roster

open CMFactors.CuspidalBlocks Completions

variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}

open LocalWD.LinearLabels

open CMFactors.FullComponents.LocalFactors

open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}

variable {ι κ : Type u} [Fintype ι] [Fintype κ]

open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
namespace Spherical

variable {T : LocalSupport.Bijections R₂} {B₀ : LocalTheorems.{u}}

open SatakeChoice Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

def onHaarSpectrum (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n,
      letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
      ∀ b : Nonempty (Definite.Setup J), withHaar Y A E
        (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)

def HaarTransfers (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors) : Prop :=
  LocalClassification Y ∧ ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E), onHaarSpectrum Y A H


theorem HaarTransfers.spectrum (h : HaarTransfers Y A) :
    SpectrumTransfers Y A := by
  refine ⟨h.1,?_⟩
  intro E H F L _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension F L := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  intro b
  exact (h.2 E H J f n hn b).spectrum

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- ClassicalWeightSpace
section


/-! # Highest weight automorphic forms on the definite group -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
namespace DefiniteCatalogue
open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}
open LocalIndices LocalIndices.Roster
open CMFactors.CuspidalBlocks Completions
variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
open LocalWD.LinearLabels
open CMFactors.FullComponents.LocalFactors
open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}
variable {ι κ : Type u} [Fintype ι] [Fintype κ]
open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods
open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}
open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical
open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 4200000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

abbrev WeightMaps (W : FiniteVector Q) :=
  W.V.space →ₗ[ULift.{u} ℂ] (Q.model.H → Argument K n → ULift.{u} ℂ)

def RightAction (f : WeightMaps W) : Prop :=
  ∀ g v h y, f (W.V.r g v) h y = f v (h*g) y

def ClassicalAt (P : RationalChart Q) (W : FiniteVector Q) : Prop :=
  W.paired ∧ Module.Finite (ULift.{u} ℂ) (BUFM.DefiniteWeight.coefficients W.labels) ∧
  ∃ f : WeightMaps W, Function.Injective f ∧ RightAction (W:=W) f ∧
    (∀ γ v h y, f v (P.finite γ * h) (infinity P γ * y) = f v h y) ∧
    (∀ v, ∃ U : OpenSubgroup Q.model.H, ∀ g ∈ U, ∀ h y, f v (h*g) y = f v h y) ∧
    (∀ v h, f v h ∈ BUFM.DefiniteWeight.coefficients W.labels) ∧
    ∀ v h y b, Upper b → f v h (y*b) = BUFM.DefiniteWeight.character W.labels b * f v h y

variable (L : W.V.space →ₗ[ULift.{u} ℂ] (Argument K n → ULift.{u} ℂ))

def induce (L : W.V.space →ₗ[ULift.{u} ℂ] (Argument K n → ULift.{u} ℂ)) : WeightMaps W :=
  LinearMap.pi fun h ↦ L.comp (W.V.r h)

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem induce_right : RightAction (W:=W) (induce (W:=W) L) := by
  intro g v h y
  change L (W.V.r h (W.V.r g v)) y = L (W.V.r (h*g) v) y
  rw [map_mul]
  rfl

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem right_injective {f : WeightMaps W} (h : RightAction (W:=W) f) (hne : f ≠ 0) :
    Function.Injective f := by
  apply LinearMap.ker_eq_bot.mp
  apply (W.V.simple _ ?_).resolve_right (fun e ↦ hne (LinearMap.ker_eq_top.mp e))
  intro g v hv
  rw [LinearMap.mem_ker]
  funext x y
  rw [h,LinearMap.mem_ker.mp hv]
  rfl

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem OccursAt.realize (h : OccursAt P W) : ClassicalAt P W := by
  obtain ⟨ha,L,hne,hm,hl⟩ := h
  have hr := induce_right (W:=W) L
  refine ⟨ha,finite_translates (a:=W.labels) (fun σ ↦ W.dominant _),induce (W:=W) L,
    right_injective hr ?_,hr,?_,?_,fun v g ↦ hm _,fun v g y b hb ↦ coefficient_upper (hm _) y b hb⟩
  · intro he
    apply hne
    apply LinearMap.ext
    intro v
    have e : L (W.V.r 1 v) = 0 := congrArg (fun k : Q.model.H → Argument K n → ULift.{u} ℂ ↦ k 1)
      (LinearMap.congr_fun he v)
    rw [map_one,Module.End.one_apply] at e
    exact e
  · intro γ v g y
    change L (W.V.r (P.finite γ * g) v) (infinity P γ * y) = L (W.V.r g v) y
    rw [map_mul]
    exact hl γ _ _
  · intro v
    obtain ⟨U,hU⟩ := W.V.smooth v
    refine ⟨U,fun g hg k y ↦ ?_⟩
    rw [← hr,hU g hg]

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem ClassicalAt.occurs (h : ClassicalAt P W) : OccursAt P W := by
  obtain ⟨ha,_,f,hf,hr,hi,_,hm,_⟩ := h
  let L : W.V.space →ₗ[ULift.{u} ℂ] (Argument K n → ULift.{u} ℂ) :=
    (LinearMap.proj (1 : Q.model.H)).comp f
  refine ⟨ha,L,?_,fun v ↦ hm v 1,fun γ v y ↦ ?_⟩
  · intro e
    obtain ⟨v,hv⟩ := exists_ne (0 : W.V.space)
    apply hv
    apply hf
    rw [map_zero]
    funext g y
    have u : f (W.V.r g v) 1 y = 0 := congrFun (LinearMap.congr_fun e (W.V.r g v)) y
    rw [hr,one_mul] at u
    exact u
  · change f (W.V.r (P.finite γ) v) 1 (infinity P γ * y) = f v 1 y
    rw [hr,one_mul]
    simpa only [mul_one] using hi γ v 1 y

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end
