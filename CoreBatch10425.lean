import CoreBatch10407
import CoreBatch10408
import CoreBatch00260
import CoreBatch10174
import CoreBatch00726
import CoreBatch10387
import CoreBatch10388
import CoreBatch10386
import CoreBatch10402
import CoreBatch10389


-- Positive.CuspidalComparisons
section



/-! # The spectral input in terms of cuspidal constituents -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {j : ℂ ≃+* F}

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing Control.Cover
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {s₀ : GK K →* Point e ψ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k}
    {A₁ X₁ : Type u} {A : Set ℕ} [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {N : Marking L p ρ C hS A} [DecidableEq N.J]
    {R₀ : Representatives A₁ (FixedPlace N)} {P₁ : Adeles.Level A₁ X₁}
    {T₀ : CompactPoints A₁} {C₀ : Grid.{u}} [MulAction C₀.GroupAt A₁] {u₀ : ℕ}
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 300000


open DescentPrime Reduction
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] {J : FieldView K K'}
    {u : Auxiliary ρ S p} {D' : Definite J (Fintype.card ι)}
    {B : cmGroup ρ → Matrix ι ι D₀.D}
    {W₀ : C₀.Shape} {U₀ V : Subgroup T₀.H} {c₀ : T₀.Part C₀.GroupAt}

open SinglePlace
variable {A₀ : Spectra.{u}} {Φ : WeilSpectrum A₀}

open scoped Classical
open BUFM.PositiveBG.PlaceRing UnitScalars UnitScalars.DeepAxes
variable {M : SplitComponents ι D'} {hs : ContainsP S p}
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 522000
namespace DefiniteCatalogue

variable (D : DefiniteCatalogue.{u})
def cuspidalPlaces (R₁ : ReciprocitySystem.{u}) (R₂ : LocalWeil.Reciprocity R₁)
    (hZ : BZ.{u}) {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {ι Z R T : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Group Z] [Field R] [Fintype T]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {L : Catalogue S T} {p : ℕ} [Fact p.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ψ : Z →* V.Dˣ}
    (J : FieldView K K') {ℓ : ℕ}, ∀ (hp : PositiveField J ρ) (ha : Admissible J S ℓ),
    let W := Definite.standard B L ha ι
    ∀ (hs : ContainsP S p) (B₀ : Primes.Ground L p ρ)
    {κ : ℤ_[p] →+* V.D} {θ : GK K →* V.Dˣ}, Tate.Normalization κ ρ ψ θ →
    ∀ {b l : ℕ} (a : PositiveBG.LocalParameters L p b l ι V.D)
    [DecidableEq (a.space E).WeightIndex] {S₀ : (a.space E).Directions}
    {τ₀ : (a.space E).WeightIndex → V.Dˣ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k},
    Ready S₀ τ₀ D₁ κ θ → ∀ (c : Coefficient.Comparison V.D) {j : ℕ} (hj : OldDepth (a.space E) j),
      letI := Valued.mk' c.A.valuation
      ∀ N : Marking L p ρ (E.primes K p) (FieldLevel.finite L) ∅,
        ∃ _ : DecidableEq N.J,
          W.CuspidalAtRoster (N:=N) (LocalIndices.split hp ha hs) R₁ hZ R₂
          (LocalIndices.Roster.atCoefficients c (LocalIndices.Roster.exact_support a E)) hj κ θ B₀ hs (LocalIndices.Roster.exact_support a E) c.j (D.components J ι)

variable {D} {E : Arithmetic.{u}} {R₁ : ReciprocitySystem.{u}} {B : Definite.BorelTheorem E}

theorem cuspidalPlaces.localComparisons {R₂ : LocalWeil.Reciprocity R₁} {hZ : BZ.{u}}
    (h : D.cuspidalPlaces R₁ R₂ hZ B) : D.localComparisons R₁ R₂ hZ B := by
  intro K K' _ _ _ _ _ ι Z R T _ _ _ _ _ _ P d ν ρ S L p _ V _ ψ J ℓ hp ha
  intro W hs B₀ κ θ ht b l a _ S₀ τ₀ D₁ hr c j hj
  letI := Valued.mk' c.A.valuation
  intro N
  obtain ⟨i,hi⟩ := h J hp ha hs B₀ ht a hr c hj N
  letI := i
  exact ⟨i,hi.places⟩

end DefiniteCatalogue

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.SingleConstituents
section



/-! # Spectral realization using one copy at each local factor -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {j : ℂ ≃+* F}

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing Control.Cover
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {s₀ : GK K →* Point e ψ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k}
    {A₁ X₁ : Type u} {A : Set ℕ} [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {N : Marking L p ρ C hS A} [DecidableEq N.J]
    {R₀ : Representatives A₁ (FixedPlace N)} {P₁ : Adeles.Level A₁ X₁}
    {T₀ : CompactPoints A₁} {C₀ : Grid.{u}} [MulAction C₀.GroupAt A₁] {u₀ : ℕ}
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 300000


open DescentPrime Reduction
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] {J : FieldView K K'}
    {u : Auxiliary ρ S p} {D' : Definite J (Fintype.card ι)}
    {B : cmGroup ρ → Matrix ι ι D₀.D}
    {W₀ : C₀.Shape} {U₀ V : Subgroup T₀.H} {c₀ : T₀.Part C₀.GroupAt}

open SinglePlace
variable {A₀ : Spectra.{u}} {Φ : WeilSpectrum A₀}

open scoped Classical
open BUFM.PositiveBG.PlaceRing UnitScalars UnitScalars.DeepAxes
variable {M : SplitComponents ι D'} {hs : ContainsP S p}
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 522000
namespace DefiniteCatalogue

variable (D : DefiniteCatalogue.{u})
def singleConstituents (R₁ : ReciprocitySystem.{u}) (R₂ : LocalWeil.Reciprocity R₁)
    (hZ : BZ.{u}) {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {ι Z R T : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Group Z] [Field R] [Fintype T]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {L : Catalogue S T} {p : ℕ} [Fact p.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ψ : Z →* V.Dˣ}
    (J : FieldView K K') {ℓ : ℕ}, ∀ (hp : PositiveField J ρ) (ha : Admissible J S ℓ),
    let W := Definite.standard B L ha ι
    ∀ (hs : ContainsP S p) (B₀ : Primes.Ground L p ρ)
    {κ : ℤ_[p] →+* V.D} {θ : GK K →* V.Dˣ}, Tate.Normalization κ ρ ψ θ →
    ∀ {b l : ℕ} (a : PositiveBG.LocalParameters L p b l ι V.D)
    [DecidableEq (a.space E).WeightIndex] {S₀ : (a.space E).Directions}
    {τ₀ : (a.space E).WeightIndex → V.Dˣ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k},
    Ready S₀ τ₀ D₁ κ θ → ∀ (c : Coefficient.Comparison V.D) {j : ℕ} (hj : OldDepth (a.space E) j),
      letI := Valued.mk' c.A.valuation
      ∀ N : Marking L p ρ (E.primes K p) (FieldLevel.finite L) ∅,
        ∃ _ : DecidableEq N.J,
          W.SingleConstituents (N:=N) (LocalIndices.split hp ha hs) R₁ hZ R₂
          (LocalIndices.Roster.atCoefficients c (LocalIndices.Roster.exact_support a E)) hj κ θ B₀ hs
          c.j (D.components J ι)

variable {D} {E : Arithmetic.{u}} {R₁ : ReciprocitySystem.{u}} {B : Definite.BorelTheorem E}

theorem singleConstituents.cuspidalPlaces {R₂ : LocalWeil.Reciprocity R₁} {hZ : BZ.{u}}
    (h : D.singleConstituents R₁ R₂ hZ B) : D.cuspidalPlaces R₁ R₂ hZ B := by
  intro K K' _ _ _ _ _ ι Z R T _ _ _ _ _ _ P d ν ρ S L p _ V _ ψ J ℓ hp ha
  intro W hs B₀ κ θ ht b l a _ S₀ τ₀ D₁ hr c j hj
  letI := Valued.mk' c.A.valuation
  intro N
  obtain ⟨i,hi⟩ := h J hp ha hs B₀ ht a hr c hj N
  letI := i
  exact ⟨i,hi.cuspidal (LocalIndices.Roster.exact_support a E)⟩

end DefiniteCatalogue

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.JointCuspidalPlaces
section



/-! # Finite image from individual cuspidal comparisons for the standard definite group -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.DemushkinTheorem.{u}) (T : Completions.SolubleLaws.{u})
    (Y : BaseChange.OtherSpectra.{u}) (Ψ : BaseChange.Packets.{u})
    (hi : Y.includes Ψ) (hq : Y.quadratic Ψ) (ht : Y.twists) (hu : Y.uniqueness Ψ)
    (hk : Ψ.filtered) (h₂ : Ψ.strongChange)
    (D : Marking.Ambient.Projection.DefiniteCatalogue.{u})
    (R₁ : PlaceRing.ReciprocitySystem.{u})
    (B₁ : PlaceRing.Definite.BorelTheorem E) (R₂ : PlaceRing.LocalWeil.Reciprocity R₁)
    (hZ : PlaceRing.BZ.{u}) (hL : D.cuspidalPlaces R₁ R₂ hZ B₁) (hd : D.classical) (hr : Ψ.langlands D)

variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : Dwork.Binary.Elliptic.BoundedIndex.{u}) (T₀ : Dwork.Transvections.Classification.{u})
    (B : Parameters.{u}) (h : ParameterLaws (Hodge.parameters B) Λ (Ψ.projections (Y.spectra Ψ)))
    (hc : (Hodge.parameters B).characters) (g : CharacterPair.Families Λ (Hodge.parameters B))
    (R : RealParameters.{u}) (Δ₀ : Induction.InductionSpectrum.{u})
    (c : Δ₀.CyclicLaws) (r : (Δ₀.ordinary R).lifting)
    (r' : R.galois (Hodge.parameters B) (Ψ.projections (Y.spectra Ψ)))
    (I : Induction.ReciprocityLaws.{u}) (e : RealCohomology.Families (Δ₀.real R) (Hodge.parameters B))
    (M : Specialization.Approximation.{u})

include L T hi hq ht hu hk h₂ A S T₀ h hc g c r r' I e M hL hd hr

theorem torsion_from_cuspidal_places : Torsion.{u,u} :=
  torsion_from_comparisons E L T Y Ψ hi hq ht hu hk h₂ D R₁ B₁ R₂ hZ hL.localComparisons hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M

theorem away_from_cuspidal_places : Unramified.{u,u} :=
  away (torsion_from_cuspidal_places E L T Y Ψ hi hq ht hu hk h₂ D R₁ B₁ R₂ hZ hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

theorem statements_from_cuspidal_places : Deformation.Statements.{u} :=
  Deformation.all_statements (torsion_from_cuspidal_places E L T Y Ψ hi hq ht hu hk h₂ D R₁ B₁ R₂ hZ hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

end BUFM.PositiveBG

end
end


-- Positive.LabelledCompletions
section




/-! # Period and Weil data common to the separate summands -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

open Jacquet Jacquet.UnitaryForm Isobaric Isobaric.Chamber
variable {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {Y : Submodule F (D.A → F)}
    {f : D.model.AutomorphicPart Y} {σ : D'.G} {π : D'.linear}
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
open scoped Classical


variable {A' : SplitModels ι D' F}

open Patch.Monodromy Patch.Monodromy.Expansion
variable {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}

open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open DefiniteCatalogue
variable [TopologicalSpace F] {D₀ : Curves.Valuation.{u} p} [Algebra D₀.D F]
    {κ : ℤ_[p] →+* D₀.D} {hv : ContainsP V₀ p} {B₀ : Primes.Ground L p ρ}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {ν₀ : ∀ v : Place K, Primes.below v = p → Slope F (Primes.norm v)}
    {B : CuspidalList ι K F}
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 320000

open Dwork.Hecke
namespace CuspidalList
variable {E₀ : Type u} {q : ℕ} {f₀ : B.C.angular.Choice q} {t : T}
    {i : B.C.ranks.A}

/-- De Rham theory for one completion. The map on the labels
selects the complex embeddings inducing this place. -/
structure PlacePeriods (L : Catalogue S T) (E₀ F : Type u) [Field F] (t : T) where
  labels : Type u
  [finite : Fintype labels]
  [positive : Nonempty labels]
  embedding : labels → E₀
  theory : Theory (decomp (L.w t)) (inertia (L.w t)) labels F

attribute [instance] PlacePeriods.finite PlacePeriods.positive

/-- Parameters fixed independently of the auxiliary ray character.
Every monodromy exponential uses the same tame character at its place. -/
structure Data (B : CuspidalList ι K F) (L : Catalogue S T) (p : ℕ) (E₀ : Type u) where
  Y : B.C.ranks.InfinityType E₀
  period : ∀ t : T, Primes.below (L.primes t).val = p → PlacePeriods L E₀ F t
  uniform : T → B.C.angular.I
  weil : ∀ z : Frobenius K, Expansion (group z) F

namespace Data
variable (D : B.Data L p E₀)

def labelled (t : T) (h : Primes.below (L.primes t).val = p) :=
  D.Y.pull (D.period t h).embedding

def Standard (κ : ℤ_[p] →+* D₀.D) (j : ℂ ≃+* F)
    (ν₀ : ∀ v : Place K, Primes.below v = p → Slope F (Primes.norm v)) : Prop :=
  ∀ t : T, ∀ h : Primes.below (L.primes t).val = p,
    let T₁ := (D.period t h).theory
    let w := ComplexRoots.root j.toRingHom (L.primes t).val
    T₁.character ((Tate.pass F (Tate.cyc K κ)).comp (decomp (L.w t)).subtype)
      (tate ((w^2)⁻¹) 1) ∧
    T₁.comparison (AtCoefficient.incl (L.w t))
      (fun g ↦ algebraMap D₀.D F (inverseWeight κ (L.w t) g).val) (ν₀ _ h)

end Data

end CuspidalList

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.ComplexConjugateData
section



/-! # From complex split parameters to the global norm criteria -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

open Jacquet Jacquet.UnitaryForm Isobaric Isobaric.Chamber
variable {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {Y : Submodule F (D.A → F)}
    {f : D.model.AutomorphicPart Y} {σ : D'.G} {π : D'.linear}
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
open scoped Classical


variable {A' : SplitModels ι D' F}

open Patch.Monodromy Patch.Monodromy.Expansion
variable {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}

open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open DefiniteCatalogue
variable [TopologicalSpace F] {D₀ : Curves.Valuation.{u} p} [Algebra D₀.D F]
    {κ : ℤ_[p] →+* D₀.D} {hv : ContainsP V₀ p} {B₀ : Primes.Ground L p ρ}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {ν₀ : ∀ v : Place K, Primes.below v = p → Slope F (Primes.norm v)}
    {B : CuspidalList ι K F}
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 320000

open Dwork.Hecke
namespace CuspidalList
variable {E₀ : Type u} {q : ℕ} {f₀ : B.C.angular.Choice q} {t : T}
    {i : B.C.ranks.A}

/-- Two elementary facts about the parameters at split primes.
The norm-one assertion concerns the complex factors of rank one. -/
structure ConjugateData (B : CuspidalList ι K F) (L : Catalogue S T)
    (ρ : GK K →* Point d ν) (V₀ : Set (Place K)) : Prop where
  uniform : ∀ z : Frobenius K, ∀ g : cmGroup ρ, z.φ⁻¹ = g.val →
    ∃ u ∈ B.C.angular.U z.v, B.C.uniformizer (z.moved (arch L)) =
      B.C.angular.relative.σ (B.C.uniformizer z) * u
  lines : ∀ i, B.C.ranks.a i = 1 → ∀ z : Frobenius K, z.v ∉ V₀ →
    ∀ g : cmGroup ρ, z.φ⁻¹ = g.val → ∀ k,
      B.C.roots (z.moved (arch L)) i k * B.C.roots z i k = 1

omit [Fintype T] in
theorem ConjugateData.toGlobal (h : B.ConjugateData L ρ V₀)
    (E : Arithmetic.{u}) (B₀ : Primes.Ground L p ρ) (hf : V₀.Finite)
    (hε : Continuous (values (Tate.pass F (Tate.cyc K κ)))) :
    (B.C.places ρ j κ hv).Global L p where
  coordinates := ⟨fun _ ↦ rfl,h.uniform⟩
  lines := by
    intro i hi z hz g hg k
    change j (B.C.roots _ i k) * j (B.C.roots z i k) = 1
    rw [← map_mul,h.lines i hi z hz g hg,map_one]
  ground := B₀
  chebotarev := E.fields.split K
  finite := hf
  continuous := hε.comp continuous_subtype_val

end CuspidalList

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.SpectralInputs
section



/-! # Combining definite base change and the comparison on linear groups -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

open Jacquet Jacquet.UnitaryForm Isobaric Isobaric.Chamber
variable {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {Y : Submodule F (D.A → F)}
    {f : D.model.AutomorphicPart Y} {σ : D'.G} {π : D'.linear}
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
open scoped Classical


variable {A' : SplitModels ι D' F}

open Patch.Monodromy Patch.Monodromy.Expansion
variable {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}

open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open DefiniteCatalogue
variable [TopologicalSpace F] {D₀ : Curves.Valuation.{u} p} [Algebra D₀.D F]
    {κ : ℤ_[p] →+* D₀.D} {hv : ContainsP V₀ p} {B₀ : Primes.Ground L p ρ}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {ν₀ : ∀ v : Place K, Primes.below v = p → Slope F (Primes.norm v)}
    {B : CuspidalList ι K F}
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 320000

open Control.Cover Jacquet Common Diagonal
variable {D} {X : FullSpace L p b₀ ι D₀.D}
    {l m a : ℕ} {hj : OldDepth X a} {hZ : BZ.{u}} {hs : ContainsP S p}
    {θ : GK K →* D₀.Dˣ} {A' : SplitModels ι D' F}

variable {ℓ : ℕ}
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 405000

/-- The input on linear groups is independent of both the level and
the definite quotient. It concerns cohomological sums of conjugate
self-dual discrete representations, the indices of the linear spectrum. -/
def LinearComparison (A' : SplitModels ι D' F) (M : SplitComponents ι D')
    (R₂ : LocalWeil.Reciprocity R₁) (B₀ : Primes.Ground L p ρ) (κ : ℤ_[p] →+* D₀.D)
    (j : ℂ ≃+* F) (ν₀ : ∀ v : Place K, Primes.below v = p → Slope F (Primes.norm v)) :=
  ∀ V : Set (Place K), S ⊆ V → V.Finite → (∀ v ∈ V, Completions.SplitAt J v) →
    ∀ (hv : ContainsP V p) (π : D'.linear), D'.Cohomological V π →
      ∃ B : CuspidalList ι K F, B.Decomposes A' M j π ∧
        Nonempty (B.Compatible R₂ B₀ κ hv j ν₀)

structure SpectralInputs (D : Roster L ι J) (A' : SplitModels ι D' F)
    (M : SplitComponents ι D') (R₂ : LocalWeil.Reciprocity R₁)
    (B₀ : Primes.Ground L p ρ) (κ : ℤ_[p] →+* D₀.D)
    (j : ℂ ≃+* F) (ν₀ : ∀ v : Place K, Primes.below v = p → Slope F (Primes.norm v)) : Prop where
  normalized : D'.Normalized
  forms : D.AutomorphicDecomposition A' M
  localTypes : A'.Classification M j
  linear : LinearComparison A' M R₂ B₀ κ j ν₀

namespace SpectralInputs
variable (h : D.SpectralInputs A' M R₂ B₀ κ j ν₀)

include h in
theorem compare [NumberField K'] (E : Arithmetic.{u}) (ha : Admissible J S ℓ)
    (hc : D'.ClassicalLaws) (he : S ⊆ V₀) (hf : V₀.Finite)
    (hs : ∀ v ∈ V₀, Completions.SplitAt J v) (hv : ContainsP V₀ p)
    (hY : D.D.SphericalAway V₀ f) :
    ∃ σ, D.Models A' σ f ∧ ∃ π, D'.Cohomological V₀ π ∧ D'.Change σ π ∧
      ∃ B : CuspidalList ι K F, B.Decomposes A' M j π ∧
        Nonempty (B.Compatible R₂ B₀ κ hv j ν₀) := by
  obtain ⟨σ,hm,π,hπ,ht⟩ := h.forms.base_change E ha hc h.normalized he hY
  exact ⟨σ,hm,π,hπ,ht,h.linear V₀ he hf hs hv π hπ⟩

end SpectralInputs

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.CuspAtCoefficient
section




/-! # Applying the filtered comparison to a principal constituent -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

open Jacquet Jacquet.UnitaryForm Isobaric Isobaric.Chamber
variable {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {Y : Submodule F (D.A → F)}
    {f : D.model.AutomorphicPart Y} {σ : D'.G} {π : D'.linear}
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
open scoped Classical


variable {A' : SplitModels ι D' F}

open Patch.Monodromy Patch.Monodromy.Expansion
variable {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}

open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open DefiniteCatalogue
variable [TopologicalSpace F] {D₀ : Curves.Valuation.{u} p} [Algebra D₀.D F]
    {κ : ℤ_[p] →+* D₀.D} {hv : ContainsP V₀ p} {B₀ : Primes.Ground L p ρ}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {ν₀ : ∀ v : Place K, Primes.below v = p → Slope F (Primes.norm v)}
    {B : CuspidalList ι K F}
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 320000

open Control.Cover Jacquet Common Diagonal
variable {D} {X : FullSpace L p b₀ ι D₀.D}
    {l m a : ℕ} {hj : OldDepth X a} {hZ : BZ.{u}} {hs : ContainsP S p}
    {θ : GK K →* D₀.Dˣ} {A' : SplitModels ι D' F}
namespace CuspidalList.Compatible
variable (U : B.Compatible R₂ B₀ κ hv j ν₀)

theorem at_primary (hx : ExactSupport X) (ν₁ : Measurement X F)
    (he : ∀ k, ν₁.slope k = ν₀ _ (hx.1 k))
    (hm : ∀ k : X.t, B.Occurs (D:=D) (L.primes k).val (L.w k) j f (localFactor (D.c X) k).inl) :
    D.primaryComponent R₁ U.transfer ν₁ f B₀ := by
  intro k
  letI := (placeTopology (L.primes k).val).top
  letI := (placeTopology (L.primes k).val).ring
  obtain ⟨W,b,hw⟩ := hm k
  refine ⟨W,b,?_⟩
  intro ψ hp
  obtain ⟨x,hx',τ,hτ⟩ := hw ψ hp
  obtain ⟨S₁,i,j₁,T₁,Y,η,hy,hT⟩ := U.primary k (hx.1 k) x hx'
  rw [he k]
  exact ⟨S₁,i,j₁,T₁,Y,x,η,τ,hτ,hy,hT⟩

end CuspidalList.Compatible

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.CuspAtOldPrime
section




/-! # Applying Weil compatibility at an original prime away from p -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

open Jacquet Jacquet.UnitaryForm Isobaric Isobaric.Chamber
variable {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {Y : Submodule F (D.A → F)}
    {f : D.model.AutomorphicPart Y} {σ : D'.G} {π : D'.linear}
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
open scoped Classical


variable {A' : SplitModels ι D' F}

open Patch.Monodromy Patch.Monodromy.Expansion
variable {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}

open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open DefiniteCatalogue
variable [TopologicalSpace F] {D₀ : Curves.Valuation.{u} p} [Algebra D₀.D F]
    {κ : ℤ_[p] →+* D₀.D} {hv : ContainsP V₀ p} {B₀ : Primes.Ground L p ρ}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {ν₀ : ∀ v : Place K, Primes.below v = p → Slope F (Primes.norm v)}
    {B : CuspidalList ι K F}
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 320000

open Control.Cover Jacquet Common Diagonal
variable {D} {X : FullSpace L p b₀ ι D₀.D}
    {l m a : ℕ} {hj : OldDepth X a} {hZ : BZ.{u}} {hs : ContainsP S p}
    {θ : GK K →* D₀.Dˣ} {A' : SplitModels ι D' F}
namespace CuspidalList.Compatible
variable (U : B.Compatible R₂ B₀ κ hv j ν₀)

theorem at_original (hx : ExactSupport X) (he : S ⊆ V₀)
    (hZ : BZ.{u}) (hj : OldDepth X a)
    (hm : ∀ k : X.s, B.Occurs (D:=D) (L.primes k).val (L.w k) j f
      ((D.o X).factorMap.inl.comp (Panel.enter (oldFamily X) ι k))) :
    D.oldComponent R₁ U.transfer hZ R₂ f B₀ hj := by
  intro k
  obtain ⟨W,b,hw⟩ := hm k
  refine ⟨W,b,?_⟩
  letI := (placeTopology (L.primes k).val).top
  letI := (placeTopology (L.primes k).val).ring
  intro ψ hp
  obtain ⟨x,hx',hτ⟩ := hw ψ ⟨hp.smooth,hp.map,hp.inj,hp.equiv⟩
  let z : Frobenius K := (OldDepth.sites X).z k
  have hcm : group z ≤ cmGroup ρ := fun y hy ↦ (oldRestriction B₀ k ⟨y,hy⟩).prop
  exact ⟨x,hτ,U.away z (he (L.primes k).prop) (hx.2 k) hcm x hx'⟩

end CuspidalList.Compatible

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.CuspAtRaisedPrime
section




/-! # Applying Weil compatibility at a new prime with adjusted uniformizer -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

open Jacquet Jacquet.UnitaryForm Isobaric Isobaric.Chamber
variable {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {Y : Submodule F (D.A → F)}
    {f : D.model.AutomorphicPart Y} {σ : D'.G} {π : D'.linear}
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
open scoped Classical


variable {A' : SplitModels ι D' F}

open Patch.Monodromy Patch.Monodromy.Expansion
variable {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}

open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open DefiniteCatalogue
variable [TopologicalSpace F] {D₀ : Curves.Valuation.{u} p} [Algebra D₀.D F]
    {κ : ℤ_[p] →+* D₀.D} {hv : ContainsP V₀ p} {B₀ : Primes.Ground L p ρ}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {ν₀ : ∀ v : Place K, Primes.below v = p → Slope F (Primes.norm v)}
    {B : CuspidalList ι K F}
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 320000

open Control.Cover Jacquet Common Diagonal
variable {D} {X : FullSpace L p b₀ ι D₀.D}
    {l m a : ℕ} {hj : OldDepth X a} {hZ : BZ.{u}} {hs : ContainsP S p}
    {θ : GK K →* D₀.Dˣ} {A' : SplitModels ι D' F}
namespace CuspidalList.Compatible
variable (U : B.Compatible R₂ B₀ κ hv j ν₀)

theorem at_auxiliary [DecidableEq N.J] (hZ : BZ.{u}) (θ : GK K →* D₀.Dˣ)
    (hd : AtDepth N m l b₀) (he : expand S (N.run.y m) ⊆ V₀)
    (hm : ∀ k : N.J, B.Occurs (D:=D) (marked N m k) (N.run.y m k).w j f
      ((D.fresh sp (newUnits R₁ R₂ N m)).sel.inl.comp
        (Panel.enter (markedFamily (newUnits R₁ R₂ N m)) ι k))) :
    D.newComponent sp R₁ U.transfer hZ R₂ f B₀ θ hd := by
  intro k
  obtain ⟨W,b,hw⟩ := hm k
  refine ⟨W,b,?_⟩
  letI := (placeTopology (marked N m k)).top
  letI := (placeTopology (marked N m k)).ring
  intro ψ hp
  obtain ⟨a₁,a₂,a₃,a₄⟩ := hp
  obtain ⟨x,hx',hτ⟩ := hw ψ ⟨a₁,a₂,a₃,a₄⟩
  have h₀ : (N.run.y m k).v ∈ V₀ := he (.inr ⟨k,rfl⟩)
  have h₁ : Primes.below (N.run.y m k).v ≠ p := (N.run.good m).away k
  exact ⟨x,hτ,U.away _ h₀ h₁ (inside_cm B₀ (markedFixed N m k)) x hx'⟩

end CuspidalList.Compatible

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.RationalSubspacesFromTheSemistableComparisonOfBothOperators
section



/-! # Recognizing the rational subspaces via filtered semistable frames -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}


namespace Monodromy

variable {δ : R →ₗ[k] R} {N : (R ⊗[K] V) → (R ⊗[K] V)}
    {f : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {g : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}
theorem rational_column [FiniteDimensional k W] [FiniteDimensional k Y]
    (h : constants δ φ j Λ) (H : Compatible φ j i Λ T P e d)
    (hn : ∀ x, e (N x) = diff δ (e x)) (B : BasisOn φ j i Λ T P C f g)
    (hB : ∀ x, N (f x) = f (diff δ x))
    (y : Y) : ∃ x : W, (1:R) ⊗ₜ[k] x = e (f ((1:R) ⊗ₜ[k] y)) := by
  apply (horizontal_fixed h _).mp
  refine ⟨?_,?_,?_⟩
  · rw [← H.frobenius,B.frobenius,push_one]
  · rw [← hn,hB,on_factor,zero_at_one h,zero_tmul,map_zero,map_zero]
  · rw [← H.extend,← H.filtered,B.extend,B.filtered]
    exact ((horizontal_fixed h _).mpr ⟨y,rfl⟩).2.2

theorem frame_criterion [FiniteDimensional k W] (h : constants δ φ j Λ)
    (H : Compatible φ j i Λ T P e d) (hn : ∀ x, e (N x) = diff δ (e x)) :
    framed δ φ j i Λ T P N C ↔ ∃ U, Matched e C U := by
  refine ⟨?_,fun ⟨U,hU⟩ ↦ of_match H hn hU⟩
  rintro ⟨Y,_,_,_,f,g,B,hB⟩
  choose w hw using rational_column h H hn B hB
  refine ⟨Submodule.span k (Set.range w),?_⟩
  unfold Matched
  rw [← B.image,← Submodule.map_top,← Submodule.baseChange_top (R:=k) (M:=Y) R,
      generators,Submodule.map_span,Submodule.map_span,Submodule.baseChange_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨_,⟨y,_,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨y,rfl⟩,hw y⟩
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨_,⟨_,⟨y,Submodule.mem_top,rfl⟩,rfl⟩,(hw y).symm⟩

end Monodromy
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end
