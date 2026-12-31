import CoreBatch10388
import CoreBatch10392
import CoreBatch10401
import CoreBatch10400


-- Positive.ComparisonsOnDefiniteForms
section



/-! # Passing from local comparisons on definite forms to level structures -/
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
def localComparisons (R₁ : ReciprocitySystem.{u}) (R₂ : LocalWeil.Reciprocity R₁)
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
          W.AtPlaces (N:=N) (LocalIndices.split hp ha hs) R₁ hZ R₂
          (LocalIndices.Roster.atCoefficients c (LocalIndices.Roster.exact_support a E)) hj κ θ B₀ hs (LocalIndices.Roster.exact_support a E) c.j (D.components J ι)

variable {D} {E : Arithmetic.{u}} {R₁ : ReciprocitySystem.{u}} {B : Definite.BorelTheorem E}

theorem localComparisons.definite {R₂ : LocalWeil.Reciprocity R₁} {hZ : BZ.{u}}
    (h : D.localComparisons R₁ R₂ hZ B) : D.definite R₁ B := by
  intro K K' _ _ _ _ _ ι Z R T _ _ _ _ _ _ P d ν ρ S L p _ V _ ψ J ℓ hp ha
  intro W hs B₀ κ θ ht b l a _ S₀ τ₀ D₁ hr c j hj
  letI := Valued.mk' c.A.valuation
  intro N
  obtain ⟨i,hi⟩ := h J hp ha hs B₀ ht a hr c hj N
  letI := i
  exact ⟨i,hi.roster (LocalIndices.Roster.canonical E B L ha ι) ht hr⟩

end DefiniteCatalogue

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.JointComparisons
section



/-! # Finite image from local Weil comparisons for the standard definite group -/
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
    (hZ : PlaceRing.BZ.{u}) (hL : D.localComparisons R₁ R₂ hZ B₁) (hd : D.classical) (hr : Ψ.langlands D)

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

theorem torsion_from_comparisons : Torsion.{u,u} :=
  torsion_from_definite E L T Y Ψ hi hq ht hu hk h₂ D R₁ B₁ hL.definite hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M

theorem away_from_comparisons : Unramified.{u,u} :=
  away (torsion_from_comparisons E L T Y Ψ hi hq ht hu hk h₂ D R₁ B₁ R₂ hZ hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

theorem statements_from_comparisons : Deformation.Statements.{u} :=
  Deformation.all_statements (torsion_from_comparisons E L T Y Ψ hi hq ht hu hk h₂ D R₁ B₁ R₂ hZ hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

end BUFM.PositiveBG

end
end


-- Positive.RestrictingThePrimeFieldFrobeniusToAnActualIdempotentImage
section



/-! # The induced operator on the fixed submodule of the tensor crystal -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E]
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}


open Evaluation
namespace TensorImage
variable {K : Type u} [Field K] [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    (φ₀ : K ≃ₐ[ℚ_[p]] K)
    (R : Matrix W W ℚ_[p])
    (P : Matrix W W E)

variable {P R} (hc : Commute ((algebraMap ℚ_[p] E).mapMatrix R) P) (k : ℤ)

include hc in
theorem preserves (x : cut p K P) : advance φ₀ R k x.val ∈ cut p K P := by
  rw [mem,advance,mulVec_smul,mulVec_mulVec,← (extend R P K hc).eq,← mulVec_mulVec]
  change _ • (_ *ᵥ (_ *ᵥ (next φ₀ E ∘ x.val))) = _
  rw [image]

def frobenius (x : cut p K P) : cut p K P := ⟨_,preserves φ₀ hc k x⟩

theorem faithful (hu : IsUnit R) : Function.Injective (frobenius φ₀ hc k) :=
  fun _ _ h ↦ Subtype.ext (injective φ₀ R k hu (congrArg Subtype.val h))

theorem additive (x y : cut p K P) :
    frobenius φ₀ hc k (x+y) = frobenius φ₀ hc k x + frobenius φ₀ hc k y :=
  Subtype.ext (add φ₀ R k x.val y.val)

theorem semi (t : K) (u : E) (x : cut p K P) :
    frobenius φ₀ hc k ((t ⊗ₜ[ℚ_[p]] u) • x) =
      (φ₀ t ⊗ₜ[ℚ_[p]] u) • frobenius φ₀ hc k x :=
  Subtype.ext (scale φ₀ R k t u x.val)

end TensorImage

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheLocalFieldsAndTheLiftOfTheProjector
section



/-! # The fields, coefficient embeddings and the matrix before restriction -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000
structure CoefficientFields (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] F] (ν : Slope F q)
    (A : Matrix W W F) (a : S → ℕ) where
  labels : Nonempty S
  K : Type u
  [fieldK : Field K]
  [embed : Algebra K F]
  [base : Algebra ℚ_[p] K]
  [finiteK : FiniteDimensional ℚ_[p] K]
  [via : IsScalarTower ℚ_[p] K F]
  L : Type u
  [fieldL : Field L]
  [extendsK : Algebra K L]
  [over : Algebra L F]
  [tower : IsScalarTower K L F]
  E : Type u
  [field : Field E]
  [coeff : Algebra ℚ_[p] E]
  [finite : FiniteDimensional ℚ_[p] E]
  [inc : Algebra E F]
  [overQ : IsScalarTower ℚ_[p] E F]
  ι : K →ₐ[ℚ_[p]] E
  f : ℕ
  residue : 0 < f
  degree : finrank ℚ_[p] K = f
  φ₀ : K ≃ₐ[ℚ_[p]] K
  order : orderOf φ₀ = f
  P : Matrix W W E
  lift : (algebraMap E F).mapMatrix P = A
  J : Type u
  [fin : Fintype J]
  [mult : Nonempty J]
  τ : S × J → F ≃+* F
  isometric : ∀ i x, ν.val (τ i x) = ν.val x
  σ : S × J ≃ (E →ₐ[ℚ_[p]] F)
  extend : ∀ i x, σ i x = τ i (algebraMap E F x)
  select : ∀ i : S × J, a i.1 < f ∧
    ∀ t : K, σ i (ι ((φ₀ ^ a i.1) t)) = algebraMap K F t

attribute [instance] CoefficientFields.fieldK CoefficientFields.embed CoefficientFields.base CoefficientFields.finiteK CoefficientFields.via
  CoefficientFields.fieldL CoefficientFields.extendsK CoefficientFields.over CoefficientFields.tower CoefficientFields.field CoefficientFields.coeff CoefficientFields.finite
  CoefficientFields.inc CoefficientFields.overQ
  CoefficientFields.fin CoefficientFields.mult
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheConcreteCrystalOverTheCoefficientFields
section


/-! # The actual tensor submodule, its splitting and its twisted operator -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace CoefficientFields
variable (M : CoefficientFields p ν A a)

abbrev V := cut p M.K M.P

theorem idempotent (ha : IsIdempotentElem A) : IsIdempotentElem M.P := by
  have eq : (algebraMap M.E F).mapMatrix (M.P * M.P) =
      (algebraMap M.E F).mapMatrix M.P := by rw [map_mul,M.lift,ha.eq]
  show M.P * M.P = M.P
  ext i j
  exact (algebraMap M.E F).injective (congrFun (congrFun eq i) j)

theorem components (i : S × M.J) :
    (M.σ i).toRingHom.mapMatrix M.P = A.map (M.τ i) := by
  refine Eq.trans ?_ (congrArg (fun T ↦ Matrix.map T (M.τ i)) M.lift)
  ext x y
  exact M.extend i _

def decompose [IsAlgClosed F] (ha : IsIdempotentElem A) :
    F ⊗[M.L] (M.L ⊗[M.K] M.V) ≃ₗ[F] slots A M.τ :=
  decomposition M.σ (M.idempotent ha) M.τ M.components M.L

variable (hc : Commute ((algebraMap ℚ_[p] F).mapMatrix R) A)
def operator (k : ℤ) : M.V → M.V :=
  frobenius M.φ₀ (descend R M.P M.lift hc) k

def agrees [IsAlgClosed F] (ha : IsIdempotentElem A)
    (D₀ : S → ℤ → Submodule F (space F A))
    (k : ℤ) (fil : ℤ → Submodule M.L (M.L ⊗[M.K] M.V)) :=
  ∀ j x, x ∈ (fil j).baseChange F ↔ levels A M.τ D₀ (j-k) (M.decompose ha x)

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheOneStepCrystalFromTheActualProjectedTensorProduct
section


/-! # The one-step crystal of the actual image with its canonical evaluation maps -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace CoefficientFields
variable (M : CoefficientFields p ν A a)

variable [IsAlgClosed F] (ha : IsIdempotentElem A)
    (hu : IsUnit ((algebraMap ℚ_[p] F).mapMatrix R))
    (hc : Commute ((algebraMap ℚ_[p] F).mapMatrix R) A)
    (fil : ℤ → Submodule M.L (M.L ⊗[M.K] M.V)) (hf : M.agrees ha D₀ k fil)

def crystal : TensorFibre p ν A R a D₀ k where
  labels := M.labels
  K := M.K
  L := M.L
  E := M.E
  ι := M.ι
  f := M.f
  residue := M.residue
  degree := M.degree
  φ₀ := M.φ₀
  order := M.order
  V := M.V
  dim := TensorImage.finite M.P
  φ := M.operator hc k
  inj := faithful M.φ₀ (descend R M.P M.lift hc) k (unit R hu)
  plus := additive M.φ₀ (descend R M.P M.lift hc) k
  semilinear := TensorImage.semi M.φ₀ (descend R M.P M.lift hc) k
  coord := (cut p M.K M.P).subtype
  image := projection M.P M.ι M.lift
  nextCoord _ := rfl
  J := M.J
  τ := M.τ
  isometric := M.isometric
  σ := M.σ
  extend := M.extend
  select := M.select
  fil := fil
  split := M.decompose ha
  filtration := hf
  components := TensorImage.pure M.σ (M.idempotent ha) M.τ M.components M.L

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.ATriangularEliminationInAConjugationStableSubspace
section


/-! # Eliminating one coefficient in a subspace over a field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput.Projected
open scoped Classical TensorProduct
open Module Matrix
universe u
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 440000
namespace FixedDescent
variable {L F I V : Type u} [Field L] [Field F] [Algebra L F]
    [Fintype I] [AddCommGroup V] [Module L V]

def supported (t : Finset I) (x : I → F) : Prop := ∀ i, i ∉ t → x i = 0

omit [Fintype I] in
theorem down {t : Finset I} {x : I → F} (h : supported t x) (i : I) (hi : x i = 0) :
    supported (t.erase i) x := by
  intro j hj
  by_cases hji : j = i
  · exact hji ▸ hi
  · exact h j fun ht ↦ hj (Finset.mem_erase.mpr ⟨hji,ht⟩)

omit [Fintype I] in
theorem eliminate {t : Finset I} {x y : I → F} (h : supported t x) (g : supported t y)
    (i : I) (hi : y i ≠ 0) :
    supported (t.erase i) (x - (x i / y i) • y) := by
  apply down
  · intro j hj
    simp only [Pi.sub_apply,Pi.smul_apply,h j hj,g j hj,smul_zero,sub_zero]
  · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hi,sub_self]

end FixedDescent
end BUFM.Periods.Weil.Splitting.CrystalInput.Projected

end
end


-- Positive.EliminatingANonzeroCoordinateFromAFixedVectorTest
section


/-! # A conjugation-stable subspace is generated by its fixed vectors -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput.Projected
open scoped Classical TensorProduct
open Module Matrix
universe u
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 440000
namespace FixedDescent
variable {L F I V : Type u} [Field L] [Field F] [Algebra L F]
    [Fintype I] [AddCommGroup V] [Module L V]

variable (L) {D U : Submodule F (I → F)}

omit [Fintype I] in
theorem lower (h : ∀ (g : F ≃ₐ[L] F) (x : I → F), x ∈ D → g ∘ x ∈ D)
    (u : ∀ x ∈ D, (∀ g : F ≃ₐ[L] F, g ∘ x = x) → x ∈ U)
    (t : Finset I) : ∀ x ∈ D, supported t x → x ∈ U := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro x hx ht
    by_cases eq : x = 0
    · exact eq.symm ▸ U.zero_mem
    by_cases s : ∃ y ∈ D, supported t y ∧ y ≠ 0 ∧ ∃ i ∈ t, y i = 0
    · obtain ⟨y,hy,gy,ne,i,hi,yi⟩ := s
      have hu := ih _ (Finset.erase_ssubset hi) y hy (down gy i yi)
      obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
      have hj' : j ∈ t := Classical.byContradiction fun he ↦ hj (gy j he)
      have e := ih _ (Finset.erase_ssubset hj') _ (D.sub_mem hx
        (D.smul_mem (x j / y j) hy)) (eliminate ht gy j hj)
      exact (U.sub_mem_iff_left (U.smul_mem _ hu)).mp e
    obtain ⟨i,hi⟩ := Function.ne_iff.mp eq
    change x i ≠ 0 at hi
    have it : i ∈ t := Classical.byContradiction fun he ↦ hi (ht i he)
    let y := (x i)⁻¹ • x
    have hy : y ∈ D := D.smul_mem _ hx
    have hyi : y i = 1 := inv_mul_cancel₀ hi
    have f : ∀ g : F ≃ₐ[L] F, g ∘ y = y := by
      intro g
      by_contra he
      apply s
      refine ⟨_,D.sub_mem (h g y hy) hy,?_,sub_ne_zero.mpr he,i,it,?_⟩
      · intro j hj
        have e : y j = 0 := by simp only [y,Pi.smul_apply,ht j hj,smul_zero]
        simp only [Pi.sub_apply,Function.comp_apply,e,map_zero,sub_zero]
      · simp only [Pi.sub_apply,Function.comp_apply,hyi,map_one,sub_self]
    have e := U.smul_mem (x i) (u y hy f)
    rw [show x i • y = x by exact smul_inv_smul₀ hi x] at e
    exact e

end FixedDescent
end BUFM.Periods.Weil.Splitting.CrystalInput.Projected

end
end


-- Positive.TheFixedVectorsInTheExtendedCoordinatesOfABasis
section


/-! # Fixed vectors after scalar extension of a finite-dimensional space -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput.Projected
open scoped Classical TensorProduct
open Module Matrix
universe u
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 440000
namespace FixedDescent
variable {L F I V : Type u} [Field L] [Field F] [Algebra L F]
    [Fintype I] [AddCommGroup V] [Module L V]

variable (b : Basis I L V)

def conjugate (g : F ≃ₐ[L] F) := TensorProduct.map g.toLinearMap (LinearMap.id : V →ₗ[L] V)

theorem pure (g : F ≃ₐ[L] F) (a : F) (x : V) :
    conjugate g (a ⊗ₜ[L] x) = g a ⊗ₜ[L] x := rfl

theorem on_basis (g : F ≃ₐ[L] F) (x : F ⊗[L] V) :
    (b.baseChange F).equivFun (conjugate g x) = g ∘ (b.baseChange F).equivFun x := by
  induction x using TensorProduct.induction_on with
  | zero => ext i; simp only [map_zero,Pi.zero_apply,Function.comp_apply]
  | add x y h j =>
    rw [map_add,map_add,h,j,map_add]
    exact funext fun i ↦ (map_add g _ _).symm
  | tmul a x =>
    ext i
    change (b.baseChange F).repr (g a ⊗ₜ[L] x) i = g ((b.baseChange F).repr (a ⊗ₜ[L] x) i)
    rw [Basis.baseChange_repr_tmul,Basis.baseChange_repr_tmul,Algebra.smul_def,Algebra.smul_def,
      map_mul,AlgEquiv.commutes]

theorem descend [IsGalois L F] (x : I → F)
    (h : ∀ g : F ≃ₐ[L] F, g ∘ x = x) :
    ∃ v : V, (b.baseChange F).equivFun (1 ⊗ₜ[L] v) = x := by
  have hr (i : I) : x i ∈ Set.range (algebraMap L F) := by
    apply IntermediateField.mem_bot.mp
    rw [← InfiniteGalois.fixedField_bot,IntermediateField.mem_fixedField_iff]
    exact fun g _ ↦ congrFun (h g) i
  choose a ha using hr
  refine ⟨b.equivFun.symm a,?_⟩
  ext i
  change (b.baseChange F).repr _ i = x i
  rw [Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]
  change algebraMap L F (b.equivFun (b.equivFun.symm a) i) = _
  rw [LinearEquiv.apply_symm_apply,ha]

end FixedDescent
end BUFM.Periods.Weil.Splitting.CrystalInput.Projected

end
end


-- Positive.DescentOfSubspacesByFiniteSupportElimination
section



/-! # Descent from a possibly infinite Galois field by elimination on a finite support -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput.Projected
open scoped Classical TensorProduct
open Module Matrix
universe u
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 440000
namespace FixedDescent
variable {L F I V : Type u} [Field L] [Field F] [Algebra L F]
    [Fintype I] [AddCommGroup V] [Module L V]

variable (D : Submodule F (F ⊗[L] V))

def rational : Submodule L V :=
  (D.restrictScalars L).comap (TensorProduct.mk L F V 1)

theorem inclusion : (rational D).baseChange F ≤ D := by
  rw [Submodule.baseChange,Submodule.span_le]
  rintro _ ⟨x,hx,rfl⟩
  exact hx

theorem descend_subspace [IsGalois L F] (b : Basis I L V)
    (hD : ∀ (g : F ≃ₐ[L] F) (x : F ⊗[L] V), x ∈ D → conjugate g x ∈ D) :
    (rational D).baseChange F = D := by
  let e := (b.baseChange F).equivFun
  let H := D.comap e.symm.toLinearMap
  let U := ((rational D).baseChange F).comap e.symm.toLinearMap
  have h (g : F ≃ₐ[L] F) (x) (hx : x ∈ H) : g ∘ x ∈ H := by
    obtain ⟨y,rfl⟩ := e.surjective x
    change e.symm (e y) ∈ D at hx
    rw [LinearEquiv.symm_apply_apply] at hx
    change e.symm (g ∘ e y) ∈ D
    rw [← show e (conjugate g y) = g ∘ e y from on_basis b g y,LinearEquiv.symm_apply_apply]
    exact hD g y hx
  have u (x) (hx : x ∈ H) (he : ∀ g : F ≃ₐ[L] F, g ∘ x = x) : x ∈ U := by
    obtain ⟨v,hv⟩ := descend b x he
    change e (1 ⊗ₜ[L] v) = x at hv
    change e.symm x ∈ D at hx
    change e.symm x ∈ (rational D).baseChange F
    rw [← hv,LinearEquiv.symm_apply_apply] at hx ⊢
    exact Submodule.tmul_mem_baseChange_of_mem _ (show v ∈ rational D from hx)
  refine le_antisymm (inclusion D) ?_
  intro x hx
  have he : e x ∈ H := show e.symm (e x) ∈ D by rwa [LinearEquiv.symm_apply_apply]
  have hh := lower L h u Finset.univ _ he (fun i hi ↦ (hi (Finset.mem_univ i)).elim)
  change e.symm (e x) ∈ (rational D).baseChange F at hh
  rwa [LinearEquiv.symm_apply_apply] at hh

end FixedDescent
end BUFM.Periods.Weil.Splitting.CrystalInput.Projected

end
end


-- Positive.TheInducedPermutationOfTheCoefficientEmbeddings
section



/-! # The permutation induced by an automorphism over the completed base field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace CoefficientFields
variable (M : CoefficientFields p ν A a)

open FixedDescent
variable (g : F ≃ₐ[M.L] F) (i : S × M.J)

theorem fixes (x : M.K) : g (algebraMap M.K F x) = algebraMap M.K F x := by
  rw [IsScalarTower.algebraMap_apply M.K M.L F,g.commutes]

def onClosure : F ≃ₐ[ℚ_[p]] F where
  __ := g.toRingEquiv
  commutes' x := by
    change g (algebraMap ℚ_[p] F x) = _
    rw [IsScalarTower.algebraMap_apply ℚ_[p] M.K F,M.fixes]

def before : S × M.J :=
  M.σ.symm ((M.onClosure g).symm.toAlgHom.comp (M.σ i))

theorem move (t : M.E) : g (M.σ (M.before g i) t) = M.σ i t := by
  rw [before,Equiv.apply_symm_apply]
  exact g.apply_symm_apply _

def change (i : S × M.J) : F ≃ₐ[M.E] F where
  __ := ((M.τ (M.before g i)).trans g.toRingEquiv).trans (M.τ i).symm
  commutes' t := by
    change (M.τ i).symm (g (M.τ (M.before g i) (algebraMap M.E F t))) = _
    rw [← M.extend,M.move,M.extend,RingEquiv.symm_apply_apply]

theorem move_pair (x : M.K ⊗[ℚ_[p]] M.E) :
    g (atPair (IsScalarTower.toAlgHom ℚ_[p] M.K F) (M.σ (M.before g i)) x) =
      atPair (IsScalarTower.toAlgHom ℚ_[p] M.K F) (M.σ i) x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul x y =>
    rw [tensor,tensor,map_mul,M.move]
    exact congrArg (· * _) (M.fixes g x)

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.ConjugationOnTheProjectedEvaluationOfAPureTensor
section


/-! # Equivariance at the fixed embedding of the completed field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace CoefficientFields
variable (M : CoefficientFields p ν A a)

open FixedDescent
variable (g : F ≃ₐ[M.L] F) (i : S × M.J)

variable [IsAlgClosed F] (ha : IsIdempotentElem A)

theorem change_scalar (b : F) (x : M.L ⊗[M.K] M.V) :
    (M.decompose ha (b ⊗ₜ[M.L] x) i).val =
      b • (M.decompose ha (1 ⊗ₜ[M.L] x) i).val := by
  have h : (b ⊗ₜ[M.L] x) = b • ((1:F) ⊗ₜ[M.L] x) := by
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [h,LinearEquiv.map_smul]
  rfl

theorem rational_evaluation (x : M.L ⊗[M.K] M.V) :
    (M.decompose ha ((1:F) ⊗ₜ[M.L] x) i).val =
      g ∘ (M.decompose ha ((1:F) ⊗ₜ[M.L] x) (M.before g i)).val := by
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [TensorProduct.tmul_zero,map_zero]
    exact funext fun _ ↦ (map_zero g).symm
  | add x y h j =>
    rw [TensorProduct.tmul_add,map_add,Pi.add_apply,Pi.add_apply,
      Submodule.coe_add,Submodule.coe_add,h,j]
    exact funext fun _ ↦ (map_add g _ _).symm
  | tmul t x =>
    have e : ((1:F) ⊗ₜ[M.L] (t ⊗ₜ[M.K] x)) =
        (algebraMap M.L F t) ⊗ₜ[M.L] ((1:M.L) ⊗ₜ[M.K] x) := by
      nth_rw 1 [← mul_one t,← smul_eq_mul,← TensorProduct.smul_tmul']
      rw [TensorProduct.tmul_smul,TensorProduct.smul_tmul',Algebra.smul_def,mul_one]
    rw [e,M.change_scalar i,M.change_scalar (M.before g i)]
    unfold decompose
    rw [TensorImage.pure,TensorImage.pure]
    ext j
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,g.commutes,M.move_pair]

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.AProjectedSubspaceSpannedOverTheFiniteCoefficientField
section


/-! # Stability under automorphisms fixing the coordinates of a spanning set -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace DefinedOver
variable (E : Type u) [Field E] [Algebra E F] (D : Submodule F (space F A))

def rational : Set (space F A) := {x | x ∈ D ∧ ∀ j, x.val j ∈ Set.range (algebraMap E F)}

def spans : Prop := D ≤ Submodule.span F (rational E D)

variable {E D}

omit [DecidableEq W] in
theorem conjugate (h : spans E D) (g : F ≃ₐ[E] F) (x : space F A) (hx : x ∈ D) :
    ∃ y ∈ D, y.val = g ∘ x.val := by
  have h' := h hx
  clear hx
  induction h' using Submodule.span_induction with
  | mem x hx =>
    refine ⟨x,hx.1,?_⟩
    ext i
    obtain ⟨a,ha⟩ := hx.2 i
    rw [Function.comp_apply,← ha,g.commutes]
  | zero =>
    exact ⟨0,D.zero_mem,funext fun _ ↦ (map_zero g).symm⟩
  | add x y _ _ u v =>
    obtain ⟨z,hz,hxz⟩ := u
    obtain ⟨w,hw,hyw⟩ := v
    refine ⟨z+w,D.add_mem hz hw,?_⟩
    rw [Submodule.coe_add,Submodule.coe_add,hxz,hyw]
    exact funext fun _ ↦ (map_add g _ _).symm
  | smul b x _ u =>
    obtain ⟨z,hz,hxz⟩ := u
    refine ⟨g b • z,D.smul_mem _ hz,?_⟩
    rw [Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,hxz]
    exact funext fun _ ↦ (map_mul g _ _).symm

end DefinedOver
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.GaloisConjugationOnTheDoubleScalarExtension
section


/-! # Conjugation and permutation of the coefficient slots -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

open TensorImage
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

namespace CoefficientFields
variable (M : CoefficientFields p ν A a)

open FixedDescent
variable (g : F ≃ₐ[M.L] F) (i : S × M.J)

variable [IsAlgClosed F] (ha : IsIdempotentElem A)

theorem conjugate_evaluation (x : F ⊗[M.L] (M.L ⊗[M.K] M.V)) :
    (M.decompose ha (FixedDescent.conjugate (V:=M.L ⊗[M.K] M.V) g x) i).val =
      g ∘ (M.decompose ha x (M.before g i)).val := by
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [map_zero,map_zero]
    exact funext fun _ ↦ (map_zero g).symm
  | add x y h j =>
    rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,
      Submodule.coe_add,Submodule.coe_add,h,j]
    exact funext fun _ ↦ (map_add g _ _).symm
  | tmul b x =>
    rw [FixedDescent.pure,M.change_scalar i,M.change_scalar (M.before g i),M.rational_evaluation g]
    exact funext fun _ ↦ (map_mul g _ _).symm

theorem pullback_evaluation (x : F ⊗[M.L] (M.L ⊗[M.K] M.V)) :
    (back (M.τ i) (M.decompose ha (FixedDescent.conjugate (V:=M.L ⊗[M.K] M.V) g x) i)).val =
      M.change g i ∘
        (back (M.τ (M.before g i)) (M.decompose ha x (M.before g i))).val := by
  change (M.τ i).symm ∘ (M.decompose ha (FixedDescent.conjugate (V:=M.L ⊗[M.K] M.V) g x) i).val = _
  rw [M.conjugate_evaluation g i]
  ext j
  change _ = (M.τ i).symm (g (M.τ (M.before g i) ((M.τ (M.before g i)).symm _)))
  rw [RingEquiv.apply_symm_apply]
  rfl

end CoefficientFields
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end
