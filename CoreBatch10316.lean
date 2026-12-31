import CoreBatch10298
import CoreBatch10178
import CoreBatch10280
import CoreBatch10275
import CoreBatch00293
import CoreBatch00304
import CoreBatch00296
import CoreBatch00313
import CoreBatch00281
import CoreBatch00314


-- Positive.MatrixLevels
section




/-! # Integral and characteristic-zero data at the matrix levels -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {H : N.FullHypotheses X e χ G gap} {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection

open Control Spherical
variable [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O] [CharP (ResidueField O) p]
    {s : GK K →* Point e χ} {v : N.M.G →* Point e χ}
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 170000

open Adeles
variable {E A₁ X₁ : Type u} [Field E] [Algebra O E] [Fintype X₁] [DecidableEq X₁]
    {R₀ : Representatives A₁ (FixedPlace N)} {P₁ : Adeles.Level A₁ X₁}
    {H₁ : RawHecke (FixedPlace N) O (X₁ → O)} {u : FixedPlace N → Oˣ}
set_option maxHeartbeats 5000000

variable [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] [CharZero E]
    {I₁ : Type u} {T₁ : I₁ → Type u}
    {V₁ : ∀ i, (X₁ → O) →ₗ[O] (T₁ i → E)} {α : FixedPlace N → I₁ → ℕ → E}
    {r : I₁ → cmGroup ρ →* Matrix ι ι E}

open Control.Cover
variable [Nonempty ι] {θ : X.WeightIndex → Oˣ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq N.J]
    [DecidableEq X.WeightIndex] {η : Ω₀ →* Oˣ}
    {B₁ : Primes.Ground L p ρ} {b' : ℕ}
set_option maxHeartbeats 7600000

inductive MatrixLevels (N : Marking L p ρ C hS A) [DecidableEq N.J]
    (B₁ : Primes.Ground L p ρ) (s : GK K →* Point e χ) (S₀ : X.Directions)
    (θ : X.WeightIndex → Oˣ) (D₁ : ∀ k, UnitScalars S₀ θ k) : Prop
  | spaces [Nonempty ι] [TopologicalSpace O] [CompactSpace O] [T2Space O] [IsTopologicalRing O]
    {A₁ X₁ E Ω₀ : Type u}
    [Field E] [CharZero E] [Algebra O E] [IsAlgClosed E] [Algebra.IsAlgebraic O E]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] [CommGroup Ω₀] [Fintype Ω₀]
    (R₀ : Representatives A₁ (FixedPlace N)) (P₁ : Adeles.Level A₁ X₁)
    (u : FixedPlace N → Oˣ) (η : Ω₀ →* Oˣ)
    {I₁ : Type u} [Fintype I₁] [DecidableEq I₁] {T₁ : I₁ → Type u}
    (V₁ : FiniteSpectrum X₁ I₁ T₁ E)
    (r : I₁ → cmGroup ρ →* Matrix ι ι E)
    (hf : Function.Injective (algebraMap O E)) (hu : Continuous (algebraMap O E))
    (hΩ : ∀ x : Ω₀, ∃ n : ℕ, x^(p^n) = 1)
    (T₀ : CompactPoints A₁) (C₀ : Grid.{u}) [MulAction C₀.GroupAt A₁]
    [Fintype C₀.V] [Nonempty C₀.ι] {W₀ : C₀.Shape}
    (hp : Lists (allFactors C₀.N) C₀.s R₀.positive)
    {U₀ : Subgroup T₀.H} {c₀ : T₀.Part C₀.GroupAt}
    (he : CompactPoints.OrdinaryLevel c₀ W₀ R₀ P₁ U₀)
    (h : HasDescent c₀ W₀ R₀ P₁ U₀ u s E)
    (ha : ∀ i, ∃ A₀ : DiscreteSource L χ S (r i),
      ∀ z : FixedPlace N, A₀.Split z.z z.element (algebraMap O E (u z).val)
        P₁ (R₀.good z) (Set.range (V₁.inc i)))
    {u₀ : ℕ} (hT : MatrixTowers T₀ C₀ R₀ P₁ u s E B₁ S₀ θ D₁ η u₀)

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [Nonempty ι]
    [CharZero O] [CharP (ResidueField O) p] [IsLocalRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O] in
theorem MatrixLevels.jacquet {D₁ : ∀ k, UnitScalars S₀ θ k} (h : MatrixLevels N B₁ s S₀ θ D₁) :
    JacquetLevels N B₁ s S₀ θ D₁ := by
  cases h with
  | spaces R₀ P₁ u η V₁ r hf hu hΩ T₀ C₀ hp he h ha hT =>
    classical
    letI := @Fintype.ofFinite _ he.level.finite
    have hg := he.separate
    choose A₀ hA using ha
    let α (z : FixedPlace N) i := (A₀ i).labelsAt z.z
    have ht : V₁.Good P₁ R₀ α := fun z i j v ↦ (hA i z).eigen j ⟨v,rfl⟩
    have hs := fun (z : FixedPlace N) i ↦
      (A₀ i).parameter hS B₁ C.cheb z.hv rfl (hA i z).spherical
    exact .spaces R₀ P₁ u η (V₁.component O) α r hf hu hΩ (h.initial he.level hp).some
      (he.factored.level.effective hp)
      (separate_positive hp hg) (V₁.injective_components hf) ht.project (fun i ↦ (A₀ i).packet hS) hs
      (hT.columns hΩ hf hp hg)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.AutomorphicLevels
section



/-! # Classical decompositions and the original linear-group representation at all levels -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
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

variable {M : SplitComponents ι D'} {hs : ContainsP S p}

inductive AutomorphicLevels (N : Marking L p ρ C hS A) [DecidableEq N.J]
    (B₀ : Primes.Ground L p ρ) (s₀ : GK K →* Point e ψ)
    (S₀ : X.Directions) (τ₀ : X.WeightIndex → D₀.Dˣ) (D₁ : ∀ k, UnitScalars S₀ τ₀ k)
    (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ)
    (B : cmGroup ρ → Matrix ι ι D₀.D) (M : SplitComponents ι D') : Prop
  | forms [Nonempty ι] [TopologicalSpace D₀.D] [CompactSpace D₀.D] [T2Space D₀.D]
    [IsTopologicalRing D₀.D] {A₁ X₁ F Ω₀ : Type u}
    [Field F] [CharZero F] [Algebra D₀.D F] [IsAlgClosed F] [Algebra.IsAlgebraic D₀.D F]
    [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] [CommGroup Ω₀] [Fintype Ω₀]
    (R₀ : Representatives A₁ (FixedPlace N)) (P₁ : Adeles.Level A₁ X₁)
    (η : Ω₀ →* D₀.Dˣ) (j : ℂ ≃+* F)
    (hi : Function.Injective (algebraMap D₀.D F)) (hc : Continuous (algebraMap D₀.D F))
    (hΩ : IsPGroup p Ω₀)
    (T₀ : CompactPoints A₁) (C₀ : Grid.{u}) [MulAction C₀.GroupAt A₁]
    [Fintype C₀.V] [Nonempty C₀.ι] {W₀ : C₀.Shape}
    [TopologicalSpace C₀.GroupAt] [IsTopologicalGroup C₀.GroupAt]
    (hp : Lists (allFactors C₀.N) C₀.s R₀.positive)
    {U₀ V : Subgroup T₀.H} {c₀ : T₀.Part C₀.GroupAt}
    (he : CompactPoints.OrdinaryLevel c₀ W₀ R₀ P₁ U₀)
    (hb : CompactPoints.Box c₀ U₀ (allFactors W₀.K) V)
    (hf : letI := T₀.act
          M.Factorization S p W₀ V j R₀ P₁)
    {π : D'.linear} (hg : M.Initial S B j π)
    (hs : ContainsP S p)
    (hd : DiscreteDecomposition L R₀ P₁ κ hs j)
    {u₀ : ℕ} (ht : TransferTowers T₀ C₀ R₀ P₁ κ θ j hs s₀ B₀ S₀ τ₀ D₁ η u₀)

omit [NumberField K'] in
theorem AutomorphicLevels.matrices (ha : Admissible J S u.ℓ) (a : D'.Inputs u)
    (hc : SplitComponents.Compatible θ B s₀) (h : Tate.Normalization κ ρ ψ θ)
    (hl : AutomorphicLevels N B₀ s₀ S₀ τ₀ D₁ κ θ B M) :
    MatrixLevels N B₀ s₀ S₀ τ₀ D₁ := by
  cases hl with
  | forms R₀ P₁ η j hi hu hΩ T₀ C₀ hp he hb hf hg hs hd ht =>
    haveI := he.level.finite
    obtain ⟨I,f,d,T',V₁,r,hr⟩ := hd.source hu h
    exact .spaces R₀ P₁ (factorAt N θ) η V₁ r hi hu hΩ T₀ C₀ hp he
      (hg.descent ha a hc hb hf) hr (ht.matrices hu h)

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.WeilComponents
section



/-! # Exact local comparisons required of an attached cuspidal representation -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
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
namespace SplitComponents
variable {M : SplitComponents ι D'} {π : D'.linear}
    {T' : WeilInertia K' (Fintype.card ι)}
    {q₀ : GK K' → Matrix ι ι D₀.D} {h : PositiveField J ρ}

def InertiaTrivial (J : FieldView K K') (q₀ : GK K' → Matrix ι ι D₀.D) (v : Place K) :
    Prop := ∀ l, Above l v → ∀ x : GK K', InertiaAt l (J.emb x) → q₀ x = 1

def atSubgroup (h : PositiveField J ρ) (q₀ : GK K' → Matrix ι ι D₀.D) :
    cmGroup ρ → Matrix ι ι D₀.D := fun g ↦ q₀ (h.atCM.symm g)

/-- Weight, the Steinberg character over p and the local Langlands
comparison away from p. Inertia of the finite Weil part is distinguished
from the actual action on the Galois lattice. -/
structure Attached (M : SplitComponents ι D') (j : ℂ ≃+* F)
    (q₀ : GK K' → Matrix ι ι D₀.D) (T' : WeilInertia K' (Fintype.card ι))
    (π : D'.linear) : Prop where
  cusp : D'.RACSDC π
  weight : D'.weightAt π = D'.unit
  good : ∀ v, Primes.below v ≠ p → InertiaTrivial J q₀ v → D'.unramified v (D'.atPlace π v)
  special : ∀ v, Primes.below v = p → WeilSpectrum.TrivialAt (ι := ι) T' J v →
    M.steinberg v (D'.atPlace π v)
  types : ∀ v, Primes.below v ≠ p → WeilSpectrum.TrivialAt (ι := ι) T' J v →
    M.iwahori v (D'.atPlace π v)
  frob : ∀ z : Frobenius K, Primes.below z.v ≠ p →
    D'.unramified z.v (D'.atPlace π z.v) → ∀ x, J.emb x = z.φ⁻¹ →
    ((algebraMap D₀.D F).mapMatrix (q₀ x)).charpoly =
      ((ComplexRoots.root j.toRingHom z.v).val ^ (Fintype.card ι - 1) •
        diagonal (M.parameters j z (D'.atPlace π z.v))).charpoly

end SplitComponents

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.ComponentsToInitial
section


/-! # The good and exceptional local components after field preparation -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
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
namespace SplitComponents
variable {M : SplitComponents ι D'} {π : D'.linear}
    {T' : WeilInertia K' (Fintype.card ι)}
    {q₀ : GK K' → Matrix ι ι D₀.D} {h : PositiveField J ρ}

omit [TopologicalSpace F] [IsTopologicalRing F] [NumberField K'] in
theorem Attached.initial (c : M.Attached j q₀ T' π) (h : PositiveField J ρ) (hp : ContainsP S p)
    (hg : ∀ v ∉ S, InertiaTrivial J q₀ v)
    (ht : ∀ v ∈ S, WeilSpectrum.TrivialAt (ι := ι) T' J v) :
    M.Initial S (atSubgroup h q₀) j π := by
  have ha (v) (hv : v ∉ S) : Primes.below v ≠ p :=
    below_ne.mpr fun h ↦ hv (hp _ h)
  have hb : D'.GoodAway S π := fun v hv ↦ c.good v (ha v hv) (hg v hv)
  refine ⟨c.cusp,c.weight,hb,fun v hv ↦ c.special v hv (ht v (hp v ?_)),
    fun v hv hn ↦ c.types v hn (ht v hv),?_⟩
  · exact (not_iff_not.mp below_ne).mp hv
  intro z hz g he
  exact c.frob z (ha z.v hz) (hb z.v hz) (h.atCM.symm g) ((h.inverse g).trans he.symm)

end SplitComponents

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.MatrixMarkings
section



/-! # Matrix quotients for a marking -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Catalogue Primes.Catalogue.FullSpace
open Primes.Marking Reduction.PairedModel GeneralBUFM.Node
variable {ι ω T K Z : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] 
    [Group Z] {P : ι → ι → Prop}
    [Fintype (Cells (parts (O := ω) P))]
    {p b : ℕ} [Fact p.Prime] {D : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    {d : Symmetry (parts (O := ω) P) Z} {ν : Z →* (ResidueField D)ˣ}
    {ρ : GK K →* Point d ν}
open SectionTen Flags Ordinary
variable [Fintype T] [NumberField K] [Finite Z] 
    [Fintype (Cells (fun _ _ : Rows ι ω ↦ True))]

variable [Finite (ResidueField D)]
    {H : Primes.Ground U p ρ}
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000

namespace FieldLevel
variable (a : FieldLevel H)

open Primes.Marking.Ambient.Projection

def WithMatrices (E : Arithmetic.{u}) (a : FieldLevel H)
    (θ : a.X.WeightIndex → a.O.Dˣ) (D₁ : ∀ k, UnitScalars a.S₀ θ k) : Prop :=
  ∃ (A : Set ℕ) (_ : DecidableEq a.X.WeightIndex), A.Finite ∧
    ∀ N : Marking U p ρ (E.primes K p) (finite U) A,
      ∃ _ : DecidableEq N.J, MatrixLevels N H a.t a.S₀ θ D₁


omit [Finite Z] [IsNoetherianRing D] [Fintype (Cells (parts (O := ω) P))] in
theorem WithMatrices.jacquet {E : Arithmetic.{u}} {θ : a.X.WeightIndex → a.O.Dˣ}
    {D₁ : ∀ k, UnitScalars a.S₀ θ k}
    (h : a.WithMatrices E θ D₁) : a.WithJacquet E θ D₁ := by
  obtain ⟨A,dc,ha,h⟩ := h
  refine ⟨A,dc,ha,?_⟩
  intro N
  obtain ⟨dn,hn⟩ := h N
  exact ⟨dn,hn.jacquet⟩

end FieldLevel

end BUFM.PositiveBG

end
end


-- Positive.LocalFixedAway
section



/-! # The initial form away from the coefficient prime, place by place -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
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

namespace SplitComponents
variable {M : SplitComponents ι D'} {π : D'.linear} {σ : D'.G}
    {η₀ : C₀.UnitsAtAll →* F} {H : Type u} [Group H] [MulAction H A₁] {V' : Subgroup H}
    [TopologicalSpace C₀.GroupAt] [IsTopologicalGroup C₀.GroupAt]

open CompactPoints Jacquet Jacquet.UnitaryForm
variable {Z₀ : Submodule F (A₁ → F)} {a : T₀.AutomorphicPart Z₀}
    {D : ProductAway V (offPrime K p)}

def AwayTypes (M : SplitComponents ι D') (S : Set (Place K))
    (D : ProductAway V (offPrime K p)) (σ : D'.G) (a : T₀.AutomorphicPart Z₀) :=
  (∀ i : offPrime K p, i.val ∉ S → D'.spherical σ i.val → D.InvariantsAt i a) ∧
  ∀ i : offPrime K p, i.val ∈ S → M.iwahori i.val (D'.localChange σ i.val) →
    ∀ D₁ : Submodule F Z₀, ∀ b : SimplePart (a.atPlace (D.proj i).inl) D₁,
    Nonempty (Panel.UnramifiedPrincipalFactor (Fintype.card ι)
      (F:=F) (V:=↥D₁) (b.2.1.subaction.comp (D.level i).subtype))

omit [NumberField K'] [TopologicalSpace F] [IsTopologicalRing F] [Fact p.Prime] in
theorem Initial.away_fixed [CharZero F] (h : M.Initial S B j π) (hσ : D'.FullMatch S σ π)
    (hd : M.AwayTypes S D σ a) : ProductAway.HasVector a V := by
  apply D.assemble j
  intro i
  by_cases hv : i.val ∈ S
  · have hi : M.iwahori i.val (D'.localChange σ i.val) := by
      rw [hσ.2.2]
      exact h.old i.val hv i.prop
    intro D₁ b
    obtain ⟨C⟩ := hd.2 i hv hi D₁ b
    obtain ⟨x,hx,hg⟩ := C.fixed
    exact (Submodule.ne_bot_iff _).mpr ⟨x,hg,hx⟩
  exact hd.1 i hv (hσ.2.1 _ hv)


end SplitComponents

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.DefiniteSites
section





/-! # Spherical data and local types of an individual definite constituent -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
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

namespace SplitComponents
variable {M : SplitComponents ι D'} {π : D'.linear} {σ : D'.G}
    {η₀ : C₀.UnitsAtAll →* F} {H : Type u} [Group H] [MulAction H A₁] {V' : Subgroup H}
    [TopologicalSpace C₀.GroupAt] [IsTopologicalGroup C₀.GroupAt]

open CompactPoints Jacquet Jacquet.UnitaryForm
variable {Z₀ : Submodule F (A₁ → F)} {a : T₀.AutomorphicPart Z₀}
    {D : ProductAway V (offPrime K p)}

def SplitSites (M : SplitComponents ι D') (σ : D'.G) (U₀ : Subgroup T₀.H)
    (c₀ : T₀.Part C₀.GroupAt) (j : ℂ ≃+* F) (R₀ : Representatives A₁ (FixedPlace N))
    (a : T₀.AutomorphicPart Z₀) :=
  ∀ z : FixedPlace N,
    ∃ s : SphericalSite T₀ ι (Primes.norm z.z.v) (R₀.good z),
      s.standard U₀ ∧ c₀.Apart s.factor ∧ Continuous s.factor.factorMap.applied ∧
        s.realizes a (ComplexRoots.root j.toRingHom z.z.v)
          (M.parameters j z.z (D'.localChange σ z.z.v))

omit [NumberField K'] [TopologicalSpace F] [IsTopologicalRing F]
    [TopologicalSpace C₀.GroupAt] [IsTopologicalGroup C₀.GroupAt] [DecidableEq N.J] in
theorem SplitSites.models [CharZero F] (hs : M.SplitSites σ U₀ c₀ j R₀ a)
    (hl : T₀.At P₁ U₀) (hb : Box c₀ U₀ (allFactors W₀.K) V)
    (hv : ProductAway.HasVector a V) : M.SphericalAt σ Z₀ j R₀ P₁ := by
  intro z
  obtain ⟨_,hu,he,hc,ht⟩ := hs z
  exact ht.from_outside j hu hb he hc hl hv

def LocalComponents (M : SplitComponents ι D') (S : Set (Place K)) (p : ℕ)
    (c₀ : T₀.Part C₀.GroupAt) (U₀ V : Subgroup T₀.H) (j : ℂ ≃+* F)
    (R₀ : Representatives A₁ (FixedPlace N)) :=
  Continuous c₀.factorMap.applied ∧ ∃ D : ProductAway V (offPrime K p),
    ∀ σ, D'.trivialInfinity σ → (∀ v ∉ S, D'.spherical σ v) →
    (∀ v, Primes.below v = p → M.steinberg v (D'.localChange σ v)) →
    ∃ Y : Submodule F (A₁ → F), ∃ a : T₀.AutomorphicPart Y,
      SpecialType c₀ a ∧ M.AwayTypes S D σ a ∧ M.SplitSites σ U₀ c₀ j R₀ a


end SplitComponents

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.LocalDescent
section



/-! # Descent from local components without a global tensor decomposition -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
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

namespace SplitComponents
variable {M : SplitComponents ι D'} {π : D'.linear} {σ : D'.G}
    {η₀ : C₀.UnitsAtAll →* F} {H : Type u} [Group H] [MulAction H A₁] {V' : Subgroup H}
    [TopologicalSpace C₀.GroupAt] [IsTopologicalGroup C₀.GroupAt]

open CompactPoints Jacquet Jacquet.UnitaryForm
variable {Z₀ : Submodule F (A₁ → F)} {a : T₀.AutomorphicPart Z₀}
    {D : ProductAway V (offPrime K p)}

omit [NumberField K'] [TopologicalSpace F] [IsTopologicalRing F] [DecidableEq N.J] in
theorem Initial.local_descent [CharZero F] (h : M.Initial S B j π)
    (ha : Admissible J S u.ℓ) (a₁ : D'.Inputs u) (he : Compatible θ B s₀)
    (hl : T₀.At P₁ U₀) (hb : Box c₀ U₀ (allFactors W₀.K) V) (hi : Continuous c₀.incl)
    (hf : M.LocalComponents S p c₀ U₀ V j R₀) :
    HasDescent c₀ W₀ R₀ P₁ U₀ (factorAt N θ) s₀ F := by
  letI := T₀.act
  obtain ⟨σ,hσ⟩ := a₁.descent ha h.cusp h.weight h.away
  have hp (v) (hv : Primes.below v = p) : M.steinberg v (D'.localChange σ v) := by
    rw [hσ.2.2]
    exact h.special v hv
  obtain ⟨hc,D,hh⟩ := hf
  obtain ⟨Y,a,hs,hd,hu⟩ := hh σ hσ.1 hσ.2.1 hp
  have hv := h.away_fixed hσ hd
  have hm := hu.models hl hb hv
  obtain ⟨C,hC⟩ := hs.copy j hc hb (hb.open_factor hi hl.opn) hv P₁
  exact ⟨inferInstance,inferInstance,V,hb,C,h.at_level hσ he hm hC⟩


end SplitComponents

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.SphericalComplement
section




/-! # Sphericity outside the support of the level -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

open CompactPoints
namespace Uniform
variable {P} (D : P.Uniform) {F : Type u} [Field F] {M : Submodule F (D.points → F)}
    {a : D.model.AutomorphicPart M} {U : Subgroup D.model.H} {S : Set I}

def LevelAway (S : Set I) (U : Subgroup D.model.H) :=
  ∀ i ∉ S, ∀ x ∈ P.K i, P.insertOne i x ∈ U

def SphericalAway (S : Set I) (a : D.model.AutomorphicPart M) :=
  ∀ i ∉ S, FixSpace (F:=F) (V:=↥M) ((a.atPlace (P.single i).inl).comp (P.K i).subtype) ≠ ⊥

theorem base_away (S : Set I) : D.LevelAway S P.base :=
  fun i _ ↦ (P.single_base i).enter

variable {D}

theorem LevelAway.spherical (h : D.LevelAway S U)
    (ha : FixSpace (F:=F) (V:=↥M) (a.whole.comp U.subtype) ≠ ⊥) :
    D.SphericalAway S a := by
  obtain ⟨x,hx,h₀⟩ := (Submodule.ne_bot_iff _).mp ha
  intro i hi
  exact (Submodule.ne_bot_iff _).mpr ⟨x,fun g ↦ hx ⟨_,h i hi _ g.prop⟩,h₀⟩

theorem LevelAway.refine {G : Type u} [Group G] [MulAction G D.points]
    (h : D.LevelAway S U) (e : D.model.Part G) (K : Subgroup G)
    (he : ∀ i ∉ S, avoids e i) : D.LevelAway S (e.refineAt U K) := by
  intro i hi g hg
  refine ⟨h i hi g hg,?_⟩
  change e.proj (P.insertOne i g) ∈ K
  rw [he i hi]
  exact K.one_mem

end Uniform

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.SpaceTransfers
section



/-! # Local data on automorphic representations before the auxiliary level -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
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

def SpaceTransfers (T₀ : CompactPoints A₁) (C₀ : Grid.{u}) [MulAction C₀.GroupAt A₁]
    (R₀ : Representatives A₁ (FixedPlace N)) (P₁ : Adeles.Level A₁ X₁)
    (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ) (j : ℂ ≃+* F) (hs : ContainsP S p)
    (s₀ : GK K →* Point e ψ)
    (B₀ : Primes.Ground L p ρ) (S₀ : X.Directions) (τ₀ : X.WeightIndex → D₀.Dˣ)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (η : Ω₀ →* D₀.Dˣ) (u₀ : ℕ) : Prop :=
  ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, ∀ hd : AtDepth N m a u₀,
    let h : S ⊆ expand S (N.run.y m) := Set.subset_union_left
    SpaceTower T₀ C₀ p a b' X.WeightIndex Ω₀ (inertiaMarks N m)
      (markedWeights (factorAt N θ) hd) u₀ hd (R₀.reindex (toFixed N h)) P₁
      (coset_labels h (factorAt N θ) s₀) GoodIndex.g
      (TransferBefore A₁ b' B₀ κ θ j S₀ τ₀ D₁ η (expand_p hs h) (R₀.reindex (toFixed N h)))
      (markSites N m)

omit [IsTopologicalRing F] in
theorem SpaceTransfers.spectral {hs : ContainsP S p}
    (h : SpaceTransfers T₀ C₀ R₀ P₁ κ θ j hs s₀ B₀ S₀ τ₀ D₁ η u₀) :
    TransferTowers T₀ C₀ R₀ P₁ κ θ j hs s₀ B₀ S₀ τ₀ D₁ η u₀ :=
  fun a b ha hb m hd ↦ (h a b ha hb m hd).spectral

end BUFM.Primes.Marking.Ambient.Projection

end
end
