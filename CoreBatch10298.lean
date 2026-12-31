import CoreBatch10280
import CoreBatch00314
import CoreBatch10277
import CoreBatch00297
import CoreBatch10287
import CoreBatch00250
import CoreBatch00751
import CoreBatch10178
import CoreBatch00298
import CoreBatch00278
import CoreBatch00290
import CoreBatch00283


-- Positive.MatrixTowers
section







/-! # Control at all Taylor–Wiles and diagonal levels from the matrix conditions -/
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

def inertiaMarks (N : Marking L p ρ C hS A) (m : ℕ) : Panel.MarkedSet p N.J where
  K := K
  z := N.run.y m
  b k := N.G.O.pair (N.run.y m k)
  tame k := N.G.tame _ ((N.run.good m).away k)

def MatrixTowers (T₀ : CompactPoints A₁) (C₀ : Grid.{u}) [MulAction C₀.GroupAt A₁] (R₀ : Representatives A₁ (FixedPlace N)) (P₁ : Adeles.Level A₁ X₁)
    (u : FixedPlace N → Oˣ) (s : GK K →* Point e χ) (E : Type u)
    [Field E] [TopologicalSpace E] [Algebra O E] [IsTopologicalRing E]
    (B₁ : Primes.Ground L p ρ) (S₀ : X.Directions) (θ : X.WeightIndex → Oˣ)
    (D₁ : ∀ k, UnitScalars S₀ θ k) (η : Ω₀ →* Oˣ) (u₀ : ℕ) : Prop :=
  ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, ∀ hd : AtDepth N m a u₀,
    let h : S ⊆ expand S (N.run.y m) := Set.subset_union_left
    SpectralTower T₀ C₀ p a b' X.WeightIndex Ω₀ (inertiaMarks N m) (markedWeights u hd) u₀ hd
      (R₀.reindex (toFixed N h)) P₁
      (coset_labels h u s) GoodIndex.g
      (DiscreteBefore (F := E) A₁ b' B₁ χ S₀ θ D₁ η (expand S (N.run.y m)) (coset_labels h u s)
        (R₀.reindex (toFixed N h)))
      (markSites N m)

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [Fintype X₁] [DecidableEq X₁]
    [CharZero O] [CharP (ResidueField O) p]
    [IsLocalRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O] in
theorem MatrixTowers.columns {T₀ : CompactPoints A₁} (hΩ : IsPGroup p Ω₀)
    (hf : Function.Injective (algebraMap O E))
    {C₀ : Grid.{u}} [MulAction C₀.GroupAt A₁] [Fintype C₀.V]
    {u₀ : ℕ} {D₁ : ∀ k, UnitScalars S₀ θ k}
    (hp : Lists (allFactors C₀.N) C₀.s R₀.positive) (hs : R₀.Separate C₀.GroupAt)
    (h : MatrixTowers T₀ C₀ R₀ P₁ u s E B₁ S₀ θ D₁ η u₀) :
    ColumnTowers R₀ P₁ u s E B₁ S₀ θ D₁ η u₀ := by
  intro a b ha hb m hd h₀
  have hv : (expand S (N.run.y m)).Finite := hS.union (Set.finite_range _)
  exact ((h a b ha hb m hd).grid (R₀ := R₀.reindex (toFixed N h₀))
    (P₁ := ColumnRow (F := E) (b' := b) B₁ χ S₀ θ D₁ η (expand S (N.run.y m)))
    (DiscreteBefore.supplies hv C.cheb (fun _ ↦ rfl)) DiscreteBefore.action
    BeforeOrdinary.reads hf hp).quotient hΩ hp (fun i ↦ hs (toFixed N h₀ i))

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.TransferTowers
section



/-! # One comparison and one global Galois character throughout the auxiliary levels -/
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

def factorAt (N : Marking L p ρ C hS A) (θ : GK K →* D₀.Dˣ) :
    FixedPlace N → D₀.Dˣ := fun z ↦ θ z.z.φ⁻¹

omit [Fact p.Prime] [NumberField K] in
theorem expand_p (h : ContainsP S p) (ht : S ⊆ V₀) : ContainsP V₀ p :=
  fun v hv ↦ ht (h v hv)

def TransferTowers (T₀ : CompactPoints A₁) (C₀ : Grid.{u}) [MulAction C₀.GroupAt A₁]
    (R₀ : Representatives A₁ (FixedPlace N)) (P₁ : Adeles.Level A₁ X₁)
    (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ) (j : ℂ ≃+* F) (hs : ContainsP S p)
    (s₀ : GK K →* Point e ψ)
    (B₀ : Primes.Ground L p ρ) (S₀ : X.Directions) (τ₀ : X.WeightIndex → D₀.Dˣ)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (η : Ω₀ →* D₀.Dˣ) (u₀ : ℕ) : Prop :=
  ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, ∀ hd : AtDepth N m a u₀,
    let h : S ⊆ expand S (N.run.y m) := Set.subset_union_left
    SpectralTower T₀ C₀ p a b' X.WeightIndex Ω₀ (inertiaMarks N m)
      (markedWeights (factorAt N θ) hd) u₀ hd (R₀.reindex (toFixed N h)) P₁
      (coset_labels h (factorAt N θ) s₀) GoodIndex.g
      (TransferBefore A₁ b' B₀ κ θ j S₀ τ₀ D₁ η (expand_p hs h) (R₀.reindex (toFixed N h)))
      (markSites N m)

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.TowersFromTransfer
section


/-! # Deduction of the matrix tower for the entire family of auxiliary sets -/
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

variable [TopologicalSpace D₀.D] [CompactSpace D₀.D] [T2Space D₀.D] [IsTopologicalRing D₀.D]
    {hs : ContainsP S p}

theorem TransferTowers.matrices (hi : Continuous (algebraMap D₀.D F))
    (h : Tate.Normalization κ ρ ψ θ)
    (ht : TransferTowers T₀ C₀ R₀ P₁ κ θ j hs s₀ B₀ S₀ τ₀ D₁ η u₀) :
    MatrixTowers T₀ C₀ R₀ P₁ (factorAt N θ) s₀ F B₀ S₀ τ₀ D₁ η u₀ := by
  intro a b ha hb m hd h₀
  exact (ht a b ha hb m hd).change
    (TransferBefore.implies hi h (fun _ ↦ rfl) (expand_p hs h₀))

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.DiscreteDecomposition
section



/-! # Recovering the characteristic-zero source at the initial level -/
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

variable [TopologicalSpace D₀.D] [CompactSpace D₀.D] [T2Space D₀.D] [IsTopologicalRing D₀.D]
    {hs : ContainsP S p}

/-- The invariant subspaces of the automorphic decomposition. Zero intersections
impose no condition. No finiteness or choice of basis is built into this input. -/
def DiscreteDecomposition (L : Catalogue S T)
    {N : Marking L p ρ C hS A} (R₀ : Representatives A₁ (FixedPlace N))
    (P₁ : Adeles.Level A₁ X₁) (κ : ℤ_[p] →+* D₀.D) (hs : ContainsP S p) (j : ℂ ≃+* F) : Prop :=
  ∃ (I : Type u) (V : I → Submodule F (X₁ → F)), iSupIndep V ∧ iSup V = ⊤ ∧
    ∀ i, V i ≠ ⊥ → ∃ W : Transfer L ρ κ hs j,
      ∀ z : FixedPlace N, W.LocalModel z.z P₁ (R₀.good z) (V i)

omit [IsTopologicalRing F] [DecidableEq N.J] in
theorem DiscreteDecomposition.source [Finite X₁]
    (hi : Continuous (algebraMap D₀.D F)) (h : Tate.Normalization κ ρ ψ θ)
    (hd : DiscreteDecomposition L R₀ P₁ κ hs j) :
    ∃ (I : Type u) (_ : Fintype I) (_ : DecidableEq I) (T' : I → Type u)
      (D : FiniteSpectrum X₁ I T' F) (r : I → cmGroup ρ →* Matrix ι ι F),
      ∀ i, ∃ A₀ : DiscreteSource L ψ S (r i),
        ∀ z : FixedPlace N, A₀.Split z.z z.element
          (algebraMap D₀.D F (factorAt N θ z).val) P₁ (R₀.good z) (Set.range (D.inc i)) := by
  obtain ⟨I,V,hV,hS,hT⟩ := hd
  obtain ⟨J,f,d,k,_,hk,hk'⟩ := Decomposition.finite_sum hV hS
  choose W hW using fun i ↦ hT (k i) (hk i)
  refine ⟨J,f,d,_,Decomposition.spectrum hk',fun i ↦ (W i).rep θ,
    fun i ↦ ⟨(W i).source hi h,fun z ↦ ?_⟩⟩
  rw [Decomposition.image]
  exact (W i).split hi h (z := z.z) rfl (hW i z)

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.SplitComponents
section






/-! # The initial local components before descent and before the Galois twist -/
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

structure SplitComponents (ι : Type u) {n : ℕ} (D : Definite J n) where
  steinberg : ∀ v, D.component v → Prop
  iwahori : ∀ v, D.component v → Prop
  roots : ∀ z : Frobenius K, D.component z.v → ι → ℂ

abbrev offPrime (K : Type u) [Field K] (p : ℕ) := {v : Place K // Primes.below v ≠ p}

namespace SplitComponents
variable (M : SplitComponents ι D')

def parameters (j : ℂ ≃+* F) (z : Frobenius K) (x : D'.component z.v) : ι → F :=
  fun k ↦ j (M.roots z x k)

/-- On the linear group, with no action on the level or on ordinary forms. -/
structure Initial (S : Set (Place K)) (B : cmGroup ρ → Matrix ι ι D₀.D) (j : ℂ ≃+* F)
    (π : D'.linear) : Prop where
  cusp : D'.RACSDC π
  weight : D'.weightAt π = D'.unit
  away : D'.GoodAway S π
  special : ∀ v, Primes.below v = p → M.steinberg v (D'.atPlace π v)
  old : ∀ v ∈ S, Primes.below v ≠ p → M.iwahori v (D'.atPlace π v)
  compatible : ∀ z : Frobenius K, z.v ∉ S → ∀ g : cmGroup ρ, z.φ⁻¹ = g.val →
    ((algebraMap D₀.D F).mapMatrix (B g)).charpoly =
      ((ComplexRoots.root j.toRingHom z.v).val ^ (Fintype.card ι - 1) •
        diagonal (M.parameters j z (D'.atPlace π z.v))).charpoly

end SplitComponents

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.UnitaryTensor
section


/-! # Fixed vectors in the restricted tensor product away from p -/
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

structure LocalVectors (M : SplitComponents ι D') (S : Set (Place K)) (σ : D'.G)
    {H : Type u} [Group H] {B : Type u} [AddCommGroup B] [Module F B]
    (p : ℕ) (r : H →* Module.End F B) where
  factors : RestrictedTensor (offPrime K p) r
  unramified : ∀ v, v.val ∉ S → D'.spherical σ v.val → factors.Fixed v (factors.ref v)
  atOld : ∀ v, v.val ∈ S → M.iwahori v.val (D'.localChange σ v.val) →
    ∃ x, factors.Fixed v x

omit [Fact p.Prime] [NumberField K'] [TopologicalSpace F] [IsTopologicalRing F]
    [TopologicalSpace C₀.GroupAt] [IsTopologicalGroup C₀.GroupAt] in
theorem Initial.fixed (h : M.Initial S B j π) (hS : S.Finite) (hσ : D'.FullMatch S σ π)
    {B' : Type u} [AddCommGroup B'] [Module F B'] {r : H →* Module.End F B'}
    (V : M.LocalVectors S σ p r) : ∃ x : B', x ≠ 0 ∧ ∀ g, r g x = x := by
  let R : Set (offPrime K p) := Subtype.val ⁻¹' S
  have hR : R.Finite := hS.preimage Subtype.val_injective.injOn
  refine V.factors.fixed hR (fun i hi ↦ V.unramified i hi (hσ.2.1 i hi)) ?_
  intro i hi
  apply V.atOld i hi
  rw [hσ.2.2]
  exact h.old i hi i.prop

end SplitComponents

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.TensorFactors
section



/-! # The local factors needed for an away-level vector at descent -/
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

structure AwayFactors (M : SplitComponents ι D') (S : Set (Place K)) (σ : D'.G)
    {H : Type u} [Group H] {B : Type u} [AddCommGroup B] [Module F B]
    (p : ℕ) (r : H →* Module.End F B) where
  factors : RestrictedTensor (offPrime K p) r
  unramified : ∀ v, v.val ∉ S → D'.spherical σ v.val → factors.Fixed v (factors.ref v)
  principal : ∀ v, v.val ∈ S → M.iwahori v.val (D'.localChange σ v.val) →
    Nonempty (Panel.UnramifiedPrincipalFactor (Fintype.card ι) (factors.rAt v))

def AwayFactors.vectors [CharZero F] {W : Type u} [AddCommGroup W] [Module F W]
    {r : H →* Module.End F W} (T : M.AwayFactors S σ p r) : M.LocalVectors S σ p r where
  factors := T.factors
  unramified := T.unramified
  atOld v hv hw := (T.principal v hv hw).some.fixed

structure Occurrence (M : SplitComponents ι D') (S : Set (Place K)) (p : ℕ)
    (σ : D'.G) (W₀ : C₀.Shape) (V' : Subgroup H)
    (Y : Submodule F (A₁ → F)) where
  η : C₀.UnitsAtAll →* F
  clean : Grid.UnramifiedTwist η
  opn : IsOpen (allFactors W₀.K : Set C₀.GroupAt)
  tensor : Grid.TensorRealization η V' Y
  away : M.AwayFactors S σ p tensor.away

omit [NumberField K'] [TopologicalSpace F] [IsTopologicalRing F] [Fact p.Prime]
    in
theorem Initial.copy [CharZero F] (h : M.Initial S B j π) (hS : S.Finite)
    (hσ : D'.FullMatch S σ π) {Y : Submodule F (A₁ → F)}
    (E : M.Occurrence S p σ W₀ V' Y) (P₁ : Adeles.Level A₁ X₁) :
    ∃ C : Grid.Copy F W₀ A₁ V', C.space P₁ ⊆ Grid.levelSpace P₁ Y := by
  obtain ⟨v,hv,he⟩ := h.fixed hS hσ E.away.vectors
  exact ⟨_,E.tensor.subset (E.clean.trivial W₀) E.opn hv he P₁⟩

end SplitComponents

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.MatchAtLevel
section



/-! # Local comparison for the original spherical Hecke operators -/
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

variable {Y₁ : Submodule F (A₁ → F)}

def Compatible (θ : GK K →* D₀.Dˣ) (B : cmGroup ρ → Matrix ι ι D₀.D)
    (s₀ : GK K →* Point e ψ) : Prop :=
  ∀ g : cmGroup ρ, (θ g.val).inv • (s₀ g.val).mat.val = B g

def SphericalAt (M : SplitComponents ι D') (σ : D'.G) (Y₁ : Submodule F (A₁ → F))
    (j : ℂ ≃+* F) (R₀ : Representatives A₁ (FixedPlace N)) (P₁ : Adeles.Level A₁ X₁) :=
  ∀ z : FixedPlace N,
    Nonempty (SphericalModel P₁ (R₀.good z) (Grid.levelSpace P₁ Y₁)
      (ComplexRoots.root j.toRingHom z.z.v) (M.parameters j z.z (D'.localChange σ z.z.v))
      (Primes.norm z.z.v))

omit [NumberField K'] [TopologicalSpace F] [IsTopologicalRing F]
    [TopologicalSpace C₀.GroupAt] [IsTopologicalGroup C₀.GroupAt] [DecidableEq N.J] in
theorem Initial.at_level (h : M.Initial S B j π) (hσ : D'.FullMatch S σ π)
    (he : Compatible θ B s₀)
    (hu : M.SphericalAt σ Y₁ j R₀ P₁)
    {T' : Set (X₁ → F)} (hi : T' ⊆ Grid.levelSpace P₁ Y₁) (z : FixedPlace N) :
    Nonempty (Match P₁ (R₀.good z) T' (Primes.norm z.z.v)
      ((algebraMap D₀.D F).mapMatrix (s₀ z.z.φ⁻¹).mat.val)
      (Units.map (algebraMap D₀.D F).toMonoidHom (factorAt N θ z))) := by
  have hv := h.compatible z.z z.hv z.element rfl
  rw [← he z.element,← hσ.2.2] at hv
  refine ⟨_,ComplexRoots.square j.toRingHom z.z.v,_,?_,(hu z).some.restrict hi⟩
  refine Eq.trans ?_ hv
  apply congrArg Matrix.charpoly
  ext i j
  exact (map_mul (algebraMap D₀.D F) (θ z.element.val).inv
    ((s₀ z.element.val).mat.val i j)).symm

end SplitComponents

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.InitialDescent
section


/-! # Deriving the initial descent from the two global comparisons and tensor realizations -/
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

/-- Tensor factorizations for representations of the definite group.
No representation of the linear group or attached Galois matrix enters. -/
def Factorization (M : SplitComponents ι D') (S : Set (Place K)) (p : ℕ)
    (W₀ : C₀.Shape) (V' : Subgroup H) (j : ℂ ≃+* F)
    (R₀ : Representatives A₁ (FixedPlace N)) (P₁ : Adeles.Level A₁ X₁) : Prop :=
  ∀ σ, D'.trivialInfinity σ → (∀ v ∉ S, D'.spherical σ v) →
    (∀ v, Primes.below v = p → M.steinberg v (D'.localChange σ v)) →
    ∃ Y : Submodule F (A₁ → F), Nonempty (M.Occurrence S p σ W₀ V' Y) ∧
      M.SphericalAt σ Y j R₀ P₁

omit [NumberField K'] [TopologicalSpace F] [IsTopologicalRing F] [DecidableEq N.J] in
theorem Initial.descent [CharZero F] (h : M.Initial S B j π)
    (ha : Admissible J S u.ℓ) (a : D'.Inputs u) (he : Compatible θ B s₀)
    (hb : CompactPoints.Box c₀ U₀ (allFactors W₀.K) V)
    (hf : letI := T₀.act
          M.Factorization S p W₀ V j R₀ P₁) :
    HasDescent c₀ W₀ R₀ P₁ U₀ (factorAt N θ) s₀ F := by
  letI := T₀.act
  obtain ⟨σ,hσ⟩ := a.descent ha h.cusp h.weight h.away
  have hp (v) (hv : Primes.below v = p) : M.steinberg v (D'.localChange σ v) := by
    rw [hσ.2.2]
    exact h.special v hv
  obtain ⟨Y,⟨E⟩,hs⟩ := hf σ hσ.1 hσ.2.1 hp
  obtain ⟨C,hC⟩ := h.copy ha.finite hσ E P₁
  exact ⟨inferInstance,inferInstance,V,hb,C,h.at_level hσ he hs hC⟩

end SplitComponents

end BUFM.Primes.Marking.Ambient.Projection

end
end
