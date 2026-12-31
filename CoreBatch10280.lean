import CoreBatch10254
import CoreBatch10275
import CoreBatch00284
import BUFM.InertiaFiniteAway
import CoreBatch00227
import CoreBatch10257
import CoreBatch00751
import CoreBatch00297
import CoreBatch00704
import BUFM.FullSpace
import CoreBatch00293
import CoreBatch10276


-- Positive.ColumnTowers
section




/-! # Finite quotient spectra suffice at every arithmetic and weight level -/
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

def ColumnTowers (R₀ : Representatives A₁ (FixedPlace N)) (P₁ : Adeles.Level A₁ X₁)
    (u : FixedPlace N → Oˣ) (s : GK K →* Point e χ) (E : Type u)
    [Field E] [TopologicalSpace E] [Algebra O E] [IsTopologicalRing E]
    (B₁ : Primes.Ground L p ρ) (S₀ : X.Directions) (θ : X.WeightIndex → Oˣ)
    (D₁ : ∀ k, UnitScalars S₀ θ k) (η : Ω₀ →* Oˣ) (u₀ : ℕ) : Prop :=
  ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, AtDepth N m a u₀ →
    let h : S ⊆ expand S (N.run.y m) := Set.subset_union_left
    QuotientTower p a b' X.WeightIndex Ω₀ (R₀.reindex (toFixed N h)) P₁
      (coset_labels h u s) GoodIndex.g
      (ColumnRow (F := E) (b' := b') B₁ χ S₀ θ D₁ η (expand S (N.run.y m)))
      (markSites N m)

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [Fintype X₁] [DecidableEq X₁]
    [Nonempty ι] [CharZero O] [CharP (ResidueField O) p] [T2Space E] in
theorem ColumnTowers.jacquet [IsAlgClosed E] {u₀ : ℕ} {D₁ : ∀ k, UnitScalars S₀ θ k}
    (hc : ∀ k, UnitScalars.Compared X k)
    (hg : R₀.Disjoint) (h : ColumnTowers R₀ P₁ u s E B₁ S₀ θ D₁ η u₀) :
    JacquetTowers R₀ P₁ u s E B₁ S₀ θ D₁ η u₀ := by
  intro a b ha hb m hd h₀ H hH
  have hR : (R₀.reindex (toFixed N h₀)).Disjoint := fun i ↦ hg (toFixed N h₀ i)
  exact (h a b ha hb m hd).tower hR hH (fun _ _ _ Z hi ↦ Z.jacquet hc hi)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.MarkedWeights
section




/-! # The arithmetic twist and the norms at the chosen primes -/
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


/-- The same split place indexed in the spherical system, before it is
included among the auxiliary places. -/
def markedFixed (N : Marking L p ρ C hS A) (m : ℕ) (k : N.J) : FixedPlace N := by
  refine ⟨N.run.y m k, (N.run.good m).outside k, ?_⟩
  change d.δ (N.V.ζ (N.V.q _)) = 1
  have he : N.V.ζ (N.V.q (N.M.π (N.run.y m k).φ)) = 1 := (N.run.good m).tag k
  rw [map_inv, map_inv, map_inv, he, inv_one, map_one]

/-- The spherical normalization uses geometric Frobenius. The translation
at a marked prime uses its inverse. -/
def markedWeights (u : FixedPlace N → Oˣ) {u₀ : ℕ} (h : AtDepth N m a u₀) :
    Iwahori.Alcove.Parameters N.J O p a where
  q k := norm (N.run.y m k).v
  pos k := lt_trans Nat.zero_lt_one (Reduction.norm_gt_one _ ((N.run.good m).away k))
  deep k := (pow_dvd_pow p (Nat.le_add_right (3*a) u₀)).trans (h k)
  twist k := (u (markedFixed N m k))⁻¹

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.JacquetLevels
section



/-! # Jacquet comparisons at all levels -/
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

inductive JacquetLevels (N : Marking L p ρ C hS A) [DecidableEq N.J]
    (B₁ : Primes.Ground L p ρ) (s : GK K →* Point e χ) (S₀ : X.Directions)
    (θ : X.WeightIndex → Oˣ) (D₁ : ∀ k, UnitScalars S₀ θ k) : Prop
  | spaces [Nonempty ι] [TopologicalSpace O] [CompactSpace O] [T2Space O] [IsTopologicalRing O]
    {A₁ X₁ E Ω₀ : Type u} [Fintype X₁] [DecidableEq X₁]
    [Field E] [CharZero E] [Algebra O E] [IsAlgClosed E] [Algebra.IsAlgebraic O E]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] [CommGroup Ω₀] [Fintype Ω₀]
    (R₀ : Representatives A₁ (FixedPlace N)) (P₁ : Adeles.Level A₁ X₁)
    (u : FixedPlace N → Oˣ) (η : Ω₀ →* Oˣ)
    {I₁ : Type u} {T₁ : I₁ → Type u}
    (V₁ : ∀ i, (X₁ → O) →ₗ[O] (T₁ i → E)) (α : FixedPlace N → I₁ → ℕ → E)
    (r : I₁ → cmGroup ρ →* Matrix ι ι E)
    (hf : Function.Injective (algebraMap O E)) (hu : Continuous (algebraMap O E))
    (hΩ : ∀ x : Ω₀, ∃ n : ℕ, x^(p^n) = 1)
    (h : InitialEigen R₀ P₁ u s E) (he : Effective R₀ P₁) (hg : R₀.Disjoint)
    (hd : ∀ x, (∀ i, V₁ i x = 0) → x = 0)
    (ht : ∀ z i j x, V₁ i ((R₀.good z j).op P₁ x) = α z i j • V₁ i x)
    (ha : ∀ i, Nonempty (RealizedPacket L χ S (r i)))
    (hs : ∀ z i, Parameter (Primes.norm z.z.v) (r i z.element)
      (α z i) (algebraMap O E (u z).val))
    {u₀ : ℕ} (hT : ColumnTowers R₀ P₁ u s E B₁ S₀ θ D₁ η u₀)

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [Nonempty ι]
    [CharZero O] [CharP (ResidueField O) p] in
theorem JacquetLevels.spectral {D₁ : ∀ k, UnitScalars S₀ θ k} (hc : ∀ k, UnitScalars.Compared X k)
    (h : JacquetLevels N B₁ s S₀ θ D₁) :
    SpectralLevels N B₁ s S₀ θ := by
  cases h with
  | spaces R₀ P₁ u η V₁ α r hf hu hΩ h he hg hd ht ha hs hT =>
    exact .spaces R₀ P₁ u η V₁ α r hf hu hΩ h he hg hd ht ha hs (hT.jacquet hc hg).packets

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.ThreeIndices
section







/-! # Primary, old and auxiliary places inside the finite adeles -/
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

def above (X : FullSpace L p b₀ ι O) : X.t ↪ Place K :=
  ⟨fun v ↦ (L.primes v).val,fun _ _ h ↦ Subtype.ext (L.primes.injective (Subtype.ext h))⟩

def old (X : FullSpace L p b₀ ι O) : X.s ↪ Place K :=
  ⟨fun v ↦ (L.primes v).val,fun _ _ h ↦ Subtype.ext (L.primes.injective (Subtype.ext h))⟩

def marked (N : Marking L p ρ C hS A₀) (m : ℕ) : N.J ↪ Place K :=
  ⟨fun i ↦ (N.run.y m i).v,fun _ _ h ↦ (N.run.good m).distinct (congrArg Primes.below h)⟩

omit [NumberField K] [Fintype T] in
theorem apart (x : X.t) (y : X.s) : above X x ≠ old X y := by
  intro e
  have h : x.val = y.val := L.primes.injective (Subtype.ext e)
  exact Finset.disjoint_left.mp X.disjoint x.property (h.symm ▸ y.property)

theorem split (hp : PositiveField J ρ) (ha : Admissible J S ℓ) (hs : ContainsP S p)
    (z : FixedPlace N) : Completions.SplitAt J z.z.v := by
  refine Nonsplit.from_one C ha.degree _ ?_ (ha.clean _) ((hp _).mp z.cm)
  rw [Primes.below_ne]
  exact fun h ↦ z.hv (hs _ h)

theorem marker_split (hp : PositiveField J ρ) (ha : Admissible J S ℓ)
    (hs : ContainsP S p) (m : ℕ) (k : N.J) : Completions.SplitAt J (marked N m k) :=
  split hp ha hs (markedFixed N m k)

theorem marked_outside (m : ℕ) (k : N.J) : marked N m k ∉ S :=
  (N.run.good m).outside k

end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.JacquetMarkings
section



/-! # Jacquet data on the marked spectra -/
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

def WithJacquet (E : Arithmetic.{u}) (a : FieldLevel H)
    (θ : a.X.WeightIndex → a.O.Dˣ) (D₁ : ∀ k, UnitScalars a.S₀ θ k) : Prop :=
  ∃ (A : Set ℕ) (_ : DecidableEq a.X.WeightIndex), A.Finite ∧
    ∀ N : Marking U p ρ (E.primes K p) (finite U) A,
      ∃ _ : DecidableEq N.J, JacquetLevels N H a.t a.S₀ θ D₁


omit [Finite Z] [IsNoetherianRing D] [Fintype (Cells (parts (O := ω) P))] in
theorem WithJacquet.weights {E : Arithmetic.{u}} {θ : a.X.WeightIndex → a.O.Dˣ}
    {D₁ : ∀ k, UnitScalars a.S₀ θ k}
    (hc : ∀ k, UnitScalars.Compared a.X k) (h : a.WithJacquet E θ D₁) : a.AtWeights E θ := by
  obtain ⟨A,dc,ha,h⟩ := h
  refine ⟨A,dc,ha,?_⟩
  intro N
  obtain ⟨dn,hn⟩ := h N
  exact ⟨dn,hn.spectral hc⟩

end FieldLevel

end BUFM.PositiveBG

end
end


-- Positive.OrdinarySite
section




/-! # Ordinary comparison for a single local subrepresentation at a place above p -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}

variable {D₀ : UnitScalars S₀ θ k} {q : L.oldGroup k →* Matrix ι ι F}

omit [IsDomain O] [IsDiscreteValuationRing O] [IsLocalRing O] [Fintype Ω₀]
    [IsTopologicalRing F] [TopologicalSpace F]

open Control.Adeles Periods Jacquet
variable {z : Factors X.WeightIndex Ω₀ p b' →* F}
    {u : X.t × Fin (Fintype.card ι) → F}
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 270000

open Control.Rectangle
variable {A : Type u} {P₀ : Adeles.Level A Y}
    {U₀ : X.t × Fin (Fintype.card ι) → Translates A}
    [MulAction (Factors X.WeightIndex Ω₀ p b') Y] {y : Y → F}

local notation "σ₀" => BUFM.PositiveBG.AtCoefficient.incl (L.w k)
structure OrdinarySite {T₀ : CompactPoints A} (U : Subgroup T₀.H)
    {E : Submodule F (A → F)} (a : T₀.AutomorphicPart E)
    (D₀ : UnitScalars S₀ θ k) (q : L.oldGroup k →* Matrix ι ι F)
    (P₀ : Adeles.Level A Y) (U₀ : X.t × Fin (Fintype.card ι) → Translates A)
    (Ω₀ : Type u) [CommGroup Ω₀] (b' : ℕ) [MulAction (Factors X.WeightIndex Ω₀ p b') Y] where
  natural : L.oldGroup k →* Matrix ι ι F
  twisted : ∀ x, q x = D₀.shifted F x • natural x
  ν : Slope F (Primes.norm (L.primes k).val)
  integral : ν.AboveRing O
  sq : F
  scale : sq^2 = (Primes.norm (L.primes k).val : F)
  ne : sq ≠ 0
  I : Type u
  [finite : Fintype I]
  [ord : LinearOrder I]
  P : Panel.Place.{u}
  [top : TopologicalSpace (Matrix I I P.F)ˣ]
  [group : IsTopologicalGroup (Matrix I I P.F)ˣ]
  [units : TopologicalSpace P.Fˣ]
  d : P.Valuation
  D : Panel.Frame P I (Fintype.card ι)
  size : Fintype.card P.K = Primes.norm (L.primes k).val
  compact : IsCompact (D.N : Set (Matrix I I P.F)ˣ)
  m : Selector T₀.H (Matrix I I P.F)ˣ
  rectangular : m.Rectangular U
  continuous : Continuous m.inl
  δ : inertia (L.w k) →* P.Fˣ
  criterion : D.PrincipalCriterion d ne
  geometric : D.GeometricalLemma d ne
  comparison : ∀ M : Submodule F E, ∀ h : UnitaryForm.SimplePart (a.atPlace m.inl) M,
    ∀ ψ, D.PrincipalEmbedding (V:=↥M) d ne h.2.1.subaction ψ →
    SmoothPrincipal.FromWeil (D.supportOf sq δ ψ) natural σ₀ (D₀.cyclotomic F) ν
  unipotent : ∀ g : D.N, ∀ a, P₀.π (T₀.rightAt m.inl g.val a) = P₀.π a
  columns : ∀ i : Fin (Fintype.card ι), ColumnList P₀ (T₀.rightAt m.inl) D.N (D.t (i.val+1)) (U₀ (k,i))
  units_value : ∀ t, d.toDiscrete.order (δ t) = 0
  units_onto : ∀ x, d.toDiscrete.order x = 0 → ∃ t, δ t = x
  units_action : ∀ i t a, P₀.π (T₀.rightAt m.inl (axis D.e i (δ t)) a) =
    (D₀.localDiamond b' i t,(1 : Ω₀)) • P₀.π a


attribute [instance] OrdinarySite.finite OrdinarySite.ord

variable {T₀ : CompactPoints A} {U : Subgroup T₀.H} {E : Submodule F (A → F)}
    {a : T₀.AutomorphicPart E} [CharZero F] (j₀ : ℂ ≃+* F)

include j₀ in
theorem OrdinarySite.model (S : OrdinarySite U a D₀ q P₀ U₀ Ω₀ b') (hl : T₀.At P₀ U)
    (hn : E.comap (pull F P₀.π) ≠ ⊥) :
    ∃ c : OrdinaryPart D₀ q P₀ U₀ Ω₀ b', ∀ y ∈ E.comap (pull F P₀.π), c.Contains y := by
  obtain ⟨M,b,_⟩ := a.local_summand j₀ S.m hl S.rectangular hn
  obtain ⟨R₁,hR⟩ := a.separating S.m b P₀
  letI := S.top
  letI := S.group
  letI := S.units
  have hi := Panel.on_subspace (ι:=S.I) (L:=fun _ : PUnit.{u+1} ↦ S.P)
    (k:=PUnit.unit) (a:=a) (m:=S.m.inl) b S.continuous
  exact ⟨{ S with
    W := ↥M
    r := b.2.1.subaction
    irr := hi
    τ := T₀.rightAt S.m.inl
    localFactor := R₁
    comparison := S.comparison M b },hR⟩

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.TatePeriodLines
section


/-! # Tate's vanishing theorem in cyclotomic coordinates -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Hodge
variable {K : Type u} [Field K] [NumberField K]
    {E Ω ι : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E}
    {j : E →+* Ω} {r : GK K →* GL ι E} {a b : (K →ₐ[ℚ] Ω) → ι → ℤ}
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3300000

variable (D : CompletionData κ) (τ : AlgebraicClosure K →+* E)
namespace CompletionData

/-- The vanishing of invariants of nonzero Tate twists over a finite
    extension of the local base. The values on all p-power roots
    specify the cyclotomic character. -/
def NoPeriods (D : CompletionData κ) : Prop :=
  ∀ (S : Finset E) (n : ℤ) (x : D.C), x ≠ 0 →
    (∀ (α : D.C ≃+* D.C), Continuous α →
      (∀ z, α (D.i (κ z)) = D.i (κ z)) → (∀ z ∈ S, α (D.i z) = D.i z) →
      ∃ c : ℤ_[p]ˣ,
        (∀ (d : ℕ) (z : E), z^(p^d) = 1 → α (D.i z) = D.i z ^ (PadicInt.toZModPow d c.val).val) ∧
        α x = D.i (κ ((c^n).val)) * x) → n = 0

open scoped Classical
omit [CharZero E] [IsAlgClosed E] in
theorem local_vanishing (hD : D.NoPeriods) (S : Finset E) (n : ℤ) (x : D.C)
    (hx : x ≠ 0)
    (h : ∀ (α : D.C ≃+* D.C), Continuous α →
      (∀ z, α (D.i (κ z)) = D.i (κ z)) → (∀ z ∈ S, α (D.i z) = D.i z) →
      ∀ g : GK K, (∀ y, α (D.i (τ y)) = D.i (τ (actOn g y))) →
      α x = D.i (κ (((epsilon K p g)^n).val)) * x) : n = 0 := by
  apply hD (S ∪ generators τ) n x hx
  intro α ha hb hs
  obtain ⟨g,hg⟩ := D.restrict τ α (D.fixes_base τ α fun z hz ↦
    hs z (Finset.mem_union_right _ hz))
  exact ⟨epsilon K p g,D.cyclotomic τ α g hg,
    h α ha hb (fun z hz ↦ hs z (Finset.mem_union_left _ hz)) g hg⟩

end CompletionData

def TateVanishing : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
    {κ : ℤ_[p] →+* E} (D : CompletionData κ), D.NoPeriods

end SinglePlace.Hodge
end BUFM.PositiveBG

end
end


-- Positive.CompletionRingEquiv
section


/-! # Comparison of completed period fields as topological rings -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Hodge
variable {K : Type u} [Field K] [NumberField K]
    {E Ω ι : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E}
    {j : E →+* Ω} {r : GK K →* GL ι E} {a b : (K →ₐ[ℚ] Ω) → ι → ℤ}
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3300000

variable (D : CompletionData κ) (τ : AlgebraicClosure K →+* E)
namespace CompletionData

omit [CharZero E] [IsAlgClosed E] in
theorem ring_change (D' : CompletionData κ) :
    ∃ f : D.C ≃+* D'.C, Continuous f ∧ Continuous f.symm ∧ ∀ z, f (D.i z) = D'.i z := by
  obtain ⟨f,hf⟩ := D.uniform_change D'
  have ha : ∀ x y, f (x+y) = f x + f y := by
    refine D.dense.induction_on₂ (p := fun x y ↦ f (x + y) = f x + f y) ?_ ?_
    · exact isClosed_eq (f.continuous.comp (continuous_fst.add continuous_snd))
        ((f.continuous.comp continuous_fst).add (f.continuous.comp continuous_snd))
    intro x y
    rw [← map_add,hf,hf,hf,map_add]
  have hm : ∀ x y, f (x*y) = f x * f y := by
    refine D.dense.induction_on₂ (p := fun x y ↦ f (x * y) = f x * f y) ?_ ?_
    · exact isClosed_eq (f.continuous.comp (continuous_fst.mul continuous_snd))
        ((f.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd))
    intro x y
    rw [← map_mul,hf,hf,hf,map_mul]
  exact ⟨{f.toEquiv with map_add' := ha,map_mul' := hm}, f.continuous, f.symm.continuous, hf⟩

end CompletionData

end SinglePlace.Hodge
end BUFM.PositiveBG

end
end


-- Positive.TransferPeriodBasis
section


/-! # Transporting semilinear bases between completions -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Hodge
variable {K : Type u} [Field K] [NumberField K]
    {E Ω ι : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E}
    {j : E →+* Ω} {r : GK K →* GL ι E} {a b : (K →ₐ[ℚ] Ω) → ι → ℤ}
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3300000

variable (D : CompletionData κ) (τ : AlgebraicClosure K →+* E)
namespace CompletionData

omit [CharZero E] [IsAlgClosed E] [NumberField K] in
theorem transfer (D' : CompletionData κ) {a : ι → ℤ} (h : D.BasisAt r τ a) : D'.BasisAt r τ a := by
  obtain ⟨f,hf,hf',he⟩ := D.ring_change D'
  obtain ⟨S,X,hX⟩ := h
  refine ⟨S,GeneralLinearGroup.map f.toRingHom X,?_⟩
  intro α hα h₀ hs
  let β := (f.trans α).trans f.symm
  have hc : Continuous β := hf'.comp (hα.comp hf)
  have hβ (y : D.C) : f (β y) = α (f y) := f.apply_symm_apply _
  have hy (x y : E) : β (D.i x) = D.i y ↔ α (D'.i x) = D'.i y := by
    rw [← f.injective.eq_iff,hβ,he,he]
  obtain ⟨hai,hbi⟩ := hX β hc (fun x ↦ (hy _ _).mpr (h₀ x))
    (fun x hx ↦ (hy _ _).mpr (hs x hx))
  refine ⟨fun g i j ↦ (hy _ _).mp (hai g i j),?_⟩
  intro g hg
  have hm := congrArg f.toRingHom.mapMatrix (hbi g fun x ↦ (hy _ _).mpr (hg x))
  rw [map_mul,map_mul] at hm
  have h₁ (B : Matrix ι ι E) :
      f.toRingHom.mapMatrix (D.i.mapMatrix B) = D'.i.mapMatrix B := by
    ext i j
    exact he _
  have h₂ (B : Matrix ι ι D.C) :
      f.toRingHom.mapMatrix (β.toRingHom.mapMatrix B) =
        α.toRingHom.mapMatrix (f.toRingHom.mapMatrix B) := by
    ext i j
    exact hβ _
  rw [h₁,h₂] at hm
  convert hm using 2
  ext i j
  by_cases hij : i = j
  · subst j
    simp [RingHom.mapMatrix_apply,he]
  · simp [RingHom.mapMatrix_apply,hij]

end CompletionData

end SinglePlace.Hodge
end BUFM.PositiveBG

end
end


-- Positive.HodgeMatrixChange
section


/-! # A change of semilinear frames has a nonzero transversal -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Hodge
variable {K : Type u} [Field K] [NumberField K]
    {E Ω ι : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E}
    {j : E →+* Ω} {r : GK K →* GL ι E} {a b : (K →ₐ[ℚ] Ω) → ι → ℤ}
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3300000

theorem transversal {C : Type u} [Field C] (X : GL ι C) :
    ∃ σ : Equiv.Perm ι, ∀ i, X.val (σ i) i ≠ 0 := by
  have h : X.val.det ≠ 0 := (GeneralLinearGroup.det X).ne_zero
  rw [det_apply'] at h
  obtain ⟨σ,_,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨σ,fun i ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (Finset.mem_univ _)⟩

theorem between {C : Type u} [Field C] (X Y : GL ι C) (R : Matrix ι ι C)
    (α : C →+* C) (d e : ι → C)
    (hx : R * α.mapMatrix X.val = X.val * diagonal d)
    (hy : R * α.mapMatrix Y.val = Y.val * diagonal e) (i j : ι) :
    d i * α ((X⁻¹ * Y).val i j) = (X⁻¹ * Y).val i j * e j := by
  let P := (X⁻¹ * Y).val
  have he : X.val * P = Y.val := by
    change X.val * (X.inv * Y.val) = _
    rw [← Matrix.mul_assoc,X.val_inv,one_mul]
  have h : diagonal d * α.mapMatrix P = P * diagonal e := by
    apply X.isUnit.mul_right_inj.mp
    rw [← Matrix.mul_assoc,← hx,Matrix.mul_assoc,← map_mul,he,hy,← Matrix.mul_assoc,he]
  simpa only [diagonal_mul,mul_diagonal,RingHom.mapMatrix_apply,Matrix.map_apply] using
    congrArg (fun M : Matrix ι ι C ↦ M i j) h

end SinglePlace.Hodge
end BUFM.PositiveBG

end
end


-- Positive.UniqueLabelledWeights
section



/-! # Uniqueness with multiplicities for an individual embedding -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Hodge
variable {K : Type u} [Field K] [NumberField K]
    {E Ω ι : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E}
    {j : E →+* Ω} {r : GK K →* GL ι E} {a b : (K →ₐ[ℚ] Ω) → ι → ℤ}
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3300000

variable (D : CompletionData κ) (τ : AlgebraicClosure K →+* E)
namespace CompletionData

omit [NumberField K] [CharZero E] [IsAlgClosed E] in
theorem ratio (c : ℤ_[p]ˣ) (a b : ℤ) (x y : D.C)
    (h : D.i (κ ((c^(-a)).val)) * y = x * D.i (κ ((c^(-b)).val))) :
    y = D.i (κ ((c^(a-b)).val)) * x := by
  have hm (a b : ℤ) : D.i (κ ((c^a).val)) * D.i (κ ((c^b).val)) =
      D.i (κ ((c^(a+b)).val)) := by
    rw [zpow_add,Units.val_mul,map_mul,map_mul]
  have he := congrArg (D.i (κ ((c^a).val)) * ·) h
  dsimp only at he
  rw [← mul_assoc,hm,add_neg_cancel,zpow_zero,Units.val_one,map_one,map_one,one_mul,
    mul_comm x,← mul_assoc,hm,← sub_eq_add_neg] at he
  exact he

open scoped Classical

omit [CharZero E] [IsAlgClosed E] in
theorem compare (hD : D.NoPeriods) {A B : ι → ℤ} (ha : D.BasisAt r τ A)
    (hb : D.BasisAt r τ B) : ∃ σ : Equiv.Perm ι, ∀ i, A (σ i) = B i := by
  obtain ⟨S,X,hx⟩ := ha
  obtain ⟨T,Y,hy⟩ := hb
  obtain ⟨σ,hσ⟩ := transversal (X⁻¹ * Y)
  refine ⟨σ,fun i ↦ sub_eq_zero.mp ?_⟩
  apply D.local_vanishing τ hD (S ∪ T) _ _ (hσ i)
  intro α hα h₀ h₁ g hg
  have ex := (hx α hα h₀ fun z hz ↦ h₁ z (Finset.mem_union_left _ hz)).2 g hg
  have ey := (hy α hα h₀ fun z hz ↦ h₁ z (Finset.mem_union_right _ hz)).2 g hg
  exact D.ratio _ _ _ _ _ (between X Y _ _ _ _ ex ey (σ i) i)

end CompletionData

end SinglePlace.Hodge
end BUFM.PositiveBG

end
end


-- Positive.HodgeWeightMultiplicity
section



/-! # Labelled Hodge numbers are independent of comparison and basis -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Hodge
variable {K : Type u} [Field K] [NumberField K]
    {E Ω ι : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E}
    {j : E →+* Ω} {r : GK K →* GL ι E} {a b : (K →ₐ[ℚ] Ω) → ι → ℤ}
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3300000

omit [CharZero E] [IsAlgClosed Ω] in
theorem labels_cover (hj : Function.Bijective j) (φ : K →ₐ[ℚ] Ω) :
    ∃ τ : AlgebraicClosure K →+* E, label j τ = φ := by
  let f := RingEquiv.ofBijective j hj
  letI := (f.symm.toRingHom.comp φ.toRingHom).toAlgebra
  let t : AlgebraicClosure K →ₐ[K] E := IsAlgClosed.lift
  refine ⟨t.toRingHom,?_⟩
  ext x
  change f (t (algebraMap K _ x)) = φ x
  rw [t.commutes]
  exact f.apply_symm_apply _

def SameWeights (a b : (K →ₐ[ℚ] Ω) → ι → ℤ) : Prop :=
  ∀ φ, ∃ σ : Equiv.Perm ι, ∀ i, a φ (σ i) = b φ i

omit [IsAlgClosed Ω] in
theorem graded.same (hT : TateVanishing.{u}) (ha : graded κ j r a) (hb : graded κ j r b) :
    SameWeights a b := by
  obtain ⟨hj,D,hD⟩ := ha
  obtain ⟨_,D',hD'⟩ := hb
  intro φ
  obtain ⟨τ,rfl⟩ := labels_cover hj φ
  exact D.compare τ (hT D) (hD τ) (D'.transfer τ D (hD' τ))

end SinglePlace.Hodge
end BUFM.PositiveBG

end
end
