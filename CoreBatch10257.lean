import CoreBatch10243
import CoreBatch10242
import CoreBatch00285
import Positive.AllMarkings


-- Positive.PacketTowers
section




/-! # Galois models at every finite level from the spectra -/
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

variable [TopologicalSpace O] [CompactSpace O] [T2Space O] [IsTopologicalRing O]
    [IsAlgClosed E] [Algebra.IsAlgebraic O E]

def PacketTowers (R₀ : Representatives A₁ (FixedPlace N)) (P₁ : Adeles.Level A₁ X₁)
    (u : FixedPlace N → Oˣ) (s : GK K →* Point e χ) (E : Type u)
    [Field E] [TopologicalSpace E] [Algebra O E] [IsTopologicalRing E]
    (B₁ : Primes.Ground L p ρ) (S₀ : X.Directions) (θ : X.WeightIndex → Oˣ)
    (η : Ω₀ →* Oˣ) (u₀ : ℕ) : Prop :=
  ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, AtDepth N m a u₀ →
    let h : S ⊆ expand S (N.run.y m) := Set.subset_union_left
    ∀ H : RawHecke (GoodIndex ρ (expand S (N.run.y m))) O (X₁ → O),
      Formulas (R₀.reindex (toFixed N h)) P₁ H →
      Tower p a b' X.WeightIndex Ω₀ H (coset_labels h u s) GoodIndex.g
        (PacketRow (F := E) (b' := b') B₁ χ S₀ θ η (expand S (N.run.y m)))
        (markSites N m)

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [T2Space O] [IsTopologicalRing O]
    [Fintype X₁] [DecidableEq X₁] [CharZero E] [Nonempty ι] in
theorem PacketTowers.cosets {u₀ : ℕ} (h : PacketTowers R₀ P₁ u s E B₁ S₀ θ η u₀)
    (hf : Function.Injective (algebraMap O E)) (hc : Continuous (algebraMap O E)) :
    CosetTowers R₀ P₁ u s E B₁ S₀ θ η u₀ := by
  intro a b ha hb m hd h₀ H hH
  exact (h a b ha hb m hd H hH).map_rows (fun _ _ X ↦ X.automorphic hf hc)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.FromPackets
section


/-! # Integral levels from the spectral decomposition of the finite coset sets -/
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

variable [TopologicalSpace O] [CompactSpace O] [T2Space O] [IsTopologicalRing O]
    [IsAlgClosed E] [Algebra.IsAlgebraic O E]

omit [IsNoetherianRing (MvPowerSeries N.coords O)] in
theorem from_packets (hc : Chebotarev K)
    (hf : Function.Injective (algebraMap O E)) (hu : Continuous (algebraMap O E))
    (hΩ : ∀ x : Ω₀, ∃ n : ℕ, x^(p^n) = 1)
    (h : InitialEigen R₀ P₁ u s E) (he : Effective R₀ P₁) (hg : R₀.Disjoint)
    (hd : ∀ x, (∀ i, V₁ i x = 0) → x = 0)
    (ht : ∀ z i j x, V₁ i ((R₀.good z j).op P₁ x) = α z i j • V₁ i x)
    (ha : ∀ i, Nonempty (RealizedPacket L χ S (r i)))
    (hs : ∀ z i, Parameter (Primes.norm z.z.v) (r i z.element)
      (α z i) (algebraMap O E (u z).val))
    {u₀ : ℕ} (hT : PacketTowers R₀ P₁ u s E B₁ S₀ θ η u₀) :
    Nonempty (UnprojectedLevels N B₁ s S₀ θ) := by
  apply from_cosets hc (Scaling.cofinal O) hf hu hΩ h he hg hd ht ha _ hs (hT.cosets hf hu)
  intro i
  exact (ha i).some.models B₁ hf hu

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.SpectralLevels
section


/-! # Initial spectrum and the full ordinary towers at one marking -/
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

inductive SpectralLevels (N : Marking L p ρ C hS A) [DecidableEq N.J]
    (B₁ : Primes.Ground L p ρ) (s : GK K →* Point e χ) (S₀ : X.Directions)
    (θ : X.WeightIndex → Oˣ) : Prop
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
    {u₀ : ℕ} (hT : PacketTowers R₀ P₁ u s E B₁ S₀ θ η u₀)

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [Nonempty ι] in
theorem SpectralLevels.levels (h : SpectralLevels N B₁ s S₀ θ) :
    Nonempty (UnprojectedLevels N B₁ s S₀ θ) := by
  cases h with
  | spaces R₀ P₁ u η V₁ α r hf hu hΩ h he hg hd ht ha hs hT =>
    exact from_packets C.cheb hf hu hΩ h he hg hd ht ha hs hT

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.AllPackets
section



/-! # The spectral condition before any integral Hecke localization -/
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

def AllPackets (E : Arithmetic.{u}) (a : FieldLevel H) : Prop :=
  ∃ (A : Set ℕ) (_ : DecidableEq a.X.WeightIndex), A.Finite ∧
    ∀ N : Marking U p ρ (E.primes K p) (finite U) A,
      ∃ _ : DecidableEq N.J, SpectralLevels N H a.t a.S₀ a.θ

omit [Finite Z] [IsNoetherianRing D] [Fintype (Cells (parts (O := ω) P))] in
theorem AllPackets.markings {E : Arithmetic.{u}} (h : a.AllPackets E) :
    a.AllMarkings E := by
  obtain ⟨A,dc,ha,h⟩ := h
  refine ⟨A,dc,ha,?_⟩
  intro N
  obtain ⟨dn,hn⟩ := h N
  exact ⟨dn,hn.levels⟩

end FieldLevel

end BUFM.PositiveBG

end
end


-- Positive.PacketsAtWeights
section



/-! # Specifying the scalar character independently of the initial lattice -/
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

def AtWeights (E : Arithmetic.{u}) (a : FieldLevel H)
    (θ : a.X.WeightIndex → a.O.Dˣ) : Prop :=
  ∃ (A : Set ℕ) (_ : DecidableEq a.X.WeightIndex), A.Finite ∧
    ∀ N : Marking U p ρ (E.primes K p) (finite U) A,
      ∃ _ : DecidableEq N.J, SpectralLevels N H a.t a.S₀ θ


omit [Finite Z] [IsNoetherianRing D] [Fintype (Cells (parts (O := ω) P))] in
theorem AtWeights.markings {E : Arithmetic.{u}} {θ : a.X.WeightIndex → a.O.Dˣ}
    (h : a.AtWeights E θ) (he : a.θ = θ) : a.AllMarkings E := by
  subst θ
  exact AllPackets.markings a h

end FieldLevel

end BUFM.PositiveBG

end
end
