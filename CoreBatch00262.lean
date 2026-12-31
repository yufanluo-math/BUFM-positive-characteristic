import CoreBatch00245
import BUFM.AdicLocus
import Positive.PrimeOpen
import BUFM.FineTransfer
import BUFM.OldPointEquations
import BUFM.MarkedRoute
import BUFM.FlagComparison
import BUFM.FrameDescent
import CoreBatch00127


-- BUFM.DominantChart
section


/-! # Constructing the dominant presentation with all local data retained -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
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
    [Fintype (Polar.Cells Q)] [Nonempty ι] [Finite Z]
variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking

structure DominantChart (N : Marking L p ρ C hS A) (e : Symmetry Q Z)
    (χ : Z →* Oˣ) (G : T → Chart ι (ResidueField O)) (U : X.Mixed V I₀ m)
    (c : Choice) (i : T) (δ : ℕ) (j : ResidueField R →+* ResidueField O) where
  [noeth : IsNoetherianRing (ChartRing U)]
  original : U.old.Original
  frames : Family.Bases X.F U.old.S
  flags : Oriented U frames G
  data : Entries U Q
  points : Realization U frames c data
  model : N.Compatible (LocalDatum.old data e (Polar.induced (U.coeff X.Coord) χ))
  aligns : model.Aligns j
  component : model.Branch i (N.fullDim δ)

namespace FullHypotheses
variable (H : N.FullHypotheses X e χ G gap)
include H

set_option maxHeartbeats 2100000 in
theorem dominant (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u})
    (norm : Normalize.{u} p) (conn : Connectedness.{u}) (W₀ : ChartSource U Λ δ)
    (hc : V.locus c ≤ I₀) (i : T) :
    Nonempty (N.DominantChart e χ G U c i δ H.j) := by
  have hco := (U.geometry X.Coord DP CA).1
  haveI := hco.noetherian
  haveI := hco.residue
  haveI := toward_finite (U.coeff X.Coord)
  obtain ⟨B,hB⟩ := orientations U G H.flags
  obtain ⟨Y,hY⟩ := realize U B H.full hco hc
  obtain ⟨D,ha⟩ := H.compatible Y
  have hu (hp : p = 2) (z) : Polar.induced (U.coeff X.Coord) χ z = 1 := by
    rw [Polar.induced,MonoidHom.comp_apply,H.dyadic hp,map_one]
  have he (z) : W₀.base (Polar.induced W₀.a χ z).val =
      (Polar.induced (U.coeff X.Coord) χ z).val := DFunLike.congr_fun W₀.coeff (χ z).val
  obtain ⟨E⟩ := D.full_branch W₀ hY H.point H.units H.bound H.full H.odd H.center
    hu he H.degrees (hY.estimate hB DP CA H.estimate) H.gap_bound DP CA norm conn i
  exact ⟨W₀.original,B,hB,Y,hY,D,ha,E⟩

end FullHypotheses
end Marking
end BUFM.Primes

end
end


-- BUFM.BranchSystems
section


/-! # A full presentation over every normalized whole and special old branch -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharZero O] [IsAdicComplete (maximalIdeal O) O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}
    [Fintype (Polar.Cells Q)] [Nonempty ι] [Finite Z]
variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable [Finite (ResidueField O)] [CharP (ResidueField O) p]
namespace FullHypotheses
variable (H : N.FullHypotheses X e χ G gap) (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u})
    (E : EtaleConstants.{u}) (NN : Normalizations.{u}) (norm : Normalize.{u} p)
    (conn : Connectedness.{u}) (hπ : Irreducible π)
include H DP CA E NN norm conn hπ

theorem whole (V : X.ProductAt π) (c : Choice) (hc : c = .trivial ∨ c = .distinct)
    {I₀ : Ideal V.R} (hI : I₀ ∈ (V.locus c).minimalPrimes) (i : T) :
    ∃ U : X.Mixed V I₀ (OldProduct.dim X.OldSupport ι + 1),
      Nonempty (N.DominantChart e χ G U c i 1 H.j) := by
  have h : V.Along I₀ (OldProduct.dim X.OldSupport ι + 1) := by
    rcases hc with rfl|rfl
    · exact Or.inl ⟨hI,rfl⟩
    exact Or.inr (Or.inl ⟨hI,rfl⟩)
  obtain ⟨U,hU⟩ := MixedLocal.exists_mixed DP CA E NN V h X.F X.Support
  exact ⟨U,H.dominant DP CA norm conn (ChartSource.whole U hU (dim_dvr CA hπ)) hI.1.2 i⟩

theorem special (V : X.ProductAt π) {I₀ : Ideal V.R} (hI : I₀ ∈ V.M.minimalPrimes) (i : T) :
    ∃ U : X.Mixed V I₀ (OldProduct.dim X.OldSupport ι),
      Nonempty (N.DominantChart e χ G U .trivial i 0 H.j) ∧
      V.locus .distinct ≤ RingHom.ker (U.oldMap X.Coord) := by
  have h : V.Along I₀ (OldProduct.dim X.OldSupport ι) := Or.inr (Or.inr ⟨hI,rfl⟩)
  obtain ⟨U,hU⟩ := MixedLocal.exists_mixed DP CA E NN V h X.F X.Support
  haveI := field_complete (ResidueField O)
  haveI : Finite (ResidueField (ResidueField O)) :=
    Finite.of_surjective (residue (ResidueField O)) residue_surjective
  have hs := MixedLocal.common hI
  exact ⟨U,H.dominant DP CA norm conn (ChartSource.closed U hU hI.1.2 hπ.maximalIdeal_eq)
    hs.1 i,by rw [U.oldKernel];exact hs.2⟩

end FullHypotheses
end Marking
end BUFM.Primes

end
end


-- BUFM.OldLabels
section


/-! # A single finite index set for the special fibre and the trivial-inertia side -/
noncomputable section
namespace BUFM.TameGeometry
open IsLocalRing Geometry Curves Series MvPowerSeries
universe u
variable {Λ J ι R B : Type u} [CommRing Λ] [CommRing R] [CommRing B]
    [Fintype ι] [DecidableEq ι] {p : ℕ} {π : Λ}
variable {V : J → PlaceType p ι Λ} {s : Finset J} {x : J}
open Ordinary
variable [IsLocalRing Λ] {A : OldProduct V π s} {P : Ideal A.R} {d : ℕ}
namespace OldProduct
variable (V₀ : OldProduct V π s)
abbrev Label := ↥V₀.M.minimalPrimes

instance labels : Finite V₀.Label :=
  (Ideal.finite_minimalPrimes_of_isNoetherianRing _ V₀.M).to_subtype

def first : V₀.Label :=
  ⟨_,V₀.geometry.distinguished_closed⟩

def left (i : V₀.Label) : Ideal V₀.R := (V₀.geometry.bijective.unique _ i.property).choose

def right : Ideal V₀.R := V₀.geometry.single.choose

theorem left_spec (i : V₀.Label) :
    V₀.left i ∈ (V₀.locus .trivial).minimalPrimes ∧ V₀.left i ≤ i.val :=
  (V₀.geometry.bijective.unique _ i.property).choose_spec.1

theorem right_spec (i : V₀.Label) :
    V₀.right ∈ (V₀.locus .distinct).minimalPrimes ∧ V₀.right ≤ i.val := by
  obtain ⟨q,⟨hq,h⟩,_⟩ := V₀.geometry.lifts _ i.property
  have he : q = V₀.right := V₀.geometry.single.unique hq V₀.geometry.single.choose_spec.1
  exact ⟨V₀.geometry.single.choose_spec.1,he ▸ h⟩

theorem first_left : V₀.left V₀.first = V₀.locus .unramified :=
  (V₀.geometry.bijective.unique _ V₀.first.property).unique (V₀.left_spec _)
    ⟨V₀.geometry.distinguished,le_sup_left⟩

theorem left_iff (i : V₀.Label) {Q : Ideal V₀.R}
    (hQ : Q ∈ (V₀.locus .trivial).minimalPrimes) :
    Q ≤ i.val ↔ Q = V₀.left i :=
  ⟨fun h ↦ (V₀.geometry.bijective.unique _ i.property).unique ⟨hQ,h⟩ (V₀.left_spec i),
    fun h ↦ h.symm ▸ (V₀.left_spec i).2⟩

theorem enumeration : Function.Bijective
    (fun i : V₀.Label ↦ (⟨V₀.left i,(V₀.left_spec i).1⟩ :
      ↥(V₀.locus .trivial).minimalPrimes)) := by
  constructor
  · intro i j he
    have e : V₀.left i = V₀.left j := congrArg Subtype.val he
    exact Subtype.ext (V₀.geometry.bijective.separates _ (V₀.left_spec i).1 _ i.property
      (V₀.left_spec i).2 _ j.property (e.symm ▸ (V₀.left_spec j).2))
  intro q
  obtain ⟨Q,hQ,h⟩ := V₀.geometry.bijective.meets _ q.property
  exact ⟨⟨Q,hQ⟩,Subtype.ext ((V₀.left_iff ⟨Q,hQ⟩ q.property).mp h).symm⟩

end OldProduct
end BUFM.TameGeometry

end
end


-- BUFM.FullSystem
section


/-! # The two whole incidence problems and their common special fibre -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharZero O] [IsAdicComplete (maximalIdeal O) O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}
    [Fintype (Polar.Cells Q)] [Nonempty ι] [Finite Z]
variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable [Finite (ResidueField O)] [CharP (ResidueField O) p]


abbrev oldSize (X : FullSpace L p b ι O) := OldProduct.dim X.OldSupport ι

structure FullSystem (N : Marking L p ρ C hS A) (e : Symmetry Q Z)
    (χ : Z →* Oˣ) (G : T → Chart ι (ResidueField O)) (V : X.ProductAt π) (i : T)
    (j : ResidueField R →+* ResidueField O) where
  A₁ : ∀ k : V.Label, X.Mixed V (V.left k) (oldSize X + 1)
  D₁ : ∀ k, N.DominantChart e χ G (A₁ k) .trivial i 1 j
  Aχ : X.Mixed V V.right (oldSize X + 1)
  Dχ : N.DominantChart e χ G Aχ .distinct i 1 j
  Ak : ∀ k : V.Label, X.Mixed V k.val (oldSize X)
  Dk : ∀ k, N.DominantChart e χ G (Ak k) .trivial i 0 j
  common : ∀ k, V.locus .distinct ≤ RingHom.ker ((Ak k).oldMap X.Coord)

namespace FullHypotheses
variable (H : N.FullHypotheses X e χ G gap) (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u})
    (E : EtaleConstants.{u}) (NN : Normalizations.{u}) (norm : Normalize.{u} p)
    (conn : Connectedness.{u}) (hπ : Irreducible π)
include H DP CA E NN norm conn hπ

set_option maxHeartbeats 1800000 in
theorem full_system (LD : Incidence.LocalDimensions.{u}) (J : Arc.NilpotentForm.{u})
    (Th : OldInputs.{u} p) (Prod : DomainProducts.{u}) (i : T) :
    ∃ V : X.ProductAt π, Nonempty (N.FullSystem e χ G V i H.j) := by
  obtain ⟨V⟩ := all_places CA LD J Th Prod hπ X.V X.OldSupport
  choose A₁ D₁ using fun k : V.Label ↦ H.whole DP CA E NN norm conn hπ V .trivial
    (Or.inl rfl) (V.left_spec k).1 i
  obtain ⟨Aχ,⟨Dχ⟩⟩ := H.whole DP CA E NN norm conn hπ V .distinct
    (Or.inr rfl) (V.right_spec V.first).1 i
  choose Ak Dk common using fun k : V.Label ↦ H.special DP CA E NN norm conn hπ V k.property i
  exact ⟨V,A₁,fun k ↦ (D₁ k).some,Aχ,Dχ,Ak,fun k ↦ (Dk k).some,common⟩

end FullHypotheses
end Marking
end BUFM.Primes

end
end


-- BUFM.ArbitraryFlags
section



/-! # Purity does not require the chosen residual flags -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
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
    [Fintype (Polar.Cells Q)] [Nonempty ι] [Finite Z]
variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable [Finite (ResidueField O)]
namespace FullHypotheses
variable (H : N.FullHypotheses X e χ G gap)
    [IsNoetherianRing (ChartRing U)] [IsNoetherianRing (MvPowerSeries N.coords (ChartRing U))]
    (D : N.Compatible (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ)))
    {i : T}
include H

omit [Finite (ResidueField O)] in
set_option maxHeartbeats 1500000 in
theorem good (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u})
    (norm : Normalize.{u} p) (hm : X.OldSize m δ)
    (hY : Realization U B c Y)
    (W : Presentation N.words.B.w e (Polar.induced (U.coeff X.Coord) χ)
      N.run.seq.kernels N.words.m i)
    (hw : W.AtResidual (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ)).values
      (D.bar.comp N.run.v)) : Compatible.Good N W (N.fullDim δ) := by
  obtain ⟨hc,_,_,hloc,_⟩ := U.geometry X.Coord DP CA
  haveI := hc.complete
  haveI := hc.residue
  haveI := hc.prime
  have hu (hp : p = 2) (z) : Polar.induced (U.coeff X.Coord) χ z = 1 := by
    rw [Polar.induced,MonoidHom.comp_apply,H.dyadic hp,map_one]
  obtain ⟨plan⟩ := full_chart_plan D H.units H.bound hY.tests H.full H.odd H.center hu
  refine D.good H.point CA norm plan hloc (X.dimension U hm DP CA) ?_ hw
  simpa only [fullDim,loss,size_eq H.full] using
    X.balance H.full (d.π N.involution) H.degrees δ (Fintype.card N.J)

end FullHypotheses
end Marking
end BUFM.Primes

end
end


-- Positive.ChartPair
section



/-! # An ordinary pair on a specified dominant chart -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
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
    [Fintype (Polar.Cells Q)] [Nonempty ι] [Finite Z]
variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking


open SingleBlock
variable {i : T} {j : ResidueField R →+* ResidueField O}
namespace DominantChart
variable (D : N.DominantChart e χ G U c i δ j)
set_option maxHeartbeats 2400000

omit [Nonempty ι] [Finite Z] in
theorem pair (CA : CommutativeAlgebra.{u}) (a : X.t) :
    ∃ x y : L.oldGroup a, SpecialPairs (X.idx a)
      ((D.data a).basis⁻¹ * (D.data a).rep x * (D.data a).basis)
      ((D.data a).basis⁻¹ * (D.data a).rep y * (D.data a).basis) := by
  obtain ⟨u,v,h⟩ := TestLine.pair CA U.charts (Finset.mem_univ a) X.Coord (X.idx a) rfl
  obtain ⟨x,hx⟩ := (X.ord a).pro.onto.surjective u
  obtain ⟨y,hy⟩ := (X.ord a).pro.onto.surjective v
  refine ⟨x,y,?_⟩
  obtain ⟨h₁,h₂,_⟩ := D.points.ordinary a
  simp only [h₁,h₂,MonoidHom.comp_apply,hx,hy]
  let z := U.charts.basis D.frames X.slots a
  have he (g : (X.ord a).Δ) :
      z⁻¹ * U.charts.move D.frames X.slots a g * z = U.charts.family X.Coord a g := by
    change z⁻¹ * (z * (U.charts.family X.Coord a g) * z⁻¹) * z = _
    group
  change SpecialPairs (X.idx a) (z⁻¹ * U.charts.move D.frames X.slots a u * z)
    (z⁻¹ * U.charts.move D.frames X.slots a v * z)
  rw [he u,he v]
  exact h

end DominantChart
end Marking
end BUFM.Primes

end
end


-- Positive.ChartWords
section



/-! # Discriminant predicates on a dominant chart -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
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
    [Fintype (Polar.Cells Q)] [Nonempty ι] [Finite Z]
variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking


open SingleBlock
variable {i : T} {j : ResidueField R →+* ResidueField O}
namespace DominantChart
variable (D : N.DominantChart e χ G U c i δ j)
set_option maxHeartbeats 2400000

def Clear (D : N.DominantChart e χ G U c i δ j) : Prop :=
  letI := D.noeth
  letI := D.component.noeth
  D.component.pres.disc ∉ D.component.prime

def words (D : N.DominantChart e χ G U c i δ j) :
    Set (N.base.wordKernel N.run.v) :=
  letI := D.noeth
  letI := D.component.noeth
  {x | Discriminant.value (D.component.pres.raw.t x.val).mat.val ∉ D.component.prime}

omit [Finite Z] in
theorem dense (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u})
    (BL : BorelLaws.{u}) (E : Reduction.EndDensity.{u,u,u}) (a : X.t)
    (hp : ∀ i j, Q i j) :
    IsOpen D.words ∧ Dense D.words := by
  haveI := D.noeth
  haveI := D.component.noeth
  have hc := (U.geometry X.Coord DP CA).1
  haveI := hc.residue
  haveI := hc.complete
  haveI := D.component.minimal.1.1
  have ht (g) (h : (N.base.q.comp N.run.v) g = 1) :
      (D.model.bar.comp N.run.v g).tag = 1 := by
    refine (N.data.tags (N.run.v g)).trans ?_
    exact (congrArg N.base.ζ h).trans (map_one _)
  obtain ⟨x,y,he⟩ := D.pair CA a
  exact Presentation.open_dense CA BL E hp D.component.old (i := a) (fun _ ↦ rfl) ht
    D.component.span D.component.minimal.1.2 D.component.dominant (x := x) (y := y)
    (B₀ := (D.data a).basis) he

end DominantChart
end Marking
end BUFM.Primes

end
end


-- Positive.ClearSystem
section



/-! # The finite collection of discriminant conditions on the three systems -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}
    [Fintype (Polar.Cells Q)] [Nonempty ι] [Finite Z]
variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking


open SingleBlock
variable {i : T} {j : ResidueField R →+* ResidueField O}

namespace FullSystem
variable (D₀ : N.FullSystem e χ G V i j)
set_option maxHeartbeats 1800000

def Clear (D₀ : N.FullSystem e χ G V i j) : Prop :=
  (∀ k, (D₀.D₁ k).Clear) ∧ D₀.Dχ.Clear ∧ ∀ k, (D₀.Dk k).Clear

def Admits (N : Marking L p ρ C hS A) (X : FullSpace L p b ι O)
    (e : Symmetry Q Z) (χ : Z →* Oˣ) (G : T → Chart ι (ResidueField O)) (π : O)
    (i : T) (j : ResidueField R →+* ResidueField O) : Prop :=
  ∃ (V : X.ProductAt π) (D₀ : N.FullSystem e χ G V i j), D₀.Clear

def region (D₀ : N.FullSystem e χ G V i j) : Set (N.base.wordKernel N.run.v) :=
  (⋂ k, (D₀.D₁ k).words) ∩ D₀.Dχ.words ∩ ⋂ k, (D₀.Dk k).words

theorem finite_open {J U : Type u} [Finite J] [TopologicalSpace U] {M : J → Set U}
    (h : ∀ j, IsOpen (M j) ∧ Dense (M j)) : IsOpen (⋂ j, M j) ∧ Dense (⋂ j, M j) := by
  classical
  letI := Fintype.ofFinite J
  suffices ∀ s : Finset J, IsOpen (⋂ j ∈ s, M j) ∧ Dense (⋂ j ∈ s, M j) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    simp only [Finset.set_biInter_insert]
    exact ⟨(h a).1.inter ih.1,(h a).2.inter_of_isOpen_left ih.2 (h a).1⟩

omit [Finite Z] in
theorem regions (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u})
    (BL : BorelLaws.{u}) (E : Reduction.EndDensity.{u,u,u}) (a : X.t)
    (hp : ∀ i j, Q i j) : IsOpen D₀.region ∧ Dense D₀.region := by
  have h₁ := finite_open (fun k ↦ (D₀.D₁ k).dense DP CA BL E a hp)
  have h₂ := D₀.Dχ.dense DP CA BL E a hp
  have h₃ := finite_open (fun k ↦ (D₀.Dk k).dense DP CA BL E a hp)
  have hl := h₁.1.inter h₂.1
  exact ⟨hl.inter h₃.1,(h₁.2.inter_of_isOpen_left h₂.2 h₁.1).inter_of_isOpen_left h₃.2 hl⟩

end FullSystem
end Marking
end BUFM.Primes

end
end


-- BUFM.FirstEquations
section



/-! # Ring-valued points on the unramified special branch -/
noncomputable section
namespace BUFM.TameGeometry
open IsLocalRing Geometry Curves Series MvPowerSeries
universe u
variable {Λ J ι R B : Type u} [CommRing Λ] [CommRing R] [CommRing B]
    [Fintype ι] [DecidableEq ι] {p : ℕ} {π : Λ}
variable {V : J → PlaceType p ι Λ} {s : Finset J} {x : J}
open Ordinary
variable [IsLocalRing Λ] {A : OldProduct V π s} {P : Ideal A.R} {d : ℕ}
namespace OldProduct
variable (V₀ : OldProduct V π s)


theorem at_first (f : V₀.R →+* R) :
    V₀.first.val ≤ RingHom.ker f ↔
      (∀ k ∈ s, value (f.comp (V₀.w k)) true = 1) ∧ f (V₀.l π) = 0 := by
  change V₀.locus .unramified ⊔ Ideal.span {V₀.l π} ≤ RingHom.ker f ↔ _
  rw [sup_le_iff,V₀.test,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
  refine and_congr (forall_congr' fun k ↦ forall_congr' fun _ ↦ ?_) Iff.rfl
  rw [RingHom.comap_ker,equations_iff,MeetsType]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h,by rw [h,mul_one,one_pow,one_mul]⟩⟩

end OldProduct
end BUFM.TameGeometry

end
end


-- BUFM.FullRoute
section



/-! # Path lifting in a chart for the full pattern -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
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
    [Fintype (Polar.Cells Q)] [Nonempty ι] [Finite Z]
variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable [Finite (ResidueField O)]
namespace FullHypotheses
variable (H : N.FullHypotheses X e χ G gap)
    [IsNoetherianRing (ChartRing U)] [IsNoetherianRing (MvPowerSeries N.coords (ChartRing U))]
    (D : N.Compatible (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ)))
    {i : T}

open Incidence Path
variable {Y₀ : Type u} [TopologicalSpace Y₀] {x : Y₀}
    {W' : Type u} [CommRing W'] [IsDomain W'] [IsDiscreteValuationRing W']
    [Finite (ResidueField W')] [CharP (ResidueField W') p] {ϖ : W'}
    [IsAdicComplete (Path.ideal ϖ) W']
    {f' : MvPowerSeries N.coords (ChartRing U) →+* W'}
    {ys : Cells Q → N.words.B.U} {a₀ l : ℕ}
local notation "b₁" => MvPowerSeries.C N.coords (ChartRing U)

include H
omit [Finite (ResidueField O)] in
set_option maxHeartbeats 2100000 in
theorem route (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u})
    (norm : Normalize.{u} p) (hm : X.OldSize m δ)
    (hY : Realization U B c Y)
    (W : Presentation N.words.B.w e (Polar.induced (U.coeff X.Coord) χ)
      N.run.seq.kernels N.words.m i)
    (hw : W.AtResidual (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ)).values
      (D.bar.comp N.run.v)) (V₀ : Neighborhood x W.ideal)
    (hy : ∀ k, N.base.q (N.run.v (ys k)) = 1)
    (hp : Irreducible ϖ) (hl : a₀*4 < l)
    (ht : W.ideal ≤ RingHom.ker f') {w₀ : W'ˣ}
    (hv : f' (W.raw.basisElement ys) = w₀.val * ϖ^a₀)
    {t : ChartRing U →+* W'} (z : Two ϖ (l+a₀*4) (f'.comp b₁) t) :
    ∃ g : MvPowerSeries N.coords (ChartRing U) →+* W', ∃ hg : W.ideal ≤ RingHom.ker g,
      g.comp b₁ = t ∧
      Move (Formal.image V₀ f' ht) (Formal.image V₀ g hg) ∧ UniqueAt (Formal.image V₀ g hg) := by
  obtain ⟨hc,_,_,hloc,_⟩ := U.geometry X.Coord DP CA
  haveI := hc.complete
  haveI := hc.residue
  haveI := hc.prime
  have hu (hp : p = 2) (z) : Polar.induced (U.coeff X.Coord) χ z = 1 := by
    rw [Polar.induced,MonoidHom.comp_apply,H.dyadic hp,map_one]
  obtain ⟨plan⟩ := full_chart_plan D H.units H.bound hY.tests H.full H.odd H.center hu
  refine D.route H.point CA norm plan hloc (X.dimension U hm DP CA) (dim := N.fullDim δ)
    ?_ hw V₀ hy hp hl ht hv z
  simpa only [fullDim,loss,size_eq H.full] using
    X.balance H.full (d.π N.involution) H.degrees δ (Fintype.card N.J)

end FullHypotheses
end Marking
end BUFM.Primes

end
end


-- BUFM.OldIncidence
section




/-! # Projecting field-valued flags on either side of the comparison -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Incidence.FlagFamily.System
open Matrix Ordinary TameGeometry
universe u
variable {J ι O H R k : Type u} [CommRing O] [IsLocalRing O] [CommRing R] [Field k]
    [Fintype ι] [DecidableEq ι] {p : ℕ} {o : H → Index ι} {π : O}
    {V : J → PlaceType p ι O} {s : Finset J} {A : OldProduct V π s}
    {l : A.R →+* R} {F : FlagFamily R o} {t : R →+* k} {U : Frames H ι k}
    (D : System p F l)

theorem left_image (he : BasisSpace.Over F l (A.locus .trivial) t U) :
    D.image A.left ≤ RingHom.ker t := by
  obtain ⟨f,hf⟩ := he
  have hh : A.locus .trivial ≤ RingHom.ker (t.comp l) := by
    rw [← hf.comp]
    exact fun _ hx ↦ RingHom.mem_ker.mpr (by rw [RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero])
  haveI := RingHom.ker_isPrime (t.comp l)
  obtain ⟨I,hI,hi⟩ := Ideal.exists_minimalPrimes_le hh
  obtain ⟨i,h⟩ := A.enumeration.2 ⟨I,hI⟩
  have hi' : A.left i ≤ RingHom.ker (t.comp l) := (congrArg Subtype.val h).le.trans hi
  let b := Ideal.Quotient.lift (A.left i) (t.comp l) (fun _ hx ↦ RingHom.mem_ker.mp (hi' hx))
  have he' : F.Lies l (Ideal.Quotient.mk (A.left i)) t b U :=
    ⟨hf.ideal,rfl,hf.preserve,hf.graded⟩
  apply (in_image _ (RingHom.ker_isPrime t)).mpr
  exact ⟨i,_,(D.branch (A.left i)).over he'⟩

theorem right_image (he : BasisSpace.Over F l (A.locus .distinct) t U) :
    D.single A.right ≤ RingHom.ker t := by
  obtain ⟨f,hf⟩ := he
  have hh : A.locus .distinct ≤ RingHom.ker (t.comp l) := by
    rw [← hf.comp]
    exact fun _ hx ↦ RingHom.mem_ker.mpr (by rw [RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero])
  haveI := RingHom.ker_isPrime (t.comp l)
  obtain ⟨I,hI,hi⟩ := Ideal.exists_minimalPrimes_le hh
  have hi' : A.right ≤ RingHom.ker (t.comp l) :=
    (A.geometry.single.unique A.geometry.single.choose_spec.1 hI).le.trans hi
  let b := Ideal.Quotient.lift A.right (t.comp l) (fun _ hx ↦ RingHom.mem_ker.mp (hi' hx))
  have he' : F.Lies l (Ideal.Quotient.mk A.right) t b U :=
    ⟨hf.ideal,rfl,hf.preserve,hf.graded⟩
  apply (in_image _ (RingHom.ker_isPrime t)).mpr
  exact ⟨(),_,(D.branch A.right).over he'⟩

end BUFM.Incidence.FlagFamily.System

end
end


-- Positive.ChartSlot
section



/-! # Nonvanishing at every first-list slot of a normalized chart -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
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
    [Fintype (Polar.Cells Q)] [Nonempty ι] [Finite Z]
variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking


open SingleBlock
variable {i : T} {j : ResidueField R →+* ResidueField O}
namespace DominantChart
variable (D : N.DominantChart e χ G U c i δ j)
set_option maxHeartbeats 2400000

theorem first_slot (H : N.FullHypotheses X e χ G gap)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u})
    (norm : Normalize.{u} p) (hsize : X.OldSize m δ)
    {J' : Type u} (r : J' → N.J) (w : N.J) (hw : ∀ k, r k ≠ w)
    (hs : letI := D.noeth
          D.model.tower.AdditionalTest r) :
    letI := D.noeth
    letI := D.component.noeth
    Discriminant.value (D.component.pres.raw.t (N.words.m.frob w)).mat.val ∉ D.component.prime := by
  haveI := D.noeth
  haveI := D.component.noeth
  obtain ⟨hc,_,_,hloc,_⟩ := U.geometry X.Coord DP CA
  haveI := hc.complete
  haveI := hc.residue
  haveI := hc.prime
  letI : Fintype N.letters := Fintype.ofFinite _
  have hu (hp : p = 2) (z) : Polar.induced (U.coeff X.Coord) χ z = 1 := by
    rw [Polar.induced,MonoidHom.comp_apply,H.dyadic hp,map_one]
  obtain ⟨plan⟩ := full_chart_plan D.model H.units H.bound D.points.tests H.full
    H.odd H.center hu
  exact D.model.tower.disc_at r N.words.B.free D.model.uniform
    (D.model.residual H.point) (D.model.pairing H.point) plan H.full hs w hw CA norm
    hloc (X.dimension U hsize DP CA) D.component.old D.component.minimal D.component.span

end DominantChart
end Marking
end BUFM.Primes

end
end
