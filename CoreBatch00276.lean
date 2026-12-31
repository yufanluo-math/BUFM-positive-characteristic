import CoreBatch00262
import CoreBatch00107
import CoreBatch00102


-- Positive.ChartSupplement
section



/-! # Transporting the second test through the change of polarization -/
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

open Filter
variable {J' : Type u} [Fintype J'] (D₂ : N.Second J') (W₂ : N.G.Run (N.goals D₂))

omit [Nonempty ι] [Finite Z] [Fintype (Polar.Cells Q)] in
def _root_.BUFM.Primes.Marking.FullHypotheses.enlarged
    (H : N.FullHypotheses X e χ G gap) (D₂ : N.Second J') (W₂ : N.G.Run (N.goals D₂)) :
    (N.append D₂ W₂).FullHypotheses X e χ G gap :=
  ⟨H.point,H.tags,H.refines,H.full,H.units,H.bound,H.odd,H.center,H.dyadic,H.real,
   H.matches_residue,H.large,H.degrees,H.flags,H.estimate,H.gap_bound⟩

theorem first_part (H : N.FullHypotheses X e χ G gap)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u})
    (norm : Normalize.{u} p) (hsize : X.OldSize m δ)
    (C₂ : (N.append D₂ W₂).DominantChart e χ G U c i δ j)
    (hs : ∀ h : ℕ, 0 < h → ∀ᶠ n in atTop, N.Supplement D₂ W₂ n h (2 * Nat.card ι ^ 2))
    (k : N.J) :
    letI := C₂.noeth
    letI := C₂.component.noeth
    Discriminant.value (C₂.component.pres.raw.t ((N.subWords J').m.frob (.inl k))).mat.val ∉
      C₂.component.prime := by
  haveI := C₂.noeth
  haveI := C₂.component.noeth
  apply C₂.first_slot (H.enlarged D₂ W₂) DP CA norm hsize
    (fun i : J' ↦ Sum.inr i) (.inl k) (fun j e ↦ by cases e)
  exact hs

end DominantChart
end Marking
end BUFM.Primes

end
end


-- Positive.AdjoinChart
section



/-! # Adjoining a second list while retaining the chosen local point -/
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

open Filter
variable {J' : Type u} [Fintype J'] (D₂ : N.Second J') (W₂ : N.G.Run (N.goals D₂))

def modelAfter (D : N.DominantChart e χ G U c i δ j) (W₂ : N.G.Run (N.goals D₂)) :=
  letI := D.noeth
  Deletion.compatible W₂ D.model

abbrev BranchAfter (D : N.DominantChart e χ G U c i δ j) (W₂ : N.G.Run (N.goals D₂)) :=
  letI := D.noeth
  (D.modelAfter D₂ W₂).Branch i ((N.append D₂ W₂).fullDim δ)

def after (D : N.DominantChart e χ G U c i δ j) (W₂ : N.G.Run (N.goals D₂))
    (B₂ : D.BranchAfter D₂ W₂) : (N.append D₂ W₂).DominantChart e χ G U c i δ j :=
  letI := D.noeth
  ⟨D.original,D.frames,D.flags,D.data,D.points,D.modelAfter D₂ W₂,D.aligns,B₂⟩

theorem grow_chart (H : N.FullHypotheses X e χ G gap)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (conn : Connectedness.{u}) (W₀ : ChartSource U Λ δ) :
    Nonempty (D.BranchAfter D₂ W₂) := by
  haveI := D.noeth
  have hu (hp : p = 2) (z) : Polar.induced (U.coeff X.Coord) χ z = 1 := by
    rw [Polar.induced,MonoidHom.comp_apply,H.dyadic hp,map_one]
  have he (z) : W₀.base (Polar.induced W₀.a χ z).val =
      (Polar.induced (U.coeff X.Coord) χ z).val := DFunLike.congr_fun W₀.coeff (χ z).val
  let H' := H.enlarged D₂ W₂
  exact (D.modelAfter D₂ W₂).full_branch W₀ D.points H'.point H'.units H'.bound H'.full H'.odd
    H'.center hu he H'.degrees (D.points.estimate D.flags DP CA H'.estimate) H'.gap_bound
    DP CA norm conn i

end DominantChart
end Marking
end BUFM.Primes

end
end


-- Positive.ChartSecond
section


/-! # Nonvanishing in the added slots by pullback to the first branch -/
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

open Filter
variable {J' : Type u} [Fintype J'] (D₂ : N.Second J') (W₂ : N.G.Run (N.goals D₂))

omit [Nonempty ι] [Finite Z] in
theorem second_part (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u})
    (hW : N.Follows D₂ W₂) (B₂ : D.BranchAfter D₂ W₂)
    (k : J') (hk : D₂.t k ∈ D.words) :
    letI := D.noeth
    letI := B₂.noeth
    Discriminant.value (B₂.pres.raw.t ((N.subWords J').m.frob (.inr k))).mat.val ∉
      B₂.prime := by
  haveI := D.noeth
  haveI := D.component.noeth
  haveI : IsNoetherianRing (MvPowerSeries
      (Position (Polar.Letters N.I (N.J ⊕ J') N.G.gen.Y) ι T (N.J ⊕ J')) (ChartRing U)) :=
    B₂.noeth
  have hc := (U.geometry X.Coord DP CA).1
  haveI := hc.complete
  haveI := hc.residue
  obtain ⟨R₀⟩ := N.deletion D₂
  refine R₀.preserves (E := D.model) (P₂ := B₂.pres) (P₁ := D.component.pres) CA hW
    B₂.old B₂.origin D.component.old D.component.origin D.component.minimal B₂.unique _ ?_
  rw [R₀.new_frob]
  exact hk

end DominantChart
end Marking
end BUFM.Primes

end
end


-- Positive.ChartClear
section


/-! # Simultaneous nonvanishing of the complete product on one chart -/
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

open Filter
variable {J' : Type u} [Fintype J'] (D₂ : N.Second J') (W₂ : N.G.Run (N.goals D₂))

theorem extend_clear (H : N.FullHypotheses X e χ G gap)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (conn : Connectedness.{u}) (W₀ : ChartSource U Λ δ)
    (hW : N.Follows D₂ W₂)
    (hs : ∀ h : ℕ, 0 < h → ∀ᶠ n in atTop, N.Supplement D₂ W₂ n h (2 * Nat.card ι ^ 2))
    (hD : ∀ k, D₂.t k ∈ D.words) :
    ∃ C₂ : (N.append D₂ W₂).DominantChart e χ G U c i δ j, C₂.Clear := by
  obtain ⟨B₂⟩ := D.grow_chart D₂ W₂ H DP CA norm conn W₀
  let C₂ := D.after D₂ W₂ B₂
  haveI := C₂.noeth
  haveI := C₂.component.noeth
  haveI := C₂.component.minimal.1.1
  refine ⟨C₂,?_⟩
  change C₂.component.pres.disc ∉ C₂.component.prime
  rw [Presentation.disc,Ideal.IsPrime.prod_mem_iff]
  rintro ⟨w,_,hw⟩
  change N.J ⊕ J' at w
  cases w with
  | inl k => exact first_part D₂ W₂ H DP CA norm W₀.size C₂ hs k hw
  | inr k => exact D.second_part D₂ W₂ DP CA hW B₂ k (hD k) hw

end DominantChart
end Marking
end BUFM.Primes

end
end


-- Positive.SystemTests
section



/-! # Simultaneous arithmetic tests in all the chart regions -/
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

open Filter
variable {W₀ : Set (paired p (tag ρ)).ker}

theorem select (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u})
    (BL : BorelLaws.{u}) (E : Reduction.EndDensity.{u,u,u}) (a : X.t)
    (hp : ∀ i j, Q i j) (hr : Dense W₀) (hn : N.GoodTargets W₀) (b₀ : ℕ) :
    ∃ (J' : Type u) (_ : Fintype J') (D : N.Second J') (W : N.G.Run (N.goals D)),
      b₀ ≤ Nat.card J' ∧ (N.append D W).GoodTargets W₀ ∧ N.Follows D W ∧
      (∀ j, D.t j ∈ D₀.region) ∧
      ∀ h : ℕ, 0 < h → ∀ᶠ n in atTop, N.Supplement D W n h (2 * Nat.card ι ^ 2) := by
  obtain ⟨ho,hd⟩ := D₀.regions DP CA BL E a hp
  obtain ⟨J',hJ,D,hb,ht,hD⟩ := DeepPlan.visit (N.run.tower N.data.points) N.words.B.free.dense
    (N.V.project_dense N.tags hr) ho hd (N.testLevel (2 * Nat.card ι ^ 2)) b₀
  obtain ⟨W,hw⟩ := N.second D
  exact ⟨J',hJ,D,W,hb,N.append_good D W hn (fun j ↦ (hD j).2),
    hw,fun j ↦ (hD j).1,fun _ hh ↦ N.supplements D W hw ht hh⟩

end FullSystem
end Marking
end BUFM.Primes

end
end


-- Positive.AllChartClear
section



/-! # One marked system over the mixed and common special branches -/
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

variable [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    [CharP (ResidueField O) p]

open Filter
variable {J' : Type u} [Fintype J'] (D₂ : N.Second J') (W₂ : N.G.Run (N.goals D₂))

omit [CharZero O] [CharP (ResidueField O) p] in
theorem extend_all (H : N.FullHypotheses X e χ G gap) (hπ : Irreducible π)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (conn : Connectedness.{u})
    (hW : N.Follows D₂ W₂)
    (hs : ∀ h : ℕ, 0 < h → ∀ᶠ n in atTop, N.Supplement D₂ W₂ n h (2 * Nat.card ι ^ 2))
    (hD : ∀ k, D₂.t k ∈ D₀.region) :
    Admits (N.append D₂ W₂) X e χ G π i j := by
  have hdim := dim_dvr CA hπ
  choose E₁ h₁ using fun k : V.Label ↦ (D₀.D₁ k).extend_clear D₂ W₂ H DP CA norm conn
    (ChartSource.whole (D₀.A₁ k) (D₀.D₁ k).original hdim) hW hs
    (fun l ↦ Set.mem_iInter.mp (hD l).1.1 k)
  obtain ⟨Eχ,hχ⟩ := D₀.Dχ.extend_clear D₂ W₂ H DP CA norm conn
    (ChartSource.whole D₀.Aχ D₀.Dχ.original hdim) hW hs (fun l ↦ (hD l).1.2)
  haveI := field_complete (ResidueField O)
  haveI : Finite (ResidueField (ResidueField O)) :=
    Finite.of_surjective (residue (ResidueField O)) residue_surjective
  choose Ek hk using fun k : V.Label ↦ (D₀.Dk k).extend_clear D₂ W₂ H DP CA norm conn
    (ChartSource.closed (D₀.Ak k) (D₀.Dk k).original k.property.1.2 hπ.maximalIdeal_eq)
    hW hs (fun l ↦ Set.mem_iInter.mp (hD l).2 k)
  exact ⟨V,⟨D₀.A₁,E₁,D₀.Aχ,Eχ,D₀.Ak,Ek,D₀.common⟩,h₁,hχ,hk⟩

end FullSystem
end Marking
end BUFM.Primes

end
end


-- Positive.Admissible
section


/-! # Choice of markings with simultaneous generic separation -/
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

variable [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    [CharP (ResidueField O) p]

variable {W₀ : Set (paired p (tag ρ)).ker}

theorem enlarge (H : N.FullHypotheses X e χ G gap)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u})
    (E : EtaleConstants.{u}) (NN : Normalizations.{u}) (norm : Normalize.{u} p)
    (conn : Connectedness.{u}) (hπ : Irreducible π)
    (LD : Incidence.LocalDimensions.{u}) (J₀ : Arc.NilpotentForm.{u})
    (Th : OldInputs.{u} p) (Prod : DomainProducts.{u})
    (BL : BorelLaws.{u}) (Den : Reduction.EndDensity.{u,u,u}) (a : X.t)
    (hr : Dense W₀) (hn : N.GoodTargets W₀) (i : T) (b₀ : ℕ) :
    ∃ (J' : Type u) (_ : Fintype J') (D₂ : N.Second J') (W₂ : N.G.Run (N.goals D₂)),
      b₀ ≤ Nat.card J' ∧ (N.append D₂ W₂).GoodTargets W₀ ∧
      Admits (N.append D₂ W₂) X e χ G π i H.j := by
  obtain ⟨V,⟨F⟩⟩ := H.full_system DP CA E NN norm conn hπ LD J₀ Th Prod i
  obtain ⟨J',hJ,D₂,W₂,hl,hg,hw,hD,hs⟩ := F.select DP CA BL Den a H.full hr hn b₀
  exact ⟨J',hJ,D₂,W₂,hl,hg,F.extend_all D₂ W₂ H hπ DP CA norm conn hw hs hD⟩

end FullSystem
end Marking
end BUFM.Primes

end
end
