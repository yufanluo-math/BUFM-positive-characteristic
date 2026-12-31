import MarkedDisk



/-! # Arithmetic lifts, simultaneously with the limiting group and its two trace tests -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4650000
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
variable {Q : ι → ι → Prop} {e : Symmetry Q Z} {Λ : Type u} [CommRing Λ]
    [IsLocalRing Λ] [IsNoetherianRing Λ] {μ : Z →* Λˣ}
    {Y : OldPoints L.oldGroup e μ}
open Matrix Conormal

open Flags Series Curves Conormal Geometry
namespace Marking.Compatible
variable {N : Marking L p ρ C hS A} (U : Primes.Ground L p ρ) (D : N.Compatible Y)

variable [Fintype (Cells Q)]

variable [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    [CharP (ResidueField Λ) p] [Finite Z]

variable [IsNoetherianRing (MvPowerSeries N.coords Λ)] {r : ℕ} {i : T}
    {B : Presentation N.words.B.w e μ N.run.seq.kernels N.words.m i}


open Incidence Path
variable {X : Type u} [TopologicalSpace X] {x : X}
    {W' : Type u} [CommRing W'] [IsDomain W'] [IsDiscreteValuationRing W']
    [Finite (ResidueField W')] [CharP (ResidueField W') p] {π : W'}
    [IsAdicComplete (Path.ideal π) W']
    {f : MvPowerSeries N.coords Λ →+* W'}
    {ys : Cells Q → N.words.B.U} {a₀ l : ℕ}
local notation "b₁" => MvPowerSeries.C N.coords Λ

include U in
theorem marked_path
    (plan : BlockPlan D.base Y.values N.G.dual.root N.involution)
    (hB : B.AtResidual Y.values (D.bar.comp N.run.v))
    (hy : ∀ k, N.base.q (N.run.v (ys k)) = 1)
    (hp : Irreducible π)
    (ht : B.ideal ≤ RingHom.ker f) {w₀ : W'ˣ}
    (hv : f (B.raw.basisElement ys) = w₀.val * π^a₀)
    {cost n₀ : ℕ} (hc : 4*a₀ ≤ cost)
    (hl : 2*cost < l) (hn : l+cost ≤ n₀) (hr : a₀ < n₀-cost)
    (b : Λ →+* Disk π) (hb : ∀ y, BUFM.Polar.Follows π n₀ (b y) (f (b₁ y))) :
    letI := disk_noetherian hp.ne_zero
    ∃ σ, N.StableAt σ ∧ ∃ β, N.Identifies β ∧ N.TraceAt β ∧
      ∃ g, B.Lifted (N.base.q.comp N.run.v) ys f b a₀ (n₀-cost) g ∧
        OnGroup N Y B β f b (n₀-cost) g := by
  letI := disk_noetherian hp.ne_zero
  letI : Fintype N.letters := Fintype.ofFinite _
  haveI := toward_finite f
  obtain ⟨σ,hσ,_,_,β,⟨hβ,htr⟩,_⟩ := N.marked_group
  have E := D.residual U
  obtain ⟨Y₀⟩ := hB.origin E.lc E.tags E.kernel E.cyclo
  obtain ⟨M',_⟩ := hB.tower D.tower D.uniform
  have he : (D.bar.comp N.run.v N.words.real).tag = N.involution :=
    (E.tags _).trans (D.tower.arch_tag D.uniform)
  have hb' : BlockPlan D.base Y.values N.G.dual.root (D.bar.comp N.run.v N.words.real).tag :=
    he.symm ▸ plan
  let cfg := hB.configuration (D.pairing U) hb'
  obtain ⟨g,hg⟩ := Presentation.global_path M' Y₀ hσ.diagonal cfg hp hy (map_local f)
    ht hv hc hl hn hr b hb
  exact ⟨σ,hσ,β,hβ,htr,g,hg,D.on_marked_group hβ hB hg⟩

end Marking.Compatible
end BUFM.Primes

#print axioms BUFM.Primes.Marking.Compatible.marked_path
