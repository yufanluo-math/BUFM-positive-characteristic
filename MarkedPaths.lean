import MarkedPath



/-! # Consecutive disks on the same arithmetic group -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 7400000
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
theorem marked_paths (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (plan : BlockPlan D.base Y.values N.G.dual.root N.involution)
    (hloc : NormalLocal Λ) (hr : ringKrullDim Λ = r)
    (hB : B.AtResidual Y.values (D.bar.comp N.run.v)) (V : Neighborhood x B.ideal)
    (hy : ∀ k, N.base.q (N.run.v (ys k)) = 1)
    (hp : Irreducible π) (hl : a₀*4 < l)
    (ht : B.ideal ≤ RingHom.ker f) {w₀ : W'ˣ}
    (hv : f (B.raw.basisElement ys) = w₀.val * π^a₀)
    {t : Λ →+* W'} (b : Two π (l+a₀*4) (f.comp b₁) t) :
    letI := disk_noetherian hp.ne_zero
    ∃ σ, N.StableAt σ ∧ ∃ β, N.Identifies β ∧ N.TraceAt β ∧
      ∃ g₁ g₂, B.Lifted (N.base.q.comp N.run.v) ys f b.first a₀ l g₁ ∧
        B.Lifted (N.base.q.comp N.run.v) ys (endValue g₁) b.second a₀ l g₂ ∧
        OnGroup N Y B β f b.first l g₁ ∧ OnGroup N Y B β (endValue g₁) b.second l g₂ ∧
        (∀ y, evaluate π 0 (g₂ y) = evaluate π 1 (g₁ y)) ∧
        (∀ y, π^l ∣ endValue g₂ y - f y) ∧
        (∃ w : W'ˣ, endValue g₂ (B.raw.basisElement ys) = w.val * π ^ a₀) ∧
        ∃ hg : B.ideal ≤ RingHom.ker (endValue g₂),
          Ideal.map (endValue g₂) (maximalIdeal _) ≤ maximalIdeal W' ∧
          (endValue g₂).comp b₁ = t ∧
          Move (Formal.image V f ht) (Formal.image V (endValue g₂) hg) ∧
          UniqueAt (Formal.image V (endValue g₂) hg) := by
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
  haveI := residue_series (τ := N.coords) (Λ := Λ)
  have hnorm (I : Ideal (MvPowerSeries N.coords Λ)) [I.IsPrime] (hq : B.ideal ≤ I)
      (hn : B.raw.basisElement ys ∉ I) : NormalLocal (layer B.ideal I) := by
    obtain ⟨_,_,_,hg⟩ := Presentation.regular M' Y₀ hσ.diagonal (sharp := true)
      (fun _ ↦ ⟨cfg⟩) CA norm hr hq ⟨ys,hy,hn⟩
    exact (hg rfl).2.2.1 hloc
  obtain ⟨g₁,g₂,h₁,h₂,hmatch,hfollow,hunit,hg,hlocal,hend,hmove,hunique⟩ :=
    Presentation.consecutive_paths M' Y₀ hσ.diagonal cfg V hp
      (fun I _ hq hn ↦ (hnorm I hq hn).2.1) hl hy (map_local f) ht hv b
  exact ⟨σ,hσ,β,hβ,htr,g₁,g₂,h₁,h₂,D.on_marked_group hβ hB h₁,
    D.on_marked_group hβ hB h₂,hmatch,hfollow,hunit,hg,hlocal,RingHom.ext hend,hmove,hunique⟩

end Marking.Compatible
end BUFM.Primes

#print axioms BUFM.Primes.Marking.Compatible.marked_paths
