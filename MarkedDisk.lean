import SingleMarkedGroup
import CoreBatch10515
import CoreBatch00117





/-! # Disk families on the marked arithmetic group -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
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

open Presentation
variable {β : N.limitGroup →* N.M.G}

def OnGroup (N : Marking L p ρ C hS A) [IsNoetherianRing (MvPowerSeries N.coords Λ)]
    (Y : OldPoints L.oldGroup e μ)
    (B : Presentation N.words.B.w e μ N.run.seq.kernels N.words.m i)
    (β : N.limitGroup →* N.M.G) (f : MvPowerSeries N.coords Λ →+* W')
    [IsNoetherianRing (Disk π)] (b : Λ →+* Disk π)
    (l : ℕ) (g : MvPowerSeries N.coords Λ →+* Disk π) : Prop :=
  ∃ (r : N.limitGroup →* Point e (induced b μ)), ∃ W a,
    B.raw.Realizes (limit N.run.seq.kernels) N.words.m i B.old f b l r W a ∧
    (∀ u, (r (N.toLimit u)).mat.val = g.mapMatrix (B.raw.t u).mat.val) ∧
    (∀ j, Commute (r (N.toLimit (N.words.m.frob j))) (r (N.toLimit (N.words.m.inertia j)))) ∧
    (∀ t, ∃ δ : L.oldGroup t →* N.limitGroup,
      Continuous δ ∧ (∀ x, β (δ x) = N.M.π x.val) ∧
      ∀ x, r (δ x) = W t * Point.map e b (μ := induced b μ) (fun _ ↦ rfl) (Y.t t x) * (W t)⁻¹) ∧
    ∀ (R' : Type u) [CommRing R'] (φ : Disk π →+* R'), IsUnit (φ (Path.scalar π π)) →
      Submodule.span R' (Set.range fun x : (N.base.q.comp β).ker ↦ φ.mapMatrix (r x.val).mat.val) =
        supported Q R'

theorem on_marked_group [IsNoetherianRing (Disk π)] (hid : N.Identifies β)
    (hB : B.AtResidual Y.values (D.bar.comp N.run.v))
    {b : Λ →+* Disk π} {g : MvPowerSeries N.coords Λ →+* Disk π}
    (hg : B.Lifted (N.base.q.comp N.run.v) ys f b a₀ l g) :
    OnGroup N Y B β f b l g := by
  obtain ⟨r,W,a,h,hmat,hsp⟩ := hg.family
  have hlocal : LocalOver b₁ B.old b
      (changeValues (ν' := induced b μ) b (fun _ ↦ rfl) Y.values) := by
    rw [hB.1]
    refine ⟨fun _ _ ↦ rfl, fun t x j k z hz ↦ ?_⟩
    change b₁ z = b₁ ((Y.t t x).mat.val j k) at hz
    have h' := congrArg (MvPowerSeries.constantCoeff N.coords Λ) hz
    rw [MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_C] at h'
    exact congrArg b h'.symm
  refine ⟨r,W,a,h,hmat,fun j ↦ (hid.commutes j).map r,?_,?_⟩
  · intro t
    obtain ⟨δ,⟨hc,hw,he⟩,_⟩ := hid.old t
    exact ⟨δ,hc,he,fun x ↦ (congrArg r (hw x)).trans (h.at_old _ hlocal t x)⟩
  · intro R' _ φ hφ
    have hs := hsp R' φ hφ
    unfold imagesOver at hs
    rw [← hid.subgroup]
    exact hs

end Marking.Compatible
end BUFM.Primes

#print axioms BUFM.Primes.Marking.Compatible.on_marked_group

