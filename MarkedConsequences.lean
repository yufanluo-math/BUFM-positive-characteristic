import CoreBatch00109
import CoreBatch00441
import SingleMarkedGroup





/-! # Three consequences of the common marking for Galois specialization -/
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
open Pattern IsLocalRing Matrix Topology
universe u
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {ι Z T : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {A : Set ℕ}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {L : Catalogue S T} {ρ : GK K →* Point d ν}
    [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {ω : Z →* Λˣ}
open Catalogue Catalogue.FullSpace Presentation
namespace Marking
variable (N : Marking L p ρ C hS A) {t : GK K →* Point e ω}
    {v : N.M.G →* Point e ω}
set_option maxHeartbeats 1700000


theorem words_onto_marked : Function.Surjective N.run.v := by
  obtain ⟨σ,hs,_,_,β,⟨hβ,_⟩,_⟩ := N.marked_group
  intro y
  obtain ⟨x,rfl⟩ := hβ.onto y
  obtain ⟨u,rfl⟩ := hs.quotient.surjective x
  exact ⟨u,(hβ.induced u).symm⟩

theorem limit_le_marked : limit N.run.seq.kernels ≤ N.run.v.ker := by
  obtain ⟨σ,_,_,_,β,⟨hβ,_⟩,_⟩ := N.marked_group
  intro x hx
  have he : N.toLimit x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
  exact (hβ.induced x).symm.trans ((congrArg β he).trans (map_one _))

end Marking
end BUFM.Primes

namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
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

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 2050000

theorem from_commute {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {a b : G}
    (h : Commute (QuotientGroup.mk' H a) (QuotientGroup.mk' H b)) :
    a * b * (b * a)⁻¹ ∈ H := by
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' H _ = 1
  rw [map_mul,map_inv,map_mul,map_mul,h.eq,mul_inv_cancel]

theorem marked_commutator_on_group (D : N.Ambient e χ j i) (k : N.J) :
    ((D.atFrob k * D.atInertia k) * (D.atInertia k * D.atFrob k)⁻¹).val ∈
      limit N.run.seq.kernels := by
  obtain ⟨σ,_,_,_,β,⟨hβ,_⟩,_⟩ := N.marked_group
  exact from_commute (hβ.commutes k)

end Ambient
end Marking
end BUFM.Primes

#print axioms BUFM.Primes.Marking.words_onto_marked
#print axioms BUFM.Primes.Marking.limit_le_marked
#print axioms BUFM.Primes.Marking.Ambient.marked_commutator_on_group

