import CoreBatch00374


-- BUFM.CompleteBasis
section


/-! # Passing from a specialization in the basis coordinates to an integral chart point -/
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
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
local notation "𝔸" => MvPowerSeries N.coords Λ
local notation "j₀" => MvPowerSeries.C N.coords Λ

namespace Projection
open Incidence

open BasisSpace
variable {u : Space N X →+* Λ} {Γ : Type u} [CommRing Γ] {v₀ : Space N X →+* Γ}
    {B₁ : X.Frames Γ}

open FlagFamily FlagFamily.Display
variable {w₁ : Ideal (Space N X)}


set_option maxHeartbeats 1450000 in
theorem complete_basis [IsDomain Λ] (hO : Coefficient p O) (CA : CommutativeAlgebra.{u})
    (LD : LocalDimensions.{u}) (h : BasisSpace.Over (W.family S₀) W.old V.first.val u B₀)
    (hs : W.Supported P₀ u B₀) (hw : RingHom.ker u ≤ w₁)
    (hm : ∀ t : Space N X →+* ResidueField V.R, t.comp W.old = residue V.R →
      RingHom.ker (encode u B₀) ≤ RingHom.ker (encode t (selectedBasis V G))) :
    Nonempty (W.TestPoint S₀ P₀ w₁ G) := by
  haveI := V.over.finite
  have hc := W.space_coeff hO CA
  haveI := hc.residue
  obtain ⟨t,ht⟩ := residue_lift (W.old_onto hO CA)
  have hsur : Function.Surjective (t.comp W.old) := by rw [ht]; exact residue_surjective
  have ht' : Function.Surjective ((encode t (selectedBasis V G)).comp MvPolynomial.C) := by
    rw [encode_C]
    exact Function.Surjective.of_comp hsur
  obtain ⟨x⟩ := visit hc CA LD (RingHom.ker_isPrime _) (hm t ht) ht'
  obtain ⟨B,hx,hr,h₀⟩ := x.frames
  have he : RingHom.ker (encode u B₀) =
      RingHom.ker (encode (x.h.comp MvPolynomial.C) B) := by rw [hx,x.kernel]
  refine ⟨{ B := x.B
            coeff := x.coeff
            map := x.h.comp MvPolynomial.C
            frames := B
            size := ?_
            flags := h.same he
            support := hs.transfer he.le
            target := target_residue t ht x.e h₀ hr }⟩
  have h' := congrArg (Ideal.comap MvPolynomial.C) he
  rw [RingHom.comap_ker,RingHom.comap_ker,encode_C,encode_C] at h'
  exact h'.symm.le.trans hw

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.SubchartTest
section


/-! # Specialization on a subchart while retaining the original support -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} 
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} 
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
    [Finite (ResidueField Λ)]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}  {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]
    [IsNoetherianRing (MvPowerSeries N.coords Λ)]
    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {M : Presentation N.words.B.w e₀ ω N.run.seq.kernels N.words.m i}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
local notation "𝔸" => MvPowerSeries N.coords Λ
local notation "j₀" => MvPowerSeries.C N.coords Λ

namespace Projection
open Incidence

namespace Subchart
variable (F : W.Subchart S₀ M l r B₀)
    {Γ : Type u} [CommRing Γ] [IsNoetherianRing Γ] {q : MvPowerSeries N.coords Λ →+* Γ}

open BasisSpace
variable {J₀ : Ideal (MvPowerSeries N.coords Λ)}
    {G₀ : X.Frames (ResidueField V.R)} {w₁ : Ideal (Space N X)}


set_option maxHeartbeats 1300000 in
theorem test (hO : Coefficient p O) (CA : CommutativeAlgebra.{u})
    (LD : LocalDimensions.{u}) (hj : J₀.IsPrime) (hi : M.ideal ≤ J₀)
    (hw : J₀.comap F.pull ≤ w₁) (h : F.Centered J₀ G)
    (hr : ∀ i x, On P₀ (r i x).val) (hb : ∀ k, On P₀ (B₀ k).val) :
    Nonempty (W.TestPoint S₀ P₀ w₁ G) := by
  let q := Ideal.Quotient.mk J₀
  have hq : RingHom.ker q = J₀ := Ideal.mk_ker
  have h₁ : M.ideal ≤ RingHom.ker q := by rwa [hq]
  refine complete_basis hO CA LD (F.over h₁) (F.support h₁ hr hb) ?_ ?_
  · rwa [← RingHom.comap_ker,hq]
  intro t ht
  rw [← F.polynomial_map,← RingHom.comap_ker,hq]
  exact h t ht

end Subchart
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
