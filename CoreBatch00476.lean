import CoreBatch00441


-- BUFM.SupportIncidence
section


/-! # Incidence at a prime of the comparison open from finite levels -/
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
set_option maxHeartbeats 1500000

namespace Projection
open Filter Polynomial
variable {S₂ V₂ κ : Type u} [CommRing S₂] [CommRing V₂] [Algebra S₂ V₂]
    [Fintype κ] [DecidableEq κ]
    [IsLocalRing S₂] [IsNoetherianRing S₂] [IsAdicComplete (maximalIdeal S₂) S₂]
    [Finite (ResidueField S₂)] {I₂ : ℕ → Ideal S₂} {T₂ : Patch.System V₂ κ I₂}
    {B₂ E₂ : ℕ → Type u} [∀ n, CommRing (B₂ n)] {K₂ : Type u} [Field K₂]
    {z₂ : D.Even → V₂} {a₂ : V₂ →+* Space N X}
    {l₂ : O →+* V₂} {p₂ : ι × ι → V₂} {w₂ : X.WeightIndex → V₂}
    {b₂ : N.J → Fin (Fintype.card ι) → V₂}

variable {d₂ : ℕ → ℕ}

variable [Nonempty ι] [Finite Z] [Infinite K₂] [Fintype (Polar.Cells Q)]
    {H₂ : T₂.Family z₂ ι B₂ E₂ K₂}
    (RB : Patch.RestrictedBurnside.{u}) (hc : Coefficient p (Space N X))
    (hf : ∀ i j, Q i j)
    (hd : Diagonal N.run.seq.kernels d₂)
    (C₂ : Coordinates W a₂ l₂ p₂ z₂ w₂ b₂)

include RB hc hf hd C₂


theorem incidence_at [IsAlgClosed D₁]
    (hc' : c ≠ .unramified) (Z₀ : FiniteLevels S₀ c d₂ H₂ l₂ p₂ w₂ b₂)
    (ho : W.omega (RingHom.ker u₁)) (hs : T₂.support a₂ ≤ RingHom.ker u₁) :
    ∃ F₀, BasisSpace.Over (W.family S₀) W.old (V.locus c) u₁ F₀ := by
  have J₂ := on_support hf C₂.trace ho.1.1 hs
  have hk := kills J₂ RB hd H₂ Z₀.lc Z₀.kill
  have he := global_equations hf hk (anchored J₂ C₂.frame Z₀.anchor)
    (marked_on_support J₂ ho.2 hk C₂.mark Z₀.mixed)
  have h₀ := old_locus J₂ H₂ hc he hc' C₂.coeff Z₀.scalar Z₀.typed
  obtain ⟨F₀,hF⟩ := ordinary J₂ H₂ C₂.weight Z₀.weight Z₀.ord ho.1.2
  exact ⟨F₀,over_locus he h₀ hF⟩

theorem incidence (hc' : c ≠ .unramified) (Z₀ : FiniteLevels S₀ c d₂ H₂ l₂ p₂ w₂ b₂)
    (hP : P₀.IsPrime) (ho : W.omega P₀) (hs : T₂.support a₂ ≤ P₀) :
    ∃ (D₁ : Type u) (_ : Field D₁) (u : Space N X →+* D₁) (F₀ : X.Frames D₁),
      RingHom.ker u = P₀ ∧ BasisSpace.Over (W.family S₀) W.old (V.locus c) u F₀ := by
  let k := FractionRing (Space N X ⧸ P₀)
  let u := (algebraMap k (AlgebraicClosure k)).comp (fieldPoint P₀)
  have hu : RingHom.ker u = P₀ := fieldPoint_ker
  rw [← hu] at ho hs
  obtain ⟨F₀,hF⟩ := incidence_at RB hc hf hd C₂ hc' Z₀ ho hs
  exact ⟨_,inferInstance,u,F₀,hu,hF⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.BothSupports
section


/-! # The two incidence implications in the patched module theorem -/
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
set_option maxHeartbeats 1500000

namespace Projection
open Filter Polynomial
variable {S₂ V₂ κ : Type u} [CommRing S₂] [CommRing V₂] [Algebra S₂ V₂]
    [Fintype κ] [DecidableEq κ]
    [IsLocalRing S₂] [IsNoetherianRing S₂] [IsAdicComplete (maximalIdeal S₂) S₂]
    [Finite (ResidueField S₂)] {I₂ : ℕ → Ideal S₂} {T₂ : Patch.System V₂ κ I₂}
    {B₂ E₂ : ℕ → Type u} [∀ n, CommRing (B₂ n)] {K₂ : Type u} [Field K₂]
    {z₂ : D.Even → V₂} {a₂ : V₂ →+* Space N X}
    {l₂ : O →+* V₂} {p₂ : ι × ι → V₂} {w₂ : X.WeightIndex → V₂}
    {b₂ : N.J → Fin (Fintype.card ι) → V₂}

variable {d₂ : ℕ → ℕ}

variable [Nonempty ι] [Finite Z] [Infinite K₂] [Fintype (Polar.Cells Q)]
    {H₂ : T₂.Family z₂ ι B₂ E₂ K₂}
    (RB : Patch.RestrictedBurnside.{u}) (hc : Coefficient p (Space N X))
    (hf : ∀ i j, Q i j)
    (hd : Diagonal N.run.seq.kernels d₂)
    (C₂ : Coordinates W a₂ l₂ p₂ z₂ w₂ b₂)

include RB hc hf hd C₂

variable (Δ₀ : FlagFamily.System p (W.family S₀) W.old)

theorem trivial_support (Z₀ : FiniteLevels S₀ .trivial d₂ H₂ l₂ p₂ w₂ b₂)
    (P₀ : Ideal (Space N X)) (hP : P₀.IsPrime) (ho : W.omega P₀) (hs : T₂.support a₂ ≤ P₀) :
    Δ₀.image V.left ≤ P₀ := by
  obtain ⟨_,_,u,F,hu,hF⟩ := incidence RB hc hf hd C₂ (by intro h; cases h) Z₀ hP ho hs
  exact (Δ₀.left_image hF).trans hu.le

theorem distinct_support (Z₀ : FiniteLevels S₀ .distinct d₂ H₂ l₂ p₂ w₂ b₂)
    (P₀ : Ideal (Space N X)) (hP : P₀.IsPrime) (ho : W.omega P₀) (hs : T₂.support a₂ ≤ P₀) :
    Δ₀.single V.right ≤ P₀ := by
  obtain ⟨_,_,u,F,hu,hF⟩ := incidence RB hc hf hd C₂ (by intro h; cases h) Z₀ hP ho hs
  exact (Δ₀.right_image hF).trans hu.le

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
