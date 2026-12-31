import CoreBatch10213
import CoreBatch10212
import CoreBatch00283


-- Positive.InitialAtCosets
section



/-! # The initial level on an actual space of functions on double cosets -/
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

def initial_at_cosets [Nonempty ι] (B : Primes.Ground L p ρ) (hc : Chebotarev K)
    (hf : Function.Injective (algebraMap O E))
    (hF : Formulas R₀ P₁ H₁) (h : InitialEigen R₀ P₁ u s E)
    (hd : ∀ x, (∀ i, V₁ i x = 0) → x = 0)
    (ht : ∀ z i j x, V₁ i (H₁.T z j x) = α z i j • V₁ i x)
    (ha : ∀ i, Nonempty (RealizedPacket L χ S (r i)))
    (hm : ∀ i, CoefficientModels p O (r i))
    (hs : ∀ z i, Parameter (Primes.norm z.z.v) (r i z.element)
      (α z i) (algebraMap O E (u z).val)) : InitialLevel N s E where
  M := X₁ → O
  I := X₁
  b := Pi.basisFun O X₁
  D := H₁.D
  A₀ := H₁.T
  u := u
  commutes := H₁.different
  resolution := resolve_initial B hc hd ht ha hm hs
  survives := fun _ h₀ ↦ h.survives hf hF h₀


end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.TowersAtCosets
section




/-! # Specifying the higher levels independently of the initial idempotent -/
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

def coset_labels {V : Set (Place K)} (h : S ⊆ V) (u : FixedPlace N → Oˣ)
    (s : GK K →* Point e χ) : GoodLabels (GoodIndex ρ V) O where
  n := Fintype.card ι
  q z := Primes.norm z.z.v
  u := u ∘ toFixed N h
  degree z := z.i
  label := seedLabel s V

def CosetTowers (R₀ : Representatives A₁ (FixedPlace N)) (P₁ : Adeles.Level A₁ X₁)
    (u : FixedPlace N → Oˣ) (s : GK K →* Point e χ) (E : Type u)
    [Field E] [TopologicalSpace E] [Algebra O E] [IsTopologicalRing E]
    (B₁ : Primes.Ground L p ρ) (S₀ : X.Directions) (θ : X.WeightIndex → Oˣ)
    (η : Ω₀ →* Oˣ) (u₀ : ℕ) : Prop :=
  ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, AtDepth N m a u₀ →
    let h : S ⊆ expand S (N.run.y m) := Set.subset_union_left
    ∀ H : RawHecke (GoodIndex ρ (expand S (N.run.y m))) O (X₁ → O),
      Formulas (R₀.reindex (toFixed N h)) P₁ H →
      Tower p a b' X.WeightIndex Ω₀ H (coset_labels h u s) GoodIndex.g
        (AutomorphicRow (F := E) (b' := b') B₁ χ S₀ θ η (expand S (N.run.y m)))
        (markSites N m)


end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.FromCosetTowers
section


/-! # From the double coset spaces to the descent and localization argument -/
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
    [IsAlgClosed E]

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [CharZero O] [CharP (ResidueField O) p] in
theorem from_cosets (hc : Chebotarev K) (hp : CofinalPowers O)
    (hf : Function.Injective (algebraMap O E)) (hu : Continuous (algebraMap O E))
    (hΩ : ∀ x : Ω₀, ∃ n : ℕ, x^(p^n) = 1)
    (h : InitialEigen R₀ P₁ u s E) (he : Effective R₀ P₁) (hg : R₀.Disjoint)
    (hd : ∀ x, (∀ i, V₁ i x = 0) → x = 0)
    (ht : ∀ z i j x, V₁ i ((R₀.good z j).op P₁ x) = α z i j • V₁ i x)
    (ha : ∀ i, Nonempty (RealizedPacket L χ S (r i)))
    (hm : ∀ i, CoefficientModels p O (r i))
    (hs : ∀ z i, Parameter (Primes.norm z.z.v) (r i z.element)
      (α z i) (algebraMap O E (u z).val))
    {u₀ : ℕ} (hT : CosetTowers R₀ P₁ u s E B₁ S₀ θ η u₀) :
    Nonempty (UnprojectedLevels N B₁ s S₀ θ) := by
  obtain ⟨H,hF,hH⟩ := he.operators hg hd ht
  refine ⟨{ powers := hp
            K₂ := E
            embeds := hf
            cont := hu
            base := initial_at_cosets B₁ hc hf hF h hd hH ha hm hs
            Ω := Ω₀
            exponent := hΩ
            η := η
            u₀ := u₀
            levels := ?_ }⟩
  intro a b' ha hb m hd
  exact hT a b' ha hb m hd _ (hF.reindex (toFixed N Set.subset_union_left))


end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
