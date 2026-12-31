import CoreBatch10174
import Positive.VisibleFactor
import CoreBatch00121
import CoreBatch10175
import CoreBatch00203
import CoreBatch00739
import Positive.SpecializeForms


-- Positive.ClassicalRow
section



/-! # Passing from the factors at classical level to the CM rows -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}

structure ClassicalRow (B : Primes.Ground L p ρ) (s : GK K →* Point e χ) (S₀ : X.Directions)
    (θ : X.WeightIndex → Oˣ) (η : Ω₀ →* Oˣ) (V₀ : Set (Place K))
    (w : Full X.WeightIndex Ω₀ O p b' →+* F) (r : cmGroup ρ →* Matrix ι ι F) : Prop where
  realization : Nonempty (RealizedPacket L χ V₀ r)
  visible : VisibleFactor s V₀ r
  models : CoefficientModels p O r
  pAdic : ∀ k : X.t, Nonempty (Periods.LocalMatch (S₀ k) θ w
      (fun i t ↦ ⟨k,i,t⟩) (r.comp (cmOld B k)))
  away : ∀ k : X.s, ∀ c : Choice, Assigned (match c with
    | .distinct => η | _ => 1) w → Patch.OldAt r (cmOld B k (X.away k).τ)
      (w.comp (constants _ _ _ p b') ∘ Patch.System.oldRoots (X.V k) c)

variable [T2Space F] [CharZero F] [CharZero K] [Nonempty ι]
    [IsHausdorff (maximalIdeal O) O]

omit [Fintype Ω₀] in
theorem ClassicalRow.constituent (C : Chebotarev K) (h : ExactLift ρ S s f₀)
    (D : ClassicalRow B₀ s S₀ θ η V₀ w r) :
    Constituent B₀ χ S₀ θ η V₀ w r := by
  obtain ⟨Y₀⟩ := D.realization
  exact ⟨Y₀.continuous,D.visible.survival h D.models,Y₀.unramified B₀ C,Y₀.polar,D.pAdic,
    fun k ↦ D.away k .trivial,fun k ↦ D.away k .distinct⟩

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.PacketSpaces
section




/-! # The classical factors suffice for the CM input -/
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

open Spherical
variable {E : Type u} [Field E] [TopologicalSpace E] [Algebra O E]
    {f₀ : R →+* ResidueField O}

variable [Nonempty ι] {r₀ : Reps L ι O} {B₀ : X.Frames O}
    {θ : X.WeightIndex → Oˣ}
set_option maxHeartbeats 5600000

open Control.Cover
variable {κ : Type u} [Fintype κ] [DecidableEq κ]
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq N.J]
    [DecidableEq X.WeightIndex] {u : FixedPlace N → Oˣ}
    {A₀ : FixedPlace N → ℕ → Matrix κ κ O} {η : Ω₀ →* Oˣ}
    {B₁ : Primes.Ground L p ρ} {b' : ℕ}

def PacketSpaces (B : Primes.Ground L p ρ) (s : GK K →* Point e χ)
    (S₀ : X.Directions) (θ : X.WeightIndex → Oˣ)
    (u : FixedPlace N → Oˣ) (A₀ : FixedPlace N → ℕ → Matrix κ κ O) (η : Ω₀ →* Oˣ)
    (K₂ : Type u) [Field K₂] [TopologicalSpace K₂] [Algebra O K₂] (m a b' : ℕ) :=
  InSpaces p a b' X.WeightIndex Ω₀
    (ClassicalRow (F := K₂) (b' := b') B s S₀ θ η (expand S (N.run.y m)))
    (sphericalSites u A₀ m) (markSites N m)

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [CharZero O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O] [CharP (ResidueField O) p] in
theorem PacketSpaces.cm [IsTopologicalRing E] [CharZero E] [T2Space E]
    (h : ExactLift ρ S s f₀) (hC : Chebotarev K)
    (D : PacketSpaces B₁ s S₀ θ u A₀ η E m a b') :
    CMSpaces B₁ χ S₀ θ u A₀ η E m a b' :=
  InSpaces.imp D fun _ _ D' ↦ D'.constituent hC h

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.AutomorphicRow
section



/-! # Separation of the local data from the global localization test -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}

structure AutomorphicRow (B : Primes.Ground L p ρ) (χ : Z →* Oˣ) (S₀ : X.Directions)
    (θ : X.WeightIndex → Oˣ) (η : Ω₀ →* Oˣ) (V₀ : Set (Place K))
    (w : Full X.WeightIndex Ω₀ O p b' →+* F) (r : cmGroup ρ →* Matrix ι ι F) : Prop where
  realization : Nonempty (RealizedPacket L χ V₀ r)
  models : CoefficientModels p O r
  pAdic : ∀ k : X.t, Nonempty (Periods.LocalMatch (S₀ k) θ w
      (fun i t ↦ ⟨k,i,t⟩) (r.comp (cmOld B k)))
  away : ∀ k : X.s, ∀ c : Choice, Assigned (match c with
    | .distinct => η | _ => 1) w → Patch.OldAt r (cmOld B k (X.away k).τ)
      (w.comp (constants _ _ _ p b') ∘ Patch.System.oldRoots (X.V k) c)


omit [Fintype Ω₀] [IsTopologicalRing F] in
theorem AutomorphicRow.retain (A₀ : AutomorphicRow B₀ χ S₀ θ η V₀ w r)
    (s : GK K →* Point e χ) (h : VisibleFactor s V₀ r) : ClassicalRow B₀ s S₀ θ η V₀ w r :=
  ⟨A₀.realization,h,A₀.models,A₀.pAdic,A₀.away⟩

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.InitialSites
section




/-! # The fixed-level operators and labels indexed at enlarged ramification sets -/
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

open Spherical
variable {E : Type u} [Field E] [TopologicalSpace E] [Algebra O E]
    {f₀ : R →+* ResidueField O}

variable {M₁ I₁ : Type u} [AddCommGroup M₁] [Module O M₁] [Fintype I₁] [DecidableEq I₁]
    {b₁ : Basis I₁ O M₁} {V₁ : Set (Place K)} {u : FixedPlace N → Oˣ}
    {A₀ : FixedPlace N → ℕ → Module.End O M₁} {s₁ : cmGroup ρ →* Matrix ι ι E}
    {D₀ c₀ : Module.End O M₁} {ℓ₀ : M₁ →ₗ[O] E}
set_option maxHeartbeats 3800000

variable (Y₀ : InitialLevel N s E)
omit [IsNoetherianRing (MvPowerSeries N.coords O)] [CharZero O] [CharP (ResidueField O) p]
namespace InitialLevel

open Control.Cover

def labels (hV : S ⊆ V₁) : GoodLabels (GoodIndex ρ V₁) O where
  n := Fintype.card ι
  q z := Primes.norm z.z.v
  u := Y₀.u ∘ toFixed N hV
  degree z := z.i
  label := seedLabel s V₁

def raw (hV : S ⊆ V₁) : RawHecke (GoodIndex ρ V₁) O Y₀.M where
  D := Y₀.D
  T := Y₀.A₀ ∘ toFixed N hV
  different z := Y₀.commutes (toFixed N hV z)
  spherical z v := Y₀.resolution.commutes (toFixed N hV z) (toFixed N hV v)

theorem original_cut (h : ExactLift ρ S s f₀) (hV : S ⊆ V₁) (hv : V₁.Finite)
    (B : Primes.Ground L p ρ) (hc : Chebotarev K) :
    (Y₀.raw hV).Selected (Y₀.labels hV) Y₀.b Y₀.projector :=
  Y₀.cut_at h hV hv B hc

variable {κ : Type u} [Fintype κ] [DecidableEq κ]
    (B : Basis κ O (LinearMap.range Y₀.projector))

theorem at_sites (m : ℕ) :
    let h : S ⊆ expand S (N.run.y m) := Set.subset_union_left
    ReadsSites (Y₀.raw h) (Y₀.labels h) GoodIndex.g B
      (sphericalSites Y₀.u (rawFixed B Y₀.A₀) m) := by
  intro h g q u₁ A₁ hs
  obtain ⟨z,hz,rfl,rfl,rfl,rfl⟩ := hs
  let i : GoodIndex ρ (expand S (N.run.y m)) := ⟨z.z,hz,z.element,rfl,1⟩
  exact ⟨i,rfl,rfl,rfl,rfl⟩

end InitialLevel

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.InitialAppearing
section



/-! # The Frobenius labels visible on the upper four-level system -/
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

open Spherical
variable {E : Type u} [Field E] [TopologicalSpace E] [Algebra O E]
    {f₀ : R →+* ResidueField O}

variable {M₁ I₁ : Type u} [AddCommGroup M₁] [Module O M₁] [Fintype I₁] [DecidableEq I₁]
    {b₁ : Basis I₁ O M₁} {V₁ : Set (Place K)} {u : FixedPlace N → Oˣ}
    {A₀ : FixedPlace N → ℕ → Module.End O M₁} {s₁ : cmGroup ρ →* Matrix ι ι E}
    {D₀ c₀ : Module.End O M₁} {ℓ₀ : M₁ →ₗ[O] E}
set_option maxHeartbeats 3800000

variable (Y₀ : InitialLevel N s E)
omit [IsNoetherianRing (MvPowerSeries N.coords O)] [CharZero O] [CharP (ResidueField O) p]
namespace InitialLevel

open Control.Cover
theorem seen_factor {r : cmGroup ρ →* Matrix ι ι E}
    (hV : S ⊆ V₁) (h : Appears (Y₀.labels hV) GoodIndex.g r) :
    VisibleFactor s V₁ r := by
  cases h with
  | @at_level Y T fY dY fT H₀ V₂ α good sat ne =>
    exact .of_level (Pi.basisFun O Y) V₂ H₀.T (Y₀.u ∘ toFixed N hV) α
      (H₀.selected (Y₀.labels hV)) good sat ne

end InitialLevel

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.UncutCM
section


/-! # From the unprojected automorphic tower to the CM specialization -/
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

open Spherical
variable {E : Type u} [Field E] [TopologicalSpace E] [Algebra O E]
    {f₀ : R →+* ResidueField O}

variable [Nonempty ι] {r₀ : Reps L ι O} {B₀ : X.Frames O}
    {θ : X.WeightIndex → Oˣ}
set_option maxHeartbeats 5600000

open Control.Cover
variable {κ : Type u} [Fintype κ] [DecidableEq κ]
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq N.J]
    [DecidableEq X.WeightIndex] {u : FixedPlace N → Oˣ}
    {A₀ : FixedPlace N → ℕ → Matrix κ κ O} {η : Ω₀ →* Oˣ}
    {B₁ : Primes.Ground L p ρ} {b' : ℕ}

variable (Y₀ : InitialLevel N s E) {hc : Chebotarev K}
namespace InitialLevel

def UncutAt (Y₀ : InitialLevel N s E) (B₁ : Primes.Ground L p ρ)
    (S₀ : X.Directions) (θ : X.WeightIndex → Oˣ) (η : Ω₀ →* Oˣ) (m a b' : ℕ) :=
  let h : S ⊆ expand S (N.run.y m) := Set.subset_union_left
  Tower p a b' X.WeightIndex Ω₀ (Y₀.raw h) (Y₀.labels h) GoodIndex.g
    (AutomorphicRow (F := E) (b' := b') B₁ χ S₀ θ η (expand S (N.run.y m)))
    (markSites N m)

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [CharZero O] [CharP (ResidueField O) p] in
theorem from_uncut [IsTopologicalRing E] [T2Space E] [CharZero E]
    (B : Basis κ O (LinearMap.range Y₀.projector)) (h : ExactLift ρ S s f₀)
    (hc : Chebotarev K) (ha : 0 < a) (h₀ : Y₀.UncutAt B₁ S₀ θ η m a b') :
    CMSpaces B₁ χ S₀ θ Y₀.u (rawFixed B Y₀.A₀) η E m a b' := by
  have hu : S ⊆ expand S (N.run.y m) := Set.subset_union_left
  have hv : (expand S (N.run.y m)).Finite := hS.union (Set.finite_range _)
  have hm := Y₀.original_cut h hu hv B₁ hc
  have hs := Tower.spaces h₀ ha hm (Y₀.at_sites B m)
  apply PacketSpaces.cm (s := s) h hc
  exact InSpaces.imp hs fun _ _ v ↦ v.1.retain s (Y₀.seen_factor hu v.2)

end InitialLevel

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.UnprojectedLevels
section


/-! # Recovery of the fixed basis and the finite-level input -/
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

open Spherical
variable {E : Type u} [Field E] [TopologicalSpace E] [Algebra O E]
    {f₀ : R →+* ResidueField O}

variable [Nonempty ι] {r₀ : Reps L ι O} {B₀ : X.Frames O}
    {θ : X.WeightIndex → Oˣ}
set_option maxHeartbeats 5600000
structure UnprojectedLevels (N : Marking L p ρ C hS A) (B : Primes.Ground L p ρ)
    [DecidableEq N.J] [DecidableEq X.WeightIndex] (s : GK K →* Point e χ)
    (S₀ : X.Directions) (θ : X.WeightIndex → Oˣ) where
  [top : TopologicalSpace O]
  [compact : CompactSpace O]
  [t2 : T2Space O]
  [ring : IsTopologicalRing O]
  powers : CofinalPowers O
  K₂ : Type u
  [field : Field K₂]
  [closed : IsAlgClosed K₂]
  [zero : CharZero K₂]
  [top' : TopologicalSpace K₂]
  [ring' : IsTopologicalRing K₂]
  [t2' : T2Space K₂]
  [algebra : Algebra O K₂]
  embeds : Function.Injective (algebraMap O K₂)
  cont : Continuous (algebraMap O K₂)
  base : InitialLevel N s K₂
  Ω : Type u
  [group : CommGroup Ω]
  [finite : Fintype Ω]
  exponent : ∀ t : Ω, ∃ n : ℕ, t^(p^n) = 1
  η : Ω →* Oˣ
  u₀ : ℕ
  levels : ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, AtDepth N m a u₀ →
    base.UncutAt B S₀ θ η m a b'

attribute [instance] UnprojectedLevels.field UnprojectedLevels.closed UnprojectedLevels.zero
  UnprojectedLevels.top' UnprojectedLevels.ring' UnprojectedLevels.t2' UnprojectedLevels.algebra
  UnprojectedLevels.group UnprojectedLevels.finite


omit [IsNoetherianRing (MvPowerSeries N.coords O)] [CharZero O] [CharP (ResidueField O) p] in
theorem UnprojectedLevels.cut [DecidableEq N.J] [DecidableEq X.WeightIndex]
    {B₁ : Primes.Ground L p ρ} (D₁ : UnprojectedLevels N B₁ s S₀ θ)
    (hs : ExactLift ρ S s f₀) : Nonempty (FiniteLevelsAt N B₁ s S₀ θ) := by
  classical
  letI := D₁.top
  haveI := D₁.compact
  haveI := D₁.t2
  haveI := D₁.ring
  haveI := Module.Free.of_basis D₁.base.b
  haveI := Module.Finite.of_basis D₁.base.b
  let J₁ := Module.Free.ChooseBasisIndex O (LinearMap.range D₁.base.projector)
  let b₁ := Module.Free.chooseBasis O (LinearMap.range D₁.base.projector)
  haveI : Fintype J₁ := Fintype.ofFinite J₁
  exact ⟨{ powers := D₁.powers
           K₂ := D₁.K₂
           embeds := D₁.embeds
           cont := D₁.cont
           base := D₁.base.base
           κ := J₁
           basis := b₁
           Ω := D₁.Ω
           exponent := D₁.exponent
           η := D₁.η
           u₀ := D₁.u₀
           levels := fun a b ha hb m hm ↦
             D₁.base.from_uncut b₁ hs C.cheb ha (D₁.levels a b ha hb m hm) }⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.AdelicData
section



/-! # Unprojected automorphic data over the base field -/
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

open Primes.Marking.Ambient.Projection
variable (E : Arithmetic.{u}) (H : Primes.Ground U p ρ) (R : OrdinaryData U p ρ)
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 240000

structure AdelicData (E : Arithmetic.{u}) (H : Primes.Ground U p ρ)
    (R : OrdinaryData U p ρ) : Prop where
  tame : ∀ k : R.X.t, ∀ x : U.oldGroup k, digit K p x.val = 1
  order : ∀ k : R.X.t, ∃ a, (R.X.ord k).q ∣ p^a
  spaces : ∃ (A : Set ℕ) (_ : DecidableEq R.X.WeightIndex) (θ : R.X.WeightIndex → R.ring.Dˣ),
    A.Finite ∧ (∀ i, prescribed R.initial.S₀ R.initial.r R.initial.B i = (θ i).val) ∧
      ∀ N : Marking U p ρ (E.primes K p) R.finite A,
        ∃ _ : DecidableEq N.J,
          Nonempty (UnprojectedLevels N H R.initial.s R.initial.S₀ θ)

omit [Fintype (Cells (parts (O := ω) P))] [IsNoetherianRing D] [Finite Z] in
theorem AdelicData.localize (a : AdelicData E H R) [Nonempty ι] :
    ClassicalData E H R := by
  obtain ⟨A,hd,θ,hA,hw,h⟩ := a.spaces
  refine ⟨a.tame,a.order,A,hd,θ,hA,hw,?_⟩
  intro N
  obtain ⟨hN,⟨B⟩⟩ := h N
  exact ⟨hN,B.cut R.initial.lift⟩

end BUFM.PositiveBG

end
end


-- Positive.FieldForms
section



/-! # The remaining adelic construction with canonical unit parameters -/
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

structure Forms (E : Arithmetic.{u}) (a : FieldLevel H) : Prop where
  unit : ∀ i : a.X.t, ∀ x : U.oldGroup i, digit K p x.val = 1
  levels : ∃ (A : Set ℕ) (_ : DecidableEq a.X.WeightIndex), A.Finite ∧
    ∀ N : Marking U p ρ (E.primes K p) (finite U) A,
      ∃ _ : DecidableEq N.J, Nonempty (UnprojectedLevels N H a.t a.S₀ a.θ)

variable [Nonempty ι]
omit [Finite Z] in
theorem adelic (E : Arithmetic.{u}) (L : ResidualLattice U p ρ) (h : ContainsP S p)
    (w : Forms E a) : AdelicData E H (a.data E L h) := by
  obtain ⟨A,hd,hA,hw⟩ := w.levels
  exact ⟨w.unit,a.flags.order,A,hd,a.θ,hA,fun _ ↦ rfl,hw⟩

end FieldLevel
end BUFM.PositiveBG

end
end


-- Positive.AdelicSpecialization
section



/-! # Arithmetic specialization from the raw finite-level data -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}
    {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] {V' : FieldView A K}
    (B : CMStep D.j (D.conjugate c) W V' X)

variable [Fintype T] [Subsingleton O]

omit [NumberField M] in
theorem of_adelic (E : Arithmetic.{u}) (hn : 2 ≤ n) (ho : Nonempty O ↔ p = 2)
    (hI : FullInertia F p) (L : Compatible Y B)
    (R : OrdinaryData X p (result Y B))
    (h : ∀ H : Primes.Ground X p (result Y B), AdelicData E H R) :
    Realized E Y := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : Nonempty D.JAny := ⟨QuotientGroup.mk 1⟩
  exact Y.of_forms B E hn ho hI L R (fun H ↦ (h H).localize E H R)

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CMToField
section



/-! # Recovery of the field level with matrices on each positive decomposition group -/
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

variable {E M : Type u} [Field E] [NumberField E] [Algebra K E] {V : FieldView K E}
    [Field M] [NumberField M] [Algebra M E] {Y : FieldView M E} {h : PositiveField V ρ}

namespace CMChoice
variable (a : CMChoice H h Y)

abbrev extensionSet := GK K →* Point (Pairing.entire d) (tameCharacter a.f ν)

def t : a.extensionSet := (a.lattice.extend H).choose

omit [Fintype (Cells (parts (O := ω) P))] [IsNoetherianRing D] [Finite Z] [NumberField M] in
theorem matching : CMExtension U ρ a.onCM a.J a.t :=
  (a.lattice.extend H).choose_spec.choose_spec

omit [Fintype (Cells (parts (O := ω) P))] [IsNoetherianRing D] [Finite Z] [NumberField M] in
theorem lift : ExactLift ρ S a.t a.f :=
  (a.lattice.extend H).choose_spec.choose

def level : FieldLevel H where
  O := a.O
  f := a.f
  large := a.large
  b := a.b
  X := a.X
  positions := a.positions
  degrees := a.degrees
  S₀ := a.S₀
  t := a.t
  lift := a.lift
  before := a.before.initial h H a.matching a.lift
  B := a.B
  flags := a.flags.transfer H a.matching a.lift

omit [Fintype (Cells (parts (O := ω) P))] [IsNoetherianRing D] [Finite Z] in
theorem weights (i : a.X.WeightIndex) :
    (a.level.θ i).val = prescribed a.S₀ (atPositive H a.onCM) a.B i := by
  change prescribed a.S₀ (initialLocal H a.lift) a.B i = _
  rw [a.matching.at_places H a.lift]

end CMChoice
end BUFM.PositiveBG

end
end


-- Positive.FieldSpecialization
section



/-! # Specialization from the original auxiliary and local parameter data -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}
    {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] {V' : FieldView A K}
    (B : CMStep D.j (D.conjugate c) W V' X)

variable [Fintype T] [Subsingleton O]

omit [NumberField M] in
theorem of_field_level (E : Arithmetic.{u}) (hn : 2 ≤ n) (ho : Nonempty O ↔ p = 2)
    (hI : FullInertia F p) (L : Compatible Y B)
    (h : ∀ H : Primes.Ground X p (result Y B), ∃ a : FieldLevel H, a.Forms E) :
    Realized E Y := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : Nonempty D.JAny := ⟨QuotientGroup.mk 1⟩
  have H := Y.lattice B hn ho hI L
  have hp := L.localChoice.contains Y.prior.places
  obtain ⟨a,ha⟩ := h H.point
  exact Y.of_adelic B E hn ho hI L (a.data E H hp) (fun _ ↦ a.adelic E H hp ha)

end BUFM.Reduction.InductionDomain.LaunchAny

end
end
