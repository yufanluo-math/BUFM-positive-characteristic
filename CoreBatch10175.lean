import CoreBatch10156
import CoreBatch00121
import CoreBatch00112
import CoreBatch00733


-- Positive.OmitGoodPrimes
section


/-! # The original ordinary localization is unchanged when finitely many sites are removed -/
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

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [CharZero O] [CharP (ResidueField O) p] in
theorem FullResolution.omit_good (D : FullResolution A₀ u E)
    (h : ExactLift ρ S s f₀) (hV : S ⊆ V₁) (hv : V₁.Finite)
    (B : Primes.Ground L p ρ) (hc : Chebotarev K)
    (h₀ : Retained (maximalIdeal O) b₁ D₀ (coeffAt (Set.Subset.refl S) A₀ u)
      (seedLabel s S) c₀) :
    Retained (maximalIdeal O) b₁ D₀ (coeffAt hV A₀ u) (seedLabel s V₁) c₀ := by
  obtain ⟨P₁,E₁,hP,hE,he⟩ := h₀.witness
  let i₀ : GoodIndex ρ V₁ → GoodIndex ρ S := fun i ↦
    ⟨i.z,fun hm ↦ i.outside (hV hm),i.g,i.lift,i.i⟩
  have hT : ∀ i j x, coeffAt hV A₀ u i (coeffAt hV A₀ u j x) =
      coeffAt hV A₀ u j (coeffAt hV A₀ u i x) :=
    fun i j x ↦ hP.commute (i₀ i) (i₀ j) x
  haveI := Module.Finite.of_basis b₁
  haveI : Finite (O ⧸ maximalIdeal O) := inferInstanceAs (Finite (ResidueField O))
  obtain ⟨P₂,hQ⟩ := spherical_cut (IsNoetherian.noetherian (maximalIdeal O))
    b₁ (seedLabel s V₁) hT
  have heq := (D.rows h b₁ hV).projections B hc hS hv hP hQ
  rw [heq] at he
  exact ⟨fun i ↦ h₀.commutes (i₀ i),P₂,E₁,hQ,hE,he⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.InitialLevel
section


/-! # Data at hyperspecial auxiliary level before localization -/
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

structure InitialLevel (N : Marking L p ρ C hS A) (s : GK K →* Point e χ)
    (E : Type u) [Field E] [TopologicalSpace E] [Algebra O E] where
  M : Type u
  [group : AddCommGroup M]
  [modO : Module O M]
  I : Type u
  [fin : Fintype I]
  [dec : DecidableEq I]
  b : Basis I O M
  D : Module.End O M
  A₀ : FixedPlace N → ℕ → Module.End O M
  u : FixedPlace N → Oˣ
  commutes : ∀ i j x, D (A₀ i j x) = A₀ i j (D x)
  resolution : FullResolution A₀ u E
  survives : ∀ c, Retained (maximalIdeal O) b D (coeffAt (Set.Subset.refl S) A₀ u)
    (seedLabel s S) c → ∃ y : M, y ≠ 0 ∧ c y = y ∧
      ∀ i : FixedPlace N, (u i).val • A₀ i 1 y = (s i.z.φ⁻¹).mat.val.trace • y

attribute [instance] InitialLevel.group InitialLevel.modO InitialLevel.fin InitialLevel.dec

variable (Y₀ : InitialLevel N s E)

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [CharZero O] [CharP (ResidueField O) p] in
theorem InitialLevel.exists_cut :
    ∃ c, Retained (maximalIdeal O) Y₀.b Y₀.D (coeffAt (Set.Subset.refl S) Y₀.A₀ Y₀.u)
      (seedLabel s S) c := by
  haveI := Module.Finite.of_basis Y₀.b
  haveI : Finite (O ⧸ maximalIdeal O) := inferInstanceAs (Finite (ResidueField O))
  apply retained (IsNoetherian.noetherian (maximalIdeal O))
  · intro i x
    exact coefficient_morphism (Y₀.commutes (toFixed N (Set.Subset.refl S) i)) _ _ _ _ x
  intro i j x
  let y := toFixed N (Set.Subset.refl S)
  exact commute_coefficient (Y₀.resolution.commutes (y i) (y j)) _ _ _ _ _ _ _ x

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.InitialCut
section


/-! # The localized ordinary idempotent at fixed level -/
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

def projector := Y₀.exists_cut.choose

theorem cut :
    Retained (maximalIdeal O) Y₀.b Y₀.D (coeffAt (Set.Subset.refl S) Y₀.A₀ Y₀.u)
      (seedLabel s S) Y₀.projector := Y₀.exists_cut.choose_spec

theorem cut_at (h : ExactLift ρ S s f₀) (hV : S ⊆ V₁) (hv : V₁.Finite)
    (B : Primes.Ground L p ρ) (hc : Chebotarev K) :
    Retained (maximalIdeal O) Y₀.b Y₀.D (coeffAt hV Y₀.A₀ Y₀.u)
      (seedLabel s V₁) Y₀.projector :=
  Y₀.resolution.omit_good h hV hv B hc Y₀.cut

theorem stable (i : FixedPlace N) (j : ℕ) (x : Y₀.M) :
    Y₀.A₀ i j (Y₀.projector x) = Y₀.projector (Y₀.A₀ i j x) := by
  apply Y₀.cut.natural Y₀.cut (Y₀.A₀ i j) (fun t ↦ (Y₀.commutes _ _ t).symm) _ x
  intro k t
  exact coefficient_morphism (fun l ↦ Y₀.resolution.commutes i
    (toFixed N (Set.Subset.refl S) k) j l) _ _ _ _ t

abbrev Seen := {D : SphericalRow Y₀.A₀ Y₀.u E //
    ∃ t : LinearMap.range Y₀.projector, D.ℓ t.val ≠ 0}

def evaluate (i : Y₀.Seen) : LinearMap.range Y₀.projector →ₗ[O] (PUnit.{u+1} → E) :=
  LinearMap.pi fun _ ↦ i.val.ℓ.comp (LinearMap.range Y₀.projector).subtype

theorem scalar (z : FixedPlace N) (i : Y₀.Seen) (j : ℕ) (x : LinearMap.range Y₀.projector) :
    Y₀.evaluate i (push Y₀.projector (Y₀.A₀ z j) x) = i.val.α z j • Y₀.evaluate i x := by
  funext _
  change i.val.ℓ (Y₀.projector (Y₀.A₀ z j x.val)) = i.val.α z j * i.val.ℓ x.val
  rw [← Y₀.stable,Y₀.cut.idem.fixed,i.val.scalar]

end InitialLevel

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.InitialModules
section


/-! # Recovering the initial eigenvector and all surviving coordinates -/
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

theorem visible (i : Y₀.Seen) : ∃ x, Y₀.evaluate i x ≠ 0 := by
  obtain ⟨x,hx⟩ := i.property
  exact ⟨x,fun he ↦ hx (congrFun he PUnit.unit)⟩

theorem detects (x : LinearMap.range Y₀.projector)
    (hx : ∀ i, Y₀.evaluate i x = 0) : x = 0 := by
  apply Subtype.ext
  change x.val = 0
  by_contra hn
  obtain ⟨i,hi⟩ := Y₀.resolution _ hn
  exact hi (congrFun (hx ⟨i,x,hi⟩) PUnit.unit)

def base : BaseForms N s E where
  M := Y₀.M
  I := Y₀.I
  b := Y₀.b
  D := Y₀.D
  A₀ := Y₀.A₀
  u := Y₀.u
  c := Y₀.projector
  cut := Y₀.cut
  survives := Y₀.survives _ Y₀.cut
  J := Y₀.Seen
  T _ := PUnit
  V := Y₀.evaluate
  r i := i.val.r
  α z i := i.val.α z
  visible := Y₀.visible
  detects := Y₀.detects
  models i := i.val.models
  unramified i := i.val.unramified
  continuous i := i.val.continuous
  scalar := Y₀.scalar
  parameter z i := i.val.satake z

end InitialLevel

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.OriginalModels
section


/-! # Realization of the fixed-level rows and their integral models -/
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

variable (A₁ : BaseForms N s E)

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [Finite (ResidueField O)] 
    [IsAdicComplete (maximalIdeal O) O] [CharZero O] [CharP (ResidueField O) p] in
theorem BaseForms.original (h : v.comp N.M.π = s) :
    OriginalForm A₁.b A₁.D A₁.A₀ A₁.u (initialMatrix v) A₁.c := by
  refine ⟨?_,?_⟩
  · rw [seed_label h]
    exact A₁.cut
  obtain ⟨y,hy,hc,ht⟩ := A₁.survives
  refine ⟨y,hy,hc,fun i ↦ ?_⟩
  rw [initial_fixed h]
  exact ht i

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [Finite (ResidueField O)] 
    [IsAdicComplete (maximalIdeal O) O] [CharZero O] [CharP (ResidueField O) p] in
theorem BaseForms.components (h : v.comp N.M.π = s) (hs : ExactLift ρ S s f₀) :
    OriginalComponents A₁.b A₁.A₀ A₁.u (initialMatrix v) A₁.V A₁.r A₁.α := by
  refine ⟨A₁.visible,A₁.detects,?_,A₁.unramified,A₁.continuous,A₁.scalar,A₁.parameter⟩
  intro i
  rw [seed_label h]
  exact coordinates hs (A₁.models i) A₁.b (A₁.V i) S

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.ClassicalLevels
section


/-! # The fixed space and the family of finite levels before passing to trace matrices -/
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

structure FiniteLevelsAt (N : Marking L p ρ C hS A) (B : Primes.Ground L p ρ)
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
  base : BaseForms N s K₂
  κ : Type u
  [fin : Fintype κ]
  [dec : DecidableEq κ]
  basis : Basis κ O (LinearMap.range base.c)
  Ω : Type u
  [group : CommGroup Ω]
  [finite : Fintype Ω]
  exponent : ∀ t : Ω, ∃ n : ℕ, t^(p^n) = 1
  η : Ω →* Oˣ
  u₀ : ℕ
  levels : ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, AtDepth N m a u₀ →
    CMSpaces B χ S₀ θ base.u (rawFixed basis base.A₀) η K₂ m a b'

attribute [instance] FiniteLevelsAt.field FiniteLevelsAt.closed FiniteLevelsAt.zero
  FiniteLevelsAt.top' FiniteLevelsAt.ring' FiniteLevelsAt.t2' FiniteLevelsAt.algebra
  FiniteLevelsAt.fin FiniteLevelsAt.dec FiniteLevelsAt.group FiniteLevelsAt.finite

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.ClassicalTraces
section


/-! # From finite levels directly to the trace input for the universal presentation -/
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

theorem FiniteLevelsAt.traces [DecidableEq N.J] [DecidableEq X.WeightIndex]
    (hπ : Irreducible π) (hs : ExactLift ρ S s f₀) (hB : X.OrdinaryBasis r₀ B₀)
    (hd : ∀ k : X.t, ∀ x : L.oldGroup k, digit K p x.val = 1)
    (hp : ∀ k : X.t, ∃ a, (X.ord k).q ∣ p^a)
    (hw : ∀ i, FullSpace.prescribed S₀ r₀ B₀ i = (θ i).val)
    (L₀ : FiniteLevelsAt N H.point s S₀ θ) :
    HasTraces H π D S₀ s r₀ B₀ := by
  letI := L₀.top
  haveI := L₀.compact
  haveI := L₀.t2
  haveI := L₀.ring
  have hθ (i) : (θ i).val - 1 ∈ maximalIdeal O := by rw [← hw]; exact seed_small hB _ i
  obtain ⟨σ,h₀⟩ := seed_algebra hB S₀ N
  have hO : Coefficient p O := ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  intro t hv he
  refine ⟨L₀.κ,L₀.fin,L₀.dec,?_⟩
  exact trace_from_spaces (H := H) (D := D) (u₀ := L₀.u₀) hθ hd hp
    L₀.basis L₀.embeds L₀.cont (initial_cont L₀.powers hv)
    (L₀.base.original he) (L₀.base.components he hs) (initial_even (D := D) t)
    L₀.exponent L₀.levels (fun a ↦ old_congruent hπ L₀.η a (L₀.exponent a)) hO h₀ hw

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.RelabelTower
section




/-! # The same tower works for every row labelling -/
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

open Reduction PositiveBG Control.Cover

variable [DecidableEq N.J] [DecidableEq X.WeightIndex] {θ : X.WeightIndex → Oˣ}

def FiniteLevelsAt.reorder {B : Primes.Ground L p ρ}
    (L₀ : FiniteLevelsAt N B s S₀ θ) (o : T → Index ι) :
    FiniteLevelsAt (X := withOrders X o) N B s S₀ θ := by
  letI := L₀.top
  haveI := L₀.compact
  haveI := L₀.t2
  haveI := L₀.ring
  refine ⟨L₀.powers,L₀.K₂,L₀.embeds,L₀.cont,L₀.base,L₀.κ,L₀.basis,
    L₀.Ω,L₀.exponent,L₀.η,L₀.u₀,?_⟩
  intro a b' ha hb m hm
  apply InSpaces.imp (L₀.levels a b' ha hb m hm)
  intro w r h
  exact ⟨h.continuous,h.localized,h.ramification,h.polar,h.ordinary,h.unipotent,h.distinct⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.ClassicalData
section



/-! # A single tower hypothesis independent of row order and of the ambient lift -/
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

structure ClassicalData (E : Arithmetic.{u}) (H : Primes.Ground U p ρ)
    (R : OrdinaryData U p ρ) : Prop where
  tame : ∀ k : R.X.t, ∀ x : U.oldGroup k, digit K p x.val = 1
  order : ∀ k : R.X.t, ∃ a, (R.X.ord k).q ∣ p^a
  spaces : ∃ (A : Set ℕ) (_ : DecidableEq R.X.WeightIndex) (θ : R.X.WeightIndex → R.ring.Dˣ),
    A.Finite ∧ (∀ i, prescribed R.initial.S₀ R.initial.r R.initial.B i = (θ i).val) ∧
      ∀ N : Marking U p ρ (E.primes K p) R.finite A,
        ∃ _ : DecidableEq N.J,
          Nonempty (FiniteLevelsAt N H R.initial.s R.initial.S₀ θ)

end BUFM.PositiveBG

end
end


-- Positive.OperatorsFromForms
section


/-! # The full family of traces follows from the classical tower -/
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

omit [Finite Z] [IsNoetherianRing D] [Fintype (Cells (parts (O := ω) P))] in
theorem ClassicalData.operators [Nonempty ι] (h : ClassicalData E H R) :
    R.operators E := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R.ring.D
  obtain ⟨A,dW,θ,hA,hw,hL⟩ := h.spaces
  refine ⟨π,A,hπ,hA,?_⟩
  intro G gap N _ J _ i D₀
  let o := fun i ↦ (G i).idx
  obtain ⟨dJ,⟨L₀⟩⟩ := hL N
  obtain ⟨hs,he⟩ := relabel_special R.initial.special R.initial.S₀ o
  apply FiniteLevelsAt.traces (H := J) (D := D₀) hπ R.initial.lift hs h.tame h.order
    (θ := θ) _ (L₀.reorder o)
  rw [he]
  exact hw

end BUFM.PositiveBG

end
end
