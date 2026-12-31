import CoreBatch10128
import CoreBatch00717
import BUFM.FreePoints
import CoreBatch00190
import Positive.RawParameter


-- Positive.SeedWeights
section



/-! # Initial weights from the actual ordinary flags -/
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

variable {r₀ : Reps L ι O} {B₀ : X.Frames O}

omit [NumberField K] [Fintype T] [IsNoetherianRing (MvPowerSeries N.coords O)] in
theorem seed_small (h : X.OrdinaryBasis r₀ B₀) (S₀ : X.Directions) (w : X.WeightIndex) :
    prescribed S₀ r₀ B₀ w - 1 ∈ maximalIdeal O := by
  let i := (X.idx w.1).symm w.2.1
  let g := (S₀ w.1).atUnit w.2.2
  have ht := congrArg Units.val ((h.at_p w.1).trivial.2 g)
  rw [← residue_eq_zero_iff,map_sub,sub_eq_zero,map_one]
  change (residue O).mapMatrix (transport (B₀ w.1)⁻¹ (r₀ w.1) g).val i i = 1
  change (residue O).mapMatrix (transport (B₀ w.1)⁻¹ (r₀ w.1) g).val = 1 at ht
  rw [ht,one_apply_eq]

omit [NumberField K] [Fintype T] [IsNoetherianRing (MvPowerSeries N.coords O)] in
theorem seed_units (h : X.OrdinaryBasis r₀ B₀) (S₀ : X.Directions) :
    ∃ θ : X.WeightIndex → Oˣ, (∀ i, (θ i).val - 1 ∈ maximalIdeal O) ∧
      ∀ i, prescribed S₀ r₀ B₀ i = (θ i).val := by
  have hu (w) : IsUnit (prescribed S₀ r₀ B₀ w) := by
    have hh := seed_small h S₀ w
    rw [← residue_eq_zero_iff,map_sub,sub_eq_zero,map_one] at hh
    exact isUnit_of_map_unit (residue O) _ (hh.symm ▸ isUnit_one)
  exact ⟨fun w ↦ (hu w).unit,seed_small h S₀,fun _ ↦ rfl⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.SeedAlgebra
section


/-! # The initial algebra map and vanishing of all marking variables -/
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

variable {r₀ : Reps L ι O} {B₀ : X.Frames O}

omit [IsNoetherianRing (MvPowerSeries N.coords O)] in
theorem seed_algebra [IsAdicComplete (maximalIdeal O) O] (h : X.OrdinaryBasis r₀ B₀)
    (S₀ : X.Directions) (N : Marking L p ρ C hS A) :
    ∃ σ : N.WeightAlgebra X →+* O, InitialWeight S₀ r₀ B₀ σ := by
  let z : N.Parameters X → O := Sum.elim (fun w ↦ prescribed S₀ r₀ B₀ w - 1) (fun _ ↦ 0)
  have hz (i) : z i ∈ maximalIdeal O := by
    rcases i with w|k
    · exact seed_small h S₀ w
    exact Ideal.zero_mem _
  obtain ⟨σ,hc,hx⟩ := at_complete (maximalIdeal O) (RingHom.id O) z hz
  refine ⟨σ,RingHom.ext hc,fun w ↦ ?_,fun k l ↦ hx _⟩
  rw [wVar,map_add,map_one,hx]
  exact add_sub_cancel _ _

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.AdicSeedTrace
section



/-! # Continuity of the seed traces in the coefficient topology -/
noncomputable section
namespace BUFM.Polar
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Topology Filter

variable {O : Type u} [CommRing O] [TopologicalSpace O] [IsLocalRing O]

def CofinalPowers (O : Type u) [CommRing O] [TopologicalSpace O] [IsLocalRing O] : Prop :=
  ∀ U ∈ 𝓝 (0:O), ∃ n : ℕ, ↑((maximalIdeal O)^n) ⊆ U

theorem continuity_of_precision [IsTopologicalRing O] {G : Type v} [TopologicalSpace G]
    (h : CofinalPowers O) (f : G → O)
    (hc : ∀ n : ℕ, IsLocallyConstant ((Ideal.Quotient.mk (maximalIdeal O ^ n)) ∘ f)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x U hu
  have hv : {y | y + f x ∈ U} ∈ 𝓝 (0:O) := by
    have hg : ContinuousAt (fun y ↦ y + f x) 0 := continuousAt_id.add continuousAt_const
    exact hg (by simpa)
  obtain ⟨n,hn⟩ := h _ hv
  change f ⁻¹' U ∈ 𝓝 x
  filter_upwards [(hc n).eventually_eq x] with y hy
  change f y ∈ U
  have he : f y - f x + f x ∈ U := hn (Ideal.Quotient.eq.mp hy)
  rwa [sub_add_cancel] at he

end BUFM.Polar

end
end


-- Positive.SeedTrace
section


/-! # Reading the base and the marked words in the same integral representation -/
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

variable [IsNoetherianRing O]

def initialMatrix (v : N.M.G →* Point e χ) (g : baseGroup N) :=
  (v g.val).mat.val

omit [IsNoetherianRing (MvPowerSeries N.coords O)] in
theorem initial_cont [TopologicalSpace O] [IsTopologicalRing O]
    {v : N.M.G →* Point e χ} (hc : CofinalPowers O) (hv : AdicPoints v) :
    Continuous fun g ↦ (initialMatrix v g).trace := by
  apply continuity_of_precision hc
  intro n
  have hl := ((hv n).comp_continuous (continuous_subtype_val (p := fun g ↦ g ∈ baseGroup N))).comp
    (fun t ↦ t.mat.val.trace)
  convert hl using 1
  funext g
  exact AddMonoidHom.map_trace (Ideal.Quotient.mk (maximalIdeal O ^ n)) (initialMatrix v g)

theorem initial_even (v : N.M.G →* Point e χ) (g : D.Even) :
    initialMatrix v (baseEven D g) = (N.pullWords v g.val).mat.val := rfl

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [IsLocalRing O] in
theorem initial_fixed {v : N.M.G →* Point e χ} {s : GK K →* Point e χ}
    (hv : v.comp N.M.π = s) (z : FixedPlace N) :
    initialMatrix v z.x = (s z.z.φ⁻¹).mat.val := by
  rw [← hv]; rfl

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.OldCongruence
section


/-! # Both old character choices have the same residual value -/
noncomputable section
namespace BUFM.Primes
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharP (ResidueField O) p] {π : O}
    {Ω : Type v} [Group Ω]

theorem old_congruent (hp : Irreducible π) (η : Ω →* Oˣ) (t : Ω)
    (ht : ∃ n : ℕ, t^(p^n) = 1) :
    π ∣ 1 - (η t).val := by
  obtain ⟨n,hn⟩ := ht
  have he : (η t).val^(p^n) = 1 := by
    rw [← Units.val_pow_eq_pow_val,← map_pow,hn,map_one,Units.val_one]
  rw [← Ideal.mem_span_singleton,← (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hp,
    ← residue_eq_zero_iff,map_sub,map_one]
  apply pow_eq_zero (n := p^n)
  rw [sub_pow_char_pow,one_pow,← map_pow,he,map_one,sub_self]

end BUFM.Primes

end
end


-- Positive.SeedLabel
section


/-! # Agreement of the original Hecke labels on the CM subgroup -/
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

def seedLabel (s : GK K →* Point e χ) (V₁ : Set (Place K)) (z : GoodIndex ρ V₁) :=
  (s z.g.val).mat.val.charpoly.coeff z.i

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O] [CharZero O] [CharP (ResidueField O) p] [IsLocalRing O] in
theorem seed_label (he : v.comp N.M.π = s) :
    baseLabels (initialMatrix v) = seedLabel (ρ := ρ) s S := by
  rw [← he]
  rfl

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.SeedReduction
section


/-! # The residual Satake label over any local extension -/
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

theorem seed_residual {B : Type u} [CommRing B] [IsLocalRing B] [Algebra O B]
    [IsLocalHom (algebraMap O B)] (h : ExactLift ρ S s f₀)
    {j : R →+* ResidueField B}
    (he : ∀ x, ResidueField.map (algebraMap O B) (f₀ x) = j x) (V₁ : Set (Place K)) :
    residualLabel j (seedLabel (ρ := ρ) s V₁) := by
  intro z
  let g := (residue B).comp (algebraMap O B)
  have eq : (s z.g.val).mat.val.map g = cmResidual ρ j z.g := by
    ext i l
    change residue B (algebraMap O B ((s z.g.val).mat.val i l)) = j _
    rw [← ResidueField.map_residue,h.entries,he]
  rw [← eq,charpoly_map,Polynomial.coeff_map]
  rfl

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.IntegralDefinition
section


/-! # A common field of definition for a constituent and finitely many scalars -/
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

/-- A finite field of definition supplies a stable lattice and accommodates
any specified finite set of scalars in its fraction field. -/
def CoefficientModels (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsLocalRing O]
    [Algebra O F] (r : cmGroup ρ →* Matrix ι ι F) : Prop :=
  ∀ W : Set F, W.Finite →
    ∃ (B : Type u) (_ : CommRing B) (_ : IsLocalRing B) (_ : Algebra O B)
        (_ : IsLocalHom (algebraMap O B)) (_ : CharP (ResidueField B) p)
        (_ : IsHausdorff (maximalIdeal B) B)
        (i : B →+* F) (t : cmGroup ρ →* Matrix ι ι B) (U : GL ι F),
      Function.Injective i ∧ (∀ x, i (algebraMap O B x) = algebraMap O F x) ∧
      IntegralForms t ∧ (∀ g, r g = U.val * i.mapMatrix (t g) * U.inv) ∧
      ∀ z ∈ W, ∃ x y, i y ≠ 0 ∧ z * i y = i x

theorem coordinates [Finite Y] {r : cmGroup ρ →* Matrix ι ι F}
    (h : ExactLift ρ S s f₀) (hm : CoefficientModels p O r)
    (b : Basis I O M) (V : LinearMap.range c →ₗ[O] (Y → F))
    (S' : Set (Place K)) : IntegralCoordinates p r (seedLabel s S') b V := by
  let a : Y × I → F := fun z ↦ ((rowCoord V z.1).comp c.rangeRestrict) (b z.2)
  obtain ⟨B,hB,hL,al,hl,hp,hs,i,t,U,hi,ha,ht,hu,hc⟩ :=
    hm (Set.range a) (Set.finite_range a)
  let j := (ResidueField.map (algebraMap O B)).comp f₀
  let L : IntegralModelAt p r := ⟨B,i,hi,j,t,ht,U,hu⟩
  refine ⟨L,al,ha,?_,seed_residual h (fun _ ↦ rfl) S',?_⟩
  · exact ((local_hom_TFAE (algebraMap O B)).out 0 3).mp hl
  exact fun k x ↦ hc _ (Set.mem_range_self (k,x))

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.SphericalSeed
section


/-! # Survival after spherical localization at any enlarged tame level -/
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

variable [DecidableEq I] [Finite Y] [IsHausdorff (maximalIdeal O) O]
    {D : Module.End O M} {S' : Set (Place K)}
    {U : GoodIndex ρ S' → ℕ → Module.End O M} {ν' : GoodIndex ρ S' → Oˣ}
    {α : GoodIndex ρ S' → ℕ → F}

theorem spherical_seed (h : ExactLift ρ S s f₀)
    (hm : CoefficientModels p O r)
    (V : LinearMap.range c →ₗ[O] (Y → F))
    (cut : Retained (maximalIdeal O) b D (labelAction U ν') (seedLabel s S') c)
    (eigen : ∀ i j x, V (push c (U i j) x) = α i j • V x)
    (sat : ∀ i, Spherical.Parameter (Primes.norm i.z.v) (r i.g) (α i) (algebraMap O F (ν' i).val))
    (ne : ∃ x, V x ≠ 0) :
    ∃ Z₀ : IntegralModelAt p r, Surviving (O := O) Z₀ S' :=
  (coordinates h hm b V S').survival cut eigen sat ne

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.BaseForms
section


/-! # Classical data at the initial hyperspecial level over the CM field -/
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

structure BaseForms (N : Marking L p ρ C hS A)
    (s : GK K →* Point e χ) (E : Type u) [Field E] [TopologicalSpace E] [Algebra O E] where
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
  c : Module.End O M
  cut : Retained (maximalIdeal O) b D (coeffAt (Set.Subset.refl S) A₀ u)
    (seedLabel s S) c
  survives : ∃ y : M, y ≠ 0 ∧ c y = y ∧
      ∀ i : FixedPlace N, (u i).val • A₀ i 1 y = (s i.z.φ⁻¹).mat.val.trace • y
  J : Type u
  T : J → Type u
  [pieces : ∀ i, Finite (T i)]
  V : ∀ i, LinearMap.range c →ₗ[O] (T i → E)
  r : J → cmGroup ρ →* Matrix ι ι E
  α : FixedPlace N → J → ℕ → E
  visible : ∀ i, ∃ x, V i x ≠ 0
  detects : ∀ x, (∀ i, V i x = 0) → x = 0
  models : ∀ i, CoefficientModels p O (r i)
  unramified : ∀ i, CMUnramified S (r i)
  continuous : ∀ l i j, Continuous fun g ↦ r l g i j
  scalar : ∀ z i j x, V i (push c (A₀ z j) x) = α z i j • V i x
  parameter : ∀ z i, Spherical.Parameter (Primes.norm z.z.v) (r i z.element)
    (α z i) (algebraMap O E (u z).val)

attribute [instance] BaseForms.group BaseForms.modO BaseForms.fin BaseForms.dec BaseForms.pieces

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.CMCharacter
section




/-! # The two normalizations on the CM subgroup -/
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

abbrev CMChar (ρ : GK K →* Point d ν) (ε : GK K →* Fˣ) := ε.comp (cmGroup ρ).subtype

def CMFactor (ρ : GK K →* Point d ν) (χ : Z →* Oˣ)
    (g : cmGroup ρ) : F := algebraMap O F (χ (ρ g.val).tag).val

def Twisting (ρ : GK K →* Point d ν) (χ : Z →* Oˣ)
    (ε ξ : GK K →* Fˣ) : Prop :=
  (∃ ω : GK K →* Fˣ, (∀ g, ξ g ^ 2 = (ε g/ω g)^((Fintype.card ι : ℤ)-1)) ∧
    ∀ g : cmGroup ρ, CMFactor ρ χ g = power ω (1-Fintype.card ι) g.val) ∨
  (∃ m : ℕ, Fintype.card ι = 2*m+1 ∧ (∀ g, ξ g = ε g ^ m) ∧
    ∀ g : cmGroup ρ, CMFactor (F := F) ρ χ g = 1)

abbrev cmConj (L : Catalogue S T) (ρ : GK K →* Point d ν) :=
  Patch.across (d.δ.comp (tag ρ)) (arch L)

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem twisting_law (L : Catalogue S T) (h : Twisting ρ χ ε ξ) :
    MultiplierLaw (cmConj L ρ) (CMChar ρ ε) (CMChar ρ ξ) (Fintype.card ι)
      (CMFactor ρ χ) := by
  have hξ : ∀ g, CMChar ρ ξ (cmConj L ρ g) = CMChar ρ ξ g :=
    conjugation _ (arch L) ξ
  rcases h with ⟨ω,h,h'⟩ | ⟨m,he,h,h'⟩
  · exact odd_law (ω := CMChar ρ ω) hξ (fun g ↦ h g.val) h'
  · exact dyadic_law he hξ (fun g ↦ h g.val) h'

theorem CM_sign (h : Twisting ρ χ ε ξ)
    (Y₀ : Spectrum (cmConj L ρ) (CMChar ρ ε) (CMChar ρ ξ) r) :
    Form (cmConj L ρ) (CMFactor ρ χ) r :=
  Y₀.polar (conjugation _ (arch L) ε) (twisting_law L h)

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.FullResolution
section



/-! # Spherical decomposition on the whole initial level -/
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

structure SphericalRow (A₀ : FixedPlace N → ℕ → Module.End O M₁) (u : FixedPlace N → Oˣ)
    (E : Type u) [Field E] [TopologicalSpace E] [Algebra O E] where
  ℓ : M₁ →ₗ[O] E
  r : cmGroup ρ →* Matrix ι ι E
  α : FixedPlace N → ℕ → E
  models : CoefficientModels p O r
  unramified : CMUnramified S r
  continuous : ∀ i j, Continuous fun g ↦ r g i j
  scalar : ∀ i j x, ℓ (A₀ i j x) = α i j * ℓ x
  satake : ∀ i, Spherical.Parameter (Primes.norm i.z.v) (r i.element)
    (α i) (algebraMap O E (u i).val)

def FullResolution (A₀ : FixedPlace N → ℕ → Module.End O M₁) (u : FixedPlace N → Oˣ)
    (E : Type u) [Field E] [TopologicalSpace E] [Algebra O E] :=
  ∀ x, x ≠ 0 → ∃ L₀ : SphericalRow A₀ u E, L₀.ℓ x ≠ 0

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [Finite (ResidueField O)] 
    [IsAdicComplete (maximalIdeal O) O] [CharZero O] [CharP (ResidueField O) p] [IsDomain O] [IsDiscreteValuationRing O]


theorem SphericalRow.coefficients (D : SphericalRow A₀ u E) (h : S ⊆ V₁) :
    EigenRow D.r (coeffAt h A₀ u) D.ℓ := by
  intro i x
  rw [← fixed_element N h i]
  exact raw_parameter (D.satake (toFixed N h i)) (D.scalar (toFixed N h i)) i.i x

theorem FullResolution.commutes (D : FullResolution A₀ u E)
    (i j : FixedPlace N) (k l : ℕ) (x : M₁) :
    A₀ i k (A₀ j l x) = A₀ j l (A₀ i k x) := by
  by_contra hn
  obtain ⟨P,hp⟩ := D _ (sub_ne_zero.mpr hn)
  exact hp (by rw [map_sub,P.scalar,P.scalar,P.scalar,P.scalar,mul_left_comm,sub_self])

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.FullSeparation
section


/-! # A common integral separating family for two different sets of good primes -/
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
omit [IsNoetherianRing (MvPowerSeries N.coords O)] [Finite (ResidueField O)] 
    [IsAdicComplete (maximalIdeal O) O] [CharZero O] [CharP (ResidueField O) p] [DecidableEq I₁] in

theorem FullResolution.rows (D : FullResolution A₀ u E)
    (h : ExactLift ρ S s f₀) (b₁ : Basis I₁ O M₁) (hV : S ⊆ V₁) :
    SplitRows p (maximalIdeal O) b₁ (coeffAt (Set.Subset.refl S) A₀ u) (coeffAt hV A₀ u)
      (seedLabel s S) (seedLabel s V₁) E := by
  intro x hx
  obtain ⟨Y₀,hy⟩ := D x hx
  let a := fun i ↦ Y₀.ℓ (b₁ i)
  obtain ⟨B,hB,hL,al,hl,hp,hs,i,t,U,hi,ha,ht,hu,hc⟩ :=
    Y₀.models (Set.range a) (Set.finite_range a)
  let j := (ResidueField.map (algebraMap O B)).comp f₀
  let Z₀ : IntegralModelAt p Y₀.r := ⟨B,i,hi,j,t,ht,U,hu⟩
  exact ⟨Y₀.r,Z₀,al,Y₀.ℓ,ha,((local_hom_TFAE (algebraMap O B)).out 0 3).mp hl,
    seed_residual h (fun _ ↦ rfl) S,seed_residual h (fun _ ↦ rfl) V₁,
    fun k ↦ hc _ (Set.mem_range_self k),Y₀.coefficients _,Y₀.coefficients _,hy⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
