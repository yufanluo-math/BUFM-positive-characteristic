import CoreBatch00485
import BUFM.TowerSign
import BUFM.BlockPlan
import BUFM.OddInvolution
import BUFM.OperatorSample
import BUFM.SplitFrobenius
import BUFM.LocalFiniteThrough
import CoreBatch00106
import BUFM.CompactDecomposition


-- BUFM.LayerFiniteness
section


/-! # Finite image from a full system of local charts and two towers of actions -/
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
variable (H : N.FullHypotheses X e χ G gap) {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]
    [IsNoetherianRing (N.WeightAlgebra X)]
    [IsAdicComplete (maximalIdeal (N.WeightAlgebra X)) (N.WeightAlgebra X)]
    [Finite (ResidueField (N.WeightAlgebra X))]
    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {T₂ T₃ : Patch.System (D.Symbols X) κ I₂}
    {d₂ : ℕ → ℕ} [Nonempty ι] [Fintype (Polar.Cells Q)]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π)
    (M : WeightMap W)

variable [Finite Z] {u' : Space N X →+* O} {Ξ : Type u}
    (Δ₀ : FlagFamily.System p (W.family S₀) W.old)
    (DP : DepthCriteria.{u}) (norm : Normalize.{u} p)
    (QF : QuasiFinite.{u}) (EL : EtaleLifts.{u})
    (LD : LocalDimensions.{u})
    (D₀ : N.FullSystem e χ G V i H.j)
open Incidence.FlagFamily

include CA CF RB hp DP norm QF EL LD D₀

set_option maxHeartbeats 4100000 in
theorem finite_of_layers (hO : Coefficient p O) (hΔ : Δ₀.Functorial)
    (hD : D₀.Clear)
    (h₀ : AtZero H (W := W) S₀ u')
    (h₁ : (W.family S₀).Leads W.old V.first.val (selectedBasis V G) (RingHom.ker u₁))
    (hd : Diagonal N.run.seq.kernels d₂)
    (ht : Layers S₀ .trivial d₂ T₂) (hz : Layers S₀ .distinct d₂ T₃)
    (cong : Patch.Congruent (Ideal.span {weightC N X π}) T₂.act T₃.act)
    (first : FirstVector M T₂ u') (s : ι → Ξ) (last : LastBlock M u₁ s) :
    (Set.range (W.evalRep u₁)).Finite := by
  obtain ⟨_,_,_,geom⟩ := comparison_points H DP CA norm QF EL LD Δ₀ D₀ hO hΔ hD h₀
    (RingHom.ker_isPrime u₁) h₁
  rw [← balance_weights H.degrees] at geom
  exact layer_comparison CA CF RB hp (W.space_coeff hO CA) M Δ₀ hd ht hz cong first s last geom

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.RealLevels
section




/-! # The fixed real word at every finite level -/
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
variable (H : N.FullHypotheses X e χ G gap) {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ}

theorem real_square (N : Marking L p ρ C hS A) (n : ℕ) :
    N.words.real * N.words.real ∈ N.run.seq.kernels n := by
  let L₀ := ((N.run.tower N.data.points).levels n)
  rw [← L₀.kernel,MonoidHom.mem_ker,map_mul,L₀.word,← map_mul,← map_mul,
    (L₀.real L₀.arch).square,map_one,map_one]

include H in
theorem real_state (D : N.Ambient e χ H.j i) :
    (e.δ.comp (Point.tags.comp D.M.raw.t)) N.words.real = -1 ∧
    (Polar.induced (weightC N X) χ) ((Point.tags.comp D.M.raw.t) N.words.real) = 1 := by
  have h : (Point.tags.comp D.M.raw.t) N.words.real = (ρ (arch L)).tag := by
    change (D.M.raw.t N.words.real).tag = _
    rw [D.tag_formula]
    exact ((N.run.tower N.data.points).arch_tag (N.run.uniform N.data.points)).trans N.real
  rw [MonoidHom.comp_apply e.δ,h,← H.refines.sign]
  refine ⟨H.point.real _,?_⟩
  apply Units.ext
  change weightC N X (χ (ρ (arch L)).tag).val = 1
  rw [H.real,Units.val_one,map_one]

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.LevelDegree
section



/-! # Invertibility of two or odd degree on the actual weight ring -/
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
variable (H : N.FullHypotheses X e χ G gap) {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ}

omit [IsNoetherianRing (MvPowerSeries N.coords O)] in
include H in
theorem degree_at_levels (hO : Coefficient p O) :
    IsUnit (2 : N.WeightAlgebra X) ∨ Odd (Fintype.card ι) := by
  by_cases h : p = 2
  · right
    obtain ⟨a,ha⟩ := H.center h
    haveI : CharP (ResidueField O) 2 := h ▸ hO.prime
    exact odd_involution (k := ResidueField O) _ (by
      rw [← map_mul,show (ρ (arch L)).tag * (ρ (arch L)).tag = 1 by
        change tag ρ (arch L) * tag ρ (arch L) = 1
        rw [← map_mul,(L.real.lift L.real.arch).square,map_one],map_one]) a ha H.point.fixed
  left
  haveI := hO.prime
  have h₂ : IsUnit (2 : O) := by
    rw [← residue_ne_zero_iff_isUnit,map_ofNat]
    exact odd_two h
  simpa using h₂.map (weightC N X)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.LevelConditions
section



/-! # One finite level of the trace construction -/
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
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ} [Nonempty ι]

open Filter
variable {K₂ : Type u} [Field K₂]
abbrev Level (D : N.Ambient e χ H.j i) (κ K₂ : Type u) [Fintype κ] [DecidableEq κ]
    [Field K₂] (I₃ : Ideal (N.WeightAlgebra X)) :=
  Patch.Sample D.Even (ι × ι) ι κ K₂ I₃

abbrev sign (D : N.Ambient e χ H.j i) := e.δ.comp (Point.tags.comp D.M.raw.t)
variable {I₃ : Ideal (N.WeightAlgebra X)}

structure AtLevel (S₀ : X.Directions) (c : Choice) (n : ℕ)
    (Y : Level D κ K₂ I₃) where
  lc : IsLocallyConstant (Y.act ∘ Patch.RawRing.symbol)
  kill : ∀ l, ∀ x : D.Even, x.val ∈ N.run.seq.kernels n → Y.r l x = 1
  base : O →+* Y.B
  scalar : Y.act.comp (inO D X) = Y.β.comp base
  dual : ∀ l, ∃ P : GL ι K₂, ∀ g : D.Even,
    Y.r l (Patch.across (sign D) N.words.real g) =
      P.val * ((Y.q l (base (χ (D.M.raw.t g.val).tag).val)) • (Y.r l g⁻¹)ᵀ) * P.inv
  typed : ∀ k : X.s, ∀ l, Patch.OldLocal
    (Y.r l (D.atOld k (X.away k).τ))
    ((Y.q l).comp base ∘ Patch.System.oldRoots (X.V k) c)
  v : X.WeightIndex → Y.B
  weight : ∀ x, Y.act (inWeight D X x) = Y.β (v x)
  ord : ∀ l, ∃ U, FlaggedPoint S₀ (fun k ↦ Y.r l ∘ D.atOld k) (Y.q l ∘ v) U
  mixed : ∀ k (h : Fin (Fintype.card ι)),
    Y.act (symbol ((D.atFrob k)^h.val * D.atInertia k)) =
      Y.act (Patch.System.weightedTrace symbol (D.atFrob k) (inMark D X k) h.val)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.LevelsAssembled
section


/-! # From individual eigensystems and the polarization to the two tower inputs -/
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
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ} [Nonempty ι]

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}
variable (Y₄ : ∀ n, AtLevel S₀ c (d₂ n) (Y₃ n))
    (hc : Patch.Cofinal (maximalIdeal (N.WeightAlgebra X)) I₂)

omit [Nonempty ι] in
theorem AtLevel.trace_dual (B : AtLevel S₀ c n Y₂) (g : D.Even) (l : Y₂.E) :
    (Y₂.r l (Patch.across (sign D) N.words.real g)).trace =
      Y₂.q l (B.base (χ (D.M.raw.t g.val).tag).val) * (Y₂.r l g⁻¹).trace := by
  obtain ⟨P,hP⟩ := B.dual l
  rw [hP,trace_mul_cycle,P.inv_val,one_mul,Matrix.trace_smul,trace_transpose]
  rfl

variable [IsAlgClosed K₂] [Infinite K₂]

def assemble (Y₄ : ∀ n, AtLevel S₀ c (d₂ n) (Y₃ n)) (hO : Coefficient p O) :
    Layers S₀ c d₂ (Patch.Sample.system Y₃ hc) where
  B n := (Y₃ n).B
  E n := (Y₃ n).E
  K := K₂
  H := Patch.Sample.family Y₃ hc
  signs := by
    refine ⟨(real_state H D).1,(real_state H D).2,degree_at_levels H hO,H.full,?_,?_⟩
    · intro n l
      exact (Y₄ n).kill l _ (real_square N _)
    intro n g
    refine ⟨(Y₄ n).base (χ (D.M.raw.t g.val).tag).val,?_,(Y₄ n).trace_dual g⟩
    exact DFunLike.congr_fun (Y₄ n).scalar _
  levels := by
    refine ⟨fun n ↦ (Y₄ n).lc,Eventually.of_forall (fun n ↦ (Y₄ n).kill),
      fun n ↦ (Y₃ n).anchor,fun n ↦ (Y₄ n).base,
      Eventually.of_forall (fun n ↦ (Y₄ n).scalar),
      fun k ↦ Eventually.of_forall (fun n ↦ (Y₄ n).typed k),
      fun n ↦ (Y₄ n).v,Eventually.of_forall (fun n ↦ (Y₄ n).weight),
      Eventually.of_forall (fun n ↦ (Y₄ n).ord),?_⟩
    exact fun k h ↦ Eventually.of_forall fun n ↦ (Y₄ n).mixed k h

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.LevelTags
section



/-! # Stabilization of the finite tag on all words at once -/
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
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ}

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}


abbrev level (N : Marking L p ρ C hS A) (m : ℕ) := (N.run.seq.U m).M.D
abbrev levelπ (N : Marking L p ρ C hS A) (m : ℕ) :=
  (N.run.seq.U m).M.r.comp (N.run.seq.U m).D.π
abbrev levelTag (N : Marking L p ρ C hS A) (m : ℕ) :=
  N.V.ζ.comp (N.V.q.comp (N.run.seq.free m).b)


def Aligned (D : N.Ambient e χ H.j i) (m : ℕ) :=
  ∀ x, levelTag N m ((N.run.seq.free m).a x) = (D.M.raw.t x).tag

theorem level_pi (N : Marking L p ρ C hS A) (m : ℕ) (g : GK K) :
    (N.run.seq.free m).b (levelπ N m g) = N.M.π g := by
  rw [levelπ,MonoidHom.comp_apply,(N.run.seq.free m).projection,← (N.run.seq.U m).D.fixed]
  rfl

theorem tag_cont (B : Primes.Ground L p ρ) :
    IsLocallyConstant (N.V.ζ.comp N.V.q) := by
  intro s
  apply N.M.onto.isOpen_preimage.mp
  change IsOpen ((fun g ↦ N.V.ζ (N.V.q (N.M.π g))) ⁻¹' s)
  have he : (fun g ↦ N.V.ζ (N.V.q (N.M.π g))) = fun x ↦ (ρ x).tag :=
    funext fun g ↦ N.tags g
  rw [he]
  exact B.lc.comp Point.tag s

theorem aligned (D : N.Ambient e χ H.j i) : ∀ᶠ m in atTop, Aligned D m := by
  let q := N.V.ζ.comp N.V.q
  have hq : IsLocallyConstant q := tag_cont H.point
  let M := N.run.tower N.data.points
  have hs (l : N.letters) : ∀ᶠ m in atTop,
      q (N.run.seq.u m (N.words.B.w l)) = q (N.run.v (N.words.B.w l)) :=
    (M.move.convergence _).eventually ((IsLocallyConstant.iff_eventually_eq _).mp hq _)
  filter_upwards [eventually_all.mpr hs] with m hm
  have he : q.comp (N.run.seq.u m) = q.comp N.run.v :=
    Marked.determined N.words.B.free.dense
      (hq.comp_continuous (M.move.continuous m)) (hq.comp_continuous N.run.words.cont) hm
  intro x
  rw [D.tag_formula]
  exact DFunLike.congr_fun he x

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.LevelSubgroup
section


/-! # The positive subgroup at a marked level and its dense Frobenius elements -/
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
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ}

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}



abbrev signedLevel (N : Marking L p ρ C hS A) (m : ℕ) := d.δ.comp (levelTag N m)
abbrev subgroup (N : Marking L p ρ C hS A) (m : ℕ) := (signedLevel N m).ker


theorem signed_level (h : Aligned D m) (x : N.words.B.U) :
    signedLevel N m ((N.run.seq.free m).a x) = sign D x := by
  change d.δ (levelTag N m _) = e.δ (D.M.raw.t x).tag
  rw [h x,H.refines.sign]

theorem signed_galois (N : Marking L p ρ C hS A) (m : ℕ) (x : GK K) :
    signedLevel N m (levelπ N m x) = d.δ (ρ x).tag := by
  change d.δ (N.V.ζ (N.V.q ((N.run.seq.free m).b _))) = _
  rw [level_pi,N.tags]
  rfl

def evenMap (h : Aligned D m) : D.Even →* subgroup N m where
  toFun g := ⟨(N.run.seq.free m).a g.val,(signed_level h g.val).trans g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem even_cont (h : Aligned D m) : Continuous (evenMap h) :=
  ((N.run.seq.free m).onto.continuous.comp continuous_subtype_val).subtype_mk _

theorem even_onto (h : Aligned D m) : Function.Surjective (evenMap h) := by
  intro x
  obtain ⟨y,hy⟩ := (N.run.seq.free m).onto.surjective x.val
  refine ⟨⟨y,(signed_level h y).symm.trans ?_⟩,Subtype.ext hy⟩
  rw [hy]
  exact x.property

theorem even_ker (h : Aligned D m) {x : D.Even}
    (hx : x.val ∈ N.run.seq.kernels m) : evenMap h x = 1 := Subtype.ext hx

theorem dense_level (B : Primes.Ground L p ρ) (m : ℕ) {S' : Set (Place K)} (hs : S'.Finite) :
    Dense (GoodWords (levelπ N m) S' (subgroup N m)) := by
  let U := N.run.seq.U m
  refine Chebotarev.split_dense C.cheb hs
    (U.M.onto.continuous.comp U.D.restricted.quotient.continuous)
    (U.M.onto.surjective.comp U.D.restricted.quotient.surjective) ?_
  exact (((tag_cont (N := N) B).comp_continuous (N.run.seq.free m).cont).comp d.δ).isOpen_fiber 1


end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.LevelElements
section


/-! # The local elements represented by the positive words -/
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
set_option maxHeartbeats 3400000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ}

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}




variable (h : Aligned D m)

theorem old_at (k : T) (x : L.oldGroup k) :
    (evenMap h (D.atOld k x)).val = levelπ N m x.val :=
  (N.run.seq.free m).reads.at_old k x

theorem frob_at (k : N.J) :
    (evenMap h (D.atFrob k)).val = levelπ N m (N.G.O.pair (N.run.y m k)).σ := by
  have he := (N.run.seq.free m).reads.at_frob k
  rw [Function.comp_apply,(N.run.seq.U m).frob] at he
  exact he

theorem inertia_at (k : N.J) :
    (evenMap h (D.atInertia k)).val = levelπ N m (N.G.O.pair (N.run.y m k)).τ := by
  have he := (N.run.seq.free m).reads.at_inertia k
  rw [Function.comp_apply,(N.run.seq.U m).inertia] at he
  exact he

theorem conjugation_at (N : Marking L p ρ C hS A) (m : ℕ) :
    (N.run.seq.free m).a N.words.real = levelπ N m (arch L) :=
  (N.run.seq.free m).reads.at_real

theorem even_conjugate (g : D.Even) : evenMap h (Patch.across (sign D) N.words.real g) =
    Patch.across (signedLevel N m) (levelπ N m (arch L)) (evenMap h g) := by
  apply Subtype.ext
  change (N.run.seq.free m).a (N.words.real*g.val*N.words.real⁻¹) =
    levelπ N m (arch L) * (N.run.seq.free m).a g.val * (levelπ N m (arch L))⁻¹
  let a := (N.run.seq.free m).a
  exact show a (N.words.real*g.val*N.words.real⁻¹) = _ from by
    rw [map_mul a,map_mul a,map_inv a,conjugation_at N m]

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.LocalLevelMap
section



/-! # The local map to each marked level and its pro-p image -/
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
set_option maxHeartbeats 1200000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ}

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}




variable (h : Aligned D m)


def localMapAt (k : T) : L.oldGroup k →* subgroup N m where
  toFun x := evenMap h (D.atOld k x)
  map_one' := Subtype.ext ((old_at h k 1).trans (map_one (levelπ N m)))
  map_mul' x y := Subtype.ext ((old_at h k (x*y)).trans
    ((map_mul (levelπ N m) x.val y.val).trans
      (congrArg₂ (· * ·) (old_at h k x).symm (old_at h k y).symm)))

theorem local_cont (k : T) : Continuous (localMapAt h k) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun x : L.oldGroup k ↦ (evenMap h (D.atOld k x)).val)
  simp only [old_at]
  let U := N.run.seq.U m
  exact U.M.onto.continuous.comp (U.D.restricted.quotient.continuous.comp continuous_subtype_val)

theorem local_through (k : T) [CompactSpace (L.oldGroup k)] (B : Primes.Ground L p ρ)
    (hd : ∀ x : L.oldGroup k, digit K p x.val = 1) :
    FiniteThrough p (localMapAt h k) := by
  let U := N.run.seq.U m
  let W := N.M.a.ker.comap U.D.β
  haveI : CompactSpace W := isCompact_iff_compactSpace.mp
    (show IsClosed (W : Set U.D.G) from (N.M.finite.isClosed_fiber 1).preimage U.D.cont).isCompact
  let g := (subgroup N m).subtype.comp (localMapAt h k)
  have hc : Continuous g := continuous_subtype_val.comp (local_cont h k)
  have he (x : L.oldGroup k) : g x ∈ W.map U.M.r := by
    refine ⟨U.D.π x.val,?_,(old_at h k x).symm⟩
    change N.M.a (U.D.β (U.D.π x.val)) = 1
    exact (congrArg N.M.a (U.D.fixed x.val).symm).trans
      ((N.M.above x.val).trans (Prod.ext (B.old k x) (hd x)))
  intro C' _ _ φ hφ hk
  exact finiteThrough_model U.M g hc he φ hφ (fun _ hx ↦ hk (Subtype.ext hx))

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ClassicalOrd
section




/-! # Ordinarity at a classical point of the marked level -/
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
set_option maxHeartbeats 3400000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ}

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}




variable (h : Aligned D m)


theorem assembled_ord [TopologicalSpace K₂] [IsTopologicalRing K₂] [T2Space K₂]
    (B : Primes.Ground L p ρ) (S₀ : X.Directions) (ω : X.WeightIndex → K₂)
    (r : subgroup N m →* Matrix ι ι K₂) (hr : ∀ i j, Continuous fun g ↦ r g i j)
    (hd : ∀ k : X.t, ∀ x : L.oldGroup k, digit K p x.val = 1)
    (hp : ∀ k : X.t, ∃ a, (X.ord k).q ∣ p^a)
    (hF : ∀ k : X.t, AtP.Inertial (S₀ k) (X.idx k)
      (r.comp (localMapAt h k)) (fun i l ↦ ω ⟨k,i,l⟩)) :
    ∃ U, FlaggedPoint S₀ (fun k ↦ r ∘ evenMap h ∘ D.atOld k) ω U := by
  apply flagged_of_each S₀ ω (fun k ↦ r.comp (localMapAt h k))
  intro k
  haveI : CompactSpace (L.oldGroup k) := compact_decomp (L.w k)
  haveI := Reduction.top_group (K := K)
  haveI : TotallyDisconnectedSpace (GK K) := inferInstanceAs
    (TotallyDisconnectedSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  obtain ⟨a,ha⟩ := hp k
  exact (hF k).apply ha (fun i j ↦ (hr i j).comp (local_cont h k))
    (local_through h k B (hd k))
    (fun x hx ↦ (congrArg r (MonoidHom.mem_ker.mp hx)).trans (map_one r))

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
