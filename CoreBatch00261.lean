import CoreBatch00245
import BUFM.PullGlobalEquations
import BUFM.UniversalVariables
import BUFM.PointedOpen
import BUFM.FibrePoints
import BUFM.AdaptedCharts


-- BUFM.IncidenceMap
section




/-! # Maps from the matrix and weight variables to the complete incidence presentation -/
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
variable [IsNoetherianRing (ChartRing U)] [IsNoetherianRing (MvPowerSeries N.coords (ChartRing U))]
    {F₀ : N.Compatible (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ))}
    {M : Presentation N.words.B.w e (Polar.induced (U.coeff X.Coord) χ)
      N.run.seq.kernels N.words.m i}
    {l : O →+* Λ}
variable [IsNoetherianRing (MvPowerSeries N.coords O)]
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
    {u : Space N X →+* Λ}
    {q : MvPowerSeries N.coords (ChartRing U) →+* Λ}
local notation "U₀" => MvPowerSeries N.coords O
local notation "C₀" => MvPowerSeries.C N.coords O
local notation "𝔸" => MvPowerSeries N.coords (ChartRing U)
local notation "j₀" => MvPowerSeries.C N.coords (ChartRing U)

namespace Projection


abbrev ChartPresentation (N : Marking L p ρ C hS A) (e : Symmetry Q Z)
    (χ : Z →* Oˣ) (U : X.Mixed V I₀ m) [IsNoetherianRing (ChartRing U)]
    [IsNoetherianRing (MvPowerSeries N.coords (ChartRing U))] (i : T) :=
  Presentation N.words.B.w e (Polar.induced (U.coeff X.Coord) χ) N.run.seq.kernels N.words.m i

structure Pullback (W : D.Projection V) (S₀ : X.Directions)
    (M : ChartPresentation N e χ U i) (B : Family.Bases X.F U.old.S) (c : Choice) where
  full : ∀ k l, Q k l
  Y : Entries U Q
  data : Realization U B c Y
  compat : N.Compatible (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ))
  residue : compat.Aligns j
  prescribed : M.AtResidual (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ)).values
    (compat.bar.comp N.run.v)
  origin : ∀ s, IsLocalRing.residue _ (M.c s) = seed N.words.B.w (compat.bar.comp N.run.v) s
  pull : Space N X →+* 𝔸
  change : D.M.Change M (U.coeff X.Coord) (pull.comp W.incl)
  weights : ∀ w, pull (W.weight w) = j₀ (unitValues U Y S₀ w)

variable [IsAdicComplete (maximalIdeal (MvPowerSeries N.coords (ChartRing U)))
    (MvPowerSeries N.coords (ChartRing U))]

set_option maxHeartbeats 920000 in
theorem pullback (W : D.Projection V) (S₀ : X.Directions)
    (full : ∀ k l, Q k l) (hY : Realization U B c Y)
    (hd : F₀.Aligns j)
    (hm : M.AtResidual (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ)).values
      (F₀.bar.comp N.run.v))
    (hc : ∀ s, residue _ (M.c s) = seed N.words.B.w (F₀.bar.comp N.run.v) s) :
    Nonempty (W.Pullback S₀ M B c) := by
  letI : Fintype N.letters := Fintype.ofFinite _
  obtain ⟨φ,hφ⟩ := D.M.change M (f := U.coeff X.Coord)
    (fun s ↦ (hc s).trans (F₀.matches_origin hd D.centers s))
  haveI := base_local (σ := N.coords) (R := ChartRing U)
  obtain ⟨f,hf,hx⟩ := at_complete (maximalIdeal 𝔸) φ _
    (fun w ↦ map_nonunit j₀ _ (weights_small U Y S₀ w))
  refine ⟨full,Y,hY,F₀,hd,hm,hc,f,?_,?_⟩
  · rwa [show f.comp W.incl = φ from RingHom.ext hf]
  intro w
  rw [weight,map_add,map_one,hx,map_sub,map_one,add_comm,sub_add_cancel]

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ProjectedWords
section


/-! # The closed equations and matrix entries under change of presentation -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F₂ : FixedBase d p} {f : GK K →* F₂.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F₂.Γ}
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
variable [IsNoetherianRing (ChartRing U)] [IsNoetherianRing (MvPowerSeries N.coords (ChartRing U))]
    {F₀ : N.Compatible (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ))}
    {M : Presentation N.words.B.w e (Polar.induced (U.coeff X.Coord) χ)
      N.run.seq.kernels N.words.m i}
    {l : O →+* Λ}
variable [IsNoetherianRing (MvPowerSeries N.coords O)]
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
    {u : Space N X →+* Λ}
    {q : MvPowerSeries N.coords (ChartRing U) →+* Λ}
local notation "U₀" => MvPowerSeries N.coords O
local notation "C₀" => MvPowerSeries.C N.coords O
local notation "𝔸" => MvPowerSeries N.coords (ChartRing U)
local notation "j₀" => MvPowerSeries.C N.coords (ChartRing U)

namespace Projection

namespace Pullback
variable (F : W.Pullback S₀ M B c)


include F in
theorem tags (x) : (D.M.raw.t x).tag = (M.raw.t x).tag :=
  (D.tags x).trans (F.prescribed.2 x).1.symm

theorem coeff : F.pull.comp W.base = (j₀).comp (U.coeff X.Coord) := F.change.1

variable [Finite (ResidueField (ChartRing U))]

theorem matrix (g) :
    (F.pull.comp W.incl).mapMatrix (D.M.raw.t g).mat.val = (M.raw.t g).mat.val :=
  F.change.image F.full F.tags (fun _ ↦ rfl) g

omit [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite (ResidueField Λ)]
    [IsAdicComplete (maximalIdeal Λ) Λ] in
theorem global_eq (hi : M.ideal ≤ RingHom.ker q) :
    W.ideal true ≤ RingHom.ker (q.comp F.pull) :=
  (W.equation _ _).mpr (F.change.pulls_global F.full F.tags (fun _ ↦ rfl) hi)

end Pullback
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ProjectionCoordinates
section


/-! # Reading the common ambient map on the completed parameter ring -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F₂ : FixedBase d p} {f : GK K →* F₂.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F₂.Γ}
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
variable [IsNoetherianRing (ChartRing U)] [IsNoetherianRing (MvPowerSeries N.coords (ChartRing U))]
    {F₀ : N.Compatible (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ))}
    {M : Presentation N.words.B.w e (Polar.induced (U.coeff X.Coord) χ)
      N.run.seq.kernels N.words.m i}
    {l : O →+* Λ}
variable [IsNoetherianRing (MvPowerSeries N.coords O)]
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
    {u : Space N X →+* Λ}
    {q : MvPowerSeries N.coords (ChartRing U) →+* Λ}
local notation "U₀" => MvPowerSeries N.coords O
local notation "C₀" => MvPowerSeries.C N.coords O
local notation "𝔸" => MvPowerSeries N.coords (ChartRing U)
local notation "j₀" => MvPowerSeries.C N.coords (ChartRing U)

namespace Projection

namespace Pullback
variable (F : W.Pullback S₀ M B c)

variable (hq : ∀ z, (u.comp W.incl) (Polar.induced (MvPowerSeries.C N.coords O) χ z).val =
      (ω z).val)
local notation "t₀" => D.M.raw.repr (u.comp W.incl) hq
local notation "X₀" => D.M.raw.frames (u.comp W.incl) hq
local notation "b₀" => D.M.raw.marks (u.comp W.incl)


omit [IsAdicComplete (maximalIdeal Λ) Λ] [IsLocalRing Λ] [Finite (ResidueField Λ)] in
include F in
theorem records (s : N.coords) :
    record N.words.B.w t₀ X₀ b₀ s = (u.comp W.incl) (translated D.M.c s) := by
  rw [D.M.full_coordinates F.full s]
  exact record_map _ _ _ _ _ hq _

omit [IsAdicComplete (maximalIdeal Λ) Λ] [IsLocalRing Λ] [Finite (ResidueField Λ)] in
theorem pointed (hi : M.ideal ≤ RingHom.ker q) (hu : q.comp F.pull = u)
    (ha : (q.comp j₀).comp (U.charts.base X.Coord) = a₀)
    (hz : ∀ k, (q.comp j₀) (MvPowerSeries.X k) = z₀ k) :
    AtFlag M a₀ z₀ t₀ X₀ b₀ q := by
  refine ⟨⟨rfl,hi,fun s ↦ ?_⟩,ha,hz⟩
  rw [F.records hq,← hu]
  exact congrArg q (F.change.2 s).symm

omit [IsAdicComplete (maximalIdeal Λ) Λ] in
set_option maxHeartbeats 950000 in
theorem identify (hb : a₀.comp U.origin = u.comp W.base)
    (hv : AtFlag M a₀ z₀ t₀ X₀ b₀ q)
    (hw : ∀ w, q (j₀ (unitValues U F.Y S₀ w)) = u (W.weight w)) : q.comp F.pull = u := by
  letI : Fintype N.letters := Fintype.ofFinite _
  have he : (q.comp F.pull).comp W.base = u.comp W.base := by
    rw [RingHom.comp_assoc,F.coeff,← hb,← hv.2.1]
    rfl
  refine weights_ext (translated_ext (c := D.M.c) he ?_) ?_
  · intro s
    change q ((F.pull.comp W.incl) (translated D.M.c s)) = _
    rw [F.change.2,hv.1.2.2,F.records hq]
  intro w
  change q (F.pull (W.weight w)) = u (W.weight w)
  rw [F.weights,hw]

end Pullback
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.FlagTest
section


/-! # Flagged points in the affine chart and the equations defining their lifts -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F₂ : FixedBase d p} {f : GK K →* F₂.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F₂.Γ}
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
variable [IsNoetherianRing (ChartRing U)] [IsNoetherianRing (MvPowerSeries N.coords (ChartRing U))]
    {F₀ : N.Compatible (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ))}
    {M : Presentation N.words.B.w e (Polar.induced (U.coeff X.Coord) χ)
      N.run.seq.kernels N.words.m i}
    {l : O →+* Λ}
variable [IsNoetherianRing (MvPowerSeries N.coords O)]
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
    {u : Space N X →+* Λ}
    {q : MvPowerSeries N.coords (ChartRing U) →+* Λ}
local notation "U₀" => MvPowerSeries N.coords O
local notation "C₀" => MvPowerSeries.C N.coords O
local notation "𝔸" => MvPowerSeries N.coords (ChartRing U)
local notation "j₀" => MvPowerSeries.C N.coords (ChartRing U)

namespace Projection

namespace Pullback
variable (F : W.Pullback S₀ M B c)

variable [Finite Z] [CharP (ResidueField Λ) p] [Finite (ResidueField (ChartRing U))]


def Lift (F : W.Pullback S₀ M B c) (u : Space N X →+* Λ)
    (a₀ : U.old.S →+* Λ) (z₀ : X.Coord → Λ) (q : 𝔸 →+* Λ) : Prop :=
  M.ideal ≤ RingHom.ker q ∧ q.comp F.pull = u ∧
    (q.comp j₀).comp (U.charts.base X.Coord) = a₀ ∧ ∀ k, (q.comp j₀) (MvPowerSeries.X k) = z₀ k

def Test (W : D.Projection V) (S₀ : X.Directions) (U : X.Mixed V I₀ m)
    (B : Family.Bases X.F U.old.S) (u : Space N X →+* Λ) (a₀ : U.old.S →+* Λ)
    (z₀ : X.Coord → Λ) : Prop :=
  W.ideal true ≤ RingHom.ker u ∧ a₀.comp U.old.v = u.comp W.old ∧
    ∃ hz : ∀ k, z₀ k ∈ maximalIdeal Λ, W.point S₀ u (view U B a₀ z₀ hz)

variable {F}

omit [Finite Z] [CharP (ResidueField Λ) p] [IsAdicComplete (maximalIdeal Λ) Λ]
    [Finite (ResidueField (ChartRing U))] [IsNoetherianRing Λ] [IsLocalRing Λ]
    [Finite (ResidueField Λ)] in
theorem Lift.base (h : F.Lift u a₀ z₀ q) : a₀.comp U.origin = u.comp W.base := by
  rw [← h.2.2.1,← h.2.1]
  exact congrArg q.comp F.coeff.symm

omit [Finite Z] [CharP (ResidueField Λ) p] [IsAdicComplete (maximalIdeal Λ) Λ]
    [Finite (ResidueField (ChartRing U))] [IsNoetherianRing Λ] in
theorem Lift.small (h : F.Lift u a₀ z₀ q) (k) : z₀ k ∈ maximalIdeal Λ := by
  haveI := toward_finite (q.comp j₀)
  rw [← h.2.2.2 k]
  exact map_nonunit (q.comp j₀) _ (variable_mem _)

omit [Finite Z] [CharP (ResidueField Λ) p] [IsAdicComplete (maximalIdeal Λ) Λ]
    [IsNoetherianRing Λ] [IsLocalRing Λ] [Finite (ResidueField Λ)] in
theorem Lift.core (h : F.Lift u a₀ z₀ q) : W.ideal true ≤ RingHom.ker u :=
  h.2.1 ▸ F.global_eq h.1

end Pullback
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.TestRestriction
section


/-! # Specialization of the fixed weight functions at a pointed solution -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F₂ : FixedBase d p} {f : GK K →* F₂.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F₂.Γ}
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
variable [IsNoetherianRing (ChartRing U)] [IsNoetherianRing (MvPowerSeries N.coords (ChartRing U))]
    {F₀ : N.Compatible (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ))}
    {M : Presentation N.words.B.w e (Polar.induced (U.coeff X.Coord) χ)
      N.run.seq.kernels N.words.m i}
    {l : O →+* Λ}
variable [IsNoetherianRing (MvPowerSeries N.coords O)]
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
    {u : Space N X →+* Λ}
    {q : MvPowerSeries N.coords (ChartRing U) →+* Λ}
local notation "U₀" => MvPowerSeries N.coords O
local notation "C₀" => MvPowerSeries.C N.coords O
local notation "𝔸" => MvPowerSeries N.coords (ChartRing U)
local notation "j₀" => MvPowerSeries.C N.coords (ChartRing U)

namespace Projection

namespace Pullback
variable (F : W.Pullback S₀ M B c)

variable [Finite Z] [CharP (ResidueField Λ) p] [Finite (ResidueField (ChartRing U))]

variable (h₀ : W.ideal true ≤ RingHom.ker u)
    (hq : ∀ z, (u.comp W.incl) (Polar.induced (MvPowerSeries.C N.coords O) χ z).val =
      (ω z).val)
local notation "t₀" => D.M.raw.repr (u.comp W.incl) hq
local notation "X₀" => D.M.raw.frames (u.comp W.incl) hq
local notation "b₀" => D.M.raw.marks (u.comp W.incl)

include h₀ hq

omit [Finite Z] [CharP (ResidueField Λ) p] [Finite (ResidueField (ChartRing U))]
    [IsAdicComplete (maximalIdeal Λ) Λ] in
theorem residual (hb : a₀.comp U.origin = u.comp W.base) :
    Residual F.compat M a₀ t₀ X₀ b₀ :=
  (D.near _ hq ((W.equation u true).mp h₀)).residual F.residue D.centers
    F.prescribed F.origin hb

omit [Finite Z] [CharP (ResidueField Λ) p] [Finite (ResidueField (ChartRing U))]
    [IsAdicComplete (maximalIdeal Λ) Λ] in
include F in
set_option maxHeartbeats 900000 in
theorem test_weight (hb : a₀.comp U.origin = u.comp W.base)
    (hr : fitted N t₀ X₀ r) (hv : AtFlag M a₀ z₀ t₀ X₀ b₀ q)
    (hz : ∀ k, z₀ k ∈ maximalIdeal Λ) (w : X.WeightIndex) :
    q (j₀ (unitValues U F.Y S₀ w)) = FullSpace.prescribed S₀ r (view U B a₀ z₀ hz) w := by
  have H := D.solution _ hq ((W.equation _ _).mp h₀)
  exact (F.residual h₀ hq hb).weights H hr F.data hv hz w.1
    ((S₀ w.1).atUnit w.2.2) ((X.idx w.1).symm w.2.1)

end Pullback
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.IncidenceLift
section


/-! # Every point of the affine incidence chart determines a unique homomorphism -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F₂ : FixedBase d p} {f : GK K →* F₂.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F₂.Γ}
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
variable [IsNoetherianRing (ChartRing U)] [IsNoetherianRing (MvPowerSeries N.coords (ChartRing U))]
    {F₀ : N.Compatible (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ))}
    {M : Presentation N.words.B.w e (Polar.induced (U.coeff X.Coord) χ)
      N.run.seq.kernels N.words.m i}
    {l : O →+* Λ}
variable [IsNoetherianRing (MvPowerSeries N.coords O)]
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
    {u : Space N X →+* Λ}
    {q : MvPowerSeries N.coords (ChartRing U) →+* Λ}
local notation "U₀" => MvPowerSeries N.coords O
local notation "C₀" => MvPowerSeries.C N.coords O
local notation "𝔸" => MvPowerSeries N.coords (ChartRing U)
local notation "j₀" => MvPowerSeries.C N.coords (ChartRing U)

namespace Projection

namespace Pullback
variable (F : W.Pullback S₀ M B c)

variable [Finite Z] [CharP (ResidueField Λ) p] [Finite (ResidueField (ChartRing U))]

variable (u : Space N X →+* Λ)
local notation "χ₀" => Polar.induced (u.comp W.base) χ

include F
omit [Finite (ResidueField (ChartRing U))] in
set_option maxHeartbeats 2400000 in
theorem unique_lift (hu : Test W S₀ U B u a₀ z₀) :
    ∃! q : 𝔸 →+* Λ, F.Lift u a₀ z₀ q := by
  have hq (z) : (u.comp W.incl) (Polar.induced C₀ χ z).val = (χ₀ z).val := rfl
  obtain ⟨h₀,ha,hz,hw⟩ := hu
  have h' := (W.equation _ _).mp h₀
  obtain ⟨v,hv,hr⟩ := D.matrices _ hq h'
  obtain ⟨hb,hC,he⟩ := (W.flag (S₀ := S₀) (U := U) (u := u) (a₀ := a₀) (hq := hq) hr hv B hz).mp ⟨ha,hw⟩
  have H := D.solution _ hq h'
  obtain ⟨q,hp,huq⟩ := ((F.residual h₀ hq hb).represents H hr F.data).mp hC
  have eq : q.comp F.pull = u := F.identify hq hb hp fun w ↦
    (F.test_weight h₀ hq hb hr hp hz w).trans (congrFun he w)
  exact ⟨q,⟨hp.1.2.1,eq,hp.2⟩,fun b hl ↦
    huq b (F.pointed hq hl.1 hl.2.1 hl.2.2.1 hl.2.2.2)⟩

end Pullback
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.IncidenceSpecialize
section


/-! # Every morphism out of the completed ring satisfies the affine flag conditions -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F₂ : FixedBase d p} {f : GK K →* F₂.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F₂.Γ}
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
variable [IsNoetherianRing (ChartRing U)] [IsNoetherianRing (MvPowerSeries N.coords (ChartRing U))]
    {F₀ : N.Compatible (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ))}
    {M : Presentation N.words.B.w e (Polar.induced (U.coeff X.Coord) χ)
      N.run.seq.kernels N.words.m i}
    {l : O →+* Λ}
variable [IsNoetherianRing (MvPowerSeries N.coords O)]
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
    {u : Space N X →+* Λ}
    {q : MvPowerSeries N.coords (ChartRing U) →+* Λ}
local notation "U₀" => MvPowerSeries N.coords O
local notation "C₀" => MvPowerSeries.C N.coords O
local notation "𝔸" => MvPowerSeries N.coords (ChartRing U)
local notation "j₀" => MvPowerSeries.C N.coords (ChartRing U)

namespace Projection

namespace Pullback
variable (F : W.Pullback S₀ M B c)

variable [Finite Z] [CharP (ResidueField Λ) p] [Finite (ResidueField (ChartRing U))]

variable {F}
local notation "χ₀" => Polar.induced (u.comp W.base) χ

omit [CharP (ResidueField Λ) p] in
set_option maxHeartbeats 1800000 in
theorem Lift.test (hl : F.Lift u a₀ z₀ q) : Test W S₀ U B u a₀ z₀ := by
  have hq (z) : (u.comp W.incl) (Polar.induced C₀ χ z).val = (χ₀ z).val := rfl
  have h₀ := hl.core
  have h' := (W.equation _ _).mp h₀
  obtain ⟨v,hv,hr⟩ := D.matrices _ hq h'
  have H := D.solution _ hq h'
  have hp := F.pointed hq hl.1 hl.2.1 hl.2.2.1 hl.2.2.2
  have hC := conditions U B F.data ((F.residual h₀ hq hl.base).reads H hr hp)
  have he : FullSpace.prescribed S₀ v (view U B a₀ z₀ hl.small) = u ∘ W.weight := by
    funext w
    rw [← F.test_weight h₀ hq hl.base hr hp hl.small w,← F.weights]
    exact DFunLike.congr_fun hl.2.1 _
  obtain ⟨ha,hw⟩ := (W.flag (S₀ := S₀) (U := U) (u := u) (a₀ := a₀) (hq := hq) hr hv B hl.small).mpr ⟨hl.base,hC,he⟩
  exact ⟨h₀,ha,hl.small,hw⟩

end Pullback
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.RecognizeFlags
section




/-! # The marked presentation represents the incidence functor at a flag -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F₂ : FixedBase d p} {f : GK K →* F₂.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F₂.Γ}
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
variable [IsNoetherianRing (ChartRing U)] [IsNoetherianRing (MvPowerSeries N.coords (ChartRing U))]
    {F₀ : N.Compatible (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ))}
    {M : Presentation N.words.B.w e (Polar.induced (U.coeff X.Coord) χ)
      N.run.seq.kernels N.words.m i}
    {l : O →+* Λ}
variable [IsNoetherianRing (MvPowerSeries N.coords O)]
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
    {u : Space N X →+* Λ}
    {q : MvPowerSeries N.coords (ChartRing U) →+* Λ}
local notation "U₀" => MvPowerSeries N.coords O
local notation "C₀" => MvPowerSeries.C N.coords O
local notation "𝔸" => MvPowerSeries N.coords (ChartRing U)
local notation "j₀" => MvPowerSeries.C N.coords (ChartRing U)

namespace Projection

namespace Pullback
variable (F : W.Pullback S₀ M B c)

open Incidence

def condition (W : D.Projection V) (S₀ : X.Directions) (U : X.Mixed V I₀ m)
    (B : Family.Bases X.F U.old.S) : Condition (Space N X) U.old.S X.Coord :=
  fun _ _ _ y ↦ Test W S₀ U B y.base y.aux y.z

def reading : Reading (Space N X) U.old.S X.Coord 𝔸 :=
  ⟨F.pull, (j₀).comp (U.charts.base X.Coord),fun k ↦ j₀ (MvPowerSeries.X k)⟩

variable [Finite Z] [Finite (ResidueField (ChartRing U))]

set_option maxHeartbeats 1600000 in
theorem represents : Recognizes p (condition W S₀ U B) F.reading M.ideal := by
  intro Λ _ _ h
  haveI := h.noetherian
  haveI := h.complete
  haveI := h.residue
  haveI := h.prime
  constructor
  · intro q hq
    exact Lift.test (F := F) (q := q) ⟨hq,rfl,rfl,fun _ ↦ rfl⟩
  intro y hy
  obtain ⟨f,⟨hf,hb,ha,hz⟩,hu⟩ :=
    F.unique_lift (a₀ := y.aux) (z₀ := y.z) y.base hy
  refine ⟨f,⟨hf,Reading.ext hb ha hz⟩,fun q hq ↦ ?_⟩
  exact hu _ ⟨hq.1,congrArg Reading.base hq.2,congrArg Reading.aux hq.2,
    congrFun (congrArg Reading.z hq.2)⟩

end Pullback
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ProjectedFamily
section




/-! # The matrix incidence problem associated to the marked ambient space -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F₂ : FixedBase d p} {f : GK K →* F₂.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F₂.Γ}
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
variable [IsNoetherianRing (ChartRing U)] [IsNoetherianRing (MvPowerSeries N.coords (ChartRing U))]
    {F₀ : N.Compatible (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ))}
    {M : Presentation N.words.B.w e (Polar.induced (U.coeff X.Coord) χ)
      N.run.seq.kernels N.words.m i}
    {l : O →+* Λ}
variable [IsNoetherianRing (MvPowerSeries N.coords O)]
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
    {u : Space N X →+* Λ}
    {q : MvPowerSeries N.coords (ChartRing U) →+* Λ}
local notation "U₀" => MvPowerSeries N.coords O
local notation "C₀" => MvPowerSeries.C N.coords O
local notation "𝔸" => MvPowerSeries N.coords (ChartRing U)
local notation "j₀" => MvPowerSeries.C N.coords (ChartRing U)

namespace Projection

open Incidence
set_option maxHeartbeats 1200000

def family (W : D.Projection V) (S₀ : X.Directions) :
    FlagFamily (Space N X) (fun k : X.t ↦ X.idx k) where
  I := W.ideal true
  L k := L.oldGroup k
  D k := ULift.{u} (Option (Fin (X.ord k).D))
  M := W.mat
  pick k v := match v.down with
    | none => (X.ord k).gen
    | some t => (S₀ k).atUnit t
  diag k v r := match v.down with
    | none => 1
    | some t => W.weight ⟨k,X.idx k r,t⟩

variable {A₀ : Type u} [CommRing A₀] {s₀ : V.R →+* A₀} {v₀ : A₀ →+* Λ}
    {Z₀ : X.Frames Λ}

omit [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite (ResidueField Λ)]
    [IsAdicComplete (maximalIdeal Λ) Λ] in
theorem lies : (W.family S₀).Lies W.old s₀ u v₀ Z₀ ↔
    W.ideal true ≤ RingHom.ker u ∧ v₀.comp s₀ = u.comp W.old ∧ W.point S₀ u Z₀ := by
  constructor
  · intro h
    refine ⟨h.ideal,h.comp,h.preserve,fun k r ↦ ?_,fun k t r ↦ h.graded k ⟨some t⟩ r⟩
    exact (h.graded k ⟨none⟩ r).trans (map_one u)
  rintro ⟨h,hv,hZ⟩
  refine ⟨h,hv,hZ.stable,fun k t r ↦ ?_⟩
  obtain ⟨t⟩ := t
  cases t with
  | none => exact (hZ.tor k r).trans (map_one u).symm
  | some t => exact hZ.param k t r

def separated (W : D.Projection V) (P : Ideal (Space N X)) :=
  ∀ k : X.t, ∀ x y : Fin (Fintype.card ι), x ≠ y →
    ∃ t, W.weight ⟨k,x,t⟩ - W.weight ⟨k,y,t⟩ ∉ P

theorem rigid {P₀ : Ideal (Space N X)} (h : W.separated P₀) : (W.family S₀).Rigid P₀ := by
  intro E _ _ u he K S _ _ l s a b U V hU hV
  have hp {a : S →+* E} {U : X.Frames E} (hh : (W.family S₀).Lies l s u a U) :
      W.point S₀ u U :=
    ⟨hh.preserve,fun k r ↦ (hh.graded k ⟨none⟩ r).trans (map_one u),
      fun k t r ↦ hh.graded k ⟨some t⟩ r⟩
  have hd : X.distinctWeights (u ∘ W.weight) := by
    intro k x y eq
    refine Classical.byContradiction fun hn ↦ ?_
    obtain ⟨t,ht⟩ := h k x y hn
    apply ht
    rw [← he,RingHom.mem_ker,map_sub]
    exact sub_eq_zero.mpr (congrFun eq t)
  intro k i r hi
  exact ((FlaggedPoint.single (hp hU) (hp hV) hd) k).1 i r (lt_of_not_ge hi)

omit [IsNoetherianRing (ChartRing U)] [IsNoetherianRing (MvPowerSeries N.coords (ChartRing U))]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)]
    [IsAdicComplete (maximalIdeal Λ) Λ] in
theorem cell (y : Reading (Space N X) U.old.S X.Coord Λ) :
    (W.family S₀).cell W.old U.old.v B Λ y ↔ Pullback.condition W S₀ U B Λ y := by
  constructor
  · rintro ⟨hz,hl⟩
    obtain ⟨hi,ha,hp⟩ := lies.mp hl
    exact ⟨hi,ha,hz,hp⟩
  rintro ⟨hi,ha,hz,hp⟩
  exact ⟨hz,lies.mpr ⟨hi,ha,hp⟩⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
