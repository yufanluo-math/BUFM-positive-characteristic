import CoreBatch00261
import BUFM.LocalFlag
import BUFM.AmbientSpan
import CoreBatch00262
import BUFM.UnramifiedBranch
import BUFM.CommonDomain
import BUFM.ChosenImage


-- BUFM.SpaceResidue
section


/-! # The ambient space and the old ring induce the same residue field -/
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

theorem over (W : D.Projection V) (hO : Coefficient p O) (CA : CommutativeAlgebra.{u}) :
    OverRing W.base := by
  letI : Fintype N.letters := Fintype.ofFinite _
  haveI := hO.noetherian
  haveI := hO.complete
  haveI := hO.residue
  exact (formal_over (R := O) CA N.coords).adjoin CA X.WeightIndex

theorem old_onto (W : D.Projection V) (hO : Coefficient p O) (CA : CommutativeAlgebra.{u}) :
    Function.Surjective ((residue (Space N X)).comp W.old) := by
  intro y
  obtain ⟨x,hx⟩ := (W.over hO CA).onto y
  exact ⟨V.l x,(DFunLike.congr_fun (W.origin (residue (Space N X))) x).trans hx⟩

include W in
theorem space_coeff (hO : Coefficient p O) (CA : CommutativeAlgebra.{u}) :
    Coefficient p (Space N X) := by
  have H := W.over hO CA
  haveI := hO.prime
  haveI := H.finite
  haveI := toward_finite W.base
  exact ⟨H.noeth,H.complete,H.finite,push_char W.base⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.MatchedProjection
section




/-! # The comparison isomorphism preserves the ambient projection -/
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


variable [Finite Z] [Finite (ResidueField (ChartRing U))]
    {Y₀ A₀ : Type u} [TopologicalSpace Y₀] [CommRing A₀] {x₀ : Y₀}
    {s₀ : V.R →+* A₀} {P₀ : Incidence.Projection (Space N X) Y₀}
    {D₀ : FlagFamily.LocalFlag p (W.family S₀) W.old s₀ P₀ x₀}

theorem recognizes :
    Recognizes p ((W.family S₀).cell W.old U.old.v B) F.reading M.ideal := by
  intro Λ _ _ hΛ
  obtain ⟨hf,hu⟩ := F.represents Λ hΛ
  exact ⟨fun q hq ↦ (cell (U := U) (B := B) (W := W) (S₀ := S₀) _).mpr (hf q hq),fun y hy ↦ hu y ((cell (U := U) (B := B) (W := W) (S₀ := S₀) y).mp hy)⟩

include F in
set_option maxHeartbeats 1800000 in
theorem affine (CA : CommutativeAlgebra.{u}) (H : QuasiFinite.{u}) (hs : s₀.Finite)
    (hc : Coefficient p (ChartRing U)) (h : D₀.Matches U.old.v B) :
    ∃ J₀ : AffineBranch P₀ x₀ M.ideal,
      J₀.c.comp J₀.j = (Ideal.Quotient.mk M.ideal).comp F.pull ∧
      ∀ a, Generic a → W.separated (P₀.atPoint (J₀.incl a)) → finiteAt J₀.j a := by
  letI : Fintype N.letters := Fintype.ofFinite _
  haveI := hc.complete
  haveI := hc.prime
  haveI := Ideal.Quotient.nontrivial (h.proper F.recognizes)
  haveI := IsLocalRing.of_surjective' (Ideal.Quotient.mk M.ideal) Ideal.Quotient.mk_surjective
  have hq := (series_quotient (ChartRing U) CA (Ideal.Quotient.mk M.ideal)
    Ideal.Quotient.mk_surjective (p := p)).1
  obtain ⟨J₀,he,hf⟩ := h.model F.recognizes hq hs H
  exact ⟨J₀,he,fun a ha hw ↦ hf a ha (rigid hw)⟩

end Pullback
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ProjectionSpan
section


/-! # Spanning and purity on the normalized incidence scheme -/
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

abbrev ambientMatrix (W : D.Projection V) (g : N.words.B.U) : Matrix ι ι (Space N X) :=
  W.incl.mapMatrix (D.M.raw.t g).mat.val

variable [Fintype (Polar.Cells Q)]
abbrev spanning (W : D.Projection V) :=
  ambientSpan Q W.ambientMatrix (N.base.q.comp N.run.v)
def comparison (W : D.Projection V) (P : Ideal (Space N X)) :=
  W.spanning P ∧ W.separated P

theorem comparison_up {P P' : Ideal (Space N X)} (hp : W.comparison P) (hle : P' ≤ P) :
    W.comparison P' := by
  refine ⟨ambient_up hp.1 hle,fun k x y h ↦ ?_⟩
  obtain ⟨t,ht⟩ := hp.2 k x y h
  exact ⟨t,fun e ↦ ht (hle e)⟩

namespace Pullback
variable (F : W.Pullback S₀ M B c)

open Incidence


variable [Finite Z] [Finite (ResidueField (ChartRing U))]
    {Y₀ A₀ : Type u} [TopologicalSpace Y₀] [CommRing A₀] {x₀ : Y₀}
    {s₀ : V.R →+* A₀} {P₀ : Incidence.Projection (Space N X) Y₀}
    {D₀ : FlagFamily.LocalFlag p (W.family S₀) W.old s₀ P₀ x₀}

variable {J₀ : AffineBranch P₀ x₀ M.ideal}
omit [Fintype (Polar.Cells Q)] [Finite Z] in
theorem reads (he : J₀.c.comp J₀.j = (Ideal.Quotient.mk M.ideal).comp F.pull) :
    M.Reads J₀ W.ambientMatrix := by
  intro g
  rw [he]
  exact congrArg (Ideal.Quotient.mk M.ideal).mapMatrix (F.matrix g)

include F in
set_option maxHeartbeats 1200000 in
theorem completed (CA : CommutativeAlgebra.{u}) (H : QuasiFinite.{u}) (hs : s₀.Finite)
    (hc : Coefficient p (ChartRing U)) (h : D₀.Matches U.old.v B)
    (hg : Compatible.Good N M (N.fullDim δ)) :
    Nonempty (CompletedChart P₀ x₀ (fun y ↦ W.spanning (P₀.atPoint y))
      W.comparison (N.fullDim δ)) := by
  obtain ⟨J₀,he,hf⟩ := F.affine CA H hs hc h
  exact ⟨{ T := 𝔸
           I := M.ideal
           D := J₀
           span := Compatible.Spanning N M
           pulls := fun b ↦ (Presentation.reads_span J₀ (F.reads he) b).mp
           normal := hg.2
           pure := hg.1
           finite := fun b hb h₀ ↦ hf b hb h₀.2 }⟩

end Pullback
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ClosedCompletion
section



/-! # The normal spanning locus at an arbitrary closed flag -/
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
variable [IsNoetherianRing (MvPowerSeries N.coords O)]
namespace Ambient
variable (H : N.FullHypotheses X e χ G gap)
    {D : N.Ambient e χ H.j i} {S₀ : X.Directions} {W : D.Projection V}
    {u : Space N X →+* Λ}
    {q : MvPowerSeries N.coords (ChartRing U) →+* Λ}
local notation "U₀" => MvPowerSeries N.coords O
local notation "C₀" => MvPowerSeries.C N.coords O
local notation "𝔸" => MvPowerSeries N.coords (ChartRing U)
local notation "j₀" => MvPowerSeries.C N.coords (ChartRing U)

namespace Projection

open Incidence

variable {Y₀ A₀ : Type u} [TopologicalSpace Y₀] [CommRing A₀] {x₀ : Y₀}
    {s₀ : V.R →+* A₀} {P₀ : Incidence.Projection (Space N X) Y₀}
    [Finite Z] [Nonempty ι] [Fintype (Polar.Cells Q)]
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (QF : QuasiFinite.{u}) (EL : EtaleLifts.{u})

variable (D₀ : FlagFamily.LocalFlag p (W.family S₀) W.old s₀ P₀ x₀)

include DP CA QF norm in
set_option maxHeartbeats 2500000 in
theorem at_center (hs : s₀.Finite) (hm : X.OldSize m δ) (hc : V.locus c ≤ I₀)
    (h : D₀.Matches U.old.v B) :
    Nonempty (CompletedChart P₀ x₀ (fun y ↦ W.spanning (P₀.atPoint y))
      W.comparison (N.fullDim δ)) := by
  letI : Fintype N.letters := Fintype.ofFinite _
  have hco := (U.geometry X.Coord DP CA).1
  haveI := hco.noetherian
  haveI := hco.residue
  haveI := hco.complete
  haveI := hco.prime
  obtain ⟨hno,hac⟩ := CA.complete (ChartRing U) N.coords
  obtain ⟨Y,hY⟩ := realize U B H.full hco hc
  obtain ⟨F₀,hF⟩ := H.compatible Y
  obtain ⟨M,hM,hc₀⟩ := F₀.pointed H.point CA i
  obtain ⟨F⟩ := W.pullback S₀ H.full hY hF hM hc₀
  exact F.completed CA QF hs hco h (H.good F₀ DP CA norm hm hY M hM)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.AllClosedFlags
section



/-! # Purity at all closed points, including nonrational flags -/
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
variable [IsNoetherianRing (MvPowerSeries N.coords O)]
namespace Ambient
variable (H : N.FullHypotheses X e χ G gap)
    {D : N.Ambient e χ H.j i} {S₀ : X.Directions} {W : D.Projection V}
    {u : Space N X →+* Λ}
    {q : MvPowerSeries N.coords (ChartRing U) →+* Λ}
local notation "U₀" => MvPowerSeries N.coords O
local notation "C₀" => MvPowerSeries.C N.coords O
local notation "𝔸" => MvPowerSeries N.coords (ChartRing U)
local notation "j₀" => MvPowerSeries.C N.coords (ChartRing U)

namespace Projection

open Incidence

variable {Y₀ A₀ : Type u} [TopologicalSpace Y₀] [CommRing A₀] {x₀ : Y₀}
    {s₀ : V.R →+* A₀} {P₀ : Incidence.Projection (Space N X) Y₀}
    [Finite Z] [Nonempty ι] [Fintype (Polar.Cells Q)]
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (QF : QuasiFinite.{u}) (EL : EtaleLifts.{u})

variable (D₀ : FlagFamily.LocalFlag p (W.family S₀) W.old U.old.v P₀ x₀)

include DP CA QF EL norm D₀ in
set_option maxHeartbeats 2400000 in
theorem at_all (hO : Coefficient p O) (hm : X.OldSize m δ) (hc : V.locus c ≤ I₀) :
    Nonempty (CompletedChart P₀ x₀ (fun y ↦ W.spanning (P₀.atPoint y))
      W.comparison (N.fullDim δ)) := by
  obtain ⟨E⟩ := EL U.old.coeff U.old.normal D₀.formal.ring D₀.v
  let Z := U.old.extend E.above
  obtain ⟨C₀'⟩ := Family.product DP CA Z.coeff Z.normal Z.dim X.F X.Support
  let U' : X.Mixed V I₀ m := ⟨Z,C₀'⟩
  choose B hB using fun k : X.t ↦ lift_matrix
    (GeneralLinearGroup.map E.e.symm.toRingHom (GeneralLinearGroup.map (residue D₀.T) (D₀.U k)))
  have h' : Incidence.change (E.e.toRingHom.comp (residue E.A)) B =
      Incidence.change (residue D₀.T) D₀.U := by
    funext k
    change GeneralLinearGroup.map E.e.toRingHom (GeneralLinearGroup.map (residue E.A) (B k)) = _
    rw [hB]
    exact Units.ext (Matrix.ext fun i j ↦ E.e.apply_symm_apply _)
  have h : D₀.Matches U'.old.v B := D₀.extend (W.old_onto hO CA) E.above h'
  exact at_center H DP CA norm QF D₀ U.old.finite hm hc (U := U') h

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.PullOldPrime
section


/-! # Contraction from a chart to the old ring -/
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


variable [Finite Z] [Finite (ResidueField (ChartRing U))]
    [Fintype (Polar.Cells Q)] {J₁ : Ideal (MvPowerSeries N.coords (ChartRing U))}

omit [Fintype (Polar.Cells Q)] in
set_option maxHeartbeats 1100000 in
theorem old_eq (hc : Coefficient p (ChartRing U)) (CA : CommutativeAlgebra.{u})
    (hj : M.ideal ≤ J₁) (hp : J₁.IsPrime) :
    ((Ideal.Quotient.mk J₁).comp F.pull).comp W.old =
      ((Ideal.Quotient.mk J₁).comp j₀).comp (U.oldMap X.Coord) := by
  letI : Fintype N.letters := Fintype.ofFinite _
  haveI := hc.complete
  haveI := hc.prime
  let q := Ideal.Quotient.mk J₁
  haveI := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have hq := (series_quotient (ChartRing U) CA q Ideal.Quotient.mk_surjective (p := p)).1
  haveI := hq.complete
  haveI := hq.noetherian
  haveI := hq.residue
  have he : M.ideal ≤ RingHom.ker q := by rwa [show q = Ideal.Quotient.mk J₁ from rfl,Ideal.mk_ker]
  have h := (F.represents _ hq).1 q he
  exact h.2.1.symm

omit [Fintype (Polar.Cells Q)] in
set_option maxHeartbeats 900000 in
theorem old_prime (hc : Coefficient p (ChartRing U)) (CA : CommutativeAlgebra.{u})
    (hj : M.ideal ≤ J₁) (hp : J₁.IsPrime)
    (hd : Ideal.comap j₀ J₁ = ⊥) :
    Ideal.comap W.old (Ideal.comap F.pull J₁) = I₀ := by
  have he := congrArg RingHom.ker (F.old_eq hc CA hj hp)
  rw [← RingHom.comap_ker,← RingHom.comap_ker,Ideal.mk_ker,← RingHom.comap_ker,
    ← RingHom.comap_ker,Ideal.mk_ker,hd,← RingHom.ker_eq_comap_bot,U.oldKernel] at he
  exact he

open Dual
omit [Finite Z] in
theorem spanning (hj : M.SpansAt (N.base.q.comp N.run.v) J₁) :
    W.spanning (Ideal.comap F.pull J₁) := by
  obtain ⟨ys,hy,h⟩ := hj
  refine ⟨ys,hy,fun he ↦ h ?_⟩
  have he' : F.pull (basisDet Q (W.ambientMatrix ∘ ys)) = M.raw.basisElement ys := by
    rw [Raw.basisElement,basisDet,basisDet,RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦
      congrArg (fun z ↦ z i.val.1 i.val.2) (F.matrix (ys j)))
  rw [← he']
  exact he


end Pullback
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.PullWeights
section



/-! # Distinguishing the inertia characters at a prime dominating the coefficient base -/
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


variable [Finite Z] [Finite (ResidueField (ChartRing U))]
    [Fintype (Polar.Cells Q)] {J₁ : Ideal (MvPowerSeries N.coords (ChartRing U))}

omit [Fintype (Polar.Cells Q)] [Finite Z] in
set_option maxHeartbeats 1500000 in
theorem separated [CharP (ResidueField (ChartRing U)) p]
    (hp : J₁.IsPrime) (hd : Ideal.comap j₀ J₁ = ⊥) :
    W.separated (Ideal.comap F.pull J₁) := by
  have lift : ∃ (E : Type u) (_ : Field E) (f : 𝔸 →+* E), RingHom.ker f = J₁ :=
    ⟨FractionRing (𝔸 ⧸ J₁),inferInstance,fieldPoint J₁,
      fieldPoint_ker (P := J₁) (i := RingHom.id (FractionRing (𝔸 ⧸ J₁)))⟩
  obtain ⟨E,_,f,hk⟩ := lift
  have hi : Function.Injective (f.comp j₀) := by
    rw [RingHom.injective_iff_ker_eq_bot,← RingHom.comap_ker,hk,hd]
  have he : X.distinctWeights ((f.comp F.pull) ∘ W.weight) := by
    have hh : ((f.comp F.pull) ∘ W.weight) = (f.comp j₀) ∘ unitValues U F.Y S₀ :=
      funext fun w ↦ congrArg f (F.weights w)
    rw [hh]
    exact F.data.separated S₀ _ hi
  intro k x y hn
  refine Classical.byContradiction fun h ↦ hn (he k ?_)
  funext t
  have ht : W.weight ⟨k,x,t⟩ - W.weight ⟨k,y,t⟩ ∈ Ideal.comap F.pull J₁ :=
    Classical.byContradiction fun hh ↦ h ⟨t,hh⟩
  rw [← hk,RingHom.comap_ker,RingHom.mem_ker,map_sub] at ht
  exact sub_eq_zero.mp ht

end Pullback
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.IndicatedBranch
section




/-! # The image of a distinguished component through the prescribed flag -/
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


variable [Finite Z] [Finite (ResidueField (ChartRing U))]
    {Y₀ A₀ : Type u} [TopologicalSpace Y₀] [CommRing A₀] {x₀ : Y₀}
    {s₀ : V.R →+* A₀} {P₀ : Incidence.Projection (Space N X) Y₀}
    {D₀ : FlagFamily.LocalFlag p (W.family S₀) W.old s₀ P₀ x₀}

variable [Fintype (Polar.Cells Q)] {J₁ : Ideal (MvPowerSeries N.coords (ChartRing U))}

set_option maxHeartbeats 1700000 in
theorem selected (CA : CommutativeAlgebra.{u}) (H : QuasiFinite.{u}) (hs : s₀.Finite)
    (hc : Coefficient p (ChartRing U)) (h : D₀.Matches U.old.v B)
    (LD : LocalDimensions.{u}) (hx : IsClosed ({x₀} : Set Y₀))
    (hj : J₁ ∈ M.ideal.minimalPrimes)
    (hu : ∀ J ∈ M.ideal.minimalPrimes, J = J₁)
    (hsp : M.SpansAt (N.base.q.comp N.run.v) J₁) (hd : Ideal.comap j₀ J₁ = ⊥) :
    ∃ a : Chosen Y₀, a.flag = x₀ ∧ P₀.atPoint a.generic = Ideal.comap F.pull J₁ ∧
      W.comparison (P₀.atPoint a.generic) ∧ Ideal.comap W.old (P₀.atPoint a.generic) = I₀ := by
  obtain ⟨J₀,he,_⟩ := F.affine CA H hs hc h
  obtain ⟨a,ha,ha'⟩ := J₀.image LD hx he hu
  haveI := hc.prime
  refine ⟨a,ha,ha',?_⟩
  rw [ha']
  exact ⟨⟨F.spanning hsp,F.separated hj.1.1 hd⟩,F.old_prime hc CA hj.1.2 hj.1.1 hd⟩

end Pullback
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.NormalizedLocus
section


/-! # The image dimension on the locus of separated weights -/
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
variable [IsNoetherianRing (MvPowerSeries N.coords O)]
namespace Ambient
variable (H : N.FullHypotheses X e χ G gap)
    {D : N.Ambient e χ H.j i} {S₀ : X.Directions} {W : D.Projection V}
    {u : Space N X →+* Λ}
    {q : MvPowerSeries N.coords (ChartRing U) →+* Λ}
local notation "U₀" => MvPowerSeries N.coords O
local notation "C₀" => MvPowerSeries.C N.coords O
local notation "𝔸" => MvPowerSeries N.coords (ChartRing U)
local notation "j₀" => MvPowerSeries.C N.coords (ChartRing U)

namespace Projection

open Incidence

variable {Y₀ A₀ : Type u} [TopologicalSpace Y₀] [CommRing A₀] {x₀ : Y₀}
    {s₀ : V.R →+* A₀} {P₀ : Incidence.Projection (Space N X) Y₀}
    [Finite Z] [Nonempty ι] [Fintype (Polar.Cells Q)]
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (QF : QuasiFinite.{u}) (EL : EtaleLifts.{u})

open TopologicalSpace
variable (LD : LocalDimensions.{u}) [NoetherianSpace Y₀] [T0Space Y₀]
    (pts : ∀ x : Y₀, IsClosed ({x} : Set Y₀) →
      Nonempty (FlagFamily.LocalFlag p (W.family S₀) W.old U.old.v P₀ x))

include DP CA QF EL norm LD pts in
set_option maxHeartbeats 1300000 in
theorem normalized (hO : Coefficient p O) (hm : X.OldSize m δ) (hc : V.locus c ≤ I₀) :
    P₀.Dimension W.comparison (N.fullDim δ) ∧
      ∀ x, W.spanning (P₀.atPoint x) → UniqueAt x := by
  have h := space_coeff (W := W) hO CA
  haveI := h.noetherian
  haveI := h.complete
  have charts (x) (hx : IsClosed ({x} : Set Y₀)) :
      Nonempty (CompletedChart P₀ x (fun y ↦ W.spanning (P₀.atPoint y))
        W.comparison (N.fullDim δ)) := by
    obtain ⟨D₀⟩ := pts x hx
    exact at_all H DP CA norm QF EL D₀ hO hm hc
  exact ⟨on_comparison LD charts (fun _ h ↦ h.1),fun _ ↦ on_spanning LD charts⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
