import CoreBatch00324
import BUFM.RationalFlag
import CoreBatch00263
import CoreBatch00262
import BUFM.ResidueChart
import BUFM.FlagComparison
import BUFM.ProductPaths
import BUFM.SupportsSpan


-- BUFM.FlagChoice
section




/-! # Marking the component through a rational closed flag -/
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

variable (LD : LocalDimensions.{u})
    (D₀ : FlagFamily.LocalFlag p (W.family S₀) W.old U.old.v P₀ x₀)
    (C₀' : N.DominantChart e χ G U c i δ H.j)

include DP CA QF LD in
omit [Nonempty ι] in
set_option maxHeartbeats 2600000 in
theorem chosen (hO : Coefficient p O) (hx : IsClosed ({x₀} : Set Y₀))
    (h : D₀.Rational C₀'.frames) :
    letI := C₀'.noeth
    letI := C₀'.component.noeth
    ∃ F : W.Pullback S₀ C₀'.component.pres C₀'.frames c,
    ∃ a : Chosen Y₀, a.flag = x₀ ∧
      P₀.atPoint a.generic = Ideal.comap F.pull C₀'.component.prime ∧
      W.comparison (P₀.atPoint a.generic) ∧ Ideal.comap W.old (P₀.atPoint a.generic) = I₀ := by
  letI : Fintype N.letters := Fintype.ofFinite _
  haveI := C₀'.noeth
  haveI := C₀'.component.noeth
  have hco := (U.geometry X.Coord DP CA).1
  haveI := hco.complete
  haveI := hco.residue
  haveI := (CA.complete (ChartRing U) N.coords).2
  have H₀ := h.matches (W.old_onto hO CA) U.old.coeff U.old.normal
  obtain ⟨F⟩ := W.pullback S₀ H.full C₀'.points C₀'.aligns C₀'.component.old C₀'.component.origin
  exact ⟨F,F.selected CA QF U.old.finite hco H₀ LD hx C₀'.component.minimal
    C₀'.component.unique C₀'.component.span C₀'.component.dominant⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.AmbientDiscriminant
section



/-! # Auxiliary discriminants in the common affine space -/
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

open Discriminant
variable [Fintype (Polar.Cells Q)] 

def disc (W : D.Projection V) : Space N X :=
  ∏ k : N.J, Discriminant.value (W.ambientMatrix (N.words.m.frob k))

def omega (W : D.Projection V) (P : Ideal (Space N X)) : Prop :=
  W.comparison P ∧ W.disc ∉ P

theorem omega_up {P P' : Ideal (Space N X)} (h : W.omega P) (hl : P' ≤ P) :
    W.omega P' := ⟨comparison_up h.1 hl,fun e ↦ h.2 (hl e)⟩

namespace Pullback
variable (F : W.Pullback S₀ M B c)
    [Finite (ResidueField (ChartRing U))]

omit [Fintype (Polar.Cells Q)]
theorem disc : F.pull W.disc = M.disc := by
  rw [Projection.disc,Presentation.disc,map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Discriminant.base_change]
  exact congrArg Discriminant.value (F.matrix _)

variable [Finite R] [CharP R p] {J₁ : Ideal (MvPowerSeries N.coords (ChartRing U))}

theorem avoids (CA : CommutativeAlgebra.{u}) (H : FinePoint L p ρ)
    (h : N.data.Separates N.G N.run i) (hu : ∀ J ∈ M.ideal.minimalPrimes, J = J₁) :
    W.disc ∉ Ideal.comap F.pull J₁ := by
  rw [Ideal.mem_comap,F.disc]
  exact F.compat.avoids H CA h F.prescribed F.origin hu


end Pullback
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.RationalOrigin
section




/-! # Residual flags and discriminants of the distinguished components -/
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

variable (LD : LocalDimensions.{u})
    (D₀ : FlagFamily.LocalFlag p (W.family S₀) W.old U.old.v P₀ x₀)
    (C₀' : N.DominantChart e χ G U c i δ H.j)

variable [Finite R] [CharP R p]

include DP CA in
omit [Finite R] [CharP R p] [Nonempty ι] in
set_option maxHeartbeats 2600000 in
theorem origin_point (W : D.Projection V) (S₀ : X.Directions) :
    ∃ u : Space N X →+* ResidueField U.old.S,
      (W.family S₀).Lies W.old U.old.v u (residue U.old.S)
        (Incidence.change (residue U.old.S) C₀'.frames) := by
  letI : Fintype N.letters := Fintype.ofFinite _
  haveI := C₀'.noeth
  haveI := C₀'.component.noeth
  obtain ⟨hc,hr,_⟩ := U.charts.geometry X.Coord DP CA
  haveI := hc.complete
  haveI := hc.residue
  have ho := formal_over (R := ChartRing U) CA N.coords
  haveI := ho.complete
  haveI := ho.finite
  haveI := toward_finite j₀
  obtain ⟨F⟩ := W.pullback S₀ H.full C₀'.points C₀'.aligns C₀'.component.old C₀'.component.origin
  exact FlagFamily.initial F.recognizes (residue_comp hr ho.onto) U.old.coeff
    (ne_top_of_le_ne_top C₀'.component.minimal.1.1.ne_top C₀'.component.minimal.1.2)

include DP CA QF LD in
omit [Finite R] [CharP R p] [Nonempty ι] in
set_option maxHeartbeats 2400000 in
theorem distinguished (hO : Coefficient p O) (hx : IsClosed ({x₀} : Set Y₀))
    (h : D₀.Rational C₀'.frames) (hD : C₀'.Clear) :
    ∃ a : Chosen Y₀, a.flag = x₀ ∧ W.omega (P₀.atPoint a.generic) ∧
      Ideal.comap W.old (P₀.atPoint a.generic) = I₀ := by
  haveI := C₀'.noeth
  haveI := C₀'.component.noeth
  haveI := (U.geometry X.Coord DP CA).1.residue
  obtain ⟨F,a,ha,he,hc,ho⟩ := chosen H DP CA QF LD D₀ C₀' hO hx h
  refine ⟨a,ha,⟨hc,?_⟩,ho⟩
  rw [he]
  rw [Ideal.mem_comap,F.disc]
  exact hD

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.MarkedChoice
section




/-! # The distinguished components on each side of normalization -/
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

namespace Projection

open Incidence

variable {Y₀ A₀ : Type u} [TopologicalSpace Y₀] [CommRing A₀] {x₀ : Y₀}
    {s₀ : V.R →+* A₀} {P₀ : Incidence.Projection (Space N X) Y₀}
    [Finite Z] [Nonempty ι] [Fintype (Polar.Cells Q)]
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (QF : QuasiFinite.{u}) (EL : EtaleLifts.{u})

variable (LD : LocalDimensions.{u})
    (Δ₀ : FlagFamily.System p (W.family S₀) W.old)
open Incidence.FlagFamily

variable (C₀' : N.DominantChart e χ G U c i δ H.j)

abbrev MarkedAtOld (Δ₀ : FlagFamily.System p (W.family S₀) W.old)
    (U : X.Mixed V I₀ m) (G : T → Chart ι (ResidueField O)) (δ : ℕ) :=
  Selected (Δ₀.space U.old.v U.old.finite) I₀ (selectedBasis V G) W.omega (N.fullDim δ)

abbrev MarkedAtBranch (Δ₀ : FlagFamily.System p (W.family S₀) W.old)
    (I₀ : Ideal V.R) (G : T → Chart ι (ResidueField O)) (δ : ℕ) :=
  Selected (Δ₀.branch I₀) I₀ (selectedBasis V G) W.omega (N.fullDim δ)

include DP CA norm QF EL LD C₀' in
set_option maxHeartbeats 2500000 in
theorem selected (hO : Coefficient p O) (hm : X.OldSize m δ)
    (hc : V.locus c ≤ I₀) (hD : C₀'.Clear) :
    Nonempty (MarkedAtOld H Δ₀ U G δ) ∧
    ∀ x, W.spanning ((Δ₀.space U.old.v U.old.finite).P.atPoint x) → UniqueAt x := by
  let D₁ := Δ₀.space U.old.v U.old.finite
  haveI := V.over.finite
  haveI := U.old.coeff.residue
  obtain ⟨hdi,hs⟩ := normalized H DP CA norm QF EL LD D₁.closed hO hm hc
  obtain ⟨x,hx,hcl,D₀,hb⟩ := D₁.center C₀'.frames (selectedBasis V G) (old_field C₀'.original)
    C₀'.flags.common (origin_point H DP CA C₀' W S₀)
  obtain ⟨a,ha,hω,ho⟩ := distinguished H DP CA QF LD D₀ C₀' hO hcl hb hD
  refine ⟨⟨a,ha.symm ▸ hx,ha.symm ▸ hcl,hω,ho,?_⟩,hs⟩
  exact fun x hg hw ↦ hdi x hg hw.1

include DP CA norm QF EL LD C₀' in
set_option maxHeartbeats 2200000 in
theorem descends (hO : Coefficient p O) (hm : X.OldSize m δ)
    (hc : V.locus c ≤ I₀) (hD : C₀'.Clear) :
    ∃ M : MarkedAtOld H Δ₀ U G δ, ∃ M' : MarkedAtBranch H Δ₀ I₀ G δ,
      M'.ch.flag = (Δ₀.reduction U.old.finite U.old.kernel).map M.ch.flag ∧
      M'.ch.generic = (Δ₀.reduction U.old.finite U.old.kernel).map M.ch.generic := by
  haveI := (W.over hO CA).finite
  haveI := toward_finite W.old
  obtain ⟨⟨M⟩,_⟩ := selected H DP CA norm QF EL LD Δ₀ C₀' hO hm hc hD
  exact ⟨M,M.descend U.old.kernel (old_field C₀'.original)⟩


end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ChosenSystem
section


/-! # Uniform choices for the three incidence spaces -/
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
variable {O Λ : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing Λ] [IsLocalRing Λ]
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

namespace Projection

open Incidence

variable {Y₀ A₀ : Type u} [TopologicalSpace Y₀] [CommRing A₀] {x₀ : Y₀}
    {s₀ : V.R →+* A₀} {P₀ : Incidence.Projection (Space N X) Y₀}
    [Finite Z] [Nonempty ι] [Fintype (Polar.Cells Q)]
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (QF : QuasiFinite.{u}) (EL : EtaleLifts.{u})

variable (LD : LocalDimensions.{u})
    (Δ₀ : FlagFamily.System p (W.family S₀) W.old)
open Incidence.FlagFamily

variable (D₀ : N.FullSystem e χ G V i H.j)

structure Pair (U : X.Mixed V I₀ m) (δ : ℕ) where
  over : MarkedAtOld H Δ₀ U G δ
  below : MarkedAtBranch H Δ₀ I₀ G δ
  flag : below.ch.flag = (Δ₀.reduction U.old.finite U.old.kernel).map over.ch.flag
  generic : below.ch.generic = (Δ₀.reduction U.old.finite U.old.kernel).map over.ch.generic

structure Choices (D₀ : N.FullSystem e χ G V i H.j) where
  whole : ∀ k, Pair H Δ₀ (D₀.A₁ k) 1
  twist : Pair H Δ₀ D₀.Aχ 1
  special : ∀ k, Pair H Δ₀ (D₀.Ak k) 0

include DP CA norm QF EL LD in
set_option maxHeartbeats 2400000 in
theorem all_choices (hO : Coefficient p O) (hD : D₀.Clear) :
    Nonempty (Choices H Δ₀ D₀) := by
  have h : ∀ {m δ : ℕ} {I₀ : Ideal V.R} {U : X.Mixed V I₀ m} {c : Choice},
      ∀ C₁ : N.DominantChart e χ G U c i δ H.j, C₁.Clear → X.OldSize m δ → V.locus c ≤ I₀ →
      Nonempty (Pair H Δ₀ U δ) := by
    intro m δ I₀ U c chart₀ hh hm hc
    obtain ⟨M,M',he,he'⟩ := descends H DP CA norm QF EL LD Δ₀ chart₀ hO hm hc hh
    exact ⟨M,M',he,he'⟩
  refine ⟨fun k ↦ (h (D₀.D₁ k) (hD.1 k) X.whole_size (V.left_spec k).1.1.2).some,
    (h D₀.Dχ hD.2.1 X.whole_size (V.right_spec V.first).1.1.2).some,fun k ↦
    (h (D₀.Dk k) (hD.2.2 k) X.special_size ?_).some⟩
  exact (V.left_spec k).1.1.2.trans (V.left_spec k).2


end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.LabeledComparison
section


/-! # Comparison indexed by the minimal primes of the actual special fibre -/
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
variable {O Λ : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing Λ] [IsLocalRing Λ]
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

variable [Finite R] [CharP R p] (LD : LocalDimensions.{u})
    (Δ₀ : FlagFamily.System p (W.family S₀) W.old)
open Incidence.FlagFamily

variable (D₀ : N.FullSystem e χ G V i H.j)

variable (L₀ : Choices H Δ₀ D₀) {w₀ w₁ : Ideal (Space N X)}

def Start (L₀ : Choices H Δ₀ D₀) (w₀ : Ideal (Space N X)) :=
  ∀ (k : V.Label) y, (Δ₀.space (D₀.A₁ k).old.v (D₀.A₁ k).old.finite).P.atPoint y = w₀ →
    Move y (L₀.whole k).over.ch.flag

def Finish (L₀ : Choices H Δ₀ D₀) (w₁ : Ideal (Space N X)) :=
  ∃ y, (L₀.special V.first).below.ch.generic ⤳ y ∧ (Δ₀.branch V.first.val).P.atPoint y = w₁

omit [Finite Z] [Nonempty ι] [Finite R] [CharP R p] in
include CA in
set_option maxHeartbeats 2200000 in
theorem compare_labeled (hO : Coefficient p O)
    (h₀ : w₀.IsPrime) (hW : W.omega w₀)
    (hpath : Start H Δ₀ D₀ L₀ w₀) (hend : Finish H Δ₀ D₀ L₀ w₁) :
    Comparison V.first (Δ₀.image V.left) (Δ₀.single V.right) w₀ w₁
      (fun k ↦ (L₀.whole k).below.prime) (fun k ↦ (L₀.special k).below.prime)
      L₀.twist.below.prime (W.old (V.l π)) W.omega (N.fullDim 1) := by
  haveI := V.over.finite
  refine FlagFamily.System.compare (I₀ := fun k : V.Label ↦ k.val)
    (fun k ↦ (L₀.whole k).below) (fun k ↦ (L₀.special k).below) L₀.twist.below
    V.first (V.l π) (W.old_onto hO CA) (fun _ _ _ hl h ↦ omega_up h hl)
    (fun _ h ↦ rigid h.1.2) (fun k ↦ (V.left_spec k).2) (fun k ↦ (V.right_spec k).2)
    ?_ h₀ hW ?_ hend
  · intro k
    apply k.property.1.2
    rw [← V.geometry.reduce₁]
    exact (show Ideal.span {V.l π} ≤ V.locus .trivial ⊔ Ideal.span {V.l π} from
      le_sup_right) (Ideal.subset_span (Set.mem_singleton _))
  · intro k x y hx hxy hy
    exact Selected.through (L₀.whole k).over (L₀.whole k).below (D₀.A₁ k).old.kernel
      (L₀.whole k).flag (hpath k) hx hxy hy

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ReadAtPlace
section



/-! # Matrices on the local factors of a test point -/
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

variable [Finite Z] [Finite (ResidueField (ChartRing U))]
open Incidence

omit [IsAdicComplete (maximalIdeal Λ) Λ] in
set_option maxHeartbeats 1800000 in
theorem at_place (ht : M.ideal ≤ RingHom.ker q) (hu : q.comp F.pull = u)
    (k : X.t) (x : L.oldGroup k) :
    u.mapMatrix (W.mat k x) =
      (q.comp j₀).mapMatrix (U.charts.move B X.slots k ((X.ord k).pr x)).val := by
  have hq (z) : (u.comp W.incl) (Polar.induced C₀ χ z).val =
      (Polar.induced (u.comp W.base) χ z).val := rfl
  have hl : F.Lift u ((q.comp j₀).comp (U.charts.base X.Coord))
      (fun k ↦ q (j₀ (MvPowerSeries.X k))) q := ⟨ht,hu,rfl,fun _ ↦ rfl⟩
  have h₀ := hl.core
  have h' := (W.equation _ _).mp h₀
  obtain ⟨v,_,hr⟩ := D.matrices _ hq h'
  have H := D.solution _ hq h'
  have hp := F.pointed hq hl.1 hl.2.1 hl.2.2.1 hl.2.2.2
  have he := ((F.residual h₀ hq hl.base).reads H hr hp).2.1
  rw [W.p_entry (u := u) (hq := hq) hr,← he,mapReps,(F.data.ordinary k).1]
  rfl

omit [Finite Z] in
theorem minor [Fintype (Polar.Cells Q)] (ys : Polar.Cells Q → N.words.B.U) :
    F.pull (Polar.basisDet Q (W.ambientMatrix ∘ ys)) = M.raw.basisElement ys := by
  rw [Raw.basisElement,Polar.basisDet,Polar.basisDet,RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j ↦
    congrArg (fun z ↦ z i.val.1 i.val.2) (F.matrix (ys j)))


end Pullback
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.AmbientEven
section



/-! # The actual positive words of an ambient polarized marking -/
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

abbrev Even (D : N.Ambient e χ j i) := Polar.plus D.M.raw.t

theorem tag_formula (D : N.Ambient e χ j i) (g : N.words.B.U) :
    (D.M.raw.t g).tag = N.V.ζ (N.V.q (N.run.v g)) := by
  rw [D.tags]
  obtain ⟨x,hx⟩ := N.M.onto.surjective (N.run.v g)
  rw [← hx,N.recovers,N.tags]
  rfl

def pos (D : N.Ambient e χ j i) (g : N.words.B.U) (h : (D.M.raw.t g).tag = 1) :
    D.Even := ⟨g,by change e.δ (D.M.raw.t g).tag = 1; rw [h,map_one]⟩

namespace Projection

def rep (W : D.Projection V) : D.Even →* Matrix ι ι (Space N X) :=
  W.incl.mapMatrix.toMonoidHom.comp (usual D.M.raw.t)

theorem spans [Fintype (Polar.Cells Q)] (hf : ∀ i j, Q i j) (h : W.spanning P₀) :
    Patch.SpansAt W.rep P₀ := by
  apply Polar.ambientSpan.spans h hf
  intro g hg
  have ht : (D.M.raw.t g).tag = 1 := by
    change N.V.q (N.run.v g) = 1 at hg
    rw [D.tag_formula,hg,map_one]
  exact ⟨D.pos g ht,rfl⟩

theorem distinct (h : W.separated (RingHom.ker u₁)) : X.distinctWeights (u₁ ∘ W.weight) := by
  intro k x y eq
  refine Classical.byContradiction fun hn ↦ ?_
  obtain ⟨t,ht⟩ := h k x y hn
  apply ht
  rw [RingHom.mem_ker,map_sub]
  exact sub_eq_zero.mpr (congrFun eq t)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.CloseToIdentity
section



/-! # A precision bound stable under extensions of valuation rings -/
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


open Incidence Path
variable [Fintype (Polar.Cells Q)]

def CloseAtP (W : D.Projection V) (u : Space N X →+* Λ) : Prop :=
  ∃ ys : Polar.Cells Q → N.words.B.U, (∀ z, N.base.q (N.run.v (ys z)) = 1) ∧
    u (Polar.basisDet Q (W.ambientMatrix ∘ ys)) ≠ 0 ∧
    ∀ (k : X.t) (x : L.oldGroup k) (j b : ι), ∃ a ∈ maximalIdeal Λ,
      (u.mapMatrix (W.mat k x) - 1) j b =
        u (Polar.basisDet Q (W.ambientMatrix ∘ ys)) ^ 8 * a

omit [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ] in
theorem CloseAtP.map (h : W.CloseAtP u)
    {R' : Type u} [CommRing R'] [IsLocalRing R'] (f : Λ →+* R')
    [IsLocalHom f] (hf : Function.Injective f) :
    W.CloseAtP (f.comp u) := by
  obtain ⟨ys,hy,hv,h⟩ := h
  refine ⟨ys,hy,fun he ↦ hv (hf (he.trans (map_zero f).symm)),?_⟩
  intro k x j b
  obtain ⟨a,ha,he⟩ := h k x j b
  refine ⟨f a,map_nonunit f _ ha,?_⟩
  have hh := congrArg f he
  rw [map_mul,map_pow] at hh
  change (f.mapMatrix (u.mapMatrix (W.mat k x) - 1)) j b = _ at hh
  rw [map_sub,map_one] at hh
  exact hh

omit [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ] in
theorem CloseAtP.span (h : W.CloseAtP u) : W.spanning (RingHom.ker u) := by
  obtain ⟨ys,hy,hv,_⟩ := h
  exact ⟨ys,hy,hv⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
