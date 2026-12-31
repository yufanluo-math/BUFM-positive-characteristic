import CoreBatch00373
import BUFM.FramedPaths
import BUFM.MinorPower
import BUFM.MoveToFlag
import BUFM.LiftToValuation
import BUFM.BasisRoute
import BUFM.FinitePatch


-- BUFM.ContractAtP
section





/-! # The global path to trivial matrices on the full incidence space -/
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
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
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

variable [Finite Z] [Nonempty ι] [CharP (ResidueField Λ) p]
    (H : N.FullHypotheses X e χ G gap)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (LD : LocalDimensions.{u})
namespace Pullback
variable (F : W.Pullback S₀ M B c) [Finite (ResidueField (ChartRing U))]

open IsDiscreteValuationRing
variable {Y₀ : Type u} [TopologicalSpace Y₀] {x₀ : Y₀}

include H DP CA norm in
set_option maxHeartbeats 2950000 in
theorem contract (hm : X.OldSize m δ) (h : W.CloseAtP u) (V₀ : Neighborhood x₀ M.ideal)
    (ht : M.ideal ≤ RingHom.ker q) (hu : q.comp F.pull = u) :
    ∃ f : 𝔸 →+* Λ, ∃ hf : M.ideal ≤ RingHom.ker f,
      (W.family S₀).Identity (f.comp F.pull) ∧
      Move (Formal.image V₀ q ht) (Formal.image V₀ f hf) ∧ UniqueAt (Formal.image V₀ f hf) := by
  obtain ⟨ys,hy,hv,hc⟩ := h
  obtain ⟨ϖ,hp⟩ := exists_irreducible Λ
  haveI : IsAdicComplete (Path.ideal ϖ) Λ := by
    rw [Path.ideal,← hp.maximalIdeal_eq]
    infer_instance
  obtain ⟨a₁,v,hv'⟩ := eq_unit_mul_pow_irreducible hv hp
  have ha : q (M.raw.basisElement ys) = v.val * ϖ^a₁ := by
    rw [← F.minor,← RingHom.comp_apply,hu,hv']
  have hr (k : X.t) (x) : (red ϖ (a₁*4+1+a₁*4)).mapMatrix
      ((q.comp j₀).mapMatrix (U.charts.move B X.slots k x).val) = 1 := by
    obtain ⟨g,rfl⟩ := (X.ord k).pro.onto.surjective x
    rw [← F.at_place ht hu k g]
    exact minor_power hp hv' (hc k g)
  obtain ⟨t,⟨b⟩,_,_,h₁⟩ :=
    U.charts.contract_moved B X.slots CA (q.comp j₀) (by omega) hr
  obtain ⟨f,hf,he,hmove,huniq⟩ := H.route F.compat DP CA norm hm F.data M F.prescribed
    V₀ hy hp (Nat.lt_succ_self _) ht ha b
  refine ⟨f,hf,?_,hmove,huniq⟩
  intro k x
  rw [show (W.family S₀).M k x = W.mat k x from rfl,F.at_place hf rfl,he]
  exact h₁ k _

end Pullback
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.MoveInChart
section



/-! # A path to the specified closed point in a normalized full flag scheme -/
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
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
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

variable [Finite Z] [Nonempty ι] [CharP (ResidueField Λ) p]
    (H : N.FullHypotheses X e χ G gap)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (LD : LocalDimensions.{u})
namespace Pullback
variable (F : W.Pullback S₀ M B c) [Finite (ResidueField (ChartRing U))]

variable {Z₀ : FlagFamily.Display p (W.family S₀) W.old U.old.v}
    {x : Z₀.Y} {B' : Family.Bases X.F U.old.S}
    {E : Type u} [Field E]
open FlagFamily

include H DP CA norm LD F in
set_option maxHeartbeats 3600000 in
theorem move (hO : Coefficient p O) (hm : X.OldSize m δ) (ho : U.old.Original)
    (hB : Oriented U B' G)
    (hX : Z₀.Functorial) (hx : Z₀.Center (selectedBasis V G) x)
    (hu : W.CloseAtP u)
    (h : (W.family S₀).Lies W.old U.old.v u a₀ (Incidence.change a₀ B))
    (g : Λ →+* E) (hg : Function.Injective g) :
    Move (Z₀.atField (h.map g)) x := by
  letI : Fintype N.letters := Fintype.ofFinite _
  have hΛ : Coefficient p Λ := ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  obtain ⟨f,hf,_⟩ := FlagFamily.load_point (X := Z₀) hΛ h rfl F.recognizes
  haveI := Ideal.Quotient.nontrivial (ne_top_of_le_ne_top (RingHom.ker_ne_top f) hf)
  haveI := IsLocalRing.of_surjective' (Ideal.Quotient.mk M.ideal) Ideal.Quotient.mk_surjective
  obtain ⟨hc,hr,_⟩ := U.charts.geometry X.Coord DP CA
  haveI := hc.complete
  haveI := hc.prime
  have hq := (series_quotient (ChartRing U) CA (Ideal.Quotient.mk M.ideal)
    Ideal.Quotient.mk_surjective (p := p)).1
  have h₀ := formal_over (R := ChartRing U) CA N.coords
  haveI := h₀.finite
  haveI := toward_finite j₀
  have hl := W.old_onto hO CA
  have hs := old_field ho
  obtain ⟨y,P₀,hP⟩ := FlagFamily.enter hX LD hl hs F.recognizes
    (residue_comp hr h₀.onto) U.old.coeff hq
  refine hP.move hX hΛ hx hl hs hB.common F.recognizes h rfl g hg ?_
  exact fun q hq he ↦ F.contract H DP CA norm hm hu P₀ hq he

end Pullback
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.InitialPath
section


/-! # The characteristic-zero path for every normalized branch -/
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

variable {u' : Space N X →+* O}

structure AtZero (S₀ : X.Directions) (u : Space N X →+* O) : Prop where
  base : u.comp W.base = RingHom.id O
  ideal : W.ideal true ≤ RingHom.ker u
  flag : ∃ B₀, W.point S₀ u B₀
  close : W.CloseAtP u
  different : W.separated (RingHom.ker u)
  avoids : u W.disc ≠ 0

omit [Finite Z] [Nonempty ι] [Finite R] [CharP R p] in
theorem AtZero.on_open (h : AtZero H (W := W) S₀ u') : W.omega (RingHom.ker u') :=
  ⟨⟨h.close.span,h.different⟩,h.avoids⟩

include DP CA LD norm in
omit [Finite R] [CharP R p] in
set_option maxHeartbeats 4000000 in
theorem start_at (hO : Coefficient p O)
    (hΔ : Δ₀.Functorial) (hm : X.OldSize m δ) (hc : V.locus c ≤ I₀)
    (h₀ : AtZero H (W := W) S₀ u')
    (C₀' : N.DominantChart e χ G U c i δ H.j)
    (M₁ : MarkedAtOld H Δ₀ U G δ)
    (y : (Δ₀.space U.old.v U.old.finite).Y)
    (hy : (Δ₀.space U.old.v U.old.finite).P.atPoint y = RingHom.ker u') :
    Move y M₁.ch.flag := by
  obtain ⟨B₀,hB⟩ := h₀.flag
  have h : (W.family S₀).Lies W.old (RingHom.id V.R) u' (u'.comp W.old) B₀ :=
    lies.mpr ⟨h₀.ideal,rfl,hB⟩
  have hX := hΔ U.old.v U.old.finite
  obtain ⟨V',t,ht,g,hg⟩ := hX.valuation norm U.old.coeff U.old.finite
    ((W.origin u').trans h₀.base) h (rigid h₀.different) y hy
  rw [← hg]
  let B' : Family.Bases X.F U.old.S := Incidence.change (U.old.v.comp V.l) B₀
  letI : Fintype N.letters := Fintype.ofFinite _
  have hco := (U.geometry X.Coord DP CA).1
  haveI := hco.noetherian
  haveI := hco.residue
  haveI := hco.complete
  haveI := hco.prime
  obtain ⟨hno,hac⟩ := CA.complete (ChartRing U) N.coords
  obtain ⟨Y,hY⟩ := realize U B' H.full hco hc
  obtain ⟨F₀,hF⟩ := H.compatible Y
  obtain ⟨M,hM,hc₀⟩ := F₀.pointed H.point CA i
  obtain ⟨F⟩ := W.pullback S₀ H.full hY hF hM hc₀
  haveI := toward_finite (t.comp (U.old.v.comp V.l))
  exact F.move H DP CA norm LD hO hm C₀'.original C₀'.flags hX M₁.center
    (h₀.close.map _ ht) g _ (IsFractionRing.injective _ _)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.HorizontalComparison
section


/-! # Horizontal comparison with the first path discharged -/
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

variable {u' : Space N X →+* O}

include DP CA LD norm
omit [Finite R] [CharP R p]

theorem AtZero.start (hO : Coefficient p O) (hΔ : Δ₀.Functorial)
    (h₀ : AtZero H (W := W) S₀ u') : Start H Δ₀ D₀ L₀ (RingHom.ker u') := by
  intro k y hy
  exact start_at H DP CA norm LD Δ₀ hO hΔ X.whole_size (V.left_spec k).1.1.2
    h₀ (D₀.D₁ k) (L₀.whole k).over y hy

set_option maxHeartbeats 1800000 in
theorem AtZero.comparison (hO : Coefficient p O) (hΔ : Δ₀.Functorial)
    (h₀ : AtZero H (W := W) S₀ u') (hend : Finish H Δ₀ D₀ L₀ w₁) :
    Comparison V.first (Δ₀.image V.left) (Δ₀.single V.right) (RingHom.ker u') w₁
      (fun k ↦ (L₀.whole k).below.prime) (fun k ↦ (L₀.special k).below.prime)
      L₀.twist.below.prime (W.base π) W.omega (N.fullDim 1) := by
  have hv : W.old (V.l π) = W.base π := DFunLike.congr_fun (W.origin (RingHom.id _)) π
  rw [← hv]
  exact compare_labeled H CA Δ₀ D₀ L₀ hO (RingHom.ker_isPrime _) (h₀.on_open H)
    (h₀.start H DP CA norm LD Δ₀ D₀ L₀ hO hΔ) hend

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.TerminalFlag
section



/-! # The closing condition on the distinguished special component -/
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

variable {u' : Space N X →+* O}


omit [Finite Z] [Nonempty ι] [Finite R] [CharP R p] in
include CA LD in
set_option maxHeartbeats 1200000 in
theorem finish_of_bases (hO : Coefficient p O) (hΔ : Δ₀.Functorial)
    (hw : w₁.IsPrime)
    (h : (W.family S₀).Leads W.old V.first.val (selectedBasis V G) w₁) :
    Finish H Δ₀ D₀ L₀ w₁ := by
  haveI := V.over.finite
  exact (L₀.special V.first).below.lift_basis hΔ (W.space_coeff hO CA) CA LD hw h


end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.BothPoints
section




/-! # The comparison required by patching, given the two geometric points -/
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

variable (LD : LocalDimensions.{u})
    (Δ₀ : FlagFamily.System p (W.family S₀) W.old)
open Incidence.FlagFamily

variable (D₀ : N.FullSystem e χ G V i H.j)

variable (L₀ : Choices H Δ₀ D₀) {w₀ w₁ : Ideal (Space N X)}

variable {u' : Space N X →+* O}


include DP CA norm QF EL LD D₀ in
set_option maxHeartbeats 2500000 in
theorem comparison_points (hO : Coefficient p O) (hΔ : Δ₀.Functorial)
    (hD : D₀.Clear)
    (h₀ : AtZero H (W := W) S₀ u') (hw : w₁.IsPrime)
    (h₁ : (W.family S₀).Leads W.old V.first.val (selectedBasis V G) w₁) :
    ∃ (C₁ C : V.Label → Ideal (Space N X)) (Cχ : Ideal (Space N X)),
      Comparison V.first (Δ₀.image V.left) (Δ₀.single V.right)
        (RingHom.ker u') w₁ C₁ C Cχ (W.base π) W.omega (N.fullDim 1) := by
  obtain ⟨Z₀⟩ := all_choices H DP CA norm QF EL LD Δ₀ D₀ hO hD
  have hf := finish_of_bases H CA LD Δ₀ D₀ Z₀ hO hΔ hw h₁
  exact ⟨_,_,_,h₀.comparison H DP CA norm LD Δ₀ D₀ Z₀ hO hΔ hf⟩


end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
