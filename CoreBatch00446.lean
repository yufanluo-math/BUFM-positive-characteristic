import CoreBatch00374
import CoreBatch00273
import CoreBatch00400
import CoreBatch00401
import CoreBatch00325
import BUFM.EmptyTypes
import CoreBatch00264
import CoreBatch00272


-- BUFM.CoarseSpecialization
section





/-! # The initial positive-characteristic point and its two specializations -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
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
variable {O Λ : Type u} [CommRing O] {X : FullSpace L p b ι O}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {i : T}
    [Fintype J] [DecidableEq J] {D : X.Division Q J}
    [Fintype (Polar.Cells Q)] [Finite Z]
namespace Marking

open Incidence Path
variable [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    [Finite (ResidueField Λ)] [CharP (ResidueField Λ) p]
    [IsAdicComplete (maximalIdeal Λ) Λ] [CharP Λ p]
    {ω : Z →* Λˣ} {U : X.Frames Λ} {H : Reps L ι Λ} {r₀ : ℕ} {V : D.Chart Λ r₀}
    {Y : Division.Data V} [IsNoetherianRing (D.Ring V)]
    [IsNoetherianRing (MvPowerSeries N.coords (D.Ring V))]
    {M : Presentation N.words.B.w e (Polar.induced (D.base V) ω) N.run.seq.kernels N.words.m i}
    {q : MvPowerSeries N.coords (D.Ring V) →+* Λ}
    {E : N.Compatible (LocalDatum.old Y e (Polar.induced (D.base V) ω))}
local notation "𝔸" => MvPowerSeries N.coords (D.Ring V)
local notation "j₀" => MvPowerSeries.C N.coords (D.Ring V)

open Presentation
variable {t : N.words.B.U →* Point e ω} {Y₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    [IsLocalRing O] {u₀ : N.coords → O} {j : ResidueField R →+* ResidueField O}
    {a₁ : O →+* Λ} {χ : Z →* Oˣ}

open Ambient Ambient.Projection Ambient.Projection.Subchart
variable {π : O} {V₀ : X.ProductAt π} {S₀ : X.Directions}
    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} [IsNoetherianRing (MvPowerSeries N.coords O)]
    {A₀ : N.Ambient e₀ χ j i} {W : A₀.Projection V₀}
    {G : T → Flags.Chart ι (ResidueField O)} {U₁ : X.Frames Λ}
    [Finite (ResidueField (D.Ring V))]

variable {u : Space N X →+* Λ} {G₁ : T → Flags.Chart ι (ResidueField O)} {gap : ℕ}
open Incidence.FlagFamily.Display


set_option maxHeartbeats 2200000 in
theorem CloseBlock.specialize (h : N.CloseBlock D t H)
    (B : Division.Model V U H Y) (he : E.Over ((D.base V).comp (u.comp W.base)) j)
    (hM : M.AtResidual (LocalDatum.old Y e (Polar.induced (D.base V) ω)).values
      (E.bar.comp N.run.v))
    (h₀ : ∀ s, residue _ (M.c s) = seed N.words.B.w (E.bar.comp N.run.v) s)
    (z : W.Recorded S₀ u t Y₀ g₀ H U)
    (hI : D.Input U (RingHom.id Λ) H U)
    (H₀ : N.FullHypotheses X e₀ χ G₁ gap) (hs : BlockSides e ω s)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (LD : LocalDimensions.{u}) (hO : Coefficient p O)
    (F : W.Subchart S₀ M ((D.base V).comp (u.comp W.base)) (Division.repr Y) (Division.frames V U))
    (hv : D.supported U₁) (hf : ∀ k : X.t, k ∉ D.mov → U₁ k = U k)
    (htarget : Target X (u.comp W.base) U₁ G) :
    (W.family S₀).Leads W.old V₀.first.val (selectedBasis V₀ G) (RingHom.ker u) ∧
    ((∀ k : X.t, k ∈ D.mov) → Nonempty (W.TestPoint S₀ Q (RingHom.ker u) G)) := by
  obtain ⟨q,hq,hb,hU,hr,hh⟩ := h.enter B he A₀.centers hM h₀ z.equations z.near z.local_rep hI
  have hl : (q.comp j₀).comp ((D.base V).comp (u.comp W.base)) = u.comp W.base := by
    rw [← RingHom.comp_assoc,hb,RingHom.id_comp]
  have hq' := z.image F hl hU hr hq
  obtain ⟨J₀,hJ,hJq,hC⟩ := hh.through hq.2.1 hb hM H₀.point H₀.tags H₀.units
    (hs.push _) DP CA norm hO B F hv hf htarget
  have hw : J₀.comap F.pull ≤ RingHom.ker u := by
    apply le_trans (Ideal.comap_mono hJq)
    rw [RingHom.comap_ker,hq']
  exact ⟨F.leads hJ.1.1 hJ.1.2 hw hC,
    fun hm ↦ F.test hO CA LD hJ.1.1 hJ.1.2 hw hC (fun i ↦ (Y i).shape)
      (fun k ↦ Division.shifted V B.bases ⟨k,hm k⟩)⟩

end Marking
end BUFM.Primes

end
end


-- BUFM.CoarsePassage
section




/-! # Construction of the coarse chart from an integral point -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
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
variable {O Λ : Type u} [CommRing O] {X : FullSpace L p b ι O}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {i : T}
    [Fintype J] [DecidableEq J] {D : X.Division Q J}
    [Fintype (Polar.Cells Q)] [Finite Z]
namespace Marking

open Incidence Path
variable [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    [Finite (ResidueField Λ)] [CharP (ResidueField Λ) p]
    [IsAdicComplete (maximalIdeal Λ) Λ] [CharP Λ p]
    {ω : Z →* Λˣ} {U : X.Frames Λ} {H : Reps L ι Λ} {r₀ : ℕ} {V : D.Chart Λ r₀}
open Presentation
variable {t : N.words.B.U →* Point e ω} {Y₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    [IsLocalRing O] {u₀ : N.coords → O} {j : ResidueField R →+* ResidueField O}
    {a₁ : O →+* Λ} {χ : Z →* Oˣ}

open Ambient Ambient.Projection Ambient.Projection.Subchart
variable {π : O} {V₀ : X.ProductAt π} {S₀ : X.Directions}
    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} [IsNoetherianRing (MvPowerSeries N.coords O)]
    {A₀ : N.Ambient e₀ χ j i} {W : A₀.Projection V₀}
    {G : T → Flags.Chart ι (ResidueField O)} {U₁ : X.Frames Λ}

variable {u : Space N X →+* Λ} {G₁ : T → Flags.Chart ι (ResidueField O)} {gap : ℕ}
open Incidence.FlagFamily.Display


set_option maxHeartbeats 2200000 in
theorem CloseBlock.passage (h : N.CloseBlock D t H)
    (z : W.Recorded S₀ u t Y₀ g₀ H U)
    (hu : (u.comp W.base) π = 0)
    (hI : D.Input U (RingHom.id Λ) H U)
    (ha : ∀ k : X.t, k ∉ D.mov → ∀ x, On Q (H k x).val)
    (H₀ : N.FullHypotheses X e₀ χ G₁ gap) (hj : H₀.j = j) (he : Refines d e)
    (hs : BlockSides e ω s)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (LD : LocalDimensions.{u}) (hO : Coefficient p O)
    (hv : D.supported U₁) (hf : ∀ k : X.t, k ∉ D.mov → U₁ k = U k)
    (htarget : Target X (u.comp W.base) U₁ G) :
    (W.family S₀).Leads W.old V₀.first.val (selectedBasis V₀ G) (RingHom.ker u) ∧
    ((∀ k : X.t, k ∈ D.mov) → Nonempty (W.TestPoint S₀ Q (RingHom.ker u) G)) := by
  letI : Fintype N.letters := Fintype.ofFinite _
  obtain ⟨ϖ,hp⟩ := IsDiscreteValuationRing.exists_irreducible Λ
  have hΛ : Coefficient p Λ := ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  have hn : NormalLocal Λ := ⟨inferInstance,inferInstance,inferInstance⟩
  have hd : ringKrullDim Λ = ↑(1 : ℕ) := by rw [Nat.cast_one]; exact dim_dvr CA hp
  obtain ⟨V⟩ := Family.product DP CA hΛ hn hd D.parts Finset.univ
  have hc := (V.geometry (T × Polar.Cells Q) DP CA).1
  haveI := hc.noetherian
  haveI := hc.complete
  haveI := hc.residue
  haveI := hc.prime
  haveI := (CA.complete (D.Ring V) N.coords).1
  haveI := (CA.complete (D.Ring V) N.coords).2
  have hseed : D.Seed U H := ⟨hI.start,fun k hk ↦ ⟨z.special.at_p k,ha k hk⟩⟩
  obtain ⟨Y,B⟩ := hseed.assemble (P := V)
  have hχ (x) : ((D.base V).comp (u.comp W.base)) (χ x).val =
      (Polar.induced (D.base V) ω x).val := congrArg (D.base V) (z.near.1 x)
  obtain ⟨E,hE⟩ := H₀.smaller Y he hχ
  rw [hj] at hE
  obtain ⟨M,hM,h₀⟩ := E.pointed H₀.point CA i
  have hr : Refines e e₀ := ⟨fun i j _ ↦ H₀.full i j,he.sign.symm.trans H₀.refines.sign,
    he.permutation.symm.trans H₀.refines.permutation⟩
  have hπ : ((D.base V).comp (u.comp W.base)) π = 0 := by rw [RingHom.comp_apply,hu,map_zero]
  obtain ⟨F⟩ := W.smaller_chart S₀ H₀.full hr hχ hπ B.special hE hM h₀
  exact h.specialize B hE hM h₀ z hI H₀ hs DP CA norm LD hO F hv hf htarget

end Marking
end BUFM.Primes

end
end


-- BUFM.CoarseTargets
section




/-! # Reaching prescribed coarse flags from the positive-characteristic point -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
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
variable {O Λ : Type u} [CommRing O] {X : FullSpace L p b ι O}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {i : T}
    [Fintype J] [DecidableEq J] {D : X.Division Q J}
    [Fintype (Polar.Cells Q)] [Finite Z]
namespace Marking

open Incidence Path
variable [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    [Finite (ResidueField Λ)] [CharP (ResidueField Λ) p]
    [IsAdicComplete (maximalIdeal Λ) Λ] [CharP Λ p]
    {ω : Z →* Λˣ} {U : X.Frames Λ} {H : Reps L ι Λ} {r₀ : ℕ} {V : D.Chart Λ r₀}
open Presentation
variable {t : N.words.B.U →* Point e ω} {Y₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    [IsLocalRing O] {u₀ : N.coords → O} {j : ResidueField R →+* ResidueField O}
    {a₁ : O →+* Λ} {χ : Z →* Oˣ}

open Ambient Ambient.Projection Ambient.Projection.Subchart
variable {π : O} {V₀ : X.ProductAt π} {S₀ : X.Directions}
    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} [IsNoetherianRing (MvPowerSeries N.coords O)]
    {A₀ : N.Ambient e₀ χ j i} {W : A₀.Projection V₀}
    {G : T → Flags.Chart ι (ResidueField O)} {U₁ : X.Frames Λ}

variable {u : Space N X →+* Λ} {G₁ : T → Flags.Chart ι (ResidueField O)} {gap : ℕ}
open Incidence.FlagFamily.Display


set_option maxHeartbeats 1600000 in
theorem CloseBlock.towards (h : N.CloseBlock D t H)
    (z : W.Recorded S₀ u t Y₀ g₀ H U)
    (hπ : maximalIdeal O = Ideal.span {π}) (hu : (u.comp W.base) π = 0)
    (hl : ∀ (k : D.mov) i j, Q i j → D.label k i = D.label k j)
    (hU : D.supported U)
    (H₀ : N.FullHypotheses X e₀ χ G₁ gap) (hj : H₀.j = j) (he : Refines d e)
    (hs : BlockSides e ω s)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (LD : LocalDimensions.{u}) (hO : Coefficient p O)
    (hf : FixedTarget D (u.comp W.base) U G)
    (hm : D.supported (fun k : X.t ↦ (G k).U)) :
    (W.family S₀).Leads W.old V₀.first.val (selectedBasis V₀ G) (RingHom.ker u) ∧
    ((∀ k : X.t, k ∈ D.mov) → Nonempty (W.TestPoint S₀ Q (RingHom.ker u) G)) := by
  obtain ⟨U₁,hv,ha,hg⟩ := target_exists hπ hu hf hm
  exact h.passage z hu (z.input hu hU hl) (fun k _ ↦ z.on_blocks k)
    H₀ hj he hs DP CA norm LD hO hv ha hg


end Marking
end BUFM.Primes

end
end


-- Positive.SliceThroughTriangle
section


/-! # Passage sparse_through the triangular branch between the two prescribed flags -/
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
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}

namespace Projection
open Incidence

open BasisSpace
variable {u : Space N X →+* Λ} {Γ : Type u} [CommRing Γ] {v₀ : Space N X →+* Γ}
    {B₁ : X.Frames Γ}

open FlagFamily FlagFamily.Display
variable {w₁ : Ideal (Space N X)}

variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z}
    {D₁ : X.Slice P₁}
    (Z₁ : W.TestPoint S₀ P₀ w₁ G)
namespace TestPoint

variable {V₁ : D₁.Chart (ResidueField O) 0}
    {R₁ : Reps L ι (ResidueField O)} {Y₁ : Slice.Data V₁}
    [Finite Z] [Fintype (Polar.Cells P₁)]
    [IsNoetherianRing (D₁.Ring V₁)] [IsNoetherianRing (MvPowerSeries N.coords (D₁.Ring V₁))]
    {μ₁ : Z →* (D₁.Ring V₁)ˣ}
    {M₁ : Presentation N.words.B.w e₁ μ₁ N.run.seq.kernels N.words.m i}
    {E₁ : N.Compatible (LocalDatum.old Y₁ e₁ μ₁)}

variable {G₁ : T → Flags.Chart ι (ResidueField O)}
    {I₁ : Ideal (MvPowerSeries N.coords (D₁.Ring V₁))}


variable [Finite (ResidueField (D₁.Ring V₁))]
include Z₁ in
set_option maxHeartbeats 1650000 in
theorem sparse_through (hO : Coefficient p O) (CA : CommutativeAlgebra.{u})
    (hπ : maximalIdeal O = Ideal.span {π})
    (hl : ∀ i j, P₀ i j → P₁ i j) (hm : ∀ k : X.t, k ∈ D₁.mov)
    (hv : D₁.supported (fun k : X.t ↦ (G₁ k).U))
    (B : Slice.Model V₁ (fun k : X.t ↦ (G k).U) R₁ Y₁)
    (F : W.Subchart S₀ M₁ ((D₁.base V₁).comp (residue O)) (Slice.repr Y₁) (Slice.frames V₁ (fun k : X.t ↦ (G k).U)))
    (he : E₁.Over ((D₁.base V₁).comp (residue O)) j)
    (hM : M₁.AtResidual (LocalDatum.old Y₁ e₁ μ₁).values (E₁.bar.comp N.run.v))
    (h₀ : ∀ s, residue _ (M₁.c s) = seed N.words.B.w (E₁.bar.comp N.run.v) s)
    (hJ : I₁ ∈ M₁.ideal.minimalPrimes)
    (hu : ∀ I ∈ M₁.ideal.minimalPrimes, I = I₁) :
    (W.family S₀).Leads W.old V.first.val (selectedBasis V G₁) w₁ := by
  obtain ⟨q,hq,heq⟩ := Z₁.sparse_on_chart hπ hl hm B F he hM h₀
  haveI := RingHom.ker_isPrime q
  obtain ⟨P,hP,hPQ⟩ := Ideal.exists_minimalPrimes_le hq
  have hle : I₁ ≤ RingHom.ker q := (hu _ hP).symm.le.trans hPQ
  refine F.leads hJ.1.1 hJ.1.2 ?_ (sparse_second_center hO CA hm hv B F hu)
  apply le_trans (Ideal.comap_mono hle)
  rw [RingHom.comap_ker,heq]
  exact Z₁.size

end TestPoint
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.SliceTriangularPassage
section





/-! # From the completed coarse point to the final incidence component -/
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
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}

namespace Projection
open Incidence

open BasisSpace
variable {u : Space N X →+* Λ} {Γ : Type u} [CommRing Γ] {v₀ : Space N X →+* Γ}
    {B₁ : X.Frames Γ}

open FlagFamily FlagFamily.Display
variable {w₁ : Ideal (Space N X)}

variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z}
    {D₁ : X.Slice P₁}
    (Z₁ : W.TestPoint S₀ P₀ w₁ G)
namespace TestPoint

variable [Finite Z] [Fintype (Polar.Cells P₁)]
    {G₁ : T → Flags.Chart ι (ResidueField O)} {main : ℕ}


include Z₁ in
set_option maxHeartbeats 3000000 in
theorem sparse_triangle (H : N.FullHypotheses X e χ G₁ gap) (hj : H.j = j)
    (hO : Coefficient p O) (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u})
    (norm : Normalize.{u} p) (conn : Connectedness.{u})
    (hπ : maximalIdeal O = Ideal.span {π})
    (h₁ : Refines d e₁)
    (hs : BlockSides e₁ (Polar.induced (residue O) χ) s)
    (hl : ∀ i j, P₀ i j → P₁ i j) (hm : ∀ k : X.t, k ∈ D₁.mov)
    (hv : D₁.supported (fun k : X.t ↦ (G₁ k).U))
    (ho : ∀ k : X.t, X.idx k = (G k).idx)
    (hest : SectionTen.UniversalGap P₁ (e₁.π N.involution) G X.deg (Fintype.card L.real.W) main gap)
    (hb : main + 2 * N.loss P₁ ≤ 2 * D₁.mass) :
    (W.family S₀).Leads W.old V.first.val (selectedBasis V G₁) w₁ := by
  letI : Fintype N.letters := Fintype.ofFinite _
  haveI := hO.residue
  haveI := hO.prime
  obtain ⟨V₁⟩ := Slice.field_chart (A := ResidueField O) D₁ DP CA
  have hc := (V₁.geometry (T × Polar.Cells P₁) DP CA).1
  haveI := hc.noetherian
  haveI := hc.complete
  haveI := hc.residue
  haveI := hc.prime
  haveI := (CA.complete (D₁.Ring V₁) N.coords).1
  haveI := (CA.complete (D₁.Ring V₁) N.coords).2
  obtain ⟨a,ha⟩ := Z₁.through_residue hπ
  have hSeed : D₁.Seed (fun k : X.t ↦ (G k).U) 1 := ⟨fun k i j hn ↦ Z₁.basis ha k.val i j
    (fun h ↦ hn (hl i j h)),fun k hh ↦ (hh (hm k)).elim⟩
  obtain ⟨Y₁,B⟩ := hSeed.assemble (P := V₁)
  let ω₁ := Polar.induced (residue O) χ
  have he : Refines e₁ e :=
    ⟨fun i j _ ↦ H.full i j,h₁.sign.symm.trans H.refines.sign,
      h₁.permutation.symm.trans H.refines.permutation⟩
  have hχ (z) : ((D₁.base V₁).comp (residue O)) (χ z).val = (Polar.induced (D₁.base V₁) ω₁ z).val := rfl
  obtain ⟨E,hh⟩ := H.smaller Y₁ h₁ hχ
  rw [hj] at hh
  obtain ⟨B₁⟩ := E.slice_branch B H.point H.tags H.units (hs.push _)
    hm (G := G) (fun k ↦ ⟨ho k,rfl⟩) hest H.gap_bound hb DP CA norm conn i
  have hp : ((D₁.base V₁).comp (residue O)) π = 0 := by
    rw [RingHom.comp_apply,show residue O π = 0 from (residue_eq_zero_iff _).mpr
      (hπ.symm ▸ Ideal.subset_span (Set.mem_singleton _)),map_zero]
  obtain ⟨F⟩ := W.smaller_chart S₀ H.full he hχ hp B.special hh B₁.old B₁.origin
  exact Z₁.sparse_through hO CA hπ hl hm hv B F hh B₁.old B₁.origin B₁.minimal B₁.unique

end TestPoint
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.BothFlags
section




/-! # From all moving blocks through the triangular locus to the full flag point -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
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
variable {O Λ : Type u} [CommRing O] {X : FullSpace L p b ι O}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {i : T}
    [Fintype (Polar.Cells P)] [Finite Z]
namespace Marking

open Incidence Path
variable [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    [Finite (ResidueField Λ)] [CharP (ResidueField Λ) p]
    [IsAdicComplete (maximalIdeal Λ) Λ] [CharP Λ p]
    {ω : Z →* Λˣ} {U : X.Frames Λ} {H : Reps L ι Λ}
open Presentation
variable {t : N.words.B.U →* Point d ω} {Y₀ : T → Point d ω} {g₀ : N.J → Polynomial Λ}
    [IsLocalRing O] {u₀ : N.coords → O} {j : ResidueField R →+* ResidueField O}
    {a₁ : O →+* Λ} {χ : Z →* Oˣ}

open Ambient Ambient.Projection Ambient.Projection.Subchart
variable {π : O} {V₀ : X.ProductAt π} {S₀ : X.Directions}
    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} [IsNoetherianRing (MvPowerSeries N.coords O)]
    {A₀ : N.Ambient e₀ χ j i} {W : A₀.Projection V₀}
    {G : T → Flags.Chart ι (ResidueField O)} {U₁ : X.Frames Λ}

variable {u : Space N X →+* Λ} {G₁ : T → Flags.Chart ι (ResidueField O)} {gap : ℕ}
open Incidence.FlagFamily.Display



variable {σ : Equiv.Perm ι} (F : TwoFlags d X χ σ G gap)
set_option maxHeartbeats 3200000

theorem both_flags (hs : d.π N.involution = σ)
    (h : N.CloseBlock F.coarse t H)
    (z : W.Recorded S₀ u t Y₀ g₀ H U)
    (hπ : maximalIdeal O = Ideal.span {π}) (hu : (u.comp W.base) π = 0)
    (hU : ∀ k : X.t, On P (U k).val)
    (H₀ : N.FullHypotheses X e₀ χ G gap) (hj : H₀.j = j)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (conn : Connectedness.{u}) (LD : LocalDimensions.{u}) (hO : Coefficient p O) :
    (W.family S₀).Leads W.old V₀.first.val (selectedBasis V₀ G) (RingHom.ker u) := by
  classical
  subst σ
  have he : Refines d d := ⟨fun _ _ h₁ ↦ h₁,rfl,rfl⟩
  have hc : BlockSides d ω F.side :=
    ⟨fun i j h₁ _ ↦ F.signs.constant i j h₁,F.signs.action,F.signs.middle,
      fun i hi ↦ z.character (F.signs.char i hi)⟩
  have hf := h.towards (G := F.first) z hπ hu
    (fun _ i j ↦ (same_representative F.same i j).mpr)
    (fun k ↦ hU k.val) H₀ hj he hc DP CA norm LD hO
    (fun k hk ↦ (hk (Finset.mem_univ k)).elim) (fun k ↦ F.start k.val)
  obtain ⟨Y⟩ := hf.2 (fun k ↦ Finset.mem_univ k)
  obtain ⟨m,hg,hm⟩ := F.budget
  exact Y.sparse_triangle (D₁ := F.slice) H₀ hj hO DP CA norm conn hπ F.refines F.ordered
    F.refines.le F.move (fun k ↦ F.final k.val) F.positions hg hm

end Marking
end BUFM.Primes

end
end
