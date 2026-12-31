import CoreBatch00232
import BUFM.FrameAgreement
import BUFM.FlagFibre
import BUFM.AmbientMatrices
import BUFM.AdicLocus
import BUFM.ReadTameProduct
import BUFM.WeightsInBasis


-- BUFM.ChartOrientation
section


/-! # Specifying the residual flags before choosing an old branch -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O} [IsLocalRing O]
    {A : X.ProductAt π} {P : Ideal A.R} {d : ℕ}
    (U : X.Mixed A P d) (B : Bases X.F U.old.S) {c : Choice}
open Flags
variable {G : T → Chart ι (ResidueField O)}

theorem lift_matrix (F : GL ι (ResidueField O)) :
    ∃ V : GL ι O, GeneralLinearGroup.map (residue O) V = F := by
  choose M hM using fun i j ↦ residue_surjective (F.val i j)
  let W := Matrix.of M
  have hw : (residue O).mapMatrix W = F.val := Matrix.ext hM
  have hu : IsUnit W := by
    rw [Matrix.isUnit_iff_isUnit_det,← residue_ne_zero_iff_isUnit,RingHom.map_det,hw]
    exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp F.isUnit))
  exact ⟨hu.unit,Units.ext hw⟩

def Oriented (G : T → Chart ι (ResidueField O)) : Prop :=
  ∀ i : X.t, X.idx i = (G i).idx ∧
    ∃ V : GL ι O, GeneralLinearGroup.map (residue O) V = (G i).U ∧
      B i = GeneralLinearGroup.map U.origin V

theorem orientations (G : T → Chart ι (ResidueField O))
    (h : ∀ i : X.t, X.idx i = (G i).idx) :
    ∃ B : Bases X.F U.old.S, Oriented U B G := by
  choose V hV using fun i : X.t ↦ lift_matrix (G i).U
  exact ⟨fun i ↦ GeneralLinearGroup.map U.origin (V i),fun i ↦ ⟨h i,V i,hV i,rfl⟩⟩

namespace Realization
variable {U B} {Y : Entries U Q} (h : Realization U B c Y)
    [IsLocalHom (U.coeff X.Coord)]
include h

theorem residual (ho : Oriented U B G) (i : X.t) :
    (Y i).chart = (G i).over (ResidueField.map (U.coeff X.Coord)) := by
  obtain ⟨hi,V,hV,hB⟩ := ho i
  have he : GeneralLinearGroup.map (residue (ChartRing U)) (Y i).basis =
      GeneralLinearGroup.map (ResidueField.map (U.coeff X.Coord)) (G i).U := by
    rw [(h.ordinary i).2.1,Family.Product.basis,frame_red,hB,← hV]
    exact Units.ext (Matrix.ext fun j k ↦ (ResidueField.map_residue (U.coeff X.Coord)
      (V.val j k)).symm)
  unfold LocalDatum.chart Chart.over
  rw [he,(h.ordinary i).2.2.1,hi]
  rfl

end Realization
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.RealizedFlags
section


/-! # The same flag estimates on every old branch -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O} [IsLocalRing O]
    {A : X.ProductAt π} {P : Ideal A.R} {d : ℕ}
    (U : X.Mixed A P d) (B : Bases X.F U.old.S) {c : Choice}
open Flags
variable {G : T → Chart ι (ResidueField O)}

theorem residue_map (ho : U.old.Original) [IsLocalHom (U.coeff X.Coord)] (DP : DepthCriteria.{u})
    (CA : CommutativeAlgebra.{u}) :
    Function.Surjective (ResidueField.map (U.coeff X.Coord)) := by
  intro x
  obtain ⟨a,ha⟩ := ((U.geometry X.Coord DP CA).2.1 ho).onto x
  exact ⟨residue O a,(ResidueField.map_residue (U.coeff X.Coord) a).trans ha⟩

variable [Fintype T] {Z : Type u} [Group Z] {e : Symmetry Q Z}
    {P₀ : ι → ι → Prop} {g main gap : ℕ} {z : Z}

open SectionTen
theorem Realization.estimate {U : X.Mixed A P d} {B : Bases X.F U.old.S} {Y : Entries U Q}
    (h : Realization U B c Y) (ho : Oriented U B G) (DP : DepthCriteria.{u})
    (CA : CommutativeAlgebra.{u}) (he : UniversalGap Q (e.π z) G X.deg g main gap) :
    UniversalGap Q (e.π z) (fun i ↦ (Y i).chart) X.deg g main gap := by
  haveI := (U.geometry X.Coord DP CA).1.residue
  haveI := toward_finite (U.coeff X.Coord)
  intro E _ _ f V hV
  let j := ResidueField.map (U.coeff X.Coord)
  have eq : ∑ i, X.deg i * flagCount (Y i).chart f V = ∑ i, X.deg i * flagCount (G i) (f.comp j) V := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases X.cover i with hi|hi
    · have h₀ : (Y i).chart = (G i).over j := h.residual ho ⟨i,hi⟩
      rw [h₀]
      rfl
    rw [X.atOld ⟨i,hi⟩,zero_mul,zero_mul]
  rw [eq]
  exact he E (f.comp j) V hV

end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.BranchHypotheses
section


/-! # Inputs shared by the special fibre and both systems of local types -/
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
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}
    [Fintype (Polar.Cells Q)] [Nonempty ι] [Finite Z]
variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking

structure FullHypotheses (N : Marking L p ρ C hS A) (X : FullSpace L p b ι O)
    (e : Symmetry Q Z) (χ : Z →* Oˣ) (G : T → Chart ι (ResidueField O))
    (gap : ℕ) where
  point : Primes.Ground L p ρ
  tags : Function.Surjective (tag ρ)
  refines : Refines d e
  full : ∀ i j, Q i j
  units : N.G.dual.OnUnits
  bound : CyclotomicWitness ρ p b
  odd : p ≠ 2 → ∃ x, cyclotomic K p x = -1 ∧ d.δ (tag ρ x) = 1
  center : p = 2 → ∃ o, d.π (ρ (arch L)).tag o = o
  dyadic : p = 2 → ∀ z, χ z = 1
  real : χ (ρ (arch L)).tag = 1
  /-- A specified residue embedding, shared with both arithmetic points. -/
  matches_residue : {j : ResidueField R →+* ResidueField O //
    ∀ z, j (residue R (ν z).val) = residue O (χ z).val}
  large : 2 * Fintype.card ι + 1 < Nat.card (ResidueField O)
  degrees : (∑ i, X.deg i) = Fintype.card L.real.W
  flags : ∀ i : X.t, X.idx i = (G i).idx
  estimate : SectionTen.UniversalGap Q (e.π N.involution) G X.deg
    (Fintype.card L.real.W) (2*(Fintype.card L.real.W * Fintype.card ι)) gap
  gap_bound : SectionTen.Large ι T gap

def Compatible.Aligns [IsNoetherianRing (ChartRing U)]
    (D : N.Compatible (LocalDatum.old Y e μ)) (j : ResidueField R →+* ResidueField O) : Prop :=
  ∀ x o, residue O o = j x → D.j x = residue _ (U.coeff X.Coord o)

namespace FullHypotheses

variable (H : N.FullHypotheses X e χ G gap)
abbrev j (H : N.FullHypotheses X e χ G gap) := H.matches_residue.val
include H

omit [Nonempty ι] [Finite Z] [Fintype (Polar.Cells Q)] in
theorem compatible [IsNoetherianRing (ChartRing U)] [Finite (ResidueField (ChartRing U))]
    (Y : Entries U Q) :
    ∃ D : N.Compatible (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ)), D.Aligns H.j := by
  haveI := toward_finite (U.coeff X.Coord)
  have hj := H.matches_residue.property
  let f := ResidueField.map (U.coeff X.Coord)
  refine ⟨N.chartData Y e _ H.refines (f.comp H.j) ?_ ?_,?_⟩
  · intro z
    rw [RingHom.comp_apply,FullHypotheses.j,hj]
    exact ResidueField.map_residue (U.coeff X.Coord) _
  · change Units.map _ (χ N.involution) = 1
    rw [show N.involution = _ from N.real,H.real,map_one]
  intro x o he
  change f (H.j x) = _
  rw [← he]; exact ResidueField.map_residue (U.coeff X.Coord) _

end FullHypotheses
end Marking
end BUFM.Primes

end
end


-- BUFM.CommonSeed
section



/-! # One residue embedding and one system of origins on every branch -/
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


abbrev initial (N : Marking L p ρ C hS A) (s : N.coords) :=
  residue R (seed N.words.B.w (N.point.comp N.run.v) s)

def Centers (N : Marking L p ρ C hS A) (j : ResidueField R →+* ResidueField O)
    (u₀ : N.coords → O) : Prop := ∀ s, residue O (u₀ s) = j (N.initial s)

theorem centers (N : Marking L p ρ C hS A) (j : ResidueField R →+* ResidueField O) :
    ∃ u₀, N.Centers j u₀ := by
  choose u₀ hu using fun s ↦ residue_surjective (j (N.initial s))
  exact ⟨u₀,hu⟩

namespace Compatible
variable [IsNoetherianRing (ChartRing U)] (D : N.Compatible (LocalDatum.old Y e μ))

theorem initial_value (s : N.coords) :
    seed N.words.B.w (D.bar.comp N.run.v) s = D.j (N.initial s) := by
  rcases s with ⟨k,i,l⟩|(⟨k,i,l⟩|⟨k,i⟩)
  · rfl
  · change (1 : Matrix ι ι (ResidueField (ChartRing U))) i l =
      (D.j.comp (residue R)).mapMatrix (1 : Matrix ι ι R) i l
    rw [map_one]
  change (0 : Polynomial _).coeff _ = D.j (residue R ((0 : Polynomial R).coeff _))
  rw [Polynomial.coeff_zero,Polynomial.coeff_zero,map_zero,map_zero]

theorem matches_origin (hd : D.Aligns j) (hc : N.Centers j u₀) (s : N.coords) :
    seed N.words.B.w (D.bar.comp N.run.v) s = residue _ (U.coeff X.Coord (u₀ s)) :=
  (D.initial_value s).trans (hd _ _ (hc s))

end Compatible
end Marking
end BUFM.Primes

end
end


-- BUFM.CentersAgree
section



/-! # The residue condition on words is independent of the normalized chart -/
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
    {D : N.Compatible (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ))}
    {M : Presentation N.words.B.w e (Polar.induced (U.coeff X.Coord) χ)
      N.run.seq.kernels N.words.m i}
    {l : O →+* Λ}

def Near (N : Marking L p ρ C hS A) (χ : Z →* Oˣ) (u₀ : N.coords → O)
    (l : O →+* Λ) (t : N.words.B.U →* Point e ω)
    (W₀ : T → Point e ω) (g₀ : N.J → Polynomial Λ) : Prop :=
  (∀ z, l (χ z).val = (ω z).val) ∧
    (∀ x, (N.point (N.run.v x)).tag = (t x).tag) ∧
    ∀ s, record N.words.B.w t W₀ g₀ s - l (u₀ s) ∈ maximalIdeal Λ

omit [IsAdicComplete (maximalIdeal Λ) Λ] in
set_option maxHeartbeats 900000 in
theorem Near.residual (h : N.Near χ u₀ l t W₀ g₀)
    (hd : D.Aligns j) (hc : N.Centers j u₀)
    (hY : M.AtResidual (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ)).values
      (D.bar.comp N.run.v))
    (hm : ∀ s, residue _ (M.c s) = seed N.words.B.w (D.bar.comp N.run.v) s)
    (hb : a₀.comp U.origin = l) : Residual D M a₀ t W₀ g₀ := by
  have he (f : ChartRing U →+* Λ) (hf : f.comp (U.charts.base X.Coord) = a₀)
      (o) : f (U.coeff X.Coord o) = l o :=
    DFunLike.congr_fun (show (f.comp (U.charts.base X.Coord)).comp U.origin = l by rw [hf,hb]) o
  refine ⟨hY,?_,h.2.1,fun f hf z ↦ (he f hf _).trans (h.1 z),?_⟩
  · intro k x
    rw [← h.2.1]
    exact (hY.2 _).1.symm.trans ((M.tags.prescribed k x).trans (by rw [hY.1]; rfl))
  intro f hf s
  haveI := toward_finite f
  have hh : M.c s - U.coeff X.Coord (u₀ s) ∈ maximalIdeal (ChartRing U) := by
    rw [← residue_eq_zero_iff,map_sub,sub_eq_zero,hm,D.matches_origin hd hc]
  have hz := map_nonunit f _ hh
  rw [map_sub,he _ hf] at hz
  simpa only [sub_sub_sub_cancel_right] using (maximalIdeal Λ).sub_mem (h.2.2 s) hz

end Marking
end BUFM.Primes

end
end


-- BUFM.AmbientOrigin
section




/-! # Choosing the unrestricted matrix coordinates with a common residue embedding -/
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

variable [IsNoetherianRing O]
    [IsNoetherianRing (MvPowerSeries N.coords O)]


def trivialData (L : Catalogue S T) (e : Symmetry Q Z) (χ : Z →* Oˣ) :
    OldPoints L.oldGroup e χ where
  t _ := 1
  adic i n := IsLocallyConstant.const (X := L.oldGroup i) (descend (maximalIdeal O) e χ n 1)
  tags _ _ := rfl

structure Ambient (N : Marking L p ρ C hS A) [IsNoetherianRing (MvPowerSeries N.coords O)]
    (e : Symmetry Q Z) (χ : Z →* Oˣ) (j : ResidueField R →+* ResidueField O) (i : T) where
  M : Presentation N.words.B.w e χ N.run.seq.kernels N.words.m i
  old : M.ConstantOld
  centers : N.Centers j M.c
  tags : ∀ x, (M.raw.t x).tag = (N.point (N.run.v x)).tag

namespace FullHypotheses
variable (H : N.FullHypotheses X e χ G gap)
include H

set_option maxHeartbeats 850000 in
theorem ambient [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    [Finite Z] (CA : CommutativeAlgebra.{u}) (i : T) :
    Nonempty (N.Ambient e χ H.j i) := by
  have hr : χ N.involution = 1 := by rw [show N.involution = _ from N.real,H.real]
  let D : N.Compatible (trivialData L e χ) :=
    ⟨H.refines,H.j,H.matches_residue.property,hr,fun _ _ ↦ map_one _⟩
  obtain ⟨M,hM,hc⟩ := D.pointed H.point CA i
  refine ⟨M,?_,?_,fun x ↦ (hM.2 x).1⟩
  · intro k y
    rw [hM.1]
    exact map_one _
  intro s
  rw [hc]
  rcases s with ⟨k,i,l⟩|(⟨k,i,l⟩|⟨k,i⟩)
  · rfl
  · change (1 : Matrix ι ι (ResidueField O)) i l =
      (H.j.comp (residue R)).mapMatrix (1 : Matrix ι ι R) i l
    rw [map_one]
  change (0 : Polynomial _).coeff _ = H.j (residue R ((0 : Polynomial R).coeff _))
  rw [Polynomial.coeff_zero,Polynomial.coeff_zero,map_zero,map_zero]

end FullHypotheses
end Marking
end BUFM.Primes

end
end


-- BUFM.AmbientValue
section


/-! # The solution and residual coordinates on the ambient marked locus -/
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
variable (D : N.Ambient e χ j i)
    {q : MvPowerSeries N.coords O →+* Λ}
local notation "U₀" => MvPowerSeries N.coords O
local notation "C₀" => MvPowerSeries.C N.coords O


abbrev relations (D : N.Ambient e χ j i) (b : Bool) :=
  D.M.raw.globalIdeal (limit N.run.seq.kernels) N.words.m i b

variable (q : MvPowerSeries N.coords O →+* Λ)
    (hq : ∀ z, q (Polar.induced (MvPowerSeries.C N.coords O) χ z).val = (ω z).val)

omit [IsAdicComplete (maximalIdeal Λ) Λ] in
theorem solution (h : D.relations true ≤ RingHom.ker q) :
    Global N.words.m N.run.seq.kernels i (D.M.raw.repr q hq)
      (D.M.raw.frames q hq) (D.M.raw.marks q) := by
  haveI := toward_finite q
  exact D.M.raw.solution q hq _ _ _ D.M.tags h

omit [IsAdicComplete (maximalIdeal Λ) Λ] in
theorem near (h : D.relations true ≤ RingHom.ker q) :
    N.Near χ D.M.c (q.comp C₀) (D.M.raw.repr q hq) (D.M.raw.frames q hq)
      (D.M.raw.marks q) := by
  haveI := toward_finite q
  have hu := (D.M.raw.global_iff q hq _ _ _ _ D.M.tags).mp h
  refine ⟨hq,fun x ↦ (D.tags x).symm,fun s ↦ ?_⟩
  rw [← hu.coordinates,translated,map_add,RingHom.comp_apply,add_sub_cancel_left]
  exact map_nonunit q _ (variable_mem s)

omit [IsAdicComplete (maximalIdeal Λ) Λ] in
theorem local_trivial (k : T) (x : L.oldGroup k) :
    (residue Λ).mapMatrix (Sequence.inFrame (A := N.words) N.words.m
      (D.M.raw.repr q hq) (D.M.raw.frames q hq) k x).mat.val = 1 := by
  haveI := toward_finite q
  have h := D.old.trivial k x
  unfold Sequence.inFrame
  rw [← D.M.map_framed]
  refine Eq.trans ?_ ((congrArg (RingHom.mapMatrix (ResidueField.map q)) h).trans (map_one _))
  exact Matrix.ext fun _ _ ↦ (ResidueField.map_residue q _).symm

omit [IsAdicComplete (maximalIdeal Λ) Λ] in
set_option maxHeartbeats 850000 in
theorem matrices [Finite Z] (h : D.relations true ≤ RingHom.ker q) :
    ∃ r : Reps L ι Λ, (∀ k, Tame.TrivialLift (r k)) ∧
      fitted N (D.M.raw.repr q hq) (D.M.raw.frames q hq) r := by
  refine local_values (D.solution q hq h) ?_ (D.local_trivial q hq)
  intro k x
  exact (D.M.tags.prescribed _ _).trans (by rw [D.old k x];rfl)

end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.AmbientProjection
section



/-! # Projection to all old pairs on the common matrix ambient ring -/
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
variable (D : N.Ambient e χ j i)
    {q : MvPowerSeries N.coords O →+* Λ}
local notation "U₀" => MvPowerSeries N.coords O
local notation "C₀" => MvPowerSeries.C N.coords O


def oldElement (X : FullSpace L p b ι O) (k : X.s) (β : Bool) : L.oldGroup k :=
  if β then (X.away k).τ else (X.away k).σ

structure Projection (D : N.Ambient e χ j i) (V : X.ProductAt π) where
  map : V.R →+* U₀
  coeff : map.comp V.l = C₀
  entries : ∀ k : X.s, ∀ β, value (map.comp (V.w k)) β =
    (D.M.framedAt k (oldElement X k β)).mat.val

variable [IsAdicComplete (maximalIdeal (MvPowerSeries N.coords O)) (MvPowerSeries N.coords O)]
    [Finite (ResidueField O)]

theorem project (V : X.ProductAt π) : Nonempty (D.Projection V) := by
  haveI := residue_series (τ := N.coords) (Λ := O)
  obtain ⟨q,⟨hq,he⟩,_⟩ := V.assign C₀
    (fun k β ↦ (D.M.framedAt k (oldElement X k β)).mat.val)
    (fun k β ↦ D.old.trivial _ _)
  exact ⟨q,hq,fun k ↦ he k (Finset.mem_univ _)⟩

end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ProjectionValues
section


/-! # The normalized old base change tests the actual Frobenius and inertia matrices -/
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
local notation "U₀" => MvPowerSeries N.coords O
local notation "C₀" => MvPowerSeries.C N.coords O

namespace Projection
variable (W : D.Projection V)
    (hq : ∀ z, q (Polar.induced (MvPowerSeries.C N.coords O) χ z).val = (ω z).val)
    (h : fitted N (D.M.raw.repr q hq) (D.M.raw.frames q hq) r)
include W h


omit [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)] [IsLocalRing Λ] in
theorem value_at (k : X.s) (β : Bool) :
    value ((q.comp W.map).comp (V.w k)) β = (r k (oldElement X k β)).val := by
  rw [RingHom.comp_assoc,← value_map,W.entries,← h]
  unfold Sequence.inFrame
  rw [← D.M.map_framed]
  rfl

set_option maxHeartbeats 810000 in
theorem agreement :
    a₀.comp U.old.v = q.comp W.map ↔ a₀.comp U.origin = q.comp C₀ ∧
      ∀ k : X.s, MatchesPair (X.away k).σ (X.away k).τ (over U a₀ k) (r k) := by
  have he : (q.comp W.map).comp V.l = q.comp C₀ := by rw [RingHom.comp_assoc,W.coeff]
  constructor
  · intro ha
    refine ⟨?_,fun k ↦ ?_⟩
    · rw [MixedLocal.origin,← RingHom.comp_assoc,ha,he]
    rw [MatchesPair,over,ha,W.value_at hq h,W.value_at hq h]
    exact ⟨rfl,rfl⟩
  rintro ⟨hc,ht⟩
  refine V.unique_maps ((RingHom.comp_assoc _ _ _).trans (hc.trans he.symm)) ?_
  intro k _ β
  rw [W.value_at hq h]
  cases β
  · exact (ht k).1.symm
  exact (ht k).2.symm

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.WeightSpace
section



/-! # Common coordinates for all three closed images -/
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
local notation "U₀" => MvPowerSeries N.coords O
local notation "C₀" => MvPowerSeries.C N.coords O

abbrev Space (N : Marking L p ρ C hS A) (X : FullSpace L p b ι O) :=
  MvPowerSeries X.WeightIndex (MvPowerSeries N.coords O)

namespace Projection
variable (W : D.Projection V)


abbrev incl (_W : D.Projection V) : U₀ →+* Space N X := MvPowerSeries.C X.WeightIndex U₀
abbrev base (_W : D.Projection V) : O →+* Space N X :=
  (MvPowerSeries.C X.WeightIndex U₀).comp C₀
abbrev old := W.incl.comp W.map

def weight (_W : D.Projection V) (w : X.WeightIndex) : Space N X := 1 + MvPowerSeries.X w
def mat (k : X.t) (x : L.oldGroup k) : Matrix ι ι (Space N X) :=
  W.incl.mapMatrix (D.M.framedAt k x).mat.val

abbrev matrices : X.Matrices (Space N X) := W.mat
abbrev ideal (b₀ : Bool) := Ideal.map W.incl (D.relations b₀)

def point (S₀ : X.Directions) (u : Space N X →+* Λ) (Z₀ : X.Frames Λ) : Prop :=
  FlaggedPoint S₀ (fun k x ↦ u.mapMatrix (W.mat k x)) (u ∘ W.weight) Z₀

omit [IsNoetherianRing Λ] [IsLocalRing Λ] [Finite (ResidueField Λ)]
    [IsAdicComplete (maximalIdeal Λ) Λ] in
theorem equation (u : Space N X →+* Λ) (b₀ : Bool) :
    W.ideal b₀ ≤ RingHom.ker u ↔ D.relations b₀ ≤ RingHom.ker (u.comp W.incl) := by
  rw [ideal,Ideal.map_le_iff_le_comap,RingHom.comap_ker]

omit [IsNoetherianRing Λ] [IsLocalRing Λ] [Finite (ResidueField Λ)]
    [IsAdicComplete (maximalIdeal Λ) Λ] in
theorem origin (u : Space N X →+* Λ) :
    (u.comp W.old).comp V.l = u.comp W.base := by
  rw [old,RingHom.comp_assoc,RingHom.comp_assoc,W.coeff]

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ProjectionFibre
section


/-! # Pullback of the incidence conditions to a normalized branch -/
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
local notation "U₀" => MvPowerSeries N.coords O
local notation "C₀" => MvPowerSeries.C N.coords O


namespace Projection
variable (W : D.Projection V)
    {S₀ : X.Directions} {u : Space N X →+* Λ}
    {hq : ∀ z, (u.comp W.incl) (Polar.induced (MvPowerSeries.C N.coords O) χ z).val = (ω z).val}
    (h : fitted N (D.M.raw.repr _ hq) (D.M.raw.frames _ hq) r)
include h


omit [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)] [IsLocalRing Λ] in
theorem p_entry (k : X.t) (x : L.oldGroup k) :
    u.mapMatrix (W.mat k x) = (r k x).val := by
  rw [← h]
  unfold Sequence.inFrame
  rw [← D.M.map_framed]
  rfl

set_option maxHeartbeats 1000000 in
theorem flag (ht : ∀ k, Tame.TrivialLift (r k))
    (B : Family.Bases X.F U.old.S) (hz : ∀ k, z₀ k ∈ maximalIdeal Λ) :
    (a₀.comp U.old.v = u.comp W.old ∧ W.point S₀ u (view U B a₀ z₀ hz)) ↔
      (a₀.comp U.origin = u.comp W.base ∧ Conditions U B a₀ z₀ r ∧
        FullSpace.prescribed S₀ r (view U B a₀ z₀ hz) = u ∘ W.weight) := by
  have eq := W.agreement (U := U) (a₀ := a₀) hq h
  have hv := flag_iff (S₀ := S₀) (Z := view U B a₀ z₀ hz) (ω := u ∘ W.weight)
    (M := fun k x ↦ u.mapMatrix (W.mat k x)) (W.p_entry h) ht
  constructor
  · rintro ⟨ha,hu⟩
    obtain ⟨hb,hh⟩ := eq.mp ha
    obtain ⟨hp,he⟩ := hv.mp hu
    exact ⟨hb,⟨hz,fun k ↦ ht k,hh,hp⟩,he⟩
  rintro ⟨ha,hc,he⟩
  exact ⟨eq.mpr ⟨ha,hc.tame⟩,hv.mpr ⟨hc.ord,he⟩⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
