import CoreBatch00103
import CoreBatch00245
import CoreBatch00251
import BUFM.FullCount
import CoreBatch00232
import BUFM.PositivePlan
import CoreBatch00246
import BUFM.FullDimension
import BUFM.FullRealization
import BUFM.LocalRootTest
import BUFM.RootSlices
import CoreBatch00112
import BUFM.MinorLock
import BUFM.SignedAbsolute
import BUFM.ResidualCut
import BUFM.PairedReduction
import CoreBatch00116
import CoreBatch00127
import CoreBatch00101
import Positive.GenericDual


-- Positive.SliceModelFlags
section



/-! # Transfer of the triangular flag estimate to the chart -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Sparse.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {A B : Type u} [Field A] [CommRing B]
    {d : ℕ}

namespace Slice
variable {D : X.Slice Q}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable {Y : Data P} {f g : D.Ring P →+* B}


open Flags
variable [Finite A] [Fintype T] {Z : Type u} [Group Z] {e : Symmetry Q Z}
    {P₀ : ι → ι → Prop} {g₀ main gap : ℕ} {z : Z} {G : T → Flags.Chart ι A}

namespace Model
variable (M : Model P U R Y)
include M

omit [Finite A] [Fintype T] in
theorem tests (i : T) : (Y i).n ≤ X.deg i + 2 := by
  rcases X.cover i with hi|hi
  · rw [(M.ordinary ⟨i,hi⟩).2.2,X.atP ⟨i,hi⟩]
  rw [(M.old ⟨i,hi⟩).1]; exact Nat.zero_le _

omit [Finite A] [Fintype T] in
theorem residual (ho : ∀ k : X.t, X.idx k = (G k).idx ∧ U k = (G k).U) (k : X.t) :
    (Y k).chart = (G k).over ((residue _).comp (D.base P)) := by
  unfold LocalDatum.chart Flags.Chart.over
  rw [(M.ordinary k).1,frame_red,(ho k).2,(M.ordinary k).2.1,(ho k).1]
  rfl

theorem estimate (ho : ∀ k : X.t, X.idx k = (G k).idx ∧ U k = (G k).U)
    (hr : Function.Surjective ((residue _).comp (D.base P)))
    (he : FlagInequality e z P₀ G X.deg g₀ main gap) :
    FlagInequality e z P₀ (fun i ↦ (Y i).chart) X.deg g₀ main gap := by
  intro F d' hd hf hn
  have eq : ∑ i, X.deg i * Flags.count F (Y i).chart = ∑ i, X.deg i * Flags.count F (G i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases X.cover i with hi|hi
    · rw [M.residual ho ⟨i,hi⟩,count_over _ _ hr]
    rw [X.atOld ⟨i,hi⟩,zero_mul,zero_mul]
  rw [eq]
  exact he _ d' hd hf hn

end Model
end Slice
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- Positive.SliceSize
section


/-! # Ordinary parameters and the dimension of the smaller coefficient ring -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Sparse.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {A B : Type u} [CommRing A] [CommRing B]
    {d : ℕ}

namespace Slice
variable {D : X.Slice Q}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable {Y : Data P} {f g : D.Ring P →+* B}


open Flags

abbrev mass (D : X.Slice Q) := ∑ i, (D.parts i).weightDim

theorem mass_sum (D : X.Slice Q) :
    D.mass = ∑ k : D.mov, ((X.ord k.val).D+1) *
      Sparse.count (rankOf (X.idx k.val)) Q := rfl

variable [Fintype T] [Fintype (Polar.Cells Q)]

abbrev dimension (D : X.Slice Q) (d : ℕ) :=
  d + D.mass + Fintype.card T * size Q

theorem dimension_eq (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (P : D.Chart A d) :
    ringKrullDim (D.Ring P) = ↑(D.dimension d) := by
  have h := (P.geometry (T × Polar.Cells Q) DP CA).2.2.2.2
  rw [Fintype.card_prod,← Nat.card_eq_fintype_card (α := Polar.Cells Q)] at h
  exact h

omit [Fintype T] [Fintype (Polar.Cells Q)] in
theorem characteristic [CharP A p] (P : D.Chart A d) : CharP (D.Ring P) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [← map_natCast (D.base P) p,CharP.cast_eq_zero _ p,map_zero]

end Slice
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- Positive.MovingSum
section




/-! # Every degree-weighted flag count is covered by the moving parameters -/
noncomputable section
namespace BUFM.Primes.Catalogue.FullSpace.Slice
open Matrix Ordinary SectionTen Polar IsLocalRing Flags
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O k : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [Field k]
    {L : Catalogue S T} {Q : ι → ι → Prop}
    {X : FullSpace L p b ι O} [Fintype T]
    {D : X.Slice Q} {G : T → Flags.Chart ι k}

theorem moving_sum (hm : ∀ i : X.t, i ∈ D.mov)
    (ho : ∀ i : X.t, X.idx i = (G i).idx) :
    (∑ i, X.deg i * sizeAt Q (G i)) ≤ D.mass := by
  classical
  have he : (∑ i ∈ X.t, X.deg i * sizeAt Q (G i)) = ∑ i, X.deg i * sizeAt Q (G i) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hn
    rw [X.atOld ⟨i,(X.cover i).resolve_left hn⟩,zero_mul]
  rw [← he, Finset.sum_subtype X.t (fun _ ↦ Iff.rfl),D.mass_sum]
  let e : X.t ≃ D.mov := ⟨fun i ↦ ⟨i,hm i⟩,Subtype.val,fun _ ↦ rfl,fun _ ↦ rfl⟩
  refine le_trans ?_ (le_of_eq (Fintype.sum_equiv e
    (fun i : X.t ↦ ((X.ord i).D+1) * Sparse.count (rankOf (X.idx i)) Q) _ (fun _ ↦ rfl)))
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [X.atP i,ho i,sparse_count D.order.refl]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

end BUFM.Primes.Catalogue.FullSpace.Slice

end
end


-- Positive.MovingBudget
section



/-! # Budget transfer to all moving ordinary charts -/
noncomputable section
namespace BUFM.Primes.Catalogue.FullSpace.Slice
open Matrix Ordinary SectionTen Polar IsLocalRing Flags
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O k : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [Field k]
    {L : Catalogue S T} {Q : ι → ι → Prop}
    {X : FullSpace L p b ι O} [Fintype T]
    {D : X.Slice Q} {G : T → Flags.Chart ι k}

variable {σ : Equiv.Perm ι} {gap deg : ℕ}

theorem integrates (hm : ∀ i : X.t, i ∈ D.mov)
    (ho : ∀ i : X.t, X.idx i = (G i).idx) (hd : ∑ i, X.deg i = deg)
    (hl : ∀ i, realLoss Q σ ≤ sizeAt Q (G i)) :
    2 * (∑ i, X.deg i * sizeAt Q (G i)) ≤ 2 * (deg * realLoss Q σ) +
      2 * (D.mass - deg * realLoss Q σ) := by
  have he : deg * realLoss Q σ ≤ ∑ i, X.deg i * sizeAt Q (G i) := by
    rw [← hd, Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ ↦ Nat.mul_le_mul_left _ (hl i))
  have ha := moving_sum hm ho
  omega

theorem provides (hm : ∀ i : X.t, i ∈ D.mov)
    (ho : ∀ i : X.t, X.idx i = (G i).idx) (hd : ∑ i, X.deg i = deg)
    (hl : ∀ i, realLoss Q σ ≤ sizeAt Q (G i))
    (he : ∀ m : ℕ, 2 * (∑ i, X.deg i * sizeAt Q (G i)) ≤
      2 * (deg * realLoss Q σ) + m → UniversalGap Q σ G X.deg deg m gap) :
    ∃ m : ℕ, UniversalGap Q σ G X.deg deg m gap ∧ m + 2 * (deg * realLoss Q σ) ≤ 2 * D.mass := by
  refine ⟨_, he _ (integrates hm ho hd hl),?_⟩
  have hu : deg * realLoss Q σ ≤ ∑ i, X.deg i * sizeAt Q (G i) := by
    rw [← hd, Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ ↦ Nat.mul_le_mul_left _ (hl i))
  have ha := moving_sum hm ho
  omega

end BUFM.Primes.Catalogue.FullSpace.Slice

end
end


-- Positive.SliceWideFlags
section



/-! # Transfer of the triangular flag estimate to the chart -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Sparse.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {A B : Type u} [Field A] [CommRing B]
    {d : ℕ}

namespace Slice
variable {D : X.Slice Q}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable {Y : Data P} {f g : D.Ring P →+* B}


open Flags
variable [Finite A] [Fintype T] {Z : Type u} [Group Z] {e : Symmetry Q Z}
    {P₀ : ι → ι → Prop} {g₀ main gap : ℕ} {z : Z} {G : T → Flags.Chart ι A}

namespace Model
variable (M : Model P U R Y)
include M

open SectionTen
omit [Finite A] in
theorem wide_estimate (ho : ∀ k : X.t, X.idx k = (G k).idx ∧ U k = (G k).U)
    (he : UniversalGap Q (e.π z) G X.deg g₀ main gap) :
    UniversalGap Q (e.π z) (fun i ↦ (Y i).chart) X.deg g₀ main gap := by
  intro E _ _ f V hV
  let j := (residue _).comp (D.base P)
  have eq : ∑ i, X.deg i * flagCount (Y i).chart f V = ∑ i, X.deg i * flagCount (G i) (f.comp j) V := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases X.cover i with hi|hi
    · rw [M.residual ho ⟨i,hi⟩]
      rfl
    rw [X.atOld ⟨i,hi⟩,zero_mul,zero_mul]
  rw [eq]
  exact he E (f.comp j) V hV

end Model
end Slice
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- Positive.SliceTriangularBranch
section





/-! # A unique dominant branch on a block chart over a finite field -/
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
    {D : X.Slice Q}
    [Fintype (Polar.Cells Q)] [Finite Z]
namespace Marking

variable [Field Λ] [Finite Λ] [CharP Λ p]
    {ω : Z →* Λˣ} {U : X.Frames Λ} {H : Reps L ι Λ} {V : D.Chart Λ 0}
    {G : T → Flags.Chart ι Λ} {Y : Slice.Data V} {main gap : ℕ}

variable [IsNoetherianRing (D.Ring V)]

abbrev sliceDim (N : Marking L p ρ C hS A) (D : X.Slice Q) :=
  Fintype.card T * size Q + Fintype.card ι * Fintype.card N.J + (D.mass - N.loss Q)

set_option maxHeartbeats 1900000 in
theorem Compatible.slice_branch (E : N.Compatible (LocalDatum.old Y e (Polar.induced (D.base V) ω)))
    (M : Slice.Model V U H Y) (W₀ : Primes.Ground L p ρ) (ht : Function.Surjective (tag ρ))
    (hH : N.G.dual.OnUnits) (hs : BlockSides e (Polar.induced (D.base V) ω) s)
    (hm : ∀ k : X.t, k ∈ D.mov)
    (ho : ∀ k : X.t, X.idx k = (G k).idx ∧ U k = (G k).U)
    (est : SectionTen.UniversalGap Q (e.π N.involution) G X.deg (Fintype.card L.real.W) main gap)
    (hl : SectionTen.Large ι T gap)
    (hb : main + 2 * N.loss Q ≤ 2 * D.mass)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (conn : Connectedness.{u}) (i : T) : Nonempty (E.Branch i (N.sliceDim D)) := by
  obtain ⟨hc,hr,_,hloc,_⟩ := V.geometry (T × Polar.Cells Q) DP CA
  haveI := hc.complete
  haveI := hc.residue
  haveI := hc.prime
  haveI := hloc.2.1
  haveI := Slice.characteristic V
  haveI := field_complete Λ
  haveI : Finite (ResidueField Λ) := Finite.of_surjective _ residue_surjective
  obtain ⟨plan⟩ := positive_plan E W₀ hH ht hs
  have hδ : ringKrullDim Λ = ↑(0 : ℕ) := by
    rw [Nat.cast_zero]; exact Order.krullDim_eq_zero_of_unique
  have hX := M.finite DP CA hm (l := RingHom.id Λ) (fun x ↦ ⟨x,rfl⟩)
    e (Polar.induced (D.base V) ω)
  have he : SectionTen.UniversalGap Q (e.π N.involution) (fun i ↦ (Y i).chart) X.deg
      (Fintype.card L.real.W) (2 * (D.mass - N.loss Q)) gap := by
    intro F _ _ f Z₀ hV
    have h₀ := M.wide_estimate ho est F f Z₀ hV
    omega
  refine E.branch W₀ M.tests hδ CA norm plan hr (ω := ω) (fun _ ↦ rfl)
    hX he hl ?_ conn hloc (Slice.dimension_eq DP CA V) ?_ i
  · unfold sliceDim
    omega
  unfold sliceDim Slice.dimension
  omega

end Marking
end BUFM.Primes

end
end


-- Positive.TheUniformLowerDimensionForBothCompletedFlagBases
section




/-! # The common dimension estimate on the two normal local flag spaces -/

noncomputable section
namespace BUFM.Primes.Catalogue.FullSpace
open Matrix Ordinary SectionTen Polar Flags Geometry Curves Series IsLocalRing
universe u
set_option maxHeartbeats 1900000
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O k : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [Field k]
    {L : Catalogue S T} {Q : ι → ι → Prop}
    {X : FullSpace L p b ι O} [Fintype T]
    {D : X.Slice Q} {G : T → Flags.Chart ι k}
/-- The number of added free parameters need not agree with the dimension
of the stabilizer. The bound holds before adjoining these parameters. -/
theorem Slice.triangular_dimension {A : Type u} [CommRing A] {δ : ℕ}
    (P : D.Chart A δ) (σ : Type u) [Fintype σ]
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u})
    (hm : ∀ i : X.t, i ∈ D.mov)
    (ho : ∀ i : X.t, X.idx i = (G i).idx) :
    Flat (P.base σ) ∧ NormalLocal (P.Ring σ) ∧
    ringKrullDim (P.Ring σ) = ↑(δ + D.mass + Fintype.card σ) ∧
    (↑(δ + ∑ i, X.deg i * sizeAt Q (G i)) : WithBot ℕ∞) ≤ ringKrullDim (P.Ring σ) := by
  obtain ⟨_,_,hf,hn,hd⟩ := P.geometry σ DP CA
  refine ⟨hf,hn,hd,?_⟩
  rw [hd]
  have hh := moving_sum hm ho
  change _ ≤ (↑(δ + D.mass + Fintype.card σ) : WithBot ℕ∞)
  exact_mod_cast ((Nat.add_le_add_left hh δ).trans (Nat.le_add_right _ (Fintype.card σ)))

end BUFM.Primes.Catalogue.FullSpace

end


noncomputable section
namespace BUFM.Primes.Catalogue.FullSpace
open Matrix Ordinary SectionTen Polar Flags Geometry Curves Series IsLocalRing
universe u
set_option maxHeartbeats 1900000
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O k : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [Field k]
    {L : Catalogue S T} {Q : ι → ι → Prop}
    {X : FullSpace L p b ι O} [Fintype T]
    {D : X.Slice Q} {G : T → Flags.Chart ι k}
theorem normalized_dimension [IsLocalRing O] {π : O} {A : X.ProductAt π}
    {P : Ideal A.R} {d δ : ℕ} (U : X.Mixed A P d) (hs : X.OldSize d δ)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u})
    (G : T → Flags.Chart ι k) (hq : ∀ i j, Q i j) :
    NormalLocal (ChartRing U) ∧
    ringKrullDim (ChartRing U) =
      ↑(δ + Fintype.card T * Fintype.card ι ^ 2 + ∑ i, X.deg i * sizeAt Q (G i)) ∧
    (↑(δ + ∑ i, X.deg i * sizeAt Q (G i)) : WithBot ℕ∞) ≤ ringKrullDim (ChartRing U) := by
  have he : (∑ i, X.deg i * sizeAt Q (G i)) = (∑ i, X.deg i) * Ordinary.borel (Fintype.card ι) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ ↦ by rw [full_size _ hq])
  refine ⟨(U.geometry X.Coord DP CA).2.2.2.1,?_⟩
  rw [he,X.dimension U hs DP CA]
  refine ⟨rfl,?_⟩
  unfold rank
  exact_mod_cast (Nat.add_le_add_right (Nat.le_add_right δ
    (Fintype.card T * Fintype.card ι ^ 2)) ((∑ i, X.deg i) * Ordinary.borel (Fintype.card ι)))

end BUFM.Primes.Catalogue.FullSpace

end
end


-- Positive.DeterminantOnRootsForBothCompletedFlagBases
section





/-! # Root tests for the full normalized and triangular local bases -/

noncomputable section
namespace BUFM.Primes.Catalogue.FullSpace
open Matrix Ordinary SectionTen Polar Flags Geometry Curves Series IsLocalRing
universe u
set_option maxHeartbeats 1900000
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O k : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [Field k]
    {L : Catalogue S T} {Q : ι → ι → Prop}
    {X : FullSpace L p b ι O} [Fintype T]
    {D : X.Slice Q} {G : T → Flags.Chart ι k}
theorem Slice.triangular_roots {A : Type u} [CommRing A] [CharP A p] {δ : ℕ}
    (P : D.Chart A δ) (σ : Type u) [Fintype σ]
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u})
    {H : L.FieldDuality p} (hH : H.OnUnits)
    {J : Type u} [DecidableEq J] {l : ι → J} (hl : Characters.Labels Q l)
    (Y : ∀ i, LocalDatum (L.oldGroup i) Q (P.Ring σ))
    (i : T) (a : ℕ) (j : J) :
    Polar.slice l j ((Y i).rep (H.root i a)).val = 1 := by
  obtain ⟨hc,_,_,hn,_⟩ := P.geometry σ DP CA
  haveI := hc.noetherian
  haveI := hc.residue
  haveI := hc.prime
  haveI := hn.2.1
  haveI : CharP (P.Ring σ) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast (P.base σ) p,CharP.cast_eq_zero A p,map_zero]
  have hr : Tame.TrivialLift (Y i).rep := ⟨(Y i).cont,fun x ↦ Units.ext ((Y i).trivial x)⟩
  exact TorsionClass.slices (hH.torsion i a) hr hl (Y i).shape j

end BUFM.Primes.Catalogue.FullSpace

end


noncomputable section
namespace BUFM.Primes.Catalogue.FullSpace
open Matrix Ordinary SectionTen Polar Flags Geometry Curves Series IsLocalRing
universe u
set_option maxHeartbeats 1900000
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O k : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [Field k]
    {L : Catalogue S T} {Q : ι → ι → Prop}
    {X : FullSpace L p b ι O} [Fintype T]
    {D : X.Slice Q} {G : T → Flags.Chart ι k}
theorem Realization.normalized_roots [IsLocalRing O] {π : O} {A : X.ProductAt π}
    {P : Ideal A.R} {d : ℕ} {U : X.Mixed A P d}
    {B : Family.Bases X.F U.old.S} {c : TameGeometry.Choice} {Y : Entries U Q}
    (h : Realization U B c Y) (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u})
    {H : L.FieldDuality p} (hH : H.OnUnits) (i : T) {a : ℕ} (ha : a ≤ b) :
    ((Y i).rep (H.root i a)).val.det = 1 := by
  have hc : Coefficient p (ChartRing U) := (U.geometry X.Coord DP CA).1
  haveI := hc.noetherian
  haveI := hc.residue
  haveI := hc.prime
  exact (h.tests i).determinant hH ha

end BUFM.Primes.Catalogue.FullSpace

end
end


-- BUFM.ExpandedFlags
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing Ordinary Tame Polar Primes Catalogue Catalogue.FullSpace
universe u
variable {A : Type u} [Field A] {S : Set (Place A)} {T : Type u} {X : Catalogue S T}
    {p b : ℕ} [Fact p.Prime] {ι R O Λ : Type u} [CommRing R] [CommRing O]
    [Fintype ι] [DecidableEq ι] [CommRing Λ] [IsLocalRing R] [IsLocalRing Λ]
    {Y : FullSpace X p b ι O} {r : Reps X ι R} {Z : Y.Frames R}
set_option maxHeartbeats 850000


def extendReps (f : R →+* Λ) (r : Reps X ι R) : Reps X ι Λ :=
  fun i ↦ (GeneralLinearGroup.map f).comp (r i)

theorem expanded_flags (h : Y.Special r Z) (f : R →+* Λ) [IsLocalHom f] (D : Y.Directions)
    (hw : ∀ w, prescribed D r Z w = 1) :
    Y.Special (extendReps f r) (Incidence.change f Z) ∧
      ∀ w, prescribed D (extendReps f r) (Incidence.change f Z) w = 1 := by
  have hc (i) : TrivialLift (extendReps f r i) := (h.cont i).push f
  have ha := (h.flag D).map f
  have hh := (flag_iff (r := extendReps f r) (fun _ _ ↦ rfl) hc).mp ha
  refine ⟨⟨hc,hh.1,fun i ↦ ?_⟩,fun w ↦ ?_⟩
  · change GeneralLinearGroup.map f (r i (Y.away i).τ) = 1
    rw [h.unram,map_one]
  rw [hh.2,Function.comp_apply,hw,map_one]

omit [IsLocalRing R] [IsLocalRing Λ] in
theorem expanded_support {P : ι → ι → Prop} (f : R →+* Λ) (i : Y.t)
    (h : On P (Z i).val) : On P ((Incidence.change f Z i).val) := by
  intro a b he
  change f ((Z i).val a b) = 0
  rw [h a b he,map_zero]

variable [IsLocalRing O]

theorem fixed_reduction (j : ResidueField R →+* ResidueField O) (f : R →+* Λ)
    (l : O →+* Λ) [IsLocalHom l]
    (h : ∀ x, ResidueField.map l (j (residue R x)) = residue Λ (f x)) (B : GL ι R)
    {C : GL ι (ResidueField O)} (hc : C = GeneralLinearGroup.map (j.comp (residue R)) B) :
    ∃ V : GL ι O, GeneralLinearGroup.map (residue O) V = C ∧
      GeneralLinearGroup.map (residue Λ) (GeneralLinearGroup.map f B) =
        GeneralLinearGroup.map ((residue Λ).comp l) V := by
  obtain ⟨V,hv⟩ := lift_matrix C
  refine ⟨V,hv,Units.ext (Matrix.ext fun a b ↦ ?_)⟩
  have he : residue O (V.val a b) = j (residue R (B.val a b)) :=
    congrArg (fun U ↦ U.val a b) (hv.trans hc)
  change residue Λ (f (B.val a b)) = ResidueField.map l (residue O (V.val a b))
  rw [he,h]

end BUFM.Reduction

end
end


-- BUFM.LocalMinorBound
section





set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
open Pattern IsLocalRing Matrix Topology
universe u
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {ι Z T : Type u} [Group Z]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {S : Set (Place K)}
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι] [Fintype (Cells Q)]
    {L : Catalogue S T} {t : GK K →* Point e ν}
    {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    {ω : Z →* Λˣ}
open Catalogue Catalogue.FullSpace
set_option maxHeartbeats 1250000


/-- A minor from the cyclotomic and tag kernel, and the precision
it leaves on the original local groups. -/
def MinorBound (p : ℕ) [Fact p.Prime] (L : Catalogue S T) (t : GK K →* Point e ν)
    (r : Reps L ι R) : Prop :=
  ∃ y : Cells Q → GK K, (∀ z, y z ∈ (paired p (Point.tags.comp t)).ker) ∧
    basisDet Q (fun z ↦ (t (y z)).mat.val) ≠ 0 ∧
    ∀ (i : T) (x : L.oldGroup i) a b, ∃ w ∈ maximalIdeal R,
      ((r i x).val - 1) a b = basisDet Q (fun z ↦ (t (y z)).mat.val) ^ 8 * w

namespace MinorBound
variable {r : Reps L ι R}

theorem of_deep [IsDomain R] [IsDiscreteValuationRing R] {m : ℕ}
    (h : ∃ y : Cells Q → GK K, (∀ z, paired p (Point.tags.comp t) (y z) = 1) ∧
      basisDet Q (fun z ↦ (t (y z)).mat.val) ≠ 0 ∧
      Reduction.Avoidance.Deep (basisDet Q (fun z ↦ (t (y z)).mat.val)) m)
    (hu : ∀ (i : T) (x : L.oldGroup i) a b, ((r i x).val - 1) a b ∈ maximalIdeal R ^ m) :
    MinorBound p L t r := by
  obtain ⟨y,hy,hn,hd⟩ := h
  exact ⟨y,hy,hn,fun i x a b ↦ hd _ (hu i x a b)⟩

theorem mapped (h : MinorBound p L t r) (f : R →+* Λ) [IsLocalHom f]
    (hi : Function.Injective f) (hf : ∀ z, f (ν z).val = (ω z).val) :
    MinorBound p L ((Point.map e f hf).comp t) (Reduction.extendReps f r) := by
  obtain ⟨y,hy,hn,hd⟩ := h
  let v := (Point.map e f hf).comp t
  have he : basisDet Q (fun z ↦ (v (y z)).mat.val) =
      f (basisDet Q (fun z ↦ (t (y z)).mat.val)) := (RingHom.map_det f (basisMatrix Q (fun z ↦ (t (y z)).mat.val))).symm
  refine ⟨y,hy,?_,?_⟩
  · rw [he]
    exact fun e ↦ hn (hi (e.trans (map_zero f).symm))
  intro i x a b
  obtain ⟨w,hw,ha⟩ := hd i x a b
  refine ⟨f w,?_,?_⟩
  · exact map_nonunit f _ hw
  rw [he,← map_pow,← map_mul,← ha]
  change (f.mapMatrix (r i x).val - 1) a b = f.mapMatrix ((r i x).val - 1) a b
  rw [map_sub,map_one]
end MinorBound
end BUFM.Primes

end
end


-- BUFM.ActualMinor
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
open Pattern IsLocalRing Matrix Topology
universe u
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {ι Z T : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {A : Set ℕ}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {L : Catalogue S T} {ρ : GK K →* Point d ν}
    [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {ω : Z →* Λˣ}
open Catalogue Catalogue.FullSpace Presentation
namespace Marking
variable (N : Marking L p ρ C hS A) {t : GK K →* Point e ω}
    {v : N.M.G →* Point e ω}
set_option maxHeartbeats 1700000
variable {f : R →+* ResidueField Λ} {B : Type u} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] {g : Λ →+* B} {μ : Z →* Bˣ}

namespace ExactLift

omit [NumberField K] [Fintype T] in
theorem bound [Fintype (Cells Q)] {r : Reps L ι Λ}
    (h : ExactLift ρ S t f) (hm : MinorBound p L t r) :
    MinorBound p L h.narrow r := by
  obtain ⟨y,hy,hn,hd⟩ := hm
  refine ⟨y,fun z ↦ ?_,hn,hd⟩
  have he := MonoidHom.mem_ker.mp (hy z)
  rw [MonoidHom.mem_ker]
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact Prod.ext h₁ (Subtype.ext h₂)
end ExactLift

end Marking
end BUFM.Primes

end
end


-- BUFM.InfiniteModel
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
open Pattern IsLocalRing Matrix Topology
universe u
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {ι Z T : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {A : Set ℕ}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {L : Catalogue S T} {ρ : GK K →* Point d ν}
    [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {ω : Z →* Λˣ}
open Catalogue Catalogue.FullSpace Presentation
namespace Marking
variable (N : Marking L p ρ C hS A) {t : GK K →* Point e ω}
    {v : N.M.G →* Point e ω}
set_option maxHeartbeats 1700000
variable {f : R →+* ResidueField Λ} {B : Type u} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] {g : Λ →+* B} {μ : Z →* Bˣ}
variable [Fintype (Cells Q)] {r : Reps L ι Λ}


structure InfiniteModel (p : ℕ) [Fact p.Prime] (L : Catalogue S T)
    (ρ : GK K →* Point d ν) (t : GK K →* Point e ω)
    (f : R →+* ResidueField Λ) (r : Reps L ι Λ) : Prop where
  agreement : ExactLift ρ S t f
  bound : MinorBound p L t r
  places : ∀ i (x : L.oldGroup i), r i x = (t x.val).mat
  infinite : ¬ (Set.range t).Finite

namespace InfiniteModel
variable (h : InfiniteModel p L ρ t f r)

omit [NumberField K] [Fintype T] in
theorem actual (h : InfiniteModel p L ρ t f r) :
    InfiniteModel p L (Subtags.actual ρ) h.agreement.narrow f r :=
  ⟨h.agreement.actual,h.agreement.bound h.bound,h.places,fun he ↦
    h.infinite (h.agreement.recover he)⟩

omit [NumberField K] [Fintype T] in
theorem extend (h : InfiniteModel p L ρ t f r) [IsLocalHom g]
    (hi : Function.Injective g) (hg : ∀ z, g (ω z).val = (μ z).val) :
    InfiniteModel p L ρ ((Point.map e g hg).comp t) ((ResidueField.map g).comp f)
      (Reduction.extendReps g r) := by
  refine ⟨h.agreement.push hg,h.bound.mapped g hi hg,fun i x ↦ ?_,
    fun hv ↦ h.infinite (finite_of_mapped hg hi hv)⟩
  change GeneralLinearGroup.map g (r i x) = _
  rw [h.places]
  rfl
end InfiniteModel
end Marking
end BUFM.Primes

end
end


-- BUFM.MovingFrames
section

set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing Ordinary Tame Polar Primes Catalogue Catalogue.FullSpace
universe u
variable {A : Type u} [Field A] {S : Set (Place A)} {T : Type u} {X : Catalogue S T}
    {p b : ℕ} [Fact p.Prime] {ι R O Λ : Type u} [CommRing R] [CommRing O]
    [Fintype ι] [DecidableEq ι] [CommRing Λ] [IsLocalRing R] [IsLocalRing Λ]
    {Y : FullSpace X p b ι O} {r : Reps X ι R} {Z : Y.Frames R}
set_option maxHeartbeats 850000


structure MobilePlan (Y : FullSpace X p b ι O) (P : ι → ι → Prop) (r : Reps X ι R) where
  frames : Y.Frames R
  mobile : ∀ i : Y.t, On P (frames i).val
  special : Y.Special r frames
  weights : ∀ (D : Y.Directions) (w : Y.WeightIndex), prescribed D r frames w = 1

namespace MobilePlan
variable {P Q : ι → ι → Prop} (D : MobilePlan Y P r)

def enlarge (h : ∀ i j, P i j → Q i j) (D : MobilePlan Y P r) : MobilePlan Y Q r :=
  ⟨D.frames,fun i j k hn ↦ D.mobile i j k (fun e ↦ hn (h _ _ e)),D.special,D.weights⟩

theorem extend (f : R →+* Λ) [IsLocalHom f] (S₁ : Y.Directions) :
    Y.Special (extendReps f r) (Incidence.change f D.frames) ∧
      (∀ w, prescribed S₁ (extendReps f r) (Incidence.change f D.frames) w = 1) ∧
      (∀ i : Y.t, On P ((Incidence.change f D.frames i).val)) := by
  have hh := expanded_flags D.special f S₁ (D.weights S₁)
  exact ⟨hh.1,hh.2,fun i ↦ expanded_support (Y := Y) (Z := D.frames) f i (D.mobile i)⟩

end MobilePlan
end BUFM.Reduction

end
end


-- BUFM.MinorTag
section

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
open Pattern IsLocalRing Matrix Topology
universe u
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {ι Z T : Type u} [Group Z]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {S : Set (Place K)}
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι] [Fintype (Cells Q)]
    {L : Catalogue S T} {t : GK K →* Point e ν}
    {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    {ω : Z →* Λˣ}
open Catalogue Catalogue.FullSpace
set_option maxHeartbeats 1250000


theorem MinorBound.with_pair {m : ℕ} [IsDomain R] [IsDiscreteValuationRing R] {r : Reps L ι R}
    {a : GK K →* Z} (ha : ∀ x, (t x).tag = a x)
    (h : ∃ y : Cells Q → GK K, (∀ z, paired p a (y z) = 1) ∧
      basisDet Q (fun z ↦ (t (y z)).mat.val) ≠ 0 ∧
      Reduction.Avoidance.Deep (basisDet Q (fun z ↦ (t (y z)).mat.val)) m)
    (hu : ∀ (i : T) (x : L.oldGroup i) k l, ((r i x).val - 1) k l ∈ maximalIdeal R ^ m) :
    MinorBound p L t r := by
  have he : Point.tags.comp t = a := MonoidHom.ext ha
  apply MinorBound.of_deep _ hu
  rw [he]
  exact h
end BUFM.Primes

end
end


-- Positive.CommonCharacters
section



/-! # Matching the two scalar characters in equal characteristic -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Geometry 
variable {p : ℕ} [Fact p.Prime] {A D O : Type u} [CommRing A] [CommRing D] [CommRing O]
    [IsLocalRing A] [CharP A p] [IsLocalRing O] [IsDomain D] [IsDiscreteValuationRing D]
    [CharP D p] [Finite (ResidueField D)] [IsAdicComplete (maximalIdeal D) D]
    {F : Type u} [Field F] [Finite F] [CharP F p]


open Polar
variable {Z : Type u} [Group Z] [Finite Z]
    {b : ResidueField D →+* ResidueField O}
    {χ : Z →* Oˣ} {η : Z →* Dˣ}
    [Finite (ResidueField O)] [CharP (ResidueField O) p]

omit [Finite (ResidueField D)] [IsAdicComplete (maximalIdeal D) D] in
include p in
theorem compared_scalars (T : EtaleConstants.{u}) (U : UnramifiedConstants D (ResidueField O) b)
    (hs : ∀ z, b (residue D (η z).val) = residue O (χ z).val) :
    ∃ l : O →+* U.A, ∃ _ : IsLocalHom l,
      (∀ x, ResidueField.map l (b x) = ResidueField.map (algebraMap D U.A) x) ∧
      (∀ z, l (χ z).val = algebraMap D U.A (η z).val) ∧ (∀ π, Irreducible π → l π = 0) := by
  obtain ⟨a,ha⟩ := lift_residue (p := p) T U
  haveI := charP_of_injective_ringHom (FaithfulSMul.algebraMap_injective D U.A) p
  let l := a.comp (residue O)
  haveI : IsLocalHom l := by infer_instance
  have hm (x) : ResidueField.map l x = residue U.A (a x) := by
    obtain ⟨y,rfl⟩ := residue_surjective x
    exact ResidueField.map_residue l _
  refine ⟨l,inferInstance,fun x ↦ (hm _).trans (ha _),?_,fun π h ↦ ?_⟩
  · apply same_scalars (p := p) (induced l χ) (induced (algebraMap D U.A) η)
    intro z
    change residue U.A (a (residue O (χ z).val)) = residue U.A (algebraMap D U.A (η z).val)
    rw [← hs,ha,ResidueField.map_residue]
  · change a (residue O π) = 0
    rw [(residue_eq_zero_iff π).mpr h.not_isUnit,map_zero]

end BUFM.PositiveBG

end
end


-- Positive.PairedBound
section




set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {τ : G ≃* G}
    {ι : Type u} {O : Type u} {R : Type u} [CommRing R]
set_option maxHeartbeats 800000

namespace Whole
open PairedModel BUFM.PositiveBG
variable [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {M : G →* Matrix ι ι R} {η : G →* Rˣ}

open HalfAction Polar
open Avoidance
variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    (L : RichDual M H τ) (E : Multiplier H τ η O)


open Primes Catalogue Catalogue.FullSpace
variable {A T : Type u} [Field A] {S : Set (Place A)} {X : Catalogue S T}
    {p n : ℕ} [Fact p.Prime] (C : SignedSource (GK A) τ)
    [Fintype (Cells (parts (O := O) (coarse M H)))]

theorem bound_at_places
    (hd : Retained (parts (coarse M H)) (subgroupValues M τ η O H) n)
    (hh : PrecisionHit M H τ η O C (paired p (tag (reduced L E C))) n)
    (ho : ∀ i (x : X.oldGroup i), level L E C n x.val = 1)
    {r : Reps X (Rows ι O) R} (hr : ∀ i (x : X.oldGroup i), r i x = (lattice L E C x.val).mat) :
    MinorBound p X (lattice L E C) r := by
  refine MinorBound.with_pair (a := tag (reduced L E C)) (m := n)
    (shared_tag L E C) (spreading L E C (q := paired p (tag (reduced L E C))) hd hh) ?_
  intro i x a b
  rw [hr i x]
  exact level_entry L E C (ho i x) a b

end Whole
end BUFM.Reduction

end
end
