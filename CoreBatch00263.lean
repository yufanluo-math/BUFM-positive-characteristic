import BUFM.AvoidDiscriminant
import BUFM.ChosenDiscriminants
import CoreBatch00245
import BUFM.FlagCenters
import BUFM.ModelFinite
import BUFM.DyadicSites
import BUFM.FullCount
import BUFM.PositivePlan
import BUFM.QuartetSites


-- BUFM.DiscriminantAtFlag
section




/-! # The fine family detects the discriminant on a unique branch at a residual flag -/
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

variable [Finite R] [CharP R p] [Finite (ResidueField (ChartRing U))]
    {J₁ : Ideal (MvPowerSeries N.coords (ChartRing U))}

omit [Finite R] [CharP R p] in
theorem initial_fine (N : Marking L p ρ C hS A) (s : N.coords) :
    seed N.words.B.w ((reduction N.point).comp N.run.v) s = N.initial s := by
  rcases s with ⟨k,i,l⟩|(⟨k,i,l⟩|⟨k,i⟩)
  · rfl
  · change (1 : Matrix ι ι (ResidueField R)) i l =
      (residue R).mapMatrix (1 : Matrix ι ι R) i l
    rw [map_one]
  change (0 : Polynomial _).coeff _ = residue R ((0 : Polynomial R).coeff _)
  rw [Polynomial.coeff_zero,Polynomial.coeff_zero,map_zero]

namespace Compatible
variable (H : FinePoint L p ρ)
    (D : N.Compatible (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ)))

include H in
set_option maxHeartbeats 1800000 in
theorem avoids (CA : CommutativeAlgebra.{u}) (h : N.data.Separates N.G N.run i)
    (hm : M.AtResidual (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ)).values
      (D.bar.comp N.run.v))
    (ho : ∀ s, residue _ (M.c s) = seed N.words.B.w (D.bar.comp N.run.v) s)
    (hu : ∀ J ∈ M.ideal.minimalPrimes, J = J₁) :
    M.disc ∉ J₁ := by
  letI : Fintype N.letters := Fintype.ofFinite _
  obtain ⟨hno,B,hB,hseed,he,hn⟩ := h
  have hzero (k x) : B.old k x = 1 := by
    rw [hB.1,changeValues]
    erw [show N.data.points.values k x = 1 from N.old H.ground k x,map_one]
  have ht (g) : (D.bar.comp N.run.v g).tag = (B.raw.t g).tag := (hB.2 g).1.symm
  have hc (s) : (D.j.comp (residue R)) (B.c s) = residue _ (M.c s) := by
    rw [RingHom.comp_apply,hseed,N.initial_fine,ho,D.initial_value]
  exact Presentation.avoids (p := p) D.pattern CA hm
    (LocalDatum.old Y e (Polar.induced (U.coeff X.Coord) χ)).tags D.trivial
    (D.j.comp (residue R)) D.scalars hzero ht hc he hn hu

end Compatible
end Marking
end BUFM.Primes

end
end


-- BUFM.OldFlagCenter
section



/-! # All marked bases have the same residue over the old coordinate ring -/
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


open Incidence

def toOld (A : X.ProductAt π) : ResidueField O →+* ResidueField A.R := by
  haveI := A.over.finite
  haveI := toward_finite A.l
  exact ResidueField.map A.l

def selectedBasis (A : X.ProductAt π) (G : T → Chart ι (ResidueField O)) :
    Incidence.Frames X.t ι (ResidueField A.R) :=
  fun k ↦ GeneralLinearGroup.map (toOld A) (G k).U

theorem Oriented.common {U : X.Mixed A P d} {B : Bases X.F U.old.S} (h : Oriented U B G)
    (a : U.old.S →+* ResidueField A.R) (ha : a.comp U.old.v = residue A.R) :
    Incidence.change a B = selectedBasis A G := by
  haveI := A.over.finite
  haveI := toward_finite A.l
  funext k
  obtain ⟨_,V,hV,hB⟩ := h k
  rw [Incidence.change,hB,selectedBasis,← hV]
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact (DFunLike.congr_fun ha (A.l (V.val i j))).trans
    (ResidueField.map_residue A.l (V.val i j)).symm

theorem old_field {U : X.Mixed A P d} (h : U.old.Original) :
    Function.Surjective ((residue U.old.S).comp U.old.v) := by
  intro y
  obtain ⟨z,hz⟩ := h.residue_onto y
  exact ⟨A.l z,hz⟩

end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.ModelFlags
section



/-! # Transfer of the triangular flag estimate to the chart -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {J A B : Type u} [Fintype J] [DecidableEq J] [Field A] [CommRing B]
    {d : ℕ}

namespace Division
variable {D : X.Division Q J}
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
end Division
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.DividedSize
section


/-! # Ordinary parameters and the dimension of the smaller coefficient ring -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {J A B : Type u} [Fintype J] [DecidableEq J] [CommRing A] [CommRing B]
    {d : ℕ}

namespace Division
variable {D : X.Division Q J}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable {Y : Data P} {f g : D.Ring P →+* B}


open Flags

abbrev mass (D : X.Division Q J) := ∑ i, (D.parts i).weightDim

theorem mass_sum (D : X.Division Q J) :
    D.mass = ∑ k : D.mov, ((X.ord k.val).D+1) *
      ∑ j, borel (Fintype.card (SumBlocks.Part (D.label k) j)) := by
  rw [mass,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  rfl

variable [Fintype T] [Fintype (Polar.Cells Q)]

abbrev dimension (D : X.Division Q J) (d : ℕ) :=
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

end Division
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.ThreeSizes
section



/-! # Multiplicities of the three labels in a dyadic decomposition -/
noncomputable section
namespace BUFM.Flags.Three
open Matrix Pattern Polar Ordinary
universe u
variable {ι : Type u} [Fintype ι] {s : Equiv.Perm ι} {m : ℕ} (D : Three s m)


abbrev Label := ULift.{u} (Fin 3)
abbrev label (i : ι) : Label.{u} := ⟨⟨D.level i,by have := D.mirror i; omega⟩⟩
abbrev merged (_ : ι) : Label.{u} := ⟨0⟩

include D in
theorem part_card (n : Label.{u}) :
    Fintype.card (SumBlocks.Part D.label n) = Nat.card {i // D.level i = n.down.val} := by
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦
    ⟨fun h ↦ congrArg (fun k : Label.{u} ↦ k.down.val) h,
      fun h ↦ ULift.ext _ _ (Fin.ext h)⟩

theorem single : Nat.card {i // D.level i = 1} = 1 := by
  let e : {i // D.level i = 1} ≃ {i // i = D.z} :=
    Equiv.subtypeEquiv (Equiv.refl ι) D.middle
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype_eq]

theorem split_sum (f : ℕ → ℕ) :
    (∑ l, f (Fintype.card (SumBlocks.Part D.label l))) = f m + (f 1 + f m) := by
  rw [← Fintype.sum_equiv (Equiv.ulift.symm : Fin 3 ≃ Label.{u})
    (fun i ↦ f (Nat.card {a // D.level a = i.val})) _
    (fun i ↦ congrArg f (D.part_card _).symm)]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,D.left,D.single,
    show 0+1+1 = (2 : ℕ) by rfl,D.right,Finset.univ_eq_empty,Finset.sum_empty,add_zero]

theorem all_in_one (f : ℕ → ℕ) (hf : f 0 = 0) :
    (∑ l, f (Fintype.card (SumBlocks.Part (merged (ι := ι)) l))) = f (Fintype.card ι) := by
  rw [Finset.sum_eq_single (ULift.up (0 : Fin 3))]
  · exact congrArg f (Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ ↦ rfl)))
  · intro x _ hx
    have he : IsEmpty (SumBlocks.Part (merged (ι := ι)) x) :=
      ⟨fun i ↦ hx i.property.symm⟩
    rwa [Fintype.card_eq_zero]
  simp

end BUFM.Flags.Three

end
end


-- BUFM.LevelSums
section


/-! # Counting the cells and reflected diagonal of a three-step parabolic -/
noncomputable section
namespace BUFM.Flags.Three
open Matrix Pattern Polar Ordinary
universe u
variable {ι : Type u} [Fintype ι] {s : Equiv.Perm ι} {m : ℕ} (D : Three s m)


theorem sum_level (f : ℕ → ℕ) :
    (∑ i, f (D.level i)) = m * f 0 + (f 1 + m * f 2) := by
  rw [← Fintype.sum_fiberwise D.label]
  have h (l : Label.{u}) :
      (∑ i : SumBlocks.Part D.label l, f (D.level i.val)) =
        Nat.card {i // D.level i = l.down.val} * f l.down.val := by
    rw [← part_card]
    have hh : (fun _ : SumBlocks.Part D.label l ↦ f l.down.val) =
        (fun i ↦ f (D.level i.val)) := by
      funext i
      exact congrArg f (congrArg (fun k : Label.{u} ↦ k.down.val) i.property.symm)
    rw [← hh,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  simp_rw [h]
  rw [← Fintype.sum_equiv (Equiv.ulift.symm : Fin 3 ≃ Label.{u})
    (fun i ↦ Nat.card {a // D.level a = i.val} * f i.val) _ (fun _ ↦ rfl)]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,D.left,D.single,one_mul,
    show 0+1+1 = (2 : ℕ) by rfl,D.right,Finset.univ_eq_empty,Finset.sum_empty,add_zero]

theorem triangle_size : size D.triangle = 3*m^2+2*m+1 := by
  classical
  have h : size D.triangle = ∑ i, ∑ j, if D.level i ≤ D.level j then 1 else 0 := by
    rw [← Fintype.sum_prod_type (fun x : ι × ι ↦ if D.level x.1 ≤ D.level x.2 then 1 else 0)]
    rw [size,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]
    congr 1
    exact Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [h,D.sum_level (fun i ↦ ∑ j, if i ≤ D.level j then 1 else 0)]
  rw [D.sum_level (fun j ↦ if 0 ≤ j then 1 else 0),
    D.sum_level (fun j ↦ if 1 ≤ j then 1 else 0),
    D.sum_level (fun j ↦ if 2 ≤ j then 1 else 0)]
  norm_num
  ring

theorem mirrors : mirrored D.triangle s = m+1 := by
  classical
  have h : mirrored D.triangle s = ∑ i, if D.level i ≤ 1 then 1 else 0 := by
    rw [mirrored,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]
    congr 1
    exact Finset.filter_congr fun i _ ↦ by
      change D.level i ≤ D.level (s i) ↔ D.level i ≤ 1
      have := D.mirror i
      omega
  rw [h,D.sum_level (fun i ↦ if i ≤ 1 then 1 else 0)]
  norm_num

theorem triangle_loss : 2 * realLoss D.triangle s = 3*m^2+m := by
  have hr : Reflected D.triangle s := by
    intro i j
    change D.level i ≤ D.level (s j) → D.level j ≤ D.level (s i)
    have := D.mirror i
    have := D.mirror j
    omega
  have h := real_loss hr
  rw [D.mirrors,D.triangle_size] at h
  omega

end BUFM.Flags.Three

end
end


-- BUFM.PositiveCounts
section


/-! # The ordinary counts for the two orientations -/
noncomputable section
namespace BUFM.Flags.Three
open Matrix Pattern Polar Ordinary
universe u
variable {ι : Type u} [Fintype ι] {s : Equiv.Perm ι} {m : ℕ} (D : Three s m)


theorem twice_borel (n : ℕ) : 2 * borel n = n^2+n := by
  obtain ⟨a,ha⟩ := Nat.even_mul_succ_self n
  rw [mul_add,mul_one,← pow_two] at ha
  have h : n ≤ n^2 := by
    rw [pow_two]
    exact Nat.le_mul_self _
  unfold Ordinary.borel roots
  omega

def contribution (m : ℕ) (p : Bool) :=
  if p then borel (2*m+1) else 2*borel m + 1

theorem difference (m : ℕ) :
    contribution m true = contribution m false + (m^2+2*m) := by
  simp only [contribution,if_true,Bool.false_eq_true,if_false]
  have h := twice_borel (2*m+1)
  have h' := twice_borel m
  rw [show (2*m+1)^2+(2*m+1) = 4*m^2+6*m+2 by ring] at h
  omega

theorem paired :
    contribution m true + contribution m false = 2*realLoss D.triangle s + (3*m+2) := by
  rw [D.triangle_loss,difference]
  have h := twice_borel m
  simp only [contribution,Bool.false_eq_true,if_false]
  omega

abbrev tags (b : Bool) : ι → Label.{u} := if b then merged else D.label

theorem tags_same (b : Bool) (i j : ι) (h : D.coarse i j) : D.tags b i = D.tags b j := by
  cases b
  · exact ULift.ext _ _ (Fin.ext h)
  rfl

theorem tag_sum (b : Bool) :
    (∑ l, borel (Fintype.card (SumBlocks.Part (D.tags b) l))) = contribution m b := by
  cases b
  · change (∑ l, borel (Fintype.card (SumBlocks.Part D.label l))) = 2*borel m + 1
    rw [split_sum,show borel 1 = 1 from rfl]; omega
  change (∑ l, borel (Fintype.card (SumBlocks.Part (merged (ι := ι)) l))) = borel (2*m+1)
  rw [all_in_one borel rfl,D.card]

end BUFM.Flags.Three

end
end


-- BUFM.OrientationSum
section



/-! # The larger Borel at positive and surplus sites -/
noncomputable section
namespace BUFM.Flags
open Matrix Pattern Polar Ordinary
universe u
variable {ι : Type u} [Fintype ι] {s : Equiv.Perm ι} {m : ℕ} {D : Three s m}

open Three
variable {T V W B k : Type u} [Fintype T] [Fintype V] [Fintype W] [Fintype B]
    [DecidableEq ι] [Field k] {G : T → Chart ι k} {D₀ : T → ℕ}
    {deg e : ℕ}
namespace MatchedSites
variable {A : Matched ι k V W} (L : MatchedSites G D₀ A B)


def side (t : T) : Bool :=
  Sum.elim (fun _ ↦ true) (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) (L.loc.symm t)

theorem weighted (f : Bool → ℕ) :
    ∑ t, D₀ t * f (L.side t) =
      (∑ v, A.degree v) * (f true + f false) + (∑ w, A.extraDegree w) * f true := by
  have h := Fintype.sum_equiv L.loc (fun i ↦ D₀ (L.loc i) * f (L.side (L.loc i)))
    (fun i ↦ D₀ i * f (L.side i)) (fun _ ↦ rfl)
  rw [← h]
  simp only [side,Equiv.symm_apply_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    fun v ↦ (L.pos v).2,fun v ↦ (L.neg v).2,fun w ↦ (L.extra w).2,L.old,zero_mul,
    Finset.sum_const_zero,add_zero,mul_add,Finset.sum_mul,add_assoc]

theorem parameter_count (L : MatchedSites G D₀ A B) (D : Three s m)
    (hd : deg = ∑ i, D₀ i) (hu : (∑ w, A.extraDegree w) = 2*e) :
    2 * (∑ t, D₀ t * contribution m (L.side t)) =
      deg*(3*m+2) + 2*e*(m^2+2*m) + 2*deg*realLoss D.triangle s := by
  rw [L.weighted, L.degree hd, hu]
  have h := D.paired
  rw [difference] at h
  have hp : 2*contribution m true = 2*realLoss D.triangle s + (3*m+2) + (m^2+2*m) := by
    rw [difference]; omega
  rw [D.paired,mul_add 2 _ (2*e*_),mul_left_comm 2 (2*e), hp]
  ring


end MatchedSites
end BUFM.Flags

end
end


-- BUFM.MovingSum
section



/-! # Weighted ordinary data on the moving locus -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
open Flags
variable [Fintype T] {X : FullSpace L p b ι O}


open Flags.Three Pattern
variable {s : Equiv.Perm ι} {m : ℕ} (D : Three s m)
    {W B k V : Type u} [Field k] [Fintype V] [Fintype W] [Fintype B]
    {G : T → Chart ι k} {A : Matched ι k V W}

theorem weighted_deg (X : FullSpace L p b ι O)
    {P : Finset X.t} (h : ∀ i, i ∈ P) (f : T → ℕ) :
    ∑ i, X.deg i * f i = ∑ i : P, (X.ord i.val).D * f i.val := by
  have he : (∑ i ∈ X.t, X.deg i * f i) = ∑ i, X.deg i * f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hn
    rw [X.atOld ⟨i,(X.cover i).resolve_left hn⟩,zero_mul]
  rw [← he,Finset.sum_subtype X.t (fun _ ↦ Iff.rfl)]
  have hp : (∑ i ∈ P, (X.ord i).D * f i) = ∑ i : X.t, (X.ord i).D * f i :=
    congrArg (fun R ↦ ∑ i ∈ R, (X.ord i).D * f i) (Finset.eq_univ_of_forall h)
  rw [Finset.sum_subtype P (fun _ ↦ Iff.rfl)] at hp
  rw [hp]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (· * f i) (X.atP i)

theorem mass_bound {e deg : ℕ} (H : MatchedSites G X.deg A B)
    (D₁ : X.Division D.triangle Label.{u})
    (h : ∀ i, i ∈ D₁.mov) (hl : ∀ k : D₁.mov, D₁.label k = D.tags (H.side k.val))
    (hd : deg = ∑ i, X.deg i) (hu : (∑ w, A.extraDegree w) = 2*e) :
    deg*(3*m+2) + 2*e*(m^2+2*m) + 2*(deg*realLoss D.triangle s) ≤ 2*D₁.mass := by
  rw [← mul_assoc,← H.parameter_count D hd hu,X.weighted_deg h,D₁.mass_sum]
  apply Nat.mul_le_mul_left
  refine Finset.sum_le_sum (fun k _ ↦ ?_)
  rw [hl,D.tag_sum]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)


end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.PairedDegrees
section


/-! # A pairing of equal degrees with surplus and degree-zero sites -/
noncomputable section
namespace BUFM.Flags
open Matrix Pattern Polar Ordinary
universe u
variable {ι : Type u} [Fintype ι] {s : Equiv.Perm ι} {m : ℕ} {D : Three s m}

open Three
variable {T V W B k : Type u} [Fintype T] [Fintype V] [Fintype W] [Fintype B]
    [DecidableEq ι] [Field k] {G : T → Chart ι k} {D₀ : T → ℕ}
    {deg e : ℕ}



structure Pairing (D₀ : T → ℕ) (V W B : Type u) where
  loc : (V ⊕ V ⊕ W ⊕ B) ≃ T
  match_deg : ∀ v, D₀ (loc (.inr (.inl v))) = D₀ (loc (.inl v))
  zero : ∀ b, D₀ (loc (.inr (.inr (.inr b)))) = 0

namespace Pairing
variable (H : Pairing D₀ V W B)
abbrev r (v : V) := D₀ (H.loc (.inl v))
abbrev q (w : W) := D₀ (H.loc (.inr (.inr (.inl w))))
def positive (t : T) : Bool :=
  Sum.elim (fun _ ↦ true) (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) (H.loc.symm t)
variable (a : D.Arrangement k) (v : D.Shear k)
def charts (t : T) : Chart ι k := if H.positive t then a.pos else a.neg v

def data : MatchedSites (H.charts a v) D₀
    (Arrangement.family (fun _ : V ↦ a) H.r (fun _ : W ↦ a.pos) H.q (fun _ ↦ v)) B where
  loc := H.loc
  pos i := ⟨by simp [charts,positive,Arrangement.family],rfl⟩
  neg i := ⟨by simp [charts,positive,Arrangement.family],H.match_deg i⟩
  extra i := ⟨by simp [charts,positive,Arrangement.family],rfl⟩
  old := H.zero

omit [Fintype T] [Fintype V] [Fintype W] [Fintype B] in
theorem index_eq (j : T) : (H.charts a v j).idx = (H.charts a D.identity j).idx := by
  unfold charts
  split <;> rfl

omit [Fintype T] [Fintype V] [Fintype W] [Fintype B] in
theorem start (j : T) : On D.coarse (H.charts a D.identity j).U.val := by
  unfold charts
  split
  · exact a.B.blocks
  change On D.coarse ((1 : (Matrix ι ι k)ˣ) * a.B.base).val
  rw [one_mul]
  exact a.B.blocks

omit [Fintype T] [Fintype V] [Fintype W] [Fintype B] in
theorem upper (j : T) : On D.triangle (H.charts a v j).U.val := by
  unfold charts
  split
  · exact a.B.upper
  exact multiply D.triangle_order v.upper a.B.upper


end Pairing
end BUFM.Flags

end
end


-- BUFM.DyadicDivision
section



/-! # The two block divisions attached to a dyadic pairing -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
open Flags
variable [Fintype T] {X : FullSpace L p b ι O}


open Flags.Three Pattern
variable {s : Equiv.Perm ι} {m : ℕ} {D : Three s m}
    {W B k V : Type u} [Field k] [Fintype V] [Fintype W] [Fintype B]
    {G : T → Chart ι k} {A : Matched ι k V W}

variable (H : Pairing X.deg V W B) (a : D.Arrangement k)
    (ho : ∀ i : X.t, X.idx i = (H.charts a D.identity i).idx)

def coarseDivision (X : FullSpace L p b ι O) (D : Three s m) :
    X.Division D.coarse Label.{u} where
  order := D.coarse_order
  mov := Finset.univ
  label _ := D.label
  inside _ _ _ h _ := congrArg (fun i : Label.{u} ↦ i.down.val) h

def triDivision (ho : ∀ i : X.t, X.idx i = (H.charts a D.identity i).idx) :
    X.Division D.triangle Label.{u} where
  order := D.triangle_order
  mov := Finset.univ
  label i := D.tags (H.positive i.val)
  inside k i j h hr := by
    cases e : H.positive k.val with
    | false =>
      rw [e] at h
      exact le_of_eq (congrArg (fun x : Label.{u} ↦ x.down.val) h)
    | true =>
      rw [ho] at hr
      simp only [Pairing.charts,e,if_true,Arrangement.pos,rankOf] at hr
      exact le_of_not_gt fun hlt ↦ Nat.not_le_of_gt (a.order j i hlt) hr

theorem tri_mass {e deg : ℕ} (hd : deg = ∑ i, X.deg i) (hu : (∑ w, H.q w) = 2*e) :
    deg*(3*m+2) + 2*e*(m^2+2*m) + 2*(deg*realLoss D.triangle s)
      ≤ 2 * (triDivision H a ho).mass :=
  mass_bound D (H.data a D.identity) _ (fun _ ↦ Finset.mem_univ _) (fun _ ↦ rfl) hd hu

omit [Fintype T] [Fintype V] [Fintype W] [Fintype B] in
theorem tri_labels (z : (triDivision H a ho).mov) (i j : ι) (h : D.coarse i j) :
    (triDivision H a ho).label z i = (triDivision H a ho).label z j :=
  D.tags_same _ _ _ h


end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.OrderedSides
section



/-! # Symmetries of the two intermediate patterns from a signed function -/

noncomputable section
namespace BUFM.Polar.Sides
open Pattern Primes.Marking Flags CompactSupport
universe u
variable {ι Z R Λ : Type u} [Group Z] [CommRing R] [CommRing Λ]
    {P Q : ι → ι → Prop} {d : Symmetry P Z} {s : ι → ℤ} {ν : Z →* Rˣ}
    {μ : Z →* Λˣ} (h : Sides d ν s)
include h

theorem blocks_preserved (x : Z) (i j : ι) :
    s i = s j ↔ s (d.π x i) = s (d.π x j) := by
  rw [h.action,h.action]
  rcases sign_cases d.δ x with he | he <;> simp [he]

def along (ho : Pattern.Order Q) (he : ∀ i j, Q i j ↔ s i = s j) : Symmetry Q Z where
  order := ho
  δ := d.δ
  π := d.π
  pos x _ i j := by rw [he,he]; exact h.blocks_preserved x i j
  neg x _ i j := by rw [he,he]; exact (h.blocks_preserved x i j).trans eq_comm

def above (ho : Pattern.Order Q) (he : ∀ i j, Q i j ↔ s j ≤ s i) : Symmetry Q Z where
  order := ho
  δ := d.δ
  π := d.π
  pos x hx i j := by rw [he,he,h.action,h.action,hx,one_mul,one_mul]
  neg x hx i j := by rw [he,he,h.action,h.action,hx,neg_one_mul,neg_one_mul,neg_le_neg_iff]

theorem along_fine (ho : Pattern.Order Q) (he : ∀ i j, Q i j ↔ s i = s j) :
    Refines d (h.along ho he) :=
  ⟨fun i j hP ↦ (he i j).mpr (h.constant i j hP),rfl,rfl⟩

theorem above_fine (ho : Pattern.Order Q) (he : ∀ i j, Q i j ↔ s j ≤ s i) :
    Refines d (h.above ho he) :=
  ⟨fun i j hP ↦ (he i j).mpr (le_of_eq (h.constant i j hP).symm),rfl,rfl⟩

theorem induced_sides {e : Symmetry Q Z} (hr : Refines d e)
    (hc : ∀ i j, Q i j → Q j i → s i = s j)
    (hm : ∀ i, s i = 0 → ∀ x, μ x = 1) : BlockSides e μ s :=
  ⟨hc,by rw [← hr.permutation,← hr.sign]; exact h.action,h.middle,hm⟩


end BUFM.Polar.Sides

end
end


-- BUFM.ThreeSides
section


/-! # The two proper symmetries for the three levels -/
noncomputable section
namespace BUFM.Flags.Three
open Matrix Pattern Polar Ordinary
universe u
variable {ι : Type u} [Fintype ι] {s : Equiv.Perm ι} {m : ℕ} (D : Three s m)

open Primes.Marking
variable {R Λ Z : Type u} [Group Z] [CommRing R] [CommRing Λ] {P : ι → ι → Prop}
    {d : Symmetry P Z} {ν : Z →* Rˣ} {μ : Z →* Λˣ}

def sign (i : ι) : ℤ := 1 - D.level i

theorem coarse_sign (i j : ι) : D.coarse i j ↔ D.sign i = D.sign j := by
  unfold coarse sign; omega

theorem triangle_sign (i j : ι) : D.triangle i j ↔ D.sign j ≤ D.sign i := by
  unfold triangle sign; omega

theorem signed (hc : ∀ i j, P i j → D.coarse i j)
    (ha : ∀ x i, D.sign (d.π x i) = d.δ x * D.sign i)
    (hν : ∀ x, ν x = 1) : Sides d ν D.sign := by
  refine ⟨fun i j h ↦ (D.coarse_sign i j).mp (hc i j h),ha,?_,fun _ _ ↦ hν⟩
  intro i j hi hj
  unfold sign at hi hj
  exact ((D.middle i).mp (by omega)).trans ((D.middle j).mp (by omega)).symm

variable (h : Sides d ν D.sign)

abbrev horizontal (h : Sides d ν D.sign) := h.along D.coarse_order D.coarse_sign
abbrev ascending (h : Sides d ν D.sign) := h.above D.triangle_order D.triangle_sign

theorem horizontal_fine : Refines d (D.horizontal h) :=
  h.along_fine _ _

theorem ascending_fine : Refines d (D.ascending h) :=
  h.above_fine _ _

theorem horizontal_sides (hm : ∀ x, μ x = 1) : BlockSides (D.horizontal h) μ D.sign :=
  h.induced_sides (D.horizontal_fine h) (fun i j he _ ↦ (D.coarse_sign i j).mp he)
    (fun _ _ ↦ hm)

theorem ascending_sides (hm : ∀ x, μ x = 1) : BlockSides (D.ascending h) μ D.sign :=
  h.induced_sides (D.ascending_fine h) (fun i j hij hji ↦ (D.coarse_sign i j).mp
    (le_antisymm hij hji)) (fun _ _ ↦ hm)


end BUFM.Flags.Three

end
end


-- BUFM.HeadColumn
section



/-! # A basis with a prescribed first column in one equivalence class -/
noncomputable section
namespace BUFM.Flags
open Matrix Pattern Polar Ordinary
universe u
variable {ι J k : Type u} [Fintype ι] [DecidableEq ι] [Field k]
    {C P : ι → ι → Prop} {l : ι → Bool}


namespace HeadColumn
variable (C : ι → ι → Prop) (k : Type u) [Field k] (a : ι)
open Classical in
def extra : Matrix ι ι k :=
  Matrix.of fun i j ↦ if j = a ∧ i ≠ a ∧ C i a then 1 else 0

theorem square : extra C k a * extra C k a = 0 := by
  ext i j
  rw [mul_apply,zero_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases h : b = a <;> simp [extra,h]

def basis : GL ι k where
  val := 1 + extra C k a
  inv := 1 - extra C k a
  val_inv := by rw [add_mul,mul_sub (extra _ _ _),one_mul,mul_one,square,sub_zero,sub_add_cancel]
  inv_val := by rw [sub_mul,one_mul,mul_add (extra _ _ _),mul_one,square,add_zero,add_sub_cancel_right]

theorem blocks (hc : Reflexive C) : On C (basis C k a).val := by
  intro i j hn
  have hij : i ≠ j := fun he ↦ hn (he ▸ hc i)
  change (1 + extra C k a) i j = 0
  rw [Matrix.add_apply,Matrix.one_apply_ne hij,zero_add]
  by_cases he : j = a
  · subst j; simp [extra,hn]
  simp [extra,he]

theorem first (i : ι) (hi : C a i) (hs : Symmetric C) : (basis C k a).val i a = 1 := by
  change (1 + extra C k a) i a = 1
  by_cases he : i = a
  · subst i; simp [extra]
  simp [extra,hs hi,he,Matrix.one_apply_ne he]

end HeadColumn

end BUFM.Flags

end
end


-- BUFM.PairedEstimates
section


/-! # End and middle flag estimates with fixed chart orders -/
noncomputable section
namespace BUFM.Flags
open Matrix Pattern Polar Ordinary
universe u
variable {ι : Type u} [Fintype ι] {s : Equiv.Perm ι} {m : ℕ} {D : Three s m}

open Three
variable {T V W B k : Type u} [Fintype T] [Fintype V] [Fintype W] [Fintype B]
    [DecidableEq ι] [Field k] {G : T → Chart ι k} {D₀ : T → ℕ}
    {deg e : ℕ}



namespace Pairing
variable {Z R : Type u} [Group Z] [CommRing R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {z : Z} {ν : Z →* Rˣ}
    {D : Three (d.π z) m} (H : Pairing D₀ V W B) (a : D.Arrangement k)
    (hz : z*z = 1) (hδ : d.δ z = -1)
    (hd : deg = ∑ i, D₀ i) (hu : (∑ w, H.q w) = 2*e)
    (hb : 8*(Fintype.card ι)^2*e ≤ deg)


def entire (d : Symmetry P Z) : Symmetry (fun _ _ : ι ↦ True) Z where
  order := ⟨fun _ ↦ trivial,fun _ _ ↦ trivial⟩
  δ := d.δ
  π := d.π
  pos _ _ _ _ := Iff.rfl
  neg _ _ _ _ := Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
theorem into_entire (d : Symmetry P Z) : Refines d (entire d) :=
  ⟨fun _ _ _ ↦ trivial,rfl,rfl⟩

include hz hδ hd hu hb

theorem all_bound :
    FlagInequality (entire d) z P (H.charts a (D.special k)) D₀
      deg (2*(deg*Fintype.card ι)) (4*m*e) :=
  Arrangement.full_sites (d := entire d) (D := D) (fun _ ↦ a) H.r (fun _ ↦ a.pos) H.q
    hz hδ hd hu hb (H.data a (D.special k))

theorem middle_bound (hs : Sides d ν D.sign) :
    FlagInequality (D.ascending hs) z P (H.charts a D.identity) D₀
      deg (deg*(3*m+2)+2*e*(m^2+2*m)) (4*m*e) :=
  Arrangement.triangular_sites (d := D.ascending hs) (D := D) (fun _ ↦ a) H.r
    (fun _ ↦ a.pos) H.q hz hδ hd hu hb (fun _ ↦ D.identity) (H.data a D.identity) rfl


end Pairing
end BUFM.Flags

end
end


-- BUFM.MovingHead
section


/-! # A moving residual flag for either order of the two halves -/
noncomputable section
namespace BUFM.Flags
open Matrix Pattern Polar Ordinary
universe u
variable {ι J k : Type u} [Fintype ι] [DecidableEq ι] [Field k]
    {C P : ι → ι → Prop} {l : ι → Bool}


structure HalfOrder (l : ι → Bool) (b : Bool) where
  idx : Index ι
  first : ι
  starts : l first = b
  rank_zero : (idx first).val = 0
  ordered : ∀ i j, l i ≠ b → l j = b → idx j < idx i

namespace HalfOrder
variable {b : Bool} (H : HalfOrder l b)

omit [DecidableEq ι] in
theorem choose (l : ι → Bool) (hb : ∃ i, l i = b) : Nonempty (HalfOrder l b) := by
  obtain ⟨i,hi⟩ := hb
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨u,hu⟩ := Flags.ordered (fun j ↦ if l j = b then 0 else 1)
  have h (i j) (hi : l i ≠ b) (hj : l j = b) : u j < u i :=
    hu _ _ (by simp [hi,hj])
  obtain ⟨a,ha⟩ := u.surjective ⟨0,hpos⟩
  refine ⟨⟨u,a,?_,congrArg Fin.val ha,h⟩⟩
  by_contra hn
  have hh := h a i hn hi
  rw [ha] at hh
  exact Nat.not_lt_zero _ hh

def moving (C : ι → ι → Prop) (k : Type u) [Field k] : Chart ι k :=
  ⟨HeadColumn.basis C k H.first,H.idx⟩

theorem concat (hc : Reflexive C) (hl : ∀ i j, C i j → l i = l j) :
    Concatenated l b (H.moving C k) :=
  ⟨fun i j hn ↦ HeadColumn.blocks C k H.first hc i j (fun h ↦ hn (hl i j h)),H.ordered⟩

theorem head (hs : Symmetric C) (hp : Reflexive P) :
    MovingHead l C P b (H.moving C k) := by
  refine ⟨H.first,H.first,H.rank_zero,H.starts,fun i hi ↦ ⟨i,?_,hp _⟩⟩
  exact (HeadColumn.first C k H.first i hi hs).symm ▸ one_ne_zero

end HalfOrder

end BUFM.Flags

end
end
