import CoreBatch10273
import CoreBatch00288
import BUFM.PolarSum
import CoreBatch00741
import CoreBatch00270
import CoreBatch10276
import CoreBatch00295
import CoreBatch00351
import Mathlib.LinearAlgebra.Determinant


-- Positive.FilteredCrystalComparison
section




/-! # Weakly admissible subobjects for good reduction -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Periods.Weil
variable [Fintype S] [DecidableEq ι] {T : G →* GL ι E}
    {B : S → Filtration E (Fintype.card ι)}

/-- The general filtered comparison with zero monodromy and trivial
inertia type, for a character twist of the given representation. -/
structure FilteredCrystal (B : S → Filtration E (Fintype.card ι))
    (ν : Slope E q) (a : ℕ → E) (T : G →* GL ι E) where
  twists : G →* Eˣ
  comparison : UnderlyingComparison B ν (Periods.diag _ a) 0 (fun _ (_ : PUnit.{u+1}) ↦ 1)
  exactness : ExactPeriods comparison
    (Isobaric.tensor ((Units.coeHom E).comp twists) ((Units.coeHom _).comp T))
    (fun _ _ _ ↦ True)

theorem FilteredCrystal.subobjects (h : FilteredCrystal B ν a T)
    (ha : ∀ i : Fin (Fintype.card ι), a i.val ≠ 0) :
    Nonempty (CrystallineComparison B ν a T) := by
  let Y := h.comparison
  let U := h.exactness
  refine ⟨{ weak := fun A ↦ inequality ha Y.necessary (A:=A) (fun _ _ _ _ ↦ rfl)
            sub := fun A he ↦ U.image _ _ (Y.balanced_sub ha he)
            rank := ?_, mono := ?_, u := h.twists, stable := ?_ }⟩
  · intro A hA
    rw [U.rank,dimension]
  · intro A hA C hC hAC
    exact U.mono _ _ _ _ _ _ (Y.mono _ _ _ _ (coordinate_le _ hAC))
  intro A hA g x hx
  rw [← Matrix.smul_mulVec_assoc]
  exact U.stable _ _ (Y.balanced_sub ha hA) g x hx

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.RankOneFermatPeriods
section



/-! # Slope of each rank-one period at the Fermat origin -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

variable [Fintype S] [Nonempty S] {χ : S → (ZMod m)ˣ}

/-- Total Hodge and Newton numbers on an individual line, measured
with the valuation normalized by ν(q) = 1. The equality is weak
admissibility of that rank-one crystalline summand. -/
structure LineComparison (S : Type u) [Fintype S] (ν : Slope E q)
    (z : E) (b : S → ℤ) where
  Y : Periods.Weil.Underlying.{u}
  weak : Y.WeaklyAdmissible ⊤
  hodge : Y.tH ⊤ = ∑ s, (b s : ℚ)
  newton : Y.tN ⊤ = Fintype.card S * ν.val z

theorem LineComparison.value {b : S → ℤ} {z : E}
    (W : LineComparison S ν z b) (x : S) (h : ∀ i, b i = b x) :
    ν.val z = b x := by
  have ht := W.weak.2.1.symm
  rw [W.hodge,W.newton] at ht
  rw [Finset.sum_congr rfl (fun i _ ↦ congrArg (Int.cast (R:=ℚ)) (h i)),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero) ht

/-- The b-th Fermat line is read in the base embedding from the
positive pullback character. -/
def katzWeight (w : (ZMod m)ˣ) (s : ι → ZMod m) (i : ι) : ℤ :=
  (m:ℤ)-2-hodgeAt w⁻¹ s i

theorem katz_labels (w : (ZMod D.m)ˣ) (e : ι ≃ Dwork.Index D.r) (i : ι) :
    katzWeight w (labels D e) i = hodgeAt (filtrationIndex w) (labels D e) i :=
  first_hodge w (sum_labels e) ((Dwork.exponent_inj D.odd D.size).comp e.injective)
    (fun j ↦ Dwork.exponent_ne D.odd D.size (e j)) D.odd i

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.OriginDegreeSums
section


/-! # Hodge and Newton degrees in a simultaneous eigenbasis -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Jacquet Periods.Weil Finset
namespace AtCoefficient.Origin
variable {E S I : Type u} [Field E] [Fintype S] [Fintype I] [DecidableEq I]
    {q : ℕ} {ν : Slope E q} {z : I → E} {b : S → I → ℤ}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 3200000

omit [Fintype I] [DecidableEq I] in
theorem by_degree (u : Finset I) (d : I → ℤ) :
    (∑ j ∈ u.image d, (j : ℚ) * (u.filter fun t ↦ d t = j).card) = ∑ t ∈ u, (d t : ℚ) := by
  calc
    _ = ∑ j ∈ u.image d, ∑ t ∈ u, if d t = j then (j : ℚ) else 0 := by
      refine sum_congr rfl (fun j _ ↦ ?_)
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun t ht ↦ ?_)
      rw [sum_ite_eq,if_pos (mem_image_of_mem d ht)]

omit [Fintype I] in
theorem by_determinant (ν : Slope E q) (hz : ∀ t, z t ≠ 0) (u : Finset I) :
    ν.val (diagonal (fun i : u ↦ z i.val)).det = ∑ i ∈ u, ν.val (z i) := by
  rw [det_diagonal,univ_eq_attach,prod_attach]
  induction u using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,ν.trivial]
  | @insert i u hi ih =>
    rw [prod_insert hi,sum_insert hi,ν.product _ _ (hz i) (prod_ne_zero_iff.mpr (fun j _ ↦ hz j)),ih]

end AtCoefficient.Origin
end BUFM.PositiveBG

end
end


-- Positive.FermatPeriodObject
section



/-! # Weak admissibility of one Fermat period object before separating the lines -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Jacquet Periods.Weil Finset
namespace AtCoefficient.Origin
variable {E S I : Type u} [Field E] [Fintype S] [Fintype I] [DecidableEq I]
    {q : ℕ} {ν : Slope E q} {z : I → E} {b : S → I → ℤ}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 3200000

/-- The full Fermat comparison over a local field containing all characters.
The graded pieces and linear Frobenius use the same character coordinates.
Only the entire object is required to be weakly admissible. -/
structure Object (ν : Slope E q) (z : I → E) (b : S → I → ℤ) where
  Y : Underlying.{u}
  weak : Y.WeaklyAdmissible ⊤
  block : Finset I → Submodule Y.K Y.D
  full : block univ = ⊤
  stable : ∀ u, Y.Stable (block u)
  hodge : ∀ u, Y.tH (block u) =
    ∑ x, ∑ j ∈ u.image (b x), (j : ℚ) * (u.filter fun t ↦ b x t = j).card
  newton : ∀ u, Y.tN (block u) =
    Fintype.card S * ν.val (diagonal (fun i : u ↦ z i.val)).det

namespace Object
variable (D : Object ν z b)

theorem total_hodge (u : Finset I) :
    D.Y.tH (D.block u) = ∑ t ∈ u, ∑ x, (b x t : ℚ) := by
  rw [D.hodge,sum_comm (s := u)]
  exact sum_congr rfl (fun x _ ↦ by_degree u (b x))

theorem total_newton (hz : ∀ t, z t ≠ 0) (u : Finset I) :
    D.Y.tN (D.block u) = ∑ t ∈ u, Fintype.card S * ν.val (z t) := by
  rw [D.newton,by_determinant ν hz,Finset.mul_sum]

include D in
theorem balance (hz : ∀ t, z t ≠ 0) (i : I) :
    (∑ x, (b x i : ℚ)) = Fintype.card S * ν.val (z i) := by
  have le (t : I) (_ : t ∈ univ) : (∑ x, (b x t : ℚ)) ≤ Fintype.card S * ν.val (z t) := by
    have h := D.weak.2.2 _ le_top (D.stable {t})
    rw [D.total_hodge,D.total_newton hz,sum_singleton,sum_singleton] at h
    exact h
  have ht := D.weak.2.1
  rw [← D.full,D.total_hodge,D.total_newton hz] at ht
  exact (sum_eq_sum_iff_of_le le).mp ht i (mem_univ _)

end Object

end AtCoefficient.Origin
end BUFM.PositiveBG

end
end


-- Positive.FermatCharacterSubspaces
section


/-! # Rational coordinate subspaces for sets of Fermat characters -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin
open Jacquet Periods.Weil Finset Matrix Module
open scoped Classical
universe u
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3800000

variable {K E S I : Type u} [Field K] [Field E] [Fintype S] [Fintype I] [DecidableEq I]
    {q : ℕ} {ν : Slope E q} {z : I → E} {b : S → I → ℤ}

def axes (K : Type u) [Field K] (A : Finset I) : Submodule K (I → K) where
  carrier := {x | ∀ i, i ∉ A → x i = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hx hy i hi ↦ by rw [Pi.add_apply,hx i hi,hy i hi,zero_add]
  smul_mem' := fun c _ hx i hi ↦ by rw [Pi.smul_apply,hx i hi,smul_zero]

omit [DecidableEq I] in
theorem all_axes : axes K (univ : Finset I) = ⊤ := by
  apply top_unique
  exact fun _ _ i hi ↦ (hi (mem_univ i)).elim

def readAxes (K : Type u) [Field K] (A : Finset I) :
    axes K A ≃ₗ[K] (A → K) where
  toFun x i := x.val i.val
  invFun y := ⟨fun i ↦ if h : i ∈ A then y ⟨i,h⟩ else 0,fun i hi ↦ dif_neg hi⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ A
    · exact dif_pos h
    exact (dif_neg h).trans (x.prop _ h).symm
  right_inv y := by
    funext i
    exact dif_pos i.prop
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] [DecidableEq I] in
theorem axes_rank (A : Finset I) : finrank K (axes K A) = A.card := by
  rw [(readAxes K A).finrank_eq,finrank_pi,Fintype.card_coe]

end BUFM.PositiveBG.AtCoefficient.Origin

end
end


-- Positive.CommonFermatReduction
section


/-! # One isocrystal at the origin and every integral lift of the Fermat fibre -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

variable [DecidableEq ι] {T : G →* GL ι E}

/-- The special fibre gives the Frobenius scalars on its individual
Fermat lines. The smooth lift uses this same isocrystal with its own
filtration. No condition on an invariant subspace of T is imposed. -/
structure FermatReduction (p : ℕ) [Fact p.Prime] (e : ι ≃ Dwork.Index D.r)
    (T : G →* GL ι E) where
  L : Type u
  [field : Field L]
  S : Type u
  [fin : Fintype S]
  base : S
  κ : ℤ_[p] →+* L
  inj : Function.Injective κ
  f : S → L →+* E
  over : ∀ s t, (f s).comp κ = (f t).comp κ
  ζ : L
  ξ : E
  hz : IsPrimitiveRoot ζ D.m
  hx : IsPrimitiveRoot ξ D.m
  χ : S → (ZMod D.m)ˣ
  indices : ∀ s, f s ζ = ξ ^ (χ s).val.val
  q : ℕ
  ν : Slope E q
  α : ι → E
  nonzero : ∀ i, α i ≠ 0
  lines : ∀ i, LineComparison S ν (α i) (fun x ↦ katzWeight (χ x) (labels D e) i)
  crystal : ∀ (d : ι ≃ Fin (Fintype.card ι)), (∀ x i,
      katzWeight (χ x) (labels D e) i + shift (filtrationIndex (χ base)) (labels D e) =
        (d i).val) →
    ∃ B : S → Filtration E (Fintype.card ι),
      Nonempty (FilteredCrystal B ν (byIndex d
        (normalization q (filtrationIndex (χ base)) (labels D e) α)) T)

attribute [instance] FermatReduction.field FermatReduction.fin

namespace FermatReduction
variable (h : FermatReduction p e T)

omit [NeZero m] in
theorem split (hd : D.m ∣ p-1) (x y : h.S) : h.χ x = h.χ y := by
  apply Units.ext
  apply ZMod.val_injective
  exact h.hx.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    ((h.indices x).symm.trans
      ((split_images hd h.inj h.hz (h.over x y)).trans (h.indices y)))

theorem slopes (hd : D.m ∣ p-1) (i : ι) :
    h.ν.val (h.α i) = hodgeAt (filtrationIndex (h.χ h.base)) (labels D e) i := by
  letI : Nonempty h.S := ⟨h.base⟩
  rw [← katz_labels]
  exact (h.lines i).value h.base (fun x ↦ by rw [h.split hd x h.base])

end FermatReduction

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.CrystalOfTheLift
section


/-! # Filtered comparison on a lift of the Fermat point -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

variable [DecidableEq ι] {T : G →* GL ι E}

namespace FermatReduction
variable (h : FermatReduction p e T)

theorem specializes (hd : D.m ∣ p-1) (d : ι ≃ Fin (Fintype.card ι))
    (hu : ∀ s, InOrder (filtrationIndex (h.χ s)) (labels D e) d) :
    ∃ B : h.S → Filtration E (Fintype.card ι),
      Nonempty (CrystallineComparison B h.ν (byIndex d
        (normalization h.q (filtrationIndex (h.χ h.base)) (labels D e) h.α)) T) := by
  obtain ⟨B,⟨C⟩⟩ := h.crystal d (fun x i ↦ by
    rw [katz_labels,h.split hd x h.base]
    exact hu _ i)
  exact ⟨B,C.subobjects (fun i ↦
    (ordered_slopes (hu h.base) h.nonzero (h.slopes hd) i.val i.isLt).1)⟩

end FermatReduction

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.CrystalFromLines
section



/-! # The crystalline criterion at a prime split in the cyclotomic field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

variable [DecidableEq ι] {T : G →* GL ι E}

theorem FermatReduction.crystalline (h : FermatReduction p e T) (hd : D.m ∣ p-1) :
    Nonempty (FermatCrystal p e T) := by
  exact ⟨{ L := h.L, S := h.S, base := h.base, κ := h.κ, inj := h.inj,
           f := h.f, over := h.over, ζ := h.ζ, ξ := h.ξ, hz := h.hz, hx := h.hx,
           χ := fun s ↦ filtrationIndex (h.χ s),
           indices := fun s ↦ by rw [filtrationIndex_twice,h.indices],
           q := h.q, ν := h.ν, α := h.α, nonzero := h.nonzero,
           lines := h.slopes hd, crystal := h.specializes hd }⟩

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.KatzGrading
section



/-! # The first Hodge number in the filtration convention -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open SinglePlace
variable {K : Type u} [Field K] [NumberField K] [LinearOrder ι]
    [CharZero E] {ζ : K} {ξ : E}
    {T : GK K →* GL ι E} {κ : ℤ_[p] →+* E}

/-- The Hodge numbers from the pullback characters, with the index
w recording the image of the root on the base field. -/
def KatzGrading (κ : ℤ_[p] →+* E) (T : GK K →* GL ι E)
    (e : ι ≃ Dwork.Index D.r) (ζ : K) (ξ : E) : Prop :=
  ∀ w : (K →ₐ[ℚ] E) → (ZMod D.m)ˣ, (∀ φ, φ ζ = ξ ^ (w φ).val.val) →
    Hodge.graded κ (RingHom.id E) T (fun φ i ↦ katzWeight (w φ) (labels D e) i)

theorem KatzGrading.converted (h : KatzGrading κ T e ζ ξ)
    (z : (K →ₐ[ℚ] E) → (ZMod D.m)ˣ)
    (hz : ∀ φ, φ ζ = ξ ^ (filtrationIndex (z φ)).val.val) :
    Hodge.graded κ (RingHom.id E) T (fermatWeights e z) := by
  have he : (fun φ i ↦ katzWeight (filtrationIndex (z φ)) (labels D e) i) =
      fermatWeights e z := by
    funext φ i
    rw [katz_labels,filtrationIndex_twice]
    rfl
  rw [← he]
  exact h (fun φ ↦ filtrationIndex (z φ)) hz

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.LiftAtEveryPrime
section



/-! # Filtered comparison on every decomposition group above the auxiliary prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open SinglePlace OrderedFlag Avoidance Completions AuxiliaryPrime
variable {K : Type u} [Field K] [NumberField K] [LinearOrder ι]
    {T : GK K →* GL ι E}

def FermatReductions (p : ℕ) [Fact p.Prime] (e : ι ≃ Dwork.Index D.r)
    (T : GK K →* GL ι E) : Prop :=
  ∀ v : atPrime K p, ∀ w, Above w v.val →
    Nonempty (FermatReduction p e (T.comp (decomp w).subtype))

omit [NumberField K] in
theorem FermatReductions.crystals (h : FermatReductions p e T) (hd : D.m ∣ p-1) :
    Crystals p e T := by
  intro v w hw
  obtain ⟨C⟩ := h v w hw
  exact C.crystalline hd

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.FermatFirstDegree
section



/-! # Pullback exponents determine the first degree of the Fermat line -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
namespace Diagonal
variable {O E V ι : Type u} [CommRing O] [IsDomain O] [Field E] [Fintype V]
    [DecidableEq V] [Fintype ι] {m : ℕ} [NeZero m] {s : ι → ZMod m}
    {ξ : Oˣ} {f : O →+* E}
set_option maxHeartbeats 2400000

open Hecke PositiveBG.AtCoefficient
variable {ω η : E} {u₀ : (ZMod m)ˣ}

/-- The index in Katz's formula is measured with respect to the
root in the base embedding. -/
def first_degree (ω η : E) (t : Characters (Slots s) m) (b : ℤ) : Prop :=
  ∃ d : Slots s → ZMod m, (∀ j, ω ^ (d j).val = η ^ (t.val j).val) ∧
    b = (m:ℤ) - 2 - ((∑ j, ((d j).val:ℤ)) / m - 1)

theorem first_degree_eq (hs : Admissible s) (i : ι)
    (hw : IsPrimitiveRoot ω m) (hl : IsPrimitiveRoot η m)
    (he : ω = η ^ u₀.val.val) {b : ℤ} (h : first_degree ω η (hs.row i) b) :
    b = katzWeight u₀ s i := by
  obtain ⟨d,hd,rfl⟩ := h
  have ht : d = fun j ↦ (u₀⁻¹).val * (hs.row i).val j := by
    funext j
    apply ZMod.val_injective
    exact hw.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      ((hd j).trans (pullback_exponent hl he _).symm)
  rw [ht]
  rfl

end Diagonal
end BUFM.Dwork.DualPair.Integral

end
end


-- Positive.HodgeVariation
section



/-! # Transport of the Fermat labels through the equivariant Hodge bundles -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
namespace Diagonal
variable {O E V ι : Type u} [CommRing O] [IsDomain O] [Field E] [Fintype V]
    [DecidableEq V] [Fintype ι] {m : ℕ} [NeZero m] {s : ι → ZMod m}
    {ξ : Oˣ} {f : O →+* E}
set_option maxHeartbeats 2400000

open Bundle Hecke PositiveBG.AtCoefficient

/-- Full direct sum of Hodge bundles with the product-one action,
and equivariant decompositions of its two fibres. The integral base
can be the affine line with the singular parameters removed. -/
structure Variation (s : ι → ZMod m) (f : O →+* E) (ω η : E) where
  A : Type u
  [ring : CommRing A]
  [domain : IsDomain A]
  i : O →+* A
  zero : A →+* E
  point : A →+* E
  over_zero : zero.comp i = f
  over_point : point.comp i = f
  V : Type u
  [finite : Fintype V]
  [eq : DecidableEq V]
  B : HodgeAction (symmetry s O) V A
  origin : Characters (Slots s) m → ℤ
  degree : ∀ t, first_degree ω η t (origin t)
  fermat : Split B zero f (fun t : Characters (Slots s) m ↦ coordinate s O t.val) origin
  I : Type u
  [fin : Fintype I]
  [dec : DecidableEq I]
  b : I → (symmetry s O →* Oˣ)
  w : I → ℤ
  fibre : Split B point f b w

attribute [instance] Variation.ring Variation.domain Variation.finite Variation.eq
  Variation.fin Variation.dec

variable {ω η : E} {u₀ : (ZMod m)ˣ} {c : O}

theorem Variation.select_rows [CharZero E] [Nonempty ι] [DecidableEq ι]
    (B : Variation s f ω η) (hs : Admissible s)
    (hf : Function.Injective f) (hx : IsPrimitiveRoot ξ m)
    (hc : c * (Fintype.card (symmetry s O) : O) = 1)
    (hw : IsPrimitiveRoot ω m) (hl : IsPrimitiveRoot η m) (he : ω = η ^ u₀.val.val) :
    ∃ j : ι → B.I, Function.Injective j ∧ (∀ t, B.b (j t) = select s O) ∧
      (∀ t, B.w (j t) = katzWeight u₀ s t) := by
  obtain ⟨a,ha⟩ := match_degrees B.fermat B.fibre B.over_zero B.over_point hc
  refine ⟨a ∘ hs.row,a.injective.comp hs.row_injective,fun t ↦ ?_,fun t ↦ ?_⟩
  · exact (ha (hs.row t)).1.trans ((extends_iff hs hf hx _).mpr ⟨t,rfl⟩)
  · exact (ha (hs.row t)).2.trans (first_degree_eq hs t hw hl he (B.degree _))

end Diagonal
end BUFM.Dwork.DualPair.Integral

end
end


-- Positive.FermatFiltrationCount
section


/-! # The filtration rank in the moving character in terms of the Fermat rows -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
namespace Diagonal
variable {O E V ι : Type u} [CommRing O] [IsDomain O] [Field E] [Fintype V]
    [DecidableEq V] [Fintype ι] {m : ℕ} [NeZero m] {s : ι → ZMod m}
    {ξ : Oˣ} {f : O →+* E}
set_option maxHeartbeats 2400000

open Bundle Hecke PositiveBG.AtCoefficient
variable {ω η : E} {u₀ : (ZMod m)ˣ} {c : O}
set_option maxHeartbeats 3800000

def Variation.dimensionAt (X : Variation s f ω η) (r : ℤ) :=
  (univ.filter fun t ↦ X.b t = select s O ∧ r ≤ X.w t).card

theorem Variation.origin_count [CharZero E] [Nonempty ι] [DecidableEq ι]
    (X : Variation s f ω η) (hs : Admissible s)
    (hf : Function.Injective f) (hx : IsPrimitiveRoot ξ m)
    (hc : c * (Fintype.card (symmetry s O) : O) = 1) (r : ℤ) :
    X.dimensionAt r = (univ.filter fun i ↦ r ≤ X.origin (hs.row i)).card := by
  obtain ⟨a,ha⟩ := match_degrees X.fermat X.fibre X.over_zero X.over_point hc
  symm
  refine card_bij (fun i _ ↦ a (hs.row i)) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(ha _).1.trans ((extends_iff hs hf hx _).mpr ⟨i,rfl⟩),
      (ha _).2.symm ▸ (mem_filter.mp hi).2⟩
  · intro i _ j _ he
    exact hs.row_injective (a.injective he)
  intro t ht
  obtain ⟨y,rfl⟩ := a.surjective t
  obtain ⟨_,hb,hw⟩ := mem_filter.mp ht
  obtain ⟨i,rfl⟩ := (extends_iff hs hf hx _).mp ((ha y).1.symm.trans hb)
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hw.trans_eq (ha _).2⟩,rfl⟩

end Diagonal
end BUFM.Dwork.DualPair.Integral

end
end


-- Positive.FermatHodgeSlices
section


/-! # Induced filtrations on rational subspaces of the Fermat fibre -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin
open Jacquet Periods.Weil Finset Matrix Module
open scoped Classical
universe u
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3800000

variable {K E S I : Type u} [Field K] [Field E] [Fintype S] [Fintype I] [DecidableEq I]
    {q : ℕ} {ν : Slope E q} {z : I → E} {b : S → I → ℤ}

def level (K : Type u) [Field K] (d : I → ℤ) (j : ℤ) :=
  axes K (univ.filter fun t ↦ j ≤ d t)

def depth (d : I → ℤ) (U : Submodule K (I → K)) (j : ℤ) :=
  finrank K (U ⊓ level K d j : Submodule K (I → K))

def multiplicity (d : I → ℤ) (U : Submodule K (I → K)) (j : ℤ) :=
  depth d U j - depth d U (j + 1)

omit [DecidableEq I]
theorem cut (A : Finset I) (d : I → ℤ) (j : ℤ) :
    axes K A ⊓ level K d j = axes K (A.filter fun t ↦ j ≤ d t) := by
  ext x
  constructor
  · rintro ⟨hx,h⟩ i hi
    by_cases ha : i ∈ A
    · exact h _ fun hl ↦ hi (mem_filter.mpr ⟨ha,(mem_filter.mp hl).2⟩)
    exact hx _ ha
  intro h
  refine ⟨fun i hi ↦ h _ (fun ht ↦ hi (mem_filter.mp ht).1),?_⟩
  exact fun i hi ↦ h _ (fun ht ↦ hi (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩))

theorem multiplicity_axes (A : Finset I) (d : I → ℤ) (j : ℤ) :
    multiplicity d (axes K A) j = (A.filter fun t ↦ d t = j).card := by
  have he := filter_card_add_filter_neg_card_eq_card
    (s := A.filter fun i ↦ j ≤ d i) (fun i ↦ d i = j)
  have he₁ : (A.filter fun i ↦ j ≤ d i).filter (fun i ↦ d i = j) =
      A.filter (fun i ↦ d i = j) := by
    rw [filter_filter]
    apply filter_congr
    intro i _
    omega
  have he₂ : (A.filter fun i ↦ j ≤ d i).filter (fun i ↦ ¬d i = j) =
      A.filter (fun i ↦ j + 1 ≤ d i) := by
    rw [filter_filter]
    apply filter_congr
    intro i _
    omega
  rw [he₁,he₂] at he
  rw [multiplicity,depth,depth,cut,cut,axes_rank,axes_rank,← he,Nat.add_sub_cancel]

end BUFM.PositiveBG.AtCoefficient.Origin

end
end


-- Positive.FermatRationalDeterminant
section



/-! # The determinant of a linear Frobenius power on character subspaces -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin
open Jacquet Periods.Weil Finset Matrix Module
open scoped Classical
universe u
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3800000

variable {K E S I : Type u} [Field K] [Field E] [Fintype S] [Fintype I] [DecidableEq I]
    {q : ℕ} {ν : Slope E q} {z : I → E} {b : S → I → ℤ}

omit [Fintype I]
theorem determinant_on_axes (A : Finset I) (t : Module.End K (I → K))
    (h : ∀ x ∈ axes K A, t x ∈ axes K A)
    (c : I → K) (hc : ∀ x i, t x i = c i * x i) :
    LinearMap.det (t.restrict h) = (diagonal (fun i : A ↦ c i.val)).det := by
  let e := readAxes K A
  have he : e.toLinearMap ∘ₗ (t.restrict h) ∘ₗ e.symm.toLinearMap =
      Matrix.toLin' (diagonal (fun i : A ↦ c i.val)) := by
    apply LinearMap.ext
    intro y
    ext i
    rw [Matrix.toLin'_apply,mulVec_diagonal]
    change t (e.symm y).val i.val = _
    rw [hc]
    exact congrArg (fun z ↦ c i.val * z) (congrFun (e.apply_symm_apply y) i)
  rw [← LinearMap.det_conj _ e,he,LinearMap.det_toLin']

theorem mapped_determinant (A : Finset I) (t : Module.End K (I → K))
    (h : ∀ x ∈ axes K A, t x ∈ axes K A)
    (c : I → K) (hc : ∀ x i, t x i = c i * x i)
    (f : K →+* E) (hz : ∀ i, f (c i) = z i) :
    f (LinearMap.det (t.restrict h)) = (diagonal (fun i : A ↦ z i.val)).det := by
  rw [determinant_on_axes A t h c hc,det_diagonal,det_diagonal,map_prod]
  exact prod_congr rfl fun i _ ↦ hz i

end BUFM.PositiveBG.AtCoefficient.Origin

end
end


-- Positive.FermatRationalHodge
section


/-! # Computing the Hodge number from the induced filtration -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin
open Jacquet Periods.Weil Finset Matrix Module
open scoped Classical
universe u
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3800000

variable {K E S I : Type u} [Field K] [Field E] [Fintype S] [Fintype I] [DecidableEq I]
    {q : ℕ} {ν : Slope E q} {z : I → E} {b : S → I → ℤ}

def hodgeNumber (b : S → I → ℤ) (U : Submodule K (I → K)) : ℚ :=
  ∑ x, ∑ j ∈ univ.image (b x), (j : ℚ) * multiplicity (b x) U j

omit [DecidableEq I] in
theorem hodge_axes (A : Finset I) :
    hodgeNumber b (axes K A) =
      ∑ x, ∑ j ∈ A.image (b x), (j : ℚ) * (A.filter fun t ↦ b x t = j).card := by
  unfold hodgeNumber
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [multiplicity_axes]
  symm
  apply sum_subset (image_mono (b x) (subset_univ A))
  intro j _ hj
  have he : A.filter (fun t ↦ b x t = j) = ∅ := by
    ext i
    constructor
    · intro hi
      exact False.elim (hj (mem_image.mpr ⟨i,mem_filter.mp hi⟩))
    intro hi
    simp at hi
  rw [he,card_empty,Nat.cast_zero,mul_zero]

end BUFM.PositiveBG.AtCoefficient.Origin

end
end
