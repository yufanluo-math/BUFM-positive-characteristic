import CoreBatch10306
import CoreBatch10282
import BUFM.PeriodCoordinates
import CoreBatch00738
import CoreBatch00297
import CoreBatch10278
import Mathlib.RingTheory.Norm.Basic
import CoreBatch00744
import CoreBatch10294
import CoreBatch00330
import Mathlib.NumberTheory.RamificationInertia.Basic


-- Positive.OrdinaryExponentOrder
section


/-! # Converting the decreasing ordinary filtration to Hodge weight order -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

/-- The exponent on units in gr^(j+1) for BLGGT, pp. 528--529, in weight zero.
Artin reciprocity sends uniformizers to geometric Frobenius. -/
def unitPower {n : ℕ} (j : Fin n) : ℤ := (j.val : ℤ) + 1 - n

theorem unitPower_strict {n : ℕ} : StrictMono (@unitPower n) := by
  intro j k h
  unfold unitPower
  omega

theorem unitPower_rev {n : ℕ} (j : Fin n) : unitPower j.rev = -(j.val : ℤ) := by
  unfold unitPower
  rw [Fin.val_rev]
  omega

/-- In the order of the decreasing filtration the tail of the basis spans
the filtration step. Invariance means the entries above the diagonal vanish. -/
def OrdinaryExponents (i : ℤ_[p] →+* E) (T : GK K →* GL ι E) : Prop :=
  ∀ v : PointAt K p, ∃ (X : GL ι E) (a : ι ≃ Fin (Fintype.card ι)),
    (∀ g : decomp v.w, ∀ s t, a s < a t → (X.inv * (T g.val).val * X.val) s t = 0) ∧
    ∀ g : decomp v.w, InertiaAt v.w g.val → ∀ s,
      (X.inv * (T g.val).val * X.val) s s = i (((epsilon K p g.val) ^ unitPower (a s)).val)

omit [NumberField K] [CharZero E] [IsAlgClosed E] in
theorem ordinary_order : OrdinaryAtZero i T ↔ OrdinaryExponents i T := by
  constructor
  · intro h v
    obtain ⟨X,a,h₁,h₂⟩ := h v
    refine ⟨X,a.trans Fin.revPerm,fun g s t h ↦ h₁ g s t (Fin.rev_lt_rev.mp h),?_⟩
    intro g hg s
    change _ = i (((epsilon K p g.val) ^ unitPower (a s).rev).val)
    rw [h₂ g hg s,unitPower_rev,zpow_neg,zpow_natCast,inv_pow]
  · intro h v
    obtain ⟨X,a,h₁,h₂⟩ := h v
    refine ⟨X,a.trans Fin.revPerm,fun g s t h ↦ h₁ g s t (Fin.rev_lt_rev.mp h),?_⟩
    intro g hg s
    have he : unitPower (a s) = -((a s).rev.val : ℤ) := by
      simpa only [Fin.rev_rev] using unitPower_rev (a s).rev
    change _ = i (((epsilon K p g.val)⁻¹ ^ (a s).rev.val).val)
    rw [h₂ g hg s,he,zpow_neg,zpow_natCast,inv_pow]

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.DecreasingOrdinarySteps
section




/-! # The decreasing filtration in an ordered triangular basis -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
universe u
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 290000

variable {ι E G : Type u} [Fintype ι] [LinearOrder ι] [Field E] [Group G]
  (X : GL ι E) (a : ι ≃ Fin (Fintype.card ι)) {T : G →* GL ι E}

def tail (j : ℕ) : Finset ι := univ.filter fun t ↦ j ≤ (a t).val

def step (j : ℕ) :=
  (axes E (tail a j)).map (Matrix.toLin' X.val)

omit [LinearOrder ι] in
theorem size (j : ℕ) (hj : j ≤ Fintype.card ι) :
    (tail a j).card = Fintype.card ι - j := by
  have he : (univ.filter fun t ↦ ¬j ≤ (a t).val) =
      (indices (Fintype.card ι) j).map a.symm.toEmbedding := by
    ext i
    rw [mem_filter,mem_map]
    constructor
    · intro h
      exact ⟨a i,in_indices.mpr (lt_of_not_ge h.2),a.symm_apply_apply i⟩
    rintro ⟨t,ht,rfl⟩
    exact ⟨mem_univ _,by simpa using (not_le.mpr (in_indices.mp ht))⟩
  have h := filter_card_add_filter_neg_card_eq_card
    (s:=(univ : Finset ι)) (fun i ↦ j ≤ (a i).val)
  rw [he,card_map,length_indices hj,card_univ] at h
  exact Nat.eq_sub_of_add_eq h

theorem rank (j : ℕ) (hj : j ≤ Fintype.card ι) :
    finrank E (step X a j) = Fintype.card ι - j := by
  have hi : Function.Injective (Matrix.toLin' X.val) := by
    intro x y h
    have e := congrArg (fun z ↦ X.inv *ᵥ z) h
    simpa only [Matrix.toLin'_apply,mulVec_mulVec,X.inv_val,one_mulVec] using e
  rw [step,← (Submodule.equivMapOfInjective _ hi _).finrank_eq,axes_rank,size _ _ hj]

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.GradedOrdinaryLines
section


/-! # Every successive quotient has dimension one -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
universe u
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 290000

variable {ι E G : Type u} [Fintype ι] [LinearOrder ι] [Field E] [Group G]
  (X : GL ι E) (a : ι ≃ Fin (Fintype.card ι)) {T : G →* GL ι E}

theorem mem_step (j : ℕ) (x : ι → E) :
    x ∈ step X a j ↔ ∀ s, (a s).val < j → (X.inv *ᵥ x) s = 0 := by
  constructor
  · rintro ⟨y,hy,rfl⟩ s hs
    rw [toLin'_apply,mulVec_mulVec,X.inv_val,one_mulVec]
    exact hy _ fun ht ↦ not_le.mpr hs (mem_filter.mp ht).2
  intro h
  refine ⟨X.inv *ᵥ x,?_,?_⟩
  · intro i hi
    exact h i (lt_of_not_ge fun ht ↦ hi (mem_filter.mpr ⟨mem_univ _,ht⟩))
  rw [toLin'_apply,mulVec_mulVec,X.val_inv,one_mulVec]

theorem decreasing : Antitone (step X a) := by
  intro i j hij x hx
  exact (mem_step X a _ _).mpr fun s hs ↦ (mem_step X a _ _).mp hx s (lt_of_lt_of_le hs hij)

theorem one_dim (j : Fin (Fintype.card ι)) :
    finrank E (step X a j.val ⧸ (step X a (j.val+1)).submoduleOf (step X a j.val)) = 1 := by
  have hm := decreasing X a (Nat.le_succ j.val)
  have h := ((step X a (j.val+1)).submoduleOf (step X a j.val)).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe hm).finrank_eq,rank _ _ _ j.isLt,
    rank _ _ _ j.isLt.le] at h
  omega

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.OrdinaryDiagonalCharacters
section


/-! # Characters of the descending graded pieces -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
universe u
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 290000

variable {ι E G : Type u} [Fintype ι] [LinearOrder ι] [Field E] [Group G]
  (X : GL ι E) (a : ι ≃ Fin (Fintype.card ι)) {T : G →* GL ι E}

def basisMatrix (T : G →* GL ι E) : G →* Matrix ι ι E where
  toFun g := X.inv * (T g).val * X.val
  map_one' := by rw [map_one,Units.val_one,Matrix.mul_one,X.inv_val]
  map_mul' g h := by
    rw [map_mul,Units.val_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc X.val,X.val_inv,Matrix.one_mul]

def Lower (T : G →* GL ι E) :=
  ∀ g s t, a s < a t → basisMatrix X T g s t = 0

variable {X a} (h : Lower X a T)

def Lower.scalar (h : Lower X a T) (j : Fin (Fintype.card ι)) : G →* E where
  toFun g := basisMatrix X T g (a.symm j) (a.symm j)
  map_one' := by rw [map_one,one_apply_eq]
  map_mul' g t := by
    rw [map_mul,Matrix.mul_apply,Finset.sum_eq_single_of_mem _ (mem_univ (a.symm j))]
    intro i _ hi
    rcases lt_or_gt_of_ne (a.injective.ne hi) with hl|hr
    · rw [h _ _ _ hl,mul_zero]
    rw [h _ _ _ hr,zero_mul]

def Lower.character (h : Lower X a T) (j : Fin (Fintype.card ι)) : G →* Eˣ :=
  (h.scalar j).toHomUnits

theorem Lower.entry (j : Fin (Fintype.card ι)) (g : G) :
    (h.character j g).val = basisMatrix X T g (a.symm j) (a.symm j) := rfl

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.OrdinaryQuotientAction
section


/-! # The induced action on each one-dimensional quotient -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
universe u
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 290000

variable {ι E G : Type u} [Fintype ι] [LinearOrder ι] [Field E] [Group G]
  (X : GL ι E) (a : ι ≃ Fin (Fintype.card ι)) {T : G →* GL ι E}

variable {X a} (h : Lower X a T)
include h

theorem Lower.row (g : G) {x : ι → E} {j : ℕ} (hx : x ∈ step X a j)
    (s : ι) (hs : (a s).val ≤ j) :
    (X.inv *ᵥ ((T g).val *ᵥ x)) s = basisMatrix X T g s s * (X.inv *ᵥ x) s := by
  have hu : X.inv *ᵥ ((T g).val *ᵥ x) = basisMatrix X T g *ᵥ (X.inv *ᵥ x) := by
    change _ = (X.inv * (T g).val * X.val) *ᵥ (X.inv *ᵥ x)
    rw [mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,X.val_inv,Matrix.mul_one]
  rw [hu]
  apply Finset.sum_eq_single_of_mem _ (mem_univ s)
  intro t _ ht
  rcases lt_or_gt_of_ne (a.injective.ne ht) with hl|hr
  · rw [(mem_step X a j x).mp hx t (lt_of_lt_of_le hl hs),mul_zero]
  change basisMatrix X T g s t * _ = 0
  rw [h _ _ _ hr,zero_mul]

theorem Lower.preserves (j : ℕ) (g : G) (x : ι → E) (hx : x ∈ step X a j) :
    (T g).val *ᵥ x ∈ step X a j := by
  refine (mem_step X a _ _).mpr fun i hi ↦ ?_
  rw [h.row g hx i hi.le,(mem_step X a j x).mp hx _ hi,mul_zero]

theorem Lower.quotient (j : Fin (Fintype.card ι)) (g : G) (x : ι → E)
    (hx : x ∈ step X a j.val) :
    (T g).val *ᵥ x - (h.character j g).val • x ∈ step X a (j.val + 1) := by
  refine (mem_step X a _ _).mpr fun i hi ↦ ?_
  rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h.row g hx i (Nat.le_of_lt_succ hi)]
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with he|hl
  · have hv : a.symm j = i := a.symm_apply_eq.mpr (Fin.ext he).symm
    rw [h.entry,hv,sub_self]
  rw [(mem_step X a _ _).mp hx i hl,mul_zero,mul_zero,sub_self]

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.OrdinaryFilteredRepresentation
section


/-! # Ordinary Galois representations specified by a decreasing filtration -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
universe u
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 290000

variable {ι E G : Type u} [Fintype ι] [LinearOrder ι] [Field E] [Group G]
  (X : GL ι E) (a : ι ≃ Fin (Fintype.card ι)) {T : G →* GL ι E}

open Primes Induction Reduction
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime]
   {i : ℤ_[p] →+* E} {R : GK K →* GL ι E} {v : PointAt K p}

/-- In the geometric Artin convention, the cyclotomic character on
inertia is the norm of the corresponding local unit. Here Fil j
corresponds to the step with index j + 1 in BLGGT, Section 1.4. -/
structure Filtered (R : GK K →* GL ι E) (v : PointAt K p) where
  Fil : ℕ → Submodule E (ι → E)
  start : Fil 0 = ⊤
  stop : Fil (Fintype.card ι) = ⊥
  decreasing : Antitone Fil
  stable : ∀ j, ∀ g : decomp v.w, ∀ x ∈ Fil j, (R g.val).val *ᵥ x ∈ Fil j
  dim : ∀ j : Fin (Fintype.card ι),
    finrank E (Fil j.val ⧸ (Fil (j.val+1)).submoduleOf (Fil j.val)) = 1
  χ : Fin (Fintype.card ι) → decomp v.w →* Eˣ
  graded : ∀ j : Fin (Fintype.card ι), ∀ g : decomp v.w, ∀ x ∈ Fil j.val,
    (R g.val).val *ᵥ x - (χ j g).val • x ∈ Fil (j.val+1)
  exponent : Fin (Fintype.card ι) → ℤ
  ordered : StrictMono exponent
  weights : ∀ j, -(exponent j) = (j.rev.val : ℤ)

def AtZero (i : ℤ_[p] →+* E) (R : GK K →* GL ι E) : Prop :=
  ∀ v : PointAt K p, ∃ F : Filtered R v,
    ∀ j, ∀ g : decomp v.w, InertiaAt v.w g.val →
      (F.χ j g).val = i (((epsilon K p g.val) ^ F.exponent j).val)

theorem from_exponents (h : OrdinaryExponents i R) : AtZero i R := by
  intro v
  obtain ⟨X,a,hX,hi⟩ := h v
  have hl : Lower X a (R.comp (decomp v.w).subtype) := hX
  refine ⟨⟨step X a,?_,?_,decreasing X a,hl.preserves,one_dim X a,hl.character,
    hl.quotient,unitPower,unitPower_strict,?_⟩,?_⟩
  · apply Submodule.eq_top_of_finrank_eq
    rw [rank _ _ _ (Nat.zero_le _),Nat.sub_zero,Module.finrank_pi]
  · apply Submodule.finrank_eq_zero.mp
    rw [rank _ _ _ le_rfl,Nat.sub_self]
  · intro j
    simpa only [Fin.rev_rev,neg_neg] using congrArg Neg.neg (unitPower_rev j.rev)
  intro j g hg
  change (hl.character j g).val = i (((epsilon K p g.val) ^ unitPower j).val)
  rw [hl.entry]
  simpa only [a.apply_symm_apply] using hi g hg (a.symm j)

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.OrdinaryCompletionLabels
section






/-! # The coefficient-prime completion and its local algebraic embeddings -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
universe u
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 290000

open Primes Induction Reduction PlaceRing Crystalline
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (v : PointAt K p)

abbrev integral : Curves.Valuation.{u} p :=
  haveI := residue_char v.v v.char
  ⟨O v.v⟩

instance zero : CharZero (integral v).D := PlaceRing.char_zero v.v

def scalar : ℤ_[p] →+* (integral v).D :=
  haveI := residue_char v.v v.char
  (Coefficient.canonical p (O v.v)).exists.choose

abbrev localField := FractionRing (integral v).D

abbrev structureMap : Algebra ℚ_[p] (localField v) := (rationalScalar (scalar v)).toAlgebra

theorem finite : letI := structureMap v
    FiniteDimensional ℚ_[p] (localField v) := finite_extension (scalar v)

def unitImage : (O v.v)ˣ →* (localField v)ˣ :=
  Units.map (algebraMap (integral v).D (localField v)).toMonoidHom

def normOfUnit (x : (O v.v)ˣ) : ℚ_[p] :=
  letI := structureMap v
  Algebra.norm ℚ_[p] (unitImage v x).val

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.LocalProductOnOrdinaryUnits
section



/-! # Products over precisely the embeddings of the completed field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
universe u
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 290000

open Primes Induction Reduction PlaceRing Crystalline
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (v : PointAt K p)

variable {E : Type u} [Field E] [CharZero E] [IsAlgClosed E] (i : ℤ_[p] →+* E)

abbrev coeff : ℚ_[p] →+* E := IsFractionRing.lift (Coefficient.injective i)

def labels (x : (O v.v)ˣ) (b : ℤ) : E :=
  letI := structureMap v
  letI := (coeff i).toAlgebra
  haveI : FiniteDimensional ℚ_[p] (localField v) := finite v
  ∏ τ : localField v →ₐ[ℚ_[p]] E, τ (unitImage v x).val ^ b

theorem product_formula (x : (O v.v)ˣ) (b : ℤ) :
    labels v i x b = (coeff i (normOfUnit v x)) ^ b := by
  letI := structureMap v
  letI := (coeff i).toAlgebra
  haveI : FiniteDimensional ℚ_[p] (localField v) := finite v
  rw [labels,Finset.prod_zpow]
  exact congrArg (fun z : E ↦ z ^ b)
    (Algebra.norm_eq_prod_embeddings ℚ_[p] E (unitImage v x).val).symm

def reciprocity (A : ReciprocitySystem.{u}) := A.units K v.v v.w v.above

/-- The cyclotomic normalization of local class field theory on units. -/
def CyclotomicNorm.{a} (A : ReciprocitySystem.{a}) : Prop :=
  ∀ {K : Type a} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (v : PointAt K p)
    (g : inertia v.w), normOfUnit v ((reciprocity v A).δ g) =
      algebraMap ℤ_[p] ℚ_[p] (epsilon K p g.val).val

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.LiftOrdinaryLines
section


/-! # Lifting bases of the graded lines in an ordinary filtration -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 290000

open Primes Induction Reduction
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime]
    {v : PointAt K p}
    {ι E : Type u} [Fintype ι] [LinearOrder ι] [Field E]
    {i : ℤ_[p] →+* E} {R : GK K →* GL ι E} (F : Filtered R v)

namespace Filtered
omit [Fact p.Prime]

theorem lift_line (j : Fin (Fintype.card ι)) :
    ∃ x ∈ F.Fil j.val, x ∉ F.Fil (j.val+1) := by
  haveI := Module.nontrivial_of_finrank_eq_succ (F.dim j)
  let W := (F.Fil (j.val+1)).submoduleOf (F.Fil j.val)
  obtain ⟨y,hy⟩ := exists_ne (0 : F.Fil j.val ⧸ W)
  obtain ⟨x,rfl⟩ := W.mkQ_surjective y
  exact ⟨x.val,x.prop,fun h ↦ hy ((Submodule.Quotient.mk_eq_zero W).mpr h)⟩

variable {F} {a : ι ≃ Fin (Fintype.card ι)} {b : ι → ι → E}
  (hb : ∀ i, b i ∈ F.Fil (a i).val)
  (hn : ∀ i, b i ∉ F.Fil ((a i).val+1))

include hb hn

theorem coordinates_vanish {x : ι → E} {m : ℕ} (hx : (∑ i, x i • b i) ∈ F.Fil m) :
    ∀ i, (a i).val < m → x i = 0 := by
  suffices ∀ n : ℕ, ∀ i, (a i).val = n → n < m → x i = 0 from
    fun i hi ↦ this _ i rfl hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro i rfl hi
    have hm := F.decreasing (show (a i).val + 1 ≤ m from hi) hx
    rw [← add_sum_erase _ _ (mem_univ i)] at hm
    have h' : (∑ k ∈ univ.erase i, x k • b k) ∈ F.Fil ((a i).val+1) := by
      apply Submodule.sum_mem
      intro k hk
      rcases lt_or_gt_of_ne (a.injective.ne (mem_erase.mp hk).1) with h|h
      · rw [ih _ h k rfl (lt_trans h hi),zero_smul]
        exact Submodule.zero_mem _
      exact (F.Fil _).smul_mem _ (F.decreasing (show (a i).val + 1 ≤ (a k).val from h) (hb k))
    have hs : x i • b i ∈ F.Fil ((a i).val+1) := by
      simpa using (F.Fil _).sub_mem hm h'
    by_contra h
    apply hn i
    simpa only [inv_smul_smul₀ h] using (F.Fil _).smul_mem (x i)⁻¹ hs

theorem basis_unit :
    IsUnit (Matrix.of (fun i j ↦ b j i)) := by
  let X := Matrix.of (fun i j ↦ b j i)
  have he (x : ι → E) : X *ᵥ x = ∑ i, x i • b i := by
    ext i
    simp only [mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,X,of_apply]
    exact sum_congr rfl (fun j _ ↦ mul_comm _ _)
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  have ht : X *ᵥ (x-y) ∈ F.Fil (Fintype.card ι) := by
    rw [mulVec_sub,h,sub_self]
    exact Submodule.zero_mem _
  rw [he] at ht
  exact sub_eq_zero.mp (funext fun i ↦ coordinates_vanish hb hn ht i (a i).isLt)

end Filtered

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.OrdinaryOnAllUnits
section


/-! # Ordinary filtrations with the labelled formula on the entire unit group -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
universe u
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 290000

open Primes Induction Reduction PlaceRing Crystalline
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {v : PointAt K p}

variable {ι E : Type u} [Fintype ι] [LinearOrder ι] [Field E] [CharZero E] [IsAlgClosed E]
    {i : ℤ_[p] →+* E} {R : GK K →* GL ι E} {A : ReciprocitySystem.{u}}

def OnUnits (A : ReciprocitySystem.{u}) (i : ℤ_[p] →+* E)
    (R : GK K →* GL ι E) : Prop :=
  ∀ v : PointAt K p, ∃ F : Filtered R v, ∀ j,
    ∀ x : (O v.v)ˣ, ∀ g : inertia v.w, (reciprocity v A).δ g = x →
      (F.χ j (AtCoefficient.incl v.w g)).val = labels v i x (F.exponent j)

theorem from_inertia (h : CyclotomicNorm A) (hR : AtZero i R) :
    OnUnits A i R := by
  intro v
  obtain ⟨F,hF⟩ := hR v
  refine ⟨F,?_⟩
  rintro j _ g rfl
  rw [hF j (AtCoefficient.incl v.w g) g.prop,product_formula,h v]
  change (Units.map i.toMonoidHom (epsilon K p g.val ^ F.exponent j)).val = _
  rw [map_zpow,Units.val_zpow_eq_zpow_val,coeff,IsFractionRing.lift_algebraMap]
  rfl

theorem on_units (h : CyclotomicNorm A) (hR : OrdinaryExponents i R) :
    OnUnits A i R := from_inertia h (from_exponents hR)

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.OrdinaryBasisFromSteps
section


/-! # Triangular coordinates recovered from the action on the graded lines -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 290000

open Primes Induction Reduction
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime]
    {v : PointAt K p}
    {ι E : Type u} [Fintype ι] [LinearOrder ι] [Field E]
    {i : ℤ_[p] →+* E} {R : GK K →* GL ι E} (F : Filtered R v)

namespace Filtered
omit [Fact p.Prime]

theorem coordinates (a : ι ≃ Fin (Fintype.card ι)) :
    ∃ X : GL ι E, ∀ g : decomp v.w, ∀ s t, a s ≤ a t →
      (X.inv * (R g.val).val * X.val) s t =
        if s = t then (F.χ (a t) g).val else 0 := by
  choose b hb hn using fun t ↦ F.lift_line (a t)
  obtain ⟨X,hX⟩ := basis_unit hb hn
  have he (x : ι → E) : X.val *ᵥ x = ∑ i, x i • b i := by
    ext i
    simp only [mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hX,of_apply]
    exact sum_congr rfl (fun j _ ↦ mul_comm _ _)
  refine ⟨X,?_⟩
  intro g s t hst
  let M := X.inv * (R g.val).val * X.val
  let c := (F.χ (a t) g).val
  let x := M *ᵥ (Pi.single t 1) - c • Pi.single t 1
  have ht : X.val *ᵥ Pi.single t 1 = b t := by
    rw [mulVec_single_one,hX]; rfl
  have hx : X.val *ᵥ x ∈ F.Fil ((a t).val+1) := by
    dsimp only [x,M]
    rw [mulVec_sub,mulVec_smul,mulVec_mulVec,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,X.val_inv,Matrix.one_mul,← mulVec_mulVec,ht]
    exact F.graded (a t) g _ (hb t)
  rw [he] at hx
  have h := coordinates_vanish hb hn hx s (Nat.lt_succ_of_le hst)
  change (M *ᵥ Pi.single t 1) s - c * (Pi.single t 1 : ι → E) s = 0 at h
  rw [mulVec_single_one,Pi.single_apply,sub_eq_zero] at h
  change M s t = c * (if s = t then 1 else 0) at h
  rw [mul_ite,mul_one,mul_zero] at h
  exact h

theorem formula (j : Fin (Fintype.card ι)) : F.exponent j = unitPower j := by
  have h := F.weights j
  have t := unitPower_rev j.rev
  rw [Fin.rev_rev] at t
  rw [t,← h,neg_neg]

end Filtered

theorem exponents_of_graded (h : AtZero i R) : OrdinaryExponents i R := by
  intro v
  obtain ⟨Φ,hΦ⟩ := h v
  let a := Fintype.equivFin ι
  obtain ⟨X,hX⟩ := Φ.coordinates a
  refine ⟨X,a,fun g s t hst ↦ ?_,fun g hg s ↦ ?_⟩
  · rw [hX g s t hst.le,if_neg (fun he ↦ hst.ne (congrArg a he))]
  rw [hX g s s le_rfl,if_pos rfl,hΦ _ g hg,Φ.formula]


end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.OpenAndFullOrdinary
section




/-! # Ordinary weight zero on an open subgroup and on all units -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 290000

open Primes Induction Reduction PlaceRing Crystalline
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {v : PointAt K p}
    {ι E : Type u} [Fintype ι] [LinearOrder ι] [Field E] [CharZero E] [IsAlgClosed E]
    {i : ℤ_[p] →+* E} {R : GK K →* GL ι E} (F : Filtered R v)

variable {A : ReciprocitySystem.{u}}

theorem from_units (h : CyclotomicNorm A) (hR : OnUnits A i R) : AtZero i R := by
  intro v
  obtain ⟨U,hU⟩ := hR v
  refine ⟨U,?_⟩
  intro j g hg
  let x : inertia v.w := ⟨g.val,hg⟩
  have he := hU j _ x rfl
  rw [product_formula,h v,coeff,IsFractionRing.lift_algebraMap] at he
  change (U.χ j (AtCoefficient.incl v.w x)).val =
    (Units.map i.toMonoidHom (epsilon K p x.val ^ U.exponent j)).val
  rw [map_zpow,Units.val_zpow_eq_zpow_val]
  exact he

theorem units_iff (h : CyclotomicNorm A) :
    OnUnits A i R ↔ OrdinaryExponents i R :=
  ⟨fun hR ↦ exponents_of_graded (from_units h hR),on_units h⟩

/-- Weight-zero ordinarity as defined in BLGHT, p. 44. -/
def OnOpenUnits (A : ReciprocitySystem.{u}) (i : ℤ_[p] →+* E)
    (R : GK K →* GL ι E) : Prop :=
  ∀ v : PointAt K p, ∃ F : Filtered R v, ∃ U : OpenSubgroup (O v.v)ˣ,
    ∀ j, ∀ x ∈ U, ∀ g : inertia v.w, (reciprocity v A).δ g = x →
      (F.χ j (AtCoefficient.incl v.w g)).val = labels v i x (F.exponent j)

open Coefficient SingleBlock OrderedFlag

/-- BLGGT, Section 1.4, pp. 528–529. A crystalline ordinary
representation is ss-ordinary. There is no geometric family in this input. -/
def CrystallineOrdinary (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) : Prop :=
  ∀ {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    (κ : ℤ_[p] →+* V.D) (T : GK K →* GL ι V.D),
    (∀ m, IsLocallyConstant (modLevel T m)) →
    rationalComparison B κ (fun g ↦ (T g).val) →
    OnOpenUnits A ((base V).comp ((inc V).comp κ)) (scalarExtension (base V) T) →
    OnUnits A ((base V).comp ((inc V).comp κ)) (scalarExtension (base V) T)

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.FillComplementaryRows
section


/-! # Nonzero determinants after filling the complementary rows by coordinate vectors -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
open Primes Induction Reduction PlaceRing Crystalline
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 320000
namespace PeriodMinors
variable {C ι : Type u} [CommRing C] [Fintype ι] [DecidableEq ι]

theorem fill_one (M : Matrix ι ι C) (hm : M.det ≠ 0) (i : ι) :
    ∃ j : ι, (M.updateRow i (Pi.single j 1)).det ≠ 0 := by
  by_contra! h
  have hz (s : Finset ι) :
      (M.updateRow i (∑ j ∈ s, M i j • (Pi.single j 1 : ι → C))).det = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty]
      simpa using M.det_updateRow_smul i 0 (0 : ι → C)
    | @insert a t ha ih =>
      rw [sum_insert ha,det_updateRow_add,det_updateRow_smul,h,ih,mul_zero,add_zero]
  have he : (∑ j, M i j • (Pi.single j 1 : ι → C)) = M i := by
    ext k
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,
      mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true]
  have hh := hz univ
  rw [he,updateRow_eq_self] at hh
  exact hm hh

theorem fill_rows (Y : Matrix ι ι C) (hy : Y.det ≠ 0) (s : Finset ι) :
    ∃ M : Matrix ι ι C, M.det ≠ 0 ∧ (∀ i ∉ s, M i = Y i) ∧
      ∀ i ∈ s, ∃ j, M i = Pi.single j 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Y,hy,fun _ _ ↦ rfl,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨M,hm,ho,hi⟩ := ih
    obtain ⟨j,hj⟩ := fill_one M hm a
    refine ⟨_,hj,fun i h ↦ ?_,fun i h ↦ ?_⟩
    · simp only [mem_insert,not_or] at h
      rw [updateRow_ne h.1,ho i h.2]
    by_cases he : i = a
    · subst i
      exact ⟨j,updateRow_self⟩
    rw [updateRow_ne he]
    exact hi i ((mem_insert.mp h).resolve_left he)

end PeriodMinors
end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.InitialSegmentDeterminants
section


/-! # Semi-invariant determinants for an initial segment of a flag -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
open Primes Induction Reduction PlaceRing Crystalline
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 320000
namespace PeriodMinors
variable {C ι : Type u} [CommRing C] [Fintype ι] [DecidableEq ι]
variable (a : ι ≃ Fin (Fintype.card ι))

theorem lower_det {L : Matrix ι ι C} (h : ∀ i j, a i < a j → L i j = 0) :
    L.det = ∏ i, L i i := by
  rw [← det_submatrix_equiv_self a.symm,det_of_lowerTriangular]
  · exact Equiv.prod_comp a.symm (fun i ↦ L i i)
  intro i j hij
  apply h
  rw [a.apply_symm_apply,a.apply_symm_apply]
  exact hij

/-- No invertibility of an individual minor is required. -/
theorem initial_det {L Y M : Matrix ι ι C} (σ : C →+* C)
    (h : ∀ i j, a i < a j → L i j = 0) (hy : L * σ.mapMatrix Y = Y)
    (s : Finset ι) (hs : ∀ i ∈ s, ∀ j, a j ≤ a i → j ∈ s)
    (ho : ∀ i ∈ s, M i = Y i) (hi : ∀ i ∉ s, ∃ j, M i = Pi.single j 1) :
    (∏ i ∈ s, L i i) * σ M.det = M.det := by
  let B : Matrix ι ι C := Matrix.of fun i j ↦ if i ∈ s then L i j else (1 : Matrix ι ι C) i j
  have hb : B * σ.mapMatrix M = M := by
    ext i k
    by_cases he : i ∈ s
    · rw [Matrix.mul_apply,ho i he]
      conv_rhs => rw [← hy,Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [B,of_apply,if_pos he,RingHom.mapMatrix_apply,Matrix.map_apply]
      rcases le_or_gt (a j) (a i) with hj|hj
      · rw [ho j (hs i he j hj)]
      rw [h i j hj,zero_mul,zero_mul]
    · have hh : (B * σ.mapMatrix M) i k = ((1 : Matrix ι ι C) * σ.mapMatrix M) i k := by
        simp only [Matrix.mul_apply,B,of_apply,if_neg he]
      obtain ⟨j,hj⟩ := hi i he
      rw [hh,Matrix.one_mul,RingHom.mapMatrix_apply,Matrix.map_apply,hj,Pi.single_apply]
      simp
  have ht : ∀ i j, a i < a j → B i j = 0 := by
    intro i j hij
    have hne : i ≠ j := fun e ↦ hij.ne (congrArg a e)
    simp [B,h i j hij,hne]
  have hd := congrArg Matrix.det hb
  rw [det_mul,← σ.map_det,lower_det a ht] at hd
  simpa only [B,of_apply,one_apply_eq,prod_ite_mem,univ_inter] using hd

end PeriodMinors
end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.DegreeOfOrdinaryCompletion
section




/-! # Degree of the local field used for ordinary characters -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Specialization Induction Crystalline Sites Control
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 505000

variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (v : PointAt K p)

omit [Fact p.Prime] in
theorem residue_size (v : Place K) (h : Primes.below v = p) :
    Nat.card (O v ⧸ modulus p (O v)) = p ^ degree v := by
  rw [modulus_exact v h,power_count,norm_count,← pow_mul,← h]
  exact congrArg ((Primes.below v)^·) (mul_comm _ _)

theorem rational_tower :
    letI := (scalar v).toAlgebra
    letI := structureMap v
    IsScalarTower ℤ_[p] ℚ_[p] (localField v) := by
  letI := (scalar v).toAlgebra
  letI := structureMap v
  exact IsScalarTower.of_algebraMap_eq (R:=ℤ_[p]) (S:=ℚ_[p]) (A:=localField v) fun x ↦
    (IsFractionRing.lift_algebraMap (g:=(algebraMap (integral v).D (localField v)).comp (scalar v))
      ((IsFractionRing.injective (integral v).D (localField v)).comp (Coefficient.injective (scalar v))) x).symm

theorem local_degree :
    letI := structureMap v
    finrank ℚ_[p] (localField v) = Sites.degree v.v := by
  letI := structureMap v
  letI := (scalar v).toAlgebra
  haveI := rational_tower v
  haveI : Module.Finite ℤ_[p] (integral v).D := Coefficient.finite_scalar_map (V:=integral v) (scalar v)
  let m := maximalIdeal ℤ_[p]
  let Q := m.map (algebraMap ℤ_[p] (integral v).D)
  have he : Q = modulus p (O v.v) := by
    unfold Q m
    rw [PadicInt.maximalIdeal_eq_span_p,Ideal.map_span,Set.image_singleton,map_natCast]
    rfl
  have hd := Ideal.finrank_quotient_map (S:=(integral v).D) m ℚ_[p] (localField v)
  letI := Ideal.Quotient.field m
  have hs : Nat.card (ℤ_[p] ⧸ m) = p :=
    (Nat.card_congr (PadicInt.residueField (p:=p)).toEquiv).trans
      (Nat.card_eq_fintype_card.trans (ZMod.card p))
  have hu : Nat.card ((integral v).D ⧸ Q) = p ^ degree v.v :=
    (Nat.card_congr (Ideal.quotEquivOfEq he).toEquiv).trans (residue_size _ v.char)
  haveI := Nat.finite_of_card_ne_zero (α:=(integral v).D ⧸ Q)
    (hu.trans_ne (pow_ne_zero _ (NeZero.ne p)))
  haveI : Module.Finite (ℤ_[p] ⧸ m) ((integral v).D ⧸ Q) := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K:=ℤ_[p] ⧸ m),hs] at hu
  exact hd.symm.trans ((Nat.pow_right_inj (Fact.out : p.Prime).two_le).mp hu)

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.CharactersFromPeriods
section


/-! # Equality of characters from equality of invariant period spaces -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
open Primes Induction Reduction PlaceRing Crystalline
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 320000
namespace PeriodMinors
variable {C ι : Type u} [CommRing C] [Fintype ι] [DecidableEq ι]
variable (a : ι ≃ Fin (Fintype.card ι))
variable {E G : Type u} [Field E] (j : E →+* C)
    (σ : G → C →+* C) (U : Set G)
    (hσ : ∀ x, (∀ g ∈ U, σ g x = x) → ∀ g, σ g x = x)
include hσ

theorem same_character {b c : G → E} {d : C} (hd : d ≠ 0) (u : Cˣ)
    (hu : ∀ g, σ g u.val = j (c g) * u.val)
    (hb : ∀ g, j (b g) * σ g d = d) (h : ∀ g ∈ U, b g = c g) :
    ∀ g, b g = c g := by
  have hinv : ∀ g, σ g (d * u.val) = d * u.val := by
    apply hσ
    intro g hg
    rw [map_mul,hu,← h g hg,← mul_assoc,mul_comm _ (j _),hb]
  intro g
  have hh := hinv g
  rw [map_mul,hu,← mul_assoc,mul_comm _ (j _)] at hh
  have he := u.isUnit.mul_right_cancel hh
  by_contra hne
  have hz : j (b g - c g) * σ g d = 0 := by rw [map_sub,sub_mul,hb,he,sub_self]
  have hg := ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map j).mul_right_eq_zero.mp hz
  exact hd (by rw [← hb g,hg,mul_zero])

theorem initial_product [Nontrivial C] (L : G → Matrix ι ι C)
    (Y : GL ι C) (b c : G → ι → E) (u : ι → Cˣ)
    (hl : ∀ g i k, a i < a k → L g i k = 0)
    (hb : ∀ g i, L g i i = j (b g i))
    (hy : ∀ g, L g * (σ g).mapMatrix Y.val = Y.val)
    (hu : ∀ g i, σ g (u i).val = j (c g i) * (u i).val)
    (h : ∀ g ∈ U, ∀ i, b g i = c g i)
    (s : Finset ι) (hs : ∀ i ∈ s, ∀ k, a k ≤ a i → k ∈ s) :
    ∀ g, (∏ i ∈ s, b g i) = ∏ i ∈ s, c g i := by
  obtain ⟨M,hm,ho,hi⟩ := fill_rows Y.val (det_ne_zero_of_left_inverse Y.inv_val) sᶜ
  simp only [mem_compl,not_not] at ho hi
  apply same_character j σ U hσ hm (∏ i ∈ s, u i)
  · intro g
    rw [show (∏ i ∈ s, u i).val = ∏ i ∈ s, (u i).val from map_prod (Units.coeHom C) u s]
    simp only [map_prod,hu,Finset.prod_mul_distrib]
  · intro g
    have he := initial_det a (σ g) (hl g) (hy g) s hs ho hi
    simpa only [hb,map_prod] using he
  · intro g hg
    simp only [h g hg]

end PeriodMinors
end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end
