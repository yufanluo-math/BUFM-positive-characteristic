import CoreBatch00560
import CoreBatch00562
import CoreBatch00259
import CoreBatch00255
import CoreBatch00283


-- Extended755.E231
section



/-! # Precise support condition in the stabilizer count. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

open BUFM.Control BUFM.Control.Rectangle BUFM.Control.TriangularLevel
variable {A : Set ι} [DecidablePred (· ∈ A)] {O : Subring F}
  {U K : Subgroup (Matrix ι ι F)ˣ} {s : (Matrix ι ι F)ˣ} {π : F} {k : Type u}

variable {T : Type u} [CommGroup T] [TopologicalSpace F]
  (C : Cells (GL ι F) (Equiv.Perm ι)) (D : C.Directions T)
  (σ : Equiv.Perm ι) {t : T}
  (hs : ∀ x, C.w σ * x * (C.w σ)⁻¹ ∈ C.B ↔ ordered σ x)
  (H : TriangularLevel O (C.U 0) K) (ha : ∀ i ∈ A, ∀ j, j ∉ A → i < j)
  (P : DiagonalForm (D.diag t)) (hd : ∀ i, P.d i = if i ∈ A then π else 1)
  (d : Digits O π k)
include hs in
theorem lands_iff_sparse {o : k} (ho : d.lift o = 0) (ht : C.positive D t) (z : Entries A k) :
    C.lands D σ t 1 ((reps H ha P hd d).c z).val ↔ sparse σ o z := by
  rw [C.lands_one_iff D σ ht ((reps H ha P hd d).c z).property]
  constructor
  · rintro ⟨x,hx,hb,v,hv,e⟩
    have hi : ordered σ x⁻¹ := by
      apply (hs _).mp
      simpa only [_root_.mul_inv_rev,inv_inv,mul_assoc] using C.B.inv_mem hb
    exact sparse_of_coset H ha P hd d ho ⟨x,hx⟩ ((hs _).mp hb) hi z hv e
  · intro h
    exact ⟨_,((reps H ha P hd d).c z).property,(hs _).mpr (ordered_section ho h),
      1,(C.U 0).one_mem,(mul_one _).symm⟩

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E232
section


/-! # Counting the sparse rectangles by restricting to the free positions. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

open BUFM.Control BUFM.Control.Rectangle BUFM.Control.TriangularLevel
variable {A : Set ι} [DecidablePred (· ∈ A)] {O : Subring F}
  {U K : Subgroup (Matrix ι ι F)ˣ} {s : (Matrix ι ι F)ˣ} {π : F} {k : Type u}
def freePositions (A : Set ι) (σ : Equiv.Perm ι) : Set (↥A × ↥(Aᶜ)) :=
  {p | σ p.1.val ≤ σ p.2.val}

def restrict_digits (σ : Equiv.Perm ι) (o : k) :
    {z : Entries A k // sparse σ o z} ≃ (↥(freePositions A σ) → k) where
  toFun z p := z.val p.val.1 p.val.2
  invFun f := ⟨fun i j ↦ if h : σ i.val ≤ σ j.val then f ⟨(i,j),h⟩ else o,by
    intro i j hij
    exact dif_neg (not_le_of_gt hij)⟩
  left_inv z := by
    apply Subtype.ext
    funext i j
    by_cases h : σ i.val ≤ σ j.val
    · exact dif_pos h
    · exact (dif_neg h).trans (z.property i j (lt_of_not_ge h)).symm
  right_inv f := by
    funext p
    exact dif_pos p.property

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

open BUFM.Control BUFM.Control.Rectangle BUFM.Control.TriangularLevel
variable {A : Set ι} [DecidablePred (· ∈ A)] {O : Subring F}
  {U K : Subgroup (Matrix ι ι F)ˣ} {s : (Matrix ι ι F)ˣ} {π : F} {k : Type u}
theorem card_choice {X : Type u} (a b : Fintype X) : @Fintype.card X a = @Fintype.card X b := by
  rw [Subsingleton.elim a b]

def rising (A : Set ι) (σ : Equiv.Perm ι) : ℕ := Fintype.card (↥(freePositions A σ))

def falling (A : Set ι) (σ : Equiv.Perm ι) : ℕ :=
  Fintype.card {p : ↥A × ↥(Aᶜ) // σ p.2.val < σ p.1.val}

theorem sparse_count [Fintype k] (σ : Equiv.Perm ι) (o : k) :
    (Finset.univ.filter (fun z : Entries A k ↦ sparse σ o z)).card =
      Fintype.card k ^ rising A σ := by
  rw [← Fintype.card_subtype, Fintype.card_congr (restrict_digits σ o),Fintype.card_fun]
  unfold rising
  refine congrArg (fun n ↦ Fintype.card k ^ n) ?_
  exact card_choice _ _

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

open BUFM.Control BUFM.Control.Rectangle BUFM.Control.TriangularLevel
variable {A : Set ι} [DecidablePred (· ∈ A)] {O : Subring F}
  {U K : Subgroup (Matrix ι ι F)ˣ} {s : (Matrix ι ι F)ˣ} {π : F} {k : Type u}
theorem rising_add_falling (A : Set ι) (σ : Equiv.Perm ι) :
    rising A σ + falling A σ = Fintype.card A * (Fintype.card ι - Fintype.card A) := by
  let p (x : ↥A × ↥(Aᶜ)) := σ x.1.val ≤ σ x.2.val
  have h := Fintype.card_subtype_compl p
  have e : falling A σ = Fintype.card {x // ¬p x} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight fun x ↦ (not_le.symm)
  have f : rising A σ = Fintype.card {x // p x} := card_choice _ _
  rw [e,f,h,Nat.add_sub_of_le (Fintype.card_subtype_le p),Fintype.card_prod,Fintype.card_compl_set]

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

open BUFM.Control BUFM.Control.Rectangle BUFM.Control.TriangularLevel
variable {A : Set ι} [DecidablePred (· ∈ A)] {O : Subring F}
  {U K : Subgroup (Matrix ι ι F)ˣ} {s : (Matrix ι ι F)ˣ} {π : F} {k : Type u}
theorem all_count [Fintype k] (σ : Equiv.Perm ι) :
    Fintype.card (Entries A k) = Fintype.card k ^ (rising A σ + falling A σ) := by
  rw [Rectangle.cardinal, rising_add_falling]
  have h : ∀ (a b : Fintype ↥A), @Fintype.card ↥A a = @Fintype.card ↥A b := card_choice
  refine congrArg (fun n ↦ Fintype.card k ^ (n * (Fintype.card ι - n))) (h _ _)

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E233
section


/-! # A single power of the residue field size for each inverted pair. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

open BUFM.Control BUFM.Control.Rectangle BUFM.Control.TriangularLevel
variable {A : Set ι} [DecidablePred (· ∈ A)] {O : Subring F}
  {U K : Subgroup (Matrix ι ι F)ˣ} {s : (Matrix ι ι F)ˣ} {π : F} {k : Type u}

variable {T : Type u} [CommGroup T] [TopologicalSpace F]
  (C : Cells (GL ι F) (Equiv.Perm ι)) (D : C.Directions T)
  (σ : Equiv.Perm ι) {t : T}
  (hs : ∀ x, C.w σ * x * (C.w σ)⁻¹ ∈ C.B ↔ ordered σ x)
  (H : TriangularLevel O (C.U 0) K) (ha : ∀ i ∈ A, ∀ j, j ∉ A → i < j)
  (P : DiagonalForm (D.diag t)) (hd : ∀ i, P.d i = if i ∈ A then π else 1)
  (d : Digits O π k)
include hs in
theorem lands_count [Fintype k] {o : k} (ho : d.lift o = 0)
    (ht : C.positive D t) :
    C.count D σ t 1 (fun z ↦ ((reps H ha P hd d).c z).val) =
      Fintype.card k ^ rising A σ := by
  unfold Cells.count
  rw [← sparse_count σ o]
  exact congrArg Finset.card (Finset.filter_congr fun z _ ↦
    lands_iff_sparse C D σ hs H ha P hd d ho ht z)

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

open BUFM.Control BUFM.Control.Rectangle BUFM.Control.TriangularLevel
variable {A : Set ι} [DecidablePred (· ∈ A)] {O : Subring F}
  {U K : Subgroup (Matrix ι ι F)ˣ} {s : (Matrix ι ι F)ˣ} {π : F} {k : Type u}

variable {T : Type u} [CommGroup T] [TopologicalSpace F]
  (C : Cells (GL ι F) (Equiv.Perm ι)) (D : C.Directions T)
  (σ : Equiv.Perm ι) {t : T}
  (hs : ∀ x, C.w σ * x * (C.w σ)⁻¹ ∈ C.B ↔ ordered σ x)
  (H : TriangularLevel O (C.U 0) K) (ha : ∀ i ∈ A, ∀ j, j ∉ A → i < j)
  (P : DiagonalForm (D.diag t)) (hd : ∀ i, P.d i = if i ∈ A then π else 1)
  (d : Digits O π k)
include hs H ha hd d in
theorem sample_rectangle [Fintype k] [Nonempty k] {E : Type u} [Field E]
    (η : C.B →* E) (a : E) (ht : C.positive D t)
    (he : η (C.shift D σ t) = (Fintype.card k:E) ^ falling A σ * a) :
    C.sampled η D σ t a := by
  let o := Classical.arbitrary k
  apply C.sampled_of_reps η D σ (reps H ha P hd (centered d o)) ht
  rw [lands_count C D σ hs H ha P hd _ (centered_lift d o) ht,
    all_count σ,he,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,mul_assoc]

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E234
section


/-! # The internal pair count is invariant under permutation. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

variable {A : Set ι} {n l : ℕ} (e : ι ≃o Fin n)
def before (σ : Equiv.Perm ι) (i j : ι) : ℕ := if σ j < σ i then 1 else 0

theorem position (σ : Equiv.Perm ι) (i : ι) :
    (e (σ i)).val = ∑ j, before σ i j := by
  rw [← Fin.card_Iio (e (σ i))]
  have h : Finset.Iio (e (σ i)) =
      Finset.univ.filter (fun j ↦ j < e (σ i)) := by ext; simp
  rw [h,Finset.card_filter]
  symm
  apply Fintype.sum_equiv (σ.trans e.toEquiv)
  intro j
  change before σ i j = if e (σ j) < e (σ i) then 1 else 0
  simp only [before,e.lt_iff_lt]

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

variable {A : Set ι} {n l : ℕ} (e : ι ≃o Fin n)
omit [Fintype ι] in
theorem sym_count (σ : Equiv.Perm ι) (i j : ι) :
    before σ i j + before σ j i = before 1 i j + before 1 j i := by
  by_cases h : i = j
  · simp [before,h]
  have hj := σ.injective.ne h
  rcases lt_or_gt_of_ne h with h|h <;> rcases lt_or_gt_of_ne hj with hj|hj <;>
    simp [before,h,hj,not_lt.mpr h.le,not_lt.mpr hj.le]

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

variable {A : Set ι} {n l : ℕ} (e : ι ≃o Fin n)
theorem internal_pairs (A : Set ι) (σ : Equiv.Perm ι) :
    (∑ i : A, ∑ j : A, before σ i.val j.val) = ∑ i : A, ∑ j : A, before 1 i.val j.val := by
  have h (τ : Equiv.Perm ι) :
      (∑ i : A, ∑ j : A, (before τ i.val j.val + before τ j.val i.val)) =
        2 * ∑ i : A, ∑ j : A, before τ i.val j.val := by
    simp only [Finset.sum_add_distrib,two_mul]
    exact congrArg (_ + ·) Finset.sum_comm
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [← h σ,← h 1]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ sym_count σ _ _

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

variable {A : Set ι} {n l : ℕ} (e : ι ≃o Fin n)
theorem external_pairs (A : Set ι) (σ : Equiv.Perm ι) :
    falling A σ = ∑ i : A, ∑ j : ↥(Aᶜ), before σ i.val j.val := by
  rw [falling,Fintype.card_subtype,Finset.card_filter,Fintype.sum_prod_type]
  rfl

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E235
section


/-! # Only inversions across the cut contribute to the change of the sum of ranks. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

variable {A : Set ι} {n l : ℕ} (e : ι ≃o Fin n)
omit [LinearOrder ι] in
theorem split_sum {M : Type*} [AddCommMonoid M] (A : Set ι) (f : ι → M) :
    (∑ i, f i) = ∑ i : A, f i.val + ∑ j : ↥(Aᶜ), f j.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ A) f]
  congr 1

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

variable {A : Set ι} {n l : ℕ} (e : ι ≃o Fin n)
theorem sum_positions (A : Set ι) (σ : Equiv.Perm ι) :
    (∑ i : A, (e (σ i.val)).val) =
      (∑ i : A, ∑ j : A, before 1 i.val j.val) + falling A σ := by
  rw [← internal_pairs A σ,external_pairs,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [position,split_sum A (before σ i.val)]

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

variable {A : Set ι} {n l : ℕ} (e : ι ≃o Fin n)
theorem rank_change (ha : ∀ i ∈ A, ∀ j, j ∉ A → i < j) (σ : Equiv.Perm ι) :
    (∑ i : A, (e (σ i.val)).val) = (∑ i : A, (e i.val).val) + falling A σ := by
  have h : falling A 1 = 0 := by
    rw [external_pairs]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg (not_lt_of_ge (ha _ i.property _ j.property).le)
  rw [sum_positions e A σ]
  have t := sum_positions e A 1
  simp only [h,add_zero,Equiv.Perm.one_apply] at t
  rw [t]

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

variable {A : Set ι} {n l : ℕ} (e : ι ≃o Fin n)
theorem exponent_change (ha : ∀ i ∈ A, ∀ j, j ∉ A → i < j)
    (σ : Equiv.Perm ι) (b : ℤ) :
    (∑ i : A, -(b - 2 * ((e (σ i.val)).val:ℤ))) =
      2 * (falling A σ:ℤ) + ∑ i : A, -(b - 2 * ((e i.val).val:ℤ)) := by
  have h : (∑ i : A, ((e (σ i.val)).val:ℤ)) =
      (∑ i : A, ((e i.val).val:ℤ)) + (falling A σ:ℤ) := by
    exact_mod_cast rank_change e ha σ
  rw [Finset.sum_neg_distrib,Finset.sum_neg_distrib,Finset.sum_sub_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,h]
  ring

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E236
section


/-! # The half modulus compensates for all omitted positions. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

variable {A : Set ι} {n l : ℕ} (e : ι ≃o Fin n)
omit [LinearOrder ι] [Fintype ι] in
theorem product_zpow {w : F} (hw : w ≠ 0) (f : ι → ℤ) (s : Finset ι) :
    ∏ i ∈ s, w ^ f i = w ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ hw]

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

variable {A : Set ι} {n l : ℕ} (e : ι ≃o Fin n)
omit [LinearOrder ι] in
theorem prefix_sum (r : ι → ℤ) (h : ∀ i ∈ A, r i = 1) (h' : ∀ i ∉ A, r i = 0)
    (c : ι → ℤ) : (∑ i, c i * r i) = ∑ i : A, c i.val := by
  rw [split_sum A]
  have hz : (∑ i : ↥(Aᶜ), c i.val * r i.val) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [h' _ i.property,mul_zero]
  rw [hz,add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h _ i.property,mul_one]

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

variable {A : Set ι} {n l : ℕ} (e : ι ≃o Fin n)
theorem modulus_change (ha : ∀ i ∈ A, ∀ j, j ∉ A → i < j)
    (σ : Equiv.Perm ι) (b : ℤ) (r : ι → ℤ) (h : ∀ i ∈ A, r i = 1)
    (h' : ∀ i ∉ A, r i = 0) {w q : F} (hw : w ≠ 0) (hwq : w^2 = q) :
    (∏ i, w ^ (-(b - 2 * ((e (σ i)).val:ℤ)) * r i)) =
      q ^ falling A σ * ∏ i, w ^ (-(b - 2 * ((e i).val:ℤ)) * r i) := by
  rw [product_zpow hw,product_zpow hw, prefix_sum r h h',prefix_sum r h h',
    exponent_change e ha σ b,zpow_add₀ hw,zpow_mul,zpow_natCast]
  rw [show w ^ (2:ℤ) = q by simpa using (zpow_natCast w 2).trans hwq]

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E237
section


/-! # The full diagonal group is generated by units and leading translations. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

variable {T : Type u} [CommGroup T] {n : ℕ} (e : ι ≃o Fin n) (π : T)
theorem order_powers (r : T → ℤ) (hm : ∀ x y, r (x*y) = r x + r y) (hp : r π = 1)
    (m : ℤ) : r (π^m) = m := by
  let f : T →* Multiplicative ℤ :=
    ⟨⟨fun x ↦ Multiplicative.ofAdd (r x),by
      exact congrArg Multiplicative.ofAdd (by simpa using hm 1 1 : r 1 = 0)⟩,
      fun x y ↦ congrArg Multiplicative.ofAdd (hm x y)⟩
  have h := congrArg Multiplicative.toAdd (map_zpow f π m)
  change r (π^m) = m • r π at h
  simpa [hp] using h

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

variable {T : Type u} [CommGroup T] {n : ℕ} (e : ι ≃o Fin n) (π : T)
def front (a : ℕ) (i : ι) : T := if (e i).val < a then π else 1

omit [Fintype ι] in
theorem only_one (i : ι) :
    front e π ((e i).val+1) / front e π (e i).val =
      (Pi.mulSingle i π : ι → T) := by
  funext j
  rw [Pi.div_apply,front,front,Pi.mulSingle_apply]
  by_cases h : j = i
  · subst j
    simp
  rw [if_neg h]
  have hn : (e j).val ≠ (e i).val := fun he ↦ h (e.injective (Fin.ext he))
  by_cases he : (e j).val < (e i).val
  · rw [if_pos (by omega),if_pos he,div_eq_mul_inv,mul_inv_cancel]
  rw [if_neg (by omega),if_neg he,div_eq_mul_inv,mul_inv_cancel]

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

variable {T : Type u} [CommGroup T] {n : ℕ} (e : ι ≃o Fin n) (π : T)
theorem all_powers (L : Subgroup (ι → T)) (hl : ∀ l ≤ n, front e π l ∈ L)
    (a : ι → ℤ) : (fun i ↦ π ^ a i) ∈ L := by
  let x (i : ι) := (Pi.mulSingle i π : ι → T) ^ a i
  have hx (i : ι) : x i ∈ L := by
    apply L.zpow_mem
    rw [← only_one e]
    exact L.div_mem (hl _ (e i).isLt) (hl _ (e i).isLt.le)
  have he : (fun i ↦ π ^ a i) = ∏ i, x i := by
    funext j
    rw [Finset.prod_apply]
    symm
    apply (Finset.prod_eq_single j ?_ ?_).trans
    · simp [x,Pi.pow_apply]
    · intro i _ hi
      simp [x,Pi.pow_apply,Pi.mulSingle_apply,Ne.symm hi]
    · simp
  rw [he]
  exact L.prod_mem fun i _ ↦ hx i

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

variable {T : Type u} [CommGroup T] {n : ℕ} (e : ι ≃o Fin n) (π : T)
theorem torus_generated (r : T → ℤ) (hm : ∀ x y, r (x*y) = r x + r y) (hp : r π = 1)
    (L : Subgroup (ι → T)) (hu : ∀ t, (∀ i, r (t i) = 0) → t ∈ L)
    (hl : ∀ l ≤ n, front e π l ∈ L) (t : ι → T) : t ∈ L := by
  let v (i : ι) := π ^ (-r (t i))
  have hv : v ∈ L := all_powers e π L hl (fun i ↦ -r (t i))
  have ht : t*v ∈ L := hu _ fun i ↦ by
    rw [Pi.mul_apply,hm,show v i = π ^ (-r (t i)) from rfl,order_powers π r hm hp,add_neg_cancel]
  simpa only [mul_inv_cancel_right] using L.mul_mem ht (L.inv_mem hv)

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E238
section


/-! # An increasing compact exhaustion by inverse conjugates. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {G : Type u} [Group G] (U : Subgroup G) (s : G)
open BUFM.Control BUFM.Jacquet
set_option maxHeartbeats 1600000
def expanded : ℕ → Subgroup G
  | 0 => U
  | k+1 => (expanded k).comap (MulAut.conj s).toMonoidHom

theorem expanded_iff (k : ℕ) (x : G) :
    x ∈ expanded U s k ↔ s^k*x*(s^k)⁻¹ ∈ U := by
  induction k generalizing x with
  | zero => simp [expanded]
  | succ k ih =>
    change s*x*s⁻¹ ∈ expanded U s k ↔ _
    rw [ih,pow_succ,_root_.mul_inv_rev]
    simp only [mul_assoc]

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {G : Type u} [Group G] (U : Subgroup G) (s : G)
open BUFM.Control BUFM.Jacquet
set_option maxHeartbeats 1600000
theorem expanded_mono (h : Contracts U s) : Monotone (expanded U s) := by
  apply monotone_nat_of_le_succ
  intro k x hx
  rw [expanded_iff] at hx ⊢
  have he := h ⟨_,hx⟩
  rw [pow_succ',_root_.mul_inv_rev]
  simpa only [mul_assoc] using he

theorem expanded_le {N : Subgroup G} (h : U ≤ N) (hs : s ∈ N.normalizer)
    (k : ℕ) : expanded U s k ≤ N := by
  intro x hx
  exact (Subgroup.mem_normalizer_iff.mp (N.normalizer.pow_mem hs k) x).mpr
    (h ((expanded_iff U s k x).mp hx))

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {G : Type u} [Group G] (U : Subgroup G) (s : G)
open BUFM.Control BUFM.Jacquet
set_option maxHeartbeats 1600000
theorem expanded_compact [TopologicalSpace G] [IsTopologicalGroup G]
    (hu : IsCompact (U : Set G)) (k : ℕ) :
    IsCompact (expanded U s k : Set G) := by
  have e : (expanded U s k : Set G) = (fun x ↦ (s^k)⁻¹*x*s^k) '' (U : Set G) := by
    ext x
    change x ∈ expanded U s k ↔ _
    rw [expanded_iff]
    constructor
    · exact fun hx ↦ ⟨_,hx,by simp only [inv_mul_cancel_left,inv_mul_cancel_right,mul_assoc,
        inv_mul_cancel,mul_one]⟩
    · rintro ⟨y,hy,rfl⟩
      simpa only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using hy
  rw [e]
  exact hu.image ((continuous_const.mul continuous_id).mul continuous_const)

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {G : Type u} [Group G] (U : Subgroup G) (s : G)
open BUFM.Control BUFM.Jacquet
set_option maxHeartbeats 1600000
theorem expanded_exhausts {N : Subgroup G} (h : Exhausts U N s) (x : G)
    (hx : x ∈ N) : ∃ k, x ∈ expanded U s k := by
  obtain ⟨k,hk⟩ := h x hx
  exact ⟨k,(expanded_iff U s k x).mpr (hk k le_rfl)⟩

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E239
section





/-! # The contracting diagonal and Bruhat cover in a local frame. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Control.Panel BUFM.Jacquet BUFM.Jacquet.Series
open scoped Pointwise Classical BigOperators Matrix
universe u
variable {P : Panel.Place.{u}} {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
    {n : ℕ} {w : F} (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000
theorem regular_contracts : Contracts D.N (regularElement D.t n) := by
  let a (i : ι) := n - (D.e i).val
  let d : DiagonalForm (regularElement D.t n) :=
    ⟨fun i ↦ P.π ^ a i,fun _ ↦ pow_ne_zero _ P.nonzero,D.shape.diagonal n le_rfl⟩
  apply TriangularLevel.positive (l:=0) (r:=a) d P.integral P.nonzero (fun i ↦ rfl) _ D.small
  intro i j h
  have he : (D.e i).val < (D.e j).val := D.e.strictMono h
  unfold a
  omega

def regularVector (i : ι) := P.uniformizer ^ (n-(D.e i).val)

theorem regular_matrix : P.fullTorus ι (regularVector D) = regularElement D.t n := by
  apply Units.ext
  rw [D.shape.diagonal n le_rfl, Place.torus_matrix]
  apply congrArg Matrix.diagonal
  funext i
  rw [regularVector,Units.val_pow_eq_pow_val]
  rfl

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Control.Panel BUFM.Jacquet BUFM.Jacquet.Series
open scoped Pointwise Classical BigOperators Matrix
universe u
variable {P : Panel.Place.{u}} {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
    {n : ℕ} {w : F} (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000
theorem bruhat_cover (x : GL ι P.F) :
    ∃ σ, ∃ b ∈ P.standardB ι, ∃ y ∈ D.H, x = b * weyl σ * y := by
  obtain ⟨σ,b,a,hb,ha,h,e⟩ := bruhat x
  exact ⟨σ,b,hb,a⁻¹,D.H.inv_mem ((D.large a).mpr ⟨fun _ _ hij ↦ ha hij,h⟩),e⟩

theorem borel_closed [TopologicalSpace P.F] [T2Space P.F] :
    IsClosed (P.standardB ι : Set (GL ι P.F)) := by
  have e : (P.standardB ι : Set (GL ι P.F)) =
      ⋂ i : ι, ⋂ j : ι, ⋂ (_ : j < i), {x : GL ι P.F | x.val i j = 0} := by
    ext x
    simp only [Set.mem_iInter,Set.mem_setOf_eq]
    exact ⟨fun h _ _ hij ↦ h hij,fun h _ _ hij ↦ h _ _ hij⟩
  rw [e]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((Units.continuous_val (M:=Matrix ι ι P.F)).matrix_elem i j)
      continuous_const

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E240
section


/-! # The orbit and torus data on the general linear group. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Control.Panel BUFM.Jacquet BUFM.Jacquet.Series
open scoped Pointwise Classical BigOperators Matrix
universe u
variable {P : Panel.Place.{u}} {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
    {n : ℕ} {w : F} (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000

variable [TopologicalSpace P.F] [T2Space P.F] [IsTopologicalRing P.F]
  (hc : IsCompact (D.N : Set (GL ι P.F)))
def system : Cells (GL ι P.F) (Equiv.Perm ι) where
  B := P.standardB ι
  N := D.H
  w := weyl
  U := expanded D.N (regularElement D.t n)
  closed := borel_closed
  compact := expanded_compact _ _ hc
  mono := expanded_mono _ _ (regular_contracts D)
  inside := expanded_le _ _ D.upper D.conjugation
  exhaust := expanded_exhausts _ _
    (D.shape.exhausts D.small (fun _ hx ↦ (D.large _).mp hx) P.integral P.nonzero D.clear)
  cover := bruhat_cover D

theorem standard_stabilizer (σ : Equiv.Perm ι) (x : GL ι P.F) :
    (system D hc).w σ * x * ((system D hc).w σ)⁻¹ ∈ (system D hc).B ↔ ordered σ x := by
  rw [ordered_iff]
  exact ⟨fun h _ _ hij ↦ h hij,fun h _ _ hij ↦ h _ _ hij⟩

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Control.Panel BUFM.Jacquet BUFM.Jacquet.Series
open scoped Pointwise Classical BigOperators Matrix
universe u
variable {P : Panel.Place.{u}} {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
    {n : ℕ} {w : F} (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000

variable [TopologicalSpace P.F] [T2Space P.F] [IsTopologicalRing P.F]
  (hc : IsCompact (D.N : Set (GL ι P.F)))
omit [TopologicalSpace P.F] [T2Space P.F] [IsTopologicalRing P.F] in
theorem permuted_diagonal (σ : Equiv.Perm ι) (t : ι → P.Fˣ) :
    weyl σ * P.fullTorus ι t * (weyl σ)⁻¹ = P.fullTorus ι (t ∘ σ.symm) := by
  apply Units.ext
  ext i j
  obtain ⟨i,rfl⟩ := σ.surjective i
  obtain ⟨j,rfl⟩ := σ.surjective j
  rw [weyl_conjugate,Place.torus_matrix,Place.torus_matrix]
  simp only [Matrix.diagonal_apply,Function.comp_apply,σ.symm_apply_apply,σ.apply_eq_iff_eq]

def axes : (system D hc).Directions (ι → P.Fˣ) where
  diag := P.fullTorus ι
  normalizes := D.full_norm
  permutes σ t := by
    change weyl σ * P.fullTorus ι t * (weyl σ)⁻¹ ∈ P.standardB ι
    rw [permuted_diagonal]
    exact Place.torus_upper _
  contracts k := by
    refine ⟨regularVector D ^ k,?_⟩
    intro x hx
    rw [map_pow,regular_matrix]
    exact (expanded_iff D.N (regularElement D.t n) k x).mp hx

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E241
section


/-! # Triviality on the unipotent stabilizer and permutation of diagonal values. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Control.Panel BUFM.Jacquet BUFM.Jacquet.Series
open scoped Pointwise Classical BigOperators Matrix
universe u
variable {P : Panel.Place.{u}} {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
    {n : ℕ} {w : F} (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000

variable [TopologicalSpace P.F] [T2Space P.F] [IsTopologicalRing P.F]
  (hc : IsCompact (D.N : Set (GL ι P.F)))
omit [TopologicalSpace P.F] [T2Space P.F] [IsTopologicalRing P.F] in
theorem unipotent_intersection (σ : Equiv.Perm ι) (b : P.standardB ι)
    (x : GL ι P.F) (hx : x ∈ D.H) (he : weyl σ * x = b.val * weyl σ) :
    P.diagonalMap ι b = 1 := by
  have h : weyl σ * x * (weyl σ)⁻¹ = b.val := by rw [he,mul_inv_cancel_right]
  funext i
  obtain ⟨i,rfl⟩ := σ.surjective i
  apply Units.ext
  rw [Place.read_upper,← h,weyl_conjugate]
  exact ((D.large _).mp hx).2 i

theorem trivial_intersection (χ : ι → P.Fˣ →* F) (σ : Equiv.Perm ι) :
    (system D hc).trivialAt (D.borelCharacter d hw χ) σ := by
  intro b x hx he
  let g := D.halfModulus d hw * diagonalCharacter χ 1
  exact (congrArg g (unipotent_intersection D σ b x hx he)).trans (map_one g)

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Control.Panel BUFM.Jacquet BUFM.Jacquet.Series
open scoped Pointwise Classical BigOperators Matrix
universe u
variable {P : Panel.Place.{u}} {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
    {n : ℕ} {w : F} (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000

variable [TopologicalSpace P.F] [T2Space P.F] [IsTopologicalRing P.F]
  (hc : IsCompact (D.N : Set (GL ι P.F)))
theorem shift_formula (σ : Equiv.Perm ι) (t : ι → P.Fˣ) :
    P.diagonalMap ι ((system D hc).shift (axes D hc) σ t) = t ∘ σ.symm := by
  have h : (system D hc).shift (axes D hc) σ t =
      (⟨_,Place.torus_upper (P:=P) (t ∘ σ.symm)⟩ : P.standardB ι) :=
    Subtype.ext (permuted_diagonal σ t)
  rw [h,Place.torus_project]

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E242
section


/-! # The modulus ratio and positivity of torus units and leading translations. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Control.Panel BUFM.Jacquet BUFM.Jacquet.Series
open scoped Pointwise Classical BigOperators Matrix
universe u
variable {P : Panel.Place.{u}} {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
    {n : ℕ} {w : F} (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000
omit [LinearOrder ι] in
theorem permute_character (χ : ι → P.Fˣ →* F) (σ : Equiv.Perm ι) (t : ι → P.Fˣ) :
    diagonalCharacter χ 1 (t ∘ σ.symm) = diagonalCharacter χ σ t := by
  change (∏ j, χ ((1 : Equiv.Perm ι) j) (t (σ.symm j))) = ∏ i, χ (σ i) (t i)
  symm
  apply Fintype.prod_equiv σ
  intro i
  rw [σ.symm_apply_apply,Equiv.Perm.one_apply]

theorem half_permuted (σ : Equiv.Perm ι) (t : ι → P.Fˣ) :
    D.halfModulus d hw (t ∘ σ.symm) =
      ∏ i, w ^ (-Torus.exponent (D.e (σ i)) * d.order (t i)) :=
  permute_character (D.modAxis d hw) σ t

theorem all_units {t : ι → P.Fˣ} (ht : ∀ i, d.order (t i) = 0) :
    D.halfModulus d hw t = 1 := by
  change (∏ i, D.modAxis d hw i (t i)) = 1
  exact Finset.prod_eq_one fun i _ ↦ by
    change w ^ (-Torus.exponent (D.e i) * d.order (t i)) = 1
    rw [ht,mul_zero,zpow_zero]

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Control.Panel BUFM.Jacquet BUFM.Jacquet.Series
open scoped Pointwise Classical BigOperators Matrix
universe u
variable {P : Panel.Place.{u}} {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
    {n : ℕ} {w : F} (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000
theorem leading_ratio (hroot : w^2 = (Fintype.card P.K:F)) (σ : Equiv.Perm ι) (l : ℕ) :
    D.halfModulus d hw (D.cocharacter l ∘ σ.symm) =
      (Fintype.card P.K:F) ^ falling (Rectangle.initial D.e l) σ *
        D.halfModulus d hw (D.cocharacter l) := by
  rw [half_permuted]
  refine modulus_change D.e (Rectangle.initial_lt D.e l) σ ((n:ℤ)-1)
    (fun i ↦ d.order (D.cocharacter l i)) ?_ ?_ hw hroot
  · intro i hi
    change d.order (D.cocharacter l i) = 1
    change (D.e i).val < l at hi
    rw [Frame.cocharacter, if_pos hi,d.uniformizer]
  · intro i hi
    change d.order (D.cocharacter l i) = 0
    change ¬ (D.e i).val < l at hi
    rw [Frame.cocharacter, if_neg hi,d.toDiscrete.one]

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Control.Panel BUFM.Jacquet BUFM.Jacquet.Series
open scoped Pointwise Classical BigOperators Matrix
universe u
variable {P : Panel.Place.{u}} {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
    {n : ℕ} {w : F} (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000
theorem unit_contracts {t : ι → P.Fˣ} (ht : ∀ i, d.order (t i) = 0) :
    Contracts D.N (P.fullTorus ι t) := by
  apply D.small.contracts ⟨fun i ↦ (t i).val,fun i ↦ (t i).ne_zero,Place.torus_matrix t⟩
  intro i j _
  change (t i).val / (t j).val ∈ P.O
  rw [div_eq_mul_inv]
  apply P.O.mul_mem ((d.integral_iff (t i)).mpr (ht i).ge)
  have e : d.order ((t j)⁻¹) = 0 := by rw [d.inverse,ht,neg_zero]
  have h := (d.integral_iff _).mpr e.ge
  simpa using h

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix Module BUFM.Control BUFM.Control.Panel BUFM.Jacquet BUFM.Jacquet.Series
open scoped Pointwise Classical BigOperators Matrix
universe u
variable {P : Panel.Place.{u}} {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
    {n : ℕ} {w : F} (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000
def leadingForm (l : ℕ) : DiagonalForm (P.fullTorus ι (D.cocharacter l)) where
  d i := (D.cocharacter l i).val
  nonzero i := (D.cocharacter l i).ne_zero
  read := Place.torus_matrix _

theorem leading_contracts (l : ℕ) : Contracts D.N (P.fullTorus ι (D.cocharacter l)) := by
  apply D.small.contracts (leadingForm D l)
  intro i j hij
  have he : (D.e i).val < (D.e j).val := D.e.strictMono hij
  change (D.cocharacter l i).val / (D.cocharacter l j).val ∈ P.O
  rw [Frame.cocharacter,Frame.cocharacter]
  by_cases hj : (D.e j).val < l
  · rw [if_pos hj,if_pos (he.trans hj),div_self P.uniformizer.ne_zero]
    exact P.O.one_mem
  rw [if_neg hj,Units.val_one,div_one]
  split
  · exact P.integral
  · exact P.O.one_mem

end BUFM.PositiveBG.CellCalculation

end
end
