import CoreBatch00246
import BUFM.PairedRows
import Positive.CutCount
import BUFM.OrdinaryPlace


-- Positive.RecodeCounts
section


/-! # Transport of the local and real parameter counts -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {I J k E T : Type u} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Field k] [Field E] {P : I → I → Prop} {Q : J → J → Prop}
    {σ : Equiv.Perm I} {τ : Equiv.Perm J} (e : I ≃ J)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem recode_cells (h : ∀ i j, P i j ↔ Q (e i) (e j)) :
    Nat.card (Cells P) = Nat.card (Cells Q) :=
  Nat.card_congr ((Equiv.prodCongr e e).subtypeEquiv (fun a ↦ h a.1 a.2))

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem recode_loss (h : ∀ i j, P i j ↔ Q (e i) (e j)) (hs : ∀ i, e (σ i) = τ (e i)) :
    realLoss P σ = realLoss Q τ := by
  have he : Nat.card (Diag (rotated P σ)) = Nat.card (Diag (rotated Q τ)) :=
    Nat.card_congr (e.subtypeEquiv (by intro i; dsimp only [rotated]; rw [h,hs]))
  rw [realLoss,realLoss,recode_cells e h,he]

theorem recode_size (h : ∀ i j, P i j ↔ Q (e i) (e j)) (A : Chart J k) :
    sizeAt P (pull e A) = sizeAt Q A := by
  apply recode_cells e
  exact fun i j ↦ and_congr (h i j) (pull_index e A i j)

theorem pull_basis (h : ∀ i j, P i j ↔ Q (e i) (e j)) (A : Chart J k)
    (ha : Pattern.On Q A.U.val) : Pattern.On P (pull e A).U.val :=
  fun i j hi ↦ ha (e i) (e j) (fun hx ↦ hi ((h i j).mpr hx))

end BUFM.SectionTen

end
end


-- Positive.RowLabels
section




/-! # Induction indices and the two patterns -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM GeneralBUFM.Node
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {ι ω κ k L T : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [DecidableEq κ] [Field k] [Field L]

variable [Subsingleton ω] (p : Order ι) (β : ι → κ) (full : Bool)

open Reduction Reduction.PairedModel Lattice

def rows : Rows ι ω ≃ Node ι ω where
  toFun
    | .inl i => x i
    | .inr (.inl o) => z o
    | .inr (.inr i) => y i
  invFun
    | .x i => left i
    | .y i => right i
    | .z o => mid o
  left_inv := by rintro (i|o|i) <;> rfl
  right_inv := by rintro (i|i|o) <;> rfl

omit [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [Subsingleton ω] in
theorem rows_flip (i : Rows ι ω) :
    rows (PairedModel.flip i) = swapPerm ι ω (rows i) := by
  rcases i with i|o|i <;> rfl

def rowPattern (i j : Rows ι ω) := tri β (rows i) (rows j)

omit [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [Subsingleton ω] [DecidableEq κ] in
theorem row_order : Pattern.Order (rowPattern (ω := ω) β) :=
  ⟨fun _ ↦ tri_refl β _,fun {_ _ _} h g ↦ tri_trans β h g⟩

omit [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [Subsingleton ω] [DecidableEq κ] in
theorem row_paired :
    GeneralBUFM.Paired PairedModel.flip (rowPattern (ω := ω) β) := by
  intro i j h
  simp only [rowPattern,rows_flip]
  exact tri_paired β _ _ h

def rowChart (k : Type u) [Field k] (a : Option (Tag ι ω)) : Chart (Rows ι ω) k :=
  pull rows (selected p β full k a)

theorem row_on (a : Option (Tag ι ω)) :
    Pattern.On (rowPattern β) (rowChart p β full k a).U.val :=
  pull_basis (Q := tri β) rows (fun _ _ ↦ Iff.rfl) _ (triangular_basis p β full a)

end BUFM.SectionTen

end
end


-- Positive.RowParts
section


/-! # The diagonal blocks of the triangular pattern -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM GeneralBUFM.Node
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {ι ω κ k L T : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [DecidableEq κ] [Field k] [Field L]

variable [Subsingleton ω] (p : Order ι) (β : ι → κ) (full : Bool)

open Reduction Reduction.PairedModel Lattice

def fieldParts (β : ι → κ) := parts (O := ω) (fun i j ↦ β i = β j)

omit [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [DecidableEq κ] in
theorem diagonal_part (i j : Rows ι ω) :
    fieldParts (ω := ω) β i j ↔ rowPattern β i j ∧ rowPattern β j i := by
  rcases i with i|o|i <;> rcases j with j|q|j <;>
    simp [fieldParts,parts,rowPattern,rows,tri,eq_comm]
  exact Subsingleton.elim _ _

theorem parts_on (a : Option (Tag ι ω)) :
    Pattern.On (fieldParts β) (rowChart p β false k a).U.val := by
  let C := fun i j : Node ι ω ↦ tri β i j ∧ tri β j i
  have hr : Reflexive C := fun i ↦ ⟨tri_refl β i, tri_refl β i⟩
  have hs : GeneralBUFM.Paired swap C :=
    fun _ _ h ↦ ⟨tri_paired β _ _ h.1,tri_paired β _ _ h.2⟩
  apply pull_basis (Q := C) rows (diagonal_part β)
  exact selected_basis p β false hr hs (fun _ _ h ↦ ⟨h,h.symm⟩) (by simp) a

end BUFM.SectionTen

end
end


-- Positive.RowGap
section


/-! # Strict inequalities in the paired basis -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM GeneralBUFM.Node
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {ι ω κ k L T : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [DecidableEq κ] [Field k] [Field L]

variable [Subsingleton ω] (p : Order ι) (β : ι → κ) (full : Bool)

open Reduction Reduction.PairedModel Lattice

omit [Fintype ι] [Fintype ω] [DecidableEq ι] [DecidableEq ω] [DecidableEq κ] [Subsingleton ω] in
theorem row_loss :
    realLoss (rowPattern (ω := ω) β) PairedModel.flip = realLoss (tri β) (swapPerm ι ω) :=
  recode_loss rows (fun _ _ ↦ Iff.rfl) rows_flip

theorem row_size (a : Option (Tag ι ω)) :
    sizeAt (rowPattern β) (rowChart p β full k a) = sizeAt (tri β) (selected p β full k a) :=
  recode_size rows (fun _ _ ↦ Iff.rfl) _

theorem row_lower [Finite k] (a : Option (Tag ι ω)) :
    realLoss (rowPattern (ω := ω) β) PairedModel.flip ≤ sizeAt (rowPattern β) (rowChart p β false k a) := by
  rw [row_size,row_loss]
  exact triangular_lower p β a

variable [Fintype T] (t : T → Option (Tag ι ω)) (d : T → ℕ)
    {deg main gap : ℕ} (ht : Thick β) (hm : Mass t d)
    (hg : (gap : ℤ) ≤ 2 * weight t d none) (hd : ∑ i, d i = deg)
include ht hm hd hg
theorem row_full {P : Rows ι ω → Rows ι ω → Prop} (hp : ∀ i j, P i j) :
    UniversalGap P PairedModel.flip (fun i ↦ rowChart p β true k (t i)) d deg
      (2 * (deg * Fintype.card (Rows ι ω))) gap := by
  rw [Fintype.card_congr (rows (ι := ι) (ω := ω))]
  exact UniversalGap.transport (P := P) (σ := PairedModel.flip)
    rows (full_gap (k := k) p β t d ht hm hg hd)
    (fun i j ↦ iff_of_true (hp i j) trivial) rows_flip

theorem row_triangular
    (hc : 2 * (∑ i, d i * sizeAt (rowPattern β) (rowChart p β false k (t i))) ≤
      2 * (deg * realLoss (rowPattern (ω := ω) β) PairedModel.flip) + main) :
    UniversalGap (rowPattern β) PairedModel.flip (fun i ↦ rowChart p β false k (t i))
      d deg main gap := by
  simp only [row_size, row_loss] at hc
  exact UniversalGap.transport (P := rowPattern (ω := ω) β) (σ := PairedModel.flip)
    rows (triangular_gap (k := k) p β t d ht hm hg hd hc)
    (fun _ _ ↦ Iff.rfl) rows_flip

end BUFM.SectionTen

end
end


-- Positive.SparseCount
section




/-! # Counting the retained matrix coordinates -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM GeneralBUFM.Node
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000


open Ordinary
variable {I k : Type u} [Fintype I] [DecidableEq I] [Field k] {Q : I → I → Prop}
open scoped Classical

def from_kept (hq : Reflexive Q) (G : Chart I k) :
    Sparse.Keep (rankOf G.idx) Q ⊕ I → Cells (upperPart Q G) :=
  Sum.elim (fun x ↦ ⟨x.val.val,x.property,le_of_lt (show
    G.idx x.val.val.1 < G.idx x.val.val.2 from x.val.property)⟩)
    (fun i ↦ ⟨(i,i),hq i,le_rfl⟩)

theorem from_kept_bijective (hq : Reflexive Q) (G : Chart I k) :
    Function.Bijective (from_kept hq G) := by
  constructor
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (congrArg (fun z : Cells (upperPart Q G) ↦ z.val) h)))
    · have he : i.val.val = (j,j) := congrArg Subtype.val h
      have hlt := i.val.property
      rw [he] at hlt
      exact (lt_irrefl _ hlt).elim
    · have he : j.val.val = (i,i) := congrArg Subtype.val h.symm
      have hlt := j.val.property
      rw [he] at hlt
      exact (lt_irrefl _ hlt).elim
    · exact congrArg Sum.inr (congrArg (fun z ↦ z.val.1) h)
  rintro ⟨⟨i,j⟩,hp,hle⟩
  change G.idx i ≤ G.idx j at hle
  rcases hle.eq_or_lt with he|hl
  · have : i = j := G.idx.injective he
    subst j
    exact ⟨.inr i,rfl⟩
  exact ⟨.inl ⟨⟨(i,j),hl⟩,hp⟩,rfl⟩

theorem sparse_count (hq : Reflexive Q) (G : Chart I k) :
    Sparse.count (rankOf G.idx) Q = sizeAt Q G := by
  rw [Sparse.count,← Fintype.card_sum,← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.ofBijective _ (from_kept_bijective hq G))

end BUFM.SectionTen

end
end
