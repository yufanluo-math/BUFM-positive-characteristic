import CoreBatch00263
import CoreBatch00101
import BUFM.FineSides
import Positive.GenericDual
import BUFM.PositivePlan
import BUFM.Subpattern
import CoreBatch00251
import CoreBatch00264
import BUFM.BlockDivision
import BUFM.PairedReduction
import CoreBatch00122


-- BUFM.OddHalves
section



/-! # Coarse blocks below the two halves and the transitive action on fine blocks -/
noncomputable section
namespace BUFM.Flags
open Matrix Pattern Polar Ordinary
universe u
variable {ι J k : Type u} [Fintype ι] [DecidableEq ι] [Field k]
    {C P : ι → ι → Prop} {l : ι → Bool}

open Primes.Marking
variable {Z R : Type u} [Group Z] [CommRing R] {d : Symmetry P Z} {e : Symmetry C Z}
    {z : Z} {μ : Z →* Rˣ}


structure OddHalves (d : Symmetry P Z) (e : Symmetry C Z) (l : ι → Bool) : Prop where
  compatible : Refines d e
  equiv : Symmetric C
  halves : ∀ i j, C i j → l i = l j
  stays : ∀ x, d.δ x = 1 → ∀ i, l (d.π x i) = l i
  switches : ∀ x, d.δ x = -1 → ∀ i, l (d.π x i) ≠ l i
  moves : ∀ i j, l i = l j → ∃ x, d.δ x = 1 ∧ P (d.π x i) j

namespace OddHalves
def sign (l : ι → Bool) (i : ι) : ℤ := if l i then 1 else -1
variable (h : OddHalves d e l)
include h
omit [Fintype ι] [DecidableEq ι] in
theorem block_sign (μ : Z →* Rˣ) : BlockSides e μ (sign l) := by
  refine ⟨fun i j he _ ↦ by rw [sign,sign,h.halves i j he],?_,?_,?_⟩
  · intro x i
    rw [← h.compatible.permutation,← h.compatible.sign]
    rcases CompactSupport.sign_cases d.δ x with h₁|h₁
    · rw [sign,sign,h.stays x h₁,h₁,one_mul]
    have ht := h.switches x h₁ i
    cases hi : l i <;> cases hj : l (d.π x i) <;> simp [sign,hi,hj,h₁] at ht ⊢
  · intro i j hi
    unfold sign at hi
    split at hi <;> omega
  intro i hi
  unfold sign at hi
  split at hi <;> omega

omit [Fintype ι] [DecidableEq ι] in
theorem orbits (hz : z*z = 1) (hδ : d.δ z = -1) (hs : Symmetric P) :
    HalfOrbits (Pairing.entire d) z l C P := by
  refine ⟨hz,hδ,h.switches z hδ,e.order,?_,h.compatible.le,fun _ _ h ↦ hs h,h.moves⟩
  intro x hx i j hc
  change C (d.π x i) (d.π x j)
  rw [h.compatible.permutation]
  exact (e.pos x (by rw [← h.compatible.sign]; exact hx) i j).mp hc

omit [Fintype ι] [DecidableEq ι] in
theorem covers [Nonempty ι] (hδ : d.δ z = -1) (b : Bool) : ∃ i, l i = b := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h₀ := h.switches z hδ i
  by_cases hi : l i = b
  · exact ⟨i,hi⟩
  exact ⟨d.π z i,by cases hl : l i <;> cases hm : l (d.π z i) <;> cases b <;>
    simp [hl,hm] at h₀ hi ⊢⟩

end OddHalves

end BUFM.Flags

end
end


-- Positive.PairSides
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
variable [IsLocalRing R] [Finite (ResidueField R)] [IsDomain R]
    (L : RichDual M H τ) (E : Multiplier H τ η O)

open Flags

def half : Rows ι O → Bool
  | .inl _ => true
  | _ => false

omit [Fintype O] [DecidableEq O] in
theorem two_sides [IsEmpty O] :
    OddHalves (fineShape L η O) (coarseShape L η O) half := by
  refine ⟨refinement L,fun _ _ ↦ (parts_equiv L.coarse_eq).symm,?_,?_,?_,?_⟩
  · rintro (i|o|i) (j|q|j) <;> simp [parts,half]
  · intro x hx i
    change half (actions O (moves L η) x i) = _
    rw [pos_act hx]
    rcases i with i|o|i <;> rfl
  · intro x hx i
    change half (actions O (moves L η) x i) ≠ _
    rw [neg_act hx]
    rcases i with i|o|i
    · exact Bool.false_ne_true
    · exact isEmptyElim o
    exact Ne.symm Bool.false_ne_true
  rintro (i|o|i) (j|q|j) he
  all_goals first | exact isEmptyElim o | exact isEmptyElim q | contradiction | skip
  all_goals
    obtain ⟨g,hg⟩ := L.special.transitive i j
    refine ⟨(label L η g,1),rfl,?_⟩
    exact hg

def direction : Rows ι O → ℤ
  | .inl _ => 1
  | .inr (.inl _) => 0
  | .inr (.inr _) => -1

omit [Fintype O] [DecidableEq O] in
include E in
theorem three_sides [Subsingleton O] :
    Sides (fineShape L η O) (over L η (residue R)) direction := by
  constructor
  · rintro (i|o|i) (j|q|j) <;> simp [parts,direction]
  · intro x i
    change direction (actions O (moves L η) x i) = sign _ x * _
    rcases Int.units_eq_one_or x.2 with h|h
    · have he : sign _ x = 1 := congrArg Units.val h
      rw [pos_act he,he,one_mul]
      rcases i with i|o|i <;> rfl
    have he : sign _ x = -1 := congrArg Units.val h
    rw [neg_act he,he,neg_one_mul]
    rcases i with i|o|i <;> rfl
  · rintro (i|o|i) (j|q|j) <;> simp [direction]
    exact Subsingleton.elim _ _
  rintro (i|o|i) h ⟨x,s⟩ <;> try simp [direction] at h
  obtain ⟨g,rfl⟩ := (coordinates L η).rangeRestrict_surjective x
  change Units.map (residue R).toMonoidHom (η g) = 1
  rw [E.middle o,map_one]

end Whole
end BUFM.Reduction

end
end


-- Positive.ExtendSides
section




/-! # Extension of the symmetry to the ordered blocks -/
noncomputable section
namespace BUFM.Polar.Sides
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {I Z R : Type u} [Group Z] [CommRing R] {P Q : I → I → Prop}
    {d : Symmetry P Z} {ν : Z →* Rˣ} {s : I → ℤ}

def enlarge (hs : Sides d ν s) (ho : Pattern.Order Q)
    (h : ∀ i j, Q i j ↔ P i j ∨ s j < s i) : Symmetry Q Z where
  order := ho
  δ := d.δ
  π := d.π
  pos z hz i j := by
    rw [h,h,d.pos z hz,hs.action,hs.action,hz,one_mul,one_mul]
  neg z hz i j := by
    rw [h,h,d.neg z hz,hs.action,hs.action,hz,neg_one_mul,neg_one_mul,neg_lt_neg_iff]

variable (hs : Sides d ν s) (ho : Pattern.Order Q)
    (h : ∀ i j, Q i j ↔ P i j ∨ s j < s i)

theorem refine_enlarge : Refines d (hs.enlarge ho h) :=
  ⟨fun i j hp ↦ (h i j).mpr (.inl hp), rfl, rfl⟩

theorem blocks_enlarge : Primes.Marking.BlockSides (hs.enlarge ho h) ν s := by
  refine ⟨?_,hs.action,hs.middle,hs.char⟩
  intro i j hu hv
  rcases (h i j).mp hu with hx|hx
  · exact hs.constant i j hx
  rcases (h j i).mp hv with hy|hy
  · exact (hs.constant j i hy).symm
  exact (lt_asymm hx hy).elim

theorem mapped {K : Type u} [CommRing K] (f : R →+* K) (hs : Sides d ν s) :
    Sides d (induced f ν) s :=
  ⟨hs.constant,hs.action,hs.middle,fun i hi x ↦ by
    change Units.map f.toMonoidHom (ν x) = 1
    rw [hs.char i hi x, map_one]⟩
end BUFM.Polar.Sides

end
end


-- Positive.RowsSides
section



/-! # Symmetries for the two choices of the paired flags -/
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

open Whole
variable {P : ι → ι → Prop}

omit [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [DecidableEq κ] in
theorem split_rows (hp : ∀ i j, P i j ↔ β i = β j) (i j : Rows ι ω) :
    rowPattern β i j ↔ parts P i j ∨ Whole.direction j < Whole.direction i := by
  rcases i with i|o|i <;> rcases j with j|q|j <;>
    simp [rowPattern,rows,tri,parts,hp,Whole.direction]
  exact Subsingleton.elim _ _

omit [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [DecidableEq κ] [Subsingleton ω] in
theorem split_parts (hp : ∀ i j, P i j ↔ β i = β j) :
    parts (O := ω) P = fieldParts β := by
  have e : P = (fun i j ↦ β i = β j) := funext fun i ↦ funext fun j ↦ propext (hp i j)
  rw [e]
  rfl

theorem lower_on (hp : ∀ i j, P i j ↔ β i = β j) (a : Option (Tag ι ω)) :
    Pattern.On (parts P) (rowChart p β false k a).U.val := by
  rw [split_parts β hp]
  exact parts_on p β a

end BUFM.SectionTen

end
end


-- Positive.RowBudget
section



/-! # The triangle bound in the global deformation problem -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM GeneralBUFM.Node
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {ι ω κ k L T : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [DecidableEq κ] [Field k] [Field L]

variable [Subsingleton ω] (o : Order ι) (β : ι → κ) (full : Bool)

open Reduction Reduction.PairedModel Lattice

open Primes Primes.Catalogue
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {O : Type u} [CommRing O] {U : Catalogue S T} [Fintype T]
    {X : FullSpace U p b (Rows ι ω) O} (t : T → Option (Tag ι ω))
    {gap deg : ℕ}

def pairedSlice (X : FullSpace U p b (Rows ι ω) O) :
    X.Slice (rowPattern β) := ⟨row_order β, Finset.univ⟩

theorem row_budget [Finite k] (ht : Thick β) (hm : Mass t X.deg)
    (hg : (gap : ℤ) ≤ 2 * weight t X.deg none) (hd : ∑ i, X.deg i = deg)
    (ho : ∀ i : X.t, X.idx i = (rowChart o β true k (t i)).idx) :
    ∃ m : ℕ,
      UniversalGap (rowPattern β) PairedModel.flip (fun i ↦ rowChart o β false k (t i))
        X.deg deg m gap ∧
      m + 2 * (deg * realLoss (rowPattern (ω := ω) β) PairedModel.flip) ≤
        2 * (pairedSlice β X).mass := by
  exact FullSpace.Slice.provides (D := pairedSlice β X) (G := fun i ↦ rowChart o β false k (t i))
    (fun i ↦ Finset.mem_univ i) ho hd (fun i ↦ row_lower o β (t i))
    (fun _ ↦ row_triangular o β t X.deg ht hm hg hd)

end BUFM.SectionTen

end
end


-- Positive.MovingBlocks
section



/-! # All local blocks move at the first specialization -/
noncomputable section
namespace BUFM.Primes.Catalogue.FullSpace
open Matrix Pattern Polar IsLocalRing Flags SectionTen
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Z : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [Group Z]
    {L : Catalogue S T} {P : ι → ι → Prop} {d : Symmetry P Z} {X : FullSpace L p b ι O}

def distinctBlocks (h : Equivalence P) : Setoid ι := ⟨P,h⟩

def blockRepresentative (h : Equivalence P) (i : ι) :=
  (Quotient.mk (distinctBlocks h) i).out

omit [Fintype ι] [DecidableEq ι] in
theorem same_representative (h : Equivalence P) (i j : ι) :
    blockRepresentative h i = blockRepresentative h j ↔ P i j := by
  constructor
  · intro he
    apply @Quotient.exact _ (distinctBlocks h)
    exact (Quotient.out_eq _).symm.trans ((congrArg (Quotient.mk (distinctBlocks h)) he).trans
      (Quotient.out_eq _))
  exact fun he ↦ congrArg Quotient.out (@Quotient.sound _ (distinctBlocks h) i j he)

def mobileDivision (X : FullSpace L p b ι O) (h : Equivalence P) : X.Division P ι where
  order := ⟨h.refl,h.trans⟩
  mov := Finset.univ
  label _ := blockRepresentative h
  inside _ i j he _ := (same_representative h i j).mp he

end BUFM.Primes.Catalogue.FullSpace

end
end


-- Positive.TwoFlags
section


/-! # Two choices of bases on the same ordered set of rows -/
noncomputable section
namespace BUFM.Primes.Catalogue.FullSpace
open Matrix Pattern Polar IsLocalRing Flags SectionTen
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Z : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [Group Z]
    {L : Catalogue S T} {P : ι → ι → Prop} {d : Symmetry P Z} {X : FullSpace L p b ι O}

variable [IsLocalRing O] [Fintype T]

structure TwoFlags (d : Symmetry P Z) (X : FullSpace L p b ι O)
    (χ : Z →* Oˣ) (σ : Equiv.Perm ι) (G : T → Chart ι (ResidueField O)) (gap : ℕ) where
  same : Equivalence P
  side : ι → ℤ
  signs : Sides d χ side
  Q : ι → ι → Prop
  slice : X.Slice Q
  move : ∀ i : X.t, i ∈ slice.mov
  parts : ∀ i j, Q i j ↔ P i j ∨ side j < side i
  first : T → Chart ι (ResidueField O)
  positions : ∀ i : X.t, X.idx i = (first i).idx
  start : ∀ i : X.t, On P (first i).U.val
  final : ∀ i : X.t, On Q (G i).U.val
  budget : ∃ m, UniversalGap Q σ first X.deg (Fintype.card L.real.W) m gap ∧
    m + 2 * (Fintype.card L.real.W * realLoss Q σ) ≤ 2 * slice.mass

variable {χ : Z →* Oˣ} {σ : Equiv.Perm ι} {G : T → Chart ι (ResidueField O)} {gap : ℕ}
    (F : TwoFlags d X χ σ G gap)

abbrev TwoFlags.coarse (F : TwoFlags d X χ σ G gap) := mobileDivision X F.same

abbrev TwoFlags.triangle (F : TwoFlags d X χ σ G gap) :=
  F.signs.enlarge F.slice.order F.parts

theorem TwoFlags.refines : Refines d F.triangle :=
  F.signs.refine_enlarge F.slice.order F.parts

theorem TwoFlags.ordered :
    Marking.BlockSides F.triangle (induced (residue O) χ) F.side :=
  (F.signs.mapped (residue O)).blocks_enlarge F.slice.order F.parts

end BUFM.Primes.Catalogue.FullSpace

end
end


-- Positive.RowFlags
section


/-! # The two global families of paired flags -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM GeneralBUFM.Node
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {ι ω κ k L T : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [DecidableEq κ] [Field k] [Field L]

variable [Subsingleton ω] (o : Order ι) (β : ι → κ) (full : Bool)

open Reduction Reduction.PairedModel Lattice

open Primes Primes.Catalogue
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {O : Type u} [CommRing O] {U : Catalogue S T} [Fintype T]
    {X : FullSpace U p b (Rows ι ω) O} (t : T → Option (Tag ι ω))
    {gap deg : ℕ}

open Primes.Catalogue.FullSpace
variable {P : ι → ι → Prop} {Z : Type u} [Group Z]
    {d : Symmetry (parts (O := ω) P) Z} {χ : Z →* Oˣ}
    [IsLocalRing O] [Finite (ResidueField O)]

def row_flags (hp : ∀ i j, P i j ↔ β i = β j) (hs : Sides d χ Whole.direction)
    (ht : Thick β) (hm : Mass t X.deg)
    (hg : (gap : ℤ) ≤ 2 * weight t X.deg none)
    (hd : ∑ i, X.deg i = Fintype.card U.real.W)
    (ho : ∀ i : X.t, X.idx i = (rowChart o β true (ResidueField O) (t i)).idx) :
    TwoFlags d X χ PairedModel.flip (fun i ↦ rowChart o β true (ResidueField O) (t i)) gap where
  same := parts_equiv ⟨fun i ↦ (hp i i).mpr rfl,
    fun {i j} h ↦ (hp j i).mpr ((hp _ _).mp h).symm,
    fun {i j l} h r ↦ (hp i l).mpr (((hp i j).mp h).trans ((hp _ _).mp r))⟩
  side := Whole.direction
  signs := hs
  Q := rowPattern β
  slice := pairedSlice β X
  move := fun i ↦ Finset.mem_univ i
  parts := split_rows β hp
  first := fun i ↦ rowChart o β false (ResidueField O) (t i)
  positions := ho
  start := fun i ↦ lower_on o β hp (t i)
  final := fun i ↦ row_on o β true (t i)
  budget := row_budget o β t ht hm hg hd ho

end BUFM.SectionTen

end
end


-- BUFM.PairSides
section



set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {τ : G ≃* G}
    {ι : Type u} {O : Type u} {R : Type u} [CommRing R]
set_option maxHeartbeats 800000

namespace PairedModel
variable [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {M : G →* Matrix ι ι R} {η : G →* Rˣ}

open HalfAction Polar
variable [IsLocalRing R] [Finite (ResidueField R)] [IsDomain R]
    (L : DualHalf M H τ) (E : Multiplier H τ η O)

open Flags

def half : Rows ι O → Bool
  | .inl _ => true
  | _ => false

omit [Fintype O] [DecidableEq O] in
theorem two_sides [IsEmpty O] :
    OddHalves (fineShape L η O) (coarseShape L η O) half := by
  refine ⟨refinement L,fun _ _ ↦ (parts_equiv L.coarse_eq).symm,?_,?_,?_,?_⟩
  · rintro (i|o|i) (j|q|j) <;> simp [parts,half]
  · intro x hx i
    change half (actions O (moves L η) x i) = _
    rw [pos_act hx]
    rcases i with i|o|i <;> rfl
  · intro x hx i
    change half (actions O (moves L η) x i) ≠ _
    rw [neg_act hx]
    rcases i with i|o|i
    · exact Bool.false_ne_true
    · exact isEmptyElim o
    exact Ne.symm Bool.false_ne_true
  rintro (i|o|i) (j|q|j) he
  all_goals first | exact isEmptyElim o | exact isEmptyElim q | contradiction | skip
  all_goals
    obtain ⟨g,hg⟩ := L.special.transitive i j
    refine ⟨(label L η g,1),rfl,?_⟩
    exact hg

def direction : Rows ι O → ℤ
  | .inl _ => 1
  | .inr (.inl _) => 0
  | .inr (.inr _) => -1

omit [Fintype O] [DecidableEq O] [IsDomain R] in
include E in
theorem three_sides [Subsingleton O] :
    Sides (fineShape L η O) (over L η (residue R)) direction := by
  constructor
  · rintro (i|o|i) (j|q|j) <;> simp [parts,direction]
  · intro x i
    change direction (actions O (moves L η) x i) = sign _ x * _
    rcases Int.units_eq_one_or x.2 with h|h
    · have he : sign _ x = 1 := congrArg Units.val h
      rw [pos_act he,he,one_mul]
      rcases i with i|o|i <;> rfl
    have he : sign _ x = -1 := congrArg Units.val h
    rw [neg_act he,he,neg_one_mul]
    rcases i with i|o|i <;> rfl
  · rintro (i|o|i) (j|q|j) <;> simp [direction]
    exact Subsingleton.elim _ _
  rintro (i|o|i) h ⟨x,s⟩ <;> try simp [direction] at h
  obtain ⟨g,rfl⟩ := (coordinates L η).rangeRestrict_surjective x
  change Units.map (residue R).toMonoidHom (η g) = 1
  rw [E.middle o,map_one]

end PairedModel
end BUFM.Reduction

end
end


-- BUFM.Quartering
section


/-! # Four copies of one list of degrees -/
noncomputable section
namespace BUFM.Flags
open Matrix Pattern Polar Ordinary
universe u
variable {ι J k : Type u} [Fintype ι] [DecidableEq ι] [Field k]
    {C P : ι → ι → Prop} {l : ι → Bool}

open Primes.Marking
variable {Z R : Type u} [Group Z] [CommRing R] {d : Symmetry P Z} {e : Symmetry C Z}
    {z : Z} {μ : Z →* Rˣ}

variable {T V B : Type u} [Fintype T] [Fintype V] [Fintype B] {D₀ : T → ℕ}


structure Quartering (D₀ : T → ℕ) (V B : Type u) where
  loc : (V ⊕ V ⊕ V ⊕ V ⊕ B) ≃ T
  right : ∀ v, D₀ (loc (.inr (.inl v))) = D₀ (loc (.inl v))
  move : ∀ v, D₀ (loc (.inr (.inr (.inl v)))) = D₀ (loc (.inl v))
  flip : ∀ v, D₀ (loc (.inr (.inr (.inr (.inl v))))) = D₀ (loc (.inl v))
  old : ∀ b, D₀ (loc (.inr (.inr (.inr (.inr b))))) = 0

namespace Quartering
variable (M : Quartering D₀ V B)

abbrev r (v : V) := D₀ (M.loc (.inl v))

def fixed (v : V) (b : Bool) := M.loc (if b then .inl v else .inr (.inl v))
def moving (v : V) (b : Bool) :=
  M.loc (if b then .inr (.inr (.inl v)) else .inr (.inr (.inr (.inl v))))
def mobile (t : T) : Bool :=
  Sum.elim (fun _ ↦ false) (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) (M.loc.symm t)

def side (t : T) : Bool :=
  Sum.elim (fun _ ↦ true) (Sum.elim (fun _ ↦ false)
    (Sum.elim (fun _ ↦ true) (fun _ ↦ false))) (M.loc.symm t)

omit [Fintype T] [Fintype V] [Fintype B] in
theorem fixed_info (v : V) (b : Bool) :
    M.mobile (M.fixed v b) = false ∧ M.side (M.fixed v b) = b := by
  cases b <;> simp [fixed,side,mobile]

omit [Fintype T] [Fintype V] [Fintype B] in
theorem moving_info (v : V) (b : Bool) :
    M.mobile (M.moving v b) = true ∧ M.side (M.moving v b) = b := by
  cases b <;> simp [moving,side,mobile]

omit [Fintype T] [Fintype V] [Fintype B] in
theorem dichotomy (t : T) (ht : D₀ t ≠ 0) :
    (∃ v b, M.fixed v b = t) ∨ (∃ v b, M.moving v b = t) := by
  obtain ⟨v,rfl⟩ := M.loc.surjective t
  rcases v with a|a|a|a|a
  · exact Or.inl ⟨a,true,rfl⟩
  · exact Or.inl ⟨a,false,rfl⟩
  · exact Or.inr ⟨a,true,rfl⟩
  · exact Or.inr ⟨a,false,rfl⟩
  exact (ht (M.old a)).elim


end Quartering
end BUFM.Flags

end
end


-- Positive.FlagTypes
section


/-! # Sizes of the list of paired flag types and its padding -/
noncomputable section
namespace BUFM.SectionTen
open GeneralBUFM GeneralBUFM.Node Lattice Reduction Reduction.PairedModel
universe u v w
set_option maxHeartbeats 1200000

variable {ι ω T U V : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {r n a : ℕ}

def tagEquiv (ι ω : Type u) : Tag ι ω ≃ Bool ⊕ ι × ι ⊕ ι × ι ⊕ ω where
  toFun
    | .plain f => .inl f
    | .inner i j => .inr (.inl (i,j))
    | .cross i j => .inr (.inr (.inl (i,j)))
    | .middle o => .inr (.inr (.inr o))
  invFun
    | .inl f => .plain f
    | .inr (.inl (i,j)) => .inner i j
    | .inr (.inr (.inl (i,j))) => .cross i j
    | .inr (.inr (.inr o)) => .middle o
  left_inv := by intro i; cases i <;> rfl
  right_inv := by rintro (f|⟨i,j⟩|⟨i,j⟩|o) <;> rfl

omit [DecidableEq ι] [DecidableEq ω] in
theorem card_tag (ι ω : Type u) [Fintype ι] [Fintype ω] :
    Fintype.card (Tag ι ω) = 2 + 2 * Fintype.card ι ^ 2 + Fintype.card ω := by
  rw [Fintype.card_congr (tagEquiv ι ω)]
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  ring

abbrev copies (ι ω : Type u) [Fintype ι] [Fintype ω] := Fintype.card (Node ι ω)^2 + 1
abbrev required (ι ω : Type u) [Fintype ι] [Fintype ω] :=
  Fintype.card (Tag ι ω) * copies ι ω + 1

theorem exists_exponent (ι ω : Type u) [Fintype ι] [Fintype ω] :
    ∃ a : ℕ, 2 ≤ a ∧ required ι ω ≤ 2^a := by
  let a := required ι ω + 2
  exact ⟨a,Nat.le_add_left _ _,le_trans (Nat.le_add_right _ _) (Nat.lt_two_pow_self (n := a)).le⟩

abbrev Groups (ι ω : Type u) [Fintype ι] [Fintype ω] (n : ℕ) :=
  Option (Tag ι ω × Fin (copies ι ω)) ⊕ Fin (n - required ι ω)

def assign (ι ω : Type u) [Fintype ι] [Fintype ω] (n : ℕ) :
    Groups ι ω n → Option (Tag ι ω) :=
  Sum.elim (Option.map Prod.fst) (fun _ ↦ some (.plain true))

def numbering (h : required ι ω ≤ n) : Fin n ≃ Groups ι ω n :=
  Fintype.equivOfCardEq (by
    simp only [Groups,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,Fintype.card_prod]
    exact (Nat.add_sub_of_le h).symm)

end BUFM.SectionTen

end
end


-- BUFM.QuartetFlags
section


/-! # From the fixed integral flags to a full flag estimate at odd primes -/
noncomputable section
namespace BUFM.Flags
open Matrix Pattern Polar Ordinary
universe u
variable {ι J k : Type u} [Fintype ι] [DecidableEq ι] [Field k]
    {C P : ι → ι → Prop} {l : ι → Bool}

open Primes.Marking
variable {Z R : Type u} [Group Z] [CommRing R] {d : Symmetry P Z} {e : Symmetry C Z}
    {z : Z} {μ : Z →* Rˣ}

variable {T V B : Type u} [Fintype T] [Fintype V] [Fintype B] {D₀ : T → ℕ}

namespace Quartering
variable (M : Quartering D₀ V B) (h : OddHalves d e l)
    (F : T → Chart ι k) (a : ∀ b, HalfOrder l b)


def charts (C : ι → ι → Prop) (t : T) :=
  if M.mobile t then (a (M.side t)).moving C k else F t

structure Fixed (M : Quartering D₀ V B) (l : ι → Bool) (C : ι → ι → Prop)
    (F : T → Chart ι k) : Prop where
  order : ∀ v b, Concatenated l b (F (M.fixed v b))
  first : ∀ v b, FixedHead l C b (F (M.fixed v b))

def four (h : OddHalves d e l) (hf : M.Fixed l C F) (v : V) : Quartet l C P k where
  fixed b := F (M.fixed v b)
  moving b := (a b).moving C k
  fixed_order := hf.order v
  moving_order b := (a b).concat e.order.refl h.halves
  fhead := hf.first v
  mhead b := (a b).head h.equiv d.order.refl

def sites (h : OddHalves d e l) (hf : M.Fixed l C F) :
    QuartetSites (M.charts F a C) D₀ (M.four F a h hf) M.r B where
  loc := M.loc
  left v := ⟨if_neg (by simp [mobile]),rfl⟩
  right v := ⟨if_neg (by simp [mobile]),M.right v⟩
  move v := ⟨by
    change M.charts F a C (M.moving v true) = (a true).moving C k
    rw [charts,if_pos (M.moving_info v true).1,(M.moving_info v true).2],M.move v⟩
  flip v := ⟨by
    change M.charts F a C (M.moving v false) = (a false).moving C k
    rw [charts,if_pos (M.moving_info v false).1,(M.moving_info v false).2],M.flip v⟩
  old := M.old

theorem estimate {deg : ℕ} (h : OddHalves d e l) (hf : M.Fixed l C F)
    (hz : z*z = 1) (hδ : d.δ z = -1) (hs : Symmetric P) (hd : deg = ∑ i, D₀ i) :
    FlagInequality (Pairing.entire d) z P (M.charts F a C) D₀ deg (2*(deg*Fintype.card ι)) deg :=
  (M.sites F a h hf).inequality (h.orbits hz hδ hs) hd


end Quartering
end BUFM.Flags

end
end


-- Positive.FlagMass
section


/-! # A simultaneous allocation of places to both incidence schemes -/
noncomputable section
namespace BUFM.SectionTen
open GeneralBUFM GeneralBUFM.Node Lattice Reduction Reduction.PairedModel
universe u v w
set_option maxHeartbeats 1200000

variable {ι ω T : Type u} {U V : Type*} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {r n a : ℕ}

variable {d : T → ℕ} [Fintype U] [DecidableEq U] [DecidableEq V]

theorem uniform_allocation (q : T → U) (w : ℕ)
    (hw : ∀ j, weight q d j = w) (f : U → V) (v : V) :
    weight (f ∘ q) d v = ∑ i : U, if f i = v then (w : ℤ) else 0 := by
  have he := regroup q d (fun i ↦ if f i = v then 1 else 0)
  simp only [hw,mul_ite,mul_one,mul_zero] at he
  rw [weight,Finset.sum_filter]
  exact he

def distribute (h : required ι ω ≤ n) (q : T → Fin n) :=
  assign ι ω n ∘ numbering h ∘ q

theorem weight_distribute (h : required ι ω ≤ n) (q : T → Fin n) (w : ℕ)
    (hw : ∀ j, weight q d j = w) (v : Option (Tag ι ω)) :
    weight (distribute h q) d v =
      (if none = v then (w : ℤ) else 0) +
      (∑ i : Tag ι ω, ∑ _ : Fin (copies ι ω), if some i = v then (w : ℤ) else 0) +
      ∑ _ : Fin (n - required ι ω), if some (.plain true) = v then (w : ℤ) else 0 := by
  change weight ((assign ι ω n ∘ numbering h) ∘ q) d v = _
  rw [uniform_allocation q w hw,← Equiv.sum_comp (numbering h).symm]
  simp only [Function.comp_apply,Equiv.apply_symm_apply]
  rw [Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_prod_type]
  rfl

theorem distributes_mass (h : required ι ω ≤ n) (q : T → Fin n) (w : ℕ)
    (hw : ∀ j, weight q d j = w) :
    Mass (distribute h q) d ∧ weight (distribute h q) d none = w := by
  have he := weight_distribute h q w hw
  have h₀ : weight (distribute h q) d none = w := by simp [he]
  refine ⟨fun i ↦ ?_,h₀⟩
  rw [h₀,he]
  simp only [reduceCtorEq,↓reduceIte,zero_add,Option.some.injEq]
  have hl : ∑ t : Tag ι ω, ∑ _ : Fin (copies ι ω), (if t = i then (w : ℤ) else 0) =
      (w : ℤ) * ((Fintype.card (Node ι ω) : ℤ)^2 + 1) := by
    rw [Finset.sum_comm]
    simp [copies,mul_comm]
  rw [hl]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by split <;> simp)

end BUFM.SectionTen

end
end


-- Positive.DegreeCopies
section


/-! # Local degrees repeated by splitting in the totally real tower -/
noncomputable section
namespace BUFM.SectionTen
open GeneralBUFM GeneralBUFM.Node Lattice Reduction Reduction.PairedModel
universe u v w
set_option maxHeartbeats 1200000

variable {ι ω T : Type u} {U V : Type*} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {r n a : ℕ}

variable [Fintype U] [Fintype V]

def copyLabel (e : Fin (n+1) × U ⊕ V ≃ T) (i : T) : Fin (n+1) :=
  Sum.elim Prod.fst (fun _ ↦ 0) (e.symm i)

theorem same_weight (e : Fin (n+1) × U ⊕ V ≃ T) (d : T → ℕ) (r : U → ℕ)
    (hp : ∀ j i, d (e (.inl (j,i))) = r i) (hz : ∀ i, d (e (.inr i)) = 0) (j : Fin (n+1)) :
    weight (copyLabel e) d j = ↑(∑ i, r i) := by
  rw [weight,Finset.sum_filter,← Equiv.sum_comp e,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [copyLabel,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,hp,hz,Nat.cast_zero,
    ite_self,Finset.sum_const_zero,add_zero]
  rw [Finset.sum_comm]
  simp

theorem total_degrees (e : Fin (n+1) × U ⊕ V ≃ T) (d : T → ℕ) (r : U → ℕ)
    (hp : ∀ j i, d (e (.inl (j,i))) = r i) (hz : ∀ i, d (e (.inr i)) = 0) :
    (∑ i, d i) = (n+1) * ∑ i, r i := by
  rw [← Equiv.sum_comp e,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [hp,hz]

def threshold (N s : ℕ) := 10 * (s+1) * N^4 + N^2 + 3

theorem allocation_of_copies (hn : required ι ω ≤ n+1)
    (e : Fin (n+1) × U ⊕ V ≃ T) (d : T → ℕ) (r : U → ℕ)
    (hp : ∀ j i, d (e (.inl (j,i))) = r i) (hz : ∀ i, d (e (.inr i)) = 0)
    (hb : (n+1) * threshold (Fintype.card (Rows ι ω)) (Fintype.card T) ≤ ∑ i, d i) :
    ∃ (t : T → Option (Tag ι ω)) (gap : ℕ),
      Mass t d ∧ (gap : ℤ) ≤ 2 * weight t d none ∧ Large (Rows ι ω) T gap := by
  rw [total_degrees e d r hp hz] at hb
  have hl := Nat.le_of_mul_le_mul_left hb (Nat.succ_pos n)
  obtain ⟨hm,h₀⟩ := distributes_mass hn _ _ (same_weight e d r hp hz)
  exact ⟨_, 2 * ∑ i, r i,hm,by rw [h₀];simp,Nat.mul_le_mul_left _ hl⟩

end BUFM.SectionTen

end
end


-- Positive.MiddleRows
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
variable [IsLocalRing R] [Finite (ResidueField R)] [IsDomain R]
    (L : RichDual M H τ) (E : Multiplier H τ η O)

open Flags

def rowLevel : PairedModel.Rows ι O → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

omit [DecidableEq ι] [DecidableEq O] [Fintype O] in
theorem edge_card : Nat.card {i : PairedModel.Rows ι O // rowLevel i = 0} = Fintype.card ι ∧
    Nat.card {i : PairedModel.Rows ι O // rowLevel i = 2} = Fintype.card ι := by
  let l : ι → {i : PairedModel.Rows ι O // rowLevel i = 0} := fun i ↦ ⟨left i,rfl⟩
  let r : ι → {i : PairedModel.Rows ι O // rowLevel i = 2} := fun i ↦ ⟨right i,rfl⟩
  have hl : Function.Bijective l := by
    refine ⟨fun _ _ e ↦ Sum.inl.inj (congrArg Subtype.val e),?_⟩
    rintro ⟨i|o|i,h⟩ <;> first | exact ⟨i,rfl⟩ | simp [rowLevel] at h
  have hr : Function.Bijective r := by
    refine ⟨fun _ _ e ↦ Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val e)),?_⟩
    rintro ⟨i|o|i,h⟩ <;> first | exact ⟨i,rfl⟩ | simp [rowLevel] at h
  rw [← Nat.card_eq_fintype_card]
  exact ⟨(Nat.card_congr (Equiv.ofBijective _ hl)).symm,
    (Nat.card_congr (Equiv.ofBijective _ hr)).symm⟩

variable [Unique O]

def layout {s : Equiv.Perm (PairedModel.Rows ι O)} (hs : s = PairedModel.flip) : Three s (Fintype.card ι) where
  level := rowLevel
  z := mid default
  middle := by
    rintro (i|o|i) <;> simp [rowLevel,mid]
    exact Subsingleton.elim _ _
  mirror := by
    rintro (i|o|i) <;> rw [hs] <;> rfl
  invol := by rw [hs];exact twice
  card := by simp [PairedModel.Rows,Fintype.card_sum]; omega
  left := edge_card.1
  right := edge_card.2

variable {s : Equiv.Perm (PairedModel.Rows ι O)} (hs : s = PairedModel.flip)
omit [DecidableEq ι] [DecidableEq O] in
theorem directions : (layout hs).sign = direction := by
  funext i
  rcases i with i|o|i <;> rfl

omit [DecidableEq O] in
include E in
theorem layout_sides :
    Sides (fineShape L η O) (over L η (residue R)) (layout hs).sign := by
  rw [directions]
  exact three_sides L E

omit [DecidableEq O] [DecidableEq ι] in
theorem horizontal_eq {P : ι → ι → Prop} (h : ∀ i j, P i j) :
    parts P = (layout hs).coarse := by
  funext i j
  apply propext
  change parts P i j ↔ rowLevel i = rowLevel j
  rcases i with i|o|i <;> rcases j with j|q|j <;> simp [parts,rowLevel,h]
  exact Subsingleton.elim _ _

end Whole
end BUFM.Reduction

end
end


-- Positive.OddLabelRange
section



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
open HalfAction
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : RichDual (P.model T) H τ) (E : Multiplier H τ η O)

variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

open Polar Avoidance
variable {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] {V' : FieldView A K}
    (B : CMStep j τ W V' X)
open Flags

include E in
omit [NumberField F] [Fintype O] [DecidableEq O] in
theorem label_lift (hH : H = (epsilon F p).ker.comap j)
    (x y : G) (h : epsilon F p (j x) = epsilon F p (j y)) :
    Whole.label L η x = Whole.label L η y := by
  have ht : x⁻¹*y ∈ H := by
    rw [hH,Subgroup.mem_comap,MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_inv,h,inv_mul_cancel]
  have hg := MonoidHom.mem_ker.mp (Whole.label_kernel L E.kernel ht)
  rwa [map_mul,map_inv,inv_mul_eq_one] at hg

theorem positive_labels (hH : H = (epsilon F p).ker.comap j)
    (hr : ∀ x, ∃ y, epsilon K p y = epsilon F p (j x)) (a : Whole.Labels L η) :
    ∃ y, tag (Whole.reduced L E B.source) (V'.emb y) = (a,1) := by
  obtain ⟨x,rfl⟩ := (Whole.coordinates L η).rangeRestrict_surjective a
  obtain ⟨y,hy⟩ := hr x
  have he : epsilon F p (j (B.source.part (V'.emb y))) = epsilon F p (j x) := by
    rw [(B.value y).2,FieldView.cyclotomic,hy]
  refine ⟨y,?_⟩
  change (Whole.reduced L E B.source (V'.emb y)).tag = _
  rw [Whole.tag_of,(B.value y).1,P.label_lift T L E hH _ _ he]

theorem all_labels (hH : H = (epsilon F p).ker.comap j)
    (hr : ∀ x, ∃ y, epsilon K p y = epsilon F p (j x)) :
    Function.Surjective (tag (Whole.reduced L E B.source)) := by
  rintro ⟨a,s⟩
  obtain ⟨y,hy⟩ := P.positive_labels T L E B hH hr a
  rcases Int.units_eq_one_or s with rfl|rfl
  · exact ⟨V'.emb y,hy⟩
  have hc : tag (Whole.reduced L E B.source) (arch X) = (1,-1) :=
    (Whole.at_involution L E B.source (B.arch_sign _) B.split.real).1
  exact ⟨V'.emb y * arch X,by rw [map_mul,hy,hc];simp⟩

end IsolatingPrime
end BUFM.PositiveBG

end
end
