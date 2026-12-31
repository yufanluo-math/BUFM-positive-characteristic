import CoreBatch00232
import CoreBatch00114
import BUFM.SymmetricCells
import BUFM.FullCount


-- Positive.FlagIndices
section



/-! # Realizing the ordered flag spaces by charts and units -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM GeneralBUFM.Node
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {ι ω κ k L T : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [DecidableEq κ] [Field k] [Field L]

section
variable {I : Type u} [Fintype I]

theorem ranked (r : I → ℕ) (h : Function.Injective r) :
    ∃ x : I ≃ Fin (Fintype.card I), ∀ i j, x i ≤ x j ↔ r i ≤ r j := by
  letI := LinearOrder.lift' r h
  let x := (Fintype.orderIsoFinOfCardEq I rfl).symm
  exact ⟨x.toEquiv,fun _ _ ↦ x.le_iff_le⟩

def ranking (r : I → ℕ) (h : Function.Injective r) := (ranked r h).choose

theorem ranking_le (r : I → ℕ) (h : Function.Injective r) (i j) :
    ranking r h i ≤ ranking r h j ↔ r i ≤ r j := (ranked r h).choose_spec i j

variable [DecidableEq I]

theorem elementary_map (f : k →+* L) (i j : I) :
    f.mapMatrix (E k i j) = E L i j := by
  ext a b
  simp [E_apply]

theorem step_map (f : k →+* L) (s : I → I) (i j : I) :
    f.mapMatrix (step k s i j) = step L s i j := by
  rw [step,step,map_sub,elementary_map,elementary_map]

def shear (k : Type u) [Field k] (s : I → I) (hs : Function.Involutive s)
    (i j : I) (h : Apart s i j) : GL I k :=
  ⟨1 + step k s i j,1 - step k s i j,h.right_inv hs,h.left_inv hs⟩

def lastShear (k : Type u) [Field k] (i j : I) (h : j ≠ i) : GL I k :=
  ⟨1 + E k i j,1 - E k i j,by rw [add_mul,one_mul,mul_sub,E_mul_ne h,mul_one]; abel,
    by rw [sub_mul,one_mul,mul_add,E_mul_ne h,mul_one]; abel⟩

end
end BUFM.SectionTen

end
end


-- Positive.SelectedFlags
section


/-! # The paired choices of triangular and full flags -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM GeneralBUFM.Node
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {ι ω κ k L T : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [DecidableEq κ] [Field k] [Field L]

variable [Subsingleton ω] (p : Order ι) (β : ι → κ) (full : Bool)

def orderAt : Option (Tag ι ω) → Node ι ω ≃ Fin (Fintype.card (Node ι ω))
  | none => ranking p.column p.column_inj
  | some (.plain f) => ranking (p.place f) (p.place_inj f)
  | some _ => ranking (p.place true) (p.place_inj true)

def basisAt (k : Type u) [Field k] : Option (Tag ι ω) → GL (Node ι ω) k
  | none => 1
  | some (.plain _) => 1
  | some (.inner i j) =>
      if h : i ≠ j ∧ β i = β j then shear k swap swap_swap (x i) (x j) (Order.inner_apart h.1)
      else 1
  | some (.cross i j) =>
      if h : full = true ∧ i ≠ j then shear k swap swap_swap (x i) (y j) (Order.cross_apart h.2)
      else 1
  | some (.middle o) =>
      if full then lastShear k (z o) (y p.last) (by simp) else 1

def selected (k : Type u) [Field k] (t : Option (Tag ι ω)) : Chart (Node ι ω) k :=
  ⟨basisAt p β full k t,orderAt p t⟩

omit [DecidableEq ι] [DecidableEq ω] in
theorem ranked_place (f : Bool) :
    positions L (fun a b ↦ ranking (p.place (ω := ω) f) (p.place_inj f) a ≤
      ranking (p.place f) (p.place_inj f) b) = p.base L f := by
  simp only [ranking_le]
  rfl

omit [DecidableEq ι] [DecidableEq ω] in
theorem ranked_column :
    positions L (fun a b ↦ ranking (p.column (ω := ω)) p.column_inj a ≤
      ranking p.column p.column_inj b) = p.rare L := by
  simp only [ranking_le]
  rfl

theorem idle (V : Submodule k (Mat k ι)) : twisted 1 1 V = V := by
  ext M
  simp [mem_twisted]

end BUFM.SectionTen

end
end


-- Positive.SelectedSpaces
section


/-! # Stabilizer subspaces commute with arbitrary residue embeddings -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM GeneralBUFM.Node
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {ι ω κ k L T : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [DecidableEq κ] [Field k] [Field L]

variable [Subsingleton ω] (p : Order ι) (β : ι → κ) (full : Bool)

theorem selected_space (f : k →+* L) (t : Option (Tag ι ω)) :
    stabilizer (selected p β full k t) f = Lattice.atFlag p β full L t := by
  have hunit : (1 : GL (Node ι ω) k).inv = 1 := rfl
  cases t with
  | none =>
    simp only [stabilizer,selected,basisAt,orderAt,Units.val_one,hunit,
      map_one,idle,ranked_column,Lattice.atFlag]
  | some t =>
    cases t with
    | plain b =>
      simp only [stabilizer,selected,basisAt,orderAt,Units.val_one,hunit,
        map_one,idle,ranked_place,Lattice.atFlag,Order.flag]
    | inner i j =>
      simp only [stabilizer,selected,basisAt,orderAt,ranked_place,Lattice.atFlag,Order.flag]
      split <;> simp only [hunit,Units.val_one,map_add,map_one,map_sub,shear,step_map,shifted,idle]
    | cross i j =>
      simp only [stabilizer,selected,basisAt,orderAt,ranked_place,Lattice.atFlag,Order.flag]
      split <;> simp only [hunit,Units.val_one,map_add,map_one,map_sub,shear,step_map,shifted,idle]
    | middle o =>
      simp only [stabilizer,selected,basisAt,orderAt,ranked_place,Lattice.atFlag,Order.flag]
      split <;> simp only [hunit,Units.val_one,map_add,map_one,map_sub,lastShear,elementary_map,lastMove,idle]

end BUFM.SectionTen

end
end


-- Positive.SelectedGap
section


/-! # The integrated strict gap in the concrete charts -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM GeneralBUFM.Node
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {ι ω κ k L T : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [DecidableEq κ] [Field k] [Field L]

variable [Subsingleton ω] (p : Order ι) (β : ι → κ) (full : Bool)

open Lattice
variable [Fintype T] (t : T → Option (Tag ι ω)) (d : T → ℕ)

def Mass (t : T → Option (Tag ι ω)) (d : T → ℕ) : Prop :=
  ∀ i, weight t d none * ((Fintype.card (Node ι ω) : ℤ)^2 + 1) ≤ weight t d (some i)

theorem selected_gap (ht : Thick β) (hm : Mass t d) (f : k →+* L)
    (V : Subalgebra L (Mat L (Node ι ω))) (hV : V.toSubmodule < ambient L β full) :
    (∑ i, (d i : ℤ) * net (skew L swap) V.toSubmodule
      (stabilizer (selected p β full k (t i)) f)) + weight t d none ≤
    ∑ i, (d i : ℤ) * net (skew L swap) (ambient L β full)
      (stabilizer (selected p β full k (t i)) f) := by
  simp only [selected_space,regroup_flags]
  exact p.flag_gap full ht _ _ (Finset.sum_nonneg fun _ _ ↦ Int.ofNat_nonneg _) hm hV
    (fun hx hy ↦ V.mul_mem hx hy)

end BUFM.SectionTen

end
end


-- Positive.GapBudget
section


/-! # Conversion of the signed flag budget to the dimension convention -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar SectionNine GeneralBUFM
universe u v w
set_option maxHeartbeats 1200000

variable {ι T k E F : Type u} [Fintype ι] [DecidableEq ι]
    [Field k] [Field E] [Field F] {σ : Equiv.Perm ι} {P : ι → ι → Prop}
    {G : T → BUFM.Flags.Chart ι k} {d : T → ℕ} {deg main gap : ℕ}

variable [Fintype T]

def NetCeiling (P : ι → ι → Prop) (σ : Equiv.Perm ι) (G : T → BUFM.Flags.Chart ι k)
    (d : T → ℕ) (main : ℕ) : Prop :=
  ∀ (E : Type u) [Field E] [Finite E] (f : k →+* E),
    2 * (∑ i, (d i : ℤ) * net (skew E σ) (positions E P) (stabilizer (G i) f)) ≤ main

theorem net_sum (f : k →+* E) (G : T → BUFM.Flags.Chart ι k) (d : T → ℕ)
    (V : Submodule E (Mat E ι)) (σ : Equiv.Perm ι) :
    (∑ i, (d i : ℤ) * net (skew E σ) V (stabilizer (G i) f)) =
      (↑(∑ i, d i * finrank E ↥(V ⊓ stabilizer (G i) f)) : ℤ) -
        ↑((∑ i, d i) * finrank E (V.map (skew E σ))) := by
  simp only [net,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    Nat.cast_sum,Nat.cast_mul]

theorem of_net (h : NetCeiling P σ G d main) (hd : ∑ i, d i = deg)
    (hg : ∀ (E : Type u) [Field E] [Finite E] (f : k →+* E)
      (V : Subalgebra E (Mat E ι)), V.toSubmodule < positions E P →
      2 * (∑ i, (d i : ℤ) * net (skew E σ) V.toSubmodule (stabilizer (G i) f)) + gap ≤
      2 * (∑ i, (d i : ℤ) * net (skew E σ) (positions E P) (stabilizer (G i) f))) :
    UniversalGap P σ G d deg main gap := by
  intro L _ _ f V hV
  have hh := le_trans (hg L f V hV) (h L f)
  rw [net_sum,hd] at hh
  unfold flagCount skewRank
  omega

end BUFM.SectionTen

end
end


-- Positive.GapAtFlags
section


/-! # Uniform gap at the two systems of prescribed flags -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM GeneralBUFM.Node
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {ι ω κ k L T : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [DecidableEq κ] [Field k] [Field L]

variable [Subsingleton ω] (p : Order ι) (β : ι → κ) (full : Bool)

open Lattice
variable [Fintype T] (t : T → Option (Tag ι ω)) (d : T → ℕ)

def allowed (β : ι → κ) (full : Bool) : Node ι ω → Node ι ω → Prop :=
  if full then Node.all else tri β

omit [Fintype ι] [Fintype ω] [Subsingleton ω] [DecidableEq κ] [DecidableEq ι] [DecidableEq ω] in
theorem allowed_pos :
    positions k (allowed (ω := ω) β full) = ambient k β full := by
  cases full
  · rfl
  · exact Order.universal

theorem universal {deg main gap : ℕ} (ht : Thick β) (hm : Mass t d)
    (hg : (gap : ℤ) ≤ 2 * weight t d none) (hd : ∑ i, d i = deg)
    (h : NetCeiling (allowed β full) (swapPerm ι ω) (fun i ↦ selected p β full k (t i)) d main) :
    UniversalGap (allowed β full) (swapPerm ι ω) (fun i ↦ selected p β full k (t i)) d deg main gap := by
  refine of_net h hd ?_
  intro E _ _ f V hV
  rw [allowed_pos] at hV ⊢
  have he := selected_gap p β full t d ht hm f V hV
  change 2 * (∑ i, (d i : ℤ) * net (skew E swap) V.toSubmodule
      (stabilizer (selected p β full k (t i)) f)) + gap ≤
    2 * ∑ i, (d i : ℤ) * net (skew E swap) (ambient E β full)
      (stabilizer (selected p β full k (t i)) f)
  omega

end BUFM.SectionTen

end
end


-- Positive.FlippedEntries
section



/-! # The kernel of the skew map as a symmetric position space -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar SectionNine GeneralBUFM
universe u v w
set_option maxHeartbeats 1200000

variable {ι T k E F : Type u} [Fintype ι] [DecidableEq ι]
    [Field k] [Field E] [Field F] {σ : Equiv.Perm ι} {P : ι → ι → Prop}
    {G : T → BUFM.Flags.Chart ι k} {d : T → ℕ} {deg main gap : ℕ}

def reflectCols (σ : Equiv.Perm ι) (M : Mat k ι) : Mat k ι := Matrix.of fun i j ↦ M i (σ j)

omit [Fintype ι] [DecidableEq ι] [Field k] in
theorem twice (hσ : Function.Involutive σ) (M : Mat k ι) :
    reflectCols σ (reflectCols σ M) = M := by
  ext i j
  exact congrArg (M i) (hσ j)

def flipped (hσ : Function.Involutive σ) :
    ↥(positions k P ⊓ LinearMap.ker (skew k σ)) ≃ SymCells (rotated P σ) k where
  toFun X := ⟨reflectCols σ X.val,
    fun i j h ↦ X.property.1 i (σ j) h,by
      have he := skew_zero.mp (LinearMap.mem_ker.mp X.property.2)
      ext i j
      change X.val j (σ i) = X.val i (σ j)
      exact (by simpa only [adj_apply,hσ j] using congrArg (fun M ↦ M i (σ j)) he)⟩
  invFun Y := ⟨reflectCols σ Y.val,by
    refine ⟨fun i j h ↦ Y.property.1 i (σ j) ?_,LinearMap.mem_ker.mpr (skew_zero.mpr ?_)⟩
    · rwa [rotated,hσ]
    ext i j
    change Y.val (σ j) (σ (σ i)) = Y.val i (σ j)
    rw [hσ]
    exact congrArg (fun M ↦ M i (σ j)) Y.property.2⟩
  left_inv X := Subtype.ext (twice hσ X.val)
  right_inv Y := Subtype.ext (twice hσ Y.val)

end BUFM.SectionTen

end
end


-- Positive.SkewCount
section


/-! # Real cost for any paired pattern in every finite characteristic -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar SectionNine GeneralBUFM
universe u v w
set_option maxHeartbeats 1200000

variable {ι T k E F : Type u} [Fintype ι] [DecidableEq ι]
    [Field k] [Field E] [Field F] {σ : Equiv.Perm ι} {P : ι → ι → Prop}
    {G : T → BUFM.Flags.Chart ι k} {d : T → ℕ} {deg main gap : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem sym_rotate (hs : Function.Involutive σ) (hp : GeneralBUFM.Paired σ P) :
    ∀ i j, rotated P σ i j → rotated P σ j i := by
  intro i j hx
  have hh := hp i (σ j) hx
  rw [hs] at hh
  exact hh

omit [DecidableEq ι] in
theorem skew_count [Finite k] (hs : Function.Involutive σ) (hp : GeneralBUFM.Paired σ P) :
    finrank k ((positions k P).map (skew k σ)) = realLoss P σ := by
  have he := size_symmetric k (sym_rotate hs hp)
  rw [← Nat.card_congr (flipped hs),count_rotated,
    Module.natCard_eq_pow_finrank (K := k),← pow_add] at he
  rw [size_space,count_rotated,← size_space] at he
  change _ = Nat.card (positions k P) at he
  rw [Module.natCard_eq_pow_finrank (K := k) (V := ↥(positions k P))] at he
  have hn : 2 ≤ Nat.card k := by
    letI := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hm := Nat.pow_right_injective hn he
  have hy := nullity (skew k σ) (positions k P)
  unfold realLoss
  omega

end BUFM.SectionTen

end
end


-- Positive.StabilizerRank
section


/-! # Dimension of the ordinary stabilizer in the ambient pattern -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar SectionNine GeneralBUFM
universe u v w
set_option maxHeartbeats 1200000

variable {ι T k E F : Type u} [Fintype ι] [DecidableEq ι]
    [Field k] [Field E] [Field F] {σ : Equiv.Perm ι} {P : ι → ι → Prop}
    {G : T → BUFM.Flags.Chart ι k} {d : T → ℕ} {deg main gap : ℕ}

variable (G₀ : BUFM.Flags.Chart ι k)

def upperPart (P : ι → ι → Prop) (G₀ : BUFM.Flags.Chart ι k) :=
  fun i j ↦ P i j ∧ G₀.idx i ≤ G₀.idx j

def sizeAt (P : ι → ι → Prop) (G₀ : BUFM.Flags.Chart ι k) :=
  Nat.card (Cells (upperPart P G₀))

theorem same_size (f : k →+* E) (hp : Pattern.Order P) (hu : Pattern.On P G₀.U.val) :
    finrank E ↥(positions E P ⊓ stabilizer G₀ f) = sizeAt P G₀ := by
  classical
  let U := (G₀.over f).U
  have hU : U.val ∈ positions E P := (BUFM.Flags.on_map_iff f _ _).mpr hu
  have hi : U.inv ∈ positions E P := Pattern.inverse hp hU U.val_inv
  have ht : Transitive P := fun _ _ _ ↦ hp.trans
  have undo (X : Mat E ι) : U.inv * (U.val * X * U.inv) * U.val = X := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,U.inv_val,one_mul,Matrix.mul_assoc,U.inv_val,mul_one]
  let e : ↥(positions E P ⊓ stabilizer G₀ f) ≃ₗ[E] ↥(positions E (upperPart P G₀)) := {
    toFun X := ⟨U.inv * X.val * U.val,fun i j h ↦ by
      by_cases hx : P i j
      · exact X.property.2 i j (fun hy ↦ h ⟨hx,hy⟩)
      exact (mem_pos.mp (positions_mul ht (positions_mul ht hi X.property.1) hU)) i j hx⟩
    invFun X := ⟨U.val * X.val * U.inv,by
      have hm : X.val ∈ positions E P := fun i j h ↦ X.property i j (fun a ↦ h a.1)
      refine ⟨positions_mul ht (positions_mul ht hU hm) hi,?_⟩
      change U.inv * _ * U.val ∈ positions E _
      rw [undo]
      exact fun i j h ↦ X.property i j (fun a ↦ h a.2)⟩
    left_inv X := Subtype.ext (show U.val * (U.inv * X.val * U.val) * U.inv = X.val by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,U.val_inv,one_mul,Matrix.mul_assoc,U.val_inv,mul_one])
    right_inv X := Subtype.ext (undo X.val)
    map_add' X Y := Subtype.ext (map_add (Pattern.move U) X.val Y.val)
    map_smul' a X := Subtype.ext (map_smul (Pattern.move U).toLinearMap a X.val) }
  rw [e.finrank_eq,position_rank,sizeAt,Nat.card_eq_fintype_card]

end BUFM.SectionTen

end
end


-- Positive.AmbientCeiling
section



/-! # The dimension budget of the full and triangular ordinary spaces -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar SectionNine GeneralBUFM
universe u v w
set_option maxHeartbeats 1200000

variable {ι T k E F : Type u} [Fintype ι] [DecidableEq ι]
    [Field k] [Field E] [Field F] {σ : Equiv.Perm ι} {P : ι → ι → Prop}
    {G : T → BUFM.Flags.Chart ι k} {d : T → ℕ} {deg main gap : ℕ}

variable (G₀ : BUFM.Flags.Chart ι k)
open Ordinary

theorem full_size (hp : ∀ i j, P i j) :
    sizeAt P G₀ = borel (Fintype.card ι) := by
  let u (i : ι) := (G₀.idx i).val
  have hu : Function.Injective u := fun _ _ h ↦ G₀.idx.injective (Fin.ext h)
  let l : Roots u ⊕ ι → Cells (upperPart P G₀) :=
    Sum.elim (fun a ↦ ⟨a.val,hp _ _,le_of_lt a.property⟩)
      (fun i ↦ ⟨(i,i),hp _ _,le_rfl⟩)
  have hl : Function.Bijective l := by
    constructor
    · rintro (⟨⟨i,j⟩,h⟩|a) (⟨⟨i',j'⟩,h'⟩|b) he <;>
        simp only [l,Sum.elim_inl,Sum.elim_inr,Subtype.mk.injEq,Prod.mk.injEq] at he <;>
        obtain ⟨h₁,h₂⟩ := he <;> subst_vars <;> first | rfl | exact (lt_irrefl _ h).elim |
          exact (lt_irrefl _ h').elim
    rintro ⟨⟨i,j⟩,_,h⟩
    rcases lt_or_eq_of_le (show u i ≤ u j from h) with a|a
    · exact ⟨.inl ⟨(i,j),a⟩,rfl⟩
    obtain rfl := hu a
    exact ⟨.inr i,rfl⟩
  rw [sizeAt,Nat.card_congr (Equiv.ofBijective l hl).symm,Nat.card_sum,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,card_roots hu]

variable [Fintype T]

theorem ceiling (hs : Function.Involutive σ) (hp : Pattern.Order P)
    (hp' : GeneralBUFM.Paired σ P) (hu : ∀ i, Pattern.On P (G i).U.val)
    (hm : 2 * (∑ i, d i * sizeAt P (G i)) ≤
      2 * ((∑ i, d i) * realLoss P σ) + main) :
    NetCeiling P σ G d main := by
  intro L _ _ f
  rw [net_sum,skew_count hs hp']
  simp only [fun i ↦ same_size (G i) f hp (hu i)]
  omega

end BUFM.SectionTen

end
end


-- Positive.FullCeiling
section




/-! # The ambient flag budget in the full matrix problem -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM GeneralBUFM.Node
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {ι ω κ k L T : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [DecidableEq κ] [Field k] [Field L]

variable [Subsingleton ω] (p : Order ι) (β : ι → κ) (full : Bool)

open Lattice
variable [Fintype T] (t : T → Option (Tag ι ω)) (d : T → ℕ)

section
variable {I : Type u} [Fintype I] [DecidableEq I] {σ : Equiv.Perm I}
    {P : I → I → Prop} {deg : ℕ}

theorem full_ceiling (G : T → Chart I k) (hp : ∀ i j, P i j)
    (hs : Function.Involutive σ) (hd : ∑ i, d i = deg) :
    NetCeiling P σ G d (2 * (deg * Fintype.card I)) := by
  apply ceiling hs ⟨fun i ↦ hp i i,fun {_ _ _} _ _ ↦ hp _ _⟩
    (fun _ _ _ ↦ hp _ _) (fun _ a b h ↦ (h (hp a b)).elim)
  simp only [fun i ↦ full_size (G i) hp,← Finset.sum_mul,hd,
    Primes.Catalogue.FullSpace.loss_eq hp,Ordinary.borel]
  rw [Nat.mul_add]
  omega

end

theorem full_gap {deg gap : ℕ} (ht : Thick β) (hm : Mass t d)
    (hg : (gap : ℤ) ≤ 2 * weight t d none) (hd : ∑ i, d i = deg) :
    UniversalGap Node.all (swapPerm ι ω) (fun i ↦ selected p β true k (t i)) d deg
      (2 * (deg * Fintype.card (Node ι ω))) gap := by
  exact universal p β true t d ht hm hg hd (full_ceiling d _ (fun _ _ ↦ trivial) swap_swap hd)

end BUFM.SectionTen

end
end


-- Positive.BasisPattern
section


/-! # Support of the chosen bases in paired patterns -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM GeneralBUFM.Node
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {ι ω κ k L T : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [DecidableEq κ] [Field k] [Field L]

variable [Subsingleton ω] (p : Order ι) (β : ι → κ) (full : Bool)

omit [Fintype ι] [Fintype ω] [Subsingleton ω] [DecidableEq ι] [DecidableEq ω] [DecidableEq κ] in
theorem tri_order : Pattern.Order (tri (ω := ω) β) :=
  ⟨tri_refl β,fun {_ _ _} h g ↦ tri_trans β h g⟩

variable {P : Node ι ω → Node ι ω → Prop}

theorem selected_basis (hp : Reflexive P) (hs : GeneralBUFM.Paired swap P)
    (hi : ∀ i j, β i = β j → P (x i) (x j))
    (he : full = true → (∀ i j, i ≠ j → P (x i) (y j)) ∧ ∀ o, P (z o) (y p.last))
    (a : Option (Tag ι ω)) : Pattern.On P (selected p β full k a).U.val := by
  have ho := positions_one (k := k) hp
  have hstep (i j) (h : P i j) : 1 + step k swap i j ∈ positions k P :=
    Submodule.add_mem _ ho (Submodule.sub_mem _ (mem_E h) (mem_E (hs _ _ h)))
  change (basisAt p β full k a).val ∈ positions k P
  rcases a with _|t
  · exact ho
  rcases t with b | ⟨i,j⟩ | ⟨i,j⟩ | o
  · exact ho
  · simp only [basisAt]
    split
    · rename_i h
      exact hstep _ _ (hi _ _ h.2)
    exact ho
  · simp only [basisAt]
    split
    · rename_i h
      exact hstep _ _ ((he h.1).1 _ _ h.2)
    exact ho
  simp only [basisAt]
  split
  · rename_i h
    exact Submodule.add_mem _ ho (mem_E ((he h).2 o))
  exact ho

theorem triangular_basis (a : Option (Tag ι ω)) :
    Pattern.On (tri β) (selected p β full k a).U.val :=
  selected_basis p β full (tri_refl β) (tri_paired β) (fun _ _ h ↦ h)
    (fun _ ↦ ⟨fun _ _ _ ↦ trivial,fun _ ↦ trivial⟩) a

end BUFM.SectionTen

end
end


-- Positive.TriBudget
section


/-! # The triangular budget including the segregated flag -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM GeneralBUFM.Node
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {ι ω κ k L T : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [DecidableEq κ] [Field k] [Field L]

variable [Subsingleton ω] (p : Order ι) (β : ι → κ) (full : Bool)

open Lattice
variable [Finite k]
theorem triangular_lower (a : Option (Tag ι ω)) :
    realLoss (tri β) (swapPerm ι ω) ≤ sizeAt (tri β) (selected p β false k a) := by
  rw [← skew_count (k := k) (σ := swapPerm ι ω) (P := tri β) swap_swap (tri_paired β),
    ← same_size _ (RingHom.id k) (tri_order β) (triangular_basis p β false a),selected_space]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le (skew k swap) _)
  change Sharp (skew k swap) (ambient k β false) (atFlag p β false k a)
  cases a with
  | none => exact p.rare_sharp β
  | some i => exact p.flag_sharp β false i

variable [Fintype T] (t : T → Option (Tag ι ω)) (d : T → ℕ)
omit [Finite k] in
theorem triangular_gap {deg main gap : ℕ} (ht : Thick β) (hm : Mass t d)
    (hg : (gap : ℤ) ≤ 2 * weight t d none) (hd : ∑ i, d i = deg)
    (hc : 2 * (∑ i, d i * sizeAt (tri β) (selected p β false k (t i))) ≤
      2 * (deg * realLoss (tri β) (swapPerm ι ω)) + main) :
    UniversalGap (tri β) (swapPerm ι ω) (fun i ↦ selected p β false k (t i)) d deg main gap := by
  refine universal p β false t d ht hm hg hd (ceiling swap_swap (tri_order β)
    (tri_paired β) (fun i ↦ triangular_basis p β false (t i)) ?_)
  rw [hd]
  exact hc

end BUFM.SectionTen

end
end


-- Positive.RecodeChart
section


/-! # Changing coordinate indices of an ordered basis and its stabilizer -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {I J k E T : Type u} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Field k] [Field E] {P : I → I → Prop} {Q : J → J → Prop}
    {σ : Equiv.Perm I} {τ : Equiv.Perm J} (e : I ≃ J)

abbrev recode (E : Type u) [Field E] := Matrix.reindexAlgEquiv E E e

def pull (A : Chart J k) : Chart I k where
  idx := (e.trans A.idx).trans (finCongr (Fintype.card_congr e.symm))
  U := Units.map (recode e.symm k).toMonoidHom A.U

theorem pull_index (A : Chart J k) (i j : I) :
    (pull e A).idx i ≤ (pull e A).idx j ↔ A.idx (e i) ≤ A.idx (e j) := by
  exact Iff.rfl

theorem reindex_pos (h : ∀ i j, P i j ↔ Q (e i) (e j)) (M : Matrix I I E) :
    M ∈ positions E P ↔ recode e E M ∈ positions E Q := by
  constructor
  · intro hm i j hij
    exact hm (e.symm i) (e.symm j) (by simp [h,hij])
  intro hm i j hij
  have he := hm (e i) (e j) (fun hx ↦ hij ((h _ _).mpr hx))
  change M (e.symm (e i)) (e.symm (e j)) = 0 at he
  simpa using he

theorem recode_map (f : k →+* E) (M : Matrix J J k) :
    recode e E (f.mapMatrix (recode e.symm k M)) = f.mapMatrix M := by
  ext i j
  change f (M (e (e.symm i)) (e (e.symm j))) = f (M i j)
  simp

theorem recode_stabilizer (A : Chart J k) (f : k →+* E) (M : Matrix I I E) :
    M ∈ stabilizer (pull e A) f ↔ recode e E M ∈ stabilizer A f := by
  rw [stabilizer,stabilizer,mem_twisted,mem_twisted,reindex_pos (Q := fun a b ↦ A.idx a ≤ A.idx b) e (pull_index e A)]
  rw [map_mul,map_mul]
  change recode e E (f.mapMatrix (recode e.symm k A.U.inv)) * recode e E M *
    recode e E (f.mapMatrix (recode e.symm k A.U.val)) ∈ _ ↔ _
  rw [recode_map,recode_map]

end BUFM.SectionTen

end
end


-- Positive.RecodeRank
section


/-! # Invariance of both ranks under a simultaneous reindexing -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {I J k E T : Type u} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Field k] [Field E] {P : I → I → Prop} {Q : J → J → Prop}
    {σ : Equiv.Perm I} {τ : Equiv.Perm J} (e : I ≃ J)

abbrev relabelV (V : Subalgebra E (Mat E I)) := V.map (recode e E).toAlgHom

theorem onto_recode {V : Submodule E (Mat E I)} {W : Submodule E (Mat E J)}
    (h : ∀ M, M ∈ V ↔ recode e E M ∈ W) :
    V.map (recode e E).toLinearMap = W := by
  ext M
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (h _).mp hx
  intro hm
  obtain ⟨x,rfl⟩ := (recode e E).surjective M
  exact ⟨x,(h _).mpr hm,rfl⟩

theorem recode_dim (V : Submodule E (Mat E I)) :
    finrank E ↥(V.map (recode e E).toLinearMap) = finrank E ↥V :=
  LinearEquiv.finrank_map_eq (recode e E).toLinearEquiv V

theorem recode_flag (V : Subalgebra E (Mat E I)) (A : Chart J k) (f : k →+* E) :
    flagCount A f (relabelV e V) = flagCount (pull e A) f V := by
  unfold flagCount relabelV
  rw [Subalgebra.map_toSubmodule,← onto_recode e (recode_stabilizer e A f)]
  change finrank E ↥(V.toSubmodule.map (recode e E).toLinearMap ⊓ _) = _
  rw [← Submodule.map_inf (recode e E).toLinearMap (recode e E).injective,recode_dim]

theorem skew_commute (h : ∀ i, e (σ i) = τ (e i)) (M : Matrix I I E) :
    recode e E (skew E σ M) = skew E τ (recode e E M) := by
  rw [skew_apply,map_sub,skew_apply]
  congr 1
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  change M (σ (e.symm (e j))) (σ (e.symm (e i))) = M (e.symm (τ (e j))) (e.symm (τ (e i)))
  simp [← h]

theorem recode_skew (h : ∀ i, e (σ i) = τ (e i)) (V : Subalgebra E (Mat E I)) :
    skewRank τ (relabelV e V) = skewRank σ V := by
  have he : (V.toSubmodule.map (skew E σ)).map (recode e E).toLinearMap =
      (relabelV e V).toSubmodule.map (skew E τ) := by
    ext M
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,(skew_commute e h x).symm⟩
    rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,skew_commute e h x⟩
  rw [skewRank,← he,recode_dim]
  rfl

end BUFM.SectionTen

end
end


-- Positive.RecodeGap
section


/-! # Transport of the strict inequality to the induction basis -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {I J k E T : Type u} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Field k] [Field E] {P : I → I → Prop} {Q : J → J → Prop}
    {σ : Equiv.Perm I} {τ : Equiv.Perm J} (e : I ≃ J)

variable {G : T → Chart J k} {d : T → ℕ} {deg main gap : ℕ}

theorem relabel_lt (hp : ∀ i j, P i j ↔ Q (e i) (e j))
    {V : Subalgebra E (Mat E I)} (hV : V.toSubmodule < positions E P) :
    (relabelV e V).toSubmodule < positions E Q := by
  rw [← onto_recode e (reindex_pos (E := E) e hp)]
  change V.toSubmodule.map (recode e E).toLinearMap < _
  exact Submodule.map_strictMono_of_injective (f := (recode e E).toLinearMap)
    (recode e E).injective hV

variable [Fintype T]
theorem UniversalGap.transport (h : UniversalGap Q τ G d deg main gap)
    (hp : ∀ i j, P i j ↔ Q (e i) (e j)) (hs : ∀ i, e (σ i) = τ (e i)) :
    UniversalGap P σ (fun i ↦ pull e (G i)) d deg main gap := by
  intro L _ _ f V hV
  have ht := h L f (relabelV e V) (relabel_lt e hp hV)
  simp only [recode_flag,recode_skew e hs] at ht
  exact ht

end BUFM.SectionTen

end
end
