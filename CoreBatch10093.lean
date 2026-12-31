import CoreBatch10079
import CoreBatch10083
import CoreBatch00744
import CoreBatch00259
import CoreBatch00255
import CoreBatch00283
import Mathlib.Data.Matrix.Block


-- LExhaust
section







/-! # An increasing compact exhaustion by inverse conjugates. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Bruhat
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

end BUFM.LLC.Bruhat

end

set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Bruhat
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

end BUFM.LLC.Bruhat

end

set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Bruhat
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

end BUFM.LLC.Bruhat

end

set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Bruhat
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

end BUFM.LLC.Bruhat


/-! # The contracting diagonal and Bruhat cover in a local frame. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Bruhat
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

end BUFM.LLC.Bruhat
end

end
end


-- LUpper
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG PositiveBG.PlaceRing
open Control.Steinberg
variable {ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F] {P : Panel.Place.{u}}

abbrev Nplus (ι F : Type u) [Fintype ι] [LinearOrder ι] [Field F] : Subgroup (GL ι F) :=
  UpperPoints.group ⊤ ι

theorem nplus_iff {x : GL ι F} : x ∈ Nplus ι F ↔
    (∀ i j, j < i → x.val i j = 0) ∧ ∀ i, x.val i i = 1 :=
  UpperPoints.large x

theorem nplus_entry {x : GL ι F} (hx : x ∈ Nplus ι F) {i j : ι} (hij : j ≤ i) :
    x.val i j = (1 : Matrix ι ι F) i j := by
  rcases hij.eq_or_lt with rfl | hj
  · exact ((nplus_iff.mp hx).2 _).trans (Matrix.one_apply_eq _).symm
  exact ((nplus_iff.mp hx).1 _ _ hj).trans (Matrix.one_apply_ne hj.ne').symm

theorem radical_upper {S : Set ι} (hs : IsLowerSet S) :
    radical S F ≤ Nplus ι F := by
  intro g hg
  have h (i j : ι) (hj : j ≤ i) :=
    radical_iff.mp hg i j (or_iff_not_imp_left.mpr (fun h ↦ hs hj (not_not.mp h)))
  exact nplus_iff.mpr ⟨fun i j hj ↦ (h i j hj.le).trans (Matrix.one_apply_ne hj.ne'),
    fun i ↦ (h i i le_rfl).trans (Matrix.one_apply_eq _)⟩

theorem opposite_disjoint {a : GL ι F} (hb : a ∈ lower ι F) (hn : a ∈ Nplus ι F) :
    a = 1 := by
  apply Units.ext
  ext i j
  rw [Units.val_one]
  rcases lt_or_ge i j with h|h
  · exact (lower_iff.mp hb i j h).trans (Matrix.one_apply_ne h.ne).symm
  exact nplus_entry hn h

theorem reverse_order (ι : Type u) [Fintype ι] [LinearOrder ι] :
    ∃ σ : Equiv.Perm ι, StrictAnti σ := by
  let e : ι ≃o ιᵒᵈ := (Fintype.orderIsoFinOfCardEq ι rfl).symm.trans
    (Fintype.orderIsoFinOfCardEq _ (Fintype.card_congr OrderDual.toDual.symm))
  exact ⟨e.toEquiv.trans OrderDual.ofDual,fun _ _ h ↦ e.strictMono h⟩

theorem weyl_conj (σ : Equiv.Perm ι) (x : GL ι F) (i j : ι) :
    (weyl ι F σ * x * (weyl ι F σ)⁻¹).val (σ i) (σ j) = x.val i j :=
  Cells.weyl_conjugate σ x i j

theorem opposite_cover (x : GL ι F) :
    ∃ σ : Equiv.Perm ι, ∃ b ∈ lower ι F, ∃ n ∈ Nplus ι F, x = b * weyl ι F σ * n := by
  obtain ⟨τ,hτ⟩ := reverse_order ι
  let y := weyl ι F τ
  obtain ⟨σ,b,a,hb,ha,hd,he⟩ := Cells.bruhat (y⁻¹*x)
  change y⁻¹ * x = b * weyl ι F σ * a⁻¹ at he
  refine ⟨τ*σ,y*b*y⁻¹,lower_iff.mpr ?_,a⁻¹,
    (Nplus ι F).inv_mem (nplus_iff.mpr ⟨fun _ _ h ↦ ha h,hd⟩),?_⟩
  · intro i j hij
    obtain ⟨i,rfl⟩ := τ.surjective i
    obtain ⟨j,rfl⟩ := τ.surjective j
    rw [weyl_conj]
    exact hb (lt_of_not_ge fun h ↦ (not_lt_of_ge (hτ.antitone h)) hij)
  rw [map_mul,mul_assoc (y*b),inv_mul_cancel_left,mul_assoc y b,mul_assoc y,← he,mul_inv_cancel_left]

theorem lower_closed [TopologicalSpace F] [T2Space F] :
    IsClosed (lower ι F : Set (GL ι F)) := by
  change IsClosed {g : GL ι F | g ∈ lower ι F}
  simp only [lower_iff,Set.setOf_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

open Bruhat
def chamber (T : PanelTopology P) (h : Local.Factors P) (ι : Type u)
    [Fintype ι] [LinearOrder ι] :
    letI := T.top
    Bruhat.Cells (GL ι P.F) (Equiv.Perm ι) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  let D := UpperPoints.frame h (Fintype.orderIsoFinOfCardEq ι rfl).symm 1
  exact {
    B := lower ι P.F
    N := Nplus ι P.F
    w := weyl ι P.F
    U := expanded D.N (regularElement D.t (Fintype.card ι))
    closed := lower_closed
    compact := expanded_compact _ _ (T.upper_compact ι)
    mono := expanded_mono _ _ (regular_contracts D)
    inside := expanded_le _ _ D.upper D.conjugation
    exhaust := expanded_exhausts _ _
      (D.shape.exhausts D.small (fun _ hx ↦ (D.large _).mp hx) P.integral P.nonzero D.clear)
    cover := opposite_cover }

theorem elliptic_nplus (T : PanelTopology P) (h : Local.Factors P) :
    letI := T.top
    Elliptic (Nplus ι P.F) := by
  letI := T.top
  let c := chamber T h ι
  intro F hf
  choose k hk using fun x : F ↦ c.exhaust x (hf _ x.prop)
  let n := Finset.univ.sup k
  refine ⟨c.U n,c.inside _,c.compact _,fun x hx ↦ ?_⟩
  exact c.mono (Finset.le_sup (f:=k) (Finset.mem_univ ⟨x,hx⟩)) (hk _)

theorem matrix_local_compact (T : PanelTopology P) (ι : Type u)
    [Fintype ι] [LinearOrder ι] :
    letI := T.top
    LocallyCompactSpace (GL ι P.F) := by
  letI := T.top
  letI := T.sep
  letI := T.ring
  have ho : IsOpen (P.hyp ι : Set (GL ι P.F)) := (T.open_gl ι).isOpen_range
  exact (T.compact_gl ι).locallyCompactSpace_of_mem_nhds_of_group
    (ho.mem_nhds (P.hyp ι).one_mem)

end BUFM.LLC
end

end


-- LBlock
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors Control Control.Steinberg
variable {ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F] {S : Set ι}

abbrev Grp (S : Set ι) (F : Type u) [Field F] := GL ↥S F × GL ↥Sᶜ F

def cut (S : Set ι) (m : Matrix ι ι F) : Matrix (↥S ⊕ ↥Sᶜ) (↥S ⊕ ↥Sᶜ) F :=
  m.submatrix (Equiv.Set.sumCompl S) (Equiv.Set.sumCompl S)

theorem cut_inj : Function.Injective (cut (F:=F) S) := by
  intro x y h
  ext i j
  obtain ⟨i,rfl⟩ := (Equiv.Set.sumCompl S).surjective i
  obtain ⟨j,rfl⟩ := (Equiv.Set.sumCompl S).surjective j
  exact congrArg (fun m ↦ m i j) h

@[simp] theorem cut_one : cut S (1 : Matrix ι ι F) = 1 :=
  Matrix.submatrix_one_equiv _

theorem cut_mul (a b : Matrix ι ι F) : cut S (a*b) = cut S a * cut S b :=
  (Matrix.submatrix_mul_equiv ..).symm

def joinBlocks (S : Set ι) (a : Matrix ↥S ↥S F) (b : Matrix ↥Sᶜ ↥Sᶜ F) :
    Matrix ι ι F := (Matrix.fromBlocks a 0 0 b).submatrix
      (Equiv.Set.sumCompl S).symm (Equiv.Set.sumCompl S).symm

@[simp] theorem cut_join (a : Matrix ↥S ↥S F) (b : Matrix ↥Sᶜ ↥Sᶜ F) :
    cut S (joinBlocks S a b) = Matrix.fromBlocks a 0 0 b := by
  ext i j
  simp only [cut,joinBlocks,Matrix.submatrix_apply,Equiv.symm_apply_apply]

@[simp] theorem join_one : joinBlocks S (1 : Matrix ↥S ↥S F) 1 = 1 := by
  apply (cut_inj (S:=S))
  simp only [cut_join, Matrix.fromBlocks_one,cut_one]

theorem join_mul (a c : Matrix ↥S ↥S F) (b d : Matrix ↥Sᶜ ↥Sᶜ F) :
    joinBlocks S a b * joinBlocks S c d = joinBlocks S (a*c) (b*d) := by
  apply (cut_inj (S:=S))
  simp only [cut_mul,cut_join,Matrix.fromBlocks_multiply,Matrix.mul_zero,zero_add,add_zero,Matrix.zero_mul]

def block (S : Set ι) (F : Type u) [Field F] : Grp S F →* GL ι F where
  toFun l := ⟨joinBlocks S l.1.val l.2.val, joinBlocks S l.1.inv l.2.inv,
    by rw [join_mul, Units.val_inv,Units.val_inv,join_one],
    by rw [join_mul, Units.inv_val,Units.inv_val,join_one]⟩
  map_one' := Units.ext join_one
  map_mul' := fun _ _ ↦ Units.ext (join_mul ..).symm

@[simp] theorem cut_block (l : Grp S F) :
    cut S (block S F l).val = Matrix.fromBlocks l.1.val 0 0 l.2.val := cut_join _ _

theorem split_index {p : ι → Prop} (h : ∀ i : ↥S, p i) (k : ∀ i : ↥Sᶜ, p i) :
    ∀ i, p i := fun i ↦ if hi : i ∈ S then h ⟨i,hi⟩ else k ⟨i,hi⟩

variable (l : Grp S F)

theorem valLL (i j : ↥S) : (block S F l).val i j = l.1.val i j :=
  congrArg (fun m ↦ m (Sum.inl i) (Sum.inl j)) (cut_block l)

theorem valLR (i : ↥S) (j : ↥Sᶜ) : (block S F l).val i j = 0 :=
  congrArg (fun m ↦ m (Sum.inl i) (Sum.inr j)) (cut_block l)

theorem valRL (i : ↥Sᶜ) (j : ↥S) : (block S F l).val i j = 0 :=
  congrArg (fun m ↦ m (Sum.inr i) (Sum.inl j)) (cut_block l)

theorem valRR (i j : ↥Sᶜ) : (block S F l).val i j = l.2.val i j :=
  congrArg (fun m ↦ m (Sum.inr i) (Sum.inr j)) (cut_block l)

theorem block_cont [TopologicalSpace F] [IsTopologicalRing F] :
    Continuous (block S F) := by
  have h : Continuous (Units.val ∘ block S F) := by
    apply continuous_matrix
    refine split_index (S:=S) ?_ ?_
    · intro i
      refine split_index (S:=S) ?_ ?_
      · intro j
        simp only [Function.comp_apply, valLL]
        exact (Units.continuous_val.comp continuous_fst).matrix_elem i j
      intro j
      simp only [Function.comp_apply, valLR]
      exact continuous_const
    intro i
    refine split_index (S:=S) ?_ ?_
    · intro j
      simp only [Function.comp_apply, valRL]
      exact continuous_const
    intro j
    simp only [Function.comp_apply, valRR]
    exact (Units.continuous_val.comp continuous_snd).matrix_elem i j
  exact Units.continuous_iff.mpr ⟨h,by simpa [Function.comp_def] using h.comp continuous_inv⟩

end BUFM.LLC
end

end


-- LRad
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors Control Control.Steinberg
variable {ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F] {S : Set ι}

theorem unit_LL (i j : ↥S) :
    (1 : Matrix ι ι F) i j = (1 : Matrix ↥S ↥S F) i j := by
  simp [Matrix.one_apply,Subtype.ext_iff]

theorem unit_RL (i : ↥Sᶜ) (j : ↥S) : (1 : Matrix ι ι F) i j = 0 :=
  Matrix.one_apply_ne (fun e ↦ i.prop (e.symm ▸ j.prop))

theorem unit_LR (i : ↥S) (j : ↥Sᶜ) : (1 : Matrix ι ι F) i j = 0 :=
  Matrix.one_apply_ne (fun e ↦ j.prop (e ▸ i.prop))

theorem cut_rad {x : GL ι F} :
    x ∈ radical S F ↔ ∃ a, cut S x.val = Matrix.fromBlocks 1 a 0 1 := by
  constructor
  · intro hx
    have h := radical_iff.mp hx
    refine ⟨(cut S x.val).toBlocks₁₂,?_⟩
    ext (i|i) (j|j)
    · exact (h i j (.inr j.prop)).trans (unit_LL i j)
    · rfl
    · exact (h i j (.inl i.prop)).trans (unit_RL i j)
    exact (h i j (.inl i.prop)).trans (unit_LL (S:=Sᶜ) i j)
  rintro ⟨a,ha⟩
  apply radical_iff.mpr
  refine split_index (S:=S) ?_ ?_
  · intro i
    refine split_index (S:=S) ?_ ?_
    · intro j _
      rw [unit_LL i j]
      exact congrArg (fun m ↦ m (Sum.inl i) (Sum.inl j)) ha
    exact fun j h ↦ ((h.elim (fun hn ↦ hn i.prop) j.prop)).elim
  intro i
  refine split_index (S:=S) ?_ ?_
  · intro j _
    rw [unit_RL i j]
    exact congrArg (fun m ↦ m (Sum.inr i) (Sum.inl j)) ha
  intro j _
  rw [unit_LL (S:=Sᶜ) i j]
  exact congrArg (fun m ↦ m (Sum.inr i) (Sum.inr j)) ha

theorem cut_neg {x : GL ι F} :
    x ∈ radical Sᶜ F ↔ ∃ a, cut S x.val = Matrix.fromBlocks 1 0 a 1 := by
  constructor
  · intro hx
    have h := radical_iff.mp hx
    refine ⟨(cut S x.val).toBlocks₂₁,?_⟩
    ext (i|i) (j|j)
    · exact (h i j (.inl (fun hi ↦ hi i.prop))).trans (unit_LL i j)
    · exact (h i j (.inr j.prop)).trans (unit_LR i j)
    · rfl
    exact (h i j (.inr j.prop)).trans (unit_LL (S:=Sᶜ) i j)
  rintro ⟨a,ha⟩
  apply radical_iff.mpr
  refine split_index (S:=S) ?_ ?_
  · intro i
    refine split_index (S:=S) ?_ ?_
    · intro j _
      rw [unit_LL i j]
      exact congrArg (fun m ↦ m (Sum.inl i) (Sum.inl j)) ha
    intro j _
    rw [unit_LR i j]
    exact congrArg (fun m ↦ m (Sum.inl i) (Sum.inr j)) ha
  intro i
  refine split_index (S:=S) ?_ ?_
  · exact fun j h ↦ (h.elim (fun hn ↦ hn i.prop) (fun hj ↦ hj j.prop)).elim
  intro j _
  rw [unit_LL (S:=Sᶜ) i j]
  exact congrArg (fun m ↦ m (Sum.inr i) (Sum.inr j)) ha

theorem gl_valinv {n : Type u} [Fintype n] [LinearOrder n] (x : GL n F) :
    x.val * x⁻¹.val = 1 := x.val_inv

theorem gl_invval {n : Type u} [Fintype n] [LinearOrder n] (x : GL n F) :
    x⁻¹.val * x.val = 1 := x.inv_val

theorem block_normal (l : Grp S F) (x : GL ι F) (hx : x ∈ radical S F) :
    block S F l * x * (block S F l)⁻¹ ∈ radical S F := by
  obtain ⟨a,h⟩ := cut_rad.mp hx
  apply cut_rad.mpr
  refine ⟨l.1.val * a * l.2⁻¹.val,?_⟩
  rw [← map_inv]
  simp only [Units.val_mul,cut_mul,cut_block,h,Matrix.fromBlocks_multiply,Matrix.mul_zero,
    zero_add,add_zero,Matrix.zero_mul,Matrix.mul_one,Matrix.one_mul,Prod.fst_inv,Prod.snd_inv,
    gl_valinv]

theorem neg_normal (l : Grp S F) (x : GL ι F) (hx : x ∈ radical Sᶜ F) :
    block S F l * x * (block S F l)⁻¹ ∈ radical Sᶜ F := by
  obtain ⟨a,h⟩ := cut_neg.mp hx
  apply cut_neg.mpr
  refine ⟨l.2.val * a * l.1⁻¹.val,?_⟩
  rw [← map_inv]
  simp only [Units.val_mul,cut_mul,cut_block,h,Matrix.fromBlocks_multiply,Matrix.mul_zero,
    zero_add,add_zero,Matrix.zero_mul,Matrix.mul_one,Matrix.one_mul,Prod.fst_inv,Prod.snd_inv,
    gl_valinv]

theorem neg_lower (hs : ProperCut S) : radical Sᶜ F ≤ lower ι F := by
  intro g hg
  apply lower_iff.mpr
  intro i j h
  have h' : i ∉ Sᶜ ∨ j ∈ Sᶜ := by
    refine or_iff_not_imp_left.mpr fun h' hj ↦ not_lt_of_ge h.le (hs.before hj (not_not.mp h'))
  exact (radical_iff.mp hg i j h').trans (Matrix.one_apply_ne h.ne)

end BUFM.LLC
end

end


-- LSplit
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors Control Control.Steinberg
variable {ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F] {S : Set ι}

abbrev DB (S : Set ι) (F : Type u) [Field F] := (lower ↥S F).prod (lower ↥Sᶜ F)
abbrev DU (S : Set ι) (F : Type u) [Field F] := (Nplus ↥S F).prod (Nplus ↥Sᶜ F)
variable {x : GL ι F}

theorem ll_lower (hs : ProperCut S) (h : x ∈ lower ι F) :
    (cut S x.val).toBlocks₁₂ = 0 := by
  ext i j
  exact lower_iff.mp h _ _ (hs.before i.prop j.prop)

theorem ll_upper (hs : ProperCut S) (h : x ∈ Nplus ι F) :
    (cut S x.val).toBlocks₂₁ = 0 := by
  ext i j
  exact (nplus_iff.mp h).1 _ _ (hs.before j.prop i.prop)

def Tri (_S : Set ι) (x : GL ι F) := x ∈ lower ι F ∨ x ∈ Nplus ι F

theorem corner_units (hs : ProperCut S) (hx : Tri S x) :
    (cut S x.val).toBlocks₁₁ * (cut S x⁻¹.val).toBlocks₁₁ = 1 ∧
    (cut S x.val).toBlocks₂₂ * (cut S x⁻¹.val).toBlocks₂₂ = 1 := by
  have he : cut S x.val * cut S x⁻¹.val = 1 := by rw [← cut_mul,gl_valinv,cut_one]
  rw [← Matrix.fromBlocks_toBlocks (cut S x.val),← Matrix.fromBlocks_toBlocks (cut S x⁻¹.val),
      Matrix.fromBlocks_multiply,← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at he
  rcases hx with h|h
  · rw [ll_lower hs h,ll_lower hs ((lower _ _).inv_mem h)] at he
    simpa only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero] using And.intro he.1 he.2.2.2
  rw [ll_upper hs h,ll_upper hs ((Nplus _ _).inv_mem h)] at he
  simpa only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero] using And.intro he.1 he.2.2.2

def corner (hs : ProperCut S) (hx : Tri S x) : Grp S F :=
  (⟨_,_,(corner_units hs hx).1,Matrix.mul_eq_one_comm.mp (corner_units hs hx).1⟩,
   ⟨_,_,(corner_units hs hx).2,Matrix.mul_eq_one_comm.mp (corner_units hs hx).2⟩)

theorem corner_mem_lower (hs : ProperCut S) (h : x ∈ lower ι F) :
    corner hs (x:=x) (.inl h) ∈ DB S F :=
  ⟨lower_iff.mpr fun _ _ h' ↦ lower_iff.mp h _ _ h',
   lower_iff.mpr fun _ _ h' ↦ lower_iff.mp h _ _ h'⟩

theorem corner_mem_upper (hs : ProperCut S) (h : x ∈ Nplus ι F) :
    corner hs (x:=x) (.inr h) ∈ DU S F :=
  ⟨nplus_iff.mpr ⟨fun i j h' ↦ (nplus_iff.mp h).1 i j h',fun i ↦ (nplus_iff.mp h).2 i⟩,
   nplus_iff.mpr ⟨fun i j h' ↦ (nplus_iff.mp h).1 i j h',fun i ↦ (nplus_iff.mp h).2 i⟩⟩

theorem lower_split (hs : ProperCut S) (hx : x ∈ lower ι F) :
    ∃ d ∈ DB S F, ∃ v ∈ radical Sᶜ F, x = v * block S F d := by
  let d := corner hs (x:=x) (.inl hx)
  refine ⟨d,corner_mem_lower hs hx,x * (block S F d)⁻¹,?_,by group⟩
  apply cut_neg.mpr
  refine ⟨(cut S x.val).toBlocks₂₁ * d.1⁻¹.val,?_⟩
  have h : cut S x.val = fromBlocks d.1.val 0 (cut S x.val).toBlocks₂₁ d.2.val := by
    conv => rhs; arg 2; rw [← ll_lower hs hx]
    exact (Matrix.fromBlocks_toBlocks _).symm
  rw [← map_inv,Units.val_mul,cut_mul,h,cut_block,Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,Prod.fst_inv,Prod.snd_inv,gl_valinv,Matrix.toBlocks_fromBlocks₂₁]

theorem upper_split (hs : ProperCut S) (hx : x ∈ Nplus ι F) :
    (block S F (corner hs (x:=x) (.inr hx)))⁻¹ * x ∈ radical S F := by
  let d := corner hs (x:=x) (.inr hx)
  apply cut_rad.mpr
  refine ⟨d.1⁻¹.val * (cut S x.val).toBlocks₁₂,?_⟩
  have h : cut S x.val = fromBlocks d.1.val (cut S x.val).toBlocks₁₂ 0 d.2.val := by
    conv => rhs; arg 3; rw [← ll_upper hs hx]
    exact (Matrix.fromBlocks_toBlocks _).symm
  change cut S ((block S F d)⁻¹ * x).val = _
  rw [← map_inv,Units.val_mul,cut_mul,h,cut_block,Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,Prod.fst_inv,Prod.snd_inv,gl_invval,Matrix.toBlocks_fromBlocks₁₂]

end BUFM.LLC
end

end


-- LExtend
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Filter Topology Jacquet
variable {G K : Type u} [Group G] [Field K] [TopologicalSpace G]
    [IsTopologicalGroup G] {B P : Subgroup G} {M R : Set G} {f : G → K}

theorem flags_lc (a : Rect.flags B K) : IsLocallyConstant a.val := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have ht : Tendsto (fun y ↦ x⁻¹*y) (𝓝 x) (𝓝 1) := by
    simpa using (continuous_const.mul continuous_id : Continuous (fun y ↦ x⁻¹*y)).tendsto x
  filter_upwards [ht.eventually a.property.2] with y hy
  simpa using hy x

theorem uniform_tube {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {M : Set X} (hM : IsCompact M) {b : Y} {F : X → Y → Prop}
    (ho : IsOpen {z : X × Y | F z.1 z.2}) (h : ∀ x ∈ M, F x b) :
    ∀ᶠ y in 𝓝 b, ∀ x ∈ M, F x y := by
  obtain ⟨U,V,_,hV,hu,hv,he⟩ := generalized_tube_lemma hM
    (isCompact_singleton (x:=b)) ho (by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      rw [Set.mem_singleton_iff] at hy
      change y = b at hy
      subst y
      exact h x hx)
  filter_upwards [hV.mem_nhds (hv (Set.mem_singleton _))] with y hy
  exact fun x hx ↦ he (show (x,y) ∈ U ×ˢ V from ⟨hu hx,hy⟩)

theorem lc_open {X : Type u} [TopologicalSpace X] {f g : X → K}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) : IsOpen {x | f x = g x} := by
  simpa only [Pi.sub_apply,sub_eq_zero] using (hf.sub hg).isOpen_fiber 0

theorem smooth_from_compact (hB : Rect.CompactMod B) (hf : IsLocallyConstant f)
    (h : ∀ b ∈ B, ∀ g, f (b*g) = f g) : Series.locallyFixed f := by
  obtain ⟨A,hA,ha⟩ := hB
  have hu : ∀ᶠ u in 𝓝 (1:G), ∀ x ∈ A, f (x*u) = f x := by
    apply uniform_tube hA
    · exact lc_open (hf.comp_continuous (continuous_fst.mul continuous_snd))
        (hf.comp_continuous continuous_fst)
    simp
  filter_upwards [hu] with u hu
  intro g
  obtain ⟨b,x,hx,rfl⟩ := ha g
  rw [mul_assoc,h _ b.prop,h _ b.prop,hu _ hx]

theorem same_test [NonarchimedeanGroup G] (hM : IsCompact M)
    (hP : IsClosed (P : Set G)) (hf : IsLocallyConstant f)
    (h : ∀ x ∈ M, ∀ y ∈ M, x*y⁻¹ ∈ P → f x = f y) :
    ∃ U : OpenSubgroup G, ∀ x ∈ M, ∀ y ∈ M, ∀ u ∈ U, x*u*y⁻¹ ∈ P → f x = f y := by
  have hu : ∀ᶠ u in 𝓝 (1:G), ∀ x ∈ M ×ˢ M, x.1*u*x.2⁻¹ ∈ P → f x.1 = f x.2 := by
    apply uniform_tube (hM.prod hM)
    · let c : (G × G) × G → G := fun z ↦ z.1.1 * z.2 * z.1.2⁻¹
      have hc : Continuous c := (continuous_fst.fst.mul continuous_snd).mul continuous_fst.snd.inv
      have he := lc_open (hf.comp_continuous (continuous_fst.fst : Continuous (fun z : (G × G) × G ↦ z.1.1)))
        (hf.comp_continuous continuous_fst.snd)
      simp only [imp_iff_not_or,Set.setOf_or]
      exact (hP.isOpen_compl.preimage hc).union he
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    simpa using h x hx y hy
  obtain ⟨U,hU⟩ := NonarchimedeanGroup.is_nonarchimedean _ hu
  exact ⟨U,fun x hx y hy u hu ↦ hU hu (x,y) ⟨hx,hy⟩⟩

def relation (P : Subgroup G) (U : OpenSubgroup G) (x y : G) :=
  ∃ u ∈ U, x*u*y⁻¹ ∈ P

theorem compose_rel {U : OpenSubgroup G} {x y z : G}
    (h : relation P U x z) (k : relation P U y z) : relation P U x y := by
  obtain ⟨u,hu,hp⟩ := h
  obtain ⟨v,hv,hq⟩ := k
  refine ⟨u*v⁻¹,U.mul_mem hu (U.inv_mem hv),?_⟩
  have he : x*(u*v⁻¹)*y⁻¹ = (x*u*z⁻¹)*(y*v*z⁻¹)⁻¹ := by group
  rw [he]
  exact P.mul_mem hp (P.inv_mem hq)

theorem extend_compact [NonarchimedeanGroup G] (hM : IsCompact M)
    (hP : IsClosed (P : Set G)) (hf : IsLocallyConstant f)
    (h : ∀ x ∈ M, ∀ y ∈ M, x*y⁻¹ ∈ P → f x = f y) :
    ∃ g : G → K, Series.locallyFixed g ∧ (∀ b ∈ P, ∀ x, g (b*x) = g x) ∧
      ∀ x ∈ M, g x = f x := by
  obtain ⟨U,hU⟩ := same_test hM hP hf h
  let Z (y : G) := {x | x ∈ M ∧ relation P U x y}
  let pick (A : Set G) : K := if he : A.Nonempty then f he.choose else 0
  refine ⟨fun y ↦ pick (Z y),?_,?_,?_⟩
  · filter_upwards [U.mem_nhds_one] with u hu
    intro y
    apply congrArg pick
    ext x
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨t,ht,h⟩
      exact ⟨t*u⁻¹,U.mul_mem ht (U.inv_mem hu),by simpa [mul_assoc] using h⟩
    rintro ⟨t,ht,h⟩
    exact ⟨t*u,U.mul_mem ht hu,by simpa [mul_assoc] using h⟩
  · intro b hb y
    apply congrArg pick
    ext x
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨t,ht,h⟩
      exact ⟨t,ht,by simpa [mul_assoc] using P.mul_mem h hb⟩
    rintro ⟨t,ht,h⟩
    exact ⟨t,ht,by simpa [mul_assoc] using P.mul_mem h (P.inv_mem hb)⟩
  · intro y hy
    have hyy : relation P U y y := ⟨1,U.one_mem,by simp only [mul_one,mul_inv_cancel];exact P.one_mem⟩
    have hn : (Z y).Nonempty := ⟨y,hy,hyy⟩
    change pick (Z y) = _
    rw [show pick (Z y) = f hn.choose from dif_pos hn]
    obtain ⟨u,hu,he⟩ := compose_rel hn.choose_spec.2 hyy
    exact hU _ hn.choose_spec.1 _ hy _ hu he

theorem extend_relative [NonarchimedeanGroup G] (hB : Rect.CompactMod B)
    (hb : B ≤ P) (hP : IsClosed (P : Set G)) (hR : IsClosed R)
    (hr : ∀ b ∈ B, ∀ x ∈ R, b*x ∈ R) (f : Rect.flags B K)
    (h : ∀ x ∈ R, ∀ y ∈ R, x*y⁻¹ ∈ P → f.val x = f.val y) :
    ∃ g : Rect.flags B K, (∀ b ∈ P, ∀ x, g.val (b*x) = g.val x) ∧
      ∀ x ∈ R, g.val x = f.val x := by
  obtain ⟨M,hM,hm⟩ := hB
  obtain ⟨g,hg,hp,he⟩ := extend_compact (hM.inter_right hR) hP (flags_lc f)
    (fun x hx y hy ↦ h x hx.2 y hy.2)
  refine ⟨⟨g,fun b x ↦ ?_,hg⟩,hp,?_⟩
  · simpa using hp b (hb b.prop) x
  intro x hx
  obtain ⟨b,y,hy,rfl⟩ := hm x
  have hyr : y ∈ R := by simpa using hr _ (B.inv_mem b.prop) _ hx
  change g (b.val*y) = f.val (b.val*y)
  rw [hp _ (hb b.prop),he _ ⟨hy,hyr⟩]
  simpa using (f.property.1 b y).symm

end BUFM.LLC
end

end


-- LChart
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors
open scoped Topology
open Filter
variable {G L K : Type u} [Group G] [Group L] [Field K]
    {B U J M : Subgroup G} {D : Subgroup L} {s : L →* G}

/-- A chart on a partial flag space with a radical coordinate on the right. -/
structure Chart (B U : Subgroup G) (D : Subgroup L) (s : L →* G) : Prop where
  left : ∀ a ∈ D, s a ∈ B
  normal : ∀ l, ∀ u ∈ U, s l * u * (s l)⁻¹ ∈ U
  unique : ∀ l, ∀ u ∈ U, s l * u ∈ B → l ∈ D ∧ u = 1

def Patch (B : Subgroup G) (s : L →* G) (S : Set G) : Set G :=
  {g | ∃ b ∈ B, ∃ l : L, ∃ u ∈ S, g = b * s l * u}

theorem patch_mono {A T : Set G} (h : A ⊆ T) : Patch B s A ⊆ Patch B s T := by
  rintro _ ⟨b,hb,l,u,hu,rfl⟩
  exact ⟨b,hb,l,u,h hu,rfl⟩

theorem patch_left {A : Set G} {b g : G} (hb : b ∈ B) :
    b * g ∈ Patch B s A ↔ g ∈ Patch B s A := by
  have h {c x : G} (hc : c ∈ B) (hx : x ∈ Patch B s A) : c*x ∈ Patch B s A := by
    obtain ⟨d,hd,l,u,hu,rfl⟩ := hx
    exact ⟨_,B.mul_mem hc hd,l,_,hu,by simp only [mul_assoc]⟩
  exact ⟨fun h' ↦ by simpa using h (B.inv_mem hb) h',h hb⟩

theorem patch_right {m x : G} (hm : m ∈ M) :
    x*m ∈ Patch B s M ↔ x ∈ Patch B s M := by
  have h {a g : G} (ha : a ∈ M) (hg : g ∈ Patch B s M) : g*a ∈ Patch B s M := by
    obtain ⟨b,hb,l,u,hu,rfl⟩ := hg
    exact ⟨_,hb,l,_,M.mul_mem hu ha,mul_assoc _ _ _⟩
  exact ⟨fun h' ↦ by simpa using h (M.inv_mem hm) h',fun h' ↦ h hm h'⟩

theorem Chart.eq_pair (H : Chart B U D s) {a b u v : G} {l m : L}
    (ha : a ∈ B) (hb : b ∈ B) (hu : u ∈ U) (hv : v ∈ U)
    (h : a * s l * u = b * s m * v) : l*m⁻¹ ∈ D ∧ u = v := by
  have he : s (l*m⁻¹) * (s m * (u*v⁻¹) * (s m)⁻¹) = a⁻¹ * b := by
    rw [map_mul,map_inv]
    calc
      _ = a⁻¹ * (a * s l * u) * ((s m * v)⁻¹) := by group
      _ = _ := by rw [h]; group
  have h₁ := H.unique (l*m⁻¹) _ (H.normal m _ (U.mul_mem hu (U.inv_mem hv)))
    (by rw [he]; exact B.mul_mem (B.inv_mem ha) hb)
  have h₂ := (mul_inv_eq_one.mp h₁.2)
  exact ⟨h₁.1,mul_inv_eq_one.mp (mul_left_cancel (h₂.trans (mul_one _).symm))⟩

variable [TopologicalSpace L]

theorem flag_compare (a : Rect.flags D K) {l m : L} (he : l*m⁻¹ ∈ D) : a.val l = a.val m := by
  simpa only [inv_mul_cancel_right,MonoidHom.one_apply,one_mul] using
    a.property.1 ⟨l*m⁻¹,he⟩ m

def piece (B J : Subgroup G) (s : L →* G) (a : Rect.flags D K) (y : G) : K :=
  if hp : y ∈ Patch B s J then a.val hp.choose_spec.2.choose else 0

variable (H : Chart B U D s)
include H in
theorem piece_eval (hj : J ≤ U) (a : Rect.flags D K) {b u : G}
    (hb : b ∈ B) (l : L) (hu : u ∈ U) :
    piece B J s a (b*s l*u) = if u ∈ J then a.val l else 0 := by
  unfold piece
  split
  · rename_i hp
    let c := hp.choose
    let m := hp.choose_spec.2.choose
    have hc : c ∈ B := hp.choose_spec.1
    obtain ⟨v,hv,he⟩ := hp.choose_spec.2.choose_spec
    have hx := H.eq_pair hb hc hu (hj hv) he
    rw [if_pos (hx.2.symm ▸ hv)]
    exact (flag_compare a hx.1).symm
  rename_i hn
  rw [if_neg (show u ∉ J from fun h ↦ hn ⟨_,hb,l,_,h,rfl⟩)]

include H in
theorem piece_left (hj : J ≤ U) (a : Rect.flags D K) {b : G} (hb : b ∈ B) (x : G) :
    piece B J s a (b*x) = piece B J s a x := by
  by_cases hx : x ∈ Patch B s J
  · obtain ⟨c,hc,l,u,hu,rfl⟩ := hx
    rw [← mul_assoc,← mul_assoc, piece_eval H hj a (B.mul_mem hb hc) l (hj hu),
      piece_eval H hj a hc l (hj hu)]
  simp only [piece,dif_neg hx,dif_neg (mt (patch_left hb).mp hx)]

include H in
theorem Chart.closed [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup L] [T2Space G]
    (hb : IsClosed (B : Set G)) (hd : Rect.CompactMod D)
    (hs : Continuous s) {A : Set G} (ha : IsCompact A) : IsClosed (Patch B s A) := by
  obtain ⟨M,hM,hm⟩ := hd
  open scoped Pointwise in
    have he : Patch B s A = (B : Set G) * ((s '' M) * A) := by
      ext x
      constructor
      · rintro ⟨b,hb,l,u,hu,rfl⟩
        obtain ⟨a,y,hy,rfl⟩ := hm l
        exact ⟨_,B.mul_mem hb (H.left _ a.prop),_,⟨_,⟨_,hy,rfl⟩,_,hu,rfl⟩,by
          simp only [map_mul,mul_assoc]⟩
      rintro ⟨b,hb,_,⟨_,⟨l,_,rfl⟩,u,hu,rfl⟩,rfl⟩
      exact ⟨_,hb,l,u,hu,(mul_assoc ..).symm⟩
    rw [he]
    exact hb.mul_right_of_isCompact ((hM.image hs).mul ha)

end BUFM.LLC
end

end


-- LTile
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors
open scoped Topology
open Filter
variable {G L K : Type u} [Group G] [Group L] [Field K]
    {B U J M : Subgroup G} {D : Subgroup L} {s : L →* G}
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace L] [IsTopologicalGroup L]

/-- Compact-open neighbourhoods inside the unipotent radical. -/
structure Level (U J : Subgroup G) : Prop where
  inside : J ≤ U
  compact : IsCompact (J : Set G)
  near : ∀ᶠ g in 𝓝 (1:G), g ∈ U → g ∈ J

structure Profile (B U : Subgroup G) (D : Subgroup L) (s : L →* G) : Prop extends Chart B U D s where
  base : Rect.CompactMod B
  factor : Rect.CompactMod D
  closed : IsClosed (B : Set G)
  cont : Continuous s
  tube : ∀ (W : Set L) (V : Set G), W ∈ 𝓝 (1:L) → V ∈ 𝓝 (1:G) →
    ∀ᶠ g in 𝓝 (1:G), ∃ b ∈ B, ∃ l ∈ W, ∃ u ∈ U, u ∈ V ∧ g = b * s l * u

namespace Profile
variable (T : Profile B U D s)
include T

theorem near_section {W : Set L} {V : Set G} (hW : W ∈ 𝓝 (1:L)) (hV : V ∈ 𝓝 (1:G))
    {b : G} (hb : b ∈ B) (l : L) (x : G) :
    ∀ᶠ y in 𝓝 (b * s l * x), ∃ a ∈ B, ∃ m ∈ W, ∃ u ∈ U, u ∈ V ∧
      y = a * s (m*l) * (u*x) := by
  have hw : Tendsto (fun u ↦ (s l)⁻¹ * u * s l) (𝓝 1) (𝓝 1) := by
    simpa using ((continuous_const.mul continuous_id).mul continuous_const :
      Continuous (fun u ↦ (s l)⁻¹ * u * s l)).tendsto 1
  let k := b * s l * x
  have hy : Tendsto (fun y ↦ b⁻¹ * y * x⁻¹ * (s l)⁻¹) (𝓝 k) (𝓝 1) := by
    have ht : Continuous (fun y ↦ b⁻¹ * y * x⁻¹ * (s l)⁻¹) :=
      ((continuous_const.mul continuous_id).mul continuous_const).mul continuous_const
    have he : b⁻¹ * k * x⁻¹ * (s l)⁻¹ = 1 := by unfold k; group
    simpa only [he] using ht.tendsto k
  filter_upwards [hy.eventually (T.tube _ _ hW (hw hV))] with y h
  obtain ⟨a,ha,m,hm,v,hv,hv',he⟩ := h
  refine ⟨b*a,B.mul_mem hb ha,m,hm,_,?_,hv',?_⟩
  · change (s l)⁻¹ * v * s l ∈ U
    simpa only [map_inv,inv_inv] using T.normal l⁻¹ _ hv
  change y = b*a * s (m*l) * (((s l)⁻¹*v*s l)*x)
  rw [map_mul]
  calc
    _ = b * (b⁻¹ * y * x⁻¹ * (s l)⁻¹) * (s l) * x := by group
    _ = _ := by rw [he]; group

variable [T2Space G]
theorem piece_lc (hJ : Level U J) (a : Rect.flags D K) :
    IsLocallyConstant (piece B J s a) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  by_cases hy : y ∈ Patch B s J
  · obtain ⟨b,hb,l,x,hx,rfl⟩ := hy
    change x ∈ J at hx
    let W := {m | a.val (m*l) = a.val l}
    have hW : W ∈ 𝓝 (1:L) :=
      ((flags_lc a).isOpen_fiber (a.val l) |>.preimage
        (continuous_id.mul continuous_const)).mem_nhds (by simp)
    let V := {u | u ∈ U → u ∈ J}
    filter_upwards [T.near_section hW (show V ∈ 𝓝 (1:G) from hJ.near) hb l x] with z hz
    obtain ⟨c,hc,m,hm,u,hu,hu',rfl⟩ := hz
    have huv : u*x ∈ J := J.mul_mem (hu' hu) hx
    rw [piece_eval T.toChart hJ.inside a hc _ (hJ.inside huv), if_pos huv,
        piece_eval T.toChart hJ.inside a hb _ (hJ.inside hx), if_pos hx]
    exact hm
  have hc := T.toChart.closed T.closed T.factor T.cont hJ.compact
  filter_upwards [hc.isOpen_compl.mem_nhds hy] with z hz
  simp only [piece,dif_neg (show z ∉ Patch B s J from hz),dif_neg hy]

def tile (hJ : Level U J) (K : Type u) [Field K] :
    Rect.flags D K →ₗ[K] Rect.flags B K where
  toFun a := ⟨piece B J s a,
    fun b x ↦ by simpa using piece_left T.toChart hJ.inside a b.prop x,
    smooth_from_compact T.base (T.piece_lc hJ a)
      (fun _ hb ↦ piece_left T.toChart hJ.inside a hb)⟩
  map_add' a b := by
    apply Subtype.ext
    funext x
    change piece B J s (a+b) x = piece B J s a x + piece B J s b x
    by_cases h : x ∈ Patch B s J
    · simp only [piece,dif_pos h]; rfl
    simp only [piece,dif_neg h,add_zero]
  map_smul' c a := by
    apply Subtype.ext
    funext x
    change piece B J s (c • a) x = c * piece B J s a x
    by_cases h : x ∈ Patch B s J
    · simp only [piece,dif_pos h]; rfl
    simp only [piece,dif_neg h,mul_zero]

theorem tile_eval (hJ : Level U J) (a : Rect.flags D K) {b u : G}
    (hb : b ∈ B) (l : L) (hu : u ∈ U) :
    (T.tile hJ K a).val (b*s l*u) = if u ∈ J then a.val l else 0 :=
  piece_eval T.toChart hJ.inside a hb _ hu

theorem tile_other (hJ : Level U J) (a : Rect.flags D K) {x : G} (h : x ∉ Patch B s J) :
    (T.tile hJ K a).val x = 0 := dif_neg h
end Profile

end BUFM.LLC
end

end


-- LTileSum
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors
open scoped Topology
open Filter
variable {G L K : Type u} [Group G] [Group L] [Field K]
    {B U J M : Subgroup G} {D : Subgroup L} {s : L →* G}
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace L] [IsTopologicalGroup L]

abbrev rightAction (B : Subgroup G) (K : Type u) [Field K] : G →* End K (Rect.flags B K) :=
  Rect.shift B 1
@[simp] theorem right_val (f : Rect.flags B K) (g x : G) :
    (rightAction B K g f).val x = f.val (x*g) := by
  change (1 : G →* K) g * f.val (x*g) = _
  rw [MonoidHom.one_apply,one_mul]

theorem right_smooth : LocallyFixed (rightAction B K) := by
  intro f
  filter_upwards [f.property.2] with g hg
  apply Subtype.ext
  funext x
  rw [right_val,hg]

theorem Level.quotient (hj : Level U J) (hm : Level U M) :
    Finite (M ⧸ J.subgroupOf M) := by
  have ht : Tendsto (Subtype.val : M → G) (𝓝 1) (𝓝 1) := continuous_subtype_val.tendsto 1
  have ho : IsOpen (J.subgroupOf M : Set M) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g:=1)
    filter_upwards [ht.eventually hj.near] with x hx
    exact hx (hm.inside x.prop)
  letI := isCompact_iff_compactSpace.mp hm.compact
  apply Set.finite_univ_iff.mp
  apply (compact_cosets isCompact_univ ho).subset
  exact fun x _ ↦ ⟨x.out,Set.mem_univ _,QuotientGroup.out_eq' _⟩

theorem right_total {V : Type u} [AddCommGroup V] [Module K V] {r : G →* End K V} (f : V)
    [Fintype (G ⧸ J)] (h : Invariant r J f) :
    Invariant r ⊤ (∑ x : G ⧸ J, r x.out f) := by
  intro g _
  rw [map_sum]
  exact Fintype.sum_equiv (MulAction.toPerm g : Equiv.Perm (G ⧸ J))
    _ _ (fun i ↦ (h.out g i).symm)

namespace Profile
variable (T : Profile B U D s) [T2Space G]
include T

theorem tile_fixed (hJ : Level U J) (a : Rect.flags D K) :
    Invariant (rightAction B K) J (T.tile hJ K a) := by
  intro j hj
  apply Subtype.ext
  funext x
  rw [right_val]
  by_cases hx : x ∈ Patch B s J
  · obtain ⟨b,hb,l,u,hu,rfl⟩ := hx
    change u ∈ J at hu
    have h : u*j ∈ J := J.mul_mem hu hj
    rw [mul_assoc, T.tile_eval hJ _ hb l (hJ.inside h),if_pos h,
      T.tile_eval hJ _ hb l (hJ.inside hu),if_pos hu]
  rw [T.tile_other hJ _ (mt (patch_right hj).mp hx),T.tile_other hJ _ hx]

theorem add_tile (hJ : Level U J) (hM : Level U M) (hle : J ≤ M) (a : Rect.flags D K)
    [Fintype (M ⧸ J.subgroupOf M)] :
    ∑ q : M ⧸ J.subgroupOf M, rightAction B K q.out.val (T.tile hJ K a) = T.tile hM K a := by
  let A := J.subgroupOf M
  let v := T.tile hJ K a
  let t := (rightAction B K).comp M.subtype
  let Q := M ⧸ A
  let w := ∑ q : Q, t q.out v
  have hi : Invariant t A v := fun m hm ↦ T.tile_fixed hJ a _ hm
  have hw : Invariant t ⊤ w := right_total v hi
  have sum (x : G) : w.val x = ∑ q : Q, v.val (x*q.out.val) := by
    let ev : Rect.flags B K →ₗ[K] K := {
      toFun f := f.val x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    change ev (∑ q : Q, t q.out v) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ right_val _ _ _
  change w = T.tile hM K a
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ Patch B s M
  · obtain ⟨b,hb,l,u,hu,rfl⟩ := hx
    change u ∈ M at hu
    have he : w.val (b*s l*u) = w.val (b*s l) := by
      have e : rightAction B K u w = w := hw ⟨u,hu⟩ trivial
      rw [← right_val,e]
    rw [he,T.tile_eval hM _ hb l (hM.inside hu),if_pos hu,sum]
    let q₀ : Q := ↑(1:M)
    rw [Finset.sum_eq_single_of_mem q₀ (Finset.mem_univ _)]
    · have h₁ : q₀.out.val ∈ J := by
        have h' : (1:M)⁻¹ * q₀.out ∈ A :=
          QuotientGroup.eq.mp (QuotientGroup.out_eq' q₀).symm
        rw [inv_one,one_mul] at h'
        exact h'
      change (T.tile hJ K a).val (b*s l*q₀.out.val) = _
      rw [T.tile_eval hJ _ hb l (hJ.inside h₁),if_pos h₁]
    intro q _ hq
    have hn : q.out.val ∉ J := by
      intro hj
      apply hq
      rw [← QuotientGroup.out_eq' q]
      exact QuotientGroup.eq.mpr (show q.out⁻¹ * (1:M) ∈ A by
        rw [mul_one];exact A.inv_mem hj)
    change (T.tile hJ K a).val (b*s l*q.out.val) = _
    rw [T.tile_eval hJ _ hb l (hM.inside q.out.prop),if_neg hn]
  rw [T.tile_other _ _ hx,sum]
  refine Finset.sum_eq_zero ?_
  intro q _
  exact T.tile_other hJ _ fun h ↦ hx ((patch_right q.out.prop).mp (patch_mono hle h))

theorem compare_tile [CharZero K] (hJ : Level U J) (hM : Level U M) (hle : J ≤ M) :
    ∃ c : K, c ≠ 0 ∧ ∀ a : Rect.flags D K,
      T.tile hM K a - c • T.tile hJ K a ∈ Delta (rightAction B K) U := by
  letI := hJ.quotient hM
  letI := Fintype.ofFinite (M ⧸ J.subgroupOf M)
  refine ⟨(Fintype.card (M ⧸ J.subgroupOf M) : K),Nat.cast_ne_zero.mpr Fintype.card_pos.ne',?_⟩
  intro a
  rw [← T.add_tile hJ hM hle a,Nat.cast_smul_eq_nsmul]
  have he : Fintype.card (M ⧸ J.subgroupOf M) • T.tile hJ K a =
      ∑ _ : M ⧸ J.subgroupOf M, T.tile hJ K a := by rw [Finset.sum_const,Finset.card_univ]
  rw [he,← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun q _ ↦ diff _ (hM.inside q.out.prop) _
end Profile

end BUFM.LLC
end

end


-- LScale
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors
open scoped Topology
open Filter
variable {G L K : Type u} [Group G] [Group L] [Field K]
    {B U J M : Subgroup G} {D : Subgroup L} {s : L →* G}
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace L] [IsTopologicalGroup L]

def Ample (U : Subgroup G) : Prop :=
  ∀ A : Set G, IsCompact A → A ⊆ U → ∃ M : Subgroup G, Level U M ∧ A ⊆ M

def Raises (U : Subgroup G) (g : G) : Prop :=
  ∀ J : Subgroup G, Level U J → ∃ M : Subgroup G, Level U M ∧ J ≤ M ∧ g ∈ M.normalizer

namespace Profile
variable (T : Profile B U D s)
include T

theorem inverse_normal (l : L) {u : G} (hu : u ∈ U) : (s l)⁻¹ * u * s l ∈ U := by
  simpa only [map_inv,inv_inv] using T.normal l⁻¹ u hu

theorem right_patch (l : L) {x : G} (hx : x ∈ Patch B s U) :
    x * s l ∈ Patch B s U := by
  obtain ⟨b,hb,m,u,hu,rfl⟩ := hx
  exact ⟨_,hb,m*l,_,T.inverse_normal l hu,by rw [map_mul]; group⟩

theorem level_conj (hJ : Level U J) (l : L) :
    Level U (J.comap (MulAut.conj (s l)⁻¹).toMonoidHom) := by
  let f : G → G := fun x ↦ s l * x * (s l)⁻¹
  have h (x : G) : x ∈ J.comap (MulAut.conj (s l)⁻¹).toMonoidHom ↔
      (s l)⁻¹*x*s l ∈ J := by
    change (s l)⁻¹*x*((s l)⁻¹)⁻¹ ∈ J ↔ _
    rw [inv_inv]
  constructor
  · intro x hx
    have hu := T.normal l _ (hJ.inside ((h x).mp hx))
    simpa only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using hu
  · have he : (J.comap (MulAut.conj (s l)⁻¹).toMonoidHom : Set G) = f '' (J : Set G) := by
      ext x
      rw [SetLike.mem_coe,h]
      exact ⟨fun hx ↦ ⟨_,hx,by unfold f; group⟩,by
        rintro ⟨x,hx,rfl⟩; simpa [f,mul_assoc] using hx⟩
    rw [he]
    exact hJ.compact.image ((continuous_const.mul continuous_id).mul continuous_const)
  have ht : Tendsto (fun x ↦ (s l)⁻¹*x*s l) (𝓝 1) (𝓝 1) := by
    simpa using ((continuous_const.mul continuous_id).mul continuous_const :
      Continuous (fun x ↦ (s l)⁻¹*x*s l)).tendsto 1
  filter_upwards [ht.eventually hJ.near] with x hx
  exact fun hu ↦ (h x).mpr (hx (T.inverse_normal l hu))

variable [T2Space G]
theorem translate_tile (hJ : Level U J) (hM : Level U M) (l : L)
    (h : ∀ x, x ∈ M ↔ (s l)⁻¹*x*s l ∈ J) (a : Rect.flags D K) :
    rightAction B K (s l) (T.tile hJ K a) =
      T.tile hM K (rightAction D K l a) := by
  apply Subtype.ext
  funext x
  rw [right_val]
  by_cases hx : x ∈ Patch B s U
  · obtain ⟨b,hb,m,u,hu,rfl⟩ := hx
    have he : b * s m * u * s l = b * s (m*l) * ((s l)⁻¹ * u * s l) := by
      rw [map_mul]; group
    rw [he,T.tile_eval hJ a hb _ (T.inverse_normal l hu),T.tile_eval hM _ hb _ hu,h,right_val]
  have h₁ : x*s l ∉ Patch B s J := by
    intro h
    have hy := T.right_patch l⁻¹ (patch_mono hJ.inside h)
    rw [map_inv,mul_inv_cancel_right] at hy
    exact hx hy
  rw [T.tile_other hJ _ h₁,T.tile_other hM _ (fun h ↦ hx (patch_mono hM.inside h))]

variable [CharZero K]
theorem tile_scale (h : Ample U) (hJ : Level U J) (l : L) :
    ∃ c : K, c ≠ 0 ∧ ∀ a : Rect.flags D K,
      rightAction B K (s l) (T.tile hJ K a) - c • T.tile hJ K (rightAction D K l a) ∈
        Delta (rightAction B K) U := by
  let R := J.comap (MulAut.conj (s l)⁻¹).toMonoidHom
  have hR : Level U R := T.level_conj hJ l
  obtain ⟨M,hM,he⟩ := h _ (hJ.compact.union hR.compact)
    (Set.union_subset hJ.inside hR.inside)
  obtain ⟨u,hu,hu'⟩ := T.compare_tile (K:=K) hJ hM (fun _ hx ↦ he (.inl hx))
  obtain ⟨v,hv,hv'⟩ := T.compare_tile (K:=K) hR hM (fun _ hx ↦ he (.inr hx))
  refine ⟨v⁻¹*u,mul_ne_zero (inv_ne_zero hv) hu,fun a ↦ ?_⟩
  have hr (x : G) : x ∈ R ↔ (s l)⁻¹ * x * s l ∈ J := by
    change (s l)⁻¹*x*((s l)⁻¹)⁻¹ ∈ J ↔ _
    rw [inv_inv]
  rw [T.translate_tile hJ hR l hr]
  let b := rightAction D K l a
  have ht := (Delta (rightAction B K) U).sub_mem (hu' b) (hv' b)
  rw [sub_sub_sub_cancel_left] at ht
  have hx := (Delta (rightAction B K) U).smul_mem v⁻¹ ht
  rwa [smul_sub,inv_smul_smul₀ hv,smul_smul] at hx

theorem tile_unipotent (hJ : Level U J) {l : L} (h : Raises U (s l))
    (a : Rect.flags D K) :
    rightAction B K (s l) (T.tile hJ K a) - T.tile hJ K (rightAction D K l a) ∈
      Delta (rightAction B K) U := by
  obtain ⟨M,hM,hle,hg⟩ := h J hJ
  obtain ⟨c,hc,hc'⟩ := T.compare_tile (K:=K) hJ hM hle
  have he (x : G) : x ∈ M ↔ (s l)⁻¹ * x * s l ∈ M := by
    simpa using Subgroup.mem_normalizer_iff.mp (M.normalizer.inv_mem hg) x
  have ht := delta_norm (T.normal l) (hc' a)
  rw [map_sub,map_smul,T.translate_tile hM hM l he] at ht
  have hz := (Delta (rightAction B K) U).sub_mem (hc' (rightAction D K l a)) ht
  rw [sub_sub_sub_cancel_left] at hz
  apply (Submodule.smul_mem_iff _ hc).mp
  rw [smul_sub]
  exact hz
end Profile

end BUFM.LLC
end

end


-- LCover
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors
open scoped Topology
open Filter
variable {G L K : Type u} [Group G] [Group L] [Field K]
    {B U J M : Subgroup G} {D : Subgroup L} {s : L →* G}
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace L] [IsTopologicalGroup L]

def carriedBy (B : Subgroup G) (K : Type u) [Field K] (S : Set G) :
    Submodule K (Rect.flags B K) where
  carrier := {f | ∀ x, x ∉ S → f.val x = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := by
    intro f g hf hg x hx
    change f.val x + g.val x = 0
    rw [hf x hx,hg x hx,add_zero]
  smul_mem' := by
    intro c f hf x hx
    change c * f.val x = 0
    rw [hf x hx,mul_zero]

theorem project_support [CharZero K] (hM : IsCompact (M : Set G))
    (S : Set G) (hm : ∀ m ∈ M, ∀ x, x*m ∈ S → x ∈ S)
    {f : Rect.flags B K} (hf : ∀ x, x ∉ S → f.val x = 0) :
    ∃ g : Rect.flags B K, Invariant (rightAction B K) M g ∧
      (∀ x, x ∉ S → g.val x = 0) ∧ f - g ∈ Delta (rightAction B K) M := by
  have hs := (right_smooth (B:=B) (K:=K)).compact _ hM
  obtain ⟨g,hg,hd⟩ := average_mod hs f
  have hi : Invariant (rightAction B K) M g := fun _ ha ↦ hg ⟨_,ha⟩
  refine ⟨g,hi,?_,hd⟩
  change g ∈ carriedBy B K S
  by_contra hn
  have h : ∀ m ∈ M, ∀ v ∈ carriedBy B K S, rightAction B K m v ∈ carriedBy B K S := by
    intro m hm' v hv x hx
    rw [right_val]
    exact hv _ (mt (hm m hm' x) hx)
  exact fixed_separate hs h hn hi (Submodule.mem_sup.mpr ⟨f,hf,_,
    (Delta (rightAction B K) M).neg_mem hd,by abel⟩)

namespace Profile
variable (T : Profile B U D s)
include T

def sectionAt (g : Rect.flags B K) : Rect.flags D K := by
  have hf : ∀ d ∈ D, ∀ x, g.val (s (d*x)) = g.val (s x) := by
    intro d hd x
    rw [map_mul]
    simpa using g.property.1 ⟨s d,T.left d hd⟩ (s x)
  exact ⟨g.val ∘ s,fun d x ↦ by simpa using hf d d.prop x,
    smooth_from_compact T.factor ((flags_lc g).comp_continuous T.cont) hf⟩

variable [T2Space G]
theorem supported_eq (hM : Level U M) {g : Rect.flags B K}
    (hg : Invariant (rightAction B K) M g) (h : ∀ x, x ∉ Patch B s M → g.val x = 0) :
    g = T.tile hM K (T.sectionAt g) := by
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ Patch B s M
  · obtain ⟨b,hb,l,u,hu,rfl⟩ := hx
    change u ∈ M at hu
    rw [T.tile_eval _ _ hb _ (hM.inside hu),if_pos hu,← right_val g u,hg _ hu]
    change g.val (b*s l) = g.val (s l)
    simpa using g.property.1 ⟨b,hb⟩ (s l)
  rw [h x hx,T.tile_other hM _ hx]

theorem represent [CharZero K] (ha : Ample U) (hJ : Level U J) (f : Rect.flags B K)
    (hf : ∃ A : Set G, IsCompact A ∧ A ⊆ U ∧ ∀ x, x ∉ Patch B s A → f.val x = 0) :
    ∃ a : Rect.flags D K, f - T.tile hJ K a ∈ Delta (rightAction B K) U := by
  obtain ⟨A,hA,hu,hf⟩ := hf
  obtain ⟨M,hM,hle⟩ := ha _ (hA.union hJ.compact) (Set.union_subset hu hJ.inside)
  have h₁ : A ⊆ M := fun _ h ↦ hle (.inl h)
  have h₂ : J ≤ M := fun _ h ↦ hle (.inr h)
  obtain ⟨g,hg,hp,hd⟩ := project_support hM.compact (Patch B s M)
    (fun _ h _ ↦ (patch_right h).mp) (f:=f) (fun x hn ↦ hf _ (fun h ↦ hn (patch_mono h₁ h)))
  obtain ⟨c,_,hc⟩ := T.compare_tile (K:=K) hJ hM h₂
  refine ⟨c • T.sectionAt g,?_⟩
  rw [map_smul,← sub_add_sub_cancel f g]
  apply Submodule.add_mem _ (delta_mono _ hM.inside hd)
  have hh := hc (T.sectionAt g)
  rw [← T.supported_eq hM hg hp] at hh
  exact hh

theorem generates [CharZero K] (ha : Ample U) (hJ : Level U J)
    (Q : Submodule K (Rect.flags B K))
    (h : ∀ f : Rect.flags B K, ∃ g : Rect.flags B K, f-g ∈ Q ∧
      ∃ A : Set G, IsCompact A ∧ A ⊆ U ∧ ∀ x, x ∉ Patch B s A → g.val x = 0) :
    (⊤ : Submodule K (Rect.flags B K)) ≤ Q ⊔ Delta (rightAction B K) U ⊔
      LinearMap.range (T.tile hJ K) := by
  intro f _
  obtain ⟨g,hg,hf⟩ := h f
  obtain ⟨a,ha⟩ := T.represent ha hJ g hf
  refine Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup.mpr ⟨_,hg,_,ha,rfl⟩,_,⟨a,rfl⟩,?_⟩
  abel
end Profile

end BUFM.LLC
end

end


-- LProject
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors Control Control.Steinberg
variable {ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F] {S : Set ι}

theorem block_lower {l : Grp S F} (h : l ∈ DB S F) : block S F l ∈ lower ι F := by
  apply lower_iff.mpr
  refine split_index (S:=S) ?_ ?_
  · intro i
    refine split_index (S:=S) (fun j h' ↦ (valLL l i j).trans (lower_iff.mp h.1 i j h'))
      (fun j _ ↦ valLR l i j)
  intro i
  refine split_index (S:=S) (fun j _ ↦ valRL l i j)
    (fun j h' ↦ (valRR l i j).trans (lower_iff.mp h.2 i j h'))

theorem block_upper {l : Grp S F} (h : l ∈ DU S F) : block S F l ∈ Nplus ι F := by
  apply nplus_iff.mpr
  constructor
  · refine split_index (S:=S) ?_ ?_
    · intro i
      refine split_index (S:=S) (fun j h' ↦ (valLL l i j).trans ((nplus_iff.mp h.1).1 i j h'))
        (fun j _ ↦ valLR l i j)
    intro i
    refine split_index (S:=S) (fun j _ ↦ valRL l i j)
      (fun j h' ↦ (valRR l i j).trans ((nplus_iff.mp h.2).1 i j h'))
  refine split_index (S:=S) (fun i ↦ (valLL l i i).trans ((nplus_iff.mp h.1).2 i))
    (fun i ↦ (valRR l i i).trans ((nplus_iff.mp h.2).2 i))

theorem block_chart (hs : ProperCut S) :
    Chart (lower ι F) (radical S F) (DB S F) (block S F) where
  left _ := block_lower
  normal := block_normal
  unique l u hu h := by
    obtain ⟨a,ha⟩ := cut_rad.mp hu
    have he : cut S (block S F l * u).val =
        fromBlocks l.1.val (l.1.val*a) 0 l.2.val := by
      rw [Units.val_mul,cut_mul,cut_block,ha,Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_one,add_zero,zero_add]
    have hl : l ∈ DB S F := by
      constructor
      · apply lower_iff.mpr
        intro i j hij
        exact (congrArg (fun m ↦ m (Sum.inl i) (Sum.inl j)) he.symm).trans
          (lower_iff.mp h i j hij)
      apply lower_iff.mpr
      intro i j hij
      exact (congrArg (fun m ↦ m (Sum.inr i) (Sum.inr j)) he.symm).trans
        (lower_iff.mp h i j hij)
    refine ⟨hl,opposite_disjoint ?_ (radical_upper hs.2 hu)⟩
    simpa using (lower _ _).mul_mem ((lower _ _).inv_mem (block_lower hl)) h

def project (hs : ProperCut S) (x : Nplus ι F) := corner hs (x:=(x:GL ι F)) (.inr x.prop)
def residual (hs : ProperCut S) (x : Nplus ι F) := (block S F (project hs x))⁻¹ * x.val

@[simp] theorem project_one (hs : ProperCut S) : project hs (1:Nplus ι F) = 1 := by
  apply Prod.ext <;> apply Units.ext
  · ext i j
    exact unit_LL i j
  ext i j
  exact unit_LL (S:=Sᶜ) i j

@[simp] theorem residual_one (hs : ProperCut S) : residual hs (1:Nplus ι F) = 1 := by
  simp only [residual,project_one,map_one,inv_one,one_mul,Subgroup.coe_one]

theorem residual_mem (hs : ProperCut S) (x : Nplus ι F) :
    residual hs x ∈ radical S F := upper_split hs x.prop

theorem project_mem (hs : ProperCut S) (x : Nplus ι F) :
    project hs x ∈ DU S F := corner_mem_upper hs x.prop

theorem project_mul (hs : ProperCut S) (x : Nplus ι F) :
    block S F (project hs x) * residual hs x = x.val := mul_inv_cancel_left _ _

variable [TopologicalSpace F] [IsTopologicalRing F]
theorem project_cont (hs : ProperCut S) : Continuous (project (F:=F) hs) := by
  apply Continuous.prodMk
  · apply Units.continuous_iff.mpr
    constructor <;> apply continuous_matrix <;> intro i j
    · exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem i.val j.val
    exact (Units.continuous_val.comp continuous_subtype_val.inv).matrix_elem i.val j.val
  apply Units.continuous_iff.mpr
  constructor <;> apply continuous_matrix <;> intro i j
  · exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem i.val j.val
  exact (Units.continuous_val.comp continuous_subtype_val.inv).matrix_elem i.val j.val

theorem residual_cont (hs : ProperCut S) : Continuous (residual (F:=F) hs) :=
  (block_cont.comp (project_cont hs)).inv.mul continuous_subtype_val

end BUFM.LLC
end

end


-- LProduct
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Matrix Jacquet Jacquet.Factors Filter Topology
variable {G H K : Type u} [Group G] [Group H] [Field K] [TopologicalSpace G]
    [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    {A : Subgroup G} {B : Subgroup H}

theorem flag_left (a : Rect.flags A K) {u : G} (hu : u ∈ A) (x : G) :
    a.val (u*x) = a.val x := by simpa using a.property.1 ⟨u,hu⟩ x

def prodFlag (a : Rect.flags A K) (b : Rect.flags B K) : Rect.flags (A.prod B) K := by
  refine ⟨fun p ↦ a.val p.1 * b.val p.2,?_,?_⟩
  · intro c x
    dsimp only
    rw [Prod.fst_mul,Prod.snd_mul,flag_left a c.prop.1,flag_left b c.prop.2,MonoidHom.one_apply,one_mul]
  have hf : Tendsto Prod.fst (𝓝 (1:G×H)) (𝓝 (1:G)) := continuous_fst.tendsto _
  have hs : Tendsto Prod.snd (𝓝 (1:G×H)) (𝓝 (1:H)) := continuous_snd.tendsto _
  filter_upwards [hf.eventually a.property.2,hs.eventually b.property.2] with p hp hp'
  intro x
  rw [Prod.fst_mul,Prod.snd_mul,hp,hp']

def prodLeft (A : Subgroup G) (b : Rect.flags B K) :
    Rect.flags A K →ₗ[K] Rect.flags (A.prod B) K where
  toFun a := prodFlag a b
  map_add' _ _ := Subtype.ext (funext fun _ ↦ add_mul ..)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ mul_assoc ..)

def prodRight (B : Subgroup H) (a : Rect.flags A K) :
    Rect.flags B K →ₗ[K] Rect.flags (A.prod B) K where
  toFun b := prodFlag a b
  map_add' _ _ := Subtype.ext (funext fun _ ↦ mul_add ..)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ mul_left_comm ..)

theorem prodLeft_translate (a : Rect.flags A K) (b : Rect.flags B K) (g : G) :
    rightAction (A.prod B) K (g,1) (prodFlag a b) = prodFlag (rightAction A K g a) b := by
  apply Subtype.ext
  funext p
  rw [right_val]
  change a.val (p.1*g) * b.val (p.2*1) = (rightAction A K g a).val p.1 * b.val p.2
  rw [right_val,mul_one]

theorem prodRight_translate (a : Rect.flags A K) (b : Rect.flags B K) (g : H) :
    rightAction (A.prod B) K (1,g) (prodFlag a b) = prodFlag a (rightAction B K g b) := by
  apply Subtype.ext
  funext p
  rw [right_val]
  change a.val (p.1*1) * b.val (p.2*g) = a.val p.1 * (rightAction B K g b).val p.2
  rw [right_val,mul_one]

def flagRow (f : Rect.flags (A.prod B) K) (x : G) : Rect.flags B K := by
  refine ⟨fun y ↦ f.val (x,y),?_,?_⟩
  · intro b y
    have h := flag_left f (u:=(1,b.val)) ⟨A.one_mem,b.prop⟩ (x,y)
    simpa using h
  have h : Tendsto (fun y ↦ ((1:G),y)) (𝓝 (1:H)) (𝓝 1) :=
    (continuous_const.prodMk continuous_id).tendsto _
  filter_upwards [h.eventually f.property.2] with y hy
  intro z
  simpa using hy (x,z)

theorem row_smooth (f : Rect.flags (A.prod B) K) :
    ∀ᶠ g in 𝓝 (1:G), ∀ x, flagRow f (x*g) = flagRow f x := by
  have h : Tendsto (fun x ↦ (x,(1:H))) (𝓝 (1:G)) (𝓝 1) :=
    (continuous_id.prodMk continuous_const).tendsto _
  filter_upwards [h.eventually f.property.2] with g hg
  intro x
  apply Subtype.ext
  funext y
  change f.val (x*g,y) = _
  simpa using hg (x,y)

theorem row_left (f : Rect.flags (A.prod B) K) {g : G} (h : g ∈ A) (x : G) :
    flagRow f (g*x) = flagRow f x := by
  apply Subtype.ext
  funext y
  change f.val (g*x,y) = f.val (x,y)
  simpa using flag_left f (u:=(g,1)) ⟨h,B.one_mem⟩ (x,y)

theorem row_finite (f : Rect.flags (A.prod B) K) (hA : Rect.CompactMod A) :
    (Set.range (flagRow f)).Finite := by
  obtain ⟨M,hM,hm⟩ := hA
  letI := isCompact_iff_compactSpace.mp hM
  have h : IsLocallyConstant (flagRow f) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have ht : Tendsto (fun y ↦ x⁻¹*y) (𝓝 x) (𝓝 1) := by
      simpa using (continuous_const.mul continuous_id : Continuous (fun y ↦ x⁻¹*y)).tendsto x
    filter_upwards [ht.eventually (row_smooth f)] with y hy
    simpa using hy x
  apply (h.comp_continuous (continuous_subtype_val : Continuous (Subtype.val : M → G))).range_finite.subset
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,x,hx,rfl⟩ := hm x
  exact ⟨⟨_,hx⟩,(row_left f a.prop x).symm⟩

def onRow (f : Rect.flags (A.prod B) K) (b : Rect.flags B K) : Rect.flags A K := by
  refine ⟨fun x ↦ if flagRow f x = b then 1 else 0,?_,?_⟩
  · intro a x
    dsimp only
    rw [row_left f a.prop,MonoidHom.one_apply,one_mul]
  filter_upwards [row_smooth f] with g hg
  intro x
  rw [hg]

theorem products_span {V : Type u} [AddCommGroup V] [Module K V] (hA : Rect.CompactMod A)
    (φ : Rect.flags (A.prod B) K →ₗ[K] V) :
    LinearMap.range φ ≤ Submodule.span K {v | ∃ a b, φ (prodFlag a b) = v} := by
  rintro _ ⟨f,rfl⟩
  let M := (row_finite f hA).toFinset
  have h : f = ∑ b ∈ M, prodFlag (onRow f b) b := by
    apply Subtype.ext
    funext p
    let ev : Rect.flags (A.prod B) K →ₗ[K] K :=
      ⟨⟨fun a ↦ a.val p,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
    change ev f = ev _
    rw [map_sum,Finset.sum_eq_single_of_mem (flagRow f p.1)
      (show flagRow f p.1 ∈ M by simp [M])]
    · change f.val p = (if flagRow f p.1 = flagRow f p.1 then (1:K) else 0) * f.val (p.1,p.2)
      simp
    intro b hb hne
    change (if flagRow f p.1 = b then (1:K) else 0) * b.val p.2 = 0
    rw [if_neg (Ne.symm hne),zero_mul]
  rw [h,map_sum]
  exact Submodule.sum_mem _ fun b _ ↦ Submodule.subset_span ⟨_,_,rfl⟩

end BUFM.LLC
end

end
