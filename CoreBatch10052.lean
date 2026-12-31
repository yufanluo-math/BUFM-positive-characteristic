import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Matrix.Basis


-- RedIHCElementary
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.HarishChandra

open Module
open scoped Classical
universe u v w
variable {C : Type u} [Field C] {V : Type v} [AddCommGroup V] [Module C V]
    {I : Type w} {H : I → End C V} {x : V}

def elementary (H : I → End C V) (x : V) (S : Finset I) : ℕ → V
  | 0 => x
  | n+1 => ∑ i ∈ S, H i (elementary H x (S.erase i) n)

lemma elementary_large (H : I → End C V) (x : V) (S : Finset I) (k : ℕ) (hk : S.card < k) :
    elementary H x S k = 0 := by
  induction k generalizing S with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ k ih =>
    rw [elementary]
    apply Finset.sum_eq_zero
    intro i hi
    have ht : (S.erase i).card < k := by
      rw [Finset.card_erase_of_mem hi]
      have := Finset.card_pos.mpr ⟨i,hi⟩
      omega
    rw [ih _ ht,map_zero]

lemma elementary_erase (hc : ∀ i j, Commute (H i) (H j))
    (x : V) (S : Finset I) (j : I) (hj : j ∈ S) (k : ℕ) :
    elementary H x S (k+1) = elementary H x (S.erase j) (k+1) +
      (k+1) • H j (elementary H x (S.erase j) k) := by
  induction k generalizing S with
  | zero =>
    simp only [elementary,Finset.sum_erase_add _ _ hj,zero_add,one_smul]
  | succ k ih =>
    conv_lhs => rw [elementary,← Finset.sum_erase_add _ _ hj]
    have he (i : I) (hi : i ∈ S.erase j) :
        H i (elementary H x (S.erase i) (k+1)) =
        H i (elementary H x ((S.erase j).erase i) (k+1)) +
        (k+1) • H j (H i (elementary H x ((S.erase j).erase i) k)) := by
      have hji : j ∈ S.erase i := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm,hj⟩
      rw [ih (S.erase i) hji,Finset.erase_right_comm,map_add,map_nsmul]
      exact congrArg (_ + (k+1) • ·) (DFunLike.congr_fun (hc i j).eq _)
    rw [Finset.sum_congr rfl he, Finset.sum_add_distrib,← Finset.smul_sum,← map_sum,
      add_assoc,add_smul (k+1) 1,one_smul]
    rfl

end BUFM.Jacquet.Whittaker.HarishChandra
end

end


-- RedIHCNewton
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.HarishChandra

open Module
open scoped Classical
universe u v w
variable {C : Type u} [Field C] {V : Type v} [AddCommGroup V] [Module C V]
    {I : Type w} {H : I → End C V} {x : V}


def factor (C : Type u) [Field C] : ℕ → C
  | 0 => 1
  | k+1 => -(((k+1:ℕ):C) * factor C k)

lemma factor_ne (C : Type u) [Field C] [CharZero C] (k : ℕ) : factor C k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k ih =>
    rw [factor]
    exact neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) ih)

variable [Fintype I] {T : ℕ → Submodule C V}

lemma newton (hc : ∀ i j, Commute (H i) (H j))
    (hs : ∀ i k, ∀ v ∈ T k, H i v ∈ T (k+1))
    (hp : ∀ k : ℕ, (∑ i, (H i ^ (k+1)) x) ∈ T (k+1)) (k : ℕ) :
    ∀ j, elementary H x (Finset.univ.erase j) k - factor C k • (H j ^ k) x ∈ T k := by
  induction k with
  | zero =>
    intro j
    simp only [elementary,factor,pow_zero,End.one_apply,one_smul,sub_self,Submodule.zero_mem]
  | succ k ih =>
    have he : elementary H x Finset.univ (k+1) ∈ T (k+1) := by
      have hm : ∑ i, H i (elementary H x (Finset.univ.erase i) k -
          factor C k • (H i ^ k) x) ∈ T (k+1) :=
        Submodule.sum_mem _ fun i _ => hs i _ _ (ih i)
      simp only [map_sub,map_smul,← End.mul_apply,← pow_succ',Finset.sum_sub_distrib,
        ← Finset.smul_sum] at hm
      have hz := (T (k+1)).add_mem hm ((T (k+1)).smul_mem (factor C k) (hp k))
      rw [sub_add_cancel] at hz
      exact hz
    intro j
    have hu := (T (k+1)).sub_mem he ((T (k+1)).smul_mem ((k+1:ℕ):C) (hs j _ _ (ih j)))
    rw [elementary_erase hc _ _ _ (Finset.mem_univ j),Nat.cast_smul_eq_nsmul,
      map_sub,map_smul,smul_sub, sub_sub_eq_add_sub] at hu
    rw [factor,neg_smul,mul_smul,Nat.cast_smul_eq_nsmul,pow_succ',End.mul_apply,sub_neg_eq_add]
    simpa only [add_assoc,add_sub_cancel_right,add_right_comm,add_sub_cancel_left,
      add_sub_assoc,sub_self,add_zero] using hu

theorem powers_drop [CharZero C] (hc : ∀ i j, Commute (H i) (H j))
    (hs : ∀ i k, ∀ v ∈ T k, H i v ∈ T (k+1))
    (hp : ∀ k : ℕ, (∑ i, (H i ^ (k+1)) x) ∈ T (k+1)) (j : I) :
    (H j ^ Fintype.card I) x ∈ T (Fintype.card I) := by
  have h := newton hc hs hp (Fintype.card I) j
  have ht : (Finset.univ.erase j).card < Fintype.card I :=
    by simpa only [Finset.card_univ] using Finset.card_erase_lt_of_mem (Finset.mem_univ j)
  rw [elementary_large _ _ _ _ ht,zero_sub] at h
  have he := (T _).smul_mem (factor C (Fintype.card I))⁻¹ ((T _).neg_mem h)
  rwa [neg_neg,inv_smul_smul₀ (factor_ne _ _)] at he


end BUFM.Jacquet.Whittaker.HarishChandra
end

end


-- RedIHCWords
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.HarishChandra

open Module
open scoped Classical
universe u v w
variable {C : Type u} [Field C] {V : Type v} [AddCommGroup V] [Module C V]
    {I : Type w} {H : I → End C V} {x : V}


variable {T : ℕ → Submodule C V}

def word (H : I → End C V) : List I → End C V
  | [] => 1
  | j::w => H j * word H w

lemma commute_word (hc : ∀ i j, Commute (H i) (H j)) (j : I) (w : List I) :
    Commute (H j) (word H w) := by
  induction w with
  | nil => exact Commute.one_right _
  | cons i w ih => exact (hc j i).mul_right ih

lemma move_power (hs : ∀ i k, ∀ v ∈ T k, H i v ∈ T (k+1))
    (j : I) (a b : ℕ) (h : a ≤ b) (ha : (H j ^ a) x ∈ T a) : (H j ^ b) x ∈ T b := by
  induction b, h using Nat.le_induction with
  | base => exact ha
  | succ b _ ih =>
    rw [pow_succ',End.mul_apply]
    exact hs j _ _ ih

lemma repeated (hc : ∀ i j, Commute (H i) (H j))
    (hs : ∀ i k, ∀ v ∈ T k, H i v ∈ T (k+1))
    (w : List I) (j : I)
    (h : (H j ^ w.count j) x ∈ T (w.count j)) :
    word H w x ∈ T w.length := by
  induction w generalizing T x with
  | nil => simpa [word] using h
  | cons i w ih =>
    rw [List.length_cons,word]
    by_cases e : i = j
    · subst i
      rw [(commute_word hc j w).eq,End.mul_apply]
      rw [List.count_cons_self,pow_succ,End.mul_apply] at h
      exact ih (T:=fun k => T (k+1)) (fun i k => hs i (k+1)) h
    rw [List.count_cons_of_ne e] at h
    exact hs _ _ _ (ih hs h)

variable [Fintype I]
lemma repeated_index (w : List I) (h : Fintype.card I * Fintype.card I < w.length) :
    ∃ j : I, Fintype.card I ≤ w.count j := by
  by_contra! e
  have hc : ∑ j, w.count j = w.length :=
    by simpa only [Multiset.coe_count,Multiset.coe_card] using Multiset.sum_count_eq_card (m:=(w:Multiset I)) (fun _ _ => Finset.mem_univ _)
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (e j).le)
  rw [hc,Finset.sum_const,Finset.card_univ,smul_eq_mul] at ht
  exact (not_le_of_gt h) ht

theorem words_drop [CharZero C] (hc : ∀ i j, Commute (H i) (H j))
    (hs : ∀ i k, ∀ v ∈ T k, H i v ∈ T (k+1))
    (hp : ∀ k : ℕ, (∑ i, (H i ^ (k+1)) x) ∈ T (k+1))
    (w : List I) (h : Fintype.card I * Fintype.card I < w.length) :
    word H w x ∈ T w.length := by
  obtain ⟨j,hj⟩ := repeated_index w h
  exact repeated hc hs w j (move_power hs j _ _ hj (powers_drop hc hs hp j))


end BUFM.Jacquet.Whittaker.HarishChandra
end

end


-- RedIHCTrace
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.HarishChandra

open Module
open scoped Classical
universe u v w
variable {C : Type u} [Field C] {V : Type v} [AddCommGroup V] [Module C V]
    {I : Type w} {H : I → End C V} {x : V}


open Matrix
variable [Fintype I] [DecidableEq I]
variable {R : Type*} [Ring R] [Algebra C R]

def liftMatrix : Matrix I I C →+* Matrix I I R :=
  (algebraMap C R).mapMatrix

lemma trace_cross (B : Matrix I I C) (M : Matrix I I R) :
    (liftMatrix B * M).trace = (M * liftMatrix B).trace := by
  simp only [trace,diag_apply,Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact Algebra.commutes (B j i) (M i j)

lemma trace_left (T : R) (M : Matrix I I R) :
    (Matrix.scalar I T * M).trace = T * M.trace := by
  simp only [trace,diag_apply,Matrix.scalar_apply,Matrix.diagonal_mul,Finset.mul_sum]

lemma trace_right (T : R) (M : Matrix I I R) :
    (M * Matrix.scalar I T).trace = M.trace * T := by
  simp only [trace,diag_apply,Matrix.scalar_apply,Matrix.mul_diagonal,Finset.sum_mul]

lemma trace_commutator (T : R) (B : Matrix I I C) (M : Matrix I I R)
    (h : Matrix.scalar I T * M - M * Matrix.scalar I T =
      M * liftMatrix B - liftMatrix B * M) (m : ℕ) :
    Commute T (M ^ m).trace := by
  have hc : Commute (Matrix.scalar I T + liftMatrix B) M := by
    rw [Commute,SemiconjBy,add_mul,mul_add]
    exact (sub_eq_sub_iff_add_eq_add.mp h).trans (add_comm _ _)
  have ht := congrArg Matrix.trace (hc.pow_right m).eq
  rw [add_mul,mul_add,trace_add,trace_add,trace_left,trace_right,trace_cross] at ht
  exact add_right_cancel ht

lemma trace_equivariant (T : R) (B B' : Matrix I I C) (M : Matrix I I R)
    (hb : B * B' = 1) (hb' : B' * B = 1) (h : Commute (Matrix.scalar I T * liftMatrix B) M)
    (m : ℕ) : Commute T (M ^ m).trace := by
  have he : (liftMatrix B : Matrix I I R) * liftMatrix B' = 1 := by
    rw [← map_mul,hb,map_one]
  have ht := congrArg (fun Z => (Z * liftMatrix B').trace) (h.pow_right m).eq
  dsimp only at ht
  rw [mul_assoc (M ^ m),mul_assoc (Matrix.scalar I T) (liftMatrix B) (liftMatrix B'),
    he,mul_one,trace_right,mul_assoc (Matrix.scalar I T),mul_assoc,trace_left,
    mul_assoc (liftMatrix B),trace_cross,mul_assoc,← map_mul,hb',map_one,mul_one] at ht
  exact ht


end BUFM.Jacquet.Whittaker.HarishChandra
end

end


-- RedIPColumn
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Pivot
open Matrix Set
open scoped Classical Matrix
universe u v
variable {ι : Type u} [Fintype ι] [LinearOrder ι] [DecidableEq ι] {𝕜 : Type v} [Field 𝕜]
    {m a b i j : ι} {g h : Matrix ι ι 𝕜}


def block (m : ι) (g : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j => if m < i ∧ m < j then g i j else if i = j then 1 else 0

def delta (m : ι) (g : Matrix ι ι 𝕜) := (block m g).det

def rhs (m a : ι) (g : Matrix ι ι 𝕜) : ι → 𝕜 :=
  fun i => if m < i then -g i a else if i = a then 1 else 0

def col (m a : ι) (g : Matrix ι ι 𝕜) := (block m g).adjugate *ᵥ rhs m a g

def vec (m a : ι) (g : Matrix ι ι 𝕜) := g *ᵥ col m a g

lemma block_apply (m : ι) (g : Matrix ι ι 𝕜) (i j : ι) :
    block m g i j = if m < i ∧ m < j then g i j else if i = j then 1 else 0 := rfl

lemma block_column (m a : ι) (g : Matrix ι ι 𝕜) :
    block m g *ᵥ col m a g = delta m g • rhs m a g := by
  rw [col,mulVec_mulVec,mul_adjugate,smul_mulVec_assoc,one_mulVec]
  rfl

lemma block_small (hi : i ≤ m) (g : Matrix ι ι 𝕜) (x : ι → 𝕜) :
    (block m g *ᵥ x) i = x i := by
  simp only [mulVec,dotProduct,block_apply,not_lt.mpr hi,false_and,if_false,ite_mul,
    one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

lemma col_small (hi : i ≤ m) (a : ι) (g : Matrix ι ι 𝕜) :
    col m a g i = if i = a then delta m g else 0 := by
  have h := congrFun (block_column m a g) i
  rw [block_small hi,Pi.smul_apply,rhs,if_neg (not_lt.mpr hi)] at h
  simpa only [smul_eq_mul,mul_ite,mul_one,mul_zero] using h

lemma col_at (ha : a ≤ m) (g : Matrix ι ι 𝕜) : col m a g a = delta m g :=
  (col_small ha a g).trans (if_pos rfl)

lemma row_split (hi : m < i) (g : Matrix ι ι 𝕜) {x : ι → 𝕜}
    (ha : a ≤ m) (hx : ∀ j, j ≤ m → j ≠ a → x j = 0) :
    (g *ᵥ x) i = (block m g *ᵥ x) i + g i a * x a := by
  have ht : ∀ j, g i j * x j = block m g i j * x j + if j = a then g i a * x a else 0 := by
    intro j
    rw [block_apply]
    by_cases h : m < j
    · rw [if_pos ⟨hi,h⟩,if_neg ((ha.trans_lt h).ne'),add_zero]
    rw [if_neg (fun e => h e.2),if_neg ((le_of_not_gt h).trans_lt hi).ne',zero_mul,zero_add]
    split
    · next he => rw [he]
    next hn => rw [hx j (le_of_not_gt h) hn,mul_zero]
  have e := congrArg (fun f : ι → 𝕜 => ∑ j, f j) (funext ht)
  simpa only [mulVec,dotProduct,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] using e

lemma vec_large (hi : m < i) (ha : a ≤ m) (g : Matrix ι ι 𝕜) : vec m a g i = 0 := by
  have h : ∀ j, j ≤ m → j ≠ a → col m a g j = 0 :=
    fun j hj hja => (col_small hj a g).trans (if_neg hja)
  rw [vec,row_split hi g ha h,block_column,col_at ha,Pi.smul_apply,rhs,if_pos hi,
    smul_eq_mul,mul_neg,mul_comm (delta m g),neg_add_cancel]

lemma block_transpose (m : ι) (g : Matrix ι ι 𝕜) : block m gᵀ = (block m g)ᵀ := by
  ext i j
  simp only [transpose_apply,block_apply,and_comm,eq_comm]

lemma delta_transpose (m : ι) (g : Matrix ι ι 𝕜) : delta m gᵀ = delta m g := by
  rw [delta,block_transpose,det_transpose]
  rfl

lemma vec_symmetric (ha : a ≤ m) (hb : b ≤ m) (g : Matrix ι ι 𝕜)
    (hd : delta m g ≠ 0) : vec m a g b = vec m b gᵀ a := by
  have h : col m b gᵀ ⬝ᵥ vec m a g = vec m b gᵀ ⬝ᵥ col m a g := by
    rw [vec,vec,dotProduct_mulVec,← mulVec_transpose]
  have h₁ : col m b gᵀ ⬝ᵥ vec m a g = delta m g * vec m a g b := by
    rw [dotProduct,Finset.sum_eq_single b]
    · rw [col_at hb,delta_transpose]
    · intro j _ hj
      rcases le_or_gt j m with he|he
      · rw [col_small he,if_neg hj,zero_mul]
      rw [vec_large he ha,mul_zero]
    simp
  have h₂ : vec m b gᵀ ⬝ᵥ col m a g = delta m g * vec m b gᵀ a := by
    rw [dotProduct,Finset.sum_eq_single a]
    · rw [col_at ha,mul_comm]
    · intro j _ hj
      rcases le_or_gt j m with he|he
      · rw [col_small he,if_neg hj,mul_zero]
      rw [vec_large he hb,zero_mul]
    simp
  rw [h₁,h₂] at h
  exact mul_left_cancel₀ hd h


end BUFM.Jacquet.Whittaker.Pivot
end

end


-- RedIPRegular
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
noncomputable section
namespace BUFM.Jacquet.Whittaker.Pivot
open Matrix Set
open scoped Classical Matrix
universe u v
variable {ι : Type u} [Fintype ι] [LinearOrder ι] [DecidableEq ι] {𝕜 : Type v} [Field 𝕜]
    {m a b i j : ι} {g h : Matrix ι ι 𝕜}


def regular (m : ι) (g : Matrix ι ι 𝕜) : Prop := ∀ j, m < j → vec j j g j ≠ 0

def openCell (g : Matrix ι ι 𝕜) : Prop := ∀ j, vec j j g j ≠ 0

lemma block_row (hi : m < i) (g : Matrix ι ι 𝕜) {x : ι → 𝕜} (hx : ∀ j ≤ m, x j = 0) :
    (block m g *ᵥ x) i = (g *ᵥ x) i := by
  apply Finset.sum_congr rfl
  intro j _
  change block m g i j * x j = g i j * x j
  rcases le_or_gt j m with he|he
  · rw [hx _ he,mul_zero,mul_zero]
  rw [block_apply,if_pos ⟨hi,he⟩]

lemma singular : delta m g = 0 ↔
    ∃ x : ι → 𝕜, x ≠ 0 ∧ (∀ i ≤ m, x i = 0) ∧ (∀ i, m < i → (g *ᵥ x) i = 0) := by
  rw [delta,← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨x,hx,h⟩
    have he : ∀ i ≤ m, x i = 0 := fun i hi => by rw [← block_small hi g x,h];rfl
    refine ⟨x,hx,he,fun i hi => ?_⟩
    rw [← block_row hi g he,h]
    rfl
  rintro ⟨x,hx,he,hh⟩
  refine ⟨x,hx,funext fun i => ?_⟩
  rcases le_or_gt i m with hi|hi
  · exact (block_small hi _ _).trans (he _ hi)
  exact (block_row hi _ he).trans (hh _ hi)

theorem delta_ne (h : regular m g) : delta m g ≠ 0 := by
  intro hz
  let S := Finset.univ.filter fun j => m ≤ j ∧ delta j g = 0
  have hs : S.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,hz⟩⟩
  let b := S.max' hs
  obtain ⟨hb,hb'⟩ := (Finset.mem_filter.mp (S.max'_mem hs)).2
  change m ≤ b at hb
  change delta b g = 0 at hb'
  obtain ⟨x,hx,hsmall,hbig⟩ := singular.mp hb'
  let T := Finset.univ.filter fun j => x j ≠ 0
  have ht : T.Nonempty := by
    by_contra h'
    apply hx
    funext i
    exact not_ne_iff.mp fun hn => h' ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
  let a := T.min' ht
  have ha : x a ≠ 0 := (Finset.mem_filter.mp (T.min'_mem ht)).2
  have hba : b < a := lt_of_not_ge (fun e => ha (hsmall a e))
  have hv := h a (hb.trans_lt hba)
  let y : ι → 𝕜 := delta a g • x - x a • col a a g
  have he : g *ᵥ y = delta a g • (g *ᵥ x) - x a • vec a a g := by
    dsimp only [y]
    rw [mulVec_sub,mulVec_smul,mulVec_smul]
    rfl
  have hy : y ≠ 0 := by
    intro e
    have h' := congrFun he a
    simp only [e,mulVec_zero,Pi.zero_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hbig a hba,
      mul_zero,zero_sub,eq_neg_iff_add_eq_zero,zero_add] at h'
    exact mul_ne_zero ha hv h'
  have hs' : ∀ j ≤ a, y j = 0 := by
    intro j hj
    simp only [y,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,col_small hj]
    split
    · next e => rw [e,mul_comm,sub_self]
    next hne =>
      have hz : x j = 0 := not_ne_iff.mp (fun h' =>
        hne (le_antisymm hj (T.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))))
      rw [hz,mul_zero,mul_zero,sub_self]
  have hg : ∀ i, a < i → (g *ᵥ y) i = 0 := by
    intro i hi
    rw [he,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,vec_large hi le_rfl,hbig i (hba.trans hi),
      smul_zero,smul_zero,sub_zero]
  have hm : a ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hb.trans hba.le,singular.mpr ⟨y,hy,hs',hg⟩⟩
  exact not_lt_of_ge (S.le_max' _ hm) hba

lemma some_entry (hd : g.det ≠ 0) (h : regular m g) : ∃ a ≤ m, vec m m g a ≠ 0 := by
  by_contra! he
  have hz : g *ᵥ col m m g = 0 := funext fun a => (le_or_gt a m).elim
    (he a) (fun ha => vec_large ha le_rfl g)
  have hh : col m m g ≠ 0 := fun e => delta_ne h ((col_at le_rfl g).symm.trans (congrFun e m))
  exact hd (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_,hh,hz⟩)


end BUFM.Jacquet.Whittaker.Pivot
end

end
