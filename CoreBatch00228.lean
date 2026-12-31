import CoreBatch00191
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.Perm


-- Positive.InterpolatePower
section



/-! # Interpolation with evaluation points in the residue field -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

theorem recover {W : Submodule L V} {a : Fin n → L} (ha : Function.Injective a)
    (u : Fin n → V) (h : ∀ i, ∑ j, a i ^ j.val • u j ∈ W) (j : Fin n) : u j ∈ W := by
  let M := vandermonde a
  have hm : M⁻¹ * M = 1 := M.nonsing_inv_mul
    (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr ha))
  have ht : ∑ i, M⁻¹ j i • (∑ l, M i l • u l) ∈ W := by
    exact W.sum_mem fun i _ ↦ W.smul_mem _ (by simpa [M,vandermonde_apply] using h i)
  simp only [Finset.smul_sum,smul_smul] at ht
  rw [sum_comm] at ht
  simp only [← Finset.sum_smul,← Matrix.mul_apply,hm,Matrix.one_apply,
    ite_smul,one_smul,zero_smul,Fintype.sum_ite_eq] at ht
  exact ht

theorem coefficients [Finite k] {W : Submodule L V} (u : Fin n → V)
    (hn : n ≤ Nat.card k) (h : ∀ x, ∑ j, f x ^ j.val • u j ∈ W) (i : Fin n) :
    u i ∈ W := by
  letI := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card] at hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := k)
    (by rwa [Fintype.card_fin])
  exact recover (f.injective.comp e.injective) u (fun j ↦ h (e j)) i

end BUFM.Dwork.Binary

end
end


-- Positive.PowerVectors
section


/-! # Pure powers span after arbitrary field extension -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

abbrev Row (n : ℕ) (L : Type v) := Fin (n+1) → L

def curve (n : ℕ) (x y : L) : Row n L := fun i ↦ x^(n-i.val) * y^i.val

theorem span_curve [Finite k] (f : k →+* L) (hn : n < Nat.card k) :
    Submodule.span L (Set.range (fun x : k ↦ curve n 1 (f x))) = ⊤ := by
  let W := Submodule.span L (Set.range (fun x : k ↦ curve n 1 (f x)))
  let u : Fin (n+1) → Row n L := fun i ↦ Pi.single i 1
  have he (x : k) : ∑ i, f x ^ i.val • u i = curve n 1 (f x) := by
    ext i
    simp [Finset.sum_apply,u,Pi.single_apply,curve]
  have hu (i) : u i ∈ W :=
    coefficients u hn (f := f) (fun x ↦ by rw [he]; exact Submodule.subset_span (Set.mem_range_self x)) i
  apply top_unique
  intro v _
  have hv : ∑ i, v i • u i = v := by
    ext i
    simp [Finset.sum_apply,u,Pi.single_apply]
  rw [← hv]
  exact W.sum_mem fun i _ ↦ W.smul_mem _ (hu i)

theorem curve_spans [Finite k] (f : k →+* L) (hn : n < Nat.card k)
    {W : Submodule L (Row n L)} (hw : ∀ x, curve n 1 (f x) ∈ W) : W = ⊤ := by
  apply top_unique
  rw [← span_curve f hn]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hw)

theorem curve_ext [Finite k] (f : k →+* L) (hn : n < Nat.card k)
    {X Y : Row n L →ₗ[L] V} (h : ∀ x, X (curve n 1 (f x)) = Y (curve n 1 (f x))) :
    X = Y := by
  apply LinearMap.ext
  intro x
  have he : x ∈ Submodule.span L (Set.range (fun x : k ↦ curve n 1 (f x))) := by
    rw [span_curve f hn]
    trivial
  induction he using Submodule.span_induction with
  | mem _ hx => obtain ⟨t,rfl⟩ := hx; exact h t
  | zero => rw [map_zero,map_zero]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul a x _ hx => rw [map_smul,map_smul,hx]

end BUFM.Dwork.Binary

end
end


-- Positive.PowerTranslation
section


/-! # The coefficients of an upper unipotent translation on binary forms -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

def liftAt (n : ℕ) (L : Type v) [Field L] (j : Fin (n+1)) : Row n L →ₗ[L] Row n L where
  toFun v i := if h : i.val + j.val ≤ n then
    ↑((n - i.val).choose j.val) * v ⟨i.val+j.val,by omega⟩ else 0
  map_add' := by
    intro v w
    ext i
    simp only [Pi.add_apply]
    split <;> simp [mul_add]
  map_smul' := by
    intro r v
    ext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    split <;> simp [mul_left_comm]

def translation (n : ℕ) (t : L) : Row n L →ₗ[L] Row n L :=
  ∑ j : Fin (n+1), t^j.val • liftAt n L j

theorem translation_apply (t : L) (v : Row n L) :
    translation n t v = ∑ j : Fin (n+1), t^j.val • liftAt n L j v := by
  simp [translation,LinearMap.sum_apply]

theorem lift_curve (t a : L) (i : Fin (n+1)) :
    translation n t (curve n 1 a) i = (1+t*a)^(n-i.val)*a^i.val := by
  let u (j : ℕ) := (t*a)^j * 1^(n-i.val-j) * (↑((n-i.val).choose j):L) * a^i.val
  have hh : (1+t*a)^(n-i.val)*a^i.val = ∑ j ∈ range (n+1), u j := by
    rw [add_comm,add_pow,Finset.sum_mul]
    apply sum_subset (range_mono (show n-i.val+1 ≤ n+1 by omega))
    intro j hj hj'
    have hjl : n-i.val < j := by simp only [mem_range] at *;omega
    simp [u,Nat.choose_eq_zero_of_lt hjl]
  rw [hh,← Fin.sum_univ_eq_sum_range,translation_apply,Finset.sum_apply]
  refine sum_congr rfl (fun j _ ↦ ?_)
  simp only [Pi.smul_apply,smul_eq_mul,liftAt,LinearMap.coe_mk,AddHom.coe_mk]
  split
  · simp only [curve,u,one_pow,one_mul,mul_one,pow_add,mul_pow]
    ring
  · next he =>
    have hj : n-i.val < j.val := by omega
    simp [u,Nat.choose_eq_zero_of_lt hj]

end BUFM.Dwork.Binary

end
end


-- Positive.HighestTranslation
section


/-! # The last nonzero coefficient of a binary form -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

theorem maximal_slot {v : Row n L} (hv : v ≠ 0) :
    ∃ j, v j ≠ 0 ∧ ∀ i, j < i → v i = 0 := by
  classical
  let S := univ.filter (fun i ↦ v i ≠ 0)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hn : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine ⟨S.max' hn,(mem_filter.mp (S.max'_mem hn)).2,?_⟩
  intro i hi
  by_contra h
  exact not_lt.mpr (S.le_max' _ (mem_filter.mpr ⟨mem_univ _,h⟩)) hi

theorem extract {v : Row n L} {j : Fin (n+1)} (h : ∀ i, j < i → v i = 0) :
    liftAt n L j v = (↑(n.choose j.val) * v j) • curve n 1 0 := by
  ext i
  by_cases hi : i = 0
  · subst i
    simp [liftAt,curve,show j.val ≤ n by omega]
  have hi' : i.val ≠ 0 := fun he ↦ hi (Fin.ext he)
  simp only [liftAt,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,curve,
    zero_pow hi',mul_zero,smul_zero]
  split
  · next ht =>
    have hh : j < (⟨i.val+j.val,by omega⟩ : Fin (n+1)) := by
      change j.val < i.val + j.val
      omega
    rw [h _ hh,mul_zero]
  rfl

theorem choose_unit [CharP L p] [Fact p.Prime] (hp : n < p) (j : Fin (n+1)) :
    (↑(n.choose j.val):L) ≠ 0 := by
  rw [Ne,CharP.cast_eq_zero_iff _ p]
  intro h
  have hd : p ∣ n.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show j.val ≤ n by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  exact not_le.mpr hp (((Fact.out : p.Prime).dvd_factorial).mp hd)

theorem stable_pure [Finite k] [CharP L p] [Fact p.Prime] (hp : n < p) (f : k →+* L) (hn : n < Nat.card k)
    {W : Submodule L (Row n L)} (hw : W ≠ ⊥)
    (ht : ∀ x : k, ∀ v ∈ W, translation n (f x) v ∈ W) :
    curve n 1 0 ∈ W := by
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  obtain ⟨j,hj,he⟩ := maximal_slot hv'
  have hh : liftAt n L j v ∈ W := by
    exact coefficients (f := f) (fun h ↦ liftAt n L h v) hn
      (fun x ↦ by rw [← translation_apply]; exact ht x v hv) j
  rw [extract he] at hh
  have hz : (↑(n.choose j.val) : L) * v j ≠ 0 := mul_ne_zero (choose_unit hp j) hj
  simpa only [inv_smul_smul₀ hz] using W.smul_mem ((↑(n.choose j.val) : L) * v j)⁻¹ hh

end BUFM.Dwork.Binary

end
end


-- Positive.BinarySimple
section


/-! # Absolute simplicity from the two translation subgroups -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

theorem simple [Finite k] [CharP L p] [Fact p.Prime] (hp : n < p) (f : k →+* L)
    (hn : n < Nat.card k) {W : Submodule L (Row n L)}
    (up : ∀ t : k, ∃ u : Row n L →ₗ[L] Row n L,
      (∀ v ∈ W, u v ∈ W) ∧ ∀ a : k, u (curve n 1 (f a)) = curve n (1+f t * f a) (f a))
    (low : ∀ t : k, ∃ u : Row n L →ₗ[L] Row n L,
      (∀ v ∈ W, u v ∈ W) ∧ u (curve n 1 0) = curve n 1 (f t)) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hw : W = ⊥
  · exact Or.inl hw
  have hc : curve n 1 (0:L) ∈ W := by
    apply stable_pure hp f hn hw
    intro t
    obtain ⟨u,hu,he⟩ := up t
    have ht : translation n (f t) = u := by
      apply curve_ext f hn
      intro a
      rw [he]
      exact funext fun i ↦ lift_curve _ _ _
    rw [ht]
    exact hu
  right
  apply curve_spans f hn
  intro t
  obtain ⟨u,hu,he⟩ := low t
  rw [← he]
  exact hu _ hc

end BUFM.Dwork.Binary

end
end


-- Positive.BinaryMatrix
section


/-! # The divided-power matrix in binary coordinates -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

abbrev Two (k : Type*) := Matrix (Fin 2) (Fin 2) k
abbrev EndRow (n : ℕ) (k : Type*) := Matrix (Fin (n+1)) (Fin (n+1)) k

def coeff (x y : k) (n a : ℕ) : k := x^a * y^(n-a) * n.choose a

def sym (n : ℕ) (A : Two k) : EndRow n k :=
  Matrix.of fun i j ↦ ∑ a ∈ range (n-i.val+1), ∑ b ∈ range (i.val+1),
    if n-(a+b) = j.val then
      coeff (A 0 0) (A 0 1) (n-i.val) a * coeff (A 1 0) (A 1 1) i.val b
    else 0

theorem coord_sum {a b : ℕ} (h : a+b ≤ n) (z x y : k) :
    (∑ j : Fin (n+1), (if n-(a+b) = j.val then z else 0) * curve n x y j) =
      z * (x^(a+b) * y^(n-(a+b))) := by
  let r : Fin (n+1) := ⟨n-(a+b),by omega⟩
  rw [sum_eq_single r]
  · simp [r,curve,show n-(n-(a+b)) = a+b by omega]
  · intro j _ hj
    have hh : n-(a+b) ≠ j.val := fun e ↦ hj (Fin.ext e.symm)
    simp [hh]
  · simp

end BUFM.Dwork.Binary

end
end


-- Positive.BinaryEvaluation
section


/-! # Evaluation of the binary matrix on a pure power -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

theorem sym_curve (n : ℕ) (A : Two k) (x y : k) :
    sym n A *ᵥ curve n x y =
    curve n (A 0 0 * x + A 0 1 * y) (A 1 0 * x + A 1 1 * y) := by
  funext i
  simp only [mulVec,dotProduct,sym,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  change _ = (_ + _) ^ (n-i.val) * (_ + _) ^ i.val
  rw [add_pow,add_pow,sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [sum_comm,mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [mem_range] at ha hb
  rw [coord_sum (by omega : a+b ≤ n)]
  have he : n-(a+b) = n-i.val-a + (i.val-b) := by omega
  simp only [coeff,he,pow_add,mul_pow]
  ring

end BUFM.Dwork.Binary

end
end


-- Positive.CurveDetects
section


/-! # Pure powers determine the full matrix -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

theorem detect [Finite k] (f : k →+* L) (hn : n < Nat.card k) {A B : EndRow n L}
    (h : ∀ x : k, A *ᵥ curve n 1 (f x) = B *ᵥ curve n 1 (f x)) :
    A = B := by
  have e : A.mulVecLin = B.mulVecLin := curve_ext f hn h
  ext i j
  have he := LinearMap.congr_fun e (Pi.single j (1:L))
  have hr := congrFun he i
  simpa [mulVec_single] using hr

def point (n : ℕ) (v : Fin 2 → k) : Row n k := curve n (v 0) (v 1)

theorem sym_point (n : ℕ) (A : Two k) (v : Fin 2 → k) :
    sym n A *ᵥ point n v = point n (A *ᵥ v) := by
  simp only [point,sym_curve,mulVec,dotProduct,Fin.sum_univ_two]

end BUFM.Dwork.Binary

end
end


-- Positive.BinaryHom
section


/-! # The symmetric power as a representation on units -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

def power [Finite k] (n : ℕ) (hn : n < Nat.card k) : Two k →* EndRow n k where
  toFun := sym n
  map_one' := by
    apply detect (RingHom.id k) hn
    intro x
    change sym n 1 *ᵥ point n ![1,x] = 1 *ᵥ point n ![1,x]
    rw [sym_point,one_mulVec,one_mulVec]
  map_mul' A B := by
    apply detect (RingHom.id k) hn
    intro x
    change sym n (A*B) *ᵥ point n ![1,x] = (sym n A * sym n B) *ᵥ point n ![1,x]
    rw [← mulVec_mulVec,sym_point,sym_point,sym_point,mulVec_mulVec]

def representation [Finite k] (n : ℕ) (hn : n < Nat.card k) :
    (Two k)ˣ →* (EndRow n k)ˣ := Units.map (power n hn)

theorem rep_val [Finite k] (hn : n < Nat.card k) (g : (Two k)ˣ) :
    (representation n hn g).val = sym n g.val := rfl

end BUFM.Dwork.Binary

end
end


-- Positive.AntiDiagonalForm
section


/-! # The antidiagonal form on pure powers -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

def weight (k : Type*) [Field k] (i : Fin (n+1)) : k :=
  (-1:k)^i.val * n.choose i.val

def antiform (n : ℕ) (k : Type*) [Field k] : EndRow n k :=
  Matrix.of fun i j ↦ if i.rev = j then weight k i else 0

theorem antiform_apply (v : Row n k) (i : Fin (n+1)) :
    (antiform n k *ᵥ v) i = weight k i * v i.rev := by
  simp only [mulVec,dotProduct,antiform,of_apply,ite_mul,zero_mul,Fintype.sum_ite_eq]

theorem antiform_unit [CharP k p] [Fact p.Prime] (hp : n < p) :
    IsUnit (antiform n k) := by
  rw [← mulVec_injective_iff_isUnit]
  intro x y h
  funext j
  have he := congrFun h j.rev
  rw [antiform_apply,antiform_apply,Fin.rev_rev] at he
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (choose_unit hp j.rev)) he

end BUFM.Dwork.Binary

end
end


-- Positive.CurvePair
section


/-! # Binary pairing on the moment curve -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

theorem pure_pair (n : ℕ) (x y z w : k) :
    curve n x y ⬝ᵥ antiform n k *ᵥ curve n z w = (x*w-y*z)^n := by
  rw [dotProduct,sub_eq_add_neg,add_comm (x*w),add_pow]
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (-(y*z))^i * (x*w)^(n-i) * (n.choose i : k))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [antiform_apply]
  have e : i.rev.val = n-i.val := by rw [Fin.val_rev]; omega
  have u : n-(n-i.val) = i.val := by omega
  rw [neg_eq_neg_one_mul (y*z)]
  simp only [curve,weight,u,e,mul_pow]
  ring

end BUFM.Dwork.Binary

end
end


-- Positive.CurveForm
section


/-! # Detection of two-variable identities on pure powers -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

def covector (v : Row n k) : Row n k →ₗ[k] k where
  toFun x := v ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

theorem two_detect [Finite k] (hn : n < Nat.card k) {A B : EndRow n k}
    (h : ∀ x y : k, curve n 1 x ⬝ᵥ A *ᵥ curve n 1 y =
      curve n 1 x ⬝ᵥ B *ᵥ curve n 1 y) : A = B := by
  apply detect (RingHom.id k) hn
  intro y
  have he : covector (A *ᵥ curve n 1 y) = covector (B *ᵥ curve n 1 y) := by
    apply curve_ext (RingHom.id k) hn
    intro x
    simpa only [RingHom.id_apply,covector,LinearMap.coe_mk,AddHom.coe_mk,
      dotProduct_comm (curve n 1 x)] using h x y
  exact dotProduct_eq _ _ (LinearMap.congr_fun he)

theorem antiform_symm [Finite k] (hn : n < Nat.card k) (he : Even n) :
    (antiform n k)ᵀ = antiform n k := by
  apply two_detect hn
  intro x y
  rw [dotProduct_mulVec,vecMul_transpose,dotProduct_comm,pure_pair,pure_pair,
    one_mul,mul_one,one_mul,mul_one,← neg_sub y x,he.neg_pow]

end BUFM.Dwork.Binary

end
end


-- Positive.BinarySimilitude
section


/-! # Multiplier of the antidiagonal pairing -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

theorem similitude [Finite k] (hn : n < Nat.card k) (A : Two k) :
    (sym n A)ᵀ * antiform n k * sym n A =
    (A.det ^ n) • antiform n k := by
  apply two_detect hn
  intro x y
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,
    sym_curve,sym_curve,pure_pair,smul_mulVec_assoc,dotProduct_smul,pure_pair,
    smul_eq_mul,← mul_pow,det_fin_two]
  congr 1
  ring

end BUFM.Dwork.Binary

end
end


-- Positive.ShearMatrices
section


/-! # Opposite elementary matrices on scalar-extended pure powers -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

def up (t : k) : Two k := !![1,t; 0,1]
def low (t : k) : Two k := !![1,0; t,1]

theorem map_curve (f : k →+* L) (n : ℕ) (x y : k) :
    f ∘ curve n x y = curve n (f x) (f y) := by
  ext i
  simp [curve]

theorem map_sym_curve (f : k →+* L) (n : ℕ) (A : Two k) (x y : k) :
    (sym n A).map f *ᵥ curve n (f x) (f y) =
    curve n (f (A 0 0 * x + A 0 1 * y)) (f (A 1 0 * x + A 1 1 * y)) := by
  rw [← map_curve,← map_curve,← sym_curve]
  exact funext fun i ↦ (f.map_mulVec _ _ i).symm

theorem shear_up (f : k →+* L) (n : ℕ) (t x : k) :
    (sym n (up t)).map f *ᵥ curve n 1 (f x) =
      curve n (1+f t*f x) (f x) := by
  simpa [up] using map_sym_curve f n (up t) 1 x

theorem shear_low (f : k →+* L) (n : ℕ) (t : k) :
    (sym n (low t)).map f *ᵥ curve n 1 0 = curve n 1 (f t) := by
  simpa [low] using map_sym_curve f n (low t) 1 0

end BUFM.Dwork.Binary

end
end


-- Positive.InverseSimilitude
section


/-! # The inverse pairing in the polarized convention -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

theorem inverse_multiplier {B D : EndRow n k} {a : k} (hB : IsUnit B)
    (hD : IsUnit D) (e : Dᵀ * B * D = a • B) :
    D * B⁻¹ * Dᵀ = a • B⁻¹ := by
  have h := nonsing_inv_mul B ((isUnit_iff_isUnit_det _).mp hB)
  apply (hB.mul hD).mul_right_cancel
  rw [← mul_assoc _ B D,mul_assoc (D * B⁻¹) Dᵀ,mul_assoc (D * B⁻¹),e,
    Matrix.mul_smul,mul_assoc D,h,mul_one,Matrix.smul_mul,← mul_assoc,h,one_mul]

theorem inverse_form [Finite k] [CharP k p] [Fact p.Prime] (hp : n < p)
    (hn : n < Nat.card k) (he : Even n) :
    ∃ J : (EndRow n k)ˣ, J.valᵀ = J.val ∧ ∀ A : (Two k)ˣ,
      (representation n hn A).val * J.val * (representation n hn A).valᵀ =
      A.val.det ^ n • J.val := by
  have hu := antiform_unit (k := k) hp
  let U := hu.unit
  refine ⟨U⁻¹,?_,fun A ↦ ?_⟩
  · rw [Matrix.coe_units_inv,transpose_nonsing_inv]
    change ((antiform n k)ᵀ)⁻¹ = (antiform n k)⁻¹
    rw [antiform_symm hn he]
  · rw [Matrix.coe_units_inv]
    exact inverse_multiplier hu (representation n hn A).isUnit (similitude hn A.val)

end BUFM.Dwork.Binary

end
end


-- Positive.FixedCosets
section




/-! # Prime-order elements survive restriction to small index -/
noncomputable section
namespace BUFM.Dwork.Binary
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {k : Type u} {L : Type v} [Field k] [Field L] {f : k →+* L}
    {n p : ℕ} {V : Type w} [AddCommGroup V] [Module L V]

variable {G : Type w} [Group G]

theorem perm_small {X : Type*} [Finite X] (hp : p.Prime) (h : Nat.card X < p)
    {x : Equiv.Perm X} (hx : x^p = 1) : x = 1 := by
  classical
  letI := Fintype.ofFinite X
  rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hx) with e|e
  · exact orderOf_eq_one_iff.mp e
  have hd := orderOf_dvd_natCard x
  rw [e,Nat.card_eq_fintype_card,Fintype.card_perm,hp.dvd_factorial] at hd
  rw [Nat.card_eq_fintype_card] at h
  exact (not_le_of_gt h hd).elim

theorem small_index (hp : p.Prime) (H : Subgroup G) [H.FiniteIndex]
    (h : H.index < p) {x : G} (hx : x^p = 1) : x ∈ H := by
  let α := MulAction.toPermHom G (G ⧸ H)
  have e : α x = 1 := perm_small hp h (by rw [← map_pow,hx,map_one])
  have he : ((1:G) : G ⧸ H) = (x : G ⧸ H) := by
    have et := DFunLike.congr_fun e ((1:G) : G ⧸ H)
    change ((x*1:G) : G ⧸ H) = ((1:G) : G ⧸ H) at et
    rwa [mul_one,eq_comm] at et
  simpa using (QuotientGroup.eq.mp he)

end BUFM.Dwork.Binary

end
end
