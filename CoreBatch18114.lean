import CoreBatch18110
import CoreBatch16148
import CoreBatch16147
import CoreBatch00664
import CoreBatch13104


-- RedDTorsion
section


/-! # Detection, torsion and stabilizers in local orientation degree -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Rel
variable {X : Type u} [TopologicalSpace X] {A B C : Set X} {n r d : ℕ}

namespace Fan
variable {I : Type z} [Fintype I] [Nonempty I] {P : I → Set X} (h : Fan A P B)
include h

theorem detects (hb : ∀ x : Relative B (n+1), x = 0) (x : Relative A n)
    (hx : ∀ i, res (h.incl i) n x = 0) : x = 0 := by
  obtain ⟨y,rfl⟩ := h.kernel x (funext hx)
  rw [show y = 0 from funext fun i ↦ hb _,map_zero]

end Fan
end Rel

variable {X : Type u} [TopologicalSpace X] {m : ℕ} [NeZero m] {J : Type v} 
    {S D : Finset J} {d n : ℕ} {i j : J} {a b : Mu m} {c z : J → Mu m}
open Rel
namespace Cells
variable {M : Family m J X} (H : Cells M d)
include H


theorem upper (S : Finset J) (hn : d < n) (x : Relative (M.full S) n) : x = 0 := by
  induction S using Finset.induction_on generalizing n with
  | empty => exact M.vacuous _
  | @insert i S hi ih =>
    exact (M.branch hi).detects (ih (by omega)) x
      (fun a ↦ H.arm_zero hi a (by omega) (by omega) _)

theorem top_detect (hd : 0 < d) (hi : i ∉ S)
    (x : Relative (M.full (insert i S)) d)
    (hx : ∀ a : Mu m, res (M.smaller (a:=a) (mem_insert_self i S)) d x = 0) :
    x = 0 := by
  apply (M.branch hi).detects (H.upper S (Nat.lt_succ_self _))
  intro a
  apply (H.arm_bij hi a hd).1
  rw [res_comp,map_zero]
  exact hx a

theorem top_torsion (hd : 0 < d) (S : Finset J)
    (x : Relative (M.full S) d) (hx : m • x = 0) : x = 0 := by
  induction S using Finset.induction_on with
  | empty => exact M.vacuous _
  | @insert i S hi _ =>
    refine H.top_detect hd hi x (fun a ↦ ?_)
    let e := (H.orientation i a).some
    apply e.injective
    rw [map_zero]
    let f := e.toAddMonoidHom.comp (res (M.smaller (mem_insert_self i S)) d)
    have h := congrArg f hx
    rw [map_nsmul,map_zero,nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne m))

theorem top_fixed (hm : Odd m) (hd : 0 < d) (S : Finset J)
    (hc : ∀ i ∈ S, c i = 1) (x : Relative (M.full S) d) :
    Rel.map (M.on_full S c) d x = x := by
  induction S using Finset.induction_on with
  | empty => exact (M.vacuous _).trans (M.vacuous _).symm
  | @insert i S hi _ =>
    rw [←sub_eq_zero]
    refine H.top_detect hd hi _ fun a ↦ ?_
    have h := M.vert i c a a (by rw [hc i (mem_insert_self i S),one_mul])
    rw [map_sub,←commute (M.smaller (mem_insert_self i S)) _ _ h,
      M.upright hm h (H.orientation _ _).some,sub_self]

end Cells

end BUFM.Singular.Central.Join
end


end


-- RedDAcross
section


/-! # Top-degree restrictions across a cone -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

variable {X : Type u} [TopologicalSpace X] {m : ℕ} [NeZero m] {J : Type v} 
    {S D : Finset J} {d n : ℕ} {i j : J} {a b : Mu m} {c z : J → Mu m}
open Rel
namespace Cells
variable {M : Family m J X} (H : Cells M d)
include H


theorem cone_bij (hD : D ⊆ S) (hi : i ∈ S) (h : i ∉ D)
    (z : J → Mu m) (hn : 0 < n) :
    ∃ p : M.space S D z ⊆ M.vertex i (z i), Function.Bijective (res p n) := by
  have e : M.space {i} ∅ z = M.vertex i (z i) := M.space_arm (not_mem_empty i) z
  have p := M.point hD hi h z
  have k : M.space S D z ⊆ M.vertex i (z i) := e ▸ p
  exact ⟨k,align _ _ e (H.cone hD hi h z hn)⟩

theorem across (hj : j ∉ S) (hi : i ∈ S) (a b : Mu m) (hn : 0 < n) :
    Function.Bijective
      (res (((M.branch hj).common a).trans (M.smaller (a:=b) hi)) n) := by
  have hij : i ≠ j := fun E ↦ hj (E ▸ hi)
  let D := S.erase i
  let z := fixLabel i b (turn j a)
  have hD : D ⊆ insert j S := (erase_subset i S).trans (subset_insert _ _)
  have h : M.arm S j a ⊆ M.space (insert j S) D z := by
    have t := (M.fan (show i ∉ insert j D by simp [D,hij])
      (subset_insert j D) (turn j a)).incl b
    rw [insert_comm i j,show insert i D = S from insert_erase hi] at t
    exact t
  have h1 := H.cone_bij hD (mem_insert_of_mem hi) (not_mem_erase i S) z hn
  have h2 := H.cone_bij hD (mem_insert_self j S) (fun t ↦ hj (mem_of_mem_erase t)) z hn
  rw [show z i = b by simp [z,fixLabel]] at h1
  rw [show z j = a by simp [z,fixLabel,Ne.symm hij,turn]] at h2
  obtain ⟨p,hp⟩ := h1
  obtain ⟨q,hq⟩ := h2
  exact both_bij h p (left_bij h q (H.arm_bij hj a hn) hq) hp

end Cells

end BUFM.Singular.Central.Join
end


end


-- RedDSaturation
section


/-! # Saturated and equal images of restrictions from each arm -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

variable {X : Type u} [TopologicalSpace X] {m : ℕ} [NeZero m] {J : Type v} 
    {S D : Finset J} {d n : ℕ} {i j : J} {a b : Mu m} {c z : J → Mu m}
open Rel
namespace Cells
variable {M : Family m J X} (H : Cells M d)
include H


theorem rotate_res (hm : Odd m) (hd : 0 < d) (hi : i ∉ S)
    (a b : Mu m) (u : Relative (M.arm S i b) d) :
    ∃ w, res ((M.branch hi).common a) d w = res ((M.branch hi).common b) d u := by
  let c := turn i (a*b⁻¹)
  have hc : ∀ j ∈ S, c j = 1 := fun j hj ↦ Pi.mulSingle_eq_of_ne
    (show j ≠ i from fun e ↦ hi (e ▸ hj)) _
  have h := M.on_arm hi c b
  rw [show c i * b = a by simp [c,turn,mul_assoc]] at h
  exact ⟨Rel.map h d u,(commute _ _ h (M.on_full S c) u).symm.trans
    (H.top_fixed hm hd S hc _)⟩

theorem sat_res (hd : 0 < d) (hi : i ∉ S) (a : Mu m)
    (x : Relative (M.full S) d)
    (u : Relative (M.arm S i a) d)
    (hu : res ((M.branch hi).common a) d u = m • x) :
    ∃ w, res ((M.branch hi).common a) d w = x := by
  rcases S.eq_empty_or_nonempty with rfl|⟨j,hj⟩
  · exact ⟨0,(M.vacuous _).trans (M.vacuous _).symm⟩
  have hb := H.across hi hj a 1 hd
  obtain ⟨w,hw⟩ := hb.2 (res (M.smaller hj) d x)
  have hw' : m • w = u := by
    apply hb.1
    rw [map_nsmul,hw,←res_comp ((M.branch hi).common a) (M.smaller hj) u,hu,map_nsmul]
  refine ⟨w,sub_eq_zero.mp (H.top_torsion hd S _ ?_)⟩
  rw [nsmul_sub,←map_nsmul,hw',hu,sub_self]

end Cells

end BUFM.Singular.Central.Join
end


end


-- RedDPenultimate
section


/-! # The first degree below local orientation -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

variable {X : Type u} [TopologicalSpace X] {m : ℕ} [NeZero m] {J : Type v} 
    {S D : Finset J} {d n : ℕ} {i j : J} {a b : Mu m} {c z : J → Mu m}
open Rel
namespace Cells
variable {M : Family m J X} (H : Cells M d)
include H


theorem high_generate (hi : i ∉ S) (hn : 0 < n) (hne : n ≠ d)
    (x : Relative (M.full (insert i S)) n) :
    ∃ y : Mu m → Relative (M.full S) (n+1), (∑ a, (M.branch hi).link a n (y a)) = x :=
  (M.branch hi).kernel x (funext fun a ↦ H.arm_zero hi a hn hne _)
end Cells

namespace Cells
variable {M : Family m J X} (H : Cells M (n+1))
include H


theorem next_fixed (hm : Odd m) (hn : 0 < n) (S : Finset J)
    (hc : ∀ i ∈ S, c i = 1) (x : Relative (M.full S) n) :
    Rel.map (M.on_full S c) n x = x := by
  induction S using Finset.induction_on with
  | empty => exact (M.vacuous _).trans (M.vacuous _).symm
  | @insert i S hi _ =>
    have h := fun j (hj : j ∈ S) ↦ hc j (mem_insert_of_mem hj)
    obtain ⟨y,rfl⟩ := H.high_generate hi hn (by omega) x
    rw [map_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [(M.branch hi).link_map (M.branch hi) (Equiv.mulLeft (c i)) _
      (M.on_full S c) (M.on_arm hi c),H.top_fixed hm (by omega) S h,
      Equiv.coe_mulLeft,hc i (mem_insert_self i S),one_mul]

theorem next_torsion (hm : Odd m) (hn : 0 < n) (S : Finset J)
    (x : Relative (M.full S) n) (hx : m • x = 0) : x = 0 := by
  induction S using Finset.induction_on with
  | empty => exact M.vacuous _
  | @insert i S hi _ =>
    obtain ⟨y,rfl⟩ := H.high_generate hi hn (by omega) x
    have hd := Nat.succ_pos n
    obtain ⟨v,hv⟩ := (M.branch hi).relation (fun a ↦ m • y a) (by
      simp only [map_nsmul,←Finset.smul_sum,hx])
    apply Eq.trans _ ((M.branch hi).sum_zero (y 1))
    refine sum_congr rfl fun a _ ↦ sub_eq_zero.mp ?_
    obtain ⟨u,hu⟩ := hv a
    obtain ⟨w,hw⟩ := hv 1
    obtain ⟨p,hp⟩ := H.rotate_res hm hd hi a _ w
    obtain ⟨q,hq⟩ := H.sat_res hd hi a (y a - y 1) (u-p) (by
      rw [map_sub,hu,hp,hw,sub_sub_sub_cancel_right,nsmul_sub])
    rw [←map_sub,←hq,(M.branch hi).zero_res]
end Cells

end BUFM.Singular.Central.Join
end


end


-- RedDRotation
section


/-! # No rotation invariants in codimension two -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

variable {X : Type u} [TopologicalSpace X] {m : ℕ} [NeZero m] {J : Type v} 
    {S D : Finset J} {d n : ℕ} {i j : J} {a b : Mu m} {c z : J → Mu m}
open Rel
namespace Cells
variable {M : Family m J X} (H : Cells M (n+2))
include H


theorem no_invariants (hm : Odd m) (hn : 0 < n) (hi : i ∉ S)
    (x : Relative (M.full (insert i S)) n)
    (hx : ∀ b : Mu m, Rel.map (M.on_full _ (turn i b)) n x = x) : x = 0 := by
  obtain ⟨y,rfl⟩ := H.high_generate hi hn (by omega) x
  have perm (b : Mu m) : (∑ a, (M.branch hi).link (b*a) n (y a)) =
      (∑ a, (M.branch hi).link a n (y a)) := by
    apply Eq.trans _ (hx b)
    rw [map_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    have h : ∀ j ∈ S, turn i b j = 1 := fun j hj ↦
      Pi.mulSingle_eq_of_ne (show j ≠ i from fun e ↦ hi (e ▸ hj)) _
    simp only [(M.branch hi).link_map (M.branch hi) (Equiv.mulLeft (turn i b i)) _
      (M.on_full S (turn i b)) (M.on_arm hi (turn i b)), H.next_fixed hm (by omega) S h,
      Equiv.coe_mulLeft,turn,Pi.mulSingle_eq_same]
  have const (b : Mu m) : y b = y 1 := by
    have rel : (∑ a, (M.branch hi).link a n (y (b*a) - y a)) = 0 := by
      simp only [map_sub,sum_sub_distrib]
      rw [←Equiv.sum_comp (Equiv.mulLeft b⁻¹) (fun a ↦ (M.branch hi).link a n (y (b*a)))]
      simp only [Equiv.coe_mulLeft,mul_inv_cancel_left,perm,sub_self]
    obtain ⟨v,hv⟩ := (M.branch hi).relation _ rel
    have eq (a : Mu m) : y (b*a) - y a = v := by
      obtain ⟨u,hu⟩ := hv a
      rw [H.arm_zero hi _ (by omega) (by omega) u,map_zero] at hu
      exact sub_eq_zero.mp hu.symm
    have e := congrArg (fun f : Mu m → Relative (M.full S) (n+1) ↦ ∑ a, f a) (funext eq)
    simp only [sum_sub_distrib, sum_const, card_univ, Join.card] at e
    rw [show (∑ a, y (b*a)) = ∑ a, y a from Equiv.sum_comp (Equiv.mulLeft b) y, sub_self] at e
    exact sub_eq_zero.mp (by simpa only [mul_one] using (eq 1).trans (H.next_torsion hm (by omega) S v e.symm))
  apply Eq.trans _ ((M.branch hi).sum_zero (y 1))
  exact sum_congr rfl fun a _ ↦ by rw [const a]

end Cells

end BUFM.Singular.Central.Join
end


end


-- RedKFactor
section



/-! # The bounded root used by the two-coordinate homotopy -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Pivot
open Branch
variable {m : ℕ} {q z : ℂ}

open Milnor
variable [NeZero m]

theorem positive (h : ‖q‖ ≤ 1/16) (t : ‖z‖ = 1) : 0 < (scale q z).re := by
  have e := (Complex.re_le_norm (1 - scale q z)).trans
    ((norm_sub_rev _ _).le.trans (scale_close h t))
  rw [Complex.sub_re,Complex.one_re] at e
  linarith

def factor (m : ℕ) (q w : ℂ) := root m (scale q (w^m))

theorem factor_pow (w : ℂ) : (factor m q w)^m = scale q (w^m) := root_pow _

theorem endpoint (h : ‖q‖ ≤ 1/16) {w : ℂ} (e : w^m = 1) : factor m q w = 1 := by
  rw [factor,e,one h,root_one]

theorem le (x : ℂ) (h : ‖x^m‖ ≤ 2) : ‖x‖ ≤ 2 := by
  rw [norm_pow] at h
  rcases le_total 1 ‖x‖ with t|t
  · exact (le_self_pow₀ t (NeZero.ne m)).trans h
  linarith

theorem bounds (h : ‖q‖ ≤ 1/16) {w : ℂ} (t : ‖w‖ = 1) :
    factor m q w ≠ 0 ∧ ‖factor m q w‖ ≤ 2 ∧ ‖(factor m q w)⁻¹‖ ≤ 2 := by
  have u : ‖w^m‖ = 1 := by rw [norm_pow,t,one_pow]
  have l : ‖scale q (w^m)‖ ≥ 1/2 := by
    have v := (norm_sub_norm_le 1 (scale q (w^m))).trans
      ((norm_sub_rev _ _).le.trans (scale_close h u))
    rw [norm_one] at v
    linarith
  have p : 0 < ‖scale q (w^m)‖ := lt_of_lt_of_le (by norm_num) l
  refine ⟨root_ne (norm_pos_iff.mp p),le (m:=m) _ ?_,le (m:=m) _ ?_⟩
  · rw [factor_pow]
    exact scale_le h u
  rw [inv_pow,factor_pow,norm_inv,inv_le_iff_one_le_mul₀ p]
  linarith

theorem factor_cont {Y : Type u} [TopologicalSpace Y] {q w : Y → ℂ}
    (c : Continuous q) (d : Continuous w)
    (h : ∀ y, ‖q y‖ ≤ 1/16) (t : ∀ y, ‖w y‖ = 1) :
    Continuous fun y ↦ factor m (q y) (w y) := by
  have a' : Continuous fun y ↦ a (q y) :=
    continuous_const.div (continuous_const.add c) (fun y ↦ ne (h y))
  have b' : Continuous fun y ↦ b (q y) (w y ^ m) :=
    ((continuous_const.mul c).mul (d.pow _)).div (continuous_const.add c) (fun y ↦ ne (h y))
  have u (y : Y) : ‖w y ^ m‖ = 1 := by rw [norm_pow,t,one_pow]
  have e : Continuous fun y ↦ scale (q y) (w y ^ m) :=
    continuous_const.mul (cont a' b' (fun y ↦ small (h y) (u y)))
  exact continuous_iff_continuousAt.mpr fun y ↦
    (root_cont (m:=m) (positive (h y) (u y))).comp
      (f:=fun y ↦ scale (q y) (w y ^ m)) e.continuousAt

end Pivot

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKTwist
section


/-! # One homogeneous coordinate at a time -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open Milnor
variable {J : Type u} {m : ℕ} {x : J → ℂ} {i j : J} {z d : ℂ}

def twist (i : J) (z : ℂ) (x : J → ℂ) (j : J) := if j=i then z*x j else x j

theorem twist_self (i : J) (z : ℂ) (x : J → ℂ) : twist i z x i = z*x i := if_pos rfl
theorem twist_away (h : j ≠ i) : twist i z x j = x j := if_neg h
theorem twist_one (i : J) (x : J → ℂ) : twist i 1 x = x := by
  ext j
  simp [twist]
theorem twist_mul (i : J) (z d : ℂ) (x : J → ℂ) :
    twist i z (twist i d x) = twist i (z*d) x := by
  funext j
  by_cases t : j=i <;> simp [twist,t,mul_assoc]
theorem twist_scale (i : J) (z d : ℂ) (x : J → ℂ) :
    twist i z (d • x) = d • twist i z x := by
  funext j
  simp only [twist,Pi.smul_apply,smul_eq_mul]
  split
  · ring
  rfl
theorem twist_ne (h : x ≠ 0) (u : z ≠ 0) : twist i z x ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact Function.ne_iff.mpr ⟨j,by
    rw [twist]
    split
    · exact mul_ne_zero u hj
    exact hj⟩

theorem twist_cont {Y : Type v} [TopologicalSpace Y] {f : Y → ℂ} {g : Y → J → ℂ}
    (i : J) (a : Continuous f) (b : Continuous g) :
    Continuous fun y ↦ twist i (f y) (g y) := by
  refine continuous_pi fun j ↦ ?_
  by_cases t : j = i
  · simp only [twist,if_pos t]
    exact a.mul ((continuous_apply j).comp b)
  simp only [twist,if_neg t]
  exact (continuous_apply j).comp b

variable [Fintype J]

theorem prod_twist (i : J) (z : ℂ) (x : J → ℂ) :
    (∏ l, twist i z x l) = z * ∏ l, x l := by
  rw [← Finset.mul_prod_erase _ _ (mem_univ i),twist_self,
    ← Finset.mul_prod_erase _ x (mem_univ i),mul_assoc]
  apply congrArg (z*·)
  apply congrArg (x i*·)
  exact prod_congr rfl fun l h ↦ twist_away (mem_erase.mp h).1

theorem total_twist (i : J) (z : ℂ) (x : J → ℂ) (m : ℕ) :
    total m (twist i z x) = total m x + (z^m-1)*x i ^ m := by
  rw [total,total,← Finset.add_sum_erase _ _ (mem_univ i),twist_self,mul_pow,
    ← Finset.add_sum_erase _ (fun l ↦ x l ^ m) (mem_univ i)]
  rw [sum_congr (s₁:=univ.erase i) (f:=fun l ↦ twist i z x l ^ m)
    (g:=fun l ↦ x l ^ m) rfl fun l h ↦ by dsimp; rw [twist_away (mem_erase.mp h).1]]
  ring

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKPair
section


/-! # The compensated motion preserves the Dwork equation -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Pivot
open Milnor
variable {J : Type u} {m : ℕ} [NeZero m] {x : J → ℂ} {i j k : J} {w : ℂ}

def ratio (m : ℕ) (i j : J) (x : J → ℂ) := (x i / x j)^m

def move (m : ℕ) (i j : J) (w : ℂ) (x : J → ℂ) :=
  let b := factor m (ratio m i j x) w
  twist i (w*b) (twist j b⁻¹ x)

theorem end_move (h : ‖ratio m i j x‖ ≤ 1/16) (e : w^m = 1) :
    move m i j w x = twist i w x := by
  simp only [move,endpoint h e,inv_one,mul_one,twist_one]

theorem equiv (m : ℕ) (i j : J) (w : ℂ) (x : J → ℂ) (d : ℂ) (hd : d ≠ 0) :
    move m i j w (d • x) = d • move m i j w x := by
  simp only [move,ratio,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hd,twist_scale]

theorem move_ne (h : ‖ratio m i j x‖ ≤ 1/16) (t : ‖w‖ = 1) (hx : x ≠ 0) :
    move m i j w x ≠ 0 := by
  have v := (bounds (m:=m) h t).1
  exact twist_ne (twist_ne hx (inv_ne_zero v)) (mul_ne_zero (norm_ne_zero_iff.mp
    (t.trans_ne one_ne_zero)) v)

theorem pair_eq {a c : ℂ} (hc : c ≠ 0) (h : ‖(a/c)^m‖ ≤ 1/16) (t : ‖w‖ = 1) :
    let u := factor m ((a/c)^m) w
    ((w*u)^m-1)*a^m + ((u⁻¹)^m-1)*c^m = 0 := by
  intro u
  have v := Scale h (show ‖w^m‖ = 1 by rw [norm_pow,t,one_pow])
  rw [←factor_pow] at v
  change u^m*(1+(a/c)^m) = 1 + (a/c)^m*w^m*(u^m)^2 at v
  have d : (a/c)^m * c^m = a^m := by rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hc)]
  have r : u^m * (c^m + a^m) = c^m + a^m*w^m*(u^m)^2 := by
    calc
      _ = u^m * (1+(a/c)^m)*c^m := by rw [mul_assoc,add_mul,d,one_mul]
      _ = _ := by rw [v,add_mul,one_mul,mul_right_comm _ ((u^m)^2),mul_right_comm _ (w^m),d]
  have nz : u ≠ 0 := (bounds (m:=m) h t).1
  apply mul_right_cancel₀ (pow_ne_zero m nz)
  rw [mul_pow,inv_pow,zero_mul,add_mul,mul_right_comm (_-1) (c^m),sub_mul _ _ (u^m),
     inv_mul_cancel₀ (pow_ne_zero _ nz)]
  linear_combination -r

variable [Fintype J]

theorem prod (h : ‖ratio m i j x‖ ≤ 1/16) (t : ‖w‖ = 1) :
    (∏ l, move m i j w x l) = w * ∏ l, x l := by
  simp only [move]
  rw [prod_twist,prod_twist,mul_assoc,mul_inv_cancel_left₀ (bounds (m:=m) h t).1]

theorem sum (hij : i ≠ j) (hx : x j ≠ 0) (h : ‖ratio m i j x‖ ≤ 1/16) (t : ‖w‖ = 1) :
    total m (move m i j w x) = total m x := by
  unfold move
  dsimp only
  rw [total_twist,total_twist,twist_away hij,add_assoc,add_comm ((_ - 1) * x j ^ m),
    ratio,pair_eq hx h t,add_zero]

end Pivot

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKControl
section


/-! # Uniform size control on a moving pair -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Pivot
open Milnor
variable {J : Type u} {m : ℕ} [NeZero m] {x : J → ℂ} {i j k : J} {w : ℂ}

theorem cross {a : ℂ} (e : a ≠ 0) (u : ‖a‖ ≤ 2) (v : ‖a⁻¹‖ ≤ 2) (x : ℂ) :
    ‖a*x‖ ≤ 2*‖x‖ ∧ ‖x‖ ≤ 2*‖a*x‖ := by
  refine ⟨by rw [norm_mul]; exact mul_le_mul_of_nonneg_right u (norm_nonneg _),?_⟩
  have h := mul_le_mul_of_nonneg_right v (norm_nonneg (a*x))
  rwa [←norm_mul,inv_mul_cancel_left₀ e] at h

theorem control (hij : i ≠ j) (h : ‖ratio m i j x‖ ≤ 1/16) (t : ‖w‖ = 1) (k : J) :
    ‖move m i j w x k‖ ≤ 2*‖x k‖ ∧ ‖x k‖ ≤ 2*‖move m i j w x k‖ := by
  obtain ⟨e,u,v⟩ := bounds (m:=m) h t
  have nw : w ≠ 0 := norm_ne_zero_iff.mp (t.trans_ne one_ne_zero)
  simp only [move]
  by_cases ki : k=i
  · subst k
    rw [twist_self,twist_away hij]
    exact cross (mul_ne_zero nw e) (by rw [norm_mul,t,one_mul]; exact u)
      (by rw [mul_inv_rev,norm_mul,norm_inv w,t,inv_one,mul_one]; exact v) _
  rw [twist_away ki]
  by_cases kj : k=j
  · subst k
    rw [twist_self]
    exact cross (inv_ne_zero e) v (by rw [inv_inv];exact u) _
  rw [twist_away kj]
  constructor <;> linarith [norm_nonneg (x k)]

theorem continuous {Y : Type v} [TopologicalSpace Y] {x : Y → J → ℂ} {w : Y → ℂ}
    (c : Continuous x) (d : Continuous w) (r : ∀ y, x y j ≠ 0)
    (h : ∀ y, ‖ratio m i j (x y)‖ ≤ 1/16) (t : ∀ y, ‖w y‖ = 1) :
    Continuous fun y ↦ move m i j (w y) (x y) := by
  have u : Continuous fun y ↦ ratio m i j (x y) :=
    (((continuous_apply i).comp c).div ((continuous_apply j).comp c) r).pow _
  have e := factor_cont (m:=m) u d h t
  exact twist_cont i (d.mul e) (twist_cont j (e.inv₀
    fun y ↦ (bounds (m:=m) (h y) (t y)).1) c)

end Pivot

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKCylinder
section




/-! # The angular pullback of the Dwork pencil -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
open Pencil Milnor Topology
open unitInterval
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] {z : ℂ} {i j k : J}


def param (z : ℂ) (s : ℝ) := phase s * z

abbrev Tube (m : ℕ) (z : ℂ) (J : Type u) [Fintype J] := Variety (param z) m J
abbrev Lifted (m : ℕ) (z : ℂ) (J : Type u) [Fintype J] := Raw (param z) m J

def amount (m : ℕ) (u : I) := u.val * angle m
def spin (m : ℕ) (u : I) := phase (-(amount m u))

theorem param_norm (z : ℂ) (s : ℝ) : ‖param z s‖ = ‖z‖ := by
  rw [param,norm_mul,phase_norm,one_mul]

theorem phase_product (a : ℝ) : phase a * phase (-a) = 1 := by
  rw [←phase_add,add_neg_cancel,phase_zero]

theorem spin_norm (m : ℕ) (u : I) : ‖spin m u‖ = 1 := phase_norm _

theorem spin_ne (m : ℕ) (u : I) : spin m u ≠ 0 :=
  norm_ne_zero_iff.mp ((spin_norm _ _).trans_ne one_ne_zero)

theorem spin_cont (m : ℕ) : Continuous (spin m) :=
  phase_continuous.comp (continuous_subtype_val.mul continuous_const).neg

theorem spin_zero (m : ℕ) : spin m 0 = 1 := by simp [spin,amount,phase_zero]
theorem spin_one (m : ℕ) : spin m 1 = (unit m)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [spin,amount,show (1:I).val=(1:ℝ) from rfl,one_mul,mul_comm]
  exact phase_product _

theorem spin_pow (m : ℕ) [NeZero m] : (spin m 1)^m = 1 := by
  rw [spin_one,inv_pow,(primitive m).pow_eq_one,inv_one]

theorem compensation (s : ℝ) (u : I) :
    param z (s+amount m u) * spin m u = param z s := by
  rw [param,phase_add,mul_right_comm _ z,mul_assoc (phase s),spin,phase_product,mul_one,param]

def nextPoint (i : J) (x : Lifted m z J) : Lifted m z J :=
  ⟨(x.val.1 + amount m 1,twist i (spin m 1) x.val.2),
    twist_ne x.prop.1 (spin_ne _ _),by
      change total m (twist _ _ _) = _
      rw [total_twist,spin_pow,sub_self,zero_mul,add_zero]
      simp only [prod_twist,←mul_assoc,compensation]
      change _ = (m:ℂ) * param z (x.val.1 + amount m 1) * spin m 1 * _
      rw [mul_assoc (m:ℂ),compensation]
      exact x.prop.2⟩

def turn (i : J) : C(Tube m z J,Tube m z J) where
  toFun := Quotient.lift (fun x ↦ point (nextPoint i x)) (by
    rintro x y ⟨a,c,hc,t⟩
    apply Quotient.sound
    refine ⟨congrArg (· + amount m 1) a,c,hc,fun l ↦ ?_⟩
    change twist _ _ y.val.2 l = _
    rw [show y.val.2 = c • x.val.2 from funext t,twist_scale]
    rfl)
  continuous_toFun := (Pencil.quotient _ _ _).continuous_iff.mpr
    ((Pencil.quotient _ _ _).continuous.comp
      (((continuous_subtype_val.fst.add continuous_const).prodMk
        (twist_cont i continuous_const continuous_subtype_val.snd)).subtype_mk _))

theorem turn_point (i : J) (x : Lifted m z J) : turn i (point x) = point (nextPoint i x) := rfl

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKZone
section


/-! # Homogeneous open sets in the angular pullback -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
open Pencil Milnor Topology
open unitInterval
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] {z : ℂ} {i j k : J}


structure Zone (J : Type u) where
  test : Set (J → ℂ)
  opened : IsOpen test
  scales : ∀ (x : J → ℂ) (c : ℂ), c ≠ 0 → (c • x ∈ test ↔ x ∈ test)
  units : ∀ (x y : J → ℂ), (∀ l, ‖x l‖ = ‖y l‖) → (x ∈ test ↔ y ∈ test)

namespace Zone
variable (A : Zone J)

def part (m : ℕ) (z : ℂ) : Set (Tube m z J) :=
  {x | Quotient.lift (fun y : Lifted m z J ↦ y.val.2 ∈ A.test) (by
    rintro y w ⟨_,c,hc,e⟩
    apply propext
    dsimp only
    rw [show w.val.2 = c • y.val.2 from funext e,A.scales _ _ hc]) x}

theorem iff (x : Lifted m z J) : point x ∈ A.part m z ↔ x.val.2 ∈ A.test := Iff.rfl

theorem isOpen : IsOpen (A.part m z) :=
  (Pencil.quotient _ _ _).isOpen_preimage.mp
    (A.opened.preimage (continuous_snd.comp continuous_subtype_val))

theorem turn_preserves (i : J) :
    Set.MapsTo (turn i) (A.part m z) (A.part m z) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ x =>
    apply (A.units x.val.2 (twist i (spin m 1) x.val.2) ?_).mp
    intro l
    by_cases h : l=i
    · subst l
      rw [twist_self,norm_mul,spin_norm,one_mul]
    rw [twist_away h]

abbrev Sources (m : ℕ) (z : ℂ) := ↥(point ⁻¹' A.part m z)

def project : C(A.Sources m z,A.part m z) :=
  ⟨(A.part m z).restrictPreimage point,
    ((Pencil.quotient _ _ _).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem onto : Function.Surjective (A.project (m:=m) (z:=z)) :=
  (Pencil.quotient _ _ _).surjective.restrictPreimage _

theorem opened_project (hc : Fintype.card J = m) :
    IsOpenMap (A.project (m:=m) (z:=z)) :=
  (Pencil.open_point hc (param z)).isOpenMap.restrictPreimage _

end Zone

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKMotion
section


/-! # Vector homotopies before dividing by scalars -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
open Pencil Milnor Topology
open unitInterval
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] {z : ℂ} {i j k : J}


namespace Zone
variable {A : Zone J}

def vec (x : A.Sources m z) := x.val.val.2
def time (x : A.Sources m z) := x.val.val.1

theorem test_of (x : A.Sources m z) : vec x ∈ A.test := x.prop

theorem vec_ne (x : A.Sources m z) : vec x ≠ 0 := x.val.prop.1

theorem eqn (x : A.Sources m z) : total m (vec x) = (m:ℂ)*param z (time x)*∏ l, vec x l :=
  x.val.prop.2

theorem cv : Continuous (vec (A:=A) (m:=m) (z:=z)) :=
  continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)

theorem ct : Continuous (time (A:=A) (m:=m) (z:=z)) :=
  continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)

structure Motion (A : Zone J) (m : ℕ) (z : ℂ) (i : J) where
  move : I → ℝ → (J → ℂ) → J → ℂ
  cont : Continuous (fun p : I × A.Sources m z ↦ move p.1 (time p.2) (vec p.2))
  nonzero : ∀ u (x : A.Sources m z), move u (time x) (vec x) ≠ 0
  preserves : ∀ u (x : A.Sources m z),
    total m (move u (time x) (vec x)) = (m:ℂ) * param z (time x + amount m u) *
      ∏ l, move u (time x) (vec x) l
  scales : ∀ u (x y : A.Sources m z) c, c ≠ (0:ℂ) → time x = time y → vec y = c • vec x →
    move u (time y) (vec y) = c • move u (time x) (vec x)
  first : ∀ (x : A.Sources m z), move 0 (time x) (vec x) = vec x
  last : ∀ (x : A.Sources m z), move 1 (time x) (vec x) = twist i (spin m 1) (vec x)

namespace Motion
variable (F : Motion A m z i)

def lift (u : I) (x : A.Sources m z) : Lifted m z J :=
  ⟨(time x + amount m u,F.move u (time x) (vec x)),F.nonzero u x,F.preserves u x⟩

def atTime : C(I × A.Sources m z,Tube m z J) :=
  ⟨fun p ↦ point (F.lift p.1 p.2),(Pencil.quotient _ _ _).continuous.comp
    ((((ct.comp continuous_snd).add ((continuous_subtype_val.comp
      continuous_fst).mul continuous_const)).prodMk F.cont).subtype_mk _)⟩

theorem constant (u : I) (x y : A.Sources m z) (e : A.project x = A.project y) :
    F.atTime (u,x) = F.atTime (u,y) := by
  obtain ⟨a,c,hc,t⟩ : similar x.val y.val := Quotient.exact (congrArg Subtype.val e)
  exact Quotient.sound (show similar (F.lift u x) (F.lift u y) from
    ⟨congrArg (· + amount m u) a,c,hc,congrFun (F.scales _ _ _ _ hc a (funext t))⟩)

theorem begin_at (x : A.Sources m z) : F.atTime (0,x) = (A.project x).val := by
  apply congrArg point
  exact Subtype.ext (Prod.ext (show time x + amount m 0 = time x by simp [amount]) (F.first x))

theorem end_at (x : A.Sources m z) : F.atTime (1,x) = turn i (A.project x).val := by
  apply congrArg point
  exact Subtype.ext (Prod.ext rfl (F.last x))

end Motion
end Zone

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKDescent
section


/-! # Descent of the homotopy with pointwise control -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
open Pencil Milnor Topology
open unitInterval
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] {z : ℂ} {i j k : J}


namespace Zone
variable {A : Zone J}

namespace Motion
variable (F : Motion A m z i)

theorem descend (hc : Fintype.card J = m) :
    ∃ H : (inclusion (A.part m z)).Homotopy ((turn i).comp (inclusion (A.part m z))),
      ∀ u x, H (u,A.project x) = point (F.lift u x) := by
  let p := A.project (m:=m) (z:=z)
  have hp : Function.Surjective p := A.onto
  have ho : IsOpenMap p := A.opened_project hc
  have id : IsOpenMap (ContinuousMap.id I) := fun S hS ↦ by
    change IsOpen (_root_.id '' S)
    rwa [Set.image_id]
  let u := (ContinuousMap.id I).prodMap p
  have q : IsQuotientMap u :=
    (id.prodMap ho).isQuotientMap u.continuous ((Function.surjective_id).prodMap hp)
  have e : Function.FactorsThrough F.atTime u := by
    rintro ⟨t,x⟩ ⟨s,y⟩ a
    have b : t = s := congrArg Prod.fst a
    subst s
    exact F.constant _ _ _ (congrArg Prod.snd a)
  have h (t : I) (x : A.Sources m z) : q.lift F.atTime e (t,p x) = F.atTime (t,x) :=
    DFunLike.congr_fun (q.lift_comp F.atTime e) (t,x)
  refine ⟨⟨q.lift F.atTime e,?_,?_⟩,h⟩
  · intro y
    obtain ⟨x,rfl⟩ := hp y
    exact (h _ _).trans (F.begin_at x)
  intro y
  obtain ⟨x,rfl⟩ := hp y
  exact (h _ _).trans (F.end_at x)

end Motion
end Zone

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKThin
section


/-! # Nested thin-coordinate neighborhoods -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
open Pencil Milnor Topology
open unitInterval
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] {z : ℂ} {i j k : J}


namespace Pivot
open Zone
variable {x : J → ℂ} {r : ℕ}

def level (r : ℕ) : ℝ := 16*4^r

theorem step (r : ℕ) : level (r+1) = 4 * level r := by rw [level,pow_succ,level]; ring
theorem level_bound (r : ℕ) : 16 ≤ level r :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
theorem positive_level (r : ℕ) : 0 < level r := lt_of_lt_of_le (by norm_num) (level_bound r)

def thin (i j : J) (r : ℕ) : Zone J where
  test := {x | level r * ‖x i‖ < ‖x j‖}
  opened := isOpen_lt (continuous_const.mul (continuous_apply i).norm) (continuous_apply j).norm
  scales x c e := by
    change level r * ‖c*x i‖ < ‖c*x j‖ ↔ _
    rw [norm_mul,norm_mul,mul_left_comm,mul_lt_mul_left (norm_pos_iff.mpr e)]
    rfl
  units x y e := by simp only [Set.mem_setOf_eq,e]

theorem away (h : x ∈ (thin i j r).test) : x j ≠ 0 :=
  norm_pos_iff.mp (lt_of_le_of_lt (mul_nonneg (positive_level r).le (norm_nonneg _)) h)

theorem diff (h : x ∈ (thin i j r).test) : i ≠ j := by
  rintro rfl
  exact (not_lt_of_ge (le_mul_of_one_le_left (norm_nonneg _)
    (le_trans (by norm_num) (level_bound r)))) h

theorem nested (h : x ∈ (thin i j (r+1)).test) : x ∈ (thin i j r).test := by
  have u : level r ≤ level (r+1) := by rw [step]; linarith [positive_level r]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right u (norm_nonneg _)) h

theorem tiny (h : x ∈ (thin i j r).test) : ‖ratio m i j x‖ ≤ 1/16 := by
  have v := (mul_le_mul_of_nonneg_right (level_bound r) (norm_nonneg (x i))).trans h.le
  have w : ‖x i/x j‖ ≤ 1/16 := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (away h))]
    linarith
  rw [ratio,norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (w.trans (by norm_num)) (NeZero.ne m)).trans w

theorem less {a b : ℂ} (h : x ∈ (thin i j (r+1)).test) (u : ‖a‖ ≤ 2*‖x i‖)
    (v : ‖x j‖ ≤ 2*‖b‖) : level r * ‖a‖ < ‖b‖ := by
  change level (r+1) * ‖x i‖ < ‖x j‖ at h
  rw [step] at h
  have t := mul_le_mul_of_nonneg_left u (positive_level r).le
  linarith

end Pivot

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKElimination
section


/-! # Elimination away from one omitted coordinate -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
open Pencil Milnor Topology
open unitInterval
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] {z : ℂ} {i j k : J}


namespace Pivot
open Zone
variable {x : J → ℂ} {r : ℕ}

def roll (m : ℕ) [NeZero m] (z : ℂ) (i j : J) (r : ℕ) :
    Motion (thin i j r) m z i where
  move u _ x := move m i j (spin m u) x
  cont := continuous (cv.comp continuous_snd) ((spin_cont m).comp continuous_fst)
    (fun p ↦ away (test_of p.2)) (fun p ↦ tiny (test_of p.2)) (fun _ ↦ spin_norm _ _)
  nonzero u x := move_ne (tiny (test_of x)) (spin_norm m u) (vec_ne x)
  preserves u x := by
    have h := test_of x
    have hx := tiny (m:=m) h
    rw [sum (diff h) (away h) hx (spin_norm m u),prod hx (spin_norm m u),
      ←mul_assoc,mul_assoc (m:ℂ),compensation]
    exact eqn x
  scales u x y c hc _ e := by rw [e,equiv _ _ _ _ _ _ hc]
  first x := by rw [end_move (tiny (test_of x)) (by rw [spin_zero,one_pow]),spin_zero,twist_one]
  last x := end_move (tiny (test_of x)) (spin_pow m)

abbrev Others (k : J) := {l : J // l ≠ k}
abbrev Keys (k : J) := Others k × J
def region (m : ℕ) (z : ℂ) (p : Keys k) (r : ℕ) :=
  (thin p.1.val p.2 r).part m z

abbrev covers (m : ℕ) (z : ℂ) (k : J) (r : ℕ) :=
  band (region (k:=k) m z) univ r

def operators (m : ℕ) [NeZero m] (z : ℂ) (k : J) (i : Others k) : C(Tube m z J,Tube m z J) := turn i.val

theorem trapped (hc : Fintype.card J = m) (k : J) (z : ℂ) :
    Trapped (operators m z k) (covers m z k (Fintype.card (Keys k))) := by
  rw [←card_univ]
  refine eliminate _ _ (fun p _ ↦ Zone.isOpen _) ?_ ?_ ?_ _
  · intro p n x
    obtain ⟨x,rfl⟩ := (Pencil.quotient _ _ _).surjective x
    exact fun h ↦ nested (x:=x.val.2) (i:=p.1.val) (j:=p.2) (r:=n) h
  · exact fun i p n ↦ (thin p.1.val p.2 n).turn_preserves i.val
  intro p n
  obtain ⟨F,e⟩ := (roll m z p.1.val p.2 (n+1)).descend hc
  refine ⟨p.1,F,?_⟩
  intro l t y
  obtain ⟨x,rfl⟩ := Zone.onto _ y
  rw [e]
  intro h
  have u (k) := control (diff (test_of x)) (tiny (m:=m) (test_of x)) (spin_norm m t) k
  exact less (i:=l.1.val) (j:=l.2) (r:=n) (x:=vec x) h (u _).1 (u _).2

end Pivot

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKWide
section


/-! # The region where at most one coordinate is small -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
open Pencil Milnor Topology
open unitInterval
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] {z : ℂ} {i j k : J}


namespace Wide
open Zone Pivot Branch
variable {x : J → ℂ} {L : ℝ}

def zone (k : J) (L : ℝ) : Zone J where
  test := {x | ∀ i : Others k, ‖x‖ < L * ‖x i.val‖}
  opened := by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_id.norm
      (continuous_const.mul (continuous_apply _).norm)
  scales x c e := by
    simp only [Set.mem_setOf_eq,Pi.smul_apply,smul_eq_mul,norm_smul,norm_mul]
    exact forall_congr' fun i ↦ by
      rw [mul_left_comm L,mul_lt_mul_left (norm_pos_iff.mpr e)]
  units x y e := by
    have p : ‖x‖ = ‖y‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ (e i).trans_le (norm_le_pi_norm _ i))
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
        (e i).symm.trans_le (norm_le_pi_norm _ i))
    simp only [Set.mem_setOf_eq,p,e]

theorem maximum [Nonempty J] (x : J → ℂ) : ∃ l, ‖x l‖ = ‖x‖ := by
  obtain ⟨l,_,hl⟩ := exists_max_image univ (fun l ↦ ‖x l‖) univ_nonempty
  exact ⟨l,le_antisymm (norm_le_pi_norm _ _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ hl i (mem_univ _))⟩

theorem covers_iff (k : J) (r : ℕ) (y : Lifted m z J) :
    point y ∈ covers m z k r ↔ ∃ i : Others k, level r * ‖y.val.2 i.val‖ < ‖y.val.2‖ := by
  letI : Nonempty J := ⟨k⟩
  constructor
  · rintro ⟨⟨i,j⟩,_,h⟩
    exact ⟨i,lt_of_lt_of_le h (norm_le_pi_norm _ j)⟩
  rintro ⟨i,h⟩
  obtain ⟨l,hl⟩ := maximum y.val.2
  exact ⟨⟨i,l⟩,mem_univ _,show level r * ‖y.val.2 i.val‖ < ‖y.val.2 l‖ from h.trans_eq hl.symm⟩

theorem covers_or (k : J) (r : ℕ) (y : Tube m z J) :
    y ∈ covers m z k r ∨ y ∈ (zone k (2 * level r)).part m z := by
  obtain ⟨x,rfl⟩ := (Pencil.quotient _ _ _).surjective y
  rw [covers_iff]
  refine or_iff_not_imp_left.mpr fun h i ↦ ?_
  have p := le_of_not_gt (not_exists.mp h i)
  linarith [norm_pos_iff.mpr x.prop.1]

theorem nonzero (h : x ∈ (zone k L).test) (hx : x ≠ 0) (hi : i ≠ k) : x i ≠ 0 := by
  rintro e
  have q : ‖x‖ < L*‖x i‖ := h ⟨i,hi⟩
  rw [e,norm_zero,mul_zero] at q
  exact not_lt_of_ge (norm_nonneg _) q

end Wide

end BUFM.Singular.Central.Join.Fraction
end


end
