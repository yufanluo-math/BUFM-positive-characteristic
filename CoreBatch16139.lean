import CoreBatch16133
import CoreBatch00712


-- RedFCycles
section


/-! # The top cycles of the quotient of a join

Use ordered slots for maximal simplices, and label their vertices by roots of unity.
Deleting one slot sums the coefficients over the labels in that slot. The simultaneous
action on all labels is free. An orbit coefficient is recorded on each lift. -/

noncomputable section
namespace BUFM.Singular.Central.Join
open Module Finset
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 360000

abbrev Mu (m : ℕ) := ↥(rootsOfUnity m ℂ)

variable {m : ℕ} [NeZero m] {J : Type u} [Fintype J]

theorem card : Fintype.card (Mu m) = m := by
  exact (Complex.isPrimitiveRoot_exp m (NeZero.ne m)).card_rootsOfUnity

abbrev shift (J : Type u) (a : Mu m) : J → Mu m := fun _ ↦ a

abbrev turn (i : J) (a : Mu m) : J → Mu m := Pi.mulSingle i a

def topCycles (m : ℕ) [NeZero m] (J : Type u) : Submodule ℂ ((J → Mu m) → ℂ) where
  carrier f := (∀ (a : Mu m) x, f (shift J a * x) = f x) ∧
    ∀ (i : J) x, (∑ a : Mu m, f (turn i a * x)) = 0
  zero_mem' := by
    constructor
    · exact fun _ _ ↦ rfl
    · intro i x
      simp only [Pi.zero_apply,sum_const_zero]
  add_mem' := by
    intro f g hf hg
    constructor
    · intro a x
      rw [Pi.add_apply,Pi.add_apply,hf.1,hg.1]
    · intro i x
      simp only [Pi.add_apply,sum_add_distrib,hf.2,hg.2,add_zero]
  smul_mem' := by
    intro b f hf
    constructor
    · intro a x
      rw [Pi.smul_apply,Pi.smul_apply,hf.1]
    · intro i x
      simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hf.2,mul_zero]

def move (c : J → Mu m) : Module.End ℂ ((J → Mu m) → ℂ) where
  toFun f x := f (c*x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype J] in
theorem move_mem (c : J → Mu m) (f : topCycles m J) :
    move c f.val ∈ topCycles m J := by
  constructor
  · intro a x
    change f.val (c * (shift J a * x)) = f.val (c * x)
    rw [mul_left_comm,f.prop.1]
  · intro i x
    change (∑ a, f.val (c * (turn i a * x))) = 0
    simp_rw [mul_left_comm c (turn i _) x]
    exact f.prop.2 _ _

def action (c : J → Mu m) : Module.End ℂ (topCycles m J) :=
  ((move c).comp (topCycles m J).subtype).codRestrict _ (move_mem c)

end BUFM.Singular.Central.Join
end


end


-- RedFFamily
section



/-! # Slotwise arrangements of compact supports -/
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

def fixLabel (i : J) (a : Mu m) (z : J → Mu m) : J → Mu m := Function.update z i a

structure Family (m : ℕ) [NeZero m] (J : Type v) (X : Type u) [TopologicalSpace X] where
  space : Finset J → Finset J → (J → Mu m) → Set X
  shiftMap : (J → Mu m) → C(X,X)
  action_one : ∀ x, shiftMap 1 x = x
  action_mul : ∀ (c b : J → Mu m) x, shiftMap (c*b) x = shiftMap c (shiftMap b x)
  away : ∀ z x, x ∈ space ∅ ∅ z
  respects : ∀ (S D : Finset J) (z w : J → Mu m),
    (∀ j ∈ S, j ∉ D → z j = w j) → space S D z = space S D w
  fan : ∀ {S D : Finset J} {i}, i ∉ S → D ⊆ S → ∀ z : J → Mu m,
    Fan (space (insert i S) (insert i D) z)
      (fun a ↦ space (insert i S) D (fixLabel i a z)) (space S D z)
  point : ∀ {S D : Finset J} {i}, D ⊆ S → i ∈ S → i ∉ D → ∀ z : J → Mu m,
    space S D z ⊆ space {i} ∅ z
  acts : ∀ S D c z, Set.MapsTo (shiftMap c) (space S D z) (space S D (c*z))

namespace Family

variable (M : Family m J X)

def full (S : Finset J) : Set X := M.space S S 1

def arm (S : Finset J) (i : J) (a : Mu m) : Set X :=
  M.space (insert i S) S (turn i a)

def vertex (i : J) (a : Mu m) : Set X := M.arm ∅ i a

theorem space_all (S : Finset J) (z : J → Mu m) : M.space S S z = M.full S :=
  M.respects _ _ _ _ fun _ hj hj' ↦ False.elim (hj' hj)

theorem space_arm (hi : i ∉ S) (z : J → Mu m) :
    M.space (insert i S) S z = M.arm S i (z i) := by
  apply M.respects
  intro k hk hk'
  have e := (mem_insert.mp hk).resolve_right hk'
  subst k
  rw [turn,Pi.mulSingle_eq_same]

theorem branch (hi : i ∉ S) :
    Fan (M.full (insert i S)) (M.arm S i) (M.full S) := by
  have e : (fun a ↦ M.space (insert i S) S (fixLabel i a 1)) = M.arm S i := by
    funext a
    rw [M.space_arm hi,fixLabel,Function.update_self]
  have f := M.fan hi (Finset.Subset.refl S) 1
  rw [e] at f
  exact f

theorem on_full (S : Finset J) (c : J → Mu m) :
    Set.MapsTo (M.shiftMap c) (M.full S) (M.full S) := by
  have h := M.acts S S c 1
  rw [M.space_all S (c*1)] at h
  exact h

theorem on_arm (hi : i ∉ S) (c : J → Mu m) (a : Mu m) :
    Set.MapsTo (M.shiftMap c) (M.arm S i a) (M.arm S i (c i * a)) := by
  have h := M.acts (insert i S) S c (turn i a)
  rw [M.space_arm hi (c*turn i a),Pi.mul_apply,turn,Pi.mulSingle_eq_same] at h
  exact h

theorem on_vertex (i : J) (c : J → Mu m) (a : Mu m) :
    Set.MapsTo (M.shiftMap c) (M.vertex i a) (M.vertex i (c i * a)) :=
  M.on_arm (not_mem_empty _) c a

end Family

structure Cells (M : Family m J X) (d : ℕ) : Prop where
  orientation : ∀ i a, Nonempty (Relative (M.vertex i a) d ≃+ ℤ)
  vanish : ∀ i a n, 0 < n → n ≠ d → ∀ y : Relative (M.vertex i a) n, y = 0
  contract : ∀ {S : Finset J} {i} (hi : i ∈ S) (z : J → Mu m) (n : ℕ),
    0 < n → Function.Bijective (res (M.point (empty_subset S) hi (not_mem_empty i) z) n)

end BUFM.Singular.Central.Join
end


end


-- RedFCone
section



/-! # Removing the unrestricted slots of a cone -/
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

namespace Rel
variable {A B C : Set X}
theorem left_bij (h : A ⊆ B) (k : B ⊆ C)
    (hc : Function.Bijective (res (h.trans k) n))
    (hb : Function.Bijective (res k n)) : Function.Bijective (res h n) := by
  constructor
  · intro x y e
    apply hc.1
    rw [←res_comp h k,←res_comp h k,e]
  · intro y
    obtain ⟨x,hx⟩ := hc.2 (res k n y)
    exact ⟨x,hb.1 ((res_comp h k x).trans hx)⟩

theorem both_bij (h : A ⊆ B) (k : B ⊆ C)
    (ha : Function.Bijective (res h n)) (hb : Function.Bijective (res k n)) :
    Function.Bijective (res (h.trans k) n) := by
  rw [show ⇑(res (h.trans k) n) = (res k n) ∘ (res h n) from
    funext fun x ↦ (res_comp h k x).symm]
  exact hb.comp ha

theorem align (h : A ⊆ B) (k : A ⊆ C) (e : B = C) (hb : Function.Bijective (res h n)) :
    Function.Bijective (res k n) := by
  subst C
  exact hb

end Rel
namespace Cells
variable {M : Family m J X} (H : Cells M d)
include H

theorem cone (hD : D ⊆ S) (hi : i ∈ S) (h : i ∉ D) (z : J → Mu m) (hn : 0 < n) :
    Function.Bijective (res (M.point hD hi h z) n) := by
  induction D using Finset.induction_on generalizing S z n with
  | empty => exact H.contract hi z n hn
  | @insert j D hj ih =>
    obtain ⟨hjS,hDS⟩ := insert_subset_iff.mp hD
    have hne : i ≠ j := fun e ↦ h (e.symm ▸ mem_insert_self j D)
    have h' : i ∉ D := fun t ↦ h (mem_insert_of_mem t)
    let S' := S.erase j
    have hS : insert j S' = S := insert_erase hjS
    have hd : D ⊆ S' := fun x hx ↦ mem_erase.mpr
      ⟨fun e ↦ hj (e ▸ hx),hDS hx⟩
    have hi' : i ∈ S' := mem_erase.mpr ⟨hne,hi⟩
    have hfan := M.fan (not_mem_erase j S) hd z
    rw [hS] at hfan
    have hb := M.point hd hi' h' z
    have comp (a : Mu m) (t : ℕ) (ht : 0 < t) :
        Function.Bijective (res (hfan.common a) t) := by
      apply left_bij (hfan.common a) hb _ (ih hd hi' h' z ht)
      have e : M.space {i} ∅ (fixLabel j a z) = M.space {i} ∅ z := by
        apply M.respects
        intro k hk _
        rw [mem_singleton.mp hk,fixLabel,Function.update_of_ne hne]
      have hi0 := ih hDS hi h' (fixLabel j a z) ht
      exact align _ _ e hi0
    exact both_bij hfan.le hb (hfan.glue hn (fun a ↦ comp a _ hn)
      (fun a ↦ (comp a _ (Nat.succ_pos _)).2)) (ih hd hi' h' z hn)

end Cells

end BUFM.Singular.Central.Join
end


end


-- RedFVanishing
section


/-! # Support vanishing below the first nonzero degree of each join -/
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

namespace Family
variable (M : Family m J X)

theorem apex (hi : i ∉ S) (a : Mu m) : M.arm S i a ⊆ M.vertex i a := by
  have h := M.point (subset_insert i S) (mem_insert_self i S) hi (turn i a)
  simpa only [arm,vertex,insert_empty_eq] using h

theorem vacuous (M : Family m J X) (x : Relative (M.full ∅) n) : x = 0 :=
  Rel.empty _ (M.away _) x

theorem smaller (hi : i ∈ S) : M.full S ⊆ M.vertex i a := by
  rw [← insert_erase hi]
  exact ((M.branch (not_mem_erase _ _)).incl a).trans (M.apex (not_mem_erase _ _) a)

end Family

namespace Cells
variable {M : Family m J X} (H : Cells M d)
include H

theorem arm_bij (hi : i ∉ S) (a : Mu m) (hn : 0 < n) :
    Function.Bijective (res (M.apex hi a) n) := by
  have h := H.cone (subset_insert i S) (mem_insert_self i S) hi (turn i a) hn
  exact align _ _ (by simp [Family.vertex,Family.arm]) h

theorem arm_zero (hi : i ∉ S) (a : Mu m) (hn : 0 < n) (hne : n ≠ d)
    (x : Relative (M.arm S i a) n) : x = 0 :=
  (H.arm_bij hi a hn).1 ((H.vanish i a _ hn hne _).trans (map_zero _).symm)

/-- Strictly below local real dimension minus the dimension of this subjoin. -/
theorem lower (S : Finset J) (hn : 0 < n) (hd : n + S.card ≤ d)
    (x : Relative (M.full S) n) : x = 0 := by
  induction S using Finset.induction_on generalizing n with
  | empty => exact M.vacuous x
  | @insert i S hi ih =>
    rw [card_insert_of_not_mem hi] at hd
    have h := M.branch hi
    obtain ⟨y,rfl⟩ := h.generate (fun a ↦ H.arm_zero hi a hn (by omega))
      (ih hn (by omega)) x
    have hy (a : Mu m) : y a = 0 := ih (Nat.succ_pos n) (by omega) _
    simp only [hy,map_zero,sum_const_zero]

end Cells

end BUFM.Singular.Central.Join
end


end


-- RedFPeriod
section



/-! # Odd-order maps on local orientations -/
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

namespace Family
variable (M : Family m J X) {A B D : Set X}

theorem shift_map_mul {b c : J → Mu m}
    (k : Set.MapsTo (M.shiftMap c) B D) (h : Set.MapsTo (M.shiftMap b) A B)
    (t : Set.MapsTo (M.shiftMap (c*b)) A D) (x : Relative A n) :
    Rel.map k n (Rel.map h n x) = Rel.map t n x :=
  Rel.map_comp h k t (ContinuousMap.ext (M.action_mul _ _)) x

theorem upright (hm : Odd m) (h : Set.MapsTo (M.shiftMap c) A A)
    (e : Relative A n ≃+ ℤ) (x : Relative A n) : Rel.map h n x = x := by
  let r := e (Rel.map h n (e.symm 1))
  have R (y : Relative A n) : e (Rel.map h n y) = e y * r := by
    have f : e y • (e.symm 1) = y := e.injective (by simp [zsmul_eq_mul])
    calc
      _ = e (Rel.map h n (e y • (e.symm 1))) := by rw [f]
      _ = _ := by simp [map_zsmul,zsmul_eq_mul,r]
  have E (k : ℕ) : ∃ hk : Set.MapsTo (M.shiftMap (c^k)) A A,
      ∀ y : Relative A n, e (Rel.map hk n y) = e y * r^k := by
    induction k with
    | zero =>
      have e0 (t : X) : M.shiftMap (c^0) t = t := by rw [pow_zero,M.action_one]
      refine ⟨fun x hx ↦ (e0 x).symm ▸ hx, fun y ↦ ?_⟩
      rw [Rel.self_map e0,pow_zero,mul_one]
    | succ k ih =>
      obtain ⟨hk, hk'⟩ := ih
      rw [pow_succ']
      have f : Set.MapsTo (M.shiftMap (c*c^k)) A A := by
        intro x hx
        rw [M.action_mul]
        exact h (hk hx)
      refine ⟨f,fun y ↦ ?_⟩
      rw [← M.shift_map_mul h hk, R, hk', pow_succ,mul_assoc]
  have eq : c^m = 1 := by
    funext i
    rw [Pi.pow_apply,Pi.one_apply]
    simpa only [card] using (show (c i) ^ Fintype.card (Mu m) = 1 from pow_card_eq_one)
  obtain ⟨k, hk⟩ := E m
  have f := hk (e.symm 1)
  rw [Rel.self_map (fun x ↦ show M.shiftMap (c^m) x = x by rw [eq,M.action_one]),
    e.apply_symm_apply,one_mul] at f
  have h1 : r = 1 := hm.pow_inj.mp (f.symm.trans (one_pow m).symm)
  exact e.injective (by rw [R,h1,mul_one])

end Family

end BUFM.Singular.Central.Join
end


end


-- RedFVertex
section


/-! # Equivariant local orientations on the individual vertices -/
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
namespace Family
variable (M : Family m J X) {A B D : Set X}

theorem inverse {c : J → Mu m}
    (h : Set.MapsTo (M.shiftMap c) A B)
    (k : Set.MapsTo (M.shiftMap c⁻¹) B A)
    (x : Relative A n) : Rel.map k n (Rel.map h n x) = x := by
  have t : Set.MapsTo (M.shiftMap (c⁻¹*c)) A A := by
    intro y hy
    rw [M.action_mul]
    exact k (h hy)
  rw [M.shift_map_mul _ _ t,Rel.self_map (fun y ↦ by rw [inv_mul_cancel,M.action_one])]

theorem same_orientation {b c : J → Mu m} (hm : Odd m)
    (h : Set.MapsTo (M.shiftMap c) A B)
    (k : Set.MapsTo (M.shiftMap b) A B)
    (l : Set.MapsTo (M.shiftMap b⁻¹) B A)
    (e : Relative B n ≃+ ℤ)
    (x : Relative A n) : Rel.map h n x = Rel.map k n x := by
  have t : Set.MapsTo (M.shiftMap (c*b⁻¹)) B B := by
    intro y hy
    rw [M.action_mul]
    exact h (l hy)
  calc
    _ = Rel.map h n (Rel.map l n (Rel.map k n x)) := by rw [M.inverse k l]
    _ = Rel.map k n x := by rw [M.shift_map_mul _ _ t,M.upright hm t e]

theorem vert (i : J) (c : J → Mu m) (a b : Mu m) (h : c i * a = b) :
    Set.MapsTo (M.shiftMap c) (M.vertex i a) (M.vertex i b) := by
  subst b
  exact M.on_vertex i c a

theorem back (i : J) (a : Mu m) :
    Set.MapsTo (M.shiftMap (turn i a⁻¹)) (M.vertex i a) (M.vertex i 1) :=
  M.vert i _ _ _ (by rw [turn,Pi.mulSingle_eq_same,inv_mul_cancel])

theorem forth (i : J) (a : Mu m) :
    Set.MapsTo (M.shiftMap (turn i a⁻¹)⁻¹) (M.vertex i 1) (M.vertex i a) :=
  M.vert i _ _ _ (by rw [Pi.inv_apply,turn,Pi.mulSingle_eq_same,inv_inv,mul_one])

theorem back_bij (i : J) (a : Mu m) (n : ℕ) :
    Function.Bijective (Rel.map (M.back i a) n) := by
  have l := M.inverse (n:=n) (M.back i a) (M.forth i a)
  have r : ∀ y : Relative (M.vertex i 1) n,
      Rel.map (M.back i a) n (Rel.map (M.forth i a) n y) = y := by
    have t : Set.MapsTo (M.shiftMap (turn i a⁻¹ * (turn i a⁻¹)⁻¹))
        (M.vertex i 1) (M.vertex i 1) := by
      intro y hy
      rw [M.action_mul]
      exact M.back i a (M.forth i a hy)
    intro y
    rw [M.shift_map_mul _ _ t,Rel.self_map (fun y ↦ by rw [mul_inv_cancel,M.action_one])]
  exact ⟨Function.LeftInverse.injective l,fun y ↦ ⟨_,r y⟩⟩

theorem disjoint (i : J) : Separate (M.full {i}) (M.vertex i) := by
  have h := M.branch (not_mem_empty i)
  exact ⟨h.opened,h.incl,h.covers,fun a b e x ↦ h.pair a b e x (M.away _ x)⟩
end Family

end BUFM.Singular.Central.Join
end


end


-- RedFFrame
section


/-! # First stage of the integral generator construction -/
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
namespace Family
variable (M : Family m J X) {A B D : Set X}

def coords (i : J) (e : Relative (M.vertex i 1) n ≃+ ℤ) :
    Relative (M.full {i}) n →+ (Mu m → ℤ) where
  toFun x a := e (Rel.map (M.back i a) n (res ((M.disjoint i).incl a) n x))
  map_zero' := funext fun _ ↦ by simp
  map_add' := fun x y ↦ funext fun _ ↦ by simp

theorem coords_bij (i : J) (e : Relative (M.vertex i 1) n ≃+ ℤ) :
    Function.Bijective (M.coords i e) := by
  constructor
  · intro x y E
    apply (M.disjoint i).inject
    funext a
    exact (M.back_bij i a n).1 (e.injective (congrFun E a))
  · intro z
    choose w he using fun a ↦ (M.back_bij i a n).2 (e.symm (z a))
    obtain ⟨x,hx⟩ := ((M.disjoint i).bijective n).2 w
    refine ⟨x,?_⟩
    funext a
    change e (Rel.map (M.back i a) n ((M.disjoint i).split n x a)) = _
    rw [hx,he,e.apply_symm_apply]

def frame (i : J) (e : Relative (M.vertex i 1) n ≃+ ℤ) :
    Relative (M.full {i}) n ≃+ (Mu m → ℤ) := AddEquiv.ofBijective _ (M.coords_bij i e)

theorem move_frame (hm : Odd m) (i : J) (e : Relative (M.vertex i 1) n ≃+ ℤ)
    (c : J → Mu m) (x : Relative (M.full {i}) n) (a : Mu m) :
    M.frame i e (Rel.map (M.on_full {i} c) n x) (c i * a) = M.frame i e x a := by
  have t := M.vert i (turn i (c i*a)⁻¹ * c) a 1
    (by rw [Pi.mul_apply,turn,Pi.mulSingle_eq_same,mul_assoc,inv_mul_cancel])
  change e (Rel.map (M.back i (c i*a)) n
    (res ((M.disjoint i).incl _) n (Rel.map (M.on_full {i} c) n x))) =
      e (Rel.map (M.back i a) n (res ((M.disjoint i).incl _) n x))
  rw [← commute ((M.disjoint i).incl a) _ _ (M.on_vertex i c a),
    M.shift_map_mul _ _ t,M.same_orientation hm t (M.back i a) (M.forth i a) e]

end Family

end BUFM.Singular.Central.Join
end


end


-- RedFCross
section


/-! # Restriction along the edge of a two-slot cone -/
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

theorem edge_bij (hi : i ∈ S) (z : J → Mu m) (hn : 0 < n) :
    ∃ p : M.space S ∅ z ⊆ M.vertex i (z i),
      Function.Bijective (res p n) := by
  have e : M.space {i} ∅ z = M.vertex i (z i) := M.space_arm (not_mem_empty i) z
  have p := M.point (empty_subset S) hi (not_mem_empty i) z
  have k : M.space S ∅ z ⊆ M.vertex i (z i) := e ▸ p
  exact ⟨k,align _ _ e (H.contract hi z n hn)⟩

theorem cross (hj : j ∉ ({i} : Finset J)) (a b : Mu m) (hn : 0 < n) :
    Function.Bijective (res (((M.branch hj).common a).trans ((M.disjoint i).incl b)) n) := by
  have hij : i ≠ j := fun E ↦ hj (E ▸ mem_singleton_self _)
  let z := fixLabel i b (turn j a)
  have h : M.arm {i} j a ⊆ M.space (insert i {j}) ∅ z := by
    have t := (M.fan (show i ∉ ({j} : Finset J) from fun ht ↦ hij (mem_singleton.mp ht))
      (empty_subset _) (turn j a)).incl b
    change M.space (insert i {j}) {i} _ ⊆ _ at t
    unfold Family.arm
    rw [show insert j ({i} : Finset J) = insert i {j} by ext k; simp [or_comm]]
    exact t
  have h1 := H.edge_bij (mem_insert_self i {j}) z hn
  have h2 := H.edge_bij (show j ∈ insert i ({j} : Finset J) from mem_insert_of_mem (mem_singleton_self j)) z hn
  rw [show z i = b by simp [z,fixLabel]] at h1
  rw [show z j = a by simp [z,fixLabel,Ne.symm hij,turn]] at h2
  obtain ⟨p,hp⟩ := h1
  obtain ⟨q,hq⟩ := h2
  exact both_bij h p (left_bij h q (H.arm_bij hj a hn) hq) hp
end Cells

end BUFM.Singular.Central.Join
end


end


-- RedFDelta
section


/-! # The diagonal image from any adjacent cone -/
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

theorem constant (hm : Odd m) (hd : 0 < d) (hj : j ∉ ({i} : Finset J))
    (e : Relative (M.vertex i 1) d ≃+ ℤ) (a : Mu m) (w : Relative (M.arm {i} j a) d)
    (b : Mu m) :
    M.frame i e (res ((M.branch hj).common a) d w) b =
    M.frame i e (res ((M.branch hj).common a) d w) 1 := by
  have l : Set.MapsTo (M.shiftMap (turn i b)) (M.arm {i} j a) (M.arm {i} j a) := by
    have hb := M.on_arm hj (turn i b) a
    rwa [turn,Pi.mulSingle_eq_of_ne (fun E : j = i ↦ hj (mem_singleton.mpr E)),one_mul] at hb
  let r : Relative (M.arm {i} j a) d ≃+ ℤ :=
    (AddEquiv.ofBijective _ (H.arm_bij hj a hd)).trans (H.orientation j a).some
  have t := M.move_frame hm i e (turn i b) (res ((M.branch hj).common a) d w) 1
  rw [commute _ ((M.branch hj).common a) l,M.upright hm l r,turn,Pi.mulSingle_eq_same,mul_one] at t
  exact t

theorem delta (hm : Odd m) (hd : 0 < d) (hj : j ∉ ({i} : Finset J))
    (e : Relative (M.vertex i 1) d ≃+ ℤ) (a : Mu m) (t : ℤ) :
    ∃ w : Relative (M.arm {i} j a) d, M.frame i e (res ((M.branch hj).common a) d w) =
      fun _ ↦ t := by
  obtain ⟨y,hy⟩ := (M.back_bij i 1 d).2 (e.symm t)
  obtain ⟨w,hw⟩ := (H.cross hj a 1 hd).2 y
  refine ⟨w,funext fun b ↦ ?_⟩
  rw [H.constant hm hd hj e a w b]
  change e (Rel.map (M.back i 1) d (res ((M.disjoint i).incl 1) d (res _ d w))) = _
  rw [res_comp,hw,hy,e.apply_symm_apply]

end Cells

end BUFM.Singular.Central.Join
end


end


-- RedFPresentation
section


/-! # Generators, relations and lifting property -/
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

/-- A function on the labels is constant under arbitrary changes outside S. -/
def Uses (S : Finset J) {Y : Type w} (f : (J → Mu m) → Y) : Prop :=
  ∀ x y, (∀ j ∈ S, x j = y j) → f x = f y

def Balanced (S : Finset J) {Y : Type w} [AddCommMonoid Y] (f : (J → Mu m) → Y) : Prop :=
  ∀ j ∈ S, ∀ z, (∑ a : Mu m, f (turn j a * z)) = 0

/-- At the first stage the row sum is the diagonal class rather than zero.
It is generated by restriction from any one of the adjoining cones. -/
structure Presentation (M : Family m J X) (S : Finset J) (n : ℕ) where
  gen : (J → Mu m) → Relative (M.full S) n
  uses : Uses S gen
  equiv : ∀ c z, Rel.map (M.on_full S c) n (gen z) = gen (c*z)
  detect : ∀ F : Relative (M.full S) n →+ ℂ, (∀ z, F (gen z) = 0) → ∀ x, F x = 0
  rows : 1 < S.card → Balanced S gen
  rowReach : ∀ {i} (hi : i ∉ S) (a : Mu m) (j : J), j ∈ S → ∀ z,
    ∃ w, res ((M.branch hi).common a) n w = ∑ b : Mu m, gen (turn j b * z)
  lift : ∀ f : (J → Mu m) → ℂ, Uses S f → Balanced S f →
    ∃ F : Relative (M.full S) n →+ ℂ, (∀ z, F (gen z) = f z) ∧
      ∀ {i} (hi : i ∉ S) (a : Mu m) w, F (res ((M.branch hi).common a) n w) = 0

namespace Family
variable (M : Family m J X)

def first (i : J) (e : Relative (M.vertex i 1) n ≃+ ℤ) (z : J → Mu m) :
    Relative (M.full {i}) n := (M.frame i e).symm (Pi.single (z i) 1)

theorem at_first (i : J) (e : Relative (M.vertex i 1) n ≃+ ℤ) (z : J → Mu m) (a : Mu m) :
    M.frame i e (M.first i e z) a = if a = z i then 1 else 0 := by
  rw [first,AddEquiv.apply_symm_apply,Pi.single_apply]

theorem shift_first (hm : Odd m) (i : J) (e : Relative (M.vertex i 1) n ≃+ ℤ) (c z : J → Mu m) :
    Rel.map (M.on_full {i} c) n (M.first i e z) = M.first i e (c*z) := by
  apply (M.frame i e).injective
  funext b
  obtain ⟨a,rfl⟩ := (Equiv.mulLeft (c i)).surjective b
  change M.frame i e _ (c i*a) = M.frame i e _ (c i*a)
  rw [M.move_frame hm,M.at_first,M.at_first,Pi.mul_apply]
  simp only [mul_right_inj]

theorem row_first (i : J) (e : Relative (M.vertex i 1) n ≃+ ℤ) (z : J → Mu m) :
    M.frame i e (∑ b : Mu m, M.first i e (turn i b*z)) = fun _ ↦ 1 := by
  rw [map_sum]
  funext a
  rw [sum_apply]
  simp_rw [M.at_first,Pi.mul_apply,turn,Pi.mulSingle_eq_same]
  apply Eq.trans (Fintype.sum_equiv (Equiv.mulRight (z i)) _
    (fun x ↦ if a = x then (1:ℤ) else 0) fun _ ↦ rfl)
  simp

end Family

end BUFM.Singular.Central.Join
end


end


-- RedFInitial
section


/-! # Integral coordinates and extension of balanced one-slot functionals -/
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

namespace Family
variable (M : Family m J X) (i : J) (e : Relative (M.vertex i 1) n ≃+ ℤ)

theorem expansion (x : Relative (M.full {i}) n) :
    (∑ b : Mu m, M.frame i e x b • M.first i e (turn i b)) = x := by
  apply (M.frame i e).injective
  rw [map_sum]
  funext a
  rw [sum_apply]
  simp [M.at_first,turn,map_zsmul,Pi.smul_apply]

def byRows (f : (J → Mu m) → ℂ) : Relative (M.full {i}) n →+ ℂ where
  toFun x := ∑ a, M.frame i e x a • f (turn i a)
  map_zero' := by simp
  map_add' x y := by simp [add_smul,sum_add_distrib]

theorem byRows_first (f : (J → Mu m) → ℂ) (hf : Uses {i} f) (z : J → Mu m) :
    M.byRows i e f (M.first i e z) = f z := by
  change (∑ a, M.frame i e (M.first i e z) a • f (turn i a)) = _
  simp only [M.at_first,ite_smul,one_smul,zero_smul,Fintype.sum_ite_eq']
  apply hf
  intro j hj
  rw [mem_singleton.mp hj,turn,Pi.mulSingle_eq_same]
end Family
namespace Cells
variable {M : Family m J X} (H : Cells M d)
include H

def start (hm : Odd m) (hd : 0 < d) (i : J) (e : Relative (M.vertex i 1) d ≃+ ℤ)
    (H : Cells M d) : Presentation M {i} d where
  gen := M.first i e
  uses x y E := by rw [Family.first,Family.first,E i (mem_singleton_self i)]
  equiv := M.shift_first hm i e
  detect F h x := by
    rw [← M.expansion i e x,map_sum]
    simp only [map_zsmul,h,smul_zero,sum_const_zero]
  rows hc := by simp at hc
  rowReach hj a j hj' z := by
    rw [mem_singleton.mp hj']
    obtain ⟨w,hw⟩ := H.delta hm hd hj e a 1
    exact ⟨w,(M.frame i e).injective (hw.trans (M.row_first i e z).symm)⟩
  lift f hu hb := by
    refine ⟨M.byRows i e f,M.byRows_first i e f hu,?_⟩
    intro j hj a w
    have hz := hb i (mem_singleton_self i) 1
    simp only [mul_one] at hz
    change (∑ b, M.frame i e (res _ d w) b • f (turn i b)) = _
    rw [Finset.sum_congr (s₂:=univ) (g:=fun b ↦ M.frame i e (res ((M.branch hj).common a) d w) 1 • f (turn i b))
      rfl (fun b _ ↦ by rw [H.constant hm hd hj e a w b])]
    rw [← Finset.smul_sum,hz,smul_zero]
end Cells

end BUFM.Singular.Central.Join
end


end


-- RedFAdjoin
section



/-! # Attaching one slot by the triple boundary maps -/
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

theorem turn_old (hi : i ∉ S) (a : Mu m) (z : J → Mu m) {Y : Type w}
    {f : (J → Mu m) → Y} (h : Uses S f) : f (turn i a * z) = f z := by
  apply h
  intro j hj
  have ne : j ≠ i := fun e ↦ hi (e ▸ hj)
  rw [Pi.mul_apply,turn,Pi.mulSingle_eq_of_ne ne,one_mul]

theorem fix_old (hi : i ∉ S) (a : Mu m) (z : J → Mu m) {Y : Type w}
    {f : (J → Mu m) → Y} (h : Uses S f) : f (fixLabel i a z) = f z := by
  apply h
  intro j hj
  have ne : j ≠ i := fun e ↦ hi (e ▸ hj)
  rw [fixLabel,Function.update_of_ne ne]

namespace Presentation
variable {M : Family m J X} (P : Presentation M S (n+1)) (hi : i ∉ S)

def adjoin (z : J → Mu m) : Relative (M.full (insert i S)) n :=
  (M.branch hi).link (z i) n (P.gen z)

theorem adjoin_uses : Uses (insert i S) (P.adjoin hi) := by
  intro x y h
  rw [adjoin,adjoin,h i (mem_insert_self i S),P.uses x y (fun j hj ↦ h j (mem_insert_of_mem hj))]

theorem adjoin_equiv (c z : J → Mu m) :
    Rel.map (M.on_full (insert i S) c) n (P.adjoin hi z) = P.adjoin hi (c*z) := by
  rw [adjoin,adjoin,(M.branch hi).link_map (M.branch hi) (Equiv.mulLeft (c i)) _
    (M.on_full S c) (M.on_arm hi c),P.equiv]
  rfl

theorem adjoin_rows : Balanced (insert i S) (P.adjoin hi) := by
  intro j hj z
  rcases mem_insert.mp hj with rfl|hj
  · apply Eq.trans (Fintype.sum_equiv (Equiv.mulRight (z j)) _
      (fun a ↦ (M.branch hi).link a n (P.gen z)) (fun a ↦ ?_))
    · exact (M.branch hi).sum_zero _
    rw [adjoin,turn_old hi a z P.uses,Pi.mul_apply,turn,Pi.mulSingle_eq_same]
    rfl
  · have e : i ≠ j := fun E ↦ hi (E.symm ▸ hj)
    have eq (a : Mu m) : (turn j a * z) i = z i := by
      rw [Pi.mul_apply,turn,Pi.mulSingle_eq_of_ne e,one_mul]
    obtain ⟨w,hw⟩ := P.rowReach hi (z i) j hj z
    simp only [adjoin,eq]
    rw [←map_sum,←hw,(M.branch hi).zero_res]

theorem adjoin_fix (a : Mu m) (z : J → Mu m) :
    P.adjoin hi (fixLabel i a z) = (M.branch hi).link a n (P.gen z) := by
  rw [adjoin,fix_old hi a z P.uses,fixLabel,Function.update_self]
end Presentation

end BUFM.Singular.Central.Join
end


end


-- RedFZero
section


/-! # Orthogonality in each slot of a maximal simplex -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Module Finset
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 360000

variable {m : ℕ} [NeZero m] {J : Type u} [Fintype J]

theorem nz (m : ℕ) [NeZero m] : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)

def delta (x y : Mu m) : ℂ := if x = y then 1 else 0

def reduced (x y : Mu m) : ℂ := delta x y - (m:ℂ)⁻¹

theorem vertical (x y : Mu m) : (∑ a : Mu m, reduced (a*x) y) = 0 := by
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight x⁻¹)]
  change (∑ a, reduced (a * x⁻¹ * x) y) = 0
  simp only [inv_mul_cancel_right, reduced, delta, sum_sub_distrib,
    Fintype.sum_ite_eq', sum_const, card_univ,card,nsmul_eq_mul, mul_inv_cancel₀ (nz m),sub_self]

def row (x y : J → Mu m) : ℂ := ∏ j, reduced (x j) (y j)

omit [NeZero m] in
theorem isolate (i : J) (y : J → Mu m) (a : Mu m)
    (w : J → Mu m → ℂ) :
    (∏ j ∈ univ.erase i, w j ((turn i a * y) j)) = ∏ j ∈ univ.erase i, w j (y j) := by
  refine prod_congr rfl fun j hj ↦ ?_
  rw [Pi.mul_apply,turn,Pi.mulSingle_eq_of_ne (mem_erase.mp hj).1,one_mul]

theorem balanced (i : J) (x y : J → Mu m) : (∑ a, row (turn i a * x) y) = 0 := by
  have e (a : Mu m) : row (turn i a * x) y =
      reduced (a*x i) (y i) * ∏ j ∈ univ.erase i, reduced (x j) (y j) := by
    unfold row
    rw [← mul_prod_erase _ _ (mem_univ i),Pi.mul_apply,turn,Pi.mulSingle_eq_same]
    exact congrArg ((reduced (a*x i) (y i)) * ·)
      (isolate i x a (fun j b ↦ reduced b (y j)))
  simp only [e,← sum_mul,vertical,zero_mul]

theorem drop_row (i : J) (w : J → Mu m → ℂ) (f : topCycles m J) :
    (∑ y : J → Mu m, (∏ j ∈ univ.erase i, w j (y j))*f.val y) = 0 := by
  apply (mul_right_inj' (nz m)).mp
  rw [mul_zero]
  let F := fun y : J → Mu m ↦ (∏ j ∈ univ.erase i, w j (y j))*f.val y
  have one (a : Mu m) :
      (∑ y, F y) = ∑ y : J → Mu m, (∏ j ∈ univ.erase i, w j (y j))*f.val (turn i a*y) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft (turn i a)) F]
    apply sum_congr rfl
    intro y _
    exact congrArg (· * f.val (turn i a * y)) (isolate i y a w)
  have E := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun a _ ↦ one a)
  rw [sum_const,card_univ,card,nsmul_eq_mul,sum_comm] at E
  simp only [← mul_sum,f.prop.2,mul_zero,sum_const_zero] at E
  exact E

end BUFM.Singular.Central.Join
end


end


-- RedFProjector
section


/-! # Convolution by the product of centered diagonal kernels -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Module Finset
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 360000
variable {m : ℕ} [NeZero m] {J : Type u} [Fintype J]

def weight (x : J → Mu m) (S : Finset J) (j : J) (y : Mu m) : ℂ :=
  if j ∈ S then reduced (x j) y else delta (x j) y

omit [NeZero m] in
theorem insert_slot (x y : J → Mu m) (S : Finset J) (i : J) (hi : i ∉ S) :
    (∏ j, weight x (insert i S) j (y j)) = (∏ j, weight x S j (y j)) -
      (m:ℂ)⁻¹ * ∏ j ∈ univ.erase i, weight x S j (y j) := by
  rw [← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase univ (fun j ↦ weight x S j (y j)) (mem_univ i)]
  have e : (∏ j ∈ univ.erase i, weight x (insert i S) j (y j)) =
      ∏ j ∈ univ.erase i, weight x S j (y j) := by
    refine prod_congr rfl fun j hj ↦ ?_
    simp only [weight,mem_insert,(mem_erase.mp hj).1,false_or]
  rw [e,← sub_mul]
  congr 1
  simp [weight,hi,reduced]

theorem drop (x : J → Mu m) (S : Finset J) (f : topCycles m J) :
    (∑ y : J → Mu m, (∏ j, weight x S j (y j)) * f.val y) = f.val x := by
  induction S using Finset.induction_on with
  | empty =>
    have e (y : J → Mu m) : (∏ j, weight x ∅ j (y j)) = if x = y then 1 else 0 := by
      simp only [weight,Finset.not_mem_empty,if_false,delta,Fintype.prod_ite_zero,prod_const_one,
        ← funext_iff]
    simp only [e,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]
  | @insert i S hi ih =>
    simp only [insert_slot x _ S i hi,sub_mul,mul_assoc (m:ℂ)⁻¹,sum_sub_distrib,
      ← mul_sum,drop_row, mul_zero,sub_zero,ih]

theorem row_on_cycles (x : J → Mu m) (f : topCycles m J) :
    (∑ y, row x y * f.val y) = f.val x := by
  simpa only [weight,mem_univ,if_true,row] using drop x univ f

end BUFM.Singular.Central.Join
end


end


-- RedFSlice
section


/-! # Extending balanced functions through a fan -/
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

variable {Y : Type w} [AddCommMonoid Y] {f : (J → Mu m) → Y}

theorem slice_uses (hu : Uses (insert i S) f) (a : Mu m) :
    Uses S (fun z ↦ f (fixLabel i a z)) := by
  intro x y h
  apply hu
  intro j hj
  by_cases e : j = i
  · rw [e,fixLabel,fixLabel,Function.update_self,Function.update_self]
  · rw [fixLabel,fixLabel,Function.update_of_ne e,Function.update_of_ne e]
    exact h j ((mem_insert.mp hj).resolve_left e)

theorem slice_balanced (hi : i ∉ S) (hb : Balanced (insert i S) f) (a : Mu m) :
    Balanced S (fun z ↦ f (fixLabel i a z)) := by
  intro j hj z
  have e : i ≠ j := fun E ↦ hi (E.symm ▸ hj)
  apply Eq.trans _ (hb j (mem_insert_of_mem hj) (fixLabel i a z))
  apply Finset.sum_congr rfl
  intro b _
  apply congrArg f
  funext k
  by_cases h : k = i
  · rw [h,Pi.mul_apply,turn,Pi.mulSingle_eq_of_ne e,one_mul,fixLabel,fixLabel,
      Function.update_self,Function.update_self]
  rw [Pi.mul_apply,fixLabel,fixLabel,Function.update_of_ne h,Function.update_of_ne h,
      Pi.mul_apply]

theorem slice_zero (hb : Balanced (insert i S) f) (z : J → Mu m) :
    (∑ a : Mu m, f (fixLabel i a z)) = 0 := by
  apply Eq.trans _ (hb i (mem_insert_self i S) z)
  symm
  apply Fintype.sum_equiv (Equiv.mulRight (z i))
  intro a
  apply congrArg f
  funext k
  by_cases h : k = i
  · rw [h,Pi.mul_apply,turn,Pi.mulSingle_eq_same,fixLabel,Function.update_self]
    rfl
  rw [Pi.mul_apply,turn,Pi.mulSingle_eq_of_ne h,one_mul,fixLabel,Function.update_of_ne h]
namespace Presentation
variable {M : Family m J X} (P : Presentation M S (n+1)) (hi : i ∉ S)

theorem adjoin_lift (h1 : ∀ a, ∀ x : Relative (M.arm S i a) n, x = 0)
    (h2 : ∀ x : Relative (M.full S) n, x = 0)
    (f : (J → Mu m) → ℂ) (hu : Uses (insert i S) f) (hb : Balanced (insert i S) f) :
    ∃ F : Relative (M.full (insert i S)) n →+ ℂ, ∀ z, F (P.adjoin hi z) = f z := by
  choose L hL hL0 using fun a ↦ P.lift _ (slice_uses hu a) (slice_balanced hi hb a)
  let R : Relative (M.full S) (n+1) →+ ℂ :=
    { toFun x := ∑ a, L a x
      map_zero' := by simp
      map_add' x y := by simp [sum_add_distrib] }
  have hs (z : J → Mu m) : R (P.gen z) = 0 := by
    change (∑ a, L a (P.gen z)) = 0
    simp only [hL]
    exact slice_zero hb z
  obtain ⟨F,hF⟩ := (M.branch hi).descend h1 h2 L (P.detect R hs) (fun a ↦ hL0 a hi a)
  refine ⟨F,fun z ↦ ?_⟩
  rw [adjoin,hF,hL,fixLabel,Function.update_eq_self]

theorem adjoin_detect (h1 : ∀ a, ∀ x : Relative (M.arm S i a) n, x = 0)
    (h2 : ∀ x : Relative (M.full S) n, x = 0)
    (F : Relative (M.full (insert i S)) n →+ ℂ) (hF : ∀ z, F (P.adjoin hi z) = 0)
    (x : Relative (M.full (insert i S)) n) : F x = 0 := by
  obtain ⟨y,rfl⟩ := (M.branch hi).generate h1 h2 x
  rw [map_sum]
  refine Finset.sum_eq_zero fun a _ ↦ P.detect (F.comp ((M.branch hi).link a n)) ?_ _
  intro z
  rw [AddMonoidHom.comp_apply,←P.adjoin_fix hi a z,hF]

end Presentation

end BUFM.Singular.Central.Join
end


end


-- RedFAverage
section


/-! # Averaging over deck transformations of the join -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Module Finset
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 360000
variable {m : ℕ} [NeZero m] {J : Type u} [Fintype J]

def coeff (x y : J → Mu m) : ℂ :=
  (m:ℂ)⁻¹ * ∑ a : Mu m, row (shift J a * x) y

theorem invariant (x y : J → Mu m) (b : Mu m) :
    coeff (shift J b * x) y = coeff x y := by
  unfold coeff
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight b)
  intro a
  rw [← mul_assoc]
  rfl

theorem marginal (i : J) (x y : J → Mu m) :
    (∑ b : Mu m, coeff (turn i b * x) y) = 0 := by
  simp only [coeff,← mul_sum]
  rw [sum_comm]
  have e (a : Mu m) : (∑ b, row (shift J a * (turn i b * x)) y) = 0 := by
    simp_rw [mul_left_comm (shift J a) (turn i _) x]
    exact balanced i _ y
  simp only [e,sum_const_zero,mul_zero]

def project : Module.End ℂ ((J → Mu m) → ℂ) where
  toFun f x := ∑ y, coeff x y * f y
  map_add' f g := by ext x; simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c f := by
    funext x
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl (fun y _ ↦ mul_left_comm _ _ _)

theorem project_to_cycles (f : (J → Mu m) → ℂ) :
    project f ∈ topCycles m J := by
  constructor
  · intro b x
    exact sum_congr rfl (fun y _ ↦ congrArg (· * f y) (invariant x y b))
  · intro i x
    change (∑ b, ∑ y, coeff (turn i b * x) y * f y) = 0
    rw [sum_comm]
    simp only [← sum_mul,marginal,zero_mul,sum_const_zero]

def onto : ((J → Mu m) → ℂ) →ₗ[ℂ] (topCycles m J) :=
  project.codRestrict _ project_to_cycles

theorem project_id (f : topCycles m J) : onto f.val = f := by
  apply Subtype.ext
  funext x
  change (∑ y, coeff x y * f.val y) = f.val x
  simp only [coeff,mul_assoc (m:ℂ)⁻¹,sum_mul,← mul_sum]
  rw [sum_comm]
  simp only [row_on_cycles,f.prop.1,sum_const,card_univ,card,nsmul_eq_mul,
    inv_mul_cancel_left₀ (nz m)]

end BUFM.Singular.Central.Join
end


end
