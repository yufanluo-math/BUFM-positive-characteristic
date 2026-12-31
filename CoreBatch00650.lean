import CoreBatch00629
import CoreBatch00638
import CoreBatch00621
import WittChange
import CoreBatch00595


-- IntegralCompletion
section


/-! # Integral completion inside the prescribed blocks -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts UpperImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000
namespace Hyperbolic
variable {N c : ℕ}
attribute [local instance 4000] coordinateOrder
namespace Model
variable (M : Model K n)
local notation "w" => opposite M.σ
local notation "I" => Fin M.N
local notation "A" => M.ρ

/-- An integral multiplier in the designated block group, acting only on the active indices. -/
structure motion (s : Weight (Fin n) → Weight (Fin n)) (P : I → Prop) (u : G) : Prop where
  mem : u ∈ K
  block : M.blocks s u
  supp : M.confined P u

variable {M} {g f : G}
variable {P : Fin M.N → Prop}

theorem motion.inv (h : M.motion s P g) : M.motion s P g⁻¹ :=
  ⟨K.inv_mem h.mem,M.blocks_inv h.block,h.supp.inv⟩

theorem motion.mul (h : M.motion s P g) (hf : M.motion s P f) : M.motion s P (g*f) :=
  ⟨K.mul_mem h.mem hf.mem,M.blocks_mul h.block hf.block,h.supp.mul hf.supp⟩

open Pivot
variable (M) (b : Fin M.N) (v : Fin M.N → M.E)

theorem completion_integral (hv : ∀ j, ‖v j‖ ≤ 1) :
    integral (completion M.σ M.star b v) := by
  have he (i j : I) : ‖e (E:=M.E) i j‖ ≤ 1 := by
    rw [e]
    split <;> simp
  have hr (i) : ‖coeff M.σ M.star b v i‖ ≤ 1 := by
    rw [coeff]
    split
    · simp
    rw [M.isometric]
    exact hv _
  intro i j
  by_cases hi : i = b
  · subst i
    rw [main_row]
    exact hv j
  rw [other_row _ _ _ _ hi,Pivot.shifted,sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_neg,norm_mul]
  exact max_le (he i j) (mul_le_one₀ (hr _) (norm_nonneg _) (he _ _))

theorem completion_confined (hp : ∀ i, P (w i) ↔ P i) (hb : P b)
    (hv : ∀ j, v j ≠ 0 → P j) (hg : A g = completion M.σ M.star b v) :
    M.confined P g := by
  intro i hi j
  have ne : i ≠ b := fun e ↦ hi (e.symm ▸ hb)
  have hz : v (w i) = 0 := by
    by_contra hn
    exact hi ((hp i).mp (hv _ hn))
  rw [hg,other_row _ _ _ _ ne,Pivot.shifted,coeff,hz,map_zero,ite_self,zero_mul,sub_zero,e,one_apply]

theorem completion_blocks
    (hv : ∀ j, v j ≠ 0 → ∀ x, s x = x → entries x (M.σ b) = entries x (M.σ j))
    (hg : A g = completion M.σ M.star b v) : M.blocks s g := by
  intro i j hij x hx
  rw [hg] at hij
  by_cases hi : i = b
  · subst i
    rw [main_row] at hij
    exact hv j hij x hx
  by_cases he : i = j
  · rw [he]
  rw [other_row _ _ _ _ hi,Pivot.shifted,e,if_neg he,zero_sub,neg_ne_zero] at hij
  have hj : w b = j := by
    by_contra h
    exact (right_ne_zero_of_mul hij) (by rw [e,if_neg h])
  have hn : v (w i) ≠ 0 := by
    intro e
    exact (left_ne_zero_of_mul hij) (by rw [coeff,e,map_zero,ite_self])
  have eq := hv _ hn x hx
  rw [opposite_entries] at eq
  rw [← hj,opposite_entries,eq,neg_neg]

theorem normalized_dot (g : G) (hb : w b ≠ b) :
    dot M.σ M.star (fun j ↦ A g b j / A g b b) (fun j ↦ A g b j / A g b b) = 0 := by
  have h := M.row_dot g b b
  rw [e,if_neg hb.symm] at h
  simp only [dot,map_div₀,div_mul_div_comm,← Finset.sum_div]
  rw [← dot,h,zero_div]

theorem complete_row (g : G) (hg : M.blocks s g)
    (hp : ∀ i, P (w i) ↔ P i) (hb : P b) (hw : w b ≠ b)
    (hs : ∀ j, A g b j ≠ 0 → P j) (hm : ∀ j, ‖A g b j‖ ≤ ‖A g b b‖) :
    ∃ u : G, M.motion s P u ∧ (∀ j, A u b j = A g b j / A g b b) ∧
      (∀ i, A u i b = (1 : Matrix I I M.E) i b) := by
  obtain ⟨j,hj⟩ := M.row_ne g b
  have hn := (norm_pos_iff.mpr hj).trans_le (hm j)
  let v (j) := A g b j / A g b b
  have hv : v b = 1 := div_self (norm_pos_iff.mp hn)
  have ht (i) : M.star (M.star (v i)) = v i := by
    dsimp only [v]
    rw [map_div₀,map_div₀,M.star_twice,M.star_twice]
  have hi (j) : ‖v j‖ ≤ 1 := by
    dsimp only [v]
    rw [norm_div,div_le_one hn]
    exact hm _
  have hz (j) (h : v j ≠ 0) : A g b j ≠ 0 := by
    intro e
    exact h (by simp only [v,e,zero_div])
  obtain ⟨u,hu⟩ := (M.full _).mpr (Matrix.mul_eq_one_comm.mp
    (Pivot.unitary M.σ M.star b v hv ht (M.normalized_dot b g hw) hw))
  refine ⟨u,⟨(M.compact_iff _).mpr ?_,M.completion_blocks b v
    (fun j h ↦ hg b j (hz j h)) hu,
    M.completion_confined b v hp hb (fun j h ↦ hs j (hz j h)) hu⟩,?_,?_⟩
  · rw [hu]
    exact M.completion_integral b v hi
  · intro k
    rw [hu,main_row]
  intro k
  rw [hu,main_col _ _ _ _ hv hw]

end Model
end Hyperbolic

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- ClearIntegralRow
section


/-! # Eliminating a row and preserving its pivot column -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts UpperImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000
namespace Hyperbolic
variable {N c : ℕ}
attribute [local instance 4000] coordinateOrder
namespace Model
variable (M : Model K n)
local notation "w" => opposite M.σ
local notation "I" => Fin M.N
local notation "A" => M.ρ

variable {g u : G} {P : Fin M.N → Prop} {b : Fin M.N}

theorem unchanged_column (h : ∀ i, A u i b = (1 : Matrix I I M.E) i b)
    (g : G) (i : I) : A (g*u) i b = A g i b := by
  rw [map_mul,mul_apply]
  simp only [h]
  rw [← mul_apply,mul_one]

theorem unchanged_inverse (h : ∀ i, A u i b = (1 : Matrix I I M.E) i b)
    (i : I) : A u⁻¹ i b = (1 : Matrix I I M.E) i b := by
  have e := M.unchanged_column h u⁻¹ i
  rw [inv_mul_cancel,map_one] at e
  exact e.symm

theorem clear_by_inverse (h : ∀ j, A u b j = A g b j / A g b b)
    (hd : A g b b ≠ 0) : M.lone (g*u⁻¹) b := by
  have r (j) : A g b j = A g b b * A u b j := by
    rw [h,mul_div_cancel₀ _ hd]
  intro j hj
  have z : (A u * A (u⁻¹)) b j = 0 := by
    rw [← map_mul,mul_inv_cancel,map_one,one_apply,if_neg hj.symm]
  calc
    _ = A g b b * (A u * A (u⁻¹)) b j := by
      rw [map_mul,mul_apply,mul_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [r k,mul_assoc]
    _ = 0 := by rw [z,mul_zero]

theorem clear_row (g : G) (hg : M.blocks s g) (b : I)
    (hp : ∀ i, P (w i) ↔ P i) (hb : P b) (hw : w b ≠ b)
    (hs : ∀ j, A g b j ≠ 0 → P j) (hm : ∀ j, ‖A g b j‖ ≤ ‖A g b b‖) :
    ∃ u : G, M.motion s P u ∧ M.lone (g*u) b ∧ (∀ i, A (g*u) i b = A g i b) := by
  obtain ⟨u,hu,hr,hc⟩ := M.complete_row b g hg hp hb hw hs hm
  obtain ⟨j,hj⟩ := M.row_ne g b
  have hn := (norm_pos_iff.mpr hj).trans_le (hm j)
  exact ⟨u⁻¹,hu.inv,M.clear_by_inverse hr (norm_pos_iff.mp hn),
    M.unchanged_column (M.unchanged_inverse hc) g⟩

end Model
end Hyperbolic

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- UnitaryExchange
section


/-! # Paired exchanges inside the block of a pivot -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts UpperImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000
namespace Hyperbolic
variable {N c : ℕ}
attribute [local instance 4000] coordinateOrder
namespace Model
variable (M : Model K n)
local notation "w" => opposite M.σ
local notation "I" => Fin M.N
local notation "A" => M.ρ

variable {P : Fin M.N → Prop}

theorem exchange (b d : I) (hb : w b ≠ b) (hd : w d ≠ d) :
    ∃ p : I → I, Function.Involutive p ∧ (∀ i, p (w i) = w (p i)) ∧
    p b = d ∧ ∀ i, p i = i ∨ (i = b ∧ p i = d) ∨ (i = d ∧ p i = b) ∨
      (i = w b ∧ p i = w d) ∨ (i = w d ∧ p i = w b) := by
  let p (i : I) := if i = b then d else if i = d then b else if i = w b then w d
    else if i = w d then w b else i
  have pb : p b = d := if_pos rfl
  have pd : p d = b := by
    by_cases h : d = b
    · rw [h,pb,h]
    simp only [p,if_neg h,ite_true,ite_false]
  have pwb : p (w b) = w d := by
    by_cases h : w b = d
    · rw [h,pd,← h,opposite_twice M.σ b]
    simp only [p,if_neg hb,if_neg h,ite_true,ite_false]
  have pwd : p (w d) = w b := by
    by_cases h : w d = b
    · rw [h,pb,← h,opposite_twice M.σ d]
    by_cases e : w d = w b
    · rw [e,pwb,e]
    simp only [p,if_neg h,if_neg hd,if_neg e,ite_true,ite_false]
  have other (i) (h : i ≠ b) (k : i ≠ d) (h' : i ≠ w b) (k' : i ≠ w d) : p i = i := by
    simp only [p,if_neg h,if_neg k,if_neg h',if_neg k']
  have alt (i) : p i = i ∨ (i = b ∧ p i = d) ∨ (i = d ∧ p i = b) ∨
      (i = w b ∧ p i = w d) ∨ (i = w d ∧ p i = w b) := by
    by_cases h : i = b
    · exact .inr (.inl ⟨h,h.symm ▸ pb⟩)
    by_cases k : i = d
    · exact .inr (.inr (.inl ⟨k,k.symm ▸ pd⟩))
    by_cases h' : i = w b
    · exact .inr (.inr (.inr (.inl ⟨h',h'.symm ▸ pwb⟩)))
    by_cases k' : i = w d
    · exact .inr (.inr (.inr (.inr ⟨k',k'.symm ▸ pwd⟩)))
    exact .inl (other i h k h' k')
  refine ⟨p,?_,?_,pb,alt⟩
  · intro i
    rcases alt i with h | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · rw [h,h]
    · rw [pb,pd]
    · rw [pd,pb]
    · rw [pwb,pwd]
    rw [pwd,pwb]
  intro i
  by_cases h : i = b
  · rw [h,pb,pwb]
  by_cases k : i = d
  · rw [k,pd,pwd]
  by_cases h' : i = w b
  · rw [h',pwb,opposite_twice M.σ b,pb,opposite_twice M.σ d]
  by_cases k' : i = w d
  · rw [k',pwd,opposite_twice M.σ d,pd,opposite_twice M.σ b]
  rw [other i h k h' k']
  apply other
  · exact fun e ↦ h' ((opposite_twice M.σ i).symm.trans (congrArg w e))
  · exact fun e ↦ k' ((opposite_twice M.σ i).symm.trans (congrArg w e))
  · exact (opposite_twice M.σ).injective.ne h
  exact (opposite_twice M.σ).injective.ne k

theorem change_columns (b d : I) (hb : w b ≠ b) (hd : w d ≠ d)
    (hp : ∀ i, P (w i) ↔ P i) (hpb : P b) (hpd : P d)
    (hx : ∀ x, s x = x → entries x (M.σ b) = entries x (M.σ d)) :
    ∃ (u : G) (p : I → I), M.motion s P u ∧ p b = d ∧
      ∀ (g : G) (i j : I), A (g*u) i j = A g i (p j) := by
  obtain ⟨p,h,hw,e,he⟩ := M.exchange b d hb hd
  have ha := perm_dual M.σ M.star p h hw
  obtain ⟨u,hu⟩ := (M.full (perm p)).mpr (by rw [ha,perm_unit p h])
  have hk : u ∈ K := (M.compact_iff u).mpr (by
    rw [hu]
    exact perm_integral p)
  refine ⟨u,p,⟨hk,?_,?_⟩,e,?_⟩
  · intro i j hij x hs
    have hi : p i = j := by
      by_contra hn
      exact hij (by rw [hu,perm,of_apply,if_neg hn])
    subst j
    rcases he i with k|⟨k,l⟩|⟨k,l⟩|⟨k,l⟩|⟨k,l⟩
    · rw [k]
    · rw [l,k,hx _ hs]
    · rw [l,k,hx _ hs]
    · rw [l,k,opposite_entries,opposite_entries,hx _ hs]
    rw [l,k,opposite_entries,opposite_entries,hx _ hs]
  · intro i hi j
    have eq : p i = i := by
      rcases he i with k|⟨k,_⟩|⟨k,_⟩|⟨k,_⟩|⟨k,_⟩
      · exact k
      · exact False.elim (hi (k.symm ▸ hpb))
      · exact False.elim (hi (k.symm ▸ hpd))
      · exact False.elim (hi (k.symm ▸ (hp b).mpr hpb))
      exact False.elim (hi (k.symm ▸ (hp d).mpr hpd))
    rw [hu,perm,of_apply,eq,one_apply]
  intro g i j
  rw [map_mul,hu,mul_apply,Finset.sum_eq_single (p j)]
  · rw [perm,of_apply,h j,if_pos rfl,mul_one]
  · intro k _ hk
    have ne : p k ≠ j := fun a ↦ hk ((h k).symm.trans (congrArg p a))
    rw [perm,of_apply,if_neg ne,mul_zero]
  simp

end Model
end Hyperbolic

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- RimCoordinates
section


/-! # The boundary of the simplex in barycentric coordinates -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open scoped RealInnerProductSpace
namespace Pair
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Coordinate
variable {n : ℕ}
local notation "J" => Fin (n+2)

theorem skip_ne (i : J) (j : Fin (n+1)) : skipIndex i j ≠ i := by
  intro h
  have u := congrArg Fin.val h
  simp only [skipIndex] at u
  split at u <;> omega

theorem skip_inj (i : J) : Function.Injective (skipIndex i) := by
  intro a b e
  have u := congrArg Fin.val e
  simp only [skipIndex] at u
  apply Fin.ext
  split_ifs at u <;> omega

theorem hits (i a : J) (h : a ≠ i) : ∃ j, skipIndex i j = a := by
  by_cases b : a.val < i.val
  · refine ⟨⟨a.val,by omega⟩,?_⟩
    apply Fin.ext
    simp [skipIndex,b]
  refine ⟨⟨a.val-1,by omega⟩,?_⟩
  apply Fin.ext
  simp only [skipIndex]
  split <;> omega

theorem omit_face (i : J) (x : Simplex n) : (face i x).val i = 0 := by
  change (∑ j, if skipIndex i j = i then x.val j else 0) = 0
  exact Finset.sum_eq_zero fun j _ ↦ if_neg (skip_ne _ _)

theorem rim_iff (x : Simplex (n+1)) : Rim x ↔ ∃ i, x.val i = 0 := by
  constructor
  · rintro ⟨i,w,rfl⟩
    exact ⟨i,omit_face i w⟩
  rintro ⟨i,hi⟩
  have e : (∑ j, x.val (skipIndex i j)) = ∑ j ∈ univ.erase i, x.val j := by
    refine Finset.sum_bij (fun j _ ↦ skipIndex i j)
      (fun j _ ↦ mem_erase.mpr ⟨skip_ne _ _,mem_univ _⟩)
      (fun _ _ _ _ u ↦ skip_inj i u) ?_ (fun _ _ ↦ rfl)
    intro j hj
    obtain ⟨a,rfl⟩ := hits i j (mem_erase.mp hj).1
    exact ⟨a,mem_univ _,rfl⟩
  have e' := Finset.add_sum_erase univ x.val (mem_univ i)
  rw [hi,zero_add,x.prop.2] at e'
  let w : Simplex n := ⟨fun j ↦ x.val (skipIndex i j),fun _ ↦ x.prop.1 _,e.trans e'⟩
  refine ⟨i,w,Subtype.ext (funext fun j ↦ ?_)⟩
  by_cases h : j = i
  · subst j
    exact (omit_face i w).trans hi.symm
  obtain ⟨a,rfl⟩ := hits i j h
  change (∑ k, if skipIndex i k = skipIndex i a then w.val k else 0) = _
  simp only [(skip_inj i).eq_iff,Finset.sum_ite_eq',mem_univ,if_true]
  rfl
end Coordinate



end Pair

end BUFM.Singular

end
end


-- Orthant
section


/-! # A positively homogeneous change from the orthant to a half-space -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open scoped RealInnerProductSpace
namespace Pair
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Coordinate
variable {n : ℕ}
local notation "J" => Fin (n+2)

def smallest (x : J → ℝ) := univ.inf' univ_nonempty x

theorem attained (x : J → ℝ) : ∃ i, smallest x = x i := by
  obtain ⟨i,_,h⟩ := univ.exists_mem_eq_inf' univ_nonempty x
  exact ⟨i,h⟩

theorem lower (x : J → ℝ) (i : J) : smallest x ≤ x i :=
  inf'_le _ (mem_univ i)

theorem small_cont : Continuous (smallest (n:=n)) := by
  exact Continuous.finset_inf'_apply univ_nonempty (f:=fun i (x : J → ℝ) ↦ x i)
    fun i _ ↦ continuous_apply i

theorem small_ne (x : Simplex (n+1)) : 0 ≤ smallest x.val :=
  le_inf' _ _ fun _ _ ↦ x.prop.1 _

theorem small_rim (x : Simplex (n+1)) : Rim x ↔ smallest x.val = 0 := by
  rw [rim_iff]
  constructor
  · rintro ⟨i,e⟩
    exact le_antisymm ((lower _ i).trans_eq e) (small_ne x)
  obtain ⟨i,h⟩ := attained x.val
  exact fun g ↦ ⟨i,h.symm.trans g⟩

theorem translate (x : J → ℝ) (a b : ℝ) :
    smallest (fun i ↦ x i - a + b) = smallest x - a + b := by
  obtain ⟨i,ei⟩ := attained x
  obtain ⟨j,ej⟩ := attained (fun i ↦ x i - a + b)
  apply le_antisymm
  · rw [ei]
    exact lower (fun i ↦ x i - a + b) i
  rw [ej]
  exact add_le_add_right (sub_le_sub_right (lower x j) a) b

theorem scale_min (x : J → ℝ) {a : ℝ} (h : 0 ≤ a) :
    smallest (a • x) = a * smallest x := by
  obtain ⟨i,ei⟩ := attained x
  obtain ⟨j,ej⟩ := attained (a • x)
  apply le_antisymm
  · rw [ei]
    exact lower (a • x) i
  rw [ej]
  exact mul_le_mul_of_nonneg_left (lower x j) h

def up (x : J → ℝ) (i : J) := x i - x 0 + smallest x
def down (y : J → ℝ) (i : J) := y i - smallest y + y 0

theorem up_zero (x : J → ℝ) : up x 0 = smallest x := by simp [up]
theorem small_zero : smallest (0 : J → ℝ) = 0 := (attained _).choose_spec
theorem down_zero : down (0 : J → ℝ) = 0 := by ext; simp [down,small_zero]
theorem zero_up : up (0 : J → ℝ) = 0 := by ext; simp [up,small_zero]

theorem down_up (x : J → ℝ) : down (up x) = x := by
  funext i
  unfold down up
  rw [translate]
  ring

theorem up_down (y : J → ℝ) : up (down y) = y := by
  funext i
  unfold up down
  rw [translate]
  ring

theorem scale_up (x : J → ℝ) {a : ℝ} (h : 0 ≤ a) :
    up (a • x) = a • up x := by
  funext i
  simp only [up,scale_min x h,Pi.smul_apply,smul_eq_mul]
  ring

theorem scale_down (x : J → ℝ) {a : ℝ} (h : 0 ≤ a) :
    down (a • x) = a • down x := by
  funext i
  simp only [down,scale_min x h,Pi.smul_apply,smul_eq_mul]
  ring

theorem nonneg_down {y : J → ℝ} (hy : 0 ≤ y 0) (j : J) : 0 ≤ down y j :=
  add_nonneg (sub_nonneg.mpr (lower _ j)) hy

theorem nonzero (x : Simplex (n+1)) : up x.val ≠ 0 := by
  intro e
  have u := down_up x.val
  rw [e,down_zero] at u
  have w := x.prop.2
  rw [←u] at w
  simp at w
end Coordinate



end Pair

end BUFM.Singular

end
end


-- NorthPole
section


/-! # Normalizing the half-space coordinates on the simplex -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open scoped RealInnerProductSpace
namespace Pair
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Coordinate
variable {n : ℕ}
local notation "J" => Fin (n+2)
local notation "H₀" => EuclideanSpace ℝ J
def north (n : ℕ) : Sphere (EuclideanSpace ℝ (Fin (n+2))) :=
  ⟨EuclideanSpace.single 0 1,by simp [Metric.mem_sphere]⟩

theorem altitude (v : H₀) : ⟪(north n).val,v⟫ = v 0 := by
  rw [north,EuclideanSpace.inner_single_left]
  simp

def vector (x : Simplex (n+1)) : H₀ :=
  (WithLp.equiv 2 (J → ℝ)).symm (up x.val)

theorem pos_vector (x : Simplex (n+1)) : 0 < ‖vector x‖ := by
  apply norm_pos_iff.mpr
  intro e
  apply nonzero x
  exact congrArg (WithLp.equiv 2 (J → ℝ)) e

theorem vector_cont : Continuous (vector (n:=n)) := by
  apply (PiLp.continuous_equiv_symm 2 (fun _ : J ↦ ℝ)).comp (f:=fun x : Simplex (n+1) ↦ up x.val)
  exact continuous_pi fun i ↦ (((continuous_apply i).comp continuous_subtype_val).sub
    ((continuous_apply 0).comp continuous_subtype_val)).add (small_cont.comp continuous_subtype_val)

theorem sphere_mem (x : Simplex (n+1)) :
    ‖vector x‖⁻¹ • vector x ∈ Metric.sphere (0:H₀) 1 := by
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pos_vector x)),inv_mul_cancel₀ (pos_vector x).ne']

def unit : C(Simplex (n+1),Sphere H₀) where
  toFun x := ⟨‖vector x‖⁻¹ • vector x,sphere_mem x⟩
  continuous_toFun := by
    have h := vector_cont (n:=n)
    exact ((h.norm.inv₀ (fun x ↦ (pos_vector x).ne')).smul h).subtype_mk sphere_mem

theorem zero_value (x : Simplex (n+1)) :
    ⟪(north n).val,(unit x).val⟫ = ‖vector x‖⁻¹ * smallest x.val := by
  rw [altitude]
  change ‖vector x‖⁻¹ * up x.val 0 = _
  rw [up_zero]

theorem scalar_law (x : Simplex (n+1)) (a : ℝ) (y : J → ℝ)
    (ha : 0 < a) (he : up x.val = a • y) :
    (unit x).val = ‖(WithLp.equiv 2 (J → ℝ)).symm y‖⁻¹ • (WithLp.equiv 2 (J → ℝ)).symm y := by
  let v : H₀ := (WithLp.equiv 2 (J → ℝ)).symm y
  have e : vector x = a • v := congrArg (WithLp.equiv 2 (J → ℝ)).symm he
  change ‖vector x‖⁻¹ • vector x = _
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ ha.ne',mul_one]
end Coordinate



end Pair

end BUFM.Singular

end
end


-- SimplexHemisphere
section


/-! # Explicit simplex parametrization of a hemisphere in every dimension -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open scoped RealInnerProductSpace
namespace Pair
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Coordinate
variable {n : ℕ}
local notation "J" => Fin (n+2)
local notation "H₀" => EuclideanSpace ℝ J

theorem injective : Function.Injective (unit (n:=n)) := by
  intro x y h
  have e : ‖vector x‖⁻¹ • up x.val = ‖vector y‖⁻¹ • up y.val :=
    congrArg (fun v : Sphere H₀ ↦ (WithLp.equiv 2 (J → ℝ)) v.val) h
  have w := congrArg down e
  rw [scale_down _ (inv_pos.mpr (pos_vector x)).le,
    scale_down _ (inv_pos.mpr (pos_vector y)).le,down_up,down_up] at w
  have g := congrArg (fun v : J → ℝ ↦ ∑ i,v i) w
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,x.prop.2,y.prop.2,mul_one] at g
  rw [g] at w
  exact Subtype.ext (smul_right_injective _ (inv_pos.mpr (pos_vector y)).ne' w)

theorem onto (v : Sphere H₀) (h : 0 ≤ ⟪(north n).val,v.val⟫) :
    ∃ x, unit x = v := by
  let y := (WithLp.equiv 2 (J → ℝ)) v.val
  have hv : (WithLp.equiv 2 (J → ℝ)).symm y = v.val := rfl
  rw [altitude] at h
  have u : ∀ j, 0 ≤ down y j := nonneg_down h
  have e : down y ≠ 0 := by
    intro a
    have b := up_down y
    rw [a,zero_up] at b
    have k : v.val = 0 := congrArg (WithLp.equiv 2 (J → ℝ)).symm b.symm
    have hv' := norm_sphere v
    rw [k,norm_zero] at hv'
    exact zero_ne_one hv'
  let b := ∑ j, down y j
  have hb : 0 < b := by
    have ha : ∃ j, 0 < down y j := by
      by_contra! p
      exact e (funext fun i ↦ le_antisymm (p i) (u i))
    obtain ⟨j,hj⟩ := ha
    exact Finset.sum_pos' (fun i _ ↦ u i) ⟨j,mem_univ _,hj⟩
  let x : Simplex (n+1) := ⟨b⁻¹ • down y,fun i ↦ mul_nonneg (inv_pos.mpr hb).le (u i),by
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ hb.ne'⟩
  have eq : up x.val = b⁻¹ • y := by
    change up (b⁻¹ • down y) = _
    rw [scale_up _ (inv_pos.mpr hb).le,up_down]
  refine ⟨x,Subtype.ext ?_⟩
  rw [scalar_law x b⁻¹ y (inv_pos.mpr hb) eq,hv,norm_sphere,inv_one,one_smul]

def hemisphere : Hemisphere (north n) n where
  param := unit
  positive x := by rw [zero_value]; exact mul_nonneg (inv_pos.mpr (pos_vector x)).le (small_ne _)
  covers := onto
  one := injective
  rim x := by
    rw [small_rim,zero_value,mul_eq_zero,or_iff_right (inv_pos.mpr (pos_vector x)).ne']
end Coordinate



end Pair

end BUFM.Singular

end
end


-- QuotientOrientation
section



/-! # The two orientations of the vanishing sphere from one quotient simplex -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open scoped RealInnerProductSpace
namespace Pair
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Hemisphere
variable {s : Sphere E} {n : ℕ} (P : Hemisphere s n)

theorem reflection_norm (u : Sphere E) :
    ‖s.val - (2 * ⟪s.val,u.val⟫) • u.val‖ = 1 := by
  have e : ‖s.val - (2 * ⟪s.val,u.val⟫) • u.val‖^2 = 1 := by
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,norm_sphere,
        norm_sphere,mul_one,sq_abs]
    ring
  exact (sq_eq_one_iff.mp e).resolve_right (by linarith [norm_nonneg (s.val - (2 * ⟪s.val,u.val⟫) • u.val)])

def reflection : C(Simplex (n+1),Sphere E) where
  toFun x := ⟨s.val - (2 * ⟪s.val,(P.param x).val⟫) • (P.param x).val,by
    rw [Metric.mem_sphere,dist_zero_right,reflection_norm]⟩
  continuous_toFun := by
    have a := P.param.continuous.subtype_val
    apply Continuous.subtype_mk
    exact continuous_const.sub ((continuous_const.mul (continuous_const.inner a)).smul a)

def model : Model n ≃ₜ Sphere E :=
  (P.collapses (g:=P.reflection) (fun _ ↦ rfl)).homeo

def orientation (h : SphereClass n) : ℤ ≃+ H (Sphere E) n :=
  h.choose.trans (identify n P.model)

end Hemisphere

def HemisphereIn (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :=
  Σ s : Sphere E, Hemisphere s n

def standardHemisphere {m : ℕ} (h : 2 < m) :
    HemisphereIn (EuclideanSpace ℝ (Fin (m-1))) (m-3) := by
  have e : m-1 = m-3+2 := by omega
  rw [e]
  exact ⟨Coordinate.north _,Coordinate.hemisphere⟩




end Pair

end BUFM.Singular

end
end


-- TransportGram
section



/-! # Transporting the ordered Gram matrix along an integral embedding -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection.Hyperbolic
open Matrix HalfCuts
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 430000
set_option linter.unusedSectionVars false
variable {n c N : ℕ}

attribute [local instance 4000] coordinateOrder
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {E : Type v} [NormedField E]

namespace Coordinates
variable {R : Type u} [CommRing R] {τ : E ≃+* E} {τ₀ : R ≃+* R}
    {B : GL ι E} {e : Fin N ≃ ι} (f : R →+* E)

theorem transported (h : ∀ r, f (τ₀ r) = τ (f r)) {A : Matrix (Fin N) (Fin N) R}
    (he : ∀ i j, B.val (e i) (e j) = f (A i j)) (i j : Fin N) :
    (Hermitian.adj τ B.val * B.val) (e i) (e j) = f (Hermitian.gram τ₀ A i j) := by
  rw [mul_apply,← Equiv.sum_comp e,Hermitian.gram,mul_apply,map_sum]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  change τ (B.val (e k) (e i)) * B.val (e k) (e j) = f (τ₀ (A k i)*A k j)
  rw [map_mul,h,he,he]

theorem arrange (h : ∀ r, f (τ₀ r) = τ (f r)) {A : Matrix (Fin N) (Fin N) R}
    (he : ∀ i j, B.val (e i) (e j) = f (A i j)) (ha : Hermitian.gram τ₀ A = Hermitian.hyperbolicForm R N) :
    ∃ c, ∃ σ : Fin N ≃ Slots (N/2) c, StrictMono (entries WallSlope.regular ∘ σ) ∧
      ∃ k : Fin N ≃ ι, adapted B k τ σ := by
  obtain ⟨c,σ,hσ,p,hp⟩ := ordered R N
  refine ⟨c,σ,hσ,p.trans e,?_⟩
  unfold adapted
  ext i j
  change (Hermitian.adj τ B.val * B.val) (e (p i)) (e (p j)) =
    if opposite σ i = j then 1 else 0
  rw [transported f h he,ha,hp]
  split <;> simp

end Coordinates

end BUFM.PositiveBG.SignedSatake.Reflection.Hyperbolic
end

end


-- NoncentralPivot
section


/-! # A noncentral maximum in an isotropic row -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts UpperImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000
namespace Hyperbolic
variable {N c : ℕ}
attribute [local instance 4000] coordinateOrder
namespace Model
variable (M : Model K n)
local notation "w" => opposite M.σ
local notation "I" => Fin M.N
local notation "A" => M.ρ

theorem strict_ultra_sum (f : I → M.E) (t : Finset I) {r : ℝ} (hr : 0 < r)
    (h : ∀ j ∈ t, ‖f j‖ < r) : ‖∑ j ∈ t, f j‖ < r := by
  induction t using Finset.induction_on with
  | empty => simpa using hr
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h i (Finset.mem_insert_self _ _)) (ih (fun j hj ↦ h _ (Finset.mem_insert_of_mem hj))))

/-- A central entry cannot be the sole largest term if its square is larger
    than the norm of the Hermitian self-pairing. -/
theorem move_fixed (g : G) (i a : I) (ha : w a = a)
    (hm : ∀ j, ‖A g i j‖ ≤ ‖A g i a‖)
    (hd : ‖Pivot.e (E:=M.E) i (w i)‖ < ‖A g i a‖ * ‖A g i a‖) :
    ∃ b, w b ≠ b ∧ ‖A g i b‖ = ‖A g i a‖ := by
  let x := A g i
  let f (j) := x j * M.star (x (w j))
  have he : ∑ j, f j = Pivot.e i (w i) := M.row_dot g i i
  have hf : ‖f a‖ = ‖x a‖ * ‖x a‖ := by simp only [f,ha,norm_mul,M.isometric]
  have hr : 0 < ‖x a‖ * ‖x a‖ := (norm_nonneg _).trans_lt hd
  have hx : 0 < ‖x a‖ := pos_of_mul_pos_left hr (norm_nonneg _)
  by_contra h
  have ht : ‖∑ j ∈ Finset.univ.erase a, f j‖ < ‖x a‖ * ‖x a‖ := by
    refine M.strict_ultra_sum f _ hr ?_
    intro j hj
    have hj' := (Finset.mem_erase.mp hj).1
    have hn : w j ≠ j := fun e ↦ hj' (M.unique_fixed e ha)
    have hlt : ‖x j‖ < ‖x a‖ := lt_of_le_of_ne (hm j) (fun e ↦ h ⟨j,hn,e⟩)
    dsimp only [f]
    rw [norm_mul,M.isometric]
    exact (mul_le_mul_of_nonneg_left (hm _) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hlt hx)
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ a)] at he
  have he' := eq_sub_of_add_eq he
  have hn : ‖f a‖ < ‖x a‖ * ‖x a‖ := by
    rw [he',sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    rw [norm_neg]
    exact max_lt hd ht
  exact hn.ne hf

theorem row_maximum (g : G) (i a : I) (hm : ∀ j, ‖A g i j‖ ≤ ‖A g i a‖)
    (h : w i ≠ i ∨ 1 < ‖A g i a‖) :
    ∃ b, w b ≠ b ∧ ‖A g i b‖ = ‖A g i a‖ := by
  by_cases ha : w a = a
  · apply M.move_fixed g i a ha hm
    rcases h with hi|hi
    · obtain ⟨j,hj⟩ := M.row_ne g i
      have hp := (norm_pos_iff.mpr hj).trans_le (hm j)
      rw [Pivot.e,if_neg hi.symm,norm_zero]
      exact mul_pos hp hp
    have hl : ‖Pivot.e (E:=M.E) i (w i)‖ ≤ 1 := by
      rw [Pivot.e]
      split <;> simp
    exact hl.trans_lt (one_lt_mul_of_lt_of_le hi hi.le)
  exact ⟨a,ha,rfl⟩

theorem noncentral_max (g : G) (i : I) (hi : w i ≠ i) :
    ∃ b, w b ≠ b ∧ A g i b ≠ 0 ∧ ∀ j, ‖A g i j‖ ≤ ‖A g i b‖ := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun j ↦ ‖A g i j‖)
    ⟨i,Finset.mem_univ i⟩
  obtain ⟨b,hb,e⟩ := M.row_maximum g i a (fun j ↦ ha j (Finset.mem_univ _)) (.inl hi)
  obtain ⟨j,hj⟩ := M.row_ne g i
  have h (k) : ‖A g i k‖ ≤ ‖A g i b‖ := e.symm ▸ ha k (Finset.mem_univ _)
  exact ⟨b,hb,norm_pos_iff.mp ((norm_pos_iff.mpr hj).trans_le (h j)),h⟩

end Model
end Hyperbolic

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- UnitaryInterval
section




/-! # Triangular bounds and transformations on a symmetric interval -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts UpperImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000
namespace Hyperbolic
variable {N c : ℕ}
attribute [local instance 4000] coordinateOrder
namespace Model
variable (M : Model K n)
local notation "w" => opposite M.σ
local notation "I" => Fin M.N
local notation "A" => M.ρ

variable {g : G} {P : Fin M.N → Prop}

theorem clear_isotropic (g : G) (hg : M.blocks s g) (b : I)
    (hp : ∀ i, P (w i) ↔ P i) (hb : P b) (hw : w b ≠ b)
    (hs : ∀ j, A g b j ≠ 0 → P j) :
    ∃ u : G, M.motion s P u ∧ M.lone (g*u) b := by
  obtain ⟨d,hd,hn,hm⟩ := M.noncentral_max g b hw
  obtain ⟨u,p,hu,he,hr⟩ := M.change_columns b d hw hd hp hb (hs _ hn) (hg b d hn)
  have hmax (j) : ‖A (g*u) b j‖ ≤ ‖A (g*u) b b‖ := by
    rw [hr,hr,he]
    exact hm _
  have hs' (j) (h : A (g*u) b j ≠ 0) : P j := by
    by_contra hj
    rw [hu.supp.right hp _ hj] at h
    exact hj (hs j h)
  obtain ⟨t,ht,hl,_⟩ := M.clear_row (g*u) (M.blocks_mul hg hu.block) b hp hb hw hs' hmax
  exact ⟨u*t,hu.mul ht,mul_assoc g u t ▸ hl⟩

def interval (r : ℕ) (i : I) := i.val ≤ r ∧ (w i).val ≤ r

theorem interval_flip (r : ℕ) (i : I) : M.interval r (w i) ↔ M.interval r i := by
  rw [interval,interval,opposite_twice M.σ i,and_comm]

/-- At cutoff r, larger rows and the columns paired with them are triangular. -/
def reduced (g : G) (r : ℕ) : Prop :=
  ∀ i j : I, j < i → (r ≤ i.val ∨ r ≤ (w j).val) → A g i j = 0

theorem preserve_reduced {r : ℕ} {u : G}
    (hg : M.reduced g (r+1)) (hu : M.confined (M.interval r) u) :
    M.reduced (g*u) (r+1) := by
  intro i j hi h
  by_cases hj : M.interval r j
  · have hri : r < i.val := h.resolve_right (not_le.mpr (Nat.lt_succ_of_le hj.2))
    rw [map_mul,mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h' : M.interval r k
    · rw [hg i k (h'.1.trans_lt hri) (.inl hri),zero_mul]
    have hk : k ≠ j := fun e ↦ h' (e.symm ▸ hj)
    rw [hu k h' j,one_apply,if_neg hk,mul_zero]
  rw [hu.right (M.interval_flip r) g hj,hg i j hi h]


theorem clear_interval {r : ℕ} (b : I) (hb : M.interval r b) (hw : w b ≠ b)
    (h : M.confined (M.interval r) g) :
    ∃ u : G, u ∈ K ∧ M.confined (M.interval r) u ∧ M.lone (g*u) b := by
  have hblock : M.blocks (fun _ ↦ 0) g := by
    intro i j _ x hx
    change (0 : Weight (Fin n)) = x at hx
    rw [← hx,entries_zero,entries_zero]
  have hs (j) (hn : A g b j ≠ 0) : M.interval r j := by
    by_contra hj
    have he : b ≠ j := fun e ↦ hj (e ▸ hb)
    exact hn (by rw [h.col (M.interval_flip r) hj b,one_apply,if_neg he])
  obtain ⟨u,hu,hl⟩ := M.clear_isotropic g hblock b (M.interval_flip r) hb hw hs
  exact ⟨u,hu.mem,hu.supp,hl⟩

end Model
end Hyperbolic

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- LargePairedPivot
section



/-! # A simultaneous maximum on both sides of a paired pivot -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts UpperImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000
namespace Hyperbolic
variable {N c : ℕ}
attribute [local instance 4000] coordinateOrder
namespace Model
variable (M : Model K n)
local notation "w" => opposite M.σ
local notation "I" => Fin M.N
local notation "A" => M.ρ

/-- Already treated rows occur in pairs and have no off-diagonal entry. -/
structure active (P : I → Prop) (g : G) : Prop where
  flip : ∀ i, P (w i) ↔ P i
  outside : ∀ i, ¬P i → M.lone g i

def bounded (P : I → Prop) (g : G) : Prop := ∀ i, P i → ∀ j, ‖A g i j‖ ≤ 1

variable {M}
variable {P : Fin M.N → Prop} {g u : G} {i j : Fin M.N}

namespace active

theorem right (h : M.active P g) (hu : M.confined P u) : M.active P (g*u) :=
  ⟨h.flip,fun i hi ↦ (h.outside i hi).right hu hi⟩

theorem left (h : M.active P g) (hu : M.confined P u) : M.active P (u*g) :=
  ⟨h.flip,fun i hi ↦ (h.outside i hi).left hu hi⟩

theorem inv (h : M.active P g) : M.active P g⁻¹ :=
  ⟨h.flip,fun i hi ↦ (h.outside i hi).inv⟩

theorem row (h : M.active P g) (hi : P i) (j : I) (hn : A g i j ≠ 0) : P j := by
  by_contra hj
  have he : i ≠ w (w j) := by
    rw [opposite_twice M.σ j]
    exact fun e ↦ hj (e ▸ hi)
  have z := (h.outside (w j) (mt (h.flip j).mp hj)).column he
  rw [opposite_twice M.σ j] at z
  exact hn z

theorem col (h : M.active P g) (hj : P j) (i : I) (hn : A g i j ≠ 0) : P i := by
  by_contra hi
  exact hn (h.outside _ hi j (fun e ↦ hi (e ▸ hj)))

theorem maximum (h : M.active P g) (hz : ¬ M.bounded P g) :
    ∃ i j, P i ∧ 1 < ‖A g i j‖ ∧ ∀ k, P k → ∀ l, ‖A g k l‖ ≤ ‖A g i j‖ := by
  have _ := h.flip
  unfold bounded at hz
  push_neg at hz
  obtain ⟨i,hi,j,hij⟩ := hz
  let t := Finset.univ.filter (fun p : I × I ↦ P p.1)
  have hm (k l : I) (hk : P k) : (k,l) ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
  obtain ⟨⟨a,b⟩,hab,hmax⟩ := t.exists_max_image (fun p ↦ ‖A g p.1 p.2‖) ⟨_,hm i j hi⟩
  exact ⟨a,b,(Finset.mem_filter.mp hab).2,hij.trans_le (hmax _ (hm i j hi)),
    fun k hk l ↦ hmax _ (hm k l hk)⟩

theorem large_pivot (h : M.active P g) (hz : ¬ M.bounded P g) :
    ∃ b d, P b ∧ P d ∧ w b ≠ b ∧ w d ≠ d ∧ A g b d ≠ 0 ∧
      (∀ j, ‖A g b j‖ ≤ ‖A g b d‖) ∧ (∀ i, ‖A g i d‖ ≤ ‖A g b d‖) := by
  obtain ⟨i,j,hi,hij,hm⟩ := h.maximum hz
  obtain ⟨d,hd,he⟩ := M.row_maximum g i j (hm i hi) (.inr hij)
  have hn := (zero_lt_one.trans hij).trans_eq he.symm
  have hpd := h.row hi d (norm_pos_iff.mp hn)
  have hc (k) : ‖A g k d‖ ≤ ‖A g i d‖ := by
    by_cases hne : A g k d = 0
    · rw [hne,norm_zero]
      exact hn.le
    exact (hm k (h.col hpd k hne) d).trans_eq he.symm
  have hv (k) : ‖A g⁻¹ (w d) k‖ ≤ ‖A g⁻¹ (w d) (w i)‖ := by
    simp only [M.inv_entry,M.isometric,opposite_twice M.σ d,opposite_twice M.σ i]
    exact hc _
  have ht : w (w d) ≠ w d := (opposite_twice M.σ).injective.ne hd
  obtain ⟨a,ha,hae⟩ := M.row_maximum g⁻¹ (w d) (w i) hv (.inl ht)
  simp only [M.inv_entry,M.isometric,opposite_twice M.σ d,opposite_twice M.σ i] at hae
  have hne := norm_pos_iff.mp (hn.trans_eq hae.symm)
  have hpa := h.col hpd (w a) hne
  refine ⟨w a,d,hpa,hpd,(opposite_twice M.σ).injective.ne ha,hd,hne,?_,?_⟩
  · intro l
    exact (hm _ hpa l).trans_eq (hae.trans he).symm
  exact fun k ↦ (hc k).trans_eq hae.symm
end active

end Model
end Hyperbolic

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- AbsorbDiagonal
section


/-! # Absorbing the integral block after scaling the isolated pairs -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts UpperImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000
namespace Hyperbolic
variable {N c : ℕ}
attribute [local instance 4000] coordinateOrder
namespace Model
variable (M : Model K n)
local notation "w" => opposite M.σ
local notation "I" => Fin M.N
local notation "A" => M.ρ

theorem adj_diagonal (d : I → M.E) :
    adj M.σ M.star (diagonal d) = diagonal (fun i ↦ M.star (d (w i))) := by
  ext i j
  rw [adj,of_apply,diagonal_apply,diagonal_apply]
  by_cases he : i = j
  · subst j
    rw [if_pos rfl,if_pos rfl]
  rw [if_neg ((opposite_twice M.σ).injective.ne (Ne.symm he)),if_neg he,map_zero]

variable {g t : G} {P : Fin M.N → Prop}

theorem scale_bound (h : M.active P g) (hb : M.bounded P g) :
    ∃ x : Weight (Fin n), ∀ i j, ‖A g i j‖ ≤ M.q ^ entries x (M.σ i) := by
  let d (i) : M.E := if P i then 1 else A g i i
  have hp (i) : d i * M.star (d (w i)) = 1 := by
    by_cases hi : P i
    · simp only [d,if_pos hi,if_pos ((h.flip i).mpr hi),map_one,mul_one]
    have he := (h.outside i hi).mul g⁻¹ i
    rw [mul_inv_cancel,map_one,one_apply_eq,M.inv_entry] at he
    simp only [d,if_neg hi,if_neg (mt (h.flip i).mp hi)]
    exact he.symm
  have hu : diagonal d * adj M.σ M.star (diagonal d) = 1 := by
    rw [M.adj_diagonal,diagonal_mul_diagonal]
    ext i j
    simp only [diagonal_apply,hp,one_apply]
  obtain ⟨z,hz⟩ := (M.full _).mpr (Matrix.mul_eq_one_comm.mp hu)
  have he : z ∈ borel A := by
    change (A z).BlockTriangular id
    rw [hz]
    exact blockTriangular_diagonal _
  obtain ⟨x,hx⟩ := M.values ⟨z,he⟩
  refine ⟨x,?_⟩
  intro i j
  have hxi : ‖A z i i‖ = M.q ^ entries x (M.σ i) := hx i
  rw [← hxi,hz,diagonal_apply_eq]
  by_cases hi : P i
  · simp only [d,if_pos hi,norm_one]
    exact hb i hi j
  by_cases hji : j = i
  · simp only [d,if_neg hi,hji,le_refl]
  rw [h.outside i hi _ hji,norm_zero]
  exact norm_nonneg _

theorem diagonal_blocks (s : Weight (Fin n) → Weight (Fin n))
    (d : I → M.E) (ht : A t = diagonal d) : M.blocks s t := by
  intro i j h x _
  have e : i = j := by
    by_contra hn
    exact h (by rw [ht,diagonal_apply,if_neg hn])
  rw [e]

theorem absorb (h : M.active P g) (hb : M.bounded P g) (hg : M.blocks s g) :
    ∃ (x : Weight (Fin n)) (k : G), k ∈ K ∧ M.blocks s k ∧
    A g = diagonal (fun i ↦ M.π ^ (-entries x (M.σ i))) * A k := by
  obtain ⟨x,hx⟩ := M.scale_bound h hb
  obtain ⟨a,ha⟩ := M.torus x
  have hk : a⁻¹*g ∈ K := by
    apply (M.compact_iff _).mpr
    intro i j
    rw [map_mul,M.inverse,ha,M.adj_diagonal,diagonal_mul,norm_mul,M.isometric,norm_zpow,
      M.norm,_root_.zpow_neg,_root_.inv_zpow,inv_inv,opposite_entries,_root_.zpow_neg]
    exact (inv_mul_le_iff₀ (zpow_pos (zero_lt_one.trans M.large) _)).mpr
      (by simpa only [mul_one] using hx i j)
  refine ⟨x,a⁻¹*g,hk,M.blocks_mul (M.blocks_inv (M.diagonal_blocks s _ ha)) hg,?_⟩
  rw [← ha,← map_mul,mul_inv_cancel_left]

end Model
end Hyperbolic

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- IsolateHyperbolicPair
section




/-! # Two-sided elimination of all nonintegral hyperbolic pairs -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts UpperImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000
namespace Hyperbolic
variable {N c : ℕ}
attribute [local instance 4000] coordinateOrder
namespace Model
variable (M : Model K n)
local notation "w" => opposite M.σ
local notation "I" => Fin M.N
local notation "A" => M.ρ

namespace active

variable {M}
variable {P : Fin M.N → Prop} {g : G} {b : Fin M.N}

theorem clear_both (h : M.active P g) (hg : M.blocks s g) (hb : P b) (hw : w b ≠ b)
    (hr : ∀ j, ‖A g b j‖ ≤ ‖A g b b‖) (hc : ∀ i, ‖A g i b‖ ≤ ‖A g b b‖) :
    ∃ u v : G, M.motion s P u ∧ M.motion s P v ∧
      M.lone (u*(g*v)) b ∧ M.lone (u*(g*v)) (w b) := by
  obtain ⟨v,hv,hl,he⟩ := M.clear_row g hg b h.flip hb hw (h.row hb) hr
  have hz := (h.right hv.supp).inv
  have hh := M.blocks_inv (M.blocks_mul hg hv.block)
  have hm (j) : ‖A (g*v)⁻¹ (w b) j‖ ≤ ‖A (g*v)⁻¹ (w b) (w b)‖ := by
    simp only [M.inv_entry,M.isometric,opposite_twice M.σ b,he]
    exact hc _
  have ha := (h.flip b).mpr hb
  obtain ⟨t,ht,htl,hte⟩ := M.clear_row (g*v)⁻¹ hh (w b) h.flip ha
    ((opposite_twice M.σ).injective.ne hw) (hz.row ha) hm
  have he' : M.lone ((g*v)⁻¹*t) b := by
    apply lone.of_column
    intro k hk
    rw [hte k]
    exact hl.inv.column hk
  refine ⟨t⁻¹,v,ht.inv,hv,?_,?_⟩
  · simpa only [_root_.mul_inv_rev,inv_inv] using he'.inv
  simpa only [_root_.mul_inv_rev,inv_inv] using htl.inv

theorem isolate (h : M.active P g) (hg : M.blocks s g) (hz : ¬ M.bounded P g) :
    ∃ (b : I) (u v : G), P b ∧ M.motion s P u ∧ M.motion s P v ∧
      M.lone (u*(g*v)) b ∧ M.lone (u*(g*v)) (w b) := by
  obtain ⟨b,d,hb,hd,hw,hw',hne,hr,hc⟩ := h.large_pivot hz
  obtain ⟨p,f,hp,he,hf⟩ := M.change_columns b d hw hw' h.flip hb hd (hg b d hne)
  have hr' (j) : ‖A (g*p) b j‖ ≤ ‖A (g*p) b b‖ := by
    rw [hf,hf,he]
    exact hr _
  have hc' (i) : ‖A (g*p) i b‖ ≤ ‖A (g*p) b b‖ := by
    rw [hf,hf,he]
    exact hc _
  obtain ⟨u,v,hu,hv,hl,hk⟩ := (h.right hp.supp).clear_both
    (M.blocks_mul hg hp.block) hb hw hr' hc'
  rw [mul_assoc g p v] at hl hk
  exact ⟨b,u,p*v,hb,hu,hp.mul hv,hl,hk⟩
end active

/-- Reduce the active set whenever a nonintegral entry remains on it. -/
theorem reduce_blocks (t : Finset I) (g : G) (hg : M.blocks s g)
    (h : M.active (· ∈ t) g) :
    ∃ (P : I → Prop) (u v : G), u ∈ K ∧ v ∈ K ∧ M.blocks s u ∧ M.blocks s v ∧
      M.active P (u*(g*v)) ∧ M.bounded P (u*(g*v)) := by
  induction t using Finset.strongInductionOn generalizing g with
  | _ t ih =>
    by_cases hz : M.bounded (· ∈ t) g
    · refine ⟨(· ∈ t),1,1,K.one_mem,K.one_mem,M.blocks_one _,M.blocks_one _,?_⟩
      rw [mul_one,one_mul]
      exact ⟨h,hz⟩
    obtain ⟨b,u,v,hb,hu,hv,hl,hk⟩ := h.isolate hg hz
    let t' := t.filter fun i ↦ i ≠ b ∧ i ≠ w b
    have he (i) : i ∈ t' ↔ i ∈ t ∧ i ≠ b ∧ i ≠ w b := Finset.mem_filter
    have hss : t' ⊂ t := by
      refine ⟨Finset.filter_subset _ _,?_⟩
      intro hs
      exact ((he b).mp (hs hb)).2.1 rfl
    have ho := (h.right hv.supp).left hu.supp
    have ht' : M.active (· ∈ t') (u*(g*v)) := by
      constructor
      · intro i
        have hflip : w i = b ↔ i = w b := by
          rw [← (opposite_twice M.σ).injective.eq_iff,opposite_twice M.σ i]
        simp only [he,h.flip,Ne,hflip,(opposite_twice M.σ).injective.eq_iff]
        tauto
      intro i hi
      by_cases him : i ∈ t
      · by_cases e : i = b
        · exact e.symm ▸ hl
        by_cases e' : i = w b
        · exact e'.symm ▸ hk
        exact False.elim (hi ((he i).mpr ⟨him,e,e'⟩))
      exact ho.outside i him
    obtain ⟨P,x,y,hx,hy,hxs,hys,ha,hm⟩ := ih t' hss (u*(g*v))
      (M.blocks_mul hu.block (M.blocks_mul hg hv.block)) ht'
    refine ⟨P,x*u,v*y,K.mul_mem hx hu.mem,K.mul_mem hv.mem hy,
      M.blocks_mul hxs hu.block,M.blocks_mul hv.block hys,?_⟩
    simp only [mul_assoc] at ha hm ⊢
    exact ⟨ha,hm⟩

end Model
end Hyperbolic

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- VertexChains
section


/-! # Alternating chains of ordered vertices and their augmentation -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {V : Type u} {W : Type v} {T : Type w}

abbrev Corners (V : Type u) (n : ℕ) := Fin (n+1) → V
abbrev Poly (V : Type u) (n : ℕ) := FreeAbelianGroup (Corners V n)

def send (n : ℕ) (f : V → W) : Poly V n →+ Poly W n :=
  FreeAbelianGroup.map (fun a ↦ f ∘ a)

theorem send_of (f : V → W) (a : Corners V n) :
    send n f (of a) = of (f ∘ a) := rfl

def bd (n : ℕ) : Poly V (n+1) →+ Poly V n :=
  FreeAbelianGroup.lift fun a ↦ ∑ i : Fin (n+2), sign i.val • of (a ∘ skipIndex i)

theorem bd_of (a : Corners V (n+1)) :
    bd n (of a) = ∑ i : Fin (n+2), sign i.val • of (a ∘ skipIndex i) :=
  FreeAbelianGroup.lift.of _ _

theorem bd_send (f : V → W) (c : Poly V (n+1)) :
    bd n (send (n+1) f c) = send n f (bd n c) := by
  have h : (bd n).comp (send (n+1) f) = (send n f).comp (bd n) := by
    apply FreeAbelianGroup.lift.ext
    intro a
    simp only [AddMonoidHom.comp_apply,send_of,bd_of,map_sum,map_zsmul]
    rfl
  exact DFunLike.congr_fun h c

theorem skip_pair (i j : Fin (n+2)) (h : i ≤ j) :
    skipIndex i.castSucc ∘ skipIndex j = skipIndex j.succ ∘ skipIndex i := by
  funext k
  apply Fin.ext
  simp only [Function.comp_apply,skipIndex,Fin.coe_castSucc,Fin.val_succ]
  split_ifs <;> omega

theorem bd_sq (c : Poly V (n+2)) : bd n (bd (n+1) c) = 0 := by
  have h : (bd (V:=V) n).comp (bd (n+1)) = 0 := by
    apply FreeAbelianGroup.lift.ext
    intro a
    simp only [AddMonoidHom.comp_apply,bd_of,map_sum,map_zsmul,Finset.smul_sum,
      AddMonoidHom.zero_apply]
    rw [sum_comm]
    apply cancel_pairs
    intro i j hij
    change sign i.val • sign j.val • of ((a ∘ skipIndex i.castSucc) ∘ skipIndex j) =
      -(sign (j.val+1) • sign i.val • of ((a ∘ skipIndex j.succ) ∘ skipIndex i))
    rw [Function.comp_assoc,Function.comp_assoc,skip_pair i j hij,sign_succ,neg_smul,
      neg_neg,smul_comm]
  exact DFunLike.congr_fun h c

def aug : Poly V 0 →+ ℤ := FreeAbelianGroup.lift fun _ ↦ 1

theorem aug_bd (c : Poly V 1) : aug (bd 0 c) = 0 := by
  have h : aug.comp (bd (V:=V) 0) = 0 := by
    apply FreeAbelianGroup.lift.ext
    intro a
    simp [bd_of,Fin.sum_univ_succ,sign,aug]
  exact DFunLike.congr_fun h c

end Cell
end BUFM.Singular

end
end


-- VertexCone
section


/-! # The cone on an ordered chain, including its bottom face -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {V : Type u} {W : Type v} {T : Type w}

def join (v : V) (a : Corners V n) : Corners V (n+1) := Fin.cons v a

theorem join_zero (v : V) (a : Corners V n) : join v a 0 = v := by simp [join]

theorem join_next (v : V) (a : Corners V n) (j : Fin (n+1)) :
    join v a j.succ = a j := by simp [join]

theorem join_front (v : V) (a : Corners V n) : join v a ∘ skipIndex 0 = a := by
  funext j
  have e : skipIndex (0 : Fin (n+2)) j = j.succ := by
    apply Fin.ext
    simp [skipIndex]
  rw [Function.comp_apply,e,join_next]

theorem join_other (v : V) (a : Corners V (n+1)) (j : Fin (n+2)) :
    join v a ∘ skipIndex j.succ = join v (a ∘ skipIndex j) := by
  funext i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · have h : skipIndex j.succ 0 = 0 := by apply Fin.ext; simp [skipIndex]
    rw [Function.comp_apply,h,join_zero,join_zero]
  have h : skipIndex j.succ k.succ = (skipIndex j k).succ := by
    apply Fin.ext
    simp only [skipIndex,Fin.val_succ]
    split_ifs <;> omega
  rw [Function.comp_apply,h,join_next,join_next,Function.comp_apply]

def cone (n : ℕ) (v : V) : Poly V n →+ Poly V (n+1) := FreeAbelianGroup.map (join v)

theorem cone_of (v : V) (a : Corners V n) : cone n v (of a) = of (join v a) := rfl

theorem send_cone (f : V → W) (v : V) (c : Poly V n) :
    send (n+1) f (cone n v c) = cone n (f v) (send n f c) := by
  have h : (send (n+1) f).comp (cone n v) = (cone n (f v)).comp (send n f) := by
    apply FreeAbelianGroup.lift.ext
    intro a
    simp only [AddMonoidHom.comp_apply,cone_of,send_of]
    apply congrArg of
    funext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · rw [Function.comp_apply,join_zero,join_zero]
    rw [Function.comp_apply,join_next,join_next,Function.comp_apply]
  exact DFunLike.congr_fun h c

theorem bd_cone (v : V) (c : Poly V (n+1)) :
    bd (n+1) (cone (n+1) v c) = c - cone n v (bd n c) := by
  have h : (bd (n+1)).comp (cone (n+1) v) =
      AddMonoidHom.id _ - (cone n v).comp (bd n) := by
    apply FreeAbelianGroup.lift.ext
    intro a
    simp only [AddMonoidHom.comp_apply,cone_of,bd_of,AddMonoidHom.sub_apply,
      AddMonoidHom.id_apply,map_sum,map_zsmul]
    rw [Fin.sum_univ_succ,join_front]
    simp only [Fin.val_zero,show sign 0 = 1 from pow_zero _,one_smul,Fin.val_succ,
      sign_succ,neg_smul,join_other,sum_neg_distrib,sub_eq_add_neg]
  exact DFunLike.congr_fun h c

theorem bd_cone_zero (v : V) (c : Poly V 0) :
    bd 0 (cone 0 v c) = c - aug c • of (fun _ : Fin 1 ↦ v) := by
  induction c using FreeAbelianGroup.induction_on with
  | C0 => simp
  | C1 a =>
    rw [cone_of,bd_of,Fin.sum_univ_succ,join_front,Finset.univ_unique,Finset.sum_singleton]
    have e : join v a ∘ skipIndex (Fin.succ (default : Fin 1)) = fun _ : Fin 1 ↦ v := by
      funext j
      have h : skipIndex (Fin.succ (default : Fin 1)) j = 0 := by
        apply Fin.ext
        simp only [skipIndex,Fin.val_succ,Fin.val_zero]
        split <;> omega
      rw [Function.comp_apply,h,join_zero]
    rw [e]
    simp [aug,sign,sub_eq_add_neg]
  | Cn a ih => rw [map_neg,map_neg,ih,map_neg,neg_smul]; abel
  | Cp a b ha hb => rw [map_add,map_add,ha,hb,map_add,add_smul]; abel

end Cell
end BUFM.Singular

end
end
