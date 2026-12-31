import CoreBatch16142
import CoreBatch00610
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity


-- RedFRadial
section


/-! # Radial projection from the barycentre of a simplex -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Disk
open Cell.Horn Rel Pair.Coordinate Slice QuotientCell
variable {n k : ℕ}

abbrev punct (n : ℕ) := ({centre n} : Set (Simplex n))ᶜ
def least (x : Simplex n) : ℝ := univ.inf' univ_nonempty x.val

theorem least_le (x : Simplex n) (i : Fin (n+1)) : least x ≤ x.val i :=
  Finset.inf'_le x.val (mem_univ _)

theorem least_cont (n : ℕ) : Continuous (fun x : Simplex n ↦ least x) :=
  Continuous.finset_inf'_apply (f:=fun (i : Fin (n+1)) (x : Simplex n) ↦ x.val i) univ_nonempty
    (fun _ _ ↦ (continuous_apply _).comp continuous_subtype_val)

theorem least_attain (x : Simplex n) : ∃ i, x.val i = least x := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' univ_nonempty x.val
  exact ⟨i,hi.symm⟩

theorem least_lt (x : punct n) (i : Fin (n+1)) : least x.val < (centre n).val i := by
  by_contra! h
  have t (j : Fin (n+1)) : (centre n).val j ≤ x.val.val j := h.trans (least_le _ _)
  apply x.prop
  change x.val = centre n
  apply Subtype.ext
  funext j
  apply (t j).antisymm' 
  by_contra! hj
  have e := sum_lt_sum (s:=univ) (fun k _ ↦ t k) ⟨j,mem_univ j,hj⟩
  rw [(centre n).prop.2,x.val.prop.2] at e
  exact (lt_irrefl _ e)

def mass (x : punct n) : ℝ := ∑ i, (x.val.val i - least x.val)

theorem mass_pos (x : punct n) : 0 < mass x := by
  rw [mass,Finset.sum_sub_distrib,x.val.prop.2]
  apply sub_pos.mpr
  exact (sum_lt_sum_of_nonempty univ_nonempty (fun i _ ↦ least_lt x i)).trans_eq (centre n).prop.2

def target (x : punct n) : Simplex n :=
  ⟨fun i ↦ (x.val.val i - least x.val) / mass x,
    fun i ↦ div_nonneg (sub_nonneg.mpr (least_le _ _)) (mass_pos _).le,by
      rw [←Finset.sum_div]
      exact div_self (mass_pos _).ne'⟩

theorem target_cont (n : ℕ) : Continuous (fun x : punct n ↦ target x) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  have t (i : Fin (n+1)) : Continuous (fun x : punct n ↦ x.val.val i - least x.val) :=
    (((continuous_apply i).comp continuous_subtype_val).sub (least_cont n)).comp continuous_subtype_val
  exact fun i ↦ (t i).div (continuous_finset_sum _ fun j _ ↦ t j)
    fun x ↦ (mass_pos x).ne'

end Disk

end BUFM.Singular.Central.Join
end


end


-- RedFRim
section


/-! # Internal deformation to the boundary of the simplex -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Disk
open Cell.Horn Rel Pair.Coordinate Slice QuotientCell
variable {n k : ℕ}

theorem projects (x : punct n) (i : Fin (n+1)) (h : x.val.val i = least x.val) :
    (target x).val i = 0 := by simp [target,h]

theorem retract_mem (x : punct n) (t : unitInterval) : blend t x.val (target x) ∈ punct n := by
  obtain ⟨i,hi⟩ := least_attain x.val
  intro he
  have g := congrArg (fun y : Simplex n ↦ y.val i) (show blend t x.val (target x) = centre n from he)
  change (1-t.val)*x.val.val i + t.val*(target x).val i = _ at g
  rw [projects x i hi,mul_zero,add_zero] at g
  have e := mul_nonneg t.prop.1 (x.val.prop.1 i)
  linarith [least_lt x i]

def across (t : unitInterval) (x : punct n) : punct n :=
  ⟨_,retract_mem x t⟩

theorem across_cont (n : ℕ) : Continuous (fun p : unitInterval × punct n ↦ across p.1 p.2) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).add
      ((continuous_subtype_val.comp continuous_fst).mul ((continuous_apply i).comp
        (continuous_subtype_val.comp ((target_cont n).comp continuous_snd))))

theorem target_rim (x : punct (n+1)) : target x ∈ rim n := by
  obtain ⟨i,e⟩ := least_attain x.val
  exact (rim_iff _).mpr ⟨i,projects _ _ e⟩

theorem fixed (x : punct (n+1)) (hx : x.val ∈ rim n) : target x = x.val := by
  obtain ⟨i,hi⟩ := (rim_iff _).mp hx
  have hp : least x.val = 0 := le_antisymm ((least_le _ i).trans_eq hi)
    (Finset.le_inf' _ _ fun j _ ↦ x.val.prop.1 j)
  have hm : mass x = 1 := by simp [mass,hp,x.val.prop.2]
  exact Subtype.ext (funext fun i ↦ by simp [target,hp,hm])

def deform (n : ℕ) : PullsTo (part (punct (n+1)) (rim n)) :=
  PullsTo.fromPath across (across_cont _) (fun _ ↦ Subtype.ext (blend_zero _ _))
    (fun x ↦ by
      change blend 1 x.val (target x) ∈ rim n
      rw [blend_one]
      exact target_rim x)
    (fun t x hx ↦ by
      apply Subtype.ext
      change blend t x.val (target x) = x.val
      rw [fixed x hx]
      exact Subtype.ext (funext fun i ↦ by simp only [blend]; ring))

theorem away (n : ℕ) : rim n ⊆ punct (n+1) := by
  intro x hx he
  obtain ⟨i,hi⟩ := (rim_iff _).mp hx
  rw [show x = centre _ from he] at hi
  exact (show 0 < (centre (n+1)).val i by unfold centre; dsimp; positivity).ne' hi

theorem bij (n k : ℕ) : Function.Bijective (res (away n) k) :=
  equip _ ((deform n).compare_subspace (away n) k)

end Disk

end BUFM.Singular.Central.Join
end


end


-- RedFConcentrated
section


/-! # Transport of the local integral homology groups through open charts -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} {Y : Type v} {T : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    {A B D : Set X} {U V : Set Y} {E : Set T} {n : ℕ}

namespace Rel

structure Concentrated (A : Set X) (n : ℕ) : Prop where
  top : Nonempty (Relative A n ≃+ ℤ)
  off : ∀ k, k ≠ n → ∀ x : Relative A k, x = 0

abbrev At (a : X) (n : ℕ) := Concentrated {a}ᶜ n

theorem Concentrated.transport (h : Concentrated A n)
    (e : ∀ k, Relative A k ≃+ Relative U k) : Concentrated U n := by
  refine ⟨⟨(e n).symm.trans h.top.some⟩,?_⟩
  intro k hk y
  obtain ⟨x,rfl⟩ := (e k).surjective y
  rw [h.off k hk x,map_zero]

def asMap (e : X ≃ₜ Y) : C(X,Y) := ⟨e,e.continuous⟩

theorem acts_id (A : Set X) : Set.MapsTo (ContinuousMap.id X) A A := fun _ h ↦ h

theorem homeo_bij {e : X ≃ₜ Y} (f : Set.MapsTo (asMap e) A U)
    (g : Set.MapsTo (asMap e.symm) U A) (n : ℕ) :
    Function.Bijective (Rel.map f n) := by
  have l (x : Relative A n) : Rel.map g n (Rel.map f n x) = x := by
    rw [Rel.map_comp f g (acts_id A) (ContinuousMap.ext fun x ↦ (e.symm_apply_apply x).symm),
      Rel.map_id]
  have r (x : Relative U n) : Rel.map f n (Rel.map g n x) = x := by
    rw [Rel.map_comp g f (acts_id U) (ContinuousMap.ext fun x ↦ (e.apply_symm_apply x).symm),
      Rel.map_id]
  exact ⟨Function.LeftInverse.injective l,fun y ↦ ⟨_,r y⟩⟩

theorem local_bij (hA : IsOpen A) (hB : IsOpen B) (h : ∀ x, x ∈ A ∨ x ∈ B) (n : ℕ) :
    Function.Bijective (inside A B n) := by
  let W : Window A (inclusion B) :=
    ⟨B,Homeomorph.refl _,fun _ ↦ rfl,hA,fun x ↦ by rw [hB.interior_eq]; exact h x⟩
  exact equip (W.excise n).respects (W.excise n)

def local_iso [T1Space X] (hB : IsOpen B) (x : B) (n : ℕ) :
    Relative ({x}ᶜ : Set B) n ≃+ Relative ({x.val}ᶜ : Set X) n := by
  have e : ({x}ᶜ : Set B) = part B ({x.val}ᶜ : Set X) := by
    ext y
    exact not_congr Subtype.ext_iff
  rw [e]
  exact AddEquiv.ofBijective _ (local_bij isOpen_compl_singleton hB
    (fun y ↦ or_iff_not_imp_left.mpr fun h ↦ (show y = x.val from not_not.mp h).symm ▸ (x.prop)) n)

def point_iso {x : X} {y : Y} (e : X ≃ₜ Y) (he : e x = y) (n : ℕ) :
    Relative ({x}ᶜ : Set X) n ≃+ Relative ({y}ᶜ : Set Y) n := by
  subst y
  have f : Set.MapsTo (asMap e) ({x}ᶜ : Set X) {e x}ᶜ :=
    fun _ h E ↦ h (e.injective E)
  have g : Set.MapsTo (asMap e.symm) ({e x}ᶜ : Set Y) {x}ᶜ :=
    fun _ h E ↦ h ((e.symm_apply_eq.mp E).symm.symm)
  exact AddEquiv.ofBijective _ (homeo_bij f g n)

theorem At.chart [T1Space X] [T1Space Y] {x : B} {y : U}
    (h : At x.val n) (hB : IsOpen B) (hU : IsOpen U) (e : B ≃ₜ U) (he : e x = y) :
    At y.val n :=
  h.transport fun k ↦ ((local_iso hB x k).symm.trans (point_iso e he k)).trans (local_iso hU y k)

end Rel

end BUFM.Singular.Central.Join
end


end


-- RedFEuclidean
section


/-! # A Euclidean coordinate chart at the barycentre -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Disk
open Cell.Horn Rel Pair.Coordinate Slice QuotientCell
variable {n k : ℕ}

def pos (n : ℕ) : Set (Simplex n) := {x | ∀ i, 0 < x.val i}
def range (n : ℕ) : Set (Fin (n+1) → ℝ) := {x | (∀ i, 0 < x i) ∧ (∑ i, x i) < 1}

theorem pos_open (n : ℕ) : IsOpen (pos n) := by
  rw [show pos n = ⋂ i, {x : Simplex n | 0 < x.val i} by ext; simp [pos]]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
    ((continuous_apply i).comp continuous_subtype_val)

theorem range_open (n : ℕ) : IsOpen (range n) := by
  rw [show range n = (⋂ i, {x : Fin (n+1) → ℝ | 0 < x i}) ∩ {x | (∑ i, x i) < 1}
    by ext; simp [range]]
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_finset_sum _ fun i _ ↦ continuous_apply i) continuous_const)

def tail (x : pos (n+1)) : range n :=
  ⟨fun i ↦ x.val.val i.succ,fun _ ↦ x.prop _,by
    have e := x.val.prop.2
    rw [Fin.sum_univ_succ] at e
    exact (lt_add_of_pos_left _ (x.prop 0)).trans_eq e⟩

def whole (x : range n) : Simplex (n+1) :=
  ⟨Fin.cons (1 - ∑ i, x.val i) x.val,
    (by
      intro i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact (sub_pos.mpr x.prop.2).le
      | succ i => rw [Fin.cons_succ]; exact (x.prop.1 i).le),
    (by simp [Fin.sum_univ_succ])⟩

def back (x : range n) : pos (n+1) := ⟨whole x,by
  intro i
  cases i using Fin.cases with
  | zero => exact sub_pos.mpr x.prop.2
  | succ i => exact x.prop.1 _⟩

def chart (n : ℕ) : pos (n+1) ≃ₜ range n where
  toFun := tail
  invFun := back
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero =>
      have e := x.val.prop.2
      rw [Fin.sum_univ_succ] at e
      exact sub_eq_of_eq_add e.symm
    | succ i => rfl
  right_inv x := rfl
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i ↦
    (continuous_apply i.succ).comp (continuous_subtype_val.comp continuous_subtype_val)) _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero =>
      exact continuous_const.sub (continuous_finset_sum _ fun j _ ↦
        (continuous_apply j).comp continuous_subtype_val)
    | succ i => exact (continuous_apply i).comp continuous_subtype_val

theorem central (n : ℕ) : At (centre (n+1)) n := by
  refine Concentrated.transport (A:=rim n) ?_ (fun k ↦ AddEquiv.ofBijective _ (bij n k))
  refine ⟨top n,fun k hk x ↦ ?_⟩
  rcases lt_or_gt_of_ne hk with h|h
  · exact vanishing (lower_simplex h) x
  exact upper h x

theorem some_point (n : ℕ) : ∃ x : Fin (n+1) → ℝ, At x n := by
  let x : pos (n+1) := ⟨centre _,by intro i; simp only [centre]; positivity⟩
  exact ⟨(chart n x).val,At.chart (x:=x) (central n) (pos_open _) (range_open _) (chart n) rfl⟩

end Disk

end BUFM.Singular.Central.Join
end


end


-- RedFConvex
section


/-! # Relative homology supported on a compact convex set -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Local
open Rel
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    {x : E} {r : ℝ} {d : ℕ}

theorem point [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = d+1) (x : E) :
    At x d := by
  obtain ⟨y,hy⟩ := Disk.some_point d
  let e : (Fin (d+1) → ℝ) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_pi,Fintype.card_fin,hd])
  let f := e.toHomeomorph.trans (Homeomorph.addRight (x-e y))
  have e' : f y = x := by
    change e y + (x-e y) = x
    abel
  exact hy.transport fun n ↦ point_iso f e' n

abbrev away (x : E) : Set E := {x}ᶜ

def scale (r : ℝ) (t : unitInterval) (y : away x) := 1 + t.val * r / ‖y.val-x‖

theorem nz (y : away x) : 0 < ‖y.val-x‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr y.prop)

theorem scale_ge (hr : 0 < r) (t : unitInterval) (y : away x) : 1 ≤ scale r t y :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg t.prop.1 hr.le) (nz y).le)

def expand (hr : 0 < r) (t : unitInterval) (y : away x) : away x :=
  ⟨scale r t y • (y.val-x) + x,by
    intro h
    have e : scale r t y • (y.val-x) = 0 := add_eq_right.mp h
    exact smul_ne_zero (zero_lt_one.trans_le (scale_ge hr t y)).ne'
      (sub_ne_zero.mpr y.prop) e⟩

theorem continuous (x : E) (hr : 0 < r) :
    Continuous (fun p : unitInterval × away x ↦ expand hr p.1 p.2) := by
  apply Continuous.subtype_mk
  have t : Continuous (fun p : unitInterval × away x ↦ p.2.val - x) :=
    (continuous_subtype_val.comp continuous_snd).sub continuous_const
  have s : Continuous (fun p : unitInterval × away x ↦ scale r p.1 p.2) :=
    continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul continuous_const).div
      t.norm (fun p ↦ (nz p.2).ne'))
  exact (s.smul t).add continuous_const

theorem ends (hr : 0 < r) (hK : K ⊆ Metric.ball x r) (y : away x) :
    (expand hr 1 y).val ∉ K := by
  intro e
  have h := Metric.mem_ball.mp (hK e)
  change dist (scale r 1 y • (y.val-x) + x) x < r at h
  rw [dist_eq_norm,add_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg (zero_le_one.trans (scale_ge hr 1 y)),scale,
    add_mul,one_mul,show (1:unitInterval).val = 1 from rfl,one_mul,
    div_mul_cancel₀ _ (nz y).ne'] at h
  linarith [nz y]

theorem stays (hr : 0 < r) (hK : Convex ℝ K) (hx : x ∈ K)
    (t : unitInterval) (y : away x) (hy : y.val ∉ K) : (expand hr t y).val ∉ K := by
  intro e
  have hp := zero_lt_one.trans_le (scale_ge hr t y)
  have h := hK.lineMap_mem hx e (t:=(scale r t y)⁻¹)
    ⟨(inv_pos.mpr hp).le,inv_le_one_of_one_le₀ (scale_ge hr t y)⟩
  rw [AffineMap.lineMap_apply_module'] at h
  change (scale r t y)⁻¹ • ((scale r t y • (y.val-x) + x)-x) + x ∈ K at h
  rw [add_sub_cancel_right,inv_smul_smul₀ hp.ne',sub_add_cancel] at h
  exact hy h

end Local

end BUFM.Singular.Central.Join
end


end


-- RedFRegular
section


/-! # Transport of restriction isomorphisms by excision -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Rel
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {A B U : Set X} {D E : Set Y} {n : ℕ}

structure Regular (A B : Set X) : Prop where
  incl : A ⊆ B
  bij : ∀ k, Function.Bijective (res incl k)

theorem bij_square {P Q P' Q' : Type*} {i : P → Q} {j : P' → Q'}
    {f : P → P'} {g : Q → Q'} (hf : Function.Bijective f)
    (hg : Function.Bijective g) (e : ∀ x, g (i x) = j (f x)) :
    Function.Bijective i ↔ Function.Bijective j := by
  constructor
  · intro h
    constructor
    · intro a b hab
      obtain ⟨x,rfl⟩ := hf.2 a
      obtain ⟨y,rfl⟩ := hf.2 b
      rw [←e,←e] at hab
      exact congrArg f (h.1 (hg.1 hab))
    intro b
    obtain ⟨y,rfl⟩ := hg.2 b
    obtain ⟨x,rfl⟩ := h.2 y
    exact ⟨_,(e x).symm⟩
  intro h
  constructor
  · intro x y hxy
    exact hf.1 (h.1 (by rw [←e,←e,hxy]))
  intro y
  obtain ⟨a,ha⟩ := h.2 (g y)
  obtain ⟨x,rfl⟩ := hf.2 a
  exact ⟨x,hg.1 ((e _).trans ha)⟩

theorem regular_iff {f : C(X,Y)} (h : A ⊆ B) (k : D ⊆ E)
    (a : Set.MapsTo f A D) (b : Set.MapsTo f B E)
    (hf : ∀ n, Function.Bijective (Rel.map a n))
    (hg : ∀ n, Function.Bijective (Rel.map b n)) : Regular A B ↔ Regular D E := by
  have e (n : ℕ) := bij_square (hf n) (hg n) (commute h k a b)
  exact ⟨fun t ↦ ⟨k,fun n ↦ (e n).mp (t.bij n)⟩,
    fun t ↦ ⟨h,fun n ↦ (e n).mpr (t.bij n)⟩⟩

theorem regular_open (h : A ⊆ B) (hA : IsOpen A) (hB : IsOpen B) (hU : IsOpen U)
    (hu : ∀ x, x ∈ A ∨ x ∈ U) :
    Regular (part U A) (part U B) ↔ Regular A B :=
  regular_iff (f:=inclusion U) (change h U) h (fun _ hx ↦ hx) (fun _ hx ↦ hx)
    (local_bij hA hU hu) (local_bij hB hU fun x ↦ (hu x).imp (fun t ↦ h t) id)

theorem regular_homeo (e : X ≃ₜ Y) (h : A ⊆ B) (k : D ⊆ E)
    (a : ∀ x, x ∈ A ↔ e x ∈ D) (b : ∀ x, x ∈ B ↔ e x ∈ E) :
    Regular A B ↔ Regular D E := by
  have q : Set.MapsTo (asMap e.symm) D A :=
    fun y hy ↦ (a (e.symm y)).mpr (by rw [e.apply_symm_apply]; exact hy)
  have r : Set.MapsTo (asMap e.symm) E B :=
    fun y hy ↦ (b (e.symm y)).mpr (by rw [e.apply_symm_apply]; exact hy)
  exact regular_iff (f:=asMap e) h k (fun x ↦ (a x).mp) (fun x ↦ (b x).mp)
    (homeo_bij _ q) (homeo_bij _ r)

end Rel

end BUFM.Singular.Central.Join
end


end


-- RedFLocal
section


/-! # Computing support groups in a convex coordinate chart -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Local
open Rel
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    {x : E} {r : ℝ} {d : ℕ}

theorem misses (hx : x ∈ K) : Kᶜ ⊆ away x := by
  intro y hy e
  exact hy ((show y = x from e).symm ▸ hx)

theorem regular (hx : x ∈ K) (hc : IsCompact K) (hv : Convex ℝ K) :
    Regular Kᶜ (away x) := by
  obtain ⟨r,hr,hR⟩ := hc.isBounded.subset_ball_lt 0 x
  let P : PullsTo (part (away x) Kᶜ) :=
    { last := ⟨expand hr 1,(continuous x hr).comp (f:=fun y : away x ↦ (1,y))
        (continuous_const.prodMk continuous_id)⟩
      path := {
        toFun := fun p ↦ expand hr p.1 p.2
        continuous_toFun := continuous x hr
        map_zero_left := fun y ↦ Subtype.ext (by simp [expand,scale])
        map_one_left := fun _ ↦ rfl }
      ends := ends hr hR
      stays := stays hr hv hx }
  exact ⟨misses hx,fun n ↦ equip _ (P.compare_subspace (misses hx) n)⟩

variable {Y : Type v} [TopologicalSpace Y] [T1Space Y] {A B : Set Y} {U : Set E}

theorem via (hA : IsOpen A) (hB : IsOpen B) (hU : IsOpen U) (e : U ≃ₜ B)
    (hx : x ∈ K) (hc : IsCompact K) (hv : Convex ℝ K)
    (hKU : K ⊆ U) (hAB : ∀ y, y ∈ A ∨ y ∈ B)
    (a : ∀ z : U, z.val ∉ K ↔ (e z).val ∈ A) :
    Regular A ({(e ⟨x,hKU hx⟩).val}ᶜ : Set Y) := by
  let w : U := ⟨x,hKU hx⟩
  let q := (e w).val
  have hq : q ∉ A := fun h ↦ (a w).mpr h hx
  have inc : A ⊆ ({q}ᶜ : Set Y) := by
    intro y hy t
    exact hq ((show y = q from t) ▸ hy)
  apply (regular_open inc hA isOpen_compl_singleton hB hAB).mp
  apply (regular_homeo e (Rel.change (misses hx) U) (Rel.change inc B) a ?_).mp
  · apply (regular_open (misses hx) hc.isClosed.isOpen_compl isOpen_compl_singleton hU ?_).mpr
    · exact regular hx hc hv
    intro z
    exact or_iff_not_imp_left.mpr fun h ↦ hKU (not_not.mp h)
  intro z
  exact not_congr (show z.val = w.val ↔ (e z).val = (e w).val from
    Subtype.ext_iff.symm.trans (e.injective.eq_iff.symm.trans Subtype.ext_iff))

end Local

end BUFM.Singular.Central.Join
end


end


-- RedFProject
section



/-! # The open projective quotient -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Project
open Ambient Topology
variable {J : Type u} [Fintype J] {K : Type v}

theorem quotient : IsQuotientMap (Ambient.project (J:=J)) := isQuotientMap_quot_mk

theorem eq_iff {x y : Vectors J} :
    Ambient.project x = Ambient.project y ↔ proportional x y := by
  refine ⟨fun h ↦ ?_,Quot.sound⟩
  let g : Projective J → Prop := Quot.lift (proportional x) (by
    rintro u v ⟨a,ha,e⟩
    apply propext
    constructor
    · rintro ⟨b,hb,hb'⟩
      exact ⟨a*b,mul_ne_zero ha hb,by rw [e,hb',mul_smul]⟩
    rintro ⟨b,hb,hb'⟩
    exact ⟨a⁻¹*b,mul_ne_zero (inv_ne_zero ha) hb,by rw [mul_smul,←hb',e,inv_smul_smul₀ ha]⟩)
  exact (show g (Ambient.project x) = g (Ambient.project y) from congrArg g h).mp (show proportional x x from ⟨1,one_ne_zero,(one_smul _ _).symm⟩)

theorem factor {x y : Vectors J} :
    Ambient.project x = Ambient.project y ↔ ∀ i j, x.val i * y.val j = y.val i * x.val j := by
  rw [eq_iff]
  constructor
  · rintro ⟨a,_,e⟩ i j
    rw [e,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  intro h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp x.prop
  change x.val i ≠ 0 at hi
  have h' : y.val i ≠ 0 := by
    intro h0
    apply y.prop
    funext j
    apply mul_left_cancel₀ hi
    rw [h,h0,zero_mul,Pi.zero_apply,mul_zero]
  refine ⟨y.val i / x.val i,div_ne_zero h' hi,funext fun j ↦ ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,mul_comm]
  exact h i j

def dilate (a : ℂˣ) : C(Vectors J,Vectors J) :=
  ⟨fun x ↦ ⟨a.val • x.val,smul_ne_zero a.ne_zero x.prop⟩,
    (continuous_const.smul continuous_subtype_val).subtype_mk _⟩

theorem open_map : IsOpenMap (Ambient.project (J:=J)) := by
  intro U hU
  rw [←quotient.isOpen_preimage]
  have e : Ambient.project ⁻¹' (Ambient.project '' U) = ⋃ a : ℂˣ, dilate a ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨a,ha,he⟩ := eq_iff.mp h.symm
      exact Set.mem_iUnion.mpr ⟨Units.mk0 a ha,
        show dilate (Units.mk0 a ha) x ∈ U from (show y = dilate (Units.mk0 a ha) x from
          Subtype.ext he) ▸ hy⟩
    intro hx
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
    exact ⟨_,ha,(eq_iff.mpr ⟨a.val,a.ne_zero,rfl⟩).symm⟩
  rw [e]
  exact isOpen_iUnion fun _ ↦ hU.preimage (dilate _).continuous

end Project

end BUFM.Singular.Central.Join
end


end


-- RedFQuotient
section


/-! # Separation of projective points and the induced quotient on any subset -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Project
open Ambient Topology
variable {J : Type u} [Fintype J] {K : Type v}

theorem t2 : T2Space (Projective J) := by
  have p := (open_map (J:=J)).prodMap (open_map (J:=J))
  have q := p.isQuotientMap (Ambient.project.continuous.prodMap Ambient.project.continuous)
    (quotient.surjective.prodMap quotient.surjective)
  rw [t2_iff_isClosed_diagonal,←q.isClosed_preimage]
  have e : Prod.map Ambient.project Ambient.project ⁻¹' Set.diagonal (Projective J) =
      ⋂ i : J, ⋂ j : J, {a : Vectors J × Vectors J |
        a.1.val i * a.2.val j = a.2.val i * a.1.val j} := by
    ext a
    simp only [Set.mem_iInter,Set.mem_setOf_eq]
    exact factor
  rw [e]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  exact isClosed_eq
    (((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)))
    (((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).mul
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)))

abbrev Domain (U : Set (Projective J)) := Ambient.project ⁻¹' U

def restrict (U : Set (Projective J)) : C(Domain U,U) :=
  ⟨U.restrictPreimage Ambient.project,(Ambient.project.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem onto (U : Set (Projective J)) : Function.Surjective (restrict U) := by
  intro y
  obtain ⟨x,hx⟩ := quotient.surjective y.val
  exact ⟨⟨x,show Ambient.project x ∈ U from hx.symm ▸ y.prop⟩,Subtype.ext hx⟩

theorem restricted (U : Set (Projective J)) : IsQuotientMap (restrict U) :=
  (open_map.restrictPreimage U).isQuotientMap (restrict U).continuous (onto U)

end Project

end BUFM.Singular.Central.Join
end


end


-- RedFPatch
section


/-! # The affine chart attached to a linear form and a normalized vector -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Project
open Ambient Topology
variable {J : Type u} [Fintype J] {K : Type v}

structure Chart (J : Type u) where
  u : (J → ℂ) →ₗ[ℂ] ℂ
  v : J → ℂ
  unit : u v = 1

namespace Chart
variable (C : Chart J)

abbrev E := LinearMap.ker C.u

def patch : Set (Projective J) :=
  {p | ∀ x : Vectors J, Ambient.project x = p → C.u x.val ≠ 0}

theorem test (x : Vectors J) : Ambient.project x ∈ C.patch ↔ C.u x.val ≠ 0 := by
  refine ⟨fun h ↦ h x rfl,fun h y e ↦ ?_⟩
  obtain ⟨a,ha,he⟩ := eq_iff.mp e.symm
  rw [he,map_smul,smul_eq_mul]
  exact mul_ne_zero ha h

theorem opened : IsOpen C.patch := by
  rw [←quotient.isOpen_preimage,show Ambient.project ⁻¹' C.patch =
    {x : Vectors J | C.u x.val ≠ 0} from Set.ext C.test]
  exact isOpen_ne_fun (C.u.continuous_of_finiteDimensional.comp continuous_subtype_val)
    continuous_const

theorem nz (x : Domain C.patch) : C.u x.val.val ≠ 0 := (C.test x.val).mp x.prop

def normal (x : Domain C.patch) : C.E :=
  ⟨(C.u x.val.val)⁻¹ • x.val.val - C.v,by
    rw [LinearMap.mem_ker,map_sub,map_smul,C.unit,smul_eq_mul,inv_mul_cancel₀ (C.nz x),sub_self]⟩

def representative (x : C.E) := x.val + C.v

theorem unitary (x : C.E) : C.u (C.representative x) = 1 := by
  rw [representative,map_add,C.unit,show C.u x.val = 0 from x.prop,zero_add]

def raw (x : C.E) : Vectors J :=
  ⟨C.representative x,fun h ↦ one_ne_zero ((C.unitary x).symm.trans (by rw [h,map_zero]))⟩

def send (x : C.E) : C.patch :=
  ⟨Ambient.project (C.raw x),(C.test _).mpr ((C.unitary x).trans_ne one_ne_zero)⟩

def normalize : C(Domain C.patch,C.E) :=
  ⟨C.normal,by
    apply Continuous.subtype_mk
    have ct : Continuous (fun x : Domain C.patch ↦ x.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (((C.u.continuous_of_finiteDimensional.comp ct).inv₀ C.nz).smul ct).sub continuous_const⟩

theorem factors : Function.FactorsThrough C.normalize (restrict C.patch) := by
  intro x y e
  obtain ⟨a,ha,he⟩ := eq_iff.mp (show Ambient.project x.val = Ambient.project y.val from
    congrArg Subtype.val e)
  apply Subtype.ext
  change (C.u x.val.val)⁻¹ • x.val.val - C.v = (C.u y.val.val)⁻¹ • y.val.val - C.v
  rw [he,map_smul,smul_eq_mul,mul_inv_rev,mul_smul,inv_smul_smul₀ ha]

def recover := (restricted C.patch).lift C.normalize C.factors

theorem recover_eq (x : Domain C.patch) : C.recover (restrict _ x) = C.normal x :=
  DFunLike.congr_fun ((restricted C.patch).lift_comp C.normalize C.factors) x

def homeo : C.E ≃ₜ C.patch where
  toFun := C.send
  invFun := C.recover
  left_inv x := by
    let y : Domain C.patch := ⟨C.raw x,(C.send x).prop⟩
    change C.recover (restrict _ y) = _
    rw [recover_eq]
    apply Subtype.ext
    change (C.u (C.representative x))⁻¹ • C.representative x - C.v = x.val
    rw [unitary,inv_one,one_smul,representative,add_sub_cancel_right]
  right_inv y := by
    obtain ⟨x,rfl⟩ := onto C.patch y
    rw [recover_eq]
    apply Subtype.ext
    symm
    apply eq_iff.mpr
    refine ⟨_,inv_ne_zero (C.nz x),?_⟩
    exact sub_add_cancel _ _
  continuous_toFun := (Ambient.project.continuous.comp
    ((continuous_subtype_val.add continuous_const).subtype_mk _)).subtype_mk _
  continuous_invFun := C.recover.continuous

end Chart
end Project

end BUFM.Singular.Central.Join
end


end


-- RedFDimension
section


/-! # Degrees of the projective local groups -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Project
open Ambient Topology
variable {J : Type u} [Fintype J] {K : Type v}

attribute [local instance] Project.t2
open Rel

namespace Chart
variable (C : Chart J)

theorem dimension : Module.finrank ℝ C.E = 2 * (Fintype.card J - 1) := by
  have hs : Function.Surjective C.u :=
    fun a ↦ ⟨a • C.v,by rw [map_smul,C.unit,smul_eq_mul,mul_one]⟩
  have h := C.u.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,Module.finrank_pi] at h
  rw [←Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex]
  exact congrArg (2 * ·) (by unfold E; omega)

theorem at_point {d : ℕ} (hd : 2 * (Fintype.card J - 1) = d+1) (p : C.patch) :
    At p.val d := by
  let x := C.homeo.symm p
  have h := Local.point (C.dimension.trans hd) x
  have h' := h.transport fun n ↦ point_iso C.homeo (C.homeo.apply_symm_apply p) n
  exact h'.transport (local_iso C.opened p)

end Chart

def axis (i : J) : Chart J where
  u := LinearMap.proj i
  v := Pi.single i 1
  unit := Pi.single_eq_same i 1

def pole (i : J) : Projective J := Ambient.project ((axis i).raw 0)

theorem at_pole (i : J) (hc : 1 < Fintype.card J) {k : ℕ} (hk : Even k)
    (x : Relative ({pole i}ᶜ : Set (Projective J)) k) : x = 0 := by
  obtain ⟨t,rfl⟩ := hk
  have e : 2 * (Fintype.card J - 1) = 2 * (Fintype.card J-2) + 1 + 1 := by omega
  exact ((axis i).at_point e ((axis i).send 0)).off _ (by omega) x

end Project

end BUFM.Singular.Central.Join
end


end


-- RedFTime
section


/-! # Descending homotopies through an open quotient -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

section Descend
open Topology
variable {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : C(X,Y)} {f g : C(Y,Z)}
abbrev Time := unitInterval

theorem descendHomotopy (hp : Function.Surjective p) (ho : IsOpenMap p)
    (h : C(Time × X,Z)) (hh : ∀ t x y, p x = p y → h (t,x) = h (t,y))
    (h₀ : ∀ x, h (0,x) = f (p x)) (h₁ : ∀ x, h (1,x) = g (p x)) : f.Homotopic g := by
  have i : IsOpenMap (ContinuousMap.id Time) := fun S hS ↦ by
    change IsOpen (id '' S)
    rwa [Set.image_id]
  let u := (ContinuousMap.id Time).prodMap p
  have q : IsQuotientMap u :=
    (i.prodMap ho).isQuotientMap u.continuous ((Function.surjective_id).prodMap hp)
  have e : Function.FactorsThrough h u := by
    rintro ⟨t,x⟩ ⟨s,y⟩ a
    have b : t = s := congrArg Prod.fst a
    subst s
    exact hh _ _ _ (congrArg Prod.snd a)
  have lift (t : Time) (x : X) : q.lift h e (t,p x) = h (t,x) :=
    DFunLike.congr_fun (q.lift_comp h e) (t,x)
  refine ⟨{ toContinuousMap := q.lift h e
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro y
    obtain ⟨x,rfl⟩ := hp y
    exact (lift _ _).trans (h₀ x)
  · intro y
    obtain ⟨x,rfl⟩ := hp y
    exact (lift _ _).trans (h₁ x)
end Descend

end BUFM.Singular.Central.Join
end


end


-- RedFDelete
section


/-! # Projection from one coordinate point onto the opposite projective hyperplane -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Project
open Ambient Topology
variable {J : Type u} [Fintype J] {K : Type v}

attribute [local instance] Project.t2
open Rel

abbrev Rest (i : J) := {j : J // j ≠ i}

def off (i : J) : Set (Projective J) := {pole i}ᶜ

theorem pole_eq (i : J) (x : Vectors J) :
    Ambient.project x = pole i ↔ ∀ j : Rest i, x.val j.val = 0 := by
  have e : ((axis i).raw 0).val = Pi.single i (1:ℂ) := by
    change (0 : J → ℂ) + _ = _
    rw [zero_add]
    rfl
  rw [pole,factor,e]
  constructor
  · intro h j
    simpa only [Pi.single_eq_same,mul_one,Pi.single_eq_of_ne j.prop,zero_mul] using h j.val i
  intro h j k
  by_cases hj : j = i
  · by_cases hk : k = i
    · rw [hj,hk,Pi.single_eq_same,one_mul,mul_one]
    rw [Pi.single_eq_of_ne hk,h ⟨k,hk⟩,mul_zero,mul_zero]
  rw [Pi.single_eq_of_ne hj,h ⟨j,hj⟩,zero_mul,zero_mul]

def drop (i : J) (x : Domain (off i)) : Vectors (Rest i) :=
  ⟨fun j ↦ x.val.val j.val,fun h ↦ x.prop ((pole_eq i x.val).mpr fun j ↦ congrFun h j)⟩

def dropProj (i : J) : C(Domain (off i),Projective (Rest i)) :=
  Ambient.project.comp ⟨drop i,Continuous.subtype_mk (continuous_pi fun j ↦
    (continuous_apply j.val).comp (continuous_subtype_val.comp continuous_subtype_val)) _⟩

theorem dropProj_eq (i : J) : Function.FactorsThrough (dropProj i) (restrict (off i)) := by
  intro x y e
  obtain ⟨a,ha,h⟩ := eq_iff.mp (show Ambient.project x.val = Ambient.project y.val from
    congrArg Subtype.val e)
  exact eq_iff.mpr ⟨a,ha,funext fun j ↦ congrFun h j.val⟩

def forget (i : J) : C(off i,Projective (Rest i)) :=
  (restricted _).lift (dropProj i) (dropProj_eq i)

theorem forget_apply (i : J) (x : Domain (off i)) :
    forget i (restrict _ x) = Ambient.project (drop i x) :=
  DFunLike.congr_fun ((restricted _).lift_comp _ (dropProj_eq i)) x

def pad (i : J) (x : Vectors (Rest i)) : Vectors J :=
  ⟨fun j ↦ if hj : j ≠ i then x.val ⟨j,hj⟩ else 0,by
    intro h
    apply x.prop
    funext j
    simpa only [dif_pos j.prop,Pi.zero_apply] using congrFun h j.val⟩

def includeRest (i : J) : C(Projective (Rest i),Projective J) where
  toFun := Quot.lift (fun x ↦ Ambient.project (pad i x)) (by
    rintro x y ⟨a,ha,h⟩
    apply eq_iff.mpr
    refine ⟨a,ha,funext fun j ↦ ?_⟩
    by_cases hj : j ≠ i
    · simp only [pad,dif_pos hj,h,Pi.smul_apply]
    · simp only [pad,dif_neg hj,Pi.smul_apply,smul_zero])
  continuous_toFun := by
    apply continuous_quot_lift
    apply Ambient.project.continuous.comp
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    by_cases hj : j ≠ i
    · simp only [pad,dif_pos hj]
      exact (continuous_apply _).comp continuous_subtype_val
    · simp only [pad,dif_neg hj]
      exact continuous_const

end Project

end BUFM.Singular.Central.Join
end


end


-- RedFSlide
section


/-! # Homotopy obtained by shrinking the deleted coordinate -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Project
open Ambient Topology
variable {J : Type u} [Fintype J] {K : Type v}

attribute [local instance] Project.t2
open Rel

def slide (i : J) (t : Time) (x : Domain (off i)) : Vectors J :=
  ⟨fun j ↦ if j = i then (1-(t.val:ℂ))*x.val.val j else x.val.val j,by
    intro h
    apply x.prop
    apply (pole_eq i _).mpr
    intro j
    simpa only [if_neg j.prop,Pi.zero_apply] using congrFun h j.val⟩

def sliding (i : J) : C(Time × Domain (off i),Projective J) :=
  Ambient.project.comp ⟨fun x ↦ slide i x.1 x.2,by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    have c : Continuous fun x : Time × Domain (off i) ↦ x.2.val.val j :=
      (continuous_apply j).comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))
    by_cases hj : j = i
    · simp only [slide,if_pos hj]
      exact (continuous_const.sub (Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_fst))).mul c
    · simp only [slide,if_neg hj]
      exact c⟩

theorem reduce (i : J) : (inclusion (off i)).Homotopic ((includeRest i).comp (forget i)) := by
  apply descendHomotopy (onto (off i)) (open_map.restrictPreimage _) (sliding i)
  · intro t x y e
    obtain ⟨a,ha,h⟩ := eq_iff.mp (show Ambient.project x.val = Ambient.project y.val from
      congrArg Subtype.val e)
    change Ambient.project (slide i t x) = Ambient.project (slide i t y)
    apply eq_iff.mpr
    refine ⟨a,ha,funext fun j ↦ ?_⟩
    simp only [slide,h,Pi.smul_apply,smul_eq_mul]
    split
    · ring
    rfl
  · intro x
    apply congrArg Ambient.project
    exact Subtype.ext (funext fun j ↦ by simp [slide,restrict,Set.restrictPreimage])
  intro x
  rw [ContinuousMap.comp_apply,forget_apply]
  change Ambient.project (slide i 1 x) = Ambient.project (pad i (drop i x))
  apply congrArg Ambient.project
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · simp [slide,pad,hj]
  · simp [slide,pad,hj,drop]

end Project

end BUFM.Singular.Central.Join
end


end


-- RedFOdd
section


/-! # Vanishing of all positive odd homology groups of complex projective space -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} {Y : Type v} {T : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    {A B D : Set X} {U V : Set Y} {E : Set T} {n : ℕ}

namespace Rel

theorem supported_onto (h : ∀ z : Relative A n, z = 0) :
    Function.Surjective (push n (inclusion A)) := by
  intro y
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) y
  have g : z.val ∈ nulls A (n+1) :=
    (Compares.proj_zero (incl A n z)).mp (h _)
  obtain ⟨_,⟨b,rfl⟩,_,⟨a,rfl⟩,e⟩ := AddSubgroup.mem_sup.mp g
  have ht : chains (n+1) (inclusion A) a = z.val - boundary (n+1) b := by
    rw [←e,add_sub_cancel_left]
  have ha : boundary n a = 0 := by
    apply in_injective A n
    rw [←natural,ht,map_sub,square,show boundary n z.val = 0 from z.prop,_root_.sub_zero,map_zero]
  let c : cycles A n := ⟨a,ha⟩
  refine ⟨cl _ c,?_⟩
  have hc : pushCycle n (inclusion A) c = z - fill n b := Subtype.ext ht
  rw [push_mk,hc,map_sub,(show cl n (fill n b) = 0 from
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨b,rfl⟩),_root_.sub_zero]
  rfl

theorem one_zero [Subsingleton X] (x : H X n) : x = 0 := by
  by_cases h : Nonempty X
  · exact contract_zero (x:=h.some) (by
      rw [show ContinuousMap.id X = ContinuousMap.const X h.some from
        ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _]) x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) x
  have e : z = 0 := by
    apply Subtype.ext
    change z.val = 0
    generalize z.val = c
    induction c using FreeAbelianGroup.induction_on with
    | C0 => rfl
    | C1 s => exact False.elim (h ⟨s (centre _)⟩)
    | Cn _ h => rw [h,neg_zero]
    | Cp _ _ h k => rw [h,k,zero_add]
  rw [e,map_zero]

end Rel
namespace Project
open Ambient Topology
variable {J : Type u} [Fintype J] {K : Type v}

attribute [local instance] Project.t2
open Rel

theorem fewer (i : J) : Fintype.card (Rest i) < Fintype.card J := by
  apply Fintype.card_lt_of_injective_not_surjective (Subtype.val : Rest i → J)
    Subtype.val_injective
  intro hs
  obtain ⟨j,hj⟩ := hs i
  exact j.prop hj

theorem even_aux (k : ℕ) (hk : Even k) (t : ℕ) (ht : Fintype.card J ≤ t)
    (x : H (Projective J) k) : x = 0 := by
  induction t generalizing J with
  | zero =>
    haveI : IsEmpty J := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ht)
    haveI : Subsingleton (Projective J) :=
      ⟨fun y _ ↦ by
        obtain ⟨a,rfl⟩ := quotient.surjective y
        exact False.elim (a.prop (Subsingleton.elim _ _))⟩
    exact one_zero x
  | succ t ih =>
    by_cases hc : 1 < Fintype.card J
    · obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
      obtain ⟨z,rfl⟩ := supported_onto (A:=off i) (at_pole i hc hk) x
      rw [push_homotopic (reduce i),push_comp]
      have h := fewer i
      rw [ih (J:=Rest i) (by omega) (push k (forget i) z),map_zero]
    haveI : Subsingleton J := Fintype.card_le_one_iff_subsingleton.mp (le_of_not_gt hc)
    haveI : Subsingleton (Projective J) := by
      constructor
      intro u v
      obtain ⟨a,rfl⟩ := quotient.surjective u
      obtain ⟨b,rfl⟩ := quotient.surjective v
      apply factor.mpr
      intro i j
      rw [Subsingleton.elim i j,mul_comm]
    exact one_zero x

theorem odd_vanish {k : ℕ} (hk : Even k) (x : H (Projective J) k) : x = 0 :=
  even_aux k hk _ le_rfl x

end Project

end BUFM.Singular.Central.Join
end


end


-- RedFMilnor
section



/-! # The degree-m Milnor fibre and its diagonal transformations -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

def total (m : ℕ) (x : J → ℂ) : ℂ := ∑ i, x i ^ m

def size (m : ℕ) (x : J → ℂ) : ℝ := ∑ i, ‖x i ^ m‖

abbrev Level (m : ℕ) (J : Type u) [Fintype J] := {x : J → ℂ // total m x = 1}

theorem total_cont (m : ℕ) : Continuous (total m (J:=J)) :=
  continuous_finset_sum _ fun i _ ↦ (continuous_apply i).pow _

theorem size_cont (m : ℕ) : Continuous (size m (J:=J)) :=
  continuous_finset_sum _ fun i _ ↦ ((continuous_apply i).pow _).norm

theorem total_scale (a : ℂ) (x : J → ℂ) (m : ℕ) :
    total m (a • x) = a^m * total m x := by
  simp only [total,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem size_scale (a : ℂ) (x : J → ℂ) (m : ℕ) :
    size m (a • x) = ‖a^m‖ * size m x := by
  simp only [size,Pi.smul_apply,smul_eq_mul,mul_pow,norm_mul,Finset.mul_sum]

theorem size_pos {x : J → ℂ} (hx : x ≠ 0) : 0 < size m x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact sum_pos' (fun j _ ↦ norm_nonneg _) ⟨i,mem_univ i,norm_pos_iff.mpr (pow_ne_zero _ hi)⟩

theorem total_zero : total m (0 : J → ℂ) = 0 := by
  simp [total,zero_pow (NeZero.ne m)]

theorem notzero (x : Level m J) : x.val ≠ 0 :=
  fun h ↦ one_ne_zero (x.prop.symm.trans (by rw [h,total_zero]))

def vec : C(Level m J,Vectors J) :=
  ⟨fun x ↦ ⟨x.val,notzero x⟩,continuous_subtype_val.subtype_mk _⟩

abbrev val (a : Mu m) : ℂ := a.val.val

theorem unit (a : Mu m) : val a ^ m = 1 := (mem_rootsOfUnity' _ _).mp a.prop

theorem unit_ne (a : Mu m) : val a ≠ 0 := a.val.ne_zero

theorem unit_norm (a : Mu m) : ‖val a‖ = 1 := by
  have h : ‖val a‖^m = 1 := by rw [←norm_pow,unit,norm_one]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne m)).mp (h.trans (one_pow _).symm)

theorem val_mul (a b : Mu m) : val (a*b) = val a * val b := rfl
theorem val_one : val (1 : Mu m) = 1 := rfl

def fromUnit (x : ℂ) (h : x^m = 1) : Mu m :=
  ⟨Units.mk0 x (fun e ↦ zero_ne_one (show (0:ℂ) = 1 by
    simpa only [e,zero_pow (NeZero.ne m)] using h)),(mem_rootsOfUnity' _ _).mpr h⟩

def twist (c : J → Mu m) (x : J → ℂ) := fun i ↦ val (c i) * x i

theorem twist_power (c : J → Mu m) (x : J → ℂ) (i : J) :
    twist c x i ^ m = x i ^ m := by rw [twist,mul_pow,unit,one_mul]

theorem twist_total (c : J → Mu m) (x : J → ℂ) : total m (twist c x) = total m x := by
  simp only [total,twist_power]

theorem twist_size (c : J → Mu m) (x : J → ℂ) : size m (twist c x) = size m x := by
  simp only [size,twist_power]

theorem twist_cont (c : J → Mu m) : Continuous (twist c) :=
  continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)

def rotate (c : J → Mu m) : C(Level m J,Level m J) :=
  ⟨fun x ↦ ⟨twist c x.val,(twist_total c x.val).trans x.prop⟩,
    ((twist_cont c).comp continuous_subtype_val).subtype_mk _⟩

theorem rotate_one (x : Level m J) : rotate (1 : J → Mu m) x = x :=
  Subtype.ext (funext fun i ↦ one_mul (x.val i))

theorem rotate_mul (c b : J → Mu m) (x : Level m J) :
    rotate (c*b) x = rotate c (rotate b x) := Subtype.ext (funext fun i ↦ mul_assoc _ _ _)

end Milnor

end BUFM.Singular.Central.Join
end


end
