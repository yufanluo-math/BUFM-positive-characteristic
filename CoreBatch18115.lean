import CoreBatch16142
import CoreBatch18114
import CoreBatch18110
import CoreBatch00707
import CoreBatch16133
import ClosedFermatFibre
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.LocallyConstant.Basic


-- RedDEquivariance
section


/-! # Naturality of the transfer for equivariant maps -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] 
    {m n : ℕ} [NeZero m] {f : C(X,Y)} {l : Mu m → C(X,X)}
open Rel FreeAbelianGroup

namespace Sheets
variable (h : Sheets f l)
include h


variable {r : C(X,X)} {s : C(Y,Y)} {A : Set X} {B : Set Y}

theorem up_square (e : ∀ x, s (f x) = f (r x)) (g : ∀ a x, r (l a x) = l a (r x))
    (c : Chain Y n) : chains n r (h.up n c) = h.up n (chains n s c) := by
  have E : (chains n r).comp (h.up n) = (h.up n).comp (chains n s) := by
    apply FreeAbelianGroup.lift.ext
    intro v
    obtain ⟨t,rfl⟩ := h.lift v
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,h.up_of,map_sum,chains_simplex,
      show s.comp (f.comp t) = f.comp (r.comp t) from ContinuousMap.ext fun x ↦ e (t x),
      h.up_of]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [chains_simplex]
    exact congrArg FreeAbelianGroup.of (ContinuousMap.ext fun w ↦ g a (t w))
  exact DFunLike.congr_fun E c

theorem equivariance (hf : ∀ x, f x ∈ B → x ∈ A)
    (hr : Set.MapsTo r A A) (hs : Set.MapsTo s B B)
    (e : ∀ x, s (f x) = f (r x)) (g : ∀ a x, r (l a x) = l a (r x))
    (y : Relative B n) :
    Rel.map hr n (h.pull hf n y) = h.pull hf n (Rel.map hs n y) := by
  obtain ⟨c,hc,rfl⟩ := rep y
  change proj A n ⟨_,valid_maps hr (h.up_good hf hc)⟩ =
    proj A n ⟨_,h.up_good hf (valid_maps hs hc)⟩
  apply congrArg (proj A n)
  exact Subtype.ext (h.up_square e g c)
end Sheets

end BUFM.Singular.Central.Join
end


end


-- RedDCycle
section



/-! # Ambient cycles after multiplication by the degree -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

variable {X : Type u} [TopologicalSpace X] {m : ℕ} [NeZero m] {J : Type v} [Fintype J]
    {k : ℕ} {M : Family m J X} {P : Type w} [TopologicalSpace P]
    {Y : Type z} [TopologicalSpace Y] {g : (J → Mu m) → C(Y,Y)}
open Rel


namespace Geometry
variable (G : Geometry M P g)
include G

theorem retains (c : J → Mu m) : Set.MapsTo (G.move c) G.U G.U := by
  intro p hp
  obtain ⟨x,hx⟩ := G.deck.onto ⟨p,hp⟩
  have hx' : (G.f x).val = p := congrArg Subtype.val hx
  rw [←hx',←G.projects]
  exact (G.f _).prop

theorem lift_fixed (c : J → Mu m) (z : H P k) (y : Relative (part G.U G.A) k)
    (hy : Rel.map G.esc k y = Pair.restrict G.A k z) :
    Rel.map (restricted (G.retains c) (G.preserves c)) k y = y := by
  apply (G.window k).1
  have h : Set.MapsTo ((G.move c).comp (inclusion G.U)) (part G.U G.A) G.A :=
    (G.preserves c).comp G.esc
  rw [Rel.map_comp _ G.esc h rfl,←Rel.map_comp G.esc (G.preserves c) h rfl,
    hy,into_pair,push_homotopic (G.homotopy c),push_id]

theorem lift_multiple (hm : Odd m) (hk : 0 < k) (Hc : Cells M (k+2)) (i : J)
    (z : H P k) : Pair.restrict G.A k (m • z) = 0 := by
  obtain ⟨y,hy⟩ := (G.window k).2 (Pair.restrict G.A k z)
  let h : ∀ x, G.f x ∈ part G.U G.A → x ∈ M.full univ := fun x ↦ (G.matchA x).mp
  let t := G.deck.pull h k y
  have fix (c : J → Mu m) : Rel.map (M.on_full univ c) k t = t := by
    have e : ∀ x, restrictTo (G.retains c) (G.f x) = G.f (M.shiftMap c x) :=
      fun x ↦ Subtype.ext (G.projects c x).symm
    have r : ∀ a x, M.shiftMap c (M.shiftMap (shift J a) x) =
        M.shiftMap (shift J a) (M.shiftMap c x) := fun a x ↦ by
      rw [←M.action_mul,←M.action_mul,mul_comm]
    unfold t
    rw [G.deck.equivariance h _ (restricted (G.retains c) (G.preserves c)) e r,
      G.lift_fixed _ z _ hy]
  have v : t = 0 := by
    have all (S : Finset J) (hi : i ∈ S) (x : Relative (M.full S) k)
        (hx : ∀ c, Rel.map (M.on_full S c) k x = x) : x = 0 := by
      revert x
      rw [← insert_erase hi]
      intro x hx
      exact Hc.no_invariants hm hk (not_mem_erase _ _) x (fun b ↦ hx _)
    exact all univ (mem_univ _) t fix
  unfold t at v
  rw [map_nsmul,←hy,←map_nsmul,←G.deck.map_pull h G.via y,v,map_zero,map_zero]

theorem lift_cycle (hm : Odd m) (hk : 0 < k) (Hc : Cells M (k+2)) (i : J)
    (z : H P k) : ∃ x : H Y k,
    push k ((inclusion G.A).comp G.sectionMap) x = m • z := by
  obtain ⟨a,ha⟩ := restrict_kernel _ (G.lift_multiple hm hk Hc i z)
  exact ⟨push k G.retract a,by rw [push_comp,G.push_retract,ha]⟩
end Geometry

end BUFM.Singular.Central.Join
end


end


-- RedDDegree
section




/-! # Constructing the degree pairing from an arbitrary cyclic generator -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open Integral Fermat Ambient

theorem scaled_degree {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {m n : ℕ} (f : C(X,Y)) (z : H X n)
    (hz : Function.Surjective (fun t : ℤ ↦ t • z))
    (e : H Y n ≃+ ℤ) (h : ∀ y, ∃ x, push n f x = m • y) :
    ∃ η : Coh Y n, kronecker n (pullCoh n f η) z = (m : ℤ) := by
  obtain ⟨x,hx⟩ := h (e.symm 1)
  obtain ⟨t,ht⟩ := hz x
  change t • z = x at ht
  obtain ⟨η,hη⟩ := kronecker_surjective Y n e.toAddMonoidHom
  refine ⟨t • η,?_⟩
  rw [natural_pair,map_zsmul,AddMonoidHom.smul_apply,←map_zsmul,←map_zsmul,
    ht,hx,hη,map_nsmul]
  change m • e (e.symm 1) = _
  rw [e.apply_symm_apply,nsmul_eq_mul,mul_one]

namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]


theorem top_multiple (hm : 2 < m) (ho : Odd m) (hc : Fintype.card J = m)
    (y : H (Projective J) (top (m-3))) :
    ∃ x, push (top (m-3)) (includePoint m J) x = m • y := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  have h : Cells (system m J) (top (m-3)+2) := cells (by unfold top; omega)
  exact (geometry m J).lift_cycle ho (by unfold top; omega) h i y

theorem pairing (hm : 2 < m) (ho : Odd m) (hc : Fintype.card J = m)
    {z : H (Fibre m J) (top (m-3))} (hz : Function.Surjective (fun t : ℤ ↦ t • z)) :
    ∃ η : Coh (Projective J) (top (m-3)),
      kronecker _ (pullCoh _ (includePoint m J) η) z = (m : ℤ) := by
  obtain ⟨e⟩ := Project.cyclic (n:=top (m-3)) (J:=J)
    ⟨m-2,by unfold top; omega⟩ (by unfold top; omega)
  exact scaled_degree _ z hz e (top_multiple hm ho hc)
end Milnor




end BUFM.Singular.Central.Join
end


end


-- RedDResult
section




/-! # The remaining duality input for local topology -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open Integral Fermat Ambient
open BUFM.Dwork.DualPair.Integral.NodalOrbit

/-- The duality square for the full Fermat fibre and for embedded spheres.
The premise allows the fundamental class to depend on the support. -/
def CompactDuality : Prop :=
  ∀ {m : ℕ} [NeZero m], 2 < m → Odd m → ∀ {J : Type u} [Fintype J], Fintype.card J = m →
    (∀ x : J → ℂ, x ≠ 0 → ∑ i, x i ^ m = 0 → ∃ i, (m:ℂ) * x i ^ (m-1) ≠ 0) →
    LocalComparisons (Fibre m J) (m-3) (VanishingSphere m)

/-- Recover all four conjuncts from compact-support duality alone. -/
theorem CompactDuality.localTopology (h : CompactDuality.{u}) : LocalTopology.{u} := by
  intro m _ hm ho J _ hc hs
  have HD := h hm ho hc hs
  obtain ⟨z,hz,_⟩ := HD Set.univ Lines.compact (Or.inl rfl)
  exact ⟨Milnor.below hm ho hc,Milnor.finite hm ho hc,⟨z,hz,Milnor.pairing hm ho hc hz⟩,HD⟩



end BUFM.Singular.Central.Join
end


end


-- RedDContinuity
section


/-! # Continuity of relative homology in the compact support -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000


namespace Supports
open Rel Topology
variable {X : Type u} [TopologicalSpace X] {K L U V A B : Set X} {n d : ℕ} {p : X}


abbrev GroupAt (K : Set X) (n : ℕ) := Relative Kᶜ n

def shrink (h : L ⊆ K) (n : ℕ) : GroupAt K n →+ GroupAt L n :=
  res (Set.compl_subset_compl.mpr h) n

theorem composite (h : L ⊆ K) (k : U ⊆ L) (x : GroupAt K n) :
    shrink k n (shrink h n x) = shrink (k.trans h) n x :=
  res_comp _ _ x

theorem identity (x : GroupAt K n) : shrink (Set.Subset.refl K) n x = x := res_refl _

theorem shrink_box (h : L ⊆ K) {c : Chain X (n+1)} (hc : Good Kᶜ c) :
    shrink h n (box hc) = box (A:=Lᶜ) (c:=c) (support_mono
      (Set.compl_subset_compl.mpr h) n hc) := res_box _ hc

variable [T2Space X]
open FreeAbelianGroup

theorem clear_support {c : Chain X n} (h : c ∈ supported Kᶜ n) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ c ∈ supported Uᶜ n := by
  obtain ⟨b,rfl⟩ := h
  induction b using FreeAbelianGroup.induction_on with
  | C0 => exact ⟨Set.univ,isOpen_univ,Set.subset_univ _,by rw [map_zero]; exact AddSubgroup.zero_mem _⟩
  | C1 s =>
    let f := (inclusion Kᶜ).comp s
    refine ⟨(Set.range f)ᶜ,(isCompact_range f.continuous).isClosed.isOpen_compl,?_,?_⟩
    · rintro _ hx ⟨t,rfl⟩
      exact (s t).prop hx
    rw [chains_simplex]
    exact support_of fun t ↦ not_not.mpr ⟨t,rfl⟩
  | Cn a ha =>
    obtain ⟨U,hU,hs,hc⟩ := ha
    exact ⟨U,hU,hs,by rw [map_neg]; exact (supported _ _).neg_mem hc⟩
  | Cp a b ha hb =>
    obtain ⟨U,hU,hs,hc⟩ := ha
    obtain ⟨V,hV,hr,hd⟩ := hb
    rw [map_add]
    exact ⟨U ∩ V,hU.inter hV,Set.subset_inter hs hr,(supported _ _).add_mem
      (support_mono (Set.compl_subset_compl.mpr Set.inter_subset_left) _ hc)
      (support_mono (Set.compl_subset_compl.mpr Set.inter_subset_right) _ hd)⟩

theorem extend_class (x : GroupAt K n) :
    ∃ U : Set X, IsOpen U ∧ ∃ h : K ⊆ U, ∃ y : GroupAt U n, shrink h n y = x := by
  obtain ⟨c,hc,rfl⟩ := rep x
  obtain ⟨U,o,h,g⟩ := clear_support hc
  exact ⟨U,o,h,box g,shrink_box h g⟩

theorem locally_zero (hU : IsOpen U) (h : K ⊆ U) (x : GroupAt U n)
    (hx : shrink h n x = 0) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ ∃ k : V ⊆ U, shrink k n x = 0 := by
  obtain ⟨c,hc,rfl⟩ := rep x
  rw [shrink_box,zero] at hx
  obtain ⟨_,⟨b,rfl⟩,a,ha,e⟩ := AddSubgroup.mem_sup.mp hx
  obtain ⟨V,o,k,g⟩ := clear_support ha
  refine ⟨V ∩ U,o.inter hU,Set.subset_inter k h,Set.inter_subset_right,?_⟩
  rw [shrink_box,zero,←e]
  exact (nulls _ _).add_mem (trivial_bdy _ _) (trivial_support
    (support_mono (Set.compl_subset_compl.mpr Set.inter_subset_left) _ g))
end Supports

end BUFM.Singular.Central.Join
end


end


-- RedDManifold
section



/-! # The real charts of the compact Fermat quotient -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

/- The coordinate lemmas were isolated from the project's JrTopChart,
JrTopAffine, JrTopEuclidean and JrTopManifold files. -/
open Fermat Integral Ambient
open scoped ComplexConjugate
open Finset

namespace FermatChart
variable {J : Type u} [Fintype J] {m : ℕ}

def column (j : J) : C(Fibre m J,J → ℂ) :=
  ⟨fun y k ↦ Lines.matrix y k j,
    continuous_pi fun k ↦ (continuous_apply j).comp
      ((continuous_apply k).comp Lines.continuous_matrix)⟩

def scalar (x : Cone m J) (j : J) : ℂ := conj (coord x j) / Lines.scale x

theorem column_apply (x : Cone m J) (j k : J) :
    column j (line x) k = scalar x j * x.val k := by
  change coord x k * conj (coord x j) / Lines.scale x = _
  rw [scalar,div_mul_eq_mul_div,mul_comm]
  rfl

theorem column_equation (y : Fibre m J) (j : J) : ∑ k, column j y k ^ m = 0 := by
  induction y using Quot.inductionOn with
  | _ x =>
    change ∑ k, column j (line x) k ^ m = 0
    simp only [column_apply,mul_pow,← Finset.mul_sum,x.prop.2,mul_zero]

theorem represents {j : J} {y : Fibre m J} (a : Cone m J) (ha : a.val = column j y) :
    line a = y := by
  induction y using Quot.inductionOn with
  | _ x =>
    change a.val = column j (line x) at ha
    have h : scalar x j ≠ 0 := by
      intro e
      apply a.prop.1
      funext k
      rw [ha,column_apply,e,zero_mul]
      rfl
    exact (same (x:=x) (y:=a) h fun k ↦
      (congrFun ha k).trans (column_apply x j k)).symm

variable [NeZero m]

theorem two_nonzero (x : Cone m J) :
    ∃ i j : J, i ≠ j ∧ column j (line x) i ≠ 0 ∧ column j (line x) j ≠ 0 := by
  obtain ⟨j,hj⟩ : ∃ j : J, x.val j ≠ 0 := Function.ne_iff.mp x.prop.1
  have hs : scalar x j ≠ 0 :=
    div_ne_zero ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hj) (Lines.nz x)
  have h : ∃ i : J, i ≠ j ∧ x.val i ≠ 0 := by
    by_contra! he
    have eq := x.prop.2
    rw [Finset.sum_eq_single j] at eq
    · exact pow_ne_zero m hj eq
    · exact fun i _ hi ↦ by rw [he i hi,zero_pow (NeZero.ne _)]
    · simp
  obtain ⟨i,hi,hn⟩ := h
  exact ⟨i,j,hi,by rw [column_apply]; exact mul_ne_zero hs hn,
    by rw [column_apply]; exact mul_ne_zero hs hj⟩

omit [NeZero m] in
def rest (m : ℕ) (i : J) : C(J → ℂ,ℂ) :=
  ⟨fun z ↦ -∑ k ∈ univ.erase i, z k ^ m,
    (continuous_finset_sum _ fun k _ ↦ (continuous_apply k).pow _).neg⟩

omit [NeZero m] in
theorem rest_eq (i : J) (z : J → ℂ) :
    rest m i z = z i ^ m ↔ ∑ k, z k ^ m = 0 := by
  change -(∑ k ∈ univ.erase i, z k ^ m) = z i ^ m ↔ _
  rw [← Finset.sum_erase_add _ _ (mem_univ i),neg_eq_iff_add_eq_zero]

variable {i j : J} {e : PartialHomeomorph ℂ ℂ}

def box (m : ℕ) (i j : J) (e : PartialHomeomorph ℂ ℂ) : Set (J → ℂ) :=
  {z | z j ≠ 0} ∩ (rest m i ⁻¹' e.target)

omit [NeZero m] in
theorem box_open : IsOpen (box m i j e) :=
  (isOpen_ne_fun (continuous_apply j) continuous_const).inter
    (e.open_target.preimage (rest m i).continuous)

def correct (z : box m i j e) (k : J) : ℂ :=
  if k = i then e.symm (rest m i z.val) else z.val k

omit [NeZero m] in
theorem correct_continuous : Continuous (correct (m:=m) (i:=i) (j:=j) (e:=e)) := by
  apply continuous_pi
  intro k
  by_cases hk : k = i
  · subst k
    simp only [correct,if_true]
    exact e.continuousOn_invFun.comp_continuous
      ((rest m i).continuous.comp continuous_subtype_val) (fun z ↦ z.prop.2)
  simp only [correct,if_neg hk]
  exact (continuous_apply k).comp continuous_subtype_val

omit [NeZero m] in
theorem correct_valid (hij : i ≠ j) (he : ∀ t : ℂ, e t = t ^ m)
    (z : box m i j e) : correct z ≠ 0 ∧ ∑ k, correct z k ^ m = 0 := by
  constructor
  · intro h
    have h' := congrFun h j
    rw [correct,if_neg hij.symm] at h'
    exact z.prop.1 h'
  apply (rest_eq i _).mp
  have h : rest m i (correct z) = rest m i z.val := by
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro k hk
    rw [correct,if_neg (mem_erase.mp hk).1]
  rw [h,correct,if_pos rfl,← he,e.right_inv z.prop.2]

omit [NeZero m] in
def back (hij : i ≠ j) (he : ∀ t : ℂ, e t = t ^ m) : C(box m i j e,Fibre m J) :=
  ⟨fun z ↦ line ⟨_,correct_valid hij he z⟩,continuous_quot_mk.comp
    (correct_continuous.subtype_mk _)⟩

end FermatChart
namespace FermatChart
open Finset
open scoped ComplexConjugate
variable {J : Type u} [Fintype J] {i j : J} {m : ℕ}

abbrev Axis (i j : J) := {k : J // k ≠ i ∧ k ≠ j}
abbrev Model (i j : J) := Axis i j → ℂ

def affine (j : J) (y : Fibre m J) (k : J) : ℂ :=
  column j y k / column j y j

lemma valid {y : Fibre m J} (h : column j y j ≠ 0) : affine j y j = 1 :=
  div_self h

lemma affine_line (x : Cone m J) (hj : x.val j = 1) :
    column j (line x) j ≠ 0 ∧ affine j (line x) = x.val := by
  have hs : scalar x j ≠ 0 :=
    div_ne_zero ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr
      (show x.val j ≠ 0 from by rw [hj]; exact one_ne_zero)) (Lines.nz x)
  constructor
  · rw [column_apply,hj,mul_one]
    exact hs
  funext k
  rw [affine,column_apply,column_apply,hj,mul_one,mul_div_cancel_left₀ _ hs]

lemma affine_eq (y : Fibre m J) : ∑ k, affine j y k ^ m = 0 := by
  simp only [affine,div_pow,← sum_div,column_equation,zero_div]

lemma affine_rep {y : Fibre m J} (a : Cone m J) (ha : a.val = affine j y)
    (h : column j y j ≠ 0) : line a = y := by
  let c : Cone m J := ⟨column j y,fun e ↦ h (congrFun e j),column_equation y j⟩
  have e := represents (j:=j) (y:=y) c rfl
  refine Eq.trans (same (x:=c) (y:=a) (inv_ne_zero h) ?_).symm e
  intro k
  change a.val k = _
  rw [ha,affine,div_eq_mul_inv,mul_comm]
  rfl

def fill (i j : J) (z : Model i j) (k : J) : ℂ :=
  if h : k ≠ i ∧ k ≠ j then z ⟨k,h⟩ else if k = j then 1 else 0

omit [Fintype J] in
lemma fill_continuous (i j : J) : Continuous (fill i j) := by
  apply continuous_pi
  intro k
  by_cases hk : k ≠ i ∧ k ≠ j
  · simp only [fill,dif_pos hk]
    exact continuous_apply _
  simp only [fill,dif_neg hk]
  exact continuous_const

omit [Fintype J] in
lemma fill_last (z : Model i j) : fill i j z j = 1 := by simp [fill]

def read (i j : J) (y : Fibre m J) : Model i j := fun a ↦ affine j y a.val

lemma read_continuous {A : Set (Fibre m J)} (hA : ∀ x ∈ A, column j x j ≠ 0) :
    Continuous (fun x : A ↦ read i j x.val) := by
  apply continuous_pi
  intro k
  have g : Continuous (fun x : A ↦ column j x.val) :=
    (column (m:=m) j).continuous.comp continuous_subtype_val
  exact ((continuous_apply k.val).comp g).div ((continuous_apply j).comp g) (fun x ↦ hA _ x.prop)

lemma fill_read {y : Fibre m J} (h : column j y j ≠ 0) (k : J) (hi : k ≠ i) :
    fill i j (read i j y) k = affine j y k := by
  by_cases hk : k = j
  · rw [hk,fill_last,valid h]
  rw [fill,dif_pos ⟨hi,hk⟩]
  rfl

lemma filled_eq {y : Fibre m J} (h : column j y j ≠ 0) :
    rest m i (fill i j (read i j y)) = affine j y i ^ m := by
  rw [← (rest_eq i _).mpr (affine_eq (j:=j) y)]
  apply congrArg Neg.neg
  apply sum_congr rfl
  intro k hk
  rw [fill_read h k (mem_erase.mp hk).1]

end FermatChart
namespace FermatChart
open Finset
variable {J : Type u} [Fintype J] {i j : J} {m : ℕ} {e : PartialHomeomorph ℂ ℂ}

def locus (m : ℕ) (i j : J) (e : PartialHomeomorph ℂ ℂ) : Set (Fibre m J) :=
  {y | column j y j ≠ 0} ∩ {y | affine j y i ∈ e.source}

def region (m : ℕ) (i j : J) (e : PartialHomeomorph ℂ ℂ) : Set (Model i j) :=
  fill i j ⁻¹' box m i j e

lemma region_open : IsOpen (region m i j e) := box_open.preimage (fill_continuous i j)

lemma locus_open : IsOpen (locus m i j e) := by
  let g := (column (m:=m) j).continuous
  have ho := isOpen_ne_fun ((continuous_apply j).comp g) (continuous_const (y:=(0:ℂ)))
  apply ContinuousOn.isOpen_inter_preimage (f:=fun y : Fibre m J ↦ affine j y i) _ ho e.open_source
  exact ((continuous_apply i).comp g).continuousOn.div
    ((continuous_apply j).comp g).continuousOn (fun _ hx ↦ hx)

lemma param_good (he : ∀ t : ℂ, e t = t ^ m) (x : locus m i j e) :
    read i j x.val ∈ region m i j e := by
    refine ⟨?_,?_⟩
    · change fill i j (read i j x.val) j ≠ 0
      rw [fill_last]
      exact one_ne_zero
    change rest m i (fill i j (read i j x.val)) ∈ e.target
    rw [filled_eq x.prop.1,← he]
    exact e.map_source x.prop.2

def param (he : ∀ t : ℂ, e t = t ^ m) : C(locus m i j e,region m i j e) where
  toFun x := ⟨read i j x.val,param_good he x⟩
  continuous_toFun := (read_continuous (i:=i) (j:=j) (A:=locus m i j e) (fun _ hx ↦ hx.1)).subtype_mk _

def attach (z : region m i j e) : box m i j e := ⟨_,z.prop⟩

def raised (hij : i ≠ j) (he : ∀ t : ℂ, e t = t ^ m) (z : region m i j e) : Cone m J :=
  ⟨_,correct_valid hij he (attach z)⟩

lemma raised_last (hij : i ≠ j) (he : ∀ t : ℂ, e t = t ^ m) (z : region m i j e) :
    (raised hij he z).val j = 1 := by
  change correct _ j = _
  rw [correct,if_neg hij.symm]
  exact fill_last _

lemma lift_good (hij : i ≠ j) (he : ∀ t : ℂ, e t = t ^ m) (z : region m i j e) :
    line (raised hij he z) ∈ locus m i j e := by
    obtain ⟨a,b⟩ := affine_line _ (raised_last hij he z)
    refine ⟨a,?_⟩
    change affine j (line _) i ∈ e.source
    rw [b]
    change correct _ i ∈ _
    rw [correct,if_pos rfl]
    exact e.map_target (attach z).prop.2

def liftBack (hij : i ≠ j) (he : ∀ t : ℂ, e t = t ^ m) : C(region m i j e,locus m i j e) where
  toFun z := ⟨line (raised hij he z),lift_good hij he z⟩
  continuous_toFun := ((back hij he).continuous.comp
    (((fill_continuous i j).comp continuous_subtype_val).subtype_mk _)).subtype_mk _

def homeo (hij : i ≠ j) (he : ∀ t : ℂ, e t = t ^ m) :
    locus m i j e ≃ₜ region m i j e where
  toFun := param he
  invFun := liftBack hij he
  continuous_toFun := (param he).continuous
  continuous_invFun := (liftBack hij he).continuous
  left_inv x := by
    apply Subtype.ext
    apply affine_rep (j:=j) _ _ x.prop.1
    funext k
    change correct _ k = _
    by_cases hk : k = i
    · subst k
      rw [correct,if_pos rfl]
      change e.symm (rest m i (fill i j (read i j x.val))) = _
      rw [filled_eq x.prop.1,← he]
      exact e.left_inv x.prop.2
    rw [correct,if_neg hk]
    exact fill_read x.prop.1 _ hk
  right_inv z := by
    apply Subtype.ext
    funext k
    change affine j (line (raised hij he z)) k.val = _
    rw [(affine_line _ (raised_last hij he z)).2]
    change correct _ k.val = _
    rw [correct,if_neg k.prop.1]
    change fill i j z.val k.val = _
    rw [fill,dif_pos k.prop]

end FermatChart
def LocallyEuclidean (X : Type u) [TopologicalSpace X] (d : ℕ) : Prop :=
  ∀ x : X, ∃ (U : Set X) (V : Set (Fin d → ℝ)), x ∈ U ∧ IsOpen U ∧ IsOpen V ∧
    Nonempty (U ≃ₜ V)

namespace FermatChart
open Finset
variable {J : Type u} [Fintype J] {i j : J} {m n : ℕ}

lemma axis_size (hc : Fintype.card J = n+3) (hij : i ≠ j) :
    Fintype.card (Axis i j) = n+1 := by
  have e : univ.filter (fun k : J ↦ k ≠ i ∧ k ≠ j) = (univ.erase i).erase j := by
    ext k
    simp [and_comm]
  unfold Axis
  rw [Fintype.card_subtype,e,card_erase_of_mem (by simp [hij.symm]),
    card_erase_of_mem (mem_univ _),card_univ,hc]
  omega

lemma dimensions (hc : Fintype.card J = n+3) (hij : i ≠ j) :
    Module.finrank ℝ (Model i j) = Module.finrank ℝ (Fin (top n+1) → ℝ) := by
  unfold Model
  rw [Module.finrank_pi_fintype,Module.finrank_fin_fun]
  simp only [Complex.finrank_real_complex,Finset.sum_const,card_univ,axis_size hc hij,nsmul_eq_mul,Nat.cast_id]
  unfold top
  omega

theorem real_charts [NeZero m] (hc : Fintype.card J = n+3) :
    LocallyEuclidean (Fibre m J) (top n+1) := by
  intro y
  have h : ∃ i j : J, i ≠ j ∧ column j y i ≠ 0 ∧ column j y j ≠ 0 := by
    induction y using Quot.inductionOn with
    | _ x => exact two_nonzero x
  obtain ⟨i,j,hij,hi,hj⟩ := h
  have hn : affine j y i ≠ 0 := div_ne_zero hi hj
  have hd := (hasStrictDerivAt_pow m (affine j y i)).hasStrictFDerivAt_equiv
    (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m)) (pow_ne_zero _ hn))
  let e := hd.toPartialHomeomorph _
  have he : ∀ t : ℂ, e t = t ^ m := fun _ ↦ rfl
  let L : Model i j ≃L[ℝ] (Fin (top n+1) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (dimensions hc hij)
  let H := L.toHomeomorph
  exact ⟨locus m i j e,_,⟨hj,hd.mem_toPartialHomeomorph_source⟩,locus_open,
    H.isOpenMap _ region_open,⟨(homeo hij he).trans (H.image _)⟩⟩


end FermatChart



end BUFM.Singular.Central.Join
end


end


-- RedDPatch
section



/-! # Compact convex pieces of a Euclidean chart -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Supports
open Rel Topology
variable {X : Type u} [TopologicalSpace X] {K L U V A B : Set X} {n d : ℕ} {p : X}

abbrev Model (d : ℕ) := Fin (d+1) → ℝ

structure Patch (X : Type u) [TopologicalSpace X] (d : ℕ) where
  base : Set X
  region : Set (Model d)
  cover : IsOpen base
  opened : IsOpen region
  chart : region ≃ₜ base

namespace Patch
variable (P : Patch X d)

def out : C(P.region,X) := (inclusion P.base).comp (asMap P.chart)
theorem embedding : IsOpenEmbedding P.out :=
  P.cover.isOpenEmbedding_subtypeVal.comp P.chart.isOpenEmbedding

def image (S : Set (Model d)) := P.out '' (Subtype.val ⁻¹' S)

theorem inside (S : Set (Model d)) : P.image S ⊆ P.base := by
  rintro _ ⟨x,_,rfl⟩
  exact (P.chart x).prop

theorem test (x : P.region) (S : Set (Model d)) :
    P.out x ∈ P.image S ↔ x.val ∈ S := by
  constructor
  · rintro ⟨y,hy,e⟩
    exact P.embedding.injective e ▸ (show y.val ∈ S from hy)
  exact fun h ↦ ⟨x,h,rfl⟩

theorem compact {S : Set (Model d)} (h : S ⊆ P.region) (hc : IsCompact S) :
    IsCompact (P.image S) := by
  apply IsCompact.image _ P.out.continuous
  rw [IsEmbedding.subtypeVal.isCompact_iff, Set.image_preimage_eq_of_subset]
  · exact hc
  rwa [Subtype.range_coe]

def Piece (K : Set X) : Prop :=
  ∃ S : Set (Model d), S ⊆ P.region ∧ IsCompact S ∧ Convex ℝ S ∧ K = P.image S

variable {P}
theorem Piece.compact (h : P.Piece K) : IsCompact K := by
  obtain ⟨_,le,hc,_,rfl⟩ := h
  exact P.compact le hc

theorem Piece.inter (h : P.Piece K) (k : P.Piece L) : P.Piece (K ∩ L) := by
  obtain ⟨S,le,hc,hv,rfl⟩ := h
  obtain ⟨T,_,tc,tv,rfl⟩ := k
  exact ⟨S ∩ T,Set.inter_subset_left.trans le,hc.inter tc,hv.inter tv,
    (Set.image_inter P.embedding.injective).symm⟩

theorem coordinate (h : p ∈ P.base) : ∃ x : P.region, P.out x = p :=
  ⟨_,congrArg Subtype.val (P.chart.apply_symm_apply ⟨p,h⟩)⟩

theorem at_point [T2Space X] (h : p ∈ P.base) : At p d := by
  obtain ⟨x,rfl⟩ := coordinate h
  exact At.chart (Local.point (by simp [Model]) x.val) P.opened P.cover P.chart
    (x:=x) (y:=P.chart x) rfl

theorem Piece.regular [T2Space X] (h : P.Piece K) (hp : p ∈ K) :
    Regular Kᶜ ({p}ᶜ : Set X) := by
  obtain ⟨S,le,hc,hv,rfl⟩ := h
  obtain ⟨x,hx,rfl⟩ := hp
  have c := P.compact le hc
  exact Local.via c.isClosed.isOpen_compl P.cover P.opened P.chart
    (x:=x.val) hx hc hv le (fun y ↦ or_iff_not_imp_left.mpr fun t ↦
      P.inside S (not_not.mp t)) fun z ↦ not_congr (P.test z S).symm
end Patch

theorem chart_at (h : LocallyEuclidean X (d+1)) (p : X) :
    ∃ P : Patch X d, p ∈ P.base := by
  obtain ⟨A,B,hp,ha,hb,⟨e⟩⟩ := h p
  exact ⟨⟨A,B,ha,hb,e.symm⟩,hp⟩

end Supports

end BUFM.Singular.Central.Join
end


end


-- RedDPatchBall
section


/-! # Closed convex neighborhoods in coordinates -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Supports
open Rel Topology
variable {X : Type u} [TopologicalSpace X] {K L U V A B : Set X} {n d : ℕ} {p : X}

namespace Patch
variable {P : Patch X d}

def pre (P : Patch X d) (U : Set X) := Subtype.val '' (P.out ⁻¹' U)

theorem pre_open (P : Patch X d) (h : IsOpen U) : IsOpen (P.pre U) :=
  P.opened.isOpenMap_subtype_val _ (h.preimage P.out.continuous)

theorem pre_le (P : Patch X d) (U : Set X) : P.pre U ⊆ P.region := by
  rintro _ ⟨x,_,rfl⟩
  exact x.prop

theorem image_open (P : Patch X d) {A : Set (Model d)} (h : IsOpen A) :
    IsOpen (P.image A) := P.embedding.isOpenMap _ (h.preimage continuous_subtype_val)

theorem image_mono (P : Patch X d) {A B : Set (Model d)} (h : A ⊆ B) :
    P.image A ⊆ P.image B := Set.image_mono (Set.preimage_mono h)

theorem image_small (P : Patch X d) {A : Set (Model d)} (h : A ⊆ P.pre U) :
    P.image A ⊆ U := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,e⟩ := h hx
  exact Subtype.ext e ▸ (show P.out y ∈ U from hy)

theorem around (h : p ∈ P.base) (o : IsOpen U) (hp : p ∈ U) :
    ∃ K : Set X, P.Piece K ∧ p ∈ interior K ∧ K ⊆ U := by
  obtain ⟨x,rfl⟩ := coordinate h
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (P.pre_open o) x.val ⟨x,hp,rfl⟩
  have g := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hb
  refine ⟨P.image (Metric.closedBall x.val (r/2)),
    ⟨_,g.trans (P.pre_le U),isCompact_closedBall _ _,convex_closedBall _ _,rfl⟩,
    ?_,P.image_small g⟩
  exact interior_maximal (P.image_mono Metric.ball_subset_closedBall)
    (P.image_open Metric.isOpen_ball) ⟨x,Metric.mem_ball_self (half_pos hr),rfl⟩

end Patch

end Supports

end BUFM.Singular.Central.Join
end


end


-- RedDCovers
section


/-! # Induction on compact supports in a manifold -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Supports
open Rel Topology
variable {X : Type u} [TopologicalSpace X] [T2Space X] {K L U V A B : Set X} {n d : ℕ} {p : X}


structure Stable (P : Set X → Prop) : Prop where
  empty : P ∅
  combine : ∀ {K L : Set X}, IsCompact K → IsCompact L →
    P K → P L → P (K ∩ L) → P (K ∪ L)

variable {Q P : Set X → Prop}

omit [T2Space X] in
theorem Stable.generate (h : Stable P)
    (hc : ∀ {K}, Q K → IsCompact K) (hb : ∀ {K}, Q K → P K)
    (hm : ∀ {K L}, Q K → Q L → Q (K ∩ L))
    {ι : Type v} (s : Finset ι) (U : ι → Set X) (hu : ∀ i, Q (U i)) :
    IsCompact (⋃ i ∈ s, U i) ∧ P (⋃ i ∈ s, U i) := by
  induction s using Finset.induction_on generalizing U with
  | empty => simpa using (And.intro (show IsCompact (∅ : Set X) from isCompact_empty) h.empty)
  | @insert i s _ ih =>
    obtain ⟨k,e⟩ := ih U hu
    obtain ⟨_,f⟩ := ih (fun j ↦ U i ∩ U j) (fun j ↦ hm (hu i) (hu j))
    rw [Finset.set_biUnion_insert]
    exact ⟨(hc (hu i)).union k,h.combine (hc (hu i)) k (hb (hu i)) e (by
      simpa only [Set.inter_iUnion] using f)⟩

def Enclosed (P : Set X → Prop) (K : Set X) : Prop :=
  ∀ U, IsOpen U → K ⊆ U →
    ∃ L, IsCompact L ∧ P L ∧ K ⊆ interior L ∧ L ⊆ U

omit [T2Space X] in
theorem finite_cover (hk : IsCompact K) (h : ∀ p ∈ K, ∃ L : Set X, Q L ∧ p ∈ interior L) :
    ∃ (s : Finset K) (f : K → Set X), (∀ i, Q (f i)) ∧ K ⊆ ⋃ i ∈ s, interior (f i) := by
  choose f hf hp using fun p : K ↦ h p.val p.prop
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun i ↦ interior (f i)) (fun i ↦ isOpen_interior)
    (fun p hp' ↦ Set.mem_iUnion.mpr ⟨⟨p,hp'⟩,hp ⟨p,hp'⟩⟩)
  exact ⟨s,f,hf,hs⟩

omit [T2Space X] in
theorem Stable.inside (h : Stable P) {R : Patch X d}
    (hb : ∀ {K}, R.Piece K → P K) (hc : IsCompact K) (hs : K ⊆ R.base) :
    Enclosed P K := by
  intro U o k
  obtain ⟨s,f,hf,hk⟩ := finite_cover (Q:=fun A ↦ R.Piece A ∧ A ⊆ U) hc
    fun p hp ↦ by
      obtain ⟨L,e,i,le⟩ := Patch.around (hs hp) o (k hp)
      exact ⟨L,⟨e,le⟩,i⟩
  obtain ⟨c,t⟩ := h.generate (Q:=R.Piece) Patch.Piece.compact hb
    Patch.Piece.inter s f (fun i ↦ (hf i).1)
  refine ⟨_,c,t,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,hp'⟩ := Set.mem_iUnion₂.mp (hk hp)
    exact interior_mono (Set.subset_iUnion₂ i hi) hp'
  · intro p hp
    obtain ⟨i,hi,hp'⟩ := Set.mem_iUnion₂.mp hp
    exact (hf i).2 hp'

def InChart (d : ℕ) (K : Set X) := IsCompact K ∧ ∃ R : Patch X d, K ⊆ R.base

theorem Stable.cover (h : Stable P) (hc : IsCompact K) (ht : LocallyEuclidean X (d+1))
    (hs : ∀ {K}, InChart d K → P K) : P K := by
  obtain ⟨s,f,hf,hk⟩ := finite_cover (Q:=InChart d) hc fun p hp ↦ by
    obtain ⟨R,hr⟩ := chart_at ht p
    obtain ⟨L,e,i,le⟩ := Patch.around hr R.cover hr
    exact ⟨L,⟨e.compact,⟨R,le⟩⟩,i⟩
  have restrict {A B : Set X} (ha : IsCompact A) (hb : InChart d B) : InChart d (A ∩ B) := by
    obtain ⟨b,R,r⟩ := hb
    exact ⟨ha.inter b,R,Set.inter_subset_right.trans r⟩
  have E : K = ⋃ i ∈ s, K ∩ f i := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi,hp'⟩ := Set.mem_iUnion₂.mp (hk hp)
      exact Set.mem_iUnion₂.mpr ⟨i,hi,hp,interior_subset hp'⟩
    intro hp
    obtain ⟨i,hi,hp'⟩ := Set.mem_iUnion₂.mp hp
    exact hp'.1
  have g := h.generate (Q:=InChart d) (fun h ↦ h.1) hs
    (fun ha hb ↦ restrict ha.1 hb) s _ (fun i ↦ restrict hc (hf i))
  rw [←E] at g
  exact g.2

theorem compact_induction (h : Stable P) (hc : IsCompact K)
    (ht : LocallyEuclidean X (d+1)) (hs : ∀ {R : Patch X d} {K}, R.Piece K → P K)
    (hl : ∀ {K}, IsCompact K → Enclosed P K → P K) : P K := by
  apply h.cover hc ht
  rintro L ⟨hL,R,hr⟩
  exact hl hL (h.inside hs hL hr)
end Supports

end BUFM.Singular.Central.Join
end


end


-- RedDDetection
section


/-! # Detection in the top degree -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Supports
open Rel Topology
variable {X : Type u} [TopologicalSpace X] {K L U V A B : Set X} {n d : ℕ} {p : X}


abbrev stalk (h : p ∈ K) (n : ℕ) : GroupAt K n →+ GroupAt {p} n :=
  shrink (Set.singleton_subset_iff.mpr h) n

theorem stalk_shrink (h : K ⊆ L) (hp : p ∈ K) (x : GroupAt L n) :
    stalk hp n (shrink h n x) = stalk (h hp) n x := composite h _ x

/-- The support groups in top degree are detected at points.
The degree bound is included to carry the Mayer–Vietoris induction. -/
def Detection (d : ℕ) (K : Set X) : Prop :=
  ∀ n ≥ d, ∀ x : GroupAt K n, (n = d → ∀ p, ∀ h : p ∈ K, stalk h n x = 0) → x = 0

theorem Detection.above (h : Detection d K) (hn : d < n) (x : GroupAt K n) : x = 0 :=
  h n hn.le x (fun e ↦ False.elim (hn.ne e.symm))

theorem Detection.inject (h : Detection d K) (x : GroupAt K d)
    (hx : ∀ p, ∀ hp : p ∈ K, stalk hp d x = 0) : x = 0 := h d le_rfl x (fun _ ↦ hx)

theorem detect_empty (d : ℕ) : Detection d (∅ : Set X) :=
  fun _ _ x _ ↦ Rel.empty _ (fun _ ↦ by simp) x

variable [T2Space X]

theorem vanish_union (hK : IsCompact K) (hL : IsCompact L)
    (hi : ∀ y : GroupAt (K ∩ L) (n+1), y = 0)
    (x : GroupAt (K ∪ L) n)
    (hx : shrink Set.subset_union_left n x = 0)
    (hy : shrink Set.subset_union_right n x = 0) : x = 0 := by
  have f := pair hK.isClosed.isOpen_compl hL.isClosed.isOpen_compl
  rw [←Set.compl_union,←Set.compl_inter] at f
  exact f.detects hi x (by intro i; cases i; exact hy; exact hx)

theorem detection_stable (d : ℕ) : Stable (Detection (X:=X) d) := by
  refine ⟨detect_empty d,?_⟩
  intro K L a b hk hl hi n hn x h
  apply vanish_union a b (hi.above (by omega)) x
  · exact hk _ hn _ fun e p hp ↦ (stalk_shrink _ hp _).trans (h e p _)
  · exact hl _ hn _ fun e p hp ↦ (stalk_shrink _ hp _).trans (h e p _)

theorem at_closed (h : LocallyEuclidean X (d+1)) (p : X) : At p d := by
  obtain ⟨R,r⟩ := chart_at h p
  exact Patch.at_point r

theorem Patch.Piece.bij {R : Patch X d} (h : R.Piece K) (hp : p ∈ K) :
    Function.Bijective (stalk hp n) := (h.regular hp).bij _

theorem Patch.Piece.detect {R : Patch X d} (h : R.Piece K) : Detection d K := by
  rcases K.eq_empty_or_nonempty with rfl|⟨p,hp⟩
  · exact detect_empty _
  have hr : p ∈ R.base := by
    obtain ⟨S,_,_,_,rfl⟩ := h
    exact R.inside S hp
  intro n hn x hx
  apply (h.bij hp).1
  rw [map_zero]
  by_cases e : n = d
  · exact hx e p hp
  exact (at_point hr).off _ e _

theorem detection_limit (h : Enclosed (Detection d) K) : Detection d K := by
  intro n hn x hx
  obtain ⟨U,o,k,y,rfl⟩ := extend_class x
  let V := {p : X | ∃ hp : p ∈ U, n = d → stalk hp n y = 0}
  have hv : K ⊆ interior V := by
    intro p hp
    by_cases e : n = d
    · have eq := (stalk_shrink k hp y).symm.trans (hx e p hp)
      obtain ⟨W,hw,wk,w,h0⟩ := locally_zero o _ y eq
      apply interior_maximal _ hw (Set.singleton_subset_iff.mp wk)
      intro q hq
      exact ⟨w hq,fun _ ↦ (stalk_shrink w hq y).symm.trans (by rw [h0,map_zero])⟩
    exact interior_maximal (show U ⊆ V from fun _ hq ↦ ⟨hq,fun t ↦ False.elim (e t)⟩) o (k hp)
  obtain ⟨L,_,hl,a,b⟩ := h _ isOpen_interior hv
  have bl : L ⊆ U := fun p hp ↦ (interior_subset (b hp)).choose
  have t : shrink bl n y = 0 := hl _ hn _ fun e p hp ↦
    (stalk_shrink bl hp y).trans ((interior_subset (b hp)).choose_spec e)
  rw [←composite bl (a.trans interior_subset),t,map_zero]

theorem detection (h : LocallyEuclidean X (d+1)) (hc : IsCompact K) : Detection d K :=
  compact_induction (detection_stable d) hc h Patch.Piece.detect (fun _ ↦ detection_limit)
end Supports

end BUFM.Singular.Central.Join
end


end


-- RedDGlue
section


/-! # Gluing relative classes with equal restrictions -/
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

open Rel

theorem cut_union (ha : IsOpen A) (hb : IsOpen B) {c : Chain X n}
    (hc : c ∈ supported (A ∪ B) n) :
    ∃ k, cut k n c ∈ small A B n := by
  obtain ⟨t,rfl⟩ := hc
  let j := inclusion (A ∪ B)
  obtain ⟨k,hk⟩ := (eventually_small (ha.preimage j.continuous) (hb.preimage j.continuous)
    (fun x ↦ x.prop) t).exists
  obtain ⟨a,ha',b,hb',e⟩ := AddSubgroup.mem_sup.mp hk
  refine ⟨k,AddSubgroup.mem_sup.mpr ⟨_,support_into ha',_,support_into hb',?_⟩⟩
  rw [←map_add,e,cut_chain]

theorem join_reps (ha : IsOpen A) (hb : IsOpen B)
    {c d : Chain X (n+1)} (hc : Good A c) (hd : Good B d)
    (h : c - d ∈ nulls (A ∪ B) (n+1)) :
    ∃ e : Chain X (n+1), Good (A ∩ B) e ∧ e - c ∈ nulls A (n+1) ∧ e - d ∈ nulls B (n+1) := by
  obtain ⟨_,⟨b,rfl⟩,a,hA,e⟩ := AddSubgroup.mem_sup.mp h
  obtain ⟨k,hk⟩ := cut_union ha hb hA
  obtain ⟨p,hp,q,hq,e'⟩ := AddSubgroup.mem_sup.mp hk
  have eq : cut k (n+1) c - p = cut k (n+1) d + boundary (n+1) (cut k (n+2) b) + q := by
    have E := congrArg (cut k (n+1)) e
    rw [map_add,map_sub,←cut_boundary,←e'] at E
    rw [show cut k (n+1) c = _ from (eq_sub_iff_add_eq.mp E).symm]
    abel
  refine ⟨cut k (n+1) c - p,meet ?_ ?_,?_,?_⟩
  · rw [map_sub]
    exact (supported A _).sub_mem (cut_valid k hc) (support_edge hp)
  · rw [eq,map_add,map_add,square,add_zero]
    exact (supported B _).add_mem (cut_valid k hd) (support_edge hq)
  · rw [sub_right_comm]
    exact (nulls _ _).sub_mem (cut_rel k hc) (trivial_support hp)
  rw [eq,add_sub_right_comm,add_sub_right_comm]
  exact (nulls _ _).add_mem ((nulls _ _).add_mem (cut_rel k hd) (trivial_bdy _ _))
    (trivial_support hq)

theorem join_pair (ha : IsOpen A) (hb : IsOpen B)
    (x : Relative A n) (y : Relative B n)
    (h : res Set.subset_union_left n x = res Set.subset_union_right n y) :
    ∃ z : Relative (A ∩ B) n,
      res Set.inter_subset_left n z = x ∧ res Set.inter_subset_right n z = y := by
  obtain ⟨c,hc,rfl⟩ := rep x
  obtain ⟨d,hd,rfl⟩ := rep y
  rw [res_box,res_box,same] at h
  obtain ⟨e,he,f,g⟩ := join_reps ha hb hc hd h
  exact ⟨box he,by rw [res_box,same]; exact f,by rw [res_box,same]; exact g⟩
end Rel

end BUFM.Singular.Central.Join
end


end


-- RedDGluing
section


/-! # Compatibility and gluing on compact supports -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Supports
open Rel Topology
variable {X : Type u} [TopologicalSpace X] {K L U V A B : Set X} {n d : ℕ} {p : X}


abbrev value (K : Set X) (n : ℕ) := Pair.restrict Kᶜ n

theorem value_restrict (h : L ⊆ K) (x : H X n) :
    shrink h n (value K n x) = value L n x := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) x
  exact shrink_box h ((incl Kᶜ n t).prop)

theorem stalk_value (hp : p ∈ K) (x : H X n) :
    stalk hp n (value K n x) = value {p} n x := value_restrict _ _

variable [T2Space X]
theorem glue (hK : IsCompact K) (hL : IsCompact L)
    (x : GroupAt K n) (y : GroupAt L n)
    (h : shrink Set.inter_subset_left n x = shrink Set.inter_subset_right n y) :
    ∃ z : GroupAt (K ∪ L) n,
      shrink Set.subset_union_left n z = x ∧ shrink Set.subset_union_right n z = y := by
  have a := join_pair (n:=n) hK.isClosed.isOpen_compl hL.isClosed.isOpen_compl x y
  unfold shrink at h
  unfold GroupAt shrink
  have hh (f : Kᶜ ⊆ (K ∩ L)ᶜ) (g : Lᶜ ⊆ (K ∩ L)ᶜ) : res f n x = res g n y := h
  rw [Set.compl_inter] at hh
  have t : ∀ (f : (K ∪ L)ᶜ ⊆ Kᶜ) (g : (K ∪ L)ᶜ ⊆ Lᶜ), ∃ z,
      res f n z = x ∧ res g n z = y := by
    rw [Set.compl_union]
    exact fun _ _ ↦ a (hh _ _)
  exact t _ _

theorem compare (h : LocallyEuclidean X (d+1)) (hc : IsCompact K)
    (x y : GroupAt K d) (e : ∀ p, ∀ hp : p ∈ K, stalk hp d x = stalk hp d y) : x = y := by
  apply sub_eq_zero.mp
  exact (detection h hc).inject _ fun p hp ↦ by rw [map_sub,e p hp,sub_self]

theorem torsion_free (h : LocallyEuclidean X (d+1)) (hc : IsCompact K)
    {a : ℤ} (ha : a ≠ 0) (x y : GroupAt K d) (e : a • x = a • y) : x = y := by
  apply compare h hc
  intro p hp
  obtain ⟨f⟩ := (at_closed h p).top
  have t := congrArg f (congrArg (stalk hp d) e)
  simp only [map_zsmul,zsmul_eq_mul,Int.cast_id] at t
  exact f.injective (mul_left_cancel₀ ha t)
end Supports

end BUFM.Singular.Central.Join
end


end


-- RedDPropagate
section



/-! # Propagation of local divisibility in a connected manifold -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Supports
open Rel Topology
variable {X : Type u} [TopologicalSpace X] [T2Space X] {K L U V A B : Set X} {n d : ℕ} {p : X}


variable [ConnectedSpace X]

theorem spread (h : LocallyEuclidean X (d+1)) (Q : Set X → Prop)
    (f : ∀ {R : Patch X d} {L : Set X}, R.Piece L → ∀ p ∈ L, Q L ↔ Q {p})
    (hp : Q {p}) (q : X) : Q {q} := by
  have c : IsLocallyConstant (fun x : X ↦ Q {x}) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    obtain ⟨R,r⟩ := chart_at h x
    obtain ⟨L,g,i,_⟩ := Patch.around r R.cover r
    exact ⟨interior L,isOpen_interior,i,fun y hy ↦
      propext ((f g _ (interior_subset hy)).symm.trans (f g _ (interior_subset i)))⟩
  exact (c.apply_eq_of_preconnectedSpace p q).mp hp

theorem global_injective [CompactSpace X] (h : LocallyEuclidean X (d+1)) (p : X) :
    Function.Injective (value {p} d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have eq : ∀ q : X, value {q} d z = 0 := by
    refine spread h (fun K ↦ value K d z = 0) ?_ hz
    intro R L e x hx
    change value L d z = 0 ↔ value {x} d z = 0
    rw [←stalk_value hx z]
    exact ⟨fun a ↦ by rw [a,map_zero],fun a ↦ (e.bij hx).1 (a.trans (map_zero _).symm)⟩
  apply (restrict_full_complement d).1
  rw [map_zero]
  apply (detection h isCompact_univ).inject
  intro q hq
  exact (stalk_value hq z).trans (eq q)

def Divides (a : ℤ) (z : H X d) (K : Set X) :=
  ∃ x : GroupAt K d, a • x = value K d z

omit [ConnectedSpace X] in
theorem local_division {a : ℤ} {z : H X d} {R : Patch X d} (f : R.Piece K) (hp : p ∈ K) :
    Divides a z K ↔ Divides a z {p} := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨stalk hp _ x,by rw [←map_zsmul,hx,stalk_value]⟩
  rintro ⟨w,hw⟩
  obtain ⟨x,rfl⟩ := (f.bij hp).2 w
  exact ⟨x,(f.bij hp).1 (by rw [map_zsmul,hw,stalk_value])⟩

def Generates {G : Type u} [AddCommGroup G] (z : G) := Function.Surjective (fun a : ℤ ↦ a • z)

omit [ConnectedSpace X] in
theorem local_generator {z : H X d} {R : Patch X d} (f : R.Piece K) (hp : p ∈ K) :
    Generates (value K d z) ↔ Generates (value {p} d z) := by
  rw [←stalk_value hp z]
  constructor
  · intro h y
    obtain ⟨x,rfl⟩ := (f.bij hp).2 y
    obtain ⟨a,ha⟩ := h x
    exact ⟨a,(map_zsmul _ _ _).symm.trans (congrArg _ ha)⟩
  intro h x
  obtain ⟨a,ha⟩ := h (stalk hp _ x)
  exact ⟨a,(f.bij hp).1 ((map_zsmul _ _ _).trans ha)⟩
end Supports

end BUFM.Singular.Central.Join
end


end


-- RedDDivision
section


/-! # A local divisibility criterion for integral top homology -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Supports
open Rel Topology
variable {X : Type u} [TopologicalSpace X] [T2Space X] {K L U V A B : Set X} {n d : ℕ} {p : X}


variable {a : ℤ} {z : H X d}

theorem Divides.smaller (t : Divides a z K) (h : L ⊆ K) : Divides a z L := by
  obtain ⟨x,hx⟩ := t
  exact ⟨shrink h d x,by rw [←map_zsmul,hx,value_restrict]⟩

theorem div_stable (h : LocallyEuclidean X (d+1)) (ha : a ≠ 0) : Stable (Divides a z) := by
  constructor
  · exact ⟨0,by rw [smul_zero]; exact (Rel.empty _ (fun _ ↦ by simp) _).symm⟩
  rintro A B ac bc ⟨x,hx⟩ ⟨y,hy⟩ _
  obtain ⟨w,l,r⟩ := glue ac bc x y (torsion_free h (ac.inter bc) ha _ _ (by
    rw [←map_zsmul,←map_zsmul,hx,hy,value_restrict,value_restrict]))
  refine ⟨w,sub_eq_zero.mp ?_⟩
  apply vanish_union ac bc ((detection h (ac.inter bc)).above (Nat.lt_succ_self _))
  · rw [map_sub,map_zsmul,l,hx,value_restrict,sub_self]
  · rw [map_sub,map_zsmul,r,hy,value_restrict,sub_self]

variable [ConnectedSpace X] [CompactSpace X]

theorem divide (h : LocallyEuclidean X (d+1)) (ha : a ≠ 0) (f : Divides a z {p}) :
    ∃ x : H X d, a • x = z := by
  let Q : Set X → Prop := fun K ↦ IsCompact K ∧ Divides a z K
  have all : ∀ x : X, Divides a z {x} :=
    spread h (Divides a z) (fun e _ hp ↦ local_division e hp) f
  obtain ⟨s,U,u,k⟩ := finite_cover (Q:=Q) isCompact_univ fun q _ ↦ by
    obtain ⟨R,r⟩ := chart_at h q
    obtain ⟨L,e,i,_⟩ := Patch.around r R.cover r
    exact ⟨L,⟨e.compact,(local_division e (interior_subset i)).mpr (all q)⟩,i⟩
  have t : ∀ {A B}, Q A → Q B → Q (A ∩ B) := fun u v ↦
    ⟨u.1.inter v.1,u.2.smaller Set.inter_subset_left⟩
  have g := (div_stable h ha).generate (Q:=Q) (fun u ↦ u.1) (fun u ↦ u.2) t s U u
  have le : (Set.univ : Set X) ⊆ ⋃ i ∈ s, U i := by
    intro q hq
    obtain ⟨i,hi,hq'⟩ := Set.mem_iUnion₂.mp (k hq)
    exact Set.mem_iUnion₂.mpr ⟨i,hi,interior_subset hq'⟩
  obtain ⟨w,hw⟩ := g.2.smaller le
  obtain ⟨x,rfl⟩ := (restrict_full_complement d).2 w
  exact ⟨x,(restrict_full_complement d).1 ((map_zsmul _ _ _).trans hw)⟩
end Supports

end BUFM.Singular.Central.Join
end


end


-- RedDPrimitive
section


/-! # An unconditional orientation criterion for closed connected manifolds -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Supports
open Rel Topology
variable {X : Type u} [TopologicalSpace X] [T2Space X] {K L U V A B : Set X} {n d : ℕ} {p : X}


variable [ConnectedSpace X] [CompactSpace X]

structure Fundamental (z : H X d) : Prop where
  generates : Generates z
  local_value : ∀ p : X, Generates (value {p} d z)

theorem primitive (h : LocallyEuclidean X (d+1)) (h0 : ∃ z : H X d, z ≠ 0) :
    ∃ z : H X d, Fundamental z := by
  obtain ⟨y,hy⟩ := h0
  let p := Classical.arbitrary X
  obtain ⟨e⟩ := (at_closed h p).top
  let a := e (value {p} d y)
  have ha : a ≠ 0 := fun g ↦ hy (global_injective h p
    (e.injective (g.trans (by rw [map_zero,map_zero]))))
  have f : Divides a y {p} := by
    refine ⟨e.symm 1,e.injective ?_⟩
    rw [map_zsmul,e.apply_symm_apply,zsmul_eq_mul,Int.cast_id,mul_one]
  obtain ⟨z,hz⟩ := divide h ha f
  have hz' : e (value {p} d z) = 1 := by
    apply mul_left_cancel₀ ha
    rw [mul_one]
    simpa only [map_zsmul,zsmul_eq_mul,Int.cast_id] using congrArg e (congrArg (value {p} d) hz)
  have g : Generates (value {p} d z) :=
    fun w ↦ ⟨e w,e.injective (by
      change e (e w • value {p} d z) = _
      rw [map_zsmul,hz',zsmul_eq_mul,Int.cast_id,mul_one])⟩
  refine ⟨z,?_,spread h (fun K ↦ Generates (value K d z))
    (fun k _ hp ↦ local_generator k hp) g⟩
  intro x
  obtain ⟨b,hb⟩ := g (value {p} d x)
  exact ⟨b,global_injective h p ((map_zsmul _ _ _).trans hb)⟩
end Supports

end BUFM.Singular.Central.Join
end


end


-- RedDFundamental
section


/-! # The fundamental class and its degree pairing on the Fermat fibre -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

/- The clopen indicator uses the project's JrTopConnected chain calculation. -/
open Fermat Integral Ambient
open FreeAbelianGroup
namespace Clopen
variable {X : Type u} [TopologicalSpace X]
def point : Simplex 0 := ⟨_,single_mem_stdSimplex ℝ (0 : Fin 1)⟩

def detect (A : Set X) (s : C(Simplex 0,X)) : ℤ :=
  if s point ∈ A then 1 else 0

def indicator {A : Set X} (h : IsClopen A) : H0 X →+ ℤ :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift (detect A)) (by
    let F : Chain X 0 →+ ℤ := FreeAbelianGroup.lift (detect A)
    have hz : F.comp (boundary 0) = 0 := by
      apply FreeAbelianGroup.lift.ext
      intro s
      haveI : PreconnectedSpace (Simplex 1) :=
        isPreconnected_iff_preconnectedSpace.mp (convex_stdSimplex ℝ _).isPreconnected
      rw [AddMonoidHom.comp_apply,boundary_simplex,Fin.sum_univ_two,map_add,
        show sign (0:Fin 2).val = 1 from rfl,show sign (1:Fin 2).val = -1 from rfl,
        one_smul,neg_one_smul,map_neg,AddMonoidHom.zero_apply,← sub_eq_add_neg,sub_eq_zero]
      dsimp only [F]
      rw [FreeAbelianGroup.lift.of,FreeAbelianGroup.lift.of,detect,detect]
      have hh (x y : Simplex 1) : s x ∈ A ↔ s y ∈ A := by
        change x ∈ s ⁻¹' A ↔ y ∈ s ⁻¹' A
        rcases isClopen_iff.mp (h.preimage s.continuous) with he | he <;> rw [he] <;> simp
      exact if_congr (hh _ _) rfl rfl
    rintro _ ⟨c,rfl⟩
    exact DFunLike.congr_fun hz c)


theorem fixed [Nonempty X] (h : ∀ x y : X, Components.mark x = Components.mark y) :
    ConnectedSpace X := by
  refine connectedSpace_iff_univ.mpr ⟨Set.univ_nonempty,?_⟩
  rintro A B ha hb cover ⟨x,_,hx⟩ ⟨y,_,hy⟩
  by_contra he
  have hd : ∀ z ∈ A, z ∉ B := fun z az bz ↦ he ⟨z,Set.mem_univ _,az,bz⟩
  have c : A = Bᶜ := Set.ext fun z ↦ ⟨hd z,fun k ↦ (cover (Set.mem_univ z)).resolve_right k⟩
  have cl : IsClopen A := ⟨c.symm ▸ hb.isClosed_compl,ha⟩
  have ev (u : X) : indicator cl (Components.mark u) = if u ∈ A then 1 else 0 :=
    FreeAbelianGroup.lift.of (detect A) (ContinuousMap.const _ u)
  have g := congrArg (indicator cl) (h x y)
  rw [ev,ev,if_pos hx,if_neg (fun ay ↦ hd _ ay hy)] at g
  exact one_ne_zero g
end Clopen

namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]


theorem connected (hm : 2 < m) (ho : Odd m) (hc : Fintype.card J = m) :
    ConnectedSpace (Fibre m J) := by
  haveI := Project.connected (J:=J) (by omega)
  haveI := inhabit hm ho hc
  apply Clopen.fixed
  intro x y
  apply inject_zero hm hc
  rw [Components.push_mark,Components.push_mark]
  exact Components.same _ _

theorem fundamental (hm : 2 < m) (ho : Odd m) (hc : Fintype.card J = m) :
    ∃ z : H (Fibre m J) (top (m-3)), Supports.Fundamental z := by
  haveI := connected hm ho hc
  haveI : T2Space (Fibre m J) := Lines.hausdorff
  haveI : CompactSpace (Fibre m J) := ⟨Lines.compact⟩
  obtain ⟨e⟩ := Project.cyclic (n:=top (m-3)) (J:=J)
    ⟨m-2,by unfold top; omega⟩ (by unfold top; omega)
  obtain ⟨x,hx⟩ := top_multiple hm ho hc (e.symm 1)
  refine Supports.primitive (FermatChart.real_charts (by omega)) ⟨x,?_⟩
  intro hz
  have h := congrArg e hx
  rw [hz,map_zero,map_zero,map_nsmul,e.apply_symm_apply,nsmul_eq_mul,mul_one] at h
  exact (Nat.cast_ne_zero.mpr (NeZero.ne m)) h.symm

theorem oriented_degree (hm : 2 < m) (ho : Odd m) (hc : Fintype.card J = m) :
    ∃ z : H (Fibre m J) (top (m-3)), Supports.Fundamental z ∧
      ∃ η : Coh (Projective J) (top (m-3)),
        kronecker _ (pullCoh _ (includePoint m J) η) z = (m : ℤ) := by
  obtain ⟨z,hz⟩ := fundamental hm ho hc
  exact ⟨z,hz,pairing hm ho hc hz.generates⟩
end Milnor



end BUFM.Singular.Central.Join
end


end
