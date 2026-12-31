import CoreBatch00672
import CoreBatch00673
import CoreBatch00660
import CoreBatch00668
import CoreBatch00638
import CoreBatch00682
import BUFM.SplitFrobenius


-- RimSqueeze
section




/-! # Coordinate neighborhoods of a simplex boundary and the quotient comparison -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
open Pair Pair.Coordinate QuotientCell
namespace Horn
open Slice
variable {r : ℝ}

def collar (n : ℕ) (r : ℝ) : Set (Simplex (n+1)) :=
  {x | ∃ i, x.val i < r}

theorem open_collar (n : ℕ) (r : ℝ) : IsOpen (collar n r) := by
  rw [show collar n r = ⋃ i, {x : Simplex (n+1) | x.val i < r} from by
    ext x
    simp only [collar,Set.mem_iUnion,Set.mem_setOf]]
  exact isOpen_iUnion fun i ↦ isOpen_lt (eval_cont i) continuous_const

theorem rim_collar (hr : 0 < r) (n : ℕ) : rim n ⊆ collar n r := by
  intro x hx
  obtain ⟨i,hi⟩ := (rim_iff x).mp hx
  exact ⟨i,hi.trans_lt hr⟩

theorem fixed_rim (h : valid (n+1) r) (t : unitInterval)
    (x : Simplex (n+1)) (hx : x ∈ rim n) : (straight (clip h)) (t,x) ∈ rim n := by
  obtain ⟨i,hi⟩ := (rim_iff x).mp hx
  exact (rim_iff _).mpr ⟨i,fixed_zero h t x i hi⟩

def rimSqueeze (h : valid (n+1) r) : Squeeze (rim n) (collar n r) where
  r := clip h
  path := straight (clip h)
  stays := fixed_rim h
  compress := by
    rintro x ⟨i,hi⟩
    exact (rim_iff _).mpr ⟨i,clip_small h x i hi.le⟩

theorem to_point (n : ℕ) : Compares (rim n) (pt n) (collapse n) n := by
  obtain ⟨r,hr⟩ := threshold (n+1)
  exact (quotientReduction (rimSqueeze hr) (closed_rim n)
    (rim_collar hr.1 n) (open_collar n r)).compares n

theorem compatible (h : valid (n+1) r) (x : Simplex n) :
    clip h (face 0 x) = face 0 (clip (smaller h) x) := by
  have e (j) : Slice.slice r (face 0 x) (Fin.succ j) = Slice.slice r x j := by
    unfold Slice.slice
    rw [face0]
  have d : total r (face 0 x) = total r x := by
    rw [total,Fin.sum_univ_succ,show Slice.slice r (face 0 x) 0 = 0 from by
      rw [Slice.slice,omit_face,max_eq_right (sub_nonpos.mpr h.1.le)],zero_add]
    simp_rw [e]
    rfl
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [omit_face,clip_small h _ _ ((omit_face _ _).trans_le h.1.le)]
  rw [face0]
  change Slice.slice r (face 0 x) j.succ / total r (face 0 x) = _
  rw [e,d]
  rfl

end Horn

end Cell
end BUFM.Singular

end
end


-- HornExact
section



/-! # The connecting map across a contractible horn -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
open Pair Pair.Coordinate QuotientCell
namespace Horn
open Slice
variable {r : ℝ}

theorem vertex_mem (n : ℕ) : point (n+1) 0 ∈ horn n := by
  refine ⟨0,?_⟩
  simp [point,Pi.single_apply]

theorem contract (n : ℕ) (c : Chain (Simplex (n+1)) (n+1))
    (h : boundary n c ∈ supported (horn n) n) : c ∈ nulls (horn n) (n+1) := by
  let f := ContinuousMap.const (Simplex (n+1)) (point (n+1) 0)
  have s : ∀ t x, x ∈ horn n → straight f (t,x) ∈ horn n := by
    rintro t x ⟨i,hi⟩
    refine ⟨i,?_⟩
    change (1-t.val)*x.val i.succ+t.val*(point (n+1) 0).val i.succ = 0
    simp [point,Pi.single_apply,hi]
  have u : chains (n+1) f c ∈ supported (horn n) (n+1) := by
    refine (buildAny (fun _ ↦ True) (fun _ ↦ trivial) c).inside _ _ ?_
    intro a _
    rw [chains_simplex]
    exact support_of (fun _ ↦ vertex_mem n)
  have v := (nulls (horn n) _).sub_mem (trivial_support u) (homotopy_rel (straight f) s h)
  rwa [sub_sub_cancel] at v

abbrev topCell (n : ℕ) : Chain (Simplex n) n :=
  of (ContinuousMap.id (Simplex n))

theorem rim_top (n : ℕ) : boundary n (topCell (n+1)) ∈ supported (rim n) n :=
  edge_support (fun _ h ↦ h)

theorem boundary_face (n : ℕ) :
    boundary n (topCell (n+1)) - chains n (inclusion (rim n)) (of (front n)) ∈
      supported (horn n) n := by
  rw [topCell,boundary_simplex,Fin.sum_univ_succ,Fin.val_zero,
    show sign 0 = 1 from pow_zero _,one_smul,chains_simplex]
  have h : (ContinuousMap.id (Simplex (n+1))).comp (face 0) =
      (inclusion (rim n)).comp (front n) := rfl
  rw [h,add_sub_cancel_left]
  refine (supported (horn n) n).sum_mem fun i _ ↦
    (supported (horn n) n).zsmul_mem (support_of ?_) _
  intro x
  exact ⟨i,omit_face i.succ x⟩

theorem reduction_test {c : Chain (Simplex (n+1)) (n+1)} {b : Chain (rim n) n}
    (hc : chains n (inclusion (rim n)) b = boundary n c) (k : ℤ) :
    c - k • topCell (n+1) ∈ nulls (rim n) (n+1) ↔ b - k • of (front n) ∈ nulls (rest n) n := by
  apply connecting (sub_rim n) (contract n)
  rw [map_sub,map_sub,map_zsmul,map_zsmul,hc,sub_sub_sub_cancel_left,← smul_sub]
  have h := (supported (horn n) n).neg_mem (boundary_face n)
  rw [neg_sub] at h
  exact (supported (horn n) n).zsmul_mem h k

end Horn

end Cell
end BUFM.Singular

end
end


-- HornReduction
section


/-! # Excision from the union of the other faces -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
open Pair Pair.Coordinate QuotientCell
namespace Horn
open Slice
variable {r : ℝ}

def nearRest (n : ℕ) (r : ℝ) : Set (rim n) :=
  {x | ∃ i : Fin (n+1), x.val.val i.succ < r}

theorem open_near (n : ℕ) (r : ℝ) : IsOpen (nearRest n r) := by
  rw [show nearRest n r = ⋃ i : Fin (n+1), {x : rim n | x.val.val i.succ < r} from by
    ext x
    simp only [nearRest,Set.mem_iUnion,Set.mem_setOf]]
  exact isOpen_iUnion fun i ↦
    isOpen_lt ((eval_cont i.succ).comp continuous_subtype_val) continuous_const

theorem near_front (r : ℝ) :
    front (n+1) ⁻¹' nearRest (n+1) r = collar n r := by
  ext x
  change (∃ i : Fin (n+2),(face 0 x).val i.succ < r) ↔ ∃ i,x.val i < r
  simp only [face0]

def induced (h : valid (n+1) r) : C(rim n,rim n) where
  toFun x := ⟨clip h x.val,(rimSqueeze h).compress (rim_collar h.1 n x.prop)⟩
  continuous_toFun := ((clip h).continuous.comp continuous_subtype_val).subtype_mk _

def along (h : valid (n+1) r) : (ContinuousMap.id _).Homotopy (induced h) where
  toFun p := ⟨(straight (clip h)) (p.1,p.2.val),fixed_rim h _ _ p.2.prop⟩
  continuous_toFun := ((straight (clip h)).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left x := Subtype.ext ((straight _).apply_zero x.val)
  map_one_left x := Subtype.ext ((straight _).apply_one x.val)

def restSqueeze (h : valid (n+1) r) : Squeeze (rest n) (nearRest n r) where
  r := induced h
  path := along h
  stays := by
    rintro t x ⟨i,e⟩
    exact ⟨i,fixed_zero h t x.val _ e⟩
  compress := by
    rintro x ⟨i,e⟩
    exact ⟨i,clip_small h x.val i.succ e.le⟩

def reduce (h : valid (n+2) r) : Reduction (rim n) (rest (n+1)) (front (n+1)) where
  closed := (closed_horn (n+1)).preimage (inclusion _).continuous
  fibre := front_rest
  away := tailMap (n+1)
  section_eq := tail_right
  inverse_eq := tail_left
  V := nearRest (n+1) r
  opened := open_near _ _
  inside := by
    rintro x ⟨i,e⟩
    exact ⟨i,e.trans_lt h.1⟩
  L := { rimSqueeze (smaller h) with
    compress := by
      rw [near_front]
      exact (rimSqueeze (smaller h)).compress }
  R := restSqueeze h
  comm x := Subtype.ext (compatible h x)

theorem front_comparison (n : ℕ) :
    Compares (rim n) (rest (n+1)) (front (n+1)) n := by
  obtain ⟨r,h⟩ := threshold (n+2)
  exact (reduce h).compares n

end Horn

end Cell
end BUFM.Singular

end
end


-- AbsoluteGenerator
section



/-! # Passing from a disk relative to a point to its integral generator -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open Pair

theorem integral_iso {G : Type u} [AddCommGroup G] (v : G)
    (h : ∀ x : G, ∃! k : ℤ, x = k • v) : ∃ η : ℤ ≃+ G, η 1 = v := by
  let f : ℤ →+ G := { toFun := (fun k ↦ k • v), map_zero' := zero_smul _ _,
                         map_add' := fun x y ↦ add_smul x y _ }
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact (h (f a)).unique rfl hab
    intro z
    obtain ⟨k,e,_⟩ := h z
    exact ⟨k,e.symm⟩
  exact ⟨AddEquiv.ofBijective f hf,one_zsmul _⟩

theorem actual_generator (y : X) (a : Chain X (n+1)) (v : cycles X n)
    (ha : Generates {y} a) (hv : a - v.val ∈ supported {y} (n+1)) :
    ∃ η : ℤ ≃+ H X n, η 1 = cl n v := by
  apply integral_iso
  intro u
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) u
  have eq (k : ℤ) : z.val - k • a ∈ nulls {y} (n+1) ↔ cl n z = k • cl n v := by
    have he : z.val - k • a - (z.val - k • v.val) ∈ nulls {y} (n+1) := by
      rw [sub_sub_sub_cancel_left,← smul_sub,← neg_sub a]
      exact (nulls {y} _).zsmul_mem ((nulls {y} _).neg_mem (trivial_support hv)) _
    have h₀ := relative_eq he (z:=0)
    rw [sub_zero,sub_zero] at h₀
    rw [h₀]
    change (z - k • v).val ∈ nulls {y} (n+1) ↔ _
    rw [point_zero,map_sub,map_zsmul,sub_eq_zero]
  obtain ⟨k,hk,hu⟩ := ha.2 z.val (by
    rw [show boundary n z.val = 0 from z.prop]
    exact AddSubgroup.zero_mem _)
  exact ⟨k,(eq k).mp hk,fun j hj ↦ hu j ((eq j).mpr hj)⟩

theorem quotient_class (n : ℕ)
    (h : Generates (QuotientCell.pt n) (of (collapse n))) : SphereClass n := by
  apply actual_generator (QuotientCell.base n) (of (collapse n))
    (doublet (collapse n) (tip n) (edge_constant n)) h
  change of (collapse n) - (of (collapse n) - of (tip n)) ∈ _
  rw [sub_sub_cancel]
  exact support_of (fun _ ↦ rfl)

end Cell
end BUFM.Singular

end
end


-- SimplexGenerator
section





/-! # The integral generator of every simplex relative to its whole boundary -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
open Pair Pair.Coordinate QuotientCell
namespace Horn

theorem subtract_front (b : Chain (rim 0) 0) :
    b - count b • of (front 0) ∈ supported (rest 0) 0 := by
  induction b using FreeAbelianGroup.induction_on with
  | C0 => rw [map_zero,zero_smul,sub_zero]; exact AddSubgroup.zero_mem _
  | C1 s =>
    rcases either_side s with hs|hs
    · rw [count_of,if_pos hs,zero_smul,sub_zero]
      exact support_of hs
    have e : s = front 0 := ContinuousMap.ext fun x ↦ only_front _ (hs x) x
    rw [count_out _ hs,one_zsmul,e,sub_self]
    exact AddSubgroup.zero_mem _
  | Cn a h =>
    rw [map_neg,neg_smul,neg_sub_neg,← neg_sub]
    exact (supported _ _).neg_mem h
  | Cp a b ha hb =>
    rw [map_add,add_smul,add_sub_add_comm]
    exact (supported _ _).add_mem ha hb

theorem endpoint (b : Chain (rim 0) 0) :
    ∃! k : ℤ, b - k • of (front 0) ∈ nulls (rest 0) 0 := by
  refine ⟨count b,trivial_support (subtract_front b),?_⟩
  intro k hk
  have e := count_null hk
  rw [map_sub,map_zsmul,count_out _ front_out,smul_eq_mul,mul_one,sub_eq_zero] at e
  exact e.symm

theorem simplex_class (n : ℕ) : Generates (rim n) (topCell (n+1)) := by
  induction n with
  | zero =>
    refine ⟨rim_top 0,?_⟩
    intro c hc
    obtain ⟨b,e⟩ := hc
    obtain ⟨k,hk,hu⟩ := endpoint b
    exact ⟨k,(reduction_test e k).mpr hk,fun j hj ↦ hu j ((reduction_test e j).mp hj)⟩
  | succ n ih =>
    refine ⟨rim_top (n+1),?_⟩
    intro c hc
    obtain ⟨b,e⟩ := hc
    have z : boundary n b ∈ supported (rest (n+1)) n := by
      rw [support_bdy e]
      exact AddSubgroup.zero_mem _
    have g := (front_comparison n).transfer ih
    have eg : chains (n+1) (front (n+1)) (topCell (n+1)) = of (front (n+1)) := by
      rw [topCell,chains_simplex]
      rfl
    rw [eg] at g
    obtain ⟨k,hk,hu⟩ := g.2 b z
    exact ⟨k,(reduction_test e k).mpr hk,fun j hj ↦ hu j ((reduction_test e j).mp hj)⟩

theorem sphere_class (n : ℕ) : SphereClass n := by
  have g := (to_point n).transfer (simplex_class n)
  have e : chains (n+1) (collapse n) (topCell (n+1)) = of (collapse n) := by
    rw [topCell,chains_simplex]
    rfl
  rw [e] at g
  exact quotient_class n g

#print axioms sphere_class

end Horn

end Cell
end BUFM.Singular

end
end


-- TubeGenerator
section




/-! # An integral functional evaluating to one on the transverse disk -/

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
variable {X : Type v} [TopologicalSpace X] {U : Set X} {n : ℕ}
namespace NormalChart
open Tube
variable (P : NormalChart E U n)

def sectionDisk : C(Simplex (n+1),Fibre E P.radius) :=
  (Tangent.atPole P.pos P.unit P.pole).comp P.patch.param

theorem section_edge : HasBoundaryIn (Tube.edge E P.radius) P.sectionDisk :=
  fun x h ↦ Tangent.rim P.pos P.unit _ _ ((P.patch.rim x).mp h)

theorem section_turn :
    P.patch.Sweeps (axis.comp ((signed P.pos P.unit).comp P.sectionDisk)) := by
  intro x
  rw [ContinuousMap.comp_apply,ContinuousMap.comp_apply,Tube.projection]
  exact Tangent.half_turn P.pos P.unit _ _ (P.patch.positive x)

theorem section_primitive :
    ∃ φ : Relative (Tube.edge E P.radius) n →+ ℤ, φ (diskClass _ P.section_edge) = 1 := by
  let t := signed (E:=E) P.pos P.unit
  let s := P.sectionDisk
  have e : Fixed (Tube.edge E P.radius) t := fixed_edge P.pos P.unit
  have h : SameBoundary (t.comp s) s := fun x hx ↦ e _ (P.section_edge x hx)
  have h' : ∀ x, (axis.comp s) x = P.pole :=
    fun x ↦ Tangent.fixed P.pos P.unit _ _
  have q : Collapses (axis.comp (t.comp s)) P.pole := P.patch.collapses P.section_turn
  obtain ⟨η,hη⟩ := Cell.Horn.sphere_class n
  let b := η.trans (identify n q.homeo)
  refine ⟨b.symm.toAddMonoidHom.comp ((push n axis).comp (e.variation n)),?_⟩
  change b.symm (push n axis (e.variation n (diskClass s P.section_edge))) = 1
  apply b.symm_apply_eq.mpr
  change push n axis (e.variation n (proj _ _ ⟨FreeAbelianGroup.of s,edge_support P.section_edge⟩)) = identify n q.homeo (η 1)
  rw [hη,q.image_class (h.image axis) h',e.relative]
  rw [← push_doublet h axis]
  apply congrArg (push n axis)
  apply congrArg (cl n)
  apply Subtype.ext
  change chains _ t (FreeAbelianGroup.of s) - FreeAbelianGroup.of s =
    FreeAbelianGroup.of (t.comp s) - FreeAbelianGroup.of s
  rw [chains_simplex]

end NormalChart

end Pair

end BUFM.Singular

end
end


-- HornRetraction
section



/-! # Relative homology of a simplex and a horn in arbitrary degrees -/
noncomputable section
namespace BUFM.Singular.Cell.Horn
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w
open FreeAbelianGroup Pair Pair.Coordinate QuotientCell Slice
variable {n d : ℕ}

def toHorn (n : ℕ) : PullsTo (horn n) where
  last := ContinuousMap.const _ (point (n+1) 0)
  path := straight _
  ends _ := vertex_mem n
  stays := by
    rintro t x ⟨i,hi⟩
    refine ⟨i,?_⟩
    change (1-t.val)*x.val i.succ+t.val*(point (n+1) 0).val i.succ = 0
    simp [point,Pi.single_apply,hi]

theorem to_rest (n : ℕ) :
    Set.MapsTo (front (n+1)) (horn n) (rest (n+1)) :=
  (front_comparison n).respects.mono_left (sub_rim n)

theorem rest_zero_of (s : C(Simplex 0,rim (n+1))) :
    of s ∈ nulls (rest (n+1)) 0 := by
  let x := point 0 0
  have const (y : Simplex 0) : y = x :=
    Subtype.ext (funext fun i ↦ (zero_coord _ i).trans (zero_coord _ i).symm)
  by_cases h : s x ∈ rest (n+1)
  · exact trivial_support (support_of fun y ↦ (const y).symm ▸ h)
  let t := ContinuousMap.const (Simplex 0) (tailMap (n+1) ⟨s x,h⟩)
  have ht := nulls_maps (to_rest n) ((toHorn n).null_zero (of t))
  have e : (front (n+1)).comp t = s := by
    apply ContinuousMap.ext
    intro y
    rw [const y]
    exact tail_right ⟨s x,h⟩
  rwa [chains_simplex,e] at ht

theorem rest_zero (b : Chain (rim (n+1)) 0) : b ∈ nulls (rest (n+1)) 0 := by
  induction b using FreeAbelianGroup.induction_on with
  | C0 => exact AddSubgroup.zero_mem _
  | C1 s => exact rest_zero_of s
  | Cn a h => exact (nulls _ _).neg_mem h
  | Cp a b ha hb => exact (nulls _ _).add_mem ha hb

end BUFM.Singular.Cell.Horn
end

end


-- LowerSimplex
section


/-! # Integral vanishing below the dimension of a simplex relative to its boundary -/
noncomputable section
namespace BUFM.Singular.Cell.Horn
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w
open FreeAbelianGroup Pair Pair.Coordinate QuotientCell Slice
variable {n d : ℕ}

theorem lower_simplex (hd : d < n) (a : Chain (Simplex (n+1)) (d+1))
    (ha : boundary d a ∈ supported (rim n) d) : a ∈ nulls (rim n) (d+1) := by
  induction d generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨b,e⟩ := ha
      have t : boundary 0 a - chains 0 (inclusion (rim (n+1))) b ∈ supported (horn (n+1)) 0 := by
        rw [e,sub_self]
        exact AddSubgroup.zero_mem _
      exact (connecting (sub_rim _) (fun c hc ↦ (toHorn _).null_pos hc) t).mpr (rest_zero b)
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨b,e⟩ := ha
      have t : boundary (d+1) a - chains (d+1) (inclusion (rim (n+1))) b ∈
          supported (horn (n+1)) (d+1) := by
        rw [e,sub_self]
        exact AddSubgroup.zero_mem _
      apply (connecting (sub_rim _) (fun c hc ↦ (toHorn _).null_pos hc) t).mpr
      have hb : boundary d b ∈ supported (rest (n+1)) d := by
        rw [support_bdy e]
        exact AddSubgroup.zero_mem _
      obtain ⟨r,h⟩ := threshold (n+2)
      have g := (reduce h).compares d
      obtain ⟨c,hc,he⟩ := g.onto b hb
      have hx := (nulls (rest (n+1)) _).sub_mem
        (nulls_maps g.respects (ih (by omega) c hc)) he
      rwa [sub_sub_cancel] at hx

theorem lower_model (hd : d < n) (x : H (Model n) d) : x = 0 := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries (Model n) d) x
  apply (point_zero (base n) z).mp
  obtain ⟨r,hr⟩ := threshold (n+1)
  have g := (quotientReduction (rimSqueeze hr) (closed_rim n)
    (rim_collar hr.1 n) (open_collar n r)).compares d
  obtain ⟨c,hc,he⟩ := g.onto z.val (by
    rw [show boundary d z.val = 0 from z.prop]
    exact AddSubgroup.zero_mem _)
  have hx := (nulls (pt n) _).sub_mem (nulls_maps g.respects (lower_simplex hd c hc)) he
  rw [sub_sub_cancel] at hx
  exact hx

end BUFM.Singular.Cell.Horn
end

end


-- GluedRetraction
section



/-! # Change of support from the closed tube to the vanishing sphere -/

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
variable {X : Type v} [TopologicalSpace X] {U : Set X} {n : ℕ}
namespace NormalChart
open Tube
variable (P : NormalChart E U n)
open unitInterval

theorem continuous_expand (hU : IsClosed U) (hP : P.ExactEdge) :
    Continuous (fun p : I × P.outside ↦ P.expand p.1 p.2) := by
  let b := fun q : I × P.outside ↦ q.2.val
  have hb : Continuous b := continuous_snd.subtype_val
  have hs : ContinuousOn (fun p : I × P.outside ↦ P.expand p.1 p.2)
      (b ⁻¹' (interior U)ᶜ) :=
    continuous_snd.continuousOn.congr (fun q h ↦ P.expand_constant hP _ _ h)
  have h := ContinuousOn.union_isClosed (hU.preimage hb)
    (isOpen_interior.isClosed_compl.preimage hb) P.expand_on hs
  have hv : b ⁻¹' U ∪ b ⁻¹' (interior U)ᶜ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    change b q ∈ U ∨ b q ∉ interior U
    exact or_iff_not_imp_right.mpr (fun h ↦ interior_subset (not_not.mp h))
  rw [hv,← continuous_iff_continuousOn_univ] at h
  exact h

def towards_edge (hU : IsClosed U) (hP : P.ExactEdge) :
    Cell.PullsTo (inclusion P.outside ⁻¹' (interior U)ᶜ) :=
  Cell.PullsTo.fromPath P.expand (P.continuous_expand hU hP) P.expand_zero
    P.expand_one (P.expand_constant hP)

theorem compare_outside (hU : IsClosed U) (hP : P.ExactEdge) :
    Cell.Compares (interior U)ᶜ P.outside (ContinuousMap.id X) n :=
  (P.towards_edge hU hP).compare_subspace (P.complement hP) n

end NormalChart

end Pair

end BUFM.Singular

end
end


-- PrimitiveNormal
section



/-! # The normal disk is primitive with integral coefficients -/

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
variable {X : Type v} [TopologicalSpace X] {U : Set X} {n : ℕ}
namespace NormalChart
open Tube
variable (P : NormalChart E U n)

theorem disk_primitive (hU : IsClosed U) (hP : P.ExactEdge) :
    ∃ φ : Relative (interior U)ᶜ n →+ ℤ, φ P.normal = 1 := by
  let L := compare_edge (E:=E) P.pos n
  let M := P.compare_disk hU hP
  let R := P.compare_outside hU hP
  have b : HasBoundaryIn (puncture E P.radius) P.sectionDisk :=
    fun x hx ↦ edge_in P.pos (P.section_edge x hx)
  have c : HasBoundaryIn P.outside (P.into.comp P.sectionDisk) :=
    fun x hx ↦ (P.test _).mpr (b x hx)
  have e : L.carry (diskClass P.sectionDisk P.section_edge) = diskClass _ b :=
    L.carry_id_disk P.section_edge b
  have g : M.carry (diskClass _ b) = diskClass _ c := M.carry_disk b c
  have t : R.carry P.normal = diskClass _ c :=
    R.carry_id_disk P.at_boundary c
  obtain ⟨q,hq⟩ := P.section_primitive
  refine ⟨q.comp (L.carry.symm.toAddMonoidHom.comp
    (M.carry.symm.toAddMonoidHom.comp R.carry.toAddMonoidHom)),?_⟩
  change q (L.carry.symm (M.carry.symm (R.carry P.normal))) = 1
  rw [t,← g,M.carry.symm_apply_apply,← e,L.carry.symm_apply_apply,hq]

theorem disk_unit (hU : IsClosed U) (hP : P.ExactEdge)
    (τ : Relative (interior U)ᶜ n ≃+ ℤ) :
    τ P.normal = 1 ∨ τ P.normal = -1 := by
  obtain ⟨q,hq⟩ := P.disk_primitive hU hP
  have e : τ P.normal * q (τ.symm 1) = 1 := by
    calc
      _ = q (τ.symm (τ P.normal • (1:ℤ))) := by rw [map_zsmul,map_zsmul,smul_eq_mul]
      _ = 1 := by rw [smul_eq_mul,mul_one,τ.symm_apply_apply,hq]
  exact Int.isUnit_iff.mp (isUnit_of_mul_eq_one _ _ e)

theorem from_support (hU : IsClosed U) (hP : P.ExactEdge)
    (σ : Relative P.outside n ≃+ ℤ) :
    ∃ τ : Relative (interior U)ᶜ n ≃+ ℤ, (τ P.normal = 1 ∨ τ P.normal = -1) ∧
      ∀ x : H X n, τ (Pair.restrict (interior U)ᶜ n x) = σ (Pair.restrict P.outside n x) := by
  let R := P.compare_outside hU hP
  refine ⟨R.carry.trans σ,P.disk_unit hU hP _,fun x ↦ ?_⟩
  exact congrArg σ (R.carry_id_restrict x)

end NormalChart

end Pair

end BUFM.Singular

end
end


-- OneLiftDensity
section



/-! # Chebotarev with one lift at each prime for class functions -/
noncomputable section
namespace BUFM.Primes
open Marked Set
universe u v
set_option maxHeartbeats 1800000
variable {K : Type u} [Field K] [NumberField K] {E : Type v} [TopologicalSpace E] [T2Space E]

def atOne (T : Frobenius K → Prop) : Prop :=
  ∃ S : Set (Place K), S.Finite ∧ ∀ v ∉ S, ∃ z : Frobenius K, z.v = v ∧ T z

theorem Chebotarev.oneLift (C : Chebotarev K) {T : Frobenius K → Prop} (H : atOne T)
    {V : Set (GK K)} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ (z : Frobenius K) (s : GK K), T z ∧ s * z.φ⁻¹ * s⁻¹ ∈ V := by
  haveI := Reduction.compact_galois (K := K)
  haveI : TotallyDisconnectedSpace (GK K) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  obtain ⟨S,hS,h⟩ := H
  obtain ⟨x,hx⟩ := hne
  obtain ⟨N,hN⟩ := separates hV hx
  haveI := Subgroup.quotient_finite_of_isOpen N.toSubgroup N.toOpenSubgroup.isOpen'
  let q := QuotientGroup.mk' N.toSubgroup
  obtain ⟨t,ht,_,hu,he⟩ := C.at_element q (lc_quot N.toOpenSubgroup.isOpen') x⁻¹ hS (Set.finite_empty)
  obtain ⟨z,hv,hz⟩ := h t.v ht
  obtain ⟨s,hs⟩ := hu.conjugatingFrob hv
  refine ⟨z,s,hz,hN _ ?_⟩
  change q _ = q x
  rw [map_mul,map_mul,map_inv q s,hs,map_inv,he,map_inv,inv_inv]

theorem Chebotarev.class_eq (C : Chebotarev K) {f g : GK K → E}
    (hf : Continuous f) (hg : Continuous g)
    (uf : ∀ s x, f (s * x * s⁻¹) = f x)
    (ug : ∀ s x, g (s * x * s⁻¹) = g x)
    (h : atOne fun z : Frobenius K ↦ f z.φ⁻¹ = g z.φ⁻¹) :
    ∀ x, f x = g x := by
  intro x
  by_contra hx
  obtain ⟨z,s,he,hg'⟩ := C.oneLift h (isClosed_eq hf hg).isOpen_compl ⟨x,hx⟩
  exact hg' ((uf s _).trans (he.trans (ug s _).symm))

end BUFM.Primes
end

end
