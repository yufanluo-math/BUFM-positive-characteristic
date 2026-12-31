import SingularPrism
import CoreBatch00595
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Covering
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Analysis.Complex.Basic


-- SingularChains
section




/-! # Positive degree singular homology with integer coefficients -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n : ℕ}

abbrev Chain (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  FreeAbelianGroup C(Simplex n,X)

open FreeAbelianGroup

def sign (i : ℕ) := (-1:ℤ)^i

theorem sign_succ (i : ℕ) : sign (i+1) = -sign i := by
  rw [sign,sign,pow_succ,mul_neg_one]

theorem sign_sq (i : ℕ) : sign i * sign i = 1 := by
  rw [sign,← mul_pow,neg_mul_neg,one_mul,one_pow]

def boundary (n : ℕ) : Chain X (n+1) →+ Chain X n :=
  FreeAbelianGroup.lift fun a ↦ ∑ i : Fin (n+2),sign i.val • of (a.comp (face i))

def chains (n : ℕ) (f : C(X,Y)) : Chain X n →+ Chain Y n :=
  FreeAbelianGroup.map (fun a ↦ f.comp a)

theorem boundary_simplex (s : C(Simplex (n+1),X)) :
    boundary n (of s) = ∑ i : Fin (n+2),sign i.val • of (s.comp (face i)) :=
  FreeAbelianGroup.lift.of _ s

theorem chains_simplex (f : C(X,Y)) (s : C(Simplex n,X)) :
    chains n f (of s) = of (f.comp s) := rfl

theorem chains_id (c : Chain X n) : chains n (ContinuousMap.id X) c = c :=
  FreeAbelianGroup.map_id_apply c

theorem chains_comp (f : C(X,Y)) (g : C(Y,Z)) (c : Chain X n) :
    chains n (g.comp f) c = chains n g (chains n f c) :=
  FreeAbelianGroup.map_comp_apply (f:=fun a ↦ f.comp a) (g:=fun a ↦ g.comp a) c

theorem natural (f : C(X,Y)) (c : Chain X (n+1)) :
    boundary n (chains (n+1) f c) = chains n f (boundary n c) := by
  have h : (boundary n).comp (chains (n+1) f) = (chains n f).comp (boundary n) := by
    apply FreeAbelianGroup.lift.ext
    intro s
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,chains_simplex,boundary_simplex,
      boundary_simplex,map_sum]
    exact sum_congr rfl fun i _ ↦ (map_zsmul (chains n f) (sign i.val) (of (s.comp (face i)))).symm
  exact DFunLike.congr_fun h c

theorem square (c : Chain X (n+2)) : boundary n (boundary (n+1) c) = 0 := by
  have h : (boundary n).comp (boundary (X:=X) (n+1)) = 0 := by
    apply FreeAbelianGroup.lift.ext
    intro s
    rw [AddMonoidHom.comp_apply,boundary_simplex,map_sum,AddMonoidHom.zero_apply]
    simp only [map_zsmul,boundary_simplex,Finset.smul_sum]
    rw [sum_comm]
    apply cancel_pairs
    intro i j hij
    change sign i.val • sign j.val • of ((s.comp (face i.castSucc)).comp (face j)) =
      -(sign (j.val+1) • sign i.val • of ((s.comp (face j.succ)).comp (face i)))
    rw [ContinuousMap.comp_assoc,ContinuousMap.comp_assoc,face_pair i j hij,
      sign_succ,neg_smul,neg_neg,smul_comm]
  exact DFunLike.congr_fun h c

def cycles (X : Type u) [TopologicalSpace X] (n : ℕ) : AddSubgroup (Chain X (n+1)) :=
  (boundary n).ker

def fill (n : ℕ) : Chain X (n+2) →+ cycles X n :=
  (boundary (n+1)).codRestrict _ (fun c ↦ square c)

def boundaries (X : Type u) [TopologicalSpace X] (n : ℕ) : AddSubgroup (cycles X n) :=
  (fill n).range

end BUFM.Singular

end
end


-- SingularHomotopy
section


/-! # The singular chain homotopy from the prism -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n : ℕ}

open FreeAbelianGroup
variable {f g : C(X,Y)} (h : f.Homotopy g)

def track {d : ℕ} (s : C(Simplex d,X)) : C(unitInterval × Simplex d,Y) :=
  ⟨fun p ↦ h (p.1,s p.2),h.continuous.comp (continuous_fst.prodMk (s.continuous.comp continuous_snd))⟩

theorem track_face (s : C(Simplex (n+1),X)) (i : Fin (n+2)) :
    track h (s.comp (face i)) = (track h s).comp (liftFace i) := rfl

theorem track_start (s : C(Simplex n,X)) : (track h s).comp (slice n 0) = g.comp s := by
  apply ContinuousMap.ext
  intro x
  rw [ContinuousMap.comp_apply,start_slice]
  exact h.apply_one _

theorem track_end (s : C(Simplex n,X)) : (track h s).comp (slice n (n+1)) = f.comp s := by
  apply ContinuousMap.ext
  intro x
  rw [ContinuousMap.comp_apply,end_slice]
  exact h.apply_zero _

def cylinder (d : ℕ) : Chain X d →+ Chain Y (d+1) :=
  FreeAbelianGroup.lift fun a ↦ ∑ i : Fin (d+1), sign i.val • of ((track h a).comp (prism i))

theorem cylinder_simplex (s : C(Simplex n,X)) :
    cylinder h n (of s) = ∑ i : Fin (n+1),sign i.val • of ((track h s).comp (prism i)) :=
  FreeAbelianGroup.lift.of _ _

theorem through_prism (s : C(Simplex (n+1),X)) :
    boundary (n+1) (cylinder h (n+1) (of s)) + cylinder h n (boundary n (of s)) =
      chains (n+1) g (of s) - chains (n+1) f (of s) := by
  simp only [cylinder_simplex,boundary_simplex,chains_simplex,map_sum,map_zsmul,Finset.smul_sum,
    track_face]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun j i ↦
    sign (j : Fin (n+2)).val • sign (i : Fin (n+1)).val •
    of (((track h s).comp (liftFace j)).comp (prism i)))]
  rw [← track_start h s,← track_end h s]
  apply prism_total (D:=fun k ↦ of ((track h s).comp (slice (n+1) k)))
  · intro i
    rw [ContinuousMap.comp_assoc,left_slice,Fin.coe_castSucc,← mul_smul,sign_sq,one_smul]
  · intro i
    rw [ContinuousMap.comp_assoc,right_slice,Fin.val_succ,sign_succ,neg_smul,smul_neg,
      ← mul_smul,sign_sq,one_smul]
  · intro a j hle
    rw [ContinuousMap.comp_assoc,ContinuousMap.comp_assoc,left_side _ _ hle,Fin.coe_castSucc,
      Fin.val_succ,sign_succ,neg_smul,smul_comm]
  intro a j hlt
  rw [ContinuousMap.comp_assoc,ContinuousMap.comp_assoc,right_side _ _ hlt,Fin.coe_castSucc,
    Fin.val_succ,sign_succ,neg_smul,smul_neg,smul_comm]

theorem prism_identity (c : Chain X (n+1)) :
    boundary (n+1) (cylinder h (n+1) c) + cylinder h n (boundary n c) =
      chains (n+1) g c - chains (n+1) f c := by
  have e : (boundary (n+1)).comp (cylinder h (n+1)) +
      (cylinder h n).comp (boundary n) = chains (n+1) g - chains (n+1) f :=
    FreeAbelianGroup.lift.ext _ _ (through_prism h)
  exact DFunLike.congr_fun e c

end BUFM.Singular

end
end


-- SingularHomology
section



/-! # The positive singular homology functor and homotopy invariance -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n : ℕ}

def pushCycle (n : ℕ) (f : C(X,Y)) : cycles X n →+ cycles Y n :=
  ((chains (n+1) f).comp (cycles X n).subtype).codRestrict _ (by
    intro c
    change boundary n (chains (n+1) f c.val) = 0
    have hc : boundary n c.val = 0 := c.property
    rw [natural,hc,map_zero])

theorem pushBoundary (n : ℕ) (f : C(X,Y)) :
    boundaries X n ≤ (boundaries Y n).comap (pushCycle n f) := by
  rintro _ ⟨c,rfl⟩
  exact ⟨chains _ f c,Subtype.ext (natural f c)⟩

/-- The index n denotes degree n+1, so the zero-dimensional edge of
the ordinary complex never enters the argument. -/
abbrev H (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  (cycles X n) ⧸ (boundaries X n)

def cl (n : ℕ) : cycles X n →+ H X n := QuotientAddGroup.mk' _

def push (n : ℕ) (f : C(X,Y)) : H X n →+ H Y n :=
  QuotientAddGroup.map _ _ _ (pushBoundary n f)

theorem push_mk (f : C(X,Y)) (c : cycles X n) :
    push n f (cl n c) = cl n (pushCycle n f c) := rfl

theorem push_id (c : H X n) : push n (ContinuousMap.id X) c = c := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) c
  exact congrArg (cl n) (show pushCycle n (ContinuousMap.id X) x = x from
    Subtype.ext (chains_id _))

theorem push_comp (g : C(Y,Z)) (f : C(X,Y)) (c : H X n) :
    push n (g.comp f) c = push n g (push n f c) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) c
  have he : pushCycle n (g.comp f) x = pushCycle n g (pushCycle n f x) :=
    Subtype.ext (chains_comp f g x.val)
  exact congrArg (cl n) he

theorem push_homotopic {f g : C(X,Y)} (h : f.Homotopic g) (c : H X n) :
    push n f c = push n g c := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) c
  obtain ⟨h⟩ := h
  change QuotientAddGroup.mk' (boundaries Y n) (pushCycle n f x) =
    QuotientAddGroup.mk' (boundaries Y n) (pushCycle n g x)
  refine (QuotientAddGroup.mk'_eq_mk' _).mpr ⟨fill n (cylinder h (n+1) x.val),⟨_,rfl⟩,?_⟩
  have hx : boundary n x.val = 0 := x.property
  have he := prism_identity h x.val
  rw [hx,map_zero,add_zero] at he
  apply Subtype.ext
  change chains (n+1) f x.val + boundary (n+1) (cylinder h (n+1) x.val) =
    chains (n+1) g x.val
  rw [he,add_sub_cancel]

end BUFM.Singular

end
end


-- RelativeHomology
section


/-! # Positive-degree singular homology of a pair -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w

variable {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ}
namespace Pair
variable {A : Set X} {f : C(X,X)}

def inclusion (U : Set X) : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩

def supported (A : Set X) (n : ℕ) : AddSubgroup (Chain X n) :=
  (chains n (inclusion A)).range

def Z (A : Set X) (n : ℕ) : AddSubgroup (Chain X (n+1)) :=
  (supported A n).comap (boundary n)

def B (A : Set X) (n : ℕ) : AddSubgroup (Z A n) :=
  ((boundary (X:=X) (n+1)).range ⊔ supported A (n+1)).comap (Z A n).subtype

abbrev Relative (A : Set X) (n : ℕ) := (Z A n) ⧸ B A n

def proj (A : Set X) (n : ℕ) : Z A n →+ Relative A n := QuotientAddGroup.mk' _

def incl (A : Set X) (n : ℕ) : cycles X n →+ Z A n :=
  (cycles X n).subtype.codRestrict _ fun z ↦ by
    change boundary n z.val ∈ supported A n
    rw [show boundary n z.val = 0 from z.prop]
    exact (supported A n).zero_mem

theorem incl_boundary (A : Set X) (n : ℕ) :
    boundaries X n ≤ (B A n).comap (incl A n) := by
  rintro _ ⟨v,rfl⟩
  exact AddSubgroup.mem_sup_left (show boundary (n+1) v ∈ (boundary (n+1)).range from ⟨v,rfl⟩)

def restrict (A : Set X) (n : ℕ) : H X n →+ Relative A n :=
  QuotientAddGroup.map _ _ _ (incl_boundary A n)

theorem restrict_mk (z : cycles X n) :
    restrict A n (cl n z) = proj A n (incl A n z) := rfl

def Fixed (A : Set X) (f : C(X,X)) := ∀ x ∈ A, f x = x

theorem Fixed.on_supported (h : Fixed A f) {x : Chain X n} (hx : x ∈ supported A n) :
    chains n f x = x := by
  obtain ⟨z,rfl⟩ := hx
  have he : f.comp (inclusion A) = inclusion A :=
    ContinuousMap.ext (fun a ↦ h _ a.prop)
  rw [←chains_comp,he]

theorem Fixed.cycle (h : Fixed A f) (x : Z A n) :
    chains (n+1) f x.val - x.val ∈ cycles X n := by
  change boundary n _ = 0
  rw [map_sub,natural,h.on_supported x.prop,sub_self]

end Pair

end BUFM.Singular

end
end


-- RelativeVariation
section


/-! # Variation of an absolute cycle depends only on its relative class -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w

variable {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ}
namespace Pair
variable {A : Set X} {f : C(X,X)}

namespace Fixed
variable (h : Fixed A f)

def displacement (h : Fixed A f) (n : ℕ) : Z A n →+ cycles X n :=
  ((chains (n+1) f - AddMonoidHom.id _).comp (Z A n).subtype).codRestrict _ h.cycle

theorem descends (n : ℕ) : B A n ≤ (boundaries X n).comap (h.displacement n) := by
  intro x hx
  change x.val ∈ (boundary (n+1)).range ⊔ supported A (n+1) at hx
  obtain ⟨_,⟨c,rfl⟩,z,hz,e⟩ := AddSubgroup.mem_sup.mp hx
  refine ⟨chains _ f c - c,Subtype.ext ?_⟩
  change boundary (n+1) (chains _ f c - c) = chains _ f x.val - x.val
  rw [←e,map_sub,natural,map_add,h.on_supported hz,add_sub_add_right_eq_sub]

def variation (h : Fixed A f) (n : ℕ) : Relative A n →+ H X n :=
  QuotientAddGroup.map _ _ _ (h.descends n)

theorem relative (x : Z A n) :
    h.variation n (proj A n x) = cl n (h.displacement n x) := rfl

theorem absolute (x : H X n) :
    h.variation n (restrict A n x) = push n f x - x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) x
  change h.variation n (restrict A n (cl n z)) = push n f (cl n z) - cl n z
  rw [restrict_mk,h.relative,push_mk,← map_sub]
  rfl

theorem formula {x y : H X n} {z : Relative A n} {a b : ℤ}
    (e : restrict A n x = a • z) (d : h.variation n z = b • y) :
    push n f x = x + (b*a) • y := by
  have w := h.absolute x
  rw [e,map_zsmul,d,←mul_smul,mul_comm] at w
  exact (sub_eq_iff_eq_add.mp w.symm).trans (add_comm _ _)
end Fixed

end Pair

end BUFM.Singular

end
end


-- RelativeDisk
section



/-! # A disk with boundary fixed by monodromy -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w

variable {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ}
namespace Pair
variable {A : Set X} {f : C(X,X)}

open FreeAbelianGroup

def Rim (x : Simplex (n+1)) := ∃ i : Fin (n+2), ∃ t : Simplex n, face i t = x

def HasBoundaryIn (A : Set X) (g : C(Simplex (n+1),X)) := ∀ x, Rim x → g x ∈ A

theorem edge_support {g : C(Simplex (n+1),X)} (h : HasBoundaryIn A g) :
    boundary n (of g) ∈ supported A n := by
  rw [boundary_simplex]
  apply sum_mem
  intro i _
  apply AddSubgroup.zsmul_mem
  let s : C(Simplex n,A) := ⟨fun x ↦ ⟨g (face i x),h _ ⟨i,x,rfl⟩⟩,
    (g.continuous.comp (face i).continuous).subtype_mk _⟩
  exact ⟨of s,rfl⟩

def diskClass (g : C(Simplex (n+1),X)) (h : HasBoundaryIn A g) : Relative A n :=
  proj A n ⟨of g,edge_support h⟩

def SameBoundary (c d : C(Simplex (n+1),Y)) := ∀ x, Rim x → c x = d x

theorem SameBoundary.edge {c d : C(Simplex (n+1),Y)} (h : SameBoundary c d) :
    boundary n (of c) = boundary n (of d) := by
  rw [boundary_simplex,boundary_simplex]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show c.comp (face i) = d.comp (face i) from
      ContinuousMap.ext (fun x ↦ h _ ⟨i,x,rfl⟩)]

def doublet (c d : C(Simplex (n+1),Y)) (h : SameBoundary c d) : cycles Y n :=
  ⟨of c - of d,show boundary n (of c - of d) = 0 by rw [map_sub,h.edge,sub_self]⟩

theorem SameBoundary.image {c d : C(Simplex (n+1),Y)} (h : SameBoundary c d)
    (k : C(Y,X)) : SameBoundary (k.comp c) (k.comp d) :=
  fun x hx ↦ congrArg k (h x hx)

theorem push_doublet {c d : C(Simplex (n+1),Y)} (h : SameBoundary c d) (i : C(Y,X)) :
    push n i (cl n (doublet c d h)) =
      cl n (doublet (i.comp c) (i.comp d) (h.image i)) := by
  rw [push_mk]
  apply congrArg (cl n)
  apply Subtype.ext
  change chains _ i (of c - of d) = _
  rw [map_sub]
  rfl

theorem Fixed.evaluate (h : Fixed A f) {c d : C(Simplex (n+1),Y)}
    {i : C(Y,X)} (hc : SameBoundary c d)
    (he : f.comp (i.comp d) = i.comp c) (ha : HasBoundaryIn A (i.comp d)) :
    h.variation n (diskClass (i.comp d) ha) = push n i (cl n (doublet c d hc)) := by
  rw [diskClass,h.relative,push_doublet]
  apply congrArg (cl n)
  apply Subtype.ext
  change chains _ f (of (i.comp d)) - of (i.comp d) = of (i.comp c) - of (i.comp d)
  rw [chains_simplex,he]

end Pair

end BUFM.Singular

end
end


-- SimplexCollapse
section




/-! # The integral sphere class from the boundary quotient of one simplex -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w

variable {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ}
namespace Pair
variable {A : Set X} {f : C(X,X)}

def edgePoint (n : ℕ) : Simplex (n+1) :=
  face 0 ⟨_,single_mem_stdSimplex ℝ (0 : Fin (n+1))⟩

theorem edgePoint_mem (n : ℕ) : Rim (edgePoint n) := ⟨0,_,rfl⟩

def rimRel (x y : Simplex (n+1)) := Rim x ∧ Rim y

abbrev Model (n : ℕ) := Quot (rimRel (n:=n))

def collapse (n : ℕ) : C(Simplex (n+1),Model n) :=
  ⟨Quot.mk _,continuous_quot_mk⟩

def tip (n : ℕ) : C(Simplex (n+1),Model n) :=
  ContinuousMap.const _ (collapse n (edgePoint n))

theorem edge_constant (n : ℕ) : SameBoundary (collapse n) (tip n) :=
  fun _ hx ↦ Quot.sound ⟨hx,edgePoint_mem n⟩

def fundamental (n : ℕ) := cl n (doublet (collapse n) (tip n) (edge_constant n))

/-- The textbook positive-degree homology calculation for the oriented
simplex with its entire boundary identified to a point. -/
def SphereClass (n : ℕ) := ∃ η : ℤ ≃+ H (Model n) n, η 1 = fundamental n

structure Collapses (g : C(Simplex (n+1),X)) (s : X) : Prop where
  boundary : ∀ x, Rim x → g x = s
  onto : Function.Surjective g
  separates : ∀ x y, g x = g y → x = y ∨ Rim x ∧ Rim y

namespace Collapses
variable {s : X} {g : C(Simplex (n+1),X)} (h : Collapses g s)

def factor (h : Collapses g s) : Model n → X :=
  Quot.lift g (fun _ _ hxy ↦ (h.boundary _ hxy.1).trans (h.boundary _ hxy.2).symm)

theorem bijective : Function.Bijective h.factor := by
  constructor
  · intro x y
    refine Quot.inductionOn x (fun a ↦ ?_)
    refine Quot.inductionOn y (fun b ↦ ?_)
    intro e
    rcases h.separates a b e with rfl|hr
    · rfl
    exact Quot.sound hr
  intro x
  obtain ⟨a,ha⟩ := h.onto x
  exact ⟨collapse n a,ha⟩

def homeo [T2Space X] (h : Collapses g s) : Model n ≃ₜ X := by
  let e := Equiv.ofBijective _ h.bijective
  have he : Continuous e := continuous_quot_lift _ g.continuous
  exact Continuous.homeoOfEquivCompactToT2 he

end Collapses

end Pair

end BUFM.Singular

end
end


-- OrientedCollapse
section


/-! # The degree of the collapsed transverse disk is a unit -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w

variable {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ}
namespace Pair
variable {A : Set X} {f : C(X,X)}

def identify (n : ℕ) (e : X ≃ₜ Y) : H X n ≃+ H Y n where
  toFun := push n ⟨e,e.continuous⟩
  invFun := push n ⟨e.symm,e.symm.continuous⟩
  left_inv x := by
    let a : C(X,Y) := ⟨e,e.continuous⟩
    let b : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
    change push n b (push n a x) = x
    rw [← push_comp,show b.comp a = .id X from ContinuousMap.ext e.symm_apply_apply,push_id]
  right_inv y := by
    let a : C(X,Y) := ⟨e,e.continuous⟩
    let b : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
    change push n a (push n b y) = y
    rw [← push_comp,show a.comp b = .id Y from ContinuousMap.ext e.apply_symm_apply,push_id]
  map_add' := map_add _

theorem oriented {M : Type*} [AddCommGroup M] (a b : ℤ ≃+ M) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ a 1 = ε • b 1 := by
  let d := a.trans b.symm
  have h : d.symm 1 * d 1 = 1 := by
    calc
      _ = d (d.symm 1 • (1:ℤ)) := by rw [map_zsmul,smul_eq_mul]
      _ = 1 := by rw [smul_eq_mul,mul_one,d.apply_symm_apply]
  refine ⟨d 1, Int.isUnit_iff.mp (isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans h)),?_⟩
  rw [← map_zsmul,smul_eq_mul,mul_one]
  exact (b.apply_symm_apply (a 1)).symm

namespace Collapses
variable [T2Space X] {s : X} {g : C(Simplex (n+1),X)} (h : Collapses g s)

theorem image_class {d : C(Simplex (n+1),X)} (hc : SameBoundary g d)
    (hd : ∀ x, d x = s) :
    identify n h.homeo (fundamental n) = cl n (doublet g d hc) := by
  let e : C(Model n,X) := ⟨h.homeo,h.homeo.continuous⟩
  change push n e (cl n (doublet _ _ _)) = _
  rw [push_doublet]
  apply congrArg (cl n)
  apply Subtype.ext
  have hd' : e.comp (tip n) = d := ContinuousMap.ext fun x ↦
    (h.boundary _ (edgePoint_mem n)).trans (hd x).symm
  change FreeAbelianGroup.of (e.comp (collapse n)) - FreeAbelianGroup.of (e.comp (tip n)) = _
  rw [hd']
  rfl

include h in
theorem sign (H₀ : SphereClass n) (ω : ℤ ≃+ H X n)
    {d : C(Simplex (n+1),X)} (hc : SameBoundary g d) (hd : ∀ x, d x = s) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ cl n (doublet g d hc) = ε • ω 1 := by
  obtain ⟨η,hη⟩ := H₀
  obtain ⟨ε,he,e⟩ := oriented (η.trans (identify n h.homeo)) ω
  refine ⟨ε,he,?_⟩
  rw [← h.image_class hc hd,← hη]
  exact e
end Collapses

end Pair

end BUFM.Singular

end
end


-- MovingHomology
section




/-! # Homology in continuous families of maps -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace LocalSystem
universe z

variable {B : Type u} {X : Type v} {Y : Type w} [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

@[ext]
structure Sheet (X : Type*) [TopologicalSpace X] (n : ℕ) where
  val : H X n

instance : TopologicalSpace (Sheet X n) := ⊥
instance : DiscreteTopology (Sheet X n) := ⟨rfl⟩

def act (f : C(X,Y)) (v : Sheet X n) : Sheet Y n := ⟨push n f v.val⟩

theorem act_id (v : Sheet X n) : act (.id X) v = v :=
  Sheet.ext (push_id v.val)

theorem act_comp {Z : Type z} [TopologicalSpace Z] (g : C(Y,Z)) (f : C(X,Y))
    (v : Sheet X n) : act (g.comp f) v = act g (act f v) :=
  Sheet.ext (push_comp g f v.val)

variable {s : Set B} (f : B → C(X,Y))
    (h : ContinuousOn (fun t : B × X ↦ f t.1 t.2) (s ×ˢ univ))

include h in
theorem along {a b : B} (e : JoinedIn s a b) (v : Sheet X n) :
    act (f a) v = act (f b) v := by
  obtain ⟨γ,hγ⟩ := e
  apply Sheet.ext
  apply push_homotopic
  refine ⟨⟨⟨fun x ↦ f (γ x.1) x.2,?_⟩,?_,?_⟩⟩
  · exact h.comp_continuous ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
      (fun x ↦ ⟨hγ _,mem_univ _⟩)
  · intro x
    exact congrArg (fun y ↦ f y x) γ.source
  · intro x
    exact congrArg (fun y ↦ f y x) γ.target

include h in
theorem locally [LocPathConnectedSpace B] (hs : IsOpen s) (n : ℕ) :
    ContinuousOn (fun t : B × Sheet X n ↦ act (f t.1) t.2) (s ×ˢ univ) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_const.congr
  have h₁ : Prod.fst ⁻¹' pathComponentIn t.1 s ∈ 𝓝 t :=
    continuous_fst.continuousAt (pathComponentIn_mem_nhds (hs.mem_nhds ht.1))
  have h₂ : Prod.snd ⁻¹' {t.2} ∈ 𝓝 t := continuous_snd.continuousAt (mem_nhds_discrete.mpr rfl)
  filter_upwards [h₁,h₂] with w hw he
  change w.2 = t.2 at he
  exact (along f h hw t.2).trans (congrArg (act (f w.1)) he.symm)

end LocalSystem
end BUFM.Singular
end

end


-- BundleCharts
section


/-! # Local expressions of continuous maps of a fibre bundle -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace LocalSystem
universe z
variable {B : Type u} {E : Type v} {F : Type w} [TopologicalSpace B]
    [TopologicalSpace E] [TopologicalSpace F] {p : E → B}
    {b : B} {n : ℕ}

abbrev Over (p : E → B) (b : B) := ↥(p ⁻¹' {b})

structure Atlas (p : E → B) (F : Type w) [TopologicalSpace F] where
  e : B → Trivialization F p
  covers : ∀ b, b ∈ (e b).baseSet

structure Lift (p : E → B) where
  base : C(B,B)
  total : C(E,E)
  over : ∀ x, p (total x) = base (p x)

def trivial (p : E → B) : Lift p := ⟨.id B,.id E,fun _ ↦ rfl⟩

def Lift.onFibre (g : Lift p) (b : B) : C(Over p b,Over p (g.base b)) where
  toFun x := ⟨g.total x.val,(g.over x.val).trans (congrArg (⇑g.base) (show p x.val = b from x.prop))⟩
  continuous_toFun := (g.total.continuous.comp continuous_subtype_val).subtype_mk _

namespace Atlas
variable (D : Atlas p F)

def frame (i b : B) : Over p b ≃ₜ F :=
  if h : b ∈ (D.e i).baseSet then (D.e i).preimageSingletonHomeomorph h
  else (D.e b).preimageSingletonHomeomorph (D.covers b)

theorem frame_on {i b : B} (h : b ∈ (D.e i).baseSet) :
    D.frame i b = (D.e i).preimageSingletonHomeomorph h := dif_pos h

def express (g : Lift p) (i j b : B) : C(F,F) where
  toFun v := D.frame j (g.base b) (g.onFibre b ((D.frame i b).symm v))
  continuous_toFun := (D.frame _ _).continuous.comp
    ((g.onFibre b).continuous.comp (D.frame i b).symm.continuous)

def domain (g : Lift p) (i j : B) : Set B :=
  (D.e i).baseSet ∩ g.base ⁻¹' (D.e j).baseSet

theorem opens (g : Lift p) (i j : B) : IsOpen (D.domain g i j) :=
  (D.e i).open_baseSet.inter ((D.e j).open_baseSet.preimage g.base.continuous)

theorem continuous (g : Lift p) (i j : B) :
    ContinuousOn (fun t : B × F ↦ D.express g i j t.1 t.2) (D.domain g i j ×ˢ univ) := by
  let a := D.e i
  let z := D.e j
  let S := D.domain g i j ×ˢ (univ : Set F)
  have h : ContinuousOn (fun t ↦ a.toPartialHomeomorph.symm t) S :=
    a.toPartialHomeomorph.continuousOn_symm.mono (fun _ ht ↦ a.mem_target.mpr ht.1.1)
  have ht := g.total.continuous.comp_continuousOn h
  have hj : MapsTo (fun t ↦ g.total (a.toPartialHomeomorph.symm t)) S z.source := by
    intro x hx
    apply z.mem_source.mpr
    rw [g.over,a.proj_symm_apply (a.mem_target.mpr hx.1.1)]
    exact hx.1.2
  apply (z.toPartialHomeomorph.continuousOn.comp ht hj).snd.congr
  intro t ht
  change D.frame j _ (g.onFibre _ ((D.frame i _).symm _)) = _
  rw [D.frame_on ht.1.1,D.frame_on (show g.base t.1 ∈ (D.e j).baseSet from ht.1.2)]
  rfl

def shift (g : Lift p) (i j b : B) (v : Sheet F n) : Sheet F n :=
  act (D.express g i j b) v

theorem shift_continuous [LocPathConnectedSpace B] (g : Lift p) (i j : B) (n : ℕ) :
    ContinuousOn (fun t : B × Sheet F n ↦ D.shift g i j t.1 t.2) (D.domain g i j ×ˢ univ) :=
  locally _ (D.continuous g i j) (D.opens g i j) _

end Atlas

end LocalSystem
end BUFM.Singular
end

end


-- SingularBetti
section



/-! # The action on middle homology and the integral orientation of the sphere -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n : ℕ}

open scoped TensorProduct
variable (E : Type*) [Field E]

abbrev Betti (E : Type*) [Field E] (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  E ⊗[ℤ] H X n

def change (n : ℕ) (f : C(X,Y)) : Betti E X n →ₗ[E] Betti E Y n :=
  (push n f).toIntLinearMap.baseChange E

theorem change_id (c : Betti E X n) : change E n (ContinuousMap.id X) c = c := by
  have h : (push n (ContinuousMap.id X)).toIntLinearMap = LinearMap.id :=
    LinearMap.ext (fun x ↦ push_id x)
  rw [change,h,LinearMap.baseChange_id]
  rfl

theorem change_comp (g : C(Y,Z)) (f : C(X,Y)) (c : Betti E X n) :
    change E n (g.comp f) c = change E n g (change E n f c) := by
  have h : (push n (g.comp f)).toIntLinearMap =
      (push n g).toIntLinearMap.comp (push n f).toIntLinearMap :=
    LinearMap.ext (fun x ↦ push_comp g f x)
  rw [change,h,LinearMap.baseChange_comp]
  rfl

theorem change_homotopic {f g : C(X,Y)} (h : f.Homotopic g) :
    change E n f = change E n g := by
  have he : push n f = push n g := AddMonoidHom.ext (push_homotopic h)
  rw [change,change,he]

variable {E} {S : Type} [TopologicalSpace S] {V : Type u} [AddCommGroup V] [Module E V]
    (e : Betti E X n ≃ₗ[E] V) (ω : ℤ ≃+ H S n)

def operator (f : C(X,X)) : Module.End E V := e.conj (change E n f)

def cycle (f : C(S,X)) : V := e (1 ⊗ₜ[ℤ] push n f (ω 1))

theorem operator_id (v : V) : operator e (ContinuousMap.id X) v = v := by
  change e (change E n (ContinuousMap.id X) (e.symm v)) = _
  rw [change_id,e.apply_symm_apply]

theorem operator_comp (f g : C(X,X)) (v : V) :
    operator e (f.comp g) v = operator e f (operator e g v) := by
  change e (change E n (f.comp g) (e.symm v)) =
    e (change E n f (e.symm (e (change E n g (e.symm v)))))
  rw [e.symm_apply_apply,change_comp]

theorem operator_homotopic {f g : C(X,X)} (h : f.Homotopic g) : operator e f = operator e g := by
  rw [operator,operator,change_homotopic E h]

theorem cycle_natural (f : C(X,X)) (a : C(S,X)) :
    operator e f (cycle e ω a) = cycle e ω (f.comp a) := by
  change e (change E n f (e.symm (e _))) = e (1 ⊗ₜ[ℤ] push n (f.comp a) (ω 1))
  rw [e.symm_apply_apply,push_comp]
  rfl

theorem cycle_homotopic {f g : C(S,X)} (h : f.Homotopic g) : cycle e ω f = cycle e ω g := by
  rw [cycle,cycle,push_homotopic h]

def degree (h : C(S,S)) : ℤ := ω.symm (push n h (ω 1))

theorem fundamental (h : C(S,S)) : push n h (ω 1) = degree ω h • (ω 1) := by
  rw [← map_zsmul,smul_eq_mul,mul_one,degree,ω.apply_symm_apply]

theorem cycle_degree (h : C(S,S)) (f : C(S,X)) :
    cycle e ω (f.comp h) = degree ω h • cycle e ω f := by
  rw [cycle,cycle,push_comp,fundamental ω h,map_zsmul,TensorProduct.tmul_smul,map_zsmul]

end BUFM.Singular

end
end


-- FermatSpace
section



/-! # The Fermat fibre in projective coordinates with the quotient topology -/

noncomputable section
namespace BUFM.Singular.Fermat
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
universe u
variable {J : Type u} [Fintype J] {m : ℕ}

abbrev Cone (m : ℕ) (J : Type u) [Fintype J] :=
  {x : J → ℂ // x ≠ 0 ∧ ∑ i, x i ^ m = 0}

def coord (x : Cone m J) : J → ℂ := x.val

def Rel (x y : Cone m J) : Prop := ∃ a : ℂ, a ≠ 0 ∧ ∀ j, coord y j = a * coord x j

def Fibre (m : ℕ) (J : Type u) [Fintype J] := Quot (Rel (m:=m) (J:=J))

instance : TopologicalSpace (Fibre m J) :=
  inferInstanceAs (TopologicalSpace (Quot (Rel (m:=m) (J:=J))))

def line (x : Cone m J) : Fibre m J := Quot.mk Rel x

theorem coord_continuous (i : J) : Continuous (fun x : Cone m J ↦ coord x i) :=
  (continuous_apply i).comp continuous_subtype_val

theorem same {x y : Cone m J} {a : ℂ} (ha : a ≠ 0)
    (he : ∀ j, coord y j = a * coord x j) : line x = line y := Quot.sound (r:=Rel) ⟨a,ha,he⟩

abbrev Root (m : ℕ) (J : Type u) := {c : J → ℂ // ∀ j, c j ^ m = 1}

variable [NeZero m]

omit [Fintype J] in
theorem Root.nonzero (c : Root m J) (i : J) : c.val i ≠ 0 := by
  intro h
  have e := c.property i
  rw [h,zero_pow (NeZero.ne _)] at e
  exact zero_ne_one e

def rep (c : Root m J) (s : Equiv.Perm J) (x : Cone m J) : Cone m J := by
  refine ⟨fun j ↦ c.val j * coord x (s j),?_,?_⟩
  · intro h
    apply x.property.1
    funext i
    obtain ⟨j,rfl⟩ := s.surjective i
    exact (mul_eq_zero.mp (congrFun h j)).resolve_left (Root.nonzero c _)
  · simp only [mul_pow,c.property,one_mul]
    exact (Equiv.sum_comp s (fun j ↦ coord x j ^ m)).trans x.property.2

theorem continuous_rep (c : Root m J) (s : Equiv.Perm J) :
    Continuous (rep c s) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i ↦ continuous_const.mul (coord_continuous _)

theorem rep_rel (c : Root m J) (s : Equiv.Perm J) (x y : Cone m J) (h : Rel x y) :
    line (rep c s x) = line (rep c s y) := by
  obtain ⟨a,ha,he⟩ := h
  refine same ha fun j ↦ ?_
  change c.val j * coord y (s j) = a * (c.val j * coord x (s j))
  rw [he,mul_left_comm]

def transform (c : Root m J) (s : Equiv.Perm J) : C(Fibre m J,Fibre m J) where
  toFun := Quot.lift (fun x ↦ line (rep c s x)) (rep_rel c s)
  continuous_toFun := by
    apply continuous_quot_lift
    exact continuous_quot_mk.comp (continuous_rep c s)

theorem transform_line (c : Root m J) (s : Equiv.Perm J) (x : Cone m J) :
    transform c s (line x) = line (rep c s x) := rfl

def inverse (c : Root m J) (s : Equiv.Perm J) : Root m J :=
  ⟨fun i ↦ (c.val (s.symm i))⁻¹,fun i ↦ by rw [inv_pow,c.property,inv_one]⟩

theorem identity (c : Root m J) (s : Equiv.Perm J) (x : Fibre m J) :
    transform (inverse c s) s.symm (transform c s x) = x := by
  induction x using Quot.inductionOn with
  | _ x =>
    change transform (inverse c s) s.symm (transform c s (line x)) = line x
    rw [transform_line,transform_line]
    symm
    refine same one_ne_zero (x:=x) (y:=rep (inverse c s) s.symm (rep c s x)) fun j ↦ ?_
    change (c.val (s.symm j))⁻¹ * (c.val (s.symm j) * coord x (s (s.symm j))) = _
    rw [s.apply_symm_apply,inv_mul_cancel_left₀ (Root.nonzero c _),one_mul]

def auto (c : Root m J) (s : Equiv.Perm J) : Fibre m J ≃ₜ Fibre m J where
  toFun := transform c s
  invFun := transform (inverse c s) s.symm
  left_inv := identity c s
  right_inv := by
    intro x
    have he : inverse (inverse c s) s.symm = c := by
      apply Subtype.ext
      funext j
      simp [inverse]
    have h := identity (inverse c s) s.symm x
    rwa [he,Equiv.symm_symm] at h
  continuous_toFun := (transform c s).continuous
  continuous_invFun := (transform (inverse c s) s.symm).continuous

def diag (c : Root m J) : Fibre m J ≃ₜ Fibre m J := auto c (Equiv.refl _)

def perm (m : ℕ) [NeZero m] (s : Equiv.Perm J) : Fibre m J ≃ₜ Fibre m J :=
  auto ⟨fun _ ↦ 1,fun _ ↦ one_pow _⟩ s

theorem diag_line (c : Root m J) (x : Cone m J) :
    diag c (line x) = line (rep c (Equiv.refl _) x) := rfl

theorem diag_one {c : Root m J} (hc : ∀ i, c.val i = 1) (x : Fibre m J) : diag c x = x := by
  induction x using Quot.inductionOn with
  | _ x =>
    symm
    refine same one_ne_zero (x:=x) (y:=rep c (Equiv.refl _) x) fun j ↦ ?_
    change c.val j * coord x j = _
    rw [hc]

/-- The inverse diagonal action on the labels is projective. -/
theorem diag_mul {c d e : Root m J} {a : ℂ} (ha : a ≠ 0)
    (h : ∀ i, c.val i * d.val i = a * e.val i) (x : Fibre m J) :
    diag c (diag d x) = diag e x := by
  induction x using Quot.inductionOn with
  | _ x =>
    change diag c (diag d (line x)) = diag e (line x)
    rw [diag_line,diag_line,diag_line]
    symm
    refine same ha (x:=rep e (Equiv.refl _) x)
      (y:=rep c (Equiv.refl _) (rep d (Equiv.refl _) x)) fun j ↦ ?_
    change c.val j * (d.val j * coord x j) = a * (e.val j * coord x j)
    rw [←mul_assoc,h,mul_assoc]

theorem perm_diag {c d : Root m J} (s : Equiv.Perm J)
    (h : ∀ i, c.val (s i) = d.val i) (x : Fibre m J) :
    perm m s (diag c x) = diag d (perm m s x) := by
  induction x using Quot.inductionOn with
  | _ x =>
    let b : Root m J := ⟨fun _ ↦ 1,fun _ ↦ one_pow _⟩
    change transform b s (diag c (line x)) = diag d (transform b s (line x))
    rw [diag_line,transform_line,transform_line,diag_line]
    refine same one_ne_zero (x:=rep b s (rep c (Equiv.refl _) x))
      (y:=rep d (Equiv.refl _) (rep b s x)) fun j ↦ ?_
    change d.val j * (1 * coord x (s j)) = 1 * (1 * (c.val (s j) * coord x (s j)))
    rw [h,one_mul,one_mul,one_mul]

end BUFM.Singular.Fermat

end
end


-- IntegralBundle
section


/-! # The total space of integral homology is a covering space -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace LocalSystem
universe z
variable {B : Type u} {E : Type v} {F : Type w} [TopologicalSpace B]
    [TopologicalSpace E] [TopologicalSpace F] {p : E → B}
    {b : B} {n : ℕ}

namespace Atlas
variable (D : Atlas p F)

theorem same (i b : B) (v : Sheet F n) : D.shift (trivial p) i i b v = v := by
  have : D.express (trivial p) i i b = .id F := by
    ext x
    exact (D.frame i b).apply_symm_apply x
  rw [shift,this,act_id]

theorem post (g : Lift p) (i j k b : B) (v : Sheet F n) :
    D.shift (trivial p) j k (g.base b) (D.shift g i j b v) = D.shift g i k b v := by
  unfold shift
  rw [← act_comp]
  congr 1
  apply ContinuousMap.ext
  intro x
  have e := (D.frame j (g.base b)).symm_apply_apply (g.onFibre b ((D.frame i b).symm x))
  exact congrArg (D.frame k (g.base b)) e

theorem pre (g : Lift p) (i j k b : B) (v : Sheet F n) :
    D.shift g j k b (D.shift (trivial p) i j b v) = D.shift g i k b v := by
  unfold shift
  rw [← act_comp]
  congr 1
  apply ContinuousMap.ext
  intro x
  have e := (D.frame j b).symm_apply_apply ((D.frame i b).symm x)
  exact congrArg (fun y ↦ D.frame k (g.base b) (g.onFibre b y)) e

variable [LocPathConnectedSpace B]

def core (n : ℕ) : FiberBundleCore B B (Sheet F n) where
  baseSet i := (D.e i).baseSet
  isOpen_baseSet i := (D.e i).open_baseSet
  indexAt := id
  mem_baseSet_at := D.covers
  coordChange := D.shift (trivial p)
  coordChange_self i b _ := D.same i b
  continuousOn_coordChange i j := D.shift_continuous (trivial p) i j n
  coordChange_comp i j k b _ := D.pre (trivial p) i j k b

abbrev Total (n : ℕ) := (D.core n).TotalSpace

def π (n : ℕ) : D.Total n → B := (D.core n).proj

theorem isCover (n : ℕ) : IsCoveringMap (D.π n) :=
  IsCoveringMap.mk _ (fun _ ↦ Sheet F n) (D.core n).localTriv D.covers

def action (n : ℕ) (g : Lift p) (t : D.Total n) : D.Total n :=
  ⟨g.base t.1,D.shift g t.1 (g.base t.1) t.1 t.2⟩

theorem projects (g : Lift p) (t : D.Total n) :
    D.π n (D.action n g t) = g.base (D.π n t) := rfl

theorem change_chart (g : Lift p) (i j : B) (t : D.Total n) :
    (D.core n).localTriv j (D.action n g t) =
      (g.base t.1,D.shift g i j t.1 ((D.core n).localTriv i t).2) := by
  refine Prod.ext ?_ ?_
  · rfl
  change D.shift (trivial p) (g.base t.1) j (g.base t.1)
      (D.shift g t.1 (g.base t.1) t.1 t.2) =
    D.shift g i j t.1 (D.shift (trivial p) t.1 i t.1 t.2)
  rw [D.pre,D.post]

theorem action_continuous (n : ℕ) (g : Lift p) : Continuous (D.action n g) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let i := t.1
  let j := g.base t.1
  let a := (D.core n).localTriv i
  let d := (D.core n).localTriv j
  have hx : t ∈ a.source := a.mem_source.mpr (D.covers _)
  have hy : D.action n g ⁻¹' d.source ∈ 𝓝 t := by
    rw [d.source_eq]
    exact (g.base.continuous.comp (D.isCover n).continuous).continuousAt
      (d.open_baseSet.mem_nhds (D.covers _))
  have h := a.toPartialHomeomorph.continuousAt hx
  refine (d.toPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hy).mpr ?_
  have ht : (a t).1 ∈ D.domain g i j := ⟨D.covers _,D.covers _⟩
  have hd := (D.shift_continuous g i j n).continuousAt
    (((D.opens g i j).prod isOpen_univ).mem_nhds (show a t ∈ _ from ⟨ht,mem_univ _⟩))
  have hr := (g.base.continuous.continuousAt.comp h.fst).prodMk (hd.comp h)
  exact hr.congr (Filter.Eventually.of_forall (fun w ↦ (D.change_chart g i j w).symm))

def label (n : ℕ) (b : B) : Sheet F n ≃ Over (D.π n) b where
  toFun x := ⟨⟨b,x⟩,rfl⟩
  invFun z := z.val.2
  left_inv x := rfl
  right_inv z := by
    rcases z with ⟨⟨a,x⟩,h⟩
    change a = b at h
    subst b
    rfl
end Atlas

end LocalSystem
end BUFM.Singular
end

end


-- OrbitTurns
section


/-! # Translating one local return map around an orbit

A single homeomorphism supported in one closed neighbourhood is
transported along the given homeomorphisms. All conclusions concern
the actual composite, in any enumeration of the orbit. -/
noncomputable section
namespace BUFM.Singular
open scoped Classical
set_option maxHeartbeats 1700000
universe u v w
variable {I : Type u} {X : Type v} [TopologicalSpace X]

structure Orbit (d : I → X ≃ₜ X) where
  U : Set X
  closed : IsClosed U
  localTurn : X ≃ₜ X
  fixed : ∀ x, x ∉ interior U → localTurn x = x
  apart : ∀ i j, i ≠ j → Disjoint (d i '' U) (d j '' U)

namespace Orbit
variable {d : I → X ≃ₜ X} (A : Orbit d)

def set (i : I) : Set X := d i '' A.U

theorem mem_iff (i : I) (x : X) : x ∈ A.set i ↔ (d i).symm x ∈ A.U := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    rwa [Homeomorph.symm_apply_apply]
  exact fun h ↦ ⟨_,h,Homeomorph.apply_symm_apply _ _⟩

theorem mem_interior (i : I) (x : X) :
    x ∈ interior (A.set i) ↔ (d i).symm x ∈ interior A.U := by
  rw [set,← (d i).image_interior]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rwa [Homeomorph.symm_apply_apply]
  exact fun h ↦ ⟨_,h,Homeomorph.apply_symm_apply _ _⟩

theorem stable {x : X} (h : x ∈ A.U) : A.localTurn x ∈ A.U := by
  by_contra hf
  have he := A.fixed _ fun k ↦ hf (interior_subset k)
  exact hf ((A.localTurn.injective he).symm ▸ h)

def translate (i : I) : X ≃ₜ X := ((d i).symm.trans A.localTurn).trans (d i)

theorem translate_apply (i : I) (x : X) :
    A.translate i x = d i (A.localTurn ((d i).symm x)) := rfl

theorem inside (i : I) {x : X} (h : x ∈ A.set i) : A.translate i x ∈ A.set i :=
  ⟨_,A.stable ((A.mem_iff i x).mp h),rfl⟩

theorem fixes (i : I) {x : X} (h : x ∉ interior (A.set i)) : A.translate i x = x := by
  rw [A.translate_apply,A.fixed _ (mt (A.mem_interior i x).mpr h),Homeomorph.apply_symm_apply]

theorem outside (i : I) {x : X} (h : x ∉ A.set i) : A.translate i x = x :=
  A.fixes i (fun k ↦ h (interior_subset k))

def compose (l : List I) : X ≃ₜ X :=
  l.foldr (fun i f ↦ f.trans (A.translate i)) (Homeomorph.refl X)

theorem compose_cons (i : I) (l : List I) (x : X) :
    A.compose (i::l) x = A.translate i (A.compose l x) := rfl

theorem off (l : List I) (x : X) (h : ∀ i ∈ l, x ∉ interior (A.set i)) :
    A.compose l x = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [A.compose_cons,ih (fun j hj ↦ h _ (List.mem_cons_of_mem _ hj)),A.fixes i (h _ (by simp))]

theorem other {i j : I} (hne : i ≠ j) {x : X} (hx : x ∈ A.set j) : x ∉ A.set i :=
  fun hi ↦ Set.disjoint_left.mp (A.apart i j hne) hi hx

theorem on_set {i : I} (l : List I) (hn : l.Nodup) (hi : i ∈ l)
    {x : X} (hx : x ∈ A.set i) : A.compose l x = A.translate i x := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hn
    rw [A.compose_cons]
    rcases List.mem_cons.mp hi with rfl|h
    · rw [A.off l x (by
        intro k hk hU
        exact A.other (show k ≠ i from fun e ↦ hj (e ▸ hk)) hx (interior_subset hU))]
    rw [ih hl h,A.outside j (A.other (show j ≠ i by rintro rfl;exact hj h) (A.inside i hx))]

structure Listing (I : Type u) where
  nodes : List I
  unique : nodes.Nodup
  all : ∀ i, i ∈ nodes

def turn (L : Listing I) := A.compose L.nodes

theorem agrees (L : Listing I) (i : I) {x : X} (hx : x ∈ A.set i) :
    A.turn L x = A.translate i x := A.on_set L.nodes L.unique (L.all i) hx

theorem off_all (L : Listing I) {x : X} (h : ∀ i, x ∉ A.set i) : A.turn L x = x :=
  A.off _ _ (fun i _ hi ↦ h i (interior_subset hi))

theorem independent (L M : Listing I) : A.turn L = A.turn M := by
  apply Homeomorph.ext
  intro x
  by_cases h : ∃ i, x ∈ A.set i
  · obtain ⟨i,hi⟩ := h
    rw [A.agrees L i hi,A.agrees M i hi]
  push_neg at h
  rw [A.off_all L h,A.off_all M h]

end Orbit

end BUFM.Singular

end
end


-- MarkedBundle
section


/-! # An action on a marked fibre determines the lift at that point -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace LocalSystem
universe z
variable {B : Type u} {E : Type v} {F : Type w} [TopologicalSpace B]
    [TopologicalSpace E] [TopologicalSpace F] {p : E → B}
    {b : B} {n : ℕ}

namespace Atlas
variable (D : Atlas p F)

def Marked (r : F ≃ₜ Over p b) : Prop := ∀ x, (D.e b (r x).val).2 = x

def normalize (r : F ≃ₜ Over p b) : Atlas p F where
  e i := (D.e i).transFiberHomeomorph (r.trans (D.frame b b)).symm
  covers := D.covers

theorem normalized (r : F ≃ₜ Over p b) : (D.normalize r).Marked r := by
  intro x
  change (r.trans (D.frame b b)).symm (D.e b (r x).val).2 = x
  have e : (D.e b (r x).val).2 = (r.trans (D.frame b b)) x := by
    rw [D.frame_on (D.covers b)]
    rfl
  rw [e,Homeomorph.symm_apply_apply]

theorem marked_inverse {r : F ≃ₜ Over p b} (h : D.Marked r) (v : F) :
    (D.frame b b).symm v = r v := by
  apply (D.frame b b).injective
  rw [Homeomorph.apply_symm_apply,D.frame_on (D.covers b)]
  exact (h v).symm

variable (g : Lift p) (r : F ≃ₜ Over p b) (f : C(F,F))

theorem express_marked (h : D.Marked r) (a : g.base b = b)
    (hf : ∀ v, g.total (r v).val = (r (f v)).val) :
    D.express g b (g.base b) b = f := by
  apply ContinuousMap.ext
  intro v
  change D.frame (g.base b) (g.base b) (g.onFibre b ((D.frame b b).symm v)) = f v
  rw [D.marked_inverse h,D.frame_on (D.covers (g.base b))]
  change (D.e (g.base b) (g.total (r v).val)).2 = f v
  rw [a,hf]
  exact h _

variable [LocPathConnectedSpace B]
theorem marked_action (h : D.Marked r) (a : g.base b = b)
    (hf : ∀ v, g.total (r v).val = (r (f v)).val) (v : Sheet F n) :
    D.action n g (D.label n b v).val = (D.label n b (act f v)).val := by
  change (⟨g.base b, act (D.express g b (g.base b) b) v⟩ : D.Total n) = _
  rw [D.express_marked g r f h a hf]
  exact congrArg (fun z ↦ (⟨z,act f v⟩ : D.Total n)) a

def marking {W : Type*} (u₀ : W ≃ H F n) (b : B) : W ≃ Over (D.π n) b :=
  (u₀.trans (show H F n ≃ Sheet F n from ⟨Sheet.mk,Sheet.val,fun _ ↦ rfl,fun _ ↦ rfl⟩)).trans
    (D.label n b)

theorem lift_marked (h : D.Marked r) (a : g.base b = b)
    (hf : ∀ v, g.total (r v).val = (r (f v)).val)
    {W : Type*} (u₀ : W ≃ H F n) (k : W → W) (hk : ∀ w, push n f (u₀ w) = u₀ (k w))
    (w : W) :
    D.action n g (D.marking u₀ b w).val = (D.marking u₀ b (k w)).val := by
  have e : act f (show Sheet F n from ⟨u₀ w⟩) = ⟨u₀ (k w)⟩ := Sheet.ext (hk w)
  exact (D.marked_action g r f h a hf ⟨u₀ w⟩).trans
    (congrArg (fun z ↦ (D.label n b z).val) e)
end Atlas

end LocalSystem
end BUFM.Singular
end

end


-- ChartTransitions
section


/-! # The transition of two bundle charts on integral homology -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
namespace LocalSystem
universe z
variable {B : Type u} {E : Type v} {F : Type w} [TopologicalSpace B]
    [TopologicalSpace E] [TopologicalSpace F] {p : E → B}
    {b : B} {n : ℕ}
variable (a d c : Trivialization F p)

def asMap (f : F ≃ₜ F) : C(F,F) := ⟨f,f.continuous⟩

def switch (a d : Trivialization F p) (b : B) : C(F,F) :=
  if h : b ∈ a.baseSet ∩ d.baseSet then asMap (a.coordChangeHomeomorph d h.1 h.2)
  else .id F

theorem switch_on (ha : b ∈ a.baseSet) (hd : b ∈ d.baseSet) :
    switch a d b = asMap (a.coordChangeHomeomorph d ha hd) := dif_pos ⟨ha,hd⟩

theorem switch_on_fun (ha : b ∈ a.baseSet) (hd : b ∈ d.baseSet) (v : F) :
    switch a d b v = a.coordChange d b v := by rw [switch_on _ _ ha hd]; rfl

theorem switch_joint :
    ContinuousOn (fun t : B × F ↦ switch a d t.1 t.2) ((a.baseSet ∩ d.baseSet) ×ˢ univ) := by
  let S := (a.baseSet ∩ d.baseSet) ×ˢ (univ : Set F)
  have h : ContinuousOn (fun t ↦ a.toPartialHomeomorph.symm t) S :=
    a.toPartialHomeomorph.continuousOn_symm.mono (fun _ ht ↦ a.mem_target.mpr ht.1.1)
  have hj : MapsTo (fun t ↦ a.toPartialHomeomorph.symm t) S d.source := by
    intro x hx
    apply d.mem_source.mpr
    rw [a.proj_symm_apply (a.mem_target.mpr hx.1.1)]
    exact hx.1.2
  exact (d.toPartialHomeomorph.continuousOn.comp h hj).snd.congr
    (fun _ ht ↦ switch_on_fun _ _ ht.1.1 ht.1.2 _)

theorem switch_trans (ha : b ∈ a.baseSet) (hd : b ∈ d.baseSet) (hc : b ∈ c.baseSet) :
    (switch d c b).comp (switch a d b) = switch a c b := by
  apply ContinuousMap.ext
  intro v
  simp only [ContinuousMap.comp_apply,switch_on_fun _ _ hd hc,switch_on_fun _ _ ha hd,
    switch_on_fun _ _ ha hc, Trivialization.coordChange_coordChange _ _ _ ha hd]

theorem switch_self (ha : b ∈ a.baseSet) : switch a a b = .id F := by
  apply ContinuousMap.ext
  intro v
  rw [switch_on_fun _ _ ha ha]
  exact a.coordChange_same_apply ha v

namespace Atlas
variable (D : Atlas p F)

theorem shift_eq {i j : B} (hi : b ∈ (D.e i).baseSet) (hj : b ∈ (D.e j).baseSet)
    (v : Sheet F n) :
    D.shift (trivial p) i j b v = act (switch (D.e i) (D.e j) b) v := by
  unfold shift
  congr 1
  apply ContinuousMap.ext
  intro x
  rw [switch_on_fun _ _ hi hj]
  change D.frame j b ((D.frame i b).symm x) = _
  rw [D.frame_on hi,D.frame_on hj]
  rfl
end Atlas

end LocalSystem
end BUFM.Singular
end

end
