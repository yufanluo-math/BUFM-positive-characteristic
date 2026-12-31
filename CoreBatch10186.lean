import Mathlib.Topology.LocallyConstant.Basic
import BUFM.MatrixDensity
import Mathlib.Topology.Algebra.Semigroup
import Mathlib.Topology.Instances.Matrix
import CoreBatch00118
import BUFM.CompletedPairs
import CoreBatch00497
import CoreBatch00744
import BUFM.UniversalWord
import CoreBatch00332
import BUFM.SeedFrames
import BUFM.SeriesRetract
import BUFM.RelativeDescent
import BUFM.FixedGenerators
import BUFM.Precision
import BUFM.Stabilization


-- ProjectionColumn
section





/-! # A distinguished column for a lift of a residual rank one projection -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

abbrev Vec (n : ℕ) (A : Type u) := Fin n → A
abbrev Mat (n : ℕ) (A : Type u) := Matrix (Fin n) (Fin n) A

def col (A : Type u) [CommRing A] (i : Fin n) : Vec n A := Pi.single i 1

def projector (A : Type u) [CommRing A] (i : Fin n) : Mat n A :=
  stdBasisMatrix i i 1

theorem col_self (i : Fin n) : col A i i = 1 := Pi.single_eq_same _ _

theorem column (X : Mat n A) (i j : Fin n) : (X *ᵥ col A i) j = X j i := by
  rw [col, mulVec_single_one]
  rfl

theorem proj_act (v : Vec n A) (i : Fin n) : projector A i *ᵥ v = v i • col A i := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [projector, mulVec, dotProduct, stdBasisMatrix, col]
  simp [projector, mulVec, dotProduct, stdBasisMatrix, col, hj, Ne.symm hj]

theorem proj_idem (i : Fin n) : projector A i * projector A i = projector A i := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec]
  change projector A i *ᵥ (projector A i *ᵥ col A j) = _
  rw [proj_act (col A j),mulVec_smul,proj_act,col_self,one_smul]
  exact (proj_act (col A j) i).symm

theorem unit_mapped (q : A →+* k) [IsLocalHom q] {X : Mat n A}
    (h : IsUnit (q.mapMatrix X)) : IsUnit X := by
  rw [Matrix.isUnit_iff_isUnit_det]
  apply isUnit_of_map_unit q
  rwa [RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det]

theorem kill_vec {M : Mat n A} (h : IsUnit M) {v : Vec n A} (hv : M *ᵥ v = 0) : v = 0 := by
  have he := congrArg (fun z ↦ h.unit.inv *ᵥ z) hv
  dsimp only at he
  rw [mulVec_mulVec, show h.unit.inv * M = 1 from h.unit.inv_val,
    one_mulVec,mulVec_zero] at he
  exact he

variable {q : A →+* k} {X : Mat n A} {i : Fin n}

theorem eigen_line [IsLocalHom q] (h : q.mapMatrix X = projector k i)
    (v : Vec n A) (hv : v i = 0) (hw : X *ᵥ v = v) : v = 0 := by
  have hu : IsUnit (1 - X + projector A i) := by
    apply unit_mapped q
    rw [map_add,map_sub,map_one,h,
      show q.mapMatrix (projector A i) = projector k i from by
        rw [projector,RingHom.mapMatrix_apply,Matrix.map_stdBasisMatrix,map_one]; rfl]
    rw [sub_add_cancel]
    exact isUnit_one
  apply kill_vec hu
  rw [add_mulVec,sub_mulVec,one_mulVec,hw,proj_act,hv,zero_smul,sub_self,add_zero]

theorem lift_idempotent [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
    [CompactSpace A] (hq : IsLocallyConstant q) (h : q.mapMatrix X = projector k i) :
    ∃ P : Mat n A, q.mapMatrix P = projector k i ∧ P * X = X * P ∧ P * P = P := by
  haveI : CompactSpace (Mat n A) := inferInstanceAs (CompactSpace (Fin n → Fin n → A))
  let s := {P : Mat n A | q.mapMatrix P = projector k i ∧ P * X = X * P}
  have hc : IsClosed {P : Mat n A | q.mapMatrix P = projector k i} := by
    have he : {P : Mat n A | q.mapMatrix P = projector k i} =
        ⋂ a, ⋂ b, {P : Mat n A | q (P a b) = projector k i a b} := by
      ext P
      simp only [Set.mem_setOf_eq,Set.mem_iInter]
      exact Matrix.ext_iff.symm
    rw [he]
    exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      (hq.isClosed_fiber _).preimage (continuous_id.matrix_elem a b)
  have hs : IsClosed s := hc.inter (isClosed_eq (continuous_id.mul continuous_const)
    (continuous_const.mul continuous_id))
  obtain ⟨P,⟨hp,hc⟩,he⟩ := exists_idempotent_in_compact_subsemigroup
    (fun _ ↦ continuous_id.mul continuous_const) s ⟨X,h,rfl⟩ hs.isCompact
    (by
      rintro Y ⟨hy,ey⟩ Z ⟨hz,ez⟩
      exact ⟨by rw [map_mul,hy,hz,proj_idem],by rw [mul_assoc,ez,← mul_assoc,ey,mul_assoc]⟩)
  exact ⟨P,hp,hc,he⟩

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- UniqueEigenline
section


/-! # Existence of a primitive eigenvector and uniqueness of its line -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

variable {q : A →+* k} [IsLocalHom q] {X : Mat n A} {i : Fin n}

omit [IsLocalHom q] in
theorem reduce_col {X : Mat n A} (h : q.mapMatrix X = projector k i) (j : Fin n) :
    q ((X *ᵥ col A i) j) = col k i j := by
  rw [column]
  change (q.mapMatrix X) j i = _
  rw [h,← column (projector k i) i j,proj_act,col_self,one_smul]

theorem eigenvector [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
    [CompactSpace A] (hq : IsLocallyConstant q) (h : q.mapMatrix X = projector k i) :
    ∃ (v : Vec n A) (t : A), (∀ j, q (v j) = col k i j) ∧ X *ᵥ v = t • v := by
  obtain ⟨P,hp,hc,he⟩ := lift_idempotent hq h
  let v := P *ᵥ col A i
  have hv : ∀ j, q (v j) = col k i j := reduce_col hp
  have hw : P *ᵥ v = v := by unfold v; rw [mulVec_mulVec,he]
  have hu : IsUnit (v i) := isUnit_of_map_unit q _ (by rw [hv,col_self];exact isUnit_one)
  let t := (X *ᵥ v) i * hu.unit.inv
  refine ⟨v,t,hv,sub_eq_zero.mp (eigen_line hp _ ?_ ?_)⟩
  · rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    dsimp only [t]
    rw [mul_assoc,show hu.unit.inv * v i = 1 from hu.unit.inv_val,mul_one,sub_self]
  · rw [mulVec_sub,mulVec_smul,mulVec_mulVec,hc,← mulVec_mulVec,hw]

omit [IsLocalHom q] in
theorem map_projector (q : A →+* k) (i : Fin n) :
    q.mapMatrix (projector A i) = projector k i := by
  rw [projector,RingHom.mapMatrix_apply,Matrix.map_stdBasisMatrix,map_one]; rfl

theorem line_unique (h : q.mapMatrix X = projector k i)
    (hx : X *ᵥ col A i = X i i • col A i)
    (v : Vec n A) (t : A) (ht : q t = 1) (hv : X *ᵥ v = t • v) :
    v = v i • col A i := by
  let J := (1 : Mat n A) - projector A i
  have hj : q.mapMatrix (J * X) = 0 := by
    rw [map_mul,h,show q.mapMatrix J = _ from map_sub q.mapMatrix _ _,
      map_one,map_projector,sub_mul,one_mul,proj_idem,sub_self]
  have hu : IsUnit (t • (1 : Mat n A) - J * X) := by
    apply unit_mapped q
    rw [map_sub,hj,sub_zero,RingHom.mapMatrix_apply,Matrix.map_smul' q t _ (map_mul q),
      ht,one_smul]
    exact isUnit_one.map q.mapMatrix
  have hjv : J *ᵥ v = v - v i • col A i := by unfold J; rw [sub_mulVec,one_mulVec,proj_act]
  have hje : J *ᵥ col A i = 0 := by
    dsimp only [J]
    rw [sub_mulVec,one_mulVec,proj_act,col_self,one_smul,sub_self]
  apply sub_eq_zero.mp
  apply kill_vec hu
  rw [sub_mulVec,smul_mulVec_assoc,one_mulVec,← mulVec_mulVec,
    mulVec_sub,hv,mulVec_smul,hx,mulVec_sub,mulVec_smul,mulVec_smul,mulVec_smul,
    hje,hjv,smul_zero,smul_zero,sub_zero,sub_self]

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- GroupColumnElements
section



/-! # Integral group algebra elements for a strict choice of coordinates -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

abbrev SumTerms (W G : Type u) := List (W × G)

def evaluate (w : W →+* A) (r : G →* GLn n A) (z : SumTerms W G) : Mat n A :=
  (z.map (fun t ↦ w t.1 • (r t.2).val)).sum

theorem eval_cons (w : W →+* A) (r : G →* GLn n A) (a : W) (g : G) (z : SumTerms W G) :
    evaluate w r ((a,g) :: z) = w a • (r g).val + evaluate w r z := rfl

theorem eval_change (w : W →+* A) (r : G →* GLn n A) (z : SumTerms W G)
    (b : W →+* B) (q : A →+* B) (h : q.comp w = b) :
    q.mapMatrix (evaluate w r z) = evaluate b (change q r) z := by
  subst b
  induction z with
  | nil => exact map_zero _
  | cons t z ih =>
    obtain ⟨a,g⟩ := t
    rw [eval_cons,eval_cons,map_add,ih,RingHom.mapMatrix_apply,Matrix.map_smul' q _ _ (map_mul q)]
    rfl

theorem eval_intertwine (w : W →+* A) {r s : G →* GLn n A} (z : SumTerms W G)
    {U : GLn n A} (hu : ∀ g, r g * U = U * s g) :
    evaluate w r z * U.val = U.val * evaluate w s z := by
  induction z with
  | nil => change (0 : Mat n A) * U.val = U.val * 0; rw [zero_mul,mul_zero]
  | cons t z ih =>
    obtain ⟨a,g⟩ := t
    rw [eval_cons,eval_cons,Matrix.add_mul,Matrix.mul_add,ih,
      Matrix.smul_mul,Matrix.mul_smul,show (r g).val * U.val = U.val * (s g).val from
        congrArg Units.val (hu g)]

theorem eval_scale (w : W →+* A) (r : G →* GLn n A) (b : W) (z : SumTerms W G) :
    evaluate w r (z.map fun t ↦ (b * t.1,t.2)) = w b • evaluate w r z := by
  induction z with
  | nil => exact (smul_zero _).symm
  | cons t z ih =>
    obtain ⟨a,g⟩ := t
    rw [List.map_cons,eval_cons,eval_cons,ih,map_mul,smul_add,smul_smul]

variable {π : W →+* k} {r₀ : G →* GLn n k}
def Absolute (r₀ : G →* GLn n k) := SimpleOver (change (algebraMap k (AlgebraicClosure k)) r₀)

theorem lift_element (hπ : Function.Surjective π) (hi : Absolute r₀)
    (X : Mat n k) : ∃ z : SumTerms W G, evaluate π r₀ z = X := by
  have hx : X ∈ matrixSpan (matrices r₀) := by rw [Density.absolute r₀ hi]; trivial
  unfold matrixSpan at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g,rfl⟩ := h
    exact ⟨[(1,g)],by simp only [evaluate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      map_one,one_smul,add_zero]; rfl⟩
  | zero => exact ⟨[],rfl⟩
  | add _ _ _ _ h h' =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := h'
    exact ⟨a ++ b, by rw [evaluate,List.map_append,List.sum_append]; rfl⟩
  | smul c _ _ h =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := hπ c
    exact ⟨_,eval_scale π r₀ b a⟩

structure Columns (π : W →+* k) (r₀ : G →* GLn n k) where
  first : Fin n
  test : SumTerms W G
  acts : Fin n → SumTerms W G
  value : evaluate π r₀ test = projector k first
  identity : acts first = [(1,1)]
  columns : ∀ j, evaluate π r₀ (acts j) *ᵥ col k first = col k j

theorem columns_exist (hπ : Function.Surjective π) (hn : 0 < n) (hi : Absolute r₀) :
    Nonempty (Columns π r₀) := by
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨u,hu⟩ := lift_element hπ hi (projector k i)
  choose a ha using fun j : Fin n ↦ lift_element hπ hi (stdBasisMatrix j i 1)
  refine ⟨⟨i,u,fun j ↦ if j = i then [(1,1)] else a j, hu,if_pos rfl,?_⟩⟩
  intro j
  by_cases e : j = i
  · subst j
    simp [evaluate]
  simp only [if_neg e,ha]
  ext l
  rw [column]
  by_cases h : l = j
  · subst l; simp [stdBasisMatrix,col]
  simp [stdBasisMatrix,col,h,Ne.symm h]

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- StrictSlice
section


/-! # Strict equivalence and the equations of the normalized slice -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

variable {π : W →+* k} {r₀ : G →* GLn n k}
    {w : W →+* A} {q : A →+* k} {r s t : G →* GLn n A}

def StrictEq (q : A →+* k) (r s : G →* GLn n A) : Prop :=
  ∃ U : GLn n A, GeneralLinearGroup.map q U = 1 ∧ ∀ g, r g * U = U * s g

theorem StrictEq.refl (q : A →+* k) (r : G →* GLn n A) : StrictEq q r r :=
  ⟨1,map_one _,fun _ ↦ by rw [one_mul,mul_one]⟩

theorem StrictEq.symm (h : StrictEq q r s) : StrictEq q s r := by
  obtain ⟨U,hu,hU⟩ := h
  refine ⟨U⁻¹,by rw [map_inv,hu,inv_one],fun g ↦ ?_⟩
  apply mul_left_cancel (a:=U)
  rw [← mul_assoc,← hU,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one]

theorem StrictEq.trans (h : StrictEq q r s) (h' : StrictEq q s t) : StrictEq q r t := by
  obtain ⟨U,hu,hU⟩ := h
  obtain ⟨V,hv,hV⟩ := h'
  exact ⟨U*V,by rw [map_mul,hu,hv,one_mul],fun g ↦ by
    rw [← mul_assoc,hU,mul_assoc,hV,mul_assoc]⟩

theorem StrictEq.reduction (h : StrictEq q r s) : change q r = change q s := by
  obtain ⟨U,hu,hU⟩ := h
  apply MonoidHom.ext
  intro g
  have e := congrArg (GeneralLinearGroup.map q) (hU g)
  rw [map_mul,map_mul,hu,mul_one,one_mul] at e
  exact e

theorem send_col (a : A →+* B) (i : Fin n) (j : Fin n) : a (col A i j) = col B i j := by
  by_cases h : j = i
  · subst j; rw [col_self,col_self,map_one]
  simp [col,h,Ne.symm h]

theorem column_form (X : Mat n A) (i : Fin n) (t : A)
    (h : X *ᵥ col A i = t • col A i) : X i i = t := by
  have hx := congrFun h i
  rwa [column,Pi.smul_apply,col_self,smul_eq_mul,mul_one] at hx

namespace Columns
variable (C : Columns π r₀)

def Based (C : Columns π r₀) (w : W →+* A) (r : G →* GLn n A) : Prop :=
  let X := evaluate w r C.test
  X *ᵥ col A C.first = X C.first C.first • col A C.first ∧
    ∀ j, evaluate w r (C.acts j) *ᵥ col A C.first = col A j

theorem reduce (hw : q.comp w = π) (hr : change q r = r₀) :
    q.mapMatrix (evaluate w r C.test) = projector k C.first := by
  rw [eval_change _ _ _ _ q hw, hr, C.value]

theorem residual : C.Based π r₀ := by
  refine ⟨?_,C.columns⟩
  rw [C.value,proj_act,col_self]
  simp [projector,stdBasisMatrix]

theorem based_iff :
    C.Based w r ↔
      (∀ j, evaluate w r C.test j C.first =
        evaluate w r C.test C.first C.first * col A C.first j) ∧
      ∀ j l, evaluate w r (C.acts j) l C.first = col A j l := by
  unfold Based
  simp only [funext_iff,column,Pi.smul_apply,smul_eq_mul]

theorem based_change (h : C.Based w r) (b : W →+* B) (f : A →+* B) (he : f.comp w = b) :
    C.Based b (change f r) := by
  obtain ⟨h₁,h₂⟩ := C.based_iff.mp h
  apply C.based_iff.mpr
  constructor
  · intro j
    rw [← eval_change _ _ _ _ f he]
    change f (evaluate w r C.test j C.first) = f (evaluate w r C.test C.first C.first) * _
    rw [h₁ j,map_mul,send_col]
  intro j l
  rw [← eval_change _ _ _ _ f he]
  change f (evaluate w r (C.acts j) l C.first) = _
  rw [h₂,send_col]

end Columns

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- StrictScalar
section


/-! # Uniqueness in a strict conjugacy class over a local algebra -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

variable {π : W →+* k} {r₀ : G →* GLn n k}
    {w : W →+* A} {q : A →+* k} {r s t : G →* GLn n A}

theorem commute_on {U : GLn n A} (hu : ∀ g, r g * U = U * s g)
    (w : W →+* A) (z : SumTerms W G) (v : Vec n A) :
    evaluate w r z *ᵥ (U.val *ᵥ v) = U.val *ᵥ (evaluate w s z *ᵥ v) := by
  rw [mulVec_mulVec,mulVec_mulVec,eval_intertwine w z hu]

theorem strict_scalar {U : GLn n A} (c : A)
    (h : ∀ i : Fin n, U.val *ᵥ col A i = c • col A i) : U.val = c • (1 : Mat n A) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [smul_mulVec_assoc,one_mulVec]
  exact h i

namespace Columns
variable (C : Columns π r₀)

theorem unique [IsLocalHom q] (hw : q.comp w = π)
    (hr : change q r = r₀) (hs : change q s = r₀)
    (ar : C.Based w r) (as' : C.Based w s) (he : StrictEq q r s) : r = s := by
  obtain ⟨U,_,hu⟩ := he
  let v := U.val *ᵥ col A C.first
  let t := evaluate w s C.test C.first C.first
  have ht : q t = 1 := by
    change (q.mapMatrix (evaluate w s C.test)) C.first C.first = 1
    rw [C.reduce hw hs]
    simp [projector,stdBasisMatrix]
  have hv : evaluate w r C.test *ᵥ v = t • v := by
    dsimp only [v,t]
    rw [commute_on hu,as'.1,mulVec_smul]
  have hu' : v = v C.first • col A C.first :=
    line_unique (C.reduce hw hr) ar.1 v t ht hv
  have hx : U.val = v C.first • (1 : Mat n A) := by
    apply strict_scalar
    intro i
    rw [← as'.2 i, ← commute_on hu]
    change evaluate w r (C.acts i) *ᵥ v = _
    rw [show evaluate w r (C.acts i) *ᵥ v =
      evaluate w r (C.acts i) *ᵥ (v C.first • col A C.first) from congrArg _ hu',
      mulVec_smul,ar.2,as'.2]
  apply MonoidHom.ext
  intro g
  refine mul_right_cancel (show r g * U = s g * U from ?_)
  rw [hu]
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,hx,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]

end Columns

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- StrictFrames
section


/-! # A canonical representative of each strict lift over a compact local ring -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

variable {π : W →+* k} {r₀ : G →* GLn n k}
    {w : W →+* A} {q : A →+* k} {r s t : G →* GLn n A}

theorem cancel_column (U : GLn n A) : Function.Injective U.val.mulVec := by
  apply Function.LeftInverse.injective (g:=U.inv.mulVec)
  intro x
  rw [mulVec_mulVec,U.inv_val,one_mulVec]

namespace Columns
variable (C : Columns π r₀)

theorem coords [IsLocalHom q] (hw : q.comp w = π) (hr : change q r = r₀)
    {v : Vec n A} (hv : ∀ j, q (v j) = col k C.first j) :
    ∃ U : GLn n A, GeneralLinearGroup.map q U = 1 ∧
      U.val *ᵥ col A C.first = v ∧
      ∀ j, U.val *ᵥ col A j = evaluate w r (C.acts j) *ᵥ v := by
  let P : Mat n A := Matrix.of fun i j ↦ (evaluate w r (C.acts j) *ᵥ v) i
  have hp : q.mapMatrix P = 1 := by
    apply Matrix.ext
    intro i j
    change q ((evaluate w r (C.acts j) *ᵥ v) i) = (1 : Mat n k) i j
    rw [RingHom.map_mulVec,show q ∘ v = _ from funext hv]
    change (q.mapMatrix (evaluate w r (C.acts j)) *ᵥ col k C.first) i = _
    rw [eval_change _ _ _ _ q hw,hr,C.columns,← column (1 : Mat n k) j i, one_mulVec]
  let hu : IsUnit P := unit_mapped q (by rw [hp];exact isUnit_one)
  have hP (j : Fin n) : P *ᵥ col A j = evaluate w r (C.acts j) *ᵥ v :=
    funext fun i ↦ column P j i
  refine ⟨hu.unit, Units.ext hp,?_,hP⟩
  change P *ᵥ col A C.first = _
  rw [hP,C.identity]
  simp [evaluate]

theorem normalized {U : GLn n A} (hu : ∀ g, r g * U = U * s g)
    {v : Vec n A} {a : A}
    (hv : evaluate w r C.test *ᵥ v = a • v) (huv : U.val *ᵥ col A C.first = v)
    (hcols : ∀ j, U.val *ᵥ col A j = evaluate w r (C.acts j) *ᵥ v) : C.Based w s := by
  have ht : evaluate w s C.test *ᵥ col A C.first = a • col A C.first := by
    apply cancel_column U
    rw [← commute_on hu,mulVec_smul,huv,hv]
  refine ⟨?_,fun j ↦ ?_⟩
  · rw [column_form _ _ _ ht]
    exact ht
  apply cancel_column U
  rw [← commute_on hu,huv,hcols]

theorem normalize [IsLocalHom q] [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
    [CompactSpace A] (hq : IsLocallyConstant q) (hw : q.comp w = π) (hr : change q r = r₀) :
    ∃ s : G →* GLn n A, StrictEq q r s ∧ C.Based w s := by
  obtain ⟨v,a,hv,hav⟩ := eigenvector hq (C.reduce hw hr)
  obtain ⟨U,hU,hv',hc⟩ := C.coords hw hr hv
  let s := (MulAut.conj U⁻¹).toMonoidHom.comp r
  have hu (g) : r g * U = U * s g := by
    change r g * U = U * (U⁻¹ * r g * (U⁻¹)⁻¹)
    rw [inv_inv,← mul_assoc,mul_inv_cancel_left]
  exact ⟨s,⟨U,hU,hu⟩,C.normalized hu hav hv' hc⟩

end Columns

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- DeformationTopology
section





/-! # Topology of complete local algebras with finite residue field -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

open Topology Filter TameGeometry

section
variable [IsLocalRing A] [IsLocalRing B]

omit [IsLocalRing A] in
theorem discrete_level (I : Ideal A) (m : ℕ) :
    letI := I.adicTopology
    IsLocallyConstant (Ideal.Quotient.mk (I ^ m)) := by
  letI := I.adicTopology
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  apply (I.hasBasis_nhds_adic x).mem_iff.mpr
  refine ⟨m,trivial,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact Ideal.Quotient.eq.mpr (by rw [add_sub_cancel_left];exact hy)

theorem residue_lc (q : A →+* k) [IsLocalHom q] :
    letI := (maximalIdeal A).adicTopology
    IsLocallyConstant q := by
  letI := (maximalIdeal A).adicTopology
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  apply ((maximalIdeal A).hasBasis_nhds_adic x).mem_iff.mpr
  refine ⟨1,trivial,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  change y ∈ maximalIdeal A ^ 1 at hy
  rw [pow_one] at hy
  have hz : q y = 0 := by
    by_contra h
    exact hy (isUnit_of_map_unit q _ (isUnit_iff_ne_zero.mpr h))
  exact (map_add q x y).trans (by rw [hz,add_zero])

theorem local_map (f : A →+* B) [IsLocalHom f] :
    letI := (maximalIdeal A).adicTopology
    letI := (maximalIdeal B).adicTopology
    Continuous f := by
  letI := (maximalIdeal A).adicTopology
  letI := (maximalIdeal B).adicTopology
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ((maximalIdeal A).hasBasis_nhds_adic x).tendsto_iff
    ((maximalIdeal B).hasBasis_nhds_adic (f x)) |>.mpr
  intro m _
  refine ⟨m,trivial,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨f y,?_,(map_add f _ _).symm⟩
  have h := Ideal.mem_map_of_mem f (show y ∈ maximalIdeal A ^ m from hy)
  rw [Ideal.map_pow] at h
  exact Ideal.pow_right_mono (Curves.map_local f) m h

theorem separated [IsHausdorff (maximalIdeal A) A] :
    letI := (maximalIdeal A).adicTopology
    T2Space A := by
  letI := (maximalIdeal A).adicTopology
  constructor
  intro x y hxy
  obtain ⟨m,hm⟩ := not_forall.mp (mt (Patch.eq_of_precisions (maximalIdeal A)) hxy)
  let q := Ideal.Quotient.mk (maximalIdeal A ^ m)
  have hl := discrete_level (maximalIdeal A) m
  exact ⟨_,_,hl.isOpen_fiber (q x),hl.isOpen_fiber (q y),rfl,rfl,
    Set.disjoint_left.mpr (fun z hx hy ↦ hm (Eq.trans (Eq.symm hx) hy))⟩

theorem compact [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]
    [Finite (ResidueField A)] :
    letI := (maximalIdeal A).adicTopology
    CompactSpace A := by
  let J := maximalIdeal A
  letI := J.adicTopology
  constructor
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro U _
  haveI : Finite (A ⧸ J) := inferInstanceAs (Finite (ResidueField A))
  have hs (m : ℕ) : ∃ b : A, ∀ᶠ a in (U : Filter A),
      Ideal.Quotient.mk (J ^ m) a = Ideal.Quotient.mk (J ^ m) b := by
    haveI := Ideal.finite_quotient_pow (IsNoetherian.noetherian J) m
    let q := Ideal.Quotient.mk (J ^ m)
    obtain ⟨t,ht⟩ := Ultrafilter.eq_pure_of_finite (U.map q)
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective t
    refine ⟨b,?_⟩
    apply (eventually_map (m:=q) (P:=fun v ↦ v = q b)).mp
    rw [← Ultrafilter.coe_map,ht,Ultrafilter.coe_pure]
    exact eventually_pure.mpr rfl
  choose b hb using hs
  have hc : ∀ {i j : ℕ}, i ≤ j → b i ≡ b j [SMOD (J ^ i • ⊤ : Submodule A A)] := by
    intro i j hij
    obtain ⟨z,hi,hj⟩ := ((hb i).and (hb j)).exists
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, ← hi]
    exact Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right hij (Ideal.Quotient.eq.mp hj))
  obtain ⟨t,ht⟩ := IsPrecomplete.prec' (I:=J) b hc
  refine ⟨t,Set.mem_univ _,(J.hasBasis_nhds_adic t).ge_iff.mpr ?_⟩
  intro i _
  have he := ht i
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq] at he
  filter_upwards [hb i] with x hx
  exact ⟨x-t,Ideal.Quotient.eq.mp (hx.trans he),add_sub_cancel _ _⟩

end

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- DeformationProblem
section


/-! # Strict deformations with a fixed residue field and their universal property -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

variable {π : W →+* k} {r₀ : G →* GLn n k}
    {w : W →+* A} {q : A →+* k} {r s t : G →* GLn n A}

open TameGeometry
variable [TopologicalSpace G]

structure Lift (π : W →+* k) (r₀ : G →* GLn n k) where
  R : Type u
  [ring : CommRing R]
  [loc : IsLocalRing R]
  base : W →+* R
  [local_base : IsLocalHom base]
  red : R →+* k
  [local_red : IsLocalHom red]
  over : OverRing base
  triangle : red.comp base = π
  rep : G →* GLn n R
  continuous : letI := (maximalIdeal R).adicTopology
               Continuous rep
  reduces : change red rep = r₀

attribute [instance] Lift.ring Lift.loc Lift.local_base Lift.local_red

namespace Lift
variable (X : Lift π r₀)

instance noetherian : IsNoetherianRing X.R := X.over.noeth
instance complete : IsAdicComplete (maximalIdeal X.R) X.R := X.over.complete
instance finite : Finite (ResidueField X.R) := X.over.finite

def maps (X Y : Lift π r₀) (f : X.R →+* Y.R) : Prop :=
  IsLocalHom f ∧ f.comp X.base = Y.base ∧ Y.red.comp f = X.red

def Universal (X : Lift π r₀) : Prop :=
  ∀ Y : Lift π r₀, ∃! f : X.R →+* Y.R, X.maps Y f ∧ StrictEq Y.red (change f X.rep) Y.rep

def SliceUniversal (X : Lift π r₀) (C : Columns π r₀) : Prop :=
  C.Based X.base X.rep ∧ ∀ Y : Lift π r₀, C.Based Y.base Y.rep →
    ∃! f : X.R →+* Y.R, X.maps Y f ∧ change f X.rep = Y.rep

def copy (s : G →* GLn n X.R) (hs : StrictEq X.red X.rep s) : Lift π r₀ where
  R := X.R
  base := X.base
  red := X.red
  over := X.over
  triangle := X.triangle
  rep := s
  continuous := by
    letI := (maximalIdeal X.R).adicTopology
    haveI := (maximalIdeal X.R).nonarchimedean
    obtain ⟨U,_,hu⟩ := hs
    exact (show Continuous (fun g ↦ U⁻¹ * (X.rep g * U)) from
      continuous_const.mul (X.continuous.mul continuous_const)).congr
        (fun g ↦ by rw [hu,inv_mul_cancel_left])
  reduces := hs.reduction.symm.trans X.reduces

theorem representative (C : Columns π r₀) :
    ∃ s : G →* GLn n X.R, StrictEq X.red X.rep s ∧ C.Based X.base s := by
  letI := (maximalIdeal X.R).adicTopology
  haveI := (maximalIdeal X.R).nonarchimedean
  haveI : T2Space X.R := separated
  haveI : CompactSpace X.R := compact
  exact C.normalize (residue_lc X.red) X.triangle X.reduces

theorem mapped_reduction {X Y : Lift π r₀} {f : X.R →+* Y.R} (hf : X.maps Y f) :
    change Y.red (change f X.rep) = r₀ := by
  change change (Y.red.comp f) X.rep = _
  rw [hf.2.2,X.reduces]

theorem SliceUniversal.universal {X : Lift π r₀} {C : Columns π r₀}
    (hu : X.SliceUniversal C) : X.Universal := by
  intro Y
  obtain ⟨s,hs,hb⟩ := Y.representative C
  obtain ⟨f,⟨hf,he⟩,hun⟩ := hu.2 (Y.copy s hs) hb
  refine ⟨f,⟨hf,?_⟩,?_⟩
  · change StrictEq Y.red (change f X.rep) Y.rep
    rw [show change f X.rep = s from he]
    exact hs.symm
  rintro g ⟨hg,hg'⟩
  refine hun g ⟨hg,?_⟩
  exact C.unique Y.triangle (mapped_reduction hg) (hs.reduction.symm.trans Y.reduces)
    (C.based_change hu.1 _ _ hg.2.1) hb (hg'.trans hs)
end Lift

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- DeformationWords
section



/-! # From a finite family of generators to evaluations of universal words -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

variable {π : W →+* k} {r₀ : G →* GLn n k}
    {w : W →+* A} {q : A →+* k} {r s t : G →* GLn n A}

open TameGeometry
variable [TopologicalSpace G] {I : Type u} {b : I → G}

structure Coordinates (π : W →+* k) (r₀ : G →* GLn n k) (b : I → G) where
  R : Type u
  [ring : CommRing R]
  [loc : IsLocalRing R]
  base : W →+* R
  [local_base : IsLocalHom base]
  over : OverRing base
  matrix : I → GLn n R
  eval : ∀ L : Lift π r₀, ∃! f : R →+* L.R, IsLocalHom f ∧ f.comp base = L.base ∧
    ∀ i, GeneralLinearGroup.map f (matrix i) = L.rep (b i)

attribute [instance] Coordinates.ring Coordinates.loc Coordinates.local_base

/-- A common finitely generated quotient for all lifts. -/
def Detected (π : W →+* k) (r₀ : G →* GLn n k) (b : I → G) : Prop :=
  ∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
      (j : G → H), Marked.Generates (j ∘ b) ∧
    ∀ L : Lift π r₀, ∃ a : H →* GLn n L.R,
      (letI := (maximalIdeal L.R).adicTopology
       Continuous a) ∧ ∀ g, a (j g) = L.rep g

namespace Coordinates
variable (P : Coordinates π r₀ b)

def plug (P : Coordinates π r₀ b) (L : Lift π r₀) : P.R →+* L.R :=
  (P.eval L).exists.choose

theorem spec (L : Lift π r₀) :
    IsLocalHom (P.plug L) ∧ (P.plug L).comp P.base = L.base ∧
    ∀ i, GeneralLinearGroup.map (P.plug L) (P.matrix i) = L.rep (b i) :=
  (P.eval L).exists.choose_spec

instance isLocal (L : Lift π r₀) : IsLocalHom (P.plug L) := (P.spec L).1

def Words (P : Coordinates π r₀ b) (ω : G → GLn n P.R) : Prop :=
  ∀ (L : Lift π r₀) (g : G), GeneralLinearGroup.map (P.plug L) (ω g) = L.rep g

theorem gl_compact (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [CompactSpace A] [T2Space A] : CompactSpace (GLn n A) := by
  haveI : CompactSpace (Matrix (Fin n) (Fin n) A) :=
    inferInstanceAs (CompactSpace (Fin n → Fin n → A))
  exact PlaceRing.units_compact _

theorem words (h : Detected π r₀ b) : ∃ ω, P.Words ω := by
  obtain ⟨H,gh,th,tg,j,hj,he⟩ := h
  haveI := P.over.noeth
  haveI := P.over.complete
  haveI := P.over.finite
  letI := (maximalIdeal P.R).adicTopology
  haveI := (maximalIdeal P.R).nonarchimedean
  haveI : CompactSpace P.R := compact
  haveI : T2Space P.R := separated
  haveI : CompactSpace (GLn n P.R) := gl_compact _
  obtain ⟨u,hu⟩ := Relative.choose_word.{u} hj P.matrix
  refine ⟨u ∘ j, fun L g ↦ ?_⟩
  letI := (maximalIdeal L.R).adicTopology
  haveI := (maximalIdeal L.R).nonarchimedean
  haveI : T2Space L.R := separated
  obtain ⟨a,ha,hg⟩ := he L
  have hb : Continuous (GeneralLinearGroup.map (n:=Fin n) (P.plug L)) :=
    Continuous.units_map _ (continuous_id.matrix_map (local_map _))
  have hw := hu a (GeneralLinearGroup.map (P.plug L)) ha hb
    (fun i ↦ (hg _).trans ((P.spec L).2.2 i).symm) (j g)
  exact hw.symm.trans (hg g)

end Coordinates

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- SeriesCoordinates
section





/-! # Power series coordinates for the matrices of the generators -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

variable {π : W →+* k} {r₀ : G →* GLn n k}
    {w : W →+* A} {q : A →+* k} {r s t : G →* GLn n A}

open TameGeometry
variable [TopologicalSpace G] {I : Type u} {b : I → G}

open MvPowerSeries Series

theorem coordinates [IsLocalRing W] [IsNoetherianRing W]
    [IsAdicComplete (maximalIdeal W) W] [Finite (ResidueField W)]
    (π : W →+* k) [IsLocalHom π] (hπ : Function.Surjective π)
    (r₀ : G →* GLn n k) (b : I → G) [Fintype I] : Nonempty (Coordinates π r₀ b) := by
  let σ := I × (Fin n × Fin n)
  let R := MvPowerSeries σ W
  haveI := Polar.Presentation.base_local (σ:=σ) (R:=W)
  haveI : IsLocalHom (constantCoeff σ W) :=
    ⟨fun _ h ↦ MvPowerSeries.isUnit_iff_constantCoeff.mpr h⟩
  let d := π.comp (constantCoeff σ W)
  choose z hz using fun i j l ↦ hπ ((r₀ (b i)).val j l)
  let M (i : I) : Mat n R := of fun j l ↦ C σ W (z i j l) + X (i,j,l)
  have hm (i) : d.mapMatrix (M i) = (r₀ (b i)).val := by
    ext j l
    change π (constantCoeff σ W (C σ W (z i j l) + X (i,j,l))) = _
    rw [map_add,constantCoeff_C,constantCoeff_X,add_zero,hz]
  have hu (i) : IsUnit (M i) := unit_mapped d (by rw [hm]; exact (r₀ (b i)).isUnit)
  refine ⟨⟨R,C σ W,⟨Filtration.series_noetherian,Filtration.series_complete,
    Polar.residue_series,?_⟩,fun i ↦ (hu i).unit,?_⟩⟩
  · intro y
    obtain ⟨a,rfl⟩ := residue_surjective y
    exact ⟨constantCoeff σ W a,(ResidueField.map_residue _ _).symm.trans
      (Polar.Presentation.residue_constant a)⟩
  intro L
  let y (x : σ) := (L.rep (b x.1)).val x.2.1 x.2.2 - L.base (z x.1 x.2.1 x.2.2)
  have hy (x : σ) : y x ∈ maximalIdeal L.R := by
    rintro (u : IsUnit (y x))
    apply (u.map L.red).ne_zero
    have hr := DFunLike.congr_fun L.reduces (b x.1)
    have hr' : L.red ((L.rep (b x.1)).val x.2.1 x.2.2) = _ :=
      congrArg (fun a : GLn n k ↦ a.val x.2.1 x.2.2) hr
    unfold y
    rw [map_sub,hr',← RingHom.comp_apply,L.triangle,hz]
    exact sub_self _
  obtain ⟨f,hf,he⟩ := at_complete (maximalIdeal L.R) L.base y hy
  refine ⟨f,⟨toward_finite _,RingHom.ext hf,fun i ↦ ?_⟩,?_⟩
  · apply Units.ext
    ext j l
    change f (C σ W (z i j l) + X (i,j,l)) = _
    rw [map_add,hf,he]
    exact add_sub_cancel _ _
  rintro g ⟨_,hg,h⟩
  apply power_unique (hg.trans (RingHom.ext hf).symm)
  · rintro ⟨i,j,l⟩
    have e := congrArg (fun a : GLn n L.R ↦ a.val j l) (h i)
    change g (C σ W (z i j l) + X (i,j,l)) = _ at e
    rw [map_add,← RingHom.comp_apply,hg] at e
    rw [he]
    exact eq_sub_iff_add_eq'.mpr e
  intro i
  rw [he]
  exact hy _


end BUFM.PositiveBG.Deformation.Mazur
end
end


-- TestingMaps
section


/-! # The quotient by the equations satisfied in every normalized lift -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

variable {π : W →+* k} {r₀ : G →* GLn n k}
    {w : W →+* A} {q : A →+* k} {r s t : G →* GLn n A}

open TameGeometry
variable [TopologicalSpace G] {I : Type u} {b : I → G}

def reference [Finite k] (π : W →+* k) [IsLocalHom π] (hπ : Function.Surjective π)
    (r₀ : G →* GLn n k) (hr : IsLocallyConstant r₀) : Lift π r₀ where
  R := k
  base := π
  red := RingHom.id k
  over := ⟨inferInstance,by rw [maximalIdeal_eq_bot];infer_instance,
    Finite.of_surjective _ residue_surjective,residue_surjective.comp hπ⟩
  triangle := rfl
  rep := r₀
  continuous := by
    letI := (maximalIdeal k).adicTopology
    exact hr.continuous
  reduces := rfl

theorem same_residue [IsLocalRing A] (hw : OverRing w)
    {d e : A →+* k} [IsLocalHom d] [IsLocalHom e] (h : d.comp w = e.comp w) : d = e := by
  apply RingHom.ext
  intro x
  obtain ⟨a,ha⟩ := hw.onto (residue A x)
  have hs : w a - x ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff,map_sub]
    exact sub_eq_zero.mpr ha
  have hv (q : A →+* k) [IsLocalHom q] : q (w a) = q x := by
    rw [← sub_eq_zero,← map_sub]
    by_contra hn
    exact hs (isUnit_of_map_unit q _ (isUnit_iff_ne_zero.mpr hn))
  exact (hv d).symm.trans ((DFunLike.congr_fun h a).trans (hv e))

/-- Either retain the frame, or cut out the strict slice. -/
inductive Condition (π : W →+* k) (r₀ : G →* GLn n k) where
  | framed
  | strict (c : Columns π r₀)

def Condition.Based (C : Condition π r₀) (w : W →+* A) (r : G →* GLn n A) : Prop :=
  match C with
  | .framed => True
  | .strict c => c.Based w r

theorem Condition.residual (C : Condition π r₀) : C.Based π r₀ := by
  cases C with
  | framed => exact trivial
  | strict c => exact c.residual

def Condition.Represents (C : Condition π r₀) (X : Lift π r₀) : Prop :=
  C.Based X.base X.rep ∧ ∀ Y : Lift π r₀, C.Based Y.base Y.rep →
    ∃! f : X.R →+* Y.R, X.maps Y f ∧ change f X.rep = Y.rep

structure Tests (P : Coordinates π r₀ b) (C : Condition π r₀) where
  R : Type u
  [ring : CommRing R]
  [loc : IsLocalRing R]
  z : P.R →+* R
  onto : Function.Surjective z
  f : ∀ L : Lift π r₀, C.Based L.base L.rep → R →+* L.R
  fact : ∀ L h, (f L h).comp z = P.plug L
  sep : ∀ {x y : R}, (∀ L h, f L h x = f L h y) → x = y

attribute [instance] Tests.ring Tests.loc

theorem tests (P : Coordinates π r₀ b) (C : Condition π r₀)
    (L₀ : Lift π r₀) (h₀ : C.Based L₀.base L₀.rep) : Nonempty (Tests P C) := by
  let J : Ideal P.R := ⨅ L : Lift π r₀, ⨅ _ : C.Based L.base L.rep, RingHom.ker (P.plug L)
  have hj (L : Lift π r₀) (h : C.Based L.base L.rep) : J ≤ RingHom.ker (P.plug L) :=
    iInf_le_of_le L (iInf_le _ h)
  haveI := Ideal.Quotient.nontrivial
    (ne_top_of_le_ne_top (RingHom.ker_ne_top _) (hj L₀ h₀))
  haveI := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let f (L : Lift π r₀) (h : C.Based L.base L.rep) :=
    Ideal.Quotient.lift J (P.plug L) (fun _ hx ↦ hj L h hx)
  refine ⟨⟨P.R ⧸ J,Ideal.Quotient.mk J,Ideal.Quotient.mk_surjective,f,
    fun _ _ ↦ rfl,?_⟩⟩
  intro x y h
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  apply Ideal.Quotient.eq.mpr
  simp only [J,Ideal.mem_iInf,RingHom.mem_ker,map_sub,sub_eq_zero]
  exact h


end BUFM.PositiveBG.Deformation.Mazur
end
end


-- UniversalGraph
section


/-! # Continuity on the quotient detected by all normalized specializations -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

variable {π : W →+* k} {r₀ : G →* GLn n k}
    {w : W →+* A} {q : A →+* k} {r s t : G →* GLn n A}

open TameGeometry
variable [TopologicalSpace G] {I : Type u} {b : I → G}

namespace Tests
variable {P : Coordinates π r₀ b} {C : Condition π r₀} (T : Tests P C)

abbrev ground (T : Tests P C) := T.z.comp P.base
instance localz : IsLocalHom T.z := IsLocalHom.of_surjective _ T.onto
instance localf (L : Lift π r₀) (h : C.Based L.base L.rep) : IsLocalHom (T.f L h) :=
  Series.toward_finite _

theorem over : OverRing T.ground := P.over.quotient T.onto

theorem line (L : Lift π r₀) (h : C.Based L.base L.rep) :
    (T.f L h).comp T.ground = L.base := by
  rw [ground,← RingHom.comp_assoc,T.fact,(P.spec L).2.1]

theorem glsep {x y : GLn n T.R}
    (h : ∀ L a, GeneralLinearGroup.map (T.f L a) x = GeneralLinearGroup.map (T.f L a) y) :
    x = y := by
  apply Units.ext
  ext j l
  exact T.sep (fun L a ↦ congrArg (fun v : GLn n L.R ↦ v.val j l) (h L a))

theorem continuous (r : G →* GLn n T.R)
    (h : ∀ L a, change (T.f L a) r = L.rep) :
    letI := (maximalIdeal T.R).adicTopology
    Continuous r := by
  haveI := T.over.noeth
  haveI := T.over.complete
  haveI := T.over.finite
  letI := (maximalIdeal T.R).adicTopology
  haveI := (maximalIdeal T.R).nonarchimedean
  haveI : CompactSpace T.R := compact
  haveI : T2Space T.R := separated
  haveI : CompactSpace (GLn n T.R) := Coordinates.gl_compact _
  let S := {t : G × GLn n T.R | r t.1 = t.2}
  have he : S = ⋂ (L : Lift π r₀) (a : C.Based L.base L.rep),
      {t : G × GLn n T.R | L.rep t.1 = GeneralLinearGroup.map (T.f L a) t.2} := by
    ext t
    simp only [S, Set.mem_setOf_eq,Set.mem_iInter]
    have eq (L a) : GeneralLinearGroup.map (T.f L a) (r t.1) = L.rep t.1 :=
      DFunLike.congr_fun (h L a) _
    exact ⟨fun e L a ↦ by rw [← e,eq],fun hh ↦ T.glsep (fun L a ↦ (eq L a).trans (hh L a))⟩
  have hc : IsClosed S := by
    rw [he]
    apply isClosed_iInter
    intro L
    letI := (maximalIdeal L.R).adicTopology
    haveI := (maximalIdeal L.R).nonarchimedean
    haveI : T2Space L.R := separated
    apply isClosed_iInter
    intro a
    have hf : Continuous (GeneralLinearGroup.map (n:=Fin n) (T.f L a)) :=
      Continuous.units_map _ (continuous_id.matrix_map (local_map _))
    exact isClosed_eq (L.continuous.comp continuous_fst) (hf.comp continuous_snd)
  apply continuous_iff_isClosed.mpr
  intro s hs
  have hp : r ⁻¹' s = Prod.fst '' (S ∩ Prod.snd ⁻¹' s) := by
    ext g
    constructor
    · exact fun hg ↦ ⟨(g,r g),⟨rfl,hg⟩,rfl⟩
    rintro ⟨⟨g',x⟩,⟨hx,hg⟩,rfl⟩
    change r g' ∈ s
    rw [show r g' = x from hx]
    exact hg
  rw [hp]
  exact isClosedMap_fst_of_compactSpace _ (hc.inter (hs.preimage continuous_snd))

end Tests


end BUFM.PositiveBG.Deformation.Mazur
end
end


-- UniversalSpecialization
section


/-! # The universal matrices obey the group law and the normalization equations -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

variable {π : W →+* k} {r₀ : G →* GLn n k}
    {w : W →+* A} {q : A →+* k} {r s t : G →* GLn n A}

open TameGeometry
variable [TopologicalSpace G] {I : Type u} {b : I → G}

namespace Tests
variable {P : Coordinates π r₀ b} {C : Condition π r₀} (T : Tests P C)

theorem realize (hd : Detected π r₀ b) :
    ∃ r : G →* GLn n T.R, ∀ L h, change (T.f L h) r = L.rep := by
  obtain ⟨ω,hω⟩ := P.words hd
  let v := fun g ↦ GeneralLinearGroup.map T.z (ω g)
  have e (L h g) : GeneralLinearGroup.map (T.f L h) (v g) = L.rep g := by
    change GeneralLinearGroup.map ((T.f L h).comp T.z) (ω g) = _
    rw [T.fact]
    exact hω _ _
  refine ⟨⟨⟨v,?_⟩,?_⟩,fun L h ↦ MonoidHom.ext (e L h)⟩
  · exact T.glsep (fun L h ↦ by rw [e,map_one,map_one])
  intro x y
  exact T.glsep (fun L h ↦ by rw [map_mul,e,e,e,map_mul])

theorem equations (r : G →* GLn n T.R) (h : ∀ L a, change (T.f L a) r = L.rep) :
    C.Based T.ground r := by
  have hb (L a) (z : SumTerms W G) (j l) :
      T.f L a (evaluate T.ground r z j l) = evaluate L.base L.rep z j l := by
    change (T.f L a).mapMatrix (evaluate T.ground r z) j l = _
    rw [eval_change _ _ _ _ _ (T.line L a),h]
  cases C with
  | framed => exact trivial
  | strict c =>
   apply c.based_iff.mpr
   constructor
   · intro j
     apply T.sep
     intro L a
     rw [map_mul,send_col,hb,hb]
     exact (c.based_iff.mp a).1 _
   intro j l
   apply T.sep
   intro L a
   rw [hb,send_col]
   exact (c.based_iff.mp a).2 _ _

theorem unique (r : G →* GLn n T.R) (h : ∀ L a, change (T.f L a) r = L.rep)
    (L : Lift π r₀) (a : C.Based L.base L.rep) (g : T.R →+* L.R) [IsLocalHom g]
    (hg : g.comp T.ground = L.base) (hu : change g r = L.rep) : g = T.f L a := by
  have hv (i : I) : GeneralLinearGroup.map T.z (P.matrix i) = r (b i) := by
    apply T.glsep
    intro Y c
    change GeneralLinearGroup.map ((T.f Y c).comp T.z) (P.matrix i) = _
    rw [T.fact,(P.spec Y).2.2]
    exact (DFunLike.congr_fun (h Y c) (b i)).symm
  have e : g.comp T.z = (T.f L a).comp T.z := by
    rw [T.fact]
    apply (P.eval L).unique _ (P.spec L)
    refine ⟨inferInstance,hg,fun i ↦ ?_⟩
    change GeneralLinearGroup.map g (GeneralLinearGroup.map T.z (P.matrix i)) = _
    rw [hv]
    exact DFunLike.congr_fun hu _
  apply RingHom.ext
  intro x
  obtain ⟨z,rfl⟩ := T.onto x
  exact DFunLike.congr_fun e z

end Tests


end BUFM.PositiveBG.Deformation.Mazur
end
end


-- DetectedRepresentability
section


/-! # Strict representability of the deformation problem on a detected family -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

variable {π : W →+* k} {r₀ : G →* GLn n k}
    {w : W →+* A} {q : A →+* k} {r s t : G →* GLn n A}

open TameGeometry
variable [TopologicalSpace G] {I : Type u} {b : I → G}

theorem represent (C : Condition π r₀) [IsLocalRing W] [IsNoetherianRing W] [Finite k]
    [IsAdicComplete (maximalIdeal W) W] [Finite (ResidueField W)] [IsLocalHom π] [Fintype I]
    (hπ : Function.Surjective π)
    (hr : IsLocallyConstant r₀) (hd : Detected π r₀ b) :
    ∃ X : Lift π r₀, C.Represents X := by
  obtain ⟨P⟩ := coordinates π hπ r₀ b
  let Z := reference π hπ r₀ hr
  have hz : C.Based Z.base Z.rep := C.residual
  obtain ⟨T⟩ := tests P C Z hz
  obtain ⟨r,h⟩ := T.realize hd
  let d := Z.red.comp (T.f Z hz)
  have hd' (L : Lift π r₀) (a : C.Based L.base L.rep) : (L.red.comp (T.f L a)).comp T.ground = π := by
    rw [RingHom.comp_assoc,T.line,L.triangle]
  have he : change d r = r₀ := by
    change change Z.red (change (T.f Z hz) r) = _
    rw [h,Z.reduces]
  let X : Lift π r₀ :=
    ⟨T.R,T.ground,d,T.over,hd' Z hz,r,T.continuous r h,he⟩
  refine ⟨X,T.equations r h,?_⟩
  intro L a
  refine ⟨T.f L a,⟨⟨inferInstance,T.line L a,
    same_residue T.over ((hd' L a).trans (hd' Z hz).symm)⟩,h L a⟩,?_⟩
  rintro g ⟨⟨hg,hg',_⟩,he'⟩
  exact T.unique r h L a g hg' he'

theorem universal_of_detected [IsLocalRing W] [IsNoetherianRing W] [Finite k]
    [IsAdicComplete (maximalIdeal W) W] [Finite (ResidueField W)] [IsLocalHom π] [Fintype I]
    (hπ : Function.Surjective π) (hn : 0 < n) (hi : Absolute r₀)
    (hr : IsLocallyConstant r₀) (hd : Detected π r₀ b) :
    ∃ X : Lift π r₀, X.Universal := by
  obtain ⟨C⟩ := columns_exist hπ hn hi
  obtain ⟨X,hX⟩ := represent (.strict C) hπ hr hd
  exact ⟨X,Lift.SliceUniversal.universal (C:=C) hX⟩

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- StrictPrimaryKernel
section






/-! # The residual kernel is primary at every congruence level -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

variable {π : W →+* k} {r₀ : G →* GLn n k}
    {w : W →+* A} {q : A →+* k} {r s t : G →* GLn n A}

variable [IsLocalRing A]

theorem nil_at_level (q : A →+* k) (M : Mat n A)
    (h : q.mapMatrix M = 0) (m : ℕ) :
    ((Ideal.Quotient.mk (maximalIdeal A ^ m)).mapMatrix M) ^ m = 0 := by
  have e (j l) : M j l ∈ maximalIdeal A := by
    intro hu
    exact (IsUnit.map q hu).ne_zero (congrFun (congrFun h j) l)
  have b (m : ℕ) (j l) : (M ^ m) j l ∈ maximalIdeal A ^ m := by
    induction m generalizing j l with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,pow_succ,Matrix.mul_apply]
      exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_mul (ih j i) (e i l)
  rw [← map_pow]
  ext j l
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (b _ _ _)

theorem pow_level [Fact p.Prime] [CharP k p] {g : G}
    (h : change q r g = 1) (m : ℕ) :
    change (Ideal.Quotient.mk (maximalIdeal A ^ m)) r g ^ (p^(2*m)) = 1 := by
  have hp : q.mapMatrix (p : Mat n A) = 0 := by
    rw [map_natCast,← map_natCast (algebraMap k (Mat n k)),CharP.cast_eq_zero _ p,map_zero]
  have hx : q.mapMatrix ((r g).val - 1) = 0 := by
    rw [map_sub,map_one,show q.mapMatrix (r g).val = 1 from congrArg Units.val h,sub_self]
  have hp' := nil_at_level q _ hp m
  have hx' := nil_at_level q _ hx m
  rw [map_natCast] at hp'
  rw [map_sub,map_one] at hx'
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_one]
  simpa only [add_sub_cancel] using Precision.substitute (p:=p) le_rfl hp' hx'

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- GaloisDetection
section



/-! # One finitely generated Galois quotient suffices for every complete lift -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}
open TameGeometry Boston Primes Topology
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
    {π : W →+* k} {r₀ : GKS K S →* GLn n k} [Fact p.Prime] [CharP k p]

theorem through (M : Source S p (r₀.comp (projection S))) (X : Lift π r₀) :
    M.π.ker ≤ (X.rep.comp (projection S)).ker := by
  let r := X.rep.comp (projection S)
  have ha : AdicContinuous r := (pullback_continuous _).mp X.continuous
  intro g hg
  apply Units.ext
  ext i j
  apply Patch.eq_of_precisions (maximalIdeal X.R)
  intro m
  let f := Ideal.Quotient.mk (maximalIdeal X.R ^ m)
  have hl : IsLocallyConstant (change f r) :=
    Marked.lc_of_open (a:=change f r) (open_level ha m)
  have h : change f r g = 1 := by
    apply M.through hl _ _ hg
    · intro v hv w hw a h
      change GeneralLinearGroup.map f (X.rep (projection S a)) = 1
      rw [(restricted S).unramified hv w hw a h,map_one,map_one]
    intro x hx
    refine ⟨2*m,pow_level (q:=X.red) ?_ m⟩
    change change X.red X.rep (projection S x) = _
    rw [X.reduces]
    exact hx
  exact (change_one _ _).mp h i j

include p in
theorem detect (π : W →+* k) (H : AbelianExponent.{u}) (hS : S.Finite)
    (hr : IsLocallyConstant r₀) :
    ∃ (I : Type u) (_ : Fintype I) (b : I → GKS K S), Detected π r₀ b := by
  have hd : IsLocallyConstant (r₀.comp (projection S)) :=
    hr.comp_continuous (restricted S).quotient.continuous
  obtain ⟨M⟩ := Source.exists_of_unramified p hd (S:=S) (factors_unramified _)
  let O : OpenSubgroup M.G := ⟨M.a.ker,M.finite.isOpen_fiber 1⟩
  obtain ⟨I,fi,b,hb⟩ := (M.control H hS O le_rfl).enlarge
  obtain ⟨d,_,ed⟩ := M.E.restricted.compare (restricted S) (Set.Subset.refl S)
  let j := M.E.β.comp d
  have ej (g) : j (projection S g) = M.π g :=
    (congrArg M.E.β (ed g)).trans (M.E.fixed g).symm
  choose t ht using fun i ↦ M.onto.surjective (b i)
  refine ⟨I,fi,(projection S) ∘ t,M.G,inferInstance,inferInstance,inferInstance,j,?_,?_⟩
  · rwa [show (j ∘ ((projection S) ∘ t)) = b from funext fun i ↦ (ej _).trans (ht i)]
  intro X
  let r := X.rep.comp (projection S)
  let E := MonoidHom.liftOfSurjective (G₃:=GLn n X.R) M.π M.onto.surjective
  let a := E ⟨r,through M X⟩
  have e : a.comp M.π = r := congrArg Subtype.val (E.symm_apply_apply ⟨r,through M X⟩)
  refine ⟨a,?_,?_⟩
  · letI := (maximalIdeal X.R).adicTopology
    apply M.onto.continuous_iff.mpr
    exact (X.continuous.comp (restricted S).quotient.continuous).congr
      fun x ↦ (DFunLike.congr_fun e x).symm
  intro g
  obtain ⟨z,rfl⟩ := (restricted S).quotient.surjective g
  rw [ej]
  exact DFunLike.congr_fun e _

end BUFM.PositiveBG.Deformation.Mazur
end
end
