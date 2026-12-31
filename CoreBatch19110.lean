import CoreBatch18132
import CoreBatch16148


-- RedIEBaire
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
variable {r : Bool} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

abbrev CMats.{a} (m : ℕ) := Matrix (Ix.{a} m) (Ix.{a} m) ℂ

lemma locallyCompactGL (m : ℕ) : LocallyCompactSpace (GLc.{u} m) := by
  let D := {p : CMats.{u} m × CMats.{u} m | p.1 * p.2 = 1 ∧ p.2 * p.1 = 1}
  have hc : IsClosed D :=
    (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
      (isClosed_eq (continuous_snd.mul continuous_fst) continuous_const)
  let H : GLc.{u} m ≃ₜ D :=
    { toFun := fun g => ⟨(g.val,g.inv),g.val_inv,g.inv_val⟩
      invFun := fun p => ⟨p.val.1,p.val.2,p.prop.1,p.prop.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (Units.continuous_val.prodMk Units.continuous_coe_inv).subtype_mk _
      continuous_invFun := Units.continuous_iff.mpr
        ⟨continuous_subtype_val.fst,continuous_subtype_val.snd⟩ }
  letI : LocallyCompactSpace (CMats.{u} m) :=
    inferInstanceAs (LocallyCompactSpace (Ix.{u} m → Ix.{u} m → ℂ))
  letI := hc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  exact H.isClosedEmbedding.locallyCompactSpace

lemma closed_group (b : Bool) (m : ℕ) : IsClosed (group.{u} b m : Set (GLc.{u} m)) := by
  have he : (group.{u} b m : Set (GLc.{u} m)) =
      ⋂ (_ : b = true), ⋂ j, ⋂ k, {g : GLc.{u} m | conj (g.val j k) = g.val j k} := by
    ext g
    simp only [mem_iInter, mem_setOf_eq]
    constructor
    · intro hg hb j k
      exact congrArg (fun z : GLc.{u} m => z.val j k) (hg hb)
    · intro hg hb
      apply Units.ext
      exact Matrix.ext fun j k => hg hb j k
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun j => isClosed_iInter fun k =>
    isClosed_eq (Complex.continuous_conj.comp (Units.continuous_val.matrix_elem j k))
      (Units.continuous_val.matrix_elem j k)

theorem baire_group (b : Bool) (m : ℕ) : BaireSpace (group.{u} b m) := by
  letI := locallyCompactGL.{u} m
  letI := (closed_group.{u} b m).isClosedEmbedding_subtypeVal.locallyCompactSpace
  infer_instance

end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end


end


-- RedIEFinite
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
variable {r : Bool} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

open Duality
variable [Module ℝ V] [IsScalarTower ℝ Coefficient.{u} V]

theorem compactShifts (h : SmoothBounded B i) :
    Analytic.Shifts i (rotations.{u} r n : Set (group.{u} r n)) := by
  apply Analytic.shifts_of_finite
  intro x
  obtain ⟨D,hD,hd⟩ := B.finite x
  exact ⟨D,hD,fun g hg => ⟨B.compact ⟨g,hg⟩ x,hd _,h.compact _ x⟩⟩

def scalarEntries (r : Bool) (n : ℕ) : Set (group.{u} r n) :=
  {g | ∃ z : torus r, g.val.val = Matrix.scalar (Ix.{u} n) z.val.val}

theorem scalarShifts (h : SmoothBounded B i) :
    Analytic.Shifts i (scalarEntries.{u} r n) := by
  apply Analytic.shifts_of_finite
  intro x
  refine ⟨Submodule.span Coefficient.{u} {x},FiniteDimensional.span_singleton _ _,?_⟩
  rintro g ⟨z,hz⟩
  obtain ⟨c,hc,e⟩ := h.central z g hz
  refine ⟨(ULift.up c : Coefficient.{u}) • x,
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _)),?_⟩
  rw [map_smul, e]
  rfl

variable {I : Type*} [Fintype I]

def generated (p : I → ℝ → group.{u} r n) : Prop :=
  Submonoid.closure ((⋃ j, range (p j)) ∪ scalarEntries r n ∪ (rotations r n : Set _)) = ⊤

theorem viaSeed (h : SmoothBounded B i)
    {p : I → ℝ → group.{u} r n} {D : I → Module.End ℝ V}
    (ho : ∀ j, p j 0 = 1) (hm : ∀ j t s, p j (t+s) = p j t * p j s)
    (hd : ∀ j x, HasDerivAt (fun t => Analytic.shift _ (p j t) (i x)) (i (D j x)) 0)
    (hs : ∀ x, Energy.Seed D x) (hg : generated p) :
    Nonempty (Analytic.Extension i) := by
  letI := baire_group.{u} r n
  have h' := Analytic.shifts_of_seed p D ho hm hd hs
  exact ⟨(Analytic.Integrated.of_tame _ ((h'.union (scalarShifts h)).union
    (compactShifts h)) hg).extend⟩

end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end


end


-- RedIEFlow
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
variable {r : Bool} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

open Duality
def Legal (r : Bool) (z : ℂ) : Prop := r = true → conj z = z

lemma Legal.zero (r : Bool) : Legal r 0 := fun _ => map_zero _
lemma Legal.one (r : Bool) : Legal r 1 := fun _ => map_one _
lemma Legal.real (r : Bool) (x : ℝ) : Legal r (x:ℂ) := fun _ => Complex.conj_ofReal x

variable {z w : ℂ}
lemma Legal.add (h : Legal r z) (k : Legal r w) : Legal r (z+w) :=
  fun e => by rw [map_add,h e,k e]
lemma Legal.sub (h : Legal r z) (k : Legal r w) : Legal r (z-w) :=
  fun e => by rw [map_sub,h e,k e]
lemma Legal.mul (h : Legal r z) (k : Legal r w) : Legal r (z*w) :=
  fun e => by rw [map_mul,h e,k e]
lemma Legal.div (h : Legal r z) (k : Legal r w) : Legal r (z/w) :=
  fun e => by rw [map_div₀,h e,k e]
lemma Legal.exp (h : Legal r z) : Legal r (Complex.exp z) := fun e => by
  rw [← Complex.exp_conj,h e]

lemma legal_entry (g : group.{u} r n) (a b : Ix.{u} n) : Legal r (g.val.val a b) :=
  fun e => congrArg (fun z : GLc.{u} n => z.val a b) (g.prop e)

abbrev Vel.{a} (m : ℕ) := Ix.{a} m → Ix.{a} m → ℂ

def read (g : group.{u} r n) : Vel.{u} n := g.val.val

lemma eq_read {g k : group.{u} r n} (h : read g = read k) : g = k :=
  Subtype.ext (Units.ext h)

structure Flow (p : ℝ → group.{u} r n) (X : CMats.{u} n) : Prop where
  start : p 0 = 1
  add : ∀ t a, p (t+a) = p t * p a
  smooth : ∀ j k, ContDiff ℝ ∞ (fun t => (p t).val.val j k)
  velocity : ∀ j k, HasDerivAt (fun t => (p t).val.val j k) (X j k) 0

variable {p : ℝ → group.{u} r n} {X : CMats.{u} n}

lemma Flow.derived (h : Flow p X) (hd : ∀ t, GeneralLinearGroup.det (p t).val = 1) :
    DerivedPath p :=
  ⟨h.start,h.add,hd,fun j k => (h.velocity j k).differentiableAt⟩

lemma Flow.inv (h : Flow p X) (t : ℝ) : (p t)⁻¹ = p (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← h.add,add_neg_cancel,h.start])

lemma Flow.smoothInv (h : Flow p X) (j k : Ix.{u} n) :
    ContDiff ℝ ∞ (fun t => ((p t).val)⁻¹.val j k) := by
  change ContDiff ℝ ∞ (fun t => ((p t)⁻¹).val.val j k)
  simp_rw [h.inv]
  exact (h.smooth j k).comp contDiff_id.neg

lemma Flow.continuous (h : Flow p X) : Continuous p := by
  apply continuous_induced_rng.mpr
  exact Units.continuous_iff.mpr
    ⟨continuous_matrix fun j k => (h.smooth j k).continuous,
      continuous_matrix fun j k => (h.smoothInv j k).continuous⟩

lemma Flow.deriv (h : Flow p X) :
    HasDerivAt (fun t => read (p t)) (show Vel.{u} n from X) 0 :=
  hasDerivAt_pi.mpr fun j => hasDerivAt_pi.mpr fun k => h.velocity j k

end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end


end


-- RedIEDiagonal
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
variable {r : Bool} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

open Duality FormTests.Pivot

def scaleGL (f : Ix.{u} n → ℂˣ) (h : ∀ j, Legal r (f j).val) : group.{u} r n :=
  ⟨diag f, fun e => by
    apply Units.ext
    apply Matrix.ext
    intro j k
    change conj (diagonal (fun j => (f j).val) j k) = diagonal (fun j => (f j).val) j k
    rw [diagonal_apply]
    split
    · exact h _ e
    exact map_zero _⟩

lemma scaleGL_val (f : Ix.{u} n → ℂˣ) (h : ∀ j, Legal r (f j).val) :
    (scaleGL f h).val.val = diagonal (fun j => (f j).val) := rfl

def exponential (z : ℂ) (t : ℝ) : ℂˣ :=
  Units.mk0 (Complex.exp (t*z)) (Complex.exp_ne_zero _)

def dilation (z : Ix.{u} n → ℂ) (h : ∀ j, Legal r (z j)) (t : ℝ) : group.{u} r n :=
  scaleGL (fun j => exponential (z j) t) (fun j => ((Legal.real _ t).mul (h j)).exp)

lemma dilation_val (z : Ix.{u} n → ℂ) (h : ∀ j, Legal r (z j)) (t : ℝ) :
    (dilation z h t).val.val = diagonal (fun j => Complex.exp (t*z j)) := rfl

lemma diagonal_flow (z : Ix.{u} n → ℂ) (h : ∀ j, Legal r (z j)) :
    Flow (dilation z h) (diagonal z) where
  start := by
    apply Subtype.ext
    change diag (fun j => exponential (z j) 0) = 1
    have ho : (fun j => exponential (z j) 0) = 1 := by
      funext j
      apply Units.ext
      simp [exponential]
    rw [ho,map_one]
  add t a := by
    apply Subtype.ext
    change diag (fun j => exponential (z j) (t+a)) =
      diag (fun j => exponential (z j) t) * diag (fun j => exponential (z j) a)
    rw [← map_mul]
    congr 1
    funext j
    apply Units.ext
    simp [exponential,add_mul,Complex.exp_add]
  smooth j k := by
    simp_rw [dilation_val,diagonal_apply]
    split
    · exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
    exact contDiff_const
  velocity j k := by
    simp_rw [dilation_val,diagonal_apply]
    split
    · simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp).mul_const (z j)).cexp
    exact hasDerivAt_const _ _

lemma diagonal_derived (z : Ix.{u} n → ℂ) (h : ∀ j, Legal r (z j))
    (hs : ∑ j, z j = 0) : DerivedPath (dilation z h) := by
  apply (diagonal_flow z h).derived
  intro t
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply, dilation_val, det_diagonal, ← Complex.exp_sum,
      ← Finset.mul_sum, hs, mul_zero, Complex.exp_zero]
  rfl

lemma scalar_dilation (z : ℂ) (hz : Legal r z) (t : ℝ) :
    dilation (fun _ => z) (fun _ => hz) t ∈ scalarEntries.{u} r n := by
  have h : exponential z t ∈ torus r := by
    intro e
    exact Units.ext (((Legal.real _ t).mul hz).exp e)
  exact ⟨⟨_,h⟩,rfl⟩

lemma split_dilation (z w : Ix.{u} n → ℂ) (h : ∀ j, Legal r (z j))
    (k : ∀ j, Legal r (w j)) (t : ℝ) :
    dilation z h t = dilation w k t *
      dilation (fun j => z j - w j) (fun j => (h j).sub (k j)) t := by
  apply Subtype.ext
  change diag (fun j => exponential (z j) t) =
    diag (fun j => exponential (w j) t) * diag (fun j => exponential (z j - w j) t)
  rw [← map_mul]
  congr 1
  funext j
  apply Units.ext
  change Complex.exp _ = Complex.exp _ * Complex.exp _
  rw [← Complex.exp_add,← mul_add,add_sub_cancel]

end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end


end


-- RedIEAxes
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
variable {r : Bool} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

def shear (a b : Ix.{u} n) (hab : a ≠ b) (z : ℂ) (hz : Legal r z) (t : ℝ) :
    group.{u} r n := by
  refine ⟨⟨transvection a b (t*z), transvection a b (-(t*z)), ?_, ?_⟩, ?_⟩
  · rw [transvection_mul_transvection_same a b hab, add_neg_cancel, transvection_zero]
  · rw [transvection_mul_transvection_same a b hab, neg_add_cancel, transvection_zero]
  intro e
  apply Units.ext
  apply Matrix.ext
  intro j k
  change conj (transvection a b (t*z) j k) = transvection a b (t*z) j k
  simp only [transvection, add_apply, one_apply, stdBasisMatrix, of_apply, map_add]
  split_ifs <;> simp [hz e]

lemma shear_val (a b : Ix.{u} n) (hab : a ≠ b) (z : ℂ) (hz : Legal r z) (t : ℝ) :
    (shear a b hab z hz t).val.val = transvection a b (t*z) := rfl

lemma shear_entry (a b : Ix.{u} n) (hab : a ≠ b) (z : ℂ) (hz : Legal r z)
    (t : ℝ) (j k : Ix.{u} n) :
    (shear a b hab z hz t).val.val j k = (1 : CMats.{u} n) j k +
      (t:ℂ) * stdBasisMatrix a b z j k := by
  rw [shear_val, transvection, add_apply]
  simp [stdBasisMatrix, mul_ite]

lemma shear_flow (a b : Ix.{u} n) (hab : a ≠ b) (z : ℂ) (hz : Legal r z) :
    Flow (shear a b hab z hz) (stdBasisMatrix a b z) where
  start := by
    apply Subtype.ext
    apply Units.ext
    rw [shear_val, Complex.ofReal_zero, zero_mul, transvection_zero]
    rfl
  add t s := by
    apply Subtype.ext
    apply Units.ext
    change (shear a b hab z hz (t+s)).val.val =
      (shear a b hab z hz t).val.val * (shear a b hab z hz s).val.val
    rw [shear_val, shear_val, shear_val, transvection_mul_transvection_same a b hab,
      Complex.ofReal_add, add_mul]
  smooth j k := by
    simp_rw [shear_entry]
    exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  velocity j k := by
    simp_rw [shear_entry]
    simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp).mul_const
      (stdBasisMatrix a b z j k)).const_add ((1 : CMats.{u} n) j k)

lemma shear_derived (a b : Ix.{u} n) (hab : a ≠ b) (z : ℂ) (hz : Legal r z) :
    DerivedPath (shear a b hab z hz) :=
  (shear_flow a b hab z hz).derived fun t =>
    Units.ext (det_transvection_of_ne a b hab (t*z))

def phase (r b : Bool) : ℂ := if b then (if r then 0 else Complex.I) else 1

lemma legal_phase (r b : Bool) : Legal r (phase r b) := by
  rintro rfl
  cases b <;> simp [phase]

def slot (a : Ix.{u} n) (z : ℂ) (j : Ix.{u} n) := if a = j then z else 0

lemma legal_slot (a : Ix.{u} n) {z : ℂ} (hz : Legal r z) (j : Ix.{u} n) :
    Legal r (slot a z j) := by
  unfold slot
  split
  · exact hz
  exact Legal.zero _

lemma diagonal_slot (a : Ix.{u} n) (z : ℂ) :
    diagonal (slot a z) = stdBasisMatrix a a z := by
  ext j k
  simp only [diagonal_apply, slot, stdBasisMatrix, of_apply]
  split_ifs <;> first | rfl | solve_by_elim | grind

abbrev Dir.{a} (n : ℕ) := Ix.{a} n × Ix.{a} n × Bool

def axis (r : Bool) (d : Dir.{u} n) : ℝ → group.{u} r n :=
  if h : d.1 = d.2.1 then
    dilation (slot d.1 (phase r d.2.2)) (legal_slot d.1 (legal_phase r d.2.2))
  else shear d.1 d.2.1 h (phase r d.2.2) (legal_phase r d.2.2)

def tangent (r : Bool) (d : Dir.{u} n) : CMats.{u} n :=
  stdBasisMatrix d.1 d.2.1 (phase r d.2.2)

lemma axis_flow (r : Bool) (d : Dir.{u} n) :
    Flow (axis r d) (tangent r d) := by
  obtain ⟨a,b,u⟩ := d
  dsimp only [tangent, axis]
  split
  next h =>
    subst b
    rw [← diagonal_slot]
    exact diagonal_flow _ _
  exact shear_flow _ _ _ _ _

end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end


end


-- RedIEMonoid
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
variable {r : Bool} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

def motionMonoid (r : Bool) (n : ℕ) : Submonoid (group.{u} r n) :=
  Submonoid.closure ((⋃ j, range (axis r j)) ∪ scalarEntries r n ∪ (rotations r n : Set _))

def Assembled (r : Bool) (X : CMats.{u} n) : Prop :=
  ∃ g ∈ motionMonoid.{u} r n, g.val.val = X

lemma Assembled.mul {X Y : CMats.{u} n} (hX : Assembled r X) (hY : Assembled r Y) :
    Assembled r (X*Y) := by
  obtain ⟨g,hg,rfl⟩ := hX
  obtain ⟨k,hk,rfl⟩ := hY
  exact ⟨g*k,(motionMonoid r n).mul_mem hg hk,rfl⟩

lemma Assembled.one (r : Bool) (n : ℕ) : Assembled r (1:CMats.{u} n) :=
  ⟨1,(motionMonoid r n).one_mem,rfl⟩

lemma Assembled.basic (r : Bool) (d : Dir.{u} n) (t : ℝ) :
    Assembled r (axis r d t).val.val :=
  ⟨axis r d t,Submonoid.subset_closure
    (Or.inl (Or.inl (mem_iUnion.mpr ⟨d,mem_range_self t⟩))),rfl⟩

lemma separate {z : ℂ} (hz : Legal r z) : (z.re : ℂ) * phase r false + (z.im : ℂ) * phase r true = z := by
  cases r
  · simp [phase]
  have he := congrArg Complex.im (hz rfl)
  rw [Complex.conj_im] at he
  have h0 : z.im = 0 := by linarith
  simpa [phase,h0] using Complex.re_add_im z

lemma Assembled.elementary (a b : Ix.{u} n) (h : a ≠ b) (z : ℂ) (hz : Legal r z) :
    Assembled r (transvection a b z) := by
  have h' (d : Bool) (t : ℝ) : Assembled r (transvection a b ((t:ℂ) * phase r d)) := by
    simpa only [axis, dif_neg h, shear_val] using Assembled.basic r (a,b,d) t
  have he := (h' false z.re).mul (h' true z.im)
  rwa [transvection_mul_transvection_same _ _ h, separate hz] at he

lemma Assembled.positive (r : Bool) (d : Ix.{u} n → ℝ) (hd : ∀ j, 0 < d j) :
    Assembled r (diagonal (fun j => (d j : ℂ))) := by
  classical
  have hslot (a : Ix.{u} n) :
      Assembled r (diagonal (fun j => if a = j then (d a : ℂ) else 1)) := by
    have he : (fun j => Complex.exp ((Real.log (d a) : ℂ) * slot a (phase r false) j)) =
        (fun j => if a = j then (d a : ℂ) else 1) := by
      funext j
      by_cases h : a = j
      · simp [slot, h, phase, ← Complex.ofReal_exp, Real.exp_log (hd _)]
      simp [slot,h]
    simpa only [axis, dif_pos rfl, dite_true, dilation_val, he] using
      Assembled.basic r (a,a,false) (Real.log (d a))
  have hpart (S : Finset (Ix.{u} n)) :
      Assembled r (diagonal (fun j => if j ∈ S then (d j : ℂ) else 1)) := by
    induction S using Finset.induction_on with
    | empty => simpa using Assembled.one.{u} r n
    | @insert j S hj ih =>
      have he := (hslot j).mul ih
      rw [diagonal_mul_diagonal] at he
      convert he using 2
      funext a
      by_cases ha : a = j
      · subst a; simp [hj]
      simp [ha, Ne.symm ha]
  simpa using hpart Finset.univ

end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end


end


-- RedIEDiagonalFull
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
variable {r : Bool} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

lemma Assembled.unitary (d : Ix.{u} n → ℂ) (h : ∀ j, Legal r (d j))
    (hd : ∀ j, ‖d j‖ = 1) : Assembled r (diagonal d) := by
  let f (j : Ix.{u} n) := Units.mk0 (d j)
    (show d j ≠ 0 from norm_ne_zero_iff.mp (by rw [hd]; exact one_ne_zero))
  have hf (j : Ix.{u} n) : ((f j)⁻¹).val = conj (d j) := by
    apply mul_left_cancel₀ (f j).ne_zero
    rw [Units.mul_inv]
    change 1 = d j * conj (d j)
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hd]
    simp
  let g := scaleGL f h
  have hg : g ∈ rotations.{u} r n := by
    apply (compact_iff g.val).mpr
    intro j k
    change diagonal (fun j => ((f j)⁻¹).val) k j = conj (diagonal d j k)
    by_cases e : j = k
    · subst j
      simp [hf]
    simp [diagonal_apply,e,Ne.symm e]
  exact ⟨g,Submonoid.subset_closure (Or.inr hg),rfl⟩

lemma Assembled.diagonals (d : Ix.{u} n → ℂ) (h : ∀ j, Legal r (d j))
    (hd : (diagonal d).det ≠ 0) : Assembled r (diagonal d) := by
  rw [det_diagonal, Finset.prod_ne_zero_iff] at hd
  have hp (j : Ix.{u} n) : 0 < ‖d j‖ := norm_pos_iff.mpr (hd j (Finset.mem_univ _))
  let u := fun j => d j / (‖d j‖:ℂ)
  have hu (j) : ‖u j‖ = 1 := by
    unfold u
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (hp _).ne']
  have he := (Assembled.unitary u (fun j => (h j).div (Legal.real _ _)) hu).mul
    (Assembled.positive r _ hp)
  rw [diagonal_mul_diagonal] at he
  convert he using 2
  funext j
  exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hp j).ne')).symm

end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end


end


-- RedIEGeneration
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
variable {r : Bool} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

lemma Assembled.mapField {F : Type*} [Field F] (f : F →+* ℂ) (hf : ∀ z, Legal r (f z))
    (M : Matrix (Ix.{u} n) (Ix.{u} n) F) (hM : (f.mapMatrix M).det ≠ 0) :
    Assembled r (f.mapMatrix M) := by
  have hn : M.det ≠ 0 := fun h => hM ((f.map_det M).symm.trans
    ((congrArg f h).trans (map_zero _)))
  apply diagonal_transvection_induction_of_det_ne_zero
    (fun Y => Assembled r (f.mapMatrix Y)) M hn
  · intro d hd
    have he : f.mapMatrix (diagonal d) = diagonal (fun j => f (d j)) := by
      ext j k
      change f (diagonal d j k) = _
      by_cases h : j = k <;> simp [diagonal_apply,h]
    rw [he]
    apply Assembled.diagonals _ (fun _ => hf _)
    rw [← he]
    exact ((f.map_det _).symm.trans_ne ((map_ne_zero_iff f f.injective).mpr hd))
  · intro t
    have he : f.mapMatrix t.toMatrix = transvection t.i t.j (f t.c) := by
      change f.mapMatrix (1 + stdBasisMatrix t.i t.j t.c) = _
      rw [map_add,map_one,transvection]
      congr 1
      ext a b
      change f (stdBasisMatrix t.i t.j t.c a b) = _
      simp only [stdBasisMatrix,of_apply]
      split <;> simp
    rw [he]
    exact Assembled.elementary _ _ t.hij _ (hf _)
  intro A B _ _ hA hB
  rw [map_mul]
  exact hA.mul hB

theorem axes_generate (b : Bool) (m : ℕ) : generated (@axis.{u} m b) := by
  apply eq_top_iff.mpr
  intro g _
  have hdet : g.val.val.det ≠ 0 := (GeneralLinearGroup.det g.val).ne_zero
  have ha : Assembled b g.val.val := by
    cases b
    · exact Assembled.mapField (RingHom.id ℂ) (fun _ e => by contradiction) g.val.val hdet
    let A := Matrix.of fun j k => (g.val.val j k).re
    have he : Complex.ofRealHom.mapMatrix A = g.val.val := by
      ext j k
      change ((g.val.val j k).re : ℂ) = g.val.val j k
      simpa [phase] using separate (legal_entry g j k)
    rw [← he] at hdet ⊢
    exact Assembled.mapField _ (Legal.real _) _ hdet
  obtain ⟨k,hk,he⟩ := ha
  exact (show k = g from Subtype.ext (Units.ext he)) ▸ hk

end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end


end


-- RedIEBasis
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
variable {r : Bool} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

def Valid (r : Bool) (X : CMats.{u} n) : Prop := ∀ a b, Legal r (X a b)

lemma Valid.sum {J : Type*} [Fintype J] {f : J → CMats.{u} n}
    (h : ∀ j, Valid r (f j)) : Valid r (∑ j, f j) := by
  intro a b e
  rw [Matrix.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => h j a b e

variable {X Y : CMats.{u} n}
lemma Valid.mul (h : Valid r X) (k : Valid r Y) : Valid r (X*Y) := by
  intro a b e
  rw [Matrix.mul_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => ((h a j).mul (k j b)) e

lemma Valid.sub (h : Valid r X) (k : Valid r Y) : Valid r (X-Y) :=
  fun a b => (h a b).sub (k a b)

lemma valid_tangent (r : Bool) (d : Dir.{u} n) : Valid r (tangent r d) := by
  intro a b
  simp only [tangent,stdBasisMatrix,of_apply]
  split
  · exact legal_phase _ _
  exact Legal.zero _

def coord (d : Dir.{u} n) : Vel.{u} n →L[ℝ] ℝ :=
  let p := (ContinuousLinearMap.proj d.2.1 : (Ix.{u} n → ℂ) →L[ℝ] ℂ).comp
    (ContinuousLinearMap.proj d.1)
  (if d.2.2 then Complex.imCLM else Complex.reCLM).comp p

lemma coord_apply (d : Dir.{u} n) (X : CMats.{u} n) :
    coord d X = if d.2.2 then (X d.1 d.2.1).im else (X d.1 d.2.1).re := by
  obtain ⟨a,b,_|_⟩ := d <;> rfl

lemma reconstruct (h : Valid r X) :
    ∑ d, coord d X • tangent r d = X := by
  ext j k
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool, Matrix.smul_apply,
    coord_apply,tangent,stdBasisMatrix,of_apply,Complex.real_smul, Bool.false_eq_true,
    if_false,if_true, mul_ite,mul_zero]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k]
    · simpa [add_comm] using separate (h j k)
    · intro b _ hb
      simp [hb]
    simp
  · intro a _ ha
    simp [ha]
  simp

def project (r : Bool) (n : ℕ) : Vel.{u} n →L[ℝ] Vel.{u} n :=
  ∑ d, (coord d).smulRight (show Vel.{u} n from tangent r d)

lemma project_apply (r : Bool) (X : CMats.{u} n) :
    project r n X = (show Vel.{u} n from ∑ d, coord d X • tangent r d) := by
  rw [project,ContinuousLinearMap.sum_apply]
  rfl

lemma project_valid (h : Valid r X) : project r n X = X :=
  (project_apply r X).trans (reconstruct h)

lemma valid_project (r : Bool) (X : Vel.{u} n) : Valid r (project r n X) := by
  rw [project_apply]
  exact Valid.sum fun d a b => (Legal.real _ _).mul (valid_tangent r d a b)

end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end


end


-- RedIECentral
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
variable {r : Bool} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

open Analytic
def sample (b : Bool) : ℂ × ℂ →L[ℂ] ℂ :=
  if b then ContinuousLinearMap.snd ℂ ℂ ℂ else ContinuousLinearMap.fst ℂ ℂ ℂ

lemma samples {y z : ℂ × ℂ} (h : ∀ b, sample b y = sample b z) : y = z :=
  Prod.ext (h false) (h true)

lemma central_action (h : SmoothBounded B i)
    {p : ℝ → group.{u} r n} {X : CMats.{u} n} (hp : Flow p X)
    (hz : ∀ t, p t ∈ scalarEntries r n) :
    ∃ (c : ℝ → ℂ) (a : ℂ), c 0 = 1 ∧ HasDerivAt c a 0 ∧
      ∀ t x, Analytic.shift _ (p t) (i x) = c t • i x := by
  by_cases he : ∃ x g b, sample b (i x g) ≠ 0
  · obtain ⟨x,g,b,hx⟩ := he
    let c (t : ℝ) := sample b (i x (g*p t)) / sample b (i x g)
    have hc : Continuous c := ((sample b).continuous.comp ((i x).continuous.comp
      (continuous_const.mul hp.continuous))).div_const _
    have h0 : c 0 = 1 := by simp only [c, hp.start, mul_one, div_self hx]
    have hs (t : ℝ) (y : V) : Analytic.shift _ (p t) (i y) = c t • i y := by
      obtain ⟨z,hz⟩ := hz t
      obtain ⟨u,hu,hh⟩ := h.central _ _ hz
      have he : c t = u := by
        change (sample b ((Analytic.shift _ (p t) (i x)) g) / _) = _
        rw [hh, BoundedContinuousFunction.smul_apply, map_smul, smul_eq_mul,
          mul_div_cancel_right₀ _ hx]
      rw [he,hh]
    have hmul (s t : ℝ) : c (s+t) = c s * c t := by
      change (sample b (i x (g*p (s+t))) / _) = _
      rw [hp.add, ← mul_assoc]
      change (sample b ((Analytic.shift _ (p t) (i x)) (g*p s)) / _) = _
      rw [hs, BoundedContinuousFunction.smul_apply, map_smul, smul_eq_mul,
          mul_div_assoc, mul_comm]
    exact ⟨c,_,h0,(SmoothTest.character hc h0 hmul 0).hasDerivAt, hs⟩
  have h0 (x : V) : i x = 0 := by
    apply BoundedContinuousFunction.ext
    intro g
    apply samples
    intro b
    change sample b (i x g) = sample b 0
    rw [map_zero]
    exact Classical.byContradiction fun e => he ⟨x,g,b,e⟩
  exact ⟨fun _ => 1,0,rfl,hasDerivAt_const _ _,fun t y => by rw [h0,map_zero]; exact (one_smul ℂ _).symm⟩

lemma diagonal_action [Nonempty (Ix.{u} n)] (h : SmoothBounded B i)
    (z : Ix.{u} n → ℂ) (hz : ∀ a, Legal r (z a)) :
    ∃ T : Module.End Coefficient.{u} V,
      ∀ x, HasDerivAt (fun t => Analytic.shift _ (dilation z hz t) (i x)) (i (T x)) 0 := by
  let d := Fintype.card (Ix.{u} n)
  let w := (∑ a, z a) / (d:ℂ)
  have hn : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw : Legal r w := by
    intro e
    unfold w
    rw [map_div₀,map_sum,map_natCast]
    simp only [fun a => hz a e]
  let Z := fun _ : Ix.{u} n => w
  let Y := fun a => z a - w
  let hY : ∀ a, Legal r (Y a) := fun a => (hz a).sub hw
  have he : ∑ a, Y a = 0 := by
    simp only [Y,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change _ - (d:ℂ) * w = _
    rw [show (d:ℂ)*w = ∑ a, z a from mul_div_cancel₀ _ hn, sub_self]
  let hy := diagonal_derived Y hY he
  obtain ⟨c,a,h0,ha,hc⟩ := central_action h (diagonal_flow Z (fun _ => hw))
    (fun t => scalar_dilation _ hw t)
  refine ⟨B.infinitesimal _ hy + (ULift.up a : Coefficient.{u}) • LinearMap.id, ?_⟩
  intro x
  have hd := ha.smul (h.infinitesimal _ hy x)
  rw [h0, one_smul, hy.start, map_one, Module.End.one_apply] at hd
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,map_add,map_smul]
  apply hd.congr_of_eventuallyEq
  filter_upwards with t
  rw [split_dilation z Z hz (fun _ => hw),map_mul,Module.End.mul_apply]
  change Analytic.shift _ (dilation Z _ t) (Analytic.shift _ (dilation Y hY t) (i x)) = _
  have commute : dilation Z (fun _ => hw) t * dilation Y hY t =
      dilation Y hY t * dilation Z (fun _ => hw) t := by
    apply Subtype.ext
    apply Units.ext
    exact (diagonal_mul_diagonal _ _).trans
      ((congrArg diagonal (funext fun _ => mul_comm _ _)).trans
        (diagonal_mul_diagonal _ _).symm)
  rw [← Module.End.mul_apply,← map_mul,commute,map_mul,Module.End.mul_apply,hc]
  exact map_smul _ (ULift.up (c t) : Coefficient.{u}) _

end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end


end


-- RedIEFamily
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
variable {r : Bool} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

open BUFM.PositiveBG.SmoothTest
variable {D : Dir.{u} n → Module.End Coefficient.{u} V}

def Generators (i : V →ₗ[Coefficient.{u}] BoundedPair r n)
    (D : Dir.{u} n → Module.End Coefficient.{u} V) : Prop :=
  ∀ j x, HasDerivAt (fun t => Analytic.shift _ (axis r j t) (i x)) (i (D j x)) 0

lemma generators [Nonempty (Ix.{u} n)] (h : SmoothBounded B i) :
    ∃ D, Generators i D := by
  have H : ∀ j : Dir.{u} n, ∃ T : Module.End Coefficient.{u} V, ∀ x,
      HasDerivAt (fun t => Analytic.shift _ (axis r j t) (i x)) (i (T x)) 0 := by
    rintro ⟨a,b,d⟩
    by_cases ha : a = b
    · simp only [axis, dif_pos ha]
      exact diagonal_action h _ _
    simp only [axis,dif_neg ha]
    exact ⟨_,h.infinitesimal _ (shear_derived _ _ _ _ _)⟩
  choose D hD using H
  exact ⟨D,hD⟩

def evalProbe (b : Bool) (g : group.{u} r n) : BoundedPair.{u} r n →L[ℝ] ℂ :=
  ((sample b).comp (BoundedContinuousFunction.evalCLM ℂ g)).restrictScalars ℝ

def probes (i : V →ₗ[Coefficient.{u}] BoundedPair r n) (b : Bool) :
    Submodule ℝ (group.{u} r n → ℂ) where
  carrier := {f | ∃ x : V, (fun g => sample b (i x g)) = f}
  zero_mem' := ⟨0, funext fun g => by rw [map_zero]; exact map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,funext fun g => by rw [map_add]; exact map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨x,rfl⟩
    refine ⟨(ULift.up (c : ℂ) : Coefficient.{u}) • x,funext fun g => ?_⟩
    rw [map_smul,Pi.smul_apply,Complex.real_smul]
    exact map_smul (sample b) (c:ℂ) _

lemma Generators.acts (h : Generators i D) (d : Dir.{u} n) (b : Bool) :
    Acts (probes i b) (axis r d) := by
  rintro _ ⟨x,rfl⟩
  refine ⟨_,⟨D d x,rfl⟩,fun g => ?_⟩
  exact (evalProbe b g).hasFDerivAt.comp_hasDerivAt 0 (h d x)

def velProd (n : ℕ) : Vel.{u} n →L[ℝ] Vel.{u} n →L[ℝ] Vel.{u} n := by
  let F : Vel.{u} n →ₗ[ℝ] Vel.{u} n →ₗ[ℝ] Vel.{u} n :=
    LinearMap.mk₂ ℝ (fun x y j k => ∑ l, x j l * y l k)
      (by intros; funext j k; simp [add_mul, Finset.sum_add_distrib])
      (by intros; funext j k; simp [Finset.smul_sum,mul_assoc])
      (by intros; funext j k; simp [mul_add, Finset.sum_add_distrib])
      (by intros; funext j k; simp [Finset.smul_sum,mul_left_comm])
  exact (LinearMap.toContinuousLinearMap.toLinearMap.comp F).toContinuousLinearMap

def model (r : Bool) (n : ℕ) : Coordinates (group.{u} r n) (Vel.{u} n) where
  read := read
  inj := fun _ _ => eq_read
  prod := velProd n
  mul := fun _ _ => rfl
  left X := Matrix.one_mul (show CMats.{u} n from X)
  right X := Matrix.mul_one (show CMats.{u} n from X)

lemma Generators.chart (h : Generators i D) (b : Bool) :
    (model r n).Attains (probes i b) (project r n) := by
  apply Coordinates.Attains.finite
  intro j _
  have hf := axis_flow r j
  apply Coordinates.Direction.flow _ (h.acts j b) hf.start hf.add hf.continuous
    (contDiff_pi.mpr fun a => contDiff_pi.mpr fun k => hf.smooth a k) hf.deriv
  rintro _ ⟨x,rfl⟩
  exact (sample b).continuous.comp (i x).continuous

end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end


end


-- RedIEDifferential
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
variable {r : Bool} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

open BUFM.PositiveBG.SmoothTest
variable {D : Dir.{u} n → Module.End Coefficient.{u} V}

variable [Module ℝ V] [IsScalarTower ℝ Coefficient.{u} V] [SMulCommClass Coefficient.{u} ℝ V]

def infinitesimal (D : Dir.{u} n → Module.End Coefficient.{u} V) :
    CMats.{u} n →ₗ[ℝ] Module.End Coefficient.{u} V :=
  ∑ d, (coord d).toLinearMap.smulRight (D d)

lemma inf_eq (D : Dir.{u} n → Module.End Coefficient.{u} V) (X : CMats.{u} n) :
    infinitesimal D X = ∑ d, coord d X • D d := by
  rw [infinitesimal, LinearMap.sum_apply]
  rfl

lemma Generators.common (h : Generators i D) (x : V) (b : Bool) (g : group.{u} r n) :
    ∃ L : Vel.{u} n →L[ℝ] ℂ, ∀ (p : ℝ → group.{u} r n) (X : Vel.{u} n), p 0 = 1 →
      HasDerivAt (fun t => read (p t)) X 0 →
      HasDerivAt (fun t => sample b (i x (g * p t))) (L X) 0 := by
  have hP (X : Vel.{u} n) : project r n (project r n X) = project r n X :=
    project_valid (valid_project r X)
  have hp (k : group.{u} r n) : project r n ((model r n).read k) = (model r n).read k :=
    project_valid (legal_entry k)
  obtain ⟨q,s,hm,h₁,dh,hr⟩ := Coordinates.recover hP hp (h.chart b)
  obtain ⟨L,_,hL⟩ := hm.origin (fun a => sample b (i x a)) ⟨x,rfl⟩
  refine ⟨L g,fun p X ho hx => ?_⟩
  have hw : HasDerivAt (fun t => s (read (p t))) X 0 := by
    have he : HasFDerivAt s (ContinuousLinearMap.id ℝ _) (read (p 0)) := by
      rw [ho]; exact dh
    exact he.comp_hasDerivAt 0 hx
  have he : HasFDerivAt (fun t => sample b (i x (g * q t))) (L g) (s (read (p 0))) := by
    rw [ho,show s (read 1) = 0 from h₁]
    exact hL _
  apply (he.comp_hasDerivAt 0 hw).congr_of_eventuallyEq
  have ht : Tendsto (fun t => read (p t)) (𝓝 0) (𝓝 (read (1 : group.{u} r n))) := by
    simpa only [ho] using hx.continuousAt.tendsto
  filter_upwards [ht.eventually hr] with t ht'
  rw [Function.comp_apply,ht' (p t) rfl]

lemma Generators.along (h : Generators i D) (x : V) (b : Bool) (g : group.{u} r n)
    (p : ℝ → group.{u} r n) (X : CMats.{u} n) (hv : Valid r X) (ho : p 0 = 1)
    (hx : HasDerivAt (fun t => read (p t)) (show Vel.{u} n from X) 0) :
    HasDerivAt (fun t => sample b (i x (g * p t))) (sample b (i (infinitesimal D X x) g)) 0 := by
  obtain ⟨L,hL⟩ := h.common x b g
  have he (d : Dir.{u} n) : L (tangent r d) = evalProbe b g (i (D d x)) :=
    (hL _ _ (axis_flow r d).start (axis_flow r d).deriv).unique
      ((evalProbe b g).hasFDerivAt.comp_hasDerivAt 0 (h d x))
  have hL' : L X = evalProbe b g ((i.restrictScalars ℝ) (infinitesimal D X x)) := by
    rw [inf_eq,LinearMap.sum_apply,map_sum,map_sum]
    conv_lhs => rw [← project_valid hv, project, ContinuousLinearMap.sum_apply,map_sum]
    simp only [ContinuousLinearMap.smulRight_apply, map_smul, LinearMap.smul_apply,he]
    rfl
  exact hL' ▸ hL p _ ho hx

lemma Generators.axis_exact (h : Generators i D) (hi : Function.Injective i) (d : Dir.{u} n) :
    infinitesimal D (tangent r d) = D d := by
  apply LinearMap.ext
  intro x
  apply hi
  apply BoundedContinuousFunction.ext
  intro g
  apply samples
  intro b
  exact (h.along x b g _ _ (valid_tangent r d) (axis_flow r d).start
    (axis_flow r d).deriv).unique
    ((evalProbe b g).hasFDerivAt.comp_hasDerivAt 0 (h d x))

end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end


end


-- RedIEAdjoint
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
variable {r : Bool} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

open BUFM.PositiveBG.SmoothTest
variable {D : Dir.{u} n → Module.End Coefficient.{u} V}

variable [Module ℝ V] [IsScalarTower ℝ Coefficient.{u} V] [SMulCommClass Coefficient.{u} ℝ V]

def adj (g : group.{u} r n) (X : CMats.{u} n) : CMats.{u} n :=
  (g⁻¹).val.val * X * g.val.val

lemma adj_valid (g : group.{u} r n) {X : CMats.{u} n} (hv : Valid r X) :
    Valid r (adj g X) := ((show Valid r (g⁻¹).val.val from legal_entry _).mul hv).mul
      (legal_entry _)

lemma adj_one (X : CMats.{u} n) : adj (1 : group.{u} r n) X = X := by
  unfold adj
  simp

lemma adj_mul (g k : group.{u} r n) (X : CMats.{u} n) :
    adj (g*k) X = adj k (adj g X) := by
  simp [adj, mul_assoc]

lemma deriveMul {f g : ℝ → Vel.{u} n} {X Y : CMats.{u} n} {t : ℝ}
    (h : HasDerivAt f X t) (k : HasDerivAt g Y t) :
    HasDerivAt (fun s => velProd n (f s) (g s))
      (show Vel.{u} n from X * Matrix.of (g t) + Matrix.of (f t) * Y) t :=
  ((velProd n).hasFDerivAt.comp_hasDerivAt _ h).clm_apply k

lemma deriveShift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {y : F} (t : ℝ) (h : HasDerivAt (fun s => f (t+s)) y 0) :
    HasDerivAt f y t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [zero_add, add_zero] using h.tendsto_slope_zero

variable {p : ℝ → group.{u} r n} {X : CMats.{u} n}

lemma Flow.byConj (h : Flow p X) (g : group.{u} r n) :
    HasDerivAt (fun t => read (g⁻¹ * p t * g)) (show Vel.{u} n from adj g X) 0 := by
  have hg : HasDerivAt (fun _ : ℝ => read g) (0 : CMats.{u} n) 0 :=
    hasDerivAt_const _ _
  have hg' : HasDerivAt (fun _ : ℝ => read g⁻¹) (0 : CMats.{u} n) 0 :=
    hasDerivAt_const _ _
  have hd := deriveMul (deriveMul hg' h.deriv) hg
  rw [zero_mul,zero_add,mul_zero,add_zero] at hd
  exact hd

lemma Flow.adjointZero (h : Flow p X) (Y : CMats.{u} n) :
    HasDerivAt (fun t => (show Vel.{u} n from adj (p t) Y))
      (show Vel.{u} n from Y*X - X*Y) 0 := by
  have hy : HasDerivAt (fun _ : ℝ => (show Vel.{u} n from Y)) (0 : CMats.{u} n) 0 :=
    hasDerivAt_const _ _
  have hm : HasDerivAt (fun t => read (p (-t))) (-X : CMats.{u} n) 0 := by
    have hd := h.deriv.scomp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (neg_zero.symm)
    simpa only [neg_one_smul,Function.comp_def] using hd
  have hd := deriveMul (deriveMul hm hy) h.deriv
  have h₁ : Matrix.of (read (1 : group.{u} r n)) = (1 : CMats.{u} n) := rfl
  have h₂ : Matrix.of (show Vel.{u} n from Y) = Y := rfl
  rw [mul_zero,add_zero,neg_zero,h.start,h₁,h₂,mul_one] at hd
  change HasDerivAt (fun t => (show Vel.{u} n from (p (-t)).val.val * Y * (p t).val.val))
    (show Vel.{u} n from -X * Y + (1 : CMats.{u} n) * Y * X) 0 at hd
  rw [neg_mul,one_mul,add_comm,← sub_eq_add_neg] at hd
  simp only [adj,h.inv]
  exact hd

lemma Flow.adjoint (h : Flow p X) (Y : CMats.{u} n) (t : ℝ) :
    HasDerivAt (fun s => (show Vel.{u} n from adj (p s) Y))
      (show Vel.{u} n from adj (p t) Y * X - X * adj (p t) Y) t := by
  apply deriveShift t
  simp_rw [h.add,adj_mul]
  exact h.adjointZero _

end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end


end


-- RedIETrace
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
variable {r : Bool} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

open BUFM.PositiveBG.SmoothTest
variable {D : Dir.{u} n → Module.End Coefficient.{u} V}

variable [Module ℝ V] [IsScalarTower ℝ Coefficient.{u} V] [SMulCommClass Coefficient.{u} ℝ V]


variable {X Y : CMats.{u} n}
def traceForm (X Y : CMats.{u} n) : ℝ := (X * Y).trace.re

lemma traceForm_symm (X Y : CMats.{u} n) : traceForm X Y = traceForm Y X := by
  rw [traceForm,traceForm, trace_mul_comm]

lemma traceForm_bracket (Z X Y : CMats.{u} n) :
    traceForm (Z * X - X * Z) Y = -traceForm X (Z * Y - Y * Z) := by
  unfold traceForm
  rw [sub_mul,mul_sub,trace_sub,trace_sub,← mul_assoc,← mul_assoc,
    trace_mul_cycle X Y Z,Complex.sub_re,Complex.sub_re, neg_sub]

lemma traceForm_adj (g : group.{u} r n) (X Y : CMats.{u} n) :
    traceForm (adj g X) Y = traceForm X (adj g⁻¹ Y) := by
  unfold traceForm adj
  rw [inv_inv, ← mul_assoc, ← mul_assoc, trace_mul_cycle (X * g.val.val) Y, ← mul_assoc]

lemma Valid.conjTranspose (h : Valid r X) : Valid r Xᴴ := by
  intro a b e
  change conj (conj (X b a)) = conj (X b a)
  exact congrArg conj (h _ _ e)

lemma traceBasis (X : CMats.{u} n) (a b : Ix.{u} n) (z : ℂ) :
    (X * stdBasisMatrix a b z).trace = X b a * z := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,stdBasisMatrix,of_apply]
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  simp

lemma dual_coordinate (h : Valid r X) (d : Dir.{u} n) :
    traceForm X (tangent r d)ᴴ = coord d X := by
  obtain ⟨a,b,s⟩ := d
  simp only [traceForm,tangent,coord_apply, conjTranspose_stdBasisMatrix, traceBasis]
  cases s
  · simp [phase]
  cases r
  · simp [phase,Complex.mul_re]
  have h' := congrArg Complex.im (h a b rfl)
  simp at h'
  simp [phase]
  linarith

lemma dual_expansion (h : Valid r X) :
    ∑ d, traceForm X (tangent r d)ᴴ • tangent r d = X := by
  simp_rw [dual_coordinate h]
  exact reconstruct h

lemma dual_expansion' (h : Valid r X) :
    ∑ d, traceForm (tangent r d) X • (tangent r d)ᴴ = X := by
  have ht := congrArg Matrix.conjTranspose (dual_expansion h.conjTranspose)
  have e (Y : CMats.{u} n) : traceForm Xᴴ Yᴴ = traceForm Y X := by
    rw [traceForm,traceForm,← conjTranspose_mul,trace_conjTranspose]
    rfl
  simpa only [conjTranspose_sum,conjTranspose_conjTranspose,conjTranspose_smul,
    star_trivial,e] using ht


end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIEMixedFormula
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
variable {r : Bool} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

open BUFM.PositiveBG.SmoothTest
variable {D : Dir.{u} n → Module.End Coefficient.{u} V}

variable [Module ℝ V] [IsScalarTower ℝ Coefficient.{u} V] [SMulCommClass Coefficient.{u} ℝ V]

def value (i : V →ₗ[Coefficient.{u}] BoundedPair r n) (b : Bool) (g : group.{u} r n) :
    V →ₗ[ℝ] ℂ := (evalProbe b g).toLinearMap.comp (i.restrictScalars ℝ)

lemma value_continuous (b : Bool) (x : V) :
    Continuous (fun g => value i b g x) := (sample b).continuous.comp (i x).continuous

lemma Generators.right (h : Generators i D) (b : Bool) (x : V)
    (g : group.{u} r n) (d : Dir.{u} n) (t : ℝ) :
    HasDerivAt (fun s => value i b (g * axis r d s) x)
      (value i b (g * axis r d t) (D d x)) t := by
  apply deriveShift t
  simp_rw [(axis_flow r d).add, ← mul_assoc]
  exact (evalProbe b (g * axis r d t)).hasFDerivAt.comp_hasDerivAt 0 (h d x)

lemma Generators.left (h : Generators i D) (b : Bool) (x : V)
    (g k : group.{u} r n) (d : Dir.{u} n) (s : ℝ) :
    HasDerivAt (fun t => value i b (g * axis r d t * k) x)
      (value i b (g * axis r d s * k) (infinitesimal D (adj k (tangent r d)) x)) s := by
  apply deriveShift s
  have hs := axis_flow r d
  have he := h.along x b (g * axis r d s * k) (fun t => k⁻¹ * axis r d t * k)
    _ (adj_valid k (valid_tangent r d)) (by simp [hs.start]) (hs.byConj k)
  apply he.congr_of_eventuallyEq
  filter_upwards with t
  simp only [value,LinearMap.comp_apply,LinearMap.restrictScalars_apply,hs.add,mul_assoc,
    mul_inv_cancel_left]
  rfl

lemma Generators.variable (h : Generators i D) (b : Bool) (x : V)
    (g : group.{u} r n) (e : Dir.{u} n) (t : ℝ) (Z : ℝ → CMats.{u} n) (W : CMats.{u} n)
    (hZ : HasDerivAt (fun s => (show Vel.{u} n from Z s)) (show Vel.{u} n from W) t) :
    HasDerivAt (fun s => value i b (g * axis r e s) (infinitesimal D (Z s) x))
      (value i b (g * axis r e t)
        (D e (infinitesimal D (Z t) x) + infinitesimal D W x)) t := by
  have hh (d : Dir.{u} n) :
      HasDerivAt (fun s => coord d (Z s) • value i b (g * axis r e s) (D d x))
        (coord d (Z t) • value i b (g * axis r e t) (D e (D d x)) +
         coord d W • value i b (g * axis r e t) (D d x)) t :=
    ((coord d).hasFDerivAt.comp_hasDerivAt t hZ).smul (h.right b _ g e t)
  have he := HasDerivAt.sum (u:=Finset.univ)
    (A := fun d s => coord d (Z s) • value i b (g * axis r e s) (D d x))
    (fun d _ => hh d)
  change HasDerivAt _ (value i b (g * axis r e t)
    ((D e).restrictScalars ℝ (infinitesimal D (Z t) x) + infinitesimal D W x)) t
  simp only [inf_eq,LinearMap.sum_apply,LinearMap.smul_apply,map_add,map_sum,map_smul]
  rw [Finset.sum_add_distrib] at he
  exact he

lemma variable_continuous {P : Type*} [TopologicalSpace P]
    (b : Bool) (x : V) (T : Module.End Coefficient.{u} V) {g : P → group.{u} r n}
    {Z : P → CMats.{u} n} (hg : Continuous g)
    (hZ : Continuous (fun a => (show Vel.{u} n from Z a))) :
    Continuous (fun a => value i b (g a) (T (infinitesimal D (Z a) x))) := by
  change Continuous (fun a => value i b (g a) (T.restrictScalars ℝ (infinitesimal D (Z a) x)))
  simp only [inf_eq,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  exact continuous_finset_sum _ fun d _ =>
    ((coord d).continuous.comp hZ).smul ((value_continuous b _).comp hg)

end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end


end


-- RedIELie
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
open BUFM.Jacquet.Whittaker
open BUFM.Jacquet.Whittaker.AtInfinity
open Filter Topology Matrix Module Set
open scoped Classical ComplexConjugate ContDiff
universe u
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 390000
set_option linter.unusedSectionVars false

attribute [local instance 4000] instDecidableEqIx
namespace RealOrComplex
variable {r : Bool} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

open BUFM.PositiveBG.SmoothTest
variable {D : Dir.{u} n → Module.End Coefficient.{u} V}

variable [Module ℝ V] [IsScalarTower ℝ Coefficient.{u} V] [SMulCommClass Coefficient.{u} ℝ V]

lemma Generators.bracket_value (h : Generators i D) (hi : Function.Injective i)
    (d e : Dir.{u} n) (x : V) (b : Bool) (g : group.{u} r n) :
    value i b g (D e (D d x) + infinitesimal D (tangent r d * tangent r e - tangent r e * tangent r d) x) =
    value i b g (D d (D e x)) := by
  let X := tangent r d
  let Y := tangent r e
  let Z (t : ℝ) := adj (axis r e t) X
  let W (t : ℝ) := Z t * Y - Y * Z t
  have hZ (t : ℝ) : HasDerivAt (fun s => (show Vel.{u} n from Z s))
      (show Vel.{u} n from W t) t := (axis_flow r e).adjoint X t
  have cZ : Continuous (fun s => (show Vel.{u} n from Z s)) :=
    continuous_iff_continuousAt.mpr fun t => (hZ t).continuousAt
  have cW : Continuous (fun s => (show Vel.{u} n from W s)) :=
    (((velProd n).continuous.comp cZ).clm_apply continuous_const).sub
      ((velProd n Y).continuous.comp cZ)
  let G := fun s t => g * axis r d s * axis r e t
  have cG : Continuous (fun p : ℝ × ℝ => G p.1 p.2) :=
    (continuous_const.mul ((axis_flow r d).continuous.comp continuous_fst)).mul
      ((axis_flow r e).continuous.comp continuous_snd)
  let f := fun s t => value i b (G s t) x
  let a := fun s t => value i b (G s t) (infinitesimal D (Z t) x)
  let b' := fun t s => value i b (G s t) (D e x)
  let u := fun s t => value i b (G s t)
    (D e (infinitesimal D (Z t) x) + infinitesimal D (W t) x)
  let v := fun t s => value i b (G s t) (infinitesimal D (Z t) (D e x))
  have cu : Continuous (fun p : ℝ × ℝ => u p.1 p.2) := by
    simp only [u,map_add]
    exact (variable_continuous (i:=i) (P:=ℝ × ℝ) (D:=D) b x (D e) (Z:=fun p => Z p.2) cG
      (cZ.comp continuous_snd)).add
      (variable_continuous (i:=i) (P:=ℝ × ℝ) (D:=D) b x LinearMap.id (Z:=fun p => W p.2) cG
        (cW.comp continuous_snd))
  have cG' : Continuous (fun p : ℝ × ℝ => G p.2 p.1) :=
    (continuous_const.mul ((axis_flow r d).continuous.comp continuous_snd)).mul
      ((axis_flow r e).continuous.comp continuous_fst)
  have cv : Continuous (fun p : ℝ × ℝ => v p.1 p.2) := by
    have h' := variable_continuous (i:=i) (P:=ℝ × ℝ) (D:=D) b (D e x) LinearMap.id
      (g:=fun p => G p.2 p.1) (Z:=fun p => Z p.1) cG' (cZ.comp continuous_fst)
    exact h'
  have he : u 0 0 = v 0 0 := mixed (f:=f) (a:=a) (b:=b') (x:=u) (y:=v)
    (fun s t => h.left b x g (axis r e t) d s)
    (fun s t => h.variable b x (g * axis r d s) e t Z (W t) (hZ t))
    (fun t s => h.right b x (g * axis r d s) e t)
    (fun t s => h.left b (D e x) g (axis r e t) d s)
    cu.continuousAt cv.continuousAt
  dsimp only [u,v,G,W,Z,Y,X] at he
  rw [(axis_flow r d).start,(axis_flow r e).start,adj_one,h.axis_exact hi,
    mul_one,mul_one] at he
  exact he

lemma Generators.bracket (h : Generators i D) (hi : Function.Injective i)
    (d e : Dir.{u} n) :
    D d * D e - D e * D d =
      infinitesimal D (tangent r d * tangent r e - tangent r e * tangent r d) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sub_apply, sub_eq_iff_eq_add,add_comm]
  apply hi
  apply BoundedContinuousFunction.ext
  intro g
  apply samples
  intro b
  exact (h.bracket_value hi d e x b g).symm


lemma Generators.covariant (hg : Generators i D) (h : SmoothBounded B i)
    (d : Dir.{u} n) (k : rotations.{u} r n) :
    D d * B.compact k = B.compact k * infinitesimal D (adj k.val (tangent r d)) := by
  apply LinearMap.ext
  intro x
  apply h.injective
  apply BoundedContinuousFunction.ext
  intro g
  apply samples
  intro b
  have he := (hg.right b (B.compact k x) g d 0)
  have ht := hg.left b x g k.val d 0
  rw [(axis_flow r d).start,mul_one] at he ht
  have hEq : (fun s => value i b (g * axis r d s) (B.compact k x)) =
      (fun s => value i b (g * axis r d s * k.val) x) := by
    funext s
    change sample b (i (B.compact k x) _) = _
    rw [h.compact]
    rfl
  rw [hEq] at he
  rw [Module.End.mul_apply, Module.End.mul_apply,h.compact]
  exact he.unique ht

end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end


end
