import CoreBatch16147
import CoreBatch16133
import CoreBatch16148
import Mathlib.Analysis.NormedSpace.Connected


-- RedFContinuous
section


/-! # Continuity of the principal-root formula including zero coordinates -/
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

namespace Flow
variable {x : J → ℂ}

open Filter Topology
theorem positive (t : Time) (hx : x ≠ 0) (h : ‖total m x‖ < size m x) (i : J)
    (e : x i ≠ 0) : 0 < (multiplier m t x i).re := by
  rw [multiplier,Complex.sub_re,Complex.one_re]
  apply sub_pos.mpr
  apply lt_of_le_of_lt (Complex.re_le_norm _)
  rw [part,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (pow_ne_zero _ e)),coefficient_norm t hx]
  exact (div_lt_one (size_pos hx)).mpr
    (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.prop.2) h)

variable {P : Type v} [TopologicalSpace P]

theorem continuous_zero {f : P → ℂ} {p : P} (h : f p = 0)
    (hf : Continuous (fun x ↦ f x ^ m)) : ContinuousAt f p := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have e : ‖f p ^ m‖ < ε ^ m := by rw [h,zero_pow (NeZero.ne m),norm_zero]; exact pow_pos hε _
  filter_upwards [hf.norm.continuousAt.eventually_lt continuousAt_const e] with y hy
  rw [h,dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ m hε.le ((norm_pow _ _).symm.trans_lt hy)

theorem continuous {x : P → J → ℂ} {t : P → Time}
    (hx : Continuous x) (ht : Continuous t)
    (hn : ∀ p, x p ≠ 0) (ha : ∀ p, ‖total m (x p)‖ < size m (x p)) :
    Continuous (fun p ↦ flow m (t p) (x p)) := by
  have c : Continuous (fun p ↦ coefficient m (t p) (x p)) :=
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp ht)).mul
      ((total_cont _).comp hx)).div (Complex.continuous_ofReal.comp ((size_cont _).comp hx))
      fun p ↦ Complex.ofReal_ne_zero.mpr (size_pos (hn p)).ne'
  apply continuous_pi
  intro i
  have ct : Continuous (fun p ↦ x p i) := (continuous_apply _).comp hx
  have u : Continuous (fun p ↦ part m (t p) (x p) i) :=
    c.mul (Complex.continuous_ofReal.comp (ct.pow m).norm)
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases e : x p i = 0
  · apply continuous_zero (m:=m) (by simp [flow,e])
    simp only [power]
    exact (ct.pow m).sub u
  have cm : ContinuousAt (fun p ↦ multiplier m (t p) (x p) i) p :=
    continuousAt_const.sub (u.continuousAt.div (ct.pow m).continuousAt (pow_ne_zero m e))
  exact (cm.cpow continuousAt_const (Or.inl (positive _ (hn p) (ha p) i e))).mul ct.continuousAt

end Flow
end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedFEquivariant
section


/-! # Homogeneity and equivariance of the deformation -/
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

namespace Flow
variable {x : J → ℂ}

theorem homogeneous (a : ℂ) (ha : a ≠ 0) (t : Time) (x : J → ℂ) :
    flow m t (a • x) = a • flow m t x := by
  have h (i : J) : part m t (a • x) i = a^m * part m t x i := by
    rw [part,part,coefficient,coefficient,total_scale,size_scale,Pi.smul_apply,smul_eq_mul,
      mul_pow,norm_mul,Complex.ofReal_mul,Complex.ofReal_mul]
    have e : (‖a^m‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (pow_ne_zero _ ha))
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
    calc
      _ = ((‖a^m‖ : ℂ)⁻¹ * (‖a^m‖ : ℂ)) *
          (a^m * ((t.val * total m x * (size m x : ℂ)⁻¹) * (‖x i ^ m‖ : ℂ))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ e,one_mul]
  funext i
  have e : multiplier m t (a • x) i = multiplier m t x i := by
    rw [multiplier,h,Pi.smul_apply,smul_eq_mul,mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero _ ha)]
    rfl
  rw [flow,e]
  exact mul_left_comm _ _ _

theorem twist_eq (c : J → Mu m) (t : Time) (x : J → ℂ) :
    flow m t (twist c x) = twist c (flow m t x) := by
  funext i
  have h : multiplier m t (twist c x) i = multiplier m t x i := by
    rw [multiplier,part,coefficient,twist_power,twist_total,twist_size]
    rfl
  rw [flow,h]
  exact mul_left_comm _ _ _

theorem start (x : J → ℂ) : flow m 0 x = x := by
  funext i
  simp [flow,multiplier,part,coefficient,root_one]

theorem fixed (t : Time) (h : total m x = 0) : flow m t x = x := by
  funext i
  simp [flow,multiplier,part,coefficient,h,root_one]

theorem finish (hx : x ≠ 0) : total m (flow m 1 x) = 0 := by
  rw [total_flow _ hx]
  simp

end Flow
end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedFRetract
section


/-! # Descending the final time to the actual Fermat quotient -/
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

abbrev g (c : J → Mu m) := Fermat.transform (Fourier.representation c) (Equiv.refl J)

namespace Flow
abbrev Base (m : ℕ) (J : Type u) [Fintype J] := Project.Domain (inner m J)

theorem strict (x : Base m J) : ‖total m x.val.val‖ < size m x.val.val :=
  (inner_iff x.val).mp x.prop

def endVec (x : Base m J) : Fermat.Cone m J :=
  ⟨flow m 1 x.val.val,nonzero _ x.val.prop (strict x),finish x.val.prop⟩

def tip : C(Base m J,Fermat.Fibre m J) :=
  ⟨fun x ↦ Fermat.line (endVec x),by
    apply continuous_quot_mk.comp
    exact (Flow.continuous (continuous_subtype_val.comp continuous_subtype_val)
      continuous_const (fun x ↦ x.val.prop) strict).subtype_mk _⟩

theorem respects : Function.FactorsThrough tip (Project.restrict (inner m J)) := by
  intro x y e
  obtain ⟨a,ha,h⟩ := Project.eq_iff.mp
    (show Ambient.project x.val = Ambient.project y.val from congrArg Subtype.val e)
  refine Fermat.same ha (x:=endVec x) (y:=endVec y) ?_
  intro i
  change flow m 1 y.val.val i = a * flow m 1 x.val.val i
  rw [h,homogeneous _ ha,Pi.smul_apply,smul_eq_mul]

def retract : C(inner m J,Fermat.Fibre m J) :=
  (Project.restricted _).lift tip respects

theorem retract_on (x : Base m J) :
    retract (Project.restrict _ x) = Fermat.line (endVec x) :=
  DFunLike.congr_fun ((Project.restricted _).lift_comp tip respects) x

theorem incl (y : Fermat.Fibre m J) : includePoint m J y ∈ inner m J := by
  induction y using Quot.inductionOn with
  | _ x =>
    apply (inner_iff (m:=m) (⟨x.val,x.prop.1⟩ : Vectors J)).mpr
    change ‖total m x.val‖ < size m x.val
    rw [show total m x.val = 0 from x.prop.2,norm_zero]
    exact size_pos x.prop.1

def sectionMap : C(Fermat.Fibre m J,inner m J) :=
  ⟨fun y ↦ ⟨_,incl y⟩,(includePoint m J).continuous.subtype_mk _⟩

theorem left (y : Fermat.Fibre m J) : retract (sectionMap y) = y := by
  induction y using Quot.inductionOn with
  | _ x =>
    let w : Base m J := ⟨⟨x.val,x.prop.1⟩,incl (Fermat.line x)⟩
    change retract (Project.restrict _ w) = Fermat.line x
    rw [retract_on]
    apply congrArg Fermat.line
    exact Subtype.ext (fixed _ (show total m x.val = 0 from x.prop.2))

end Flow
end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedFHomotopy
section


/-! # The equivariant deformation retraction on the projective open set -/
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

namespace Flow

def step (t : Time) (x : Base m J) : Vectors J :=
  ⟨flow m t x.val.val, nonzero _ x.val.prop (strict x)⟩

def through : C(Time × Base m J,inner m J) :=
  ⟨fun p ↦ ⟨Ambient.project (step p.1 p.2),(inner_iff _).mpr
    (inside _ p.2.val.prop (strict p.2))⟩,by
    apply Continuous.subtype_mk
    apply Ambient.project.continuous.comp
    apply Continuous.subtype_mk
    exact Flow.continuous (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd)) continuous_fst
      (fun x ↦ x.2.val.prop) (fun x ↦ strict x.2)⟩

theorem right : (sectionMap.comp retract).Homotopic (ContinuousMap.id (inner m J)) := by
  symm
  apply descendHomotopy (Project.onto (inner m J))
    (Project.open_map.restrictPreimage _) through
  · intro t x y e
    obtain ⟨a,ha,h⟩ := Project.eq_iff.mp
      (show Ambient.project x.val = Ambient.project y.val from congrArg Subtype.val e)
    apply Subtype.ext
    change Ambient.project (step t x) = Ambient.project (step t y)
    refine Project.eq_iff.mpr ⟨a,ha,?_⟩
    change flow m t y.val.val = a • flow m t x.val.val
    rw [h,homogeneous _ ha]
  · intro x
    apply Subtype.ext
    change Ambient.project (step 0 x) = Ambient.project x.val
    exact congrArg Ambient.project (Subtype.ext (start x.val.val))
  intro x
  rw [ContinuousMap.comp_apply,retract_on]
  rfl

theorem intertwine (c : J → Mu m) (x : inner m J) :
    retract (Rel.restrictTo (preserves c) x) = g c (retract x) := by
  obtain ⟨y,rfl⟩ := Project.onto (inner m J) x
  let w : Base m J := ⟨moveVec c y.val, preserves c y.prop⟩
  change retract (Project.restrict _ w) = g c (retract (Project.restrict _ y))
  rw [retract_on,retract_on]
  change Fermat.line (endVec w) =
    Fermat.line (Fermat.rep (representation c) (Equiv.refl J) (endVec y))
  apply congrArg Fermat.line
  exact Subtype.ext (twist_eq c 1 y.val.val)

end Flow
end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedFResult
section


/-! # The odd-dimensional Fermat trace formula without external inputs -/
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

def geometry (m : ℕ) [NeZero m] (J : Type u) [Fintype J] :
    Geometry (system m J) (Projective J) g where
  U := outer m J
  A := inner m J
  f := project
  deck := sheets
  u_open := outer_open
  a_open := inner_open
  cover := cover
  matchA := projects_to
  move := move
  preserves := preserves
  projects := moves
  homotopy := homotopy
  retract := Flow.retract
  sectionMap := Flow.sectionMap
  left := Flow.left
  right := Flow.right
  intertwine := Flow.intertwine

end Milnor

/-- The equivariant identification for all odd degrees in the positive-characteristic argument. -/
theorem compare_fermat : ComparesJoin.{u} := by
  intro m _ hm ho J _ hc
  have he : Even (m-3) := by
    obtain ⟨a,ha⟩ := ho
    exact ⟨a-1,by omega⟩
  have hd : 2 * (Fintype.card J - 1) = 2*m-3 + 1 := by omega
  exact (Milnor.geometry m J).comparison (k:=m-3) (Project.odd_vanish he)
    (Milnor.cells hd) ho (by omega) (by omega)

/-- Diagonal Chênevert trace formula in the actual project singular cohomology model.
No external trace or topology input is used. -/
theorem fermat_trace : Fourier.ComplexTrace.{u} := from_join compare_fermat




end BUFM.Singular.Central.Join
end


end


-- RedDSpan
section



/-! # Finite generation for supports meeting in a common base -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

theorem finite_zero {P : Type u} [AddCommGroup P] (h : ∀ x : P, x = 0) :
    Module.Finite ℤ P :=
  Module.Finite.of_surjective (0 : ℤ →ₗ[ℤ] P) (fun y ↦ ⟨0,(h y).symm⟩)

theorem finite_kernel {P : Type u} {Q : Type v} {R : Type w}
    [AddCommGroup P] [AddCommGroup Q] [AddCommGroup R]
    [Module.Finite ℤ P] [Module.Finite ℤ R] (f : P →+ Q) (g : Q →+ R)
    (h : ∀ y, g y = 0 → ∃ x, f x = y) : Module.Finite ℤ Q := by
  let p := f.toIntLinearMap
  let q := g.toIntLinearMap
  have e : LinearMap.ker q ≤ LinearMap.range p := fun y hy ↦ h y hy
  haveI : Module.Finite ℤ (LinearMap.ker q) :=
    Module.Finite.of_injective _ (Submodule.inclusion_injective e)
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker q (IsNoetherian.noetherian _) ?_⟩
  rw [top_inf_eq]
  exact (Submodule.fg_top _).mp Module.Finite.fg_top

namespace Rel
variable {X : Type u} [TopologicalSpace X] {A B C : Set X} {n r d : ℕ}

namespace Fan
variable {I : Type z} [Fintype I] [Nonempty I] {P : I → Set X} (h : Fan A P B)
include h

def sections (n : ℕ) : Relative A n →+ ∀ i, Relative (P i) n where
  toFun x i := res (h.incl i) n x
  map_zero' := funext fun i ↦ map_zero (res (h.incl i) n)
  map_add' x y := funext fun i ↦ map_add (res (h.incl i) n) x y

theorem kernel (x : Relative A n) (hx : h.sections n x = 0) :
    ∃ y, h.boundarySum n y = x := by
  have g (i : I) : res (h.incl i) n x = 0 := congrFun hx i
  have hx' : res h.le n x = 0 := by
    let i := Classical.arbitrary I
    rw [←res_comp (h.incl i) (h.common i),g,map_zero]
  obtain ⟨v,rfl⟩ := inside_exact h.le x hx'
  have hh (i : I) : inside (P i) B n (res (change (h.incl i) B) n v) = 0 :=
    (inside_part _ _).symm.trans (g i)
  choose y hy using fun i ↦ edge_exact (h.common i) _ (hh i)
  refine ⟨y,?_⟩
  change (∑ i, h.link i n (y i)) = _
  simp only [link,AddMonoidHom.comp_apply,←map_sum,hy]
  rw [h.rebuild]

theorem finite (hp : ∀ i, Module.Finite ℤ (Relative (P i) n))
    (hb : Module.Finite ℤ (Relative B (n+1))) : Module.Finite ℤ (Relative A n) := by
  letI := hp
  letI := hb
  exact finite_kernel _ _ (h.kernel (n:=n))

end Fan
end Rel

end BUFM.Singular.Central.Join
end


end


-- RedDBound
section


/-! # A dimension bound for unions of closed supports -/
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

def binary (A B : Set X) (b : Bool) := if b then A else B

theorem pair (hA : IsOpen A) (hB : IsOpen B) : Fan (A ∩ B) (binary A B) (A ∪ B) where
  opened b := by cases b; exact hB; exact hA
  incl b x h := by cases b; exact h.2; exact h.1
  common b x h := by cases b; exact Or.inr h; exact Or.inl h
  covers x h := ⟨h true,h false⟩
  pair a b e x hx := by cases a <;> cases b <;> first | contradiction | exact hx | exact hx.symm

structure Bound (A : Set X) (d r : ℕ) : Prop where
  opened : IsOpen A
  vanishes : ∀ n, n + r ≤ d → ∀ x : Relative A n, x = 0
  finite : ∀ n, Module.Finite ℤ (Relative A n)

namespace Bound
theorem empty (d r : ℕ) : Bound (Set.univ : Set X) d r :=
  ⟨isOpen_univ,fun _ _ ↦ Rel.empty _ (fun _ ↦ Set.mem_univ _),
    fun _ ↦ finite_zero (Rel.empty _ (fun _ ↦ Set.mem_univ _))⟩

theorem base (hA : IsOpen A) (h : Concentrated A d) : Bound A d (r+1) := by
  refine ⟨hA,fun k hk ↦ h.off k (by omega),fun k ↦ ?_⟩
  by_cases e : k = d
  · subst k
    exact Module.Finite.of_surjective h.top.some.symm.toIntLinearEquiv.toLinearMap
      h.top.some.symm.surjective
  exact finite_zero (h.off k e)

theorem glue (hA : Bound A d (r+1)) (hB : Bound B d (r+1)) (h : Bound (A ∪ B) d r) :
    Bound (A ∩ B) d (r+1) := by
  have hp := pair hA.opened hB.opened
  refine ⟨hA.opened.inter hB.opened,?_,?_⟩
  · intro k hk x
    have hz (b : Bool) : ∀ x : Relative (binary A B b) k, x = 0 := by
      cases b
      · exact hB.vanishes k hk
      · exact hA.vanishes k hk
    obtain ⟨v,rfl⟩ := hp.generate hz (h.vanishes k (by omega)) x
    have hv (b : Bool) : v b = 0 := h.vanishes (k+1) (by omega) _
    simp only [hv,map_zero,sum_const_zero]
  · intro k
    apply hp.finite _ (h.finite _)
    intro b
    cases b
    · exact hB.finite k
    · exact hA.finite k

end Bound
end Rel

end BUFM.Singular.Central.Join
end


end


-- RedDQuotientFace
section


/-! # A closed projective face and its local orientation -/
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

variable {S D : Finset J} {i j : J} {z c : J → Mu m} {a b : Mu m} {x : Level m J}

namespace Quo
open Face Rel


def cell (S : Finset J) (z : J → Mu m) : Set (Projective J) :=
  {p | ∃ x : Level m J, Placed S ∅ z x ∧ (project x).val = p}

theorem included (hi : i ∈ S) (z : J → Mu m) :
    cell S z = (fun w ↦ ((simplex i z).homeo w).val) '' region i z S := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨w,rfl⟩ := to_image hx i
    exact ⟨w.val,(lift_iff _).mpr hx,(Section.projects _ _).symm⟩
  · rintro ⟨w,hw,rfl⟩
    let a : Section.W (simplex i z) m := ⟨w,Face.included hw⟩
    exact ⟨_,(lift_iff a).mp hw,Section.projects _ _⟩

theorem isCompact (S : Finset J) (z : J → Mu m) : IsCompact (cell S z) := by
  by_cases h : S.Nonempty
  · obtain ⟨i,hi⟩ := h
    rw [included hi]
    exact (compact i z S).image (continuous_subtype_val.comp (simplex i z).homeo.continuous)
  have e : cell S z = ∅ := Set.Subset.antisymm (fun _ hx ↦ by
    obtain ⟨x,hx,_⟩ := hx
    exact notzero x (funext fun j ↦ hx.off j fun hj ↦ h ⟨j,hj⟩)) (Set.empty_subset _)
  rw [e]
  exact isCompact_empty

theorem regular (hi : i ∈ S) (z : J → Mu m) :
    Regular (cell S z)ᶜ ({((simplex i z).homeo 0).val}ᶜ : Set (Projective J)) := by
  let e := (simplex i z).homeo
  have h0 : (0 : (simplex i z).E) ∈ region i z S := zero_mem hi z
  have h (x : (simplex i z).E) : x ∈ region i z S ↔ (e x).val ∈ cell S z := by
    rw [included hi]
    refine ⟨fun hx ↦ ⟨_,hx,rfl⟩,?_⟩
    rintro ⟨y,hy,he⟩
    exact (e.injective (Subtype.ext he)) ▸ hy
  have inc : (cell S z)ᶜ ⊆ ({(e 0).val}ᶜ : Set (Projective J)) := by
    intro p hp t
    exact hp ((show p = (e 0).val from t).symm ▸ (h _).mp h0)
  have cov (p : Projective J) : p ∈ (cell S z)ᶜ ∨ p ∈ (simplex i z).patch := by
    refine or_iff_not_imp_left.mpr fun hp ↦ ?_
    have h' : p ∈ cell S z := not_not.mp hp
    rw [included hi] at h'
    obtain ⟨x,hx,rfl⟩ := h'
    exact (e x).prop
  apply (regular_open inc (isCompact S z).isClosed.isOpen_compl isOpen_compl_singleton
    (simplex i z).opened cov).mp
  apply (regular_homeo e (Local.misses h0) (Rel.change inc _) (fun x ↦ not_congr (h x))
    (fun x ↦ not_congr (show x = 0 ↔ (e x).val = (e 0).val from
      e.injective.eq_iff.symm.trans Subtype.ext_iff))).mp
  exact Local.regular h0 (compact i z S) (convex i z S)

theorem atFace (hi : i ∈ S) (z : J → Mu m) {d : ℕ} (hd : 2 * (Fintype.card J - 1) = d+1) :
    Concentrated (cell S z)ᶜ d :=
  ((simplex i z).at_point hd ((simplex i z).homeo 0)).transport
    (fun n ↦ (AddEquiv.ofBijective _ ((regular hi z).bij n)).symm)

end Quo
end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedDOverlap
section


/-! # Projective intersections through the agreement of ray labels -/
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

variable {S D : Finset J} {i j : J} {z c : J → Mu m} {a b : Mu m} {x : Level m J}

namespace Quo
open Face Rel


variable {T : Finset J} {w : J → Mu m} {p : Projective J}

def agreement (S T : Finset J) (z w : J → Mu m) (a : Mu m) : Finset J :=
  (S ∩ T).filter fun j ↦ a * z j = w j

theorem mono (h : S ⊆ T) (z : J → Mu m) : cell S z ⊆ cell T z := by
  rintro _ ⟨x,hx,e⟩
  exact ⟨x,⟨hx.powered,fun j hj ↦ hx.off _ fun t ↦ hj (h t),hx.fixed⟩,e⟩

theorem overlap :
    p ∈ cell S z ∩ cell T w ↔ ∃ a, p ∈ cell (agreement S T z w a) z := by
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,e⟩⟩
    obtain ⟨a,rfl⟩ := runs x y (Subtype.ext e.symm)
    refine ⟨a,x,⟨hx.powered,fun j hj ↦ ?_,hx.fixed⟩,rfl⟩
    by_contra ht
    have h' : val a * x.val j ≠ 0 := mul_ne_zero (unit_ne a) ht
    have hs : j ∈ S := Classical.byContradiction fun hn ↦ ht (hx.off _ hn)
    have hk : j ∈ T := Classical.byContradiction fun hn ↦ h' (hy.off _ hn)
    have hne : a * z j ≠ w j := fun q ↦ hj (mem_filter.mpr ⟨mem_inter.mpr ⟨hs,hk⟩,q⟩)
    exact h' (ray_inj (ray_shift.mpr (hx.fixed j (not_mem_empty j)))
      (hy.fixed j (not_mem_empty j)) hne)
  rintro ⟨a,x,hx,rfl⟩
  refine ⟨mono (show agreement S T z w a ⊆ S from fun j hj ↦
    (mem_inter.mp (mem_filter.mp hj).1).1) z ⟨x,hx,rfl⟩,rotate (shift J a) x,
    (solid_iff _).mp ⟨?_,?_⟩,congrArg Subtype.val (deck a x)⟩
  · intro j hj
    have e := hx.off j (fun t ↦ hj (mem_inter.mp (mem_filter.mp t).1).2)
    change val a * x.val j = 0
    rw [e,mul_zero]
  intro j
  change ray (w j) (val a*x.val j)
  by_cases hj : j ∈ agreement S T z w a
  · rw [← (mem_filter.mp hj).2]
    exact ray_shift.mpr (hx.fixed j (not_mem_empty j))
  rw [hx.off j hj,mul_zero]
  exact ray_zero _

end Quo
end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedDGuards
section


/-! # Finite collections of projective faces and their boundaries -/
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

variable {S D : Finset J} {i j : J} {z c : J → Mu m} {a b : Mu m} {x : Level m J}

namespace Quo
open Face Rel


abbrev FaceSet (m : ℕ) (J : Type u) := Finset J × (J → Mu m)

def guard (L : Finset (FaceSet m J)) : Set (Projective J) :=
  {p | ∀ t ∈ L, p ∉ cell t.1 t.2}

def slice (t : FaceSet m J) (L : Finset (FaceSet m J)) : Finset (FaceSet m J) :=
  (L ×ˢ (univ : Finset (Mu m))).image fun b ↦
    (agreement t.1 b.1.1 t.2 b.1.2 b.2,t.2)

variable {L : Finset (FaceSet m J)} {t : FaceSet m J} {r d : ℕ}

theorem mem_slice {b : FaceSet m J} :
    b ∈ slice t L ↔ ∃ s ∈ L, ∃ a, (agreement t.1 s.1 t.2 s.2 a,t.2) = b := by
  constructor
  · intro h
    obtain ⟨⟨s,a⟩,hs,rfl⟩ := mem_image.mp h
    exact ⟨s,(mem_product.mp hs).1,a,rfl⟩
  rintro ⟨s,hs,a,rfl⟩
  exact mem_image.mpr ⟨(s,a),mem_product.mpr ⟨hs,mem_univ _⟩,rfl⟩

theorem insert_eq (t : FaceSet m J) (L : Finset (FaceSet m J)) :
    guard (insert t L) = (cell t.1 t.2)ᶜ ∩ guard L := by
  ext p
  simp [guard]

theorem none (L : Finset (FaceSet m J)) (h : ∀ t ∈ L, t.1 = ∅) : guard L = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p t ht hx
  obtain ⟨x,hx,_⟩ := hx
  rw [h t ht] at hx
  exact notzero x (funext fun j ↦ hx.off j (not_mem_empty _))

theorem slice_eq (t : FaceSet m J) (L : Finset (FaceSet m J)) :
    (cell t.1 t.2)ᶜ ∪ guard L = guard (slice t L) := by
  ext p
  constructor
  · intro h b hb hp
    obtain ⟨s,hs,a,rfl⟩ := mem_slice.mp hb
    obtain ⟨q,r⟩ := (overlap (S:=t.1) (T:=s.1) (z:=t.2) (w:=s.2) (p:=p)).mpr ⟨a,hp⟩
    exact h.elim (fun e ↦ e q) fun e ↦ e s hs r
  intro h
  refine or_iff_not_imp_left.mpr fun e s hs hps ↦ ?_
  obtain ⟨a,hp⟩ := overlap.mp (show p ∈ cell t.1 t.2 ∩ cell s.1 s.2 from
    ⟨not_not.mp e,hps⟩)
  exact h _ (mem_slice.mpr ⟨s,hs,a,rfl⟩) hp

theorem redundant (h : cell t.1 t.2 ⊆ (guard L)ᶜ) :
    guard (insert t L) = guard L := by
  rw [insert_eq,Set.inter_eq_right]
  exact fun _ hp ht ↦ h ht hp

theorem smaller (hr : t.1.card ≤ r+1) (h : ¬ cell t.1 t.2 ⊆ (guard L)ᶜ) :
    ∀ b ∈ slice t L, b.1.card ≤ r := by
  intro b hb
  obtain ⟨s,hs,a,rfl⟩ := mem_slice.mp hb
  let T := agreement t.1 s.1 t.2 s.2 a
  have hsub : T ⊆ t.1 := fun _ h ↦ (mem_inter.mp (mem_filter.mp h).1).1
  have hn : ¬ t.1 ⊆ T := by
    intro e
    apply h
    intro p hp g
    exact g s hs ((overlap (S:=t.1) (z:=t.2)).mpr ⟨a,mono e _ hp⟩).2
  have ht : T.card < t.1.card := card_lt_card ⟨hsub,hn⟩
  change T.card ≤ r
  omega

end Quo
end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedDFiniteJoin
section


/-! # The integral support bound on the diagonal quotient -/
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

variable {S D : Finset J} {i j : J} {z c : J → Mu m} {a b : Mu m} {x : Level m J}

namespace Quo
open Face Rel


variable {L : Finset (FaceSet m J)} {r d : ℕ}

theorem bounded (hd : 2 * (Fintype.card J - 1) = d+1)
    (hL : ∀ b ∈ L, b.1.card ≤ r) : Bound (guard L) d r := by
  induction r generalizing L with
  | zero =>
    rw [none L (fun t ht ↦ card_eq_zero.mp (Nat.eq_zero_of_le_zero (hL t ht)))]
    exact Bound.empty _ _
  | succ r ih =>
    induction L using Finset.induction_on with
    | empty =>
      rw [none _ (by simp)]
      exact Bound.empty _ _
    | @insert t L _ ih' =>
      have hrest := ih' (fun b hb ↦ hL b (mem_insert_of_mem hb))
      by_cases h : cell t.1 t.2 ⊆ (guard L)ᶜ
      · rw [redundant h]
        exact hrest
      obtain ⟨i,hi⟩ : t.1.Nonempty := by
        by_contra hn
        apply h
        rintro _ ⟨x,hx,_⟩
        exact False.elim (notzero x (funext fun j ↦ hx.off j fun ht ↦ hn ⟨j,ht⟩))
      have hsmall := ih (smaller (hL t (mem_insert_self t L)) h)
      rw [insert_eq]
      apply Bound.glue (Bound.base (isCompact _ _).isClosed.isOpen_compl (atFace hi t.2 hd)) hrest
      rw [slice_eq]
      exact hsmall

theorem all_faces : inner m J = guard (univ : Finset (FaceSet m J)) := by
  ext p
  constructor
  · rintro hp t _ ⟨x,hx,rfl⟩
    have h := (projects_to x).mp hp
    exact h ⟨hx.powered,fun j hj ↦ False.elim (hj (mem_univ j)),
      fun j hj ↦ False.elim (hj (mem_univ j))⟩
  intro h
  by_contra hp
  have hU := (cover (m:=m) p).resolve_left hp
  obtain ⟨x,hx⟩ := onto (⟨p,hU⟩ : outer m J)
  have e : (project x).val = p := congrArg Subtype.val hx
  have g : Placed univ univ 1 x := not_not.mp fun q ↦ hp (e ▸ (projects_to x).mpr q)
  choose z hz using fun i ↦ pure_ray (g.powered i)
  exact h (univ,z) (mem_univ _) ⟨x,⟨g.powered,g.off,fun i _ ↦ hz i⟩,e⟩

theorem quotient_bound (hd : 2 * (Fintype.card J - 1) = d+1) :
    Bound (inner m J) d (Fintype.card J) := by
  rw [all_faces]
  exact bounded hd fun _ _ ↦ Finset.card_le_univ _

end Quo
end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedDMiddle
section


/-! # Finite generation in the middle degree and comparison below -/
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

theorem delta_exact (x : H A n) (hx : push n (inclusion A) x = 0) :
    ∃ y : Relative A (n+1), deltaB A n y = x := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries A n) x
  obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff (pushCycle n (inclusion A) c)).mp hx
  have e : chains (n+1) (inclusion A) c.val = boundary (n+1) b :=
    congrArg Subtype.val hb.symm
  exact ⟨box (A:=A) (c:=b) ⟨_,e⟩,delta_box _ e⟩

theorem supported_injective (h : ∀ z : Relative A (n+1), z = 0) :
    Function.Injective (push n (inclusion A)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := delta_exact x hx
  rw [h y,map_zero]

theorem supported_bij (h : ∀ z : Relative A n, z = 0)
    (k : ∀ z : Relative A (n+1), z = 0) : Function.Bijective (push n (inclusion A)) :=
  ⟨supported_injective k,supported_onto h⟩

end Rel
namespace Milnor
open Ambient Fourier
attribute [local instance] Project.t2
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

theorem bound (hm : 2 < m) (hc : Fintype.card J = m) :
    Rel.Bound (inner m J) (2*m-3) m := by
  have h := Quo.quotient_bound (m:=m) (J:=J) (d:=2*m-3) (by omega)
  simpa only [hc] using h

theorem finite (hm : 2 < m) (ho : Odd m) (hc : Fintype.card J = m) :
    Module.Finite ℤ (H (Fermat.Fibre m J) (m-3)) := by
  have he : Even (m-3) := by
    obtain ⟨a,ha⟩ := ho
    exact ⟨a-1,by omega⟩
  have h := Rel.delta_onto (A:=inner m J) (Project.odd_vanish he)
  letI := (bound hm hc).finite (m-3+1)
  letI : Module.Finite ℤ (H (inner m J) (m-3)) :=
    Module.Finite.of_surjective (Rel.deltaB (inner m J) (m-3)).toIntLinearMap h
  apply Module.Finite.of_surjective (push (m-3) Flow.retract).toIntLinearMap
  intro y
  refine ⟨push (m-3) Flow.sectionMap y,?_⟩
  change push (m-3) Flow.retract (push (m-3) Flow.sectionMap y) = y
  have e : (Flow.retract (m:=m) (J:=J)).comp Flow.sectionMap = ContinuousMap.id _ :=
    ContinuousMap.ext Flow.left
  rw [←push_comp,e,push_id]

theorem inclusion_bij (hm : 2 < m) (hc : Fintype.card J = m) {n : ℕ}
    (hn : n < m-3) : Function.Bijective (push n (includePoint m J)) := by
  have left : (Flow.retract (m:=m) (J:=J)).comp Flow.sectionMap = ContinuousMap.id _ :=
    ContinuousMap.ext Flow.left
  have sec (x : H (Fermat.Fibre m J) n) :
      push n Flow.retract (push n Flow.sectionMap x) = x := by rw [←push_comp,left,push_id]
  have ret (x : H (inner m J) n) :
      push n Flow.sectionMap (push n Flow.retract x) = x := by rw [←push_comp,push_homotopic Flow.right,push_id]
  have e : Function.Bijective (push n (Flow.sectionMap (m:=m) (J:=J))) :=
    ⟨Function.LeftInverse.injective sec,fun y ↦ ⟨_,ret y⟩⟩
  have b := bound hm hc
  have r := Rel.supported_bij (b.vanishes n (by omega)) (b.vanishes (n+1) (by omega))
  rw [show ⇑(push n (includePoint m J)) =
    (push n (inclusion (inner m J))) ∘ (push n Flow.sectionMap) from
    funext (push_comp (inclusion (inner m J)) Flow.sectionMap)]
  exact r.comp e

end Milnor

end BUFM.Singular.Central.Join
end


end


-- RedDInteger
section



/-! # Every positive even integral projective homology group through top degree -/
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

theorem punctured_bij {n : ℕ} (i : J)
    (hn : n+2 < 2 * (Fintype.card J-1)) :
    Function.Bijective (push n (inclusion (off i))) := by
  have h := local_at i (by omega)
  exact Rel.supported_bij (h.off n (by omega)) (h.off (n+1) (by omega))

theorem top_integer {n : ℕ} (i : J) (hn : n+2 = 2 * (Fintype.card J-1)) :
    Nonempty (H (Projective J) (n+1) ≃+ ℤ) := by
  have h := local_at i (by omega)
  rw [show 2*(Fintype.card J-1) - 1 = n+1 by omega] at h
  exact ⟨(AddEquiv.ofBijective _ (top_bij i hn)).trans h.top.some⟩

theorem cyclic_aux {n : ℕ} (t : ℕ) (ht : Fintype.card J ≤ t)
    (he : Even n) (hn : n + 2 ≤ 2 * (Fintype.card J-1)) :
    Nonempty (H (Projective J) (n+1) ≃+ ℤ) := by
  induction t generalizing J with
  | zero => omega
  | succ t ih =>
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
    rcases hn.eq_or_lt with e|h
    · exact top_integer i e
    have h' := rest_count i
    have hh : n + 2 ≤ 2 * (Fintype.card (Rest i) - 1) := by
      obtain ⟨a,ha⟩ := he
      omega
    obtain ⟨e⟩ := ih (J:=Rest i) (by omega) hh
    let u := AddEquiv.ofBijective _ (punctured_bij (n:=n+1) i (by omega))
    exact ⟨u.symm.trans ((smaller i _).trans e)⟩

theorem cyclic {n : ℕ} (he : Even (n+1)) (hn : n+1 ≤ 2 * (Fintype.card J-1)) :
    Nonempty (H (Projective J) n ≃+ ℤ) := by
  cases n with
  | zero => obtain ⟨a,ha⟩ := he;omega
  | succ n =>
    apply cyclic_aux _ le_rfl _ hn
    obtain ⟨a,ha⟩ := he
    exact ⟨a-1,by omega⟩

end Project

end BUFM.Singular.Central.Join
end


end


-- RedDComponents
section



/-! # Zeroth homology and the augmentation on a path connected space -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Components
open Integral FreeAbelianGroup
variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {A : Set X}

abbrev cls : Chain X 0 →+ H0 X :=
  QuotientAddGroup.mk' (boundary (X:=X) 0).range

def mark (x : X) := cls (of (ContinuousMap.const (Simplex 0) x))

def mass0 (X : Type u) [TopologicalSpace X] : Chain X 0 →+ ℤ :=
  FreeAbelianGroup.lift fun _ ↦ 1

theorem mass_single (s : C(Simplex 0,X)) : mass0 X (of s) = 1 :=
  FreeAbelianGroup.lift.of _ s

theorem mass_zero (x : Chain X 1) : mass0 X (boundary 0 x) = 0 := by
  have h : (mass0 X).comp (boundary 0) = 0 := by
    apply FreeAbelianGroup.lift.ext
    intro s
    rw [AddMonoidHom.comp_apply,boundary_simplex,map_sum,Fin.sum_univ_two,map_zsmul,map_zsmul,
      mass_single,mass_single]
    simp [sign]
  exact DFunLike.congr_fun h x

def mass (X : Type u) [TopologicalSpace X] : H0 X →+ ℤ :=
  QuotientAddGroup.lift _ (mass0 X) (by
    rintro _ ⟨c,rfl⟩
    exact mass_zero c)

theorem mass_mark (x : X) : mass X (mark x) = 1 := mass_single (ContinuousMap.const _ x)

theorem push_mark (f : C(X,Y)) (x : X) : pushZero f (mark x) = mark (f x) := rfl

theorem homotopic {f g : C(X,Y)} (h : f.Homotopic g) (x : H0 X) :
    pushZero f x = pushZero g x := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (boundary (X:=X) 0).range x
  obtain ⟨u⟩ := h
  symm
  change cls (chains 0 g c) = cls (chains 0 f c)
  rw [←sub_eq_zero,←map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,prism_zero u c⟩

theorem same [PathConnectedSpace X] (x y : X) : mark x = mark y := by
  let p := PathConnectedSpace.somePath x y
  let h : (ContinuousMap.const (Simplex 0) x).Homotopy (ContinuousMap.const _ y) :=
    { toFun t := p t.1
      continuous_toFun := p.continuous.comp continuous_fst
      map_zero_left := fun _ ↦ p.source
      map_one_left := fun _ ↦ p.target }
  exact homotopic ⟨h⟩ (mark (centre 0))

theorem generate [PathConnectedSpace X] (x : X) (y : H0 X) :
    y = mass X y • mark x := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (boundary (X:=X) 0).range y
  change cls c = mass0 X c • mark x
  induction c using FreeAbelianGroup.induction_on with
  | C0 => simp
  | C1 s =>
    rw [mass_single,one_smul]
    have e : s = ContinuousMap.const _ (s (centre 0)) := by
      apply ContinuousMap.ext
      intro w
      exact congrArg s (Subtype.ext (funext fun i ↦ (Horn.zero_coord _ i).trans
        (Horn.zero_coord _ i).symm))
    rw [e]
    exact same _ _
  | Cn a h => rw [map_neg,map_neg,h,neg_smul]
  | Cp a b ha hb => rw [map_add,map_add,add_smul,ha,hb]

theorem cyclic [PathConnectedSpace X] (x : X) : Nonempty (H0 X ≃+ ℤ) := by
  refine ⟨AddEquiv.ofBijective (mass X) ⟨?_,?_⟩⟩
  · intro a b hab
    exact (generate x a).trans ((congrArg (· • mark x) hab).trans (generate x b).symm)
  · exact fun k ↦ ⟨k • mark x,by simp [map_zsmul,mass_mark,zsmul_eq_mul]⟩

theorem onto [PathConnectedSpace Y] (f : C(X,Y)) (x : X) :
    Function.Surjective (pushZero f) := by
  intro y
  exact ⟨mass Y y • mark x,by rw [map_zsmul,push_mark,← generate]⟩

end Components

end BUFM.Singular.Central.Join
end


end


-- RedDConnect
section


/-! # The degree zero comparison map for a pair with vanishing relative H₁ -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
namespace Components
open Integral FreeAbelianGroup
variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {A : Set X}

theorem compose (f : C(X,Y)) (g : C(Y,Z)) (x : H0 X) :
    pushZero (g.comp f) x = pushZero g (pushZero f x) := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (boundary (X:=X) 0).range x
  exact congrArg cls (chains_comp _ _ c)

theorem identity (x : H0 X) : pushZero (ContinuousMap.id X) x = x := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (boundary (X:=X) 0).range x
  exact congrArg cls (chains_id _)

theorem mono (h : ∀ z : Relative A 0, z = 0) : Function.Injective (pushZero (inclusion A)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (boundary (X:=A) 0).range x
  obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff (chains 0 (inclusion A) c)).mp hx
  have e : Rel.Good A b := ⟨c,hb.symm⟩
  obtain ⟨_,⟨w,rfl⟩,_,⟨a,rfl⟩,ha⟩ := AddSubgroup.mem_sup.mp (Rel.isNull h e)
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨a,in_injective A 0 ?_⟩
  rw [←hb,←ha,map_add,square]
  exact ((zero_add _).trans (natural _ _)).symm

end Components
namespace Project
open Ambient Topology
variable {J : Type u} [Fintype J] {K : Type v}

attribute [local instance] Project.t2
open Rel

theorem connected (h : 0 < Fintype.card J) : PathConnectedSpace (Projective J) := by
  have e : 1 < Module.finrank ℝ (J → ℂ) := by
    rw [←Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,Module.finrank_pi]
    omega
  haveI : PathConnectedSpace (Vectors J) := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank e) 0)
  exact quotient.surjective.pathConnectedSpace Ambient.project.continuous

end Project

end BUFM.Singular.Central.Join
end


end


-- RedDBelow
section


/-! # The integral comparison below the Fermat middle degree -/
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

open Integral Components Fermat

theorem inhabit (hm : 2 < m) (ho : Odd m) (hc : Fintype.card J = m) :
    Nonempty (Fibre m J) := by
  obtain ⟨a,b,_,hab,_⟩ := Fermat.Slice.intersection hm ho hc
  refine ⟨line ⟨Fermat.Slice.coords a b (-1) 1,?_,?_⟩⟩
  · intro h
    have e := congrFun h b
    simp [Fermat.Slice.coords,hab.different.symm] at e
  · change Fermat.Slice.equation m a b (-1) 1 = 0
    rw [Fermat.Slice.restrict hab.different,ho.neg_one_pow,one_pow,neg_add_cancel]

theorem inject_zero (hm : 2 < m) (hc : Fintype.card J = m) :
    Function.Injective (pushZero (includePoint m J)) := by
  have e : (Flow.retract (m:=m) (J:=J)).comp Flow.sectionMap = ContinuousMap.id _ :=
    ContinuousMap.ext Flow.left
  have sec : Function.Injective (pushZero (Flow.sectionMap (m:=m) (J:=J))) := by
    apply Function.LeftInverse.injective (g:=pushZero Flow.retract)
    intro x
    rw [←Components.compose,e,Components.identity]
  intro x y h
  apply sec
  apply Components.mono ((bound hm hc).vanishes 0 (by omega))
  rw [←Components.compose,←Components.compose]
  exact h

theorem below (hm : 2 < m) (ho : Odd m) (hc : Fintype.card J = m) :
    BelowMiddle (includePoint m J) (m-3) := by
  cases e : m-3 with
  | zero =>
    haveI := Project.connected (J:=J) (by omega)
    obtain ⟨p⟩ := inhabit hm ho hc
    exact ⟨⟨inject_zero hm hc,Components.onto _ p⟩,Components.cyclic (includePoint m J p)⟩
  | succ n =>
    have hn : Even (n+1) := by
      obtain ⟨a,ha⟩ := ho
      exact ⟨a-1,by omega⟩
    exact ⟨inclusion_bij hm hc (by omega),Project.cyclic hn (by omega)⟩

end Milnor




end BUFM.Singular.Central.Join
end


end
