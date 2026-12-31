import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecificLimits.Basic


-- FormTests
section





/-! # Analytic conditions on a single automorphic vector

The two factors are the archimedean and finite groups. The growth bound
allows nonunitary central characters. It is boundedness after dividing
the absolute value by that of a continuous automorphic character.
-/
noncomputable section
namespace BUFM.PositiveBG.FormTests
universe u
abbrev C := ULift.{u} ℂ
abbrev Fn (A G : Type u) := A → G → C.{u}
variable {A G B H : Type u} [Group A] [Group G] [Group B] [Group H]
    [TopologicalSpace A] [TopologicalSpace G] [TopologicalSpace B] [TopologicalSpace H]

def eval (x : Fn A G) (p : A × G) := (x p.1 p.2).down
def move (g : G) (x : Fn A G) : Fn A G := fun a b ↦ x a (b*g)
def rotate (a : A) (x : Fn A G) : Fn A G := fun b g ↦ x (b*a) g
def CentralLine (x : Fn A G) : Prop :=
  ∀ z : A × G, (∀ p, p * z = z * p) →
    ∃ c : ℂˣ, ∀ p, eval x (p*z) = c.val * eval x p

def FiniteOrbit (K : Subgroup A) (x : Fn A G) : Prop :=
  ∃ W : Submodule C.{u} (Fn A G), Module.Finite C.{u} W ∧
    ∀ a ∈ K, rotate a x ∈ W

def Growth (D : Set (A × G)) (x : Fn A G) : Prop :=
  ∃ (χ : A × G →* ℂˣ) (R : ℝ), Continuous χ ∧ (∀ p ∈ D, χ p = 1) ∧
    ∀ p, ‖eval x p‖ ≤ R * ‖(χ p).val‖

structure Regular (D : Set (A × G)) (K : Subgroup A) (x : Fn A G) : Prop where
  continuous : Continuous (eval x)
  smooth : IsLocallyConstant (fun g ↦ move g x)
  finite : FiniteOrbit K x
  center : CentralLine x
  growth : Growth D x

theorem constant (D : Set (A × G)) (K : Subgroup A) (c : C.{u}) :
    Regular D K (fun _ _ ↦ c) where
  continuous := continuous_const
  smooth := (IsLocallyConstant.iff_eventually_eq _).mpr fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl
  finite := by
    let x : Fn A G := fun _ _ ↦ c
    exact ⟨Submodule.span C.{u} {x}, Module.Finite.span_of_finite _ (Set.finite_singleton x),
      fun _ _ ↦ Submodule.subset_span (Set.mem_singleton x)⟩
  center := fun _ _ ↦ ⟨1,fun _ ↦ (one_mul _).symm⟩
  growth := by
    refine ⟨1,‖c.down‖,continuous_const,fun _ _ ↦ rfl,fun p ↦ ?_⟩
    change ‖c.down‖ ≤ ‖c.down‖ * ‖(1 : ℂ)‖
    rw [norm_one,mul_one]

/-- Transport by a change of coordinates and an automorphic character. -/
structure Transport (D : Set (A × G)) (K : Subgroup A) (D' : Set (B × H)) (K' : Subgroup B)
    (a : B ≃* A) (b : H ≃* G) (m : B × H →* ℂˣ) : Prop where
  arch : Continuous a
  fin : Continuous b
  weight : Continuous m
  locally : IsLocallyConstant (fun g ↦ m (1,g))
  compact : ∀ z ∈ K', a z ∈ K
  rational : ∀ p ∈ D', m p = 1 ∧ (a p.1,b p.2) ∈ D

variable {D : Set (A × G)} {K : Subgroup A} {D' : Set (B × H)} {K' : Subgroup B}
    {a : B ≃* A} {b : H ≃* G} {m : B × H →* ℂˣ}

theorem Regular.pull {x : Fn A G} (h : Regular D K x) (c : Transport D K D' K' a b m)
    (P : Fn A G →ₗ[C.{u}] Fn B H)
    (hp : ∀ x p, eval (P x) p = (m p).val * eval x (a p.1,b p.2)) :
    Regular D' K' (P x) := by
  let f : B × H ≃* A × G := a.prodCongr b
  have cf : Continuous f :=
    (c.arch.comp continuous_fst).prodMk (c.fin.comp continuous_snd)
  constructor
  · rw [show eval (P x) = fun p ↦ (m p).val * eval x (f p) from funext (hp x)]
    exact (Units.continuous_val.comp c.weight).mul (h.continuous.comp cf)
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp c.locally g,
      (IsLocallyConstant.iff_eventually_eq _).mp (h.smooth.comp_continuous c.fin) g] with k hk hm
    funext u v
    apply ULift.ext
    change eval (P x) (u,v*k) = eval (P x) (u,v*g)
    have hv := congrArg (fun y ↦ eval y (a u,b v)) hm
    change eval x (a u,b v*b k) = eval x (a u,b v*b g) at hv
    rw [hp,hp]
    dsimp only
    rw [show (u,v*k) = (u,v)*(1,k) by simp,show (u,v*g) = (u,v)*(1,g) by simp,
      map_mul,map_mul, hk]
    simp only [Prod.fst_mul,Prod.snd_mul,mul_one,map_mul,hv]
  · obtain ⟨W,hw,hk⟩ := h.finite
    refine ⟨W.map P,Module.Finite.map W P,?_⟩
    intro t ht
    let z : C.{u} := ⟨(m (t,1)).val⟩
    have er : rotate t (P x) = z • P (rotate (a t) x) := by
      funext u v
      apply ULift.ext
      change eval (P x) (u*t,v) = (m (t,1)).val * eval (P (rotate (a t) x)) (u,v)
      rw [hp,hp]
      change (m (u*t,v)).val * eval x (a (u*t),b v) =
        (m (t,1)).val * ((m (u,v)).val * eval x (a u*a t,b v))
      rw [show (u*t,v) = (u,v)*(t,1) by simp,map_mul,Units.val_mul,map_mul,
        mul_assoc,mul_left_comm]
    rw [er]
    exact (W.map P).smul_mem _ ⟨_,hk _ (c.compact t ht),rfl⟩
  · intro z hz
    have hh (p : A × G) : p * f z = f z * p := by
      obtain ⟨q,rfl⟩ := f.surjective p
      rw [←map_mul,←map_mul,hz]
    obtain ⟨t,ht⟩ := h.center (f z) hh
    refine ⟨m z * t,fun p ↦ ?_⟩
    rw [hp,hp]
    change (m (p*z)).val * eval x (f (p*z)) = (m z*t).val * ((m p).val * eval x (f p))
    rw [map_mul,map_mul,ht,Units.val_mul,Units.val_mul]
    ac_rfl
  obtain ⟨χ,R,hχ,hD,hb⟩ := h.growth
  refine ⟨m * (χ.comp f.toMonoidHom),R,c.weight.mul (hχ.comp cf),?_,?_⟩
  · intro p hp'
    obtain ⟨hm,hf⟩ := c.rational p hp'
    change m p * χ (f p) = 1
    rw [hm,hD (f p) hf,one_mul]
  intro p
  rw [hp]
  change ‖(m p).val * eval x (f p)‖ ≤ R * ‖(m p * χ (f p)).val‖
  rw [norm_mul,Units.val_mul,norm_mul,mul_left_comm R]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

end BUFM.PositiveBG.FormTests
end

end


-- FormMatrices
section



/-! # Continuity on the two general linear groups -/
noncomputable section
namespace BUFM.PositiveBG.FormTests
open Matrix
variable {R S ι : Type*} [CommRing R] [CommRing S] [TopologicalSpace R]
    [TopologicalSpace S] [Fintype ι] [DecidableEq ι]

theorem gl_map (f : R →+* S) (hf : Continuous f) :
    Continuous (GeneralLinearGroup.map (n := ι) f) := by
  apply Units.continuous_iff.mpr
  exact ⟨Units.continuous_val.matrix_map hf, Units.continuous_coe_inv.matrix_map hf⟩

theorem gl_dual (e : GL ι R ≃* GL ι R) (he : ∀ d, (e d).val = (d⁻¹.val)ᵀ) :
    Continuous e := by
  apply Units.continuous_iff.mpr
  constructor
  · simp only [Function.comp_def,he]
    exact Units.continuous_coe_inv.matrix_transpose
  simp only [←map_inv,he,inv_inv]
  exact Units.continuous_val.matrix_transpose

theorem gl_det [IsTopologicalRing R] :
    Continuous (GeneralLinearGroup.det : GL ι R → Rˣ) := by
  exact Units.continuous_iff.mpr
    ⟨Units.continuous_val.matrix_det,Units.continuous_coe_inv.matrix_det⟩

theorem gl_scalar :
    Continuous (Units.map (Matrix.scalar ι).toMonoidHom : Rˣ → GL ι R) := by
  have h : Continuous (Matrix.scalar ι : R → Matrix ι ι R) := by
    apply continuous_matrix
    intro i j
    simp only [scalar_apply,diagonal_apply]
    split
    · exact continuous_id
    exact continuous_const
  exact Units.continuous_iff.mpr
    ⟨h.comp Units.continuous_val,h.comp Units.continuous_coe_inv⟩
end BUFM.PositiveBG.FormTests
end

end


-- WhittakerMatrices
section


/-! # The first superdiagonal as an additive coordinate -/
noncomputable section
namespace BUFM.PositiveBG.FormTests
universe u
open Matrix
variable {n : ℕ} {R S : Type u} [CommRing R] [CommRing S]
abbrev Index (n : ℕ) := ULift.{u} (Fin n)
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq

structure UnitUpper (g : GL (Index.{u} n) R) : Prop where
  below : ∀ i j, j < i → g.val i j = 0
  diagonal : ∀ i, g.val i i = 1

def simpleSum (g : GL (Index.{u} n) R) : R :=
  ∑ i, ∑ j, if j.down.val = i.down.val + 1 then g.val i j else 0

namespace UnitUpper
variable {g h : GL (Index.{u} n) R}

theorem one : UnitUpper (1 : GL (Index.{u} n) R) where
  below _ _ h := Matrix.one_apply_ne (ne_of_gt h)
  diagonal _ := Matrix.one_apply_eq _

theorem mul (hg : UnitUpper g) (hh : UnitUpper h) : UnitUpper (g*h) := by
  constructor
  · intro i j hij
    rw [Units.val_mul,Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases lt_or_ge k i with hk|hk
    · rw [hg.below _ _ hk,zero_mul]
    rw [hh.below _ _ (lt_of_lt_of_le hij hk),mul_zero]
  intro i
  rw [Units.val_mul,Matrix.mul_apply,Finset.sum_eq_single i,hg.diagonal,hh.diagonal,mul_one]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hl|hl
    · rw [hg.below _ _ hl,zero_mul]
    rw [hh.below _ _ hl,mul_zero]
  simp

theorem map (hg : UnitUpper g) (f : R →+* S) :
    UnitUpper (GeneralLinearGroup.map f g) := by
  constructor
  · intro i j hi
    change f (g.val i j) = 0
    rw [hg.below _ _ hi,map_zero]
  intro i
  change f (g.val i i) = 1
  rw [hg.diagonal,map_one]

theorem entry (hg : UnitUpper g) (hh : UnitUpper h) (i j : Index.{u} n)
    (hij : j.down.val = i.down.val + 1) :
    (g*h).val i j = g.val i j + h.val i j := by
  have hi : i < j := by change i.down.val < j.down.val; omega
  rw [Units.val_mul, Matrix.mul_apply]
  rw [← Finset.sum_subset (Finset.subset_univ ({j,i} : Finset (Index.{u} n)))]
  · rw [Finset.sum_pair (ne_of_gt hi),hg.diagonal,hh.diagonal,mul_one,one_mul]
  intro k _ hk
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  rcases lt_or_gt_of_ne hk.2 with hl|hl
  · rw [hg.below _ _ hl,zero_mul]
  have hkj : j < k := by
    rcases lt_or_gt_of_ne hk.1 with ht|ht
    · change i.down.val < k.down.val at hl
      change k.down.val < j.down.val at ht
      omega
    exact ht
  rw [hh.below _ _ hkj,mul_zero]

theorem add (hg : UnitUpper g) (hh : UnitUpper h) :
    simpleSum (g*h) = simpleSum g + simpleSum h := by
  unfold simpleSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split
  next e => exact hg.entry hh i j e
  next => exact (add_zero _).symm

end UnitUpper

theorem simpleSum_one : simpleSum (1 : GL (Index.{u} n) R) = 0 := by
  have h := UnitUpper.add (UnitUpper.one (n:=n) (R:=R)) UnitUpper.one
  rw [one_mul] at h
  exact (add_eq_left.mp h.symm)

theorem simpleSum_map (f : R →+* S) (g : GL (Index.{u} n) R) :
    simpleSum (GeneralLinearGroup.map f g) = f (simpleSum g) := by
  unfold simpleSum
  simp only [map_sum,apply_ite f,map_zero]
  rfl

theorem simpleSum_continuous [TopologicalSpace R] [ContinuousAdd R] :
    Continuous (simpleSum : GL (Index.{u} n) R → R) := by
  unfold simpleSum
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  by_cases he : j.down.val = i.down.val + 1
  · simp only [if_pos he]
    exact Units.continuous_val.matrix_elem _ _
  simp only [if_neg he]
  exact continuous_const

end BUFM.PositiveBG.FormTests
end

end


-- WhittakerIntegral
section




/-! # A nonvanishing Fourier integral gives a finite-adelic Whittaker functional

We use right translation on points and left invariance on functions.
The domain is the quotient by the relation generated by rational left
multiplication. Only the positive multiplication laws of the unipotent
groups are needed. The character in the integral is the inverse character.
-/

noncomputable section
namespace BUFM.PositiveBG.FormTests
open MeasureTheory
universe u
variable {A G : Type u} [Group A] [Group G]
    [TopologicalSpace A] [TopologicalSpace G]

structure PeriodData (A G : Type u) [Group A] [Group G]
    [TopologicalSpace A] [TopologicalSpace G] where
  U : Set (A × G)
  R : Set (A × G)
  sub : R ⊆ U
  mul : ∀ {x y}, x ∈ U → y ∈ U → x*y ∈ U
  χ : A × G → ℂ
  continuous : Continuous χ
  nonzero : ∀ x, χ x ≠ 0
  add : ∀ {x y}, x ∈ U → y ∈ U → χ (x*y) = χ x * χ y
  trivial : ∀ x ∈ R, χ x = 1

namespace PeriodData
variable (D : PeriodData A G)

def Rel (x y : D.U) : Prop := ∃ r ∈ D.R, r*x.val = y.val

def Domain := Quot D.Rel
instance : TopologicalSpace D.Domain := inferInstanceAs (TopologicalSpace (Quot D.Rel))
instance : MeasurableSpace D.Domain := borel _
instance : BorelSpace D.Domain := ⟨rfl⟩

def proj (x : D.U) : D.Domain := Quot.mk D.Rel x

def shift (b : A × G) (hb : b ∈ D.U) : D.Domain → D.Domain :=
  Quot.lift (fun x : D.U ↦ D.proj ⟨x.val*b,D.mul x.property hb⟩) (by
    rintro x y ⟨r,hr,he⟩
    apply Quot.sound (r := D.Rel)
    exact ⟨r,hr,(mul_assoc r x.val b).symm.trans (congrArg (· * b) he)⟩)

variable [ContinuousMul A] [ContinuousMul G]

theorem shift_continuous (b : A × G) (hb : b ∈ D.U) : Continuous (D.shift b hb) := by
  unfold shift
  apply continuous_quot_lift
  exact continuous_quot_mk.comp
    ((continuous_subtype_val.mul continuous_const).subtype_mk _)

variable (V : Submodule C.{u} (Fn A G))

structure Forms : Prop where
  continuous : ∀ x : V, Continuous (eval x.val)
  left : ∀ x : V, ∀ r ∈ D.R, ∀ p, eval x.val (r*p) = eval x.val p

variable {D V} (h : D.Forms V)

def weight (x : V) (g : A × G) (y : D.U) := (D.χ y.val)⁻¹ * eval x.val (y.val*g)

omit [ContinuousMul A] [ContinuousMul G] in
include h in
theorem weight_eq (x : V) (g : A × G) (y z : D.U) (e : D.Rel y z) :
    D.weight x g y = D.weight x g z := by
  obtain ⟨r,hr,he⟩ := e
  unfold weight
  rw [← he,D.add (D.sub hr) y.property,D.trivial r hr,one_mul,mul_assoc,h.left x r hr]

def Forms.descend (h : D.Forms V) (x : V) (g : A × G) : D.Domain → ℂ :=
  Quot.lift (D.weight x g) (weight_eq h x g)

theorem Forms.continuous_descend (h : D.Forms V) (x : V) (g : A × G) :
    Continuous (h.descend x g) := by
  unfold descend
  apply continuous_quot_lift
  exact ((D.continuous.comp continuous_subtype_val).inv₀ (fun y ↦ D.nonzero y.val)).mul
    ((h.continuous x).comp (continuous_subtype_val.mul continuous_const))

omit [ContinuousMul A] [ContinuousMul G] in
theorem Forms.add (h : D.Forms V) (x y : V) (g : A × G) :
    h.descend (x+y) g = fun z ↦ h.descend x g z + h.descend y g z := by
  funext z
  induction z using Quot.inductionOn with
  | _ z => exact mul_add _ _ _

omit [ContinuousMul A] [ContinuousMul G] in
theorem Forms.smul (h : D.Forms V) (c : C.{u}) (x : V) (g : A × G) :
    h.descend (c • x) g = fun z ↦ c.down * h.descend x g z := by
  funext z
  induction z using Quot.inductionOn with
  | _ z => exact mul_left_comm _ _ _

variable {μ : Measure D.Domain}

theorem Forms.integrable (h : D.Forms V) [CompactSpace D.Domain] [IsFiniteMeasure μ]
    (x : V) (g : A × G) : Integrable (h.descend x g) μ :=
  (h.continuous_descend x g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def Forms.integral (h : D.Forms V) [CompactSpace D.Domain] (μ : Measure D.Domain)
    [IsFiniteMeasure μ] (g : A × G) : V →ₗ[C.{u}] C.{u} where
  toFun x := ⟨∫ z, h.descend x g z ∂μ⟩
  map_add' x y := by
    apply ULift.ext
    change ∫ z, h.descend (x+y) g z ∂μ =
      (∫ z, h.descend x g z ∂μ) + ∫ z, h.descend y g z ∂μ
    rw [h.add,integral_add (h.integrable x g) (h.integrable y g)]
  map_smul' c x := by
    apply ULift.ext
    change ∫ z, h.descend (c • x) g z ∂μ = c.down * ∫ z, h.descend x g z ∂μ
    rw [h.smul,integral_const_mul]

structure Invariant (D : PeriodData A G) (μ : Measure D.Domain) : Prop where
  right : ∀ b : A × G, ∀ hb : b ∈ D.U, μ.map (D.shift b hb) = μ

/-- Global nonvanishing on the given space, at a single unspecified
point. This only concerns the actual Fourier integral. -/
def Forms.Nonvanishing (h : D.Forms V) : Prop :=
  CompactSpace D.Domain ∧ ∃ μ : Measure D.Domain, IsProbabilityMeasure μ ∧ Invariant D μ ∧
    ∃ (x : V) (g : A × G), (∫ z, h.descend x g z ∂μ) ≠ 0

variable {a : G → V → V}
def RightAction (a : G → V → V) : Prop :=
  ∀ b x, (a b x).val = move b x.val

omit [ContinuousMul A] [ContinuousMul G] in
theorem Forms.translate (h : D.Forms V) (ha : RightAction a) (x : V) (d : A) (b : G) :
    h.descend (a b x) (d,1) = h.descend x (d,b) := by
  funext z
  induction z using Quot.inductionOn with
  | _ y =>
    change D.weight (a b x) (d,1) y = D.weight x (d,b) y
    simp only [weight,eval,ha b x,move,Prod.fst_mul,Prod.snd_mul,mul_one]

omit [ContinuousMul A] [ContinuousMul G] in
theorem Forms.transform (h : D.Forms V) (ha : RightAction a) (x : V) (d : A)
    (b : G) (hb : (1,b) ∈ D.U) :
    h.descend (a b x) (d,1) = fun z ↦ D.χ (1,b) * h.descend x (d,1) (D.shift (1,b) hb z) := by
  rw [h.translate ha]
  funext z
  induction z using Quot.inductionOn with
  | _ y =>
    change D.weight x (d,b) y = D.χ (1,b) *
      D.weight x (d,1) ⟨y.val*(1,b), D.mul y.property hb⟩
    unfold weight
    rw [D.add y.property hb,mul_inv_rev,← mul_assoc,← mul_assoc,
      mul_inv_cancel₀ (D.nonzero _),one_mul,mul_assoc y.val]
    simp only [Prod.mk_mul_mk,one_mul,mul_one]

theorem Forms.equivariant (h : D.Forms V) (ha : RightAction a)
    [CompactSpace D.Domain] [IsFiniteMeasure μ] (hi : Invariant D μ)
    (d : A) (b : G) (hb : (1,b) ∈ D.U) (x : V) :
    (h.integral μ (d,1) (a b x)).down = D.χ (1,b) * (h.integral μ (d,1) x).down := by
  change ∫ z, h.descend (a b x) (d,1) z ∂μ = D.χ (1,b) * ∫ z, h.descend x (d,1) z ∂μ
  have hs := (D.shift_continuous (1,b) hb).measurable
  have hx := integral_map (μ := μ) hs.aemeasurable
    (h.continuous_descend x (d,1)).aestronglyMeasurable
  rw [hi.right _ hb] at hx
  rw [h.transform ha x d b hb,integral_const_mul,hx]

theorem Forms.functional (h : D.Forms V) (hn : h.Nonvanishing) (ha : RightAction a) :
    ∃ f : V →ₗ[C.{u}] C.{u}, f ≠ 0 ∧
      ∀ b : G, (1,b) ∈ D.U → ∀ x, (f (a b x)).down = D.χ (1,b) * (f x).down := by
  obtain ⟨hcompact,μ,hprob,hi,x,⟨d,b⟩,hne⟩ := hn
  letI := hcompact
  letI := hprob
  refine ⟨h.integral μ (d,1),?_,fun b hb x ↦ h.equivariant ha hi d b hb x⟩
  intro hz
  have e := congrArg (fun f : V →ₗ[C.{u}] C.{u} ↦ (f (a b x)).down) hz
  change ∫ z, h.descend (a b x) (d,1) z ∂μ = 0 at e
  rw [h.translate ha] at e
  exact hne e

end PeriodData
end BUFM.PositiveBG.FormTests
end

end


-- WhittakerPhase
section



/-! # Passage from the additive character to the adelic Whittaker integral -/
noncomputable section
namespace BUFM.PositiveBG.FormTests
open Matrix
universe u
variable {K R S : Type u} [CommRing K] [CommRing R] [CommRing S]
    [TopologicalSpace R] [TopologicalSpace S] [IsTopologicalRing R] [IsTopologicalRing S]
    {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq

structure SplitPhase (K R S : Type u) [CommRing K] [CommRing R] [CommRing S]
    [TopologicalSpace R] [TopologicalSpace S] where
  left : K →+* R
  right : K →+* S
  ρ : R → ℂ
  ψ : S → ℂ
  contR : Continuous ρ
  contS : Continuous ψ
  nzR : ∀ x, ρ x ≠ 0
  nzS : ∀ y, ψ y ≠ 0
  sumR : ∀ x y, ρ (x+y) = ρ x * ρ y
  sumS : ∀ x y, ψ (x+y) = ψ x * ψ y
  zeroR : ρ 0 = 1
  diagonal_one : ∀ x, ρ (left x) * ψ (right x) = 1

namespace SplitPhase
variable (p : SplitPhase K R S)

abbrev Mat (B : Type u) [CommRing B] (n : ℕ) := GL (Index.{u} n) B

def diagonal (x : Mat K n) : Mat R n × Mat S n :=
  (GeneralLinearGroup.map p.left x,GeneralLinearGroup.map p.right x)

def unipotent (n : ℕ) : PeriodData (Mat R n) (Mat S n) where
  U := {y | UnitUpper y.1 ∧ UnitUpper y.2}
  R := {y | ∃ x, UnitUpper x ∧ p.diagonal x = y}
  sub := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hx.map _,hx.map _⟩
  mul := fun hx hy ↦ ⟨hx.1.mul hy.1,hx.2.mul hy.2⟩
  χ y := p.ρ (simpleSum y.1) * p.ψ (simpleSum y.2)
  continuous := (p.contR.comp (simpleSum_continuous.comp continuous_fst)).mul
    (p.contS.comp (simpleSum_continuous.comp continuous_snd))
  nonzero _ := mul_ne_zero (p.nzR _) (p.nzS _)
  add := by
    intro x y hx hy
    dsimp only [Prod.fst_mul,Prod.snd_mul]
    rw [hx.1.add hy.1,hx.2.add hy.2,p.sumR,p.sumS,mul_mul_mul_comm]
  trivial := by
    rintro _ ⟨x,hx,rfl⟩
    dsimp only [diagonal]
    rw [simpleSum_map,simpleSum_map,p.diagonal_one]

variable {V : Submodule C.{u} (Fn (Mat R n) (Mat S n))}

def forms (hc : ∀ x : V, Continuous (eval x.val))
    (hl : ∀ x : V, ∀ γ : Mat K n, ∀ y, eval x.val (p.diagonal γ * y) = eval x.val y) :
    (p.unipotent n).Forms V where
  continuous := hc
  left := by
    rintro x _ ⟨γ,_,rfl⟩
    exact hl x γ

theorem functional {a : Mat S n → V → V} (h : (p.unipotent n).Forms V)
    (hn : h.Nonvanishing) (ha : PeriodData.RightAction a) :
    ∃ f : V →ₗ[C.{u}] C.{u}, f ≠ 0 ∧
      ∀ b : Mat S n, UnitUpper b → ∀ x, (f (a b x)).down = p.ψ (simpleSum b) * (f x).down := by
  obtain ⟨f,hf,e⟩ := h.functional hn ha
  refine ⟨f,hf,fun b hb x ↦ ?_⟩
  rw [e b (show (1,b) ∈ (p.unipotent n).U from ⟨UnitUpper.one,hb⟩)]
  change p.ρ (simpleSum (1 : Mat R n)) * p.ψ (simpleSum b) * _ = _
  rw [simpleSum_one,p.zeroR,one_mul]

end SplitPhase
end BUFM.PositiveBG.FormTests
end

end


-- UnipotentCells
section





/-! # Polynomial coordinates and shears on the maximal unipotent group -/
noncomputable section
namespace BUFM.PositiveBG.FormTests
open Matrix
universe u
variable {K R S : Type u} [CommRing K] [CommRing R] [CommRing S] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
set_option maxHeartbeats 1700000
namespace SplitPhase

/-- When the determinant is one, the entire pair of a matrix and
its inverse is polynomial in its entries. -/
def unimodular (m : Matrix (Index.{u} n) (Index.{u} n) R) (h : m.det = 1) : Mat R n :=
  ⟨m,m.adjugate,by rw [Matrix.mul_adjugate,h,one_smul],
    by rw [Matrix.adjugate_mul,h,one_smul]⟩

abbrev Cells (n : ℕ) := Index.{u} n × Index.{u} n

def upper (x : Cells.{u} n → R) : Matrix (Index.{u} n) (Index.{u} n) R :=
  Matrix.of fun i j ↦ if i < j then x (i,j) else if i = j then 1 else 0

theorem det_upper (x : Cells.{u} n → R) : (upper x).det = 1 := by
  have h : (upper x).BlockTriangular id := by
    intro i j hj
    change j < i at hj
    simp [upper,not_lt.mpr hj.le,ne_of_gt hj]
  rw [Matrix.det_of_upperTriangular h]
  simp [upper]

def fill (x : Cells.{u} n → R) : Mat R n := unimodular (upper x) (det_upper x)

theorem upper_fill (x : Cells.{u} n → R) : UnitUpper (fill x) where
  below i j h := by
    change (upper x) i j = 0
    simp [upper,not_lt.mpr h.le,ne_of_gt h]
  diagonal i := by
    change (upper x) i i = 1
    simp [upper]

theorem fill_eq (x : Cells.{u} n → R) {g : Mat R n} (h : UnitUpper g)
    (e : ∀ i j, i < j → x (i,j) = g.val i j) : fill x = g := by
  apply Units.ext
  ext i j
  rcases lt_trichotomy i j with hl|rfl|hg
  · exact (if_pos hl : (upper x) i j = x (i,j)).trans (e _ _ hl)
  · exact ((upper_fill x).diagonal _).trans (h.diagonal _).symm
  · exact ((upper_fill x).below _ _ hg).trans (h.below _ _ hg).symm

theorem continuous_fill [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (fill : (Cells.{u} n → R) → Mat R n) := by
  have h : Continuous (upper : (Cells.{u} n → R) → _) := by
    apply continuous_matrix
    intro i j
    simp only [upper,of_apply]
    exact (continuous_apply _).if_const _ continuous_const
  exact Units.continuous_iff.mpr ⟨h,h.matrix_adjugate⟩

def shear {i j : Index.{u} n} (h : i < j) (x : R) : Mat R n :=
  unimodular (transvection i j x) (det_transvection_of_ne i j h.ne x)

theorem shear_upper {i j : Index.{u} n} (h : i < j) (x : R) : UnitUpper (shear h x) := by
  constructor
  · intro a b hab
    change transvection i j x a b = 0
    rw [transvection,add_apply,Matrix.one_apply_ne (ne_of_gt hab),zero_add]
    apply Matrix.StdBasisMatrix.apply_of_ne
    rintro ⟨rfl,rfl⟩
    exact (not_lt.mpr h.le) hab
  intro a
  change transvection i j x a a = 1
  rw [transvection,add_apply,Matrix.one_apply_eq,add_eq_left]
  apply Matrix.StdBasisMatrix.apply_of_ne
  rintro ⟨rfl,rfl⟩
  exact (lt_irrefl _ h)

theorem shear_map (f : R →+* S) {i j : Index.{u} n} (h : i < j) (x : R) :
    GeneralLinearGroup.map f (shear h x) = shear h (f x) := by
  apply Units.ext
  ext a b
  change f (transvection i j x a b) = transvection i j (f x) a b
  simp [transvection,stdBasisMatrix,one_apply,apply_ite f]

theorem shear_new {i j : Index.{u} n} (h : i < j) (x : R) {g : Mat R n} (hg : UnitUpper g) :
    (shear h x * g).val i j = g.val i j + x := by
  change (transvection i j x * g.val) i j = _
  rw [transvection_mul_apply_same,hg.diagonal,mul_one]

theorem shear_old {i j : Index.{u} n} (h : i < j) (x : R) {g : Mat R n} (hg : UnitUpper g)
    {a b : Index.{u} n} (hb : b ≤ j) (hne : (a,b) ≠ (i,j)) :
    (shear h x * g).val a b = g.val a b := by
  change (transvection i j x * g.val) a b = _
  by_cases ha : a = i
  · subst a
    have hbj : b < j := lt_of_le_of_ne hb fun e ↦ hne (by rw [e])
    rw [transvection_mul_apply_same,hg.below _ _ hbj,mul_zero,add_zero]
  exact transvection_mul_apply_of_ne i j a b ha x _

end SplitPhase
end BUFM.PositiveBG.FormTests
end

end


-- FormCharacter
section


/-! # The central character on a space of functions -/
noncomputable section
namespace BUFM.PositiveBG.FormTests
universe u
variable {A G : Type u} [Group A] [Group G]
    {V : Submodule C.{u} (Fn A G)} {x : V} {q : A × G}

/-- An eigenvalue on each individual line necessarily works on the
whole subspace. No finite-dimensionality assumption is involved. -/
theorem common (h : ∀ y : V, CentralLine y.val) (hx : eval x.val q ≠ 0)
    {z : A × G} (hz : ∀ p, p * z = z * p)
    {c : ℂˣ} (hc : ∀ p, eval x.val (p*z) = c.val * eval x.val p)
    (y : V) (p : A × G) : eval y.val (p*z) = c.val * eval y.val p := by
  have compare (v : V) (hv : eval v.val q ≠ 0) :
      eval v.val (p*z) = c.val * eval v.val p := by
    obtain ⟨d,hd⟩ := h v z hz
    let r := eval v.val q / eval x.val q
    let w := v - (⟨r⟩ : C.{u}) • x
    obtain ⟨e,he⟩ := h w z hz
    have ew (a) : eval w.val a = eval v.val a - r * eval x.val a := rfl
    have es : r * eval x.val q = eval v.val q := div_mul_cancel₀ _ hx
    have hg := he q
    rw [ew,ew,es,sub_self,mul_zero,hd,hc,mul_left_comm r,es] at hg
    rw [hd,mul_right_cancel₀ hv (sub_eq_zero.mp hg)]
  by_cases hy : eval y.val q = 0
  · have hs : eval (y + x).val q ≠ 0 := by
      change eval y.val q + eval x.val q ≠ 0
      rwa [hy,zero_add]
    have hh := compare (y+x) hs
    change eval y.val (p*z) + eval x.val (p*z) = c.val * (eval y.val p + eval x.val p) at hh
    rw [hc,mul_add] at hh
    exact add_right_cancel hh
  exact compare y hy

variable [TopologicalSpace A] [TopologicalSpace G] [ContinuousMul A] [ContinuousMul G]
    {I : Type u} [Group I] [TopologicalSpace I] [ContinuousInv I]

theorem character (h : ∀ y : V, CentralLine y.val) (hx : eval x.val q ≠ 0)
    (hs : Continuous (eval x.val)) (i : I →* A × G) (hi : Continuous i)
    (hz : ∀ z p, p * i z = i z * p) :
    ∃ ω : I →* ℂˣ, Continuous ω ∧ ∀ z (y : V) p,
      eval y.val (p*i z) = (ω z).val * eval y.val p := by
  choose c hc using fun z ↦ h x (i z) (hz z)
  let f : I →* ℂˣ := {
    toFun := c
    map_one' := by
      apply Units.ext
      apply mul_right_cancel₀ hx
      rw [← hc,map_one,mul_one,Units.val_one,one_mul]
    map_mul' a b := by
      apply Units.ext
      apply mul_right_cancel₀ hx
      rw [←hc,map_mul,←mul_assoc,hc b,hc a,Units.val_mul,mul_assoc,mul_left_comm]
  }
  have cf : Continuous (fun z ↦ (f z).val) := by
    have he : (fun z ↦ (f z).val) =
        (fun z ↦ eval x.val (q * i z) / eval x.val q) := by
      funext a
      exact (eq_div_iff hx).mpr (hc a q).symm
    rw [he]
    exact (hs.comp (continuous_const.mul hi)).div_const _
  refine ⟨f,Units.continuous_iff.mpr ⟨cf,?_⟩,fun z ↦ common h hx (hz z) (hc z)⟩
  simp_rw [← map_inv]
  exact cf.comp continuous_inv

end BUFM.PositiveBG.FormTests
end

end


-- DiagonalModulus
section


/-! # Absolute values of characters on linear groups over rings with stable range one -/

noncomputable section
namespace BUFM.PositiveBG.FormTests
open Matrix
set_option maxHeartbeats 1200000
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
namespace Pivot

def modChar (χ : GL ι R →* ℂˣ) : GL ι R →* ℝ where
  toFun g := ‖(χ g).val‖
  map_one' := by simp
  map_mul' g h := by simp

variable (χ : GL ι R →* ℂˣ)

theorem positive (g : GL ι R) : 0 < modChar χ g :=
  norm_pos_iff.mpr (χ g).ne_zero

theorem involution (g : GL ι R) (hg : g * g = 1) : modChar χ g = 1 := by
  apply (pow_left_inj₀ (positive χ g).le zero_le_one (n := 2) (by decide)).mp
  rw [one_pow,pow_two,← map_mul,hg,map_one]

def diag : (ι → Rˣ) →* GL ι R where
  toFun u :=
    ⟨diagonal (fun i ↦ (u i).val),diagonal (fun i ↦ ((u i)⁻¹).val),
     by rw [diagonal_mul_diagonal]; simp,
     by rw [diagonal_mul_diagonal]; simp⟩
  map_one' := by apply Units.ext; exact diagonal_one
  map_mul' u v := by
    apply Units.ext
    exact (diagonal_mul_diagonal (fun i ↦ (u i).val) (fun i ↦ (v i).val)).symm

def atSlot (u : Rˣ) (i : ι) : ι → Rˣ := fun j ↦ if j = i then u else 1

def interchange (i j : ι) : Matrix ι ι R :=
  of fun s t ↦ if Equiv.swap i j s = t then 1 else 0

theorem interchange_sq (i j : ι) : (interchange i j : Matrix ι ι R) * interchange i j = 1 := by
  apply Matrix.ext
  intro s t
  rw [mul_apply,Finset.sum_eq_single (Equiv.swap i j s)]
  · simp [interchange,one_apply]
  · intro b _ hb
    simp [interchange,Ne.symm hb]
  · simp

theorem same (u : Rˣ) (i j : ι) :
    modChar χ (diag (atSlot u i)) = modChar χ (diag (atSlot u j)) := by
  let P : GL ι R := ⟨interchange i j,interchange i j,interchange_sq i j,interchange_sq i j⟩
  have hp : P * diag (atSlot u i) = diag (atSlot u j) * P := by
    apply Units.ext
    apply Matrix.ext
    intro s t
    change ((interchange i j : Matrix ι ι R) * diagonal (fun k ↦ (atSlot u i k).val)) s t =
      (diagonal (fun k ↦ (atSlot u j k).val) * (interchange i j : Matrix ι ι R)) s t
    rw [mul_diagonal,diagonal_mul]
    simp only [interchange,of_apply]
    split
    next h =>
      subst t
      have e : Equiv.swap i j s = i ↔ s = j := by
        have eh : Equiv.swap i j s = Equiv.swap i j j ↔ s = j := (Equiv.swap i j).injective.eq_iff
        rwa [Equiv.swap_apply_right] at eh
      simp [atSlot,e]
    next => simp
  have hm := congrArg (modChar χ) hp
  rw [map_mul,map_mul,mul_comm _ (modChar χ P)] at hm
  exact mul_left_cancel₀ (positive χ P).ne' hm

theorem slot (hc : ∀ u : Rˣ, modChar χ (Units.map (Matrix.scalar ι).toMonoidHom u) = 1)
    (u : Rˣ) (i : ι) : modChar χ (diag (atSlot u i)) = 1 := by
  haveI : Nonempty ι := ⟨i⟩
  apply (pow_left_inj₀ (positive χ _).le zero_le_one (Fintype.card_ne_zero (α := ι))).mp
  have hd : (∏ j : ι, atSlot u j) = fun _ : ι ↦ u := by
    funext s
    rw [Finset.prod_apply]
    simp [atSlot]
  have e := congrArg ((modChar χ).comp diag) hd
  rw [map_prod] at e
  simp only [MonoidHom.comp_apply,same χ u _ i,Finset.prod_const,Finset.card_univ] at e
  rw [one_pow,e]
  exact hc _

end Pivot
end BUFM.PositiveBG.FormTests
end

end


-- RectangularSheets
section


/-! # Rectangular translations with redundant full matrix coordinates -/

noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)

abbrev idx (i : Index.{u} n) := i.down.val

theorem index_eq {i j : Index.{u} n} (h : idx i = idx j) : i = j :=
  ULift.ext _ _ (Fin.ext h)

def sheet (r : ℕ) (B : Index.{u} n → Prop) (x : Cells.{u} n → R) : Mat R n :=
  SplitPhase.fill fun p ↦ if idx p.1 < r ∧ r ≤ idx p.2 ∧ B p.2 then x p else 0

theorem upper_sheet (r : ℕ) (B : Index.{u} n → Prop) (x : Cells.{u} n → R) :
    UnitUpper (sheet r B x) := SplitPhase.upper_fill _

theorem sheet_entry (r : ℕ) (B : Index.{u} n → Prop) (x : Cells.{u} n → R)
    (i j : Index.{u} n) :
    (sheet r B x).val i j =
      (1 : Matrix (Index.{u} n) (Index.{u} n) R) i j + if idx i < r ∧ r ≤ idx j ∧ B j then x (i,j) else 0 := by
  change SplitPhase.upper (fun p ↦ if idx p.1 < r ∧ r ≤ idx p.2 ∧ B p.2 then x p else 0) i j = _
  by_cases hij : i < j
  · simp only [SplitPhase.upper,of_apply,if_pos hij,Matrix.one_apply_ne hij.ne,zero_add]
  have he : ¬(idx i < r ∧ r ≤ idx j ∧ B j) := fun h ↦ hij (Nat.lt_of_lt_of_le h.1 h.2.1)
  simp only [SplitPhase.upper,of_apply,if_neg hij,if_neg he,add_zero,Matrix.one_apply]

def Off (r : ℕ) (g : Mat R n) : Prop :=
  ∀ i j, r ≤ idx i ∨ idx j < r → (g.val - 1) i j = 0

theorem off_sheet (r : ℕ) (B : Index.{u} n → Prop) (x : Cells.{u} n → R) :
    Off r (sheet r B x) := by
  intro i j h
  rw [sub_apply,sheet_entry,add_sub_cancel_left,if_neg]
  exact fun h' ↦ h.elim (not_le.mpr h'.1) (not_lt.mpr h'.2.1)

theorem Off.prod {r : ℕ} {g h : Mat R n} (hg : Off r g) (hh : Off r h) :
    (g*h).val - 1 = (g.val-1) + (h.val-1) := by
  have he : (g.val-1) * (h.val-1) = 0 := by
    ext i j
    rw [Matrix.mul_apply,zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases lt_or_ge (idx k) r with hk|hk
    · rw [hg i k (.inr hk),zero_mul]
    rw [hh k j (.inl hk),mul_zero]
  rw [Matrix.sub_mul,Matrix.mul_sub,mul_one,one_mul] at he
  rw [Units.val_mul]
  have e := sub_eq_zero.mp he
  rw [eq_add_of_sub_eq e]
  abel

theorem sheet_sum (r : ℕ) (B : Index.{u} n → Prop) (x y : Cells.{u} n → R) :
    sheet r B (x+y) = sheet r B x * sheet r B y := by
  apply Units.ext
  suffices (sheet r B (x+y)).val - 1 = (sheet r B x * sheet r B y).val - 1 from sub_left_inj.mp this
  rw [(off_sheet _ _ x).prod (off_sheet _ _ y)]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,sheet_entry,add_sub_cancel_left,Pi.add_apply]
  split <;> simp

theorem sheet_zero (r : ℕ) (B : Index.{u} n → Prop) : sheet r B (0 : Cells.{u} n → R) = 1 :=
  mul_left_cancel (by rw [← sheet_sum,zero_add,mul_one] :
    sheet r B 0 * sheet r B (0 : Cells.{u} n → R) = sheet r B 0 * 1)

theorem sheet_cont [TopologicalSpace R] [IsTopologicalRing R] (r : ℕ)
    (B : Index.{u} n → Prop) : Continuous (sheet r B (R:=R)) := by
  refine SplitPhase.continuous_fill.comp (continuous_pi fun p ↦ ?_)
  exact (continuous_apply p).if_const _ continuous_const

theorem sheet_map (f : R →+* S) (r : ℕ) (B : Index.{u} n → Prop) (x : Cells.{u} n → R) :
    GeneralLinearGroup.map f (sheet r B x) = sheet r B (fun p ↦ f (x p)) := by
  apply Units.ext
  ext i j
  change f ((sheet r B x).val i j) = _
  simp only [sheet_entry,Matrix.one_apply,map_add,apply_ite f,map_one,map_zero]

end BUFM.Fourier
end

end


-- ColumnSheets
section


/-! # Initial segments of one column and of a rectangular radical -/

noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)

variable (j : Index.{u} n)

def column (s : ℕ) (x : Index.{u} n → R) : Mat R n :=
  sheet (min s (idx j)) (· = j) (fun p ↦ x p.1)

def rect (s m : ℕ) (z : Cells.{u} n → R) : Mat R n :=
  sheet s (fun k ↦ idx k < m) z

theorem col_entry (s : ℕ) (x : Index.{u} n → R) (a b : Index.{u} n) :
    (column j s x).val a b = (1 : Matrix (Index.{u} n) (Index.{u} n) R) a b +
      if idx a < s ∧ idx a < idx j ∧ b = j then x a else 0 := by
  rw [column,sheet_entry]
  by_cases hb : b = j
  · simp only [hb,min_le_right,lt_min_iff, and_true,true_and]
  · simp only [hb,and_false]

theorem rect_entry (s m : ℕ) (z : Cells.{u} n → R) (a b : Index.{u} n) :
    (rect s m z).val a b = (1 : Matrix (Index.{u} n) (Index.{u} n) R) a b +
      if idx a < s ∧ s ≤ idx b ∧ idx b < m then z (a,b) else 0 :=
  by rw [rect,sheet_entry]; split <;> simp_all

theorem col_off {s : ℕ} (h : s ≤ idx j) (x : Index.{u} n → R) : Off s (column j s x) := by
  unfold column
  rw [min_eq_left h]
  exact off_sheet _ _ _

theorem upper_col (s : ℕ) (x : Index.{u} n → R) :
    UnitUpper (column j s x) := upper_sheet _ _ _

theorem col_sum (s : ℕ) (x y : Index.{u} n → R) :
    column j s (x+y) = column j s x * column j s y :=
  sheet_sum _ _ (fun p ↦ x p.1) (fun p ↦ y p.1)

theorem col_zero (s : ℕ) : column j s (0 : Index.{u} n → R) = 1 :=
  sheet_zero _ _

theorem col_cont [TopologicalSpace R] [IsTopologicalRing R] (s : ℕ) :
    Continuous (column j s (R:=R)) :=
  (sheet_cont _ _).comp (continuous_pi fun p ↦ continuous_apply p.1)

theorem col_map (f : R →+* S) (s : ℕ) (x : Index.{u} n → R) :
    GeneralLinearGroup.map f (column j s x) = column j s (fun i ↦ f (x i)) :=
  sheet_map _ _ _ _

theorem col_extend {s t : ℕ} (h : s ≤ t) (x : Index.{u} n → R) :
    column j t (fun a ↦ if idx a < s then x a else 0) = column j s x := by
  apply Units.ext
  ext a b
  rw [col_entry,col_entry]
  by_cases ha : idx a < s
  · simp only [ha,ha.trans_le h,if_true]
  simp [ha]

theorem col_read {s : ℕ} (g : Mat R n)
    (h : ∀ a b, (g.val-1) a b ≠ 0 → idx a < s ∧ idx a < idx j ∧ b = j) :
    ∃ x, column j s x = g := by
  refine ⟨fun a ↦ (g.val-1) a j,Units.ext ?_⟩
  ext a b
  rw [col_entry]
  split
  · rename_i he
    rw [he.2.2,sub_apply,add_sub_cancel]
  · rename_i he
    rw [add_zero]
    exact (sub_eq_zero.mp (not_ne_iff.mp (mt (h a b) he))).symm

theorem rect_read {s m : ℕ} (g : Mat R n)
    (h : ∀ a b, (g.val-1) a b ≠ 0 → idx a < s ∧ s ≤ idx b ∧ idx b < m) :
    ∃ z, rect s m z = g := by
  refine ⟨fun p ↦ (g.val-1) p.1 p.2,Units.ext ?_⟩
  ext a b
  rw [rect_entry]
  split
  · rw [sub_apply,add_sub_cancel]
  · rename_i he
    rw [add_zero]
    exact (sub_eq_zero.mp (not_ne_iff.mp (mt (h a b) he))).symm

end BUFM.Fourier
end

end


-- PivotReflections
section


/-! # Absolute values of characters on linear groups over rings with stable range one -/

noncomputable section
namespace BUFM.PositiveBG.FormTests
open Matrix
set_option maxHeartbeats 1200000
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
namespace Pivot


/-- A change in one column. When `v i = -2` this is a reflection, including
over rings where 2 is not a unit. -/
def column (i : ι) (v : ι → R) : Matrix ι ι R :=
  1 + of (fun a b ↦ if i = b then v a else 0)

theorem column_mul (i : ι) (v : ι → R) (M : Matrix ι ι R) (j k : ι) :
    (column i v * M) j k = M j k + v j * M i k := by
  unfold column
  rw [add_mul,one_mul,add_apply,mul_apply]
  simp [ite_mul]

theorem column_sq (i : ι) (v : ι → R) (h : v i = -2) :
    column i v * column i v = 1 := by
  apply Matrix.ext
  intro j k
  rw [column_mul]
  by_cases he : i = k
  · subst k
    simp only [column,add_apply,of_apply,ite_true,one_apply_eq,h]
    ring
  · simp only [column,add_apply,of_apply,if_neg he,one_apply_ne he,add_zero,mul_zero]

def down (i : ι) (v : ι → R) (h : v i = -2) : GL ι R :=
  ⟨column i v,column i v,column_sq i v h,column_sq i v h⟩

theorem row_sq (i : ι) (v : ι → R) (h : v i = -2) :
    (column i v)ᵀ * (column i v)ᵀ = 1 := by
  rw [← transpose_mul,column_sq i v h,transpose_one]

def across (i : ι) (v : ι → R) (h : v i = -2) : GL ι R :=
  ⟨(column i v)ᵀ,(column i v)ᵀ,row_sq i v h,row_sq i v h⟩

theorem across_mul (i : ι) (v : ι → R) (h : v i = -2) (M : GL ι R) (j k : ι) :
    (across i v h * M).val j k =
      M.val j k + (if i = j then ∑ b, v b * M.val b k else 0) := by
  change ((column i v)ᵀ * M.val) j k = _
  unfold column
  rw [transpose_add,transpose_one,add_mul,one_mul,add_apply,mul_apply]
  split <;> simp_all only [transpose_apply,of_apply,if_true,if_false,zero_mul,Finset.sum_const_zero]

theorem across_mod (χ : GL ι R →* ℂˣ) (i : ι) (v : ι → R) (h : v i = -2) :
    modChar χ (across i v h) = 1 :=
  involution _ _ (Units.ext (row_sq i v h))

theorem down_mod (χ : GL ι R →* ℂˣ) (i : ι) (v : ι → R) (h : v i = -2) :
    modChar χ (down i v h) = 1 :=
  involution _ _ (Units.ext (column_sq i v h))

/-- Bass stable range one in the form used by the row operation. -/
def Stable (R : Type*) [CommRing R] : Prop :=
  ∀ a b : R, ∃ t : R, IsUnit (a + t * (1 - b * a))

def fixedColumn (M : GL ι R) (j : ι) : Prop :=
  ∀ k : ι, M.val k j = (1 : Matrix ι ι R) k j

theorem fixedColumn.left {M : GL ι R} {j : ι} (h : fixedColumn M j) (N : GL ι R) (k : ι) :
    (N*M).val k j = N.val k j := by
  rw [Units.val_mul,mul_apply]
  unfold fixedColumn at h
  simp_rw [h]
  rw [← mul_apply,mul_one]

theorem fixedColumn.inv {M : GL ι R} {j : ι} (h : fixedColumn M j) :
    fixedColumn M⁻¹ j := by
  intro k
  rw [← h.left M⁻¹ k,inv_mul_cancel,Units.val_one]

end Pivot
end BUFM.PositiveBG.FormTests
end

end


-- ActiveBlock
section


/-! # Conjugating a column by the preceding general linear group -/

noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)

/-- The upper left copy of GL(m), in a fixed ambient size. -/
def Active (m : ℕ) (g : Mat R n) : Prop :=
  ∀ a b, m ≤ idx a ∨ m ≤ idx b → g.val a b = (1 : Matrix (Index.{u} n) (Index.{u} n) R) a b

variable {m k : ℕ} {g : Mat R n}

theorem Active.weaken (h : Active m g) (hm : m ≤ k) : Active k g :=
  fun a b e ↦ h a b (e.imp (hm.trans ·) (hm.trans ·))

theorem Active.map (h : Active m g) (f : R →+* S) :
    Active m (GeneralLinearGroup.map f g) := by
  intro a b e
  change f (g.val a b) = _
  rw [h a b e]
  simp only [Matrix.one_apply,apply_ite f,map_zero,map_one]

theorem active_col (j : Index.{u} n) (s : ℕ) (x : Index.{u} n → R) :
    Active (idx j+1) (column j s x) := by
  intro a b e
  rw [col_entry,if_neg,add_zero]
  rintro ⟨_,ha,rfl⟩
  omega

theorem active_rect {s t : ℕ} (h : s ≤ t) (z : Cells.{u} n → R) :
    Active t (rect s t z) := by
  intro a b e
  rw [rect_entry,if_neg,add_zero]
  omega

theorem still {a : Index.{u} n} (h : ∀ k, g.val a k = (1 : Matrix (Index.{u} n) (Index.{u} n) R) a k)
    (x : Index.{u} n → R) : (g.val *ᵥ x) a = x a := by
  rw [mulVec,dotProduct]
  simp only [h]
  exact congrFun (Matrix.one_mulVec x) a

theorem Active.fixed (h : Active m g) (a : Index.{u} n) (ha : m ≤ idx a)
    (x : Index.{u} n → R) : (g.val *ᵥ x) a = x a :=
  still (g:=g) (fun k ↦ h a k (.inl ha)) x

variable (j : Index.{u} n) (s : ℕ) (x : Index.{u} n → R) (g : Mat R n)

theorem col_left (a b : Index.{u} n) :
    (column j s x * g).val a b = g.val a b +
      if idx a < s ∧ idx a < idx j then x a * g.val j b else 0 := by
  rw [Units.val_mul,Matrix.mul_apply]
  simp only [col_entry,add_mul,Finset.sum_add_distrib,
    ← Matrix.mul_apply, Matrix.one_mul]
  congr 1
  rw [Finset.sum_eq_single j]
  · by_cases ha : idx a < s ∧ idx a < idx j
    · simp [ha,ha.1,ha.2]
    · simp only [and_true,if_neg ha,zero_mul,eq_self_iff_true]
  · intro k _ hk
    simp [hk]
  · simp

theorem col_right (a b : Index.{u} n) :
    (g * column j s x).val a b = g.val a b +
      if b = j then ∑ k, if idx k < s ∧ idx k < idx j then g.val a k * x k else 0 else 0 := by
  rw [Units.val_mul,Matrix.mul_apply]
  simp only [col_entry,mul_add,Finset.sum_add_distrib]
  rw [← Matrix.mul_apply, Matrix.mul_one]
  by_cases hb : b = j
  · simp [hb,mul_ite]
  simp [hb]

theorem Active.exchange (h : Active (idx j) g) :
    g * column j (idx j) x = column j (idx j) (g.val *ᵥ x) * g := by
  apply Units.ext
  ext a b
  rw [col_right,col_left,h j b (.inl le_rfl),Matrix.one_apply]
  by_cases hb : b = j
  · subst b
    simp only [if_true,and_self,mul_one]
    by_cases ha : idx a < idx j
    · rw [if_pos ha]
      congr 1
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      split
      · rfl
      · rename_i hk
        dsimp only
        rw [h a k (.inr (le_of_not_gt hk)),Matrix.one_apply_ne,zero_mul]
        exact fun e ↦ hk (e ▸ ha)
    · rw [if_neg ha,Finset.sum_eq_zero]
      intro k _
      split
      · rename_i hk
        rw [h a k (.inl (le_of_not_gt ha)),Matrix.one_apply_ne,zero_mul]
        exact fun e ↦ ha (e.symm ▸ hk)
      rfl
  simp [hb,Ne.symm hb]

end BUFM.Fourier
end

end


-- StableElimination
section


/-! # Absolute values of characters on linear groups over rings with stable range one -/

noncomputable section
namespace BUFM.PositiveBG.FormTests
open Matrix
set_option maxHeartbeats 1200000
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
namespace Pivot
variable (χ : GL ι R →* ℂˣ)
    (hc : ∀ u : Rˣ, modChar χ (Units.map (Matrix.scalar ι).toMonoidHom u) = 1)


theorem find (hR : Stable R) (M : GL ι R) (i : ι) :
    ∃ N : GL ι R, modChar χ N = modChar χ M ∧ IsUnit (N.val i i) ∧
      ∀ j : ι, j ≠ i → fixedColumn M j → fixedColumn N j := by
  obtain ⟨t,ht⟩ := hR (-M.val i i) (-(M⁻¹).val i i)
  let v : ι → R := fun j ↦ t * (M⁻¹).val i j -
    if i = j then 2 + t * (M⁻¹).val i i else 0
  have he : v i = -2 := by simp [v]
  refine ⟨across i v he * M,by rw [map_mul,across_mod,one_mul],?_,?_⟩
  · have hm : ∑ j, (M⁻¹).val i j * M.val j i = 1 := by
      rw [← Matrix.mul_apply,← Units.val_mul,inv_mul_cancel,Units.val_one,one_apply_eq]
    rw [across_mul,if_pos rfl]
    have eq : ∑ j, v j * M.val j i = t * 1 - (2 + t * (M⁻¹).val i i) * M.val i i := by
      simp only [v,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,hm,
        ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [eq]
    convert ht using 1
    ring
  · intro j h hj k
    rw [hj.left]
    have hv : v j = 0 := by
      unfold v
      rw [hj.inv i,one_apply_ne h.symm,if_neg h.symm,mul_zero,sub_zero]
    change (column i v)ᵀ k j = _
    simp only [transpose_apply,column,add_apply,of_apply,hv,ite_self,add_zero,one_apply,eq_comm]

include hc in
theorem scale (M : GL ι R) (i : ι) (h : IsUnit (M.val i i)) :
    ∃ N : GL ι R, modChar χ N = modChar χ M ∧ N.val i i = -1 ∧
      ∀ j : ι, j ≠ i → fixedColumn M j → fixedColumn N j := by
  let u := -h.unit⁻¹
  let D := diag (atSlot u i)
  have hd (j k : ι) : (D*M).val j k = (atSlot u i j).val * M.val j k :=
    Matrix.diagonal_mul (fun a ↦ (atSlot u i a).val) M.val j k
  refine ⟨D*M,by rw [map_mul,slot χ hc,one_mul],?_,?_⟩
  · rw [hd]
    simp only [atSlot,if_true,u,Units.val_neg,neg_mul]
    exact congrArg Neg.neg h.unit.inv_val
  · intro j hj hm k
    rw [hd,hm k]
    by_cases he : k = j
    · subst k
      simp [atSlot,hj]
    rw [one_apply_ne he,mul_zero]

theorem clear (M : GL ι R) (i : ι) (h : M.val i i = -1) :
    ∃ N : GL ι R, modChar χ N = modChar χ M ∧ fixedColumn N i ∧
      ∀ j : ι, j ≠ i → fixedColumn M j → fixedColumn N j := by
  let v : ι → R := fun j ↦ M.val j i - (1 : Matrix ι ι R) j i
  have hv : v i = -2 := by unfold v; rw [h,one_apply_eq]; ring
  refine ⟨down i v hv * M,by rw [map_mul,down_mod,one_mul],?_,?_⟩
  · intro j
    change (column i v * M.val) j i = _
    rw [column_mul,h]
    unfold v
    ring
  · intro j hj hm k
    rw [hm.left]
    change column i v k j = _
    simp only [column,add_apply,of_apply,if_neg hj.symm,add_zero]

include hc in
theorem total (hR : Stable R) (M : GL ι R) : modChar χ M = 1 := by
  suffices ∀ s : Finset ι, ∀ N : GL ι R, (∀ j ∉ s, fixedColumn N j) → modChar χ N = 1 from
    this Finset.univ M (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro N hn
    have he : N = 1 := Units.ext (Matrix.ext fun k j ↦ hn j (by simp) k)
    rw [he,map_one]
  | @insert i s hi ih =>
    intro N hn
    obtain ⟨P,h₁,hp,hp'⟩ := find χ hR N i
    obtain ⟨Q,h₂,hq,hq'⟩ := scale χ hc P i hp
    obtain ⟨D,h₃,hd,hd'⟩ := clear χ Q i hq
    rw [← h₁,← h₂,← h₃]
    apply ih
    intro j hj
    by_cases he : j = i
    · exact he.symm ▸ hd
    exact hd' j he (hq' j he (hp' j he (hn j (by simp [he,hj]))))

end Pivot
end BUFM.PositiveBG.FormTests
end

end


-- ColumnFrequency
section


/-! # Simple-root values on partial columns -/

noncomputable section
namespace BUFM.Fourier
open BUFM.PositiveBG.FormTests Matrix
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq
open SplitPhase (Mat Cells)

variable {j : Index.{u} n} {s : ℕ}

def previous (j : Index.{u} n) : Index.{u} n :=
  ⟨⟨idx j - 1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.down.isLt⟩⟩

theorem prev_step (hj : 0 < idx j) : idx j = idx (previous j) + 1 := by
  change idx j = idx j - 1 + 1
  omega

theorem prev_lt (hj : 0 < idx j) : idx (previous j) < idx j := by
  have := prev_step hj
  omega

theorem col_super (x : Index.{u} n → R) (a b : Index.{u} n) (h : idx b = idx a + 1) :
    (column j s x).val a b = if idx a < s ∧ b = j then x a else 0 := by
  have hne : a ≠ b := fun e ↦ by subst b; omega
  rw [col_entry,Matrix.one_apply_ne hne,zero_add]
  by_cases e : b = j
  · subst b
    simp [show idx a < idx j by omega]
  simp [e]

theorem zero_super (h : s < idx j) (x : Index.{u} n → R) :
    simpleSum (column j s x) = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  split
  · rename_i e
    rw [col_super _ _ _ e,if_neg]
    rintro ⟨ha,rfl⟩
    change idx b = idx a + 1 at e
    omega
  rfl

theorem simple_column (hj : 0 < idx j) (x : Index.{u} n → R) :
    simpleSum (column j (idx j) x) = x (previous j) := by
  have e := prev_step hj
  unfold simpleSum
  rw [Finset.sum_eq_single (previous j)]
  · rw [Finset.sum_eq_single j]
    · rw [if_pos e,col_super _ _ _ e,if_pos ⟨prev_lt hj,rfl⟩]
    · intro b _ hb
      exact if_neg (fun he ↦ hb (index_eq (he.trans e.symm)))
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    split
    · rename_i eq
      rw [col_super _ _ _ eq,if_neg]
      rintro ⟨_,rfl⟩
      exact ha (index_eq (Nat.succ.inj (eq.symm.trans e)))
    rfl
  · simp

end BUFM.Fourier
end

end


-- InvariantBounds
section



/-! # Absolute values of characters on linear groups over rings with stable range one -/

noncomputable section
namespace BUFM.PositiveBG.FormTests
open Matrix
set_option maxHeartbeats 1200000
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
namespace Pivot


open Filter
variable {G : Type*} [Group G] {f : G → ℝ} {χ : G →* ℂˣ} {c : ℝ}

theorem lower (h : ∀ p, f p ≤ c * ‖(χ p).val‖)
    {p : G} (hp : 0 < f p) {z : G} (hz : ∀ q, f (q*z) = f q) :
    1 ≤ ‖(χ z).val‖ := by
  by_contra! ht
  have hpow (n : ℕ) : f (p*z^n) = f p := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,← mul_assoc,hz,ih]
  have hlt : Tendsto (fun n : ℕ ↦ c * ‖(χ p).val‖ * ‖(χ z).val‖^n) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht).const_mul
      (c * ‖(χ p).val‖)
  apply not_le.mpr hp
  apply ge_of_tendsto hlt
  filter_upwards with n
  simpa only [hpow,map_mul,Units.val_mul,map_pow,Units.val_pow_eq_pow_val,norm_mul,norm_pow,mul_assoc]
    using h (p*z^n)

theorem modulus_one (h : ∀ p, f p ≤ c * ‖(χ p).val‖)
    {p : G} (hp : 0 < f p) {z : G} (hz : ∀ q, f (q*z) = f q) :
    ‖(χ z).val‖ = 1 := by
  have hv : ∀ q, f (q*z⁻¹) = f q := fun q ↦ by
    rw [← hz (q*z⁻¹),inv_mul_cancel_right]
  have h' := lower h hp hv
  apply le_antisymm _ (lower h hp hz)
  calc
    ‖(χ z).val‖ = ‖(χ z).val‖ * 1 := (mul_one _).symm
    _ ≤ ‖(χ z).val‖ * ‖(χ z⁻¹).val‖ := mul_le_mul_of_nonneg_left h' (norm_nonneg _)
    _ = 1 := by rw [← norm_mul,← Units.val_mul,← map_mul,mul_inv_cancel,map_one,Units.val_one,norm_one]

theorem bounded {S : Type*} [CommRing S] (hR : Stable R) (hS : Stable S)
    (x : GL ι R × GL ι S → ℂ)
    (χ : GL ι R × GL ι S →* ℂˣ) (c : ℝ)
    (h : ∀ p, ‖x p‖ ≤ c * ‖(χ p).val‖)
    (hz : ∀ (u : Rˣ) (v : Sˣ) p, ‖x (p * (Units.map (Matrix.scalar ι).toMonoidHom u,
      Units.map (Matrix.scalar ι).toMonoidHom v))‖ = ‖x p‖) :
    ∃ d : ℝ, ∀ p, ‖x p‖ ≤ d := by
  by_cases hx : ∃ p, 0 < ‖x p‖
  · obtain ⟨p,hp⟩ := hx
    let a := χ.comp (MonoidHom.inl _ _)
    let b := χ.comp (MonoidHom.inr _ _)
    have ha (u : Rˣ) : modChar a (Units.map (Matrix.scalar ι).toMonoidHom u) = 1 := by
      have hu := hz u 1
      rw [map_one] at hu
      exact modulus_one (f:=fun t ↦ ‖x t‖) h hp hu
    have hb (v : Sˣ) : modChar b (Units.map (Matrix.scalar ι).toMonoidHom v) = 1 := by
      have hv := hz 1 v
      rw [map_one] at hv
      exact modulus_one (f:=fun t ↦ ‖x t‖) h hp hv
    refine ⟨c,?_⟩
    rintro ⟨g,k⟩
    apply (h (g,k)).trans
    have he : (g,k) = ((g,1) : GL ι R × GL ι S) * (1,k) := by simp
    rw [he,map_mul,Units.val_mul,norm_mul]
    change c * (modChar a g * modChar b k) ≤ c
    rw [total a ha hR,total b hb hS,mul_one,mul_one]
  exact ⟨0,fun p ↦ le_of_not_gt fun h' ↦ hx ⟨p,h'⟩⟩

end Pivot
end BUFM.PositiveBG.FormTests
end

end


-- PeriodTwist
section



/-! # Twists trivial on the integrating subgroup -/
noncomputable section
namespace BUFM.PositiveBG.FormTests
open MeasureTheory Matrix
universe u

local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq

theorem UnitUpper.determinant {n : ℕ} {R : Type u} [CommRing R]
    {g : GL (Index.{u} n) R} (h : UnitUpper g) :
    GeneralLinearGroup.det g = 1 := by
  have ht : g.val.BlockTriangular id := fun i j hij ↦ h.below _ _ hij
  apply Units.ext
  change Matrix.det g.val = (1 : R)
  rw [Matrix.det_of_upperTriangular ht]
  exact Finset.prod_eq_one fun i _ ↦ h.diagonal i

namespace PeriodData
variable {A G : Type u} [Group A] [Group G] [TopologicalSpace A] [TopologicalSpace G]
    {D : PeriodData A G} {V W : Submodule C.{u} (Fn A G)}
    {s : D.Forms V} {t : D.Forms W}

theorem Forms.twisted {x : V} {y : W} {f : (A × G) →* (C.{u})ˣ}
    (hf : ∀ b ∈ D.U, f b = 1) (he : ∀ b, eval y.val b = (f b).val.down * eval x.val b)
    (g : A × G) :
    t.descend y g = fun z ↦ (f g).val.down * s.descend x g z := by
  funext z
  induction z using Quot.inductionOn with
  | _ u =>
    change (D.χ u.val)⁻¹ * eval y.val (u.val*g) =
      (f g).val.down * ((D.χ u.val)⁻¹ * eval x.val (u.val*g))
    rw [he,map_mul,hf _ u.prop,one_mul,mul_left_comm]

theorem Forms.untwist (f : (A × G) →* (C.{u})ˣ) (hf : ∀ b ∈ D.U, f b = 1)
    (he : ∀ y : W, ∃ x : V, ∀ b, eval y.val b = (f b).val.down * eval x.val b)
    (h : t.Nonvanishing) : s.Nonvanishing := by
  obtain ⟨hc,μ,hμ,hi,y,g,hg⟩ := h
  obtain ⟨x,hx⟩ := he y
  refine ⟨hc,μ,hμ,hi,x,g,fun h0 ↦ hg ?_⟩
  rw [Forms.twisted (s:=s) (t:=t) hf hx,integral_const_mul,h0,mul_zero]
end PeriodData
end BUFM.PositiveBG.FormTests
end

end
