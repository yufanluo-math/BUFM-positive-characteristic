import CoreBatch19124
import CoreBatch19116
import CoreBatch10075
import CoreBatch10057
import CoreBatch10085


-- RedIGModels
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
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

open Analytic BUFM.Jacquet BUFM.PositiveBG.CuspidalTensor
variable {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}
    {D : Dir.{u} n → Module.End Coefficient.{u} V}

def representation (h : Integrated i) : Tests.Rep (group.{u} r n) (completion i) where
  act := h.motion.linear
  one x := congrArg (fun T => (T : End Coefficient.{u} (completion i)) x) (map_one h.action)
  mul a b x := congrArg (fun T => (T : End Coefficient.{u} (completion i)) x) (map_mul h.action a b)
  strong := h.motion.strong
  norm := h.motion.isometry

variable [Module ℝ V] [IsScalarTower ℝ Coefficient.{u} V] [SMulCommClass Coefficient.{u} ℝ V]

lemma derived {p : ℝ → group.{u} r n} {X : CMats.{u} n}
    (h : Integrated i) (hg : Generators i D) (hp : Flow p X) (hv : Valid r X)
    (x : V) {y : V}
    (hd : HasDerivAt (fun t => Analytic.shift _ (p t) (i x)) (i y) 0) :
    (representation h).Derived (transport hp) (embed i x) (embed i (infinitesimal D X x)) := by
  have he : i y = i (infinitesimal D X x) := by
    apply BoundedContinuousFunction.ext
    intro g
    apply samples
    intro b
    exact ((evalProbe b g).hasFDerivAt.comp_hasDerivAt _ hd).unique
      (hg.along x b g p X hv hp.start hp.deriv)
  rw [he] at hd
  exact h.derivative p _ _ hd

lemma radial_derived [Nonempty (Ix.{u} n)] (h : Integrated i) (hg : Generators i D)
    (hs : SmoothBounded B i) (x : V) :
    (representation h).Derived (A r n) (embed i x)
      (embed i (infinitesimal D (diagonal (fun a => (depth a:ℂ))) x)) := by
  let z := fun a : Ix.{u} n => (depth a:ℂ)
  have hz : ∀ a, Legal r (z a) := fun _ => Legal.real _ _
  have hv : Valid r (diagonal z) := by
    intro j k
    rw [diagonal_apply]
    split
    · exact hz _
    exact Legal.zero _
  obtain ⟨T,hT⟩ := diagonal_action hs z hz
  exact derived h hg (diagonal_flow _ _) hv x (hT x)

lemma opposite_derived (h : Integrated i) (hg : Generators i D) (hs : SmoothBounded B i)
    (j : Positive.{u} n) (x : V) :
    (representation h).Derived (opposite r j) (embed i x)
      (embed i (infinitesimal D (tangent r j.val)ᴴ x)) := by
  have hv := (valid_tangent r j.val).conjTranspose
  unfold tangent at hv ⊢
  rw [conjTranspose_stdBasisMatrix] at hv ⊢
  exact derived h hg (shear_flow _ _ _ _ _) hv x
    (hs.infinitesimal _ (shear_derived _ _ _ _ _) _)

local instance (priority := 4000) complex_module (F : Submodule Coefficient.{u} V) :
    Module ℂ F := Module.compHom F (algebraMap ℂ Coefficient.{u})

local instance (priority := 4000) complex_tower (F : Submodule Coefficient.{u} V) :
    IsScalarTower ℂ Coefficient.{u} F := IsScalarTower.of_compHom _ _ _

variable {F : Submodule Coefficient.{u} V}

def inclusion (i : V →ₗ[Coefficient.{u}] BoundedPair r n) (F : Submodule Coefficient.{u} V) :
    F →ₗ[ℂ] completion i := ((embed i).comp F.subtype).restrictScalars ℂ

def operators (i : V →ₗ[Coefficient.{u}] BoundedPair r n) (D : Dir.{u} n → End Coefficient.{u} V)
    (F : Submodule Coefficient.{u} V) : Positive.{u} n → F → completion i :=
  fun d x => embed i (upperOps D d x.val)

lemma inf_diagonal (h : FirstOrder D F) (X : CMats.{u} n)
    (i : V →ₗ[Coefficient.{u}] BoundedPair r n) :
    ∃ T : End ℂ F, ∃ S : Positive.{u} n → End ℂ F, ∀ x : F,
      embed i (infinitesimal D X x.val) =
        inclusion i F (T x) + ∑ j, operators i D F j (S j x) := by
  obtain ⟨T,S,ht⟩ := h X
  refine ⟨T.restrictScalars ℂ,fun j => (S j).restrictScalars ℂ,fun x => ?_⟩
  rw [ht,map_add,map_sum]
  rfl

lemma core [Nonempty (Ix.{u} n)] (h : Integrated i) (hg : Generators i D)
    (hs : SmoothBounded B i) (hf : FiniteDimensional Coefficient.{u} F)
    (hk : Preserved B.compact F) (ho : FirstOrder D F) :
    (cone r n).Core (representation h) (inclusion i F) (operators i D F) := by
  constructor
  · intro j x
    exact h.derivative _ _ _ (hg j.val x.val)
  · intro j x
    have hy : infinitesimal D (skewPart r j.val) x.val ∈ F :=
      (hg.skew_respects hs hf hk j.val).1 x.val x.property
    refine ⟨⟨_,hy⟩,?_⟩
    have he : operators i D F j x - inclusion i F ⟨_,hy⟩ =
        embed i (infinitesimal D (tangent r j.val)ᴴ x.val) := by
      change embed i (D j.val x.val) - embed i (infinitesimal D (skewPart r j.val) x.val) = _
      rw [skewPart,map_sub,hg.axis_exact hs.injective,LinearMap.sub_apply,map_sub,sub_sub_cancel]
    rw [he]
    exact opposite_derived h hg hs j x.val
  obtain ⟨T,S,he⟩ := inf_diagonal ho (diagonal (fun a => (depth a:ℂ))) i
  refine ⟨T,S,fun x => ?_⟩
  rw [← he]
  exact radial_derived h hg hs x.val

lemma direction_acts (h : Integrated i) (hg : Generators i D)
    (hs : SmoothBounded B i) (ho : FirstOrder D F) (d : Dir.{u} n) :
    Tests.Cone.Acts (representation h) (inclusion i F) (operators i D F) (direction r d) := by
  obtain ⟨T,S,he⟩ := inf_diagonal ho (tangent r d) i
  intro x
  refine ⟨_,⟨T x,fun j => S j x,he x⟩,?_⟩
  rw [hg.axis_exact hs.injective]
  exact h.derivative _ _ _ (hg d x.val)

lemma sign_fixes (h : Integrated i) (hs : SmoothBounded B i) (hk : Preserved B.compact F)
    (ε : Signs.{u} n) :
    Tests.Cone.Fixes (representation h) (inclusion i F) (sign r ε) := by
  intro x
  rw [sign_inv]
  let k : rotations.{u} r n := ⟨_,sign_mem r ε⟩
  exact ⟨⟨_,hk k x.val x.property⟩,Subtype.ext (hs.compact k x.val).symm⟩


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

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
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

open Analytic BUFM.Jacquet BUFM.PositiveBG.CuspidalTensor
abbrev DiagIndex.{a} (n : ℕ) := Ix.{a} n × Bool

attribute [local instance 4000] complex_module complex_tower

def diagAxis (r : Bool) (d : DiagIndex.{u} n) := direction r (d.1,d.1,d.2)
def directions (r : Bool) (n : ℕ) (d : Dir.{u} n) := (direction r d).R

lemma diagAxis_path (r : Bool) (d : DiagIndex.{u} n) :
    (diagAxis r d).path = dilation (slot d.1 (phase r d.2)) (legal_slot _ (legal_phase _ _)) := by
  change axis r (d.1,d.1,d.2) = _
  simp [axis]

lemma diagAxis_val (r : Bool) (d : DiagIndex.{u} n) (t : ℝ) :
    ((diagAxis r d).path t).val.val =
      diagonal (fun j => Complex.exp (t * slot d.1 (phase r d.2) j)) := by
  rw [diagAxis_path,dilation_val]

variable [MeasurableSpace (group.{u} r n)] [BorelSpace (group.{u} r n)]
    (μ : Measure (group.{u} r n)) [μ.IsMulRightInvariant]

def norms (μ : Measure (group.{u} r n)) := scale μ (directions r n)

lemma adapted : (cone r n).Adapted (norms μ) := fun j => controlled_D μ _ j.val

lemma sign_controlled (ε : Signs.{u} n) : Controlled (norms μ) (right (chart r n) (sign r ε)) := by
  apply controlled_right
  intro d
  obtain ⟨c,hc,he⟩ := sign_axis ε r d
  refine ⟨(c:ℂ),by rw [Complex.norm_real,hc],fun p => ?_⟩
  apply Subtype.ext
  funext x
  have h₂ : ∀ t y, (directions r n d).act t y * sign r ε =
      (directions r n d).act (c*t) (y * sign r ε) := by
    intro t y
    change y * axis r d t * sign r ε = y * sign r ε * axis r d (c*t)
    rw [mul_assoc,he,mul_assoc]
  have h := (directions r n d).covariance p (q:=right _ (sign r ε) p)
    (U:=fun y => y * sign r ε) (a:=c) (fun _ => rfl) h₂ x
  change _ = (c:ℂ) • (right (chart r n) (sign r ε) ((directions r n d).D p)).val x
  rw [Complex.coe_smul,Tests.right_apply]
  exact h

variable {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}
    {D : Dir.{u} n → Module.End Coefficient.{u} V}
    [Module ℝ V] [IsScalarTower ℝ Coefficient.{u} V] [SMulCommClass Coefficient.{u} ℝ V]
    {F : Submodule Coefficient.{u} V}

lemma diagonals (h : Integrated i) (hg : Generators i D) (hs : SmoothBounded B i)
    (hk : Preserved B.compact F) (ho : FirstOrder D F) :
    (cone r n).Diagonals (representation h) (inclusion i F) (operators i D F)
      (norms μ) (diagAxis r) (sign r) where
  adj d := direction_acts h hg hs ho _
  signs := sign_fixes h hs hk
  radial d t b := diag_comm (A_val r n t) (diagAxis_val r d b)
  signRadial j t := diag_comm (sign_val _ _) (A_val _ _ _)
  comm i j t b := diag_comm (diagAxis_val _ _ _) (diagAxis_val _ _ _)
  mixed i j t := diag_comm (diagAxis_val _ _ _) (sign_val _ _)
  signComm i j := diag_comm (sign_val _ _) (sign_val _ _)
  deriv d := controlled_D μ (directions r n) (d.1,d.1,d.2)
  compact := sign_controlled μ

theorem distribution_of_core [Nonempty (Ix.{u} n)] [μ.IsHaarMeasure] (h : Integrated i)
    (hg : Generators i D) (hs : SmoothBounded B i) (x : V) (hx : x ≠ 0) :
    ∃ L, (cone r n).Jacquet (representation h) (norms μ) (diagAxis r) (sign r) L := by
  letI := FiniteDimensional.proper ℝ (Ambient.{u} n)
  letI := (view_closed.{u} r n).locallyCompactSpace
  obtain ⟨F,hf,hk,hxF,ho,_⟩ := hg.finite_core hs x hx
  letI : FiniteDimensional ℂ F := FiniteDimensional.trans ℂ Coefficient.{u} F
  have hn : inclusion i F ⟨x,hxF⟩ ≠ 0 := by
    intro hz
    have he : i x = 0 := congrArg (fun y : completion i => y.val) hz
    exact hx (hs.injective (he.trans (map_zero i).symm))
  obtain ⟨c,hc⟩ := has_peak.{u} r n
  exact (core h hg hs hf hk ho).from_peak (adapted μ) (diagonals μ h hg hs hk ho) hn hc


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end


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
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

open Analytic BUFM.Jacquet BUFM.PositiveBG.CuspidalTensor

theorem rotations_closed (r : Bool) (n : ℕ) :
    IsClosed (rotations.{u} r n : Set (group.{u} r n)) := by
  have he : (rotations.{u} r n : Set (group.{u} r n)) =
      ⋂ i, ⋂ j, {g : group.{u} r n | (g⁻¹).val.val j i = conj (g.val.val i j)} := by
    ext g
    simp only [mem_iInter,mem_setOf_eq]
    exact compact_iff g.val
  rw [he]
  have hc : Continuous (fun g : group.{u} r n => g.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq ((hc.comp continuous_inv).matrix_elem j i)
      (Complex.continuous_conj.comp (hc.matrix_elem i j))

theorem rotations_compact (r : Bool) (n : ℕ) : CompactSpace (rotations.{u} r n) := by
  letI := FiniteDimensional.proper ℝ (Ambient.{u} n)
  let R := Tests.Cone.radius entry (view (1:group.{u} r n))
  apply isCompact_iff_compactSpace.mp
  apply ((view_closed r n).isCompact_preimage
    (isCompact_closedBall (0:Ambient.{u} n) (Real.sqrt R))).of_isClosed_subset (rotations_closed _ _)
  intro g hg
  have he : Tests.Cone.radius entry (view g) = R := by
    have h := radius_rotation (⟨g,hg⟩ : rotations.{u} r n) 1
    rw [one_mul] at h
    exact Complex.ofReal_injective h
  rw [mem_preimage,Metric.mem_closedBall,dist_zero_right]
  exact Real.le_sqrt_of_sq_le ((radius_ge _).trans he.le)

variable {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}

lemma irreducible (h : Integrated i) (hs : SmoothBounded B i) :
    Analytic.Irreducible (E:=completion i) h.action := by
  letI := rotations_compact.{u} r n
  let a := (rotations.{u} r n).subtype
  have he : Analytic.Core (E:=completion i) (h.action.comp a) B.compact (embed i) :=
    { strong := fun x => (h.motion.strong x).comp continuous_subtype_val
      isometry := fun g x => h.motion.isometry (a g) x
      injective := fun _ _ e => hs.injective (congrArg (fun y : completion i => y.val) e)
      dense := dense_embed i
      equivariant := fun k x => Subtype.ext (hs.compact k x)
      finite := finite_translate B.finite
      types := B.types }
  letI := borel (rotations.{u} r n)
  letI : BorelSpace (rotations.{u} r n) := ⟨rfl⟩
  let I := {p : ℝ → group.{u} r n // DerivedPath p}
  exact from_derivatives (E:=completion i) (π:=h.action) a he
    (fun j : I => j.val) (fun j => B.infinitesimal j.val j.prop)
    (fun j x => h.derivative _ _ _ (hs.infinitesimal _ _ _))
    (fun M hm hd => B.simple M hm (fun p hp => hd ⟨p,hp⟩))

lemma separates (h : Integrated i) (hs : SmoothBounded B i)
    {L : TestSpace.{u} r n →ₗ[ℂ] completion i} (hne : L ≠ 0)
    (hc : ∀ g p, L (left (chart r n) g p) = h.action g⁻¹ (L p))
    (f : completion i →L[ℂ] ℂ) (hf : ∀ p, f (L p) = 0) :
    ∀ x g, f (h.action g (embed i x)) = 0 := by
  let M : Submodule Coefficient.{u} (completion i) :=
    { carrier := {z | ∀ g, f (h.action g z) = 0}
      zero_mem' := fun _ => by rw [map_zero,map_zero]
      add_mem' := fun hz hw g => by rw [map_add,map_add,hz g,hw g,add_zero]
      smul_mem' := fun c z hz g => by
        rw [map_smul]
        change f (c.down • h.action g z) = 0
        rw [map_smul,hz g,smul_zero] }
  have hM : ∀ a, ∀ z ∈ M, h.action a z ∈ M := by
    intro a z hz g
    change f (h.action g (h.action a z)) = 0
    rw [← Module.End.mul_apply,← map_mul]
    exact hz (g*a)
  have hZ : IsClosed (M : Set (completion i)) := by
    have he : (M : Set (completion i)) = ⋂ g, {z | f (h.action g z) = 0} := by
      ext z
      rw [mem_iInter]
      rfl
    rw [he]
    exact isClosed_iInter fun g =>
      isClosed_eq (f.continuous.comp (h.motion.linear g).continuous) continuous_const
  rcases irreducible h hs M hM hZ with hb | ht
  · exfalso
    apply hne
    apply LinearMap.ext
    intro p
    have hLp : L p ∈ M := by
      intro g
      have h' := hf (left _ g⁻¹ p)
      rwa [hc,inv_inv] at h'
    rwa [hb,Submodule.mem_bot] at hLp
  exact fun x => show embed i x ∈ M from by rw [ht];exact Submodule.mem_top


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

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
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

open Analytic BUFM.Jacquet BUFM.PositiveBG.CuspidalTensor

section

variable [MeasurableSpace (group.{u} r n)] [BorelSpace (group.{u} r n)]
    (μ : Measure (group.{u} r n)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

structure EigenPair (F : TestSpace.{u} r n →ₗ[ℂ] ℂ × ℂ) : Prop where
  order : FiniteOrder (norms μ) F
  upper : ∀ g, RealOrComplex.upper g → ∀ p,
    F (left (chart r n) g⁻¹ p) = RealOrComplex.character g • F p
  lower : ∀ j t p, F (right (chart r n) ((cone r n).minus j |>.path t) p) = F p
  diag : ∀ j t, Tests.Cone.Line F ((diagAxis r j).path t)
  sign : ∀ k, Tests.Cone.Line F (MatrixTests.sign r k)

def ScalarUniqueness (μ : Measure (group.{u} r n)) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] : Prop :=
  ∀ F : TestSpace.{u} r n →ₗ[ℂ] ℂ × ℂ, EigenPair μ F → (∃ p, (F p).2 ≠ 0) →
    ∃ c : ℂ, ∀ p, (F p).1 = c * (F p).2

variable {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
    {B : ModuleTest r n V} {i : V →ₗ[Coefficient.{u}] BoundedPair r n}
    {L : TestSpace.{u} r n →ₗ[ℂ] completion i} {h : Integrated i}

lemma eigenpair
    (hL : (cone r n).Jacquet (representation h) (norms μ) (diagAxis r) (sign r) L)
    (hu : pairTranslation {g | upper g} RealOrComplex.character i) :
    EigenPair μ ((valueAt i 1).toLinearMap.comp L) := by
  let f := valueAt i 1
  constructor
  · obtain ⟨k,C,hC,hk⟩ := hL.order
    refine ⟨k,C,hC,fun p => ?_⟩
    exact ((L p).val.norm_coe_le_norm 1).trans (hk p)
  · intro g hg p
    change f (L _) = RealOrComplex.character g • f (L p)
    rw [hL.covariance,inv_inv]
    exact Prod.ext (first_equivariant h hu (ContinuousLinearMap.fst ℂ ℂ ℂ) g hg (L p))
      (first_equivariant h hu (ContinuousLinearMap.snd ℂ ℂ ℂ) g hg (L p))
  · intro j t p
    exact congrArg f (hL.lower j t p)
  · intro j t
    obtain ⟨a,ha⟩ := hL.diag j t
    exact ⟨a,fun p => (congrArg f (ha p)).trans (map_smul f a _)⟩
  intro j
  obtain ⟨a,ha⟩ := hL.sign j
  exact ⟨a,fun p => (congrArg f (ha p)).trans (map_smul f a _)⟩

theorem models_of_jacquet (H : ScalarUniqueness μ)
    (hs : SmoothBounded B i) (hu : pairTranslation {g | upper g} RealOrComplex.character i)
    (hn : ∃ x g, (i x g).2 ≠ 0)
    (hL : (cone r n).Jacquet (representation h) (norms μ) (diagAxis r) (sign r) L) :
    ∃ c : ℂ, ∀ x g, (i x g).1 = c * (i x g).2 := by
  let e := valueAt i 1
  let f := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp e
  let g := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp e
  have hd := separates h hs hL.nonzero hL.covariance
  have h₂ : ∃ p, g (L p) ≠ 0 := by
    by_contra! he
    obtain ⟨x,b,hb⟩ := hn
    have t := hd g he x b
    change (i x (1*b)).2 = 0 at t
    rw [one_mul] at t
    exact hb t
  obtain ⟨c,hc⟩ := H _ (eigenpair μ hL hu) h₂
  refine ⟨c,fun x b => ?_⟩
  let s : completion i →L[ℂ] ℂ :=
    { toFun := fun z => f z - c * g z
      map_add' := fun z w => by rw [map_add,map_add,mul_add];ring
      map_smul' := fun a z => by rw [map_smul,map_smul];simp only [RingHom.id_apply,smul_eq_mul];ring
      cont := f.continuous.sub (continuous_const.mul g.continuous) }
  have ht := hd s (fun p => sub_eq_zero.mpr (hc p)) x b
  change (i x (1*b)).1 - c * (i x (1*b)).2 = 0 at ht
  rwa [one_mul,sub_eq_zero] at ht

end

def ScalarTheorem.{a} : Prop := ∀ r {m : ℕ}, 1 < m →
  ∀ [MeasurableSpace (group.{a} r m)] [BorelSpace (group.{a} r m)]
    (μ : Measure (group.{a} r m)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant],
      ScalarUniqueness μ

theorem models_of_scalar (H : ScalarTheorem.{u}) : StandardModels.{u} := by
  intro r m hm V _ _ B i hs hu hn
  letI : Nonempty (Ix.{u} m) := ⟨ULift.up ⟨0,Nat.zero_lt_of_lt hm⟩⟩
  letI := FiniteDimensional.proper ℝ (Ambient.{u} m)
  letI := (view_closed.{u} r m).locallyCompactSpace
  letI := (view_closed.{u} r m).sigmaCompactSpace
  letI := borel (group.{u} r m)
  letI : BorelSpace (group.{u} r m) := ⟨rfl⟩
  let μ := Measure.haar (G:=group.{u} r m)
  letI : μ.IsMulRightInvariant := right_haar μ unimodular
  letI : Module ℝ V := Module.compHom V (algebraMap ℝ Coefficient.{u})
  letI : IsScalarTower ℝ Coefficient.{u} V := IsScalarTower.of_compHom _ _ _
  obtain ⟨Z⟩ := analytic_lifting r hm B i hs
  obtain ⟨D,hg⟩ := generators hs
  obtain ⟨x,b,hb⟩ := hn
  have hx : x ≠ 0 := by
    intro e
    rw [e,map_zero] at hb
    exact hb rfl
  obtain ⟨L,hL⟩ := distribution_of_core μ Z.integrates hg hs x hx
  exact models_of_jacquet μ (H r hm μ) hs hu ⟨x,b,hb⟩ hL


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end


end


-- RedIGFields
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
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

open Pivot
abbrev mat (g : group.{u} r n) := g.val.val
abbrev backMat (g : group.{u} r n) := (g⁻¹).val.val

lemma smooth_mat (r : Bool) (n : ℕ) :
    SmoothMatrix (chart.{u} r n) mat := fun a b => ⟨_,(entry (false,a,b)).contDiff,fun _ => rfl⟩

lemma smooth_back (r : Bool) (n : ℕ) :
    SmoothMatrix (chart.{u} r n) backMat := fun a b => ⟨_,(entry (true,a,b)).contDiff,fun _ => rfl⟩

def jetL (g : group.{u} r n) : Vel.{u} n →L[ℝ] Ambient.{u} n :=
  ((velProd n).flip (read g)).prod
    ((velProd n (read g⁻¹)).comp (-ContinuousLinearMap.id ℝ _))

def jetR (g : group.{u} r n) : Vel.{u} n →L[ℝ] Ambient.{u} n :=
  (velProd n (read g)).prod
    (((velProd n).flip (read g⁻¹)).comp (-ContinuousLinearMap.id ℝ _))

def l (r : Bool) (n : ℕ) (d : Dir.{u} n) := (direction r d).L
def q (r : Bool) (n : ℕ) (d : Dir.{u} n) := (direction r d).R

lemma jetL_exact (g : group.{u} r n) (d : Dir.{u} n) :
    (l r n d).field (view g) = jetL g (tangent r d) := field_left (axis_flow r d) g

lemma jetR_exact (g : group.{u} r n) (d : Dir.{u} n) :
    (q r n d).field (view g) = jetR g (tangent r d) := field_right (axis_flow r d) g

lemma jet_rel (g : group.{u} r n) (A B : CMats.{u} n) :
    jetL g A - jetR g B = jetR g (backMat g * (A * mat g - mat g * B)) := by
  have h₁ : mat g * backMat g = 1 := g.val.val_inv
  have h₂ : backMat g * mat g = 1 := g.val.inv_val
  apply Prod.ext
  · change A * mat g - mat g * B = mat g * (backMat g * (A * mat g - mat g * B))
    rw [← mul_assoc,h₁,one_mul]
  change backMat g * -A - -B * backMat g =
    -(backMat g * (A * mat g - mat g * B)) * backMat g
  rw [mul_sub,← mul_assoc (backMat g) (mat g) B,h₂,one_mul,
    ← mul_assoc (backMat g) A (mat g),neg_mul (backMat g * A * mat g - B),sub_mul,mul_assoc _ (mat g) (backMat g),
    h₁,mul_one,mul_neg,neg_mul]
  abel

variable {M N : group.{u} r n → CMats.{u} n}

def component (M : group.{u} r n → CMats.{u} n) (d : Dir.{u} n) (g : group.{u} r n) : ℂ :=
  (coord d (M g):ℂ)

lemma component_smooth (h : SmoothMatrix (chart r n) M) (d : Dir.{u} n) :
    Smooth (chart r n) (component M d) := by
  rcases d with ⟨a,b,_|_⟩
  · exact (h a b).re
  exact (h a b).im

lemma component_null {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : TestSpace.{u} r n →ₗ[ℂ] Z} {U : Set (group.{u} r n)}
    (h : ∀ a b, Tests.Null T U (fun g => M g a b)) (d : Dir.{u} n) :
    Tests.Null T U (component M d) := by
  rcases d with ⟨a,b,_|_⟩
  · exact (h a b).re
  exact (h a b).im

def expand (h : SmoothMatrix (chart r n) M) (D : Dir.{u} n → Tests.Motion (chart r n))
    (p : TestSpace.{u} r n) : TestSpace.{u} r n :=
  ∑ d, multiply (component_smooth h d) ((D d).D p)

lemma expand_eval (h : SmoothMatrix (chart r n) M) (g : group.{u} r n) (hv : Valid r (M g))
    {D : Dir.{u} n → Tests.Motion (chart r n)} {J : Vel.{u} n →L[ℝ] Ambient.{u} n}
    (hd : ∀ d, (D d).field (view g) = J (tangent r d))
    {p : TestSpace.{u} r n} {F : Ambient.{u} n → ℂ} (hF : ContDiff ℝ ∞ F)
    (hf : ∀ x, F (view x) = p.val x) :
    (expand h D p).val g = fderiv ℝ F (view g) (J (M g)) := by
  have he : (∑ d, coord d (M g) • (show Vel.{u} n from tangent r d)) = M g := reconstruct hv
  conv_rhs => rw [← he,map_sum,map_sum]
  simp only [expand,Submodule.coe_sum,Finset.sum_apply,multiply_apply,component,Tests.Motion.D_val]
  apply Finset.sum_congr rfl
  intro d _
  rw [(D d).formula hF hf]
  have he' : (chart r n).view g = view g := rfl
  rw [he',hd,map_smul,map_smul,Complex.real_smul]

lemma expand_identity (h : SmoothMatrix (chart r n) M) (k : SmoothMatrix (chart r n) N)
    (hm : ∀ g, Valid r (M g)) (hn : ∀ g, Valid r (N g))
    (t : SmoothMatrix (chart r n) (fun g => backMat g * (M g * mat g - mat g * N g)))
    (p : TestSpace.{u} r n) :
    expand h (l r n) p - expand k (q r n) p = expand t (q r n) p := by
  obtain ⟨F,hF,hf⟩ := Tests.smooth p
  apply Subtype.ext
  funext g
  have hv := (show Valid r (backMat g) from legal_entry g⁻¹).mul
    (((hm g).mul (legal_entry g)).sub ((show Valid r (mat g) from legal_entry g).mul (hn g)))
  change (expand h (l r n) p).val g - (expand k (q r n) p).val g = _
  rw [expand_eval h g (hm g) (jetL_exact g) hF hf,
    expand_eval k g (hn g) (jetR_exact g) hF hf,expand_eval t g hv (jetR_exact g) hF hf,
    ← map_sub,jet_rel]

lemma expand_erase {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : TestSpace.{u} r n →ₗ[ℂ] Z} {U : Set (group.{u} r n)}
    (h : SmoothMatrix (chart r n) M) (hn : ∀ a b, Tests.Null T U (fun g => M g a b))
    (D : Dir.{u} n → Tests.Motion (chart r n)) (p : TestSpace.{u} r n)
    (hp : tsupport p.val ⊆ U) : T (expand h D p) = 0 := by
  rw [expand,map_sum]
  exact Finset.sum_eq_zero fun d _ => (component_null hn d).kill _ _ (((D d).tsupport_D p).trans hp)


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIGRoots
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
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

open Pivot

def nextTo (a b : Ix.{u} n) := b.down.val = a.down.val+1

instance (a b : Ix.{u} n) : Decidable (nextTo a b) :=
  inferInstanceAs (Decidable (b.down.val = a.down.val+1))

lemma nextTo.lt {a b : Ix.{u} n} (e : nextTo a b) : a < b := by
  change a.down.val < b.down.val
  exact Nat.lt_of_succ_le e.ge

lemma nextTo.unique {a b i j : Ix.{u} n} (hi : nextTo i j) (ha : a < j) (hb : j ≤ b)
    (h : nextTo a b) : a = i ∧ b = j := by
  change a.down.val < j.down.val at ha
  change j.down.val ≤ b.down.val at hb
  unfold nextTo at hi h
  exact ⟨ULift.ext _ _ (Fin.ext (by omega)),ULift.ext _ _ (Fin.ext (by omega))⟩

lemma axis_off (r : Bool) (d : Dir.{u} n) (h : d.1 ≠ d.2.1) (t : ℝ) :
    mat (axis r d t) = transvection d.1 d.2.1 ((t:ℂ)*phase r d.2.2) := by
  rw [axis,dif_neg h]
  rfl

lemma axis_upper (r : Bool) (d : Dir.{u} n) (h : d.1 < d.2.1) (t : ℝ) :
    upper (axis r d t) := by
  have hv : (axis r d t).val.val = _ := axis_off r d h.ne t
  constructor
  · intro a b hab
    rw [hv,transvection,Matrix.add_apply,Matrix.one_apply_ne hab.ne']
    simp only [stdBasisMatrix,of_apply,zero_add]
    split
    · next e => exact False.elim (not_le_of_lt hab (by rw [← e.1,← e.2];exact h.le))
    rfl
  intro i
  rw [hv,transvection,Matrix.add_apply,Matrix.one_apply_eq]
  simp only [stdBasisMatrix,of_apply]
  split
  · next e => exact False.elim (h.ne (e.1.trans e.2.symm))
  rw [add_zero]

def frequency (r : Bool) (d : Dir.{u} n) :=
  if nextTo d.1 d.2.1 then localTrace r (phase r d.2.2) * (2*Real.pi*Complex.I) else 0

lemma axis_adjacent (r : Bool) (d : Dir.{u} n) (h : d.1 < d.2.1) (t : ℝ) :
    adjacent (axis r d t) =
      if nextTo d.1 d.2.1 then (t:ℂ)*phase r d.2.2 else 0 := by
  have hv : (axis r d t).val.val = _ := axis_off r d h.ne t
  have e : ∀ a b : Ix.{u} n, nextTo a b → (axis r d t).val.val a b =
      stdBasisMatrix d.1 d.2.1 ((t:ℂ)*phase r d.2.2) a b := by
    intro a b hab
    rw [hv,transvection,Matrix.add_apply,Matrix.one_apply_ne hab.lt.ne,zero_add]
  rw [adjacent,Finset.sum_eq_single d.1]
  · rw [Finset.sum_eq_single d.2.1]
    · change (if nextTo _ _ then _ else _) = _
      split
      · next he => rw [e _ _ he,StdBasisMatrix.apply_same]
      rfl
    · intro b _ hb
      split
      · next he => rw [e _ _ he];simp [stdBasisMatrix,hb,hb.symm]
      rfl
    simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    split
    · next he => rw [e _ _ he];simp [stdBasisMatrix,ha,ha.symm]
    rfl
  simp

lemma localTrace_mul (r : Bool) (t : ℝ) (z : ℂ) :
    localTrace r ((t:ℂ)*z) = (t:ℂ)*localTrace r z := by
  cases r <;> simp [localTrace,mul_add]

lemma axis_character (r : Bool) (d : Dir.{u} n) (h : d.1 < d.2.1) (t : ℝ) :
    RealOrComplex.character (axis r d (-t)) = Complex.exp ((t:ℂ)*frequency r d) := by
  rw [RealOrComplex.character,axis_adjacent _ _ h,frequency]
  split
  · rw [localTrace_mul,Complex.ofReal_neg]
    congr 1
    ring
  cases r <;> simp [localTrace]

lemma lower_axis (r : Bool) (d : Dir.{u} n) (h : d.2.1 < d.1) (t : ℝ) :
    ∃ j s, axis r d t = ((cone r n).minus j).path s := by
  let j : Positive.{u} n := ⟨(d.2.1,d.1,d.2.2),h⟩
  refine ⟨j,if d.2.2 then -t else t,?_⟩
  apply Subtype.ext
  apply Units.ext
  change mat (axis r d t) = transvection d.1 d.2.1
    (((if d.2.2 then -t else t):ℝ) * conj (phase r d.2.2))
  rw [axis_off _ _ h.ne']
  cases hb : d.2.2 <;> cases r <;> simp [phase]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

structure Roots (T : TestSpace.{u} r n →ₗ[ℂ] Z) : Prop where
  upper : ∀ g, RealOrComplex.upper g → ∀ p,
    T (left (chart r n) g⁻¹ p) = RealOrComplex.character g • T p
  lower : ∀ j t p, T (right (chart r n) (((cone r n).minus j).path t) p) = T p

variable {T : TestSpace.{u} r n →ₗ[ℂ] Z}
    [MeasurableSpace (group.{u} r n)] [BorelSpace (group.{u} r n)]
    {μ : Measure (group.{u} r n)} [μ.IsHaarMeasure]

lemma Roots.left (h : Roots T) (ht : FiniteOrder (norms μ) T) (d : Dir.{u} n)
    (hd : d.1 < d.2.1) : Eigen T (l r n d) (frequency r d) := by
  apply (l r n d).differentiate ht (a:=fun t => Complex.exp ((t:ℂ)*frequency r d))
  · simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp).mul_const (frequency r d)).cexp
  intro t p
  have he := h.upper _ (axis_upper r d hd (-t)) p
  rw [(axis_flow r d).inv,neg_neg,axis_character r d hd] at he
  exact he

lemma Roots.right (h : Roots T) (ht : FiniteOrder (norms μ) T) (d : Dir.{u} n)
    (hd : d.2.1 < d.1) : Eigen T (q r n d) 0 := by
  apply (q r n d).differentiate ht (a:=fun _ => 1) (hasDerivAt_const _ _)
  intro t p
  change T (Tests.right (chart r n) (axis r d t) p) = _
  obtain ⟨j,s,e⟩ := lower_axis r d hd t
  rw [e,h.lower,one_smul]


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIGEquations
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
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

open Pivot
variable {a b i j k m : Ix.{u} n} {z : ℂ}
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : TestSpace.{u} r n →ₗ[ℂ] Z} {U : Set (group.{u} r n)}

abbrev auxX (r : Bool) (m j : Ix.{u} n) (z : ℂ) (g : group.{u} r n) := Pivot.X m j z (mat g)
abbrev auxY (r : Bool) (m j : Ix.{u} n) (z : ℂ) (g : group.{u} r n) := Pivot.Y m j z (mat g)
abbrev v (r : Bool) (m a : Ix.{u} n) (g : group.{u} r n) := vec m m (mat g) a

lemma fixed_mat (g : group.{u} r n) (e : r = true) :
    Pivot.Fixed (starRingEnd ℂ) (mat g) := fun a b => legal_entry g a b e

lemma valid_x (m j : Ix.{u} n) (hz : Legal r z) (g : group.{u} r n) :
    Valid r (auxX r m j z g) :=
  fun a b e => (fixed_mat g e).left m j (hz e) a b

lemma valid_y (m j : Ix.{u} n) (hz : Legal r z) (g : group.{u} r n) :
    Valid r (auxY r m j z g) :=
  fun a b e => (fixed_mat g e).right m j (hz e) a b

lemma mat_l (d : Dir.{u} n) (hd : d.1 ≠ d.2.1) (t : ℝ) (g : group.{u} r n) :
    mat ((l r n d).act t g) = transvection d.1 d.2.1 ((t:ℂ) * phase r d.2.2) * mat g := by
  change mat (axis r d t) * mat g = _
  rw [axis_off r d hd]

lemma mat_q (d : Dir.{u} n) (hd : d.1 ≠ d.2.1) (t : ℝ) (g : group.{u} r n) :
    mat ((q r n d).act t g) = mat g * transvection d.1 d.2.1 ((t:ℂ) * phase r d.2.2) := by
  change mat g * mat (axis r d t) = _
  rw [axis_off r d hd]

structure LocalRoots (T : TestSpace.{u} r n →ₗ[ℂ] Z) (m j : Ix.{u} n) : Prop where
  row : ∀ d, d.1 < j → j ≤ d.2.1 → Eigen T (l r n d) (frequency r d)
  col : ∀ d, m ≤ d.1 → d.2.1 < m → Eigen T (q r n d) 0

lemma LocalRoots.retain (h : LocalRoots T m j) (hj : j ≤ m) (hk : j ≤ k)
    (f : ℂ → ℂ) (hf : Smooth (chart r n) (fun g => f (v r m k g))) :
    LocalRoots (T.comp (multiply hf)) m j := by
  constructor
  · intro d ha hb
    apply (h.row d ha hb).comp hf
    intro t g
    unfold v
    rw [mat_l d (ha.trans_le hb).ne,vec_left_ne (ha.le.trans hj) (ha.trans_le hk).ne']
  intro d ha hb
  apply (h.col d ha hb).comp hf
  intro t g
  unfold v
  rw [mat_q d (hb.trans_le ha).ne',vec_right hb.le hb.ne']

lemma component_vanish {M : group.{u} r n → CMats.{u} n} (d : Dir.{u} n)
    (h : ∀ g, M g d.1 d.2.1 = 0) : component M d = 0 := by
  funext g
  simp [component,coord_apply,h]

lemma component_raw {M : group.{u} r n → CMats.{u} n} (hm : SmoothMatrix (chart r n) M)
    (d : Dir.{u} n) (D : Tests.Motion (chart r n))
    (h : Tests.Null T U (D.raw (fun g => M g d.1 d.2.1))) :
    Tests.Null T U (D.raw (component M d)) := by
  rcases d with ⟨a,b,_|_⟩
  · change Tests.Null T U (D.raw (fun g => ((M g a b).re:ℂ)))
    rw [D.raw_re (hm a b)]
    exact h.re
  change Tests.Null T U (D.raw (fun g => ((M g a b).im:ℂ)))
  rw [D.raw_im (hm a b)]
  exact h.im

lemma component_divx (h : Transverse T U mat m j) (z : ℂ) (d : Dir.{u} n) :
    Tests.Null T U ((l r n d).raw (component (auxX r m j z) d)) := by
  by_cases e : d.1 < j ∧ j ≤ d.2.1
  · exact component_raw (h.smooth.left m j z) _ _
      (h.divergence_left e.1 e.2 z _ _ (mat_l d (e.1.trans_le e.2).ne))
  rw [component_vanish d (fun g => X_zero h.le e z (mat g))]
  exact (show (l r n d).raw 0 = fun _ => 0 from (l r n d).raw_zero).symm ▸ Tests.Null.zero _ _

lemma component_divy (h : Transverse T U mat m j) (z : ℂ) (d : Dir.{u} n) :
    Tests.Null T U ((q r n d).raw (component (auxY r m j z) d)) := by
  by_cases e : m ≤ d.1 ∧ d.2.1 < m
  · exact component_raw (h.smooth.right m j z) _ _
      (h.divergence_right e.1 e.2 z _ _ (mat_q d (e.2.trans_le e.1).ne'))
  rw [component_vanish d (fun g => Y_zero e j z (mat g))]
  exact (show (q r n d).raw 0 = fun _ => 0 from (q r n d).raw_zero).symm ▸ Tests.Null.zero _ _


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIGCharacter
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
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

open Pivot
variable {a b i j k m : Ix.{u} n} {z : ℂ}
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : TestSpace.{u} r n →ₗ[ℂ] Z} {U : Set (group.{u} r n)}

def kappa : ℂ := 2*Real.pi*Complex.I

lemma kappa_ne : kappa ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

lemma localTrace_add (r : Bool) (a b : ℂ) :
    localTrace r (a+b) = localTrace r a + localTrace r b := by
  cases r <;> simp [localTrace] <;> ring

lemma localTrace_phase {x : ℂ} (hx : Legal r x) :
    localTrace r (phase r true) * kappa * x.im +
    localTrace r (phase r false) * kappa * x.re = localTrace r x * kappa := by
  have hh := congrArg (localTrace r) (separate hx)
  rw [localTrace_add,localTrace_mul,localTrace_mul] at hh
  rw [← hh]
  ring

def target (r : Bool) (m i : Ix.{u} n) (g : group.{u} r n) := v r m i g * Pivot.delta m (mat g)

lemma smooth_target (r : Bool) (m i : Ix.{u} n) :
    Smooth (chart r n) (target r m i) :=
  ((smooth_mat r n).value m m i).mul ((smooth_mat r n).mask m).det

lemma frequency_zero (hi : nextTo i j) (hj : j ≤ m) (hn : ¬(a = i ∧ b = j)) (z : ℂ)
    (t : Bool) (g : group.{u} r n) :
    frequency r (a,b,t) • component (auxX r m j z) (a,b,t) g = 0 := by
  by_cases h : nextTo a b
  · have he : ¬ (a < j ∧ j ≤ b) := fun e => hn (hi.unique e.1 e.2 h)
    have hh := component_vanish (M:=auxX r m j z) (a,b,t)
      (fun g => X_zero hj he z (mat g))
    rw [hh,Pi.zero_apply,smul_zero]
  simp only [frequency,if_neg h,zero_smul]

lemma frequency_sum (hi : nextTo i j) (hj : j ≤ m) (hz : Legal r z) (g : group.{u} r n) :
    ∑ d, frequency r d • component (auxX r m j z) d g =
      localTrace r (z * target r m i g) * kappa := by
  rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single j]
    · rw [Fintype.sum_bool]
      have hh := localTrace_phase (valid_x m j hz g i j)
      have he : auxX r m j z g i j = z * target r m i g :=
        (X_focus hi.lt hj z (mat g)).trans (mul_assoc _ _ _)
      rw [← he]
      simpa only [frequency,if_pos hi,smul_eq_mul,component,coord_apply,if_true,
        Bool.false_eq_true,if_false,kappa] using hh
    · intro b _ hb
      exact Finset.sum_eq_zero fun t _ => frequency_zero hi hj (fun e => hb e.2) z t g
    simp
  · rintro ⟨a⟩ _ ha
    apply Finset.sum_eq_zero
    rintro ⟨b,t⟩ _
    exact frequency_zero hi hj (fun e => ha e.1) z t g
  simp

lemma expand_equal (h : Transverse T U mat m j) (hz : Legal r z)
    (p : TestSpace.{u} r n) (hp : tsupport p.val ⊆ U) :
    T (expand (h.smooth.left m j z) (l r n) p) =
      T (expand (h.smooth.right m j z) (q r n) p) := by
  have hn := h.translated (smooth_back r n) z
  have hv : SmoothMatrix (chart r n)
      (fun g => backMat g * (auxX r m j z g * mat g - mat g * auxY r m j z g)) :=
    fun a b => (hn a b).smooth
  apply sub_eq_zero.mp
  rw [← map_sub,expand_identity _ _ (valid_x m j hz) (valid_y m j hz) hv]
  exact expand_erase hv hn _ _ hp

lemma erase_trace (h : Transverse T U mat m j) (ht : LocalRoots T m j) (hi : nextTo i j)
    (hz : Legal r z) :
    Erases T U (fun g => localTrace r (z * target r m i g) * kappa) := by
  have hl : ∀ d, Eigen T (l r n d) (frequency r d) ∨ component (auxX r m j z) d = 0 := by
    intro d
    by_cases hh : d.1 < j ∧ j ≤ d.2.1
    · exact Or.inl (ht.row d hh.1 hh.2)
    exact Or.inr (component_vanish _ (fun g => X_zero h.le hh z (mat g)))
  have hr : ∀ d, Eigen T (q r n d) 0 ∨ component (auxY r m j z) d = 0 := by
    intro d
    by_cases hh : m ≤ d.1 ∧ d.2.1 < m
    · exact Or.inl (ht.col d hh.1 hh.2)
    exact Or.inr (component_vanish _ (fun g => Y_zero hh j z (mat g)))
  intro hf p hp
  have he := expand_equal h hz p hp
  unfold expand at he
  rw [weighted_sum _ hl (component_divx h z) _ hp,weighted_sum _ hr (component_divy h z) _ hp] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply congrArg T
    apply Subtype.ext
    funext g
    rw [multiply_apply,multiply_apply]
    exact congrArg (fun c => c * p.val g) (frequency_sum hi h.le hz g).symm
  refine Eq.trans ?_ (map_zero T)
  apply congrArg T
  apply Subtype.ext
  funext g
  simp [multiply_apply]


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIGStratum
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
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

open Pivot
variable {a b i j k m : Ix.{u} n} {z : ℂ}
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : TestSpace.{u} r n →ₗ[ℂ] Z} {U : Set (group.{u} r n)}

lemma trace_smooth (r : Bool) (m i : Ix.{u} n) (z : ℂ) :
    Smooth (chart r n) (fun g => localTrace r (z * target r m i g) * kappa) := by
  have h := (smooth_target r m i).smul z
  cases r
  · exact (h.add h.conjugate).mul (Smooth.const _ _)
  exact h.mul (Smooth.const _ _)

lemma erase_target (h : Transverse T U mat m j) (ht : LocalRoots T m j) (hi : nextTo i j) :
    Erases T U (target r m i) := by
  have he := erase_trace h ht hi (Legal.one r)
  cases r
  · have he' := erase_trace h ht hi (z:=Complex.I) (fun e => Bool.noConfusion e)
    have hc := Erases.add (trace_smooth false m i 1)
      ((trace_smooth false m i Complex.I).smul (-Complex.I)) he
      (he'.smul (trace_smooth false m i Complex.I) _)
    have h₁ : Erases T U ((target false m i) * (fun _ => 2*kappa)) := by
      apply hc.congr ((trace_smooth _ _ _ _).add ((trace_smooth _ _ _ _).smul _))
      intro x _
      simp only [localTrace,Bool.false_eq_true,if_false,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        Pi.mul_apply,one_mul,map_mul,Complex.conj_I]
      ring_nf
      simp only [Complex.I_sq]
      ring
    exact h₁.cancel (smooth_target _ _ _) (Smooth.const _ _) (fun _ _ => mul_ne_zero (by norm_num) kappa_ne)
  have h₁ : Erases T U ((target true m i) * (fun _ => kappa)) := by
    apply he.congr (trace_smooth _ _ _ _)
    intro x _
    simp [localTrace]
  exact h₁.cancel (smooth_target _ _ _) (Smooth.const _ _) (fun _ _ => kappa_ne)

def region (r : Bool) (m i : Ix.{u} n) : Set (group.{u} r n) :=
  {g | Pivot.regular m (mat g) ∧ ∃ b, i ≤ b ∧ v r m b g ≠ 0}

lemma nextTo.le {a : Ix.{u} n} (h : nextTo i j) (ha : i ≤ a) (hne : a ≠ i) : j ≤ a := by
  change j.down.val ≤ a.down.val
  rw [show j.down.val = i.down.val+1 from h]
  exact lt_of_le_of_ne ha hne.symm

lemma vanish_region (h : Transverse T (region r m i) mat m j)
    (ht : LocalRoots T m j) (hi : nextTo i j) : Vanishes T (region r m i) := by
  let s := Finset.univ.filter fun b => i ≤ b
  apply Erases.cover (s:=s) (a:=target r m) (fun b _ => smooth_target _ _ _)
  · intro b hb
    rcases eq_or_ne b i with e|e
    · subst b
      exact erase_target h ht hi
    have he := h.kill b (hi.le (Finset.mem_filter.mp hb).2 e)
    exact (he.mul (h.smooth.mask m).det).kill
  intro x hx
  obtain ⟨b,hb,hb'⟩ := hx.2
  exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,mul_ne_zero hb' (Pivot.delta_ne hx.1)⟩

variable [MeasurableSpace (group.{u} r n)] [BorelSpace (group.{u} r n)]
    {μ : Measure (group.{u} r n)} [μ.IsHaarMeasure]

lemma region_step (h : Roots T) (ht : FiniteOrder (norms μ) T) (hi : nextTo i j)
    (hj : j ≤ m) (hv : Vanishes T (region r m j)) : Vanishes T (region r m i) := by
  let J := {b : Ix.{u} n // j ≤ b}
  let w := fun b : J => v r m b.val
  have hw : ∀ b, Smooth (chart r n) (w b) := fun b => (smooth_mat r n).value _ _ _
  have he : LocalRoots T m j :=
    ⟨fun d ha hb => h.left ht d (ha.trans_le hb),fun d ha hb => h.right ht d (hb.trans_le ha)⟩
  refine restrict_complex hw (P:=fun S => LocalRoots S m j) ?_ ht he hv ?_ ?_
  · intro b f hf S hs
    exact hs.retain hj b.prop f hf
  · exact fun x hx b hb => ⟨hx.1,b.val,b.prop,hb⟩
  intro S hs ha
  exact vanish_region ⟨smooth_mat _ _,hj,fun _ hx => hx.1,fun b hb => ha ⟨b,hb⟩⟩ hs hi


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIGBoundary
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
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

open Pivot
variable {i j m : Ix.{u} n}
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : TestSpace.{u} r n →ₗ[ℂ] Z} {U : Set (group.{u} r n)}

def cell (r : Bool) (n : ℕ) : Set (group.{u} r n) := {g | Pivot.openCell (mat g)}

def depthRegion (r : Bool) (n d : ℕ) : Set (group.{u} r n) :=
  {g | ∀ b : Ix.{u} n, d ≤ b.down.val → v r b b g ≠ 0}

lemma cell_open (r : Bool) (n : ℕ) : IsOpen (cell.{u} r n) := by
  have he : cell.{u} r n = ⋂ b, {g | v r b b g ≠ 0} := by
    ext g
    simp only [cell,Pivot.openCell,mem_iInter,mem_setOf_eq,v]
  rw [he]
  exact isOpen_iInter_of_finite fun b =>
    isOpen_ne_fun ((smooth_mat r n).value b b b).continuous continuous_const

variable [MeasurableSpace (group.{u} r n)] [BorelSpace (group.{u} r n)]
    {μ : Measure (group.{u} r n)} [μ.IsHaarMeasure]

lemma remove_entries (h : Roots T) (ht : FiniteOrder (norms μ) T)
    (hm : Vanishes T (region r m m)) :
    ∀ d, ∀ i ≤ m, m.down.val ≤ i.down.val + d → Vanishes T (region r m i) := by
  intro d
  induction d with
  | zero =>
    intro i hi hle
    have he : i = m := le_antisymm hi (show m.down.val ≤ i.down.val from hle)
    rwa [he]
  | succ d ih =>
    intro i hi hle
    rcases hi.eq_or_lt with e|e
    · rwa [e]
    change i.down.val < m.down.val at e
    let j : Ix.{u} n := ULift.up ⟨i.down.val+1,Nat.lt_of_le_of_lt e m.down.isLt⟩
    have hj : j ≤ m := e
    have h' : m.down.val ≤ j.down.val + d := by
      change m.down.val ≤ i.down.val+1+d
      omega
    exact region_step h ht (show nextTo i j from rfl) hj (ih _ hj h')

lemma remove_pivot (h : Roots T) (ht : FiniteOrder (norms μ) T)
    (d : ℕ) (hd : d < n) (hv : Vanishes T (depthRegion r n d)) :
    Vanishes T (depthRegion r n (d+1)) := by
  let m : Ix.{u} n := ULift.up ⟨d,hd⟩
  have hm : Vanishes T (region r m m) := by
    refine hv.subset ?_
    rintro g ⟨hg,a,ha,he⟩ b hb
    have hbm : m ≤ b := hb
    rcases hbm.eq_or_lt with e|e
    · subst b
      rcases ha.eq_or_lt with e|e
      · subst a;exact he
      exact False.elim (he (vec_large e le_rfl _))
    exact hg b e
  let o : Ix.{u} n := ULift.up ⟨0,Nat.zero_lt_of_lt hd⟩
  have hh := remove_entries h ht hm d o (Nat.zero_le d) (by change d ≤ 0+d;omega)
  refine hh.subset ?_
  intro g hg
  have he : Pivot.regular m (mat g) := fun a ha => hg a ha
  obtain ⟨a,_,ha⟩ := Pivot.some_entry (g:=mat g) (GeneralLinearGroup.det g.val).ne_zero he
  exact ⟨he,a,Nat.zero_le _,ha⟩

theorem no_boundary (h : Roots T) (ht : FiniteOrder (norms μ) T)
    (hv : Vanishes T (cell r n)) : ∀ p, T p = 0 := by
  have he : ∀ d, d ≤ n → Vanishes T (depthRegion r n d) := by
    intro d
    induction d with
    | zero => exact fun _ => hv.subset fun _ hg b => hg b (Nat.zero_le _)
    | succ d ih => exact fun hd => remove_pivot h ht d hd (ih (Nat.le_of_succ_le hd))
  exact fun p => he n le_rfl p (fun _ _ b hb => False.elim (not_le_of_lt b.down.isLt hb))


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIGReduction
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
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

def alternating (a : ℂ × ℂ) : ℂ × ℂ →ₗ[ℂ] ℂ where
  toFun b := b.1 * a.2 - a.1 * b.2
  map_add' b c := by simp only [Prod.fst_add,Prod.snd_add]; ring
  map_smul' z b := by simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_eq_mul]; ring

lemma alternating_vanish {a b : ℂ × ℂ} (h : alternating a b = 0) :
    alternating b a = 0 := by
  change b.1 * a.2 - a.1 * b.2 = 0 at h
  exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm

def RankOne (F : TestSpace.{u} r n →ₗ[ℂ] ℂ × ℂ) (U : Set (group.{u} r n)) : Prop :=
  ∀ p q, tsupport p.val ⊆ U → tsupport q.val ⊆ U → alternating (F q) (F p) = 0

section
variable [MeasurableSpace (group.{u} r n)] [BorelSpace (group.{u} r n)]
    {μ : Measure (group.{u} r n)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {F : TestSpace.{u} r n →ₗ[ℂ] ℂ × ℂ}

lemma EigenPair.order_alt (h : EigenPair μ F) (a : ℂ × ℂ) :
    FiniteOrder (norms μ) ((alternating a).comp F) := by
  obtain ⟨k,B,hB,hk⟩ := h.order
  refine ⟨k,(‖a.2‖+‖a.1‖)*B,mul_nonneg (by positivity) hB,fun p => ?_⟩
  change ‖(F p).1 * a.2 - a.1 * (F p).2‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,mul_comm _ ‖a.2‖,mul_assoc,add_mul]
  have hp := hk p
  rw [Prod.norm_def,max_le_iff] at hp
  exact add_le_add (mul_le_mul_of_nonneg_left hp.1 (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hp.2 (norm_nonneg _))

lemma EigenPair.roots_alt (h : EigenPair μ F) (a : ℂ × ℂ) :
    Roots ((alternating a).comp F) := by
  constructor
  · intro g hg p
    rw [LinearMap.comp_apply,h.upper g hg,map_smul]
    rfl
  intro j t p
  rw [LinearMap.comp_apply,h.lower]
  rfl

lemma EigenPair.rank (h : EigenPair μ F) (hr : RankOne F (cell r n)) :
    ∀ p q, alternating (F q) (F p) = 0 := by
  have he : ∀ q, tsupport q.val ⊆ cell r n → ∀ p, alternating (F q) (F p) = 0 :=
    fun q hq => no_boundary (h.roots_alt _) (h.order_alt _) (fun p hp => hr p q hp hq)
  intro p q
  exact no_boundary (h.roots_alt _) (h.order_alt _) (fun s hs => alternating_vanish (he s hs q)) p

end

def OpenCellTheorem.{a} : Prop := ∀ r {m : ℕ}, 1 < m →
  ∀ [MeasurableSpace (group.{a} r m)] [BorelSpace (group.{a} r m)]
    (μ : Measure (group.{a} r m)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (F : TestSpace.{a} r m →ₗ[ℂ] ℂ × ℂ), EigenPair μ F → RankOne F (cell r m)

theorem scalar_of_open (H : OpenCellTheorem.{u}) : ScalarTheorem.{u} := by
  intro r m hm _ _ μ _ _ F h hn
  obtain ⟨q,hq⟩ := hn
  refine ⟨(F q).1 / (F q).2,fun p => ?_⟩
  have he : (F p).1 * (F q).2 - (F q).1 * (F p).2 = 0 := h.rank (H r hm μ F h) p q
  rw [div_mul_eq_mul_div,eq_div_iff hq]
  exact sub_eq_zero.mp he

theorem models_of_open (H : OpenCellTheorem.{u}) : StandardModels.{u} :=
  models_of_scalar (scalar_of_open H)


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end




end


-- RedIGDecompose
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
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

open Pivot
variable {g a b x y : group.{u} r n}

lemma mat_inj (e : mat a = mat b) : a = b := Subtype.ext (Units.ext e)
lemma mat_mul (a b : group.{u} r n) : mat (a*b) = mat a * mat b := rfl

def normalized (g : group.{u} r n) (h : g ∈ cell r n) : group.{u} r n :=
  ⟨⟨topFactor (mat g), (topFactor (mat g)).adjugate,
    top_inverse h, inverse_top h⟩,
    fun e => Units.ext (Matrix.ext (fixed_mat g e).top)⟩

def N (g : group.{u} r n) := if h : g ∈ cell r n then normalized g h else 1
def B (g : group.{u} r n) := (N g)⁻¹ * g

lemma N_val (h : g ∈ cell r n) : mat (N g) = topFactor (mat g) := by
  rw [N,dif_pos h]
  rfl

lemma N_inv_val (h : g ∈ cell r n) : mat (N g)⁻¹ = (topFactor (mat g)).adjugate := by
  rw [N,dif_pos h]
  rfl

lemma B_val (h : g ∈ cell r n) : mat (B g) = (topFactor (mat g)).adjugate * mat g := by
  rw [B,mat_mul,N_inv_val h]

lemma B_inv_val (h : g ∈ cell r n) : mat (B g)⁻¹ = Pivot.denominator (mat g) := by
  have e : mat (B g) * Pivot.denominator (mat g) = 1 := by
    rw [B_val h]
    exact denominator_inv h
  exact (Matrix.inv_eq_right_inv (show mat (B g) * mat (B g)⁻¹ = 1 from
    (B g).val.val_inv)).symm.trans (Matrix.inv_eq_right_inv e)

lemma NB (g : group.{u} r n) : N g * B g = g := mul_inv_cancel_left _ _

lemma unip_N (h : g ∈ cell r n) : Unipotent (mat (N g)) := by
  rw [N_val h]
  exact unipotent_top h

lemma lower_B (h : g ∈ cell r n) : Lower (mat (B g)) := by
  rw [B_val h]
  exact lower_bottom h

lemma unip_inv (h : Unipotent (mat g)) : Unipotent (mat g⁻¹) :=
  h.inv g.val.val_inv

lemma lower_inv (h : Lower (mat g)) : Lower (mat g⁻¹) :=
  h.inv g.val.val_inv

lemma in_cell (ha : Unipotent (mat a)) (hb : Lower (mat b)) : a*b ∈ cell r n :=
  openCell_of_factors (A':=mat a⁻¹) (B':=mat b⁻¹) ha hb a.val.val_inv b.val.inv_val

lemma components (ha : Unipotent (mat a)) (hb : Lower (mat b)) :
    N (a*b) = a ∧ B (a*b) = b := by
  have h := in_cell ha hb
  have e : (N (a*b))⁻¹ * a = B (a*b) * b⁻¹ := by
    rw [B,mul_assoc,mul_inv_cancel_right]
  have hu : Unipotent (mat ((N (a*b))⁻¹ * a)) := (unip_inv (unip_N h)).mul ha
  have hl : Lower (mat ((N (a*b))⁻¹ * a)) := by
    rw [e]
    exact (lower_B h).mul (lower_inv hb)
  have he : (N (a*b))⁻¹ * a = 1 := mat_inj (hu.inter hl)
  have hn := (inv_mul_eq_one.mp he)
  refine ⟨hn,?_⟩
  rw [B,hn,inv_mul_cancel_left]

lemma cell_one (r : Bool) (n : ℕ) : (1:group.{u} r n) ∈ cell r n := by
  simpa only [one_mul] using (in_cell (a:=(1:group.{u} r n)) (b:=1) Unipotent.one Lower.one)

lemma NB_one (r : Bool) (n : ℕ) : N (1:group.{u} r n) = 1 ∧ B (1:group.{u} r n) = 1 := by
  simpa only [one_mul] using (components (a:=(1:group.{u} r n)) (b:=1) Unipotent.one Lower.one)

lemma in_cell_mul (ha : Unipotent (mat a)) (hb : Lower (mat b)) (hy : y ∈ cell r n) :
    a*y*b ∈ cell r n := by
  have he : a*y*b = (a*N y)*(B y*b) := by rw [mul_assoc a (N y),← mul_assoc (N y),NB,mul_assoc]
  rw [he]
  exact in_cell (a:=a*N y) (b:=B y*b) (ha.mul (unip_N hy)) ((lower_B hy).mul hb)

lemma cell_stable (hx : x ∈ cell r n) (y : group.{u} r n) :
    N x * y * B x ∈ cell r n ↔ y ∈ cell r n := by
  refine ⟨fun h => ?_,in_cell_mul (unip_N hx) (lower_B hx)⟩
  have he := in_cell_mul (unip_inv (unip_N hx)) (lower_inv (lower_B hx)) h
  rwa [mul_assoc, mul_inv_cancel_right,inv_mul_cancel_left] at he

lemma components_mul (hx : x ∈ cell r n) (hy : y ∈ cell r n) :
    N (N x * y * B x) = N x * N y ∧ B (N x * y * B x) = B y * B x := by
  have he : N x * y * B x = (N x*N y)*(B y*B x) := by
    rw [mul_assoc (N x) (N y),← mul_assoc (N y),NB,mul_assoc]
  rw [he]
  exact components (a:=N x*N y) (b:=B y*B x)
    ((unip_N hx).mul (unip_N hy)) ((lower_B hy).mul (lower_B hx))


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIGOrbit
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
open BUFM.PositiveBG.SmoothTest
open Tests MeasureTheory Asymptotic
namespace MatrixTests
variable {r : Bool} {n : ℕ}

open Pivot
variable {M L : group.{u} r n → CMats.{u} n}

lemma smooth_lift (hm : SmoothMatrix (chart r n) M) (hl : SmoothMatrix (chart r n) L) :
    ∃ f : Ambient.{u} n → Ambient.{u} n, ContDiff ℝ ∞ f ∧
      ∀ g : group.{u} r n, f (view g) = (show Vel.{u} n from M g,show Vel.{u} n from L g) := by
  unfold SmoothMatrix Tests.Smooth at hm hl
  choose f hf ef using hm
  choose k hk ek using hl
  refine ⟨fun x => (fun i j => f i j x,fun i j => k i j x),?_,fun g => ?_⟩
  · exact (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => hf i j).prodMk
      (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => hk i j)
  exact Prod.ext (funext fun i => funext fun j => ef i j g)
    (funext fun i => funext fun j => ek i j g)

lemma smooth_factors (K : Set (group.{u} r n)) (hK : IsCompact K) (h : K ⊆ cell r n) :
    ∃ N' B' : Ambient.{u} n → Ambient.{u} n, ContDiff ℝ ∞ N' ∧ ContDiff ℝ ∞ B' ∧
      ∀ x ∈ K, N' (view x) = view (N x) ∧ B' (view x) = view (B x) := by
  choose d hd ed using fun i => divide_value hK ((smooth_mat r n).value i i i)
    (fun g hg => h hg i)
  let D (g : group.{u} r n) := Pivot.normalize (mat g) (fun j => d j g)
  have hD : SmoothMatrix (chart r n) D :=
    fun i j => ((smooth_mat r n).column j j i).mul (hd j)
  have eD (g : group.{u} r n) (hg : g ∈ K) : D g = Pivot.denominator (mat g) := by
    have e : (fun j => d j g) = fun j => (vec j j (mat g) j)⁻¹ := by
      funext j
      exact mul_left_cancel₀ (h hg j) ((ed j g hg).trans (mul_inv_cancel₀ (h hg j)).symm)
    exact congrArg (Pivot.normalize (mat g)) e
  have hm := (smooth_mat r n).product hD
  obtain ⟨N',hn,en⟩ := smooth_lift hm hm.adj
  obtain ⟨B',hb,eb⟩ := smooth_lift (hm.adj.product (smooth_mat r n)) hD
  refine ⟨N',B',hn,hb,fun g hg => ?_⟩
  rw [en g,eb g,eD g hg]
  change (topFactor (mat g),(topFactor (mat g)).adjugate) =
    (mat (N g),mat (N g)⁻¹) ∧ ((topFactor (mat g)).adjugate * mat g,Pivot.denominator (mat g)) =
    (mat (B g),mat (B g)⁻¹)
  rw [N_val (h hg),N_inv_val (h hg),B_val (h hg),B_inv_val (h hg)]
  exact ⟨rfl,rfl⟩

def orbit (r : Bool) (n : ℕ) : Orbit.Cell (chart.{u} r n) (cell r n) where
  open_ := cell_open r n
  one := cell_one r n
  N := N
  B := B
  N_one := (NB_one r n).1
  B_one := (NB_one r n).2
  decomp x _ := NB x
  stable _ hx y := cell_stable hx y
  compN _ hx _ hy := (components_mul hx hy).1
  compB _ hx _ hy := (components_mul hx hy).2
  smooth := smooth_factors


end MatrixTests
end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end
