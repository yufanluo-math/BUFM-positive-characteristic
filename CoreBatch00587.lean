import CoreBatch00576
import CoreBatch00575
import Mathlib.Data.Real.Cardinality
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Pi
import CoreBatch00500
import CoreBatch00505
import BUFM.SpectralList
import CoreBatch00464
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group


-- FormCarrier
section




/-! # Countable invariant subspaces and finite spans of translates -/
noncomputable section
namespace BUFM.PositiveBG.CountableSchur
open Module Submodule
universe u
variable {F V W : Type u} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]

def Carried (U : Submodule F V) : Prop :=
  ∃ S : Set V, S.Countable ∧ span F S = U

theorem Carried.map {U : Submodule F V} (h : Carried U) (f : V →ₗ[F] W) :
    Carried (U.map f) := by
  obtain ⟨S,hs,rfl⟩ := h
  exact ⟨f '' S,hs.image _,(Submodule.map_span f S).symm⟩

theorem Carried.small [Uncountable F] {U : Submodule F V} (h : Carried U) : Small F U := by
  obtain ⟨S,hs,he⟩ := h
  let D := U.subtype ⁻¹' S
  apply small_of_countable D (hs.preimage U.injective_subtype)
  apply Submodule.map_injective_of_injective U.injective_subtype
  rw [map_span,Submodule.map_top,Submodule.range_subtype]
  have hd : U.subtype '' D = S := by
    apply Set.image_preimage_eq_of_subset
    intro x hx
    have hu : x ∈ U := he ▸ (show x ∈ span F S from subset_span hx)
    exact ⟨⟨x,hu⟩,rfl⟩
  rwa [hd]

theorem Carried.sub [Uncountable F] {U Z : Submodule F V} (h : Carried Z) (hz : U ≤ Z) :
    Small F U :=
  h.small.pull (Submodule.inclusion hz) (Submodule.inclusion_injective hz)

theorem complex_uncountable : Uncountable FormTests.C.{u} := by
  haveI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  infer_instance

variable {G : Type u} [Group G]
theorem finite_translates (i : V →ₗ[F] W) (hi : Function.Injective i)
    (r : G →* End F V) (x : V) (P : Submodule F W) [Module.Finite F P]
    (h : ∀ g : G, i (r g x) ∈ P) :
    Module.Finite F ↥(span F {z : V | ∃ g : G, ∃ y ∈ span F {x}, r g y = z}) := by
  let Y := span F {z : V | ∃ g : G, ∃ y ∈ span F {x}, r g y = z}
  have hh : Y ≤ P.comap i := by
    apply span_le.mpr
    rintro _ ⟨g,y,hy,rfl⟩
    obtain ⟨k,rfl⟩ := mem_span_singleton.mp hy
    change i (r g (k • x)) ∈ P
    rw [map_smul,map_smul]
    exact P.smul_mem _ (h g)
  let a := (i.comp Y.subtype).codRestrict P (fun z ↦ hh z.property)
  apply Module.Finite.of_injective a
  intro z w he
  exact Subtype.ext (hi (congrArg Subtype.val he))
end BUFM.PositiveBG.CountableSchur
end

end


-- CountableOrbit
section


/-! # Generating a countable family by iterating the actions
No countability of the acting groups or tangent parameters is needed. -/
noncomputable section
namespace BUFM.PositiveBG.CountableSchur
open Module Submodule
universe u
variable {F V W : Type u} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
def CountablySpanned (F : Type u) [Field F] [Module F V] (s : Set V) : Prop :=
  ∃ S : Set V, S.Countable ∧ s ⊆ span F S

theorem CountablySpanned.of_countable {s : Set V} (h : s.Countable) : CountablySpanned F s :=
  ⟨s,h,subset_span⟩

theorem CountablySpanned.finite {s : Set V} (U : Submodule F V) [FiniteDimensional F U]
    (hs : s ⊆ U) : CountablySpanned F s := by
  obtain ⟨S,hS,he⟩ := Submodule.fg_def.mp
    (Module.Finite.iff_fg.mp (inferInstance : Module.Finite F U))
  exact ⟨S,hS.countable,he.symm ▸ hs⟩

theorem CountablySpanned.pull {s : Set V} (f : V →ₗ[F] W) (hf : Function.Injective f)
    (U : Submodule F W) [FiniteDimensional F U] (hs : ∀ x ∈ s, f x ∈ U) :
    CountablySpanned F s := by
  haveI : FiniteDimensional F (U.comap f) :=
    FiniteDimensional.of_injective
      (f.restrict (show U.comap f ≤ U.comap f from le_rfl))
      (fun _ _ e ↦ Subtype.ext (hf (congrArg Subtype.val e)))
  exact CountablySpanned.finite (U.comap f) (fun x hx ↦ hs x hx)

theorem CountablySpanned.union {s t : Set V} (hs : CountablySpanned F s) (ht : CountablySpanned F t) :
    CountablySpanned F (s ∪ t) := by
  obtain ⟨A,hA,ha⟩ := hs
  obtain ⟨B,hB,hb⟩ := ht
  exact ⟨A ∪ B,hA.union hB,Set.union_subset
    (ha.trans (span_mono Set.subset_union_left)) (hb.trans (span_mono Set.subset_union_right))⟩

variable {a : Set (End F V)}

theorem generated [Nontrivial V] [Uncountable F]
    (hs : ∀ x, CountablySpanned F ((fun T : End F V ↦ T x) '' a))
    (h : ∀ U : Submodule F V, (∀ T ∈ a, ∀ x ∈ U, T x ∈ U) → U = ⊥ ∨ U = ⊤) :
    Small F V := by
  choose S hc ha using hs
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  let B : ℕ → Set V := Nat.rec {x} (fun _ s ↦ ⋃ y ∈ s, S y)
  have hb (i : ℕ) : (B i).Countable := by
    induction i with
    | zero => exact Set.countable_singleton _
    | succ i h => exact h.biUnion (fun y _ ↦ hc y)
  let D := ⋃ i, B i
  have hd : D.Countable := Set.countable_iUnion hb
  apply small_of_countable D hd
  have hi (T : End F V) (hT : T ∈ a) (v) (hv : v ∈ span F D) :
      T v ∈ span F D := by
    induction hv using span_induction with
    | mem y hy =>
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
      have he : S y ⊆ D := Set.Subset.trans
        (show S y ⊆ B (i+1) from Set.subset_biUnion_of_mem hi)
        (Set.subset_iUnion B (i+1))
      exact span_mono he (ha y ⟨T,hT,rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
  rcases h _ hi with he|he
  · have hx' : x ∈ span F D := subset_span (Set.mem_iUnion.mpr ⟨0,Set.mem_singleton x⟩)
    rw [he,mem_bot] at hx'
    exact (hx hx').elim
  exact he

theorem three [Nontrivial V] [Uncountable F] {I J K : Type u}
    (A : I → End F V) (B : J → End F V) (C : K → End F V)
    (ha : ∀ x, (Set.range fun i ↦ A i x).Countable)
    (hb : ∀ x, CountablySpanned F (Set.range fun j ↦ B j x))
    (hc : ∀ x, CountablySpanned F (Set.range fun k ↦ C k x))
    (h : ∀ U : Submodule F V, (∀ i x, x ∈ U → A i x ∈ U) →
      (∀ j x, x ∈ U → B j x ∈ U) → (∀ k x, x ∈ U → C k x ∈ U) → U = ⊥ ∨ U = ⊤) :
    Small F V := by
  apply generated (a:=Set.range A ∪ Set.range B ∪ Set.range C)
  · intro x
    simp only [Set.image_union,← Set.range_comp,Function.comp_def]
    exact ((CountablySpanned.of_countable (ha x)).union (hb x)).union (hc x)
  exact fun U hu ↦ h U
    (fun i ↦ hu _ (Or.inl (Or.inl ⟨i,rfl⟩)))
    (fun j ↦ hu _ (Or.inl (Or.inr ⟨j,rfl⟩)))
    (fun k ↦ hu _ (Or.inr ⟨k,rfl⟩))

end BUFM.PositiveBG.CountableSchur
end

end


-- ArchMatrices
section



/-! # Matrix coordinates at a set of conjugate embeddings -/

noncomputable section
namespace BUFM.PositiveBG.SmoothTest
open Filter Topology Asymptotics Set
open scoped ContDiff
set_option maxHeartbeats 1000000
open Matrix
open scoped ComplexConjugate
variable {R σ ι : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [Fintype σ] [Fintype ι] [DecidableEq ι]

/-- A finite product of real and complex places, using both embeddings of
each complex place. -/
structure AtPlaces (R σ : Type*) [CommRing R] [TopologicalSpace R] where
  eval : σ → R →+* ℂ
  mate : σ → σ
  invol : Function.Involutive mate
  conj_eval : ∀ a s, eval (mate s) a = conj (eval s a)
  fill : ∀ x : σ → ℂ, (∀ s, x (mate s) = conj (x s)) → ∃ a : R, ∀ s, eval s a = x s
  sep : ∀ {a b : R}, (∀ s, eval s a = eval s b) → a = b
  cont : ∀ z : ℝ → R, (∀ s, Continuous (fun t ↦ eval s (z t))) → Continuous z

abbrev Entries (ι σ : Type*) := ι → ι → σ → ℂ

def entryBilin (ι σ : Type*) [Fintype ι] :
    Entries ι σ →ₗ[ℝ] Entries ι σ →ₗ[ℝ] Entries ι σ :=
  LinearMap.mk₂ ℝ (fun x y i j s ↦ ∑ k, x i k s * y k j s)
    (by intros; funext i j s; simp [add_mul, Finset.sum_add_distrib])
    (by intros; funext i j s; simp [Finset.smul_sum,mul_assoc])
    (by intros; funext i j s; simp [mul_add, Finset.sum_add_distrib])
    (by intros; funext i j s; simp [Finset.smul_sum,mul_left_comm])

def entryProd (ι σ : Type*) [Fintype ι] [Fintype σ] :
    Entries ι σ →L[ℝ] Entries ι σ →L[ℝ] Entries ι σ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (entryBilin ι σ)).toContinuousLinearMap

omit [DecidableEq ι] in
theorem entryProd_apply (x y : Entries ι σ) (i j : ι) (s : σ) :
    entryProd ι σ x y i j s = ∑ k, x i k s * y k j s := rfl

namespace AtPlaces
variable (A : AtPlaces R σ)

def read (g : GL ι R) : Entries ι σ :=
  fun i j s ↦ A.eval s (g.val i j)

def model (ι : Type*) [Fintype ι] [DecidableEq ι] : Coordinates (GL ι R) (Entries ι σ) where
  read := A.read
  inj g h e := Units.ext (Matrix.ext fun i j ↦ A.sep fun s ↦
    congrFun (congrFun (congrFun e i) j) s)
  prod := entryProd ι σ
  mul g h := by
    funext i j s
    simp only [read,entryProd_apply,Units.val_mul,mul_apply,map_sum,map_mul]
  left v := by
    funext i j s
    simp [entryProd_apply,read,one_apply,ite_mul]
  right v := by
    funext i j s
    simp [entryProd_apply,read,one_apply,mul_ite]

def project (ι : Type*) [Fintype ι] : Entries ι σ →L[ℝ] Entries ι σ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i j s ↦ (v i j s + conj (v i j (A.mate s))) / 2
      map_add' := by
        intro x y
        funext i j s
        simp only [Pi.add_apply,map_add]
        ring
      map_smul' := by
        intro c v
        funext i j s
        simp only [Pi.smul_apply,RingHom.id_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
        ring }

omit [IsTopologicalRing R] [DecidableEq ι] in
theorem project_compatible (v : Entries ι σ) (i j : ι) (s : σ) :
    A.project ι v i j (A.mate s) = conj (A.project ι v i j s) := by
  change (v i j (A.mate s) + conj (v i j (A.mate (A.mate s)))) / 2 =
    conj ((v i j s + conj (v i j (A.mate s))) / 2)
  simp [A.invol s,add_comm,map_ofNat]

omit [IsTopologicalRing R] [DecidableEq ι] in
theorem project_eq {v : Entries ι σ}
    (h : ∀ i j s, v i j (A.mate s) = conj (v i j s)) : A.project ι v = v := by
  funext i j s
  change (v i j s + conj (v i j (A.mate s))) / 2 = v i j s
  rw [h,starRingEnd_self_apply]
  ring

omit [IsTopologicalRing R] [DecidableEq ι] in
theorem project_project (v : Entries ι σ) : A.project ι (A.project ι v) = A.project ι v :=
  A.project_eq (A.project_compatible v)

omit [IsTopologicalRing R] in
theorem project_read (g : GL ι R) : A.project ι ((A.model ι).read g) = (A.model ι).read g :=
  A.project_eq (fun i j s ↦ A.conj_eval (g.val i j) s)

end AtPlaces
end BUFM.PositiveBG.SmoothTest
end

end


-- ExponentialTest
section



/-! # Tests on smooth additive one-parameter subgroups -/

noncomputable section
namespace BUFM.PositiveBG.SmoothTest
open Filter Topology Asymptotics Set
open scoped ContDiff
set_option maxHeartbeats 1000000
open Matrix
open scoped ComplexConjugate
variable {R σ ι : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [Fintype σ] [Fintype ι] [DecidableEq ι]

namespace AtPlaces
variable (A : AtPlaces R σ)

variable {V : Submodule ℝ (GL ι R → ℂ)}

structure Tests (A : AtPlaces R σ) (V : Submodule ℝ (GL ι R → ℂ)) : Prop where
  cont : ∀ f ∈ V, Continuous f
  complex : ∀ f ∈ V, ∀ z : ℂ, (fun g ↦ z * f g) ∈ V
  central : ∀ u : Rˣ, ∃ z : ℂ, ∀ f ∈ V, ∀ g,
    f (g * Units.map (Matrix.scalar ι).toMonoidHom u) = z * f g
  special : ∀ p : ℝ → GL ι R, p 0 = 1 → (∀ t, GeneralLinearGroup.det (p t) = 1) →
    (∀ i j s, DifferentiableAt ℝ (fun t ↦ A.eval s ((p t).val i j)) 0) →
    (∀ i j s, DifferentiableAt ℝ (fun t ↦ A.eval s (((p t)⁻¹).val i j)) 0) → Acts V p

/-- A single complex coordinate of the flow. -/
structure Axis (A : AtPlaces R σ) (p : ℝ → GL ι R) (v : Entries ι σ) : Prop where
  start : p 0 = 1
  add : ∀ t s, p (t+s) = p t * p s
  smooth : ∀ i j s, ContDiff ℝ ∞ (fun t ↦ A.eval s ((p t).val i j))
  velocity : ∀ i j s, HasDerivAt (fun t ↦ A.eval s ((p t).val i j)) (v i j s) 0

variable {A} {p : ℝ → GL ι R} {v : Entries ι σ}

theorem Axis.inverse (h : A.Axis p v) (t : ℝ) : (p t)⁻¹ = p (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← h.add,add_neg_cancel,h.start])

theorem Axis.continuous (h : A.Axis p v) : Continuous p := by
  apply Units.continuous_iff.mpr
  have hc : Continuous (fun t ↦ (p t).val) := by
    apply continuous_matrix
    intro i j
    exact A.cont _ (fun s ↦ (h.smooth i j s).continuous)
  refine ⟨hc,?_⟩
  simp_rw [h.inverse]
  exact hc.comp continuous_neg

theorem Axis.gives (h : A.Axis p v) (hv : A.Tests V) (ha : Acts V p) :
    (A.model ι).Direction V v := by
  apply Coordinates.Direction.flow hv.cont ha h.start h.add h.continuous
  · exact contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun s ↦ h.smooth i j s
  rw [hasDerivAt_iff_hasFDerivAt]
  apply hasFDerivAt_pi''
  intro i
  apply hasFDerivAt_pi''
  intro j
  apply hasFDerivAt_pi''
  intro s
  exact (h.velocity i j s).hasFDerivAt

theorem Axis.special (h : A.Axis p v) (hv : A.Tests V)
    (hd : ∀ t, GeneralLinearGroup.det (p t) = 1) : (A.model ι).Direction V v := by
  apply h.gives hv
  refine hv.special p h.start hd (fun i j s ↦ (h.smooth i j s).differentiable (by simp) 0) ?_
  intro i j s
  simp_rw [h.inverse]
  exact ((h.smooth i j s).differentiable (by simp)).comp differentiable_neg 0

theorem Axis.central (h : A.Axis p v) (hv : A.Tests V)
    (hz : ∀ t, ∃ u : Rˣ, p t = Units.map (Matrix.scalar ι).toMonoidHom u) :
    (A.model ι).Direction V v := by
  apply h.gives hv
  by_cases ht : ∃ f ∈ V, ∃ g, f g ≠ 0
  · obtain ⟨x,hx,g,hg⟩ := ht
    let χ : ℝ → ℂ := fun t ↦ x (g * p t) / x g
    have he (f : GL ι R → ℂ) (hf : f ∈ V) (a : GL ι R) (t : ℝ) :
        f (a * p t) = χ t * f a := by
      obtain ⟨u,hu⟩ := hz t
      obtain ⟨z,hz'⟩ := hv.central u
      unfold χ
      rw [hu,hz' f hf,hz' x hx,mul_div_cancel_right₀ _ hg]
    apply acts_of_character V hv.complex (χ:=χ) _ _ _ he
    · exact ((hv.cont x hx).comp (continuous_const.mul h.continuous)).div_const _
    · simp [χ,h.start,hg]
    · intro s t
      change x (g * p (s+t)) / x g = _
      rw [h.add,← mul_assoc,he x hx _ t,he x hx g s,← mul_assoc,mul_div_cancel_right₀ _ hg,mul_comm]
  intro f hf
  have hf' : f = 0 := by
    funext g
    exact Classical.byContradiction fun h' ↦ ht ⟨f,hf,g,h'⟩
  subst f
  exact ⟨0,V.zero_mem,fun _ ↦ hasDerivAt_const _ _⟩

end AtPlaces
end BUFM.PositiveBG.SmoothTest
end

end


-- ArchLines
section

/-! # Real scalar and exponential paths in the archimedean algebra -/

noncomputable section
namespace BUFM.PositiveBG.SmoothTest
open Filter Topology Asymptotics Set
open scoped ContDiff
set_option maxHeartbeats 1000000
open Matrix
open scoped ComplexConjugate
variable {R σ ι : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [Fintype σ] [Fintype ι] [DecidableEq ι]

namespace AtPlaces
variable (A : AtPlaces R σ)

def line (t : ℝ) : R :=
  (A.fill (fun _ ↦ (t : ℂ)) (fun _ ↦ (Complex.conj_ofReal _).symm)).choose

theorem line_eval (t : ℝ) (s : σ) : A.eval s (A.line t) = (t : ℂ) :=
  (A.fill (fun _ ↦ (t : ℂ)) (fun _ ↦ (Complex.conj_ofReal _).symm)).choose_spec s

theorem line_zero : A.line 0 = 0 := A.sep fun s ↦ by rw [line_eval,Complex.ofReal_zero,map_zero]

theorem line_add (a b : ℝ) : A.line (a+b) = A.line a + A.line b := by
  apply A.sep
  intro s
  rw [line_eval,map_add,line_eval,line_eval,Complex.ofReal_add]

theorem good (z : R) (t : ℝ) (s : σ) :
    Complex.exp (t * A.eval (A.mate s) z) = conj (Complex.exp (t * A.eval s z)) := by
  rw [A.conj_eval,← Complex.exp_conj,map_mul,Complex.conj_ofReal]

def exponential (z : R) (t : ℝ) : R :=
  (A.fill (fun s ↦ Complex.exp (t * A.eval s z)) (A.good z t)).choose

theorem exp_eval (z : R) (t : ℝ) (s : σ) :
    A.eval s (A.exponential z t) = Complex.exp (t * A.eval s z) :=
  (A.fill _ (A.good z t)).choose_spec s

theorem exp_zero (z : R) : A.exponential z 0 = 1 := by
  apply A.sep
  intro s
  simp [exp_eval]

theorem exp_add (z : R) (a b : ℝ) :
    A.exponential z (a+b) = A.exponential z a * A.exponential z b := by
  apply A.sep
  intro s
  rw [exp_eval,map_mul,exp_eval,exp_eval,Complex.ofReal_add,add_mul,Complex.exp_add]

def axisUnit (z : R) (t : ℝ) : Rˣ :=
  ⟨A.exponential z t,A.exponential z (-t),
    by rw [← exp_add,add_neg_cancel,exp_zero],
    by rw [← exp_add,neg_add_cancel,exp_zero]⟩

theorem axisUnit_zero (z : R) : A.axisUnit z 0 = 1 := Units.ext (A.exp_zero z)

theorem axisUnit_add (z : R) (a b : ℝ) :
    A.axisUnit z (a+b) = A.axisUnit z a * A.axisUnit z b := Units.ext (A.exp_add z a b)

theorem axisUnit_sum (z : ι → R) (hz : ∑ i, z i = 0) (t : ℝ) :
    ∏ i, (A.axisUnit (z i) t).val = 1 := by
  apply A.sep
  intro s
  simp only [axisUnit,map_prod,exp_eval,map_one,← Complex.exp_sum,← Finset.mul_sum,← map_sum,hz,
    map_zero,mul_zero,Complex.exp_zero]

theorem exponential_smooth (z : ℂ) : ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.exp (t*z)) :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

theorem exponential_velocity (z : ℂ) : HasDerivAt (fun t : ℝ ↦ Complex.exp (t*z)) z 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp).mul_const z).cexp

end AtPlaces
end BUFM.PositiveBG.SmoothTest
end

end


-- MatrixDirections
section


/-! # Velocities of diagonal and elementary matrices -/

noncomputable section
namespace BUFM.PositiveBG.SmoothTest
open Filter Topology Asymptotics Set
open scoped ContDiff
set_option maxHeartbeats 1000000
open Matrix
open scoped ComplexConjugate
variable {R σ ι : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [Fintype σ] [Fintype ι] [DecidableEq ι]

namespace AtPlaces
variable (A : AtPlaces R σ)

variable {V : Submodule ℝ (GL ι R → ℂ)}

open FormTests.Pivot
def diagonalFlow (z : ι → R) (t : ℝ) : GL ι R := diag (fun i ↦ A.axisUnit (z i) t)

def diagonalVelocity (z : ι → R) : Entries ι σ :=
  fun i j s ↦ if i = j then A.eval s (z i) else 0

theorem diagonal_entry (z : ι → R) (t : ℝ) (i j : ι) (s : σ) :
    A.eval s ((A.diagonalFlow z t).val i j) =
      if i = j then Complex.exp (t*A.eval s (z i)) else 0 := by
  change A.eval s ((diagonal (fun i ↦ A.exponential (z i) t)) i j) = _
  rw [diagonal_apply]
  split <;> simp [A.exp_eval]

theorem diagonal_axis (z : ι → R) : A.Axis (A.diagonalFlow z) (A.diagonalVelocity z) where
  start := by
    unfold diagonalFlow
    simp_rw [axisUnit_zero]
    exact map_one _
  add t u := by
    unfold diagonalFlow
    simp_rw [axisUnit_add]
    exact map_mul FormTests.Pivot.diag (fun i ↦ A.axisUnit (z i) t) (fun i ↦ A.axisUnit (z i) u)
  smooth i j s := by
    simp_rw [diagonal_entry]
    by_cases h : i = j
    · simp only [if_pos h]; exact exponential_smooth _
    simp only [if_neg h]; exact contDiff_const
  velocity i j s := by
    simp_rw [diagonal_entry,diagonalVelocity]
    by_cases h : i = j
    · simp only [if_pos h]; exact exponential_velocity _
    simp only [if_neg h]; exact hasDerivAt_const _ _

theorem horizontal (H : A.Tests V) (z : ι → R) (hz : ∑ i, z i = 0) :
    (A.model ι).Direction V (A.diagonalVelocity z) := by
  apply (A.diagonal_axis z).special H
  intro t
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply]
  change (Matrix.diagonal (fun i ↦ (A.axisUnit (z i) t).val)).det = 1
  rw [det_diagonal,A.axisUnit_sum z hz]

theorem scalar (H : A.Tests V) (z : R) :
    (A.model ι).Direction V (A.diagonalVelocity (fun _ ↦ z)) :=
  (A.diagonal_axis _).central H (fun t ↦ ⟨A.axisUnit z t,Units.ext rfl⟩)

def elementary (i j : ι) (h : i ≠ j) (z : R) (t : ℝ) : GL ι R :=
  ⟨transvection i j (A.line t * z),transvection i j (-(A.line t * z)),
    by rw [transvection_mul_transvection_same i j h,add_neg_cancel,transvection_zero],
    by rw [transvection_mul_transvection_same i j h,neg_add_cancel,transvection_zero]⟩

def spike (i j : ι) (z : R) : Entries ι σ :=
  fun r c s ↦ if i = r ∧ j = c then A.eval s z else 0

theorem elementary_entry (i j : ι) (h : i ≠ j) (z : R) (t : ℝ) (r c : ι) (s : σ) :
    A.eval s ((A.elementary i j h z t).val r c) =
      A.eval s ((1 : Matrix ι ι R) r c) + (t:ℂ) * A.spike i j z r c s := by
  change A.eval s (transvection i j (A.line t * z) r c) = _
  rw [transvection,add_apply,map_add]
  simp only [stdBasisMatrix,of_apply,spike]
  split <;> simp [A.line_eval]

theorem elementary_axis (i j : ι) (h : i ≠ j) (z : R) :
    A.Axis (A.elementary i j h z) (A.spike i j z) where
  start := by
    apply Units.ext
    simp [elementary,A.line_zero]
  add t u := by
    apply Units.ext
    simp only [elementary,Units.val_mul,transvection_mul_transvection_same i j h,A.line_add,
      add_mul]
  smooth r c s := by
    simp_rw [A.elementary_entry]
    exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  velocity r c s := by
    simp_rw [A.elementary_entry]
    simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp).mul_const (A.spike i j z r c s)).const_add
      (A.eval s ((1 : Matrix ι ι R) r c))

theorem off_diagonal (H : A.Tests V) (i j : ι) (h : i ≠ j) (z : R) :
    (A.model ι).Direction V (A.spike i j z) :=
  (A.elementary_axis i j h z).special H fun t ↦
    Units.ext (det_transvection_of_ne i j h (A.line t*z))

end AtPlaces
end BUFM.PositiveBG.SmoothTest
end

end


-- AllDirections
section

/-! # Smooth vectors on the archimedean general linear group -/

noncomputable section
namespace BUFM.PositiveBG.SmoothTest
open Filter Topology Asymptotics Set
open scoped ContDiff
set_option maxHeartbeats 1000000
open Matrix
open scoped ComplexConjugate
variable {R σ ι : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [Fintype σ] [Fintype ι] [DecidableEq ι]

namespace AtPlaces
variable (A : AtPlaces R σ)

variable {V : Submodule ℝ (GL ι R → ℂ)}

theorem diagonal_all [Nonempty ι] (H : A.Tests V) (z : ι → R) :
    (A.model ι).Direction V (A.diagonalVelocity z) := by
  let d := Fintype.card ι
  have hd : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let a := A.line ((d:ℝ)⁻¹) * ∑ i, z i
  let w (i : ι) := z i - a
  have hw : ∑ i, w i = 0 := by
    apply A.sep
    intro s
    simp only [w,a,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      map_sub,map_zero,map_nsmul,map_mul,line_eval,Complex.ofReal_inv,Complex.ofReal_natCast,
      nsmul_eq_mul,map_natCast]
    change _ - (d:ℂ) * ((d:ℂ)⁻¹ * _) = _
    rw [mul_inv_cancel_left₀ hd,sub_self]
  have he : A.diagonalVelocity z =
      A.diagonalVelocity w + A.diagonalVelocity (fun _ ↦ a) := by
    funext i j s
    simp only [Pi.add_apply,diagonalVelocity,w,map_sub]
    split <;> simp
  rw [he]
  exact (A.horizontal H w hw).sum (A.scalar H a)

def off (z : ι → ι → R) (i j : ι) : Entries ι σ :=
  if i = j then 0 else A.spike i j (z i j)

theorem off_entry (z : ι → ι → R) (i j : ι) (r c : ι) (s : σ) :
    A.off z i j r c s = if i = r then if j = c then
      if r = c then 0 else A.eval s (z r c) else 0 else 0 := by
  by_cases hr : i = r
  · subst i
    by_cases hc : j = c
    · subst j
      by_cases h : r = c <;> simp [off,spike,h]
    by_cases h : r = j <;> simp [off,spike,hc,h]
  by_cases h : i = j
  · simp only [off,if_pos h,if_neg hr]; rfl
  · simp [off,spike,hr,h]

theorem all [Nonempty ι] (H : A.Tests V) (v : Entries ι σ) :
    (A.model ι).Direction V (A.project ι v) := by
  choose z hz using fun i j ↦ A.fill _ (A.project_compatible v i j)
  have he : A.project ι v =
      A.diagonalVelocity (fun i ↦ z i i) + ∑ i, ∑ j, A.off z i j := by
    funext r c s
    simp only [Pi.add_apply,diagonalVelocity,Finset.sum_apply,off_entry,
      Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,hz]
    by_cases h : r = c <;> simp [h]
  rw [he]
  apply (A.diagonal_all H _).sum
  apply Coordinates.Direction.finite
  intro i _
  apply Coordinates.Direction.finite
  intro j _
  unfold off
  split
  next =>
    intro b
    rw [show b.smulRight (0 : Entries ι σ) = 0 from by ext; simp]
    exact Coordinates.Attains.zero
  next h => exact A.off_diagonal H i j h (z i j)

theorem smooth [Nonempty ι] (H : A.Tests V)
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (p : D → GL ι R)
    (hp : ∀ i j s, ContDiff ℝ ∞ (fun t ↦ A.eval s ((p t).val i j)))
    (hi : ∀ i j s, ContDiff ℝ ∞ (fun t ↦ A.eval s (((p t)⁻¹).val i j)))
    (f : GL ι R → ℂ) (hf : f ∈ V) :
    ContDiff ℝ ∞ (fun t ↦ f (p t)) := by
  exact Coordinates.smooth (c:=p) A.project_project A.project_read (A.all H)
    (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun s ↦ hp i j s)
    (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun s ↦ hi i j s)
    f hf

end AtPlaces
end BUFM.PositiveBG.SmoothTest
end

end


-- MeanSquareTest
section



/-! # Fourier uniqueness from density and full support -/

noncomputable section
namespace BUFM.Fourier
universe u v w
open MeasureTheory Topology
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {A K : Type u} [Field K] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    {I J : Type u}

variable {X : Type v} [TopologicalSpace X] [CompactSpace X] {B : Type w}
  [MeasurableSpace X] [OpensMeasurableSpace X] {e : B → C(X,ℂ)}
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

theorem Poly.annihilates {f g : C(X,ℂ)} (h : Poly e g)
    (hz : ∀ b, (∫ x, f x * e b x ∂μ) = 0) : (∫ x, f x * g x ∂μ) = 0 := by
  induction h with
  | atom b => exact hz b
  | scalar a v _ ih =>
    simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm (f _) a]
    rw [integral_const_mul,ih,mul_zero]
  | sum r s _ hr h k =>
    have ir := (f.continuous.mul r.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (μ:=μ)
    have ir' := (f.continuous.mul s.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (μ:=μ)
    simp only [ContinuousMap.add_apply,mul_add]
    rw [integral_add ir ir',h,k,add_zero]

theorem Characters.annihilates (E : Characters e) {f : C(X,ℂ)}
    (hz : ∀ b, (∫ x, f x * e b x ∂μ) = 0) (g : C(X,ℂ)) :
    (∫ x, f x * g x ∂μ) = 0 := by
  have hc : Continuous (fun v : C(X,ℂ) ↦ ∫ x, f x * v x ∂μ) := by
    apply continuous_iff_continuousOn_univ.mpr
    apply continuousOn_integral_of_compact_support (f:=fun v : C(X,ℂ) ↦ fun x ↦ f x * v x)
      isCompact_univ _ (fun _ x _ hx ↦ (hx (Set.mem_univ x)).elim)
    exact ((f.continuous.comp continuous_snd).mul continuous_eval).continuousOn
  exact closure_minimal (fun v hv ↦ Poly.annihilates hv hz)
    (isClosed_eq hc (continuous_const (y:=(0:ℂ)))) (E.dense g)

theorem Characters.unique [μ.IsOpenPosMeasure] (E : Characters e) {f : C(X,ℂ)}
    (hz : ∀ b, (∫ x, f x * e b x ∂μ) = 0) (x : X) : f x = 0 := by
  have h : (∫ x, (‖f x‖^2 : ℝ) ∂μ) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero,← integral_complex_ofReal]
    have he := E.annihilates hz (star f)
    change (∫ x, f x * conj (f x) ∂μ) = 0 at he
    simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq] using he
  by_contra hx
  have hp := (f.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ:=μ) (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _)
    (x:=x) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  exact (ne_of_gt hp) h

end BUFM.Fourier
end

end


-- RationalWaves
section


/-! # Vector Fourier uniqueness with the rational frequencies -/

noncomputable section
namespace BUFM.Fourier
universe u v w
open MeasureTheory Topology
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {A K : Type u} [Field K] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    {I J : Type u}
namespace Data
variable (D : Data K A)

variable [Fintype I]

def wave (b : I → K) (x : I → A) : ℂ := D.χ (∑ i, D.ι (b i) * x i)

theorem wave_add (b c : I → K) (x : I → A) :
    D.wave (b + c) x = D.wave b x * D.wave c x := by
  simp only [wave,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib,D.add]

theorem wave_at_add (b : I → K) (x y : I → A) :
    D.wave b (x+y) = D.wave b x * D.wave b y := by
  simp only [wave,Pi.add_apply,mul_add,Finset.sum_add_distrib,D.add]

theorem wave_trivial (b t : I → K) : D.wave b (D.embedded t) = 1 := by
  unfold wave embedded
  simp only [← map_mul,← map_sum,D.one]

theorem wave_cont (b : I → K) : Continuous (D.wave b) :=
  D.cont.comp (continuous_finset_sum _ fun i _ ↦ continuous_const.mul (continuous_apply i))

theorem wave_periodic (b : I → K) : D.Periodic (D.wave b) := by
  intro t x
  rw [D.wave_at_add,D.wave_trivial,one_mul]

def signal (b : I → K) : C(D.Torus I,ℂ) :=
  ⟨fun v ↦ D.wave b (D.rep v),(D.wave_periodic b).descend (D.wave_cont b)⟩

theorem signal_eval (b : I → K) (x : I → A) : D.signal b (D.q x) = D.wave b x :=
  (D.wave_periodic b).eval x

theorem signal_inj (x y : I → A) (h : ∀ b, D.wave b x = D.wave b y) : D.q x = D.q y := by
  have hd (i : I) : ∃ c, D.ι c = y i - x i := by
    apply D.separates
    intro a
    let b : I → K := Pi.single i a
    have he := D.wave_at_add b (y-x) x
    rw [sub_add_cancel,← h] at he
    have hh := mul_right_cancel₀ (show D.wave b x ≠ 0 from D.nz _) (he.symm.trans
      (one_mul (D.wave b x)).symm)
    unfold wave at hh
    rw [Finset.sum_eq_single i] at hh
    · simpa only [b,Pi.single_eq_same,Pi.sub_apply] using hh
    · intro j _ hj
      simp only [b,Pi.single_eq_of_ne hj,map_zero,zero_mul]
    · simp
  choose c hc using hd
  refine (D.qeq _ _).mpr ⟨c,?_⟩
  ext i
  exact (congrArg (· + x i) (hc i)).trans (sub_add_cancel _ _)

theorem signals (I : Type u) [Fintype I] : Characters (D.signal (I:=I)) where
  one := ⟨0,by ext u;change D.wave 0 (D.rep u) = 1;simp [wave,D.zero]⟩
  prod b c := ⟨b+c,ContinuousMap.ext fun u ↦ D.wave_add b c (D.rep u)⟩
  dual b := by
    refine ⟨-b,ContinuousMap.ext fun u ↦ ?_⟩
    change D.wave (-b) (D.rep u) = conj (D.wave b (D.rep u))
    simp only [wave,Pi.neg_apply,map_neg,neg_mul,Finset.sum_neg_distrib,D.neg,
      Complex.inv_eq_conj (D.unit _)]
  separates := by
    intro u v huv
    obtain ⟨x,rfl⟩ := D.qonto _ u
    obtain ⟨y,rfl⟩ := D.qonto _ v
    by_contra! hn
    exact huv (D.signal_inj _ _ (fun b ↦ by rw [← D.signal_eval,← D.signal_eval, hn]))

variable {D}

theorem Periodic.unique {f : (I → A) → ℂ} (hp : D.Periodic f) (hc : Continuous f)
    (hz : ∀ b : I → K, D.avg (fun x ↦ f x * D.wave b x) = 0) (x : I → A) : f x = 0 := by
  let g : C(D.Torus I,ℂ) := ⟨fun u ↦ f (D.rep u),hp.descend hc⟩
  rw [← hp.eval x]
  exact (D.signals I).unique (f:=g) (μ:=D.mass I) hz (D.q x)

end Data
end BUFM.Fourier
end

end


-- FunctionalAverages
section







/-! # Compactness of the space of normalized positive means -/
noncomputable section
namespace BUFM.PositiveBG.CentralMeans
open Filter Topology Set
open scoped Classical
universe u v
set_option maxHeartbeats 1600000
variable {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {G : Type v} [Group G] [MulAction G X] [ContinuousConstSMul G X]

abbrev Space (X : Type u) [TopologicalSpace X] := C(X,ℝ) → ℝ

/-- These are coordinatewise closed conditions on an arbitrary functional. -/
def normalized (L : Space X) : Prop :=
  L 1 = 1 ∧
  (∀ f g, L (f+g) = L f + L g) ∧
  (∀ (r : ℝ) f, L (r • f) = r * L f) ∧
  (∀ f : C(X,ℝ), (∀ x, 0 ≤ f x) → 0 ≤ L f) ∧
  ∀ f, L f ∈ Icc (-‖f‖) ‖f‖

theorem evaluate (x : X) : normalized (fun f ↦ f x) := by
  refine ⟨rfl,fun _ _ ↦ rfl, fun _ _ ↦ rfl,fun f h ↦ h x,?_⟩
  intro f
  exact abs_le.mp (f.norm_coe_le_norm x)

theorem closed (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    IsClosed {L : Space X | normalized L} := by
  simp only [normalized,Set.setOf_and,Set.setOf_forall]
  refine (isClosed_eq (continuous_apply _) continuous_const).inter (IsClosed.inter ?_
    (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · exact isClosed_iInter fun f ↦ isClosed_iInter fun g ↦ isClosed_eq (continuous_apply _)
      ((continuous_apply f).add (continuous_apply g))
  · exact isClosed_iInter fun r ↦ isClosed_iInter fun f ↦ isClosed_eq (continuous_apply _)
      (continuous_const.mul (continuous_apply _))
  · exact isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_apply _)
  · exact isClosed_iInter fun f ↦ isClosed_Icc.preimage (continuous_apply f)

theorem compact (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    IsCompact {L : Space X | normalized L} :=
  (isCompact_univ_pi (fun f : C(X,ℝ) ↦ isCompact_Icc (a:=-‖f‖) (b:=‖f‖))).of_isClosed_subset
    (closed X) (fun _ h i _ ↦ h.2.2.2.2 i)

def pull (g : G) (f : C(X,ℝ)) : C(X,ℝ) :=
  ⟨fun t ↦ f (g • t),f.continuous.comp (continuous_const_smul g)⟩

omit [CompactSpace X] in
theorem pull_one (f : C(X,ℝ)) : pull (1 : G) f = f := by
  ext t
  exact congrArg f (one_smul G t)

omit [CompactSpace X] in
theorem pull_mul (g h : G) (f : C(X,ℝ)) : pull (g*h) f = pull h (pull g f) := by
  ext t
  exact congrArg f (mul_smul _ _ t)

theorem norm_pull (g : G) (f : C(X,ℝ)) : ‖pull g f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t ↦ f.norm_coe_le_norm (g • t)

def move (g : G) (L : Space X) : Space X := fun f ↦ L (pull g f)

omit [CompactSpace X] in
theorem move_one (L : Space X) : move (1 : G) L = L :=
  funext fun f ↦ congrArg L (pull_one f)

omit [CompactSpace X] in
theorem move_mul (g h : G) (L : Space X) : move (g*h) L = move g (move h L) :=
  funext fun f ↦ congrArg L (pull_mul g h f)

theorem moved {L : Space X} (h : normalized L) (g : G) : normalized (move g L) := by
  refine ⟨h.1,fun f j ↦ h.2.1 (pull g f) (pull g j),
    fun r f ↦ h.2.2.1 r (pull g f),fun f hf ↦ h.2.2.2.1 (pull g f) (fun t ↦ hf _),?_⟩
  intro f
  exact Icc_subset_Icc (neg_le_neg (norm_pull g f)) (norm_pull g f)
    (h.2.2.2.2 (pull g f))

def stable (g : G) (L : Space X) : Prop := ∀ f, L (pull g f) = L f

omit [CompactSpace X] in
theorem stable_closed (g : G) : IsClosed {L : Space X | stable g L} := by
  simp only [stable,Set.setOf_forall]
  exact isClosed_iInter fun _ ↦ isClosed_eq (continuous_apply _) (continuous_apply _)

def family (S : Set G) : Set (Space X) :=
  {L | normalized L} ∩ ⋂ g ∈ S, {L | stable g L}

theorem family_mem {S : Set G} {L : Space X} :
    L ∈ family S ↔ normalized L ∧ ∀ g ∈ S, stable g L := by
  simp only [family,Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq]

theorem family_compact (S : Set G) : IsCompact (family (X:=X) S) :=
  (compact X).inter_right (isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦ stable_closed g)

def average (g : G) (L : Space X) (n : ℕ) : Space X :=
  fun f ↦ (∑ i ∈ Finset.range (n+1), move (g^i) L f) / ((n:ℝ)+1)

theorem average_normalized {L : Space X} (h : normalized L) (g : G) (n : ℕ) :
    normalized (average g L n) := by
  let V (i : ℕ) := move (g^i) L
  have hv (i) : normalized (V i) := moved h _
  have hp : (0:ℝ) < n+1 := by positivity
  have hm (x : ℝ) : (∑ _i ∈ Finset.range (n+1), x) / ((n:ℝ)+1) = x := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add_one,mul_div_cancel_left₀ _ hp.ne']
  unfold average
  change normalized (fun f ↦ (∑ i ∈ Finset.range (n+1), V i f) / ((n:ℝ)+1))
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [(hv _).1]
    exact hm 1
  · intro f j
    simp only [(hv _).2.1,Finset.sum_add_distrib,add_div]
  · intro r f
    simp only [(hv _).2.2.1,← Finset.mul_sum,mul_div_assoc]
  · intro f hf
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ (hv i).2.2.2.1 f hf) hp.le
  · intro f
    refine ⟨?_,?_⟩
    · exact (hm _).symm.le.trans (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ ↦ ((hv i).2.2.2.2 f).1) hp.le)
    · exact (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ ↦ ((hv i).2.2.2.2 f).2) hp.le).trans (hm _).le

end BUFM.PositiveBG.CentralMeans
end

end


-- CentralFixedMeans
section


/-! # A common invariant mean along a finite central filtration -/
noncomputable section
namespace BUFM.PositiveBG.CentralMeans
open Filter Topology Set
open scoped Classical
universe u v
set_option maxHeartbeats 1600000
variable {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {G : Type v} [Group G] [MulAction G X] [ContinuousConstSMul G X]

set_option linter.unusedSectionVars false

theorem telescoping (g : G) (L : Space X) (n : ℕ) (f : C(X,ℝ)) :
    average g L n (pull g f) - average g L n f =
      (move (g^(n+1)) L f - L f) / ((n:ℝ)+1) := by
  rw [average,average,← sub_div,← Finset.sum_sub_distrib]
  apply congrArg (· / ((n:ℝ)+1))
  have he (i : ℕ) : move (g^(i+1)) L f = move (g^i) L (pull g f) := by
    rw [pow_succ',move_mul]
    rfl
  simpa only [he,pow_zero,move_one] using
    Finset.sum_range_sub (fun i ↦ move (g^i) L f) (n+1)

theorem limit_difference (g : G) {L : Space X} (h : normalized L) (f : C(X,ℝ)) :
    Tendsto (fun n ↦ average g L n (pull g f) - average g L n f) atTop (𝓝 0) := by
  have ht (c : ℝ) : Tendsto (fun n : ℕ ↦ c / ((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add_one] using
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat c)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (ht (-‖f‖-‖f‖)) (ht (‖f‖ - -‖f‖))
  · intro n
    dsimp only
    rw [telescoping]
    exact div_le_div_of_nonneg_right (sub_le_sub
      ((moved h (g^(n+1))).2.2.2.2 f).1 (h.2.2.2.2 f).2) (by positivity)
  · intro n
    dsimp only
    rw [telescoping]
    exact div_le_div_of_nonneg_right (sub_le_sub
      ((moved h (g^(n+1))).2.2.2.2 f).2 (h.2.2.2.2 f).1) (by positivity)

theorem cluster_fixed (g : G) {L Q : Space X} (h : normalized L)
    (hc : MapClusterPt Q atTop (average g L)) : stable g Q := by
  intro f
  let d : Space X → ℝ := fun M ↦ M (pull g f) - M f
  let p := 𝓝 Q ⊓ Filter.map (average g L) atTop
  haveI : NeBot p := hc
  have he : Tendsto d p (𝓝 (d Q)) :=
    ((continuous_apply (pull g f)).sub (continuous_apply f)).continuousAt.tendsto.mono_left
      inf_le_left
  have hz : Tendsto d p (𝓝 0) :=
    (show Tendsto d (Filter.map (average g L) atTop) (𝓝 0) from
      tendsto_map' (limit_difference g h f)).mono_left inf_le_right
  exact sub_eq_zero.mp (tendsto_nhds_unique he hz)

theorem average_in {S : Set G} (g : G)
    (keep : ∀ L ∈ family (X:=X) S, move g L ∈ family S)
    {L : Space X} (h : L ∈ family S) (n : ℕ) : average g L n ∈ family S := by
  have hp (i : ℕ) : move (g^i) L ∈ family S := by
    induction i with
    | zero => simpa only [pow_zero,move_one] using h
    | succ i ih => rw [pow_succ',move_mul]; exact keep _ ih
  refine family_mem.mpr ⟨average_normalized (family_mem.mp h).1 g n,?_⟩
  intro a ha f
  unfold average
  exact congrArg (· / ((n:ℝ)+1)) (Finset.sum_congr rfl fun i _ ↦
    (family_mem.mp (hp i)).2 a ha f)

theorem single {S : Set G} (g : G)
    (keep : ∀ L ∈ family (X:=X) S, move g L ∈ family S)
    (h : (family (X:=X) S).Nonempty) : ∃ L ∈ family (X:=X) S, stable g L := by
  obtain ⟨L,hL⟩ := h
  have hi : Filter.map (average g L) atTop ≤ 𝓟 (family S) :=
    le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall (average_in g keep hL)))
  obtain ⟨Q,hQ,hc⟩ := (family_compact S).exists_mapClusterPt hi
  exact ⟨Q,hQ,cluster_fixed g (family_mem.mp hL).1 hc⟩

variable {H S : Set G}
def commutes (S H : Set G) : Prop := ∀ x y, x ∈ S → y ∈ S → ∃ z ∈ H, x*y = y*x*z

theorem step_keep (hc : commutes S H)
    {U : Set G} (hu : H ⊆ U) (hv : U ⊆ S) {g : G} (hg : g ∈ S)
    (L : Space X) (hl : L ∈ family U) : move g L ∈ family U := by
  obtain ⟨hn,ht⟩ := family_mem.mp hl
  refine family_mem.mpr ⟨moved hn g,fun x hx ↦ ?_⟩
  obtain ⟨z,hz,he⟩ := hc x g (hv hx) hg
  have eq : move x (move g L) = move g L := by
    rw [← move_mul,he,move_mul,(show move z L = L from funext (ht z (hu hz))),
      move_mul,(show move x L = L from funext (ht x hx))]
  exact congrFun eq

theorem step_finite (hc : commutes S H) (hs : H ⊆ S)
    (hi : (family (X:=X) H).Nonempty) (a : Finset S) :
    (family (X:=X) H ∩ ⋂ g ∈ a, {L : Space X | stable g.val L}).Nonempty := by
  induction a using Finset.induction_on with
  | empty => simpa using hi
  | @insert g a _ ih =>
    let U := H ∪ (Subtype.val '' (a : Set S))
    have hu : H ⊆ U := Set.subset_union_left
    have hv : U ⊆ S := Set.union_subset hs (by rintro _ ⟨y,_,rfl⟩; exact y.property)
    have ho : (family (X:=X) U).Nonempty := by
      obtain ⟨L,hL,he⟩ := ih
      refine ⟨L,family_mem.mpr ⟨(family_mem.mp hL).1,?_⟩⟩
      rintro x (hx|⟨y,hy,rfl⟩)
      · exact (family_mem.mp hL).2 x hx
      · exact Set.mem_iInter₂.mp he y hy
    obtain ⟨Q,hQ,hg⟩ := single g.val (step_keep hc hu hv g.property) ho
    obtain ⟨hn,ht⟩ := family_mem.mp hQ
    refine ⟨Q,family_mem.mpr ⟨hn,fun x hx ↦ ht _ (hu hx)⟩,Set.mem_iInter₂.mpr ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|he
    · exact hg
    · exact ht y.val (.inr ⟨y,he,rfl⟩)

theorem step (hc : commutes S H) (hs : H ⊆ S)
    (hi : (family (X:=X) H).Nonempty) : (family (X:=X) S).Nonempty := by
  obtain ⟨L,hL,he⟩ := (family_compact (X:=X) H).inter_iInter_nonempty
    (fun g : S ↦ {L : Space X | stable g.val L}) (fun g ↦ stable_closed g.val)
    (step_finite hc hs hi)
  exact ⟨L,family_mem.mpr ⟨(family_mem.mp hL).1,fun g hg ↦ Set.mem_iInter.mp he ⟨g,hg⟩⟩⟩

theorem fixed (T : ℕ → Set G) (hz : T 0 = Set.univ)
    (hs : ∀ n, T (n+1) ⊆ T n) (hc : ∀ n, commutes (T n) (T (n+1)))
    (ht : ∃ m, ∀ g ∈ T m, g = 1) (x : X) :
    ∃ L : Space X, normalized L ∧ ∀ g : G, stable g L := by
  obtain ⟨m,hm⟩ := ht
  have hp (n) (hn : n ≤ m) : (family (X:=X) (T n)).Nonempty := by
    induction hn using Nat.decreasingInduction with
    | self =>
      refine ⟨_,family_mem.mpr ⟨evaluate x,fun g hg f ↦ ?_⟩⟩
      rw [hm _ hg,pull_one]
    | of_succ n _ ih => exact step (hc n) (hs n) ih
  obtain ⟨L,hL⟩ := hp 0 (Nat.zero_le _)
  rw [hz] at hL
  exact ⟨L,(family_mem.mp hL).1,fun g ↦ (family_mem.mp hL).2 g (Set.mem_univ _)⟩

end BUFM.PositiveBG.CentralMeans
end

end


-- OrbitBlockTrace
section



/-! # Traces of an operator on a finite direct sum of modules -/

noncomputable section
namespace BUFM.ArchOrbit
open Module LinearMap
open scoped Classical
variable {k V W ι : Type*} [Field k] [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    [FiniteDimensional k V] [FiniteDimensional k W] [Fintype ι]

omit [FiniteDimensional k V] in
theorem single_sum (T : Module.End k (ι → V)) :
    T = ∑ i : ι, (LinearMap.single k (fun _ : ι ↦ V) i).comp ((LinearMap.proj i).comp T) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
  exact (Finset.univ_sum_single (T x)).symm

theorem trace_blocks (T : Module.End k (ι → V)) (A : ι → Module.End k V)
    (h : ∀ x i, T x i = A i (x i)) :
    LinearMap.trace k _ T = ∑ i, LinearMap.trace k V (A i) := by
  conv_lhs => rw [single_sum T, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.trace_comp_comm']
  apply congrArg (LinearMap.trace k V)
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,LinearMap.proj_apply,h,LinearMap.single_apply,Pi.single_eq_same]

theorem orbit (e : W ≃ₗ[k] (ι → V)) (T : Module.End k W) (A : ι → Module.End k V)
    (h : ∀ x i, e (T x) i = A i (e x i)) :
    LinearMap.trace k W T = ∑ i, LinearMap.trace k V (A i) := by
  rw [← LinearMap.trace_conj' T e]
  exact trace_blocks _ A (fun x i ↦ by
    change e (T (e.symm x)) i = _
    rw [h,LinearEquiv.apply_symm_apply])

end BUFM.ArchOrbit
end

end


-- MinusculeCoefficients
section



/-! # The coefficients of a spherical conjugacy class on functions -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {X : Type u} {D : Places ι j} {R : OrdinaryReps (P.hyp ι) (step P D.val) X}

open Jacquet Jacquet.Series
variable {F : Type u} [Field F] {w : Fˣ} {d : P.Valuation} {z : ι → F}
    {η : P.standardB ι →* F} {f : GL ι P.F → F}

variable [Fintype X] {hz : ∀ i, z i ≠ 0}


variable {V : Type u} [AddCommGroup V] [Module F V] {n : ℕ} {B : Frame P ι n}
    {r : GL ι P.F →* Module.End F V} {χ : ι → P.Fˣ →* F}



open Jacquet.CosetSpace Module
open scoped Classical
set_option maxHeartbeats 4800000

namespace OperatorTest

variable {E : Type*} [Field E] (f : E →+* F)

def values (P : Panel.Place.{u}) (w : Fˣ) (r : GL ι P.F →* Module.End F V)
    (M : Matrix ι ι E) : Prop :=
  ∃ x : V, x ≠ 0 ∧ x ∈ FixSpace (r.comp (P.hyp ι).subtype) ∧
    ∀ i : Fin (Fintype.card ι),
      evaluate r (P.hyp ι) x (normalizedSphere (ι:=ι) P w i).val =
        f ((-1 : E)^(i.val+1) * M.charpoly.coeff (Fintype.card ι - (i.val+1))) • x

theorem coefficients {M : Matrix ι ι E} {a : ι → E}
    (h : M.charpoly = (diagonal a).charpoly) (j : ℕ) (hj : j ≤ Fintype.card ι) :
    f ((-1 : E)^j * M.charpoly.coeff (Fintype.card ι - j)) =
      (Finset.univ.val.map (fun i ↦ f (a i))).esymm j := by
  rw [Patch.eigen_coeff h hj,Finset.esymm_map_val,Finset.esymm_map_val,map_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ map_prod f a i)

theorem of_diagonal {M : Matrix ι ι E} {a : ι → E}
    (h : M.charpoly = (diagonal a).charpoly)
    (t : diagonalTest P w (fun i ↦ f (a i)) r) : values f P w r M := by
  obtain ⟨x,hx,hk,he⟩ := t.normalized
  exact ⟨x,hx,hk,fun i ↦ by rw [coefficients f h _ i.isLt];exact he i⟩

theorem to_diagonal {M : Matrix ι ι E} {a : ι → E}
    (h : M.charpoly = (diagonal a).charpoly)
    (t : values f P w r M) : diagonalTest P w (fun i ↦ f (a i)) r := by
  obtain ⟨x,hx,hk,he⟩ := t
  refine ⟨x,hx,hk,?_⟩
  rintro (_|j) hj hn
  · exact (Nat.lt_irrefl _ hj).elim
  let i : Fin (Fintype.card ι) := ⟨j,hn⟩
  let D := Classical.choice (places_exist ι i.isLt)
  let R := representativesOnCells P D
  let b := w.val^((j+1)*(Fintype.card ι-(j+1)))
  have hb : b ≠ 0 := pow_ne_zero _ w.ne_zero
  refine ⟨D,Chart ι P.K (j+1),inferInstance,R,?_⟩
  have H := he i
  change evaluate r (P.hyp ι) x (b⁻¹ • (doubleCoset F R).val) = _ at H
  rw [map_smul,switch_representatives _ R (r:=r) (x:=x) hk,coefficients f h _ i.isLt] at H
  rw [sphericalValues,MulAction.mul_smul]
  exact (inv_smul_eq_iff₀ hb).mp H

theorem determinant [Nonempty ι] {a : ι → E}
    (t : diagonalTest P w (fun i ↦ f (a i)) r) : (diagonal a).det ≠ 0 := by
  obtain ⟨x,hx,_,he⟩ := t.top_step
  rw [← coefficients f (M:=diagonal a) rfl _ le_rfl,Nat.sub_self,
    ← Matrix.det_eq_sign_charpoly_coeff] at he
  intro e
  rw [e,map_zero,zero_smul] at he
  have he' := congrArg (r (step P (Finset.univ : Finset ι))⁻¹) he
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,
    map_zero] at he'
  exact hx he'

end OperatorTest
end BUFM.Isobaric.Chamber

end
end


-- SatakeOrbitPolynomials
section



/-! # Satake power polynomials and repeated eigenvalues -/
noncomputable section
namespace BUFM.SatakeOrbit
open Matrix Polynomial
open scoped Classical
universe u v w
variable {E : Type*} [Field E] [IsAlgClosed E]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {κ : Type v} [Fintype κ] [DecidableEq κ]
    {G : Type w} [Fintype G]

theorem powered {A : Matrix ι ι E} {x : ι → E}
    (h : A.charpoly = (diagonal x).charpoly) (f : ℕ) :
    (A^f).charpoly = (diagonal fun i ↦ x i ^ f).charpoly := by
  rw [Patch.spectral_powers h, Matrix.diagonal_pow]
  rfl

theorem orbit_match {A : Matrix ι ι E} {x : ι → E} {B : G → Matrix κ κ E}
    {y : G → κ → E} {f : ℕ}
    (h : A.charpoly = (diagonal x).charpoly)
    (g : ∀ a, (B a).charpoly = (diagonal (y a)).charpoly)
    (p : (A^f).charpoly = ∏ a, (B a).charpoly) :
    ∃ e : ι ≃ Σ _ : G, κ, ∀ i, x i ^ f = y (e i).1 (e i).2 := by
  apply SatakePolynomial.matching (fun i ↦ x i ^ f) (fun t : Σ _ : G, κ ↦ y t.1 t.2)
  rw [Fintype.prod_sigma]
  rw [powered h,LocalBasis.diagonal_poly] at p
  simp only [g,LocalBasis.diagonal_poly] at p
  exact p

end BUFM.SatakeOrbit
end

end


-- RelativeCardinality
section



/-! # Factoring relative indices over the image and the kernel -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

variable {H J B : Subgroup G}

theorem covered (h : B ≤ H) (hc : ∀ x ∈ H, ∃ b ∈ B, b⁻¹*x ∈ J) :
    J.relindex H = J.relindex B := by
  let f := Subgroup.inclusion h
  have e : ∀ x y : B, QuotientGroup.leftRel (J.subgroupOf B) x y ↔
      QuotientGroup.leftRel (J.subgroupOf H) (f x) (f y) := by
    intro x y
    simp only [QuotientGroup.leftRel_apply]
    rfl
  symm
  refine Nat.card_congr (Equiv.ofBijective (Quotient.map' f fun x y ↦ (e x y).mp) ⟨?_,?_⟩)
  · simp_rw [← Quotient.eq''] at e
    refine Quotient.ind' fun x ↦ ?_
    refine Quotient.ind' fun y ↦ ?_
    exact (e x y).mpr
  · refine Quotient.ind' fun x ↦ ?_
    obtain ⟨b,hb,he⟩ := hc x x.property
    exact ⟨((⟨b,hb⟩ : B) : B ⧸ J.subgroupOf B), QuotientGroup.eq.mpr he⟩

theorem image_kernel (f : G →* M) (h : J ≤ H) :
    J.relindex H = (J.map f).relindex (H.map f) * J.relindex (f.ker ⊓ H) := by
  let E := (J.map f).comap f ⊓ H
  have hj : J ≤ E := le_inf (le_comap_map _ _) h
  have he : f.ker ⊓ H ≤ E := by
    rintro x ⟨hx,hy⟩
    refine ⟨?_,hy⟩
    change f x ∈ J.map f
    rw [MonoidHom.mem_ker.mp (show x ∈ f.ker from hx)]
    exact (J.map f).one_mem
  have e : J.relindex E = J.relindex (f.ker ⊓ H) := by
    apply covered he
    rintro x ⟨hx,hy⟩
    obtain ⟨j,hj,he⟩ := hx
    refine ⟨x*j⁻¹,⟨MonoidHom.mem_ker.mpr ?_,H.mul_mem hy (H.inv_mem (h hj))⟩,?_⟩
    · rw [map_mul,map_inv,he,mul_inv_cancel]
    · simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one] using hj
  rw [← relindex_mul_relindex _ E _ hj inf_le_right,e,mul_comm]
  unfold E
  rw [inf_relindex_right,relindex_comap]

theorem via_injection (f : G →* M) (h : Function.Injective f) (J H : Subgroup G) :
    (J.map f).relindex (H.map f) = J.relindex H := by
  rw [← relindex_comap,comap_map_eq_self_of_injective h]

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- IndexFibres
section


/-! # The common factor in two opposite index calculations -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

def size (H J : Subgroup G) := J.relindex H

theorem transfer (f : G →* M) (hf : Function.Injective f) (H J : Subgroup G) :
    size (H.map f) (J.map f) = size H J := via_injection f hf J H

def extra (f : G →* M) (H J : Subgroup G) :=
  ((H ⊓ J).map f).relindex (H.map f ⊓ J.map f)

theorem extra_swap (f : G →* M) (H J : Subgroup G) : extra f H J = extra f J H := by
  unfold extra
  rw [inf_comm H J,inf_comm (H.map f) (J.map f)]

theorem factors (f : G →* M) (H J : Subgroup G) :
    size H J = extra f H J * size (H.map f) (J.map f) *
      size (f.ker ⊓ H) (f.ker ⊓ J) := by
  have hu : (H ⊓ J).map f ≤ H.map f ⊓ J.map f :=
    le_inf (map_mono inf_le_left) (map_mono inf_le_right)
  have h : (H ⊓ J).relindex (f.ker ⊓ H) = (f.ker ⊓ J).relindex (f.ker ⊓ H) := by
    rw [← inf_relindex_left (f.ker ⊓ H) (H ⊓ J),
      ← inf_relindex_left (f.ker ⊓ H) (f.ker ⊓ J)]
    congr 1
    exact le_antisymm
      (le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)))
      (le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))
  have t := relindex_mul_relindex _ _ (H.map f) hu inf_le_left
  rw [inf_relindex_left] at t
  unfold size extra
  rw [← inf_relindex_left H J,image_kernel f inf_le_left,h,t]

theorem factors_reverse (f : G →* M) (H J : Subgroup G) :
    size J H = extra f H J * size (J.map f) (H.map f) *
      size (f.ker ⊓ J) (f.ker ⊓ H) := by
  rw [factors f J H,extra_swap f J H]

end BUFM.PositiveBG.SignedSatake.Reflection
end

end
