import CoreBatch19148
import CoreBatch16157


-- SpCompactOps
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open Module
section
variable {E : Type u} [AddCommGroup E] [Module Coefficient.{u} E]

theorem represent_derivative [FiniteDimensional Coefficient.{u} E] (p : ℝ → E) :
    ∃ w : E, ∀ l : Dual Coefficient.{u} E, ∀ z : ℂ,
      HasDerivAt (fun t ↦ (l (p t)).down) z 0 → (l w).down = z := by
  let S : Submodule Coefficient.{u} (Dual Coefficient.{u} E) := {
    carrier := {l | DifferentiableAt ℝ (fun t ↦ (l (p t)).down) 0}
    zero_mem' := differentiableAt_const _
    add_mem' := by
      intro l m hl hm
      exact DifferentiableAt.add hl hm
    smul_mem' := by
      intro a l hl
      exact DifferentiableAt.const_mul hl a.down }
  have hh (l : S) : HasDerivAt (fun t ↦ (l.val (p t)).down)
      (deriv (fun t ↦ (l.val (p t)).down) 0) 0 := l.property.hasDerivAt
  let d : S →ₗ[Coefficient.{u}] Coefficient.{u} := {
    toFun l := ULift.up (deriv (fun t ↦ (l.val (p t)).down) 0)
    map_add' l m := ULift.ext _ _ ((hh (l+m)).unique ((hh l).add (hh m)))
    map_smul' a l := ULift.ext _ _ ((hh (a • l)).unique ((hh l).const_mul a.down)) }
  obtain ⟨f,hf⟩ := d.exists_extend
  obtain ⟨w,hw⟩ := (evalEquiv Coefficient.{u} E).surjective f
  refine ⟨w,?_⟩
  intro l z h
  let a : S := ⟨l,h.differentiableAt⟩
  have eq : l w = d a := by
    change ((evalEquiv Coefficient.{u} E) w) l = _
    rw [hw]
    exact DFunLike.congr_fun hf a
  rw [eq]
  exact (hh a).unique h
end

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open CompactFamily CompactMultiplicity
variable {E : Type u} [AddCommGroup E] [Module Coefficient.{u} E]
  {X : ClassicalSpace K n} {b : J K n →* Module.End Coefficient.{u} E}

abbrev HomSpace (X : ClassicalSpace K n) (b : J K n →* Module.End Coefficient.{u} E) :=
  intertwiners (atAdele X) (fun j g ↦ g * CompactFamily.inside j) b

def family (X : ClassicalSpace K n) (b : J K n →* Module.End Coefficient.{u} E) :
    E →ₗ[Coefficient.{u}] (HomSpace X b → X.V) where
  toFun z T := T.val z
  map_add' x y := funext fun T ↦ map_add T.val x y
  map_smul' a x := funext fun T ↦ map_smul T.val a x

theorem acts (T : HomSpace X b) (z : E) (g : Point K n) (j : J K n) :
    ev (T.val (b j z)) g = ev (T.val z) (g * CompactFamily.inside j) := congrArg ULift.down (T.property j z g)

theorem stable_deriv [FiniteDimensional Coefficient.{u} E] {H : Mat K n}
    (h : ∀ t, orbit H t ∈ unitary K n) (z : E) :
    ∃ w : E, ∀ T : HomSpace X b, diffOp X H (T.val z) = T.val w := by
  let q : ℝ → J K n := fun t ↦ (⟨orbit H t,h t⟩,1)
  obtain ⟨w,hw⟩ := represent_derivative (fun t ↦ b (q t) z)
  refine ⟨w,fun T ↦ ev_ext fun g ↦ Eq.symm ?_⟩
  apply hw ((atAdele X g).comp T.val)
  refine (evolve_zero (T.val z) H g).congr_of_eventuallyEq ?_
  filter_upwards with t
  change ev (T.val (b (q t) z)) g = _
  rw [acts]
  change ev (T.val z) (g.1 * orbit H t,g.2 * 1) = _
  rw [mul_one]

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open CompactFamily CompactMultiplicity
variable {E : Type u} [AddCommGroup E] [Module Coefficient.{u} E]
  {X : ClassicalSpace K n} {b : J K n →* Module.End Coefficient.{u} E}

theorem faithful (hs : simple b) {T : HomSpace X b} (ht : T ≠ 0) : Function.Injective T.val := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  by_contra hn
  exact ht (simple.inj (atAdele X) (fun j g ↦ g * CompactFamily.inside j)
    hs hn (atAdele_separates X) (show evaluation _ _ _ x T = evaluation _ _ _ x 0 from hx))

theorem fixed_level {B : Type*} [Finite B]
    (ho : IsOpen (FiniteLevel.Basics K n : Set (FiniteGL K n)))
    (hs : simple b) (z : B → E) :
    ∀ᶠ f : FiniteGL K n in 𝓝 1, ∀ T : HomSpace X b, ∀ i : B, ∀ g : Point K n,
      ev (T.val (z i)) (g.1,g.2 * f) = ev (T.val (z i)) g := by
  by_cases ht : ∃ T : HomSpace X b, T ≠ 0
  · obtain ⟨S,hS⟩ := ht
    have he : ∀ᶠ f in 𝓝 (1 : FiniteGL K n), ∀ i : B,
        X.discrete.toMinimal.space.action f (S.val (z i)) = S.val (z i) :=
      Filter.eventually_all.mpr fun i ↦ X.open_stabilizer _
    filter_upwards [ho.mem_nhds (FiniteLevel.Basics K n).one_mem,he] with f hf hh
    let j : J K n := (1,⟨f,hf⟩)
    have hj (T : HomSpace X b) (i : B) :
        T.val (b j (z i)) = X.discrete.toMinimal.space.action f (T.val (z i)) := by
      apply ev_ext
      intro g
      rw [acts]
      change ev (T.val (z i)) (g.1 * 1,g.2 * f) = _
      rw [mul_one]
      rfl
    have hb (i : B) : b j (z i) = z i := faithful hs hS ((hj S i).trans (hh i))
    intro T i g
    have hv := hj T i
    rw [hb i] at hv
    exact congrArg (fun v ↦ ev v g) hv.symm
  push_neg at ht
  exact Filter.Eventually.of_forall fun f T i g ↦ by rw [ht T]; rfl

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

namespace FiniteSystem
variable {k P V I J : Type*} [Field k] [AddCommGroup V] [Module k V]
open Module

abbrev rows (k : Type*) [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (f : J → P → V) := Submodule.span k (Set.range f)

def Preserves (T : End k V) (f : J → P → V) : Prop :=
  ∀ j, (fun p ↦ T (f j p)) ∈ rows k f

theorem Preserves.span {f : J → P → V} {T : End k V} (h : Preserves T f)
    {z : P → V} (hz : z ∈ rows k f) : (fun p ↦ T (z p)) ∈ rows k f := by
  change T.compLeft P z ∈ rows k f
  have le : rows k f ≤ (rows k f).comap (T.compLeft P) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact h j
  exact le hz

theorem preserves_lap [Fintype I] (D : End k V) (T : I → End k V) (c : k)
    (f : J → P → V) (h : ∀ i, Preserves (T i) f)
    (hd : D = c • (1 : End k V) + ∑ i, T i * T i) : Preserves D f := by
  intro j
  have ha : c • f j ∈ rows k f :=
    (rows k f).smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
  have hb : (∑ i, fun p ↦ T i (T i (f j p))) ∈ rows k f :=
    (rows k f).sum_mem fun i _ ↦ (h i).span (h i j)
  convert (rows k f).add_mem ha hb using 1
  funext p
  rw [hd,LinearMap.add_apply,LinearMap.smul_apply,End.one_apply,LinearMap.sum_apply,
    Pi.add_apply,Pi.smul_apply,Finset.sum_apply]
  rfl

theorem Preserves.matrix [Fintype J] {D : End k V} {f : J → P → V} (h : Preserves D f) :
    ∃ c : J → J → k, ∀ i p, D (f i p) = ∑ j, c i j • f j p := by
  choose c hc using fun i ↦ (Submodule.mem_span_range_iff_exists_fun k).mp (h i)
  refine ⟨c,fun i p ↦ ?_⟩
  simpa only [Finset.sum_apply,Pi.smul_apply] using (congrFun (hc i) p).symm
end FiniteSystem

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

namespace FiniteSystem
variable {k P V I J : Type*} [Field k] [AddCommGroup V] [Module k V]
open Module
variable {R : Type*} [Ring R] (D : R → End k V) (d : I → R) (f : J → P → V)

def grad : I × J → P → V := fun i p ↦ D (d i.1) (f i.2 p)

theorem grad_mem [Fintype I] [Fintype J] (h : ∀ A, ∃ c : I → k, ∑ i, c i • D (d i) = D A)
    (A : R) {z : P → V} (hz : z ∈ rows k f) :
    (fun p ↦ D A (z p)) ∈ rows k (grad D d f) := by
  obtain ⟨c,hc⟩ := h A
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hz
  apply (Submodule.mem_span_range_iff_exists_fun k).mpr
  refine ⟨fun j ↦ c j.1 * a j.2,?_⟩
  funext p
  rw [Fintype.sum_prod_type,← hc,LinearMap.sum_apply]
  simp only [grad,Finset.sum_apply,Pi.smul_apply,LinearMap.smul_apply,map_sum,map_smul,
    Finset.smul_sum,←MulAction.mul_smul,mul_comm]

theorem stable_grad [Fintype I] [Fintype J]
    (h : ∀ A, ∃ c : I → k, ∑ i, c i • D (d i) = D A)
    (hc : ∀ A B, D (A * B - B * A) = D A * D B - D B * D A)
    {H : R} (hf : Preserves (D H) f) : Preserves (D H) (grad D d f) := by
  rintro ⟨i,j⟩
  have ha := grad_mem D d f h (d i) (hf j)
  have hb := grad_mem D d f h (H * d i - d i * H) (z:=f j)
    (Submodule.subset_span (Set.mem_range_self j))
  convert (rows k (grad D d f)).add_mem hb ha using 1
  funext p
  rw [Pi.add_apply,hc,LinearMap.sub_apply,End.mul_apply,End.mul_apply,sub_add_cancel]
  rfl
end FiniteSystem

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open CompactFamily CompactMultiplicity
variable {E : Type u} [AddCommGroup E] [Module Coefficient.{u} E]
  {X : ClassicalSpace K n} {b : J K n →* Module.End Coefficient.{u} E}
open FiniteSystem
variable {I : Type} [Fintype I] {B : Type} [Fintype B]
  [FiniteDimensional Coefficient.{u} E]

def columns (X : ClassicalSpace K n) (b : J K n →* Module.End Coefficient.{u} E)
    (e : Basis B Coefficient.{u} E) : B → HomSpace X b → X.V :=
  fun i ↦ family X b (e i)

theorem columns_preserved (A : Axes X I) (b : J K n →* Module.End Coefficient.{u} E)
    (e : Basis B Coefficient.{u} E) (i : I) :
    FiniteSystem.Preserves (diffOp X (A.skew i)) (columns X b e) := by
  intro j
  obtain ⟨w,hw⟩ := stable_deriv (X:=X) (b:=b) (A.compact i) (e j)
  have hj : (fun p ↦ diffOp X (A.skew i) (columns X b e j p)) = family X b w :=
    funext hw
  rw [hj]
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨e.repr w,?_⟩
  have he := congrArg (family X b) (e.sum_repr w)
  simp only [map_sum,map_smul] at he
  exact he

theorem span_op (A : Axes X I) (M : Mat K n) :
    ∃ c : I → Coefficient.{u}, ∑ i, c i • diffOp X (A.dirs i) = diffOp X M := by
  obtain ⟨d,hd⟩ := A.span M
  refine ⟨fun i ↦ algebraMap ℝ Coefficient.{u} (d i),?_⟩
  have he := congrArg (diffOp X) hd
  simp only [map_sum,map_smul] at he
  simp only [IsScalarTower.algebraMap_smul]
  exact he

theorem preserved_lap (A : Axes X I) {P : Type*} {f : B → P → X.V}
    (h : ∀ i, FiniteSystem.Preserves (diffOp X (A.skew i)) f) :
    FiniteSystem.Preserves (lap X A.dirs) f ∧
    FiniteSystem.Preserves (lap X A.dirs) (grad (diffOp X) A.dirs f) := by
  refine ⟨preserves_lap _ (fun i ↦ diffOp X (A.skew i)) A.constant _ h A.formula,
    preserves_lap _ (fun i ↦ diffOp X (A.skew i)) A.constant _ ?_ A.formula⟩
  intro i
  exact stable_grad _ _ _ (span_op A) (lie_action X) (h i)

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- SpEnergyEst
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open scoped RealInnerProductSpace

def Curv (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ d : ℝ → ℝ, (∀ t, HasDerivAt f (d t) t) ∧ HasDerivAt d (2*a) 0

theorem Curv.nonpos {f : ℝ → ℝ} {a : ℝ} (h : Curv f a) (hm : ∀ t, f t ≤ f 0) :
    a ≤ 0 := by
  obtain ⟨d,hd,ha⟩ := h
  have h0 : d 0 = 0 := IsLocalMax.hasDerivAt_eq_zero (f:=f)
    (Filter.Eventually.of_forall hm) (hd 0)
  by_contra! hp
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < d t := by
    filter_upwards [ha.tendsto_slope_zero_right.eventually (lt_mem_nhds (show 0 < 2*a by positivity)),
      self_mem_nhdsWithin] with t ht h'
    change 0 < t⁻¹ * (d (0+t) - d 0) at ht
    rw [zero_add,h0,sub_zero] at ht
    exact pos_of_mul_pos_right ht (inv_nonneg.mpr (le_of_lt h'))
  obtain ⟨u,hu,hint⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope f d hu hc.continuousOn (fun t _ ↦ hd t)
  exact not_lt_of_ge (heq.trans_le (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hm u)) (sub_nonneg.mpr (le_of_lt hu)))) (hint ht)

theorem Curv.add {f g : ℝ → ℝ} {a b : ℝ} (hf : Curv f a) (hg : Curv g b) :
    Curv (fun t ↦ f t + g t) (a+b) := by
  obtain ⟨d,hd,ha⟩ := hf
  obtain ⟨e,he,hb⟩ := hg
  exact ⟨_,fun t ↦ (hd t).add (he t),by rw [mul_add]; exact ha.add hb⟩

theorem Curv.scale {f : ℝ → ℝ} {a : ℝ} (hf : Curv f a) (c : ℝ) :
    Curv (fun t ↦ c * f t) (c*a) := by
  obtain ⟨d,hd,ha⟩ := hf
  exact ⟨_,fun t ↦ (hd t).const_mul c,by rw [mul_left_comm]; exact ha.const_mul c⟩

theorem Curv.total {I : Type*} [Fintype I] {f : I → ℝ → ℝ} {a : I → ℝ}
    (hf : ∀ i, Curv (f i) (a i)) : Curv (fun t ↦ ∑ i, f i t) (∑ i, a i) := by
  choose d hd he using hf
  exact ⟨fun t ↦ ∑ i, d i t,fun t ↦ HasDerivAt.sum (fun i _ ↦ hd i t),by
    rw [Finset.mul_sum]; exact HasDerivAt.sum (fun i _ ↦ he i)⟩

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open scoped RealInnerProductSpace
variable {X : ClassicalSpace K n} {I B : Type} [Fintype I] [Fintype B]

theorem square_curve {f d : ℝ → ℂ} (h : ∀ t, HasDerivAt f (d t) t)
    {b : ℂ} (hd : HasDerivAt d b 0) :
    Curv (fun t ↦ ‖f t‖ ^ 2) (⟪f 0,b⟫ + ‖d 0‖^2) := by
  refine ⟨fun t ↦ 2 * ⟪f t,d t⟫, fun t ↦ (h t).norm_sq,?_⟩
  rw [← real_inner_self_eq_norm_sq]
  exact ((h 0).inner ℝ hd).const_mul 2

def energy (x : B → X.V) (g : Point K n) := ∑ j, ‖ev (x j) g‖ ^ 2

def flux (x : B → X.V) (g : Point K n) (A : Mat K n) :=
  ∑ j, (⟪ev (x j) g,ev (diffOp X A (diffOp X A (x j))) g⟫ +
    ‖ev (diffOp X A (x j)) g‖^2)

theorem curve_energy (x : B → X.V) (g : Point K n) (A : Mat K n) :
    Curv (fun t ↦ energy x (g.1 * orbit A t,g.2)) (flux x g A) := by
  apply Curv.total (f:=fun j t ↦ ‖ev (x j) (g.1 * orbit A t,g.2)‖^2)
  intro j
  have h := square_curve (evolve (x j) A g) (evolve_zero (diffOp X A (x j)) A g)
  rw [orbit_zero,mul_one] at h
  exact h

theorem energy_nonneg (x : B → X.V) (g : Point K n) : 0 ≤ energy x g :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem energy_entry (x : B → X.V) (g : Point K n) (j : B) :
    ‖ev (x j) g‖^2 ≤ energy x g :=
  Finset.single_le_sum (f:=fun i ↦ ‖ev (x i) g‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open scoped RealInnerProductSpace
variable {X : ClassicalSpace K n} {I B : Type} [Fintype I] [Fintype B]

theorem ev_sum {J : Type*} (f : J → X.V) (s : Finset J) (g : Point K n) :
    ev (∑ i ∈ s, f i) g = ∑ i ∈ s, ev (f i) g := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,←ih]
    rfl

theorem ev_smul (a : Coefficient.{u}) (y : X.V) (g : Point K n) :
    ev (a • y) g = a.down * ev y g := rfl

def gradient (A : I → Mat K n) (x : B → X.V) : I × B → X.V :=
  fun i ↦ diffOp X (A i.1) (x i.2)

theorem flux_sum (x : B → X.V) (g : Point K n) (A : I → Mat K n) :
    ∑ i, flux x g (A i) =
      (∑ j, ⟪ev (x j) g, ev (lap X A (x j)) g⟫) + energy (gradient A x) g := by
  unfold flux energy gradient lap
  simp only [Finset.sum_add_distrib,Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.sum_apply,ev_sum,inner_sum]
  rfl

theorem evolution_nonpos (x : B → X.V) {C : Type} [Fintype C] (y : C → X.V)
    (a : ℝ) (g : Point K n) (h : ∀ p, energy y p + a * energy x p ≤
      energy y g + a * energy x g) (A : I → Mat K n) :
    (∑ i, flux y g (A i)) + a * (∑ i, flux x g (A i)) ≤ 0 := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro i _
  apply ((curve_energy y g (A i)).add ((curve_energy x g (A i)).scale a)).nonpos
  intro t
  rw [orbit_zero,mul_one]
  exact h _

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open scoped RealInnerProductSpace
variable {X : ClassicalSpace K n} {I B : Type} [Fintype I] [Fintype B]

theorem negative_piece {x y : ℂ} {L : ℝ} (hx : ‖x‖^2 ≤ L) (hy : ‖y‖^2 ≤ L)
    (a : ℂ) : - (‖a‖ * L) ≤ ⟪x,a * y⟫ := by
  have hxy : ‖x‖ * ‖y‖ ≤ L := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  apply neg_le.mp
  apply (neg_le_abs _).trans
  apply (abs_real_inner_le_norm _ _).trans
  rw [norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hxy (norm_nonneg _)

open FiniteSystem
theorem flux_lower (A : I → Mat K n) {P : Type*} (f : B → P → X.V)
    (h : FiniteSystem.Preserves (lap X A) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p g, let x := fun j ↦ f j p
      energy (gradient A x) g - C * energy x g ≤ ∑ i, flux x g (A i) := by
  obtain ⟨c,hc⟩ := h.matrix
  refine ⟨∑ i, ∑ j, ‖(c i j).down‖,by positivity,?_⟩
  intro p g
  let x := fun j ↦ f j p
  dsimp only
  rw [flux_sum,sub_eq_neg_add]
  apply add_le_add_right
  rw [Finset.sum_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [hc,ev_sum,inner_sum,Finset.sum_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [ev_smul]
  exact negative_piece (energy_entry x g i) (energy_entry x g j) _

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

end


-- SpBoundedGradient
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open scoped RealInnerProductSpace

theorem small_directions {Z : Type*} [NormedRing Z] [NormedAlgebra ℝ Z] [CompleteSpace Z]
    [FiniteDimensional ℝ Z] {I : Type*} [Fintype I]
    (A : I → Z) (hs : ∀ z, ∃ c : I → ℝ, ∑ i, c i • A i = z) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (1 : Zˣ), ∃ c : I → ℝ,
      ∑ i, ‖c i‖ < ε ∧ orbit (∑ i, c i • A i) 1 = d := by
  let q := Fintype.linearCombination ℝ A
  have hq : LinearMap.range q = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro z
    obtain ⟨c,hc⟩ := hs z
    exact ⟨c,(Fintype.linearCombination_apply ℝ A c).trans hc⟩
  obtain ⟨u,hu⟩ := q.exists_rightInverse_of_surjective hq
  obtain ⟨l,hl,h0,hL⟩ := local_log Z
  have hc : Continuous (fun z ↦ ∑ i, ‖u z i‖) :=
    continuous_finset_sum _ fun i _ ↦ ((continuous_apply i).comp
      (u.continuous_of_finiteDimensional)).norm
  have ht : Tendsto (fun d : Zˣ ↦ d.val) (𝓝 1) (𝓝 1) := Units.continuous_val.tendsto 1
  have ho : Tendsto (fun d : Zˣ ↦ ∑ i, ‖u (l d.val) i‖) (𝓝 1) (𝓝 0) := by
    simpa only [Function.comp_def,h0,map_zero,Pi.zero_apply,norm_zero,Finset.sum_const_zero]
      using (hc.tendsto (l 1)).comp (hl.continuousAt.tendsto.comp ht)
  filter_upwards [ht.eventually hL,ho.eventually (gt_mem_nhds he)] with d hd hd'
  refine ⟨u (l d.val),hd',Units.ext ?_⟩
  have h : ∑ i, u (l d.val) i • A i = l d.val :=
    (Fintype.linearCombination_apply ℝ A _).symm.trans (DFunLike.congr_fun hu (l d.val))
  rw [h,orbit,one_smul]
  exact hd

theorem segment {f d : ℝ → ℂ} {L : ℝ} (h : ∀ t, HasDerivAt f (d t) t)
    (hb : ∀ t, ‖d t‖ ≤ L) : ‖f 0 - f 1‖ ≤ L := by
  have ht := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (h t).hasDerivWithinAt) (fun t _ ↦ hb t)
    (Set.mem_univ 1) (Set.mem_univ 0)
  simpa using ht

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open scoped RealInnerProductSpace
variable {X : ClassicalSpace K n} {I B : Type} [Fintype I] [Fintype B]

def BoundGrad (A : I → Mat K n) (x : X.V) (L : ℝ) : Prop :=
  ∀ i g, ‖ev (diffOp X (A i) x) g‖ ≤ L

theorem sum_direction {A : I → Mat K n} {x : X.V} {L : ℝ}
    (h : BoundGrad A x L) (c : I → ℝ) (g : Point K n) :
    ‖ev (diffOp X (∑ i, c i • A i) x) g‖ ≤ (∑ i, ‖c i‖) * L := by
  rw [map_sum,LinearMap.sum_apply,ev_sum,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,LinearMap.smul_apply]
  change ‖c i • ev (diffOp X (A i) x) g‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h _ _) (norm_nonneg _)

theorem near_id (A : Axes X I) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (1 : Factor K n), ∀ x : X.V, ∀ L : ℝ, 0 ≤ L → BoundGrad A.dirs x L →
      ∀ g : Point K n, ‖ev x g - ev x (g.1 * d,g.2)‖ ≤ ε * L := by
  have hm := @small_directions (Mat K n) _ _ _ (inferInstanceAs (FiniteDimensional ℝ (Mat K n)))
    I _ A.dirs A.span ε he
  filter_upwards [hm] with d hd
  intro x L hL h g
  obtain ⟨c,hc,heq⟩ := hd
  have hq := segment (evolve x (∑ i, c i • A.dirs i) g)
    (fun t ↦ (sum_direction h c _).trans (mul_le_mul_of_nonneg_right hc.le hL))
  rwa [orbit_zero,mul_one,heq] at hq

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open scoped RealInnerProductSpace
variable {X : ClassicalSpace K n} {I B : Type} [Fintype I] [Fintype B]

theorem individual (A : Axes X I) (hb : X.UniformBounds) (x : X.V)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in 𝓝 (1 : Point K n), ∀ g : Point K n, ‖ev x g - ev x (g * w)‖ ≤ ε := by
  let f := fun i ↦ diffOp X (A.dirs i) x
  let L := 1 + ∑ i, supNorm (f i).val
  have hs : 0 ≤ ∑ i, supNorm (f i).val :=
    Finset.sum_nonneg fun i _ ↦ sup_nonneg hb _
  have hL : 0 < L := add_pos_of_pos_of_nonneg one_pos hs
  have h : BoundGrad A.dirs x L := by
    intro i g
    exact (sup_bound hb (f i) g).trans ((Finset.single_le_sum (f:=fun i ↦ supNorm (f i).val)
      (fun j _ ↦ sup_nonneg hb _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
  have ha : Tendsto Prod.fst (𝓝 (1:Point K n)) (𝓝 1) := continuous_fst.tendsto _
  have hf : Tendsto Prod.snd (𝓝 (1:Point K n)) (𝓝 1) := continuous_snd.tendsto _
  filter_upwards [ha.eventually (near_id A (div_pos he hL)),
    hf.eventually (show ∀ᶠ f in 𝓝 (1:FiniteGL K n),
      X.discrete.toMinimal.space.action f x = x from X.open_stabilizer x)] with w hw hf'
  intro g
  have heq : ev x (g*w) = ev x (g.1*w.1,g.2) :=
    congrArg (fun y ↦ ev y (g.1*w.1,g.2)) hf'
  rw [heq]
  simpa only [div_mul_cancel₀ _ hL.ne'] using hw x L hL.le h g

theorem ev_cont (x : X.V) : Continuous (ev x) := (X.vector x).1.continuous

theorem energy_cont (x : B → X.V) : Continuous (energy x) :=
  continuous_finset_sum _ fun i _ ↦ (ev_cont (x i)).norm.pow 2

theorem energy_left (x : B → X.V) (g : Point K n) (P : GL (Ix.{u} n) K) :
    energy x (rational P * g) = energy x g := by
  apply Finset.sum_congr rfl
  intro i _
  unfold ev
  rw [X.discrete.left _ (x i).property P g]

theorem energy_center {χ : Idelic K →* ℂˣ} (hc : Central X.V χ)
    (hu : ∀ z, ‖(χ z).val‖ = 1) (x : B → X.V) (g : Point K n) (a : (realRing K)ˣ) :
    energy x (g * (Adelic.scalar n a,1)) = energy x g :=
  Finset.sum_congr rfl fun i _ ↦ congrArg (fun r : ℝ ↦ r^2) (scalar_norm hc hu _ _ _)

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open scoped RealInnerProductSpace
variable {X : ClassicalSpace K n} {I B : Type} [Fintype I] [Fintype B]

variable {χ : Idelic K →* ℂˣ}

theorem vanish_off (A : Axes X I) (hb : X.UniformBounds) (hc : Central X.V χ)
    (hu : ∀ z, ‖(χ z).val‖ = 1)
    (x : B → X.V) {C : Type} [Fintype C] (y : C → X.V)
    {ε : ℝ} (he : 0 < ε) :
    ∃ L : Set (Point K n), IsCompact L ∧ ∀ g : Point K n,
      (∃ q ∈ L, energy x q = energy x g ∧ energy y q = energy y g) ∨
        ((∀ i, ‖ev (x i) g‖ ≤ ε) ∧ (∀ i, ‖ev (y i) g‖ ≤ ε)) := by
  let W : Set (Point K n) := {w |
    (∀ i g, ‖ev (x i) g - ev (x i) (g*w)‖ ≤ ε) ∧
    (∀ i g, ‖ev (y i) g - ev (y i) (g*w)‖ ≤ ε)}
  have hw : W ∈ 𝓝 1 := Filter.Eventually.and
    (Filter.eventually_all.mpr fun i ↦ individual A hb (x i) he)
    (Filter.eventually_all.mpr fun i ↦ individual A hb (y i) he)
  obtain ⟨L,hL,h⟩ := dichotomy hw
  refine ⟨L,hL,?_⟩
  intro g
  obtain ⟨P,hP⟩ := reduce g
  rcases h _ hP with hk | ⟨s,hs,hs',hl⟩
  · obtain ⟨a,ha⟩ := hk
    exact Or.inl ⟨_,ha, (energy_center hc hu _ _ _).trans (energy_left x g P),
      (energy_center hc hu _ _ _).trans (energy_left y g P)⟩
  have ha (v : X.V) (hv : ∀ w ∈ W, ∀ p, ‖ev v p - ev v (p*w)‖ ≤ ε) :
      ‖ev v g‖ ≤ ε := by
    have hleft := X.discrete.left _ v.property
    unfold ev
    rw [← hleft P g]
    apply small_at_cusp (X.discrete.cusp _ v.property) hs hs'
    intro u hsu
    obtain ⟨m,w,hw',heq⟩ := hl u hsu
    rw [← hleft m (u * _), heq]
    exact hv _ hw' _
  exact Or.inr ⟨fun i ↦ ha _ (fun w hw ↦ hw.1 i),fun i ↦ ha _ (fun w hw ↦ hw.2 i)⟩

theorem energy_le {x : B → X.V} {g : Point K n} {ε : ℝ}
    (h : ∀ i, ‖ev (x i) g‖ ≤ ε) : energy x g ≤ (Fintype.card B : ℝ) * ε^2 := by
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open scoped RealInnerProductSpace
variable {X : ClassicalSpace K n} {I B : Type} [Fintype I] [Fintype B]

theorem tiny_sq (A : ℝ) {B : ℝ} (hB : 0 < B) : ∃ t : ℝ, 0 < t ∧ A * t^2 < B := by
  have he : Tendsto (fun t : ℝ ↦ A * t^2) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ ↦ A * t^2) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (he.eventually (gt_mem_nhds hB))).exists

theorem max_energy (A : Axes X I) (hb : X.UniformBounds) {χ : Idelic K →* ℂˣ}
    (hc : Central X.V χ) (hu : ∀ z, ‖(χ z).val‖ = 1)
    (x : B → X.V) {C : Type} [Fintype C] (y : C → X.V)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ g : Point K n, ∀ p, energy y p + a * energy x p ≤ energy y g + a * energy x g := by
  let f := fun g ↦ energy y g + a * energy x g
  by_cases h : ∃ p, 0 < f p
  · obtain ⟨p,hp⟩ := h
    obtain ⟨ε,he,hl⟩ := tiny_sq ((Fintype.card C:ℝ) + a * Fintype.card B) hp
    obtain ⟨L,hL,hh⟩ := vanish_off A hb hc hu x y he
    have hf : Continuous f := (energy_cont y).add (continuous_const.mul (energy_cont x))
    obtain ⟨g,hg,hmax⟩ := (hL.insert p).exists_isMaxOn (Set.insert_nonempty p L) hf.continuousOn
    refine ⟨g,fun q ↦ ?_⟩
    rcases hh q with ⟨r,hr,hx,hy⟩|⟨hx,hy⟩
    · rw [←hx,←hy]
      exact hmax (Set.mem_insert_of_mem p hr)
    have hq := add_le_add (energy_le hy) (mul_le_mul_of_nonneg_left (energy_le hx) ha)
    rw [add_mul,mul_assoc a] at hl
    exact (hq.trans hl.le).trans (hmax (Set.mem_insert p L))
  push_neg at h
  exact ⟨1,fun p ↦ (h p).trans (add_nonneg (energy_nonneg _ _) (mul_nonneg ha (energy_nonneg _ _)))⟩

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open scoped RealInnerProductSpace
variable {X : ClassicalSpace K n} {I B : Type} [Fintype I] [Fintype B]

theorem max_gradient {x : B → X.V} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (A : I → Mat K n) {q : Point K n}
    (hx : energy (gradient A x) q - a * energy x q ≤ ∑ i, flux x q (A i))
    (hy : energy (gradient A (gradient A x)) q - b * energy (gradient A x) q ≤
      ∑ i, flux (gradient A x) q (A i))
    (h : ∀ p, energy (gradient A x) p + (b+1)*energy x p ≤
      energy (gradient A x) q + (b+1)*energy x q) (p : Point K n) :
    energy (gradient A x) p ≤ ((b+1)*(a+1)) * energy x q := by
  have hn := evolution_nonpos x _ _ q h A
  have hg := energy_nonneg (gradient A (gradient A x)) q
  have hm := mul_le_mul_of_nonneg_left hx (show 0 ≤ b+1 by positivity)
  have hs := mul_nonneg (show 0 ≤ b+1 by positivity) (energy_nonneg x p)
  linarith only [hn,hg,hy,hm,h p,hs]

open FiniteSystem
theorem uniform_gradient (A : Axes X I) (hb : X.UniformBounds)
    {χ : Idelic K →* ℂˣ} (hc : Central X.V χ) (hu : ∀ z, ‖(χ z).val‖ = 1)
    {P : Type*} (f : B → P → X.V)
    (h : ∀ i, FiniteSystem.Preserves (diffOp X (A.skew i)) f) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, ∃ q : Point K n,
      ∀ i j g, ‖ev (diffOp X (A.dirs i) (f j t)) g‖^2 ≤ C * energy (fun j ↦ f j t) q := by
  obtain ⟨hf,hg⟩ := preserved_lap A h
  obtain ⟨a,ha,hx⟩ := flux_lower A.dirs f hf
  obtain ⟨b,hb',hy⟩ := flux_lower A.dirs _ hg
  refine ⟨(b+1)*(a+1),by positivity,?_⟩
  intro t
  let x := fun j ↦ f j t
  obtain ⟨q,hq⟩ := max_energy A hb hc hu x (gradient A.dirs x) (show 0 ≤ b+1 by positivity)
  refine ⟨q,fun i j p ↦ ?_⟩
  exact (energy_entry (gradient A.dirs x) p (i,j)).trans
    (max_gradient ha hb' A.dirs (hx t q) (hy t q) hq p)

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- SpAdmissibility
section



set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open scoped RealInnerProductSpace
variable {X : ClassicalSpace K n} {I B : Type} [Fintype I] [Fintype B]

theorem contract_zero {C e N s : ℝ} (hc : 0 ≤ C) (hs : 0 ≤ s)
    (h : C * N * e ^ 2 < 1) (he : s ≤ N * (e * Real.sqrt (C * s))^2) :
    s = 0 := by
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hc hs)] at he
  by_contra hn
  have hh := mul_lt_mul_of_pos_right h (lt_of_le_of_ne hs (Ne.symm hn))
  linarith only [hh,he]

theorem separate (A : Axes X I) (hb : X.UniformBounds)
    {χ : Idelic K →* ℂˣ} (hc : Central X.V χ) (hu : ∀ z, ‖(χ z).val‖ = 1)
    {P : Type*} (f : B → P → X.V)
    (h : ∀ i, FiniteSystem.Preserves (diffOp X (A.skew i)) f)
    (hf : ∀ᶠ d in 𝓝 (1 : FiniteGL K n), ∀ p i, ∀ g : Point K n,
      ev (f i p) (g.1, g.2 * d) = ev (f i p) g) :
    ∃ t : Finset (Point K n), ∀ p, (∀ i, ∀ z ∈ t, value (f i p).val z = 0) →
      ∀ i, f i p = 0 := by
  obtain ⟨C,hC,hg⟩ := uniform_gradient A hb hc hu f h
  obtain ⟨ε,he,hd⟩ := tiny_sq (C * Fintype.card B) zero_lt_one
  have helm := (near_id A he).prodMk_nhds hf
  let W := {w : Point K n | ∀ i p, ∀ R : ℝ, 0 ≤ R → BoundGrad A.dirs (f i p) R →
    ∀ g : Point K n, ‖ev (f i p) g - ev (f i p) (g*w)‖ ≤ ε * R}
  have hw : W ∈ 𝓝 1 := by
    filter_upwards [helm] with w hw
    intro i p R hR hr g
    have hq : ev (f i p) (g*w) = ev (f i p) (g.1*w.1,g.2) :=
      hw.2 p i (g.1*w.1,g.2)
    rw [hq]
    exact hw.1 _ _ hR hr g
  obtain ⟨t,ht⟩ := tests hw
  refine ⟨t,?_⟩
  intro p hz
  obtain ⟨q,hq⟩ := hg p
  let x := fun i ↦ f i p
  let R := Real.sqrt (C * energy x q)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have bound (i : B) (g : Point K n) : ‖ev (x i) g‖ ≤ ε * R := by
    have hm : BoundGrad A.dirs (x i) R := fun r d ↦ Real.le_sqrt_of_sq_le (hq r i d)
    exact ht (x i).val (X.discrete.left _ (x i).property) (X.discrete.cusp _ (x i).property)
      (scalar_norm hc hu (x i)) _ (fun d w h' ↦ h' i p R hR hm d) (hz i) g
  have heq := contract_zero hC.le (energy_nonneg x q) hd (energy_le fun i ↦ bound i q)
  intro i
  apply ev_ext
  intro g
  change ev (x i) g = 0
  have b := bound i g
  dsimp only [R] at b
  rw [heq,mul_zero,Real.sqrt_zero,mul_zero] at b
  exact norm_le_zero_iff.mp b

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open CompactMultiplicity
theorem sampled {k J V E P : Type u} {B : Type} [Field k] [Group J] [AddCommGroup V] [Module k V]
    [AddCommGroup E] [Module k E] [Fintype B]
    (atP : P → V →ₗ[k] k) (r : J → P → P) (b : J →* Module.End k E)
    (e : Basis B k E) (t : Finset P)
    (h : ∀ T : intertwiners atP r b, (∀ i, ∀ z ∈ t, atP z (T.val (e i)) = 0) →
      ∀ i, T.val (e i) = 0) : FiniteDimensional k (intertwiners atP r b) := by
  let F : (intertwiners atP r b) →ₗ[k] (B × ↥t → k) :=
    LinearMap.pi fun i ↦ (atP i.2.val).comp (evaluation atP r b (e i.1))
  refine FiniteDimensional.of_injective (V₂:=B × ↥t → k) F ?_
  apply (injective_iff_map_eq_zero _).mpr
  intro T ht
  apply Subtype.ext
  apply e.ext
  exact h T (fun i z hz ↦ congrFun ht (i,⟨z,hz⟩))

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open CompactFamily CompactMultiplicity
variable {E : Type u} [AddCommGroup E] [Module Coefficient.{u} E]
  {X : ClassicalSpace K n} {b : J K n →* Module.End Coefficient.{u} E}

set_option maxHeartbeats 1800000 in
theorem compact_types (X : ClassicalSpace K n)
    (ho : IsOpen (FiniteLevel.Basics K n : Set (FiniteGL K n)))
    (hb : X.UniformBounds) {χ : Idelic K →* ℂˣ} (hc : Central X.V χ)
    (hu : ∀ z, ‖(χ z).val‖ = 1) : CompactFamily.finiteAtType X := by
  obtain ⟨I,hi,⟨A⟩⟩ := axes X
  apply (CompactFamily.finiteAtType_iff X).mpr
  apply CompactFamily.simpleMultiplicity.isotypic X
  intro V _ _ _ _ ρ _ hρ
  let B := Fin (Module.finrank Coefficient.{u} V)
  let e : Basis B Coefficient.{u} V := Module.finBasis _ _
  obtain ⟨t,ht⟩ := separate A hb hc hu (columns X ρ e)
    (columns_preserved A ρ e) (fixed_level ho hρ e)
  exact sampled (atAdele X) (fun j g ↦ g * CompactFamily.inside j) ρ e t ht

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

theorem finite_at_type (X : ClassicalSpace K n)
    {χ : Idelic K →* ℂˣ} (hc : Central X.V χ) (hu : ∀ z, ‖(χ z).val‖ = 1) :
    CompactFamily.finiteAtType X :=
  compact_types X (CyclicForms.Journal.basic_open K n) (X.bounded_of_unitary hc hu) hc hu

theorem finiteness (X : ClassicalSpace K n) (_ : 1 < n) (_ : X.Smooth)
    (_ : X.UniformBounds) (_ : X.commonIdeal) (_ : X.arithmetic)
    (χ : Idelic K →* ℂˣ) (hc : Central X.V χ) (hu : ∀ z, ‖(χ z).val‖ = 1) :
    CompactFamily.finiteAtType X := finite_at_type X hc hu

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end




end


-- SpCompat
section

/-! # The remaining archimedean compatibilities for Theorem 1.3 -/
set_option Elab.async false
set_option autoImplicit false

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u v w
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory
open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity
open Unitarize


namespace ArchAtPlace
local notation "barC" => LocalType.Logarithm.bar
namespace HigherCharacters

variable (A : HigherCharacters.{u})
structure Compatibilities : Prop where
  real : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (hn : 1 < n) (X : IntegralSpace K n)
    (h : OnUnitarySpectrum X.read) (v : InfinitePlace K), v.IsReal → ∀ w,
      (∑ i, A.row hn X h v i (barC w)) = ∑ i, A.row hn X h v i w
  determinant : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (hn : 1 < n) (X : IntegralSpace K n)
    (ω : Idelic K →* ℂˣ) (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1)
    (v : InfinitePlace K) (w : ℂˣ), (ω (1,infiniteFactor (base v) w)).val =
      ∏ i, A.row hn X ⟨ω,h,hu⟩ v i w
  tensor : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (hn : 1 < n) (X Y : IntegralSpace K n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read) (χ : ClassChar K),
    IsUnitary χ → X.read.twist χ = Y.read → ∀ (v : InfinitePlace K) (w : ℂˣ),
      twistAt χ (base v) w * (∑ i, A.row hn X hx v i w) = ∑ i, A.row hn Y hy v i w
  places : ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {n : ℕ} (hn : 1 < n) (X : IntegralSpace K n) (Y : IntegralSpace L n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b),
    X.read.transport f hf = Y.read → ∀ (v : InfinitePlace L) (w : ℂˣ),
      (∑ i, A.oriented hn X hx ((base v).comp f.toAlgHom) i w) = ∑ i, A.row hn Y hy v i w


variable {A}
theorem Compatibilities.full (h : A.Compatibilities) : A.SpectrumLaws where
  finiteness X := Spectrum.finiteness X
  real := h.real
  determinant := h.determinant
  tensor := h.tensor
  places := h.places

theorem compatible_iff : A.Compatibilities ↔ A.SpectrumLaws :=
 ⟨Compatibilities.full,fun h ↦ ⟨h.real,h.determinant,h.tensor,h.places⟩⟩
end HigherCharacters
end ArchAtPlace
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- ACUnique
section


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 3500
noncomputable section
open scoped Classical ComplexConjugate
namespace BUFM.ArchCharacter
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType.Logarithm
open Finset
variable {n : ℕ}
/-! # The two infinitesimal characters determine a generic parameter in the open strip

Suppose x−y and a−b are integral, and both x+y and a+b have real
parts in (−1,1). On the common residue class the indicator of (a,b)
is a sum of two one-variable cuts. Use upper cuts if Re(a+b) ≥ 0
and lower cuts otherwise. This works with multiplicities.
-/
def Congr (x a : ℂ) := ∃ m : ℤ, x-a = m
def InStrip (a b : ℂ) := Congr a b ∧ -1 < a.re+b.re ∧ a.re+b.re < 1
def marks (P : Prop) : ℤ := if P then 1 else 0
def cut (u : ℝ) (a x : ℂ) := marks (Congr x a ∧
  (if 0 ≤ u then a.re ≤ x.re else x.re ≤ a.re))

theorem congr_pair {a b x y : ℂ} (h : Congr a b) (k : Congr x y) :
    Congr x a ↔ Congr y b := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨d+p-q,?_⟩
    push_cast
    linear_combination hd + hp - hq
  · rintro ⟨d,hd⟩
    refine ⟨d+q-p,?_⟩
    push_cast
    linear_combination hd + hq - hp

theorem cut_indices (x a : ℂ) (k : ℤ) (h : x-a = k) :
    (x = a ↔ k = 0) ∧ (a.re ≤ x.re ↔ 0 ≤ k) ∧ (x.re ≤ a.re ↔ k ≤ 0) := by
  have hd := congrArg Complex.re h
  rw [Complex.sub_re,Complex.intCast_re] at hd
  refine ⟨by rw [← sub_eq_zero, h, Int.cast_eq_zero],?_,?_⟩
  · rw [← sub_nonneg,hd, Int.cast_nonneg]
  · rw [← sub_nonpos,hd, Int.cast_nonpos]

theorem combi_cut {i j : ℤ} (h : -1 ≤ i+j) (k : i+j ≤ 0) :
    marks (i = 0 ∧ j = 0) + 1 = marks (0 ≤ i) + marks (0 ≤ j) := by
  unfold marks
  split_ifs <;> omega

end BUFM.ArchCharacter
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 3500
noncomputable section
open scoped Classical ComplexConjugate
namespace BUFM.ArchCharacter
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType.Logarithm
open Finset
variable {n : ℕ}
theorem cut_identity {a b x y : ℂ} (h : InStrip a b) (k : InStrip x y) :
    marks (x = a ∧ y = b) + marks (Congr x a) =
      cut (a.re+b.re) a x + cut (a.re+b.re) b y := by
  have hr := congr_pair h.1 k.1
  by_cases hx : Congr x a
  · have hy : Congr y b := hr.mp hx
    unfold cut
    rw [and_iff_right hx, and_iff_right hy, show marks (Congr x a) = 1 from if_pos hx]
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    obtain ⟨h1,h2,h3⟩ := cut_indices _ _ _ hi
    obtain ⟨k1,k2,k3⟩ := cut_indices _ _ _ hj
    have he : x.re+y.re = a.re+b.re + (i+j : ℤ) := by
      have u := congrArg Complex.re hi
      have v := congrArg Complex.re hj
      simp only [Complex.sub_re,Complex.intCast_re] at u v
      push_cast
      linarith
    rw [h1,k1]
    split_ifs with g
    · have h₁ : (-2:ℝ) < ((i+j : ℤ) : ℝ) := by linarith [h.2.2,k.2.1]
      have h₂ : ((i+j : ℤ) : ℝ) < 1 := by linarith [k.2.2]
      norm_cast at h₁ h₂
      rw [h2,k2]
      exact combi_cut (by omega) (by omega)
    · have h₁ : (-1:ℝ) < ((i+j : ℤ) : ℝ) := by linarith [k.2.1]
      have h₂ : ((i+j : ℤ) : ℝ) < 2 := by linarith [h.2.1,k.2.2]
      norm_cast at h₁ h₂
      rw [h3,k3]
      simpa only [neg_eq_zero,neg_nonneg] using
        combi_cut (i:=-i) (j:=-j) (by omega) (by omega)
  · have hy := mt hr.mpr hx
    have hn : x ≠ a := fun e ↦ hx ⟨0,by rw [e,sub_self,Int.cast_zero]⟩
    simp [cut,marks,hx,hy,hn]

end BUFM.ArchCharacter
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 3500
noncomputable section
open scoped Classical ComplexConjugate
namespace BUFM.ArchCharacter
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType.Logarithm
open Finset
variable {n : ℕ}
def spectrum (x : Fin n → ℂ) := (univ : Finset (Fin n)).val.map x

theorem sum_eq {x y : Fin n → ℂ} (h : spectrum x = spectrum y) (f : ℂ → ℤ) :
    ∑ i, f (x i) = ∑ i, f (y i) := by
  have ht := congrArg (fun s ↦ (Multiset.map f s).sum) h
  simpa only [spectrum,Multiset.map_map,Function.comp_def,← Finset.sum_eq_multiset_sum] using ht

theorem multiplicities (x y : Fin n → ℂ) (h : ∀ i, InStrip (x i) (y i))
    {a b : ℂ} (k : InStrip a b) :
    (Fintype.card {i // (x i, y i) = (a,b)} : ℤ) + ∑ i, marks (Congr (x i) a) =
      (∑ i, cut (a.re+b.re) a (x i)) + ∑ i, cut (a.re+b.re) b (y i) := by
  have ht := Finset.sum_congr (s₁:=univ) rfl fun i _ ↦ cut_identity k (h i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at ht
  rw [← ht]
  congr 1
  simp only [marks,Fintype.card_subtype, Prod.mk.injEq]
  convert (Finset.sum_boole (α:=ℤ) (fun i ↦ x i = a ∧ y i = b) univ).symm using 1
  all_goals congr! 5

theorem matching {x y v w : Fin n → ℂ} (h : ∀ i, InStrip (x i) (y i))
    (k : ∀ i, InStrip (v i) (w i)) (hl : spectrum x = spectrum v)
    (hr : spectrum y = spectrum w) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, (v (e i),w (e i)) = (x i,y i) := by
  let f := fun i ↦ (x i, y i)
  let g := fun i ↦ (v i, w i)
  have ht (z) : Fintype.card {i // f i = z} = Fintype.card {i // g i = z} := by
    rcases z with ⟨a,b⟩
    by_cases hz : InStrip a b
    · have ht := multiplicities x y h hz
      rw [sum_eq hl (fun t ↦ marks (Congr t a)),sum_eq hl (cut _ _), sum_eq hr (cut _ _),
        ← multiplicities v w k hz] at ht
      exact Nat.cast_injective (R:=ℤ) (add_right_cancel ht)
    have none (i) : f i ≠ (a,b) := fun e ↦ hz (by
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact h i)
    have none' (i) : g i ≠ (a,b) := fun e ↦ hz (by
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact k i)
    simp [Fintype.card_subtype,none,none']
  let e := fun z ↦ Fintype.equivOfCardEq (ht z)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

end BUFM.ArchCharacter
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 3500
noncomputable section
open scoped Classical ComplexConjugate
namespace BUFM.ArchCharacter
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType.Logarithm
open Finset
variable {n : ℕ}
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType
abbrev Row (m : ℕ) := Fin m → Character

def parameter (a b : ℂ) (h : Congr a b) : Character :=
  ⟨complexChar a b h, continuous_character h⟩

theorem indices (a b : ℂ) (h : Congr a b) :
    (parameter a b h).first = a ∧ (parameter a b h).second = b :=
  Character.unique _ (fun z ↦ on_cover h z)

theorem determine {c d : Character} (h : c.first = d.first) (k : c.second = d.second) :
    c = d := by
  have ht : c.χ = d.χ := by
    rw [← c.formula, ← d.formula]
    congr 1
  cases c
  cases d
  congr

def regular (x : Row n) : Prop := ∀ i, InStrip (x i).first (x i).second

theorem match_characters {x y : Row n} (h : regular x) (k : regular y)
    (hl : spectrum (fun i ↦ (x i).first) = spectrum (fun i ↦ (y i).first))
    (hr : spectrum (fun i ↦ (x i).second) = spectrum (fun i ↦ (y i).second)) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, y (e i) = x i := by
  obtain ⟨e,he⟩ := matching (x:=fun i ↦ (x i).first) (y:=fun i ↦ (x i).second)
    (v:=fun i ↦ (y i).first) (w:=fun i ↦ (y i).second) h k hl hr
  exact ⟨e,fun i ↦ determine (Prod.mk.inj (he i)).1 (Prod.mk.inj (he i)).2⟩

open Polynomial
def spectralPolynomial (x : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i, (X - C (x i))

theorem spectralPolynomial_roots (x : Fin n → ℂ) :
    (spectralPolynomial x).roots = spectrum x := by
  rw [spectralPolynomial,Finset.prod_eq_multiset_prod]
  simpa only [spectrum,Multiset.map_map,Function.comp_def] using
    Polynomial.roots_multiset_prod_X_sub_C (spectrum x)

end BUFM.ArchCharacter
end


end
