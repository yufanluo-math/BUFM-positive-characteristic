import CoreBatch19159


-- KMLeftRight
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
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox Rankin.Scale Rankin.Pivot
scoped instance (priority:=5000) t2Ambient : T2Space (Ambient K n) := by
  change T2Space (Matrix (Ix.{u} n) (Ix.{u} n) (Adeles K))ˣ
  infer_instance
scoped instance leftHaar : (haar K n).IsHaarMeasure :=
  inferInstanceAs (Measure.haar (G:=Ambient K n)).IsHaarMeasure
scoped instance rightHaar : (haar K n).IsMulRightInvariant :=
  unimodular (stable_adelic K) (haar K n)
scoped instance rowHaar : (add K n).IsAddHaarMeasure :=
  inferInstanceAs (Measure.addHaar (G:=Row K n)).IsAddHaarMeasure

lemma level_cont : Continuous (level (K:=K) (n:=n)) := by
  apply log_cont _ move_cont
  have hc := (move_cont (I:=Ix.{u} n) (R:=Adeles K)).comp
    (((continuous_fst.inv : Continuous fun x : Ambient K n × Row K n ↦ x.1⁻¹)).prodMk
      continuous_snd)
  simpa only [Function.comp_def,move_inv] using hc

lemma level_compact (U : Subgroup (Ambient K n)) (hU : IsCompact (U:Set (Ambient K n)))
    (g : Ambient K n) (h : g ∈ U) : level g = 0 :=
  compact_zero level_cont level_add U hU g h

abbrev Gamma (K : Type u) [Field K] [NumberField K] (n : ℕ) := (diagonalEmbedding K n).range

scoped instance countableGamma : Countable (Gamma K n) := by
  letI : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  letI : Countable (Matrix (Ix.{u} n) (Ix.{u} n) K) := by
    change Countable (Ix.{u} n → Ix.{u} n → K)
    infer_instance
  letI : Countable (GL (Ix.{u} n) K) := Function.Injective.countable (f:=fun g : GL (Ix.{u} n) K ↦ g.val) (fun _ _ e ↦ Units.ext e)
  exact (Set.countable_range (diagonalEmbedding K n)).to_subtype

scoped instance discreteGamma : DiscreteTopology (Gamma K n) := by
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  let F (g : Gamma K n) := g.val.val - 1
  let V := Set.univ.pi (fun _ : Ix.{u} n ↦ Set.univ.pi (fun _ : Ix.{u} n ↦ small K))
  have hv : IsOpen V := isOpen_set_pi Set.finite_univ fun i _ ↦
    isOpen_set_pi Set.finite_univ fun j _ ↦ small_open K
  have hc : Continuous F := (Units.continuous_val.comp continuous_subtype_val).sub continuous_const
  have he : F ⁻¹' V = {1} := by
    ext g
    change F g ∈ V ↔ g = 1
    constructor
    · intro hg
      apply Subtype.ext
      obtain ⟨x,hx⟩ := g.property
      change diagonalEmbedding K n x = g.val at hx
      change g.val = 1
      rw [←hx]
      apply Units.ext
      apply Matrix.ext
      intro i j
      have hu : F g i j ∈ small K := hg i trivial j trivial
      unfold F at hu
      rw [←hx] at hu
      have hh : AdditiveBox.diag K ((x.val-1) i j) ∈ small K := by
        change (entire K).mapMatrix (x.val - 1) i j ∈ small K
        rw [map_sub,map_one]
        exact hu
      have hz := no_small hh
      rw [Matrix.sub_apply,sub_eq_zero] at hz
      change (entire K) (x.val i j) = (1:Matrix (Ix.{u} n) (Ix.{u} n) (Adeles K)) i j
      rw [hz,Matrix.one_apply,Matrix.one_apply]
      split <;> simp
    rintro rfl
    intro i _ j _
    change ((1:Matrix (Ix.{u} n) (Ix.{u} n) (Adeles K)) - 1) i j ∈ small K
    rw [sub_self,Matrix.zero_apply]
    exact small_zero K
  rw [←he]
  exact hv.preimage hc

theorem domainGamma (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : Set (Ambient K n), MeasurableSet D ∧ ∀ x : Ambient K n, ∃! g : Gamma K n,
      g.val*x ∈ D := by
  obtain ⟨D,_,hD,h⟩ := domain (Gamma K n) MeasurableSet.univ (fun _ ↦ ⟨1,trivial⟩)
  exact ⟨D,hD,h⟩




end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

end


-- KMVariation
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
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}

lemma fixed_finite (x : X.V) : ∀ᶠ k : FiniteGL K n in 𝓝 1, ∀ g : Point K n,
    ev x (g.1,g.2*k) = ev x g := by
  filter_upwards [(X.regular x.val x.property).1.smooth.eventually_eq 1] with k hk
  intro g
  have h : x.val g.1 (g.2*k) = x.val g.1 (g.2*1) := congrFun (congrFun hk g.1) g.2
  rw [mul_one] at h
  exact congrArg ULift.down h

lemma linear_path {Z : Type*} [NormedRing Z] [NormedAlgebra ℝ Z]
    (f : Z → ℂ) (g : Zˣ) (a : ℝ → Zˣ) (A : Z)
    (ha : ∀ t, (a t).val = g.val * (1+t • A)) (hn : A*A=0)
    (hf : ∀ d : Zˣ, ContDiffAt ℝ ∞ f d.val) (t : ℝ) :
    HasDerivAt (fun u ↦ f (a u).val) (dfield f A (a t).val) t := by
  have hd : HasDerivAt (fun u ↦ (a u).val) ((a t).val * A) t := by
    have h := (((hasDerivAt_id' t).smul_const A).const_add (1:Z)).const_mul g.val
    simp only [ha,mul_assoc,add_mul,one_mul,smul_mul_assoc,hn,smul_zero,add_zero]
    simpa only [one_smul] using h
  exact ((hf _).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd

lemma linear_derivative (x : X.V) (g : Point K n) (a : ℝ → Factor K n) (A : Mat K n)
    (ha : ∀ t, (a t).val = g.1.val * (1+t • A)) (hn : A*A=0) (t : ℝ) :
    HasDerivAt (fun u ↦ ev x (a u,g.2)) (ev (diffOp X A x) (a t,g.2)) t := by
  have he := linear_path (ambient x g.2) g.1 a A ha hn (chart x g.2) t
  change HasDerivAt (fun u ↦ ev x (a u, g.2)) (ev (operate X A x) (a t,g.2)) t
  rw [operate_ev]
  refine he.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
  exact (ambient_unit x _ _).symm

def UniformRate (X : ClassicalSpace K n) (P : ℝ → Point K n → Prop) (k : ℕ) : Prop :=
  ∀ x : X.V, ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ∀ p, P T p → ‖ev x p‖ * T^k ≤ C

variable {P : ℝ → Point K n → Prop} {k : ℕ}

lemma UniformRate.zero (hx : X.UniformBounds) : UniformRate X P 0 := by
  intro x
  obtain ⟨C,hC⟩ := hx x
  exact ⟨C,(norm_nonneg _).trans (hC 1),
    fun T _ p _ ↦ by rw [pow_zero,mul_one];exact hC p⟩

lemma UniformRate.derived (h : UniformRate X P k) (x : X.V) {C : Set (Mat K n)} (hC : IsCompact C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 0 < T → ∀ p, P T p → ∀ A : Mat K n, T • A ∈ C →
      ‖ev (diffOp X A x) p‖ * T^(k+1) ≤ D := by
  let b := Module.finBasis ℝ (Mat K n)
  choose c h0 hc using fun i ↦ h (diffOp X (b i) x)
  let f (A : Mat K n) := ∑ i, ‖b.coord i A‖ * c i
  have hf : Continuous f := continuous_finset_sum _ fun i _ ↦
    (b.coord i).continuous_of_finiteDimensional.norm.mul continuous_const
  obtain ⟨D,hD⟩ := hC.bddAbove_image hf.continuousOn
  refine ⟨max D 0,le_max_right _ _,fun T hT p hp A ha ↦ ?_⟩
  have he : ‖ev (diffOp X (T • A) x) p‖ = T * ‖ev (diffOp X A x) p‖ := by
    rw [map_smul,LinearMap.smul_apply]
    change ‖T • ev (diffOp X A x) p‖ = _
    rw [norm_smul,Real.norm_of_nonneg hT.le]
  rw [pow_succ,mul_comm (T^k),←mul_assoc,mul_comm _ T,←he]
  apply le_trans _ (le_max_left _ _)
  apply le_trans _ (show f (T • A) ≤ D from hD ⟨_,ha,rfl⟩)
  nth_rw 1 [← b.sum_repr (T • A)]
  rw [map_sum,LinearMap.sum_apply,ev_sum]
  apply le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hT.le _))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,LinearMap.smul_apply,Basis.coord_apply]
  change ‖(b.repr (T • A)) i • ev (diffOp X (b i) x) p‖ * T^k ≤ _
  rw [norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc i T hT p hp) (norm_nonneg _)

end Periodic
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
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
variable {P : ℝ → Point K n → Prop} {k : ℕ}

/-- A collapsed family of additive radicals. The paths may depend on the finite
level of the test vector. At every point the parameter T rescales the tangent
vectors into one compact subset. -/
def Collapse (X : ClassicalSpace K n) (P : ℝ → Point K n → Prop) : Prop :=
  ∀ x : X.V, ∃ C : Set (Mat K n), IsCompact C ∧ ∀ T : ℝ, 0 < T → ∀ g, P T g →
    ∃ s : Set (Ix.{u} n), s.Nonempty ∧ sᶜ.Nonempty ∧
      ∀ u : Point K n, Radical s u → ∃ (A : Mat K n) (a : ℝ → Factor K n),
      T • A ∈ C ∧ A*A = 0 ∧ (∀ t, (a t).val = g.1.val * (1+t • A)) ∧
      (∀ t, P T (a t,g.2)) ∧ ev x (a 1,g.2) = ev x (u*g)

lemma UniformRate.next (h : UniformRate X P k) (hc : Collapse X P) :
    UniformRate X P (k+1) := by
  intro x
  obtain ⟨C,hC,he⟩ := hc x
  obtain ⟨D,hD,hf⟩ := h.derived x hC
  refine ⟨D,hD,fun T hT g hg ↦ ?_⟩
  have ht : 0 < T^(k+1) := by positivity
  obtain ⟨s,hs,h',hu⟩ := he T hT g hg
  rw [←le_div_iff₀ ht]
  apply small_at_cusp (X.discrete.cusp _ x.property) hs h'
  intro u hsu
  obtain ⟨A,a,ha,hn,hv,hp,he⟩ := hu u hsu
  have hi : a 0 = g.1 := Units.ext (by rw [hv,zero_smul ℝ A,add_zero,mul_one])
  have hh := segment (linear_derivative x g a A hv hn)
    (fun t ↦ (le_div_iff₀ ht).mpr (hf T hT _ (hp t) A ha))
  rw [hi,he] at hh
  exact hh

theorem Collapse.rapid (h : Collapse X P) (hb : X.UniformBounds) (k : ℕ) :
    UniformRate X P k := by
  induction k with
  | zero => exact UniformRate.zero hb
  | succ k ih => exact ih.next h

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMRadical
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
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
variable (s : Set (Ix.{u} n))

abbrev ArchTable (K : Type u) [Field K] [NumberField K] := Table s (realRing K)

def radial (b : Factor K n) (y : ArchTable s K) : Mat K n :=
  (b⁻¹).val * (block s y * b.val)

lemma radial_mul (b : Factor K n) (y : ArchTable s K) :
    radial s b y * radial s b y = 0 := by
  unfold radial
  rw [mul_assoc,mul_assoc,←mul_assoc b.val,Units.mul_inv,one_mul,←mul_assoc (block s y),
    square,zero_mul,mul_zero]

lemma radial_smul (b : Factor K n) (y : ArchTable s K) (t : ℝ) :
    radial s b (fun i ↦ t • y i) = t • radial s b y := by
  have h : block s (fun i ↦ t • y i) = t • block s y := by
    apply Matrix.ext; intro i j
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ sᶜ <;>
      simp only [block,of_apply,smul_apply,dif_pos,dif_neg,hi,hj,↓reduceDIte] <;> (rw [Algebra.smul_def,mul_zero])
  unfold radial
  rw [h]
  erw [Matrix.smul_mul t (block s y) b.val, Matrix.mul_smul _ t (block s y * b.val)]

lemma radial_line (b : Factor K n) (y : ArchTable s K) (t : ℝ) :
    (b⁻¹ * fill s (fun i ↦ t • y i) * b).val = 1 + t • radial s b y := by
  rw [←radial_smul]
  change (b⁻¹).val * (1 + block s (fun i ↦ t • y i)) * b.val = _
  rw [mul_assoc,add_mul,one_mul,mul_add,Units.inv_mul]
  rfl

lemma radial_compact {C : Set (Point K n)} (hc : IsCompact C) (L : ℝ) :
    ∃ D : Set (Mat K n), IsCompact D ∧ ∀ g ∈ C, ∀ y : ArchTable s K, (∀ i, ‖y i‖ ≤ L) →
      radial s g.1 y ∈ D := by
  let B := {y : ArchTable s K | ∀ i, y i ∈ Metric.closedBall 0 L}
  have hb : IsCompact B := isCompact_pi_infinite fun _ ↦ isCompact_closedBall _ _
  let f : (Point K n) × ArchTable s K → Mat K n := fun z ↦ radial s z.1.1 z.2
  have h : Continuous f := by
    have hu : Continuous (fun z : (Point K n) × ArchTable s K ↦ z.1.1) :=
      continuous_fst.fst
    apply (Units.continuous_val.comp hu.inv).mul
    apply Continuous.mul _ (Units.continuous_val.comp hu)
    apply continuous_matrix
    intro i j
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ sᶜ <;>
      simp only [block,of_apply,dif_pos,dif_neg,hi,hj,↓reduceDIte] <;>
      first | exact continuous_const | exact (continuous_apply _).comp continuous_snd
  refine ⟨_,(hc.prod hb).image h,fun g hg y hy ↦ ⟨(g,y),⟨hg,?_⟩,rfl⟩⟩
  show ∀ i, y i ∈ Metric.closedBall 0 L
  simpa only [Metric.mem_closedBall,dist_zero_right] using hy

end Periodic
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
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
variable (s : Set (Ix.{u} n)) (g : Point K n)

def pure (y : Points s K) (t : ℝ) : Points s K := fun i ↦ (t • (y i).1,0)

lemma conjugate_push (z y : Points s K) :
    push s y * (push s z * g) =
    push s z * g * ((frame g,g.2)⁻¹ * push s (shrink s g y) * (frame g,g.2)) := by
  let B : Point K n := (frame g,g.2)
  let D : Point K n := (scales g,1)
  have e : D * B = g := Prod.ext (mul_inv_cancel_left _ _) (one_mul _)
  have h : push s y * g = g * (B⁻¹ * push s (shrink s g y) * B) := by
    conv => lhs; rhs; rw [←e]
    rw [←mul_assoc,shrink_eq]
    conv => rhs; lhs; rw [←e]
    simp only [mul_assoc,mul_inv_cancel_left]; rfl
  rw [←mul_assoc,←StandardRadical.plus,add_comm,StandardRadical.plus,mul_assoc,h,←mul_assoc]

def tangent (y : Points s K) : ArchTable s K := fun i ↦ (shrink s g y i).1

lemma tangent_bound {T : ℝ} (ht : 0 < T) (hg : Large s g T)
    (y : Points s K) (i : Grid s) :
    ‖T • tangent s g y i‖ ≤ ‖(y i).1‖ := by
  have h1 := size_pos g i.1.val
  have h2 := size_pos g i.2.val
  have h := hg _ i.1.property _ i.2.property
  have h' : T * (size g i.2.val / size g i.1.val) < 1 := by
    rw [←mul_div_assoc,div_lt_iff₀ h1,one_mul]; exact h
  change ‖T • ((size g i.2.val / size g i.1.val) • (y i).1)‖ ≤ _
  erw [←mul_smul T (size g i.2.val / size g i.1.val) (y i).1, norm_smul (T * (size g i.2.val / size g i.1.val)) (y i).1,
    Real.norm_of_nonneg (mul_pos ht (div_pos h2 h1)).le]
  exact mul_le_of_le_one_left (norm_nonneg _) h'.le

lemma push_pure (z y : Points s K) (t : ℝ) :
    (push s (pure s y t) * (push s z * g)).1.val =
      (push s z * g).1.val * (1 + t • radial s (frame g) (tangent s g y)) := by
  have h : (push s (shrink s g (pure s y t))).1 =
      fill s (fun i ↦ t • tangent s g y i) := by
    apply congrArg (fill s)
    funext i
    exact smul_comm _ _ _
  rw [conjugate_push,←radial_line,←h]
  rfl

lemma push_pure_fin (z y : Points s K) (t : ℝ) :
    (push s (pure s y t) * (push s z * g)).2 = (push s z * g).2 := by
  have h : (push s (pure s y t)).2 = 1 := by
    have he := StandardRadical.plus s (0 : Points s K) 0
    rw [zero_add] at he
    have h0 : push s (0 : Points s K) = 1 := mul_left_cancel (he.symm.trans (mul_one _).symm)
    exact congrArg Prod.snd h0
  rw [Prod.snd_mul,h,one_mul]

end Periodic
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
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
variable (s : Set (Ix.{u} n))

lemma finite_eval (x : X.V) :
    ∃ V ∈ 𝓝 (0 : FiniteRing K), ∀ g : Point K n, Reduced g →
      ∀ z y : Points s K, (∀ i, (y i).2 ∈ V) →
        ev x ((push s y * (push s z * g)).1,(push s z * g).2) =
          ev x (push s y * (push s z * g)) := by
  obtain ⟨B,hb,hg⟩ := compact_finite_part K n
  obtain ⟨U,hu,hw⟩ := tube hb (show {k | ∀ p : Point K n, ev x (p.1,p.2*k) = ev x p} ∈ 𝓝 1
    from fixed_finite x)
  have hU : (Prod.snd ⁻¹' U : Set (Point K n)) ∈ 𝓝 1 := continuous_snd.continuousAt hu
  obtain ⟨δ,hδ,V,hv,hp⟩ := near_zero s hU
  refine ⟨V,hv,fun g h z y hy ↦ ?_⟩
  let y' : Points s K := fun i ↦ (0,(y i).2)
  have ha : (push s (shrink s g y)).2 ∈ U := by
    change push s y' ∈ Prod.snd ⁻¹' U
    apply hp; intro i; exact ⟨(norm_zero (E:=realRing K)).trans_lt hδ,hy i⟩
  have hw' := hw g.2 (hg g h) _ ha
  rw [conjugate_push]
  exact (hw' (_, (push s z * g).2)).symm

lemma adjust_pure (x : X.V) :
    ∃ L : ℝ, 0 < L ∧ ∀ g : Point K n, Reduced g →
      ∀ z : Points s K, ∀ u : Point K n, Radical s u → ∃ y : Points s K, (∀ i, ‖(y i).1‖ < L) ∧
      ev x ((push s (pure s y 1) * (push s z * g)).1,(push s z * g).2) = ev x (u*(push s z*g)) := by
  obtain ⟨V,hv,hp⟩ := finite_eval s x
  obtain ⟨L,hL,ha⟩ := adjust hv
  refine ⟨L,hL,fun g hg z u hu ↦ ?_⟩
  let a := coordinatesOf s u
  choose b hb using fun i ↦ ha (a i)
  let y := VectorQuotient.diagonal (AdditiveBox.diag K) (Grid s) b + a
  refine ⟨y,fun i ↦ (hb i).1,?_⟩
  have h1 : (push s (pure s y 1)).1 = (push s y).1 := by
    apply congrArg (fill s)
    funext i
    exact one_smul ℝ (y i).1
  rw [Prod.fst_mul,h1,←Prod.fst_mul,hp g hg z y (fun i ↦ (hb i).2)]
  have hh : push s y = rational (fill s b) * u := by
    unfold y a
    rw [StandardRadical.plus,rational_push,recovers _ _ hu]
  rw [hh,mul_assoc]
  exact congrArg ULift.down (X.discrete.left _ x.property (fill s b) (u*(push s z*g)))

end Periodic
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
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
def separated (T : ℝ) (p : Point K n) : Prop :=
  ∃ s : Set (Ix.{u} n), s.Nonempty ∧ sᶜ.Nonempty ∧
    ∃ g : Point K n, Reduced g ∧ Large s g T ∧ ∃ z : Points s K, p = push s z * g

theorem collapse (X : ClassicalSpace K n) : Collapse X separated := by
  intro x
  obtain ⟨B,hB,hb⟩ := standard_box K n
  choose L hL hl using fun s : Set (Ix.{u} n) ↦ adjust_pure s x
  choose C hC hc using fun s ↦ radial_compact s hB (L s)
  refine ⟨_,isCompact_iUnion hC,?_⟩
  rintro T ht p ⟨s,hs,hs',g,hg,ha,z,rfl⟩
  refine ⟨s,hs,hs',fun u hu ↦ ?_⟩
  obtain ⟨y,hy,he⟩ := hl s g hg z u hu
  refine ⟨radial s (frame g) (tangent s g y),fun t ↦ (push s (pure s y t) * (push s z * g)).1,
    Set.mem_iUnion.mpr ⟨s,?_⟩,radial_mul s _ _,push_pure s g z y,?_,he⟩
  · rw [←radial_smul]
    exact hc s _ (hb _ hg) _ (fun i ↦ (tangent_bound s g ht ha y i).trans (hy i).le)
  · intro t
    refine ⟨s,hs,hs',g,hg,ha,pure s y t+z,?_⟩
    rw [StandardRadical.plus,mul_assoc,←push_pure_fin s g z y t]

theorem separated_bound (h : X.UniformBounds) (k : ℕ) (x : X.V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ∀ g : Point K n, Reduced g →
      ∀ s : Set (Ix.{u} n), s.Nonempty → sᶜ.Nonempty → Large s g T →
      ‖ev x g‖ * T^k ≤ C := by
  obtain ⟨C,hC,hc⟩ := (collapse X).rapid h k x
  refine ⟨C,hC,fun T ht g hg s hs hs' ha ↦ hc T ht g ⟨s,hs,hs',g,hg,ha,0,?_⟩⟩
  have he := StandardRadical.plus s (0 : Points s K) 0
  rw [zero_add] at he
  have h0 : push s (0 : Points s K) = 1 := mul_left_cancel (he.symm.trans (mul_one _).symm)
  rw [h0,one_mul]

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMStretch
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
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale MeasureTheory.Measure
open scoped NNReal ENNReal

def archdim (K : Type u) [Field K] [NumberField K] : ℕ := Module.finrank ℝ (realRing K)
lemma archdim_pos (K : Type u) [Field K] [NumberField K] : 0 < archdim K := Module.finrank_pos

def atScale (K : Type u) [Field K] [NumberField K] {r : ℝ} (hr : 0 < r) : (Adeles K)ˣ :=
  ⟨(algebraMap ℝ (realRing K) r, 1), (algebraMap ℝ (realRing K) r⁻¹, 1),
    Prod.ext (by rw [Prod.fst_mul,←map_mul,mul_inv_cancel₀ hr.ne',map_one];rfl) (one_mul _),
    Prod.ext (by rw [Prod.fst_mul,←map_mul,inv_mul_cancel₀ hr.ne',map_one];rfl) (one_mul _)⟩

lemma level_atScale (K : Type u) [Field K] [NumberField K] {r : ℝ} (hr : 0 < r) :
    logShift (scaleUnit (atScale K hr)) = -((archdim K:ℝ)*Real.log r) := by
  let μ : Measure (realRing K) := addHaar
  let ν : Measure (FiniteRing K) := addHaar
  obtain ⟨U,hU,hu⟩ := exists_compact_mem_nhds (0:realRing K)
  obtain ⟨V,hV,hv⟩ := exists_compact_mem_nhds (0:FiniteRing K)
  let c := (r ^ archdim K)⁻¹
  have hc : 0 < c := by unfold c; positivity
  let d : ℝ≥0 := ⟨c,hc.le⟩
  have hd : (d : ℝ≥0∞) = ENNReal.ofReal c := by rw [ENNReal.ofReal_eq_coe_nnreal hc.le]
  have h : Rankin.Scale.stretch (scaleUnit (atScale K hr)) = d := by
    apply from_set _ (μ.prod ν) (hU.prod hV).measurableSet
      (measure_pos_of_mem_nhds _ (prod_mem_nhds hu hv)).ne' (hU.prod hV).measure_ne_top
    have e : scaleUnit (atScale K hr) ⁻¹' (U ×ˢ V) = ((fun x ↦ r • x) ⁻¹' U) ×ˢ V := by
      ext x
      change x.1 * algebraMap ℝ (realRing K) r ∈ U ∧ x.2 * 1 ∈ V ↔ r • x.1 ∈ U ∧ x.2 ∈ V
      rw [Algebra.smul_def,mul_one,mul_comm]
    rw [e,prod_prod,prod_prod,←map_apply (measurable_const.smul measurable_id') hU.measurableSet]
    erw [map_addHaar_smul μ hr.ne', Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,hd,
      smul_eq_mul,abs_of_pos hc,mul_assoc]
  rw [logShift,h]
  change Real.log (r ^ archdim K)⁻¹ = _
  rw [Real.log_inv,Real.log_pow]

def depth (p : Point K n) : ℝ := level ((split K n).symm p)
lemma depth_cont : Continuous (depth (K:=K) (n:=n)) :=
  level_cont.comp (split K n).symm.continuous

lemma depth_mul (p q : Point K n) : depth (p*q) = depth p + depth q := by
  unfold depth; rw [map_mul,level_add]

lemma depth_rational (P : GL (Ix.{u} n) K) : depth (rational P) = 0 := by
  unfold depth; rw [←split_rational,ContinuousMulEquiv.symm_apply_apply,level_rational]
 
lemma depth_dilate (d : Ix.{u} n → ℝ) (hd : ∀ i, 0 < d i) :
    depth (dilate K d hd,1) = -((archdim K:ℝ) * ∑ i, Real.log (d i)) := by
  let g := (split K n).symm (dilate K d hd,1)
  have h : g.val = Matrix.diagonal (fun i ↦ (atScale K (hd i)).val) := by
    apply Matrix.ext; intro i j
    change ((Matrix.diagonal (fun i ↦ algebraMap ℝ (realRing K) (d i))) i j,
      (1 : Matrix (Ix.{u} n) (Ix.{u} n) (FiniteRing K)) i j) = _
    by_cases e : i=j
    · subst j; rw [diagonal_apply_eq,diagonal_apply_eq,Matrix.one_apply_eq];rfl
    rw [diagonal_apply_ne _ e,diagonal_apply_ne _ e,Matrix.one_apply_ne e];rfl
  have hs : depth (dilate K d hd,1) = ∑ i, logShift (scaleUnit (atScale K (hd i))) := by
    apply coords
    intro x i
    change (x ᵥ* g.val) i = _
    rw [h,vecMul_diagonal];rfl
  simp only [hs,level_atScale,Finset.sum_neg_distrib,Finset.mul_sum]

end Periodic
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
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
def dimRow (K : Type u) [Field K] [NumberField K] (n : ℕ) := n * archdim K
def slope (K : Type u) [Field K] [NumberField K] (n : ℕ) := dimRow K n * n
lemma dimRow_pos (K : Type u) [Field K] [NumberField K] (hn : 0 < n) :
    0 < dimRow K n := Nat.mul_pos hn (archdim_pos K)
lemma slope_pos (K : Type u) [Field K] [NumberField K] (hn : 0 < n) :
    0 < slope K n := Nat.mul_pos (dimRow_pos K hn) hn

lemma mean_range {T : ℝ} (ht : 0 ≤ T) (g : Point K n)
    (h : ∀ s : Set (Ix.{u} n), s.Nonempty → sᶜ.Nonempty → Large s g (Real.exp T) → False)
    (i : Ix.{u} n) :
    |n * Real.log (size g i) - ∑ j, Real.log (size g j)| ≤ (n:ℝ)*n*T := by
  obtain ⟨m,hm,he⟩ := growth_cut (size_pos g) (Real.one_le_exp ht) h
  have h1 (j : Ix.{u} n) : Real.log m ≤ Real.log (size g j) :=
    Real.log_le_log hm (he j).1
  have h2 (j : Ix.{u} n) : Real.log (size g j) ≤ n*T + Real.log m := by
    have hh := Real.log_le_log (size_pos g j) (he j).2
    rw [Real.log_mul (by positivity) hm.ne',Real.log_pow,Real.log_exp,Fintype.card_ulift,
      Fintype.card_fin] at hh
    exact hh
  have e : ∑ _j : Ix.{u} n, Real.log (size g i) = n * Real.log (size g i) := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_ulift,Fintype.card_fin,nsmul_eq_mul]
  rw [←e,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g:=fun _ : Ix.{u} n ↦ (n:ℝ)*T) (fun j _ ↦ abs_sub_le_iff.mpr
      ⟨by dsimp; linarith only [h1 j,h2 i],by dsimp; linarith only [h1 i,h2 j]⟩)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_ulift,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

lemma affine (g : Point K n) :
    depth g = depth (frame g,g.2) - (archdim K:ℝ) * ∑ i, Real.log (size g i) := by
  have h : (scales g, (1:FiniteGL K n)) * (frame g,g.2) = g :=
    Prod.ext (mul_inv_cancel_left _ _) (one_mul _)
  conv_lhs => rw [←h,depth_mul,scales,depth_dilate]
  rw [add_comm,sub_eq_add_neg]

theorem mean_bound (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T, 0 ≤ T → ∀ g : Point K n, Reduced g →
    (∀ s : Set (Ix.{u} n), s.Nonempty → sᶜ.Nonempty → Large s g (Real.exp T) → False) →
    ∀ i : Ix.{u} n, |dimRow K n * Real.log (size g i) + depth g| ≤ D + slope K n * T := by
  obtain ⟨B,hB,hb⟩ := standard_box K n
  obtain ⟨D,hD⟩ := hB.bddAbove_image depth_cont.abs.continuousOn
  refine ⟨max D 0,le_max_right _ _,fun T ht g hg h i ↦ ?_⟩
  have he := hD (Set.mem_image_of_mem _ (hb g hg))
  have h' : |depth (frame g,g.2)| ≤ max D 0 := he.trans (le_max_left _ _)
  have eq : dimRow K n * Real.log (size g i) + depth g = depth (frame g,g.2) +
      (archdim K:ℝ) * (n * Real.log (size g i) - ∑ j, Real.log (size g j)) := by
    rw [affine g,dimRow,Nat.cast_mul];ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add h' ?_)
  rw [abs_mul, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left (mean_range ht g h i) (Nat.cast_nonneg _)).trans ?_
  unfold slope dimRow; push_cast; exact le_of_eq (by ring)

end Periodic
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
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Real

/-- Absolute rapid decay in any single reduced logarithmic row deviation
from the negative mean modulus. This form is uniform in the determinant. -/
theorem rapid_row (hx : X.UniformBounds) (x : X.V) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Point K n, Reduced g → ∀ i : Ix.{u} n,
      ‖ev x g‖ * Real.exp (k * |dimRow K n * Real.log (size g i) + depth g|) ≤ C := by
  obtain ⟨D,hD,hd⟩ := mean_bound K n
  obtain ⟨C,hC,hc⟩ := separated_bound hx (k * (slope K n + 1)) x
  refine ⟨max C (supNorm x.val) * Real.exp (k * D),
    mul_nonneg (hC.trans (le_max_left _ _)) (Real.exp_pos _).le,fun g hg i ↦ ?_⟩
  let r := |dimRow K n * Real.log (size g i) + depth g|
  by_cases hr : r ≤ D
  · exact mul_le_mul ((sup_bound hx x g).trans (le_max_right _ _))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)))
      (Real.exp_pos _).le ((norm_nonneg _).trans ((sup_bound hx x g).trans (le_max_right _ _)))
  let T := (r-D)/((slope K n:ℝ)+1)
  have ht : 0 < T := div_pos (sub_pos.mpr (lt_of_not_ge hr)) (by positivity)
  have e : r = D + ((slope K n:ℝ)+1) * T := by
    dsimp only [T]
    rw [mul_div_cancel₀ _ (by positivity : (slope K n:ℝ)+1 ≠ 0),add_sub_cancel]
  have hs : ∃ s : Set (Ix.{u} n), s.Nonempty ∧ sᶜ.Nonempty ∧ Large s g (Real.exp T) := by
    by_contra! h
    have hu : r ≤ D + slope K n * T := hd T ht.le g hg (fun s h1 h2 ↦ h s h1 h2) i
    linarith only [hu,e,ht]
  obtain ⟨s,hs,h',hl⟩ := hs
  have h := (hc _ (Real.exp_pos T) g hg s hs h' hl).trans (le_max_left _ (supNorm x.val))
  change ‖ev x g‖ * Real.exp (k * r) ≤ _
  have em : (k:ℝ) * r = ((k * (slope K n + 1):ℕ):ℝ) * T + k * D := by
    rw [e];push_cast;ring
  rw [em,Real.exp_add,Real.exp_nat_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

def logHeight (g : Point K n) := ‖fun i ↦ Real.log (size g i)‖

lemma logHeight_bound (g : Point K n) (i : Ix.{u} n) :
    |Real.log (size g i)| ≤ logHeight g := by
  rw [←Real.norm_eq_abs]
  exact norm_le_pi_norm (fun j ↦ Real.log (size g j)) i

lemma logHeight_nonneg (g : Point K n) : 0 ≤ logHeight g := norm_nonneg _

theorem rapid_compact (hn : 0 < n) (hx : X.UniformBounds) (x : X.V) (k : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Point K n, Reduced g → |depth g| ≤ B →
      ‖ev x g‖ * Real.exp (k * logHeight g) ≤ C := by
  obtain ⟨C,hC,hc⟩ := rapid_row hx x k
  refine ⟨C * Real.exp (k*B),mul_nonneg hC (Real.exp_pos _).le,fun g hg hb ↦ ?_⟩
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,hn⟩⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |Real.log (size g j)|)
    Finset.univ_nonempty
  have he : logHeight g ≤ |dimRow K n * Real.log (size g i) + depth g| + B := by
    have h' : logHeight g ≤ |Real.log (size g i)| := by
      apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
      exact fun j ↦ (Real.norm_eq_abs _).trans_le (hi j (Finset.mem_univ _))
    have h1 : (1:ℝ) ≤ dimRow K n := by exact_mod_cast dimRow_pos K hn
    refine (h'.trans (le_mul_of_one_le_left (abs_nonneg _) h1)).trans ?_
    conv_lhs => rw [←Nat.abs_cast (dimRow K n),←abs_mul]
    exact (abs_sub (dimRow K n * Real.log (size g i) + depth g) (depth g) |>.trans
      (add_le_add le_rfl hb)) |>.trans' (by rw [add_sub_cancel_right])
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k))) (norm_nonneg _)).trans ?_
  rw [mul_add,Real.exp_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc g hg i) (Real.exp_pos _).le

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMPinned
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
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
/-- This applies to every matrix occurring in a mixed-rank projected period,
including all its translates by the projecting radical. -/
def Pins (g : Point K n) (j : Ix.{u} n) : Prop :=
  (∀ i, g.1.val i j = (1:Mat K n) i j) ∧
  (∀ i, g.2.val i j = (1:Matrix (Ix.{u} n) (Ix.{u} n) (FiniteRing K)) i j)

lemma pins_large {g : Point K n} {j : Ix.{u} n} (h : Pins g j)
    {P : GL (Ix.{u} n) K} (hg : Reduced (rational P * g)) : ∃ i, 1 ≤ size (rational P * g) i := by
  have h1 (i) : (rational P * g).1.val i j = original K (P.val i j) := by
    change ((rational P).1.val * g.1.val) i j = _
    rw [Matrix.mul_apply]
    simp only [h.1,←Matrix.mul_apply,mul_one];rfl
  have h2 (i) : (rational P * g).2.val i j = adele K (P.val i j) := by
    change ((rational P).2.val * g.2.val) i j = _
    rw [Matrix.mul_apply]
    simp only [h.2,←Matrix.mul_apply,mul_one];rfl
  by_contra! ha
  have hp (i) : P.val i j = 0 := by
    apply no_small
    refine ⟨fun σ ↦ ?_,?_⟩
    · change ‖(original K (P.val i j)).val σ‖ < 1
      rw [←h1]
      exact (norm_le_pi_norm _ σ).trans_lt ((norm_le_pi_norm _ j).trans_lt (ha i))
    · change adele K (P.val i j) ∈ Set.range (inclusion K)
      rw [←h2]
      exact integral_range _ (hg.integral i j)
  have he : ((P⁻¹).val * P.val) j j = 1 := by rw [Units.inv_mul,Matrix.one_apply_eq]
  simp only [Matrix.mul_apply,hp,mul_zero,Finset.sum_const_zero,zero_ne_one] at he

theorem rapid_pin (hx : X.UniformBounds) (x : X.V) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Point K n, ∀ j : Ix.{u} n, Pins g j →
      ‖ev x g‖ * Real.exp (k * depth g) ≤ C := by
  obtain ⟨C,hC,hc⟩ := rapid_row hx x k
  refine ⟨C,hC,fun g j h ↦ ?_⟩
  obtain ⟨P,hp⟩ := Spectrum.reduce g
  obtain ⟨i,hi⟩ := pins_large h hp
  have h' := hc _ hp i
  rw [depth_mul,depth_rational,zero_add,ev,X.discrete.left _ x.property] at h'
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))) (norm_nonneg _)) h'
  exact le_trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hi)))
    (le_abs_self _)

end Periodic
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
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
lemma size_cont (i : Ix.{u} n) : Continuous (fun g : Point K n ↦ size g i) := by
  have h : Continuous (fun g : Point K n ↦ g.1.val) := Units.continuous_val.comp continuous_fst
  exact ((continuous_apply i).comp h).norm

lemma logHeight_cont : Continuous (logHeight (K:=K) (n:=n)) :=
  (continuous_pi fun i ↦ (size_cont i).log (fun g ↦ (size_pos g i).ne')).norm

lemma closed_reduced (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    IsClosed {g : Point K n | Reduced g} := by
  have hi : IsClosed {g : Point K n | Integral g} := by
    unfold Integral
    simp only [Set.setOf_forall]
    have h : Continuous (fun g : Point K n ↦ g.2.val) := Units.continuous_val.comp continuous_snd
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      (compact_int K).isClosed.preimage ((continuous_apply j).comp
        ((continuous_apply i).comp h))
  let U (c : Ix.{u} n → K) := {g : Point K n | ∀ j, finRow g c j ∈ O K}
  let W (c : Ix.{u} n → K) :=
    {g : Point K n | ∀ i, c i ≠ 0 → size g i ≤ ‖archRow g c‖}
  have hu (c) : IsOpen (U c) := by
    unfold U; rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j ↦ (open_int K).preimage
      ((continuous_apply j).comp (continuous_const.matrix_vecMul
        (Units.continuous_val.comp continuous_snd)))
  have hw (c) : IsClosed (W c) := by
    unfold W; simp only [Set.setOf_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_le (size_cont _) (continuous_const.matrix_vecMul
        (Units.continuous_val.comp continuous_fst)).norm
  have e : {g : Point K n | Reduced g} =
      {g : Point K n | Integral g} ∩ ⋂ c, ((U c)ᶜ ∪ W c) := by
    ext g
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_union,
      Set.mem_compl_iff,←imp_iff_not_or]
    exact ⟨fun h ↦ ⟨h.integral,h.lower⟩,fun h ↦ ⟨h.1,h.2⟩⟩
  exact e.symm ▸ hi.inter (isClosed_iInter fun c ↦ (hu c).isClosed_compl.union (hw c))

theorem reduced_domain (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : Set (Ambient K n), D ⊆ {g | Reduced (split K n g)} ∧ MeasurableSet D ∧
      ∀ x : Ambient K n, ∃! g : Gamma K n, g.val*x ∈ D := by
  apply Rankin.Scale.domain (Gamma K n) ((closed_reduced K n).preimage
    (split K n).continuous).measurableSet
  intro g
  obtain ⟨P,hp⟩ := Spectrum.reduce (split K n g)
  refine ⟨⟨diagonalEmbedding K n P,P,rfl⟩,?_⟩
  change Reduced (split K n (diagonalEmbedding K n P * g))
  rw [map_mul,split_rational]
  exact hp

end Periodic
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
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Real
open scoped ENNReal

abbrev Labels (n m : ℕ) := Ix.{u} n → Set.Icc (-(m:ℤ)) (m:ℤ)
def box (K : Type u) [Field K] [NumberField K] (n m : ℕ) :=
  {g : Ambient K n | Reduced (split K n g) ∧ logHeight (split K n g) ≤ m}

lemma round (g : Point K n) {m : ℕ} (h : logHeight g ≤ m) :
    ∃ a : Labels.{u} n m, ∃ d : Ix.{u} n → ℝ, ∃ hd : ∀ i, 0 < d i,
      (∀ i, 1 ≤ d i ∧ d i ≤ Real.exp 1) ∧
      (dilate K (fun i ↦ Real.exp (a i).val) (fun _ ↦ Real.exp_pos _), (1:FiniteGL K n)) *
        (dilate K d hd,1) = (scales g,1) := by
  have hh (i) : ⌊Real.log (size g i)⌋ ∈ Set.Icc (-(m:ℤ)) (m:ℤ) := by
    have ha := abs_le.mp ((logHeight_bound g i).trans h)
    exact ⟨Int.le_floor.mpr (by push_cast; exact ha.1),
      by exact_mod_cast (Int.floor_le _).trans ha.2⟩
  let a : Labels.{u} n m := fun i ↦ ⟨_,hh i⟩
  let d (i : Ix.{u} n) := size g i / Real.exp (a i).val
  have hd (i) : 0 < d i := div_pos (size_pos g _) (Real.exp_pos _)
  refine ⟨a,d,hd,fun i ↦ ?_,Prod.ext (Units.ext ?_) (one_mul _)⟩
  · refine ⟨(one_le_div (Real.exp_pos _)).mpr
      ((Real.le_log_iff_exp_le (size_pos g i)).mp (Int.floor_le _)),?_⟩
    unfold d
    rw [div_le_iff₀ (Real.exp_pos _),mul_comm,←Real.exp_add,←Real.log_le_iff_le_exp (size_pos g _)]
    exact (Int.lt_floor_add_one _).le
  · change Matrix.diagonal (fun i ↦ algebraMap ℝ (realRing K) (Real.exp (a i).val)) *
      Matrix.diagonal (fun i ↦ algebraMap ℝ (realRing K) (d i)) =
      Matrix.diagonal (fun i ↦ algebraMap ℝ (realRing K) (size g i))
    rw [diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i; dsimp only [d]
    rw [←map_mul,mul_div_cancel₀ _ (Real.exp_pos _).ne']

lemma box_cover (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : Set (Ambient K n), IsCompact C ∧ ∀ m, ∃ f : Labels.{u} n m → Ambient K n,
      box K n m ⊆ ⋃ a, (fun x ↦ f a * x) '' C := by
  obtain ⟨B,hB,hb⟩ := standard_box K n
  obtain ⟨A,hA,ha⟩ := compact_dilate K n (Real.exp 1)
  let e := (split K n).symm
  refine ⟨e '' (A*B),(hA.mul hB).image e.continuous,fun m ↦ ?_⟩
  let R : Labels.{u} n m → Point K n := fun a ↦
    (dilate K (fun i ↦ Real.exp (a i).val) (fun _ ↦ Real.exp_pos _),1)
  refine ⟨fun a ↦ e (R a),?_⟩
  rintro g ⟨hg,h⟩
  obtain ⟨a,d,hd,hh,he⟩ := round (split K n g) h
  refine Set.mem_iUnion.mpr ⟨a,⟨_,Set.mem_image_of_mem e
    (Set.mul_mem_mul (ha d hd hh) (hb _ hg)),?_⟩⟩
  change e (R a) * e _ = g
  have h1 : (scales (split K n g), (1:FiniteGL K n)) *
      (frame (split K n g),(split K n g).2) = split K n g :=
    Prod.ext (mul_inv_cancel_left _ _) (one_mul _)
  unfold R
  rw [←map_mul,←mul_assoc,he,h1];exact (split K n).symm_apply_apply _

lemma box_mass (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ m, haar K n (box K n m) ≤ (2*m+1:ℝ≥0∞)^n * M := by
  obtain ⟨C,hC,hc⟩ := box_cover K n
  refine ⟨_,hC.measure_ne_top (μ:=haar K n),fun m ↦ ?_⟩
  obtain ⟨f,hf⟩ := hc m
  refine (measure_mono hf).trans ((measure_iUnion_le _).trans (le_of_eq ?_))
  have he : Fintype.card (Labels.{u} n m) = (2*m+1)^n := by
    unfold Labels; rw [Fintype.card_fun,Int.card_fintype_Icc,Fintype.card_ulift,Fintype.card_fin]
    congr 1;omega
  simp only [Set.image_mul_left,measure_preimage_mul,tsum_fintype,Finset.sum_const,Finset.card_univ,he,nsmul_eq_mul]
  push_cast;rfl

end Periodic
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
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open scoped ENNReal

lemma shell_series (n : ℕ) :
    Summable (fun m : ℕ ↦ Real.exp (-(m:ℝ)) * ((2*((m+1:ℕ):ℝ)+1)^n)) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_pow_mul_exp_neg_nat_mul n (r:=1) one_pos)
  apply Summable.of_nonneg_of_le (fun m ↦ by positivity) _ (h.mul_left ((3:ℝ)^n*Real.exp 1))
  intro m
  dsimp
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (show 2*((m+1:ℕ):ℝ)+1 ≤ 3*((m+1:ℕ):ℝ)
      by push_cast;linarith) n) (Real.exp_pos _).le).trans (le_of_eq ?_)
  have e : Real.exp (-(m:ℝ)) = Real.exp 1 * Real.exp (-1*((m+1:ℕ):ℝ)) := by
    rw [←Real.exp_add];congr 1; push_cast;ring
  rw [e,mul_pow];ring

lemma poly_weight {A : Type v} [MeasurableSpace A] (μ : Measure A) (D : Set A)
    (r : A → ℝ) (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
    (n : ℕ) {M : ℝ≥0∞} (hM : M ≠ ⊤) (h : ∀ m : ℕ,
      μ {x | x ∈ D ∧ r x ≤ m} ≤ (2*m+1:ℝ≥0∞)^n * M) :
    IntegrableOn (fun x ↦ Real.exp (-r x)) D μ := by
  let s (m : ℕ) := {x | x ∈ D ∧ m ≤ r x ∧ r x ≤ ((m+1:ℕ):ℝ)}
  have hc : D ⊆ ⋃ m, s m := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⌊r x⌋₊,hx,Nat.floor_le (hr0 x),?_⟩
    simpa only [Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (r x)).le
  refine ⟨hr.neg.exp.aestronglyMeasurable,?_⟩
  change ∫⁻ x in D, ‖Real.exp (-r x)‖ₑ ∂μ < ⊤
  refine lt_of_le_of_lt ((lintegral_mono_set hc).trans (lintegral_iUnion_le _ _)) ?_
  let b : ℕ → ℝ := fun m ↦ Real.exp (-(m:ℝ)) * ((2*((m+1:ℕ):ℝ)+1)^n)
  have hb : ∀ m, 0 ≤ b m := fun m ↦ by dsimp only [b];positivity
  have hi : ∑' m, ENNReal.ofReal (b m) * M < ⊤ := by
    rw [ENNReal.tsum_mul_right,←ENNReal.ofReal_tsum_of_nonneg hb (shell_series n)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hM)
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun m ↦ ?_) hi
  have hsm : μ (s m) ≤ (2*((m+1:ℕ):ℝ≥0∞)+1)^n * M :=
    (measure_mono (show s m ⊆ {x | x ∈ D ∧ r x ≤ ((m+1:ℕ):ℝ)} from fun x hx ↦ ⟨hx.1,hx.2.2⟩)).trans (h (m+1))
  refine (setLIntegral_mono (g:=fun _ ↦ ENNReal.ofReal (Real.exp (-(m:ℝ))))
    measurable_const (fun x hx ↦ (Real.enorm_of_nonneg (Real.exp_pos _).le).trans_le
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hx.2.1))))).trans ?_
  rw [setLIntegral_const]
  refine (mul_le_mul' le_rfl hsm).trans (le_of_eq ?_)
  dsimp only [b]
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_pow (by positivity),mul_assoc,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  norm_num

def decay (g : Ambient K n) := Real.exp (-logHeight (split K n g))

theorem decay_integrable (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    IntegrableOn decay {g | Reduced (split K n g)} (haar K n) := by
  obtain ⟨M,hM,h⟩ := box_mass K n
  exact poly_weight _ _ _ (logHeight_cont.comp (split K n).continuous).measurable
    (fun _ ↦ logHeight_nonneg _) n hM h

end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end



end


-- KMPeriod
section

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 30000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Scale
open MeasureTheory MeasureTheory.Measure Filter Topology TopologicalSpace
open scoped Classical NNReal ENNReal
universe u v w
variable {A : Type u} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A]
open scoped Pointwise
namespace Lattice
variable (Γ : AddSubgroup A) [Countable Γ] [DiscreteTopology Γ]
variable {μ : Measure A} [μ.IsAddHaarMeasure]
variable {D : Set A}
variable {E : Type v} [NormedAddCommGroup E]

def fold (f : A → E) (x : A) := ∑' g : Γ, f (g.val + x)

lemma truncate {f : A → E} (hf : HasCompactSupport f) {C : Set A} (hc : IsCompact C) :
    ∃ t : Finset Γ, ∀ g : Γ, g ∉ t → ∀ x ∈ C, f (g.val + x) = 0 := by
  let B := (fun p : A × A ↦ p.1-p.2) '' (tsupport f ×ˢ C)
  have hb : IsCompact B := (hf.isCompact.prod hc).image (continuous_fst.sub continuous_snd)
  have h := (AddSubgroup.isClosed_of_discrete (H:=Γ)).isClosedEmbedding_subtypeVal.isCompact_preimage hb
  have h' := h.finite (by infer_instance)
  refine ⟨h'.toFinset,fun g hg x hx ↦ ?_⟩
  by_contra hn
  exact hg (h'.mem_toFinset.mpr ⟨(g.val+x,x),⟨subset_tsupport f hn,hx⟩,add_sub_cancel_right _ _⟩)

lemma summable {f : A → E} (hf : HasCompactSupport f) (x : A) :
    Summable (fun g : Γ ↦ f (g.val+x)) := by
  obtain ⟨t,ht⟩ := truncate Γ hf (isCompact_singleton (x:=x))
  exact summable_of_ne_finset_zero (s:=t) fun g hg ↦ ht g hg _ rfl

variable [NormedSpace ℝ E]

lemma integral_fold (h : IsAddFundamentalDomain Γ D μ) (hd : MeasurableSet D)
    (hc : IsCompact (closure D)) {f : A → E} (hf : HasCompactSupport f) (hi : Integrable f μ) :
    IntegrableOn (fold Γ f) D μ ∧ (∫ x in D, fold Γ f x ∂μ) = ∫ x, f x ∂μ := by
  obtain ⟨t,ht⟩ := truncate Γ hf hc
  have he : Set.EqOn (fold Γ f) (fun x ↦ ∑ g ∈ t, f (g.val + x)) D :=
    fun x hx ↦ tsum_eq_sum fun g hg ↦ ht g hg _ (subset_closure hx)
  have hs (g : Γ) (_ : g ∈ t) := (hi.comp_add_left g.val).integrableOn (s:=D)
  have ha : IntegrableOn (fun x ↦ ∑ g ∈ t, f (g.val + x)) D μ :=
    integrable_finset_sum _ hs
  refine ⟨ha.congr_fun he.symm hd,?_⟩
  have hu : ∫ x, f x ∂μ = ∑' g : Γ, ∫ x in D, f (g.val+x) ∂μ := by
    rw [h.integral_eq_tsum' f hi]
    exact (Equiv.neg Γ).tsum_eq (fun g ↦ ∫ x in D, f (g.val+x) ∂μ)
  rw [setIntegral_congr_fun hd he,integral_finset_sum _ hs,hu]
  symm; apply tsum_eq_sum
  intro g hg
  have hz : Set.EqOn (fun x ↦ f (g.val+x)) (fun _ ↦ 0) D :=
    fun x hx ↦ ht g hg _ (subset_closure hx)
  rw [setIntegral_congr_fun hd hz,integral_zero]

end Lattice
end BUFM.PositiveBG.Rankin.Scale
end
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 30000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Scale
open MeasureTheory MeasureTheory.Measure Filter Topology TopologicalSpace
open scoped Classical NNReal ENNReal
universe u v w
variable {A : Type u} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A]
open scoped Pointwise
namespace Lattice
variable (Γ : AddSubgroup A) [Countable Γ] [DiscreteTopology Γ]
variable {μ : Measure A} [μ.IsAddHaarMeasure]
variable {D : Set A}
variable {E : Type v} [NormedAddCommGroup E]

def point (f : A → E) := ∑' g : Γ, f g.val

def delta (t : A) (f : A → E) : A → E := fun x ↦ f x - f (x+t)

lemma support_delta (t : A) {f : A → E} (hf : HasCompactSupport f) :
    HasCompactSupport (delta t f) := by
  have h : HasCompactSupport (fun x ↦ f (x + t)) := hf.comp_homeomorph (Homeomorph.addRight t)
  refine HasCompactSupport.intro (hf.isCompact.union h.isCompact) ?_
  intro x hx
  have h1 : f x = 0 := by
    by_contra e;exact hx (.inl (subset_tsupport _ e))
  have h2 : f (x+t) = 0 := by
    by_contra e;exact hx (.inr (subset_tsupport (fun x ↦ f (x+t)) e))
  rw [delta,h1,h2,sub_zero]

lemma summable_point {f : A → E} (hf : HasCompactSupport f) :
    Summable (fun g : Γ ↦ f g.val) := by simpa only [add_zero] using summable Γ hf 0

lemma point_delta (t : A) {f : A → E} (hf : HasCompactSupport f) :
    point Γ (delta t f) = point Γ f - fold Γ f t :=
  (summable_point Γ hf).tsum_sub (summable Γ hf t)

variable {Γ} (h : IsAddFundamentalDomain Γ D μ) (hd : MeasurableSet D)
    (hc : IsCompact (closure D))

include h hd hc

lemma point_bound {f : A → ℂ} (hf : HasCompactSupport f) {B : Set A}
    (hb : IsCompact B) {R : ℝ} (hr : 0 ≤ R)
    (hu : ∀ x, ‖f x‖ ≤ R) (hs : ∀ x, f x ≠ 0 → ∀ t ∈ D, x+t ∈ B) :
    μ.real D * ‖point Γ f‖ ≤ R * μ.real B := by
  let b : A → ℝ := B.indicator 1
  have hc' : HasCompactSupport b := HasCompactSupport.intro hb
    (fun x hx ↦ Set.indicator_of_not_mem hx _)
  have hi : Integrable b μ :=
    (integrableOn_const.mpr (.inr hb.measure_lt_top)).integrable_indicator hb.measurableSet
  obtain ⟨hf',he⟩ := integral_fold Γ h hd hc hc' hi
  have h' (t) (ht : t ∈ D) : ‖point Γ f‖ ≤ R * fold Γ b t := by
    have ha := (summable_point Γ hf).norm
    have hq := (summable Γ hc' t).mul_left R
    unfold point fold
    rw [←tsum_mul_left]
    refine (norm_tsum_le_tsum_norm ha).trans (ha.tsum_le_tsum (fun g ↦ ?_) hq)
    by_cases hp : f g.val = 0
    · rw [hp,norm_zero]; apply mul_nonneg hr
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    rw [show b (g.val+t) = 1 from Set.indicator_of_mem (hs _ hp t ht) _,mul_one]
    exact hu _
  have hv : μ D < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) hc.measure_lt_top
  have hh := setIntegral_mono_on (integrableOn_const.mpr (.inr hv)) (hf'.const_mul R) hd h'
  rw [setIntegral_const,smul_eq_mul,integral_const_mul,he,integral_indicator_one hb.measurableSet] at hh
  exact hh

lemma point_step {f : A → ℂ} (hf : HasCompactSupport f) (hi : Integrable f μ)
    {M : ℝ} (hm : ∀ t ∈ D, μ.real D * ‖point Γ (delta t f)‖ ≤ M) :
    ‖μ.real D • point Γ f - ∫ x, f x ∂μ‖ ≤ M := by
  have hv : μ D < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) hc.measure_lt_top
  have hp : 0 < μ.real D := ENNReal.toReal_pos (h.measure_ne_zero (NeZero.ne _)) hv.ne
  obtain ⟨h',he⟩ := integral_fold Γ h hd hc hf hi
  have ha : IntegrableOn (fun _ ↦ point Γ f) D μ := integrableOn_const.mpr (.inr hv)
  rw [←he,←setIntegral_const,←integral_sub ha h']
  refine (norm_setIntegral_le_of_norm_le_const hv (C:=M/μ.real D) ?_).trans
    (le_of_eq (div_mul_cancel₀ _ hp.ne'))
  intro t ht
  rw [←point_delta Γ _ hf,le_div_iff₀ hp,mul_comm]
  exact hm _ ht

end Lattice
end BUFM.PositiveBG.Rankin.Scale
end
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 30000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Scale
open MeasureTheory MeasureTheory.Measure Filter Topology TopologicalSpace
open scoped Classical NNReal ENNReal
universe u v w
variable {A : Type u} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A]
open scoped Pointwise
namespace Lattice
variable (Γ : AddSubgroup A) [Countable Γ] [DiscreteTopology Γ]
variable {μ : Measure A} [μ.IsAddHaarMeasure]
variable {D : Set A}
variable {E : Type v} [NormedAddCommGroup E]

def increment : List A → (A → E) → (A → E)
  | [] => id
  | t::ts => fun f ↦ increment ts (delta t f)

lemma delta_cont (t : A) {f : A → E} (hf : Continuous f) : Continuous (delta t f) :=
  hf.sub (hf.comp (continuous_id.add continuous_const))

theorem error {Γ : AddSubgroup A} (h : IsAddFundamentalDomain Γ D μ) [Countable Γ]
    [DiscreteTopology Γ] (hd : MeasurableSet D) (hc : IsCompact (closure D))
    (k : ℕ) {f : A → ℂ} (hf : HasCompactSupport f) (hi : Continuous f)
    {M : ℝ} (hm : ∀ ts : List A, ts.length = k+1 → (∀ t ∈ ts, t ∈ D) →
      μ.real D * ‖point Γ (increment ts f)‖ ≤ M) :
    ‖μ.real D • point Γ f - ∫ x, f x ∂μ‖ ≤ M := by
  induction k generalizing f with
  | zero =>
    apply point_step h hd hc hf (hi.integrable_of_hasCompactSupport hf)
    intro t ht
    exact hm [t] rfl (by simpa)
  | succ k ih =>
    have hf' : Integrable f μ := hi.integrable_of_hasCompactSupport hf
    apply point_step h hd hc hf hf'
    intro t ht
    have h0 : ∫ x, delta t f x ∂μ = 0 := by
      unfold delta
      rw [integral_sub hf' (hf'.comp_add_right t), integral_add_right_eq_self (μ:=μ) f t]
      exact sub_self _
    have h1 := ih (support_delta t hf) (delta_cont t hi) (fun ts hts he ↦
      hm (t::ts) (by rw [List.length_cons,hts]) (by simpa using And.intro ht he))
    rw [h0,sub_zero,norm_smul,Real.norm_of_nonneg measureReal_nonneg] at h1
    exact h1

lemma increment_comp (ts : List A) (e : A ≃ₜ+ A) (f : A → E) :
    increment ts (f ∘ e) = increment (ts.map e) f ∘ e := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih =>
    have h : delta t (f ∘ e) = delta (e t) f ∘ e := funext fun x ↦ by
      simp only [delta,Function.comp_apply,map_add]
    simp only [List.map_cons,increment,h,ih]

theorem quadrature {Γ : AddSubgroup A} (h : IsAddFundamentalDomain Γ D μ) [Countable Γ]
    [DiscreteTopology Γ] (hd : MeasurableSet D) (hc : IsCompact (closure D))
    (e : A ≃ₜ+ A) (k : ℕ) {f : A → ℂ} (hf : HasCompactSupport f) (hi : Continuous f)
    {B U : Set A} (hb : IsCompact B) (hu : Set.MapsTo e D U) {R : ℝ} (hr : 0 ≤ R)
    (hs : ∀ ts : List A, ts.length = k+1 → (∀ t ∈ ts, t ∈ U) →
      ∀ x, ‖increment ts f x‖ ≤ R ∧ (increment ts f x ≠ 0 → ∀ t ∈ U, x+t ∈ B)) :
    ‖μ.real D • point Γ (f ∘ e) - Real.exp (logShift e) • ∫ x, f x ∂μ‖ ≤
      R * μ.real (e ⁻¹' B) := by
  rw [←integral_shift μ e f]
  apply error h hd hc k (hf.comp_homeomorph e.toHomeomorph) (hi.comp e.continuous)
  intro ts hts he
  have hs' := hs (ts.map e) (by rw [List.length_map,hts]) (by
    intro t ht;obtain ⟨u,heu,rfl⟩ := List.mem_map.mp ht;exact hu (he u heu))
  erw [increment_comp ts e f]
  have hb' := e.toHomeomorph.isCompact_preimage.mpr hb
  have hx : HasCompactSupport (increment (ts.map e) f) := by
    generalize ts.map e = ys
    clear hts he hs hs'
    induction ys generalizing f with
    | nil => exact hf
    | cons t ts ih => exact ih (support_delta t hf) (delta_cont t hi)
  apply point_bound h hd hc (hx.comp_homeomorph e.toHomeomorph) hb' hr
  · exact fun x ↦ (hs' _).1
  intro x h0 t ht
  change e (x+t) ∈ B
  rw [map_add]
  exact (hs' _).2 h0 _ (hu ht)

end Lattice
end BUFM.PositiveBG.Rankin.Scale
end


end
