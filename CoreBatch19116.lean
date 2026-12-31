import CoreBatch19110
import CoreBatch10052
import CoreBatch10055


-- RedIECayley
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


variable {X : CMats.{u} n}

def back (X : CMats.{u} n) (t : ℝ) : CMats.{u} n := 1 - (t/2) • X

lemma back_valid (hx : Valid r X) (t : ℝ) : Valid r (back X t) := by
  have hone : Valid r (1 : CMats.{u} n) := legal_entry (1 : group.{u} r n)
  refine hone.sub ?_
  exact fun j k => (Legal.real _ _).mul (hx j k)

lemma back_star (hs : Xᴴ = -X) (t : ℝ) : (back X t)ᴴ = back X (-t) := by
  simp only [back,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,hs,
    star_trivial,smul_neg,neg_div,neg_smul]

lemma back_commute (X : CMats.{u} n) (t : ℝ) : Commute (back X t) (back X (-t)) := by
  unfold back
  exact ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right
    (((Commute.refl X).smul_left _).smul_right _)))

lemma cayley_exists (h : Valid r X) (hs : Xᴴ = -X) (t : ℝ)
    (ht : IsUnit (back X t).det) (ht' : IsUnit (back X (-t)).det) :
    ∃ k : rotations.{u} r n, k.val.val.val = (back X t)⁻¹ * back X (-t) := by
  let A := ((isUnit_iff_isUnit_det _).mpr ht).unit
  let B := ((isUnit_iff_isUnit_det _).mpr ht').unit
  have ha : A.val = back X t := rfl
  have hb : B.val = back X (-t) := rfl
  let a : group.{u} r n := ⟨A,fun e => Units.ext (Matrix.ext (fun j k => back_valid h _ j k e))⟩
  let b : group.{u} r n := ⟨B,fun e => Units.ext (Matrix.ext (fun j k => back_valid h _ j k e))⟩
  have he : (A⁻¹ * B).valᴴ = ((A⁻¹ * B)⁻¹).val := by
    have hc : Commute A.val B.val := back_commute X t
    have e1 : A.valᴴ = B.val := back_star hs _
    have e2 : B.valᴴ = A.val := by rw [← e1,conjTranspose_conjTranspose]
    simp only [Units.val_mul,conjTranspose_mul, _root_.mul_inv_rev,inv_inv,
      Matrix.coe_units_inv,conjTranspose_nonsing_inv,e1,e2]
    simpa only [Matrix.coe_units_inv] using hc.units_inv_right.eq
  have hc : a⁻¹ * b ∈ rotations r n := by
    apply (compact_iff _).mpr
    intro j k
    exact congrArg (fun M : CMats.{u} n => M k j) he.symm
  refine ⟨⟨_,hc⟩,?_⟩
  change (A⁻¹ * B).val = _
  rw [Units.val_mul,Matrix.coe_units_inv,ha,hb]


end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIERotation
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


variable {X : CMats.{u} n}

lemma back_start (X : CMats.{u} n) : back X 0 = 1 := by simp [back]

lemma back_continuous (X : CMats.{u} n) : Continuous (back X) :=
  continuous_const.sub ((continuous_id.div_const (2:ℝ)).smul continuous_const)

lemma back_invertible (X : CMats.{u} n) : ∀ᶠ t in 𝓝 0, IsUnit (back X t).det := by
  have ht := (back_continuous X).matrix_det.tendsto 0
  rw [back_start,det_one] at ht
  exact (ht.eventually (eventually_ne_nhds one_ne_zero)).mono fun _ ht => isUnit_iff_ne_zero.mpr ht

lemma back_inv_continuous (X : CMats.{u} n) :
    Tendsto (fun t => (back X t)⁻¹ * X) (𝓝 0) (𝓝 X) := by
  have hd : ContinuousAt Ring.inverse (1 : CMats.{u} n).det := by
    rw [Ring.inverse_eq_inv',det_one]
    exact continuousAt_inv₀ one_ne_zero
  have h := (back_continuous X).tendsto 0
  rw [back_start] at h
  have hi := ((continuousAt_matrix_inv _ hd).tendsto.comp h).mul
    (tendsto_const_nhds (x:=X))
  simpa only [Function.comp_def,inv_one,one_mul] using hi

lemma back_diff (t : ℝ) (ht : IsUnit (back X t).det) :
    (back X t)⁻¹ * back X (-t) - 1 = t • ((back X t)⁻¹ * X) := by
  have he : back X (-t) - back X t = t • X := by
    unfold back
    rw [neg_div,neg_smul,sub_neg_eq_add,sub_sub_eq_add_sub,add_assoc,
      add_sub_cancel_left,← add_smul,add_halves]
  rw [← mul_smul_comm,← he,mul_sub,nonsing_inv_mul _ ht]

lemma compact_curve (h : Valid r X) (hs : Xᴴ = -X) :
    ∃ k : ℝ → rotations.{u} r n, (k 0).val = 1 ∧
      HasDerivAt (fun t => read (k t).val) (show Vel.{u} n from X) 0 := by
  have ha : ∀ t, ∃ k : rotations.{u} r n, IsUnit (back X t).det →
      IsUnit (back X (-t)).det → k.val.val.val = (back X t)⁻¹ * back X (-t) := by
    intro t
    by_cases ht : IsUnit (back X t).det ∧ IsUnit (back X (-t)).det
    · obtain ⟨k,hk⟩ := cayley_exists h hs _ ht.1 ht.2
      exact ⟨k,fun _ _ => hk⟩
    exact ⟨1,fun a b => (ht ⟨a,b⟩).elim⟩
  choose k hk using ha
  have h0 : (k 0).val = 1 := by
    apply Subtype.ext
    apply Units.ext
    rw [hk 0 (by simp [back_start]) (by simp [back_start]),neg_zero,back_start,inv_one,one_mul]
    rfl
  refine ⟨k,h0,?_⟩
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hm : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  have he : ∀ᶠ t in 𝓝 0, IsUnit (back X t).det ∧ IsUnit (back X (-t)).det :=
    (back_invertible X).and (hm.eventually (back_invertible X))
  apply (show Tendsto (fun t => (show Vel.{u} n from (back X t)⁻¹ * X))
      (𝓝[≠] 0) (𝓝 (show Vel.{u} n from X)) from
    (back_inv_continuous X).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
  rw [zero_add,h0]
  change _ = (show Vel.{u} n from t⁻¹ • ((k t).val.val.val - (1 : CMats.{u} n)))
  rw [hk _ ht.1 ht.2,back_diff _ ht.1,inv_smul_smul₀ (show t ≠ 0 from ht')]


end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIECompact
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


open BUFM.Jacquet

def observations (i : V →ₗ[Coefficient.{u}] BoundedPair r n) :
    V →ₗ[ℝ] (group.{u} r n → Bool → ℂ) := LinearMap.pi fun g => LinearMap.pi fun b => value i b g

lemma observations_injective (hi : Function.Injective i) :
    Function.Injective (observations i) := by
  intro x y e
  apply hi
  exact BoundedContinuousFunction.ext fun g => samples fun b => congrFun (congrFun e g) b

lemma Generators.compact (hg : Generators i D) (h : SmoothBounded B i)
    {F : Submodule Coefficient.{u} V} (hf : FiniteDimensional Coefficient.{u} F)
    (hk : Preserved B.compact F) {X : CMats.{u} n} (hx : Valid r X) (hs : Xᴴ = -X) :
    ∀ y ∈ F, infinitesimal D X y ∈ F := by
  intro y hy
  obtain ⟨k,hk0,hk'⟩ := compact_curve hx hs
  let obs := observations i
  let E := F.restrictScalars ℝ
  haveI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ Coefficient.{u} F
  let M := E.map obs
  have hc : IsClosed (M : Set (group.{u} r n → Bool → ℂ)) :=
    Submodule.closed_of_finiteDimensional M
  let f (t : ℝ) := obs (B.compact (k t) y)
  have hmem (t) : f t ∈ M := ⟨_,hk _ _ hy,rfl⟩
  have hd (g : group.{u} r n) (b : Bool) :
      HasDerivAt (fun t => f t g b) (obs (infinitesimal D X y) g b) 0 := by
    have h' := hg.along y b g (fun t => (k t).val) X hx hk0 hk'
    apply h'.congr_of_eventuallyEq
    filter_upwards with t
    change sample b (i (B.compact (k t) y) g) = _
    rw [h.compact]
    rfl
  have ht : Tendsto (fun t : ℝ => t⁻¹ • (f (0+t) - f 0)) (𝓝[≠] 0)
      (𝓝 (obs (infinitesimal D X y))) := by
    exact tendsto_pi_nhds.mpr fun g => tendsto_pi_nhds.mpr fun b =>
      (hd g b).tendsto_slope_zero
  have hm : obs (infinitesimal D X y) ∈ M :=
    hc.mem_of_tendsto ht (Filter.Eventually.of_forall fun t =>
      M.smul_mem _ (M.sub_mem (hmem _) (hmem _)))
  obtain ⟨z,hz,he⟩ := hm
  exact observations_injective h.injective he ▸ hz


end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIEContraction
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


def casimir (r : Bool) (D : Dir.{u} n → Module.End Coefficient.{u} V) :
    Module.End Coefficient.{u} V :=
  ∑ d, infinitesimal D (tangent r d) * infinitesimal D (tangent r d)ᴴ

lemma contract (r : Bool) (f g : CMats.{u} n →ₗ[ℝ] Module.End Coefficient.{u} V)
    (A B : Dir.{u} n → CMats.{u} n) (hA : ∀ d, Valid r (A d))
    (hB : ∀ d, Valid r (B d))
    (hab : ∀ d e, traceForm (A d) (tangent r e)ᴴ = traceForm (tangent r d) (B e)) :
    ∑ d, f (A d) * g (tangent r d)ᴴ =
    ∑ e, f (tangent r e) * g (B e) := by
  have hf (d) : f (A d) = ∑ e, traceForm (A d) (tangent r e)ᴴ • f (tangent r e) := by
    conv_lhs => rw [← dual_expansion (hA d),map_sum]
    simp only [map_smul]
  have hg (e) : g (B e) = ∑ d, traceForm (tangent r d) (B e) • g (tangent r d)ᴴ := by
    conv_lhs => rw [← dual_expansion' (hB e),map_sum]
    simp only [map_smul]
  simp only [hf,hg,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,hab]
  exact Finset.sum_comm

lemma casimir_conjugated (g : group.{u} r n) (D : Dir.{u} n → Module.End Coefficient.{u} V) :
    ∑ d, infinitesimal D (adj g (tangent r d)) *
          infinitesimal D (adj g (tangent r d)ᴴ) = casimir r D := by
  let f := infinitesimal D
  let G : CMats.{u} n →ₗ[ℝ] Module.End Coefficient.{u} V :=
    { toFun := fun X => f (adj g X)
      map_add' := fun X Y => by simp only [adj,mul_add,add_mul,map_add]
      map_smul' := fun a X => by simp only [adj,mul_smul_comm,smul_mul_assoc,map_smul,
        RingHom.id_apply] }
  have h := contract r f G (fun d => adj g (tangent r d))
    (fun e => adj g⁻¹ (tangent r e)ᴴ)
    (fun d => adj_valid _ (valid_tangent r d))
    (fun e => adj_valid _ (valid_tangent r e).conjTranspose)
    (fun d e => traceForm_adj _ _ _)
  have hG (X : CMats.{u} n) : G (adj g⁻¹ X) = f X := by
    change f (adj g (adj g⁻¹ X)) = f X
    rw [← adj_mul,inv_mul_cancel,adj_one]
  simp_rw [hG] at h
  exact h

lemma casimir_cancel {Z : CMats.{u} n} (hz : Valid r Z)
    (D : Dir.{u} n → Module.End Coefficient.{u} V) :
    ∑ d, (infinitesimal D (Z * tangent r d - tangent r d * Z) *
      infinitesimal D (tangent r d)ᴴ +
      infinitesimal D (tangent r d) *
      infinitesimal D (Z * (tangent r d)ᴴ - (tangent r d)ᴴ * Z)) = 0 := by
  let f := infinitesimal D
  have h := contract r f f (fun d => Z * tangent r d - tangent r d * Z)
    (fun d => (tangent r d)ᴴ * Z - Z * (tangent r d)ᴴ)
    (fun d => (hz.mul (valid_tangent r d)).sub ((valid_tangent r d).mul hz))
    (fun d => ((valid_tangent r d).conjTranspose.mul hz).sub (hz.mul (valid_tangent r d).conjTranspose))
    (fun d e => by rw [traceForm_bracket,traceForm,traceForm,mul_sub,mul_sub,trace_sub,
      trace_sub,Complex.sub_re,Complex.sub_re,neg_sub])
  rw [Finset.sum_add_distrib]
  refine (eq_neg_iff_add_eq_zero.mp ?_)
  refine h.trans ?_
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [← mul_neg,← map_neg,neg_sub]


end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIEAlgebra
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


lemma Generators.conjugate (hg : Generators i D) (h : SmoothBounded B i)
    {X : CMats.{u} n} (hx : Valid r X) (k : rotations.{u} r n) :
    infinitesimal D X * B.compact k = B.compact k * infinitesimal D (adj k.val X) := by
  rw [← reconstruct hx]
  simp only [map_sum,map_smul,Finset.sum_mul,adj,Finset.mul_sum,mul_smul_comm,smul_mul_assoc]
  apply Finset.sum_congr rfl
  intro d _
  rw [hg.axis_exact h.injective d, hg.covariant h]
  rfl

lemma Generators.commutator (hg : Generators i D) (hi : Function.Injective i)
    (d : Dir.{u} n) {X : CMats.{u} n} (hx : Valid r X) :
    D d * infinitesimal D X - infinitesimal D X * D d =
      infinitesimal D (tangent r d * X - X * tangent r d) := by
  rw [← reconstruct hx]
  simp only [map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,mul_smul_comm,
    smul_mul_assoc,← Finset.sum_sub_distrib,← smul_sub]
  apply Finset.sum_congr rfl
  intro e _
  rw [hg.axis_exact hi e,hg.bracket hi]

lemma Generators.realize (hg : Generators i D) (h : SmoothBounded B i)
    {p : ℝ → group.{u} r n} (hp : DerivedPath p) :
    ∃ X : CMats.{u} n, B.infinitesimal p hp = infinitesimal D X := by
  let X := Matrix.of fun a b => deriv (fun t => (p t).val.val a b) 0
  have hd : HasDerivAt (fun t => read (p t)) (show Vel.{u} n from X) 0 :=
    hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => (hp.smooth a b).hasDerivAt
  have he : project r n X = X := by
    have ht := (project r n).hasFDerivAt.comp_hasDerivAt 0 hd
    have eq : (project r n) ∘ (fun t => read (p t)) = (fun t => read (p t)) :=
      funext fun t => project_valid (legal_entry (p t))
    rw [eq] at ht
    exact ht.unique hd
  have hv : Valid r X := by
    have ht := valid_project r X
    rw [he] at ht
    exact ht
  refine ⟨X,?_⟩
  apply LinearMap.ext
  intro x
  apply h.injective
  apply BoundedContinuousFunction.ext
  intro g
  apply samples
  intro b
  exact ((evalProbe b g).hasFDerivAt.comp_hasDerivAt 0
    (h.infinitesimal p hp x)).unique (hg.along x b g _ _ hv hp.start hd)


end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIELaplacian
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


def reverseDir (n : ℕ) : Equiv.Perm (Dir.{u} n) where
  toFun d := (d.2.1,d.1,d.2.2)
  invFun d := (d.2.1,d.1,d.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma adjoint_tangent (r : Bool) (d : Dir.{u} n) :
    (tangent r d)ᴴ = tangent r (reverseDir n d) ∨
    (tangent r d)ᴴ = - tangent r (reverseDir n d) := by
  obtain ⟨a,b,s⟩ := d
  change (stdBasisMatrix a b (phase r s))ᴴ = stdBasisMatrix b a (phase r s) ∨
    (stdBasisMatrix a b (phase r s))ᴴ = -stdBasisMatrix b a (phase r s)
  rw [conjTranspose_stdBasisMatrix]
  cases s
  · exact Or.inl (by simp [phase])
  cases r
  · right
    ext j k
    simp only [phase, stdBasisMatrix, of_apply, neg_apply]
    split <;> simp
  left
  simp [phase]

lemma reverse_sum (r : Bool) {R : Type*} [AddCommMonoid R]
    (f : CMats.{u} n → R) (he : ∀ X, f (-X) = f X) :
    ∑ d, f (tangent r d)ᴴ = ∑ d, f (tangent r d) := by
  refine Eq.trans ?_ (Equiv.sum_comp (reverseDir n) (fun d => f (tangent r d)))
  apply Finset.sum_congr rfl
  intro d _
  rcases adjoint_tangent r d with eq|eq
  · rw [eq]
  rw [eq,he]

def skewPart (r : Bool) (d : Dir.{u} n) := tangent r d - (tangent r d)ᴴ

lemma laplace_identity (r : Bool) (D : Dir.{u} n → Module.End Coefficient.{u} V) :
    ∑ d, infinitesimal D (skewPart r d) * infinitesimal D (skewPart r d) =
      (2:ℝ) • ((∑ d, infinitesimal D (tangent r d) * infinitesimal D (tangent r d)) -
        casimir r D) := by
  let L := infinitesimal D
  have h1 := reverse_sum r (fun X => L X * L X) (fun X => by simp only [map_neg,neg_mul_neg])
  have h2 := reverse_sum r (fun X => L X * L Xᴴ)
    (fun X => by simp only [map_neg,conjTranspose_neg,neg_mul_neg])
  simp only [conjTranspose_conjTranspose] at h2
  simp only [skewPart,casimir,map_sub,sub_mul,mul_sub,Finset.sum_sub_distrib,two_smul]
  dsimp only [L] at h1 h2
  rw [h1,h2]
  abel


end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIESchur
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


open BUFM.Jacquet BUFM.PositiveBG.CuspidalTensor BUFM.PositiveBG.CuspidalTensor.Multiplicity

lemma ModuleTest.translate_finite (B : ModuleTest r n V) (x : V) :
    FiniteDimensional Coefficient.{u} ↥(translates B.compact (Submodule.span Coefficient.{u} {x})) := by
  obtain ⟨F,hF,hf⟩ := B.finite x
  apply Submodule.finiteDimensional_of_le (S₂:=F)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,t,ht,rfl⟩
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ht
  rw [map_smul]
  exact F.smul_mem a (hf k)

lemma ModuleTest.eigenvector (B : ModuleTest r n V) [Nontrivial V]
    (T : Module.End Coefficient.{u} V) (hk : Centralizes B.compact T) :
    ∃ c : Coefficient.{u}, ∃ x : V, x ≠ 0 ∧ T x = c • x := by
  letI : IsAlgClosed Coefficient.{u} :=
    BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.copyClosed
  obtain ⟨U,hU,hf⟩ := finite_type B.translate_finite
  let H := homs hU.2.1 ⊤
  haveI : FiniteDimensional Coefficient.{u} H := B.types _ hU hf
  haveI : Nontrivial H := by
    obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU.1
    let j : H := ⟨U.subtype,fun _ _ => rfl,fun _ => Submodule.mem_top⟩
    exact ⟨j,0,fun e => hx' (congrArg (fun v : H => v.val ⟨x,hx⟩) e)⟩
  let A : Module.End Coefficient.{u} H :=
    { toFun := fun f => ⟨T.comp f.val,fun k y => by
        rw [LinearMap.comp_apply,f.prop.1,hk];rfl,fun _ => Submodule.mem_top⟩
      map_add' := by intro f g; apply Subtype.ext; exact LinearMap.comp_add _ _ _
      map_smul' := by intro a f; apply Subtype.ext; exact LinearMap.comp_smul _ _ _ }
  obtain ⟨c,hc⟩ := A.exists_eigenvalue
  obtain ⟨f,hf'⟩ := hc.exists_hasEigenvector
  have hn : ¬ ∀ z : U, f.val z = 0 := fun h0 => hf'.2 (Subtype.ext (LinearMap.ext h0))
  obtain ⟨z,hz⟩ := not_forall.mp hn
  exact ⟨c,f.val z,hz, congrArg (fun v : H => v.val z) hf'.apply_eq_smul⟩

lemma ModuleTest.scalar (B : ModuleTest r n V)
    (T : Module.End Coefficient.{u} V) (hk : Centralizes B.compact T)
    (hd : ∀ p hp x, T (B.infinitesimal p hp x) = B.infinitesimal p hp (T x)) :
    ∃ c : Coefficient.{u}, ∀ x : V, T x = c • x := by
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨0,fun _ => Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨c,x,hx,he⟩ := B.eigenvector T hk
    let E := LinearMap.ker (T - c • LinearMap.id)
    have mem (y : V) : y ∈ E ↔ T y = c • y := by
      simp only [E,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
        LinearMap.id_apply,sub_eq_zero]
    have hK : Preserved B.compact E := by
      intro k y hy
      rw [mem,hk,(mem y).mp hy,map_smul]
    have hD : ∀ p hp, ∀ y ∈ E, B.infinitesimal p hp y ∈ E := by
      intro p hp y hy
      rw [mem,hd,(mem y).mp hy,map_smul]
    have hn : E ≠ ⊥ := fun h => hx ((Submodule.mem_bot _).mp (h.le ((mem x).mpr he)))
    have ht := (B.simple _ hK hD).resolve_left hn
    exact ⟨c,fun y => (mem y).mp (ht.ge Submodule.mem_top)⟩


end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIECasimir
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


lemma Generators.casimirK (hg : Generators i D) (h : SmoothBounded B i) :
    Centralizes B.compact (casimir r D) := by
  intro k x
  have he : casimir r D * B.compact k = B.compact k * casimir r D := by
    conv_rhs => rw [← casimir_conjugated k.val D]
    rw [casimir,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [mul_assoc, hg.conjugate h (valid_tangent r d).conjTranspose,
      ← mul_assoc, hg.conjugate h (valid_tangent r d),mul_assoc]
  exact DFunLike.congr_fun he x

lemma Generators.casimirD (hg : Generators i D) (hi : Function.Injective i)
    (d : Dir.{u} n) : D d * casimir r D = casimir r D * D d := by
  apply sub_eq_zero.mp
  rw [casimir,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Eq.trans ?_ (casimir_cancel (valid_tangent r d) D)
  apply Finset.sum_congr rfl
  intro e _
  rw [← hg.commutator hi d (valid_tangent r e),
    ← hg.commutator hi d (valid_tangent r e).conjTranspose]
  simp only [mul_sub,sub_mul,mul_assoc,sub_add_sub_cancel]

lemma Generators.casimir_scalar (hg : Generators i D) (h : SmoothBounded B i) :
    ∃ c : Coefficient.{u}, ∀ x : V, casimir r D x = c • x := by
  apply B.scalar _ (hg.casimirK h)
  intro p hp x
  obtain ⟨X,he⟩ := hg.realize h hp
  have hc : casimir r D * infinitesimal D X = infinitesimal D X * casimir r D := by
    simp only [inf_eq,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
      hg.casimirD h.injective]
  rw [he]
  exact DFunLike.congr_fun hc x


end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIESeed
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


open BUFM.Jacquet BUFM.PositiveBG.CuspidalTensor BUFM.PositiveBG.CuspidalTensor.Multiplicity
open Energy

def forget : Module.End Coefficient.{u} V →ₗ[ℝ] Module.End ℝ V :=
  LinearMap.restrictScalarsₗ ℝ Coefficient.{u} V V ℝ

def directions (D : Dir.{u} n → Module.End Coefficient.{u} V) :=
  fun d => forget (D d)

lemma forget_mul (A T : Module.End Coefficient.{u} V) :
    forget (A * T) = (forget A).comp (forget T) := rfl

lemma infinitesimal_mem (D : Dir.{u} n → Module.End Coefficient.{u} V)
    (X : CMats.{u} n) : forget (infinitesimal D X) ∈ Submodule.span ℝ (range (directions D)) := by
  rw [inf_eq,map_sum]
  apply Submodule.sum_mem
  intro d _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self d))

lemma Generators.skew_respects (hg : Generators i D) (h : SmoothBounded B i)
    {F : Submodule Coefficient.{u} V} (hf : FiniteDimensional Coefficient.{u} F)
    (hk : Preserved B.compact F) (d : Dir.{u} n) :
    Respects (directions D) (F.restrictScalars ℝ) (forget (infinitesimal D (skewPart r d))) := by
  have hv : Valid r (skewPart r d) := (valid_tangent r d).sub (valid_tangent r d).conjTranspose
  have hs : (skewPart r d)ᴴ = -skewPart r d := by
    rw [skewPart,conjTranspose_sub,conjTranspose_conjTranspose,neg_sub]
  refine ⟨hg.compact h hf hk hv hs,fun e => ?_⟩
  change forget (infinitesimal D (skewPart r d) * D e - D e * infinitesimal D (skewPart r d)) ∈ _
  rw [← neg_sub,hg.commutator h.injective e hv,map_neg]
  exact Submodule.neg_mem _ (infinitesimal_mem _ _)

lemma Generators.casimir_respects (hg : Generators i D) (h : SmoothBounded B i)
    (F : Submodule Coefficient.{u} V) :
    Respects (directions D) (F.restrictScalars ℝ) (forget (casimir r D)) := by
  obtain ⟨c,hc⟩ := hg.casimir_scalar h
  constructor
  · intro y hy
    change casimir r D y ∈ F
    rw [hc]
    exact F.smul_mem _ hy
  intro d
  change forget (casimir r D * D d - D d * casimir r D) ∈ _
  rw [hg.casimirD h.injective d,sub_self,map_zero]
  exact Submodule.zero_mem _

lemma Generators.seed (hg : Generators i D) (h : SmoothBounded B i) (x : V) :
    Seed (directions D) x := by
  let F := translates B.compact (Submodule.span Coefficient.{u} {x})
  let E := F.restrictScalars ℝ
  haveI : FiniteDimensional Coefficient.{u} F := B.translate_finite x
  have hE : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ Coefficient.{u} F
  have hx : x ∈ F := le_translates _ _ (Submodule.subset_span (mem_singleton _))
  refine ⟨E,Module.Finite.iff_fg.mp hE,hx,?_⟩
  let U := orderTwo (directions D) E
  have hs : forget (∑ d, infinitesimal D (skewPart r d) * infinitesimal D (skewPart r d)) ∈ U := by
    rw [map_sum]
    apply Submodule.sum_mem
    intro d _
    exact (hg.skew_respects h (F:=F) inferInstance (translates_preserved _ _) d).square
  rw [laplace_identity,map_smul,map_sub,map_sum] at hs
  simp only [hg.axis_exact h.injective] at hs
  have ht := U.smul_mem (2:ℝ)⁻¹ hs
  rw [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at ht
  have hu := U.add_mem ht (hg.casimir_respects h F).linear
  rw [sub_add_cancel] at hu
  exact hu


end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIHCTensor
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


open HarishChandra

abbrev Block (n : ℕ) (V : Type u) [AddCommGroup V] [Module Coefficient.{u} V] :=
  Matrix (Ix.{u} n) (Ix.{u} n) (Module.End Coefficient.{u} V)

def complexMatrix (n : ℕ) :
    CMats.{u} n →+* Matrix (Ix.{u} n) (Ix.{u} n) Coefficient.{u} :=
  (algebraMap ℂ Coefficient.{u}).mapMatrix

def leftBlock (n : ℕ) (V : Type u) [AddCommGroup V] [Module Coefficient.{u} V]
    [Module ℝ V] [IsScalarTower ℝ Coefficient.{u} V] [SMulCommClass Coefficient.{u} ℝ V] :
    CMats.{u} n →ₗ[ℝ] Block n V where
  toFun X := liftMatrix (complexMatrix n X)
  map_add' X Y := by rw [map_add,map_add]
  map_smul' c X := by
    apply Matrix.ext
    intro j k
    apply LinearMap.ext
    intro x
    change (ULift.up (c • X j k) : Coefficient.{u}) • x = c • ((ULift.up (X j k) : Coefficient.{u}) • x)
    exact smul_assoc c (ULift.up (X j k) : Coefficient.{u}) x

lemma leftBlock_mul (X Y : CMats.{u} n) :
    leftBlock n V (X*Y) = leftBlock n V X * leftBlock n V Y := by
  change liftMatrix (complexMatrix n (X*Y)) = _
  rw [map_mul,map_mul]
  rfl

def rightBlock (n : ℕ) (V : Type u) [AddCommGroup V] [Module Coefficient.{u} V]
    [Module ℝ V] [IsScalarTower ℝ Coefficient.{u} V] [SMulCommClass Coefficient.{u} ℝ V] :
    Module.End Coefficient.{u} V →ₗ[ℝ] Block n V where
  toFun T := Matrix.scalar (Ix.{u} n) T
  map_add' := map_add _
  map_smul' c T := by
    apply Matrix.ext
    intro j k
    simp only [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.smul_apply,RingHom.id_apply]
    split <;> simp

lemma rightBlock_mul (T S : Module.End Coefficient.{u} V) :
    rightBlock n V (T*S) = rightBlock n V T * rightBlock n V S :=
  map_mul (Matrix.scalar _ ) T S

lemma blockCommute (X : CMats.{u} n) (T : Module.End Coefficient.{u} V) :
    Commute (leftBlock n V X) (rightBlock n V T) := by
  apply Matrix.ext
  intro j k
  change (leftBlock n V X * Matrix.scalar (Ix.{u} n) T) j k = (Matrix.scalar (Ix.{u} n) T * leftBlock n V X) j k
  rw [Matrix.scalar_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  exact Algebra.commutes (ULift.up (X j k) : Coefficient.{u}) _

lemma blockEntry (X : CMats.{u} n) (T : Module.End Coefficient.{u} V) (a b : Ix.{u} n) :
    (leftBlock n V X * rightBlock n V T) a b = (ULift.up (X a b) : Coefficient.{u}) • T := by
  change (leftBlock n V X * Matrix.scalar (Ix.{u} n) T) a b = _
  rw [Matrix.scalar_apply,Matrix.mul_diagonal]
  rfl

def tensor (D : Dir.{u} n → Module.End Coefficient.{u} V) : CMats.{u} n →ₗ[ℝ] Block n V :=
  (rightBlock n V).comp (infinitesimal D)

def universal (r : Bool) (D : Dir.{u} n → Module.End Coefficient.{u} V) : Block n V :=
  ∑ d, leftBlock n V (tangent r d) * tensor D (tangent r d)ᴴ


end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIELifting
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
open RealOrComplex

theorem analytic_lifting : StandardLifting.{u} := by
  intro r m hm V _ _ B i hi
  letI : Nonempty (Ix.{u} m) := ⟨ULift.up ⟨0, Nat.zero_lt_of_lt hm⟩⟩
  letI : Module ℝ V := Module.compHom V (algebraMap ℝ Coefficient.{u})
  letI : IsScalarTower ℝ Coefficient.{u} V := IsScalarTower.of_compHom _ _ _
  obtain ⟨D,hD⟩ := RealOrComplex.generators hi
  exact viaSeed hi (p:=axis r) (D:=directions D)
    (fun j => (axis_flow r j).start) (fun j => (axis_flow r j).add)
    hD (hD.seed hi) (axes_generate _ _)

theorem analytic_admissible (A : StandardUniqueness.{u}) : AdmissibleUniqueness.{u} :=
  from_continuous (standard_lifting analytic_lifting) (standard_to_continuous A)

end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end




end


-- RedIHCTransfer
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

lemma pair_transfer (r : Bool) {R : Type*} [Ring R] [Algebra ℝ R]
    (f g : CMats.{u} n →ₗ[ℝ] R)
    (A B : Dir.{u} n → CMats.{u} n) (hA : ∀ d, Valid r (A d))
    (hB : ∀ d, Valid r (B d))
    (hab : ∀ d e, traceForm (A d) (tangent r e)ᴴ = traceForm (tangent r d) (B e)) :
    ∑ d, f (A d) * g (tangent r d)ᴴ =
    ∑ e, f (tangent r e) * g (B e) := by
  have hf (d) : f (A d) = ∑ e, traceForm (A d) (tangent r e)ᴴ • f (tangent r e) := by
    conv_lhs => rw [← dual_expansion (hA d),map_sum]
    simp only [map_smul]
  have hg (e) : g (B e) = ∑ d, traceForm (tangent r d) (B e) • g (tangent r d)ᴴ := by
    conv_lhs => rw [← dual_expansion' (hB e),map_sum]
    simp only [map_smul]
  simp only [hf,hg,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,hab]
  exact Finset.sum_comm

lemma transfer_adj (g : group.{u} r n) (D : Dir.{u} n → Module.End Coefficient.{u} V) :
    ∑ d, leftBlock n V (tangent r d) * tensor D (adj g (tangent r d)ᴴ) =
    ∑ d, leftBlock n V (adj g⁻¹ (tangent r d)) * tensor D (tangent r d)ᴴ := by
  symm
  apply pair_transfer r
  · exact fun d => adj_valid _ (valid_tangent r d)
  · exact fun d => adj_valid _ (valid_tangent r d).conjTranspose
  intro d e
  rw [traceForm_adj,inv_inv]

lemma transfer_lie {Z : CMats.{u} n} (hz : Valid r Z)
    (D : Dir.{u} n → Module.End Coefficient.{u} V) :
    ∑ d, leftBlock n V (tangent r d) * tensor D (Z * (tangent r d)ᴴ - (tangent r d)ᴴ * Z) =
    ∑ d, leftBlock n V (tangent r d * Z - Z * tangent r d) * tensor D (tangent r d)ᴴ := by
  symm
  apply pair_transfer r
  · exact fun d => ((valid_tangent r d).mul hz).sub (hz.mul (valid_tangent r d))
  · exact fun d => (hz.mul (valid_tangent r d).conjTranspose).sub
      ((valid_tangent r d).conjTranspose.mul hz)
  intro d e
  rw [traceForm,traceForm,sub_mul,mul_sub,trace_sub,trace_sub,
    ← mul_assoc,← mul_assoc,trace_mul_cycle (tangent r d) _ Z]

end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIHCCentral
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


open HarishChandra

lemma tensorCommute (X Y : CMats.{u} n) (D : Dir.{u} n → Module.End Coefficient.{u} V) :
    Commute (leftBlock n V X) (tensor D Y) :=
  blockCommute X (infinitesimal D Y)

lemma Generators.univ_lie (hg : Generators i D) (hi : Function.Injective i) (j : Dir.{u} n) :
    rightBlock n V (D j) * universal r D - universal r D * rightBlock n V (D j) =
    universal r D * leftBlock n V (tangent r j) - leftBlock n V (tangent r j) * universal r D := by
  let Z := tangent r j
  let T := rightBlock n V (D j)
  have hc (d : Dir.{u} n) :
      T * tensor D (tangent r d)ᴴ - tensor D (tangent r d)ᴴ * T =
        tensor D (Z * (tangent r d)ᴴ - (tangent r d)ᴴ * Z) := by
    simp only [T,tensor,LinearMap.comp_apply,← rightBlock_mul,← map_sub]
    rw [hg.commutator hi j (valid_tangent r d).conjTranspose]
  rw [universal, Finset.mul_sum, Finset.sum_mul,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ ((transfer_lie (valid_tangent r j) D).trans ?_)
  · apply Finset.sum_congr rfl
    intro d _
    rw [← mul_assoc, (blockCommute _ _).symm.eq, mul_assoc, mul_assoc,
      ← mul_sub,hc]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_sub,leftBlock_mul,leftBlock_mul,sub_mul,mul_assoc,mul_assoc,
    (tensorCommute _ _ _).eq]
  simp only [mul_assoc]

def higher (r : Bool) (D : Dir.{u} n → Module.End Coefficient.{u} V) (m : ℕ) :=
  (universal r D ^ m).trace

lemma Generators.higher_lie (hg : Generators i D) (hi : Function.Injective i) (j : Dir.{u} n)
    (m : ℕ) : Commute (D j) (higher r D m) :=
  trace_commutator _ (complexMatrix n (tangent r j)) (universal r D) (hg.univ_lie hi j) m


end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIHCFrame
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


open HarishChandra BUFM.Jacquet
variable {F : Submodule Coefficient.{u} V}

lemma stage_inf (X : CMats.{u} n) (k : ℕ) (x : V) (hx : x ∈ stage D F k) :
    infinitesimal D X x ∈ stage D F (k+1) := by
  rw [inf_eq,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro d _
  rw [LinearMap.smul_apply]
  exact ((stage D F (k+1)).restrictScalars ℝ).smul_mem _ (stage.image D _ d hx)

lemma Generators.stage_preserved (hg : Generators i D) (h : SmoothBounded B i)
    (hk : Preserved B.compact F) (k : ℕ) : Preserved B.compact (stage D F k) := by
  induction k with
  | zero => exact hk
  | succ k ih =>
    intro g
    apply step.apply
    · exact fun x hx => step.base _ _ (ih _ x hx)
    intro d x hx
    have he : B.compact g * D d =
        infinitesimal D (adj (g⁻¹).val (tangent r d)) * B.compact g := by
      have t := congrArg (fun M => B.compact g * M * B.compact g)
        (hg.covariant h d g⁻¹)
      dsimp only at t
      rw [← mul_assoc (B.compact g) (B.compact g⁻¹),← map_mul,mul_inv_cancel,map_one,
        one_mul, mul_assoc (B.compact g) _ (B.compact g),
        mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one] at t
      exact t
    rw [← End.mul_apply,he,End.mul_apply]
    exact stage_inf _ _ _ (ih _ _ hx)

lemma Generators.skew_stage (hg : Generators i D) (h : SmoothBounded B i)
    (hf : FiniteDimensional Coefficient.{u} F) (hk : Preserved B.compact F)
    {X : CMats.{u} n} (hx : Valid r X) (hs : Xᴴ = -X) (k : ℕ) :
    ∀ v ∈ stage D F k, infinitesimal D X v ∈ stage D F k :=
  hg.compact h (stage.finite D hf k) (hg.stage_preserved h hk k) hx hs

abbrev Positive.{a} (n : ℕ) := {d : Dir.{a} n // d.1 < d.2.1}

def upperOps (D : Dir.{u} n → Module.End Coefficient.{u} V) :
    Positive.{u} n → Module.End Coefficient.{u} V := fun d => D d.val

def radial (D : Dir.{u} n → Module.End Coefficient.{u} V) :
    Ix.{u} n → Module.End Coefficient.{u} V := fun j => D (j,j,false)

lemma Generators.radial_commute (hg : Generators i D) (hi : Function.Injective i)
    (j k : Ix.{u} n) : Commute (radial D j) (radial D k) := by
  apply sub_eq_zero.mp
  unfold radial
  rw [hg.bracket hi]
  simp only [tangent, ← diagonal_slot, diagonal_mul_diagonal, mul_comm]
  rw [sub_self,map_zero]

lemma Generators.stage_commute (hg : Generators i D) (hi : Function.Injective i)
    (T : Dir.{u} n) (k : ℕ) (x : V) (hx : x ∈ stage D F k) (d : Dir.{u} n) :
    D T (D d x) - D d (D T x) ∈ stage D F (k+1) := by
  rw [← End.mul_apply,← End.mul_apply,← LinearMap.sub_apply,hg.bracket hi]
  exact stage_inf _ k _ hx

lemma Generators.radial_drop (hg : Generators i D) (hi : Function.Injective i)
    (j : Ix.{u} n) :
    ∀ k, ∀ v ∈ drop D (upperOps D) F k, radial D j v ∈ drop D (upperOps D) F (k+1) :=
  drop.mul (fun k _ hx => stage.image _ _ _ hx)
    (fun d k _ hx => hg.stage_commute hi _ _ _ hx _)


end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIHCCovariant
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


open HarishChandra

lemma left_push (g : group.{u} r n) (X : CMats.{u} n) :
    leftBlock n V (adj g⁻¹ X) * leftBlock n V g.val.val =
      leftBlock n V g.val.val * leftBlock n V X := by
  rw [← leftBlock_mul, ← leftBlock_mul, adj, inv_inv, mul_assoc _ (g⁻¹).val.val,
    show (g⁻¹).val.val * g.val.val = 1 from g.val.inv_val, mul_one]

lemma Generators.tensor_shift (hg : Generators i D) (h : SmoothBounded B i)
    (k : rotations.{u} r n) {X : CMats.{u} n} (hx : Valid r X) :
    tensor D X * rightBlock n V (B.compact k) =
    rightBlock n V (B.compact k) * tensor D (adj k.val X) := by
  simp only [tensor,LinearMap.comp_apply,← rightBlock_mul,hg.conjugate h hx k]

lemma Generators.univ_compact (hg : Generators i D) (h : SmoothBounded B i)
    (k : rotations.{u} r n) :
    Commute (rightBlock n V (B.compact k) * leftBlock n V k.val.val.val) (universal r D) := by
  let R := rightBlock n V (B.compact k)
  let G := leftBlock n V k.val.val.val
  have hR : universal r D * R = R *
      (∑ d, leftBlock n V (tangent r d) * tensor D (adj k.val (tangent r d)ᴴ)) := by
    rw [universal, Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [mul_assoc,hg.tensor_shift h k (valid_tangent r d).conjTranspose,
      ← mul_assoc,(blockCommute _ _).eq,mul_assoc]
  rw [transfer_adj] at hR
  change R * G * universal r D = universal r D * (R * G)
  rw [← mul_assoc (universal r D),hR,mul_assoc,mul_assoc]
  apply congrArg (R * ·)
  rw [universal,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_assoc (leftBlock n V (adj k.val⁻¹ _)),(tensorCommute _ _ _).symm.eq,
    ← mul_assoc (leftBlock n V (adj k.val⁻¹ _)),left_push, mul_assoc]

lemma Generators.higher_compact (hg : Generators i D) (h : SmoothBounded B i)
    (m : ℕ) : Centralizes B.compact (higher r D m) := by
  intro k x
  have hm := trace_equivariant (B.compact k) (complexMatrix n k.val.val.val)
    (complexMatrix n (k.val⁻¹).val.val) (universal r D)
    (by rw [← map_mul,show k.val.val.val * (k.val⁻¹).val.val = 1 from k.val.val.val_inv,map_one])
    (by rw [← map_mul,show (k.val⁻¹).val.val * k.val.val.val = 1 from k.val.val.inv_val,map_one])
    (hg.univ_compact h k) m
  exact DFunLike.congr_fun hm.symm.eq x

lemma Generators.higher_scalar (hg : Generators i D) (h : SmoothBounded B i) (m : ℕ) :
    ∃ c : Coefficient.{u}, ∀ x : V, higher r D m x = c • x := by
  apply B.scalar _ (hg.higher_compact h m)
  intro p hp x
  obtain ⟨X,he⟩ := hg.realize h hp
  have hc : higher r D m * infinitesimal D X = infinitesimal D X * higher r D m := by
    simp only [inf_eq,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
      fun d => (hg.higher_lie h.injective d m).eq]
  rw [he]
  exact DFunLike.congr_fun hc x


end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end


-- RedIHCSplit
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


open HarishChandra BUFM.Jacquet
variable {F : Submodule Coefficient.{u} V}

lemma imag_skew (r : Bool) (a : Ix.{u} n) :
    (tangent r (a,a,true))ᴴ = -tangent r (a,a,true) := by
  rw [tangent,conjTranspose_stdBasisMatrix]
  ext j k
  simp only [stdBasisMatrix,of_apply,Matrix.neg_apply]
  cases r <;> split <;> simp [phase]

lemma real_fixed (r : Bool) (a : Ix.{u} n) :
    (tangent r (a,a,false))ᴴ = tangent r (a,a,false) := by
  rw [tangent,conjTranspose_stdBasisMatrix]
  simp [phase]

lemma Generators.drop_transpose (hg : Generators i D) (hi : Function.Injective i)
    (d : Dir.{u} n) (hle : d.2.1 < d.1) (k : ℕ) (x : V) (hx : x ∈ stage D F k) :
    infinitesimal D (tangent r d)ᴴ x ∈ drop D (upperOps D) F (k+1) := by
  have hm : D (reverseDir n d) x ∈ drop D (upperOps D) F (k+1) :=
    step.image (upperOps D) ⟨reverseDir n d,hle⟩ hx
  rcases adjoint_tangent r d with e|e
  · rw [e,hg.axis_exact hi]
    exact hm
  rw [e,map_neg,LinearMap.neg_apply,hg.axis_exact hi]
  exact Submodule.neg_mem _ hm

lemma Generators.drop_nondiagonal (hg : Generators i D) (h : SmoothBounded B i)
    (hf : FiniteDimensional Coefficient.{u} F) (hk : Preserved B.compact F)
    (d : Dir.{u} n) (hne : d.1 ≠ d.2.1 ∨ d.2.2 = true)
    (k : ℕ) (x : V) (hx : x ∈ stage D F k) :
    D d x ∈ drop D (upperOps D) F (k+1) := by
  rcases lt_trichotomy d.1 d.2.1 with hlt | he | hgt
  · exact step.image (upperOps D) ⟨d,hlt⟩ hx
  · have hi : d.2.2 = true := hne.resolve_left (fun e => e he)
    have ed : d = (d.1,d.1,true) := Prod.ext rfl (Prod.ext he.symm hi)
    rw [ed,← hg.axis_exact h.injective]
    exact drop.base _ _ _ _ (hg.skew_stage h hf hk (valid_tangent r _) (imag_skew _ _) _ _ hx)
  have hv : Valid r (skewPart r d) := (valid_tangent r d).sub (valid_tangent r d).conjTranspose
  have hs : (skewPart r d)ᴴ = -skewPart r d := by
    rw [skewPart,conjTranspose_sub,conjTranspose_conjTranspose,neg_sub]
  have ht := drop.base D (upperOps D) F k (hg.skew_stage h hf hk hv hs k x hx)
  rw [skewPart,map_sub,LinearMap.sub_apply,hg.axis_exact h.injective] at ht
  have h' := (drop D (upperOps D) F (k+1)).add_mem ht (hg.drop_transpose h.injective d hgt k _ hx)
  rwa [sub_add_cancel] at h'

lemma Generators.triangular (hg : Generators i D) (h : SmoothBounded B i)
    (hf : FiniteDimensional Coefficient.{u} F) (hk : Preserved B.compact F) :
    Triangular D (upperOps D) (radial D) F := by
  refine ⟨hg.radial_commute h.injective,hg.radial_drop h.injective,?_⟩
  rintro ⟨a,b,s⟩
  by_cases e : a = b
  · subst b
    cases s
    · exact Or.inr ⟨a,rfl⟩
    exact Or.inl (hg.drop_nondiagonal h hf hk _ (Or.inr rfl))
  exact Or.inl (hg.drop_nondiagonal h hf hk _ (Or.inl e))


end RealOrComplex
end BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.Whittaker
end

end
