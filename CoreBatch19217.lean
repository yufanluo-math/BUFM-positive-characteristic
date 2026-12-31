import CoreBatch19198
import CoreBatch19191
import CoreBatch10692
import TUnfiltered
import CoreBatch10687
import CoreBatch18210
import CoreBatch16145
import CoreBatch19176
import CoreBatch19153


-- IMoveDense
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

open BUFM.Periods.Specializations
variable {C : Type v} [Field C] [Algebra k C] {J : Specializations.Ray k C H}

theorem Moving.scalarCover (hm : Moving δ φ i H t J)
    (ht : t ≠ 0) (hd : ∀ y : D, ∃ n : ℕ, t^n*y ∈ H) :
    ScalarCover δ φ i H := by
  let P := fun z : D ↦ ∃ r : R, φ r=r ∧ δ r=0 ∧ i r=z
  have h0 : P 0 := ⟨0,map_zero _,map_zero _,map_zero _⟩
  have h1 : P 1 := by
    have he := hm.leibniz 1 1
    rw [mul_one,one_mul,mul_one] at he
    exact ⟨1,map_one _,(add_right_eq_self.mp he.symm),map_one _⟩
  have hmul : ∀ {x y}, P x → P y → P (x*y) := by
    rintro _ _ ⟨x,hx,hx',rfl⟩ ⟨y,hy,hy',rfl⟩
    exact ⟨x*y,by rw [map_mul,hx,hy],by rw [hm.leibniz,hx',hy',mul_zero,zero_mul,add_zero],map_mul _ _ _⟩
  have hadd : ∀ {x y}, P x → P y → P (x+y) := by
    rintro _ _ ⟨x,hx,hx',rfl⟩ ⟨y,hy,hy',rfl⟩
    exact ⟨x+y,by rw [map_add,hx,hy],by rw [map_add,hx',hy',zero_add],map_add _ _ _⟩
  intro y
  obtain ⟨n,hn⟩ := hd y
  obtain ⟨z,⟨r,hr,hr',rfl⟩,he⟩ := Specializations.Ray.controlled (P:=P)
    hm.graph hm.ker hm.parameter hm.produces h0 h1 hmul hadd n ⟨t^n*y,hn⟩
  refine ⟨r,hr,hr',?_⟩
  dsimp only at he
  rwa [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero n ht)] at he

theorem IrreducibleObject.cover {G : Set (D →+* D)}
    (hobj : IrreducibleObject ψ A)
    (x : R ⊗[K] V) (hne : x ≠ 0) (hx : x ∈ space h ψ A i l (steps t H) f)
    (hg : Twisted δ φ i l t H G) (hi : Function.Injective i)
    (ht : t ≠ 0) (hp : t∈H) (hl : ∀ a, l a ∈ H)
    (hrat : RatioTest (algebraMap K R) i.toRingHom G)
    (hf : Good f)
    (hs : Lines δ φ i t H v) (hm : Moving δ φ i H t J)
    (hd : ∀ y : D, ∃ n : ℕ, t^n*y ∈ H)
    (hn : IsNilpotent (A : Module.End K V))
    (hb : Balanced v ψ A f ⊤) : Cover h ψ A i l t H f ⊤ :=
  (hobj.frame x hne hx hg hi ht hp hl hrat hf hs hm.leibniz hn hb).cover
    (hm.scalarCover ht hd) hm.leibniz


end BUFM.Periods.FilteredDescent
end

end


-- ISolution
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

namespace SemiLinear
open Finset
variable {k : Type v} {K V : Type u} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[k] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}

open BUFM.Periods.DivisionTower
variable [FiniteDimensional k K] {E : Type u} [Field E] [Algebra k E]

open TensorProduct
variable {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    {I : Type w} [Fintype I] {ξ : I → E →ₐ[k] L}
    {R : Type u} [CommRing R] [Algebra K R] [Algebra k R] [IsScalarTower k K R]

variable {D : Type u} [Field D] [Algebra K D] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {S : Type x} [CommRing S] [Algebra k S] {inc : S →ₐ[k] R} {j : K →ₐ[k] S}
    {A : Type y} [Field A] [Algebra k A] {P : Window k E A S D}
    {q : E →ₐ[k] A} {d : ℤ} {H : Subring D} {t : D}
namespace Model

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
variable {δ : R →ₗ[k] R} {φ : R →ₐ[k] R} {h : Compatible δ φ σ}

theorem constant_frob (M : Model ψ E) (h : Compatible δ φ σ)
    (hj : ∀ a, inc (j a) = algebraMap K R a)
    {τ : S →ₐ[k] S} (hφ : ∀ a, φ (inc a) = inc (τ a)) (y : S ⊗[k] E) :
    frob h ψ (M.real R (Ext.op E inc y)) =
      M.real R (Ext.op E inc (Ext.op E j M.m.val * Ext.op E τ y)) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero,mul_zero]
  | add y z hy hz => simp only [map_add,mul_add,hy,hz]
  | tmul a b =>
    rw [Ext.op_tmul,real_tmul,frob_pure,M.semilinear,hφ,Ext.op_tmul,Ext.op_tmul,map_one]
    have eq : Ext.op E j M.m.val * (τ a ⊗ₜ[k] b) =
        Ext.op E j (M.m.val * (1 ⊗ₜ[k] b)) * Ext.left k S E (τ a) := by
      rw [map_mul,Ext.op_tmul,map_one,mul_assoc]
      change _= _ * ((1 ⊗ₜ[k] b)*(τ a ⊗ₜ[k] (1:E)))
      rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]
    have op (u : K ⊗[k] E) : Ext.op E inc (Ext.op E j u) = Ext.op E (inc.comp j) u := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => rw [map_add,map_add,map_add,hu,hv]
      | tmul u v => rfl
    rw [eq,map_mul (Ext.op E inc),Ext.op_left,op,M.real_algebraic (inc.comp j) hj]

theorem constant_mono (M : Model ψ E) (h : Compatible δ φ σ)
    (hδ : ∀ a, δ (inc a) = 0) (y : S ⊗[k] E) :
    mono h (0 : V →ₗ[K] V) (M.real R (Ext.op E inc y)) = 0 := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add,hy,hz,zero_add]
  | tmul a b =>
    rw [Ext.op_tmul,real_tmul,mono_pure,hδ,LinearMap.zero_apply,tmul_zero,zero_tmul,zero_add]

variable [FiniteDimensional K V] [FiniteDimensional k E] [Nontrivial V]
    [IsAlgClosed A] [Algebra.IsSeparable k E]

theorem constant_solution (M : Model ψ E) (h : Compatible δ φ σ)
    (hj : ∀ a, inc (j a) = algebraMap K R a)
    (hφ : ∀ a, φ (inc a) = inc (P.φ a)) (hδ : ∀ a, δ (inc a) = 0)
    (hi : ∀ x, i (inc x) = P.r x)
    (ρ : (E →ₐ[k] A) → E →ₐ[k] L) (hρ : ∀ s x, l (ρ s x) = P.s (s x))
    {y : S ⊗[k] E} (hne : P.J q y ≠ 0)
    (hfix : Ext.op E j M.m.val * Ext.op E P.φ y = y)
    (hy : ∀ s, weight q t s ^ d * P.J s y ∈ H) :
    ∃ f : ℤ → Submodule L (L ⊗[K] V), Good f ∧ hodge f (⊤ : Submodule K V) = (d:ℚ) ∧
      ∃ x : R ⊗[K] V, x ≠ 0 ∧ frob h ψ x=x ∧ mono h (0 : V →ₗ[K] V) x=0 ∧
        Filtered l t H f (FilteredDescent.push i x) := by
  obtain ⟨hn,f,hg,hd,hx⟩ := M.projected hi ρ hρ hne hy
  refine ⟨f,hg,?_,_,hn,?_,M.constant_mono h hδ y,hx⟩
  · rw [hodge_degree hg.decreasing,Submodule.baseChange_top]
    exact hd
  rw [M.constant_frob h hj hφ,hfix]


end Model
end SemiLinear
end BUFM.Periods.FilteredDescent
end

end


-- SpLocalLines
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

open Unitarize ArchAtPlace LocalArch
open BUFM.Jacquet BUFM.Jacquet.Whittaker BUFM.Jacquet.Whittaker.AtInfinity
open CyclicForms.Journal CyclicForms.Journal.Duality
open BUFM.PositiveBG.SmoothTest
variable {X : IntegralSpace K n} {v : InfinitePlace K}

namespace AtOne
variable {p : ComplexPair.{u} n} {x : Factor K n} {s : Emb K}
open MeasureTheory intervalIntegral

/-- Regularity of continuous one-parameter subgroups by translation of the primitive. -/
theorem one_parameter {R : Type u} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {f : ℝ → R} (hc : Continuous f) (h₀ : f 0 = 1)
    (h : ∀ s t, f (s+t) = f s * f t) : Differentiable ℝ f := by
  let G (u : ℝ) := ∫ t in (0 : ℝ)..u, f t
  have hi (u : ℝ) : IntervalIntegrable f volume 0 u := hc.intervalIntegrable _ _
  have hg (u : ℝ) : HasDerivAt G (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hi u)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have ht := hasDerivAt_iff_tendsto_slope_zero.mp (hg 0)
  have hz : G 0 = 0 := intervalIntegral.integral_same
  simp only [zero_add,hz,sub_zero,h₀] at ht
  obtain ⟨a,ha⟩ : ∃ a, IsUnit (a⁻¹ • G a) :=
    (ht.eventually (Units.isOpen.eventually_mem isUnit_one)).exists
  obtain ⟨u,hu⟩ := ha
  have e (b : ℝ) : f b * u.val = a⁻¹ • (G (b+a) - G b) := by
    rw [hu,mul_smul_comm,show G (b+a) - G b = ∫ x in b..(b+a), f x from
      intervalIntegral.integral_interval_sub_left (hi _) (hi _)]
    have hL := (ContinuousLinearMap.mul ℝ R (f b)).intervalIntegral_comp_comm (hi a)
    change a⁻¹ • (ContinuousLinearMap.mul ℝ R (f b)) (∫ x in (0:ℝ)..a, f x) = _
    rw [← hL]
    change a⁻¹ • (∫ x in (0:ℝ)..a, f b * f x) = _
    simp_rw [← h,intervalIntegral.integral_comp_add_left,add_zero]
  intro b
  have hd : DifferentiableAt ℝ (fun t ↦ a⁻¹ • (G (t+a) - G t)) b :=
    (((hg (b+a)).differentiableAt.comp b (differentiableAt_id.add_const a)).sub
      (hg b).differentiableAt).const_smul _
  apply (hd.mul_const u.inv).congr_of_eventuallyEq
  filter_upwards with t
  rw [← e,mul_assoc,u.val_inv,mul_one]

end AtOne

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

open Unitarize ArchAtPlace LocalArch
open BUFM.Jacquet BUFM.Jacquet.Whittaker BUFM.Jacquet.Whittaker.AtInfinity
open CyclicForms.Journal CyclicForms.Journal.Duality
open BUFM.PositiveBG.SmoothTest
variable {X : IntegralSpace K n} {v : InfinitePlace K}

namespace AtOne
variable {p : ComplexPair.{u} n} {x : Factor K n} {s : Emb K}

/-- A line in GL rather than SL. -/
structure GLPath (v : InfinitePlace K) (n : ℕ) where
  path : ℝ → Factor K n
  start : path 0 = 1
  add : ∀ s t, path (s+t) = path s * path t
  cont : Continuous path
  single : ∀ t, On {v} (path t)

theorem cont_at_slots {f : ℝ → Factor K n}
    (h : ∀ s : Emb K, Continuous (fun t ↦ evaluate s (f t))) : Continuous f := by
  have he {q : ℝ → Factor K n} (hq : ∀ s : Emb K, Continuous (fun t ↦ evaluate s (q t))) :
      Continuous (fun t ↦ (q t).val) := by
    apply continuous_matrix
    intro i j
    apply continuous_induced_rng.mpr
    exact continuous_pi fun s ↦ (Units.continuous_val.comp (hq s)).matrix_elem i j
  apply Units.continuous_iff.mpr
  refine ⟨he h,he (q:=fun t ↦ (f t)⁻¹) ?_⟩
  intro s
  simp only [map_inv]
  exact (h s).inv

theorem continuous_conjugate {f : ℝ → GL (Ix.{u} n) ℂ}
    (hc : Continuous f) : Continuous (fun t ↦ GeneralLinearGroup.map (starRingEnd ℂ) (f t)) := by
  apply Units.continuous_iff.mpr
  refine ⟨(Units.continuous_val.comp hc).matrix_map continuous_star,?_⟩
  simp only [← map_inv]
  exact (Units.continuous_val.comp hc.inv).matrix_map continuous_star

def liftLine (l : HC.Line.{u} (atReal (base v)) n) : GLPath v n where
  path t := put v (l.path t) (l.field t)
  start := by
    unfold put
    generalize_proofs h
    revert h
    rw [l.start]
    intro h
    rw [insert_identity]
    rfl
  add s t := by
    unfold put
    generalize_proofs h h' h''
    revert h
    rw [l.add]
    intro h
    rw [insert_mul (base v) _ _ h' h'' h]
    rfl
  cont := by
    apply cont_at_slots
    intro s
    simp only [put_value,Duality.extend]
    by_cases hs : s = base v
    · simp only [if_pos hs]
      exact l.cont.fst
    simp only [if_neg hs]
    by_cases hm : s = mate (base v)
    · simp only [if_pos hm]
      exact continuous_conjugate l.cont.fst
    simp only [if_neg hm]
    exact continuous_const
  single t := put_slot (l.field t)

end AtOne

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

open Unitarize ArchAtPlace LocalArch
open BUFM.Jacquet BUFM.Jacquet.Whittaker BUFM.Jacquet.Whittaker.AtInfinity
open CyclicForms.Journal CyclicForms.Journal.Duality
open BUFM.PositiveBG.SmoothTest
variable {X : IntegralSpace K n} {v : InfinitePlace K}

namespace AtOne
variable {p : ComplexPair.{u} n} {x : Factor K n} {s : Emb K}

namespace GLPath
variable (q : GLPath v n)

def centerPart : ScalarLine K where
  path t := GeneralLinearGroup.det (q.path (t/n))
  cont := FormTests.gl_det.comp (q.cont.comp (continuous_id.div_const _))
  start := by rw [zero_div,q.start,map_one]
  add s t := by rw [add_div,q.add,map_mul]

def specialPart (t : ℝ) : Factor K n :=
  q.path t * Adelic.scalar n (q.centerPart.path t)⁻¹

theorem special_zero : q.specialPart 0 = 1 := by
  rw [specialPart,q.start,q.centerPart.start,inv_one,map_one,one_mul]

theorem special_cont : Continuous q.specialPart := by
  have hc : Continuous (Adelic.scalar n : (realRing K)ˣ → Factor K n) := FormTests.gl_scalar
  exact q.cont.mul (hc.comp q.centerPart.cont.inv)

theorem special_add (s t : ℝ) : q.specialPart (s+t) = q.specialPart s * q.specialPart t := by
  rw [specialPart,q.add,q.centerPart.add,mul_inv,map_mul,specialPart,specialPart,
    mul_assoc,mul_assoc,← mul_assoc (q.path t),scalar_central _ (q.path t),mul_assoc]

theorem special_det (hn : 0 < n) (t : ℝ) :
    GeneralLinearGroup.det (q.specialPart t) = 1 := by
  have hpow (b : ℝ) (m : ℕ) : q.path b ^ m = q.path (m*b) := by
    induction m with
    | zero => rw [Nat.cast_zero,zero_mul,pow_zero,q.start]
    | succ m ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,q.add]
  have ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [specialPart,map_mul,det_scalar,inv_pow,centerPart]
  change GeneralLinearGroup.det (q.path t) * (GeneralLinearGroup.det (q.path (t/n)) ^ n)⁻¹ = 1
  rw [← map_pow,hpow,mul_div_cancel₀ t ne,mul_inv_cancel]

theorem special_slot (t : ℝ) : On {v} (q.specialPart t) := by
  have off (s : Emb K) (hs : site s ∉ ({v} : Set _)) (u : ℝ) : evaluate s (q.path u) = 1 := by
    rw [← show LocalArch.slot {v} (q.path u) = q.path u from q.single _,eval_slot,if_neg hs]
  apply LocalArch.same
  intro s
  rw [eval_slot]
  split
  · rfl
  next hs =>
    have hz : evalAt s (q.centerPart.path t).val = 1 := by
      change evalAt s (q.path (t/n)).val.det = 1
      rw [RingHom.map_det]
      change (evaluate s (q.path (t/n))).val.det = 1
      rw [off s hs,Units.val_one,Matrix.det_one]
    rw [specialPart,map_mul,off s hs,one_mul,map_inv,map_inv]
    symm
    apply inv_eq_one.mpr
    apply Units.ext
    change (evalAt s).mapMatrix (Matrix.scalar _ _) = 1
    ext i j
    simp [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply,apply_ite (evalAt s),hz]
end GLPath

end AtOne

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

open Unitarize ArchAtPlace LocalArch
open BUFM.Jacquet BUFM.Jacquet.Whittaker BUFM.Jacquet.Whittaker.AtInfinity
open CyclicForms.Journal CyclicForms.Journal.Duality
open BUFM.PositiveBG.SmoothTest
variable {X : IntegralSpace K n} {v : InfinitePlace K}

namespace AtOne
variable {p : ComplexPair.{u} n} {x : Factor K n} {s : Emb K}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem regular_path {f : ℝ → Factor K n} (h : Continuous f) (hz : f 0 = 1)
    (hm : ∀ a b, f (a+b) = f a * f b) : SmoothEntry f := by
  have hf : Differentiable ℝ (fun t ↦ (f t).val) := one_parameter
    (Units.continuous_val.comp h) (congrArg Units.val hz)
    (fun a b ↦ congrArg Units.val (hm a b))
  intro s i j
  have hh := ContinuousLinearMap.differentiable (𝕜:=ℝ) (E:=Mat K n) (F:=ℂ) (coord K i j s)
  exact (hh.comp hf) 0

def GLPath.special (q : GLPath v n) (hn : 0 < n) : Flow K n where
  path := q.specialPart
  start := q.special_zero
  special := q.special_det hn
  forward := regular_path q.special_cont q.special_zero q.special_add
  backward := regular_path q.special_cont.inv (by rw [q.special_zero,inv_one]) (by
    intro a b
    rw [add_comm,q.special_add,_root_.mul_inv_rev])
  add := q.special_add

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents
theorem derivative_on (l : HC.Line.{u} (atReal (base v)) n) :
    ∃ T ∈ factorOps X v, ∀ z : X.V,
      HC.actsAt (base v) (.derive l) z.val (T z).val := by
  obtain ⟨χ,hχ⟩ := X.read.central
  let q := liftLine l
  let a := q.centerPart
  let r := q.special X.positive
  let c := complexLift.{u} (deriv (scalarValue χ a) 0)
  have hr : r.support {v} := q.special_slot
  refine ⟨c • (1 : Op X) + X.minimal.direction r.toArc,
    (factorOps X v).add_mem (Submodule.smul_mem (factorOps X v).toSubmodule c
      (factorOps X v).one_mem) (op_direction hr),?_⟩
  intro z g
  apply (derivative_formula (X:=X) hχ a r.toArc z g.1 g.2).congr_of_eventuallyEq
  filter_upwards with t
  rw [put_action (l.field t)]
  have he : r.path t * Adelic.scalar n (a.path t) = put v _ (l.field t) := by
    change q.path t * Adelic.scalar n (a.path t)⁻¹ * Adelic.scalar n (a.path t) = q.path t
    rw [map_inv,inv_mul_cancel_right]
  rw [mul_assoc,he]
  rfl

end AtOne

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

end


-- SpArchTensor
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

open Unitarize ArchAtPlace LocalArch
open BUFM.Jacquet BUFM.Jacquet.Whittaker BUFM.Jacquet.Whittaker.AtInfinity
open CyclicForms.Journal CyclicForms.Journal.Duality
open BUFM.PositiveBG.SmoothTest
variable {X : IntegralSpace K n} {v : InfinitePlace K}

namespace AtOne
variable {p : ComplexPair.{u} n} {x : Factor K n} {s : Emb K}

theorem test_action (X : IntegralSpace K n)
    (d : HC.MatrixTest.{u} (atReal (base v)) n) :
    ∃ T ∈ factorOps X v, ∀ z : X.V, HC.actsAt (base v) d.val z.val (T z).val := by
  rcases d with ⟨k|l,h⟩
  · exact rotate_on k h
  exact derivative_on l

def fullTest (X : IntegralSpace K n) (v : InfinitePlace K) :
    HC.GLAction.{u} (atReal (base v)) n X.V :=
  fun d ↦ (test_action (v:=v) X d).choose

theorem test_mem (d : HC.MatrixTest.{u} (atReal (base v)) n) :
    fullTest X v d ∈ factorOps X v := (test_action X d).choose_spec.1

theorem test_acts (d : HC.MatrixTest.{u} (atReal (base v)) n) (z : X.V) :
    HC.actsAt (base v) d.val z.val (fullTest X v d z).val := (test_action X d).choose_spec.2 z

variable {M : Submodule Coefficient.{u} X.V}
theorem keeps_of_tests (h : ∀ d, ∀ x ∈ M, fullTest X v d x ∈ M) :
    Keeps (factorOps X v) M := by
  apply keeps_of_gens
  · intro k hk z hz
    obtain ⟨d,hd⟩ := from_compact (X:=X) k hk
    have he : X.minimal.rotate k z = fullTest X v d z :=
      Subtype.ext (action_unique (hd z) (test_acts d z))
    rw [he]
    exact h _ z hz
  intro r hr z hz
  obtain ⟨d,hd⟩ := from_flow (X:=X) r hr
  have he : X.minimal.direction r.toArc z = fullTest X v d z :=
    Subtype.ext (action_unique (hd z) (test_acts d z))
  rw [he]
  exact h _ z hz

def restrictTo (h : AtInfinity.Simple (factorOps X v) M) :
    HC.GLAction.{u} (atReal (base v)) n M :=
  fun d ↦ (fullTest X v d).restrict (h.2.1 _ (test_mem d))

theorem simple (h : AtInfinity.Simple (factorOps X v) M) :
    HC.simpleGL (restrictTo h) := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr h.1,?_⟩
  intro W hw
  have hm : Keeps (factorOps X v) (W.map M.subtype) := by
    apply keeps_of_tests
    rintro d _ ⟨y,hy,rfl⟩
    exact ⟨_,hw d y hy,rfl⟩
  have hinj := Submodule.map_injective_of_injective M.subtype_injective
  rcases h.2.2 _ (M.map_subtype_le W) hm with hb|ht
  · exact Or.inl (hinj (hb.trans (Submodule.map_bot M.subtype).symm))
  exact Or.inr (hinj (ht.trans M.map_subtype_top.symm))

open scoped TensorProduct
theorem splitting (h : AtInfinity.Simple (factorOps X v) M)
    (j : AtInfinity.Joint (factorOps X v)) : HC.split X (base v) (restrictTo h) := by
  obtain ⟨I,e,he⟩ := TensorCopy.tensor_equiv j h
  refine ⟨I →₀ Coefficient.{u},inferInstance,inferInstance,e,?_⟩
  intro d m z
  have ht := test_acts d (e (z ⊗ₜ[Coefficient.{u}] m))
  rw [he _ (test_mem d)] at ht
  exact ht

end AtOne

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

open Unitarize ArchAtPlace LocalArch
open BUFM.Jacquet BUFM.Jacquet.Whittaker BUFM.Jacquet.Whittaker.AtInfinity
open CyclicForms.Journal CyclicForms.Journal.Duality
open BUFM.PositiveBG.SmoothTest
variable {X : IntegralSpace K n} {v : InfinitePlace K}

namespace AtOne
variable {p : ComplexPair.{u} n} {x : Factor K n} {s : Emb K}

/-- The local tensor factor exists as soon as the compact types are finite. -/
theorem decompose (X : IntegralSpace K n) (h : CompactFamily.finiteAtType X.read)
    (v : InfinitePlace K) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module Coefficient.{u} V)
        (D : HC.GLAction.{u} (atReal (base v)) n V),
      HC.split X (base v) D ∧ HC.simpleGL D := by
  obtain ⟨ω,hc⟩ := X.read.central
  have ha := admissible h
  obtain ⟨M,hM⟩ := single_copy (X:=X) hc ha v
  exact ⟨M,inferInstance,inferInstance,restrictTo hM,
    splitting hM (single_joint hc ha v),simple hM⟩

theorem arch_tensor : ArchTensor.{u} := by
  intro n hn K _ _ X hx hs hb hi ht v
  exact decompose X ht v

theorem unitary_split (X : IntegralSpace K n) (hx : OnUnitarySpectrum X.read)
    (v : InfinitePlace K) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module Coefficient.{u} V)
        (D : HC.GLAction.{u} (atReal (base v)) n V),
      HC.split X (base v) D ∧ HC.simpleGL D := by
  obtain ⟨ω,h,hu⟩ := hx
  exact decompose X (finite_at_type X.read h hu) v



end AtOne

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- SpArchLaw
section



/-! # From the local classification at infinity to the four character identities

The comparison formulas are specialized from JrAutoAdamsVogan,
JrAutoSpectrum, JrAutoArchimedean and JrAutoLLCAtInfinity. The only
modularity input here is the explicitly quantified local ArchClassification.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open Duality LocalModule


namespace AdamsVogan
variable {A : InfinityData.{u}}
theorem unitaryFactors (H : AdamsVogan A) (hn : 1 < n) :
    ∃ B : Bool → Model.{u} n, (∀ t, (B t).equivariant t) ∧
      ∀ {F : Type u} [Field F] [NumberField F] (X : IntegralSpace F n)
        (hx : OnUnitarySpectrum X.read) (v : InfinitePlace F),
        (B (atReal (base v))).factor X (base v) (A.component hn X hx v) := by
  obtain ⟨B,hb,hf⟩ := H.packets hn
  refine ⟨B,hb,?_⟩
  intro F _ _ X hx v
  obtain ⟨ω,h,hu⟩ := hx
  have hs := X.read.smooth_of_central h
  have hg := X.read.bounded_of_unitary h hu
  have hi := X.read.infinitesimal_common X.read.infinitesimal
  exact hf X ⟨ω,h,hu⟩ hs hg hi (Spectrum.finite_at_type X.read h hu) v

theorem unitaryInvolution (H : AdamsVogan A) (hn : 1 < n)
    (X : IntegralSpace K n) (Y : IntegralSpace L n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read)
    (χ : ClassChar K) (η : ClassChar L) (hu : IsUnitary χ) (hv : IsUnitary η)
    (v : InfinitePlace K) (w : InfinitePlace L) (a : Operation) (b : Bool)
    (hc : b = true → mate (base v) ≠ base v)
    (he : pulled a b X χ (base v) Y η (base w)) :
    equivalent (fun z ↦ act (Duality.transpose a)
      (parameter (A.component hn X hx v) χ (base v) (if b then LocalType.Logarithm.bar z else z)))
      (parameter (A.component hn Y hy w) η (base w)) := by
  obtain ⟨B,hb,hf⟩ := H.unitaryFactors hn
  have hr : atReal (base v) = atReal (base w) := by simp only [atReal,propext he.1]
  have hbc : b = true → atReal (base v) = false := fun e ↦ decide_eq_false (hc e)
  have hX := (hf X hx v).homogeneous χ hu
  have hY := (hf Y hy w).homogeneous η hv
  rw [← hr] at hY
  have h := (hb _).comparison a b hbc he.2 (sections_nonzero X χ (base v)) hX hY
  obtain ⟨M,hM⟩ := h
  refine ⟨M,fun z ↦ ?_⟩
  have t := hM z
  rwa [dualProjection_eq _ _ _ _ hbc] at t

variable {A : InfinityData.{u}} (H : AdamsVogan A)

include H in
theorem unitaryCentral (hn : 1 < n) (X : IntegralSpace K n)
    (ω : Idelic K →* ℂˣ) (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1)
    (v : InfinitePlace K) (z : ℂˣ) : (ω (1,infiniteFactor (base v) z)).val =
      ∏ i, A.characters.row hn X ⟨ω,h,hu⟩ v i z := by
  let hx : OnUnitarySpectrum X.read := ⟨ω,h,hu⟩
  let r := A.component hn X hx v
  have t := H.unitaryInvolution hn X X hx hx (trivialCharacter K) (h.split X.read.discrete)
    (trivial_unitary K) (split_unitary X h hu) v v .central false (by simp)
    (central_pull X h (base v))
  have hs := t.second z
  change GeneralLinearGroup.det (matrix r z) / (1:ℂˣ) = ω (1,infiniteFactor (base v) z) at hs
  rw [div_one] at hs
  exact (congrArg Units.val hs.symm).trans ((det_matrix r z).trans (A.prod hn X hx v z).symm)

include H in
theorem unitaryTwist (hn : 1 < n) (X Y : IntegralSpace K n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read) (χ : ClassChar K)
    (hu : IsUnitary χ) (he : X.read.twist χ = Y.read) (v : InfinitePlace K) (z : ℂˣ) :
    twistAt χ (base v) z * (∑ i, A.characters.row hn X hx v i z) =
      ∑ i, A.characters.row hn Y hy v i z := by
  have he' : twistSpace X χ = Y := congrArg ClassicalSpace.ordinary he
  subst Y
  let r := A.component hn X hx v
  let r' := A.component hn (twistSpace X χ) hy v
  have t := H.unitaryInvolution hn X _ hx hy χ χ.inverse hu (inverse_unitary hu) v v
    .tensor false (by simp) (tensor_pull X χ (base v))
  have hs := t.first z
  change (act .central (parameter r χ (base v) z)).1.val.trace = (matrix r' z).val.trace at hs
  rw [tensor_trace] at hs
  change twistAt χ (base v) z * (matrix r z).val.trace = _ at hs
  rw [trace_matrix,trace_matrix] at hs
  exact (congrArg (twistAt χ (base v) z * ·) (r.sum z)).trans (hs.trans (r'.sum z).symm)

include H in
theorem unitaryTransport [Algebra K L] (hn : 1 < n) (X : IntegralSpace K n) (Y : IntegralSpace L n)
    (hx : OnUnitarySpectrum X.read) (hy : OnUnitarySpectrum Y.read)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b)
    (he : X.read.transport f hf = Y.read) (v : InfinitePlace L) (z : ℂˣ) :
    (∑ i, A.characters.oriented hn X hx ((base v).comp f.toAlgHom) i z) =
      ∑ i, A.characters.row hn Y hy v i z := by
  have he' : along f hf X = Y := congrArg ClassicalSpace.ordinary he
  subst Y
  let s := (base v).comp f.toAlgHom
  let r := A.component hn X hx (site s)
  let r' := A.component hn (along f hf X) hy v
  have t := H.unitaryInvolution hn X _ hx hy (trivialCharacter K) (trivialCharacter L)
    (trivial_unitary K) (trivial_unitary L) (site s) v .fixed (reversed s)
    (reverse_complex s) (along_pull f hf X (base v))
  have hs := t.first z
  change (matrix r (if reversed s then LocalType.Logarithm.bar z else z)).val.trace =
    (matrix r' z).val.trace at hs
  rw [reverse_orient,trace_matrix,trace_matrix] at hs
  exact (r.sum (orient s z)).trans (hs.trans (r'.sum z).symm)

include H in
theorem compatibles : A.characters.Compatibilities where
  real hn X hx v hv z := by
    let r := A.component hn X hx v
    exact (r.sum _).trans (((H.real hn X hx v hv).at_real.trace z).trans (r.sum z).symm)
  determinant := H.unitaryCentral
  tensor := H.unitaryTwist
  places := H.unitaryTransport

end AdamsVogan

namespace Archimedean
variable {A : InfinityData.{u}}

theorem unitaryAdamsVogan (H : Archimedean A) : AdamsVogan A where
  real hn X hx v hv := by
    obtain ⟨B,_,h⟩ := H hn
    obtain ⟨ω,hω,hu⟩ := hx
    have hs := X.read.smooth_of_central hω
    have hb := X.read.bounded_of_unitary hω hu
    have hi := X.read.infinitesimal_common X.read.infinitesimal
    exact (h X ⟨ω,hω,hu⟩ hs hb hi (Spectrum.finite_at_type X.read hω hu) v).real hv
  packets hn := by
    obtain ⟨B,hb,h⟩ := H hn
    exact ⟨fun t ↦ (B t).packets.model,fun t ↦ (hb t).equivariant,
      fun X hx hs hg hi ht v ↦ (h X hx hs hg hi ht v).sections⟩

end Archimedean

namespace ArchClassification
variable (C : ArchClassification.{u})

theorem exists_realized (hn : 1 < n)
    (X : IntegralSpace K n) (hx : OnUnitarySpectrum X.read) (v : InfinitePlace K) :
    ∃ P, C.hasParameter hn X v P := by
  obtain ⟨ω,h,hu⟩ := hx
  obtain ⟨V,_,_,D,hd,hsimple⟩ := Spectrum.AtOne.unitary_split X ⟨ω,h,hu⟩ v
  obtain ⟨P,hP⟩ := C.classify hn D hsimple ⟨K,_,_,X,⟨ω,h,hu⟩,v,rfl,hd⟩
  exact ⟨P,V,_,_,D,hd,hP⟩

def parameterAt (hn : 1 < n)
    (X : IntegralSpace K n) (hx : OnUnitarySpectrum X.read) (v : InfinitePlace K) :
    FullWeil.Data (atReal (base v)) n :=
  (C.exists_realized hn X hx v).choose

theorem match_realized (hn : 1 < n)
    (X : IntegralSpace K n) (hx : OnUnitarySpectrum X.read) (v : InfinitePlace K) :
    C.hasParameter hn X v (C.parameterAt hn X hx v) :=
  (C.exists_realized hn X hx v).choose_spec

def realizedData : InfinityData.{u} where
  component hn X hx v := (C.parameterAt hn X hx v).base

theorem realizedCorrespondence :
    FullCorrespondence (C.realizedData) := by
  intro r hr
  refine ⟨C.table hr,C.natural hr,?_⟩
  intro F _ _ X hx _ _ _ _ v
  obtain ⟨V,_,_,D,hd,hP⟩ := C.match_realized hr X hx v
  exact ⟨V,_,_,D,C.parameterAt hr X hx v,hd,hP,rfl⟩


theorem compatibilities : C.realizedData.characters.Compatibilities :=
  (Archimedean.unitaryAdamsVogan (FullCorrespondence.archimedean C.realizedCorrespondence)).compatibles

theorem spectrum_realized : C.realizedData.characters.SpectrumLaws :=
  C.compatibilities.full

end ArchClassification

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- ACAngular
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
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType
/-- Divide an integral angular weight as evenly as possible among n coordinates. -/
def winding (k : ℤ) (i : Fin n) : ℤ := (k + i.val) / (n:ℤ)

theorem winding_sum (hn : 0 < n) (k : ℤ) :
    ∑ i : Fin n, winding k i = k := by
  have hne : (n:ℤ) ≠ 0 := by omega
  have hs (b : ℤ) : (∑ i : Fin n, winding (b+1) i) =
      (∑ i : Fin n, winding b i) + 1 := by
    let f : ℕ → ℤ := fun j ↦ (b+j)/(n:ℤ)
    have he : f n = f 0 + 1 := by
      simpa only [f,one_mul,Nat.cast_zero,add_zero] using Int.add_mul_ediv_right b 1 hne
    have ht : (∑ i ∈ range n, f (i+1)) + f 0 = (∑ i ∈ range n, f i) + f n :=
      (sum_range_succ' f n).symm.trans (sum_range_succ f n)
    have h : (∑ i ∈ range n, f (i+1)) = (∑ i ∈ range n, f i) + 1 := by omega
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ f (i+1)), ← Fin.sum_univ_eq_sum_range f] at h
    convert h using 2
    simp only [winding,f,Nat.cast_add,Nat.cast_one]
    ring_nf
  induction k using Int.inductionOn' (b:=0) with
  | H0 =>
    apply Finset.sum_eq_zero
    intro i _
    apply Int.ediv_eq_zero_of_lt <;> omega
  | Hs b _ h => rw [hs,h]
  | Hp b _ h =>
    have := hs (b-1)
    rw [sub_add_cancel,h] at this
    omega

theorem winding_shift (k m : ℤ) (i : Fin n) :
    winding (k + n*m) i = winding k i + m := by
  unfold winding
  rw [show k + n*m+i.val = (k+i.val)+m*n by ring, Int.add_mul_ediv_right]
  exact ne_of_gt (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt))

theorem winding_opposite (k : ℤ) (i : Fin n) :
    winding (-k) i.rev = -winding k i := by
  have hn : 0 < (n:ℤ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have he : (i.rev.val:ℤ) = n - (i.val:ℤ) - 1 := by rw [Fin.val_rev]; omega
  unfold winding
  rw [he, Int.ediv_eq_iff_of_pos hn, neg_mul]
  have h := (Int.ediv_eq_iff_of_pos hn).mp (rfl :
    (k+i.val)/(n:ℤ) = (k+i.val)/(n:ℤ))
  omega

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
theorem on_all (z : ℂˣ) : ∃ t : ℂ, z = cover t :=
  ⟨Complex.log z.val, Units.ext (Complex.exp_log z.ne_zero).symm⟩

theorem bar_cover (z : ℂ) : bar (cover z) = cover (conj z) :=
  Units.ext (Complex.exp_conj z).symm

def angular (c : Character) := c.difference.choose

theorem angular_eq (c : Character) : (angular c : ℂ) = c.first - c.second :=
   c.difference.choose_spec.symm

def reflect (c : Character) : Character :=
  parameter c.second c.first ⟨-angular c, by push_cast; rw [angular_eq];ring⟩

@[simp] theorem reflect_first (c : Character) : (reflect c).first = c.second := (indices _ _ _).1
@[simp] theorem reflect_second (c : Character) : (reflect c).second = c.first := (indices _ _ _).2

theorem reflect_eval (c : Character) (z : ℂˣ) : (reflect c).χ z = c.χ (bar z) := by
  obtain ⟨t,rfl⟩ := on_all z
  rw [bar_cover,Character.lift, Character.lift, reflect_first,reflect_second,value,value,
    starRingEnd_self_apply,add_comm]

def tensor (c d : Character) : Character :=
  ⟨c.χ * d.χ,c.regular.mul d.regular⟩

theorem tensor_eval (c d : Character) (z : ℂˣ) :
    (tensor c d).χ z = c.χ z * d.χ z := rfl

theorem tensor_indices (c d : Character) :
    (tensor c d).first = c.first + d.first ∧ (tensor c d).second = c.second + d.second := by
  apply Character.unique
  intro z
  rw [tensor_eval,Character.lift,Character.lift,value,value,value,← Complex.exp_add]
  congr 1
  ring

theorem tensor_angular (c d : Character) : angular (tensor c d) = angular c + angular d := by
  apply Int.cast_injective (α:=ℂ)
  rw [Int.cast_add, angular_eq,angular_eq,angular_eq,(tensor_indices c d).1,(tensor_indices c d).2]
  ring

theorem reflect_angular (c : Character) : angular (reflect c) = -angular c := by
  apply Int.cast_injective (α:=ℂ)
  rw [Int.cast_neg,angular_eq,angular_eq,reflect_first,reflect_second]
  ring

theorem character_eq {c d : Character} (h : ∀ z, c.χ z = d.χ z) : c = d := by
  obtain ⟨c,hc⟩ := c
  obtain ⟨d,hd⟩ := d
  cases (MonoidHom.ext h : c = d)
  rfl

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
def RadialShift (n : ℕ) (c : Character) := (c.first+c.second) / (2*n)

def balanced (c : Character) : Row n :=
  fun i ↦ parameter (RadialShift n c + winding (angular c) i / 2)
    (RadialShift n c - winding (angular c) i / 2) ⟨winding (angular c) i, by ring⟩

theorem balanced_first (c : Character) (i : Fin n) :
    (balanced c i).first = RadialShift n c + winding (angular c) i / 2 := (indices _ _ _).1
theorem balanced_second (c : Character) (i : Fin n) :
    (balanced c i).second = RadialShift n c - winding (angular c) i / 2 := (indices _ _ _).2

theorem balanced_reflect (c : Character) (i : Fin n) :
    balanced (reflect c) (Fin.revPerm i) = reflect (balanced c i) := by
  have hr : RadialShift n (reflect c) = RadialShift n c := by
    rw [RadialShift,RadialShift,reflect_first,reflect_second,add_comm]
  apply determine <;>
    simp only [reflect_first,reflect_second,balanced_first,balanced_second,reflect_angular,
      Fin.revPerm_apply,winding_opposite, Int.cast_neg,hr] <;> ring

theorem balanced_sums (hn : 0 < n) (c : Character) :
    (∑ i : Fin n, (balanced c i).first) = c.first ∧
      (∑ i : Fin n, (balanced c i).second) = c.second := by
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor <;> simp only [balanced_first,balanced_second,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.sum_div,← Int.cast_sum,winding_sum hn,angular_eq,RadialShift] <;>
    field_simp <;> ring

def determinant (c : Character) (x : Row n) : Prop := ∀ z, c.χ z = ∏ i, (x i).χ z

theorem determinant_of_sums {x : Row n} {c : Character}
    (h : (∑ i, (x i).first) = c.first ∧ (∑ i, (x i).second) = c.second) :
    determinant c x := by
  intro z
  obtain ⟨t,rfl⟩ := on_all z
  simp only [Character.lift,value, ← Complex.exp_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, h.1,h.2]

theorem balanced_det (hn : 0 < n) (c : Character) :
    determinant c (balanced (n:=n) c) :=
  determinant_of_sums (balanced_sums hn c)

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
def Twisted (n : ℕ) (c d t : Character) : Prop :=
  ∀ z, d.χ z = c.χ z * t.χ z ^ n

theorem Twisted.weights {c d t : Character} (h : Twisted n c d t) :
    d.first = c.first + n * t.first ∧ d.second = c.second + n * t.second := by
  apply Character.unique
  intro z
  rw [h,Character.lift,Character.lift,value,value,value,← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  ring

theorem Twisted.shift {c d t : Character} (h : Twisted n c d t) :
    angular d = angular c + n * angular t := by
  apply Int.cast_injective (α:=ℂ)
  push_cast
  rw [angular_eq,angular_eq,angular_eq,h.weights.1,h.weights.2]
  ring

theorem Twisted.radial {c d t : Character} (h : Twisted n c d t) (hn : 0 < n) :
    RadialShift n d = RadialShift n c + (t.first+t.second) / 2 := by
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [RadialShift,RadialShift,h.weights.1,h.weights.2]
  field_simp
  ring

theorem Twisted.balanced_eq {c d t : Character} (h : Twisted n c d t) (i : Fin n) :
    balanced d i = tensor (balanced c i) t := by
  have hn := Nat.zero_lt_of_lt i.isLt
  apply determine
  all_goals simp only [balanced_first,balanced_second,h.radial hn,(tensor_indices _ _).1,
    (tensor_indices _ _).2,h.shift, winding_shift,Int.cast_add,angular_eq t]
  all_goals ring

theorem unitary_shift {t : Character} (h : ∀ z, ‖t.χ z‖ = 1) :
    t.first.re + t.second.re = 0 := by
  have he := h (cover 1)
  rw [Character.lift,value,map_one,mul_one,mul_one,Complex.norm_exp, Complex.add_re,
    Real.exp_eq_one_iff] at he
  exact he

end BUFM.ArchCharacter
end


end


-- ACInverse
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
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType
/-- Two polynomials in the spectral variable encode the characters
on the trace-zero Lie algebra. -/
structure Spectra where
  left : Polynomial ℂ
  right : Polynomial ℂ

def Spectra.flip (p : Spectra) : Spectra := ⟨p.right,p.left⟩
def centered (a : ℂ) (f : Fin n → ℂ) : Fin n → ℂ := fun i ↦ f i - a / n

structure Realizes (p : Spectra) (c : Character) (x : Row n) : Prop where
  strip : regular x
  det : determinant c x
  left : spectralPolynomial (centered c.first (fun i ↦ (x i).first)) = p.left
  right : spectralPolynomial (centered c.second (fun i ↦ (x i).second)) = p.right

theorem recover_centered {a : ℂ} {x y : Fin n → ℂ}
    (h : spectralPolynomial (centered a x) = spectralPolynomial (centered a y)) :
    spectrum x = spectrum y := by
  have hm := congrArg Polynomial.roots h
  rw [spectralPolynomial_roots,spectralPolynomial_roots] at hm
  have ht := congrArg (Multiset.map (fun z ↦ z + a/n)) hm
  simpa only [spectrum,Multiset.map_map,Function.comp_def,centered,sub_add_cancel] using ht

theorem Realizes.unique {p : Spectra} {c : Character} {x y : Row n} (h : Realizes p c x)
    (k : Realizes p c y) : ∃ e : Equiv.Perm (Fin n), ∀ i, y (e i) = x i :=
  match_characters h.strip k.strip (recover_centered (h.left.trans k.left.symm))
    (recover_centered (h.right.trans k.right.symm))

theorem Realizes.reflected {p : Spectra} {c : Character} {x : Row n} (h : Realizes p c x) :
    Realizes p.flip (reflect c) (fun i ↦ reflect (x i)) where
  strip i := by
    obtain ⟨_,h1,h2⟩ := h.strip i
    refine ⟨Character.difference _,?_,?_⟩ <;> rw [reflect_first,reflect_second,add_comm] <;> assumption
  det z := by simp only [reflect_eval]; exact h.det _
  left := by simpa only [reflect_first] using
    (show spectralPolynomial (centered c.second (fun i ↦ (x i).second)) = p.flip.left from h.right)
  right := by simpa only [reflect_second] using
    (show spectralPolynomial (centered c.first (fun i ↦ (x i).first)) = p.flip.right from h.left)

theorem Realizes.twist {p : Spectra} {c d t : Character} {x : Row n}
    (h : Realizes p c x) (ht : Twisted n c d t) (hu : ∀ z, ‖t.χ z‖ = 1) :
    Realizes p d (fun i ↦ tensor (x i) t) where
  strip i := by
    obtain ⟨_,h1,h2⟩ := h.strip i
    obtain ⟨hl,hr⟩ := tensor_indices (x i) t
    refine ⟨Character.difference _,?_,?_⟩ <;> rw [hl,hr,Complex.add_re,Complex.add_re] <;>
      linarith [unitary_shift hu]
  det z := by
    rw [ht, h.det, show (∏ i, (tensor (x i) t).χ z) =
      (∏ i, (x i).χ z) * (∏ _ : Fin n, t.χ z) from prod_mul_distrib]
    simp
  left := by
    rw [← h.left]
    congr 1
    ext i : 1
    have hne : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
    simp only [centered,ht.weights.1,(tensor_indices _ _).1]
    field_simp
    ring
  right := by
    rw [← h.right]
    congr 1
    ext i : 1
    have hne : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
    simp only [centered,ht.weights.2,(tensor_indices _ _).2]
    field_simp
    ring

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
def negative (c : Character) : Character :=
  parameter (-c.first) (-c.second) ⟨-angular c,by rw [Int.cast_neg,angular_eq];ring⟩

theorem negative_eval (c : Character) (z : ℂˣ) :
    (negative c).χ z = (c.χ z)⁻¹ := by
  obtain ⟨t,rfl⟩ := on_all z
  rw [Character.lift,Character.lift]
  have e : (negative c).first = -c.first ∧ (negative c).second = -c.second :=
    indices _ _ _
  rw [e.1,e.2,value,value,← Complex.exp_neg]
  congr 1
  ring

theorem Twisted.inv {c d t : Character} (h : Twisted n c d t) : Twisted n d c (negative t) := by
  intro z
  have hn : t.χ z ≠ 0 := (isUnit_iff_ne_zero.mp ((Group.isUnit z).map t.χ))
  rw [negative_eval,h,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero n hn),mul_one]

@[simp] theorem twice_reflect (c : Character) : reflect (reflect c) = c :=
  determine (by simp) (by simp)

@[simp] theorem Spectra.twice (p : Spectra) : p.flip.flip = p := rfl

def Possible (n : ℕ) (p : Spectra) (c : Character) : Prop := ∃ x : Row n, Realizes p c x

theorem possible_flip {p : Spectra} {c : Character} :
    Possible n p.flip (reflect c) ↔ Possible n p c := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨fun i ↦ reflect (x i), ?_⟩
    simpa only [Spectra.twice,twice_reflect] using h.reflected
  rintro ⟨x,h⟩
  exact ⟨_, h.reflected⟩

theorem possible_twist {p : Spectra} {c d t : Character} (h : Twisted n c d t)
    (hu : ∀ z, ‖t.χ z‖ = 1) : Possible n p d ↔ Possible n p c := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,hx.twist h.inv fun z ↦ by rw [negative_eval,norm_inv,hu,inv_one]⟩
  rintro ⟨x,hx⟩
  exact ⟨_,hx.twist h hu⟩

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
/-- This is a total extension of the inverse spectral map. The second
branch only specifies a value away from the image. It is not a
classification theorem. Use Realizes.recovery to certify the value
on any actual parameter. -/
def decode (n : ℕ) (p : Spectra) (c : Character) : Row n :=
  if h : Possible n p c then h.choose else balanced c

theorem computed {p : Spectra} {c : Character} (h : Possible n p c) :
    Realizes p c (decode n p c) := by
  rw [decode,dif_pos h]
  exact h.choose_spec

theorem Realizes.recovery {p : Spectra} {c : Character} {x : Row n}
    (h : Realizes p c x) : ∃ e : Equiv.Perm (Fin n), ∀ i, decode n p c (e i) = x i :=
  h.unique (computed ⟨_,h⟩)

theorem decode_det (hn : 0 < n) (p : Spectra) (c : Character) :
    determinant c (decode n p c) := by
  by_cases h : Possible n p c
  · exact (computed h).det
  rw [decode,dif_neg h]
  exact balanced_det hn c

theorem decode_reflect (n : ℕ) (p : Spectra) (c : Character) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, decode n p.flip (reflect c) (e i) =
      reflect (decode n p c i) := by
  by_cases h : Possible n p c
  · exact (computed h).reflected.recovery
  simp only [decode,dif_neg h, dif_neg (mt possible_flip.mp h)]
  exact ⟨Fin.revPerm, balanced_reflect c⟩

theorem decode_twist (p : Spectra) {c d t : Character} (ht : Twisted n c d t)
    (hu : ∀ z, ‖t.χ z‖ = 1) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, decode n p d (e i) = tensor (decode n p c i) t := by
  by_cases h : Possible n p c
  · exact ((computed h).twist ht hu).recovery
  have ha : ¬Possible n p d := mt (possible_twist ht hu).mp h
  simp only [decode,dif_neg h, dif_neg ha]
  exact ⟨Equiv.refl _,ht.balanced_eq⟩

def total (x : Row n) (z : ℂˣ) := ∑ i, (x i).χ z

theorem total_reflect (n : ℕ) (p : Spectra) (c : Character) (z : ℂˣ) :
    total (decode n p.flip (reflect c)) z = total (decode n p c) (bar z) := by
  obtain ⟨e,he⟩ := decode_reflect n p c
  rw [total,← Equiv.sum_comp e]
  simp only [he,reflect_eval,total]

theorem total_twist (p : Spectra) {c d t : Character} (ht : Twisted n c d t)
    (hu : ∀ z, ‖t.χ z‖ = 1) (z : ℂˣ) :
    t.χ z * total (decode n p c) z = total (decode n p d) z := by
  obtain ⟨e,he⟩ := decode_twist p ht hu
  rw [mul_comm,total,total,← Equiv.sum_comp e (fun i ↦ (decode n p d i).χ z),sum_mul]
  simp only [he,tensor_eval]

end BUFM.ArchCharacter
end


end


-- SCOperators
section




set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 3200000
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
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal
open Duality LocalModule

namespace Infinitesimal
open BUFM.ArchCharacter


/-- A local test group independent of the number field. -/
def special (m : ℕ) : Subgroup (ComplexPair.{u} m) where
  carrier := {q | GeneralLinearGroup.det q.1 = 1 ∧ q.2 = 1}
  one_mem' := ⟨map_one _, rfl⟩
  mul_mem' {x y} (hx : GeneralLinearGroup.det x.1 = 1 ∧ x.2 = 1)
      (hy : GeneralLinearGroup.det y.1 = 1 ∧ y.2 = 1) := by
    change GeneralLinearGroup.det (x.1*y.1) = 1 ∧ x.2*y.2 = 1
    rw [map_mul,hx.1,hx.2,hy.1,hy.2,one_mul]
    exact ⟨rfl,rfl⟩
  inv_mem' {x} (hx : GeneralLinearGroup.det x.1 = 1 ∧ x.2 = 1) := by
    change GeneralLinearGroup.det x.1⁻¹ = 1 ∧ x.2⁻¹ = 1
    rw [map_inv,hx.1,hx.2,inv_one]
    exact ⟨rfl,rfl⟩

def barPoint (q : special.{u} n) : special.{u} n := by
  refine ⟨Duality.conjugation q.val, ?_⟩
  change GeneralLinearGroup.det (GeneralLinearGroup.map (starRingEnd ℂ) q.val.1) = 1 ∧
    LocalType.Logarithm.bar q.val.2 = 1
  rw [GeneralLinearGroup.map_det, q.prop.1, q.prop.2,map_one,map_one]
  exact ⟨rfl,rfl⟩

theorem bar_involution (q : special.{u} n) : barPoint (barPoint q) = q :=
  Subtype.ext (bar_twice q.val)

theorem fixed_tensor (q : special.{u} n) : Duality.pull .tensor false q.val = q.val := by
  refine Prod.ext rfl ?_
  change GeneralLinearGroup.det q.val.1 / q.val.2 = q.val.2
  rw [q.prop.1,q.prop.2,div_one]

def restrictionOf (f : ComplexPair.{u} n → ℂ) (q : special.{u} n) := f q.val

def germs (X : IntegralSpace K n) (s : Emb K) : Set ((special.{u} n) → ℂ) :=
  restrictionOf '' sectionsAt X (trivialCharacter K) s

def swap (S : Set ((special.{u} n) → ℂ)) := (fun f ↦ f ∘ barPoint) '' S

theorem swap_swap (S : Set ((special.{u} n) → ℂ)) : swap (swap S) = S := by
  rw [swap,swap,Set.image_image]
  have h : (fun f : (special.{u} n) → ℂ ↦ f ∘ barPoint ∘ barPoint) = id := by
    funext f q
    exact congrArg f (bar_involution q)
  change (fun f : (special.{u} n) → ℂ ↦ f ∘ barPoint ∘ barPoint) '' S = S
  rw [h,Set.image_id]

theorem no_scalar (s : Emb K) (p : special.{u} n) (h : definedOver s p.val) :
    coordinates (insertAt s p.val h).2 = 1 := by
  apply Subtype.ext
  funext t
  have he := congrArg Prod.snd (insert_at s p.val h t)
  change (coordinates (insertAt s p.val h).2).val t = (Duality.extend s p.val t).2 at he
  rw [he,Duality.extend]
  split_ifs
  · exact p.prop.2
  · change LocalType.Logarithm.bar p.val.2 = 1
    rw [p.prop.2,map_one]
  · rfl

theorem ignore_scalar (χ : ClassChar K) (s : Emb K) (x : Form K n) (g : Point K n)
    (p : special.{u} n) :
    sectionAt x g χ s p.val = sectionAt x g (trivialCharacter K) s p.val := by
  unfold sectionAt
  split
  · rename_i h
    simp only [localValue,no_scalar s p h,map_one]
  rfl

theorem special_sections (X : IntegralSpace K n) (s : Emb K) (χ : ClassChar K) :
    restrictionOf '' sectionsAt X χ s = germs X s := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_,⟨x,g,c,rfl⟩,rfl⟩
    refine ⟨_,⟨x,g,c,rfl⟩,?_⟩
    funext p
    exact congrArg (c*·) (ignore_scalar χ _ _ _ p).symm
  rintro _ ⟨_,⟨x,g,c,rfl⟩,rfl⟩
  refine ⟨_,⟨x,g,c,rfl⟩,?_⟩
  funext p
  exact congrArg (c*·) (ignore_scalar χ _ _ _ p)

theorem special_tensor (X : IntegralSpace K n) (χ : ClassChar K) (s : Emb K) :
    germs (twistSpace X χ) s = germs X s := by
  rw [← special_sections _ _ χ.inverse,← (tensor_pull X χ s).2, Set.image_image,
    ← special_sections X s χ]
  apply congrArg (fun h ↦ h '' sectionsAt X χ s)
  funext f p
  exact congrArg f (fixed_tensor p)

theorem real_test {s : Emb K} (hs : LocalWD.Infinity.mate s = s)
    (x : Form K n) (g : Point K n) (p : special.{u} n) :
    sectionAt x g (trivialCharacter K) s (barPoint p).val =
      sectionAt x g (trivialCharacter K) s p.val := by
  by_cases h : definedOver s p.val
  · have e : (barPoint p).val = p.val := h hs
    rw [e]
  have hm : ¬definedOver s (barPoint p).val := by
    intro hp
    have he := hp hs
    change Duality.conjugation (Duality.conjugation p.val) = Duality.conjugation p.val at he
    rw [bar_twice] at he
    exact h (fun _ ↦ he.symm)
  rw [sectionAt, sectionAt, dif_neg hm, dif_neg h]

theorem flip_real (X : IntegralSpace K n) {s : Emb K} (hs : LocalWD.Infinity.mate s = s) :
    swap (germs X s) = germs X s := by
  have he : ∀ f ∈ germs X s, f ∘ barPoint = f := by
    rintro _ ⟨_,⟨x,g,c,rfl⟩,rfl⟩
    funext p
    exact congrArg (c*·) (real_test hs x.val g p)
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨f,hf,rfl⟩
    change f ∘ barPoint ∈ germs X s
    rw [he f hf]
    exact hf
  intro f hf
  exact ⟨f,hf,he f hf⟩

theorem transport_sections [Algebra K L] (X : IntegralSpace K n)
    (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b) (s : Emb L) :
    germs (along f hf X) s =
      if reversed (s.comp f.toAlgHom) then
        swap (germs X (base (site (s.comp f.toAlgHom))))
      else germs X (base (site (s.comp f.toAlgHom))) := by
  rw [germs,← (along_pull f hf X s).2, Set.image_image]
  cases reversed (s.comp f.toAlgHom)
  · rfl
  simp only [if_true,swap,germs,Set.image_image]
  rfl

theorem real_flag {s : Emb K} {t : Emb L}
    (h : LocalWD.Infinity.mate s = s ↔ LocalWD.Infinity.mate t = t) :
    atReal s = atReal t := by simp only [atReal,propext h]

theorem one_real (s : Emb K) : definedOver s (1 : ComplexPair.{u} n) :=
  fun _ ↦ HC.pull_one .fixed true

theorem test_one (s : Emb K) (x : Form K n) (g : Point K n) :
    sectionAt x g (trivialCharacter K) s 1 = (Adelic.value x g).down := by
  rw [sectionAt,dif_pos (one_real s),trivial_value]
  have he := HC.translate_identity (one_real (n:=n) s)
  change (Adelic.value x (g * HC.translation s 1 (one_real s))).down = _
  rw [he,mul_one]

theorem nonzero_germ (X : IntegralSpace K n) (s : Emb K) :
    ∃ f ∈ germs X s, f 1 ≠ 0 := by
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot X.minimal.nonzero
  have h : ∃ g, (Adelic.value x g).down ≠ 0 := by
    by_contra! he
    apply hn
    funext a b
    exact ULift.down_injective (he (a,b))
  obtain ⟨g,hg⟩ := h
  refine ⟨_,⟨_,⟨⟨x,hx⟩,g,1,rfl⟩,rfl⟩,?_⟩
  change 1 * sectionAt x g (trivialCharacter K) s 1 ≠ 0
  rw [one_mul,test_one]
  exact hg

/-- The diagonal arc has tangent Eᵢᵢ−I/n. -/
def torusArc (i : Fin n) (z : ℂ) : Matrix (Ix.{u} n) (Ix.{u} n) ℂ :=
  Matrix.diagonal (fun j ↦ Complex.exp ((if j = ULift.up i then z else 0) - z / n))

theorem torus_det (i : Fin n) (z : ℂ) : (torusArc.{u} i z).det = 1 := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  rw [torusArc,Matrix.det_diagonal,← Complex.exp_sum,Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,
    Ix,Fintype.card_ulift,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hn,sub_self,
    Complex.exp_zero]

def arc (i j : Fin n) (z : ℂ) : Matrix (Ix.{u} n) (Ix.{u} n) ℂ :=
  if i=j then torusArc i z else Matrix.transvection ⟨i⟩ ⟨j⟩ z

theorem arc_det (i j : Fin n) (z : ℂ) : (arc.{u} i j z).det = 1 := by
  rw [arc]
  split
  · exact torus_det _ _
  rename_i h
  apply det_transvection_of_ne
  exact fun h' ↦ h (congrArg ULift.down h')

def flow (i j : Fin n) (z : ℂ) : special.{u} n := by
  refine ⟨(GeneralLinearGroup.mkOfDetNeZero (arc i j z) (by rw [arc_det]; exact one_ne_zero),
      1), ?_⟩
  refine ⟨Units.ext ?_,rfl⟩
  exact arc_det i j z

/-- The differential in the (i,j)-root direction, projected to the
holomorphic summand when the ground field is complex. -/
def firstOrder (r : Bool) (i j : Fin n) (f : special.{u} n → ℂ) (g : special.{u} n) : ℂ :=
  let A := deriv (fun t : ℝ ↦ f (g * flow i j t)) 0
  let B := deriv (fun t : ℝ ↦ f (g * flow i j (Complex.I * t))) 0
  if r then A else (A - Complex.I * B)/2

/-- Half the sum of the positive roots, in zero-based coordinates. -/
def halfSum (i : Fin n) : ℂ := ((n:ℂ)-1)/2-i.val

def entryOperator (r : Bool) (z : ℂ) (i j : Fin n) (f : special.{u} n → ℂ)
    (g : special.{u} n) : ℂ :=
  (if i = j then (z + halfSum i) * f g else 0) - firstOrder r i j f g

def ordered (r : Bool) (z : ℂ) (σ : Equiv.Perm (Fin n)) (l : List (Fin n))
    (f : special.{u} n → ℂ) : special.{u} n → ℂ :=
  l.foldr (fun i ↦ entryOperator r z i (σ i)) f

/-- The row-ordered Capelli determinant, with the scalar direction removed. -/
def capelli (r : Bool) (z : ℂ) (f : special.{u} n → ℂ) (g : special.{u} n) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ordered r z σ (List.finRange n) f g

def ScalarOn (r : Bool) (S : Set (special.{u} n → ℂ)) (p : Polynomial ℂ) : Prop :=
  ∀ f ∈ S, ∀ z : ℂ, capelli r z f 1 = p.eval z * f 1

theorem scalar_unique {r : Bool} {S : Set (special.{u} n → ℂ)}
    (hs : ∃ f ∈ S, f 1 ≠ 0) {p q : Polynomial ℂ}
    (hp : ScalarOn r S p) (hq : ScalarOn r S q) : p = q := by
  obtain ⟨f,hf,h₀⟩ := hs
  apply Polynomial.funext
  intro z
  exact mul_right_cancel₀ h₀ ((hp f hf z).symm.trans (hq f hf z))

def readSpectrum (r : Bool) (S : Set (special.{u} n → ℂ)) : Polynomial ℂ :=
  if h : ∃ p, ScalarOn r S p then h.choose else 0

theorem read_eq {r : Bool} {S : Set (special.{u} n → ℂ)}
    (hs : ∃ f ∈ S, f 1 ≠ 0) {p : Polynomial ℂ}
    (hp : ScalarOn r S p) : readSpectrum r S = p := by
  have he : ∃ q, ScalarOn r S q := ⟨p,hp⟩
  rw [readSpectrum,dif_pos he]
  exact scalar_unique hs he.choose_spec hp

def pairedSpectrum (r : Bool) (S : Set (special.{u} n → ℂ)) : ArchCharacter.Spectra :=
  ⟨readSpectrum r S,readSpectrum r (swap S)⟩

theorem pairedSpectrum_flip (r : Bool) (S : Set (special.{u} n → ℂ)) :
    pairedSpectrum r (swap S) = (pairedSpectrum r S).flip := by
  rw [pairedSpectrum,swap_swap]
  rfl


end Infinitesimal
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end
