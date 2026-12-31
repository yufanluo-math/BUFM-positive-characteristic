import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.RingTheory.Filtration
import CoreBatch10541
import Mathlib.Data.ZMod.Basic


-- RedQShape
section



/-! # Change of coefficients in hypersurface coordinate rings -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial
open scoped TensorProduct Polynomial

namespace Geom
variable {k L : Type u} [Field k] [Field L] [Algebra k L]
    {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [Algebra L S]
    [IsScalarTower k L S]

def Pushout (s : R →ₐ[k] S) (L : Type u) [Field L] [Algebra k L] [Algebra L S] : Prop :=
  (∀ {T : Type u} [CommRing T] (p : R →+* T) (q : L →+* T),
    p.comp (algebraMap k R) = q.comp (algebraMap k L) →
      ∃ b : S →+* T, b.comp s.toRingHom = p ∧ b.comp (algebraMap L S) = q) ∧
  (∀ {T : Type u} [CommRing T] (p q : S →+* T), p.comp s.toRingHom = q.comp s.toRingHom →
    p.comp (algebraMap L S) = q.comp (algebraMap L S) → p = q)

theorem quotient_irred [IsDomain S] {f : S[X]} (h : f ≠ 0) [IsDomain (AdjoinRoot f)] :
    Irreducible f := by
  have p : Prime f := by
    rw [← Ideal.span_singleton_prime h]
    exact (Ideal.Quotient.isDomain_iff_prime _).mp (inferInstanceAs (IsDomain (AdjoinRoot f)))
  exact p.irreducible

theorem root_ext {f : S[X]} {T : Type u} [CommRing T] (p q : AdjoinRoot f →+* T)
    (h : p.comp (AdjoinRoot.of f) = q.comp (AdjoinRoot.of f))
    (t : p (AdjoinRoot.root f) = q (AdjoinRoot.root f)) : p = q := by
  have e : p.comp (AdjoinRoot.mk f) = q.comp (AdjoinRoot.mk f) :=
    Polynomial.ringHom_ext (fun x ↦ DFunLike.congr_fun h x) t
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  exact DFunLike.congr_fun e p

theorem morphism (s : R →ₐ[k] S) (f : R[X]) :
    ∃ i : AdjoinRoot f →ₐ[k] AdjoinRoot (f.map s.toRingHom),
      (∀ r, i (AdjoinRoot.of f r) = AdjoinRoot.of _ (s r)) ∧
        i (AdjoinRoot.root f) = AdjoinRoot.root _ := by
  let g := f.map s.toRingHom
  let a := (AdjoinRoot.of g).comp s.toRingHom
  have eq : f.eval₂ a (AdjoinRoot.root g) = 0 := by
    rw [← eval₂_map]
    exact AdjoinRoot.eval₂_root _
  let φ := AdjoinRoot.lift a _ eq
  have hc (x : k) : φ (algebraMap k (AdjoinRoot f) x) = algebraMap k (AdjoinRoot g) x := by
    change φ (AdjoinRoot.of f (algebraMap k R x)) = AdjoinRoot.of g (algebraMap k S x)
    refine (AdjoinRoot.lift_of eq).trans ?_
    exact congrArg (AdjoinRoot.of g) (s.commutes _)
  exact ⟨⟨φ,hc⟩,fun _ ↦ AdjoinRoot.lift_of eq,AdjoinRoot.lift_root eq⟩

end Geom

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedQHypersurface
section


/-! # A hypersurface with geometric coordinate domain stays irreducible -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial
open scoped TensorProduct Polynomial

namespace Geom
variable {k L : Type u} [Field k] [Field L] [Algebra k L]
    {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [Algebra L S]
    [IsScalarTower k L S]

open Algebra.TensorProduct

theorem base_domain {s : R →ₐ[k] S} (u : Pushout s L) (f : R[X])
    [IsDomain ((AdjoinRoot f) ⊗[k] L)] :
    IsDomain (AdjoinRoot (f.map s.toRingHom)) := by
  let g := f.map s.toRingHom
  let i : AdjoinRoot f →ₐ[k] ((AdjoinRoot f) ⊗[k] L) := includeLeft
  let j : L →ₐ[k] ((AdjoinRoot f) ⊗[k] L) := includeRight
  let p := i.toRingHom.comp (AdjoinRoot.of f)
  have e : p.comp (algebraMap k R) = j.toRingHom.comp (algebraMap k L) :=
    RingHom.ext fun x ↦ (i.commutes x).trans (j.commutes x).symm
  obtain ⟨b,hb,h⟩ := u.1 p j.toRingHom e
  have z : g.eval₂ b (i (AdjoinRoot.root f)) = 0 := by
    rw [show g = _ from rfl,eval₂_map,hb]
    change f.eval₂ (i.toRingHom.comp (AdjoinRoot.of f)) (i.toRingHom (AdjoinRoot.root f)) = 0
    rw [← hom_eval₂,AdjoinRoot.eval₂_root,map_zero]
  let φ := AdjoinRoot.lift b _ z
  obtain ⟨m,hm,ht⟩ := morphism s f
  let c : L →ₐ[k] AdjoinRoot g := IsScalarTower.toAlgHom k L (AdjoinRoot g)
  let ψ : ((AdjoinRoot f) ⊗[k] L) →ₐ[k] AdjoinRoot g :=
    Algebra.TensorProduct.lift m c (fun _ _ ↦ Commute.all _ _)
  have hψ (x : AdjoinRoot f) : ψ (i x) = m x := by
    change m x * c 1 = _
    rw [map_one,mul_one]
  have hψ' (x : L) : ψ (j x) = c x := by
    change m 1 * c x = _
    rw [map_one,one_mul]
  have t : ψ.toRingHom.comp b = AdjoinRoot.of g := by
    apply u.2
    · rw [RingHom.comp_assoc,hb]
      exact RingHom.ext fun x ↦ (hψ _).trans (hm x)
    · rw [RingHom.comp_assoc,h]
      exact RingHom.ext hψ'
  have id : ψ.toRingHom.comp φ = RingHom.id (AdjoinRoot g) := by
    apply root_ext
    · rw [RingHom.comp_assoc,RingHom.id_comp]
      exact (congrArg ψ.toRingHom.comp (AdjoinRoot.lift_comp_of z)).trans t
    · change ψ (AdjoinRoot.lift b _ z _) = _
      rw [AdjoinRoot.lift_root,hψ]
      exact ht
  have left : LeftInverse ψ φ := fun x ↦ DFunLike.congr_fun id x
  exact Injective.isDomain φ left.injective

end Geom

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedQPolynomial
section




/-! # Change of field for polynomial rings via their universal property -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial
open scoped TensorProduct Polynomial

namespace Geom
variable {k L : Type u} [Field k] [Field L] [Algebra k L]
    {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [Algebra L S]
    [IsScalarTower k L S]

theorem poly (k L : Type u) [Field k] [Field L] [Algebra k L] :
    Pushout (Polynomial.mapAlgHom (Algebra.ofId k L)) L := by
  constructor
  · intro T _ p q h
    refine ⟨eval₂RingHom q (p X),?_,?_⟩
    · apply Polynomial.ringHom_ext
      · intro r
        change (eval₂RingHom q (p X)) ((C r).map (algebraMap k L)) = _
        rw [map_C,coe_eval₂RingHom,eval₂_C]
        exact (DFunLike.congr_fun h r).symm
      · change (eval₂RingHom q (p X)) (X.map (algebraMap k L)) = _
        rw [map_X,coe_eval₂RingHom,eval₂_X]
    · exact RingHom.ext fun x ↦ eval₂_C _ _
  · intro T _ p q h c
    apply Polynomial.ringHom_ext
    · exact fun r ↦ DFunLike.congr_fun c r
    · have t : p (X.map (algebraMap k L)) = q (X.map (algebraMap k L)) :=
        DFunLike.congr_fun h X
      rwa [map_X] at t

theorem multi (σ k L : Type u) [Field k] [Field L] [Algebra k L] :
    Pushout (MvPolynomial.mapAlgHom (σ:=σ) (Algebra.ofId k L)) L := by
  constructor
  · intro T _ p q h
    let x := fun i ↦ p (MvPolynomial.X i)
    refine ⟨MvPolynomial.eval₂Hom q x,?_,?_⟩
    · apply MvPolynomial.ringHom_ext
      · intro r
        change MvPolynomial.eval₂Hom q x (MvPolynomial.map (algebraMap k L) (MvPolynomial.C r)) = _
        rw [MvPolynomial.map_C,MvPolynomial.eval₂Hom_C]
        exact (DFunLike.congr_fun h r).symm
      · intro i
        change MvPolynomial.eval₂Hom q x (MvPolynomial.map (algebraMap k L) (MvPolynomial.X i)) = _
        rw [MvPolynomial.map_X,MvPolynomial.eval₂Hom_X']
    · exact RingHom.ext fun y ↦ MvPolynomial.eval₂Hom_C _ _ _
  · intro T _ p q h c
    apply MvPolynomial.ringHom_ext
    · exact fun r ↦ DFunLike.congr_fun c r
    · intro i
      have t : p (MvPolynomial.map (algebraMap k L) (MvPolynomial.X i)) =
          q (MvPolynomial.map (algebraMap k L) (MvPolynomial.X i)) := DFunLike.congr_fun h _
      rwa [MvPolynomial.map_X] at t

end Geom

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTIterate
section





/-! # Convergence of an iteration whose residual norm decreases geometrically -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Filter Topology Asymptotics
namespace Newton
variable {V W B : Type u} [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup B]

variable [CompleteSpace V] {o : V} {T : V → V} {g : V → W} {p : V → B}

theorem iterate {c d ε : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h : ∀ z, dist z o < ε → dist z (T z) ≤ c * ‖g z‖ ∧
      dist (p z) (p (T z)) ≤ d * ‖g z‖ ∧ ‖g (T z)‖ ≤ (1/2 : ℝ) * ‖g z‖)
    {z : V} (hz : dist z o + 2 * c * ‖g z‖ < ε)
    (hg : Continuous g) (hp : Continuous p) :
    ∃ w : V, dist w o < ε ∧ g w = 0 ∧ dist (p z) (p w) ≤ 2 * d * ‖g z‖ := by
  let x (n : ℕ) := T^[n] z
  have step (n : ℕ) : x (n+1) = T (x n) := Function.iterate_succ_apply' _ _ _
  have hn (n : ℕ) : dist (x n) o + 2 * c * ‖g (x n)‖ < ε ∧
      ‖g (x n)‖ ≤ ‖g z‖ * (1/2 : ℝ)^n := by
    induction n with
    | zero => exact ⟨hz,by simp [x]⟩
    | succ n ih =>
      have h₁ : dist (x n) o < ε :=
        lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) ih.1
      obtain ⟨a,_,b⟩ := h (x n) h₁
      rw [step]
      constructor
      · have e := dist_triangle (T (x n)) (x n) o
        rw [dist_comm (T (x n)) (x n)] at e
        linarith [ih.1,mul_le_mul_of_nonneg_left b hc.le]
      · rw [pow_succ,← mul_assoc]
        linarith [ih.2]
  have near (n : ℕ) : dist (x n) o < ε :=
    lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (hn n).1
  have h₀ : (1/2 : ℝ) < 1 := by norm_num
  have a (n : ℕ) : dist (x n) (x (n+1)) ≤ c * ‖g z‖ * (1/2 : ℝ)^n := by
    rw [step,mul_assoc]
    exact (h _ (near n)).1.trans (mul_le_mul_of_nonneg_left (hn n).2 hc.le)
  have b (n : ℕ) : dist (p (x n)) (p (x (n+1))) ≤ d * ‖g z‖ * (1/2 : ℝ)^n := by
    rw [step,mul_assoc]
    exact (h _ (near n)).2.1.trans (mul_le_mul_of_nonneg_left (hn n).2 hd.le)
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ h₀ a)
  have dw : dist z w ≤ c * ‖g z‖ / (1 - 1/2) :=
    dist_le_of_le_geometric_of_tendsto₀ _ _ h₀ a hw
  have pw : dist (p z) (p w) ≤ d * ‖g z‖ / (1 - 1/2) :=
    dist_le_of_le_geometric_of_tendsto₀ _ _ h₀ b ((hp.tendsto _).comp hw)
  rw [div_eq_mul_inv,show (1 - 1/2 : ℝ)⁻¹ = 2 by norm_num] at dw pw
  refine ⟨w,?_,?_,by linarith⟩
  · linarith [dist_triangle w z o,dist_comm z w]
  · have lim : Tendsto (fun n ↦ ‖g (x n)‖) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hn n).2)
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) h₀).const_mul ‖g z‖
    exact norm_eq_zero.mp (tendsto_nhds_unique (((hg.tendsto _).comp hw).norm) lim)

end Newton

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTBound
section


/-! # A local error bound from a quadratic correction -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Filter Topology Asymptotics
namespace Newton
variable {V W B : Type u} [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup B]

variable [CompleteSpace V] {o : V} {T : V → V} {g : V → W} {p : V → B}

theorem bound (hg : Continuous g) (hp : Continuous p) (h : g o = 0)
    (m : (fun z ↦ T z - z) =O[𝓝 o] g)
    (e : (fun z ↦ p (T z) - p z) =O[𝓝 o] g)
    (q : (fun z ↦ g (T z)) =O[𝓝 o] (fun z ↦ ‖g z‖ * ‖g z‖))
    (hz : ∀ᶠ z in 𝓝 o, g z = 0 → p z = 0) : p =O[𝓝 o] g := by
  obtain ⟨c,hc,mc⟩ := m.exists_pos
  obtain ⟨d,hd,ed⟩ := e.exists_pos
  obtain ⟨a,qa⟩ := q.bound
  have hs : ∀ᶠ z in 𝓝 o, a * ‖g z‖ < 1 / 2 := by
    apply (continuous_const.mul hg.norm).continuousAt.eventually (gt_mem_nhds _)
    change a * ‖g o‖ < 1/2
    rw [h,norm_zero,mul_zero]
    norm_num
  have ha : ∀ᶠ z in 𝓝 o, (dist z (T z) ≤ c * ‖g z‖ ∧
      dist (p z) (p (T z)) ≤ d * ‖g z‖ ∧ ‖g (T z)‖ ≤ (1/2 : ℝ) * ‖g z‖) ∧
      (g z = 0 → p z = 0) := by
    filter_upwards [mc.bound,ed.bound,qa,hs,hz] with z hm he hq hs hz
    rw [dist_comm z,dist_eq_norm,dist_comm (p z),dist_eq_norm]
    refine ⟨⟨hm,he,hq.trans ?_⟩,hz⟩
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp ha
  refine IsBigO.of_bound (2 * d) ?_
  have ht : ∀ᶠ z in 𝓝 o, dist z o + 2 * c * ‖g z‖ < ε := by
    have j : Continuous fun z ↦ dist z o + 2 * c * ‖g z‖ := by fun_prop
    apply j.continuousAt.eventually (gt_mem_nhds _)
    simpa [h] using hε
  filter_upwards [ht] with z h'
  obtain ⟨w,hw,gw,pw⟩ := iterate (T:=T) hc hd (fun z h ↦ (hε' h).1) h' hg hp
  rw [(hε' hw).2 gw,dist_zero_right] at pw
  exact pw

end Newton

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTOrder
section





/-! # Univariate polynomial vanishing orders over an arbitrary nontrivially normed field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Filter Topology Asymptotics Polynomial
open scoped Polynomial
namespace Newton
variable {k : Type u} [NontriviallyNormedField k]

theorem large_order {n : ℕ} {p : k[X]} (h : X ^ n ∣ p) :
    (fun t ↦ p.eval t) =O[𝓝[≠] (0:k)] (fun t ↦ t ^ n) := by
  obtain ⟨q,rfl⟩ := h
  refine IsBigO.of_bound (‖q.eval 0‖ + 1) ?_
  have ht : ∀ᶠ t in 𝓝[≠] (0:k), ‖q.eval t‖ < ‖q.eval 0‖ + 1 :=
    (q.continuous.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (lt_add_one _))
  filter_upwards [ht] with t ht
  rw [eval_mul,eval_pow,eval_X,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)

theorem small_order {n : ℕ} {p : k[X]}
    (h : (fun t ↦ p.eval t) =O[𝓝[≠] (0:k)] (fun t ↦ t ^ n)) : X ^ n ∣ p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have ht : Tendsto (fun t : k ↦ t^(n+1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_pow (M:=k) (n+1)).tendsto (0:k)).mono_left
        (nhdsWithin_le_nhds (s:={(0:k)}ᶜ))
    have z : p.eval 0 = 0 :=
      tendsto_nhds_unique (p.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (h.trans_tendsto ht)
    have d : X ∣ p := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
    obtain ⟨q,rfl⟩ := d
    rw [pow_succ']
    apply mul_dvd_mul_left _ (ih ?_)
    obtain ⟨c,hc⟩ := h.bound
    refine IsBigO.of_bound c ?_
    filter_upwards [hc,self_mem_nhdsWithin] with t ht ne
    change t ≠ 0 at ne
    rw [eval_mul,eval_X,norm_mul,pow_succ',norm_mul,mul_left_comm c] at ht
    exact (mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr ne)).mp ht

end Newton

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTShrink
section


/-! # Uniform contraction in a fibre with varying topological parameters -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Filter Topology Polynomial
open scoped Polynomial
namespace Newton

variable {P : Type z} [TopologicalSpace P] {R : Type v} [CommRing R]
    {F : Type u} [NontriviallyNormedField F]

variable (f : R[X]) {s : P → (R →+* F)} (hs : ∀ r, Continuous fun p ↦ s p r)
    {x y : P → F} (hx : Continuous x) (hy : Continuous y)

variable [CompleteSpace F]

theorem shrink {G : P × F → F} (hg : Continuous G) {p : P} {y : F} (hz : G (p,y) = 0)
    {u : F} (hu : u ≠ 0) {U : P × F → Prop}
    (h : ∀ᶠ z in 𝓝 (p,y), U z ∧
      ‖G (z.1,z.2 - u * G z)‖ ≤ (1/2:ℝ) * ‖G z‖) :
    ∀ᶠ a in 𝓝 p, ∃ b, G (a,b) = 0 ∧ U (a,b) := by
  obtain ⟨A,hA,B,hB,k⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hB
  have c : Continuous fun a ↦ 2 * ‖u‖ * ‖G (a,y)‖ :=
    continuous_const.mul (hg.comp (continuous_id.prodMk continuous_const)).norm
  have m : ∀ᶠ a in 𝓝 p, 2 * ‖u‖ * ‖G (a,y)‖ < ε :=
    (c.tendsto _).eventually (gt_mem_nhds (by simpa [hz] using he))
  filter_upwards [hA,m] with a ha hm
  let T (b : F) := b - u * G (a,b)
  let g (b : F) := G (a,b)
  have cg : Continuous g := hg.comp (continuous_const.prodMk continuous_id)
  have bound (b : F) (hb : dist b y < ε) :
      dist b (T b) ≤ ‖u‖ * ‖g b‖ ∧ dist b (T b) ≤ ‖u‖ * ‖g b‖ ∧
        ‖g (T b)‖ ≤ (1/2 : ℝ) * ‖g b‖ := by
    have e : dist b (T b) = ‖u‖ * ‖g b‖ := by
      rw [dist_eq_norm_sub]
      simp [T,g,norm_mul]
    exact ⟨e.le,e.le,(k (a:=(a,b)) ⟨ha,hε hb⟩).2⟩
  obtain ⟨b,hb,eb,_⟩ := iterate (o:=y) (z:=y) (T:=T) (g:=g) (p:=id)
    (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hu) bound
    (by simpa only [dist_self,zero_add] using hm) cg continuous_id
  exact ⟨b,eb,(k (a:=(a,b)) ⟨ha,hε hb⟩).1⟩

end Newton

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTSection
section



/-! # Polynomial corrections to arbitrary order from formal smoothness -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function
open scoped Polynomial
namespace Newton
variable {σ τ k A B : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B]

open MvPolynomial

theorem high_order [Algebra.FormallySmooth k A] (q : B →ₐ[k] A) (hq : Surjective q)
    {n : ℕ} (hn : n ≠ 0) :
    ∃ s : A →ₐ[k] B ⧸ (RingHom.ker q ^ n), ∀ b a,
      Ideal.Quotient.mk _ b = s a → q b = a := by
  let I := RingHom.ker q
  let π := Ideal.Quotient.mkₐ k (I ^ n)
  let g := Ideal.Quotient.liftₐ (I ^ n) q (fun _ h ↦ Ideal.pow_le_self hn h)
  have hg : Surjective g := fun x ↦ by
    obtain ⟨y,rfl⟩ := hq x
    exact ⟨π y,rfl⟩
  have a : (RingHom.ker g).comap π = I := by
    ext b
    exact Iff.rfl
  have h : IsNilpotent (RingHom.ker g) := by
    have he : I.map π = RingHom.ker g := by
      exact (congrArg (Ideal.map π) a.symm).trans
        (Ideal.map_comap_of_surjective π (Ideal.Quotient.mkₐ_surjective k _) _)
    refine ⟨n,?_⟩
    rw [← he,← Ideal.map_pow]
    exact (Ideal.map_eq_bot_iff_le_ker π).mpr (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k A) g hg h
  refine ⟨s,fun b a ha ↦ ?_⟩
  exact (congrArg g ha).trans (Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ _)

theorem correction [Algebra.FormallySmooth k A] (q : MvPolynomial σ k →ₐ[k] A)
    (hq : Surjective q) {n : ℕ} (hn : n ≠ 0) :
    ∃ T : MvPolynomial σ k →ₐ[k] MvPolynomial σ k,
      (∀ p, q (T p) = q p) ∧ ∀ p ∈ RingHom.ker q, T p ∈ RingHom.ker q ^ n := by
  let I := RingHom.ker q
  let π := Ideal.Quotient.mkₐ k (I ^ n)
  obtain ⟨s,hs⟩ := high_order q hq hn
  choose t ht using fun i : σ ↦ Ideal.Quotient.mkₐ_surjective k (I ^ n) (s (q (X i)))
  let T : MvPolynomial σ k →ₐ[k] MvPolynomial σ k := aeval t
  have e : π.comp T = s.comp q := by
    apply MvPolynomial.algHom_ext
    intro i
    change π ((aeval (R:=k) t) (X i)) = _
    rw [aeval_X]
    exact ht i
  have a (p : MvPolynomial σ k) : Ideal.Quotient.mk (I ^ n) (T p) = s (q p) :=
    DFunLike.congr_fun e p
  refine ⟨T,fun p ↦ hs _ _ (a p),fun p hp ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change q p = 0 at hp
  rw [a,hp,map_zero]

end Newton

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTEstimate
section






/-! # The norm of a defining tuple controls all elements of its ideal -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Filter Topology Asymptotics MvPolynomial
namespace Newton
variable {σ τ k A : Type u} [NontriviallyNormedField k] [CommRing A] [Algebra k A]
    [Fintype σ] [Fintype τ]

def value (p : MvPolynomial σ k) := fun z : σ → k ↦ eval z p

def tests (g : τ → MvPolynomial σ k) (z : σ → k) := fun i ↦ value (g i) z

theorem value_cont (p : MvPolynomial σ k) : Continuous (value p) := by
  induction p using MvPolynomial.induction_on with
  | C c => unfold value; simpa only [value,eval_C] using (continuous_const (y:=c) (X:=σ → k))
  | add p q hp hq =>
    have e : value (p+q) = (fun z ↦ value p z + value q z) := _root_.funext fun z ↦ map_add _ _ _
    rw [e]; exact hp.add hq
  | mul_X p i hp =>
    have e : value (p * X i) = (fun z ↦ value p z * z i) := by ext; simp [value]
    rw [e]; exact hp.mul (continuous_apply i)

theorem tests_cont (g : τ → MvPolynomial σ k) : Continuous (tests g) :=
  continuous_pi fun i ↦ value_cont (g i)

variable (g : τ → MvPolynomial σ k) (o : σ → k)

theorem control {p : MvPolynomial σ k} (hp : p ∈ Ideal.span (Set.range g)) :
    value p =O[𝓝 o] tests g := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i,rfl⟩ := hp
    exact IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ by
      rw [one_mul]; exact norm_le_pi_norm (tests g z) i)
  | zero => simpa [value] using (isBigO_zero (E':=k) (tests g) (𝓝 o))
  | add p q _ _ hp hq =>
    unfold value; simpa only [value,map_add] using hp.add hq
  | smul p q _ hq =>
    have h : value p =O[𝓝 o] (fun _ ↦ (1 : ℝ)) :=
      (isBigO_one_iff _).mpr ((value_cont p).norm.continuousAt.tendsto.isBoundedUnder_le)
    have H := h.mul hq.norm_right
    unfold value; simpa only [value,smul_eq_mul,map_mul,one_mul,isBigO_norm_right] using H

theorem square {p : MvPolynomial σ k} (hp : p ∈ Ideal.span (Set.range g) ^ 2) :
    value p =O[𝓝 o] (fun z ↦ ‖tests g z‖ * ‖tests g z‖) := by
  rw [pow_two] at hp
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro p hp q hq
    unfold value; simpa only [value,map_mul] using (control g o hp).norm_right.mul (control g o hq).norm_right
  · intro p q hp hq
    unfold value; simpa only [value,map_add] using hp.add hq

end Newton

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTJet
section




/-! # Substitution of a line through the given point, with arbitrary coefficient algebra -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function
open scoped Polynomial
namespace Newton
variable {σ τ k A B : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B]

open MvPolynomial

def jet (o : σ → k) (v : σ → A) : MvPolynomial σ k →+* A[X] :=
  eval₂Hom (Polynomial.C.comp (algebraMap k A)) (fun i ↦
    Polynomial.C (algebraMap k A (o i)) + Polynomial.C (v i) * Polynomial.X)

theorem jet_c (o : σ → k) (v : σ → A) (c : k) :
    jet o v (C c) = Polynomial.C (algebraMap k A c) :=
  eval₂Hom_C _ _ _

theorem jet_x (o : σ → k) (v : σ → A) (i : σ) :
    jet o v (X i) = Polynomial.C (algebraMap k A (o i)) + Polynomial.C (v i) * Polynomial.X :=
  eval₂Hom_X' _ _ _

theorem jet_map (o : σ → k) (v : σ → A) (a : A →ₐ[k] B) (p : MvPolynomial σ k) :
    (jet o v p).map a.toRingHom = jet o (a ∘ v) p := by
  have e : (Polynomial.mapRingHom a.toRingHom).comp (jet o v) = jet o (a ∘ v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [jet_c]
    · intro i
      simp [jet_x]
  exact DFunLike.congr_fun e p

theorem jet_of_variables (o : σ → k) (v : σ → A) (p : MvPolynomial σ k) :
    (jet o (X : σ → MvPolynomial σ k) p).map (aeval v).toRingHom = jet o v p := by
  rw [jet_map]
  simp [Function.comp_def]

theorem transfer [Infinite k] (o : σ → k) {p : MvPolynomial σ k} (n : ℕ)
    (h : ∀ v : σ → k, Polynomial.X ^ n ∣ jet o v p) (w : σ → A) :
    Polynomial.X ^ n ∣ jet o w p := by
  rw [← jet_of_variables,Polynomial.X_pow_dvd_iff]
  intro i hi
  rw [Polynomial.coeff_map]
  have e : (jet o (X : σ → MvPolynomial σ k) p).coeff i = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    have g := Polynomial.X_pow_dvd_iff.mp (h v) i hi
    rw [← jet_of_variables,Polynomial.coeff_map] at g
    exact g
  rw [e,map_zero]

theorem evaluate (o v : σ → k) (t : k) (p : MvPolynomial σ k) :
    (jet o v p).eval t = MvPolynomial.eval (fun i ↦ o i + v i * t) p := by
  have h : (Polynomial.evalRingHom t).comp (jet o v) = MvPolynomial.eval (fun i ↦ o i + v i * t) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [jet_c]
    · intro i; simp [jet_x]
  exact DFunLike.congr_fun h p

end Newton

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTError
section


/-! # A polynomial vanishing near a smooth point is controlled by the equations -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Filter Topology Asymptotics MvPolynomial
namespace Newton
variable {σ τ k A : Type u} [NontriviallyNormedField k] [CommRing A] [Algebra k A]
    [Fintype σ] [Fintype τ]

abbrev Change (σ k : Type u) [Field k] := MvPolynomial σ k →ₐ[k] MvPolynomial σ k

def move (T : Change σ k) (z : σ → k) : σ → k := fun i ↦ value (T (X i)) z

theorem action (T : Change σ k) (z : σ → k) (p : MvPolynomial σ k) :
    value p (move T z) = value (T p) z := by
  have e : (aeval z).comp T = (aeval (move T z) : MvPolynomial σ k →ₐ[k] k) :=
    algHom_ext fun i ↦ by rw [aeval_X]; rfl
  exact (DFunLike.congr_fun e p).symm

theorem move_cont (T : Change σ k) : Continuous (move T) :=
  continuous_pi fun i ↦ value_cont (T (X i))

theorem reduction [CompleteSpace k] [Algebra.FormallySmooth k A]
    (q : MvPolynomial σ k →ₐ[k] A) (hq : Surjective q) (g : τ → MvPolynomial σ k)
    (e : Ideal.span (Set.range g) = RingHom.ker q) (o : σ → k) (ho : tests g o = 0)
    {p : MvPolynomial σ k} (h : ∀ᶠ z in 𝓝 o, tests g z = 0 → value p z = 0) :
    value p =O[𝓝 o] tests g := by
  obtain ⟨T,hT,c⟩ := correction q hq two_ne_zero
  have eT (r : MvPolynomial σ k) : (fun z ↦ value r (move T z) - value r z) =O[𝓝 o] tests g := by
    have ne : T r - r ∈ Ideal.span (Set.range g) := by
      rw [e,RingHom.mem_ker,map_sub,hT,sub_self]
    have H := control g o ne
    have eq : (fun z ↦ value r (move T z) - value r z) = value (T r - r) :=
      _root_.funext fun z ↦ by rw [action]; exact (map_sub (MvPolynomial.eval z) _ _).symm
    rw [eq]
    exact H
  refine bound (T:=move T) (tests_cont g) (value_cont p) ho ?_ (eT p) ?_ h
  · apply isBigO_pi.mpr
    intro i
    change (fun z ↦ move T z i - z i) =O[𝓝 o] tests g
    simpa only [value,eval_X] using eT (X i)
  · apply isBigO_pi.mpr
    intro i
    have hi : g i ∈ RingHom.ker q := e ▸ Ideal.subset_span ⟨i,rfl⟩
    have ht : T (g i) ∈ Ideal.span (Set.range g) ^ 2 := by rw [e]; exact c _ hi
    change (fun z ↦ value (g i) (move T z)) =O[𝓝 o] _
    simp only [action]
    exact square g o ht

end Newton

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTGraded
section


/-! # The low order part of the line expansion detects the infinitesimal neighbourhood -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function
open scoped Polynomial
namespace Newton
variable {σ τ k A B : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B]

open MvPolynomial

theorem grade (o : σ → k) (I : Ideal A) {v : σ → A} (hv : ∀ i, v i ∈ I)
    (p : MvPolynomial σ k) (n : ℕ) : (jet o v p).coeff n ∈ I ^ n := by
  induction p using MvPolynomial.induction_on generalizing n with
  | C c =>
    cases n with
    | zero => simp
    | succ m => simp [jet_c,Polynomial.coeff_C]
  | add p q hp hq =>
    rw [map_add,Polynomial.coeff_add]
    exact add_mem (hp _) (hq _)
  | mul_X p i hp =>
    rw [map_mul,jet_x,mul_add,← mul_assoc,Polynomial.coeff_add,Polynomial.coeff_mul_C]
    apply add_mem ((I^n).mul_mem_right _ (hp n))
    cases n with
    | zero => simp
    | succ m =>
      rw [Polynomial.coeff_mul_X,Polynomial.coeff_mul_C,pow_succ]
      exact Ideal.mul_mem_mul (hp m) (hv i)

theorem order (p : A[X]) (I : Ideal A) (h : ∀ m, p.coeff m ∈ I ^ m) {n : ℕ}
    (e : Polynomial.X ^ n ∣ p) : p.eval 1 ∈ I ^ n := by
  rw [p.as_sum_range_C_mul_X_pow,Polynomial.eval_finset_sum]
  refine Ideal.sum_mem _ (fun m hm ↦ ?_)
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,one_pow,mul_one]
  rcases lt_or_ge m n with hmn | hnm
  · rw [Polynomial.X_pow_dvd_iff.mp e m hmn]
    exact zero_mem _
  · exact Ideal.pow_le_pow_right hnm (h m)

theorem detect [Infinite k] (q : MvPolynomial σ k →ₐ[k] A) (P : A →ₐ[k] k)
    {o : σ → k} (ho : ∀ i, P (q (X i)) = o i) (p : MvPolynomial σ k) (n : ℕ)
    (h : ∀ v : σ → k, Polynomial.X ^ n ∣ jet o v p) :
    q p ∈ RingHom.ker P ^ n := by
  let v : σ → A := fun i ↦ q (X i) - algebraMap k A (o i)
  have hv (i : σ) : v i ∈ RingHom.ker P := by
    change P (q (X i) - algebraMap k A (o i)) = 0
    rw [map_sub,ho,P.commutes]
    exact sub_self _
  have e : (Polynomial.evalRingHom 1).comp (jet o v) = q.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change (jet o v (C c)).eval 1 = q (algebraMap k _ c)
      rw [jet_c,Polynomial.eval_C,q.commutes]
    · intro i
      change (jet o v (X i)).eval 1 = q (X i)
      simp [jet_x,v]
  have t : (jet o v p).eval 1 = q p := DFunLike.congr_fun e _
  rw [← t]
  exact order _ _ (grade o _ hv p) (transfer o n h v)

end Newton

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTPowers
section




/-! # The image of the defining ideal on every line through the chosen point -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Filter Topology Asymptotics MvPolynomial
namespace Newton
variable {σ τ k A : Type u} [NontriviallyNormedField k] [CommRing A] [Algebra k A]
    [Fintype σ] [Fintype τ]

theorem origin (q : MvPolynomial σ k →ₐ[k] A) (P : A →ₐ[k] k)
    {o : σ → k} (ho : ∀ i, P (q (X i)) = o i) (p : MvPolynomial σ k) :
    value p o = P (q p) := by
  have e : P.comp q = aeval o := algHom_ext fun i ↦ by rw [aeval_X]; exact ho i
  exact (DFunLike.congr_fun e p).symm

theorem through (q : MvPolynomial σ k →ₐ[k] A) (P : A →ₐ[k] k)
    {o : σ → k} (ho : ∀ i, P (q (X i)) = o i) (v : σ → k)
    {p : MvPolynomial σ k} {n : ℕ} (hp : p ∈ RingHom.ker q ^ n) :
    Polynomial.X ^ n ∣ jet o v p := by
  let I := RingHom.ker q
  let J := Ideal.span ({Polynomial.X} : Set (Polynomial k))
  have h : I ≤ J.comap (jet o v) := by
    intro a ha
    change q a = 0 at ha
    unfold J
    rw [Ideal.mem_comap,Ideal.mem_span_singleton,Polynomial.X_dvd_iff,
      Polynomial.coeff_zero_eq_eval_zero,evaluate]
    simp only [mul_zero,add_zero]
    exact (origin q P ho a).trans (by rw [ha,map_zero])
  have H : I ^ n ≤ J.comap (jet o v) ^ n := by
    clear hp
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ]; exact Ideal.mul_mono ih h
  have r : jet o v p ∈ J ^ n := Ideal.le_comap_pow (jet o v) n (H hp)
  unfold J at r
  rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at r

theorem preserved (q : MvPolynomial σ k →ₐ[k] A) (P : A →ₐ[k] k)
    {o : σ → k} (ho : ∀ i, P (q (X i)) = o i) {T : Change σ k}
    (hT : ∀ p, q (T p) = q p) : move T o = o := by
  ext i
  change value (T (X i)) o = o i
  rw [origin q P ho,hT,ho]

end Newton

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTVanish
section




/-! # Vanishing on a neighbourhood forces membership in every power of the maximal ideal -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Filter Topology Asymptotics MvPolynomial
namespace Newton
variable {σ τ k A : Type u} [NontriviallyNormedField k] [CommRing A] [Algebra k A]
    [Fintype σ] [Fintype τ]

variable [CompleteSpace k] [Algebra.FormallySmooth k A]

theorem vanish (q : MvPolynomial σ k →ₐ[k] A) (hq : Surjective q) (g : τ → MvPolynomial σ k)
    (e : Ideal.span (Set.range g) = RingHom.ker q) (P : A →ₐ[k] k)
    {o : σ → k} (ho : ∀ i, P (q (X i)) = o i)
    {p : MvPolynomial σ k} (h : ∀ᶠ z in 𝓝 o, tests g z = 0 → value p z = 0)
    (n : ℕ) : q p ∈ RingHom.ker P ^ n := by
  by_cases hn : n = 0
  · simp [hn]
  have hi (i : τ) : g i ∈ RingHom.ker q := e ▸ Ideal.subset_span ⟨i,rfl⟩
  have hz : tests g o = 0 := by
    ext i
    have a : q (g i) = 0 := hi i
    change value (g i) o = 0
    rw [origin q P ho,a,map_zero]
  have b := reduction q hq g e o hz h
  obtain ⟨T,hT,c⟩ := correction q hq hn
  rw [← hT p]
  apply detect q P ho
  intro v
  let L : k → σ → k := fun t i ↦ o i + v i * t
  have hl : Continuous L :=
    continuous_pi fun _ ↦ continuous_const.add (continuous_const.mul continuous_id)
  have he : move T (L 0) = o := by
    have H : L 0 = o := by ext i; simp [L]
    rw [H,preserved q P ho hT]
  have ht : Tendsto (move T ∘ L) (𝓝[≠] 0) (𝓝 o) := by
    have d := (move_cont T |>.comp hl).tendsto 0
    rw [Function.comp_apply,he] at d
    exact d.mono_left nhdsWithin_le_nhds
  have a (r : MvPolynomial σ k) (t : k) :
      value r (move T (L t)) = (jet o v (T r)).eval t := by
    rw [action,evaluate]; rfl
  have bg : (tests g ∘ move T ∘ L) =O[𝓝[≠] 0] fun t ↦ t ^ n := by
    apply isBigO_pi.mpr
    intro i
    change (fun t ↦ value (g i) (move T (L t))) =O[𝓝[≠] 0] _
    simp only [a]
    exact large_order (through q P ho v (c _ (hi i)))
  have bp := (b.comp_tendsto ht).trans bg
  apply small_order
  simpa only [Function.comp_def,a] using bp

theorem unique [IsDomain A] [IsNoetherianRing A] (q : MvPolynomial σ k →ₐ[k] A)
    (hq : Surjective q) (g : τ → MvPolynomial σ k)
    (e : Ideal.span (Set.range g) = RingHom.ker q) (P : A →ₐ[k] k)
    {o : σ → k} (ho : ∀ i, P (q (X i)) = o i)
    {p : MvPolynomial σ k} (h : ∀ᶠ z in 𝓝 o, tests g z = 0 → value p z = 0) : q p = 0 := by
  have a : q p ∈ ⨅ n : ℕ, (RingHom.ker P) ^ n :=
    Ideal.mem_iInf.mpr (vanish q hq g e P ho h)
  rw [Ideal.iInf_pow_eq_bot_of_isDomain _ (RingHom.ker_ne_top P),Ideal.mem_bot] at a
  exact a

end Newton

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTDensity
section



/-! # Local Zariski density on any smooth affine domain over a complete nontrivially normed field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Filter Topology Asymptotics MvPolynomial
namespace Newton
variable {σ τ k A : Type u} [NontriviallyNormedField k] [CommRing A] [Algebra k A]
    [Fintype σ] [Fintype τ]

variable [CompleteSpace k] [Algebra.Smooth k A] [IsDomain A]

theorem density {ι : Type v} (x : ι → A) (P : A →ₐ[k] k) (U : Set (ι → k))
    (h : U ∈ 𝓝 (P ∘ x)) {d : A} (hd : d ≠ 0) :
    ∃ Q : A →ₐ[k] k, Q ∘ x ∈ U ∧ Q d ≠ 0 := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨σ,w,q,hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp
    (inferInstance : Algebra.FiniteType k A)
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian (RingHom.ker q)
  let g : (↥s) → MvPolynomial σ k := (↑)
  have e : Ideal.span (Set.range g) = RingHom.ker q := by
    simpa only [g,Subtype.range_coe_subtype,Finset.setOf_mem] using hs
  let o : σ → k := fun i ↦ P (q (X i))
  have ho (i : σ) : P (q (X i)) = o i := rfl
  obtain ⟨p,rfl⟩ := hq d
  choose y hy using fun i ↦ hq (x i)
  let Y : (σ → k) → ι → k := fun z i ↦ value (y i) z
  have cont : Continuous Y := continuous_pi (fun i ↦ value_cont (y i))
  have R : Y o = P ∘ x := _root_.funext fun i ↦ (origin q P ho (y i)).trans (congrArg P (hy i))
  have hu : ∀ᶠ z in 𝓝 o, Y z ∈ U := (cont.tendsto o).eventually (R.symm ▸ h)
  by_contra! bad
  apply hd
  refine unique q hq g e P ho ?_
  filter_upwards [hu] with z hz hg
  have i : RingHom.ker q ≤ RingHom.ker (aeval z : MvPolynomial σ k →ₐ[k] k) := by
    rw [← e,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact congrFun hg i
  obtain ⟨Q,hQ⟩ := Approx.through q hq (aeval z : MvPolynomial σ k →ₐ[k] k) (fun r hr ↦ i hr)
  have E (r : MvPolynomial σ k) : Q (q r) = value r z := DFunLike.congr_fun hQ r
  have HE : Q ∘ x = Y z := by
    ext i
    change Q (x i) = value (y i) z
    rw [← hy i,E]
  rw [← E]
  exact bad Q (HE.symm ▸ hz)

end Newton

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedSRoot
section



/-! # A power basis graded by a cyclic group -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}

abbrev equation (d : ℕ) (x : R) : R[X] := X^d - C x

abbrev Root (d : ℕ) (x : R) := AdjoinRoot (equation d x)

def rad (d : ℕ) (x : R) : Root d x := AdjoinRoot.root _

omit [Nontrivial R] in
theorem rad_pow (d : ℕ) (x : R) :
    rad d x ^ d = algebraMap R (Root d x) x := by
  have h : aeval (rad d x) (equation d x) = 0 := by
    rw [rad,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  simpa only [equation,map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero] using h

def powers (d : ℕ) [NeZero d] (x : R) : PowerBasis R (Root d x) :=
  AdjoinRoot.powerBasis' (monic_X_pow_sub_C x (NeZero.ne d))

theorem powers_dim (d : ℕ) [NeZero d] (x : R) : (powers d x).dim = d :=
  natDegree_X_pow_sub_C

def asGrade (d : ℕ) [NeZero d] (x : R) : Fin (powers d x).dim ≃ ZMod d where
  toFun i := (i.val : ZMod d)
  invFun i := ⟨i.val, by rw [powers_dim]; exact i.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt (i.isLt.trans_eq (powers_dim d x)))
  right_inv i := ZMod.natCast_zmod_val i

def basis (d : ℕ) [NeZero d] (x : R) : Basis (ZMod d) R (Root d x) :=
  (powers d x).basis.reindex (asGrade d x)

theorem basis_apply (d : ℕ) [NeZero d] (x : R) (i : ZMod d) :
    basis d x i = rad d x ^ i.val := by
  rw [basis,Basis.reindex_apply,(powers d x).basis_eq_pow]
  rfl

theorem root_finite (d : ℕ) [NeZero d] (x : R) : Module.Finite R (Root d x) :=
  Module.Finite.of_basis (basis d x)

theorem root_free (d : ℕ) [NeZero d] (x : R) : Module.Free R (Root d x) :=
  Module.Free.of_basis (basis d x)

end BUFM.PositiveBG.Specialization.Surface
end

end
