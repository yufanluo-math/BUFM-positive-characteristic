import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.Algebra.Field.ULift
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.Perm.Fin
import CoreBatch00306


-- CommutingOrbitMeans
section







/-! # Orbitwise cancellation against invariant probability measures -/
noncomputable section
namespace BUFM.PositiveBG.OrbitMean
open MeasureTheory Filter TopologicalSpace
open scoped Topology Classical
universe u v
set_option maxHeartbeats 2900000
variable {J : Type u} [AddCommGroup J] {T : Type v} [TopologicalSpace T]

structure Action (J : Type u) [AddCommGroup J] (T : Type v) [TopologicalSpace T] where
  act : J → T → T
  cont : ∀ j, Continuous (act j)
  zero : ∀ t, act 0 t = t
  add : ∀ j k t, act (j+k) t = act j (act k t)

structure Sample (J : Type u) where
  n : ℕ
  v : Fin (n+1) → J

namespace Action
variable (A : Action J T)

def mean (a : Sample J) (f : C(T,ℂ)) : C(T,ℂ) where
  toFun t := (∑ i, f (A.act (a.v i) t)) / ((a.n:ℂ)+1)
  continuous_toFun := (continuous_finset_sum _ (fun i _ ↦ f.continuous.comp (A.cont (a.v i)))).div_const _

theorem mean_apply (a : Sample J) (f : C(T,ℂ)) (t : T) :
    A.mean a f t = (∑ i, f (A.act (a.v i) t)) / ((a.n:ℂ)+1) := rfl

theorem commute (a b : Sample J) (f : C(T,ℂ)) :
    A.mean a (A.mean b f) = A.mean b (A.mean a f) := by
  ext t : 1
  simp only [mean_apply,← Finset.sum_div,← A.add]
  rw [div_right_comm,Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
  rw [add_comm]

theorem norm_mean (a : Sample J) (f : C(T,ℂ)) (t : T) {r : ℝ}
    (h : ∀ j, ‖f (A.act j t)‖ ≤ r) : ‖A.mean a f t‖ ≤ r := by
  have hp : (0:ℝ) < a.n+1 := by positivity
  have he : ‖(a.n:ℂ)+1‖ = (a.n:ℝ)+1 := by
    rw [← Nat.cast_add_one,Complex.norm_natCast,Nat.cast_add_one]
  rw [mean_apply,norm_div,he,div_le_iff₀ hp]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ ↦ h (a.v i))).trans
  simp [mul_comm]

def small (f : C(T,ℂ)) (t : T) (r : ℝ) : Prop := ∀ j, ‖f (A.act j t)‖ ≤ r

theorem preserves (a : Sample J) {f : C(T,ℂ)} {t : T} {r : ℝ} (h : A.small f t r) :
    A.small (A.mean a f) t r := by
  intro j
  apply A.norm_mean
  intro k
  rw [← A.add]
  exact h _

/-- The successive averages contain every earlier average as a factor. -/
def run (u : ℕ → Sample J) (f : C(T,ℂ)) : ℕ → C(T,ℂ)
  | 0 => f
  | n+1 => A.mean (u n) (run u f n)

theorem run_commute (u : ℕ → Sample J) (f : C(T,ℂ)) (a : Sample J) (n : ℕ) :
    A.mean a (A.run u f n) = A.run u (A.mean a f) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,run,A.commute a,ih]

theorem run_preserves (u : ℕ → Sample J) {f : C(T,ℂ)} {t : T} {r : ℝ}
    (h : A.small f t r) (n : ℕ) : A.small (A.run u f n) t r := by
  induction n with
  | zero => exact h
  | succ n ih => exact A.preserves _ ih

theorem tail_bound (u : ℕ → Sample J) (f : C(T,ℂ)) {t : T} {r : ℝ} {i : ℕ}
    (h : A.small (A.mean (u i) f) t r) {n : ℕ} (hn : i+1 ≤ n) :
    A.small (A.run u f n) t r := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [run,A.run_commute]
    exact A.run_preserves _ h _
  | succ n _ ih => exact A.preserves _ ih

variable [CompactSpace T] [T2Space T] [SecondCountableTopology T]

/-- A countable family suffices even when the averaging group is uncountable. -/
theorem dense_samples (f : C(T,ℂ)) :
    ∃ u : ℕ → Sample J, ∀ a : Sample J, ∀ ε : ℝ, 0 < ε →
      ∃ i, dist (A.mean a f) (A.mean (u i) f) < ε := by
  let e : Sample J → C(T,ℂ) := fun a ↦ A.mean a f
  letI : Nonempty (Set.range e) :=
    ⟨⟨e ⟨0,fun _ ↦ 0⟩,⟨⟨0,fun _ ↦ 0⟩,rfl⟩⟩⟩
  obtain ⟨v,hv⟩ := exists_dense_seq (Set.range e)
  choose u hu using (fun i ↦ (v i).property)
  refine ⟨u,fun a ε hε ↦ ?_⟩
  obtain ⟨i,hi⟩ := hv.exists_dist_lt (⟨e a,a,rfl⟩ : Set.range e) hε
  refine ⟨i,?_⟩
  change dist (e a) (e (u i)) < ε
  rw [hu]
  exact hi

def cancels (f : C(T,ℂ)) : Prop :=
  ∀ t, ∀ ε : ℝ, 0 < ε → ∃ a : Sample J, A.small (A.mean a f) t ε

theorem convergence (f : C(T,ℂ)) (h : A.cancels f) :
    ∃ u : ℕ → Sample J, ∀ t, Tendsto (fun n ↦ A.run u f n t) atTop (𝓝 0) := by
  obtain ⟨u,hu⟩ := A.dense_samples f
  refine ⟨u,fun t ↦ Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨a,ha⟩ := h t (ε/4) (by linarith)
  obtain ⟨i,hi⟩ := hu a (ε/4) (by linarith)
  have hit : A.small (A.mean (u i) f) t (ε/2) := by
    intro j
    have hd := (ContinuousMap.dist_apply_le_dist (f := A.mean a f) (g := A.mean (u i) f)
      (A.act j t)).trans hi.le
    rw [dist_comm] at hd
    rw [← dist_zero_right]
    apply (dist_triangle _ (A.mean a f (A.act j t)) _).trans
    rw [dist_zero_right]
    linarith [ha j]
  refine ⟨i+1,fun n hn ↦ ?_⟩
  have hb := A.tail_bound u f hit hn (0:J)
  rw [A.zero] at hb
  rw [dist_zero_right]
  exact lt_of_le_of_lt hb (by linarith)

variable [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
omit [T2Space T] [SecondCountableTopology T] in
theorem mean_integral (hμ : ∀ j, MeasurePreserving (A.act j) μ μ) (a : Sample J)
    (f : C(T,ℂ)) : (∫ t, A.mean a f t ∂μ) = ∫ t, f t ∂μ := by
  have he (j) : (∫ t, f (A.act j t) ∂μ) = ∫ t, f t ∂μ := by
    rw [← integral_map (hμ j).measurable.aemeasurable f.continuous.aestronglyMeasurable,
      (hμ j).map_eq]
  simp only [mean_apply,integral_div]
  rw [integral_finset_sum (f:=fun i t ↦ f (A.act (a.v i) t)) Finset.univ (fun i _ ↦ (f.continuous.comp (A.cont (a.v i))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add_one]
  have hn : (a.n:ℂ)+1 ≠ 0 := by
    rw [← Nat.cast_add_one]
    exact_mod_cast Nat.succ_ne_zero a.n
  exact mul_div_cancel_left₀ _ hn

omit [T2Space T] [SecondCountableTopology T] in
theorem run_integral (hμ : ∀ j, MeasurePreserving (A.act j) μ μ) (u : ℕ → Sample J)
    (f : C(T,ℂ)) (n : ℕ) : (∫ t, A.run u f n t ∂μ) = ∫ t, f t ∂μ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run]
    rw [A.mean_integral hμ,ih]

theorem integral_zero (hμ : ∀ j, MeasurePreserving (A.act j) μ μ) (f : C(T,ℂ))
    (h : A.cancels f) : (∫ t, f t ∂μ) = 0 := by
  obtain ⟨u,hu⟩ := A.convergence f h
  have hb (n) (t : T) : ‖A.run u f n t‖ ≤ ‖f‖ := by
    have he := A.run_preserves u (t:=t) (f:=f) (r:=‖f‖)
      (fun _ ↦ f.norm_coe_le_norm _) n (0:J)
    rwa [A.zero] at he
  have hlim := tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=fun n t ↦ A.run u f n t) (f:=fun _ ↦ (0:ℂ)) (fun _ ↦ ‖f‖)
    (fun n ↦ (A.run u f n).continuous.aestronglyMeasurable)
    (integrable_const _) (fun n ↦ Filter.Eventually.of_forall (hb n))
    (Filter.Eventually.of_forall hu)
  simp only [A.run_integral hμ,integral_zero] at hlim
  simpa using (tendsto_nhds_unique hlim tendsto_const_nhds).symm

end Action
end BUFM.PositiveBG.OrbitMean
end

end


-- TriangularOrbits
section




/-! # Triangular elimination on a lattice with finite orbits -/
noncomputable section
namespace BUFM.PositiveBG.SignedSatake
open scoped Classical
open Module
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 160000
universe u

variable {X : Type u} (R : X → X → Prop)

def Fixed (f : X →₀ ℂ) := ∀ x y, R x y → f x = f y

/-- Lower terms may introduce new indices. Only indices at the top
grade are counted in the inner finite induction. -/
theorem exhaust (grade : X → ℕ) (P : (X →₀ ℂ) → Prop)
    (hz : P 0) (ha : ∀ {f g}, P f → P g → ∀ c : ℂ, P (f + c • g))
    (hb : ∀ x, ∃ g, P g ∧ Fixed R g ∧ g x ≠ 0 ∧
      ∀ y, g y ≠ 0 → R x y ∨ grade y < grade x)
    (f : X →₀ ℂ) (hf : Fixed R f) : P f := by
  suffices h : ∀ d : ℕ, ∀ a : X →₀ ℂ, Fixed R a →
      (∀ x, a x ≠ 0 → grade x < d) → P a from
    h (f.support.sup grade + 1) f hf fun x hx ↦
      Nat.lt_succ_of_le (Finset.le_sup (f:=grade) (Finsupp.mem_support_iff.mpr hx))
  intro d
  induction d with
  | zero =>
    intro a _ h
    have e : a = 0 := Finsupp.ext fun x ↦ by
      by_contra hx
      exact Nat.not_lt_zero _ (h x hx)
    exact e.symm ▸ hz
  | succ d ih =>
    suffices hs : ∀ s : Finset X, ∀ a : X →₀ ℂ, Fixed R a →
        (∀ x, a x ≠ 0 → grade x < d ∨ grade x = d ∧ x ∈ s) → P a by
      intro a aR h
      exact hs a.support a aR fun x hx ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (h x hx))).imp_right
        (fun he ↦ ⟨he,Finsupp.mem_support_iff.mpr hx⟩)
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro a aR h
      exact ih a aR fun x hx ↦ (h x hx).resolve_right fun e ↦ (by simpa using e.2)
    | @insert x s _ step =>
      intro a aR h
      have rest (y : X) (hy : y ≠ x) (hn : a y ≠ 0) :
          grade y < d ∨ grade y = d ∧ y ∈ s :=
        (h y hn).imp_right fun e ↦ ⟨e.1,(Finset.mem_insert.mp e.2).resolve_left hy⟩
      by_cases hx : a x = 0
      · exact step a aR fun y hn ↦ rest y (fun he ↦ hn (he.symm ▸ hx)) hn
      obtain ⟨g,hg,gR,hgx,hlo⟩ := hb x
      let c := a x / g x
      let b := a - c • g
      have bR : Fixed R b := by
        intro y z hR
        simp only [b,Finsupp.sub_apply,Finsupp.smul_apply,aR y z hR,gR y z hR]
      have hp : P b := by
        apply step b bR
        intro y hy
        have ne : y ≠ x := by
          rintro rfl
          exact hy (by simp [b,c,div_mul_cancel₀ _ hgx])
        by_cases e : g y = 0
        · exact rest y ne (by simpa [b,e] using hy)
        rcases hlo y e with hr|hlt
        · exact (hy (by simp [b,c,← aR x y hr,← gR x y hr,div_mul_cancel₀ _ hgx])).elim
        have hxd : grade x ≤ d := (h x hx).elim Nat.le_of_lt (fun t ↦ t.1.le)
        exact Or.inl (lt_of_lt_of_le hlt hxd)
      have hr : a = b + c • g := (sub_add_cancel _ _).symm
      exact hr.symm ▸ ha hp hg c

end BUFM.PositiveBG.SignedSatake
end

end


-- LatticeEvaluation
section




/-! # The group algebra of the valuation lattice as Laurent functions -/
noncomputable section
namespace BUFM.PositiveBG.SignedSatake
open scoped Classical
open Module
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 160000
universe u

abbrev Weight (ι : Type u) := ι → ℤ
abbrev Tuple (ι : Type u) := ι → ℂˣ
variable {ι : Type u} [Fintype ι]

def mon (x : Weight ι) : Tuple ι →* ℂ where
  toFun a := ∏ i, ((a i) ^ x i).val
  map_one' := by simp
  map_mul' a b := by simp only [Pi.mul_apply,mul_zpow,Units.val_mul,Finset.prod_mul_distrib]

theorem mon_zero (a : Tuple ι) : mon 0 a = 1 := by
  change (∏ i, ((a i) ^ (0 : ℤ)).val) = 1
  simp

theorem mon_add (x y : Weight ι) (a : Tuple ι) : mon (x+y) a = mon x a * mon y a := by
  change (∏ i, ((a i) ^ (x i+y i)).val) =
    (∏ i, ((a i) ^ x i).val) * ∏ i, ((a i) ^ y i).val
  simp only [zpow_add,Units.val_mul,Finset.prod_mul_distrib]

theorem one_slot (i : ι) (z : ℂˣ) (x : Weight ι) :
    mon x (fun j ↦ if j = i then z else 1) = z.val ^ x i := by
  change (∏ j, (((if j = i then z else 1 : ℂˣ)) ^ x j).val) = _
  rw [Finset.prod_eq_single i]
  · rw [if_pos rfl,Units.val_zpow_eq_zpow_val]
  · intro j _ h
    simp [h]
  simp

theorem distinct : Function.Injective (mon (ι:=ι)) := by
  intro x y e
  funext i
  let z : ℂˣ := Units.mk0 (((2:ℝ) : ℂ)) (by simp)
  have ht := DFunLike.congr_fun e (fun j ↦ if j = i then z else 1)
  rw [one_slot,one_slot] at ht
  apply (zpow_right_strictMono₀ (show (1:ℝ) < 2 from one_lt_two)).injective
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zpow,Complex.ofReal_zpow]
  exact ht

def evaluate : (Weight ι →₀ ℂ) →ₗ[ℂ] (Tuple ι → ℂ) :=
  Finsupp.linearCombination ℂ (fun x ↦ (mon x : Tuple ι → ℂ))

theorem unique : Function.Injective (evaluate (ι:=ι)) :=
  (linearIndependent_monoidHom (Tuple ι) ℂ).comp mon distinct

theorem expansion (c : Weight ι →₀ ℂ) (a : Tuple ι) :
    evaluate c a = ∑ x ∈ c.support, c x * mon x a := by
  rw [evaluate,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply]
  rfl

theorem single (x : Weight ι) (r : ℂ) (a : Tuple ι) :
    evaluate (Finsupp.single x r) a = r * mon x a := by
  rw [evaluate,Finsupp.linearCombination_single]
  rfl

end BUFM.PositiveBG.SignedSatake
end

end


-- IwasawaCharts
section




/-! # A single parabolic and valuation lattice for all unramified characters -/
noncomputable section
namespace BUFM.PositiveBG.SignedSatake
open scoped Classical
open Module
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 160000
universe u
variable {G : Type u} [Group G] {L : Subgroup G} {ι : Type}

/-- The square root of the modulus is a positive function on the
lattice of valuations. There is no dependence on an inducing character. -/
structure Chart (L : Subgroup G) (ι : Type) where
  P : Subgroup G
  degree : P → Weight ι
  mul : ∀ x y, degree (x*y) = degree x + degree y
  integral : ∀ x : P, x.val ∈ L → degree x = 0
  iwasawa : ∀ g : G, ∃ x : P, ∃ k : L, g = x.val * k.val
  lift : Weight ι → P
  right : ∀ a, degree (lift a) = a
  half : Weight ι → ℝ
  positive : ∀ a, 0 < half a
  zero : half 0 = 1
  add : ∀ x y, half (x+y) = half x * half y

namespace Chart
variable (D : Chart L ι)

theorem same_degree (x y : D.P) (h : (x.val : G ⧸ L) = y.val) :
    D.degree x = D.degree y := by
  have e : (x⁻¹*y).val ∈ L := QuotientGroup.eq.mp h
  calc
    D.degree x = D.degree x + D.degree (x⁻¹*y) := by rw [D.integral _ e,add_zero]
    _ = _ := by rw [← D.mul,mul_inv_cancel_left]

def index (q : G ⧸ L) : Weight ι := D.degree (D.iwasawa q.out).choose

theorem extension (x : D.P) : D.index x.val = D.degree x := by
  let q : G ⧸ L := x.val
  let y := (D.iwasawa q.out).choose
  obtain ⟨k,h⟩ := (D.iwasawa q.out).choose_spec
  change q.out = y.val * k.val at h
  apply D.same_degree
  have he : (y.val : G ⧸ L) = (q.out : G ⧸ L) := by
    apply QuotientGroup.eq.mpr
    rw [h,inv_mul_cancel_left]
    exact k.property
  exact he.trans (Quotient.out_eq q)

theorem lifted (a : Weight ι) : D.index (D.lift a).val = a :=
  (D.extension _).trans (D.right a)

variable [Fintype ι]
def normalized (a : Tuple ι) : D.P →* ULift.{u} ℂ where
  toFun x := ULift.up ((D.half (D.degree x) : ℂ) * mon (D.degree x) a)
  map_one' := by
    apply ULift.ext
    change (D.half (D.degree 1) : ℂ) * mon (D.degree 1) a = 1
    rw [D.integral 1 L.one_mem,D.zero,mon_zero,Complex.ofReal_one,one_mul]
  map_mul' x y := by
    apply ULift.ext
    change (D.half (D.degree (x*y)) : ℂ) * mon (D.degree (x*y)) a =
      ((D.half (D.degree x) : ℂ) * mon (D.degree x) a) *
        ((D.half (D.degree y) : ℂ) * mon (D.degree y) a)
    rw [D.mul,D.add,Complex.ofReal_mul,mon_add,mul_mul_mul_comm]

theorem normalized_integral (a : Tuple ι) (x : D.P) (h : x.val ∈ L) :
    D.normalized a x = 1 := by
  apply ULift.ext
  change (D.half (D.degree x) : ℂ) * mon (D.degree x) a = 1
  rw [D.integral x h,D.zero,mon_zero,Complex.ofReal_one,one_mul]

end Chart

end BUFM.PositiveBG.SignedSatake
end

end


-- SignedWeights
section


/-! # Signed permutations on cocharacters and unramified characters -/
noncomputable section
namespace BUFM.PositiveBG.SignedSatake
open scoped Classical
open Module
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 160000
universe u

structure Weyl (ι : Type u) where
  perm : Equiv.Perm ι
  change : ι → Prop

variable {ι : Type u}

def orbit (x y : Weight ι) : Prop :=
  ∃ e : Equiv.Perm ι, ∀ i, y i = x (e i) ∨ y i = -x (e i)

def same (a b : Tuple ι) : Prop :=
  ∃ e : Equiv.Perm ι, ∀ i, b i = a (e i) ∨ b i = (a (e i))⁻¹

namespace Weyl
variable (w : Weyl ι)

def act : Equiv.Perm (Weight ι) where
  toFun x i := if w.change i then -x (w.perm i) else x (w.perm i)
  invFun y j := if w.change (w.perm.symm j) then -y (w.perm.symm j) else y (w.perm.symm j)
  left_inv x := by
    funext j
    simp only [Equiv.apply_symm_apply]
    split <;> simp
  right_inv y := by
    funext i
    simp only [Equiv.symm_apply_apply]
    split <;> simp

def pull (a : Tuple ι) : Tuple ι := fun j ↦
  let i := w.perm.symm j
  if w.change i then (a i)⁻¹ else a i

theorem related (a : Tuple ι) : same a (w.pull a) := by
  refine ⟨w.perm.symm,fun i ↦ ?_⟩
  simp only [pull]
  split <;> simp

variable [Fintype ι]

theorem pairing (x : Weight ι) (a : Tuple ι) :
    mon (w.act x) a = mon x (w.pull a) := by
  change (∏ i, ((a i) ^ w.act x i).val) = ∏ i, ((w.pull a i) ^ x i).val
  rw [← Equiv.prod_comp w.perm (fun i ↦ ((w.pull a i) ^ x i).val)]
  apply Finset.prod_congr rfl
  intro i _
  simp only [pull,Equiv.symm_apply_apply,act,Equiv.coe_fn_mk]
  split <;> simp [zpow_neg,inv_zpow]

theorem change_variables (c : Weight ι →₀ ℂ) (a : Tuple ι) :
    evaluate (Finsupp.equivMapDomain w.act c) a = evaluate c (w.pull a) := by
  rw [expansion c (w.pull a),evaluate,Finsupp.linearCombination_equivMapDomain,Finsupp.linearCombination_apply,
    Finsupp.sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (c x * ·) (w.pairing x a)
end Weyl

theorem invariant [Fintype ι] (c : Weight ι →₀ ℂ)
    (h : ∀ a b, same a b → evaluate c a = evaluate c b) :
    Fixed orbit c := by
  rintro x y ⟨e,he⟩
  let w : Weyl ι := ⟨e,fun i ↦ y i = -x (e i)⟩
  have hm : w.act x = y := by
    funext i
    simp only [w, Weyl.act, Equiv.coe_fn_mk]
    split
    · exact (by assumption : y i = -x (e i)).symm
    · exact ((he i).resolve_right (by assumption)).symm
  have hc : Finsupp.equivMapDomain w.act c = c :=
    unique (funext fun a ↦ (w.change_variables c a).trans (h _ _ (w.related a)).symm)
  have hh := DFunLike.congr_fun hc (w.act x)
  rw [Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply,hm] at hh
  exact hh

end BUFM.PositiveBG.SignedSatake
end

end


-- LaurentExpansion
section




/-! # Invariant Laurent functions have finite Weyl-invariant coefficient systems -/
noncomputable section
namespace BUFM.PositiveBG.SignedSatake
open scoped Classical
open Module
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 160000
universe u

variable {ι : Type u} [Fintype ι]
open Submodule

def Laurent (ι : Type u) [Fintype ι] :=
  span ℂ (Set.range (fun x : Weight ι ↦ (mon x : Tuple ι → ℂ)))

theorem basis_mem (x : Weight ι) : (mon x : Tuple ι → ℂ) ∈ Laurent ι :=
  subset_span ⟨x,rfl⟩

theorem product {f g : Tuple ι → ℂ} (h : f ∈ Laurent ι) (k : g ∈ Laurent ι) :
    f * g ∈ Laurent ι := by
  induction h,k using Submodule.span_induction₂ with
  | mem_mem _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    have e : ⇑(mon x) * ⇑(mon y) = ⇑(mon (x+y)) := funext fun a ↦ (mon_add x y a).symm
    rw [e]
    exact basis_mem _
  | zero_left => rw [zero_mul]; exact zero_mem _
  | zero_right => rw [mul_zero]; exact zero_mem _
  | add_left _ _ _ _ _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | add_right _ _ _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul_left r _ _ _ _ hx => rw [smul_mul_assoc]; exact smul_mem _ r hx
  | smul_right r _ _ _ _ hx => rw [mul_smul_comm]; exact smul_mem _ r hx

def letter (ι : Type u) : Set (Tuple ι → ℂ) :=
  {f | ∃ i : ι, f = (fun a ↦ (a i).val) ∨ f = (fun a ↦ (a i)⁻¹.val)}

theorem coord (i : ι) (n : ℤ) :
    (fun a : Tuple ι ↦ ((a i) ^ n).val) ∈ Laurent ι := by
  let x : Weight ι := fun j ↦ if j=i then n else 0
  have e : (fun a : Tuple ι ↦ ((a i) ^ n).val) = mon x := by
    funext a
    change _ = ∏ j, (a j ^ x j).val
    rw [Finset.prod_eq_single i]
    · simp [x]
    · intro j _ hj
      simp [x,hj]
    simp
  exact e.symm ▸ basis_mem x

theorem expand {f : Tuple ι → ℂ} (h : f ∈ Algebra.adjoin ℂ (letter ι)) :
    ∃ c : Weight ι →₀ ℂ, evaluate c = f := by
  have ht : f ∈ Laurent ι := by
    induction h using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨i,hi|hi⟩ := hf
      · rw [hi]; simpa only [zpow_one] using coord i 1
      rw [hi]; simpa only [zpow_neg_one] using coord i (-1)
    | algebraMap r =>
      have e : algebraMap ℂ (Tuple ι → ℂ) r = r • ⇑(mon (0 : Weight ι)) := by
        funext a
        change r = r * mon 0 a
        rw [mon_zero,mul_one]
      rw [e]
      exact smul_mem _ r (basis_mem _)
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | mul _ _ _ _ hx hy => exact product hx hy
  change f ∈ LinearMap.range (evaluate (ι:=ι))
  rwa [evaluate,Finsupp.range_linearCombination]

theorem expand_invariant {f : Tuple ι → ℂ} (h : f ∈ Algebra.adjoin ℂ (letter ι))
    (k : ∀ a b, same a b → f a = f b) :
    ∃ c : Weight ι →₀ ℂ, evaluate c = f ∧ Fixed orbit c := by
  obtain ⟨c,rfl⟩ := expand h
  exact ⟨c,rfl,invariant c k⟩

end BUFM.PositiveBG.SignedSatake
end

end


-- HalfIntegerCuts
section




/-! # Detecting signed permutation orbits from the half-integer cuts -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake
open Finset
open scoped Classical
universe u
set_option maxHeartbeats 1500000
namespace HalfCuts

variable {ι : Type u} [Fintype ι]

def excess (x : Weight ι) (t : ℕ) : ℕ := ∑ i, ((x i).natAbs - t)
def cut (x : Weight ι) (t : ℕ) : ℕ := excess x t + excess x (t+1)
def energy (x : Weight ι) (t : ℕ) : ℕ := ∑ i, ((x i).natAbs - t)^2

theorem square (k t : ℕ) : (k-t)^2 = (k-t) + (k-(t+1)) + (k-(t+1))^2 := by
  by_cases h : k ≤ t
  · rw [Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le (by omega : k ≤ t+1)]
    rfl
  rw [show k-t = k-(t+1)+1 by omega]
  ring

theorem drop (x : Weight ι) (t : ℕ) :
    energy x t = cut x t + energy x (t+1) := by
  simp only [energy,cut,excess,← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ square _ _

theorem zero_of_high (x : Weight ι) {t : ℕ} (h : excess x 0 ≤ t) :
    energy x t = 0 ∧ excess x t = 0 := by
  have hle (i : ι) : (x i).natAbs ≤ t := by
    apply le_trans _ h
    simp only [excess,Nat.sub_zero]
    exact single_le_sum (f:=fun j ↦ (x j).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  exact ⟨sum_eq_zero fun i _ ↦ by rw [Nat.sub_eq_zero_of_le (hle i)];rfl,
    sum_eq_zero fun i _ ↦ Nat.sub_eq_zero_of_le (hle i)⟩

/-- Equality in the sum of all cuts forces equality at every individual cut,
and then equality of the tails at the integer breakpoints. -/
theorem comparison {x y : Weight ι} (h : ∀ t, cut y t ≤ cut x t) :
    energy y 0 ≤ energy x 0 ∧ (energy y 0 = energy x 0 → ∀ t, excess y t = excess x t) := by
  let B := excess x 0 + excess y 0
  have aux (b t : ℕ) (ht : B ≤ t+b) :
      energy y t ≤ energy x t ∧
      (energy y t = energy x t → ∀ k ≥ t, excess y k = excess x k) := by
    induction b generalizing t with
    | zero =>
      have hx : excess x 0 ≤ t := by unfold B at ht;omega
      have hy : excess y 0 ≤ t := by unfold B at ht;omega
      exact ⟨(zero_of_high y hy).1.le.trans (Nat.zero_le _),fun _ k hk ↦
        (zero_of_high y (hy.trans hk)).2.trans (zero_of_high x (hx.trans hk)).2.symm⟩
    | succ b ih =>
      obtain ⟨hl,he⟩ := ih (t+1) (by omega)
      rw [drop y,drop x]
      have hc := h t
      refine ⟨Nat.add_le_add hc hl,?_⟩
      intro eq k hk
      have e : energy y (t+1) = energy x (t+1) := by omega
      rcases hk.eq_or_lt with rfl|hlt
      · have := he e _ le_rfl
        unfold cut at hc eq
        omega
      exact he e k hlt
  obtain ⟨hl,he⟩ := aux B 0 (by omega)
  exact ⟨hl,fun h t ↦ he h _ (Nat.zero_le t)⟩

def count (x : Weight ι) (k : ℕ) := Fintype.card {i // (x i).natAbs = k}

theorem as_sum (x : Weight ι) (k : ℕ) :
    count x k = ∑ i, if (x i).natAbs = k then 1 else 0 := by
  rw [count,Fintype.card_subtype,← Finset.sum_filter]
  simp

theorem coefficient (x : Weight ι) (k : ℕ) :
    count x (k+1) + (excess x (k+1) + excess x (k+1)) = excess x k + excess x (k+2) := by
  simp only [as_sum,excess,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  split <;> omega

theorem constant (x : Weight ι) : count x 0 + excess x 0 = Fintype.card ι + excess x 1 := by
  have h : Fintype.card ι = ∑ _i : ι, (1:ℕ) := by simp
  rw [as_sum,h]
  simp only [excess,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  split <;> omega

theorem matched {x y : Weight ι} (h : ∀ k, excess y k = excess x k) : orbit x y := by
  let f := fun i ↦ (y i).natAbs
  let g := fun i ↦ (x i).natAbs
  have hc (k : ℕ) : Fintype.card {i // f i = k} = Fintype.card {i // g i = k} := by
    change count y k = count x k
    cases k with
    | zero =>
      have e := constant y
      rw [h,h,← constant x] at e
      exact Nat.add_right_cancel e
    | succ k =>
      have e := coefficient y k
      rw [h,h,h,← coefficient x] at e
      exact Nat.add_right_cancel e
  let q := fun k ↦ Fintype.equivOfCardEq (hc k)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight q).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨e,fun i ↦ ?_⟩
  have he : (x (e i)).natAbs = (y i).natAbs := (q (f i) ⟨i,rfl⟩).property
  omega

theorem strict {x y : Weight ι} (h : ∀ t, cut y t ≤ cut x t) :
    orbit x y ∨ energy y 0 < energy x 0 := by
  obtain ⟨hl,he⟩ := comparison h
  exact hl.eq_or_lt.imp (fun e ↦ matched (he e)) id

end HalfCuts
end BUFM.PositiveBG.SignedSatake
end

end


-- AdjacentReflections
section



/-! # Adjacent reflections suffice for the permutation action -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Equiv
universe u v
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {n : ℕ} {X : Type*}

def exchange (i j : Fin n) (y : Weight (Fin n)) : Weight (Fin n) := fun k ↦ y (swap i j k)
def negateAt (i : Fin n) (y : Weight (Fin n)) : Weight (Fin n) :=
  fun k ↦ if k = i then -y k else y k

inductive Basic (n : ℕ) : (Weight (Fin n) → Weight (Fin n)) → Prop where
  | pair (i j : Fin n) (adj : i.val+1 = j.val) : Basic n (exchange i j)
  | last (i : Fin n) (tip : i.val+1 = n) : Basic n (negateAt i)

theorem Basic.zero {s} (h : Basic n s) : s 0 = 0 := by
  cases h <;> funext k <;> simp [exchange,negateAt]

theorem Basic.twice {s} (h : Basic n s) : Function.Involutive s := by
  intro y
  cases h <;> funext k <;> simp [exchange,negateAt]
  split <;> simp

theorem three_swaps (i j k : Fin n) (hi : i ≠ k) (hj : j ≠ k) (h : i ≠ j)
    (y : Weight (Fin n)) : exchange i k y = exchange i j (exchange j k (exchange i j y)) := by
  funext a
  by_cases ha : a = i
  · subst a
    simp [exchange,swap_apply_of_ne_of_ne hi.symm hj.symm]
  by_cases hb : a = j
  · subst a
    simp [exchange,swap_apply_of_ne_of_ne h.symm hj,swap_apply_of_ne_of_ne h hi]
  by_cases hc : a = k
  · subst a
    simp [exchange,swap_apply_of_ne_of_ne hi.symm hj.symm]
  simp [exchange,swap_apply_of_ne_of_ne ha hc,swap_apply_of_ne_of_ne ha hb,
    swap_apply_of_ne_of_ne hb hc]

variable (F : Weight (Fin n) → X) (hF : ∀ s, Basic n s → ∀ y, F (s y) = F y)
include hF

theorem ascending (r : ℕ) (i j : Fin n) (ho : i.val ≤ j.val)
    (hr : j.val ≤ i.val+r) (y : Weight (Fin n)) : F (exchange i j y) = F y := by
  induction r generalizing i j y with
  | zero =>
    have e : i = j := by omega
    subst j
    unfold exchange; rw [Equiv.swap_self]; rfl
  | succ r ih =>
    by_cases he : i = j
    · subst j; unfold exchange; rw [Equiv.swap_self]; rfl
    by_cases ha : i.val+1 = j.val
    · exact hF _ (.pair _ _ ha) _
    let k : Fin n := ⟨i.val+1,by omega⟩
    have hk : k.val = i.val+1 := rfl
    rw [three_swaps i k j he (by omega) (by omega),hF _ (.pair i k rfl),
      ih k j (by omega) (by omega),hF _ (.pair i k rfl)]

theorem swaps (i j : Fin n) (y : Weight (Fin n)) : F (exchange i j y) = F y := by
  rcases le_total i.val j.val with h|h
  · exact ascending F hF n i j h (by omega) y
  · rw [show exchange i j y = exchange j i y by unfold exchange;rw [swap_comm]]
    exact ascending F hF n j i h (by omega) y

theorem permuted (e : Equiv.Perm (Fin n)) (y : Weight (Fin n)) :
    F (fun k ↦ y (e k)) = F y := by
  induction e using Equiv.Perm.swap_induction_on generalizing y with
  | one => rfl
  | swap_mul e i j _ ih =>
    exact (ih (exchange i j y)).trans (swaps F hF i j y)

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- SignedReflections
section


/-! # Generation of the signed permutations, including the empty lattice -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Equiv
universe u v
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {n : ℕ} {X : Type*}

theorem transported_sign (i j : Fin n) (x : Weight (Fin n)) :
    negateAt i x = exchange i j (negateAt j (exchange i j x)) := by
  funext k
  have h : swap i j k = j ↔ k = i := by rw [swap_apply_eq_iff,swap_apply_right]
  simp only [exchange,negateAt,h,Equiv.swap_apply_self]

variable (F : Weight (Fin n) → X) (hF : ∀ s, Basic n s → ∀ y, F (s y) = F y)
include hF
theorem sign (i : Fin n) (x : Weight (Fin n)) : F (negateAt i x) = F x := by
  have hn := i.isLt
  let j : Fin n := ⟨n-1,by omega⟩
  have he : j.val+1 = n := by dsimp [j];omega
  rw [transported_sign i j,swaps F hF,hF _ (.last j he),swaps F hF]

theorem signs (S : Finset (Fin n)) (x : Weight (Fin n)) :
    F (fun k ↦ if k ∈ S then -x k else x k) = F x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have ht : (fun k ↦ if k ∈ insert i S then -x k else x k) =
        negateAt i (fun k ↦ if k ∈ S then -x k else x k) := by
      funext k
      by_cases he : k = i
      · subst k
        simp [negateAt,hi]
      simp [negateAt,he]
    rw [ht,sign F hF,ih]

theorem all_signed {x y : Weight (Fin n)} (h : orbit x y) : F x = F y := by
  obtain ⟨e,he⟩ := h
  let S := Finset.univ.filter (fun k ↦ y k ≠ x (e k))
  have hv : y = (fun k ↦ if k ∈ S then -x (e k) else x (e k)) := by
    funext k
    by_cases h₀ : y k = x (e k)
    · simp [S,h₀]
    have hm : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₀⟩
    rw [if_pos hm]
    exact (he k).resolve_left h₀
  exact ((congrArg F hv).trans ((signs F hF S (fun k ↦ x (e k))).trans (permuted F hF e x))).symm

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- TranslatedChambers
section




/-! # Recover the central weight from translated chamber bounds -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}

theorem Basic.linear (hs : Basic n s) (x y : Weight (Fin n)) : s (x+y) = s x + s y := by
  cases hs with
  | pair => rfl
  | last i _ =>
    funext j
    by_cases h : j = i <;> simp [negateAt,h,add_comm]

theorem Basic.scaling (hs : Basic n s) (k : ℤ) (x : Weight (Fin n)) :
    s (k • x) = k • s x := by
  cases hs with
  | pair => rfl
  | last i _ =>
    funext j
    by_cases h : j = i <;> simp [negateAt,h]

theorem Basic.fixed (hs : Basic n s) (x : Weight (Fin n)) : s (x+s x) = x+s x := by
  rw [hs.linear,hs.twice x,add_comm]

def pairing (x y : Weight (Fin n)) : ℤ := ∑ i, x i * y i

theorem Basic.adjoint (hs : Basic n s) (x y : Weight (Fin n)) :
    pairing (s x) y = pairing x (s y) := by
  cases hs with
  | pair i j _ =>
    apply Fintype.sum_equiv (Equiv.swap i j)
    intro k
    simp [exchange]
  | last i _ =>
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i <;> simp [negateAt,h]

theorem pairing_sq (x : Weight (Fin n)) :
    pairing x x = (HalfCuts.energy x 0 : ℤ) := by
  simp only [pairing,HalfCuts.energy,Nat.sub_zero,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

theorem pairing_sum (x y : Weight (Fin n)) (k : ℤ) :
    pairing (x+k • y) (x+k • y) = pairing x x + 2*k*pairing y x + k^2*pairing y y := by
  simp only [pairing,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem slope_zero (a b : ℤ) (h : ∀ k : ℤ, a + k*b ≤ 0) : b = 0 := by
  have ha := h 0
  by_cases h₁ : b ≥ 1
  · have he := h (1-a)
    nlinarith
  by_cases h₂ : b ≤ -1
  · have he := h (a-1)
    nlinarith
  omega

theorem test_direction {x y z : Weight (Fin n)}
    (h : ∀ k : ℤ, HalfCuts.energy (x+k • z) 0 ≤ HalfCuts.energy (y+k • z) 0) :
    pairing z x = pairing z y := by
  suffices 2*(pairing z x - pairing z y) = 0 by omega
  apply slope_zero (pairing x x - pairing y y)
  intro k
  have he : pairing (x+k • z) (x+k • z) ≤ pairing (y+k • z) (y+k • z) := by
    rw [pairing_sq,pairing_sq]
    exact_mod_cast h k
  rw [pairing_sum,pairing_sum] at he
  linarith

theorem central_weight (hs : Basic n s) {x y : Weight (Fin n)}
    (h : ∀ a, s a = a → HalfCuts.energy (x+a) 0 ≤ HalfCuts.energy (y+a) 0) :
    x+s x = y+s y := by
  have sum (a b c : Weight (Fin n)) : pairing (a+b) c = pairing a c + pairing b c := by
    simp [pairing,add_mul,Finset.sum_add_distrib]
  funext i
  let e : Weight (Fin n) := Pi.single i 1
  have he (z : Weight (Fin n)) : pairing e z = z i := by
    unfold pairing
    rw [Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hj
      simp [e,hj]
    · simp
  have q := test_direction (z:=e+s e) (fun k ↦ h _ (by rw [hs.scaling,hs.fixed]))
  rw [sum,sum,hs.adjoint,hs.adjoint,he,he,he,he] at q
  exact q

theorem orbit_energy {x y : Weight (Fin n)} (h : orbit x y) :
    HalfCuts.energy y 0 = HalfCuts.energy x 0 := by
  obtain ⟨e,he⟩ := h
  apply Fintype.sum_equiv e
  intro i
  rcases he i with hi|hi <;> simp [hi]

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- CosetSums
section


/-! # Linear combinations of compact spherical tests -/
noncomputable section
namespace BUFM.PositiveBG.SignedSatake
open scoped Classical
open Module
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 160000
universe u
open BUFM.Control.Adeles.SphericalHecke
variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {L : Subgroup G}

theorem support_closed (ho : IsOpen (L : Set G)) (f : G → ℂ)
    (hr : ∀ g : G, ∀ k : L, f (g * k.val) = f g) :
    IsClosed (Function.support f) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro g hg
  let s := (fun t ↦ g⁻¹ * t) ⁻¹' (L : Set G)
  refine ⟨s,?_,ho.preimage (continuous_const.mul continuous_id),?_⟩
  · intro y hy
    have h : f y = f g := by
      have e := hr g ⟨g⁻¹*y,hy⟩
      simpa only [mul_inv_cancel_left] using e
    exact fun h' ↦ hg (show f g ≠ 0 by rw [←h]; exact h')
  change g⁻¹ * g ∈ L
  rw [inv_mul_cancel]
  exact L.one_mem

def zeroTest (L : Subgroup G) : Test L where
  value _ := 0
  compact := by simpa [Function.support] using (isCompact_empty (α:=G))
  left _ _ := rfl
  right _ _ := rfl

def plus (ho : IsOpen (L : Set G)) (h k : Test L) (c : ℂ) : Test L where
  value t := h.value t + c * k.value t
  left t l := by rw [h.left,k.left]
  right t l := by rw [h.right,k.right]
  compact := by
    refine (h.compact.union k.compact).of_isClosed_subset (support_closed ho _ ?_) ?_
    · intro t l
      rw [h.right,k.right]
    intro g hg
    by_contra hn
    have hn' : h.value g = 0 ∧ k.value g = 0 := by
      simpa [Function.support] using hn
    exact hg (by simp only [hn'.1,hn'.2,mul_zero,add_zero])

theorem coefficients_plus (ho : IsOpen (L : Set G)) (h k : Test L) (c : ℂ) :
    (plus ho h k c).coefficients ho = h.coefficients ho + c • k.coefficients ho := by
  ext t
  rfl

theorem coefficients_zero (ho : IsOpen (L : Set G)) :
    (zeroTest L).coefficients ho = 0 := by
  ext t
  rfl

end BUFM.PositiveBG.SignedSatake
end

end


-- CosetCells
section


/-! # A compact test for a single double coset -/
noncomputable section
namespace BUFM.PositiveBG.SignedSatake
open scoped Classical
open Module
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 160000
universe u
open BUFM.Control.Adeles.SphericalHecke
variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {L : Subgroup G}

def cell (L : Subgroup G) (t g : G) := ∃ a b : L, g = a.val * t * b.val

omit [TopologicalSpace G] [ContinuousMul G] in
theorem cell_left (t g : G) (l : L) : cell L t (l.val * g) ↔ cell L t g := by
  constructor
  · rintro ⟨a,b,e⟩
    refine ⟨l⁻¹ * a,b,?_⟩
    rw [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,mul_assoc,←mul_assoc a.val,←e,
      inv_mul_cancel_left]
  rintro ⟨a,b,rfl⟩
  exact ⟨l*a,b,by simp [mul_assoc]⟩

omit [TopologicalSpace G] [ContinuousMul G] in
theorem cell_right (t g : G) (l : L) : cell L t (g*l.val) ↔ cell L t g := by
  constructor
  · rintro ⟨a,b,e⟩
    refine ⟨a,b*l⁻¹,?_⟩
    rw [Subgroup.coe_mul,Subgroup.coe_inv,←mul_assoc,←e,mul_inv_cancel_right]
  rintro ⟨a,b,rfl⟩
  exact ⟨a,b*l,by simp [mul_assoc]⟩

theorem cell_compact (hc : IsCompact (L : Set G)) (t : G) :
    IsCompact {g | cell L t g} := by
  let f (z : G × G) := z.1 * t * z.2
  have e : {g | cell L t g} = f '' ((L : Set G) ×ˢ (L : Set G)) := by
    ext g
    constructor
    · rintro ⟨a,b,h⟩
      exact ⟨(a.val,b.val),⟨a.property,b.property⟩,h.symm⟩
    rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,rfl⟩
  rw [e]
  exact (hc.prod hc).image ((continuous_fst.mul continuous_const).mul continuous_snd)

def indicator (hc : IsCompact (L : Set G)) (t : G) : Test L where
  value g := if cell L t g then 1 else 0
  compact := by
    have he : Function.support (fun g ↦ if cell L t g then (1:ℂ) else 0) =
        {g | cell L t g} := by ext g; simp [Function.support]
    rw [he]
    exact cell_compact hc t
  left g l := by simp only [cell_left]
  right g l := by simp only [cell_right]

theorem coefficients_mem (ho : IsOpen (L : Set G)) (hc : IsCompact (L : Set G))
    (t : G) (q : G ⧸ L) :
    q ∈ ((indicator hc t).coefficients ho).support ↔ cell L t q.out := by
  rw [Finsupp.mem_support_iff]
  change (if cell L t q.out then (1:ℂ) else 0) ≠ 0 ↔ _
  simp

end BUFM.PositiveBG.SignedSatake
end

end


-- CosetLattice
section



/-! # The normalized coefficient map computed on right cosets -/
noncomputable section
namespace BUFM.PositiveBG.SignedSatake
open scoped Classical
open Module
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 160000
universe u
open BUFM.Control.Adeles.SphericalHecke
variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {L : Subgroup G}

variable {ι : Type}
namespace Chart
variable (D : Chart L ι)

/-- First work in the group algebra of the torus lattice. -/
def row (q : G ⧸ L) : Weight ι →₀ ℂ :=
  Finsupp.single (D.index q) (D.half (D.index q) : ℂ)

def transform (ho : IsOpen (L : Set G)) (h : Test L) : Weight ι →₀ ℂ :=
  Finsupp.linearCombination ℂ D.row (h.coefficients ho)

theorem transform_zero (ho : IsOpen (L : Set G)) : D.transform ho (zeroTest L) = 0 := by
  rw [transform,coefficients_zero,map_zero]

theorem transform_sum (ho : IsOpen (L : Set G)) (h k : Test L) (c : ℂ) :
    D.transform ho (plus ho h k c) = D.transform ho h + c • D.transform ho k := by
  simp only [transform,coefficients_plus,map_add,map_smul]

theorem term [Fintype ι] (ho : IsOpen (L : Set G)) (h : Test L) (a : Tuple ι) :
    evaluate (D.transform ho h) a =
      ∑ q ∈ (h.coefficients ho).support, h.value q.out *
        ((D.half (D.index q) : ℂ) * mon (D.index q) a) := by
  rw [transform,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul,Pi.smul_apply,row,single]
  rfl

def slice (ho : IsOpen (L : Set G)) (hc : IsCompact (L : Set G)) (x y : Weight ι) :=
  ((indicator hc (D.lift x).val).coefficients ho).support.filter (fun q ↦ D.index q = y)

theorem slice_iff (ho : IsOpen (L : Set G)) (hc : IsCompact (L : Set G))
    (x y : Weight ι) (q : G ⧸ L) :
    q ∈ D.slice ho hc x y ↔ cell L (D.lift x).val q.out ∧ D.index q = y := by
  rw [slice,Finset.mem_filter,coefficients_mem]

theorem diagonal (ho : IsOpen (L : Set G)) (hc : IsCompact (L : Set G)) (x : Weight ι) :
    (D.slice ho hc x x).Nonempty := by
  let t := (D.lift x).val
  let q : G ⧸ L := t
  refine ⟨q,(D.slice_iff ho hc x x q).mpr ⟨?_, D.lifted x⟩⟩
  have e : (t : G ⧸ L) = (q.out : G ⧸ L) := (Quotient.out_eq q).symm
  refine ⟨1,⟨t⁻¹ * q.out,QuotientGroup.eq.mp e⟩,?_⟩
  change q.out = (1 : G) * t * (t⁻¹ * q.out)
  rw [one_mul,mul_inv_cancel_left]

theorem count (ho : IsOpen (L : Set G)) (hc : IsCompact (L : Set G)) (x y : Weight ι) :
    D.transform ho (indicator hc (D.lift x).val) y =
      ((D.slice ho hc x y).card : ℂ) * (D.half y : ℂ) := by
  let t := (D.lift x).val
  let h := indicator hc t
  have e : ((D.slice ho hc x y).card : ℂ) * (D.half y : ℂ) =
      ∑ _q ∈ D.slice ho hc x y, (D.half y : ℂ) := by
    rw [Finset.sum_const,nsmul_eq_mul]
  rw [e,slice,Finset.sum_filter,transform,Finsupp.linearCombination_apply,Finsupp.sum,
    Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro q hq
  have he : h.coefficients ho q = 1 := by
    change (if cell L t q.out then (1 : ℂ) else 0) = _
    exact if_pos ((coefficients_mem ho hc t q).mp hq)
  change h.coefficients ho q * D.row q y = _
  rw [he,one_mul,row,Finsupp.single_apply]
  split <;> simp_all only

end Chart

end BUFM.PositiveBG.SignedSatake
end

end


-- RadicalCosets
section


/-! # Unipotent cosets and the fibres of the Iwasawa projection -/
noncomputable section
namespace BUFM.PositiveBG.SignedSatake
open scoped Classical
open Module
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 160000
universe u
variable {G : Type u} [Group G] {L : Subgroup G} {ι : Type}

/-- A transverse subgroup of the parabolic with degree zero. For a
minimal parabolic use its unipotent radical. -/
structure FibreData (D : Chart L ι) where
  N : Subgroup G
  in_kernel : ∀ a : N, ∃ p : D.P, p.val = a.val ∧ D.degree p = 0
  decompose : ∀ p : D.P, ∃ (a : N) (k : L), p.val = (D.lift (D.degree p)).val * a.val * k.val

theorem related_cell {g h : G} (e : (g : G ⧸ L) = h) (t : G) :
    cell L t g ↔ cell L t h := by
  let a : L := ⟨g⁻¹*h,QuotientGroup.eq.mp e⟩
  have he : h = g * a.val := (mul_inv_cancel_left g h).symm
  rw [he,cell_right]

namespace FibreData
variable {D : Chart L ι} (U : FibreData D)

abbrev integral : Subgroup U.N := L.comap U.N.subtype
abbrev Domain := U.N ⧸ U.integral

def push (y : Weight ι) (q : U.Domain) : G ⧸ L := (D.lift y).val * q.out.val

theorem push_mk (y : Weight ι) (a : U.N) :
    U.push y a = ((D.lift y).val * a.val : G) := by
  let q : U.Domain := a
  have e : (q.out : U.Domain) = a := Quotient.out_eq q
  apply QuotientGroup.eq.mpr
  change ((D.lift y).val * q.out.val)⁻¹ * ((D.lift y).val * a.val) ∈ L
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  change q.out⁻¹ * a ∈ U.integral
  exact QuotientGroup.eq.mp e

theorem push_injective (y : Weight ι) : Function.Injective (U.push y) := by
  intro q r e
  have h : ((D.lift y).val * q.out.val)⁻¹ * ((D.lift y).val * r.out.val) ∈ L :=
    QuotientGroup.eq.mp e
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left] at h
  have h' : (q.out : U.Domain) = r.out := QuotientGroup.eq.mpr h
  exact (Quotient.out_eq q).symm.trans (h'.trans (Quotient.out_eq r))

theorem index_push (y : Weight ι) (q : U.Domain) : D.index (U.push y q) = y := by
  obtain ⟨p,hp,he⟩ := U.in_kernel q.out
  have ht : U.push y q = (((D.lift y * p).val : G) : G ⧸ L) := by
    rw [Subgroup.coe_mul,hp]
    rfl
  rw [ht,D.extension,D.mul,D.right,he,add_zero]

theorem range_push (y : Weight ι) (q : G ⧸ L) (e : D.index q = y) :
    ∃ z, U.push y z = q := by
  let p := (D.iwasawa q.out).choose
  obtain ⟨k,hk⟩ := (D.iwasawa q.out).choose_spec
  obtain ⟨a,l,ha⟩ := U.decompose p
  refine ⟨a,?_⟩
  rw [U.push_mk]
  change q.out = p.val * k.val at hk
  change D.degree p = y at e
  rw [ha,e,mul_assoc] at hk
  calc
    _ = (q.out : G ⧸ L) := by
      apply QuotientGroup.eq.mpr
      rw [hk,inv_mul_cancel_left]
      exact L.mul_mem l.property k.property
    _ = q := Quotient.out_eq q

end FibreData

end BUFM.PositiveBG.SignedSatake
end

end


-- UnipotentVolumes
section


/-! # Counting integral unipotent cosets in each coefficient -/
noncomputable section
namespace BUFM.PositiveBG.SignedSatake
open scoped Classical
open Module
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 160000
universe u
open BUFM.Control.Adeles.SphericalHecke
variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {L : Subgroup G}

variable {ι : Type}
namespace FibreData
variable {D : Chart L ι} (U : FibreData D)

def samples (x y : Weight ι) : Set U.Domain :=
  {q | cell L (D.lift x).val ((D.lift y).val * q.out.val)}

def volume (x y : Weight ι) := Nat.card (U.samples x y)

theorem cell_push (x y : Weight ι) (q : U.Domain) :
    q ∈ U.samples x y ↔ cell L (D.lift x).val (U.push y q).out :=
  related_cell (g:=(D.lift y).val * q.out.val) (h:=(U.push y q).out)
    (Quotient.out_eq (U.push y q)).symm _

variable (ho : IsOpen (L : Set G)) (hc : IsCompact (L : Set G))

def indexMap (x y : Weight ι) : U.samples x y → D.slice ho hc x y :=
  fun q ↦ ⟨U.push y q.val,(D.slice_iff ho hc x y _).mpr
    ⟨(U.cell_push x y q.val).mp q.property, U.index_push y q.val⟩⟩

theorem bijective (x y : Weight ι) : Function.Bijective (U.indexMap ho hc x y) := by
  constructor
  · intro p q e
    exact Subtype.ext (U.push_injective y (congrArg Subtype.val e))
  intro z
  obtain ⟨h,he⟩ := (D.slice_iff ho hc x y z.val).mp z.property
  obtain ⟨q,hq⟩ := U.range_push y z.val he
  have h' : q ∈ U.samples x y := (U.cell_push x y q).mpr (by rwa [hq])
  exact ⟨⟨q,h'⟩,Subtype.ext hq⟩

theorem measure (x y : Weight ι) : U.volume x y = (D.slice ho hc x y).card := by
  rw [volume,Nat.card_congr (Equiv.ofBijective _ (U.bijective ho hc x y)),
    Nat.card_eq_fintype_card,Fintype.card_coe]

def integralValue (x y : Weight ι) := (U.volume x y : ℝ) * D.half y

theorem formula (x y : Weight ι) :
    D.transform ho (indicator hc (D.lift x).val) y = (U.integralValue x y : ℂ) := by
  rw [D.count,integralValue,Complex.ofReal_mul,Complex.ofReal_natCast,U.measure ho hc]

include ho hc in
theorem leading (x : Weight ι) : 0 < U.integralValue x x := by
  rw [integralValue,U.measure ho hc]
  exact mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr (D.diagonal ho hc x))) (D.positive x)

end FibreData

end BUFM.PositiveBG.SignedSatake
end

end


-- ChamberSupport
section



/-! # The support inequality and Weyl symmetry suffice for inversion -/
noncomputable section
namespace BUFM.PositiveBG.SignedSatake
open scoped Classical
open Module
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 160000
universe u
variable {G : Type u} [Group G] {L : Subgroup G} {ι : Type}

/-- The two local assertions correspond to invariance of the normalized
constant term and the intersection inequality in Haines and Rostami §10.
They concern only individual double cosets. -/
structure Chamber (L : Subgroup G) (ι : Type) where
  A : Chart L ι
  U : FibreData A
  symmetry : ∀ x y z, orbit y z → U.integralValue x y = U.integralValue x z
  bound : ∃ d : Weight ι → ℕ, ∀ x y, ∀ a : U.N,
    cell L (A.lift x).val ((A.lift y).val * a.val) → orbit x y ∨ d y < d x

open BUFM.Control.Adeles.SphericalHecke
namespace Chamber
variable (C : Chamber L ι)
variable [TopologicalSpace G] [ContinuousMul G]
    (ho : IsOpen (L : Set G)) (hc : IsCompact (L : Set G))

theorem fixed (x : Weight ι) :
    Fixed orbit (C.A.transform ho (indicator hc (C.A.lift x).val)) := by
  intro y z e
  rw [C.U.formula ho hc,C.U.formula ho hc,C.symmetry x y z e]

theorem nonzero (x : Weight ι) : C.A.transform ho (indicator hc (C.A.lift x).val) x ≠ 0 := by
  rw [C.U.formula ho hc,Complex.ofReal_ne_zero]
  exact (C.U.leading ho hc x).ne'

theorem sample {x y : Weight ι}
    (hne : C.A.transform ho (indicator hc (C.A.lift x).val) y ≠ 0) :
    ∃ a : C.U.N, cell L (C.A.lift x).val ((C.A.lift y).val * a.val) := by
  have h : C.U.volume x y ≠ 0 := by
    intro e
    apply hne
    rw [C.U.formula ho hc,FibreData.integralValue,e,Nat.cast_zero,zero_mul,Complex.ofReal_zero]
  obtain ⟨q⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h)).1
  exact ⟨q.val.out,q.property⟩

include hc in
theorem inversion (c : Weight ι →₀ ℂ) (h : Fixed orbit c) :
    ∃ t : Test L, C.A.transform ho t = c := by
  obtain ⟨d,hd⟩ := C.bound
  have hz : ∃ t : Test L, C.A.transform ho t = 0 :=
    ⟨zeroTest L,C.A.transform_zero ho⟩
  refine exhaust orbit d (fun w ↦ ∃ t : Test L, C.A.transform ho t = w) hz ?_ ?_ c h
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ r
    exact ⟨plus ho a b r,C.A.transform_sum ho a b r⟩
  intro x
  let t := indicator hc (C.A.lift x).val
  refine ⟨C.A.transform ho t,⟨t,rfl⟩,C.fixed ho hc x,C.nonzero ho hc x,?_⟩
  intro y e
  obtain ⟨a,ha⟩ := C.sample ho hc e
  exact hd x y a ha

end Chamber

end BUFM.PositiveBG.SignedSatake
end

end
