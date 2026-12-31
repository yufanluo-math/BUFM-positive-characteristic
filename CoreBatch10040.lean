import CoreBatch00560
import RedIKReflection
import CoreBatch10018
import CoreBatch10029
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue


-- RedIKMonomial
section



/-! # Normalizing the Bruhat representative and conjugating elementary matrices -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.GK
open Module LinearMap Filter Topology
open scoped Classical
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 410000
open Matrix BUFM.PositiveBG.FormTests
variable {F : Type u} [Field F] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq

open BUFM.PositiveBG.CellCalculation

structure Monomial (x : GL (Index.{u} n) F) (σ : Equiv.Perm (Index.{u} n)) (β : (Index.{u} n) → F) : Prop where
  nonzero : ∀ i, β i ≠ 0
  entry : ∀ i j, x.val i j = if i = σ j then β j else 0

theorem decompose (x : GL (Index.{u} n) F) :
    ∃ u ∈ upper, ∃ v ∈ upper, ∃ (m : GL (Index.{u} n) F) (σ : Equiv.Perm (Index.{u} n)) (β : (Index.{u} n) → F),
      x = u * m * v ∧ Monomial m σ β := by
  obtain ⟨σ,b,a,hb,ha,hd,e⟩ := bruhat x
  let d : (Index.{u} n) → F := fun i ↦ b.val i i
  have hn : ∀ i, d i ≠ 0 := by
    have t : b.val.det ≠ 0 := (GeneralLinearGroup.det b).ne_zero
    rw [det_of_upperTriangular hb,Finset.prod_ne_zero_iff] at t
    exact fun i ↦ t i (Finset.mem_univ _)
  let D : GL (Index.{u} n) F :=
    ⟨diagonal d,diagonal (fun i ↦ (d i)⁻¹),by rw [diagonal_mul_diagonal];simp [hn],
      by rw [diagonal_mul_diagonal];simp [hn]⟩
  refine ⟨b * D⁻¹,?_,a⁻¹,upper_inv ⟨fun i j e ↦ ha e,hd⟩,D * weyl σ,
    σ,d ∘ σ,?_,fun i ↦ hn _,?_⟩
  · change UnitUpper (b * D⁻¹)
    constructor
    · intro i j h
      change (b.val * diagonal (fun i ↦ (d i)⁻¹)) i j = 0
      rw [mul_diagonal,hb h,zero_mul]
    intro i
    change (b.val * diagonal (fun i ↦ (d i)⁻¹)) i i = 1
    rw [mul_diagonal]
    exact mul_inv_cancel₀ (hn i)
  · simp [e,mul_assoc]
  intro i j
  change (diagonal d * permutation (F:=F) σ) i j = _
  rw [right_permutation,diagonal_apply]
  split <;> simp_all only [Function.comp_apply]

def elementary {i j : (Index.{u} n)} (h : i < j) (t : F) : GL (Index.{u} n) F :=
  ⟨transvection i j t,transvection i j (-t),
    by rw [transvection_mul_transvection_same i j h.ne,add_neg_cancel,transvection_zero],
    by rw [transvection_mul_transvection_same i j h.ne,neg_add_cancel,transvection_zero]⟩

theorem elementary_ne {i j a b : (Index.{u} n)} (h : i < j) (t : F) (ne : ¬ (i = a ∧ j = b)) :
    (elementary h t).val a b = (1 : Matrix (Index.{u} n) (Index.{u} n) F) a b := by
  change transvection i j t a b = _
  rw [transvection,Matrix.add_apply,StdBasisMatrix.apply_of_ne _ _ _ _ _ ne,add_zero]

theorem elementary_mem {i j : (Index.{u} n)} (h : i < j) (t : F) : elementary h t ∈ upper := by
  change UnitUpper _
  constructor
  · intro a b e
    rw [elementary_ne h t (by rintro ⟨rfl,rfl⟩;exact (not_lt_of_ge h.le) e),
      Matrix.one_apply_ne (ne_of_gt e)]
  intro a
  rw [elementary_ne h t (by rintro ⟨rfl,rfl⟩;exact lt_irrefl _ h),Matrix.one_apply_eq]

theorem elementary_sum {i j : (Index.{u} n)} (h : i < j) (t : F) :
    simpleSum (elementary h t) = if ix j = ix i + 1 then t else 0 := by
  have zero (a b : (Index.{u} n)) (e : ¬ (i = a ∧ j = b)) :
      (if ix b = ix a + 1 then (elementary h t).val a b else 0) = 0 := by
    split
    next d =>
      rw [elementary_ne h t e,Matrix.one_apply_ne (by intro s;subst b;omega)]
    rfl
  unfold simpleSum
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · change (if ix j = ix i + 1 then transvection i j t i j else 0) = _
      rw [transvection,Matrix.add_apply,StdBasisMatrix.apply_same,Matrix.one_apply_ne h.ne,zero_add]
    · exact fun b _ hb ↦ zero i b (fun e ↦ hb e.2.symm)
    simp
  · exact fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ zero a b (fun e ↦ ha e.1.symm)
  simp

theorem Monomial.intertwine {x : GL (Index.{u} n) F} {σ : Equiv.Perm (Index.{u} n)} {β : (Index.{u} n) → F}
    (hx : Monomial x σ β) {i j : (Index.{u} n)} (h : i < j) (w : σ i < σ j) (t : F) :
    x * elementary h t = elementary w (t * (β i / β j)) * x := by
  apply Units.ext
  ext a b
  change (x.val * transvection i j t) a b =
    (transvection (σ i) (σ j) (t * (β i / β j)) * x.val) a b
  by_cases e : a = σ i
  · subst a
    rw [transvection_mul_apply_same]
    by_cases e : b = j
    · subst b
      rw [mul_transvection_apply_same,hx.entry (σ i) i,hx.entry (σ j) j,
        if_pos rfl,if_pos rfl,mul_assoc,div_mul_cancel₀ _ (hx.nonzero j)]
    rw [mul_transvection_apply_of_ne _ _ _ _ e,hx.entry (σ j) b,if_neg (σ.injective.ne (Ne.symm e)),
      mul_zero,add_zero]
  rw [transvection_mul_apply_of_ne _ _ _ _ e]
  by_cases f : b = j
  · subst b
    rw [mul_transvection_apply_same,hx.entry a i,if_neg e,mul_zero,add_zero]
  rw [mul_transvection_apply_of_ne _ _ _ _ f]


end BUFM.Jacquet.Whittaker.GK
end


end


-- RedIKOrbit
section


/-! # The orbit calculation for Whittaker functionals over a field -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.GK
open Module LinearMap Filter Topology
open scoped Classical
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 410000
open Matrix BUFM.PositiveBG.FormTests
variable {F : Type u} [Field F] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq

variable {C : Type u} [Field C] {χ : F → C}

structure Character (χ : F → C) : Prop where
  add : ∀ s t, χ (s+t) = χ s * χ t
  zero : χ 0 = 1
  nontrivial : ∃ t, χ t ≠ 1

theorem Character.segment (h : Character χ) :
    Segment (arrow : GL (Index.{u} n) F → _) (χ ∘ simpleSum) upper where
  toFlip := arrow_flip
  stable _ e := upper_arrow e
  mul _ e _ f := (congrArg χ (UnitUpper.add e f)).trans (h.add _ _)
  one := (congrArg χ simpleSum_one).trans h.zero
  same x _ := congrArg χ (simple_arrow x)

theorem Character.rigid (h : Character χ) {c : F} (he : ∀ t, χ (t*c) = χ t) : c = 1 := by
  by_contra hn
  obtain ⟨s,hs⟩ := h.nontrivial
  let t := s / (c-1)
  have e : t*c + -t = s := by
    rw [← sub_eq_add_neg,← mul_sub_one]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
  exact hs (by rw [← e,h.add,he,← h.add,add_neg_cancel,h.zero])

theorem Character.symmetry (h : Character χ) {x : GL (Index.{u} n) F} {σ : Equiv.Perm (Index.{u} n)} {β : (Index.{u} n) → F}
    (hx : Monomial x σ β)
    (hc : ∀ a ∈ upper, ∀ b ∈ upper, x * b = a * x → χ (simpleSum a) = χ (simpleSum b)) :
    arrow x = x := by
  let T := σ.trans rev
  have et (i : (Index.{u} n)) : ix (T i) = n - (ix (σ i) + 1) := ix_rev _
  have runs (i j : (Index.{u} n)) (e : ix j = ix i + 1) (lt : ix (T j) < ix (T i)) :
      ix (T i) = ix (T j) + 1 ∧ β i = β j := by
    have h₁ : i < j := show ix i < ix j from by omega
    have h₂ : σ i < σ j := rev_lt_rev.mp lt
    have hf (t : F) := hc _ (elementary_mem h₂ _) _ (elementary_mem h₁ t) (hx.intertwine h₁ h₂ t)
    simp only [elementary_sum,if_pos e] at hf
    by_cases ha : ix (σ j) = ix (σ i) + 1
    · simp only [if_pos ha] at hf
      have eq := h.rigid hf
      have := ix_lt (σ j)
      exact ⟨by rw [et,et];omega,(div_eq_one_iff_eq (hx.nonzero j)).mp eq⟩
    simp only [if_neg ha,h.zero] at hf
    obtain ⟨t,ht⟩ := h.nontrivial
    exact False.elim (ht (hf t).symm)
  apply Units.ext
  ext a b
  obtain ⟨i,rfl⟩ := rev.surjective a
  rw [arrow_val,rev_rev,hx.entry,hx.entry]
  obtain ⟨hinv,hβ⟩ := Runs.symmetric runs i
  have eq : rev b = σ i ↔ rev i = σ b := by
    have e₁ : rev b = σ i ↔ b = T i := by
      rw [← rev.injective.eq_iff,rev_rev]
      rfl
    rw [e₁]
    constructor
    · rintro rfl
      rw [← rev.injective.eq_iff,rev_rev]
      exact hinv.symm
    intro he
    have e₂ : T b = i := by change rev (σ b) = i;rw [← he,rev_rev]
    exact ((Runs.symmetric runs b).1.symm.trans (congrArg T e₂))
  by_cases he : rev b = σ i
  · have eb : b = T i := (rev_rev b).symm.trans (congrArg rev he)
    rw [if_pos he,if_pos (eq.mp he),eb,hβ]
  rw [if_neg he,if_neg (mt eq.mpr he)]

theorem Character.good (h : Character χ) (x : GL (Index.{u} n) F) :
    Segment.Good arrow (χ ∘ simpleSum) upper x := by
  obtain ⟨u,hu,v,hv,m,σ,β,rfl,hm⟩ := decompose x
  let ψ := χ ∘ (simpleSum : GL (Index.{u} n) F → F)
  have p : Segment arrow ψ upper := h.segment
  by_cases hc : ∀ a ∈ upper, ∀ b ∈ upper, m * b = a * m → χ (simpleSum a) = χ (simpleSum b)
  · refine ⟨arrow v * u⁻¹,upper.mul_mem (p.stable _ hv) (upper.inv_mem hu),
      v⁻¹ * arrow u,upper.mul_mem (upper.inv_mem hv) (p.stable _ hu),Or.inr ⟨?_,?_⟩⟩
    · rw [p.rev,p.rev,h.symmetry hm hc]
      simp only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left]
    change ψ _ * ψ _ = 1
    rw [p.mul _ (p.stable _ hv) _ (upper.inv_mem hu),p.mul _ (upper.inv_mem hv) _ (p.stable _ hu),
      p.same _ hv,p.same _ hu,mul_mul_mul_comm,← p.mul _ hv _ (upper.inv_mem hv),
      ← p.mul _ (upper.inv_mem hu) _ hu,inv_mul_cancel,mul_inv_cancel,p.one,one_mul]
  push_neg at hc
  obtain ⟨a,ha,b,hb,he,hne⟩ := hc
  refine ⟨u * a⁻¹ * u⁻¹,upper.mul_mem (upper.mul_mem hu (upper.inv_mem ha)) (upper.inv_mem hu),
      v⁻¹ * b * v,upper.mul_mem (upper.mul_mem (upper.inv_mem hv) hb) hv,Or.inl ⟨?_,?_⟩⟩
  · simp only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left,← mul_assoc m b,he]
  have conj (a b : GL (Index.{u} n) F) (ha : a ∈ upper) (hb : b ∈ upper) : ψ (a*b*a⁻¹) = ψ b := by
    rw [p.mul _ (upper.mul_mem ha hb) _ (upper.inv_mem ha),p.mul _ ha _ hb,mul_comm (ψ a),
      mul_assoc,← p.mul _ ha _ (upper.inv_mem ha),mul_inv_cancel,p.one,mul_one]
  change ψ _ * ψ _ ≠ 1
  have heq := conj _ _ (upper.inv_mem hv) hb
  rw [inv_inv] at heq
  rw [conj _ _ hu (upper.inv_mem ha),heq]
  intro he'
  apply hne
  change ψ a = ψ b
  rw [← mul_one (ψ a),← he',← mul_assoc,← p.mul _ ha _ (upper.inv_mem ha),
    mul_inv_cancel,p.one,one_mul]


end BUFM.Jacquet.Whittaker.GK
end


end


-- RedIKChain
section



/-! # Compact upper subgroups exhausting the full upper unipotent -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.GK
open Module LinearMap Filter Topology
open scoped Classical
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 410000
open Matrix BUFM.PositiveBG.FormTests
variable {F : Type u} [Field F] {n : ℕ}
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq

open BUFM.PositiveBG BUFM.Control
variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    {C : Type u} [Field C] {χ : F → C}

theorem Character.locally (h : Character χ) (ho : ∀ᶠ a in 𝓝 (0:F), χ a = 1) :
    IsLocallyConstant (χ ∘ (simpleSum : GL (Index.{u} n) F → F)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hc := ((simpleSum_continuous (n:=n) (R:=F)).sub (continuous_const (y:=simpleSum x))).tendsto x
  rw [sub_self] at hc
  filter_upwards [hc.eventually ho] with y hy
  change χ (simpleSum y - simpleSum x) = 1 at hy
  change χ (simpleSum y) = χ (simpleSum x)
  rw [← sub_add_cancel (simpleSum y) (simpleSum x),h.add,hy,one_mul]

theorem dilate_upper {O : Subring F} {s : GL (Index.{u} n) F}
    (D : DiagonalForm s) (m : ℕ) :
    dilate (UpperPoints.group O (Index.{u} n)) s m ≤ upper := by
  intro x h
  change s^m*x*(s^m)⁻¹ ∈ UpperPoints.group O (Index.{u} n) at h
  change UnitUpper _
  constructor
  · intro i j e
    have he := h.2.1 i j e
    rw [D.raised] at he
    exact (mul_eq_zero.mp he).resolve_left
      (pow_ne_zero _ (div_ne_zero (D.nonzero i) (D.nonzero j)))
  intro i
  have he := h.2.2 i
  rwa [D.raised,div_self (D.nonzero i),one_pow,one_mul] at he

theorem Character.realize [NonarchimedeanGroup (GL (Index.{u} n) F)]
    (h : Character χ) (ho : ∀ᶠ a in 𝓝 (0:F), χ a = 1)
    {O : Subring F} {π : F} (hp : π ∈ O) (hn : π ≠ 0)
    (hc : ∀ x : F, ∃ m : ℕ, π^m*x ∈ O)
    (hu : IsCompact (UpperPoints.group O (Index.{u} n) : Set (GL (Index.{u} n) F)))
    {K : Subgroup (GL (Index.{u} n) F)} (hk : IsCompact (K : Set (GL (Index.{u} n) F))) (hoK : IsOpen (K : Set (GL (Index.{u} n) F))) :
    ∃ U : ℕ → Subgroup (GL (Index.{u} n) F),
      (∀ m, U m ≤ upper) ∧ Criterion arrow (χ ∘ simpleSum) U := by
  let r := fun i : (Index.{u} n) ↦ n - ix i
  have hr : StrictAnti r := by
    intro i j lt
    have : ix i < ix j := lt
    have := ix_lt j
    unfold r
    omega
  let d := fun i : (Index.{u} n) ↦ π ^ r i
  have hd : ∀ i, d i ≠ 0 := fun _ ↦ pow_ne_zero _ hn
  let s : GL (Index.{u} n) F :=
    ⟨diagonal d,diagonal (fun i ↦ (d i)⁻¹),by rw [diagonal_mul_diagonal];simp [hd],
      by rw [diagonal_mul_diagonal];simp [hd]⟩
  let D : DiagonalForm s := ⟨d,hd,rfl⟩
  let N := UpperPoints.group O (Index.{u} n)
  have ex : Exhausts N upper s := UpperPoints.small.exhausts (r:=r)
    (fun _ hx ↦ ⟨UnitUpper.below hx,UnitUpper.diagonal hx⟩) D hp hn (fun _ ↦ rfl) hr hc
  have ct : ∀ x ∈ N, s*x*s⁻¹ ∈ N := by
    have t := UpperPoints.small.contracts (O:=O) D (fun i j e ↦ by
      change π ^ r i / π ^ r j ∈ O
      rw [TriangularLevel.ratio hn (hr e).le]
      exact O.pow_mem hp _)
    exact fun x hx ↦ t ⟨x,hx⟩
  let p := arrow_flip (n:=n) (F:=F)
  let U := fun m ↦ p.cut (dilate N s m)
  have he : ∀ m, U m ≤ upper := fun m _ hx ↦ dilate_upper (O:=O) D m hx.1
  have ht : Continuous (arrow : GL (Index.{u} n) F → _) := arrow_continuous
  refine ⟨U,he,?_,p.basis ht hk hoK,?_,cut_mono p ct,?_,?_,?_⟩
  · simpa only [arrow_one] using ht.tendsto 1
  · intro m
    have seg : Segment arrow (χ ∘ simpleSum) (upper : Subgroup (GL (Index.{u} n) F)) := h.segment
    exact ⟨p,fun _ hx ↦ p.cut_stable hx,
      fun _ hx _ hy ↦ seg.mul _ (he m hx) _ (he m hy),seg.one,
      fun _ hx ↦ seg.same _ (he m hx)⟩
  · exact fun m ↦ p.cut_compact ht (dilate_compact hu s m)
  · exact fun _ ↦ (h.locally ho).comp_continuous continuous_subtype_val
  intro x
  obtain ⟨a,ha,b,hb,hg⟩ := h.good x
  obtain ⟨m,hm⟩ := cut_exhaust p ex ha (upper_arrow ha)
  obtain ⟨k,hk⟩ := cut_exhaust p ex hb (upper_arrow hb)
  exact ⟨max m k,a,cut_mono p ct (le_max_left ..) hm,b,cut_mono p ct (le_max_right ..) hk,hg⟩


end BUFM.Jacquet.Whittaker.GK
end


end


-- RedIRKernel
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin
open Filter Topology Set
open scoped ComplexOrder ComplexConjugate Classical
universe u v w z


open Laplace
namespace Euler
variable {V : Type w} {J : Type u} {K : Type v} [Fintype J] [Fintype K]

def weight (p : V → ℝ) (i : V × ℕ) : ℝ := i.2 * p i.1
def power (a : V → J → ℂ) (i : V × ℕ) : ℂ := ∑ j, a i.1 j ^ i.2
def coeff (a : V → J → ℂ) (b : V → K → ℂ) (i : V × ℕ) : ℂ :=
  power a i * power b⁻¹ i / i.2
def point (p : V → ℝ) (z : ℂ) (v : V) : ℂ := Complex.exp (p v * z)

lemma weight_nonneg {p : V → ℝ} (hp : ∀ v, 0 < p v) : 0 ≤ weight p :=
  fun i => mul_nonneg (Nat.cast_nonneg _) (hp i.1).le

lemma term_coeff (p : V → ℝ) (z : ℂ) (a : V → J → ℂ) (b : V → K → ℂ) (v : V) (n : ℕ) :
    term (coeff a b) (weight p) z (v,n) =
      ∑ j, ∑ k, (a v j / b v k * point p z v) ^ n / (n:ℂ) := by
  simp only [term,coeff,power,weight,point,Complex.ofReal_mul,Complex.ofReal_natCast,
    mul_assoc (n:ℂ),Complex.exp_nat_mul,mul_pow,div_pow,Pi.inv_apply,inv_pow]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,Finset.sum_div,Finset.sum_mul,div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma scalar_product {J : Type u} {K : Type v} [Fintype J] [Fintype K] (Z : J → K → ℂ)
    (h : ∀ j k, ‖Z j k‖ < 1) :
    Complex.exp (∑' n : ℕ, ∑ j, ∑ k, (Z j k) ^ n / (n:ℂ)) *
      (∏ j, ∏ k, (1 - Z j k)) = 1 := by
  have he : HasSum (fun n : ℕ => ∑ j, ∑ k, Z j k ^ n / (n:ℂ))
      (∑ j, ∑ k, -Complex.log (1-Z j k)) :=
    hasSum_sum (f:=fun j (n:ℕ) => ∑ k, Z j k ^ n / (n:ℂ))
      (fun j _ => hasSum_sum (f:=fun k (n:ℕ) => Z j k ^ n / (n:ℂ))
        (fun k _ => Complex.hasSum_taylorSeries_neg_log (h j k)))
  rw [he.tsum_eq,Complex.exp_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  rw [Complex.exp_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro k _
  have hn : 1-Z j k ≠ 0 := sub_ne_zero.mpr (fun e => by
    have h' := h j k
    rw [← e,norm_one] at h'
    exact (lt_irrefl _) h')
  rw [Complex.exp_neg,Complex.exp_log hn,inv_mul_cancel₀ hn]

lemma small {p : V → ℝ} (hp : ∀ v, 0 < p v) (a : V → J → ℂ) (b : V → K → ℂ) (v : V) :
    ∀ᶠ x : ℝ in atBot, ∀ j k, ∀ z ∈ half x, ‖a v j / b v k * point p z v‖ < 1 := by
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro k
  have h : Tendsto (fun x : ℝ => ‖a v j / b v k‖ * Real.exp (p v * x)) atBot (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=‖a v j / b v k‖)).mul
      (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos (hp v)).mpr tendsto_id))
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with x hx z hz
  simp only [point,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (le_of_lt hz) (hp v).le)) (norm_nonneg _)) hx

end Euler


end BUFM.PositiveBG.Rankin
end

end


-- RedIRProduct
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin
open Filter Topology Set
open scoped ComplexOrder ComplexConjugate Classical
universe u v w z


open Laplace
namespace Euler
variable {V : Type w} {J : Type u} {K : Type v} [Fintype J] [Fintype K]
    {p : V → ℝ} {a : V → J → ℂ} {d : V → K → ℂ} {x b : ℝ}

def denominator (a : V → J → ℂ) (d : V → K → ℂ) (p : V → ℝ) (v : V) (z : ℂ) : ℂ :=
  ∏ j, ∏ k, (1 - a v j / d v k * point p z v)

lemma denominator_analytic (a : V → J → ℂ) (d : V → K → ℂ) (p : V → ℝ) (v : V) (z : ℂ) :
    AnalyticAt ℂ (denominator a d p v) z := by
  unfold denominator point
  apply Finset.analyticAt_prod
  intro j _
  apply Finset.analyticAt_prod
  intro k _
  exact analyticAt_const.sub (analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp)

def logAt (a : V → J → ℂ) (d : V → K → ℂ) (p : V → ℝ) (v : V) : ℂ → ℂ :=
  series (fun n => coeff a d (v,n)) (fun n => weight p (v,n))

lemma logAt_far (hp : ∀ v, 0 < p v) (a : V → J → ℂ) (d : V → K → ℂ) (v : V) :
    ∀ᶠ t : ℝ in atBot, ∀ z ∈ half t,
      Complex.exp (logAt a d p v z) * denominator a d p v z = 1 := by
  filter_upwards [small hp a d v] with t ht z hz
  have he : logAt a d p v z = ∑' n : ℕ,
      ∑ j, ∑ k, (a v j / d v k * point p z v) ^ n / (n:ℂ) :=
    tsum_congr (term_coeff p z a d v)
  rw [he]
  exact scalar_product _ (fun j k => ht j k z hz)

def Converges (a : V → J → ℂ) (d : V → K → ℂ) (p : V → ℝ) (b : ℝ) : Prop :=
  ∀ t : ℝ, t < b → Summable (term (coeff a d) (weight p) (t:ℂ))

lemma factor_eq (hp : ∀ v, 0 < p v) (hs : Converges a d p b) (hx : x < b) (v : V) :
    factor (a v) (d v) (point p x v) = Complex.exp (logAt a d p v x) := by
  have hal : Along (logAt a d p v) b :=
    along (fun n => weight_nonneg hp (v,n)) (fun t ht => (hs t ht).prod_factor v)
  have h : Along ((Complex.exp ∘ logAt a d p v) * denominator a d p v) b :=
    hal.exp.mul (fun z _ => denominator_analytic _ _ _ _ _)
  obtain ⟨t,ht,ht'⟩ := ((logAt_far hp a d v).and (eventually_le_atBot b)).exists
  obtain ⟨y,hy⟩ := exists_lt t
  have he : Complex.exp (logAt a d p v x) * denominator a d p v x = 1 :=
    h.eq (g:=fun _ => 1) (fun _ _ => analyticAt_const) (hy.trans_le ht')
      (Eventually.mono ((half_open t).mem_nhds (half_mem hy)) ht) hx
  simp only [factor,Finset.prod_inv_distrib]
  exact inv_eq_of_mul_eq_one_left he

lemma product (hp : ∀ v, 0 < p v) (hs : Converges a d p b) (hx : x < b) :
    HasProd (fun v => factor (a v) (d v) (point p x v))
      (Complex.exp (series (coeff a d) (weight p) x)) := by
  have h : HasSum (fun v => logAt a d p v x) (series (coeff a d) (weight p) x) :=
    (hs x hx).hasSum.prod_fiberwise (fun v => ((hs x hx).prod_factor v).hasSum)
  exact h.cexp.congr_fun (factor_eq hp hs hx)

end Euler


end BUFM.PositiveBG.Rankin
end

end


-- RedIRPole
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin
open Filter Topology Set
open scoped ComplexOrder ComplexConjugate Classical
universe u v w z


namespace Laplace
variable {I : Type u} {w : I → ℝ} {a d u v : I → ℂ} {f g : ℂ → ℂ} {x b : ℝ}

def divisor (z : ℂ) : ℂ := z - (-1 : ℂ)

lemma divisor_analytic (z : ℂ) : AnalyticAt ℂ divisor z := analyticAt_id.sub analyticAt_const

lemma divisor_ne {z : ℂ} (h : z.re < -1) : divisor z ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  rw [e] at h
  simp at h

lemma divide_along (hf : Along f 0) : Along (f / divisor) (-1) := by
  intro t ht
  exact (hf t (ht.trans (by norm_num))).div (divisor_analytic _) (divisor_ne ht)

lemma quotient (h : f (-1) = 0) {z : ℂ} (hz : z ≠ -1) :
    dslope f (-1) z = f z / divisor z := by
  rw [dslope_of_ne _ hz,slope_def_field,h,sub_zero];rfl

lemma remove (hf : Along f 0) (h : f (-1) = 0) : Along (dslope f (-1)) 0 := by
  intro t ht
  have ht' := hf t ht
  by_cases e : (t:ℂ) = -1
  · rw [e] at ht' ⊢
    obtain ⟨S,hs,ho,hS⟩ := mem_nhds_iff.mp ht'.eventually_analyticAt
    have hd : DifferentiableOn ℂ f S := fun _ hz =>
      (hs hz).differentiableAt.differentiableWithinAt
    have hu := ho.mem_nhds hS
    exact ((Complex.differentiableOn_dslope hu).mpr hd).analyticAt hu
  apply (ht'.div (divisor_analytic _) (sub_ne_zero.mpr e)).congr
  filter_upwards [eventually_ne_nhds e] with z hz
  exact (quotient h hz).symm

def Regular (a : I → ℂ) (w : I → ℝ) : Prop :=
  ∃ f : ℂ → ℂ, Along f 0 ∧ Initial f a w

def AtMost (a : I → ℂ) (w : I → ℝ) : Prop :=
  ∃ f : ℂ → ℂ, Along f 0 ∧ Initial (f / divisor) a w

def Obstruction (a : I → ℂ) (w : I → ℝ) : Prop :=
  ¬ ∀ x : ℝ, x < 0 → Summable (term a w (x:ℂ))

lemma atMost_summable (h : AtMost a w) (hw : 0 ≤ w) (ha : 0 ≤ a) (hx : x < -1) :
    Summable (term a w (x:ℂ)) := by
  obtain ⟨f,hf,h⟩ := h
  exact h.landau (divide_along hf) hw ha hx

lemma nonregular (hw : 0 ≤ w) (ha : 0 ≤ a) (h : Obstruction a w) : ¬ Regular a w := by
  rintro ⟨f,hf,he⟩
  exact h fun _ hx => he.landau hf hw ha hx

theorem residue (hw : 0 ≤ w) (ha : 0 ≤ a) (h : Obstruction a w)
    (hf : Along f 0) (he : Initial (f / divisor) a w) : f (-1) ≠ 0 := by
  intro h₀
  apply nonregular hw ha h
  refine ⟨_, remove hf h₀,he.congr ?_⟩
  filter_upwards [eventually_le_atBot (-1:ℝ)] with t ht z hz
  exact (quotient h₀ (sub_ne_zero.mp (divisor_ne ((show z.re < t from hz).trans_le ht)))).symm

theorem obstruct_pair (hw : 0 ≤ w) (ha : 0 ≤ (u + v + (a + d)))
    (ht : Obstruction (u + v + (a + d)) w)
    (hu : AtMost u w) (hv : AtMost v w)
    (hf : Along f 0) (he : Initial f a w) (hg : Along g 0) (hk : Initial g d w)
    (hz : f (-1) = 0) (hz' : g (-1) = 0) : False := by
  apply nonregular hw ha ht
  obtain ⟨h,hh,he'⟩ := hu
  obtain ⟨k,hk',hm⟩ := hv
  refine ⟨_, (hh.mul hk').mul ((remove hf hz).mul (remove hg hz')),
    ((he'.add hm).add (he.add hk)).congr ?_⟩
  filter_upwards [eventually_le_atBot (-1:ℝ)] with t ht z h
  have hn := sub_ne_zero.mp (divisor_ne ((show z.re < t from h).trans_le ht))
  simp only [Pi.mul_apply,Pi.div_apply,quotient hz hn,quotient hz' hn,div_eq_mul_inv,Pi.inv_apply]
  ring

end Laplace


end BUFM.PositiveBG.Rankin
end

end


-- RedIRDistinct
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin
open Filter Topology Set
open scoped ComplexOrder ComplexConjugate Classical
universe u v w z


namespace Laplace
variable {I : Type u} {w : I → ℝ} {a d u v : I → ℂ} {f g : ℂ → ℂ} {x b : ℝ}

lemma initial_conj (hw : 0 ≤ w) (hd : ∀ i, d i = conj (a i))
    (hf : Along f 0) (he : Initial f a w) (hg : Along g 0) (hk : Initial g d w)
    (hs : ∀ x : ℝ, x < -1 → Summable (term a w (x:ℂ)))
    (ht : ∀ x : ℝ, x < -1 → Summable (term d w (x:ℂ))) :
    g (-1) = conj (f (-1)) := by
  have h1 : Along f (-1) := fun t hr => hf t (hr.trans (by norm_num))
  have h2 : Along g (-1) := fun t hr => hg t (hr.trans (by norm_num))
  have hc : (fun t : ℝ => g t) =ᶠ[𝓝[<] (-1)] fun t => conj (f (t:ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht'
    rw [he.eq_series h1 hw hs ht',hk.eq_series h2 hw ht ht',← Complex.exp_conj,
      series,series,Complex.conj_tsum]
    congr 1
    exact tsum_congr fun i => by simp [term,hd,← Complex.exp_conj]
  have hf' := ((hf (-1) (by norm_num)).continuousAt.comp Complex.continuous_ofReal.continuousAt).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (-1)))
  have hg' := ((hg (-1) (by norm_num)).continuousAt.comp Complex.continuous_ofReal.continuousAt).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (-1)))
  simpa using tendsto_nhds_unique (hg'.congr' hc) (Complex.continuous_conj.continuousAt.tendsto.comp hf')

theorem distinct (hw : 0 ≤ w) (ha : 0 ≤ (u + v + (a + d))) (hd : ∀ i, d i = conj (a i))
    (ht : Obstruction (u + v + (a + d)) w) (hu : AtMost u w) (hv : AtMost v w)
    (hf : Along f 0) (he : Initial f a w) (hg : Along g 0) (hk : Initial g d w)
    (hs : ∀ x : ℝ, x < -1 → Summable (term a w (x:ℂ)))
    (hs' : ∀ x : ℝ, x < -1 → Summable (term d w (x:ℂ))) :
    f (-1) ≠ 0 := by
  intro h
  have h' := initial_conj hw hd hf he hg hk hs hs'
  rw [h,map_zero] at h'
  exact obstruct_pair hw ha ht hu hv hf he hg hk h h'

end Laplace


end BUFM.PositiveBG.Rankin
end

end


-- RedIRPowers
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin
open Filter Topology Set
open scoped ComplexOrder ComplexConjugate Classical
universe u v w z


namespace Euler
variable {J : Type u} [Fintype J]

lemma detected (a : J → ℂ) (ha : a ≠ 0) : ∃ m : ℕ, 0 < m ∧ 0 < ‖∑ j, a j ^ m‖ := by
  by_contra! h
  have hp : ∀ m : ℕ, 0 < m → ∑ j, a j ^ m = 0 :=
    fun m hm => norm_le_zero_iff.mp (h m hm)
  have he := test_functions (I:=Unit) (J:=fun _ => J) (fun _ => a) (fun _ => 1)
    (fun m hm => by simp [hp m hm]) (fun z => (‖z‖:ℂ)) (by simp)
  have hc : (∑ j, ‖a j‖) = 0 := by
    simpa only [Fintype.sum_unique,one_mul,← Complex.ofReal_sum,Complex.ofReal_eq_zero] using he
  exact ha (funext fun j => norm_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)).mp hc j (Finset.mem_univ _)))

/-- Compactness makes a power-sum test uniform on every root list of a
fixed degree after normalizing by the maximum absolute value. -/
lemma detect_uniform (J : Type u) [Fintype J] :
    ∃ N : ℕ, 0 < N ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ a : J → ℂ, 1 ≤ ‖a‖ →
      ∃ m : ℕ, 0 < m ∧ m ≤ N ∧ ε ≤ ‖∑ j, a j ^ m‖ := by
  let U (n : ℕ) : Set (J → ℂ) :=
    {a | ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ 1 / ((n:ℝ)+1) < ‖∑ j, a j ^ m‖}
  have ho (n : ℕ) : IsOpen (U n) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro a ⟨m,hm,hn,h⟩
    have hc : Continuous (fun a : J → ℂ => ‖∑ j, a j ^ m‖) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with b hb
    exact ⟨m,hm,hn,hb⟩
  have hle : Monotone U := by
    intro n m h a ha
    obtain ⟨k,hk,h₁,h₂⟩ := ha
    exact ⟨k,hk,h₁.trans h,(one_div_le_one_div_of_le (by positivity)
      (add_le_add_right (by exact_mod_cast h : (n:ℝ) ≤ m) 1)).trans_lt h₂⟩
  have hs : Metric.sphere (0:J → ℂ) 1 ⊆ ⋃ n, U n := by
    intro a ha
    have hn : ‖a‖ = 1 := by simpa [Metric.mem_sphere] using ha
    have hne : a ≠ 0 := fun e => by simp [e] at hn
    obtain ⟨m,hm,h⟩ := detected a hne
    obtain ⟨n,he⟩ := exists_nat_one_div_lt h
    exact mem_iUnion.mpr ⟨max m n,m,hm,le_max_left _ _,
      (one_div_le_one_div_of_le (by positivity)
        (add_le_add_right (by exact_mod_cast le_max_right m n : (n:ℝ) ≤ ↑(max m n)) 1)).trans_lt he⟩
  obtain ⟨n,hn⟩ := (isCompact_sphere _ _).elim_directed_cover U ho hs hle.directed_le
  refine ⟨n+1,Nat.succ_pos _,1/((n:ℝ)+1),by positivity,fun a ha => ?_⟩
  let b := (‖a‖:ℂ)⁻¹ • a
  have hb : b ∈ Metric.sphere (0:J → ℂ) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact (norm_smul _ _).trans (by rw [norm_inv,Complex.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans_le ha))])
  obtain ⟨m,hm,hle,h⟩ := hn hb
  refine ⟨m,hm,Nat.le_succ_of_le hle,h.le.trans ?_⟩
  simp only [b,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,norm_mul,norm_pow,norm_inv,
    Complex.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ ha))

end Euler


end BUFM.PositiveBG.Rankin
end

end


-- RedIRHermitian
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin
open Filter Topology Set
open scoped ComplexOrder ComplexConjugate Classical
universe u v w z


open Laplace
namespace Euler
variable {V : Type w} {J : Type u} {K : Type v} [Fintype J] [Fintype K]
    {p : V → ℝ} {a : V → J → ℂ} {d : V → K → ℂ} {x b : ℝ}

/-- Local unitarity expressed in terms of reciprocal and complex conjugate
power sums. At least one absolute value is at least one. -/
structure Unitary (a : V → J → ℂ) : Prop where
  dual : ∀ i, power a⁻¹ i = conj (power a i)
  large : ∀ v, 1 ≤ ‖a v‖

def join (a : V → J → ℂ) (d : V → K → ℂ) (v : V) : J ⊕ K → ℂ :=
  Sum.elim (a v) (d v)

lemma power_join (a : V → J → ℂ) (d : V → K → ℂ) (i : V × ℕ) :
    power (join a d) i = power a i + power d i := by
  simp [power,join,Fintype.sum_sum_type]

lemma inverse_join (a : V → J → ℂ) (d : V → K → ℂ) :
    (join a d)⁻¹ = join a⁻¹ d⁻¹ := by
  funext v i
  cases i <;> rfl

lemma Unitary.join (ha : Unitary a) (hd : Unitary d) : Unitary (Euler.join a d) := by
  constructor
  · intro i
    rw [inverse_join,power_join,power_join,ha.dual,hd.dual,map_add]
  intro v
  by_contra! hn
  have h := (pi_norm_lt_iff zero_lt_one).mp hn
  exact not_lt.mpr (ha.large v) ((pi_norm_lt_iff zero_lt_one).mpr (fun j => h (.inl j)))

lemma coeff_join (a : V → J → ℂ) (d : V → K → ℂ) :
    coeff (join a d) (join a d) = coeff a a + coeff d d + (coeff a d + coeff d a) := by
  funext i
  simp only [coeff,inverse_join,power_join,Pi.add_apply]
  ring

lemma Unitary.mixed (hd : Unitary d) (a : V → J → ℂ) (i : V × ℕ) :
    coeff a d i = power a i * conj (power d i) / (i.2:ℂ) := by
  rw [coeff,hd.dual]

lemma Unitary.self (ha : Unitary a) (i : V × ℕ) :
    coeff a a i = ((‖power a i‖ ^ 2 / i.2 : ℝ):ℂ) := by
  rw [ha.mixed,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp

lemma Unitary.positive (ha : Unitary a) : 0 ≤ coeff a a := by
  intro i
  change 0 ≤ _
  rw [ha.self,Complex.zero_le_real]
  positivity

lemma Unitary.swap (ha : Unitary a) (hd : Unitary d) (i : V × ℕ) :
    coeff d a i = conj (coeff a d i) := by
  rw [ha.mixed,hd.mixed,map_div₀,map_mul,map_natCast,starRingEnd_self_apply,mul_comm]

lemma Unitary.bound (ha : Unitary a) (hd : Unitary d) (i : V × ℕ) :
    ‖coeff a d i‖ ≤ ‖coeff a a i‖ + ‖coeff d d i‖ := by
  rw [hd.mixed,ha.self,hd.self,norm_div,norm_mul,Complex.norm_conj,Complex.norm_natCast,
    Complex.norm_of_nonneg (by positivity),Complex.norm_of_nonneg (by positivity),← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith [sq_nonneg (‖power a i‖ - ‖power d i‖),sq_nonneg ‖power a i‖,sq_nonneg ‖power d i‖]

lemma Unitary.summable (ha : Unitary a) (hd : Unitary d)
    (h : Summable (term (coeff a a) (weight p) x)) (k : Summable (term (coeff d d) (weight p) x)) :
    Summable (term (coeff a d) (weight p) x) := by
  refine Summable.of_norm_bounded _ (h.norm.add k.norm) (fun i => ?_)
  simp only [Pi.add_apply,term,norm_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (ha.bound hd i) (norm_nonneg _)

end Euler


end BUFM.PositiveBG.Rankin
end

end


-- RedIRDiverge
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin
open Filter Topology Set
open scoped ComplexOrder ComplexConjugate Classical
universe u v w z


open Laplace
namespace Euler
variable {V : Type w} {J : Type u} {K : Type v} [Fintype J] [Fintype K]
    {p : V → ℝ} {a : V → J → ℂ} {d : V → K → ℂ} {x b : ℝ}

/-- A positive exponent at which the sum over primes diverges. -/
def Abundance (p : V → ℝ) : Prop :=
  ∃ y : ℝ, y < 0 ∧ ¬ Summable (fun v => Real.exp (p v * y))

lemma Unitary.diverges (ha : Unitary a) (hp : ∀ v, 0 < p v) (h : Abundance p) :
    Obstruction (coeff a a) (weight p) := by
  intro hs
  obtain ⟨y,hy,hn⟩ := h
  obtain ⟨N,hN,ε,hε,h⟩ := detect_uniform J
  choose m hm hm' he using fun v => h (a v) (ha.large v)
  let x := y / (N:ℝ)
  let c := ε ^ 2 / (N:ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hx : x < 0 := div_neg_of_neg_of_pos hy (by positivity)
  have hle (v : V) : c * Real.exp (p v * y) ≤ ‖term (coeff a a) (weight p) x (v,m v)‖ := by
    rw [term_norm,ha.self,Complex.norm_of_nonneg (by positivity),Complex.ofReal_re]
    apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
    · change ε ^ 2 / (N:ℝ) ≤ ‖∑ j, a v j ^ m v‖ ^ 2 / (m v:ℝ)
      have hmv : 0 < (m v:ℝ) := by exact_mod_cast hm v
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hε.le (he v) _) hmv
        (by exact_mod_cast hm' v)
    apply Real.exp_le_exp.mpr
    have hn : (N:ℝ) * x = y := mul_div_cancel₀ _ (by positivity)
    change p v * y ≤ (m v:ℝ) * p v * x
    nth_rw 1 [← hn]
    rw [mul_right_comm (m v:ℝ),mul_comm _ (p v)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_right
      (by exact_mod_cast hm' v : (m v:ℝ) ≤ ↑N) hx.le) (hp v).le
  have ht : Summable (fun v => ‖term (coeff a a) (weight p) x (v,m v)‖) :=
    (hs x hx).norm.comp_injective (i:=fun v => (v,m v)) (fun _ _ e => congrArg Prod.fst e)
  have hu := Summable.of_nonneg_of_le (fun v => mul_nonneg hc.le (Real.exp_pos _).le) hle ht
  apply hn
  simpa only [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] using hu.mul_left c⁻¹

lemma Unitary.diverges_pair (ha : Unitary a) (hd : Unitary d) (hp : ∀ v, 0 < p v)
    (h : Abundance p) :
    Obstruction (coeff a a + coeff d d + (coeff a d + coeff d a)) (weight p) := by
  rw [← coeff_join]
  exact (ha.join hd).diverges hp h

end Euler


end BUFM.PositiveBG.Rankin
end

end


-- RedIRLimit
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin
open Filter Topology Set
open scoped ComplexOrder ComplexConjugate Classical
universe u v w z


open Laplace
namespace Euler
variable {V : Type w} {J : Type u} {K : Type v} [Fintype J] [Fintype K]
    {p : V → ℝ} {a : V → J → ℂ} {d : V → K → ℂ}

def family (a : V → J → ℂ) (d : V → K → ℂ) (p : V → ℝ) (s : ℝ) (v : V) : ℂ :=
  factor (a v) (d v) (point p (↑(-s)) v)

lemma Unitary.converges (ha : Unitary a) (hd : Unitary d) (hp : ∀ v, 0 < p v)
    (h : AtMost (coeff a a) (weight p)) (k : AtMost (coeff d d) (weight p)) :
    Converges a d p (-1) :=
  fun _ hx => ha.summable hd (atMost_summable h (weight_nonneg hp) ha.positive hx)
    (atMost_summable k (weight_nonneg hp) hd.positive hx)

lemma neg_tendsto :
    Tendsto (fun s : ℝ => (↑(-s):ℂ)) (𝓝[>] (1:ℝ)) (𝓝 (-1)) := by
  have hc : Continuous (fun s : ℝ => (↑(-s):ℂ)) := by fun_prop
  simpa only [Complex.ofReal_neg,Complex.ofReal_one] using
    hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(1:ℝ)) (s:=Ioi 1))

theorem Unitary.diagonal (ha : Unitary a) (hp : ∀ v, 0 < p v) (hV : Abundance p)
    (h : AtMost (coeff a a) (weight p)) : ProductLimit (family a a p) pole := by
  have hs := ha.converges ha hp h h
  obtain ⟨f,hf,hi⟩ := h
  have hn := residue (weight_nonneg hp) ha.positive (ha.diverges hp hV) hf hi
  refine ⟨fun s => (f / divisor) (↑(-s)), -f (-1),neg_ne_zero.mpr hn,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs'
    have hx : -s < -1 := neg_lt_neg hs'
    rw [hi.eq_series (divide_along hf) (weight_nonneg hp) hs hx]
    exact product hp hs hx
  have hc : ContinuousAt f (-1) := by simpa using (hf (-1) (by norm_num)).continuousAt
  apply ((hc.tendsto.comp neg_tendsto).neg).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have he : divisor (↑(-s)) = -pole s := by
    rw [divisor,pole,Complex.ofReal_neg]
    ring
  change -(f (↑(-s))) = pole s * (f (↑(-s)) / divisor (↑(-s)))
  rw [show pole s = -divisor (↑(-s)) from by rw [he,neg_neg],neg_mul,
    mul_div_cancel₀ _ (divisor_ne (neg_lt_neg (show 1 < s from hs')))]

theorem Unitary.paired (ha : Unitary a) (hd : Unitary d)
    (hp : ∀ v, 0 < p v) (hV : Abundance p)
    (h : AtMost (coeff a a) (weight p)) (k : AtMost (coeff d d) (weight p))
    (H : Regular (coeff a d) (weight p)) (K : Regular (coeff d a) (weight p)) :
    ProductLimit (family a d p) 1 := by
  have hs := ha.converges hd hp h k
  have ht := hd.converges ha hp k h
  obtain ⟨f,hf,hi⟩ := H
  obtain ⟨g,hg,hj⟩ := K
  have h₀ := (ha.join hd).positive
  rw [coeff_join] at h₀
  have hn := distinct (weight_nonneg hp) h₀ (ha.swap hd) (ha.diverges_pair hd hp hV)
    h k hf hi hg hj hs ht
  refine ⟨fun s => f (↑(-s)),f (-1),hn,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs'
    have hx : -s < -1 := neg_lt_neg hs'
    have hc : Along f (-1) := fun x h => hf _ (h.trans (by norm_num))
    rw [hi.eq_series hc (weight_nonneg hp) hs hx]
    exact product hp hs hx
  have hc : ContinuousAt f (-1) := by simpa using (hf (-1) (by norm_num)).continuousAt
  simp only [Pi.one_apply,one_mul]
  exact hc.tendsto.comp neg_tendsto

theorem Unitary.shifted (ha : Unitary a) (hd : Unitary d)
    (hp : ∀ v, 0 < p v) (h : AtMost (coeff a a) (weight p))
    (k : AtMost (coeff d d) (weight p)) {r : ℝ} (hr : 0 < r) :
    ProductLimit (fun s => family a d p (s+r)) 1 := by
  have hs := ha.converges hd hp h k
  let f := Complex.exp ∘ series (coeff a d) (weight p)
  refine ⟨fun s => f (↑(-(s+r))), f (↑(-(1+r))),Complex.exp_ne_zero _,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs'
    exact product hp hs (show -(s+r) < -1 by have : 1 < s := hs';linarith)
  simp only [Pi.one_apply,one_mul]
  have h₁ : -(1+r) < -1 := by linarith
  have hf : ContinuousAt f (↑(-(1+r))) :=
    ((along (weight_nonneg hp) hs).exp _ h₁).continuousAt
  exact hf.tendsto.comp ((show Continuous (fun s : ℝ => (↑(-(s+r)):ℂ)) by fun_prop).continuousAt.continuousWithinAt)

end Euler


end BUFM.PositiveBG.Rankin
end

end


-- RedIRShift
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin
open Filter Topology Set
open scoped ComplexOrder ComplexConjugate Classical
universe u v w z


open Laplace
namespace Euler
variable {V : Type w} {J : Type u} {K : Type v} [Fintype J] [Fintype K]
    {p : V → ℝ} {a : V → J → ℂ} {d : V → K → ℂ}

/-- Twist by a negative real growth exponent. -/
def centered (a : V → J → ℂ) (p : V → ℝ) (t : ℝ) (v : V) (j : J) : ℂ :=
  a v j * point p (↑(-t)) v

lemma shift (a : V → J → ℂ) (d : V → K → ℂ) (p : V → ℝ) (r t s : ℝ) :
    family a d p s = family (centered a p r) (centered d p t) p (s + (t-r)) := by
  funext v
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro k _
  have he : point p (↑(-r)) v / point p (↑(-t)) v * point p (↑(-(s+(t-r)))) v =
      point p (↑(-s)) v := by
    simp only [point,← Complex.exp_sub,← Complex.exp_add,Complex.ofReal_neg,Complex.ofReal_add,
      Complex.ofReal_sub]
    congr 1
    ring
  simp only [centered,mul_div_mul_comm (a v j),mul_assoc (a v j / d v k),he]

lemma same (a : V → J → ℂ) (d : V → K → ℂ) (p : V → ℝ) (r : ℝ) :
    family a d p = family (centered a p r) (centered d p r) p := by
  funext s
  simpa only [sub_self,add_zero] using shift a d p r r s

end Euler


end BUFM.PositiveBG.Rankin
end

end


-- RedIRCenter
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin
open Filter Topology Set
open scoped ComplexOrder ComplexConjugate Classical
universe u v w z


open Laplace
namespace Euler
variable {V : Type w} {J : Type u} {K : Type v} [Fintype J] [Fintype K]

lemma coeff_center (a : V → J → ℂ) (d : V → K → ℂ) (p : V → ℝ) (r : ℝ) :
    coeff (centered a p r) (centered d p r) = coeff a d := by
  funext i
  simp only [coeff,power,centered,Pi.inv_apply,mul_inv,mul_pow,← Finset.sum_mul]
  have hn : point p (↑(-r)) i.1 ≠ 0 := Complex.exp_ne_zero _
  rw [mul_mul_mul_comm,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hn),mul_one]

lemma same_diagonal (a : V → J → ℂ) (p : V → ℝ) (r : ℝ) (hp : ∀ v, 0 < p v)
    (hV : Abundance p) (ha : Unitary (centered a p r)) (h : AtMost (coeff a a) (weight p)) :
    ProductLimit (family a a p) pole := by
  rw [same a a p r]
  exact ha.diagonal hp hV (by rwa [coeff_center])

lemma same_pair (a : V → J → ℂ) (d : V → K → ℂ) (p : V → ℝ) (r : ℝ)
    (hp : ∀ v, 0 < p v) (hV : Abundance p) (ha : Unitary (centered a p r))
    (hd : Unitary (centered d p r)) (h : AtMost (coeff a a) (weight p))
    (k : AtMost (coeff d d) (weight p)) (H : Regular (coeff a d) (weight p))
    (L : Regular (coeff d a) (weight p)) : ProductLimit (family a d p) 1 := by
  rw [same a d p r]
  exact ha.paired hd hp hV (by rwa [coeff_center]) (by rwa [coeff_center])
    (by rwa [coeff_center]) (by rwa [coeff_center])

lemma different_pair (a : V → J → ℂ) (d : V → K → ℂ) (p : V → ℝ) (r t : ℝ)
    (hrt : r < t) (hp : ∀ v, 0 < p v) (ha : Unitary (centered a p r))
    (hd : Unitary (centered d p t)) (h : AtMost (coeff a a) (weight p))
    (k : AtMost (coeff d d) (weight p)) : ProductLimit (family a d p) 1 := by
  rw [funext (shift a d p r t)]
  exact ha.shifted hd hp (by rwa [coeff_center]) (by rwa [coeff_center]) (sub_pos.mpr hrt)

end Euler


end BUFM.PositiveBG.Rankin
end

end


-- RedIRMirror
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin
open Filter Topology Set
open scoped ComplexOrder ComplexConjugate Classical
universe u v w z


open Laplace
namespace Euler
variable {V : Type w} {J : Type u} [Fintype J]
    {p : V → ℝ} {a d : V → J → ℂ} {x b : ℝ}

def Reflects (a d : V → J → ℂ) : Prop :=
  (∀ v j, a v j ≠ 0) ∧ ∀ v j, d v j = conj (a v j)⁻¹

namespace Reflects

lemma symm (h : Reflects a d) : Reflects d a := by
  constructor
  · intro v j
    rw [h.2,map_inv₀]
    exact inv_ne_zero ((map_ne_zero _).mpr (h.1 v j))
  intro v j
  rw [h.2,← map_inv₀,inv_inv,starRingEnd_self_apply]

lemma dual (h : Reflects a d) (i : V × ℕ) : power d⁻¹ i = conj (power a i) := by
  simp [power,h.2,map_sum,map_pow]

lemma cross (h : Reflects a d) (i : V × ℕ) :
    coeff a d i = ((‖power a i‖ ^ 2 / i.2 : ℝ):ℂ) := by
  rw [coeff,h.dual,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp

lemma positive (h : Reflects a d) : 0 ≤ coeff a d := by
  intro i
  change 0 ≤ _
  rw [h.cross,Complex.zero_le_real]
  positivity

lemma unitary [Nonempty J] (h : Reflects a d) : Unitary (join a d) where
  dual i := by
    rw [inverse_join,power_join,power_join,h.dual,h.symm.dual,map_add,add_comm]
  large v := by
    by_contra! hn
    obtain ⟨j⟩ := ‹Nonempty J›
    have h' := (pi_norm_lt_iff zero_lt_one).mp hn
    have h₁ : ‖a v j‖ < 1 := h' (.inl j)
    have h₂ : ‖d v j‖ < 1 := h' (.inr j)
    rw [h.2,map_inv₀,norm_inv,Complex.norm_conj] at h₂
    exact not_le.mpr ((one_lt_inv₀ (norm_pos_iff.mpr (h.1 v j))).mpr h₁) h₂.le

lemma bound (h : Reflects a d) (i : V × ℕ) :
    ‖coeff (join a d) (join a d) i‖ ≤ 2 * (‖coeff a d i‖ + ‖coeff d a i‖) := by
  have hj : coeff (join a d) (join a d) i =
      ((‖power (join a d) i‖ ^ 2 / i.2 : ℝ):ℂ) := by
    rw [coeff,inverse_join,power_join,power_join,h.dual,h.symm.dual,
      add_comm (conj _),← map_add,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp
  rw [hj,h.cross,h.symm.cross,Complex.norm_of_nonneg (by positivity),
    Complex.norm_of_nonneg (by positivity),Complex.norm_of_nonneg (by positivity),
    power_join,← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖power a i‖ - ‖power d i‖)]

theorem obstruction [Nonempty J] (h : Reflects a d) (hp : ∀ v, 0 < p v) (hv : Abundance p)
    (h₁ : Regular (coeff a d) (weight p)) (h₂ : Regular (coeff d a) (weight p)) : False := by
  apply h.unitary.diverges hp hv
  intro y hy
  obtain ⟨_,hf,he⟩ := h₁
  obtain ⟨_,hg,hk⟩ := h₂
  have h₃ := he.landau hf (weight_nonneg hp) h.positive hy
  have h₄ := hk.landau hg (weight_nonneg hp) h.symm.positive hy
  refine Summable.of_norm_bounded _ ((h₃.norm.add h₄.norm).mul_left 2) (fun i => ?_)
  simp only [Pi.add_apply,term,norm_mul,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.bound i) (norm_nonneg _)

lemma of_equal [Nonempty J] (h : Reflects a d)
    (e : ∀ v, ∃ σ : Equiv.Perm J, ∀ j, d v j = a v (σ j)) : Unitary a := by
  constructor
  · intro i
    obtain ⟨σ,hσ⟩ := e i.1
    rw [← h.dual]
    simp only [power,Pi.inv_apply,hσ]
    exact (Equiv.sum_comp σ fun j => (a i.1 j)⁻¹ ^ i.2).symm
  intro v
  by_contra! hn
  obtain ⟨σ,hσ⟩ := e v
  have h₁ := (pi_norm_lt_iff zero_lt_one).mp hn
  apply not_lt.mpr (h.unitary.large v)
  apply (pi_norm_lt_iff zero_lt_one).mpr
  rintro (j|j)
  · exact h₁ j
  change ‖d v j‖ < 1
  rw [hσ]
  exact h₁ _

end Reflects
end Euler

end BUFM.PositiveBG.Rankin
end

end


-- RedIODECompare
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.Asymptotic

open Filter Topology Set Module
open scoped Classical
universe u v w z
variable {P : Type u} {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {X : Type w} [AddCommGroup X] [Module ℂ X]


theorem compare {f f' : ℝ → Y} {B β : ℝ} (hβ : β ≠ 0)
    (h : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, 0 ≤ t → ‖f' t‖ ≤ B * Real.exp (β * t))
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    ‖f t - f a‖ ≤ B / β * (Real.exp (β * t) - Real.exp (β * a)) := by
  let v : ℝ → Y := fun x => f x - f a
  have hd : ∀ x, HasDerivAt v (f' x) x := fun x => (h x).sub_const _
  let U := fun x => B / β * (Real.exp (β * x) - Real.exp (β * a))
  have hU : ∀ x, HasDerivAt U (B * Real.exp (β * x)) x := by
    intro x
    have he := (((hasDerivAt_id' x).const_mul β).exp.sub_const (Real.exp (β * a))).const_mul (B / β)
    convert he using 1
    field_simp; ring
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (show ContinuousOn v (Icc a t) from (continuous_iff_continuousAt.mpr
      fun x => (hd x).continuousAt).continuousOn)
    (fun x _ => (hd x).hasDerivWithinAt)
    (show ‖v a‖ ≤ U a by simp [v,U]) hU
    (fun x hx => hb x (ha.trans hx.1)) (show t ∈ Icc a t from ⟨hat, le_rfl⟩)

theorem exp_vanish {β : ℝ} (hβ : β < 0) :
    Tendsto (fun x : ℝ => Real.exp (β * x)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_const_mul_atBot_of_neg hβ |>.2 tendsto_id)

theorem compare_lim [CompleteSpace Y] {f f' : ℝ → Y} {B β : ℝ}
    (hB : 0 ≤ B) (hβ : β < 0)
    (h : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, 0 ≤ t → ‖f' t‖ ≤ B * Real.exp (β * t)) :
    ∃ L, Tendsto f atTop (𝓝 L) ∧ ∀ a, 0 ≤ a →
      ‖L - f a‖ ≤ B / (-β) * Real.exp (β * a) := by
  have h1 : ∀ a, 0 ≤ a → ∀ t, a ≤ t →
      ‖f t - f a‖ ≤ B / (-β) * Real.exp (β * a) := by
    intro a ha t ht
    refine (compare hβ.ne h hb ha ht).trans ?_
    have hl := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos hB hβ.le)
      (Real.exp_pos (β * t)).le
    rw [div_neg, mul_sub]
    linarith
  have C : Cauchy (map f atTop) := by
    apply Metric.cauchy_iff.mpr
    refine ⟨inferInstance, ?_⟩
    intro ε hε
    have H : Tendsto (fun x => B / (-β) * Real.exp (β * x)) atTop (𝓝 0) := by
      simpa using (exp_vanish hβ).const_mul (B / (-β))
    obtain ⟨a, ha, hE⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (H.eventually (gt_mem_nhds (half_pos hε)))).exists
    refine ⟨f '' Ici a, image_mem_map (Ici_mem_atTop _), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h2 := (h1 a ha x hx).trans_lt hE
    have h3 := (h1 a ha y hy).trans_lt hE
    rw [dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub (f x) (f a) (f y)).trans_lt (by
      rw [norm_sub_rev (f a) (f y)]
      linarith)
  obtain ⟨L,hL⟩ := cauchy_map_iff_exists_tendsto.mp C
  exact ⟨L,hL,fun a ha => le_of_tendsto (hL.sub_const (f a)).norm
    (eventually_atTop.2 ⟨a, h1 _ ha⟩)⟩


end BUFM.Jacquet.Whittaker.Asymptotic
end

end


-- RedIODERate
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.Asymptotic

open Filter Topology Set Module
open scoped Classical
universe u v w z
variable {P : Type u} {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {X : Type w} [AddCommGroup X] [Module ℂ X]


structure Scale (P : Type u) where
  size : ℕ → P → ℝ
  nonneg : ∀ k p, 0 ≤ size k p
  mono : ∀ {j k}, j ≤ k → ∀ p, size j p ≤ size k p

def Rate (s : Scale P) (f : P → ℝ → Y) (r : ℝ) : Prop :=
  ∃ k C, 0 ≤ C ∧ ∀ p t, 0 ≤ t → ‖f p t‖ ≤ C * s.size k p * Real.exp (r * t)

def Below (s : Scale P) (f : P → ℝ → Y) (r : ℝ) : Prop :=
  ∃ r' < r, Rate s f r'

def FiniteOrder (s : Scale P) (L : P → Y) : Prop :=
  ∃ k C, 0 ≤ C ∧ ∀ p, ‖L p‖ ≤ C * s.size k p

def twist (c : ℂ) (f : P → ℝ → Y) (p : P) (t : ℝ) : Y := Complex.exp (-c * t) • f p t

def Mode (s : Scale P) (f : P → ℝ → Y) (c : ℂ) (L : P → Y) : Prop :=
  FiniteOrder s L ∧ ∀ p, Tendsto (twist c f p) atTop (𝓝 (L p))

variable {s : Scale P} {f g : P → ℝ → Y} {r r' : ℝ}

theorem Rate.mono (h : Rate s f r) (hr : r ≤ r') : Rate s f r' := by
  obtain ⟨k,C,hC,h⟩ := h
  exact ⟨k,C,hC,fun p t ht => (h p t ht).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr ht)) (mul_nonneg hC (s.nonneg k p)))⟩

theorem Rate.below (h : Rate s f r) (hr : r < r') : Below s f r' := ⟨_,hr,h⟩
theorem Below.rate (h : Below s f r) : Rate s f r := by
  obtain ⟨_,h',h⟩ := h
  exact h.mono h'.le

theorem Rate.zero (s : Scale P) (r : ℝ) : Rate s (0 : P → ℝ → Y) r :=
  ⟨0,0,le_rfl,fun _ _ _ => by simp⟩

theorem Rate.smul (h : Rate s f r) (a : ℂ) : Rate s (a • f) r := by
  obtain ⟨k,C,hC,h⟩ := h
  refine ⟨k,‖a‖ * C,mul_nonneg (norm_nonneg _) hC,fun p t ht => ?_⟩
  change ‖a • f p t‖ ≤ _
  rw [norm_smul, mul_assoc ‖a‖, mul_assoc ‖a‖]
  exact mul_le_mul_of_nonneg_left (h p t ht) (norm_nonneg _)

theorem Rate.add (hf : Rate s f r) (hg : Rate s g r) : Rate s (f + g) r := by
  obtain ⟨j,C,hC,hf⟩ := hf
  obtain ⟨k,D,hD,hg⟩ := hg
  refine ⟨max j k,C+D,add_nonneg hC hD,fun p t ht => (norm_add_le (f p t) (g p t)).trans ?_⟩
  rw [add_mul, add_mul]
  exact add_le_add
    ((hf p t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (s.mono (le_max_left _ _) p) hC) (Real.exp_pos _).le))
    ((hg p t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (s.mono (le_max_right _ _) p) hD) (Real.exp_pos _).le))

theorem Rate.neg (h : Rate s f r) : Rate s (-f) r := by
  simpa using h.smul (-1)

theorem Rate.sum {I : Type*} (F : I → P → ℝ → Y) (S : Finset I)
    (h : ∀ i ∈ S, Rate s (F i) r) : Rate s (∑ i ∈ S, F i) r := by
  induction S using Finset.induction with
  | empty => simp [Rate.zero]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Below.add (hf : Below s f r) (hg : Below s g r) : Below s (f + g) r := by
  obtain ⟨r₁,h₁,hf⟩ := hf
  obtain ⟨r₂,h₂,hg⟩ := hg
  exact ⟨max r₁ r₂, max_lt h₁ h₂,(hf.mono (le_max_left _ _)).add (hg.mono (le_max_right _ _))⟩

theorem Below.smul (h : Below s f r) (a : ℂ) : Below s (a • f) r := by
  obtain ⟨_,hr,h⟩ := h
  exact ⟨_,hr,h.smul a⟩

theorem Below.zero (s : Scale P) (r : ℝ) : Below s (0 : P → ℝ → Y) r :=
  ⟨r-1,by linarith,Rate.zero _ _⟩

theorem norm_twist (c : ℂ) (f : P → ℝ → Y) (p : P) (t : ℝ) :
    ‖twist c f p t‖ = Real.exp (-c.re * t) * ‖f p t‖ := by
  simp [twist,norm_smul,Complex.norm_exp]

theorem norm_untwist (c : ℂ) (f : P → ℝ → Y) (p : P) (t : ℝ) :
    ‖f p t‖ = Real.exp (c.re * t) * ‖twist c f p t‖ := by
  rw [norm_twist, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel,Real.exp_zero,one_mul]

theorem Rate.twist_bound (h : Rate s f r) (c : ℂ) : Rate s (twist c f) (r-c.re) := by
  obtain ⟨k,C,hC,h⟩ := h
  refine ⟨k,C,hC, fun p t ht => ?_⟩
  rw [norm_twist]
  refine (mul_le_mul_of_nonneg_left (h p t ht) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, sub_mul]
  congr 2
  ring

theorem Rate.atZero (h : Rate s f r) : FiniteOrder s (fun p => f p 0) := by
  obtain ⟨k,C,hC,h⟩ := h
  exact ⟨k,C,hC,fun p => by simpa using h p 0 le_rfl⟩


end BUFM.Jacquet.Whittaker.Asymptotic
end

end
