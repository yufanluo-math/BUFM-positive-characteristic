import CoreBatch00711
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma


-- AxConjugates
section



/-! # Galois conjugates throughout the descent -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open Polynomial
variable {L : Type t} {K : Type u} [Field L] [Field K] [Algebra L K]
    {E : Type v} [NormedField E] {x : E} {σ : K →+* E}

theorem all_roots [Normal L K] {α : K} (hα : IsIntegral L α)
    (hi : ∀ g : K ≃ₐ[L] K, ∀ y : K, ‖σ (g y) - x‖ = ‖σ y - x‖)
    (β : K) (hβ : β ∈ ((minpoly L α).map (algebraMap L K)).roots) :
    ‖σ β - x‖ = ‖σ α - x‖ := by
  have h := (isConjRoot_iff_mem_minpoly_aroots hα).mpr (show β ∈ (minpoly L α).aroots K from hβ)
  obtain ⟨g,hg⟩ := h.symm.exists_algEquiv
  exact hg ▸ hi g α

theorem degree_drop {α β : K} [CharZero L]
    (hβ : β ∈ (hasseDeriv j ((minpoly L α).map (algebraMap L K))).roots) :
    (minpoly L β).natDegree ≤ (minpoly L α).natDegree - j := by
  rw [← hasse_map] at hβ
  have e : β ∈ (hasseDeriv j (minpoly L α)).aroots K := hβ
  obtain ⟨hn,hv⟩ := mem_aroots.mp e
  have h := natDegree_le_of_dvd (minpoly.dvd L β hv) hn
  rwa [natDegree_hasseDeriv] at h

end BUFM.FixedField
end

end


-- AxApproximation
section


/-! # Uniform approximation to a point at invariant distances -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open Polynomial
variable {L : Type t} {K : Type u} [Field L] [Field K] [Algebra L K]
    {E : Type v} [NormedField E] {x : E} {σ : K →+* E}

/-- Every invariant ball containing an algebraic element gives an element
of the base field in a uniformly enlarged ball. The bound does not depend
on the degree of the element. -/
theorem descent (L : Type t) [Field L] [Algebra L K] [IsAlgClosure L K]
    [CharZero L] [CharZero K] [IsUltrametricDist E] (hd : digitBound E p)
    (hi : ∀ g : K ≃ₐ[L] K, ∀ y : K, ‖σ (g y) - x‖ = ‖σ y - x‖)
    {ε : ℝ} (hε : 0 < ε) (α : K)
    (ha : ‖σ α - x‖ ≤ radius p ε (minpoly L α).natDegree) :
    ∃ a : L, ‖σ (algebraMap L K a) - x‖ ≤ radius p ε 1 := by
  letI : IsAlgClosed K := IsAlgClosure.isAlgClosed L
  generalize he : (minpoly L α).natDegree = n at ha
  induction n using Nat.strong_induction_on generalizing α with
  | h n ih =>
    have hα : IsIntegral L α := Algebra.IsIntegral.isIntegral α
    by_cases h : α ∈ (algebraMap L K).range
    · obtain ⟨a,rfl⟩ := h
      refine ⟨a,ha.trans (radius_anti hε p zero_lt_one ?_)⟩
      rw [← he]
      exact minpoly.natDegree_pos hα
    have hn := (minpoly.two_le_natDegree_iff hα).mpr h
    let f := (minpoly L α).map (algebraMap L K)
    have hdeg : f.natDegree = n := (natDegree_map _).trans he
    have hmon : f.Monic := (minpoly.monic hα).map _
    have hnear : ∀ z ∈ f.roots, ‖σ z - x‖ ≤ radius p ε f.natDegree := by
      intro z hz
      rw [all_roots hα hi z hz,hdeg]
      exact ha
    obtain ⟨j,hj,hj',y,hy,hclose⟩ :=
      derivative_step hd hε hmon (by rw [hdeg,← he];exact hn) hnear
    have hs := degree_drop (L:=L) (α:=α) hy
    rw [hdeg] at hclose
    rw [he] at hs
    have hpos := minpoly.natDegree_pos (show IsIntegral L y from Algebra.IsIntegral.isIntegral y)
    exact ih _ (by omega : (minpoly L y).natDegree < n) y rfl
      (hclose.trans (radius_anti hε p hpos hs))

end BUFM.FixedField
end

end


-- AxClosure
section


/-! # Taking the closure after uniform descent -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open Polynomial
variable {L : Type t} {K : Type u} [Field L] [Field K] [Algebra L K]
    {E : Type v} [NormedField E] {x : E} {σ : K →+* E}

theorem approximates (L : Type t) [Field L] [Algebra L K] [IsAlgClosure L K]
    [CharZero L] [CharZero K] [IsUltrametricDist E] (hd : digitBound E p)
    (hσ : DenseRange σ)
    (hi : ∀ g : K ≃ₐ[L] K, ∀ y : K, ‖σ (g y) - x‖ = ‖σ y - x‖) :
    x ∈ closure (Set.range (fun z : L ↦ σ (algebraMap L K z))) := by
  refine Metric.mem_closure_iff.mpr ?_
  intro ε hε
  let t := Real.exp ((p:ℝ)^2)
  have ht : 0 < t := Real.exp_pos _
  let δ := ε / 2 / t
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨a,ha⟩ := hσ.exists_dist_lt x hδ
  rw [dist_eq_norm,norm_sub_rev] at ha
  have hr (n : ℕ) : δ ≤ radius p δ n :=
    le_mul_of_one_le_right hδ.le (Real.one_le_exp (by positivity))
  obtain ⟨b,hb⟩ := descent L hd hi hδ a (ha.le.trans (hr _))
  refine ⟨_,⟨b,rfl⟩,?_⟩
  rw [dist_eq_norm,norm_sub_rev]
  refine hb.trans_lt ?_
  rw [radius,Nat.cast_one,div_one]
  exact (div_mul_cancel₀ (ε / 2) ht.ne').trans_lt (half_lt_self hε)

end BUFM.FixedField
end

end


-- AxBoundedOrbit
section


/-! # Uniform approximation at a point with bounded displacement -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open Polynomial
variable {L : Type t} {K : Type u} [Field L] [Field K] [Algebra L K]
    {E : Type v} [NormedField E] {x : E} {σ : K →+* E}

/-- Every invariant ball containing an algebraic element gives an element
of the base field in a uniformly enlarged ball. The bound does not depend
on the degree of the element. -/
theorem bounded_descent (L : Type t) [Field L] [Algebra L K] [IsAlgClosure L K]
    [CharZero L] [CharZero K] [IsUltrametricDist E] (hd : digitBound E p)
    {ε : ℝ} (hε : 0 < ε)
    (hi : ∀ g : K ≃ₐ[L] K, ∀ y : K, ‖σ (g y) - x‖ ≤ max ‖σ y - x‖ ε)
    (α : K)
    (ha : ‖σ α - x‖ ≤ radius p ε (minpoly L α).natDegree) :
    ∃ a : L, ‖σ (algebraMap L K a) - x‖ ≤ radius p ε 1 := by
  letI : IsAlgClosed K := IsAlgClosure.isAlgClosed L
  generalize he : (minpoly L α).natDegree = n at ha
  induction n using Nat.strong_induction_on generalizing α with
  | h n ih =>
    have hα : IsIntegral L α := Algebra.IsIntegral.isIntegral α
    by_cases h : α ∈ (algebraMap L K).range
    · obtain ⟨a,rfl⟩ := h
      refine ⟨a,ha.trans (radius_anti hε p zero_lt_one ?_)⟩
      rw [← he]
      exact minpoly.natDegree_pos hα
    have hn := (minpoly.two_le_natDegree_iff hα).mpr h
    let f := (minpoly L α).map (algebraMap L K)
    have hdeg : f.natDegree = n := (natDegree_map _).trans he
    have hmon : f.Monic := (minpoly.monic hα).map _
    have hnear : ∀ z ∈ f.roots, ‖σ z - x‖ ≤ radius p ε f.natDegree := by
      intro z hz
      have h := (isConjRoot_iff_mem_minpoly_aroots hα).mpr
        (show z ∈ (minpoly L α).aroots K from hz)
      obtain ⟨g,hg⟩ := h.symm.exists_algEquiv
      rw [← hg,hdeg]
      refine (hi g α).trans (max_le ha ?_)
      exact le_mul_of_one_le_right hε.le (Real.one_le_exp (by positivity))
    obtain ⟨j,hj,hj',y,hy,hclose⟩ :=
      derivative_step hd hε hmon (by rw [hdeg,← he];exact hn) hnear
    have hs := degree_drop (L:=L) (α:=α) hy
    rw [hdeg] at hclose
    rw [he] at hs
    have hpos := minpoly.natDegree_pos (show IsIntegral L y from Algebra.IsIntegral.isIntegral y)
    exact ih _ (by omega : (minpoly L y).natDegree < n) y rfl
      (hclose.trans (radius_anti hε p hpos hs))

end BUFM.FixedField
end

end


-- PencilVariation
section




/-! # The first variation of the equation in a square-zero direction -/

noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Charts
open Finset
universe u v
set_option maxHeartbeats 1700000
variable {A : Type u} [CommRing A] {I : Type v} [DecidableEq I]

def tangent (s : Finset I) (x d : I → A) := ∑ i ∈ s, d i * ∏ j ∈ s.erase i, x j

theorem append {s : Finset I} {i : I} (hi : i ∉ s) (x d : I → A) :
    tangent (insert i s) x d = d i * (∏ j ∈ s, x j) + x i * tangent s x d := by
  rw [tangent,sum_insert hi,erase_insert hi,tangent,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hn : j ≠ i := by rintro rfl;exact hi hj
  rw [erase_insert_of_ne hn.symm,prod_insert (fun h ↦ hi (mem_of_mem_erase h)),mul_left_comm]

theorem product (s : Finset I) (x d : I → A) {a : A} (ha : a^2 = 0) :
    (∏ i ∈ s, (x i + a * d i)) = (∏ i ∈ s, x i) + a * tangent s x d := by
  induction s using Finset.induction_on with
  | empty => simp [tangent]
  | @insert i s hi ih =>
    rw [prod_insert hi,ih,prod_insert hi,append hi]
    calc
      _ = x i * (∏ i ∈ s, x i) + a * (d i * (∏ j ∈ s, x j) + x i * tangent s x d)
        + a^2 * (d i * tangent s x d) := by ring
      _ = _ := by rw [ha,zero_mul,add_zero]

theorem power (x d : A) {a : A} (ha : a^2 = 0) (m : ℕ) :
    (x + a * d)^m = x^m + a * (m * d * x^(m-1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,ih,pow_succ,Nat.succ_sub_one,Nat.cast_succ]
    have he : (m:A) * x^(m-1) * x = m * x^m := by
      cases m with
      | zero => simp
      | succ n => rw [mul_assoc,← pow_succ,Nat.succ_sub_one]
    calc
      _ = x^m * x + a * (d * x^m + d * ((m:A) * x^(m-1) * x)) +
        a^2 * (d * (m * d * x^(m-1))) := by ring
      _ = _ := by rw [he,ha]; ring

variable [Fintype I]

def equation (m : ℕ) (t : A) (x : I → A) : A := (∑ i, x i ^ m) - m * t * ∏ i, x i

def grad (m : ℕ) (t : A) (x : I → A) (i : I) :=
  m * x i ^ (m-1) - m * t * ∏ j ∈ univ.erase i, x j

theorem variation (m : ℕ) (t : A) (x d : I → A) {a : A} (ha : a^2 = 0) :
    equation m t (fun i ↦ x i + a * d i) =
      equation m t x + a * ∑ i, d i * grad m t x i := by
  simp only [equation,power _ _ ha,sum_add_distrib,← Finset.mul_sum,product _ _ _ ha,tangent]
  have he : (∑ i, d i * grad m t x i) =
      (∑ i, m * d i * x i ^ (m-1)) - m * t * ∑ i, d i * ∏ j ∈ univ.erase i, x j := by
    rw [Finset.mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [grad];ring
  rw [he]
  ring

end BUFM.PositiveBG.Hypersurface.Charts
end

end


-- CyclicSheets
section


/-! # One generator, its return time, and a transversal by powers -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {G : Type v} [Group G] [TopologicalSpace G]
variable {U V W : OpenSubgroup G} {g h x y : G}
variable {n i j p : ℕ}

def Stable (U : OpenSubgroup G) (g : G) : Prop := ∀ h ∈ U, q U (h*g) = q U g

def Period (U : OpenSubgroup G) (g : G) (n : ℕ) : Prop :=
  ∀ i : ℕ, g^i ∈ U ↔ n ∣ i

structure Cycle (U W : OpenSubgroup G) (g : G) (n : ℕ) : Prop where
  pos : 0 < n
  le : U ≤ W
  mem : g ∈ W
  stable : Stable U g
  period : Period U g n
  cover : ∀ x ∈ W, ∃ i : ℕ, q U x = q U (g^i)

theorem Stable.pow (h : Stable U g) (i : ℕ) : Stable U (g^i) := by
  induction i with
  | zero => intro t ht; simpa using q1.mpr ht
  | succ i ih =>
    intro t ht
    obtain ⟨a,ha,he⟩ : ∃ a ∈ U, t*g = g*a :=
      ⟨_,qe.mp (h t ht).symm,(mul_inv_cancel_left g (t*g)).symm⟩
    rw [pow_succ',← mul_assoc,he,mul_assoc,qshift]
    exact ih a ha

theorem Period.ret (h : Period U g n) : g^n ∈ U := (h n).mpr dvd_rfl

theorem Period.ne (h : Period U g n) (hn : 1 < n) : g ∉ U := by
  intro he
  exact (not_le.mpr hn) (Nat.le_of_dvd Nat.one_pos ((h 1).mp (by rwa [pow_one])))

theorem Period.shorten (h : Period U g n) (i : ℕ) : q U (g^i) = q U (g^(i%n)) := by
  conv_lhs => rw [← Nat.mod_add_div i n,pow_add,pow_mul]
  exact qright _ (pow_mem h.ret _)

theorem Period.le_of_eq (h : Period U g n) (hj : j < n) (he : q U (g^i) = q U (g^j)) :
    j ≤ i := by
  by_contra! hlt
  have hx : q U (g^i * 1) = q U (g^i * g^(j-i)) := by
    rw [mul_one,← pow_add,Nat.add_sub_of_le hlt.le];exact he
  have hd := (h (j-i)).mp (q1.mp ((qshift _).mp hx).symm)
  exact (not_le.mpr hj) ((Nat.le_of_dvd (by omega) hd).trans (Nat.sub_le _ _))

theorem Period.inj (h : Period U g n) (hi : i < n) (hj : j < n)
    (he : q U (g^i) = q U (g^j)) : i = j :=
  le_antisymm (h.le_of_eq hi he.symm) (h.le_of_eq hj he)

namespace Cycle
variable (H : Cycle U W g n)

def sheet (H : Cycle U W g n) : Sheet U W where
  le := H.le
  pts := (Finset.range n).image (fun i ↦ g^i)
  sub x hx := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact pow_mem H.mem _
  inj := by
    intro x hx y hy he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    rw [H.period.inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he]
  hit x hx := by
    obtain ⟨i,hi⟩ := H.cover x hx
    have hn := H.pos
    exact ⟨_,Finset.mem_image_of_mem (fun j ↦ g^j) (Finset.mem_range.mpr (Nat.mod_lt i hn)),
      (hi.trans (H.period.shorten i)).symm⟩

include H in
theorem inj : Set.InjOn (fun i : ℕ ↦ g^i) (Finset.range n) := by
  intro i hi j hj e
  exact H.period.inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (congrArg (q U) e)

theorem card : H.sheet.pts.card = n :=
  (Finset.card_image_of_injOn H.inj).trans (Finset.card_range _)
end Cycle

end BUFM.Sen
end

end


-- NestedSheets
section



/-! # Summing over two levels of representatives -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {G : Type v} [Group G] [TopologicalSpace G]
variable {U V W : OpenSubgroup G} {g h x y : G}
variable {n i j p : ℕ}
namespace Sheet
variable (S : Sheet U W)

theorem sum_translate {M : Type w} [AddCommMonoid M] (hg : g ∈ W) (f : G → M)
    (hf : ∀ x y, q U x = q U y → f x = f y) :
    ∑ x ∈ S.pts, f (g*x) = ∑ x ∈ S.pts, f x := by
  let m := fun x ↦ S.rep (g*x)
  have hm : Set.MapsTo m S.pts S.pts := fun x hx ↦ S.rep_mem (mul_mem hg (S.sub x hx))
  have hi : Set.InjOn m S.pts := by
    intro x hx y hy he
    apply S.inj hx hy
    rw [← qshift g,← S.rep_eq (mul_mem hg (S.sub x hx)),← S.rep_eq (mul_mem hg (S.sub y hy))]
    exact congrArg (q U) he
  exact Finset.sum_nbij m (fun _ hx ↦ hm hx) hi
    (Finset.surjOn_of_injOn_of_card_le m hm hi le_rfl)
    (fun _ hx ↦ hf _ _ (S.rep_eq (mul_mem hg (S.sub _ hx))).symm)

theorem nested (T : Sheet W V) (R : Sheet U V) {M : Type w} [AddCommMonoid M]
    (f : G → M) (hf : ∀ x y, q U x = q U y → f x = f y) :
    (∑ x ∈ T.pts, ∑ y ∈ S.pts, f (x*y)) = ∑ z ∈ R.pts, f z := by
  rw [← Finset.sum_product']
  let s := T.pts ×ˢ S.pts
  have h : ∀ a ∈ s, a.1 * a.2 ∈ V := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp ha
    exact mul_mem (T.sub _ h₁) (T.le (S.sub _ h₂))
  refine Finset.sum_nbij (fun a ↦ R.rep (a.1*a.2)) (fun a ha ↦ R.rep_mem (h a ha))
    ?_ ?_ (fun a ha ↦ hf _ _ (R.rep_eq (h a ha)).symm)
  · intro a ha b hb he
    have he' : q U (a.1*a.2) = q U (b.1*b.2) :=
      (R.rep_eq (h a ha)).symm.trans ((congrArg (q U) he).trans (R.rep_eq (h b hb)))
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_product.mp ha
    obtain ⟨hb₁,hb₂⟩ := Finset.mem_product.mp hb
    have ht := qup S.le he'
    rw [qright _ (S.sub _ ha₂),qright _ (S.sub _ hb₂)] at ht
    have hx := T.inj ha₁ hb₁ ht
    rw [hx,qshift] at he'
    exact Prod.ext hx (S.inj ha₂ hb₂ he')
  · intro z hz
    obtain ⟨x,hx,hxz⟩ := T.hit z (R.sub _ hz)
    obtain ⟨y,hy,hyz⟩ := S.hit (x⁻¹*z) (qe.mp hxz)
    have hx' := (qshift x).mpr hyz
    rw [mul_inv_cancel_left] at hx'
    have hm : (x,y) ∈ s := Finset.mem_product.mpr ⟨hx,hy⟩
    exact ⟨(x,y),hm,R.inj (R.rep_mem (h (x,y) hm)) hz
      ((R.rep_eq (h (x,y) hm)).trans hx')⟩

end BUFM.Sen.Sheet
end

end
