import CoreBatch10233
import CoreBatch10596
import CoreBatch10593
import CoreBatch10554
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Polynomial.ScaleRoots


-- RedMHandles
section

/-! # An isolated change of one ordinary commutator in the word -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Ordinary Ordinary.Relation
variable {T Q H : Type u} [Group T] [Group Q]
    {N U V : Subgroup T} {p q : ℕ}

variable {π : T →* Q} {x w : Letters H → T}

abbrev blocks (x : Letters H → T) (s : List H) := handles x (s.map handle)
abbrev piece (x : Letters H → T) (i : H) := bracket (x (some i,false)) (x (some i,true))

theorem blocks_mem (h : ∀ i : H, ∀ b, x (some i,b) ∈ N) (s : List H) : blocks x s ∈ N := by
  induction s with
  | nil => exact N.one_mem
  | cons i s ih =>
    have he : x (some i,false) ∈ N := h _ _
    have ht : x (some i,true) ∈ N := h _ _
    exact N.mul_mem (N.mul_mem (N.mul_mem (N.mul_mem (N.inv_mem he) (N.inv_mem ht)) he) ht) ih

theorem blocks_eq (i : H) (h : ∀ j, j ≠ i → piece w j = piece x j)
    {s : List H} (hs : i ∉ s) : blocks w s = blocks x s := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    rw [List.mem_cons,not_or] at hs
    change piece w j * blocks w s = piece x j * blocks x s
    rw [h j (Ne.symm hs.1),ih hs.2]

theorem blocks_change (i : H) (h : ∀ j, j ≠ i → piece w j = piece x j)
    (hx : ∀ j : H, ∀ b, x (some j,b) ∈ N)
    {d : Q} (hd : ∀ a ∈ N, Commute d (π a))
    (he : π (piece w i) = π (piece x i) * d)
    {s : List H} (hs : i ∈ s) (hn : s.Nodup) : π (blocks w s) = π (blocks x s) * d := by
  induction s with
  | nil => exact False.elim (List.not_mem_nil hs)
  | cons j s ih =>
    rw [List.nodup_cons] at hn
    change π (piece w j * blocks w s) = π (piece x j * blocks x s) * d
    rw [map_mul,map_mul]
    rcases List.mem_cons.mp hs with rfl|hm
    · rw [blocks_eq _ h hn.1,he,mul_assoc,(hd _ (blocks_mem hx s)).eq,mul_assoc]
    · have hj : j ≠ i := fun e ↦ hn.1 (e.symm ▸ hm)
      rw [h j hj,ih hm hn.2,mul_assoc]

def modify (x : Letters H → T) (i : H) (b : Bool) (v : T) :=
  Function.update x (some i,b) (v*x (some i,b))

theorem unchanged {i : H} (b : Bool) (v : T) (j : H) (hj : j ≠ i) :
    piece (modify x i b v) j = piece x j := by
  simp [piece,modify,Function.update_of_ne,hj]

theorem word_eq [Fintype H] (x : Letters H → T) (q : ℕ) :
    (relation H q).word x = x (none,false)^q *
      (bracket (x (none,false)) (x (none,true)) * blocks x Finset.univ.toList) := rfl

theorem modified_word [Fintype H] (i : H) (b : Bool) (v : T)
    (hx : ∀ j : H, ∀ t, x (some j,t) ∈ N)
    {d : Q} (hd : ∀ a ∈ N, Commute d (π a))
    (he : π (piece (modify x i b v) i) = π (piece x i) * d) :
    π ((relation H q).word (modify x i b v)) = π ((relation H q).word x) * d := by
  have ht := blocks_change i (unchanged b v) hx hd he
    (s:=Finset.univ.toList) (by simp) (Finset.nodup_toList _)
  rw [word_eq,word_eq,map_mul,map_mul _ (bracket _ _),ht]
  simp only [modify,Function.update_of_ne (show (none,false) ≠ (some i,b) by simp),
    Function.update_of_ne (show (none,true) ≠ (some i,b) by simp),
    map_mul,mul_assoc]

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMRecorder
section


/-! # The recorded primitives of normalized cup differences -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Ordinary Ordinary.Relation
variable {T Q H : Type u} [Group T] [Group Q]
    {N U V : Subgroup T} {p q : ℕ}

variable [Fintype H]

def delta (p : ℕ) (i j : Letters H) : ZMod p := if i = j then 1 else 0

def atom (p : ℕ) (i j : Letters H) (a : Option H) : ZMod p :=
  delta p i (a,false) * delta p j (a,true) -
  delta p i (a,true) * delta p j (a,false)

def eps (p : ℕ) (i j : Letters H) : ZMod p := ∑ a, atom p i j a

structure Recorder (p : ℕ) (H T : Type u) [Fintype H] [Group T] where
  χ : Letters H → T → ZMod p
  add : ∀ i g h, χ i (g*h) = χ i g + χ i h
  β : Letters H → Letters H → T → ZMod p
  mul : ∀ i j g h, β i j (g*h) = β i j g + β i j h +
    χ i g * χ j h - eps p i j * χ (none,false) g * χ (none,true) h

namespace Recorder
variable (R : Recorder p H T) (i j : Letters H)

def dual (x : Letters H → T) := ∀ i j, R.χ i (x j) = delta p i j

def silent (x : T) := ∀ i, R.χ i x = 0

theorem one : R.silent 1 := by
  intro i
  simpa using R.add i 1 1

theorem shift {a : T} (ha : R.silent a) (g : T) :
    R.β i j (g*a) = R.β i j g + R.β i j a := by
  rw [R.mul,ha,ha,mul_zero,mul_zero,add_zero,sub_zero]

theorem zero : R.β i j 1 = 0 := by
  simpa using R.shift i j R.one 1

theorem bracket_silent (a b : T) : R.silent (bracket a b) := by
  intro i
  have he := R.add i (b*a) (bracket a b)
  rw [show b*a*bracket a b = a*b by unfold bracket;group,R.add,R.add,add_comm (R.χ i a)] at he
  exact (add_left_cancel ((add_zero _).trans he)).symm

theorem bracket_value (a b : T) : R.β i j (bracket a b) =
    (R.χ i a * R.χ j b - R.χ i b * R.χ j a) -
    eps p i j * (R.χ (none,false) a * R.χ (none,true) b -
      R.χ (none,false) b * R.χ (none,true) a) := by
  have he := R.shift i j (R.bracket_silent a b) (b*a)
  rw [show b*a*bracket a b = a*b by unfold bracket;group,R.mul,R.mul] at he
  rw [eq_sub_of_add_eq' he.symm]
  ring

theorem derived_silent {a : T} (ha : a ∈ ⁅N,N⁆) : R.silent a := by
  intro i
  let K := vanishing (⊤ : Subgroup T) (R.χ i) (fun g _ h _ ↦ R.add i g h)
  have hk : ⁅N,N⁆ ≤ K := bracket_le fun a _ b _ ↦
    ⟨Subgroup.mem_top _,R.bracket_silent a b i⟩
  exact (hk ha).2

theorem test (hv : V ≤ N) (h : ∀ v ∈ V, R.silent v) :
    R.β i j ∈ tests p ⁅N,N⁆ ⁅N,V⁆ := by
  have hh (a : T) (_ha : a ∈ ⁅N,N⁆) (b : T) (hb : b ∈ ⁅N,N⁆) :=
    R.shift i j (R.derived_silent hb) a
  let K := vanishing ⁅N,N⁆ (R.β i j) hh
  suffices hc : ⁅N,V⁆ ≤ K from ⟨hh,fun _ hd ↦ (hc hd).2⟩
  apply bracket_le
  intro a ha v hv'
  refine ⟨bracket_mem ha (hv hv'),?_⟩
  change R.β i j (bracket a v) = 0
  rw [R.bracket_value]
  simp only [h _ hv' _,zero_mul,mul_zero,sub_zero]
end Recorder

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMRecorderWord
section

/-! # Evaluating the recorded primitives on the full relation -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Ordinary Ordinary.Relation
variable {T Q H : Type u} [Group T] [Group Q]
    {N U V : Subgroup T} {p q : ℕ}

variable [Fintype H] {x : Letters H → T}
namespace Recorder
variable {R : Recorder p H T} (hx : R.dual x) (i j : Letters H)
include hx

theorem bracket_other (a b : Letters H) (ha : a ≠ (none,true)) (hb : b ≠ (none,true)) :
    R.β i j (bracket (x a) (x b)) = delta p i a * delta p j b - delta p i b * delta p j a := by
  rw [R.bracket_value,hx,hx,hx,hx,hx,hx,hx,hx]
  simp [delta,Ne.symm ha,Ne.symm hb]

theorem bracket_pair (a : Option H) :
    R.β i j (bracket (x (a,false)) (x (a,true))) =
      atom p i j a - (if a = none then eps p i j else 0) := by
  rw [R.bracket_value,hx,hx,hx,hx,hx,hx,hx,hx]
  cases a <;> simp [atom,delta]

omit hx in
theorem blocks_silent (R : Recorder p H T) (x : Letters H → T) (s : List H) :
    R.silent (blocks x s) := by
  induction s with
  | nil => exact R.one
  | cons a s ih =>
    intro k
    change R.χ k (piece x a * blocks x s) = 0
    rw [R.add,ih,add_zero]
    exact R.bracket_silent _ _ _

theorem blocks_val (s : List H) :
    R.β i j (blocks x s) = (s.map (fun a ↦ atom p i j (some a))).sum := by
  induction s with
  | nil => exact R.zero i j
  | cons a s ih =>
    change R.β i j (piece x a * blocks x s) = _
    rw [R.shift i j (R.blocks_silent x s),ih,piece,bracket_pair hx]
    simp

theorem power_val (hij : i ≠ j) (n : ℕ) :
    R.β i j (x (none,false)^n) = (n : ZMod p) * R.β i j (x (none,false)) := by
  have e (k : Letters H) (n : ℕ) : R.χ k (x (none,false)^n) = (n : ZMod p) * delta p k (none,false) := by
    induction n with
    | zero => rw [pow_zero,R.one, Nat.cast_zero, zero_mul]
    | succ n ih => rw [pow_succ,R.add,ih,hx,Nat.cast_succ,add_mul,one_mul]
  induction n with
  | zero => rw [pow_zero,R.zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ,R.mul,ih,e,e,hx,hx,Nat.cast_succ,add_mul,one_mul]
    by_cases hi : i = (none,false)
    · have hj : j ≠ (none,false) := fun hj ↦ hij (hi.trans hj.symm)
      simp [delta,hj]
    simp [delta,hi]

theorem word_val (hij : i ≠ j) (hq : p ∣ q) : R.β i j ((relation H q).word x) = 0 := by
  have h : R.silent (bracket (x (none,false)) (x (none,true)) * blocks x Finset.univ.toList) := by
    intro k
    rw [R.add,R.bracket_silent _ _ _,R.blocks_silent _ _ _,zero_add]
  have he : (q : ZMod p) = 0 := by
    obtain ⟨n,rfl⟩ := hq
    rw [Nat.cast_mul,ZMod.natCast_self,zero_mul]
  rw [word_eq,R.shift i j h,power_val hx i j hij, he,zero_mul,zero_add,
    R.shift i j (R.blocks_silent _ _),blocks_val hx,bracket_pair hx,if_pos rfl,
    Finset.sum_map_toList]
  unfold eps
  rw [Fintype.sum_option]
  abel
end Recorder

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMInterpolate
section

/-! # Interpolating all relative characters from normalized cup primitives -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Ordinary Ordinary.Relation
variable {T Q H : Type u} [Group T] [Group Q]
    {N U V : Subgroup T} {p q : ℕ}

variable [Fintype H] {x : Letters H → T}

def rankLetter (a : Letters H) := Fintype.equivFin _ a

def weight (x : Letters H → T) (f : T → ZMod p) (i j : Letters H) :=
  if rankLetter i < rankLetter j then f (bracket (x i) (x j)) else 0

def interpolate (R : Recorder p H T) (x : Letters H → T) (f : T → ZMod p) : T → ZMod p :=
  ∑ i, ∑ j, (weight x f i j) • R.β i j

namespace Recorder
variable {R : Recorder p H T} (hx : R.dual x) (f : T → ZMod p)
include hx

theorem at_bracket (a b : Letters H) (ha : a ≠ (none,true)) (hb : b ≠ (none,true)) :
    interpolate R x f (bracket (x a) (x b)) = weight x f a b - weight x f b a := by
  simp only [interpolate,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,bracket_other hx _ _ _ _ ha hb,
    mul_sub,Finset.sum_sub_distrib]
  simp [delta,mul_ite,ite_mul]

theorem at_word (hq : p ∣ q) :
    interpolate R x f ((relation H q).word x) = 0 := by
  simp only [interpolate,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hij : i = j
  · simp [hij,weight]
  rw [word_val hx i j hij hq,mul_zero]

omit hx in
theorem wt (ha : Adapted N x) (hf : f ∈ tests p ⁅N,N⁆ ⁅N,V⁆)
    (a b : Letters H) (ha' : a ≠ (none,true)) (hb : b ≠ (none,true)) :
    weight x f a b - weight x f b a = f (bracket (x a) (x b)) := by
  unfold weight
  rcases lt_trichotomy (rankLetter a) (rankLetter b) with e|e|e
  · rw [if_pos e,if_neg (not_lt.mpr e.le),sub_zero]
  · have e' : a = b := (Fintype.equivFin _).injective e
    subst b
    rw [sub_self,show bracket (x a) (x a) = 1 by unfold bracket;group,hf.2 _ (Subgroup.one_mem _)]
  rw [if_neg (not_lt.mpr e.le),if_pos e,zero_sub,bracket_rev (x b),
    test_inv hf (bracket_mem (Slice.letter_mem ha _ ha') (Slice.letter_mem ha _ hb)),neg_neg]

theorem congruence [Fact p.Prime] [N.Normal] [V.Normal] (s : Slice p N V) (ha : Adapted N x)
    (hv : ∀ v ∈ V, R.silent v) (hq : p ∣ q) (hw : (relation H q).word x ∈ ⁅N,N⁆) :
    (relation H q).word x ∈ ⁅N,V⁆ := by
  apply s.separates hw
  intro f hf
  have hg : interpolate R x f ∈ tests p ⁅N,N⁆ ⁅N,V⁆ := by
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (R.test i j s.small hv)
  have hd := Submodule.sub_mem _ hf hg
  have he : ∀ i, i ≠ (none,true) → ∀ j, j ≠ (none,true) →
      (f - interpolate R x f) (bracket (x i) (x j)) = 0 := by
    intro i hi j hj
    rw [Pi.sub_apply,at_bracket hx _ _ _ hi hj,wt f ha hf _ _ hi hj,sub_self]
  have hr := s.agree hd ha he _ hw
  rwa [Pi.sub_apply,at_word hx f hq,sub_zero] at hr
end Recorder

#print axioms BUFM.PositiveBG.ProPresentation.Recorder.congruence

end BUFM.PositiveBG.ProPresentation
end

end


-- PointNewton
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

theorem iterate_local {c d ε : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h : ∀ z, dist z o < ε → dist z (T z) ≤ c * ‖g z‖ ∧
      dist (p z) (p (T z)) ≤ d * ‖g z‖ ∧ ‖g (T z)‖ ≤ (1/2 : ℝ) * ‖g z‖)
    {z : V} (hz : dist z o + 2 * c * ‖g z‖ < ε)
    (hg : ∀ w, dist w o < ε → ContinuousAt g w) (hp : Continuous p) :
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
  have we : dist w o < ε := by linarith [dist_triangle w z o,dist_comm z w]
  refine ⟨w,we,?_,by linarith⟩
  · have lim : Tendsto (fun n ↦ ‖g (x n)‖) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hn n).2)
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) h₀).const_mul ‖g z‖
    exact norm_eq_zero.mp (tendsto_nhds_unique (((hg w we).tendsto.comp hw).norm) lim)

end Newton

end BUFM.PositiveBG.Specialization.Approx
end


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

open Function Filter Topology
namespace Newton

variable {P : Type z} [TopologicalSpace P] {R : Type v} [CommRing R]
    {F : Type u} [NontriviallyNormedField F]


variable [CompleteSpace F]

theorem shrink_local {G : P × F → F} {p : P} {y : F} (hg : ∀ᶠ z in 𝓝 (p,y), ContinuousAt G z) (hz : G (p,y) = 0)
    {u : F} (hu : u ≠ 0) {U : P × F → Prop}
    (h : ∀ᶠ z in 𝓝 (p,y), U z ∧
      ‖G (z.1,z.2 - u * G z)‖ ≤ (1/2:ℝ) * ‖G z‖) :
    ∀ᶠ a in 𝓝 p, ∃ b, G (a,b) = 0 ∧ U (a,b) := by
  obtain ⟨A,hA,B,hB,k⟩ := mem_nhds_prod_iff.mp (h.and hg)
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hB
  have t : Tendsto (fun a ↦ G (a,y)) (𝓝 p) (𝓝 (G (p,y))) :=
    hg.self_of_nhds.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have c : Tendsto (fun a ↦ 2 * ‖u‖ * ‖G (a,y)‖) (𝓝 p) (𝓝 (2 * ‖u‖ * ‖G (p,y)‖)) :=
    tendsto_const_nhds.mul t.norm
  have m : ∀ᶠ a in 𝓝 p, 2 * ‖u‖ * ‖G (a,y)‖ < ε :=
    c.eventually (gt_mem_nhds (by simpa [hz] using he))
  filter_upwards [hA,m] with a ha hm
  let T (b : F) := b - u * G (a,b)
  let g (b : F) := G (a,b)
  have cg (b : F) (hb : dist b y < ε) : ContinuousAt g b :=
    (k (a:=(a,b)) ⟨ha,hε hb⟩).2.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have bound (b : F) (hb : dist b y < ε) :
      dist b (T b) ≤ ‖u‖ * ‖g b‖ ∧ dist b (T b) ≤ ‖u‖ * ‖g b‖ ∧
        ‖g (T b)‖ ≤ (1/2 : ℝ) * ‖g b‖ := by
    have e : dist b (T b) = ‖u‖ * ‖g b‖ := by
      rw [dist_eq_norm_sub]
      simp [T,g,norm_mul]
    exact ⟨e.le,e.le,(k (a:=(a,b)) ⟨ha,hε hb⟩).1.2⟩
  obtain ⟨b,hb,eb,_⟩ := iterate_local (o:=y) (z:=y) (T:=T) (g:=g) (p:=id)
    (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hu) bound
    (by simpa only [dist_self,zero_add] using hm) cg continuous_id
  exact ⟨b,eb,(k (a:=(a,b)) ⟨ha,hε hb⟩).1.1⟩

end Newton

end BUFM.PositiveBG.Specialization.Approx
end

end


-- PointMoving
section



noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
variable {k A : Type u} [NontriviallyNormedField k] [CompleteSpace k] [LocallyCompactSpace k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
open Filter Topology
variable {ι : Type v} {p : Ultrafilter ι}
namespace Series
variable [IsDedekindDomain A] {D : Series k A} {s n m q b r : ℕ}

namespace Path
variable (R : D.Path) {σ : Type w} [Fintype σ] (e : σ → A) {x : k} {p : σ → k}

def val (z : (σ → k) × k) : k := R.P z.2 (∑ j, z.1 j • e j)

theorem val_eq (z : (σ → k) × k) :
    R.val e z = ∑ j, z.1 j * R.P z.2 (e j) := by simp [val,map_sum]

theorem val_cont (hx : x ∈ R.U) : ContinuousAt (R.val e) (p,x) := by
  simp_rw [funext (R.val_eq e)]
  change Tendsto _ _ _
  apply tendsto_finset_sum
  intro j hj
  exact (((continuous_apply j).comp continuous_fst).tendsto (p,x)).mul
    ((R.cont (e j) hx).tendsto.comp (continuous_snd.tendsto (p,x)))

def delta (a : σ → k) (x y : k) := ∑ j, a j * R.slope (e j) (x,y)

theorem delta_eq (a : σ → k) {x y : k} (hx : x ∈ R.U) (hy : y ∈ R.U) :
    R.val e (a,x) - R.val e (a,y) = (x-y)*R.delta e a x y := by
  rw [R.val_eq,R.val_eq,← sum_sub_distrib,delta,mul_sum]
  apply sum_congr rfl
  intro j hj
  dsimp
  rw [← mul_sub,R.sec _ _ _ hx hy,mul_left_comm]

theorem delta_diff (a : σ → k) (hx : x ∈ R.U) :
    R.delta e a x x = R.diff x (∑ j, a j • e j) := by
  symm
  apply tendsto_nhds_unique (R.diff_lim _ hx)
  have h : Tendsto (fun t ↦ R.delta e a t x) (𝓝[≠] x) (𝓝 (R.delta e a x x)) := by
    refine tendsto_finset_sum _ fun j _ ↦ tendsto_const_nhds.mul ?_
    exact (R.reg _ _ hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds))
  apply h.congr'
  filter_upwards [eventually_mem_nhdsWithin,(R.isOpen.eventually_mem hx).filter_mono
    (nhdsWithin_le_nhds (s:={x}ᶜ))] with t ht he
  change R.delta e a t x = (R.val e (a,t) - R.val e (a,x)) / (t-x)
  rw [R.delta_eq e a he hx,mul_div_cancel_left₀ _ (sub_ne_zero.mpr ht)]

theorem near_root (hx : x ∈ R.U)
    (hz : R.val e (p,x) = 0) (hd : R.diff x (∑ j, p j • e j) ≠ 0)
    {S : Set k} (hS : S ∈ 𝓝 x) :
    ∀ᶠ a in 𝓝 p, ∃ y ∈ S, y ∈ R.U ∧ R.val e (a,y) = 0 := by
  let G := R.val e
  let u := (R.diff x (∑ j, p j • e j))⁻¹
  let T (z : (σ → k) × k) := z.2 - u * G z
  have cg : ∀ᶠ z in 𝓝 (p,x), ContinuousAt G z :=
    (continuousAt_snd.eventually (R.isOpen.eventually_mem hx)).mono
      fun z hz ↦ R.val_cont e hz
  have tg : Tendsto G (𝓝 (p,x)) (𝓝 0) := hz ▸ (R.val_cont e hx (p:=p)).tendsto
  have tt : Tendsto T (𝓝 (p,x)) (𝓝 x) := by
    simpa using ((continuous_snd.tendsto (p,x)).sub (tg.const_mul u))
  let A (z : (σ → k) × k) := R.delta e z.1 (T z) z.2
  have ta : Tendsto A (𝓝 (p,x)) (𝓝 (R.delta e p x x)) := by
    refine tendsto_finset_sum _ fun j _ ↦ Tendsto.mul ?_ ?_
    · exact ((continuous_apply j).comp continuous_fst).tendsto (p,x)
    · exact (R.reg _ _ hx).tendsto.comp (tt.prodMk_nhds (continuous_snd.tendsto (p,x)))
  have small : ∀ᶠ z in 𝓝 (p,x), ‖1-u*A z‖ < (1/2:ℝ) :=
    ((ta.const_mul u).const_sub 1).norm.eventually (gt_mem_nhds (by
      rw [R.delta_diff e p hx,show u*_ = _ from inv_mul_cancel₀ hd,sub_self,norm_zero]
      norm_num))
  have t := Newton.shrink_local cg (show G (p,x) = 0 from hz) (u:=u)
    (inv_ne_zero hd) (U:=fun z ↦ z.2 ∈ S ∧ z.2 ∈ R.U)
  apply Eventually.mono (t ?_)
  · rintro a ⟨y,hg,hy,hu⟩
    exact ⟨y,hy,hu,hg⟩
  filter_upwards [small,(continuous_snd.tendsto (p,x)).eventually hS,
    (continuous_snd.tendsto (p,x)).eventually (R.isOpen.eventually_mem hx),
    tt.eventually (R.isOpen.eventually_mem hx)] with z hs h₁ h₂ h₃
  refine ⟨⟨h₁,h₂⟩,?_⟩
  have e' : G (z.1,T z) - G z = (T z-z.2)*A z := R.delta_eq _ _ h₃ h₂
  have v : G (z.1,T z) = (1-u*A z)*G z := by
    rw [sub_eq_iff_eq_add.mp e']
    unfold T
    ring
  change ‖G (z.1,T z)‖ ≤ _
  rw [v,norm_mul]
  exact mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)
end Path

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointRoots
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
variable {k A : Type u} [NontriviallyNormedField k] [CompleteSpace k] [LocallyCompactSpace k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
open Filter Topology
variable {ι : Type v} {p : Ultrafilter ι}
namespace Series
variable [IsDedekindDomain A] {D : Series k A} {s n m q b r : ℕ}

namespace Path
variable (R : D.Path) {l : Filter ι} [l.NeBot] {a : A} {v : ι → A}
    {x : k} {P Q : A →ₐ[k] k} {S : Finset (A →ₐ[k] k)}

theorem pair (hp : P ∈ R.image) : P D.t ∈ R.U ∧ R.P (P D.t) = P := by
  obtain ⟨x,hx,rfl⟩ := hp
  rw [R.coord _ hx]
  exact ⟨hx,rfl⟩

theorem separates (hp : P ∈ R.image) (hq : Q ∈ R.image)
    (he : P D.t = Q D.t) : P = Q :=
  (R.pair hp).2.symm.trans ((congrArg R.P he).trans (R.pair hq).2)

theorem eval_on (hx : x ∈ R.U) (hv : ∀ᶠ i in l, v i ∈ D.V s) (h : Arrives k l v a)
    {t : ι → k} (e : Tendsto t l (𝓝 x)) :
    Tendsto (fun i ↦ R.P (t i) (v i)) l (𝓝 (R.P x a)) := by
  obtain ⟨b,g,_,hb⟩ := coordinates (D.V s)
  have c : Tendsto (fun i j ↦ g j (v i)) l (𝓝 (fun j ↦ g j a)) :=
    tendsto_pi_nhds.mpr fun j ↦ h (g j)
  have d := (R.val_cont b hx (p:=fun j ↦ g j a)).tendsto.comp (c.prodMk_nhds e)
  unfold val at d
  rw [hb _ (h.mem hv)] at d
  exact d.congr' (hv.mono fun i hi ↦ congrArg (R.P (t i)) (hb _ hi))

theorem preserve (hx : x ∈ R.U) (hv : ∀ᶠ i in l, v i ∈ D.V s) (h : Arrives k l v a)
    (hz : R.P x a = 0) (hd : R.diff x a ≠ 0) {T : Set k} (ht : T ∈ 𝓝 x) :
    ∀ᶠ i in l, ∃ y ∈ T, y ∈ R.U ∧ R.P y (v i) = 0 := by
  obtain ⟨b,g,_,hb⟩ := coordinates (D.V s)
  have c : Tendsto (fun i j ↦ g j (v i)) l (𝓝 (fun j ↦ g j a)) :=
    tendsto_pi_nhds.mpr fun j ↦ h (g j)
  have d := R.near_root b hx (p:=fun j ↦ g j a)
    (by simpa [val,hb _ (h.mem hv)] using hz) (by simpa [hb _ (h.mem hv)] using hd) ht
  filter_upwards [hv,c.eventually d] with i hi e
  obtain ⟨y,hy,hu,hz'⟩ := e
  exact ⟨y,hy,hu,by simpa [val,hb _ hi] using hz'⟩

theorem roots (hv : ∀ᶠ i in l, v i ∈ D.V s) (h : Arrives k l v a)
    (im : ∀ P ∈ S, P ∈ R.image) (hz : ∀ P ∈ S, P a = 0)
    (simple : ∀ P ∈ S, a ∉ functional P * functional P)
    {F : ι → (A →ₐ[k] k) → Prop}
    (aux : ∀ P ∈ S, ∀ᶠ z in l ×ˢ 𝓝 (P D.t), F z.1 (R.P z.2)) :
    ∀ᶠ i in l, ∃ T : Finset (A →ₐ[k] k), T.card = S.card ∧ (∀ P ∈ T, P ∈ R.image) ∧
      (∀ P ∈ T, P (v i) = 0) ∧ ∀ P ∈ T, F i P := by
  let Z := (fun P : A →ₐ[k] k ↦ P D.t) '' (S : Set (A →ₐ[k] k))
  have z : Z.Finite := S.finite_toSet.image _
  obtain ⟨U,ho,dis⟩ := z.t2_separation
  have G (P : S) : ∀ᶠ i in l, ∃ y ∈ U (P.val D.t),
      y ∈ R.U ∧ R.P y (v i) = 0 ∧ F i (R.P y) := by
    obtain ⟨hx,e⟩ := R.pair (im P.val P.property)
    obtain ⟨H,hH,W,hW,he⟩ := mem_prod_iff.mp (aux P.val P.property)
    have t := R.preserve hx hv h (by rw [e]; exact hz _ P.property)
      (R.diff_ne hx (by rw [e]; exact hz _ P.property) (by rw [e]; exact simple _ P.property))
      (inter_mem ((ho (P.val D.t)).2.mem_nhds (ho _).1) hW)
    filter_upwards [hH,t] with i hi hi'
    obtain ⟨y,⟨hy,hw⟩,hu,hz'⟩ := hi'
    exact ⟨_,hy,hu,hz',he (a:=(i,y)) ⟨hi,hw⟩⟩
  filter_upwards [eventually_all.mpr G] with i hi
  choose y hy hu hvv hf using hi
  have inj : Injective (fun P ↦ R.P (y P)) := by
    intro P Q e
    have ey := R.inj (hu _) (hu _) e
    apply Subtype.ext
    apply R.separates (im _ P.property) (im _ Q.property)
    by_contra bad
    have d := dis (show P.val D.t ∈ Z from ⟨_,P.property,rfl⟩)
      (show Q.val D.t ∈ Z from ⟨_,Q.property,rfl⟩) bad
    exact Set.disjoint_left.mp d (hy P) (ey.symm ▸ hy Q)
  refine ⟨univ.image (fun P ↦ R.P (y P)),by rw [card_image_of_injective _ inj,card_univ,
    Fintype.card_coe],?_,?_,?_⟩
  · intro P hP
    obtain ⟨Q,_,rfl⟩ := mem_image.mp hP
    exact ⟨_,hu Q,rfl⟩
  · intro P hP
    obtain ⟨Q,_,rfl⟩ := mem_image.mp hP
    exact hvv Q
  · intro P hP
    obtain ⟨Q,_,rfl⟩ := mem_image.mp hP
    exact hf Q

#print axioms roots
end Path

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointTensor
section





open scoped TensorProduct nonZeroDivisors

noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
variable {k E F A B C : Type u} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
    [CommRing A] [CommRing B] [CommRing C]

attribute [local instance] IsArtinianRing.fieldOfSubtypeIsMaximal

theorem reduced_factor [IsArtinianRing A] [IsReduced A] (x : A) :
    ∃ y : A, x * (x*y) = x := by
  let e := IsArtinianRing.equivPi A
  refine ⟨e.symm (fun i ↦ (e x i)⁻¹),e.injective ?_⟩
  rw [map_mul,map_mul,e.apply_symm_apply]
  ext i
  simp only [Pi.mul_apply]
  by_cases h : e x i = 0
  · simp [h]
  rw [mul_inv_cancel₀ h,mul_one]

theorem tensor_factor [FiniteDimensional k E] [Algebra.IsSeparable k E] (x : F ⊗[k] E) :
    ∃ y, x*(x*y) = x := by
  haveI : Algebra.FormallyUnramified k E :=
    (Algebra.FormallyUnramified.iff_isSeparable k E).mpr inferInstance
  haveI : IsReduced (F ⊗[k] E) :=
    Algebra.FormallyUnramified.isReduced_of_field F _
  haveI : IsArtinianRing (F ⊗[k] E) := isArtinian_of_tower F inferInstance
  exact reduced_factor x

theorem local_image [IsLocalRing C] [FiniteDimensional k E] [Algebra.IsSeparable k E]
    (f : F ⊗[k] E →+* C) (x : F ⊗[k] E) (h : ¬ IsUnit (f x)) : f x = 0 := by
  obtain ⟨y,hy⟩ := tensor_factor x
  have u := (IsLocalRing.isUnit_or_isUnit_one_sub_self (f x * f y)).resolve_left
    (fun e ↦ h (isUnit_of_mul_isUnit_left e))
  have e : f x * (1-f x*f y) = 0 := by
    rw [mul_sub,mul_one,← map_mul,← map_mul,hy,sub_self]
  exact u.mul_left_eq_zero.mp e

theorem compositum [FiniteDimensional k E] [Algebra.IsSeparable k E]
    (i : F →+* C) (j : E →+* C)
    (eq : i.comp (algebraMap k F) = j.comp (algebraMap k E)) :
    ∃ f : F ⊗[k] E →+* C, (∀ x : F, i x ∈ f.range) ∧ ∀ y : E, j y ∈ f.range := by
  letI : Algebra k C := (i.comp (algebraMap k F)).toAlgebra
  let a : F →ₐ[k] C := ⟨i,fun _ ↦ rfl⟩
  let b : E →ₐ[k] C := ⟨j,fun x ↦ DFunLike.congr_fun eq.symm x⟩
  let f := Algebra.TensorProduct.productMap a b
  refine ⟨f.toRingHom,fun x ↦ ⟨x ⊗ₜ[k] 1,?_⟩,fun y ↦ ⟨1 ⊗ₜ[k] y,?_⟩⟩
  · change a x * b 1 = _
    rw [map_one,mul_one]
    rfl
  · change a 1 * b y = _
    rw [map_one,one_mul]
    rfl

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointDVR
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
variable {k E F A B C : Type u} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
    [CommRing A] [CommRing B] [CommRing C]

open IsLocalRing
variable {Q : Ideal B} [Q.IsPrime]
theorem principal_comap [IsDedekindDomain A] (f : A →+* B) (Q : Ideal B) [Q.IsPrime] :
    ((Q.comap f).map ((algebraMap B (Localization.AtPrime Q)).comp f)).IsPrincipal := by
  let P := Q.comap f
  let g := Localization.localRingHom P Q f rfl
  have e : (algebraMap B (Localization.AtPrime Q)).comp f =
      g.comp (algebraMap A (Localization.AtPrime P)) :=
    RingHom.ext fun x ↦ (Localization.localRingHom_to_map P Q f rfl x).symm
  rw [e,← Ideal.map_map,Localization.AtPrime.map_eq_maximalIdeal]
  obtain ⟨a,h⟩ := (maximalIdeal_isPrincipal_of_isDedekindDomain
    (Localization.AtPrime P)).principal
  refine ⟨g a,?_⟩
  change Ideal.map g (maximalIdeal (Localization.AtPrime P)) = Ideal.span _
  change maximalIdeal (Localization.AtPrime P) = Ideal.span _ at h
  rw [h,Ideal.map_span,Set.image_singleton]

variable [IsDomain B] [IsNoetherianRing B]

theorem local_dvr [IsDedekindDomain A] (f : A →+* B) (hQ : Q ≠ ⊥)
    (reduce : ∀ (C : Type u) [CommRing C] [IsLocalRing C], ∀ v : B →+* C,
      (∀ b, IsUnit (v b) ↔ b ∉ Q) → (∀ a, f a ∈ Q → v (f a) = 0) →
      ∀ b ∈ Q, v b = 0) :
    IsDiscreteValuationRing (Localization.AtPrime Q) := by
  let L := Localization.AtPrime Q
  let i := algebraMap B L
  let J := (Q.comap f).map (i.comp f)
  have le : J ≤ maximalIdeal L := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L Q _).mpr hx
  have ne : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal L).ne_top le
  haveI : Nontrivial (L ⧸ J) := by
    exact ⟨Ideal.Quotient.mk J 1,0,fun e ↦ ne ((Ideal.eq_top_iff_one J).mpr
      (Ideal.Quotient.eq_zero_iff_mem.mp e))⟩
  haveI : IsLocalRing (L ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  haveI : IsLocalHom (Ideal.Quotient.mk J) :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let v := (Ideal.Quotient.mk J).comp i
  have unit (b) : IsUnit (v b) ↔ b ∉ Q :=
    (isUnit_map_iff (Ideal.Quotient.mk J) _).trans
      (IsLocalization.AtPrime.isUnit_to_map_iff L Q b)
  have h (a) (ha : f a ∈ Q) : v (f a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (i.comp f) ha)
  have eq : maximalIdeal L = J := by
    apply le_antisymm _ le
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_le_iff_le_comap.mpr fun b hb ↦
      show i b ∈ J from Ideal.Quotient.eq_zero_iff_mem.mp (reduce _ v unit h b hb)
  have nf : ¬IsField L := by
    intro hf
    obtain ⟨b,hb,hb'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
    have h₁ := (IsLocalization.AtPrime.to_map_mem_maximal_iff L Q b).mpr hb
    rw [isField_iff_maximalIdeal_eq.mp hf,Ideal.mem_bot] at h₁
    exact hb' ((IsLocalization.injective L Q.primeCompl_le_nonZeroDivisors)
      (h₁.trans (map_zero _).symm))
  haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  exact ((IsDiscreteValuationRing.TFAE L nf).out 0 4).mpr
    (eq.symm ▸ (show J.IsPrincipal from principal_comap f Q))

#print axioms local_dvr

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointResidue
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
variable {k E F A B C : Type u} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
    [CommRing A] [CommRing B] [CommRing C]

theorem via_residue {P : Ideal A} [P.IsPrime]
    (g : A →+* C) (h : ∀ x, IsUnit (g x) ↔ x ∉ P) (z : ∀ x ∈ P, g x = 0) :
    ∃ (F : Type u) (_ : Field F) (φ : A →+* F) (u : F →+* C), ∀ x, u (φ x) = g x := by
  let K := FractionRing (A ⧸ P)
  let v := Ideal.Quotient.lift P g z
  have unit (y : (A ⧸ P)⁰) : IsUnit (v y.val) := by
    obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective y.val
    rw [← hx,show v (Ideal.Quotient.mk P x) = _ from Ideal.Quotient.lift_mk P g z,h]
    exact fun e ↦ nonZeroDivisors.ne_zero y.property (hx.symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr e))
  refine ⟨K,inferInstance,(algebraMap (A ⧸ P) K).comp (Ideal.Quotient.mk P),
    IsLocalization.lift unit,fun x ↦ ?_⟩
  rw [RingHom.comp_apply,IsLocalization.lift_eq]
  exact Ideal.Quotient.lift_mk P g z

theorem tensor_in (f : B →+* C) (u : A →+* B) (v : F →+* B)
    (gen : ∀ T : Subring B, (∀ x, u x ∈ T) → (∀ y, v y ∈ T) → T = ⊤)
    {S : Subring C} (hu : ∀ x, f (u x) ∈ S) (hv : ∀ y, f (v y) ∈ S) :
    ∀ z, f z ∈ S := by
  have h : S.comap f = ⊤ := gen _ hu hv
  exact fun z ↦ show z ∈ S.comap f from h.symm ▸ Subring.mem_top _

abbrev Generates (u : A →+* B) (v : F →+* B) :=
  ∀ T : Subring B, (∀ x, u x ∈ T) → (∀ y, v y ∈ T) → T = ⊤

theorem tensor_generates [Algebra k A] :
    Generates (Algebra.TensorProduct.includeRight : A →ₐ[k] F ⊗[k] A).toRingHom
      (algebraMap F (F ⊗[k] A)) := by
  intro T hu hv
  apply eq_top_iff.mpr
  intro z hz
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add _ _ h h' => exact add_mem h h'
  | tmul a b =>
    have h : a ⊗ₜ[k] (1:A) * (1:F) ⊗ₜ[k] b ∈ T := mul_mem (hv a) (hu b)
    simpa using h

theorem special_dvr [CharZero k] [Algebra k A] [IsDedekindDomain A]
    [IsDomain B] [IsNoetherianRing B] (D : Series k A)
    (u : A →+* B) (v : F →+* B) (gen : Generates u v)
    (eq : u.comp (algebraMap k A) = v.comp (algebraMap k F))
    {Q : Ideal B} [Q.IsPrime] (ne : Q ≠ ⊥) (h : Q.comap u ≠ ⊥) :
    IsDiscreteValuationRing (Localization.AtPrime Q) := by
  apply local_dvr u ne
  intro C _ _ w units zero z hz
  let P := Q.comap u
  haveI : P.IsMaximal := (show P.IsPrime from inferInstance).isMaximal h
  letI := Ideal.Quotient.field P
  haveI : FiniteDimensional k (A ⧸ P) := D.quotient_finite h
  let j : A ⧸ P →+* C := Ideal.Quotient.lift P (w.comp u) zero
  have e : (w.comp v).comp (algebraMap k F) = j.comp (algebraMap k (A ⧸ P)) := by
    apply RingHom.ext
    intro a
    change w (v (algebraMap k F a)) = j (Ideal.Quotient.mk _ (algebraMap k A a))
    rw [show v (algebraMap k F a) = u (algebraMap k A a) from DFunLike.congr_fun eq.symm a]
    exact (Ideal.Quotient.lift_mk P (w.comp u) zero).symm
  obtain ⟨f,h₁,h₂⟩ := compositum _ _ e
  obtain ⟨x,hx⟩ := tensor_in w u v gen (S:=f.range)
    (fun a ↦ h₂ (Ideal.Quotient.mk _ a)) h₁ z
  rw [← hx]
  apply local_image
  rw [hx,units]
  exact not_not.mpr hz

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointGeneric
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
variable {k E F A B C : Type u} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
    [CommRing A] [CommRing B] [CommRing C]

omit [Algebra k F] in
theorem generic_dvr [CharZero k] [FiniteDimensional k E] [IsDomain A]
    [Algebra A E] [IsFractionRing A E] [IsDomain B] [IsNoetherianRing B]
    {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDedekindDomain S]
    [Algebra R k] [IsFractionRing R k]
    (f : R →+* A) (g : R →+* S) (u : A →+* B) (v : F →+* B)
    (w : S →+* B) (c : F →+* S) (gen : Generates u v)
    (e₁ : (algebraMap k E).comp (algebraMap R k) = (algebraMap A E).comp f)
    (e₂ : w.comp g = u.comp f) (e₃ : w.comp c = v)
    {Q : Ideal B} [Q.IsPrime] (ne : Q ≠ ⊥) (h : Q.comap u = ⊥) :
    IsDiscreteValuationRing (Localization.AtPrime Q) := by
  apply local_dvr w ne
  intro C _ _ t units zero z hz
  have un (a) : IsUnit (t (u a)) ↔ a ≠ 0 := by
    rw [units,← Ideal.mem_comap,h,Ideal.mem_bot]
  have un' (a : A⁰) : IsUnit ((t.comp u) a.val) :=
    (un a.val).mpr (nonZeroDivisors.ne_zero a.property)
  let j : E →+* C := IsLocalization.lift un'
  have hj (a : A) : j (algebraMap A E a) = t (u a) := IsLocalization.lift_eq un' _
  obtain ⟨L,_,φ,β,he⟩ := via_residue (P:=Q.comap w) (t.comp w)
    (fun x ↦ units (w x)) zero
  have rel (r : R) :
      β ((φ.comp g) r) = j (algebraMap k E (algebraMap R k r)) := by
    rw [RingHom.comp_apply,he,RingHom.comp_apply,
        ← RingHom.comp_apply w g,e₂,RingHom.comp_apply,
        ← RingHom.comp_apply (algebraMap k E),e₁,RingHom.comp_apply,hj]
  have inj : Injective (φ.comp g) :=
    (show Injective (β ∘ (φ.comp g)) by
      rw [show β ∘ (φ.comp g) =
          j ∘ (algebraMap k E) ∘ (algebraMap R k) from funext rel]
      exact j.injective.comp ((algebraMap k E).injective.comp (IsFractionRing.injective _ _))).of_comp
  let i : k →+* L := IsFractionRing.lift inj
  letI : Algebra k L := i.toAlgebra
  have comm : β.comp (algebraMap k L) = j.comp (algebraMap k E) := by
    apply IsLocalization.ringHom_ext R⁰
    apply RingHom.ext
    intro r
    change β (i (algebraMap R k r)) = _
    rw [show i (algebraMap R k r) = (φ.comp g) r from IsFractionRing.lift_algebraMap _ _]
    exact rel r
  obtain ⟨p,hL,hE⟩ := compositum β j comm
  have hu (x : A) : t (u x) ∈ p.range := by rw [← hj]; exact hE _
  have hv (x : F) : t (v x) ∈ p.range := by
    rw [← e₃,RingHom.comp_apply]
    have e : β (φ (c x)) = t (w (c x)) := he _
    rw [← e]
    exact hL _
  obtain ⟨x,hx⟩ := tensor_in t u v gen hu hv z
  rw [← hx]
  apply local_image
  rw [hx,units]
  exact not_not.mpr hz

#print axioms generic_dvr

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointDedekind
section




noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
variable {k E F A B C : Type u} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
    [CommRing A] [CommRing B] [CommRing C]

open Polynomial

theorem base_dedekind (k : Type u) [Field k] [CharZero k]
    (F : Type u) [Field F] [Algebra k F]
    {A : Type u} [CommRing A] [Algebra k A] [IsDedekindDomain A]
    [Algebra.FiniteType k A] [IsDomain (F ⊗[k] A)]
    (D : Series k A) (K E : Type u) [Field K] [CharZero K] [Field E]
    [Algebra k[X] K] [IsFractionRing k[X] K]
    [Algebra A E] [IsFractionRing A E] [Algebra K E] [FiniteDimensional K E]
    (e : (algebraMap K E).comp (algebraMap k[X] K) =
      (algebraMap A E).comp D.atT.toRingHom) :
    IsDedekindDomain (F ⊗[k] A) := by
  let B := F ⊗[k] A
  let u : A →+* B := (Algebra.TensorProduct.includeRight : A →ₐ[k] B).toRingHom
  let v := algebraMap F B
  let w := (aeval (R:=F) (u D.t)).toRingHom
  have gen : Generates u v := tensor_generates
  have h : u.comp (algebraMap k A) = v.comp (algebraMap k F) :=
    RingHom.ext fun a ↦
      ((Algebra.TensorProduct.includeRight : A →ₐ[k] B).commutes a).trans
        (IsScalarTower.algebraMap_apply k F B a)
  have h₁ : w.comp (mapRingHom (algebraMap k F)) = u.comp D.atT.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply,map_C,AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,w,Series.atT,aeval_C]
      change (aeval (R:=F) (u D.t)) ((Polynomial.C r).map (algebraMap k F)) = _
      rw [map_C,aeval_C]
      exact DFunLike.congr_fun h.symm r
    · simp [w,Series.atT]
  have h₂ : w.comp (Polynomial.C : F →+* F[X]) = v := RingHom.ext fun a ↦ aeval_C _ _
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing F B
  haveI : IsDedekindDomainDvr B := by
    refine {is_dvr_at_nonzero_prime := ?_}
    intro Q ne prime
    by_cases p : Q.comap u = ⊥
    · exact generic_dvr D.atT.toRingHom _ u v w Polynomial.C gen e h₁ h₂ ne p
    exact special_dvr D u v gen h ne p
  exact IsDedekindDomainDvr.isDedekindDomain B

#print axioms base_dedekind

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointReciprocal
section




noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
open Polynomial
variable {k K E A B : Type u} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

theorem reciprocal_polynomial {t u : K} (tu : t*u = 1) (P : k[X]) {n : ℕ}
    (h : P.natDegree ≤ n) :
    ∃ Q : k[X], Q.natDegree ≤ n ∧ aeval u Q = aeval t P * u^n := by
  refine ⟨∑ i ∈ range (P.natDegree+1), Polynomial.C (P.coeff i) * X^(n-i),
    natDegree_sum_le_of_forall_le _ _ (fun i _ ↦ (natDegree_C_mul_X_pow_le _ _).trans
      (Nat.sub_le _ _)),?_⟩
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [map_sum,map_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  have le := (Nat.le_of_lt_succ (mem_range.mp hi)).trans h
  simp only [map_mul, map_pow, aeval_X, aeval_C]
  rw [mul_assoc,show t^i * u^n = u^(n-i) from ?_]
  calc
    t^i * u^n = t^i * (u^i * u^(n-i)) := by rw [← pow_add, Nat.add_sub_of_le le]
    _ = _ := by rw [← mul_assoc, ← mul_pow, tu, one_pow, one_mul]

theorem disjoint_polynomial {t u : K} (tu : t*u = 1)
    (inj : Injective (aeval (R:=k) t)) {P Q : k[X]} {d : ℕ} (pos : 0 < d)
    (eq : t^d * aeval t P = aeval u Q) : P = 0 := by
  obtain ⟨R,hr,er⟩ := reciprocal_polynomial (mul_comm _ _ |>.trans tu) Q le_rfl
  have e : X^d * P * X^Q.natDegree = R := by
    apply inj
    rw [map_mul,map_mul,map_pow,map_pow,aeval_X,eq,er]
  by_contra ne
  rw [← e,natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) ne)
    (pow_ne_zero _ X_ne_zero),natDegree_mul (pow_ne_zero _ X_ne_zero) ne,
    natDegree_X_pow,natDegree_X_pow] at hr
  omega

theorem reciprocal_fraction (k : Type u) [Field k] (K : Type u) [Field K]
    [Algebra k K] [Algebra k[X] K] [IsFractionRing k[X] K]
    [IsScalarTower k k[X] K] :
    letI := (aeval (R:=k) (algebraMap k[X] K X)⁻¹).toRingHom.toAlgebra
    IsFractionRing k[X] K := by
  let t := algebraMap k[X] K X
  have a : (aeval (R:=k) t).toRingHom = algebraMap k[X] K := by
    apply Polynomial.ringHom_ext
    · intro x
      exact (aeval_C t x).trans (IsScalarTower.algebraMap_apply k k[X] K x)
    · exact aeval_X _
  have tr : Transcendental k t := by
    rw [transcendental_iff_injective]
    change Injective ((aeval (R:=k) t).toRingHom)
    rw [a]
    exact IsFractionRing.injective _ _
  have tr' : Transcendental k t⁻¹ := fun h ↦ tr (IsAlgebraic.inv_iff.mp h)
  have tu := mul_inv_cancel₀ (show t ≠ 0 from
    (map_ne_zero_iff _ (IsFractionRing.injective k[X] K)).mpr X_ne_zero)
  have surj : ∀ x : K, ∃ P Q : k[X], x = aeval t⁻¹ P / aeval t⁻¹ Q := by
    intro x
    obtain ⟨P,Q,_,rfl⟩ := IsFractionRing.div_surjective (A:=k[X]) x
    obtain ⟨R,_,hr⟩ := reciprocal_polynomial tu P (le_max_left _ Q.natDegree)
    obtain ⟨S,_,hs⟩ := reciprocal_polynomial tu Q (le_max_right P.natDegree _)
    refine ⟨R,S,?_⟩
    rw [hr,hs,mul_div_mul_right _ _ (pow_ne_zero _ (right_ne_zero_of_mul_eq_one tu)),← a]
    rfl
  letI := (aeval (R:=k) t⁻¹).toRingHom.toAlgebra
  haveI : FaithfulSMul k[X] K :=
    (faithfulSMul_iff_algebraMap_injective k[X] K).mpr
      (transcendental_iff_injective.mp tr')
  exact IsFractionRing.of_field k[X] K surj

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointScale
section




noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
open Polynomial
variable {k K E A B : Type u} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

def integralAt (k : Type u) [Field k] [Algebra k E] (t x : E) : Prop :=
  ∃ p : k[X][X], p.Monic ∧ p.eval₂ (aeval t).toRingHom x = 0

theorem integralAt_iff [Algebra k[X] E] [IsScalarTower k k[X] E] (x : E) :
    integralAt k (algebraMap k[X] E X) x ↔ IsIntegral k[X] x := by
  have ht : (aeval (R:=k) (algebraMap k[X] E X)).toRingHom = algebraMap k[X] E := by
    apply Polynomial.ringHom_ext
    · intro y
      exact (aeval_C _ y).trans (IsScalarTower.algebraMap_apply k k[X] E y)
    · exact aeval_X _
  unfold integralAt
  rw [ht]
  rfl

theorem reciprocal_integral {x t u : E} (tu : t*u = 1)
    (h : integralAt k t x) : ∃ n : ℕ, integralAt k u (x*u^n) := by
  obtain ⟨p,hp,hx⟩ := h
  let n := (range p.natDegree).sup fun i ↦ (p.coeff i).natDegree
  let q := p.map (aeval t).toRingHom
  have hq : q.Monic := hp.map _
  have dq : q.natDegree = p.natDegree := hp.natDegree_map _
  have hqu : (q.scaleRoots (u^n)) ∈ lifts (aeval (R:=k) u).toRingHom := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i q.natDegree with lt|rfl|gt
    · rw [dq] at lt
      have deg : (p.coeff i).natDegree ≤ n * (q.natDegree-i) := by
        rw [dq]
        exact le_trans (le_sup (f:=fun j ↦ (p.coeff j).natDegree) (mem_range.mpr lt))
          (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt lt))
      obtain ⟨R,_,hR⟩ := reciprocal_polynomial tu (p.coeff i) deg
      refine ⟨R,?_⟩
      conv_rhs => rw [show q.coeff i = aeval t (p.coeff i) from coeff_map _ _,← pow_mul]
      exact hR
    · exact ⟨1, by simp [hq.coeff_natDegree]⟩
    · exact ⟨0,by simp [coeff_eq_zero_of_natDegree_lt gt]⟩
  obtain ⟨r,er,_,mr⟩ := lifts_and_degree_eq_and_monic hqu ((monic_scaleRoots_iff _).mpr hq)
  refine ⟨n,r,mr,?_⟩
  have h₀ : eval₂ (RingHom.id E) x q = 0 :=
    (eval_map (aeval t).toRingHom x).trans hx
  rw [← eval_map,er,mul_comm]
  exact scaleRoots_eval₂_eq_zero (s:=u^n) _ h₀

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointSlices
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
open Polynomial
variable {k K E A B : Type u} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

theorem quotient_finite [Algebra k[X] A] [IsScalarTower k k[X] A]
    [Module.Finite k[X] A] :
    FiniteDimensional k (A ⧸ principal (algebraMap k[X] A X)) := by
  let I := principal (algebraMap k[X] A X)
  let q := Ideal.Quotient.mkₐ k I
  let p := evalRingHom (0 : k)
  haveI : RingHomSurjective p := ⟨fun x ↦ ⟨Polynomial.C x,eval_C⟩⟩
  have c : q.toRingHom.comp (algebraMap k[X] A) = (algebraMap k (A ⧸ I)).comp p := by
    apply Polynomial.ringHom_ext
    · intro x
      have ep : p (Polynomial.C x) = x := eval_C
      rw [RingHom.comp_apply,RingHom.comp_apply,ep]
      exact (congrArg q (IsScalarTower.algebraMap_apply k k[X] A x).symm).trans (q.commutes x)
    · have ep : p X = 0 := eval_X
      rw [RingHom.comp_apply,RingHom.comp_apply,ep,map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  let u : A →ₛₗ[p] (A ⧸ I) :=
    { q.toAddMonoidHom with
      map_smul' := fun r x ↦ by
        change q (r • x) = p r • q x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        exact congrArg (· * q x) (DFunLike.congr_fun c r) }
  exact Module.Finite.of_surjective u (Ideal.Quotient.mkₐ_surjective k I)

theorem slices_finite (t : A) [FiniteDimensional k (A ⧸ principal t)]
    (V : ℕ → Submodule k A)
    (sat : ∀ {a n}, t*a ∈ V (n+1) → a ∈ V n)
    (sep : ∀ {a}, t*a ∈ V 0 → a = 0) :
    ∀ n, FiniteDimensional k (V n) := by
  intro n
  induction n with
  | zero =>
    apply Module.Finite.iff_fg.mpr
    apply Submodule.fg_of_fg_map_of_fg_inf_ker (reduce k (principal t)) (IsNoetherian.noetherian _)
    rw [ker_reduce]
    have e : V 0 ⊓ (principal t).restrictScalars k = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hx.2
      have ha := sep hx.1
      simp [ha]
    rw [e]
    exact Submodule.fg_bot
  | succ n ih =>
    apply Module.Finite.iff_fg.mpr
    apply Submodule.fg_of_fg_map_of_fg_inf_ker (reduce k (principal t)) (IsNoetherian.noetherian _)
    rw [ker_reduce]
    let u := LinearMap.mul k A t
    have le : V (n+1) ⊓ (principal t).restrictScalars k ≤ (V n).map u := by
      intro x hx
      obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hx.2
      exact ⟨a,sat hx.1,rfl⟩
    exact Module.Finite.iff_fg.mp (FiniteDimensional.of_injective (Submodule.inclusion le)
      (Submodule.inclusion_injective le))

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointModel
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
open Polynomial
variable {k K E A B : Type u} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

variable [Algebra K E] [IsScalarTower k K E] [CharZero K] [FiniteDimensional K E]

structure Model (k K E A : Type u) [Field k] [Field K] [Field E] [CommRing A]
    [Algebra k K] [Algebra k E] [Algebra k A] [Algebra K E] (t : K) where
  T : A
  i : A →ₐ[k] E
  inj : Injective i
  coord : i T = algebraMap K E t
  mem : ∀ x, (∃ a, i a = x) ↔ integralAt k (algebraMap K E t) x
  norm : ∀ a, ∃ P : k[X], aeval t P = Algebra.norm K (i a)
  [ded : IsDedekindDomain A]
  [finite : Algebra.FiniteType k A]
  [quot : FiniteDimensional k (A ⧸ principal T)]
  fracBase : letI := (aeval (R:=k) t).toRingHom.toAlgebra
             IsFractionRing k[X] K
  frac : letI := i.toRingHom.toAlgebra
         IsFractionRing A E


theorem eval_alg [Algebra k[X] K] [IsScalarTower k k[X] K] :
    (aeval (R:=k) (algebraMap k[X] K X)).toRingHom = algebraMap k[X] K := by
  apply Polynomial.ringHom_ext
  · intro y
    exact (aeval_C _ y).trans (IsScalarTower.algebraMap_apply k k[X] K y)
  · exact aeval_X _

theorem use_frac {R L : Type u} [CommRing R] [Field L] [Algebra R L]
    [IsFractionRing R L] {i : R →+* L} (h : i = algebraMap R L) :
    letI := i.toAlgebra
    IsFractionRing R L := by
  let f := algebraMap R L
  have hf : Injective f := IsFractionRing.injective R L
  have hs : ∀ z : L, ∃ a b : R, z = f a / f b := fun z ↦ by
    obtain ⟨a,b,_,e⟩ := IsFractionRing.div_surjective (A:=R) z
    exact ⟨a,b,e.symm⟩
  rw [h]
  letI := f.toAlgebra
  haveI : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr hf
  exact IsFractionRing.of_field R L hs

theorem exists_model (k K E : Type u) [Field k] [Field K] [Field E]
    [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    [CharZero K] [FiniteDimensional K E] [Algebra k[X] K]
    [IsScalarTower k k[X] K] [IsFractionRing k[X] K] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A),
      Nonempty (Model k K E A (algebraMap k[X] K X)) := by
  letI : Algebra k[X] E := Algebra.compHom E (algebraMap k[X] K)
  haveI : IsScalarTower k[X] K E := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower k k[X] E := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k K E,IsScalarTower.algebraMap_apply k k[X] K]
    rfl
  let A := integralClosure k[X] E
  letI : Algebra k A := Algebra.compHom A (algebraMap k k[X])
  haveI : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower k A E := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k k[X] E,IsScalarTower.algebraMap_apply k[X] A E]
    rfl
  haveI : Module.Finite k[X] A := IsIntegralClosure.finite k[X] K E A
  haveI : IsFractionRing A E := IsIntegralClosure.isFractionRing_of_finite_extension k[X] K E A
  haveI : Algebra.FiniteType k A :=
    Algebra.FiniteType.trans (inferInstanceAs (Algebra.FiniteType k k[X])) inferInstance
  let i := IsScalarTower.toAlgHom k A E
  refine ⟨A,inferInstance,inferInstance,⟨{
    T := algebraMap k[X] A X
    i := i
    inj := IsFractionRing.injective A E
    coord := (IsScalarTower.algebraMap_apply k[X] A E X).symm
    mem := ?_
    norm := ?_
    ded := IsIntegralClosure.isDedekindDomain k[X] K E A
    finite := inferInstance
    quot := quotient_finite
    fracBase := use_frac eval_alg
    frac := use_frac (show i.toRingHom = algebraMap A E from rfl)
  }⟩⟩
  · intro x
    change _ ↔ integralAt k (algebraMap k[X] E X) x
    rw [integralAt_iff]
    exact (IsIntegralClosure.isIntegral_iff (A:=A)).symm
  · intro a
    have hs : IsIntegral k[X] (i a) :=
      (IsIntegralClosure.isIntegral_iff (A:=A)).mpr ⟨a,rfl⟩
    obtain ⟨p,hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm K hs)
    exact ⟨p,(DFunLike.congr_fun eval_alg p).trans hp⟩

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end
