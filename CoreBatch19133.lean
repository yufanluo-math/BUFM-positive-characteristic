import CoreBatch19124
import Mathlib.Analysis.Normed.Group.Tannery


-- KMRecursion
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}

/-! # Commuting forward and backward shifts indexed by partitions -/
abbrev Grid (ι : Type u) := ι → ℕ
abbrev V (ι : Type u) := Grid ι → ℂ
abbrev Shift (ι : Type u) := AddMonoidAlgebra ℂ (Grid ι)

def mono (x : Grid ι) : Shift ι := AddMonoidAlgebra.single x 1

@[simp] lemma mono_zero : mono (0 : Grid ι) = 1 := rfl

lemma mono_add (x y : Grid ι) : mono (x+y) = mono x * mono y := by
  rw [mono,mono,mono,AddMonoidAlgebra.single_mul_single,one_mul]

def nextHom (ι : Type u) : Multiplicative (Grid ι) →* Module.End ℂ (V ι) where
  toFun m :=
    { toFun := fun f x ↦ f (x+m.toAdd)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by
    ext f x
    exact congrArg f (add_zero x)
  map_mul' x y := by
    ext f z
    exact congrArg f (add_assoc z x.toAdd y.toAdd).symm

theorem gridTsub (ι : Type u) : OrderedSub (Grid ι) where
  tsub_le_iff_right a b c := by simp only [Pi.le_def,Pi.sub_apply,Pi.add_apply,tsub_le_iff_right]
attribute [local instance] gridTsub

def lagHom (ι : Type u) : Multiplicative (Grid ι) →* Module.End ℂ (V ι) where
  toFun m :=
    { toFun := fun f x ↦ if m.toAdd ≤ x then f (x - m.toAdd) else 0
      map_add' := fun _ _ ↦ by funext x; simp only [Pi.add_apply]; split <;> simp
      map_smul' := fun _ _ ↦ by funext x; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp }
  map_one' := by
    ext f x
    change (if (0 : Grid ι) ≤ x then f (x - 0) else 0) = f x
    simp
  map_mul' x y := by
    ext f z
    change (if x.toAdd + y.toAdd ≤ z then f (z - (x.toAdd+y.toAdd)) else 0) =
      if x.toAdd ≤ z then (if y.toAdd ≤ z - x.toAdd then f (z - x.toAdd - y.toAdd) else 0)
      else 0
    by_cases h : x.toAdd ≤ z
    · rw [if_pos h,le_tsub_iff_left h,tsub_tsub]
    rw [if_neg h,if_neg (fun e ↦ h (le_trans le_self_add e))]

def front (ι : Type u) : Shift ι →ₐ[ℂ] Module.End ℂ (V ι) :=
  AddMonoidAlgebra.lift ℂ _ _ (nextHom ι)

def back (ι : Type u) : Shift ι →ₐ[ℂ] Module.End ℂ (V ι) :=
  AddMonoidAlgebra.lift ℂ _ _ (lagHom ι)

lemma front_apply (m : Grid ι) (f : V ι) (x : Grid ι) :
    front ι (mono m) f x = f (x+m) := by
  rw [front,mono,AddMonoidAlgebra.lift_single,one_smul]
  rfl

lemma back_apply (m : Grid ι) (f : V ι) (x : Grid ι) :
    back ι (mono m) f x = if m ≤ x then f (x-m) else 0 := by
  rw [back,mono,AddMonoidAlgebra.lift_single,one_smul]
  rfl

variable [DecidableEq ι]

def step (i : ι) : Grid ι := Pi.single i 1

def inc (s : Finset ι) : Grid ι := ∑ i ∈ s, step i

def T (i : ι) : Shift ι := mono (step i)

lemma inc_apply (s : Finset ι) (i : ι) : inc s i = if i ∈ s then 1 else 0 := by
  simp [inc,sum_apply,step,Pi.single_apply,eq_comm]

lemma mono_inc (s : Finset ι) : ∏ i ∈ s, T i = mono (inc s) := by
  induction s using Finset.induction_on with
  | empty => simp [inc]
  | @insert i s hi ih =>
    rw [prod_insert hi,ih,inc,inc,sum_insert hi,mono_add]
    rfl

lemma slot_power (i : ι) (n : ℕ) : T i ^ n = mono (Pi.single i n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,T,← mono_add,Pi.single_add]
    rfl

end BUFM.PositiveBG.Rankin.Chamber
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}

variable [Fintype ι] [DecidableEq ι]
section
variable {R : Type v} [CommRing R]

def es (a : ι → R) (k : ℕ) : R :=
  ∑ s ∈ powersetCard k (univ : Finset ι), ∏ i ∈ s, a i

lemma expand (a : ι → R) (x y : R) :
    ∏ i, (x * a i + y) =
      ∑ k ∈ range (Fintype.card ι + 1), x^k * y^(Fintype.card ι - k) * es a k := by
  rw [prod_add, sum_powerset,card_univ]
  apply sum_congr rfl
  intro k _
  rw [es,mul_sum]
  apply sum_congr rfl
  intro s hs
  obtain ⟨h,h'⟩ := mem_powersetCard.mp hs
  rw [prod_mul_distrib,prod_const,prod_const,card_sdiff h,card_univ,h']
  ring

lemma es_map [Algebra ℂ R] (a : ι → ℂ) (k : ℕ) :
    es (fun i ↦ algebraMap ℂ R (a i)) k = algebraMap ℂ R (es a k) := by
  simp only [es,map_sum,map_prod]

lemma linear_factors [Algebra ℂ R] (a : ι → ℂ) (x : R) :
    ∏ i, (1 - algebraMap ℂ R (a i) * x) =
      ∑ k ∈ range (Fintype.card ι + 1), ((-1 : ℂ)^k * es a k) • x^k := by
  have e (i : ι) : 1 - algebraMap ℂ R (a i) * x =
      -x * algebraMap ℂ R (a i) + 1 := by ring
  simp_rw [e]
  rw [expand]
  apply sum_congr rfl
  intro k _
  rw [es_map,Algebra.smul_def,map_mul,map_pow,map_neg,map_one,one_pow]
  ring

end

def Eigen (a : ι → ℂ) (f : V ι) : Prop :=
  ∀ k : ℕ, front ι (es T k) f = es a k • f

lemma cayley (i : ι) :
    ∑ k ∈ range (Fintype.card ι + 1),
      (-1 : ℂ)^k • (T i ^ (Fintype.card ι-k) * es T k) = 0 := by
  have e : ∏ j : ι, ((-1 : Shift ι) * T j + T i) = 0 :=
    prod_eq_zero (mem_univ i) (by simp)
  rw [expand] at e
  refine (sum_congr rfl ?_).trans e
  intro k _
  rw [Algebra.smul_def,map_pow,map_neg,map_one,mul_assoc]

lemma Eigen.recurrence {a : ι → ℂ} {f : V ι} (h : Eigen a f) (i : ι) (x : Grid ι) :
    ∑ k ∈ range (Fintype.card ι + 1),
      (-1:ℂ)^k * es a k * f (x + Pi.single i (Fintype.card ι-k)) = 0 := by
  have e := congrArg (fun p ↦ front ι p f x) (cayley i)
  simp only [map_zero,LinearMap.zero_apply,Pi.zero_apply,map_sum,LinearMap.sum_apply,
    sum_apply,map_smul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,map_mul,
    Module.End.mul_apply,h _,slot_power,front_apply] at e
  simpa only [mul_assoc] using e

def fiber (a : ι → ℂ) (i : ι) : Shift ι :=
  ∏ j, (1 - algebraMap ℂ (Shift ι) (a j) * T i)

def mask (a : ι → ℂ) : Shift ι := ∏ i : ι, fiber a i

end BUFM.PositiveBG.Rankin.Chamber
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}

attribute [local instance] gridTsub
variable [Fintype ι] [DecidableEq ι]
variable {a : ι → ℂ} {f : V ι}

lemma step_le_iff (i : ι) (x : Grid ι) (k : ℕ) : (Pi.single i k : Grid ι) ≤ x ↔ k ≤ x i := by
  constructor
  · intro h
    simpa using h i
  intro h j
  by_cases e : j = i
  · subst j; simpa using h
  simp [Pi.single_eq_of_ne e]

def shifted (f : V ι) (i : ι) (k : ℕ) (x : Grid ι) :=
  if k ≤ x i then f (x - Pi.single i k) else 0

lemma fiber_formula (a : ι → ℂ) (i : ι) (f : V ι) (x : Grid ι) :
    back ι (fiber a i) f x = ∑ k ∈ range (Fintype.card ι+1),
      (-1:ℂ)^k * es a k * shifted f i k x := by
  rw [fiber,linear_factors]
  simp only [map_sum,LinearMap.sum_apply,sum_apply,map_smul,LinearMap.smul_apply,
    Pi.smul_apply,smul_eq_mul,slot_power,back_apply,step_le_iff,shifted]

lemma Eigen.cut {i : ι} (h : Eigen a f) (x : Grid ι) (hx : Fintype.card ι ≤ x i) :
    back ι (fiber a i) f x = 0 := by
  rw [fiber_formula]
  refine (sum_congr rfl ?_).trans (h.recurrence i (x - Pi.single i (Fintype.card ι)))
  intro k hk
  have he : k ≤ Fintype.card ι := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [shifted,if_pos (he.trans hx)]
  congr 2
  funext j
  simp only [Pi.sub_apply,Pi.add_apply,Pi.single_apply]
  by_cases e : j = i
  · subst j; simp; omega
  simp [e]

def Narrow (i : ι) (f : V ι) := ∀ x, Fintype.card ι ≤ x i → f x = 0

lemma Narrow.move {i j : ι} (h : Narrow i f) (e : i ≠ j) :
    Narrow i (back ι (fiber a j) f) := by
  intro x hx
  rw [fiber_formula]
  refine sum_eq_zero fun k _ ↦ ?_
  have hn : f (x - Pi.single j k) = 0 := h _ (by simpa [Pi.single_eq_of_ne e])
  simp [shifted,hn]

lemma Narrow.prod {i : ι} (h : Narrow i f) (a : ι → ℂ) (s : Finset ι) (hs : i ∉ s) :
    Narrow i (back ι (∏ j ∈ s, fiber a j) f) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert j s hj ih =>
    rw [prod_insert hj,map_mul,Module.End.mul_apply]
    rw [mem_insert,not_or] at hs
    exact (ih hs.2).move hs.1

lemma Eigen.support {i : ι} (h : Eigen a f) (x : Grid ι) (hx : Fintype.card ι ≤ x i) :
    back ι (mask a) f x = 0 := by
  rw [mask,← prod_erase_mul _ _ (mem_univ i),map_mul,Module.End.mul_apply]
  exact Narrow.prod (f:=back ι (fiber a i) f) (fun _ e ↦ h.cut _ e) a
    (univ.erase i) (not_mem_erase _ _) x hx
end BUFM.PositiveBG.Rankin.Chamber
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}

variable [Fintype ι] [DecidableEq ι]
variable {a : ι → ℂ} {f g : V ι}

def sign (σ : Equiv.Perm ι) : ℂ := ((σ.sign : ℤ):ℂ)

lemma sign_sq (σ : Equiv.Perm ι) : sign σ * sign σ = 1 := by
  rcases Int.units_eq_one_or σ.sign with e|e <;> simp [sign,e]

def Anti (f : V ι) : Prop :=
  ∀ (σ : Equiv.Perm ι) (x : Grid ι), f (x ∘ σ) = sign σ * f x

lemma Anti.injective (h : Anti f) {x : Grid ι} (hx : f x ≠ 0) : Function.Injective x := by
  intro i j e
  by_contra he
  have eq : x ∘ Equiv.swap i j = x := by
    funext k
    by_cases h₁ : k = i
    · subst k; simp [e]
    by_cases h₂ : k = j
    · subst k; simp [e]
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hd := h (Equiv.swap i j) x
  rw [eq,sign,Equiv.Perm.sign_swap he] at hd
  simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul] at hd
  apply hx
  have ht : (2:ℂ) * f x = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hd
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

lemma fiber_cov (σ : Equiv.Perm ι) (e : ∀ x, f (x ∘ σ) = sign σ * g x)
    (a : ι → ℂ) (i : ι) (x : Grid ι) :
    back ι (fiber a i) f (x ∘ σ) = sign σ * back ι (fiber a (σ i)) g x := by
  rw [fiber_formula,fiber_formula,mul_sum]
  apply sum_congr rfl
  intro k _
  have he : (x ∘ σ) - (Pi.single i k : Grid ι) =
      (x - (Pi.single (σ i) k : Grid ι)) ∘ σ := by
    funext j
    simp only [Function.comp_apply,Pi.sub_apply,Pi.single_apply,σ.apply_eq_iff_eq]
  rw [shifted,shifted,Function.comp_apply,he,e]
  split <;> ring

lemma set_cov (σ : Equiv.Perm ι) (h : Anti f) (a : ι → ℂ) (s : Finset ι) (x : Grid ι) :
    back ι (∏ i ∈ s, fiber a i) f (x ∘ σ) =
      sign σ * back ι (∏ i ∈ s.map σ.toEmbedding, fiber a i) f x := by
  induction s using Finset.induction_on generalizing x with
  | empty => simpa using h σ x
  | @insert i s hi ih =>
    have hn : σ.toEmbedding i ∉ s.map σ.toEmbedding := by simpa
    rw [map_insert,prod_insert hi,prod_insert hn,map_mul,map_mul,Module.End.mul_apply,
      Module.End.mul_apply]
    exact fiber_cov _ ih _ _ _

lemma Anti.move (h : Anti f) (a : ι → ℂ) : Anti (back ι (mask a) f) := by
  intro σ x
  simpa only [mask,map_univ_equiv] using set_cov σ h a univ x

end BUFM.PositiveBG.Rankin.Chamber
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}

attribute [local instance] gridTsub
variable [Fintype ι] [DecidableEq ι]
variable {x y : Grid ι} {a : ι → ℂ} {f g : V ι}

def degree (x : Grid ι) := ∑ i, x i
def basal (n : ℕ) := ∑ i ∈ range n, i
def Stair (x : Grid ι) : Prop := Function.Injective x ∧ ∀ i, x i < Fintype.card ι

lemma Stair.equiv (h : Stair x) : ∃ σ : ι ≃ Fin (Fintype.card ι),
    ∀ i, x i = (σ i : ℕ) := by
  let u := fun i ↦ (⟨x i,h.2 i⟩ : Fin (Fintype.card ι))
  have hu : Function.Bijective u :=
    (Fintype.bijective_iff_injective_and_card u).mpr
      ⟨fun _ _ h' ↦ h.1 (congrArg Fin.val h'),(Fintype.card_fin _).symm⟩
  exact ⟨Equiv.ofBijective u hu,fun _ ↦ rfl⟩

lemma Stair.size (h : Stair x) : degree x = basal (Fintype.card ι) := by
  obtain ⟨σ,e⟩ := h.equiv
  rw [degree,basal,←Fin.sum_univ_eq_sum_range (fun x ↦ x)]
  exact Fintype.sum_equiv σ _ _ e

lemma Stair.minimal (h : Stair x) (hy : Function.Injective y) (e : y ≤ x) : y = x := by
  have he : Stair y := ⟨hy,fun i ↦ lt_of_le_of_lt (e i) (h.2 i)⟩
  exact funext fun i ↦ (sum_eq_sum_iff_of_le (fun i (_ : i ∈ (univ : Finset ι)) ↦ e i)).mp
    (he.size.trans h.size.symm) i (mem_univ i)

lemma Stair.cov (h : Stair x) (h' : Stair y) : ∃ σ : Equiv.Perm ι, x ∘ σ = y := by
  obtain ⟨σ,e⟩ := h.equiv
  obtain ⟨τ,d⟩ := h'.equiv
  refine ⟨τ.trans σ.symm,?_⟩
  funext i
  rw [Function.comp_apply,Equiv.trans_apply,e,d,Equiv.apply_symm_apply]

lemma Stair.low (h : Stair x) (hf : Anti f) {y : Grid ι} (hy : y ≤ x) (he : y ≠ x) :
    f y = 0 := by
  by_contra hn
  exact he (h.minimal (hf.injective hn) hy)

lemma Stair.pull (h : Stair x) (hf : Anti f) (a : ι → ℂ) (s : Finset ι)
    {y : Grid ι} (hy : y ≤ x) : back ι (∏ i ∈ s, fiber a i) f y = f y := by
  induction s using Finset.induction_on generalizing y with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,map_mul,Module.End.mul_apply,fiber_formula,sum_eq_single_of_mem 0
      (mem_range.mpr (Nat.succ_pos _))]
    · have he : es a 0 = 1 := by simp [es]
      simpa [shifted,he] using ih hy
    intro k _ hk
    rw [shifted]
    split
    next he =>
      have ht : y - Pi.single i k ≤ x := (tsub_le_self).trans hy
      have hn : y - Pi.single i k ≠ x := by
        intro e
        have hd := congrFun e i
        rw [Pi.sub_apply,Pi.single_eq_same] at hd
        have hp := Nat.pos_of_ne_zero hk
        exact (lt_of_lt_of_le (Nat.sub_lt (hp.trans_le he) hp) (hy i)).ne hd
      rw [ih ht,h.low hf ht hn,mul_zero]
    rw [mul_zero]

lemma Eigen.principal (h : Eigen a f) (ha : Anti f) (x : Grid ι) :
    back ι (mask a) f x = if Stair x then f x else 0 := by
  split
  next hx => exact hx.pull ha a univ le_rfl
  next hx =>
    by_contra he
    have hn := (ha.move a).injective he
    exact hx ⟨hn,fun i ↦ lt_of_not_ge (fun H ↦ he (h.support x H))⟩

end BUFM.PositiveBG.Rankin.Chamber
end


end


-- KMGraded
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

open PowerSeries
variable [Fintype ι] [DecidableEq ι]

def layer (ι : Type u) [Fintype ι] [DecidableEq ι] (d : ℕ) : Finset (Grid ι) :=
  (univ : Finset ι).piAntidiag d

lemma layer_mem {x : Grid ι} {d : ℕ} : x ∈ layer ι d ↔ degree x = d := by
  simp [layer,mem_piAntidiag,degree]

lemma degree_add (x y : Grid ι) : degree (x+y) = degree x + degree y := by
  simp [degree,sum_add_distrib]

def pairing : V ι →ₗ[ℂ] V ι →ₗ[ℂ] PowerSeries ℂ :=
  LinearMap.mk₂ ℂ (fun f g ↦ PowerSeries.mk (fun d ↦ ∑ x ∈ layer ι d, f x * g x))
    (by
      intro f g h
      apply PowerSeries.ext
      intro d
      simp only [coeff_mk,Pi.add_apply,map_add,add_mul,sum_add_distrib])
    (by
      intro c f g
      apply PowerSeries.ext
      intro d
      simp only [coeff_mk,Pi.smul_apply,map_smul,smul_eq_mul,mul_assoc,mul_sum])
    (by
      intro f g h
      apply PowerSeries.ext
      intro d
      simp only [coeff_mk,Pi.add_apply,map_add,mul_add,sum_add_distrib])
    (by
      intro c f g
      apply PowerSeries.ext
      intro d
      simp only [coeff_mk,Pi.smul_apply,map_smul,smul_eq_mul,mul_left_comm _ c,mul_sum])

lemma coeff_pairing (f g : V ι) (d : ℕ) :
    coeff ℂ d (pairing f g) = ∑ x ∈ layer ι d, f x * g x :=
  coeff_mk d (fun e ↦ ∑ x ∈ layer ι e, f x * g x)

lemma pair_mono (f g : V ι) (r : Grid ι) :
    pairing f (back ι (mono r) g) = X^(degree r) * pairing (front ι (mono r) f) g := by
  apply PowerSeries.ext
  intro d
  rw [coeff_X_pow_mul',coeff_pairing]
  simp only [back_apply,mul_ite,mul_zero,←sum_filter]
  by_cases h : degree r ≤ d
  · rw [if_pos h,coeff_pairing]
    symm
    refine sum_bij (fun y _ ↦ y+r) ?_ ?_ ?_ ?_
    · intro y hy
      refine mem_filter.mpr ⟨layer_mem.mpr ?_,le_add_self⟩
      rw [degree_add,layer_mem.mp hy,Nat.sub_add_cancel h]
    · exact fun _ _ _ _ e ↦ add_right_cancel e
    · intro x hx
      obtain ⟨hx,e⟩ := mem_filter.mp hx
      refine ⟨x-r,layer_mem.mpr ?_,tsub_add_cancel_of_le e⟩
      have H := layer_mem.mp hx
      rw [←tsub_add_cancel_of_le e,degree_add] at H
      exact Nat.eq_sub_of_add_eq H
    · intro y _
      rw [front_apply,add_tsub_cancel_right]
  rw [if_neg h]
  apply sum_eq_zero
  intro x hx
  obtain ⟨hx,e⟩ := mem_filter.mp hx
  have H := layer_mem.mp hx
  rw [←tsub_add_cancel_of_le e,degree_add] at H
  exact False.elim (h (H ▸ Nat.le_add_left _ _))

lemma degree_inc (s : Finset ι) : degree (inc s) = s.card := by
  simp [degree,inc_apply,sum_boole]

lemma pair_es (f g : V ι) (k : ℕ) :
    pairing f (back ι (es T k) g) = X^k * pairing (front ι (es T k) f) g := by
  simp only [es,mono_inc,map_sum,LinearMap.sum_apply,mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [pair_mono,degree_inc,(mem_powersetCard.mp hs).2]

end BUFM.PositiveBG.Rankin.Chamber
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

open PowerSeries
variable [Fintype ι] [DecidableEq ι]
variable {a : ι → ℂ} {f : V ι}

def block (ι : Type u) [Fintype ι] [DecidableEq ι] (b : ℂ) : Shift ι :=
  ∏ i, (1 - algebraMap ℂ (Shift ι) b * T i)

lemma block_eq (b : ℂ) : block ι b =
    ∑ k ∈ range (Fintype.card ι+1), (-b)^k • es (T : ι → Shift ι) k := by
  have e (i : ι) : 1 - algebraMap ℂ (Shift ι) b * T i =
      algebraMap ℂ (Shift ι) (-b) * T i + 1 := by rw [map_neg]; ring
  simp only [block,e]
  rw [expand]
  simp only [one_pow,mul_one,Algebra.smul_def,map_pow]

def factor (a b : ℂ) : PowerSeries ℂ := 1 - C ℂ (a*b) * X

lemma factor_eq (a : ι → ℂ) (b : ℂ) :
    ∏ i, factor (a i) b =
      ∑ k ∈ range (Fintype.card ι+1), ((-b)^k * es a k) • X^k := by
  have e (i : ι) : factor (a i) b =
      (C ℂ (-b) * X) * algebraMap ℂ (PowerSeries ℂ) (a i) + 1 := by
    change 1 - C ℂ (a i*b) * X = _ * C ℂ (a i) + 1
    rw [map_neg,map_mul]
    ring
  simp only [e]
  rw [expand]
  apply sum_congr rfl
  intro k _
  rw [one_pow,mul_one,mul_pow,es_map,PowerSeries.smul_eq_C_mul,map_mul,map_pow]
  change C ℂ (-b) ^ k * X ^ k * C ℂ (es a k) = _
  ring

lemma Eigen.one_factor (h : Eigen a f) (g : V ι) (b : ℂ) :
    pairing f (back ι (block ι b) g) =
      (∏ i, factor (a i) b) * pairing f g := by
  simp only [block_eq,factor_eq,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
    sum_mul,pair_es,h _]
  apply sum_congr rfl
  intro k _
  simp only [PowerSeries.smul_eq_C_mul,map_mul]
  ring

lemma Eigen.factors (h : Eigen a f) (g : V ι) {J : Type v} (b : J → ℂ) (s : Finset J) :
    pairing f (back ι (∏ j ∈ s, block ι (b j)) g) =
      (∏ j ∈ s, ∏ i, factor (a i) (b j)) * pairing f g := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj,prod_insert hj,map_mul,Module.End.mul_apply,h.one_factor,ih,mul_assoc]

def denominator (a b : ι → ℂ) := ∏ i, ∏ j, factor (a i) (b j)

theorem Eigen.remove (h : Eigen a f) (g : V ι) (b : ι → ℂ) :
    denominator a b * pairing f g = pairing f (back ι (mask b) g) := by
  have e : mask b = ∏ j, block ι (b j) := by unfold mask block fiber;rw [prod_comm]
  rw [e,h.factors,denominator,prod_comm (s:=univ) (t:=univ)]

end BUFM.PositiveBG.Rankin.Chamber
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

open PowerSeries
variable [Fintype ι] [DecidableEq ι]
variable {a b : ι → ℂ} {f g : V ι}

lemma Anti.orbit (hf : Anti f) (hg : Anti g) (x : Grid ι) (σ : Equiv.Perm ι) :
    f (x ∘ σ) * g (x ∘ σ) = f x * g x := by
  rw [hf σ,hg σ,mul_mul_mul_comm,sign_sq,one_mul]

lemma lower_face {δ : Grid ι} (hd : Stair δ) :
    (layer ι (basal (Fintype.card ι))).filter Stair =
      univ.image (fun σ : Equiv.Perm ι ↦ δ ∘ σ) := by
  ext x
  rw [mem_filter,layer_mem,mem_image]
  constructor
  · intro h
    obtain ⟨σ,rfl⟩ := hd.cov h.2
    exact ⟨σ,mem_univ _,rfl⟩
  rintro ⟨σ,_,rfl⟩
  have H : Stair (δ ∘ σ) := ⟨hd.1.comp σ.injective,fun i ↦ hd.2 _⟩
  exact ⟨H.size,H⟩

lemma leading (hf : Anti f) (hg : Anti g) {δ : Grid ι} (hd : Stair δ) (d : ℕ) :
    (∑ x ∈ (layer ι d).filter Stair, f x * g x) =
    if d = basal (Fintype.card ι) then
      ((Fintype.card ι).factorial : ℂ) * (f δ * g δ) else 0 := by
  split
  next h =>
    rw [h,lower_face hd,sum_image]
    · simp only [hf.orbit hg,sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]
    exact fun σ _ τ _ he ↦ Equiv.Perm.ext fun i ↦ hd.1 (congrFun he i)
  next h =>
    apply sum_eq_zero
    intro x hx
    obtain ⟨hx,hs⟩ := mem_filter.mp hx
    exact False.elim (h ((layer_mem.mp hx).symm.trans hs.size))

/-- Double Cauchy identity in shift form. There is no assumption of regularity
or nonzero coordinates on either root list, including repeated and padded roots. -/
theorem cauchy (hf : Anti f) (hg : Anti g) (ha : Eigen a f) (hb : Eigen b g)
    {δ : Grid ι} (hd : Stair δ) :
    denominator a b * pairing f g =
      monomial ℂ (basal (Fintype.card ι))
        (((Fintype.card ι).factorial : ℂ) * (f δ * g δ)) := by
  rw [ha.remove]
  apply PowerSeries.ext
  intro d
  rw [coeff_pairing,coeff_monomial]
  simp only [hb.principal hg,mul_ite,mul_zero,←sum_filter]
  exact leading hf hg hd d


end BUFM.PositiveBG.Rankin.Chamber
end

end


-- KMPieri
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

variable {n : ℕ} {x y : Grid (Fin n)}

lemma card_range (h : Function.Injective x) :
    (univ.image x).card = n := by rw [card_image_of_injective _ h,card_univ,Fintype.card_fin]

lemma sort_exists (h : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin n), StrictAnti (x ∘ σ) := by
  let s := univ.image x
  let f := s.orderEmbOfFin (card_range h)
  have hh (i : Fin n) : f i.rev ∈ univ.image x := orderEmbOfFin_mem _ _ _
  choose σ _ e using fun i ↦ mem_image.mp (hh i)
  have hs : StrictAnti (x ∘ σ) := by
    intro i j hij
    rw [Function.comp_apply,Function.comp_apply,e,e]
    exact f.strictMono (Fin.rev_lt_rev.mpr hij)
  have hb : Function.Bijective σ := (Fintype.bijective_iff_injective_and_card σ).mpr
    ⟨fun _ _ h ↦ hs.injective (congrArg x h),rfl⟩
  exact ⟨Equiv.ofBijective σ hb,hs⟩

lemma order_unique (h : StrictAnti x) (k : StrictAnti y)
    (e : univ.image x = univ.image y) : x = y := by
  have he (i : Fin n) : x i ∈ univ.image x := mem_image_of_mem x (mem_univ _)
  have he' (i : Fin n) : y i ∈ univ.image x := e.symm ▸ mem_image_of_mem y (mem_univ _)
  have H := orderEmbOfFin_unique (f:=x ∘ Fin.rev) (card_range h.injective)
    (fun i ↦ he _) (fun _ _ hij ↦ h (Fin.rev_lt_rev.mpr hij))
  have H' := orderEmbOfFin_unique (f:=y ∘ Fin.rev) (card_range h.injective)
    (fun i ↦ he' _) (fun _ _ hij ↦ k (Fin.rev_lt_rev.mpr hij))
  funext i
  simpa using congrFun (H.trans H'.symm) i.rev

lemma same_range (x : Grid (Fin n)) (σ : Equiv.Perm (Fin n)) :
    univ.image (x ∘ σ) = univ.image x := by
  ext k
  simp only [mem_image,mem_univ,true_and,Function.comp_apply]
  exact (σ.surjective.exists (p:=fun j ↦ x j = k)).symm

lemma reorder_eq {σ τ : Equiv.Perm (Fin n)} (h : StrictAnti x) (k : StrictAnti y)
    (e : x ∘ σ = y ∘ τ) : x = y ∧ σ = τ := by
  have he := order_unique h k ((same_range x σ).symm.trans
    ((congrArg (univ.image ·) e).trans (same_range y τ)))
  subst y
  exact ⟨rfl,Equiv.Perm.ext fun i ↦ h.injective (congrFun e i)⟩

def staircase (n : ℕ) : Grid (Fin n) := fun i ↦ i.rev.val

lemma stair (n : ℕ) : Stair (staircase n) := by
  refine ⟨fun i j e ↦ Fin.rev_involutive.injective (Fin.ext e),fun i ↦ ?_⟩
  rw [Fintype.card_fin];exact i.rev.isLt

lemma row_strict {l : Grid (Fin n)} (h : Antitone l) :
    StrictAnti (l + staircase n) :=
  fun _ _ he ↦ Nat.add_lt_add_of_le_of_lt (h he.le) (Fin.rev_lt_rev.mpr he)

lemma gap {f : Fin n → ℕ} (h : StrictMono f) (i j : Fin n) (he : i ≤ j) :
    f i + j.val ≤ f j + i.val := by
  obtain ⟨j,hj⟩ := j
  change i.val ≤ j at he
  induction j, he using Nat.le_induction with
  | base => simp
  | succ j he ih =>
    have hd : j < n := Nat.lt_trans (Nat.lt_succ_self j) hj
    have hh := h (show (⟨j,hd⟩ : Fin n) < ⟨j+1,hj⟩ from Nat.lt_succ_self j)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hd) (Nat.add_lt_add_right hh _))

lemma lift_row (h : StrictAnti x) : staircase n ≤ x ∧ Antitone (x - staircase n) := by
  have hh : StrictMono (x ∘ Fin.rev) := fun _ _ he ↦ h (Fin.rev_lt_rev.mpr he)
  constructor
  · intro i
    let j : Fin n := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
    have hg := gap hh j i.rev (Nat.zero_le _)
    change x j.rev + i.rev.val ≤ x i.rev.rev + 0 at hg
    rw [Fin.rev_rev,add_zero] at hg
    exact (Nat.le_add_left _ _).trans hg
  intro i j he
  have hg := gap hh j.rev i.rev (Fin.rev_le_rev.mpr he)
  simp only [Function.comp_apply,Fin.rev_rev] at hg
  change x j - j.rev.val ≤ x i - i.rev.val
  omega

end BUFM.PositiveBG.Rankin.Chamber
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

variable {n : ℕ} {x : Grid (Fin n)} {f g : V (Fin n)}

def extension (W : V (Fin n)) (x : Grid (Fin n)) :=
  if h : Function.Injective x then
    sign (sort_exists h).choose.symm * W ((x ∘ (sort_exists h).choose) - staircase n)
  else 0

lemma extension_at (W : V (Fin n)) (hx : StrictAnti x) (σ : Equiv.Perm (Fin n)) :
    extension W (x ∘ σ) = sign σ * W (x - staircase n) := by
  have h := hx.injective.comp σ.injective
  rw [extension,dif_pos h]
  let τ := (sort_exists h).choose
  obtain ⟨e,q⟩ := reorder_eq (sort_exists h).choose_spec hx
    (show ((x ∘ σ) ∘ τ) ∘ τ.symm = x ∘ σ from funext fun i ↦ by simp)
  rw [e,q]

lemma extension_anti (W : V (Fin n)) : Anti (extension W) := by
  intro σ x
  by_cases h : Function.Injective x
  · obtain ⟨τ,ht⟩ := sort_exists h
    have he : (x ∘ τ) ∘ τ.symm = x := funext fun i ↦ by simp
    rw [←he]
    change extension W ((x ∘ τ) ∘ (τ⁻¹ * σ : Equiv.Perm (Fin n))) = _
    rw [extension_at W ht,extension_at W ht]
    simp [sign,mul_comm,mul_left_comm,mul_assoc]
  have h' : ¬Function.Injective (x ∘ σ) := by
    intro hh
    apply h
    exact (show ((x ∘ σ) ∘ σ.symm) = x from funext fun i ↦ by simp) ▸ hh.comp σ.symm.injective
  simp [extension,h,h']

lemma Anti.eq_of_strict (hf : Anti f) (hg : Anti g)
    (he : ∀ x : Grid (Fin n), StrictAnti x → f x = g x) : f = g := by
  funext x
  by_cases h : Function.Injective x
  · obtain ⟨τ,ht⟩ := sort_exists h
    have hh : (x ∘ τ) ∘ τ.symm = x := funext fun i ↦ by simp
    rw [←hh,hf τ.symm,hg τ.symm,he _ ht]
  rw [not_not.mp (mt hf.injective h),not_not.mp (mt hg.injective h)]

end BUFM.PositiveBG.Rankin.Chamber
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

section
variable [Fintype ι] [DecidableEq ι] 

lemma front_es_apply (f : V ι) (k : ℕ) (x : Grid ι) :
    (front ι (es T k) f) x = ∑ s ∈ powersetCard k univ, f (x + inc s) := by
  simp only [es,mono_inc,map_sum,LinearMap.sum_apply,sum_apply,front_apply]

lemma Anti.es (f : V ι) (h : Anti f) (k : ℕ) : Anti (front ι (es T k) f) := by
  intro σ x
  rw [front_es_apply,front_es_apply,mul_sum]
  refine sum_bij' (fun s _ ↦ s.map σ.toEmbedding) (fun s _ ↦ s.map σ.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · simp [mem_powersetCard]
  · simp [mem_powersetCard]
  · intro s hs
    simp [map_map]
  · intro s hs
    simp [map_map]
  intro s hs
  rw [←h σ]
  congr 1
  ext i
  simp [inc_apply,mem_map]

end

variable {n : ℕ} {l x : Grid (Fin n)} {a : Fin n → ℂ} {W : V (Fin n)}

def Pieri (a : Fin n → ℂ) (W : V (Fin n)) : Prop :=
  ∀ l, Antitone l → ∀ k, 
    (∑ s ∈ powersetCard k univ, if Antitone (l + inc s) then W (l + inc s) else 0) =
      es a k * W l

lemma extension_row (W : V (Fin n)) (hl : Antitone l) :
    extension W (l + staircase n) = W l := by
  simpa [Function.comp_def,sign] using extension_at W (row_strict hl) 1

lemma extension_inc (W : V (Fin n)) (hl : Antitone l) (s : Finset (Fin n)) :
    extension W (l + staircase n + inc s) =
      if Antitone (l + inc s) then W (l + inc s) else 0 := by
  split
  next h => rw [add_right_comm,extension_row W h]
  next h =>
    by_contra hh
    have hi := (extension_anti W).injective hh
    have ha : StrictAnti (l + staircase n + inc s) := by
      intro i j hij
      apply lt_of_le_of_ne _ (hi.ne hij.ne')
      have hp := row_strict hl hij
      simp only [Pi.add_apply,inc_apply]
      simp only [Pi.add_apply] at hp
      split_ifs <;> omega
    rw [add_right_comm] at ha
    exact h (by simpa using (lift_row ha).2)

lemma Pieri.eigen (h : Pieri a W) : Eigen a (extension W) := by
  intro k
  apply Anti.eq_of_strict (Anti.es _ (extension_anti W) k)
  · intro σ y
    simp only [Pi.smul_apply,smul_eq_mul,extension_anti W σ]
    ring
  intro x hx
  obtain ⟨hs,hl⟩ := lift_row hx
  generalize he : x - staircase n = l at hl
  have e : x = l + staircase n := by rw [←he,tsub_add_cancel_of_le hs]
  rw [e,front_es_apply,Pi.smul_apply,smul_eq_mul,extension_row W hl,←h _ hl k]
  exact sum_congr rfl fun s _ ↦ extension_inc W hl s

end BUFM.PositiveBG.Rankin.Chamber
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

open PowerSeries
variable {n d : ℕ} {x l : Grid (Fin n)} {a b : Fin n → ℂ} {W U : V (Fin n)}

def shapes (n d : ℕ) : Finset (Grid (Fin n)) :=
  (layer (Fin n) d).filter Antitone

lemma mem_shapes : l ∈ shapes n d ↔ degree l = d ∧ Antitone l := by
  rw [shapes,mem_filter,layer_mem]

def schurPair (W U : V (Fin n)) : PowerSeries ℂ :=
  PowerSeries.mk fun d ↦ ∑ l ∈ shapes n d, W l * U l

lemma coeff_schurPair (W U : V (Fin n)) (d : ℕ) :
    coeff ℂ d (schurPair W U) = ∑ l ∈ shapes n d, W l * U l :=
  coeff_mk d (fun d ↦ ∑ l ∈ shapes n d, W l * U l)

lemma degree_perm (x : Grid (Fin n)) (σ : Equiv.Perm (Fin n)) :
    degree (x ∘ σ) = degree x := Equiv.sum_comp σ x

lemma degree_staircase (n : ℕ) : degree (staircase n) = basal n := by
  simpa using (stair n).size

lemma rank_row (x : Grid (Fin n)) (h : Function.Injective x) :
    ∃ (l : Grid (Fin n)) (σ : Equiv.Perm (Fin n)),
      Antitone l ∧ degree x = degree l + basal n ∧ (l + staircase n) ∘ σ = x := by
  obtain ⟨σ,hs⟩ := sort_exists h
  obtain ⟨he,ha⟩ := lift_row hs
  have e : (x ∘ σ - staircase n + staircase n) ∘ σ.symm = x := by
    rw [tsub_add_cancel_of_le he]; funext i; simp
  exact ⟨_,_,ha,by rw [←degree_staircase,←degree_add,tsub_add_cancel_of_le he,degree_perm],e⟩

lemma factor_pairing (W U : V (Fin n)) :
    pairing (extension W) (extension U) =
      C ℂ (n.factorial:ℂ) * X^(basal n) * schurPair W U := by
  apply PowerSeries.ext
  intro d
  rw [coeff_pairing,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  have he : (∑ x ∈ layer (Fin n) d, extension W x * extension U x) =
      ∑ x ∈ (layer (Fin n) d).filter Function.Injective, extension W x * extension U x := by
    symm
    apply sum_subset (filter_subset _ _)
    intro x hx hn
    have h : ¬Function.Injective x := fun e ↦ hn (mem_filter.mpr ⟨hx,e⟩)
    simp [extension,h]
  rw [he]
  split
  next hd =>
    rw [coeff_schurPair]
    symm
    let s := shapes n (d - basal n) ×ˢ (univ : Finset (Equiv.Perm (Fin n)))
    calc _ = ∑ j ∈ s, W j.1 * U j.1 := by
                dsimp only [s]
                rw [sum_product,mul_sum]
                simp [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]
         _ = _ := by
                refine sum_bij (fun j _ ↦ (j.1 + staircase n) ∘ j.2) ?_ ?_ ?_ ?_
                · rintro ⟨l,σ⟩ hj
                  obtain ⟨he,ha⟩ := mem_shapes.mp (mem_product.mp hj).1
                  refine mem_filter.mpr ⟨layer_mem.mpr ?_,(row_strict ha).injective.comp σ.injective⟩
                  rw [degree_perm,degree_add,degree_staircase,he,Nat.sub_add_cancel hd]
                · rintro ⟨l,σ⟩ hl ⟨r,τ⟩ hr e
                  obtain ⟨q,h⟩ := reorder_eq (row_strict (mem_shapes.mp (mem_product.mp hl).1).2)
                    (row_strict (mem_shapes.mp (mem_product.mp hr).1).2) e
                  exact Prod.ext (add_right_cancel q) h
                · intro x hx
                  obtain ⟨hd,hi⟩ := mem_filter.mp hx
                  obtain ⟨l,σ,ha,he,hr⟩ := rank_row x hi
                  refine ⟨(l,σ),mem_product.mpr ⟨mem_shapes.mpr ⟨?_,ha⟩,mem_univ _⟩,hr⟩
                  rw [←layer_mem.mp hd,he,Nat.add_sub_cancel]
                · rintro ⟨l,σ⟩ hl
                  have h := (mem_shapes.mp (mem_product.mp hl).1).2
                  rw [(extension_anti W).orbit (extension_anti U),extension_row W h,extension_row U h]
  next hd =>
    rw [mul_zero]
    apply sum_eq_zero
    intro x hx
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    obtain ⟨l,_,_,e,_⟩ := rank_row x h'
    exact False.elim (hd (by rw [←layer_mem.mp h,e];exact Nat.le_add_left _ _))

end BUFM.PositiveBG.Rankin.Chamber
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

open PowerSeries
variable {n : ℕ} {a b : Fin n → ℂ} {W U : V (Fin n)}

lemma extension_base (W : V (Fin n)) : extension W (staircase n) = W 0 := by
  simpa using extension_row W (show Antitone (0 : Grid (Fin n)) from fun _ _ _ ↦ le_rfl)

/-- Unramified local Rankin pairing in equal ranks.  Both test functions
need only satisfy the elementary Hecke recursion on dominant cocharacters. -/
theorem Pieri.cauchy (ha : Pieri a W) (hb : Pieri b U) :
    denominator a b * schurPair W U = C ℂ (W 0 * U 0) := by
  have h := Chamber.cauchy (extension_anti W) (extension_anti U) ha.eigen hb.eigen (stair n)
  rw [factor_pairing,Fintype.card_fin,extension_base,extension_base] at h
  rw [mul_left_comm, mul_assoc] at h
  apply PowerSeries.ext
  intro d
  have e := congrArg (coeff ℂ (d+basal n)) h
  rw [coeff_C_mul,coeff_X_pow_mul,coeff_monomial] at e
  rw [coeff_C]
  split_ifs at * <;> first
    | exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) e
    | omega
    | rw [←mul_zero (n.factorial:ℂ)] at e
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) e


end BUFM.PositiveBG.Rankin.Chamber
end

end


-- KMLower
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

variable {m n : ℕ} (h : m ≤ n)

def pad {R : Type u} [Zero R] (x : Fin m → R) : Fin n → R :=
  fun i ↦ if hi : i.val < m then x ⟨i.val,hi⟩ else 0

include h in
@[simp] lemma pad_emb {R : Type u} [Zero R] (x : Fin m → R) (i : Fin m) :
    pad x (Fin.castLEEmb h i) = x i := by
  change (if hi : i.val < m then x ⟨i.val,hi⟩ else 0) = _
  simp [i.isLt]

lemma mem_cast {i : Fin n} : i ∈ univ.map (Fin.castLEEmb h) ↔ i.val < m := by
  rw [mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩; exact j.isLt
  · exact fun hi ↦ ⟨⟨i.val,hi⟩,mem_univ _,rfl⟩

lemma pad_inc (s : Finset (Fin m)) :
    (pad (inc s) : Grid (Fin n)) = inc (s.map (Fin.castLEEmb h)) := by
  funext i
  by_cases hi : i.val < m
  · obtain ⟨j,_,rfl⟩ := mem_map.mp ((mem_cast h).mpr hi)
    rw [pad_emb,inc_apply,inc_apply]
    simp
  have hn : i ∉ s.map (Fin.castLEEmb h) := by
    rintro he
    obtain ⟨j,_,rfl⟩ := mem_map.mp he
    exact hi j.isLt
  simp [pad,hi,inc_apply,hn]

lemma pad_add (x y : Grid (Fin m)) :
    (pad (x+y) : Grid (Fin n)) = pad x + pad y := by
  ext i
  by_cases hi : i.val < m <;> simp [pad,hi]

include h in
lemma pad_antitone {x : Grid (Fin m)} : Antitone (pad x : Grid (Fin n)) ↔ Antitone x := by
  constructor
  · intro H i j e
    rw [←pad_emb h x i,←pad_emb h x j]
    exact H e
  · intro H i j e
    by_cases hj : j.val < m
    · have hi : i.val < m := lt_of_le_of_lt e hj
      rw [pad,pad,dif_pos hi,dif_pos hj]
      exact H (Fin.le_iff_val_le_val.mpr e)
    rw [pad,pad,dif_neg hj];exact Nat.zero_le _

include h in
lemma pad_degree (x : Grid (Fin m)) : degree (pad x : Grid (Fin n)) = degree x := by
  unfold degree
  rw [←sum_subset (s₁:=univ.map (Fin.castLEEmb h)) (subset_univ _) ?_,sum_map]
  · simp only [pad_emb]
  · intro i _ hi
    rw [mem_cast] at hi
    simp [pad,hi]

def Flat (h : m ≤ n) (l : Grid (Fin n)) : Prop :=
  ∀ i, i ∉ univ.map (Fin.castLEEmb h) → l i = 0

lemma pad_flat (x : Grid (Fin m)) : Flat h (pad x) := by
  intro i hi
  rw [mem_cast] at hi
  simp [pad,hi]

lemma Flat.restore {h : m ≤ n} {l : Grid (Fin n)} (hl : Flat h l) :
    pad (l ∘ Fin.castLEEmb h) = l := by
  funext i
  by_cases hi : i ∈ univ.map (Fin.castLEEmb h)
  · obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    rw [pad_emb]; rfl
  rw [pad,dif_neg (mt (mem_cast h).mpr hi),hl i hi]

def prolong (h : m ≤ n) (U : V (Fin m)) (l : Grid (Fin n)) : ℂ :=
  if Flat h l then U (l ∘ Fin.castLEEmb h) else 0

lemma prolong_pad (U : V (Fin m)) (x : Grid (Fin m)) : prolong h U (pad x) = U x := by
  rw [prolong,if_pos (pad_flat h x)]
  congr 1;ext i;exact pad_emb h x i

lemma prolong_zero (U : V (Fin m)) : prolong h U 0 = U 0 := by
  rw [prolong,if_pos (show Flat h 0 from fun _ _ ↦ rfl)];rfl

end BUFM.PositiveBG.Rankin.Chamber
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

variable {m n : ℕ} (h : m ≤ n) {a : Fin n → ℂ} {b : Fin m → ℂ} {U : V (Fin m)}

lemma first_subsets (k : ℕ) (f : Finset (Fin n) → ℂ)
    (hf : ∀ s, f s ≠ 0 → s ⊆ univ.map (Fin.castLEEmb h)) :
    (∑ s ∈ powersetCard k univ, f s) =
      ∑ s ∈ powersetCard k univ, f (s.map (Fin.castLEEmb h)) := by
  let p := fun s : Finset (Fin n) ↦ s ⊆ univ.map (Fin.castLEEmb h)
  rw [←sum_subset (filter_subset p (powersetCard k univ)) ?_]
  · symm
    refine sum_bij (fun s _ ↦ s.map (Fin.castLEEmb h)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro s hs
      rw [mem_filter,mem_powersetCard,card_map]
      exact ⟨⟨subset_univ _,(mem_powersetCard.mp hs).2⟩,map_subset_map.mpr (subset_univ _)⟩
    · exact fun _ _ _ _ e ↦ map_inj.mp e
    · intro s hs
      obtain ⟨hs,he⟩ := mem_filter.mp hs
      obtain ⟨t,ht,rfl⟩ := subset_map_iff.mp he
      rw [mem_powersetCard,card_map] at hs
      exact ⟨t,mem_powersetCard.mpr ⟨ht,hs.2⟩,rfl⟩
  · intro s hs he
    by_contra hh
    exact he (mem_filter.mpr ⟨hs,hf s hh⟩)

include h in
lemma pad_es (b : Fin m → ℂ) (k : ℕ) : es (pad b : Fin n → ℂ) k = es b k := by
  unfold es
  rw [first_subsets h]
  · simp only [prod_map,pad_emb]
  intro s hs i hi
  rw [mem_cast]
  by_contra hh
  exact hs (prod_eq_zero hi (by simp [pad,hh]))

lemma Flat.before {h : m ≤ n} {s : Finset (Fin n)} {l : Grid (Fin n)} (hl : Flat h (l+inc s)) :
    Flat h l ∧ s ⊆ univ.map (Fin.castLEEmb h) := by
  constructor
  · intro i hi
    have e := hl i hi
    simp only [Pi.add_apply] at e
    omega
  · intro i hi
    by_contra hh
    have e := hl i hh
    simp [inc_apply,hi] at e

theorem Pieri.prolong (hb : Pieri b U) : Pieri (pad b) (Chamber.prolong h U) := by
  intro l hl k
  by_cases H : Flat h l
  · let x := l ∘ Fin.castLEEmb h
    have ha : Antitone x := fun _ _ e ↦ hl e
    have he : (pad x : Grid (Fin n)) = l := H.restore
    rw [←he,prolong_pad,pad_es h,←hb x ha k]
    rw [first_subsets h]
    · apply sum_congr rfl
      intro s hs
      simp only [←pad_inc,←pad_add,pad_antitone h,prolong_pad]
    intro s hs
    by_cases h' : Flat h (pad x + inc s)
    · exact h'.before.2
    · simp [Chamber.prolong,h'] at hs
  · have he : Chamber.prolong h U l = 0 := by simp [Chamber.prolong,H]
    rw [he,mul_zero]
    apply sum_eq_zero
    intro s hs
    have h' : ¬Flat h (l+inc s) := fun e ↦ H e.before.1
    simp [Chamber.prolong,h']

end BUFM.PositiveBG.Rankin.Chamber
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

open PowerSeries
variable {m n : ℕ} (h : m ≤ n) {a : Fin n → ℂ} {b : Fin m → ℂ} {W : V (Fin n)} {U : V (Fin m)}

def lowerPair (W : V (Fin n)) (U : V (Fin m)) : PowerSeries ℂ :=
  PowerSeries.mk fun d ↦ ∑ l ∈ shapes m d, W (pad l) * U l

lemma coeff_lowerPair (W : V (Fin n)) (U : V (Fin m)) (d : ℕ) :
    coeff ℂ d (lowerPair W U) = ∑ l ∈ shapes m d, W (pad l) * U l :=
  coeff_mk d (fun d ↦ ∑ l ∈ shapes m d, W (pad l) * U l)

lemma lowerPair_eq (W : V (Fin n)) (U : V (Fin m)) :
    lowerPair W U = schurPair W (prolong h U) := by
  apply PowerSeries.ext
  intro d
  rw [coeff_lowerPair,coeff_schurPair,←sum_subset (filter_subset (Flat h) (shapes n d)) ?_]
  · refine sum_bij (fun x _ ↦ pad x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_filter,mem_shapes,pad_degree h,pad_antitone h]
      exact ⟨mem_shapes.mp hx,pad_flat h _⟩
    · intro x _ y _ e
      funext i
      rw [←pad_emb h x i,←pad_emb h y i]
      exact congrFun e _
    · intro l hl
      obtain ⟨hl,H⟩ := mem_filter.mp hl
      refine ⟨_,?_,H.restore⟩
      rw [mem_shapes,←pad_degree h,←pad_antitone h,H.restore]
      exact mem_shapes.mp hl
    · intro x _
      rw [prolong_pad]
  intro l hl he
  have h' : ¬Flat h l := fun hh ↦ he (mem_filter.mpr ⟨hl,hh⟩)
  simp [prolong,h']

include h in
lemma denominator_eq (a : Fin n → ℂ) (b : Fin m → ℂ) :
    denominator a (pad b) = ∏ i, ∏ j, factor (a i) (b j) := by
  unfold denominator
  apply prod_congr rfl
  intro i _
  rw [←prod_subset (s₁:=univ.map (Fin.castLEEmb h)) (subset_univ _) ?_,prod_map]
  · simp only [pad_emb]
  intro j _ hj
  rw [mem_cast] at hj
  simp [pad,hj,factor]

include h in
/-- No regularity condition on either list of roots, and the lengths
need not coincide. The sum uses dominant cocharacters of the smaller rank. -/
theorem Pieri.rectangular (ha : Pieri a W) (hb : Pieri b U) :
    (∏ i, ∏ j, factor (a i) (b j)) * lowerPair W U = C ℂ (W 0 * U 0) := by
  rw [←denominator_eq h,lowerPair_eq h,ha.cauchy (hb.prolong h),prolong_zero]


end BUFM.PositiveBG.Rankin.Chamber
end

end


-- KMLocalSum
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

open PowerSeries
variable {z x y : ℂ} {P Q : PowerSeries ℂ}

def Evaluates (z : ℂ) (P : PowerSeries ℂ) (x : ℂ) : Prop :=
  HasSum (fun d ↦ coeff ℂ d P * z^d) x

lemma evaluates_one (z : ℂ) : Evaluates z 1 1 := by
  unfold Evaluates
  convert hasSum_ite_eq (0:ℕ) (1:ℂ) using 1
  ext1 d
  rw [coeff_one]
  split <;> simp_all

lemma Evaluates.scale (h : Evaluates z P x) (c : ℂ) :
    Evaluates z (C ℂ c * P) (c*x) := by
  unfold Evaluates at *
  simp only [coeff_C_mul,mul_assoc]
  exact h.mul_left _

lemma Evaluates.mul (h : Evaluates z P x) (g : Evaluates z Q y) :
    Evaluates z (P * Q) (x*y) := by
  unfold Evaluates at *
  have hs := h.summable.norm
  have gs := g.summable.norm
  have h' := (summable_norm_sum_mul_antidiagonal_of_summable_norm hs gs).of_norm
  rw [←h.tsum_eq,←g.tsum_eq,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs gs]
  refine h'.hasSum.congr_fun ?_
  intro d
  rw [coeff_mul,sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [mul_mul_mul_comm,←pow_add,mem_antidiagonal.mp hp]

lemma evaluates_prod {F : ι → PowerSeries ℂ} {x : ι → ℂ} (s : Finset ι)
    (h : ∀ i, Evaluates z (F i) (x i)) :
    Evaluates z (∏ i ∈ s, F i) (∏ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simpa using evaluates_one z
  | @insert a s he ih =>
    rw [prod_insert he,prod_insert he]
    exact (h a).mul ih

def geometric (x : ℂ) : PowerSeries ℂ := PowerSeries.mk fun d ↦ x^d

lemma factor_inverse (x y : ℂ) : factor x y * geometric (x*y) = 1 := by
  unfold factor geometric
  rw [sub_mul,one_mul,mul_assoc]
  apply PowerSeries.ext
  intro d
  rw [map_sub,coeff_mk,coeff_C_mul,←pow_one (X : PowerSeries ℂ),coeff_X_pow_mul',coeff_one]
  cases d with
  | zero => simp
  | succ d => simp [coeff_mk,pow_succ']

lemma evaluates_geometric (h : ‖x*z‖ < 1) : Evaluates z (geometric x) (1-x*z)⁻¹ := by
  unfold Evaluates geometric
  simp only [coeff_mk,←mul_pow]
  exact hasSum_geometric_of_norm_lt_one h

end BUFM.PositiveBG.Rankin.Chamber
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

open PowerSeries
variable {m n : ℕ} {a : Fin n → ℂ} {b : Fin m → ℂ} {W : V (Fin n)} {U : V (Fin m)}

def numerator (a : Fin n → ℂ) (b : Fin m → ℂ) : PowerSeries ℂ :=
  ∏ i, ∏ j, geometric (a i * b j)

def euler (a : Fin n → ℂ) (b : Fin m → ℂ) (z : ℂ) : ℂ :=
  ∏ i, ∏ j, (1-a i*b j*z)⁻¹

lemma numerator_mul (a : Fin n → ℂ) (b : Fin m → ℂ) :
    numerator a b * (∏ i, ∏ j, factor (a i) (b j)) = 1 := by
  rw [mul_comm,numerator,←prod_mul_distrib]
  simp only [←prod_mul_distrib,factor_inverse,prod_const_one]

lemma Pieri.quotient (h : m ≤ n) (ha : Pieri a W) (hb : Pieri b U) :
    lowerPair W U = C ℂ (W 0 * U 0) * numerator a b := by
  rw [←ha.rectangular h hb,mul_comm _ (numerator a b),←mul_assoc,numerator_mul,one_mul]

theorem Pieri.localSum (h : m ≤ n) (ha : Pieri a W) (hb : Pieri b U)
    {z : ℂ} (hz : ∀ i j, ‖a i * b j * z‖ < 1) :
    HasSum (fun d ↦ (∑ l ∈ shapes m d, W (pad l) * U l) * z^d) (W 0 * U 0 * euler a b z) := by
  have H : Evaluates z (numerator a b) (euler a b z) :=
    evaluates_prod univ fun i ↦ evaluates_prod univ fun j ↦ evaluates_geometric (hz i j)
  have he := H.scale (W 0 * U 0)
  rw [←ha.quotient h hb] at he
  simpa only [Evaluates,coeff_lowerPair] using he


end BUFM.PositiveBG.Rankin.Chamber
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

open scoped ComplexConjugate
variable {m n : ℕ} {a : Fin n → ℂ} {b : Fin m → ℂ} {W : V (Fin n)} {U : V (Fin m)}

abbrev Shape (n : ℕ) := {l : Grid (Fin n) // Antitone l}

def slice (n d : ℕ) : Set (Shape n) := (fun l : Shape n ↦ degree l.val) ⁻¹' {d}

def forget (n d : ℕ) : ↥(slice n d) ≃ ↥(shapes n d) where
  toFun l := ⟨l.val.val,mem_shapes.mpr ⟨l.property,l.val.property⟩⟩
  invFun l := ⟨⟨l.val,(mem_shapes.mp l.property).2⟩,(mem_shapes.mp l.property).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma sum_slice {R : Type u} [AddCommMonoid R] [TopologicalSpace R]
    (d : ℕ) (f : Grid (Fin n) → R) :
    ∑' l : ↥(slice n d), f l.val.val = ∑ l ∈ shapes n d, f l := by
  refine ((forget n d).tsum_eq (fun l ↦ f l.val)).trans ?_
  rw [tsum_fintype]
  exact ((shapes n d).sum_attach f)

lemma summable_shapes {f : Grid (Fin n) → ℝ} (hf : ∀ l, 0 ≤ f l)
    (hs : Summable fun d ↦ ∑ l ∈ shapes n d, f l) :
    Summable (fun l : Shape n ↦ f l.val) := by
  rw [summable_partition (fun l ↦ hf l.val) (s:=slice n)
    (fun l ↦ ⟨degree l.val,rfl,fun _ e ↦ Eq.symm e⟩)]
  constructor
  · intro d
    rw [←(forget n d).symm.summable_iff]
    exact (hasSum_fintype _).summable
  · simpa only [sum_slice] using hs

lemma Pieri.conjugate (h : Pieri a W) : Pieri (fun i ↦ conj (a i)) (fun l ↦ conj (W l)) := by
  intro l hl k
  simpa only [es,map_mul,map_sum,map_prod,apply_ite,map_zero] using congrArg (conj : ℂ →+* ℂ) (h l hl k)

lemma pad_refl (l : Grid (Fin n)) : (pad l : Grid (Fin n)) = l := by
  ext i; simp [pad,i.isLt]

lemma Pieri.squares (ha : Pieri a W) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i j, ‖a i‖ * ‖a j‖ * r < 1) :
    Summable (fun l : Shape n ↦ ‖W l.val‖^2 * r ^ degree l.val) := by
  have hz : ∀ i j, ‖a i * conj (a j) * (r:ℂ)‖ < 1 := by
    intro i j
    simpa only [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
      using h i j
  have H := (ha.localSum le_rfl ha.conjugate hz).summable
  apply summable_shapes (f:=fun l ↦ ‖W l‖^2 * r ^ degree l) (fun _ ↦ by positivity)
  rw [←Complex.summable_ofReal]
  refine H.congr ?_
  intro d
  rw [sum_mul,Complex.ofReal_sum]
  apply sum_congr rfl
  intro l hl
  simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,pad_refl,(mem_shapes.mp hl).1]

end BUFM.PositiveBG.Rankin.Chamber
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

variable {m n : ℕ} {a : Fin n → ℂ} {b : Fin m → ℂ} {W : V (Fin n)} {U : V (Fin m)}
  {z : ℂ}

def enlarge (h : m ≤ n) (l : Shape m) : Shape n := ⟨pad l.val,(pad_antitone h).mpr l.property⟩

lemma enlarge_injective (h : m ≤ n) : Function.Injective (enlarge h) := by
  intro x y e
  apply Subtype.ext
  funext i
  rw [←pad_emb h x.val i,←pad_emb h y.val i]
  exact congrFun (congrArg Subtype.val e) _

lemma Pieri.mixed (h : m ≤ n) (ha : Pieri a W) (hb : Pieri b U)
    (hz : ∀ i j, ‖a i‖ * ‖a j‖ * ‖z‖ < 1) (ht : ∀ i j, ‖b i‖ * ‖b j‖ * ‖z‖ < 1) :
    Summable (fun l : Shape m ↦ W (pad l.val) * U l.val * z ^ degree l.val) := by
  have hw := (ha.squares (norm_nonneg _) hz).comp_injective (enlarge_injective h)
  have hu := hb.squares (norm_nonneg _) ht
  refine Summable.of_norm_bounded _ (hw.add hu) ?_
  intro l
  simp only [Pi.add_apply,Function.comp_apply,enlarge,pad_degree h,norm_mul,norm_pow]
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [sq_nonneg (‖W (pad l.val)‖ - ‖U l.val‖),norm_nonneg (W (pad l.val)),norm_nonneg (U l.val)]

lemma Pieri.total (h : m ≤ n) (ha : Pieri a W) (hb : Pieri b U)
    (hz : ∀ i j, ‖a i‖ * ‖a j‖ * ‖z‖ < 1) (ht : ∀ i j, ‖b i‖ * ‖b j‖ * ‖z‖ < 1) :
    HasSum (fun l : Shape m ↦ W (pad l.val) * U l.val * z ^ degree l.val)
      (W 0 * U 0 * euler a b z) := by
  have hs := ha.mixed h hb hz ht
  have h' : ∀ i j, ‖a i * b j * z‖ < 1 := by
    intro i j
    rw [norm_mul,norm_mul]
    rcases le_total ‖a i‖ ‖b j‖ with h' | h'
    · exact lt_of_le_of_lt (by gcongr) (ht j j)
    · exact lt_of_le_of_lt (by gcongr) (hz i i)
  rw [hs.hasSum_iff]
  refine HasSum.unique (hs.hasSum.tsum_fiberwise (fun l : Shape m ↦ degree l.val)) ?_
  refine (ha.localSum h hb h').congr_fun ?_
  intro d
  rw [sum_mul]
  refine Eq.trans (sum_slice d (fun l : Grid (Fin m) ↦ W (pad l) * U l * z ^ degree l)) ?_
  exact sum_congr rfl fun l hl ↦ by rw [(mem_shapes.mp hl).1]


end BUFM.PositiveBG.Rankin.Chamber
end

end


-- KMRestricted
section


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

namespace Restricted
open Filter Topology
variable {A : Type v} [Zero A] {i : ι} {s : Finset ι}

def small (s : Finset ι) : Set (ι →₀ A) := {l | l.support ⊆ s}

def split (hi : i ∉ s) :
    A × ↥(small s (A:=A)) ≃ ↥(small (insert i s) (A:=A)) where
  toFun p := ⟨p.2.val.update i p.1,(Finsupp.support_update_subset _ i).trans
    (insert_subset_insert i p.2.property)⟩
  invFun l := (l.val i,⟨l.val.erase i,by
    change (l.val.erase i).support ⊆ s
    rw [Finsupp.support_erase]
    intro j hj
    obtain ⟨he,hj⟩ := mem_erase.mp hj
    exact (mem_insert.mp (l.property hj)).resolve_left he⟩)
  left_inv p := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change (p.2.val.update i p.1) i = p.1
      simp [Finsupp.coe_update]
    change (p.2.val.update i p.1).erase i = p.2.val
    ext j
    by_cases h : j = i
    · subst j
      rw [Finsupp.erase_same]
      exact (not_not.mp (mt Finsupp.mem_support_iff.mpr (fun e ↦ hi (p.2.property e)))).symm
    · rw [Finsupp.erase_ne h,Finsupp.coe_update,Function.update_of_ne h]
  right_inv l := by
    apply Subtype.ext
    change (l.val.erase i).update i (l.val i) = l.val
    rw [Finsupp.erase_eq_update_zero,Finsupp.update_idem,Finsupp.update_self]

variable {F : ι → A → ℂ} {f : ι → ℂ} {y : ℂ}

lemma split_eval (h0 : ∀ i, F i 0 = 1) (hi : i ∉ s)
    (p : A × ↥(small s (A:=A))) :
    (split hi p).val.prod F = F i p.1 * p.2.val.prod F := by
  rw [Finsupp.prod_of_support_subset _ (split hi p).property _ (fun i _ ↦ h0 i),
    Finsupp.prod_of_support_subset _ p.2.property _ (fun i _ ↦ h0 i),prod_insert hi]
  change F i ((p.2.val.update i p.1) i) * (∏ j ∈ s, F j ((p.2.val.update i p.1) j)) = _
  simp only [Finsupp.coe_update,Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

lemma direct {T : Type u} {B : Type v} {x y : ℂ} {f : T → ℂ} {g : B → ℂ}
    (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun p : T × B ↦ f p.1 * g p.2) (x * y) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

lemma partialSum (h0 : ∀ i, F i 0 = 1) (h : ∀ i, HasSum (F i) (f i)) (s : Finset ι) :
    HasSum (fun l : ↥(small s (A:=A)) ↦ l.val.prod F) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    let z : ↥(small ∅ (ι:=ι) (A:=A)) := ⟨0,by simp [small]⟩
    have he (l : ↥(small ∅ (ι:=ι) (A:=A))) : l = z :=
      Subtype.ext (Finsupp.support_eq_empty.mp (Finset.subset_empty.mp l.property))
    rw [prod_empty]
    have H := hasSum_single (f:=fun l : ↥(small ∅ (ι:=ι) (A:=A)) ↦ l.val.prod F) z
      (fun l hl ↦ False.elim (hl (he l)))
    simpa [z] using H
  | @insert i s hi ih =>
    rw [prod_insert hi,←(split hi).hasSum_iff]
    refine (direct (h i) ih).congr_fun ?_
    exact split_eval h0 hi

theorem euler_product (h0 : ∀ i, F i 0 = 1) (h : ∀ i, HasSum (F i) (f i))
    (hs : HasSum (fun l : ι →₀ A ↦ l.prod F) y) : HasProd f y := by
  let g := fun l : ι →₀ A ↦ l.prod F
  let G := fun s : Finset ι ↦ (small s).indicator g
  have H : Tendsto (fun s ↦ ∑' l, G s l) atTop (𝓝 (∑' l, g l)) := by
    apply tendsto_tsum_of_dominated_convergence hs.summable.norm
    · intro l
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop l.support] with s hs
      exact (Set.indicator_of_mem (show l ∈ small s from hs) g).symm
    · refine Eventually.of_forall fun s l ↦ ?_
      by_cases he : l ∈ small s
      · exact le_of_eq (congrArg norm (Set.indicator_of_mem he g))
      · simp [G,he]
  have he (s : Finset ι) : ∏ i ∈ s, f i = ∑' l, G s l := by
    rw [←(partialSum h0 h s).tsum_eq]
    exact tsum_subtype (small s) g
  unfold HasProd
  simpa only [he,show (∑' l, g l) = y from hs.tsum_eq] using H


end Restricted
end BUFM.PositiveBG.Rankin.Chamber
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

variable {m n : ℕ} {a : Fin n → ℂ} {b : Fin m → ℂ} {W : V (Fin n)} {U : V (Fin m)}
  {z : ℂ}

instance shapeZero (n : ℕ) : Zero (Shape n) := ⟨⟨0,fun _ _ _ ↦ le_rfl⟩⟩

def localValue (W : V (Fin n)) (U : V (Fin m)) (z : ℂ) (l : Shape (min n m)) : ℂ :=
  W (pad l.val) * U (pad l.val) * z ^ degree l.val

lemma localValue_zero (hw : W 0 = 1) (hu : U 0 = 1) :
    localValue W U z 0 = 1 := by
  have hh (k r : ℕ) : (pad (0 : Grid (Fin k)) : Grid (Fin r)) = 0 := by
    ext i; simp [pad]
  change W (pad (0 : Grid (Fin (min n m)))) * U (pad (0 : Grid (Fin (min n m)))) *
    z ^ degree (0 : Grid (Fin (min n m))) = 1
  simp [hh,hw,hu,degree]

lemma total_shared {r : ℕ} (h : r = min n m) (ha : Pieri a W) (hb : Pieri b U)
    (hz : ∀ i j, ‖a i‖ * ‖a j‖ * ‖z‖ < 1) (ht : ∀ i j, ‖b i‖ * ‖b j‖ * ‖z‖ < 1) :
    HasSum (fun l : Shape r ↦ W (pad l.val) * U (pad l.val) * z ^ degree l.val)
      (W 0 * U 0 * euler a b z) := by
  rcases le_total m n with h' | h'
  · rw [min_eq_right h'] at h
    subst r
    simpa only [pad_refl] using ha.total h' hb hz ht
  rw [min_eq_left h'] at h
  subst r
  have he : euler b a z = euler a b z := by
    rw [euler,euler,prod_comm]
    simp only [mul_comm (b _)]
  simpa only [pad_refl,he,mul_comm (U _)] using hb.total h' ha ht hz

theorem Pieri.localValue_sum (ha : Pieri a W) (hb : Pieri b U) (hw : W 0 = 1) (hu : U 0 = 1)
    (hz : ∀ i j, ‖a i‖ * ‖a j‖ * ‖z‖ < 1) (ht : ∀ i j, ‖b i‖ * ‖b j‖ * ‖z‖ < 1) :
    HasSum (localValue W U z) (euler a b z) := by
  simpa only [localValue,hw,hu,one_mul] using total_shared rfl ha hb hz ht

end BUFM.PositiveBG.Rankin.Chamber
end

end


-- KMBounds
section


/-! # A uniform residue-field bound on the degrees of minuscule operators -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Size
open Isobaric.Chamber Control
open scoped Classical
universe u v
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {k : Type v} [Fintype k] {j : ℕ}

theorem digit (hq : 2 ≤ Fintype.card k) (J : Finset ι) :
    Fintype.card (Digits k J) ≤ Fintype.card k ^ (Fintype.card ι ^ 2) := by
  rw [count, sq]
  apply Nat.pow_le_pow_right (by omega : 0 < Fintype.card k)
  simpa using Finset.card_le_univ (free J)

theorem chart (hq : 2 ≤ Fintype.card k) (j : ℕ) :
    Fintype.card (Chart ι k j) ≤ Fintype.card k ^ (Fintype.card ι + Fintype.card ι ^ 2) := by
  have h : Fintype.card (Places ι j) ≤ Fintype.card k ^ Fintype.card ι := by
    refine (Fintype.card_le_of_injective (fun D : Places ι j => D.val) Subtype.val_injective).trans ?_
    rw [Fintype.card_finset]
    exact Nat.pow_le_pow_left hq _
  rw [Fintype.card_sigma,pow_add]
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun J _ ↦ digit hq J.val)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ h
end BUFM.PositiveBG.Rankin.Size
end

/-! # An elementary root bound for a spherical eigenvalue list -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Size
open scoped Classical
open Polynomial
universe u
variable {ι : Type u} [Fintype ι]

theorem vanish (s : Multiset ℂ) {x : ℂ} (h : x ∈ s) :
    ∑ j ∈ Finset.range (s.card+1),
      (-1:ℂ)^j * (s.esymm j * x ^ (s.card-j)) = 0 := by
  have H := congrArg (Polynomial.eval x) (Multiset.prod_X_sub_X_eq_sum_esymm s)
  rw [Polynomial.eval_finset_sum] at H
  simp only [eval_mul,eval_neg,eval_one,eval_pow,eval_C,eval_X] at H
  rw [← H]
  clear H
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,eval_mul,eval_sub,eval_X,eval_C]
    rcases Multiset.mem_cons.mp h with rfl|h
    · rw [sub_self,zero_mul]
    rw [ih h,mul_zero]

theorem cauchy (s : Multiset ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ j, 0 < j → j ≤ s.card → ‖s.esymm j‖ ≤ M)
    {x : ℂ} (hx : x ∈ s) (hu : 1 ≤ ‖x‖) :
    ‖x‖ ≤ s.card * M := by
  have h₀ : 0 < s.card := Multiset.card_pos.mpr (by rintro rfl; simp at hx)
  have hz := vanish s hx
  rw [Finset.sum_range_succ',pow_zero,show s.esymm 0 = 1 by simp [Multiset.esymm],Nat.sub_zero,one_mul,one_mul] at hz
  have hb : ‖x‖ ^ s.card ≤ ∑ _i ∈ Finset.range s.card, M * ‖x‖ ^ (s.card-1) := by
    rw [← norm_pow,eq_neg_of_add_eq_zero_right hz,norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    have h : i+1 ≤ s.card := Finset.mem_range.mp hi
    rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_mul,norm_pow]
    exact mul_le_mul (hs _ (by omega) h) (pow_le_pow_right₀ hu (by omega))
      (by positivity) hM
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc] at hb
  rw [show ‖x‖ ^ s.card = ‖x‖ * ‖x‖^(s.card-1) by
    rw [← pow_succ',Nat.sub_add_cancel h₀]] at hb
  exact le_of_mul_le_mul_right hb (pow_pos (by linarith : 0 < ‖x‖) _)
end BUFM.PositiveBG.Rankin.Size
end

end
