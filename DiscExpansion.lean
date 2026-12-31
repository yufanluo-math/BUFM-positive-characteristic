import DiscPreparation

/-! # The bounded power series ring on the open disc

Division by a linear factor with small root, Taylor expansion as an injective
ring map, its uniqueness and compatibility with change of radius.
-/

set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

def FiniteNorm (f : K⟦X⟧) := ∃ d : ℝ, Ball d f

theorem FiniteNorm.add (hf : FiniteNorm f) (hg : FiniteNorm g) : FiniteNorm (f+g) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  exact ⟨_,(hd.weaken (le_max_left d e)).add (he.weaken (le_max_right d e))⟩

theorem FiniteNorm.neg (hf : FiniteNorm f) : FiniteNorm (-f) := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d,fun i ↦ by rw [map_neg,norm_neg];exact hd i⟩

theorem FiniteNorm.sub (hf : FiniteNorm f) (hg : FiniteNorm g) : FiniteNorm (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem FiniteNorm.mul (hf : FiniteNorm f) (hg : FiniteNorm g) : FiniteNorm (f*g) := by
  obtain ⟨_,hd⟩ := hf
  obtain ⟨_,he⟩ := hg
  exact ⟨_,hd.mul he⟩

theorem finite_constant (a : K) : FiniteNorm (C K a) :=
  ⟨_,const_bound (le_refl _)⟩

theorem finite_X : FiniteNorm (X:K⟦X⟧) := by
  refine ⟨1,fun i ↦ ?_⟩
  rw [coeff_X]
  split <;> simp

def boundedRing (K : Type u) [NormedField K] [IsUltrametricDist K] : Subring K⟦X⟧ where
  carrier := {f | FiniteNorm f}
  one_mem' := ⟨1,unit_bound⟩
  zero_mem' := ⟨0,fun j ↦ by simp⟩
  mul_mem' := FiniteNorm.mul
  add_mem' := FiniteNorm.add
  neg_mem' := FiniteNorm.neg

abbrev B (K : Type u) [NormedField K] [IsUltrametricDist K] := ↥(boundedRing K)

def const (K : Type u) [NormedField K] [IsUltrametricDist K] : K →+* B K :=
  (C K).codRestrict _ finite_constant

def parameter (K : Type u) [NormedField K] [IsUltrametricDist K] : B K := ⟨X,finite_X⟩

def lin (a : K) : B K := parameter K - const K a

theorem lin_ne (a : K) : lin a ≠ 0 := by
  intro h
  have e := congrArg (fun v : B K ↦ coeff K 1 v.val) h
  change coeff K 1 (X-C K a) = coeff K 1 0 at e
  simp [coeff_C] at e

def scaling (ha : ‖a‖ ≤ 1) : B K →+* B K :=
  ((rescale a).comp (boundedRing K).subtype).codRestrict _ (by
    rintro ⟨f,d,h⟩
    exact ⟨d,h.rescale ha⟩)

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

variable [CompleteSpace K]
def tail (a : K) (f : K⟦X⟧) (l : ℕ) : K := ∑' i : ℕ, coeff K (l+i) f * a^i

theorem tail_bound (h : Ball D f) (ha : ‖a‖ ≤ 1) (l : ℕ) : ‖tail a f l‖ ≤ D := by
  apply (norm_tsum_le _).trans
  apply ciSup_le
  intro i
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)).trans (h _)

theorem tail_eq (ha : ‖a‖ < 1) (hf : FiniteNorm f) (l : ℕ) :
    tail a f l = coeff K l f + a * tail a f (l+1) := by
  obtain ⟨d,hd⟩ := hf
  have hs : Summable (fun i : ℕ ↦ coeff K (l+i) f * a^i) := by
    apply Summable.of_norm_bounded _
      ((summable_geometric_of_lt_one (norm_nonneg a) ha).mul_left d)
    intro i
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (hd _) (pow_nonneg (norm_nonneg _) _)
  unfold tail
  rw [hs.tsum_eq_zero_add,Nat.add_zero,pow_zero,mul_one,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro i
  rw [show l+(i+1) = l+1+i by omega,pow_succ',mul_left_comm]

def value (a : K) (x : B K) := tail a x.val 0

def divide (ha : ‖a‖ < 1) (x : B K) : B K :=
  ⟨mk fun n ↦ tail a x.val (n+1),by
    obtain ⟨d,h⟩ := x.prop
    exact ⟨d,fun i ↦ by rw [coeff_mk];exact tail_bound h ha.le _⟩⟩

theorem divide_bound (ha : ‖a‖ < 1) {x : B K} (hx : Ball D x.val) :
    Ball D (divide ha x).val := by
  intro i
  simp only [divide,coeff_mk]
  exact tail_bound hx ha.le _

theorem divide_eq (ha : ‖a‖ < 1) (x : B K) :
    x = const K (value a x) + lin a * divide ha x := by
  apply Subtype.ext
  change x.val = C K (value a x) + (X-C K a)*(divide ha x).val
  rw [sub_mul,mul_comm X]
  ext n
  cases n with
  | zero =>
      rw [map_add, map_sub, coeff_C_mul, coeff_zero_C,coeff_zero_eq_constantCoeff_apply (_*X),
          map_mul,constantCoeff_X,mul_zero]
      simp only [value,divide,coeff_mk]
      rw [tail_eq ha x.prop 0]
      ring
  | succ n =>
      rw [map_add, map_sub, coeff_C_mul, coeff_succ_C, coeff_succ_mul_X,zero_add]
      unfold divide
      simp only [coeff_mk]
      rw [tail_eq ha x.prop (n+1)]
      ring

end BUFM.Motion.Disc
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

variable [CompleteSpace K]

theorem vanishing (ha : ‖a‖ < 1) (_hD : 0 ≤ D) (h : ∀ n : ℕ, ‖b‖ ≤ ‖a‖^n * D) : b = 0 := by
  have hl : Tendsto (fun n : ℕ ↦ ‖a‖^n*D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ha).mul_const D
  exact norm_le_zero_iff.mp (ge_of_tendsto hl (Eventually.of_forall h))

theorem exclusive (ha : ‖a‖ < 1) {x : B K} (h : lin a * x = const K b) : x = 0 := by
  have hx (i : ℕ) : coeff K i x.val = a * coeff K (i+1) x.val := by
    have hu := congrArg (fun y : B K ↦ coeff K (i+1) y.val) h
    change coeff K (i+1) ((X-C K a)*x.val) = coeff K (i+1) (C K b) at hu
    rw [sub_mul,mul_comm X,map_sub,coeff_succ_mul_X,coeff_C_mul,coeff_succ_C] at hu
    exact sub_eq_zero.mp hu
  obtain ⟨e,he⟩ := x.prop
  apply Subtype.ext
  change x.val = 0
  ext i
  rw [map_zero]
  apply vanishing ha ((norm_nonneg _).trans (he 0))
  intro k
  induction k generalizing i with
  | zero => rw [pow_zero,one_mul]; exact he _
  | succ n ih =>
      rw [hx,norm_mul,pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (i+1)) (norm_nonneg _)

theorem determine (ha : ‖a‖ < 1) {x y : B K} (h : x = const K b + lin a * y) :
    value a x = b ∧ divide ha x = y := by
  have he : lin a * (divide ha x - y) = const K (b-value a x) := by
    rw [mul_sub,map_sub]
    have hu := (divide_eq ha x).symm.trans h
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm,hu,add_comm])
  have hd := sub_eq_zero.mp (exclusive ha he)
  refine ⟨?_,hd⟩
  rw [hd,sub_self,mul_zero] at he
  exact (sub_eq_zero.mp ((const K).injective (he.symm.trans (map_zero _).symm))).symm

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

variable [CompleteSpace K] (ha : ‖a‖ < 1) (x y : B K)

def germ (ha : ‖a‖ < 1) (x : B K) := mk fun n ↦ value a (((divide ha)^[n]) x)

theorem germ_zero : coeff K 0 (germ ha x) = value a x := by rw [germ,coeff_mk];rfl

theorem germ_succ (i : ℕ) : coeff K (i+1) (germ ha x) = coeff K i (germ ha (divide ha x)) := by
  rw [germ,coeff_mk,Function.iterate_succ_apply,germ,coeff_mk]

theorem germ_expand : germ ha x = C K (value a x) + germ ha (divide ha x) * X := by
  ext n
  cases n with
  | zero =>
    rw [map_add,coeff_zero_C,coeff_zero_eq_constantCoeff_apply (_*X),map_mul,
      constantCoeff_X,mul_zero,add_zero,germ_zero]
  | succ n => rw [map_add,coeff_succ_C,zero_add,coeff_succ_mul_X,germ_succ]

theorem germ_add : germ ha (x+y) = germ ha x + germ ha y := by
  ext i
  induction i generalizing x y with
  | zero =>
      rw [map_add,germ_zero,germ_zero,germ_zero]
      apply (determine ha (y:=divide ha x+divide ha y) _).1
      rw [map_add,mul_add,add_add_add_comm, ← divide_eq,← divide_eq]
  | succ i ih =>
      rw [germ_succ,map_add,germ_succ,germ_succ,← map_add,← ih]
      have h : divide ha (x+y) = divide ha x + divide ha y := by
        apply (determine ha (b:=value a x + value a y) _).2
        rw [map_add,mul_add,add_add_add_comm, ← divide_eq,← divide_eq]
      rw [h]

theorem germ_scalar (b : K) : germ ha (const K b*x) = C K b * germ ha x := by
  ext i
  induction i generalizing x with
  | zero =>
      rw [coeff_C_mul,germ_zero,germ_zero]
      apply (determine ha (y:=const K b * divide ha x) _).1
      rw [map_mul,mul_left_comm (lin a),← mul_add,← divide_eq]
  | succ i ih =>
      have h : divide ha (const K b*x) = const K b * divide ha x := by
        apply (determine ha (b:=b * value a x) _).2
        rw [map_mul,mul_left_comm (lin a),← mul_add,← divide_eq]
      rw [germ_succ,h,ih,coeff_C_mul,coeff_C_mul,germ_succ]

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

variable [CompleteSpace K] (ha : ‖a‖ < 1) (x y : B K)

theorem germ_product :
    value a (x*y) = value a x * value a y ∧
    divide ha (x*y) = divide ha x*y + const K (value a x)*divide ha y := by
  apply determine ha
  rw [map_mul]
  calc
    x*y = (const K (value a x) + lin a * divide ha x)*y := by rw [← divide_eq]
    _ = const K (value a x) * (const K (value a y) + lin a * divide ha y)
        + lin a * divide ha x * y := by rw [← divide_eq ha y,add_mul]
    _ = _ := by ring

theorem germ_mul : germ ha (x*y) = germ ha x * germ ha y := by
  ext i
  induction i generalizing x y with
  | zero =>
      rw [germ_zero,coeff_zero_eq_constantCoeff_apply,map_mul,
        ← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply (germ ha y),
        germ_zero,germ_zero]
      exact (germ_product ha x y).1
  | succ i ih =>
      rw [germ_succ,(germ_product ha x y).2,germ_add,germ_scalar,map_add,ih,coeff_C_mul]
      conv => rhs; rw [germ_expand ha x,add_mul, mul_assoc, mul_comm X,← mul_assoc]
      rw [map_add,coeff_C_mul,coeff_succ_mul_X,germ_succ,add_comm]

theorem germ_nil : germ ha 0 = 0 := by
  simpa using (germ_scalar ha (1:B K) 0)

theorem germ_constant (b : K) : germ ha (const K b) = C K b := by
  have ht := determine (x:=const K b) (y:=0) (b:=b) ha (by simp)
  rw [germ_expand,ht.1,ht.2,germ_nil,zero_mul,add_zero]

def expansion (ha : ‖a‖ < 1) : B K →+* K⟦X⟧ where
  toFun := germ ha
  map_zero' := germ_nil ha
  map_one' := by simpa using germ_constant ha 1
  map_add' := germ_add ha
  map_mul' := germ_mul ha

theorem expansion_lin : expansion ha (lin a) = X := by
  have ht := determine (x:=lin a) (y:=1) (b:=0) ha (by simp)
  change germ ha _ = _
  rw [germ_expand,ht.1,ht.2,map_zero,zero_add]
  change expansion ha 1 * X = _
  rw [map_one,one_mul]

end BUFM.Motion.Disc
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

variable [CompleteSpace K] (ha : ‖a‖ < 1) (x y : B K)

theorem expansion_constant (b : K) : expansion ha (const K b) = C K b :=
  germ_constant ha b

theorem expansion_parameter : expansion ha (parameter K) = X + C K a := by
  rw [← expansion_lin ha, lin, map_sub,expansion_constant,sub_add_cancel]

theorem divide_kernel (h : expansion ha x = 0) :
    x = lin a * divide ha x ∧ expansion ha (divide ha x) = 0 := by
  have hu : value a x = 0 := by
    rw [← germ_zero ha,show germ ha x = 0 from h,map_zero]
  have hx := divide_eq ha x
  rw [hu,map_zero,zero_add] at hx
  refine ⟨hx,?_⟩
  rw [hx,map_mul,expansion_lin] at h
  exact (mul_eq_zero.mp h).resolve_left X_ne_zero

theorem shifts (hx : expansion ha x = 0)
    (h : ∀ y : B K, expansion ha y = 0 → ∀ j < n, coeff K j y.val = 0) :
    coeff K n x.val = -(a * coeff K n (divide ha x).val) := by
  have hh := congrArg (fun y : B K ↦ coeff K n y.val) (divide_kernel ha x hx).1
  change coeff K n x.val = coeff K n ((X-C K a)*(divide ha x).val) at hh
  rw [hh,sub_mul,mul_comm X,map_sub,coeff_C_mul]
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff_apply (_*X),map_mul,constantCoeff_X,mul_zero,zero_sub]
  | succ n =>
    rw [coeff_succ_mul_X,h _ (divide_kernel ha x hx).2 _ (by omega),zero_sub]

theorem expansion_inj : Function.Injective (expansion ha) := by
  suffices hz : ∀ x, expansion ha x = 0 → x = 0 by
    intro v w hv
    exact sub_eq_zero.mp (hz (v-w) (by rw [map_sub,hv,sub_self]))
  intro v hv
  apply Subtype.ext
  change v.val = 0
  ext i
  rw [map_zero]
  induction i using Nat.strong_induction_on generalizing v with
  | h i ih =>
      have strong : ∀ y : B K, expansion ha y = 0 → ∀ j < i, coeff K j y.val = 0 := by
        intro z hz j hj
        exact ih j hj z hz
      obtain ⟨d,hd⟩ := v.prop
      have h0 := (norm_nonneg _).trans (hd 0)
      apply vanishing ha h0
      intro n
      induction n generalizing v with
      | zero => rw [pow_zero,one_mul];exact hd i
      | succ n rec =>
          rw [shifts ha v hv strong,norm_neg,norm_mul,pow_succ',mul_assoc]
          exact mul_le_mul_of_nonneg_left (rec _ (divide_kernel ha v hv).2
            (divide_bound ha hd)) (norm_nonneg _)

end BUFM.Motion.Disc
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries Filter Topology
universe u v
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    {a b : K} {D E : ℝ} {n : ℕ}
open IsUltrametricDist

variable [CompleteSpace K] (ha : ‖a‖ < 1) (x y : B K)

include ha in
theorem expansion_unique {j k : B K →+* K⟦X⟧}
    (hC : ∀ t, j (const K t) = k (const K t))
    (hj : j (lin a) = C K b * X) (hk : k (lin a) = C K b * X) : j = k := by
  apply RingHom.ext
  intro v
  ext i
  induction i generalizing v with
  | zero =>
      rw [divide_eq ha v,map_add j,map_add k,hC,map_mul j,map_mul k,hj,hk,
        coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply]
      simp
  | succ i ih =>
      rw [divide_eq ha v,map_add j,map_add k,hC,map_mul j,map_mul k,hj,hk,
        mul_assoc,mul_assoc,mul_comm X,mul_comm X,map_add,map_add,coeff_C_mul,coeff_C_mul,
        coeff_succ_mul_X,coeff_succ_mul_X,ih]

theorem at_zero : expansion (show ‖(0:K)‖ < 1 by simp) = (boundedRing K).subtype := by
  apply expansion_unique (b:=(1:K)) (a:=0) (by simp)
  · exact expansion_constant _
  · rw [expansion_lin,map_one,one_mul]
  rw [lin,map_zero,sub_zero,map_one,one_mul]
  rfl

theorem scaling_at {b : K} (hb : ‖b‖ ≤ 1) : (scaling hb x).val = rescale b x.val := rfl

theorem scaling_constant (hb : ‖b‖ ≤ 1) (t : K) : scaling hb (const K t) = const K t :=
  Subtype.ext (rescale_constant _ _)

theorem scaling_parameter (hb : ‖b‖ ≤ 1) :
    scaling hb (parameter K) = const K b * parameter K := Subtype.ext (rescale_X _)

theorem scaling_inj (hb : ‖b‖ ≤ 1) (hn : b ≠ 0) : Function.Injective (scaling hb) := by
  intro u v huv
  apply Subtype.ext
  ext j
  have h := congrArg (fun z : B K ↦ coeff K j z.val) huv
  change coeff K j (rescale b u.val) = coeff K j (rescale b v.val) at h
  rw [coeff_rescale,coeff_rescale] at h
  exact mul_left_cancel₀ (pow_ne_zero _ hn) h

theorem change_scale (hb : ‖b‖ ≤ 1) (ht : ‖b*a‖ < 1) :
    (expansion ha).comp (scaling hb) = (rescale b).comp (expansion ht) := by
  apply expansion_unique (b:=b) ht
  · intro t
    rw [RingHom.comp_apply,RingHom.comp_apply,scaling_constant,expansion_constant,
      expansion_constant,rescale_constant]
  · rw [RingHom.comp_apply,lin,map_sub,scaling_constant,scaling_parameter,map_sub,
      map_mul,expansion_constant,expansion_constant,expansion_parameter,map_mul]
    ring
  · rw [RingHom.comp_apply,expansion_lin,rescale_X]

end BUFM.Motion.Disc
end





#print axioms BUFM.Motion.Disc.expansion_inj
#print axioms BUFM.Motion.Disc.change_scale

