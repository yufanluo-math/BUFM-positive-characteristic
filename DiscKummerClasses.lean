import DiscExpansion

/-! # Removing divisors of a Kummer class on the open disc

If the class is a power in the formal fraction field at every interior point,
shrinking the disc gives a representative which is an integral power series
with constant coefficient one. Roots of bounded units are bounded units
after an arbitrarily small shrink.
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

theorem lin_large (ha : 1 ≤ ‖a‖) : Dominant (X - C K a) := by
  have h : constantCoeff K (X - C K a) = -a := by simp
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le ha)
  refine ⟨by rw [h];exact neg_ne_zero.mpr hn,?_⟩
  rw [h,norm_neg]
  apply Ball.sub _ (const_bound le_rfl)
  intro i
  rw [coeff_X]
  split
  · rwa [norm_one]
  exact norm_zero.le.trans (norm_nonneg _)

theorem Dominant.unit {v : B K} (h : Dominant v.val) : IsUnit v := by
  let y : B K := ⟨v.val⁻¹,_,h.inv.bound⟩
  exact ⟨⟨v,y,Subtype.ext (PowerSeries.mul_inv_cancel v.val h.nz),
    Subtype.ext (PowerSeries.inv_mul_cancel v.val h.nz)⟩,rfl⟩

def product (s : Multiset K) : B K := (s.map lin).prod

theorem product_ne (s : Multiset K) : product s ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [product]
  | cons a s ih =>
      rw [product,Multiset.map_cons,Multiset.prod_cons]
      exact mul_ne_zero (lin_ne a) ih

theorem product_cons (a : K) (s : Multiset K) : product (a ::ₘ s) = lin a * product s := by
  rw [product,Multiset.map_cons,Multiset.prod_cons,product]

theorem linearize [IsAlgClosed K] (P : Polynomial K) (hp : P ≠ 0) :
    ∃ (s : Multiset K) (v : B K), (∀ a ∈ s, ‖a‖ < 1) ∧ Dominant v.val ∧
        (P : K⟦X⟧) = (product s).val * v.val := by
  induction P using WellFounded.induction (measure (Polynomial.natDegree (R:=K))).wf with
  | h P ih =>
    by_cases hn : P.natDegree = 0
    · have he := Polynomial.eq_C_of_natDegree_eq_zero hn
      have hc : P.coeff 0 ≠ 0 := fun e ↦ hp (by rw [he,e,map_zero])
      refine ⟨0,const K (P.coeff 0),by simp,Dominant.const hc,?_⟩
      rw [show product (0 : Multiset K) = 1 by simp [product]]
      change (P : K⟦X⟧) = 1*C K (P.coeff 0)
      rw [one_mul,← Polynomial.coe_C, ← he]
    obtain ⟨a,h⟩ := IsAlgClosed.exists_root P (by rw [Polynomial.degree_eq_natDegree hp];simp [hn])
    obtain ⟨Q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr h
    have hq0 : Q ≠ 0 := by intro e;exact hp (by rw [hq,e,mul_zero])
    have hdeg : Q.natDegree < P.natDegree := by
      rw [hq,Polynomial.natDegree_mul (left_ne_zero_of_mul (hq ▸ hp)) hq0,Polynomial.natDegree_X_sub_C]
      omega
    obtain ⟨s,v,hs,hv,he⟩ := ih Q hdeg hq0
    rw [hq,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_X,Polynomial.coe_C,he]
    by_cases hl : ‖a‖ < 1
    · refine ⟨a ::ₘ s,v,?_,hv,?_⟩
      · simpa using And.intro hl hs
      rw [product_cons, ← mul_assoc]
      rfl
    refine ⟨s,lin a * v,hs,(lin_large (le_of_not_gt hl)).mul hv,?_⟩
    rw [mul_left_comm]
    rfl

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

theorem factor [IsAlgClosed K] (hn : a ≠ 0) (hx : x ≠ 0) :
    ∃ (s : Multiset K) (v : B K), (∀ t ∈ s, ‖t‖ < 1) ∧ Dominant v.val ∧
      scaling ha.le x = product s * v := by
  obtain ⟨_,h⟩ := x.prop
  obtain ⟨P,u,hu,he⟩ := preparation h ha
  have hp : P ≠ 0 := by
    intro hz
    rw [hz,Polynomial.coe_zero,zero_mul] at he
    exact hx (scaling_inj ha.le hn ((show scaling ha.le x = 0 from Subtype.ext he).trans
      (map_zero _).symm))
  obtain ⟨s,v,hs,hv,he'⟩ := linearize P hp
  let z : B K := ⟨u,_,hu.bound⟩
  refine ⟨s,v*z,hs,hv.mul hu,?_⟩
  apply Subtype.ext
  rw [scaling_at,he,he',mul_assoc]
  rfl

theorem lin_order [DecidableEq K] (b : K) :
    (expansion ha (lin b)).order = if a = b then 1 else 0 := by
  split
  · next h =>
      rw [← h,expansion_lin,order_X]
  · next h =>
      apply le_antisymm _ (zero_le _)
      exact (order_le 0 (by simp [lin, expansion_parameter, expansion_constant, sub_ne_zero.mpr h])).trans_eq
        Nat.cast_zero

theorem count_order [DecidableEq K] (s : Multiset K) :
    (expansion ha (product s)).order = s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp [product]
  | cons b s ih =>
    rw [product_cons,map_mul,order_mul,ih,lin_order,Multiset.count_cons,Nat.cast_add,add_comm]
    split <;> simp

theorem count_order_unit [DecidableEq K] {s : Multiset K} {v : B K}
    (hv : Dominant v.val) :
    (expansion ha (product s * v)).order = s.count a := by
  rw [map_mul,order_mul,count_order,order_zero_of_unit (hv.unit.map _),add_zero]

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

abbrev F (K : Type u) [NormedField K] [IsUltrametricDist K] := FractionRing (B K)
abbrev W (K : Type u) [NormedField K] := FractionRing K⟦X⟧
abbrev inc (K : Type u) [NormedField K] [IsUltrametricDist K] := algebraMap (B K) (F K)
abbrev series (K : Type u) [NormedField K] := algebraMap K⟦X⟧ (W K)
def base (K : Type u) [NormedField K] [IsUltrametricDist K] := (inc K).comp (const K)

theorem inc_inj : Function.Injective (inc K) := IsFractionRing.injective _ _
theorem series_inj : Function.Injective (series K) := IsFractionRing.injective _ _

theorem inc_ne {x : B K} (hx : x ≠ 0) : inc K x ≠ 0 :=
  (map_ne_zero_iff _ inc_inj).mpr hx

theorem series_ne (hx : f ≠ 0) : series K f ≠ 0 :=
  (map_ne_zero_iff _ series_inj).mpr hx

variable [CompleteSpace K]
def shrink (ha : ‖a‖ ≤ 1) (hn : a ≠ 0) : F K →+* F K :=
  IsFractionRing.lift (g:=(inc K).comp (scaling ha)) ((inc_inj (K:=K)).comp (scaling_inj ha hn))

theorem shrink_inc (ha : ‖a‖ ≤ 1) (hn : a ≠ 0) (x : B K) :
    shrink ha hn (inc K x) = inc K (scaling ha x) := by
  unfold shrink inc
  rw [IsFractionRing.lift_algebraMap]
  rfl

theorem rescale_inj (hn : a ≠ 0) : Function.Injective (rescale a) := by
  intro x y e
  ext i
  have h := congrArg (coeff K i) e
  rw [coeff_rescale,coeff_rescale] at h
  exact mul_left_cancel₀ (pow_ne_zero _ hn) h

def magnify (hn : a ≠ 0) : W K →+* W K :=
  IsFractionRing.lift (g:=(series K).comp (rescale a)) ((series_inj (K:=K)).comp (rescale_inj hn))

theorem magnify_series (hn : a ≠ 0) (x : K⟦X⟧) :
    magnify hn (series K x) = series K (rescale a x) := by
  unfold magnify series
  rw [IsFractionRing.lift_algebraMap]
  rfl



def chart (ha : ‖a‖ < 1) : F K →+* W K :=
  IsFractionRing.lift (g:=(series K).comp (expansion ha)) ((series_inj (K:=K)).comp (expansion_inj ha))

theorem chart_inc (ha : ‖a‖ < 1) (x : B K) :
    chart ha (inc K x) = series K (expansion ha x) := by
  unfold chart inc
  rw [IsFractionRing.lift_algebraMap]
  rfl

theorem chart_shrink (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) (hn : b ≠ 0)
    (ht : ‖b*a‖ < 1) (y : F K) :
    chart ha (shrink hb hn y) = magnify hn (chart ht y) := by
  suffices h : (chart ha).comp (shrink hb hn) = (magnify hn).comp (chart ht) from
    DFunLike.congr_fun h y
  apply IsFractionRing.ringHom_ext (A:=B K)
  intro x
  change chart ha (shrink hb hn (inc K x)) = magnify hn (chart ht (inc K x))
  rw [shrink_inc,chart_inc,chart_inc,magnify_series]
  exact congrArg (series K) (DFunLike.congr_fun (change_scale ha hb ht) x)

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

theorem local_order {x : W K} {q : ℕ} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : series K f / series K g = x ^ q) :
    f.order.toNat ≡ g.order.toNat [MOD q] := by
  obtain ⟨u,v,hv,hz⟩ := IsFractionRing.div_surjective (A:=K⟦X⟧) x
  have hn := nonZeroDivisors.ne_zero hv
  change series K u / series K v = x at hz
  rw [← hz,div_pow] at h
  have he := (div_eq_div_iff (series_ne hg) (pow_ne_zero q (series_ne hn))).mp h
  rw [← map_pow,← map_pow,← map_mul,← map_mul] at he
  have e := series_inj he
  have hu : u^q ≠ 0 := by
    intro h0
    rw [h0,zero_mul] at e
    exact mul_ne_zero hf (pow_ne_zero _ hn) e
  have t := congrArg (fun r : K⟦X⟧ ↦ r.order.toNat) e
  dsimp only at t
  have finite {z : K⟦X⟧} (ht : z ≠ 0) := (order_finite_iff_ne_zero.mpr ht).ne
  rw [order_mul,order_mul,ENat.toNat_add (finite hf) (finite (pow_ne_zero _ hn)),
    ENat.toNat_add (finite hu) (finite hg),order_pow,order_pow,nsmul_eq_mul,nsmul_eq_mul,
    ENat.toNat_mul,ENat.toNat_mul,ENat.toNat_coe] at t
  unfold Nat.ModEq
  have he' := congrArg (fun i ↦ i % q) t
  simpa only [Nat.add_mod,Nat.mul_mod_right,zero_add,add_zero,Nat.mod_mod] using he'

theorem local_unit (_hf : f ≠ 0) (hg : g ≠ 0) {u : K⟦X⟧} (hu : IsUnit u)
    {q : ℕ} (hq : 0 < q)
    (h : (series K f / series K g)^q = series K u) :
    f.order.toNat = g.order.toNat := by
  rw [div_pow,← map_pow,← map_pow,div_eq_iff (series_ne (pow_ne_zero _ hg)),← map_mul] at h
  have e := congrArg (fun r : K⟦X⟧ ↦ r.order.toNat) (series_inj h)
  dsimp only at e
  rw [order_mul, order_zero_of_unit hu, zero_add, order_pow, order_pow, nsmul_eq_mul,
    nsmul_eq_mul, ENat.toNat_mul, ENat.toNat_mul, ENat.toNat_coe] at e
  exact Nat.eq_of_mul_eq_mul_left hq e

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

open scoped Classical

theorem ratio {L : Type v} [Field L] {q i j : ℕ} {x : L} (hx : x ≠ 0) (h : i ≡ j [MOD q]) :
    ∃ z : L, x^i / x^j = z^q := by
  refine ⟨x^(i/q) / x^(j/q),?_⟩
  have he (n : ℕ) : x^n = x^(n%q) * (x^(n/q))^q := by
    rw [← pow_mul,Nat.mul_comm,← pow_add,Nat.mod_add_div]
  rw [he i,he j,show i%q=j%q from h,div_pow,mul_div_mul_left _ _ (pow_ne_zero _ hx)]

theorem inc_product (s : Multiset K) (J : Finset K) (h : s.toFinset ⊆ J) :
    inc K (product s) = ∏ a ∈ J, inc K (lin a)^s.count a := by
  rw [product,Finset.prod_multiset_map_count,map_prod]
  simp only [map_pow]
  apply Finset.prod_subset h
  intro a _ ha
  rw [Multiset.count_eq_zero_of_not_mem (by simpa using ha),pow_zero]

theorem product_power {q : ℕ} {s t : Multiset K}
    (h : ∀ a, s.count a ≡ t.count a [MOD q]) :
    ∃ z : F K, inc K (product s) / inc K (product t) = z^q := by
  have he (a : K) : ∃ z : F K,
      inc K (lin a)^s.count a / inc K (lin a)^t.count a = z^q := ratio (inc_ne (lin_ne a)) (h a)
  choose z hz using he
  let J := s.toFinset ∪ t.toFinset
  refine ⟨∏ a ∈ J, z a, ?_⟩
  rw [inc_product s J Finset.subset_union_left,inc_product t J Finset.subset_union_right,
    ← Finset.prod_div_distrib,← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ hz i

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

open scoped Classical
variable [CompleteSpace K]

/-- The possible zeroes and poles on the open disc are listed after shrinking. -/
structure Expression (x : F K) (s t : Multiset K) (v : B K) : Prop where
  vs : Dominant v.val
  small_left : ∀ a ∈ s, ‖a‖ < 1
  small_right : ∀ a ∈ t, ‖a‖ < 1
  form : x = inc K (product s * v) / inc K (product t)

theorem present [IsAlgClosed K] (ha : ‖a‖ < 1) (hn : a ≠ 0)
    {x : F K} (hx : x ≠ 0) : ∃ s t v, Expression (shrink ha.le hn x) s t v := by
  obtain ⟨m,n,h,h'⟩ := IsFractionRing.div_surjective (A:=B K) x
  change inc K m / inc K n = x at h'
  have hm : m ≠ 0 := by intro e; apply hx;rw [← h',e,map_zero,zero_div]
  obtain ⟨s,u,hs,hu,h₁⟩ := factor ha m hn hm
  obtain ⟨t,w,ht,hw,h₂⟩ := factor ha n hn (nonZeroDivisors.ne_zero h)
  let y : B K := ⟨w.val⁻¹,_,hw.inv.bound⟩
  have he : w*y = 1 := Subtype.ext (PowerSeries.mul_inv_cancel _ hw.nz)
  have hy : inc K w * inc K y = 1 := by rw [← map_mul,he,map_one]
  refine ⟨s,t,u*y,hu.mul hw.inv,hs,ht,?_⟩
  rw [← h',map_div₀,shrink_inc,shrink_inc,h₁,h₂,map_mul,map_mul,map_mul,map_mul,
    div_eq_div_iff (mul_ne_zero (inc_ne (product_ne t)) (left_ne_zero_of_mul_eq_one hy))
      (inc_ne (product_ne t))]
  change _ = _ * (inc K (product t) * inc K w)
  calc
    _ = inc K (product s)*inc K u*inc K (product t)*(inc K w*inc K y) := by rw [hy,mul_one]
    _ = _ := by ring

theorem at_chart {x : F K} {s t : Multiset K} {v : B K} (h : Expression x s t v)
    (ha : ‖a‖ < 1) :
    ∃ u w : K⟦X⟧, u ≠ 0 ∧ w ≠ 0 ∧ u.order.toNat = s.count a ∧ w.order.toNat = t.count a ∧
      chart ha x = series K u / series K w := by
  refine ⟨expansion ha (product s * v), expansion ha (product t), ?_, ?_, ?_, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (expansion_inj ha)).mpr (mul_ne_zero (product_ne _) h.vs.unit.ne_zero)
  · exact (map_ne_zero_iff _ (expansion_inj ha)).mpr (product_ne _)
  · rw [count_order_unit ha h.vs,ENat.toNat_coe]
  · rw [count_order ha,ENat.toNat_coe]
  rw [h.form,map_div₀,chart_inc,chart_inc]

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

open scoped Classical
variable [CompleteSpace K]
def Normal (x : B K) : Prop := Ball 1 x.val ∧ constantCoeff K x.val = 1

theorem Normal.dom {x : B K} (h : Normal x) : Dominant x.val :=
  ⟨by rw [h.2];exact one_ne_zero,by rw [h.2,norm_one];exact h.1⟩

theorem Normal.scale {x : B K} (h : Normal x) (ha : ‖a‖ ≤ 1) :
    Normal (scaling ha x) := by
  rw [Normal,scaling_at,const_rescale]
  exact ⟨h.1.rescale ha,h.2⟩

def LocallyPower (q : ℕ) (x : F K) : Prop :=
  ∀ a : K, ∀ ha : ‖a‖ < 1, ∃ u : W K, chart ha x = u^q

theorem LocallyPower.shrink {x : F K} {q : ℕ} (h : LocallyPower q x)
    (hb : ‖b‖ ≤ 1) (hn : b ≠ 0) : LocallyPower q (Disc.shrink hb hn x) := by
  intro a ha
  have ht : ‖b*a‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt ha
  obtain ⟨v,hv⟩ := h _ ht
  exact ⟨_,by rw [chart_shrink ha hb hn ht,hv,map_pow]⟩

theorem normalized [IsAlgClosed K] {v : B K} (hv : Dominant v.val) {q : ℕ} (hq : 0 < q) :
    ∃ (u : B K) (z : F K), Normal u ∧ inc K v = inc K u * z ^ q := by
  let e := constantCoeff K v.val
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq e hq
  let u := const K e⁻¹ * v
  have hu : Normal u := by
    refine ⟨hv.normalize,?_⟩
    change constantCoeff K (C K e⁻¹ * v.val) = 1
    rw [map_mul,constantCoeff_C]
    exact inv_mul_cancel₀ hv.nz
  have he : v = u * const K e := by
    unfold u
    rw [mul_comm,← mul_assoc,← map_mul,mul_inv_cancel₀ hv.nz,map_one,one_mul]
  exact ⟨u,inc K (const K t),hu,by rw [← map_pow,← map_pow,ht,← map_mul,← he]⟩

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

open scoped Classical
variable [CompleteSpace K] [IsAlgClosed K] {q : ℕ} {x : F K}

theorem Expression.support {s t : Multiset K} {v : B K} (h : Expression x s t v) (a : K)
    (ha : ¬ ‖a‖ < 1) : s.count a = t.count a := by
  rw [Multiset.count_eq_zero_of_not_mem (fun hm ↦ ha (h.small_left _ hm)),
    Multiset.count_eq_zero_of_not_mem (fun hm ↦ ha (h.small_right _ hm))]

theorem representative (hq : 0 < q) (hx : x ≠ 0) (h : LocallyPower q x)
    (ha : ‖a‖ < 1) (hn : a ≠ 0) :
    ∃ (u : B K) (z : F K), Normal u ∧ shrink ha.le hn x = inc K u * z ^ q := by
  obtain ⟨s,t,v,hv⟩ := present ha hn hx
  have all (b : K) : s.count b ≡ t.count b [MOD q] := by
    by_cases hb : ‖b‖ < 1
    · obtain ⟨m,n,hm,hn',hs,ht,he⟩ := at_chart hv hb
      obtain ⟨w,hw⟩ := h.shrink ha.le hn b hb
      rw [← hs,← ht]
      exact local_order hm hn' (he.symm.trans hw)
    rw [hv.support b hb]
  obtain ⟨y,hy⟩ := product_power all
  obtain ⟨u,z,hu,hz⟩ := normalized hv.vs hq
  refine ⟨u,z*y,hu,?_⟩
  rw [hv.form,map_mul,hz,mul_pow,← hy]
  ring

theorem regular_root {w : B K} (hq : 0 < q)
    (hw : Dominant w.val) (he : x^q = inc K w)
    (ha : ‖a‖ < 1) (hn : a ≠ 0) :
    ∃ v : B K, Dominant v.val ∧ shrink ha.le hn x = inc K v := by
  have hx : x ≠ 0 := by
    intro h
    rw [h,zero_pow hq.ne'] at he
    exact inc_ne hw.unit.ne_zero he.symm
  obtain ⟨s,t,v,hv⟩ := present ha hn hx
  have hq' : shrink ha.le hn x ^ q = inc K (scaling ha.le w) := by
    rw [← map_pow,he,shrink_inc]
  have heq : s = t := by
    ext b
    by_cases hb : ‖b‖ < 1
    · obtain ⟨m,n,hm,hn',hs,ht,e⟩ := at_chart hv hb
      rw [← hs,← ht]
      have hu : Dominant (scaling ha.le w).val := hw.rescale ha.le
      apply local_unit hm hn' (hu.unit.map (expansion hb)) hq
      rw [← e,← map_pow,hq',chart_inc]
    exact hv.support b hb
  refine ⟨v,hv.vs,?_⟩
  rw [hv.form,heq,map_mul,mul_comm,mul_div_cancel_right₀ _ (inc_ne (product_ne t))]

end BUFM.Motion.Disc
end



#print axioms BUFM.Motion.Disc.representative
#print axioms BUFM.Motion.Disc.regular_root

