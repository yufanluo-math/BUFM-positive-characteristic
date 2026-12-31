import ConjugatePolynomial
import CoreBatch00711
import CoreBatch00715


-- CoefficientDisplacement
section


/-! # A comparison at the moving uniformizer uses only the constant coefficient -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable [CompleteSpace C] (S : Sheet U W)

open Polynomial

theorem constant_move (hg : g ∉ W) :
    let z := (A.low U S.pts).coeff 0
    A.act g z - z ≠ 0 ∧ depth (A.act g z-z) = A.step W + A.t W g := by
  obtain ⟨hne,hd⟩ := A.low_parameter S
  refine ⟨?_,A.t_param hg (A.low_fixed S 0) hne hd⟩
  intro h
  have hh := slow_fixed (A:=A) (g:=g) (x:=(A.low U S.pts).coeff 0)
    (sub_eq_zero.mp h) (A.t W g+1)
  linarith [A.le_t hg (A.from_parameter (A.low_fixed S 0) hne hd hh (A.pi_mem W))]

theorem move_coeff (g : G) (i : ℕ) :
    let z := (A.low U S.pts).coeff i
    Deep (A.step W + A.t W g) (A.act g z-z) := by
  by_cases hz : (A.low U S.pts).coeff i = 0
  · simp only [hz,map_zero,sub_self];exact Deep.zero _
  exact Deep.mono (A.rate (A.low_fixed S i) g)
    (add_le_add ((A.low_deep S i).le hz) le_rfl)

theorem move_tail (g : G) :
    let F := A.low U S.pts
    let b := A.act g (A.pi U)
    Deep (A.step W+A.t W g+A.step U)
      (A.act g (F.eval (A.pi U))-F.eval b-(A.act g (F.coeff 0)-F.coeff 0)) := by
  let F := A.low U S.pts
  let b := A.act g (A.pi U)
  dsimp only
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range,map_sum,
    ← Finset.sum_sub_distrib,Finset.sum_range_succ',pow_zero,pow_zero,mul_one,add_sub_cancel_right]
  apply Deep.sum
  intro i _
  rw [map_mul,map_pow,← sub_mul]
  have hp : Deep (A.step U) (b^(i+1)) := by
    have he : depth b = A.step U := A.eq_depth g _
    refine (Deep.self _).mono ?_
    rw [depth_pow,he,Nat.cast_succ,add_mul,one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (A.step_pos _).le)
  exact Deep.mul (A.move_coeff S g (i+1)) hp

theorem move (hg : g ∉ W) :
    depth ((A.poly U S.pts).eval (A.act g (A.pi U))) = A.step W+A.t W g := by
  obtain ⟨hne,hdepth⟩ := A.constant_move S hg
  have h := (A.move_tail S g).eq_norm hne (by rw [hdepth];linarith [A.step_pos U])
  rw [low,eval_sub,eval_sub,A.eval_pi S,eval_pow,eval_pow,eval_X,eval_X,
    map_sub,map_zero,map_pow,show ∀ x y : C, 0-y-(x-y) = -x from fun x y ↦ by ring,
    norm_neg] at h
  exact (depth_norm h).trans hdepth

end BUFM.Sen.Action
end

end


-- DisplacementSum
section


/-! # Displacement of a coset as a sum of displacements upstairs -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable [CompleteSpace C] (S : Sheet U W)

theorem coset_nonzero (hg : g ∉ W) {i : G} (hi : i ∈ S.pts) :
    g*i ∉ U := by
  intro he
  exact hg (by simpa using mul_mem (S.le he) (inv_mem (S.sub i hi)))

theorem coset_norm (U : OpenSubgroup G) (g i : G) :
    ‖A.act g⁻¹ (A.pi U) - A.act i (A.pi U)‖ = ‖A.act (g*i) (A.pi U) - A.pi U‖ := by
  rw [← A.norm g (A.act g⁻¹ (A.pi U)-_),map_sub,← A.comp,← A.comp,mul_inv_cancel,
    A.unit,norm_sub_rev]

/-- No normality or commutativity is necessary. The valuation is absolute,
so the normalization on a coset is a sum. -/
theorem coset (hg : g ∉ W) : ∑ i ∈ S.pts, A.t U (g*i) = A.t W g := by
  have hne : g⁻¹ ∉ W := by simpa using hg
  have he := A.move S hne
  have hx : ∀ i ∈ S.pts, A.act g⁻¹ (A.pi U) - A.act i (A.pi U) ≠ 0 := by
    intro i hi
    rw [← norm_ne_zero_iff,A.coset_norm,norm_ne_zero_iff]
    exact A.diff_ne (coset_nonzero S hg hi)
  rw [A.eval_poly S,depth_prod _ hx,A.t_inv] at he
  have hn : ∀ i, depth (A.act g⁻¹ (A.pi U) - A.act i (A.pi U)) =
      A.step U + A.t U (g*i) :=
    fun i ↦ (depth_norm (A.coset_norm U g i)).trans (A.depth_diff U _)
  simp only [hn,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← A.index S] at he
  exact add_left_cancel he

theorem level_mono [CompactSpace G] [ContinuousMul G] (h : U ≤ W) (hg : g ∉ W) :
    A.t U g ≤ A.t W g := by
  let T := Sheet.choose h
  obtain ⟨i,hi,hti⟩ := T.hit 1 (one_mem W)
  have he := A.t_right U g (q1.mp hti)
  rw [← A.coset T hg,← he]
  exact Finset.single_le_sum (f:=fun j ↦ A.t U (g*j))
    (fun j hj ↦ A.nonneg (coset_nonzero T hg hj)) hi

end BUFM.Sen.Action
end

end


-- RatioIteration
section



/-! # Small relative displacements and iteration of a nearly constant ratio -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable {p n : ℕ} {z : C}

theorem translate (g : G) (h : Deep a x) : Deep a (A.act g x) := by
  rw [Deep,A.norm];exact h

theorem ratio_unit (g : G) (hx : x ≠ 0) : ‖A.act g x / x‖ = 1 := by
  rw [norm_div,A.norm,div_self (norm_ne_zero_iff.mpr hx)]

theorem ratio_iter (hx : x ≠ 0) (hz : ‖z‖ = 1)
    (he : ∀ i : ℕ, Deep a (A.act (g^i) (A.act g x / x) - z)) (n : ℕ) :
    Deep a (A.act (g^n) x / x - z^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,A.unit,div_self hx,sub_self]
    exact Deep.zero _
  | succ n ih =>
    have h₁ : Deep 0 (A.act (g^n) x / x) := integral_iff.mpr (A.ratio_unit _ hx).le
    have h₂ : Deep 0 z := integral_iff.mpr hz.le
    have h := (he n).mul h₁
    have h' := h₂.mul ih
    rw [add_zero] at h
    rw [zero_add] at h'
    have e : A.act (g^n) (A.act g x/x) * (A.act (g^n) x/x) = A.act (g^(n+1)) x/x := by
      rw [map_div₀,← A.comp,← pow_succ,div_mul_div_cancel₀ ((map_ne_zero _).mpr hx)]
    rw [pow_succ' z,← e,show ∀ b c d : C, b*c-z*d = (b-z)*c+z*(c-d) from fun _ _ _ ↦ by ring]
    exact h.add h'

theorem ratio_small (hx : x ≠ 0) (hp : p.Prime) (hs : ‖(p:C)‖ < 1)
    (hg : A.act (g^p) x = x) : ‖A.act g x / x - 1‖ < 1 := by
  apply prime_reduction hp hs (A.ratio_unit g hx).le
  let u := A.act g x / x
  obtain ⟨c,hc,hδ⟩ := A.lift u (A.ratio_unit _ hx)
  obtain ⟨a,ha,hd⟩ : ∃ a : ℝ, 0 < a ∧ Deep a (c-u) := by
    rcases eq_or_ne (c-u) 0 with hz|hz
    · exact ⟨1,one_pos,by rw [hz];exact Deep.zero _⟩
    exact ⟨_,(depth_gt hz).mpr hδ,Deep.self _⟩
  have e : ∀ i : ℕ, Deep a (A.act (g^i) u - u) := by
    intro i
    have h := A.translate (g^i) hd
    rw [map_sub,hc] at h
    simpa only [sub_sub_sub_cancel_left] using hd.sub h
  have h := A.ratio_iter hx (A.ratio_unit g hx) e p
  rw [hg,div_self hx] at h
  rw [norm_sub_rev]
  refine lt_of_le_of_lt h ?_
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)

theorem t_ratio (U : OpenSubgroup G) (hg : g ∉ U) :
    depth (A.act g (A.pi U) / A.pi U - 1) = A.t U g := by
  rw [div_sub_one (A.pi_ne _),depth_div (A.diff_ne hg) (A.pi_ne _)]
  rfl

theorem t_pos (hp : p.Prime) (hs : ‖(p:C)‖ < 1) (hg : g ∉ U) (hn : g^p ∈ U) :
    0 < A.t U g := by
  rw [← A.t_ratio U hg]
  refine (depth_gt ?_).mpr (A.ratio_small (A.pi_ne _) hp hs (A.fix (A.pi_mem U) hn))
  rw [div_sub_one (A.pi_ne _)]
  exact div_ne_zero (A.diff_ne hg) (A.pi_ne U)

end BUFM.Sen.Action
end

end


-- OptimalApproximation
section


/-! # A best approximation over the lower field -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable {p n : ℕ} {z : C}

theorem diff_lower (hw : U ≤ W) (hg : g ∈ W) (hx : x ∈ A.K U)
    (hne : A.act g x ≠ x) (hy : y ∈ A.K W) :
    x-y ≠ 0 ∧ depth (x-y) ≤ depth (A.act g x-x) := by
  have he : A.act g (x-y)-(x-y) = A.act g x-x := by rw [map_sub,A.fix hy hg]; ring
  have h := A.unrestricted g (x-y)
  rw [Slow,he,add_zero] at h
  exact ⟨sub_ne_zero.mpr (fun hxy ↦ hne (by rw [hxy,A.fix hy hg])),h.le (sub_ne_zero.mpr hne)⟩

theorem nearest (hw : U ≤ W) (hg : g ∈ W) (hx : x ∈ A.K U)
    (hne : A.act g x ≠ x) : ∃ y ∈ A.K W,
    ∀ z ∈ A.K W, depth (x-z) ≤ depth (x-y) := by
  let P : ℤ → Prop := fun i ↦ ∃ y ∈ A.K W, depth (x-y) = (i:ℝ)*A.step U
  have h : ∀ y ∈ A.K W, ∃ i : ℤ, depth (x-y) = (i:ℝ)*A.step U :=
    fun y hy ↦ A.exponent (sub_mem hx (A.of_le hw hy)) (A.diff_lower hw hg hx hne hy).1
  obtain ⟨i,hi⟩ := h 0 (zero_mem _)
  obtain ⟨b,hb⟩ := exists_int_ge (depth (A.act g x-x)/A.step U)
  have hb' : ∀ j, P j → j ≤ b := by
    rintro j ⟨y,hy,hj⟩
    apply Int.cast_le (R:=ℝ) |>.mp
    apply le_trans _ hb
    rw [le_div_iff₀ (A.step_pos U),← hj]
    exact (A.diff_lower hw hg hx hne hy).2
  obtain ⟨j,⟨y,hy,hj⟩,hmax⟩ := Int.exists_greatest_of_bdd (P:=P)
    ⟨b,hb'⟩ ⟨i,0,zero_mem _,hi⟩
  refine ⟨y,hy,?_⟩
  intro z hz
  obtain ⟨k,hk⟩ := h z hz
  rw [hj,hk]
  exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (hmax k ⟨_,hz,hk⟩)) (A.step_pos U).le

theorem missing_digit (hw : U ≤ W) (hg : g ∈ W) (hx : x ∈ A.K U)
    (hne : A.act g x ≠ x) (hy : y ∈ A.K W)
    (opt : ∀ z ∈ A.K W, depth (x-z) ≤ depth (x-y))
    {u : C} (hu : u ∈ A.K W) (hu' : u ≠ 0) :
    depth (x-y) ≠ depth u := by
  intro h
  have h₀ := (A.diff_lower hw hg hx hne hy).1
  obtain ⟨c,hc,_,_,hr⟩ := A.leading h₀ hu' h
  have hi : y+c*u ∈ A.K W :=
    add_mem hy (mul_mem (show c ∈ A.K W from fun g _ ↦ hc g) hu)
  rw [sub_sub] at hr
  exact (not_lt.mpr (opt _ hi)) (hr.resolve_left (A.diff_lower hw hg hx hne hi).1)

theorem prime_digit (hw : U ≤ W) (hg : g ∈ W) (hx : x ∈ A.K U)
    (hne : A.act g x ≠ x) (h0 : 0 ≤ depth x) (he : A.step W = (p:ℝ)*A.step U) :
    ∃ y ∈ A.K W, x-y ≠ 0 ∧ ∃ n : ℕ, ¬ p ∣ n ∧ depth (x-y) = depth (A.pi U^n) := by
  obtain ⟨y,hy,opt⟩ := A.nearest hw hg hx hne
  have hz := (A.diff_lower hw hg hx hne hy).1
  have h' := opt 0 (zero_mem _)
  rw [sub_zero] at h'
  obtain ⟨n,hn⟩ := A.exponent_nat (sub_mem hx (A.of_le hw hy)) hz (h0.trans h')
  refine ⟨y,hy,hz,n,?_,by rw [depth_pow];exact hn⟩
  rintro ⟨i,rfl⟩
  apply A.missing_digit hw hg hx hne hy opt (pow_mem (A.pi_mem W) i)
    (pow_ne_zero _ (A.pi_ne _))
  rw [depth_pow,hn,Nat.cast_mul]
  change (p:ℝ) * i * A.step U = _ * A.step W
  rw [he];ring

end BUFM.Sen.Action
end

end


-- SharpDifference
section


/-! # Exact displacement at prime-to-p leading exponent -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable {p n : ℕ} {z : C}

theorem pure_difference (hp : p.Prime) (hs : ‖(p:C)‖ < 1)
    (hg : g ∉ U) (hgp : g^p ∈ U) (hn : ¬p ∣ n) :
    A.act g (A.pi U ^ n) - A.pi U ^ n ≠ 0 ∧
    depth (A.act g (A.pi U ^ n) - A.pi U ^ n) = depth (A.pi U ^ n) + A.t U g := by
  have hne : A.act g (A.pi U) / A.pi U - 1 ≠ 0 := by
    rw [div_sub_one (A.pi_ne _)]
    exact div_ne_zero (A.diff_ne hg) (A.pi_ne _)
  have hm := power_move hne
    (by rw [A.t_ratio U hg]; exact A.t_pos hp hs hg hgp)
    (coprime_norm hs (hp.coprime_iff_not_dvd.mpr hn))
  have hn' := pow_ne_zero n (A.pi_ne U)
  rw [sub_add_cancel,div_pow,div_sub_one hn',← map_pow,A.t_ratio U hg] at hm
  have hd : A.act g (A.pi U ^ n) - A.pi U ^ n ≠ 0 :=
    fun e ↦ hm.1 (by rw [e,zero_div])
  rw [depth_div hd hn'] at hm
  exact ⟨hd,by linarith [hm.2]⟩

theorem exact_difference (hp : p.Prime) (hs : ‖(p:C)‖ < 1)
    (hg : g ∉ U) (hgp : g^p ∈ U) (hn : ¬p ∣ n) (hx : x ∈ A.K U)
    (hx' : x ≠ 0) (he : depth x = depth (A.pi U^n)) :
    depth (A.act g x-x) = depth x + A.t U g := by
  let y := A.pi U^n
  have hy : y ∈ A.K U := pow_mem (A.pi_mem U) n
  obtain ⟨c,hc,hc',hc0,hr⟩ := A.leading_fixed hx hx' hy (pow_ne_zero _ (A.pi_ne _)) he
  obtain ⟨hne,hd⟩ := A.pure_difference hp hs hg hgp hn
  have ht : depth (c*(A.act g y-y)) = depth x + A.t U g := by
    rw [depth_mul hc' hne,hc0,zero_add]
    exact hd.trans (by rw [he])
  have hm : x-c*y ∈ A.K U :=
    sub_mem hx (mul_mem (show c ∈ A.K U from fun t _ ↦ hc t) hy)
  have h₁ : Deep (depth x+A.step U+A.t U g) ((A.act g x-x)-c*(A.act g y-y)) := by
    rw [show (A.act g x-x)-c*(A.act g y-y) = A.act g (x-c*y)-(x-c*y) by
      rw [map_sub,map_mul,hc];ring]
    rcases eq_or_ne (x-c*y) 0 with hz|hz
    · rw [hz,map_zero,sub_self];exact Deep.zero _
    exact Deep.mono (A.rate hm g) (add_le_add (hr.le hz) le_rfl)
  exact (depth_norm (h₁.eq_norm (mul_ne_zero hc' hne) (by rw [ht];linarith [A.step_pos U]))).trans ht

theorem best_depth (hp : p.Prime) (hs : ‖(p:C)‖ < 1) (hw : U ≤ W)
    (hg : g ∈ W) (hgu : g ∉ U) (hgp : g^p ∈ U) (hx : x ∈ A.K U)
    (hne : A.act g x ≠ x) (h0 : 0 ≤ depth x) (he : A.step W = (p:ℝ)*A.step U) :
    ∃ y ∈ A.K W, x-y ≠ 0 ∧ depth (x-y)+A.t U g = depth (A.act g x-x) := by
  obtain ⟨y,hy,hz,n,hn,hd⟩ := A.prime_digit hw hg hx hne h0 he
  have h := A.exact_difference hp hs hgu hgp hn (sub_mem hx (A.of_le hw hy)) hz hd
  rw [show A.act g (x-y)-(x-y) = A.act g x-x by rw [map_sub,A.fix hy hg];ring] at h
  exact ⟨y,hy,hz,h.symm⟩

end BUFM.Sen.Action
end

end


-- CyclicRates
section



/-! # Generators of the same cyclic orbit have equal displacement -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable {p n : ℕ} {z : C}

theorem stable [CompleteSpace C] (hh : Stable U g) (hx : x ∈ A.K U) : A.act g x ∈ A.K U := by
  intro i hi
  rw [← A.comp]
  exact A.same_act hx (hh i hi)

theorem reverse (h : A.Slow g a x) : A.Slow g⁻¹ a x := by
  have ht := A.translate g⁻¹ (Deep.neg h)
  rw [map_neg,map_sub,← A.comp,inv_mul_cancel,A.unit,neg_sub] at ht;exact ht

theorem powers (h : A.Slow g a x) (i : ℤ) : A.Slow (g^i) a x := by
  cases i with
  | ofNat i => rw [Int.ofNat_eq_coe,zpow_natCast];exact h.iter _
  | negSucc i => rw [zpow_negSucc];exact A.reverse (h.iter _)

theorem coprime_return {i : ℕ} (h : g^n ∈ U) (hi : n.Coprime i)
    (hx : x ∈ A.K U) (hs : A.Slow (g^i) a x) : A.Slow g a x := by
  obtain ⟨b,c,he⟩ := hi.isCoprime
  have h₁ := (A.powers (slow_fixed (A.fix hx h) a) b).comp (A.powers hs c)
  rw [← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,← zpow_add,
    mul_comm _ b,mul_comm (i:ℤ) c,he,zpow_one] at h₁
  exact h₁

theorem same_rate {i : ℕ} (h : g^n ∈ U) (hi : n.Coprime i) (hg : g ∉ U) :
    A.t U (g^i) = A.t U g := by
  have h' : g^i ∉ U := by
    intro ht
    have hl := A.coprime_return h hi (A.pi_mem U)
      (slow_fixed (A.fix (A.pi_mem U) ht) (A.t U g + 1))
    linarith [A.le_t hg hl]
  exact le_antisymm (A.le_t hg (A.coprime_return h hi (A.pi_mem U)
    (A.rate (A.pi_mem U) (g^i)))) (A.t_pow h')

theorem cycle_index [CompleteSpace C] (T : Cycle U W g n) :
    A.step W = (n:ℝ) * A.step U := by
  rw [A.index T.sheet,T.card]

theorem short_rate [CompleteSpace C] (hp : p.Prime)
    (T : Cycle U W (g^p) p) (hg : g ∉ W) :
    A.t W g = (p:ℝ)*A.t U g := by
  have hu : g ∉ U := fun h ↦ hg (T.le h)
  have he : g^(p*p) ∈ U := by rw [pow_mul];exact T.period.ret
  rw [← A.coset T.sheet hg]
  have h : ∀ x ∈ T.sheet.pts, A.t U (g*x) = A.t U g := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [← pow_mul,← pow_succ']
    have hc : p.Coprime (p*i+1) := by simp
    exact A.same_rate he ((hc.symm.mul_right hc.symm).symm) hu
  rw [Finset.sum_congr rfl h,Finset.sum_const,T.card,nsmul_eq_mul]

end BUFM.Sen.Action
end

end


-- CyclicEigenvector
section


/-! # Eigenvectors for a cyclic quotient from independence of field automorphisms -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable {p n : ℕ} {z : C}
variable [CompleteSpace C]

def restriction (U : OpenSubgroup G) (g : G) : A.K U →* C :=
  (A.act g).toMonoidHom.comp (A.K U).subtype.toMonoidHom

theorem restrict_powers (h : Period U g n) :
    Function.Injective (fun i : Fin n ↦ A.restriction U (g^i.val)) := by
  intro i j he
  apply Fin.ext
  apply h.inj i.isLt j.isLt
  apply qe.mpr
  rw [← A.detects,A.comp]
  have hx : A.act (g^i.val) (A.pi U) = A.act (g^j.val) (A.pi U) :=
    DFunLike.congr_fun he ⟨A.pi U,A.pi_mem U⟩
  rw [← hx,← A.comp,inv_mul_cancel,A.unit]

theorem weighted_orbit (hn : 0 < n) (h : Period U g n) (z : C) :
    ∃ x ∈ A.K U, (∑ i ∈ Finset.range n, z^i * A.act (g^i) x) ≠ 0 := by
  by_contra! he
  let f := fun i : Fin n ↦ A.restriction U (g^i.val)
  have hi := (linearIndependent_monoidHom (A.K U) C).comp _ (A.restrict_powers h)
  have ho : ∑ i : Fin n, z^i.val • (⇑(f i)) = 0 := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    change ∑ i : Fin n, z^i.val * A.act (g^i.val) x.val = 0
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ z^i*A.act (g^i) x.val)]
    exact he _ x.property
  have h₀ := Fintype.linearIndependent_iff.mp hi (fun i ↦ z^i.val) ho ⟨0,hn⟩
  exact one_ne_zero (by simpa using h₀ : (1:C) = 0)

theorem cyclic_eigen (hn : 0 < n) (h : Period U g n) (hs : Stable U g)
    (hz : z ∈ A.K U) (he : A.act g z = z) (hz' : z^n = 1) (hne : z ≠ 0) :
    ∃ x ∈ A.K U, x ≠ 0 ∧ A.act g x = z*x := by
  obtain ⟨x,hx,hx'⟩ := A.weighted_orbit hn h z⁻¹
  let f (i : ℕ) := (z⁻¹)^i * A.act (g^i) x
  refine ⟨∑ i ∈ Finset.range n, f i,?_,hx',?_⟩
  · exact Subfield.sum_mem _ (fun i _ ↦ mul_mem (pow_mem (inv_mem hz) _)
      (A.stable (hs.pow i) hx))
  have h0 : f n = f 0 := by
    unfold f
    rw [A.fix hx h.ret,inv_pow,hz',inv_one,pow_zero,pow_zero,A.unit]
  have ht := (Finset.sum_range_succ' f n).symm.trans (Finset.sum_range_succ f n)
  rw [h0] at ht
  have hsum := add_right_cancel ht
  rw [map_sum]
  conv_rhs => rw [← hsum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold f
  rw [map_mul,map_pow,map_inv₀,he,← A.comp,← pow_succ',pow_succ' (z⁻¹),
    mul_assoc z⁻¹,← mul_assoc z z⁻¹,mul_inv_cancel₀ hne,one_mul]

theorem bounded_vector (hx : x ∈ A.K U) (hx' : x ≠ 0) (he : A.act g x = z*x) :
    ∃ y ∈ A.K U, y ≠ 0 ∧ 0 ≤ depth y ∧ A.act g y = z*y := by
  obtain ⟨a,ha,ha',hp⟩ := A.small
  obtain ⟨i,hi⟩ := exists_nat_ge (-depth x / depth a)
  refine ⟨a^i*x,mul_mem (pow_mem (show a ∈ A.K U from fun g _ ↦ ha g) _) hx,
    mul_ne_zero (pow_ne_zero _ ha') hx',?_,?_⟩
  · rw [depth_mul (pow_ne_zero _ ha') hx',depth_pow]
    linarith [(div_le_iff₀ hp).mp hi]
  · rw [map_mul,map_pow,ha,he];ring

end BUFM.Sen.Action
end

end


-- CyclicPerturbation
section


/-! # A lower bound for the error of a scalar ratio around a periodic orbit -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable {p n : ℕ} {z : C}
variable [CompleteSpace C]

theorem near_power (h0 : 0 ≤ a) (hb : b ≤ a) (hb' : b ≤ depth (p:C))
    (hz : z ≠ 0) (hz' : depth z = 0) (hd : Deep a (x-z)) :
    Deep (a+b) (x^p-z^p) := by
  have h := hd.div z
  rw [hz',sub_zero,sub_div,div_self hz] at h
  have ht := two_terms h h0 p
  have he := (Deep.self (p:C)).mul h
  have h₁ := (ht.mono (add_le_add (le_refl a) hb)).add (he.mono
    (show a+b ≤ depth (p:C)+a by linarith))
  rw [sub_add_cancel,sub_add_cancel,div_pow] at h₁
  have h₂ := h₁.mul (Deep.self (z^p))
  rw [depth_pow,hz',mul_zero,add_zero,sub_mul,div_mul_cancel₀ _ (pow_ne_zero _ hz),one_mul] at h₂
  exact h₂

theorem estimate_ratio (h0 : 0 ≤ a) (hb : b ≤ a) (hb' : b ≤ depth (p:C))
    (ht : b ≤ A.t W g) (hst : Stable W g)
    (hy : y ∈ A.K W) (hy' : y ≠ 0) (he : A.act (g^p) y = y)
    (hz : z ∈ A.K W) (hz0 : z ≠ 0) (hz' : depth z = 0) (hf : A.act g z = z)
    (hd : Deep a (A.act g y/y-z)) : Deep (a+b) (z^p-1) := by
  let q := A.act g y/y
  have hm : q-z ∈ A.K W := sub_mem (div_mem (A.stable hst hy) hy) hz
  have hr : ∀ i : ℕ, Deep (a+b) (A.act (g^i) q-q) := by
    intro i
    have hi := (A.rate hm g).iter i
    have h₁ : A.act (g^i) z = z := by
      clear hi
      induction i with
      | zero => rw [pow_zero,A.unit]
      | succ i ih => rw [pow_succ,A.comp,hf]; exact ih
    by_cases hq : q-z = 0
    · rw [sub_eq_zero.mp hq,h₁,sub_self];exact Deep.zero _
    rw [Slow,map_sub,h₁,sub_sub_sub_cancel_right] at hi
    exact hi.mono (add_le_add (hd.le hq) ht)
  have h := A.ratio_iter hy' (A.ratio_unit g hy') hr p
  rw [he,div_self hy'] at h
  have h' := h.add (near_power h0 hb hb' hz0 hz' hd)
  rw [sub_add_sub_cancel] at h'
  simpa only [neg_sub] using h'.neg

theorem eigen_move (hx : x ≠ 0) (he : A.act g x=z*x) (hne : z ≠ 1) :
    A.act g x ≠ x ∧ depth (A.act g x-x) = depth (z-1)+depth x := by
  have hn := mul_ne_zero (sub_ne_zero.mpr hne) hx
  rw [← sub_ne_zero,he,show z*x-x = (z-1)*x by ring,depth_mul (sub_ne_zero.mpr hne) hx]
  exact ⟨hn,rfl⟩

theorem eigen_bound (hx : x ∈ A.K U) (hx' : x ≠ 0) (he : A.act g x=z*x) (hne : z ≠ 1) :
    A.t U g ≤ depth (z-1) := by
  obtain ⟨hn,hd⟩ := A.eigen_move hx' he hne
  linarith [Deep.le (A.rate hx g) (sub_ne_zero.mpr hn)]

theorem eigen_pow (he : A.act g x = z*x) (hf : A.act g z = z) (i : ℕ) :
    A.act (g^i) x = z^i*x := by
  induction i with
  | zero => rw [pow_zero,pow_zero,A.unit,one_mul]
  | succ i ih => rw [pow_succ' g,A.comp,ih,map_mul,map_pow,hf,he,pow_succ,mul_assoc]

end BUFM.Sen.Action
end

end


-- EigenApproximation
section


/-! # Loss under approximation of a cyclotomic eigenvector -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable {p n : ℕ} {z : C}
variable [CompleteSpace C]

theorem ratio_signal (hx : x ∈ A.K U) (hx' : x ≠ 0) (hy : y ∈ A.K U)
    (hs : x-y ≠ 0) (hd : depth x < depth (x-y)) (he : A.act g x = z*x) :
    y ≠ 0 ∧ Deep (depth (x-y)-depth x+A.t U g) (A.act g y/y-z) := by
  have hn : ‖y‖ = ‖x‖ := by
    apply Deep.eq_norm (r:=depth (x-y)) _ hx' hd
    simpa using (Deep.self (x-y)).neg
  have hy' : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hn];exact norm_ne_zero_iff.mpr hx')
  refine ⟨hy',?_⟩
  have hr : (x-y)/y ∈ A.K U := div_mem (sub_mem hx hy) hy
  have h := A.rate hr g
  have ht : A.act g ((x-y)/y)-(x-y)/y = (z - A.act g y/y)*(x/A.act g y) := by
    have hw := (map_ne_zero (A.act g)).mpr hy'
    rw [map_div₀,map_sub,he]
    field_simp <;> ring
  rw [Slow,ht,depth_div hs hy',depth_norm hn] at h
  have hw := (map_ne_zero (A.act g)).mpr hy'
  have hq := h.div (x / A.act g y)
  rw [mul_div_cancel_right₀ _ (div_ne_zero hx' hw),depth_div hx' hw,A.eq_depth,depth_norm hn,
    sub_self,sub_zero] at hq
  simpa only [neg_sub] using hq.neg

theorem cyclic_fixed (T : Cycle U W g n) (hx : x ∈ A.K U) (he : A.act g x = x) :
    x ∈ A.K W := by
  intro h hh
  obtain ⟨i,hi⟩ := T.cover h hh
  rw [A.same_act hx hi]
  clear hi
  induction i with
  | zero => rw [pow_zero,A.unit]
  | succ i ih => rw [pow_succ,A.comp,he,ih]

theorem pth_eigen (T : Cycle U W (g^p) p)
    (hx : x ∈ A.K U) (he : A.act g x = z*x)
    (hf : A.act g z = z) (hp : z^(p*p) = 1) : x^p ∈ A.K W := by
  apply A.cyclic_fixed T (pow_mem hx _)
  rw [map_pow,A.eigen_pow he hf,mul_pow,← pow_mul,hp,one_mul]

theorem approximate_eigen (hp : p.Prime) (hs : ‖(p:C)‖ < 1)
    (T : Cycle U W (g^p) p)
    (hx : x ∈ A.K U) (hx' : x ≠ 0) (h0 : 0 ≤ depth x) (he : A.act g x=z*x)
    (hf : A.act g z = z) (hn : z^p ≠ 1)
    (hb : A.t U (g^p) < depth (z^p-1)) :
    ∃ y ∈ A.K W, y ≠ 0 ∧
      Deep (depth (z^p-1) - A.t U (g^p) + A.t U g) (A.act g y/y-z) := by
  obtain ⟨hne,hd⟩ := A.eigen_move hx' (A.eigen_pow he hf p) hn
  obtain ⟨y,hy,hd',eq⟩ := A.best_depth hp hs T.le T.mem (T.period.ne hp.one_lt)
    T.period.ret hx hne h0 (A.cycle_index T)
  obtain ⟨hy',hy''⟩ := A.ratio_signal hx hx' (A.of_le T.le hy) hd' (by linarith) he
  exact ⟨y,hy,hy',hy''.mono (by linarith)⟩

end BUFM.Sen.Action
end

end


-- RootThreshold
section


/-! # A single depth threshold for the whole tower -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable [IsUltrametricDist C] {x y : C} {r s : ℝ} {p n : ℕ}
set_option linter.unusedSectionVars false

structure Roots (C : Type u) [NormedField C] (p : ℕ) where
  prime : p.Prime
  pos : 0 < depth (p:C)
  z : C
  pow : z^(p*p) = 1
  lower : z^p ≠ 1

namespace Roots

variable (R : Roots C p)

include R in
theorem small : ‖(p:C)‖ < 1 := by
  have h := R.pos
  have hn : (p:C) ≠ 0 := by
    intro he
    simp [he,depth] at h
  exact (depth_gt hn).mp h

theorem nz : R.z ≠ 0 := by
  intro h
  have hf := R.pow
  rw [h,zero_pow (mul_pos R.prime.pos R.prime.pos).ne'] at hf
  exact zero_ne_one hf

theorem norm : ‖R.z‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (mul_pos R.prime.pos R.prime.pos).ne').mp
  rw [← norm_pow,R.pow,norm_one,one_pow]

theorem unit : depth R.z = 0 := by simp [depth,R.norm]

abbrev c := depth (R.z^p-1)

theorem cpos : 0 < R.c := by
  apply (depth_gt (sub_ne_zero.mpr R.lower)).mpr
  apply prime_reduction R.prime R.small
  · rw [norm_pow,R.norm,one_pow]
  · rw [← pow_mul,R.pow,sub_self,norm_zero]
    exact one_pos

def Threshold (r : ℝ) : Prop := 0 < r ∧ r ≤ depth (p:C) ∧ r+r ≤ R.c

theorem exists_threshold (hr : 0 < r) : ∃ b, R.Threshold b ∧ b ≤ r := by
  refine ⟨min r (min (depth (p:C)) (R.c/2)),⟨lt_min hr (lt_min R.pos (half_pos R.cpos)),?_,?_⟩,
    min_le_left _ _⟩
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · have h : min r (min (depth (p:C)) (R.c/2)) ≤ R.c/2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith

end Roots

end BUFM.Sen
end

end


-- TwoCyclicLayers
section


/-! # A uniform displacement increment across a cyclic quotient of order p squared -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable {p n : ℕ} {z : C}
variable [CompleteSpace C]
variable (R : Roots C p)

/-- For the second layer of a cyclic extension of order p² the new
displacement is at least the old one divided by p plus a fixed increment,
as long as the old one is above this increment. -/
theorem cyclic_increment
    (T : Cycle U W (g^p) p) (hg : g ∉ W) (hs : Stable W g)
    (hs' : Stable U g) (h : Period U g (p*p))
    (hz : R.z ∈ A.K W) (hf : A.act g R.z = R.z)
    (hb : R.Threshold b) (ht : b ≤ A.t W g) :
    A.t U g + b ≤ A.t U (g^p) := by
  obtain ⟨x,hx,hx',he⟩ := A.cyclic_eigen (mul_pos R.prime.pos R.prime.pos) h hs'
    (A.of_le T.le hz) hf R.pow R.nz
  obtain ⟨x,hx,hx',h0,he⟩ := A.bounded_vector hx hx' he
  have h₁ : A.t W g ≤ R.c := by
    apply A.eigen_bound (A.pth_eigen T hx he hf R.pow) (pow_ne_zero _ hx') _ R.lower
    rw [map_pow,he,mul_pow]
  have h₂ : A.t U g + A.t U g ≤ A.t W g := by
    rw [A.short_rate R.prime T hg,← two_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast R.prime.two_le)
      (A.nonneg (fun h ↦ hg (T.le h)))
  by_contra! hlt
  have hu : A.t U (g^p) < R.c := by linarith [hb.2.2]
  obtain ⟨y,hy,hy',hd⟩ := A.approximate_eigen R.prime R.small T hx hx' h0 he hf R.lower hu
  let r := R.c - A.t U (g^p) + A.t U g
  have hr : b ≤ r := by unfold r; linarith [hb.2.2]
  have h₃ := A.estimate_ratio (hb.1.le.trans hr) hr hb.2.1 ht hs hy hy'
    (A.fix hy T.mem) hz R.nz R.unit hf hd
  have h₄ : r+b ≤ R.c := h₃.le (sub_ne_zero.mpr R.lower)
  unfold r at h₄
  linarith

theorem cyclic_persist
    (T : Cycle U W (g^p) p) (hg : g ∉ W) (hs : Stable W g)
    (hs' : Stable U g) (h : Period U g (p*p))
    (hz : R.z ∈ A.K W) (hf : A.act g R.z = R.z)
    (hb : R.Threshold b) (ht : b ≤ A.t W g) : b ≤ A.t U (g^p) :=
  (le_add_of_nonneg_left (A.nonneg (fun h ↦ hg (T.le h)))).trans
    (A.cyclic_increment R T hg hs hs' h hz hf hb ht)

end BUFM.Sen.Action
end

end


-- TruncatedDepth
section



/-! # Displacement capped at a real level -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable {p n : ℕ} {z : C}
variable [CompleteSpace C]

def cut (U : OpenSubgroup G) (a : ℝ) (g : G) : ℝ :=
  if g ∈ U then a else min a (A.t U g)

theorem cut_le (U : OpenSubgroup G) (a : ℝ) (g : G) : A.cut U a g ≤ a := by
  rw [cut];split
  · exact le_rfl
  · exact min_le_left _ _

theorem cut_out (a : ℝ) (hg : g ∉ U) : A.cut U a g ≤ A.t U g := by
  rw [cut,if_neg hg]; exact min_le_right _ _

theorem cut_eq (hg : g ∉ U) (h : A.t U g ≤ a) : A.cut U a g = A.t U g := by
  rw [cut,if_neg hg,min_eq_right h]

theorem cut_slow (U : OpenSubgroup G) (a : ℝ) (g : G) :
    A.Slow g (A.cut U a g) (A.pi U) := by
  by_cases h : g ∈ U
  · exact slow_fixed (A.fix (A.pi_mem U) h) _
  exact (A.rate (A.pi_mem U) g).mono (A.cut_out a h)

theorem below_cut (hab : a ≤ b) (h : A.Slow g a (A.pi U)) : a ≤ A.cut U b g := by
  rw [cut]; split
  · exact hab
  next he => exact le_min hab (A.le_t he h)

theorem cut_left (h₀ : A.Slow g a (A.pi U)) (h : G) : A.cut U a (g*h) = A.cut U a h := by
  apply le_antisymm
  · have h₁ := A.below_cut (A.cut_le U a (g*h))
      (((A.reverse h₀).mono (A.cut_le U a _)).comp (A.cut_slow U a (g*h)))
    rwa [inv_mul_cancel_left] at h₁
  exact A.below_cut (A.cut_le U a _) ((h₀.mono (A.cut_le U a h)).comp (A.cut_slow U a h))

theorem cut_same (U : OpenSubgroup G) (a : ℝ) (x y : G) (he : q U x = q U y) :
    A.cut U a x = A.cut U a y := by
  have h : x ∈ U ↔ y ∈ U := by rw [← q1,← q1,he]
  simp only [cut,h,A.t_same (qe.mp he)]

def height (S : Sheet U W) (a : ℝ) := ∑ g ∈ S.pts, A.cut U a g

theorem fixed_height (S : Sheet U W) (hg : g ∈ W) (a : ℝ) :
    ∑ i ∈ S.pts, A.cut U a (g*i) = A.height S a :=
  S.sum_translate hg _ (A.cut_same U a)

theorem coset_height (S : Sheet U W) (hi : h ∈ W)
    (hc : A.Slow (g*h) a (A.pi U)) :
    ∑ i ∈ S.pts, A.cut U a (g*i) = A.height S a := by
  rw [← A.fixed_height S (inv_mem hi) a]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  simpa only [mul_assoc,mul_inv_cancel_left] using A.cut_left hc (h⁻¹*i)

end BUFM.Sen.Action
end

end


-- DisplacementTower
section


/-! # The composition formula for ramification heights in a tower -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable {p n : ℕ} {z : C}
variable [CompleteSpace C]
variable (S : Sheet U W)

theorem height_mono (h : a ≤ b) : A.height S a ≤ A.height S b := by
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  exact A.below_cut ((A.cut_le U a i).trans h) (A.cut_slow U a i)

theorem height_upper (a : ℝ) : A.height S a ≤ S.pts.card * a := by
  have h := Finset.sum_le_sum (s:=S.pts) (fun i _ ↦ A.cut_le U a i)
  rwa [Finset.sum_const,nsmul_eq_mul] at h

theorem peak_height (hg : g ∉ W) :
    ∃ i ∈ S.pts, A.height S (A.t U (g*i)) = A.t W g ∧
      ∀ j ∈ S.pts, A.t U (g*j) ≤ A.t U (g*i) := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image S.pts (fun i ↦ A.t U (g*i))
    (Finset.card_pos.mp S.pos)
  refine ⟨i,hi,?_,hm⟩
  rw [← A.coset_height S (S.sub i hi) (A.rate (A.pi_mem U) (g*i)),← A.coset S hg]
  exact Finset.sum_congr rfl (fun j hj ↦ A.cut_eq (coset_nonzero S hg hj) (hm _ hj))

theorem fiber (a : ℝ) (g : G) :
    ∑ i ∈ S.pts, A.cut U a (g*i) = A.cut W (A.height S a) g := by
  by_cases h : g ∈ W
  · rw [A.fixed_height S h,cut,if_pos h]
  conv_rhs => rw [cut,if_neg h]
  obtain ⟨i,hi,h₁,h₂⟩ := A.peak_height S h
  rcases le_total a (A.t U (g*i)) with ha|ha
  · rw [A.coset_height S (S.sub _ hi) ((A.rate (A.pi_mem U) (g*i)).mono ha)]
    exact (min_eq_left ((A.height_mono S ha).trans h₁.le)).symm
  · rw [min_eq_right (h₁.ge.trans (A.height_mono S ha)),← A.coset S h]
    exact Finset.sum_congr rfl (fun j hj ↦ A.cut_eq (coset_nonzero S h hj) ((h₂ j hj).trans ha))

theorem tower (T : Sheet W V) (R : Sheet U V) (a : ℝ) :
    A.height R a = A.height T (A.height S a) := by
  unfold height
  rw [← S.nested T R _ (A.cut_same U a)]
  exact Finset.sum_congr rfl (fun i _ ↦ A.fiber S a i)

theorem top_height (hg : g ∉ W) (ha : ∀ i ∈ S.pts, A.t U (g*i) ≤ A.t U g) :
    A.height S (A.t U g) = A.t W g := by
  have he : A.Slow (g*1) (A.t U g) (A.pi U) := by rw [mul_one];exact A.rate (A.pi_mem U) g
  rw [← A.coset_height S (one_mem W) he,← A.coset S hg]
  exact Finset.sum_congr rfl (fun j hj ↦ A.cut_eq (coset_nonzero S hg hj) (ha _ hj))

end BUFM.Sen.Action
end

end


-- CyclicHeight
section


/-! # The height of a cyclic quotient of prime order -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable {p n : ℕ} {z : C}
variable [CompleteSpace C]

theorem cycle_rate (hp : p.Prime) (T : Cycle U W g p)
    (hh : h ∈ W) (hne : h ∉ U) : A.t U h = A.t U g := by
  obtain ⟨i,hi⟩ := T.cover h hh
  have hn : ¬ p ∣ i := by
    intro h'
    exact hne (q1.mp (hi.trans (q1.mpr ((T.period i).mpr h'))))
  rw [A.t_same (qe.mp hi.symm)]
  exact A.same_rate T.period.ret (hp.coprime_iff_not_dvd.mpr hn) (T.period.ne hp.one_lt)

theorem cycle_height (hp : p.Prime) (T : Cycle U W g p) (ha : a ≤ A.t U g) :
    A.height T.sheet a = (p:ℝ)*a := by
  have h : ∀ x ∈ T.sheet.pts, A.cut U a x = a := by
    intro x hx
    unfold cut
    split
    · rfl
    next h' => rw [A.cycle_rate hp T (T.sheet.sub _ hx) h',min_eq_left ha]
  unfold height
  rw [Finset.sum_congr rfl h,Finset.sum_const,T.card,nsmul_eq_mul]

theorem height_at_least (hp : p.Prime) (T : Cycle U W g p) (ha : b ≤ A.t U g)
    (hb : b ≤ a) : (p:ℝ)*b ≤ A.height T.sheet a :=
  (A.cycle_height hp T ha).ge.trans (A.height_mono _ hb)

theorem affine_tail (S : Sheet U W) (ha : ∀ i ∈ W, i ∉ U → A.t U i ≤ a)
    (hab : a ≤ b) : A.height S b + a = A.height S a + b := by
  obtain ⟨i,hi,he⟩ := S.hit 1 (one_mem W)
  have h : ∀ j ∈ S.pts.erase i, A.cut U b j = A.cut U a j := by
    intro j hj
    obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
    have hj'' : j ∉ U := fun h ↦ hne (S.inj hj' hi ((q1.mpr h).trans he.symm))
    have hl := ha j (S.sub _ hj') hj''
    rw [A.cut_eq hj'' (hl.trans hab),A.cut_eq hj'' hl]
  unfold height
  rw [← Finset.add_sum_erase _ (fun j ↦ A.cut U b j) hi,
      ← Finset.add_sum_erase _ (fun j ↦ A.cut U a j) hi,Finset.sum_congr rfl h]
  have hi' := q1.mp he
  rw [show A.cut U b i = b by rw [cut,if_pos hi'],show A.cut U a i = a by rw [cut,if_pos hi']]
  ring

theorem height_bound (S : Sheet U W) (hg : g ∉ W)
    (ha : A.t U g ≥ a) : A.height S a ≤ A.t W g := by
  rw [← A.coset_height S (one_mem W) (g:=g) (a:=a)
    (by rw [mul_one];exact (A.rate (A.pi_mem U) g).mono ha),← A.coset S hg]
  exact Finset.sum_le_sum (fun j hj ↦ A.cut_out a (coset_nonzero S hg hj))

theorem upper_bound (S : Sheet U W) (hg : g ∉ W)
    (ha : ∀ i ∈ W, A.t U (g*i) ≤ a) : A.t W g ≤ A.height S a := by
  obtain ⟨i,hi,he,_⟩ := A.peak_height S hg
  exact he.ge.trans (A.height_mono S (ha _ (S.sub _ hi)))

end BUFM.Sen.Action
end

end


-- HeightComparison
section


/-! # Comparison of the two intermediate fields in an elementary layer -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable {p n : ℕ} {z : C}
variable [CompleteSpace C]
variable (R : Roots C p)
variable [CompactSpace G] [ContinuousMul G]
variable {N Y : OpenSubgroup G}

/-- At the last displacement of gY over U, a representative either lies
in W or gives a displacement in N/W at least as large as its capped sum. -/
theorem two_paths (hp : p.Prime)
    (B : Sheet W N) (T : Cycle Y N h p) (D : Cycle U W h p)
    (L : Sheet U Y) (E : Sheet U N)
    (ha : ∀ x ∈ N, x ∉ W → A.t W x ≤ a) :
    ∃ m, A.height B m = (p:ℝ)*A.t Y h ∧ (m ≤ a ∨ m ≤ (p:ℝ)*A.t U h) := by
  obtain ⟨i,hi,he,_⟩ := A.peak_height L (T.period.ne hp.one_lt)
  let z := h*i
  have hz : z ∈ N := mul_mem T.mem (T.le (L.sub _ hi))
  have hu : z ∉ Y := fun h' ↦ T.period.ne hp.one_lt (by simpa [z] using mul_mem h' (inv_mem (L.sub _ hi)))
  refine ⟨A.height D.sheet (A.t U z),?_,?_⟩
  · rw [← A.tower D.sheet B E,A.tower L T.sheet E]
    change A.height T.sheet (A.height L (A.t U (h*i))) = _
    rw [he,A.cycle_height hp T le_rfl]
  by_cases hw : z ∈ W
  · right
    rw [A.cycle_rate hp D hw (fun e ↦ hu (L.le e)),A.cycle_height hp D le_rfl]
  left
  exact (A.height_bound D.sheet hw le_rfl).trans (ha _ hz hw)

theorem across_layer (hp : p.Prime)
    (B : Sheet W N) (T : Cycle Y N h p) (D : Cycle U W h p)
    (hy : U ≤ Y) (ha : ∀ x ∈ N, x ∉ W → A.t W x ≤ a)
    (ha' : 0 ≤ a) (hb : 0 < b)
    (hr : A.height B a + (p:ℝ)*b ≤ (p:ℝ)*A.t Y h) :
    b ≤ A.t U h := by
  obtain ⟨m,hm,hm'⟩ := A.two_paths hp B T D (Sheet.choose hy)
    (Sheet.choose (le_trans hy T.le)) ha
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h₁ : a < m := by
    by_contra! h
    linarith [A.height_mono B h,mul_pos hp' hb]
  have h₂ := A.affine_tail B ha h₁.le
  have h₃ := hm'.resolve_left (not_le.mpr h₁)
  apply le_of_mul_le_mul_left _ hp'
  linarith

/-- A maximal displacement modulo W detects a character whose lower
bound survives restriction to W. -/
theorem next_character (hw : W ≤ N) (hy : U ≤ Y)
    (T : Cycle Y N (g^p) p) (D : Cycle U W (g^p) p)
    (hg : g ∉ N) (hs : Stable N g)
    (hs' : Stable Y g) (h : Period Y g (p*p))
    (hz : R.z ∈ A.K N) (hf : A.act g R.z = R.z)
    (ha : ∀ x ∈ N, x ∉ W → A.t W x ≤ A.t W g)
    (htop : ∀ x ∈ N, A.t W (g*x) ≤ A.t W g)
    (hb : R.Threshold b) (ht : b ≤ A.t N g) :
    b ≤ A.t U (g^p) := by
  let B := Sheet.choose hw
  apply A.across_layer R.prime B T D hy ha (A.nonneg (fun e ↦ hg (hw e))) hb.1
  rw [A.top_height B hg (fun i hi ↦ htop i (B.sub _ hi)),A.short_rate R.prime T hg,← mul_add]
  exact mul_le_mul_of_nonneg_left
    (A.cyclic_increment R T hg hs hs' h hz hf hb ht) (Nat.cast_nonneg _)

end BUFM.Sen.Action
end

end


-- LargestDisplacement
section


/-! # Propagation of a fixed positive bound without fixing one coordinate -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable {p n : ℕ} {z : C}
variable [CompleteSpace C]
variable (R : Roots C p)
variable [CompactSpace G] [ContinuousMul G]
variable {N Y : OpenSubgroup G}

def Witness (p : ℕ) (b : ℝ) (W V : OpenSubgroup G) : Prop :=
  ∃ (N : OpenSubgroup G) (g : G), W ≤ N ∧ Cycle N V g p ∧ b ≤ A.t N g

theorem maximal (ht : W ≤ V) (h : ∃ g ∈ V, g ∉ W) :
    ∃ g ∈ V, g ∉ W ∧ ∀ i ∈ V, i ∉ W → A.t W i ≤ A.t W g := by
  let S := Sheet.choose ht
  let T := S.pts.filter (· ∉ W)
  have hT : T.Nonempty := by
    obtain ⟨g,hg,hg'⟩ := h
    obtain ⟨i,hi,he⟩ := S.hit _ hg
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,fun e ↦ hg' (q1.mp (he.symm.trans (q1.mpr e)))⟩⟩
  obtain ⟨g,hg,hm⟩ := Finset.exists_max_image T (A.t W) hT
  obtain ⟨hg,hg'⟩ := Finset.mem_filter.mp hg
  refine ⟨g,S.sub _ hg,hg',?_⟩
  intro x hx hne
  obtain ⟨i,hi,he⟩ := S.hit _ hx
  rw [A.t_same (qe.mp he)]
  exact hm i (Finset.mem_filter.mpr ⟨hi,fun e ↦ hne (q1.mp (he.symm.trans (q1.mpr e)))⟩)

theorem peak_detects (hp : p.Prime) (hw : W ≤ N) (T : Cycle N V g p)
    (ha : ∀ x ∈ V, x ∉ W → A.t W x ≤ A.t W g)
    (h : A.Witness p b W V) :
    b ≤ A.t N g := by
  let B := Sheet.choose hw
  let E := Sheet.choose (le_trans hw T.le)
  have ht := T.period.ne hp.one_lt
  have h' : A.height E (A.t W g) = (p:ℝ)*A.t N g := by
    rw [A.tower B T.sheet E,A.top_height B ht,A.cycle_height hp T le_rfl]
    intro i hi
    exact ha _ (mul_mem T.mem (T.le (B.sub _ hi))) (coset_nonzero B ht hi)
  obtain ⟨N',g',hw',T',ht'⟩ := h
  let B' := Sheet.choose hw'
  have hu : A.t N' g' ≤ A.height B' (A.t W g) := by
    apply A.upper_bound B' (T'.period.ne hp.one_lt)
    intro i hi
    refine ha _ (mul_mem T'.mem (T'.le hi)) ?_
    intro he
    apply T'.period.ne hp.one_lt
    simpa using mul_mem (hw' he) (inv_mem hi)
  have hz := A.height_at_least hp T' ht' (ht'.trans hu)
  rw [← A.tower B' T'.sheet E,h'] at hz
  exact le_of_mul_le_mul_left hz (Nat.cast_pos.mpr hp.pos)

theorem carry (hz : R.z ∈ A.K V) (hb : R.Threshold b)
    (h : A.Witness p b W V)
    (E : OpenSubgroup G)
    (hcycle : ∀ g ∈ V, g ∉ W → ∃ N Y U : OpenSubgroup G,
       W ≤ N ∧ U ≤ Y ∧ E ≤ U ∧ Cycle N V g p ∧
       Cycle Y N (g^p) p ∧ Cycle U W (g^p) p ∧ Stable Y g ∧ Period Y g (p*p)) :
    A.Witness p b E W := by
  have h₀ : W ≤ V ∧ ∃ x ∈ V, x ∉ W := by
    obtain ⟨N,x,hw,T,_⟩ := h
    exact ⟨le_trans hw T.le,x,T.mem,fun e ↦ T.period.ne R.prime.one_lt (hw e)⟩
  obtain ⟨g,hg,hg',ha⟩ := A.maximal h₀.1 h₀.2
  obtain ⟨N,Y,U,hw,hu,hE,S,T,D,hs,hp⟩ := hcycle g hg hg'
  have ht := A.peak_detects R.prime hw S ha h
  refine ⟨U,g^p,hE,D,A.next_character R hw hu T D (S.period.ne R.prime.one_lt)
    S.stable hs hp (A.of_le S.le hz) (A.fix hz hg) (fun i hi ↦ ha _ (S.le hi)) ?_ hb ht⟩
  intro i hi
  refine ha _ (mul_mem hg (S.le hi)) ?_
  intro he
  exact S.period.ne R.prime.one_lt (by simpa using mul_mem (hw he) (inv_mem hi))

end BUFM.Sen.Action
end

end
