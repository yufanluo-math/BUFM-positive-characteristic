import MovingSheets
import Mathlib.Algebra.Polynomial.Taylor

/-! # Positive radius of a formal algebraic series

After removal of a finite jet, a simple polynomial relation at the generic point
reduces to an equation u = a + X P(u) with bounded coefficients. Congruences
modulo X^n and nonarchimedean norm bounds suffice, without any discreteness
assumption on the valuation. -/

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

open Local
abbrev inclusion (K : Type u) [NormedField K] [IsUltrametricDist K] := (boundedRing K).subtype

theorem Ball.powers (h : Ball D f) (n : ℕ) : Ball (D^n) (f^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact unit_bound
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem common_bound (P : Polynomial (B K)) (D : ℝ) :
    ∃ E : ℝ, 0 < E ∧ ∀ t : K, ‖t‖ ≤ 1 → ∀ u : K⟦X⟧, Ball D u →
      Ball E (P.eval₂ ((rescale t).comp (inclusion K)) u) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨d,hd,h₁⟩ := hp
      obtain ⟨e,he,h₂⟩ := hq
      refine ⟨max d e,hd.trans_le (le_max_left _ _),?_⟩
      intro t ht u hu
      rw [Polynomial.eval₂_add]
      exact ((h₁ t ht u hu).weaken (le_max_left d e)).add
        ((h₂ t ht u hu).weaken (le_max_right d e))
  | monomial n a =>
      obtain ⟨e,he⟩ := a.property
      refine ⟨max 1 (e*D^n),zero_lt_one.trans_le (le_max_left _ _),?_⟩
      intro t ht u hu
      rw [Polynomial.eval₂_monomial,RingHom.comp_apply]
      exact ((he.rescale ht).mul (hu.powers n)).weaken (le_max_right _ _)

theorem divisible {f g : K⟦X⟧} (P : Polynomial (B K)) (h : X^n ∣ f-g) :
    X^n ∣ P.eval₂ (inclusion K) f - P.eval₂ (inclusion K) g := by
  let I := Ideal.span {(X:K⟦X⟧)^n}
  let q := Ideal.Quotient.mk I
  have eq : q f = q g := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h)
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq.mp
  change q _ = q _
  rw [Polynomial.hom_eval₂,Polynomial.hom_eval₂,eq]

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

open Local

theorem lower_tail (n : ℕ) (f : K⟦X⟧) : X^n ∣ f-(trunc n f : K⟦X⟧) := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [map_sub,Polynomial.coeff_coe,coeff_trunc,if_pos hi,sub_self]

theorem polynomial_bound (P : Polynomial (B K)) (f : K⟦X⟧) (r : K)
    (hr : ‖r‖*E ≤ D) (hd : 0 ≤ D)
    (hm : ∀ u : K⟦X⟧, Ball D u → Ball E (P.eval₂ ((rescale r).comp (inclusion K)) u))
    (n : ℕ) (hf : ∀ i < n, ‖coeff K i (rescale r f)‖ ≤ D) :
    ‖coeff K n (rescale r (X * P.eval₂ (inclusion K) f))‖ ≤ D := by
  let v := (trunc n f : K⟦X⟧)
  have hv : Ball D (rescale r v) := by
    intro i
    unfold v
    rw [coeff_rescale,Polynomial.coeff_coe,coeff_trunc]
    split_ifs with hi
    · simpa only [coeff_rescale] using hf i hi
    rw [mul_zero,norm_zero]
    exact hd
  have hh : X^(n+1) ∣ X * P.eval₂ (inclusion K) f - X * P.eval₂ (inclusion K) v := by
    rw [← mul_sub,pow_succ']
    exact mul_dvd_mul_left _ (divisible P (lower_tail n f))
  have e := X_pow_dvd_iff.mp hh n (Nat.lt_succ_self n)
  rw [map_sub,sub_eq_zero] at e
  rw [coeff_rescale,e,← coeff_rescale,map_mul,rescale_X,Polynomial.hom_eval₂]
  have ht : Ball ‖r‖ (C K r * X) := by
    have hx : Ball 1 (X:K⟦X⟧) := by intro i;rw [coeff_X];split <;> simp
    simpa using (const_bound (le_refl ‖r‖)).mul hx
  exact (((ht.mul (hm _ hv)).weaken hr) n)

theorem solution (P : Polynomial (B K)) (a : B K)
    (h : f = a.val + X*P.eval₂ (inclusion K) f) :
    ∀ᶠ r : K in 𝓝 0, FiniteNorm (rescale r f) := by
  obtain ⟨d,ha⟩ := a.property
  let D := max 1 d
  have hd : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨E,he,hp⟩ := common_bound P D
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨min 1 (D/E),lt_min zero_lt_one (div_pos hd he),?_⟩
  intro r hr
  rw [dist_zero_right,lt_min_iff] at hr
  have he' := (lt_div_iff₀ he).mp hr.2
  refine ⟨D,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [h,map_add,map_add]
      exact (norm_add_le_max _ _).trans (max_le
        ((ha.rescale hr.1.le n).trans (le_max_right _ _))
        (polynomial_bound P f r he'.le hd.le (hp _ hr.1.le) n ih))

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

open Local

theorem simple_witness [CharZero K] (h : ∃ P : Polynomial (B K),
    P ≠ 0 ∧ P.eval₂ (inclusion K) f = 0) :
    ∃ P : Polynomial (B K), P.eval₂ (inclusion K) f = 0 ∧
      (Polynomial.derivative P).eval₂ (inclusion K) f ≠ 0 := by
  classical
  letI : CharZero (B K) := ⟨by
    intro n m h
    have e := congrArg ((constantCoeff K).comp (inclusion K)) h
    rw [map_natCast,map_natCast] at e
    exact_mod_cast e⟩
  have hh : ∃ d : ℕ, ∃ P : Polynomial (B K), P.natDegree = d ∧
      P ≠ 0 ∧ P.eval₂ (inclusion K) f = 0 := by
    obtain ⟨P,hp,hf⟩ := h
    exact ⟨_,P,rfl,hp,hf⟩
  obtain ⟨P,hp,hp₀,hf⟩ := Nat.find_spec hh
  have nn : P ≠ Polynomial.C (P.coeff 0) := by
    intro eq
    have e := hf
    rw [eq,Polynomial.eval₂_C] at e
    have hz : P.coeff 0 = 0 := Subtype.ext e
    exact hp₀ (eq.trans (by rw [hz,map_zero]))
  have hn : P.natDegree ≠ 0 := fun h ↦ nn (Polynomial.eq_C_of_natDegree_eq_zero h)
  have ne : Polynomial.derivative P ≠ 0 :=
    fun h ↦ nn (Polynomial.eq_C_of_derivative_eq_zero h)
  refine ⟨P,hf,fun h ↦ ?_⟩
  exact Nat.find_min hh ((Polynomial.natDegree_derivative_lt hn).trans_eq hp) ⟨_,rfl,ne,h⟩

theorem bounded_poly (P : Polynomial K) : FiniteNorm (P:K⟦X⟧) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [Polynomial.coe_add];exact hp.add hq
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_pow,
        Polynomial.coe_C,Polynomial.coe_X]
      exact (finite_constant a).mul ⟨_,(show Ball 1 (X:K⟦X⟧) by
        intro i;rw [coeff_X];split <;> simp).powers n⟩

theorem bounded_factor (h : FiniteNorm f) (hn : X^n ∣ f) :
    ∃ b : B K, f = X^n * (inclusion K) b := by
  obtain ⟨D,hD⟩ := h
  refine ⟨⟨high n f,D,hD.high n⟩,?_⟩
  change f = X^n * high n f
  obtain ⟨u,hu⟩ := hn
  rw [hu,high_pow]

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

open Local

theorem polynomial_taylor (P : Polynomial (B K)) (t : B K) (x : K⟦X⟧) :
    P.eval₂ (inclusion K) (x+(inclusion K) t) =
      (inclusion K) (P.eval t) + (inclusion K) ((Polynomial.derivative P).eval t) * x +
      x^2 * ((Polynomial.taylor t P).divX.divX.eval₂ (inclusion K) x) := by
  let Q := Polynomial.taylor t P
  have e : P.eval₂ (inclusion K) (x+(inclusion K) t) = Q.eval₂ (inclusion K) x := by
    rw [show Q = _ from Polynomial.taylor_apply t P,Polynomial.eval₂_comp,
      Polynomial.eval₂_add,Polynomial.eval₂_X,Polynomial.eval₂_C]
  have r (q : Polynomial (B K)) :
      q.eval₂ (inclusion K) x = x * (q.divX.eval₂ (inclusion K) x) + (inclusion K) (q.coeff 0) := by
    conv_lhs => rw [← Polynomial.X_mul_divX_add q]
    rw [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_X,Polynomial.eval₂_C]
  rw [e,r Q,r Q.divX,Polynomial.coeff_divX]
  unfold Q
  rw [Polynomial.taylor_coeff_zero,Polynomial.taylor_coeff_one]
  ring

theorem lead_difference (h : f ≠ 0) :
    ∃ n : ℕ, ∃ d : K, d ≠ 0 ∧ X^(n+1) ∣ f - X^n * C K d := by
  classical
  have hx : ∃ i, coeff K i f ≠ 0 := by
    by_contra! hf
    exact h (by ext i;rw [hf,map_zero])
  let n := Nat.find hx
  refine ⟨n,coeff K n f,Nat.find_spec hx,X_pow_dvd_iff.mpr ?_⟩
  intro m hm
  rw [map_sub,coeff_X_pow_mul']
  split_ifs with he
  · rw [show m = n from by omega, Nat.sub_self, coeff_zero_eq_constantCoeff,
      constantCoeff_C,sub_self]
  rw [not_not.mp (Nat.find_min hx (lt_of_not_ge he)),sub_zero]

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

open Local

theorem implicit (n : ℕ) (d : K) (hd : d ≠ 0) (a b : B K) (u : K⟦X⟧)
    (P : Polynomial (B K))
    (e : 0 = (inclusion K) a + X^(n+n+1) *
      (C K d * u + X*((inclusion K) b * u + u^2 * P.eval₂ (inclusion K) (X^(n+1)*u)))) :
    ∀ᶠ r : K in 𝓝 0, FiniteNorm (rescale r u) := by
  have ha : X^(n+n+1) ∣ (inclusion K) a := by
    exact (dvd_add_left (dvd_mul_right _ _)).mp (e ▸ (dvd_zero _))
  obtain ⟨z,hz⟩ := bounded_factor a.property ha
  change (inclusion K) a = _ at hz
  rw [hz,← mul_add] at e
  have h₀ := (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ X_ne_zero)
  let T := P.comp (Polynomial.C ((parameter K)^(n+1)) * Polynomial.X)
  let V := Polynomial.C b * Polynomial.X + Polynomial.X^2 * T
  let W := Polynomial.C (const K (-(d⁻¹))) * V
  apply solution W (const K (-(d⁻¹)) * z)
  have hT : T.eval₂ (inclusion K) u = P.eval₂ (inclusion K) (X^(n+1)*u) := by
    unfold T
    rw [Polynomial.eval₂_comp,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X,map_pow]
    rfl
  change u = (inclusion K) (const K (-(d⁻¹))*z) + _
  unfold W V
  rw [Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_add,Polynomial.eval₂_mul,
    Polynomial.eval₂_C,Polynomial.eval₂_X,Polynomial.eval₂_mul,Polynomial.eval₂_pow,
    Polynomial.eval₂_X,hT,map_mul]
  change u = C K (-(d⁻¹)) * _ + X * (C K (-(d⁻¹)) * _)
  rw [show (C K (-(d⁻¹))) = -(C K (d⁻¹)) from map_neg _ _]
  have hd' : C K (d⁻¹) * C K d = 1 := by rw [← map_mul,inv_mul_cancel₀ hd,map_one]
  linear_combination u * (hd'.symm) + (C K (d⁻¹)) * h₀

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

open Local

theorem algebraic_regular [CharZero K] (h : ∃ P : Polynomial (B K),
    P ≠ 0 ∧ P.eval₂ (inclusion K) f = 0) :
    ∀ᶠ r : K in 𝓝 0, FiniteNorm (rescale r f) := by
  obtain ⟨P,hp,hD⟩ := simple_witness h
  let D := Polynomial.derivative P
  obtain ⟨n,d,hd,hx⟩ := lead_difference hD
  let t : B K := ⟨_,bounded_poly (trunc (n+1) f)⟩
  have ht : X^(n+1) ∣ f-(inclusion K) t := lower_tail _ _
  have dh : X^(n+1) ∣ (inclusion K) (D.eval t) - X^n * C K d := by
    have hh := divisible D ht
    rw [Polynomial.eval₂_at_apply] at hh
    simpa only [D,sub_sub_sub_cancel_left] using dvd_sub hx hh
  have hf : FiniteNorm ((inclusion K) (D.eval t) - X^n * C K d) := by
    have hz : FiniteNorm (X^n * C K d) := ((parameter K)^n * const K d).property
    exact FiniteNorm.sub (D.eval t).property hz
  obtain ⟨b,hb⟩ := bounded_factor hf dh
  obtain ⟨u,hu⟩ := ht
  have eq : f = X^(n+1)*u+(inclusion K) t := sub_eq_iff_eq_add.mp hu
  have ht' := polynomial_taylor P t (X^(n+1)*u)
  rw [← eq,hp] at ht'
  have hs := implicit n d hd (P.eval t) b u (Polynomial.taylor t P).divX.divX (by
    refine ht'.trans ?_
    change _ + (inclusion K) (D.eval t) * _ + _ = _
    rw [sub_eq_iff_eq_add.mp hb]
    ring)
  have he : ∀ᶠ r : K in 𝓝 0, ‖r‖ ≤ 1 := by
    exact Metric.eventually_nhds_iff.mpr ⟨1,zero_lt_one,fun {r} h ↦
      (show ‖r‖ < 1 by rwa [dist_zero_right] at h).le⟩
  filter_upwards [hs,he] with r hr hle
  rw [eq,map_add,map_mul]
  exact ((show FiniteNorm (rescale r (X^(n+1))) from
    (scaling hle ((parameter K)^(n+1))).property).mul hr).add (scaling hle t).property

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

open Local

/-- Every coordinate of a formal section of a finite algebra over an
algebra of bounded series has a positive radius of convergence. -/
theorem positive_radius [CharZero K] {R A : Type v} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] (t : R →+* B K) (F : A →+* K⟦X⟧)
    (ht : ∀ r, F (algebraMap R A r) = (inclusion K) (t r)) (x : A) :
    Local.Regular (F x) := by
  obtain ⟨P,hP,hx⟩ := IsIntegral.of_finite R x
  refine algebraic_regular ⟨P.map t,(hP.map t).ne_zero,?_⟩
  have eq : F.comp (algebraMap R A) = (inclusion K).comp t := RingHom.ext ht
  rw [Polynomial.eval₂_map,← eq,← Polynomial.hom_eval₂,hx,map_zero]

end BUFM.Motion.Disc
end



#print axioms BUFM.Motion.Disc.positive_radius

