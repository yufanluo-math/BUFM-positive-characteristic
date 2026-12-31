import SmallMotion
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Normed.Group.Ultra

/-! # Restriction of Kummer classes to smaller discs

A uniform bound for approximate semilinear eigenvectors implies a
power-extraction estimate for normalized power series with integral
coefficients. The only loss, besides the spectral bound, is one power
of p for taking roots and r powers for changing the radius.
-/

set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries
universe u v
variable {K : Type u}

variable [CommRing K]

def weight (f : K⟦X⟧) : K⟦X⟧ := (d⁄dX K) f * X

theorem coeff_weight (f : K⟦X⟧) (n : ℕ) :
    coeff K n (weight f) = (n : K) * coeff K n f := by
  cases n with
  | zero => simp [weight,coeff_zero_eq_constantCoeff_apply]
  | succ n =>
      rw [weight, coeff_succ_mul_X, coeff_derivative, Nat.cast_succ, mul_comm]

theorem weight_mul (f g : K⟦X⟧) : weight (f*g) = f*weight g + g*weight f := by
  unfold weight
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_mul,mul_assoc,mul_assoc]

theorem weight_one : weight (1 : K⟦X⟧) = 0 := by
  simp [weight]

def act (s : K →+* K) (a : K) := (rescale a).comp (PowerSeries.map s)

theorem coeff_act (f : K⟦X⟧) (s : K →+* K) (a : K) (n : ℕ) :
    coeff K n (act s a f) = a ^ n * s (coeff K n f) := by
  rw [act, RingHom.comp_apply, coeff_rescale, coeff_map]

theorem weight_act (f : K⟦X⟧) (s : K →+* K) (a : K) :
    weight (act s a f) = act s a (weight f) := by
  ext n
  rw [coeff_weight,coeff_act,coeff_act,coeff_weight,map_mul,map_natCast,mul_left_comm]

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries
universe u v
variable {K : Type u}

variable [Field K] {f g : K⟦X⟧}
def slope (f : K⟦X⟧) := weight f * f⁻¹

theorem times (hf : constantCoeff K f = 1) : slope f * f = weight f := by
  rw [slope,mul_assoc,PowerSeries.inv_mul_cancel _ (by rw [hf];exact one_ne_zero),mul_one]

theorem unique (hf : constantCoeff K f = 1) {u : K⟦X⟧} (h : u*f = weight f) :
    slope f = u := by
  rw [slope,← h,mul_assoc,PowerSeries.mul_inv_cancel _ (by rw [hf];exact one_ne_zero),mul_one]

theorem slope_mul (hf : constantCoeff K f = 1) (hg : constantCoeff K g = 1) :
    slope (f*g) = slope f + slope g := by
  apply unique (by rw [map_mul,hf,hg,one_mul])
  rw [weight_mul,← times hf,← times hg]
  ring

theorem slope_pow (hf : constantCoeff K f = 1) (d : ℕ) :
    slope (f ^ d) = C K (d:K)*slope f := by
  induction d with
  | zero => simp [slope,weight_one]
  | succ n ih =>
      rw [pow_succ,slope_mul (by rw [map_pow,hf,one_pow]) hf, ih, Nat.cast_succ, map_add,map_one,
        add_mul,one_mul]

theorem constant_act (f : K⟦X⟧) (s : K →+* K) (a : K) :
    constantCoeff K (act s a f) = s (constantCoeff K f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_act, coeff_zero_eq_constantCoeff_apply,
     pow_zero,one_mul]

theorem slope_act (hf : constantCoeff K f = 1) (s : K →+* K) (a : K) :
    slope (act s a f) = act s a (slope f) := by
  apply unique (by rw [constant_act,hf,map_one])
  rw [← map_mul,times hf,weight_act]

theorem kummer_eq (hf : constantCoeff K f = 1) (hg : constantCoeff K g = 1)
    {s : K →+* K} {a : K} {e q : ℕ} (eq : act s a f = f ^ e * g ^ q) (l : ℕ) :
    a ^ l * s (coeff K l (slope f)) - (e:K) * coeff K l (slope f) =
      (q:K) * coeff K l (slope g) := by
  rw [← coeff_act,← slope_act hf,eq,slope_mul (by rw [map_pow,hf,one_pow])
    (by rw [map_pow,hg,one_pow]),slope_pow hf, slope_pow hg, map_add,coeff_C_mul,coeff_C_mul,
    add_sub_cancel_left]

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries
universe u v
variable {K : Type u}

variable [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧} {D : ℝ}
open IsUltrametricDist

def Ball (D : ℝ) (f : K⟦X⟧) : Prop := ∀ i, ‖coeff K i f‖ ≤ D

theorem norm_nat (n : ℕ) : ‖(n:K)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_succ]
      exact (norm_add_le_max _ _).trans (max_le ih (norm_one.le))

theorem Ball.mul {E : ℝ} (hf : Ball D f) (hg : Ball E g) : Ball (D*E) (f*g) := by
  intro i
  rw [coeff_mul]
  apply norm_sum_le_of_forall_le_of_nonneg
  · exact mul_nonneg ((norm_nonneg _).trans (hf 0)) ((norm_nonneg _).trans (hg 0))
  intro x _
  rw [norm_mul]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) ((norm_nonneg _).trans (hf 0))

theorem Ball.inv (hf : Ball 1 f) (h : constantCoeff K f = 1) : Ball 1 f⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [coeff_inv, h, inv_one]
      split
      · simp
      rw [norm_mul,norm_neg,norm_one,one_mul]
      apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
      intro x _
      split
      · next hx =>
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (ih x.2 hx)).trans (hf _)
      · simp

theorem Ball.weight (hf : Ball D f) : Ball D (weight f) := by
  intro i
  rw [coeff_weight,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_nat i)).trans (hf _)

theorem Ball.slope (hf : Ball 1 f) (h : constantCoeff K f = 1) : Ball 1 (slope f) := by
  simpa only [one_mul] using hf.weight.mul (hf.inv h)

theorem back (hf : Ball 1 f) (h : constantCoeff K f = 1) (hl : Ball D (slope f)) (i : ℕ) :
    ‖(i : K) * coeff K i f‖ ≤ D := by
  rw [← coeff_weight, ← times h]
  exact (hl.mul hf i).trans (mul_one D).le

end BUFM.Motion.Disc
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries
universe u v
variable {K : Type u}

variable [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧} {D : ℝ}
open IsUltrametricDist

variable {S : Type v} {σ : S → K →+* K} {χ : S → K} {c : K} {q : ℕ}

def Gap {T : Type v} (τ : T → K →+* K) (ψ : T → K) (L : ℝ) : Prop :=
  ∀ (x : K) (ε : ℝ), (∀ s, ‖τ s x - ψ s * x‖ ≤ ε) → ‖x‖ ≤ L * ε

def Equation {T : Type v} (τ : T → K →+* K) (ψ : T → K) (b : K) (m : ℕ)
    (u : K⟦X⟧) : Prop := ∀ s, ∃ (v : K⟦X⟧) (e : ℕ),
      Ball 1 v ∧ constantCoeff K v = 1 ∧ ‖(e:K) - ψ s‖ ≤ ‖(m:K)‖ ∧
        act (τ s) (b / τ s b) u = u ^ e * v ^ m

theorem estimate (hf : Ball 1 f) (h : constantCoeff K f = 1)
    (eq : Equation σ χ c q f) (s : S) (i : ℕ) :
    ‖(c / σ s c)^i * σ s (coeff K i (slope f)) - χ s * coeff K i (slope f)‖ ≤ ‖(q:K)‖ := by
  obtain ⟨v,e,hv,hv0,he,hy⟩ := eq s
  have ht := kummer_eq h hv0 hy i
  rw [show (c / σ s c)^i * σ s (coeff K i (slope f)) - χ s * coeff K i (slope f) =
      (q:K) * coeff K i (slope v) + ((e:K)-χ s) * coeff K i (slope f) by
    rw [← ht]; ring]
  apply (norm_add_le_max _ _).trans
  rw [norm_mul,norm_mul]
  exact max_le (mul_le_of_le_one_right (norm_nonneg _) (hv.slope hv0 i))
    ((mul_le_of_le_one_right (norm_nonneg _) (hf.slope h i)).trans he)

omit [IsUltrametricDist K] in
theorem untwist {x : K} {i : ℕ} {L : ℝ}
    (hc : c ≠ 0) (gap : Gap σ χ L)
    (approx : ∀ s, ‖(c / σ s c)^i * σ s x - χ s * x‖ ≤ D) :
    ‖x‖ ≤ L * D := by
  have h : ∀ s, ‖σ s (x/c^i) - χ s * (x/c^i)‖ ≤ D/‖c^i‖ := by
    intro s
    have hm : σ s c ≠ 0 := (map_ne_zero_iff (σ s) (σ s).injective).mpr hc
    rw [map_div₀, map_pow, show σ s x / σ s c ^ i - χ s * (x / c ^ i) =
        ((c / σ s c)^i * σ s x - χ s * x) / c^i by
          rw [div_pow];field_simp;ring]
    rw [norm_div]
    exact div_le_div_of_nonneg_right (approx s) (norm_nonneg _)
  have ht := gap _ _ h
  rw [norm_div,← mul_div_assoc] at ht
  exact (div_le_div_iff_of_pos_right (norm_pos_iff.mpr (pow_ne_zero _ hc))).mp ht

theorem derivative_bound {L : ℝ} (hc : c ≠ 0)
    (gap : Gap σ χ L) (hf : Ball 1 f) (h : constantCoeff K f = 1)
    (eq : Equation σ χ c q f) (i : ℕ) :
    ‖(i : K) * coeff K i f‖ ≤ L * ‖(q:K)‖ := by
  apply back hf h _ i
  exact fun j ↦ untwist (i:=j) hc gap fun s ↦ estimate hf h eq s j

end BUFM.Motion.Disc
end





set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries
universe u v
variable {K : Type u}

variable {p : ℕ} [Fact p.Prime]

theorem natural_norm {n : ℕ} (hn : 0 < n) :
    ‖(n:ℚ_[p])‖ = (p:ℝ)⁻¹ ^ padicValNat p n := by
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn.ne'), Padic.valuation_natCast,
    zpow_neg,zpow_natCast,inv_pow]

theorem shrink_bound {z : ℝ} {r n : ℕ} (hn : 0 < n) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (h : z ^ (p ^ r) ≤ (p:ℝ)⁻¹) :
    (p:ℝ)⁻¹ ^ r * z ^ n ≤ ‖(n:ℚ_[p])‖ := by
  have pp : 1 < p := (Fact.out : p.Prime).one_lt
  have hb : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast pp.le)
  have hp : 0 ≤ (p:ℝ)⁻¹ := by positivity
  rw [natural_norm hn]
  by_cases le : padicValNat p n ≤ r
  · exact (mul_le_of_le_one_right (pow_nonneg hp _) (pow_le_one₀ hz hz')).trans
      (pow_le_pow_of_le_one hp hb le)
  let t := padicValNat p n - r
  have ht : r + t = padicValNat p n := Nat.add_sub_of_le (by omega)
  have hnt : p^r * t ≤ n := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.lt_pow_self (n:=t) pp).le)
    rw [← pow_add,ht]
    exact Nat.le_of_dvd hn pow_padicValNat_dvd
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz hz' hnt) (pow_nonneg hp _))
  rw [pow_mul, ← ht, pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hz _) h _) (pow_nonneg hp _)

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries
universe u v
variable {K : Type u}

variable [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧} {D : ℝ}
open IsUltrametricDist

variable {S : Type v} {σ : S → K →+* K} {χ : S → K} {c : K} {q : ℕ}

variable {p : ℕ} [Fact p.Prime] {r d B : ℕ} {z : K}
def Compatible (p : ℕ) [Fact p.Prime] (K : Type u) [NormedField K] : Prop :=
  ∀ n : ℕ, ‖(n:K)‖ = ‖(n:ℚ_[p])‖

omit [IsUltrametricDist K] in
theorem Compatible.self (h : Compatible p K) : ‖(p:K)‖ = (p:ℝ)⁻¹ := by
  have pp := (Fact.out : p.Prime)
  rw [h p,natural_norm pp.pos,padicValNat.self pp.one_lt,pow_one]

omit [IsUltrametricDist K] in
theorem Compatible.nz (h : Compatible p K) : (p:K) ≠ 0 := by
  apply norm_pos_iff.mp
  rw [h.self]
  exact inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)

theorem scale (compatible : Compatible p K) (hc : c ≠ 0) (gap : Gap σ χ ((p:ℝ)^B))
    (hf : Ball 1 f) (h : constantCoeff K f = 1) (eq : Equation σ χ c (p^d) f)
    (hz : ‖z‖ ≤ 1) (hz' : ‖z‖ ^ (p^r) ≤ (p:ℝ)⁻¹) (e : ℕ) (he : B+r+e ≤ d) :
    Ball (‖(p:K)‖^e) (rescale z f - 1) := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  intro j
  rw [map_sub,coeff_one]
  by_cases hj : j = 0
  · subst j
    rw [if_pos rfl, coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply,
      h,sub_self,norm_zero]
    exact pow_nonneg (norm_nonneg _) _
  rw [if_neg hj,sub_zero,coeff_rescale,norm_mul,norm_pow,compatible.self]
  apply le_of_mul_le_mul_left _ (pow_pos (inv_pos.mpr hp) r)
  have ha := derivative_bound hc gap hf h eq j
  rw [norm_mul, Nat.cast_pow, norm_pow, compatible.self] at ha
  have hb := shrink_bound (Nat.pos_of_ne_zero hj) (norm_nonneg _) hz hz'
  rw [← compatible j] at hb
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  apply le_trans ha
  have hl : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hd : B + (r+e) ≤ d := by omega
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (inv_pos.mpr hp).le hl hd) (pow_nonneg hp.le _))
  rw [pow_add,← mul_assoc,inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), one_mul,pow_add]

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries
universe u v
variable {K : Type u}

variable [Field K] {f g : K⟦X⟧} {n p : ℕ}

/-- The n-th coefficient of a power difference, when all earlier coefficients agree. -/
theorem power_diff (hf : constantCoeff K f = 1) (hg : constantCoeff K g = 1)
    (same : ∀ i < n, coeff K i f = coeff K i g) (p : ℕ) :
    coeff K n (f^p) - coeff K n (g^p) =
      (p:K) * (coeff K n f - coeff K n g) := by
  rw [← map_sub,← geom_sum₂_mul, coeff_mul]
  have hm : (0,n) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (zero_add _)
  rw [Finset.sum_eq_single_of_mem _ hm]
  · simp [coeff_zero_eq_constantCoeff_apply, map_sum,hf,hg]
  intro x hx h
  have lt : x.2 < n := by
    have hx' := Finset.mem_antidiagonal.mp hx
    by_contra hn
    apply h
    ext <;> simp <;> omega
  rw [map_sub, same _ lt, sub_self, mul_zero]

theorem unique_power (hp : (p:K) ≠ 0) (hf : constantCoeff K f = 1)
    (hg : constantCoeff K g = 1) (h : ∀ i ≤ n, coeff K i (f^p) = coeff K i (g^p)) :
    coeff K n f = coeff K n g := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      have hd := power_diff (n:=n) hf hg (fun i hi ↦ ih _ hi fun l hl ↦
        h l (le_trans hl hi.le)) p
      rw [h n le_rfl, sub_self] at hd
      exact sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hp)

theorem equal_power (hf : constantCoeff K f = 1) (hg : constantCoeff K g = 1)
    (h : ∀ i ≤ n, coeff K i f = coeff K i g) (p : ℕ) :
    coeff K n (f^p) = coeff K n (g^p) := by
  apply sub_eq_zero.mp
  rw [power_diff hf hg (fun i hi ↦ h i hi.le), h _ le_rfl,sub_self,mul_zero]

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries
universe u v
variable {K : Type u}

variable [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧} {D : ℝ}
open IsUltrametricDist

omit [IsUltrametricDist K] in
theorem Ball.weaken {E : ℝ} (h : Ball D f) (le : D ≤ E) : Ball E f :=
  fun n ↦ (h n).trans le

theorem Ball.add (a : Ball D f) (b : Ball D g) : Ball D (f+g) := by
  intro i
  rw [map_add]
  exact (norm_add_le_max _ _).trans (max_le (a i) (b i))

theorem Ball.sub (a : Ball D f) (b : Ball D g) : Ball D (f-g) := by
  intro i
  rw [map_sub,sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans (max_le (a i) (by rw [norm_neg];exact b i))

omit [IsUltrametricDist K] in
theorem unit_bound : Ball 1 (1:K⟦X⟧) := by
  intro i
  rw [coeff_one]
  split <;> simp

omit [IsUltrametricDist K] in
theorem const_bound {a : K} (ha : ‖a‖ ≤ D) : Ball D (C K a) := by
  intro n
  rw [coeff_C]
  split
  · exact ha
  rw [norm_zero]
  exact (norm_nonneg _).trans ha

theorem from_diff (h : Ball D (f-1)) (hd : D ≤ 1) : Ball 1 f := by
  simpa only [sub_add_cancel] using (h.weaken hd).add unit_bound

theorem quadratic (h : Ball D (f-1)) (hd : D ≤ 1) (k : ℕ) :
    Ball (D*D) (f ^ k - 1 - C K (k:K)*(f-1)) := by
  induction k with
  | zero =>
      intro i
      simp only [pow_zero, Nat.cast_zero, map_zero, zero_mul, sub_self, sub_zero,norm_zero]
      exact mul_self_nonneg _
  | succ k ih =>
      have h' := ih.mul (from_diff h hd)
      rw [mul_one] at h'
      have h'' := (const_bound (norm_nat (K:=K) k)).mul (h.mul h)
      rw [one_mul] at h''
      rw [Nat.cast_succ,map_add,map_one,pow_succ]
      convert h'.add h'' using 1
      ring

theorem raising (p : ℕ) (h : Ball D (f-1)) (hd : D ≤ ‖(p:K)‖) :
    Ball (D * ‖(p:K)‖) (f^p - 1) := by
  have h0 := (norm_nonneg _).trans (h 0)
  have h₁ := (quadratic h (hd.trans (norm_nat _)) p).weaken (mul_le_mul_of_nonneg_left hd h0)
  have h₂ := (const_bound (le_refl ‖(p:K)‖)).mul h
  rw [mul_comm ‖(p:K)‖] at h₂
  simpa only [sub_add_cancel] using h₁.add h₂

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries
universe u v
variable {K : Type u}

variable [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧} {D : ℝ}
open IsUltrametricDist

variable {p n : ℕ}

theorem approximants (hp : (p : K) ≠ 0) (hd : D ≤ ‖(p:K)‖) (hd' : 0 ≤ D)
    (h : constantCoeff K f = 1) (hf : Ball (D * ‖(p:K)‖) (f-1)) (n : ℕ) :
    ∃ g : K⟦X⟧, constantCoeff K g = 1 ∧ Ball D (g-1) ∧
      ∀ i ≤ n, coeff K i (g^p) = coeff K i f := by
  induction n with
  | zero =>
      refine ⟨1,map_one _,?_,?_⟩
      · intro i
        simpa using hd'
      intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      rw [one_pow,coeff_zero_one,coeff_zero_eq_constantCoeff_apply,h]
  | succ n ih =>
      obtain ⟨g,hg,small,ok⟩ := ih
      let a := (coeff K (n+1) f - coeff K (n+1) (g^p)) / (p:K)
      have ha : ‖a‖ ≤ D := by
        have e := (hf.sub (raising p small hd)) (n+1)
        rw [sub_sub_sub_cancel_right,map_sub] at e
        exact (norm_div _ _).le.trans ((div_le_iff₀ (norm_pos_iff.mpr hp)).mpr e)
      let u := monomial K (n+1) a
      have hu (i : ℕ) : coeff K i u = if i = n+1 then a else 0 := coeff_monomial _ _ _
      have hu' : Ball D u := by
        intro i
        rw [hu]
        split
        · exact ha
        · exact norm_zero.le.trans hd'
      have hgu : constantCoeff K (g+u) = 1 := by
        rw [map_add,hg,← coeff_zero_eq_constantCoeff_apply,hu,if_neg (by omega),add_zero]
      have prev (i : ℕ) (hi : i < n+1) : coeff K i (g+u) = coeff K i g := by
        rw [map_add,hu,if_neg hi.ne,add_zero]
      refine ⟨g+u,hgu,?_,?_⟩
      · rw [add_sub_right_comm]
        exact small.add hu'
      intro i hi
      rcases hi.eq_or_lt with rfl | lt
      · have e := power_diff hgu hg prev p
        rw [map_add,hu,if_pos rfl,add_sub_cancel_left] at e
        unfold a at e
        rw [mul_div_cancel₀ _ hp] at e
        exact sub_left_injective e
      exact (equal_power hgu hg (fun j hj ↦ prev j (lt_of_le_of_lt hj lt)) p).trans (ok i (by omega))

end BUFM.Motion.Disc
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries
universe u v
variable {K : Type u}

variable [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧} {D : ℝ}
open IsUltrametricDist

variable {p : ℕ}

theorem root (hp : (p : K) ≠ 0) (hd : D ≤ ‖(p:K)‖) (hd' : 0 ≤ D)
    (h : constantCoeff K f = 1) (hf : Ball (D * ‖(p:K)‖) (f-1)) :
    ∃ g : K⟦X⟧, constantCoeff K g = 1 ∧ Ball D (g-1) ∧ g^p = f := by
  choose v hv sv ev using approximants hp hd hd' h hf
  let g := PowerSeries.mk fun n ↦ coeff K n (v n)
  have equal (n : ℕ) : coeff K n g = coeff K n (v n) := coeff_mk _ _
  have init : constantCoeff K g = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,equal,coeff_zero_eq_constantCoeff_apply,hv]
  refine ⟨g, init, ?_, ?_⟩
  · intro i
    rw [map_sub,equal,← map_sub]
    exact sv i i
  ext n
  rw [← ev n n le_rfl]
  apply equal_power init (hv n)
  intro i hi
  rw [equal]
  apply unique_power hp (hv i) (hv n)
  intro l hl
  rw [ev _ _ hl,ev _ _ (hl.trans hi)]

theorem roots (hp : (p : K) ≠ 0) (e : ℕ)
    (h : constantCoeff K f = 1) (hf : Ball (‖(p:K)‖ ^ (e+1)) (f-1)) :
    ∃ g : K⟦X⟧, constantCoeff K g = 1 ∧ Ball 1 g ∧ g^(p^e) = f := by
  induction e generalizing f with
  | zero =>
      rw [zero_add,pow_one] at hf
      exact ⟨f,h,from_diff hf (norm_nat _),by rw [pow_zero,pow_one]⟩
  | succ e ih =>
      have he : ‖(p:K)‖ ^ (e+1) ≤ ‖(p:K)‖ :=
        (pow_le_pow_of_le_one (norm_nonneg _) (norm_nat _) (Nat.succ_pos e)).trans_eq (pow_one _)
      rw [pow_succ ‖(p:K)‖ (e+1)] at hf
      obtain ⟨u,hu,hs,hy⟩ := root hp he (pow_nonneg (norm_nonneg _) _) h hf
      obtain ⟨v,hv,ht,hz⟩ := ih hu hs
      exact ⟨v,hv,ht,by rw [pow_succ p,pow_mul,hz,hy]⟩

end BUFM.Motion.Disc
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Disc
open PowerSeries
universe u v
variable {K : Type u}

variable [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧} {D : ℝ}
open IsUltrametricDist

variable {S : Type v} {σ : S → K →+* K} {χ : S → K} {c : K} {q : ℕ}

variable {p : ℕ} [Fact p.Prime] {r d B : ℕ} {z : K}

/-- Restriction to the next disc kills the indicated part of a Kummer class.
There is no completeness or algebraic-closedness hypothesis on K. -/
theorem extract (compatible : Compatible p K) (hc : c ≠ 0) (gap : Gap σ χ ((p:ℝ)^B))
    (hf : Ball 1 f) (h : constantCoeff K f = 1) (eq : Equation σ χ c (p^d) f)
    (hz : ‖z‖ ≤ 1) (hz' : ‖z‖ ^ (p^r) ≤ (p:ℝ)⁻¹) :
    ∃ g : K⟦X⟧, constantCoeff K g = 1 ∧ Ball 1 g ∧
      g ^ (p^(d-(B+1+r))) = rescale z f := by
  have hr : constantCoeff K (rescale z f) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,
      coeff_zero_eq_constantCoeff_apply,h]
  by_cases lt : B+1+r < d
  · exact roots compatible.nz _ hr (scale compatible hc gap hf h eq hz hz' _ (by omega))
  refine ⟨rescale z f, hr, ?_, ?_⟩
  · intro j
    rw [coeff_rescale,norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans (hf j)
  rw [Nat.sub_eq_zero_of_le (by omega : d ≤ B+1+r),pow_zero,pow_one]

end BUFM.Motion.Disc
end



#print axioms BUFM.Motion.Disc.extract

