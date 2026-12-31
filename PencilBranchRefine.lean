import PencilBranchOrbit

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

variable (k : ℕ) [NeZero k]

def spread (k : ℕ) (x : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => if k ∣ n then coeff ℂ (n/k) x else 0

omit [NeZero k] in
theorem spread_coeff (x : ℂ⟦X⟧) (n : ℕ) :
    coeff ℂ n (spread k x) = if k ∣ n then coeff ℂ (n/k) x else 0 := by
  rw [spread,coeff_mk]

theorem spread_inj : Injective (spread k) := by
  intro x y h
  apply PowerSeries.ext
  intro n
  have he := congrArg (coeff ℂ (k*n)) h
  rw [spread_coeff,spread_coeff,if_pos (dvd_mul_right _ _),if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ (NeZero.pos k)] at he
  exact he

theorem spread_const (c : ℂ) : spread k (C ℂ c) = C ℂ c := by
  apply PowerSeries.ext
  intro n
  rw [spread_coeff]
  split_ifs with h
  · obtain ⟨l,rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (NeZero.pos k),coeff_C,coeff_C]
    simp [mul_eq_zero,NeZero.ne k]
  rw [coeff_C,if_neg (fun e : n = 0 => h (e.symm ▸ dvd_zero _))]

omit [NeZero k] in
theorem spread_cmul (c : ℂ) (x : ℂ⟦X⟧) :
    spread k (C ℂ c * x) = C ℂ c * spread k x := by
  apply PowerSeries.ext
  intro n
  rw [spread_coeff,coeff_C_mul,coeff_C_mul,spread_coeff]
  split_ifs <;> simp

omit [NeZero k] in
theorem spread_add (x y : ℂ⟦X⟧) :
    spread k (x+y) = spread k x + spread k y := by
  apply PowerSeries.ext
  intro n
  rw [spread_coeff,map_add,map_add,spread_coeff,spread_coeff]
  split_ifs <;> simp

theorem spread_shift (x : ℂ⟦X⟧) : spread k (X * x) = X^k * spread k x := by
  apply PowerSeries.ext
  intro n
  rw [spread_coeff,coeff_X_pow_mul']
  split_ifs with h hn hn
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left,add_comm k,Nat.add_div_right _ (NeZero.pos k),coeff_succ_X_mul,
      spread_coeff,if_pos (by rw [add_comm] at h;exact Nat.dvd_add_self_right.mp h)]
  · rw [Nat.div_eq_of_lt (lt_of_not_ge hn),coeff_zero_X_mul]
  · rw [spread_coeff,if_neg (by
      intro e
      apply h
      exact Nat.sub_add_cancel hn ▸ (Nat.dvd_add_self_right.mpr e))]
  · rfl

theorem spread_mul (x y : ℂ⟦X⟧) : spread k (x*y) = spread k x * spread k y := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rw [eq_X_mul_shift_add_const x,add_mul,mul_assoc,spread_add,spread_shift,spread_cmul,
      spread_add,spread_shift,spread_const,add_mul,mul_assoc,map_add,map_add,
      coeff_X_pow_mul',coeff_X_pow_mul']
    split_ifs with hn
    · rw [ih _ (Nat.sub_lt (lt_of_lt_of_le (NeZero.pos k) hn) (NeZero.pos k))]
    · rfl

def stretch : ℂ⟦X⟧ →+* ℂ⟦X⟧ where
  toFun := spread k
  map_zero' := by simpa only [map_zero] using spread_const k 0
  map_one' := by simpa only [map_one] using spread_const k 1
  map_add' := spread_add k
  map_mul' := spread_mul k


end BUFM.PoleProof.Branch
end


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

variable (k : ℕ) [NeZero k]

def substPower := extend (stretch k) (spread_inj k)

theorem subst_val (x : ℂ⟦X⟧) : substPower k (embed x) = embed (spread k x) :=
  extend_val _ _ _

theorem subst_conjugate (τ : ℂ →+* ℂ) (x : E) :
    substPower k (conjugate τ x) = conjugate τ (substPower k x) := by
  suffices h : (substPower k).comp (conjugate τ) = (conjugate τ).comp (substPower k) from
    DFunLike.congr_fun h x
  apply IsFractionRing.ringHom_ext (A:=ℂ⟦X⟧)
  intro z
  change substPower k (conjugate τ (embed z)) = conjugate τ (substPower k (embed z))
  rw [conjugate_val,subst_val,subst_val,conjugate_val]
  apply congrArg embed
  apply PowerSeries.ext
  intro n
  rw [coeff_map,spread_coeff,spread_coeff,coeff_map]
  split_ifs <;> simp

theorem analytic_power (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (fun z => f (z ^ k)) 0 := by
  have h : AnalyticAt ℂ f ((fun z : ℂ => z ^ k) 0) := by
    simpa only [zero_pow (NeZero.ne k)] using hf
  exact h.comp (f:=fun z : ℂ => z^k) (analyticAt_id.fun_pow k)

theorem taylor_of_power (hf : AnalyticAt ℂ f 0) :
    Taylor (fun z => f (z ^ k)) = spread k (Taylor f) := by
  have t (n : ℕ) : Taylor (fun z : ℂ => z ^ n) = X^n := by
    induction n with
    | zero => simp only [pow_zero,taylor_const,map_one]
    | succ n ih =>
      simp only [pow_succ]
      change Taylor (fun z : ℂ => z ^ n * id z) = _
      rw [taylor_product (f:=fun z : ℂ => z ^ n) (g:=id)
        (analyticAt_id.fun_pow n) analyticAt_id,ih,taylor_id]
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    have he : (fun z => f (z ^ k)) =
        fun z => f 0 + z ^ k * dslope f 0 (z ^ k) := by
      funext z
      by_cases hz : z^k = 0
      · rw [hz,zero_mul,add_zero]
      rw [dslope_of_ne _ hz,slope_def_field,sub_zero,mul_div_cancel₀ _ hz,add_sub_cancel]
    have hd := analytic_power k (analytic_dslope hf)
    rw [he,taylor_sum (f:=fun _ => f 0) (g:=fun z => z ^ k * dslope f 0 (z ^ k))
      analyticAt_const ((analyticAt_id.fun_pow k).mul hd),
      taylor_const,taylor_product (f:=fun z : ℂ => z^k) (g:=fun z => dslope f 0 (z^k))
      (analyticAt_id.fun_pow k) hd,t,expand f,spread_add,spread_const,spread_shift,
      map_add,map_add,coeff_X_pow_mul',coeff_X_pow_mul']
    split_ifs with hn
    · rw [ih _ (Nat.sub_lt (lt_of_lt_of_le (NeZero.pos k) hn) (NeZero.pos k)) (analytic_dslope hf)]
    · rfl

theorem power_punctured :
    Tendsto (fun z : ℂ => z^k) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(pow_tendsto k).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact pow_ne_zero _ hz

theorem Expansion.substitute {x : E} (h : Expansion f x) :
    Expansion (fun z => f (z ^ k)) (substPower k x) := by
  obtain ⟨a,b,ha,hb,hn,he,ht⟩ := h
  refine ⟨fun z => a (z^k),fun z => b (z^k),analytic_power k ha,analytic_power k hb,
    ?_,?_,(power_punctured k).eventually ht⟩
  · rw [taylor_of_power k hb,←subst_val]
    exact (map_ne_zero_iff _ (substPower k).injective).mpr hn
  rw [taylor_of_power k ha,taylor_of_power k hb,←subst_val,←subst_val,he,map_mul]


end BUFM.PoleProof.Branch
end


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

open Complex
open Real (pi_pos)
open scoped Real
variable {n : ℕ} [NeZero n] {w z : ℂ}

variable {S : Type u} {σ : Equiv.Perm S}

variable (k : ℕ) [NeZero k]

omit [NeZero n] in
theorem divide_exp (x : ℂ) :
    Complex.exp (x / ↑(n*k:ℕ)) ^ k = Complex.exp (x / n) := by
  rw [←Complex.exp_nat_mul,Nat.cast_mul,←mul_div_assoc,mul_comm (n:ℂ),
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (NeZero.ne k))]

omit [NeZero n] in
theorem root_power : (root (n*k)).val ^ k = (root n).val :=
  divide_exp k _

theorem refine_tag (hσ : σ ^ n = 1) {r : ℂ} (hr : r ≠ 0) (hz : z ^ (n*k) = r ^ (n*k)) :
    tag (n*k) σ r z = tag n σ (r^k) (z^k) := by
  have h : (z/r)^(n*k) = 1 := by rw [div_pow,hz,div_self (pow_ne_zero _ hr)]
  have h' : (z ^ k / r ^ k)^n = 1 := by rw [←div_pow,←pow_mul,mul_comm];exact h
  apply same_power hσ
  rw [exp_pow h',←root_power (n:=n) k,←pow_mul,mul_comm k (exponent _ _),pow_mul,exp_pow h,div_pow]

theorem refine_route {Y : Type v} {c d : ℂ → S → Y}
    (hσ : σ ^ n = 1) (x : S) (hz : z ≠ 0) :
    route (n*k) σ c d x z = route n σ c d x (z^k) := by
  have e : (z^k)^n = z^(n*k) := by rw [←pow_mul,mul_comm]
  unfold route line
  rw [e,refine_tag k hσ (principal_ne _ _) (principal_pow (pow_ne_zero _ hz)).symm,
    refine_tag k hσ (raised_ne _ _) (raised_pow (pow_ne_zero _ hz)).symm]
  unfold principal raised
  rw [divide_exp,divide_exp]

theorem evaluate_refine {A : Type*} [CommRing A] {Y : Type v} {c d : ℂ → S → Y}
    {j : Y → A →+* ℂ} (hσ : σ ^ n = 1) (x : S)
    (h : Regular fun u => j (route n σ c d x u))
    (h' : Regular fun u => j (route (n*k) σ c d x u)) (a : A) :
    evaluate h' a = substPower k (evaluate h a) := by
  apply ((evaluate_value h' a).iff ((evaluate_value h a).substitute k)).mpr
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [refine_route k hσ x ht]


end BUFM.PoleProof.Branch
end

#print axioms BUFM.PoleProof.Branch.evaluate_refine
