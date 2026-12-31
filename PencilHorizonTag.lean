import PencilBranchSheets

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

universe w
open Complex
open Real (pi_pos)
open scoped Real
namespace Horizon
variable {m k n : ℕ} [NeZero m] [NeZero n] [NeZero k] {z t w : ℂ}

def axis (z : ℂ) : Prop := ∃ x : ℝ, 0 < x ∧ (x:ℂ) = z

theorem axis_iff : axis z ↔ 0 < z.re ∧ z.im = 0 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx,rfl⟩
  · rintro ⟨hx,hy⟩
    exact ⟨z.re,hx,Complex.ext rfl hy.symm⟩

theorem slit_iff (hz : z ≠ 0) : -z ∈ slitPlane ↔ ¬axis z := by
  change (0 < (-z).re ∨ (-z).im ≠ 0) ↔ _
  rw [neg_re,neg_im,neg_pos,neg_ne_zero,axis_iff]
  constructor
  · rintro (h|h) ⟨u,e⟩
    · exact (lt_asymm h u).elim
    · exact h e
  intro h
  by_cases e : z.im = 0
  · have h₀ : z.re ≠ 0 := fun h' => hz (Complex.ext h' e)
    exact Or.inl ((lt_or_gt_of_ne h₀).resolve_right fun he => h ⟨he,e⟩)
  exact Or.inr e

theorem axis_pow (hz : axis z) (n : ℕ) : axis (z ^ n) := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨x^n,pow_pos hx _,by rw [ofReal_pow]⟩

theorem axis_inv (hz : axis z) : axis z⁻¹ := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨x⁻¹,inv_pos.mpr hx,by rw [ofReal_inv]⟩

theorem principal_axis (n : ℕ) (hz : axis z) : axis (principal n z) := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨Real.exp (Real.log x / n),Real.exp_pos _,
    by rw [principal,ofReal_exp,ofReal_div,ofReal_natCast,ofReal_log hx.le]⟩

theorem same_raise (n : ℕ) (hw : 0 < w.im) : raised n w = principal n w := by
  have hn : w ≠ 0 := fun h => by rw [h] at hw;simp at hw
  have hh : (-w).arg < 0 := arg_neg_iff.mpr (by simpa)
  have h := Complex.log_mul (neg_ne_zero.mpr hn) (by norm_num : (-1:ℂ) ≠ 0)
    (by rw [arg_neg_one]; constructor <;> linarith [neg_pi_lt_arg (-w),pi_pos])
  rw [neg_mul_neg,mul_one,log_neg_one] at h
  rw [raised,principal,h]

theorem rcont_general (n : ℕ) (hz : -z ∈ slitPlane) : ContinuousAt (raised n) z :=
  Complex.continuous_exp.continuousAt.comp
    ((((continuousAt_clog hz).comp continuousAt_id.neg).add continuousAt_const).div_const _)

omit [NeZero m] in
theorem principal_above (hm : 1 < m) (hi : 0 < w.im) :
    (principal m w)⁻¹.im < 0 := by
  have hh : (1:ℝ) < m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := zero_lt_one.trans hh
  have ht := lt_of_le_of_ne (arg_nonneg_iff.mpr hi.le)
    (fun e => hi.ne (arg_eq_zero_iff.mp e.symm).2.symm)
  have hu : w.arg / m < π :=
    (div_lt_iff₀ hp).mpr ((arg_le_pi w).trans_lt (lt_mul_of_one_lt_right pi_pos hh))
  rw [inv_im]
  apply div_neg_of_neg_of_pos _ (normSq_pos.mpr (principal_ne _ _))
  rw [neg_neg_iff_pos,principal,exp_im,div_natCast_im,log_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (div_pos ht hp) hu)

theorem principal_below (hi : w.im < 0) : 0 < (principal m w)⁻¹.im := by
  have hh : (1:ℝ) ≤ m := by exact_mod_cast NeZero.one_le
  have hp : 0 < (m:ℝ) := zero_lt_one.trans_le hh
  have h₀ := arg_neg_iff.mpr hi
  have hu : -(w.arg / m) < π := by
    rw [←neg_div,div_lt_iff₀ hp]
    exact (neg_lt.mp (neg_pi_lt_arg w)).trans_le (le_mul_of_one_le_right pi_pos.le hh)
  rw [inv_im]
  apply div_pos _ (normSq_pos.mpr (principal_ne _ _))
  rw [principal,exp_im,div_natCast_im,log_im,←mul_neg,←Real.sin_neg]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
    (neg_pos.mpr (div_neg_of_neg_of_pos h₀ hp)) hu)


end Horizon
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

universe w
open Complex
open Real (pi_pos)
open scoped Real
namespace Horizon
variable {m k n : ℕ} [NeZero m] [NeZero n] [NeZero k] {z t w : ℂ}

variable {S : Type w} (σ : ZMod m → Equiv.Perm S)

def ray (m : ℕ) [NeZero m] (i : ZMod m) : ℂ := (root m).val ^ i.val

theorem ray_nat (i : ℕ) : ray m (i : ZMod m) = (root m).val ^ i := by
  rw [ray,ZMod.val_natCast,←pow_eq_pow_mod i root_pow]

theorem ray_pow (i : ZMod m) : ray m i ^ m = 1 := by
  rw [ray,←pow_mul,mul_comm,pow_mul,root_pow,one_pow]

theorem ray_nonzero (i : ZMod m) : ray m i ≠ 0 := pow_ne_zero _ (root m).ne_zero

def turn : Equiv.Perm (S × ZMod m) where
  toFun v := (σ v.2 v.1,v.2 + 1)
  invFun v := ((σ (v.2-1))⁻¹ v.1,v.2-1)
  left_inv v := by simp
  right_inv v := by simp

omit [NeZero m] in
theorem turn_snd (r : ℕ) (x : S) : ((turn σ ^ r) (x,0)).2 = (r : ZMod m) := by
  induction r with
  | zero => rw [pow_zero,Nat.cast_zero];rfl
  | succ r ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,Nat.cast_succ]
    exact congrArg (· +1) ih

omit [NeZero m] in
theorem turn_fst (r : ℕ) (x : S) :
    ((turn σ ^ (r+1)) (x,0)).1 = σ (r:ZMod m) (((turn σ)^r) (x,0)).1 := by
  rw [pow_succ',Equiv.Perm.mul_apply]
  change σ _ _ = _
  rw [turn_snd]

def locate (n : ℕ) [NeZero n] (u r : ℂ) : Equiv.Perm (S × ZMod m) :=
  tag n (turn σ) u r

theorem bearing (hz : z ≠ 0) (ht : t^(m*k) = z^(m*k)) (x : S) :
    ray m ((locate σ (m*k) z t (x,0)).2) = (t/z)^k := by
  have h : (t/z)^(m*k) = 1 := by rw [div_pow,ht,div_self (pow_ne_zero _ hz)]
  rw [locate,tag,turn_snd,ray_nat,←root_power (n:=m) k,←pow_mul,
    mul_comm k (exponent _ _),pow_mul,exp_pow h]

def inverse (k : ℕ) (z : ℂ) := (z^k)⁻¹

theorem polar (hz : z ≠ 0) (ht : t^(m*k) = z^(m*k)) (x : S) :
    inverse k z / ray m ((locate σ (m*k) z t (x,0)).2) = (t^k)⁻¹ := by
  rw [bearing σ hz ht,inverse,div_pow,div_div_eq_mul_div,inv_mul_cancel₀ (pow_ne_zero _ hz),one_div]

theorem at_axis (hz : z ≠ 0) (x : S) :
    inverse k z / ray m ((locate σ (m*k) z (principal (m*k) (z^(m*k))) (x,0)).2) =
      (principal m (z^(m*k)))⁻¹ := by
  rw [polar σ hz (principal_pow (pow_ne_zero _ hz)) x,principal,divide_exp]
  rfl


end Horizon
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

universe w
open Complex
open Real (pi_pos)
open scoped Real
namespace Horizon
variable {m k n : ℕ} [NeZero m] [NeZero n] [NeZero k] {z t w : ℂ}

variable {S : Type w} (σ : ZMod m → Equiv.Perm S)

def lower (m k : ℕ) [NeZero m] [NeZero k] (z : ℂ) := principal (m*k) (z^(m*k))
def upper (m k : ℕ) [NeZero m] [NeZero k] (z : ℂ) := raised (m*k) (z^(m*k))

omit [NeZero m] in
theorem loc_const {r : ℂ → ℂ} (hz : z ≠ 0)
    (hr : ContinuousAt r z) (hw : r z ≠ 0)
    (hp : ∀ u : ℂ, u ≠ 0 → r u ^ n = u ^ n) :
    ∀ᶠ u : ℂ in 𝓝 z, locate σ n u (r u) = locate σ n z (r z) := by
  have he := continuous_ratio (n:=n) hr hw (by
    filter_upwards [tendsto_id.eventually_ne hz] with u hu
    exact (hp _ hu).symm)
  filter_upwards [he] with u hu
  rw [locate,locate,tag,tag,←inv_div,hu,inv_div]

theorem lower_const (hz : z ≠ 0) (he : axis (z^(m*k))) :
    ∀ᶠ u : ℂ in 𝓝 z, locate σ (m*k) u (lower m k u) = locate σ (m*k) z (lower m k z) := by
  have hs : z^(m*k) ∈ slitPlane := Or.inl (axis_iff.mp he).1
  exact loc_const σ hz ((pcont _ hs).comp (f:=fun t : ℂ => t^(m*k))
    (continuousAt_id.pow _)) (principal_ne _ _) (fun _ h => principal_pow (pow_ne_zero _ h))

theorem upper_const (hz : z ≠ 0) (he : ¬axis (z^(m*k))) :
    ∀ᶠ u : ℂ in 𝓝 z, locate σ (m*k) u (upper m k u) = locate σ (m*k) z (upper m k z) := by
  have hs := (slit_iff (pow_ne_zero _ hz)).mpr he
  exact loc_const σ hz ((rcont_general _ hs).comp (f:=fun t : ℂ => t^(m*k))
    (continuousAt_id.pow _)) (raised_ne _ _) (fun _ h => raised_pow (pow_ne_zero _ h))

theorem update_left (h : turn σ ^ (m*k) = 1) (hz : z ≠ 0) (hi : (z^(m*k)).im < 0) :
    locate σ (m*k) z (upper m k z) = turn σ * locate σ (m*k) z (lower m k z) := by
  rw [upper,lower,raise_lower _ hi,locate,locate,
    tag_succ h hz (principal_pow (pow_ne_zero _ hz)),tag,←pow_succ,←pow_succ']

theorem update_right (hi : 0 < (z^(m*k)).im) :
    locate σ (m*k) z (upper m k z) = locate σ (m*k) z (lower m k z) := by
  rw [upper,lower,same_raise _ hi]

theorem axis_position (hz : z ≠ 0) (hb : ‖z‖ < 1) (he : axis (z^(m*k))) (x : S) :
    ∃ c : ℝ, 1 < c ∧ (c:ℂ) * ray m ((locate σ (m*k) z (lower m k z) (x,0)).2) = inverse k z := by
  let i := (locate σ (m*k) z (lower m k z) (x,0)).2
  have e : inverse k z / ray m i = (principal m (z^(m*k)))⁻¹ := at_axis σ hz _
  have ha : axis (inverse k z / ray m i) := by rw [e];exact axis_inv (principal_axis _ he)
  obtain ⟨c,hc,he⟩ := ha
  refine ⟨c,?_,(eq_div_iff (ray_nonzero i)).mp he⟩
  have hn : ‖ray m i‖ = 1 := by
    exact norm_eq_one_of_pow_eq_one (ray_pow i) (NeZero.ne m)
  rw [←Complex.norm_of_nonneg hc.le,he,norm_div,hn,div_one,inverse,norm_inv,norm_pow]
  exact one_lt_inv₀ (pow_pos (norm_pos_iff.mpr hz) _) |>.mpr
    (pow_lt_one₀ (norm_nonneg _) hb (NeZero.ne _))


end Horizon
end BUFM.PoleProof.Branch
end

#print axioms BUFM.PoleProof.Branch.Horizon.axis_position
