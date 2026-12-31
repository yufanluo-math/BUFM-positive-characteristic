import PencilBranchSeries
import Mathlib.RingTheory.RootsOfUnity.Complex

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

def root (n : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * π * I / n)) (Complex.exp_ne_zero _)

theorem primitive : IsPrimitiveRoot (root n).val n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)

theorem root_pow : (root n).val ^ n = 1 := primitive.pow_eq_one

def principal (n : ℕ) (z : ℂ) := Complex.exp (Complex.log z / n)
def raised (n : ℕ) (z : ℂ) := Complex.exp ((Complex.log (-z) + π*I) / n)

theorem principal_ne (n : ℕ) (z : ℂ) : principal n z ≠ 0 := Complex.exp_ne_zero _
theorem raised_ne (n : ℕ) (z : ℂ) : raised n z ≠ 0 := Complex.exp_ne_zero _

theorem principal_pow (hz : z ≠ 0) : (principal n z) ^ n = z := by
  rw [principal,←Complex.exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n)),
    Complex.exp_log hz]

theorem raised_pow (hz : z ≠ 0) : (raised n z) ^ n = z := by
  rw [raised,←Complex.exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n)),
    Complex.exp_add,Complex.exp_log (neg_ne_zero.mpr hz),Complex.exp_pi_mul_I,
    neg_mul_neg,mul_one]

theorem pcont (n : ℕ) (hz : z ∈ slitPlane) : ContinuousAt (principal n) z :=
  Complex.continuous_exp.continuousAt.comp ((continuousAt_clog hz).div_const _)

theorem rcont (n : ℕ) (hz : z.re < 0) : ContinuousAt (raised n) z :=
  Complex.continuous_exp.continuousAt.comp
    ((((continuousAt_clog (x := -z) (Or.inl (by simpa))).comp
      continuousAt_id.neg).add continuousAt_const).div_const _)

theorem raise_upper (n : ℕ) (hz : w.re < 0) (hi : 0 ≤ w.im) :
    raised n w = principal n w := by
  have hn : w ≠ 0 := fun h => by rw [h] at hz;simp at hz
  have hh : (-w).arg ≤ 0 := by
    rcases hi.eq_or_lt with hi|hi
    · exact (arg_eq_zero_iff.mpr ⟨by simp [hz.le],by simp [←hi]⟩).le
    · exact (arg_neg_iff.mpr (by simpa)).le
  have h := Complex.log_mul (neg_ne_zero.mpr hn) (by norm_num : (-1:ℂ) ≠ 0)
    (by rw [arg_neg_one]; constructor <;> linarith [neg_pi_lt_arg (-w),pi_pos])
  rw [neg_mul_neg,mul_one,log_neg_one] at h
  rw [raised,principal,h]

theorem raise_lower (n : ℕ) (hi : w.im < 0) :
    raised n w = (root n).val * principal n w := by
  have hn : w ≠ 0 := fun h => by rw [h] at hi;simp at hi
  have h := Complex.log_mul hn (by norm_num : (-1:ℂ) ≠ 0)
    (by rw [arg_neg_one]; constructor <;> linarith [neg_pi_lt_arg w,arg_neg_iff.mpr hi,pi_pos])
  rw [mul_neg_one,log_neg_one] at h
  rw [raised,h,principal,root,Units.val_mk0,←Complex.exp_add]
  congr 1;ring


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

def exponent (n : ℕ) [NeZero n] (z : ℂ) :=
  if h : z ^ n = 1 then (primitive.eq_pow_of_pow_eq_one h).choose else 0

theorem exp_pow (hz : z ^ n = 1) : (root n).val ^ exponent n z = z := by
  rw [exponent,dif_pos hz]
  exact (primitive.eq_pow_of_pow_eq_one hz).choose_spec.2

def tag (n : ℕ) [NeZero n] (σ : Equiv.Perm S) (r z : ℂ) := σ ^ exponent n (z / r)

theorem tag_succ (hσ : σ ^ n = 1) (hw : w ≠ 0) (hz : z ^ n = w ^ n) :
    tag n σ w ((root n).val * z) = tag n σ w z * σ := by
  have h₁ : (z / w)^n = 1 := by rw [div_pow,hz,div_self (pow_ne_zero _ hw)]
  have h₂ : ((root n).val * z / w)^n = 1 := by
    rw [div_pow,mul_pow,root_pow,one_mul,hz,div_self (pow_ne_zero _ hw)]
  have h₃ : (root n).val ^ exponent n ((root n).val*z/w) =
      (root n).val ^ (exponent n (z/w)+1) := by
    rw [exp_pow h₂,pow_succ',exp_pow h₁,mul_div_assoc]
  rw [pow_eq_pow_mod _ root_pow,pow_eq_pow_mod (exponent n (z/w)+1) root_pow] at h₃
  have he := primitive.pow_inj (Nat.mod_lt _ (NeZero.pos n)) (Nat.mod_lt _ (NeZero.pos n)) h₃
  rw [tag,tag,←pow_succ,pow_eq_pow_mod _ hσ,pow_eq_pow_mod (exponent n (z/w)+1) hσ,he]

theorem tag_shift (hσ : σ ^ n = 1) (hw : w ≠ 0) (hz : z ^ n = w ^ n) :
    σ * tag n σ ((root n).val*w) z = tag n σ w z := by
  have e : tag n σ w z = tag n σ ((root n).val*w) ((root n).val*z) := by
    rw [tag,tag,mul_div_mul_left _ _ (root n).ne_zero]
  have he : z ^ n = ((root n).val * w) ^ n := by rw [mul_pow,root_pow,one_mul,hz]
  rw [e,tag_succ hσ (mul_ne_zero (root n).ne_zero hw) he,tag,←pow_succ',←pow_succ]

theorem continuous_ratio {r : ℂ → ℂ} (hr : ContinuousAt r z) (hw : r z ≠ 0)
    (hp : ∀ᶠ u in 𝓝 z, u ^ n = r u ^ n) : ∀ᶠ u in 𝓝 z, u / r u = z / r z := by
  have ht : ∀ᶠ u in 𝓝 z, ∀ i : Fin n, u / r u = (root n).val ^ (i:ℕ) →
      z / r z = (root n).val ^ (i:ℕ) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : z / r z = (root n).val ^ (i:ℕ)
    · exact Eventually.of_forall fun _ _ => hi
    filter_upwards [((continuousAt_id.div hr hw).tendsto.eventually_ne hi)] with u h
    exact fun e => (h e).elim
  filter_upwards [ht,hp,hr.tendsto.eventually_ne hw] with u h e hu
  have he : (u / r u) ^ n = 1 := by rw [div_pow,e,div_self (pow_ne_zero _ hu)]
  obtain ⟨i,hi,he'⟩ := primitive.eq_pow_of_pow_eq_one he
  exact he'.symm.trans (h ⟨i,hi⟩ he'.symm).symm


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

variable {Y : Type v} {c d : ℂ → S → Y}

def Matching (σ : Equiv.Perm S) (c d : ℂ → S → Y) : Prop :=
  ∀ᶠ w : ℂ in 𝓝 0, w.re < 0 → ∀ x,
    (0 < w.im → d (1-w) x = c (1-w) x) ∧
    (w.im < 0 → d (1-w) x = c (1-w) (σ x))

def line (n : ℕ) (u : ℂ) := 1 - u ^ n

def route (n : ℕ) [NeZero n] (σ : Equiv.Perm S) (c d : ℂ → S → Y) (x : S) (u : ℂ) :=
  if u ^ n ∈ slitPlane then c (line n u) (tag n σ (principal n (u^n)) u x)
  else d (line n u) (tag n σ (raised n (u^n)) u x)

theorem route_turn (hσ : σ ^ n = 1) (hz : z ≠ 0) (x : S) :
    route n σ c d x ((root n).val * z) = route n σ c d (σ x) z := by
  unfold route line
  rw [mul_pow,root_pow,one_mul,tag_succ hσ (principal_ne _ _)
    (principal_pow (pow_ne_zero _ hz)).symm,
    tag_succ hσ (raised_ne _ _) (raised_pow (pow_ne_zero _ hz)).symm]
  rfl

theorem left_of_not_slit {u : ℂ} (hz : u ≠ 0) (e : u ∉ slitPlane) : u.re < 0 := by
  have h : ¬(0 < u.re ∨ u.im ≠ 0) := e
  push_neg at h
  rcases h.1.eq_or_lt with hh|hh
  · exact False.elim (hz (Complex.ext hh h.2))
  exact hh

theorem route_outer (hσ : σ ^ n = 1) (h : Matching σ c d) :
    ∀ᶠ u : ℂ in 𝓝 0, (u ^ n).re < 0 → ∀ x,
      route n σ c d x u = d (line n u) (tag n σ (raised n (u^n)) u x) := by
  have ht : Tendsto (fun u : ℂ => u^n) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,zero_pow (NeZero.ne n)] using (continuousAt_id (x:=(0:ℂ))).pow n
      |>.tendsto
  filter_upwards [ht.eventually h] with u hu
  intro e x
  unfold route
  split_ifs with hs
  · have hi : (u^n).im ≠ 0 := hs.resolve_left (not_lt.mpr e.le)
    have hz : u^n ≠ 0 := fun hh => hi (by rw [hh];rfl)
    rcases lt_or_gt_of_ne hi with hi|hi
    · rw [raise_lower _ hi,line,(hu e _).2 hi,←Equiv.Perm.mul_apply,
        tag_shift hσ (principal_ne _ _) (principal_pow hz).symm]
    rw [raise_upper _ e hi.le,line,(hu e _).1 hi]
  rfl

theorem route_slit (hz : z ≠ 0) (hw : z^n ∈ slitPlane) (x : S) :
    ∀ᶠ u : ℂ in 𝓝 z, route n σ c d x u = c (line n u) (tag n σ (principal n (z^n)) z x) := by
  have h := (continuousAt_id (x:=z)).pow n
  have he := continuous_ratio (n:=n) (r:=fun u => principal n (u^n))
    ((pcont n hw).comp (f:=fun u : ℂ => u ^ n) h) (principal_ne _ _) (by
      filter_upwards [tendsto_id.eventually_ne hz] with u hu
      exact (principal_pow (pow_ne_zero _ hu)).symm)
  filter_upwards [h (isOpen_slitPlane.mem_nhds hw),he] with u hu e
  change u^n ∈ slitPlane at hu
  rw [route,if_pos hu,tag,tag,e]

theorem route_left (hσ : σ ^ n = 1) (h : Matching σ c d) :
    ∀ᶠ z : ℂ in 𝓝 0, (z^n).re < 0 → ∀ x, ∀ᶠ u : ℂ in 𝓝 z,
      route n σ c d x u = d (line n u) (tag n σ (raised n (z^n)) z x) := by
  filter_upwards [(route_outer hσ h).eventually_nhds] with z hz
  intro hw x
  have he : z^n ≠ 0 := fun hh => by rw [hh] at hw;simp at hw
  have ht := (continuousAt_id (x:=z)).pow n
  have er := continuous_ratio (n:=n) (r:=fun u => raised n (u^n))
    ((rcont n hw).comp (f:=fun u : ℂ => u ^ n) ht) (raised_ne _ _) (by
      filter_upwards [ht.tendsto.eventually_ne he] with u hu
      exact (raised_pow hu).symm)
  filter_upwards [hz,er,(Complex.continuous_re.continuousAt.comp ht).tendsto.eventually (gt_mem_nhds hw)] with u hu e w
  rw [hu w x,tag,tag,e]


end BUFM.PoleProof.Branch
end

#print axioms BUFM.PoleProof.Branch.route_turn
#print axioms BUFM.PoleProof.Branch.route_left
