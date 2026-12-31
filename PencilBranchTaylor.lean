import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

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

def Taylor (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => (swap dslope 0)^[n] f 0

theorem constant_term : coeff ℂ 0 (Taylor f) = f 0 := by rw [Taylor,coeff_mk];rfl

theorem next_coeff (n : ℕ) :
    coeff ℂ (n+1) (Taylor f) = coeff ℂ n (Taylor (dslope f 0)) := by
  rw [Taylor,Taylor,coeff_mk,coeff_mk,iterate_succ_apply]

theorem expand (f : ℂ → ℂ) :
    Taylor f = C ℂ (f 0) + X * Taylor (dslope f 0) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [constant_term,coeff_zero_eq_constantCoeff,map_add,map_mul,constantCoeff_C,
      constantCoeff_X,zero_mul,add_zero]
  | succ n => rw [next_coeff,map_add,coeff_succ_X_mul,coeff_C,if_neg (Nat.succ_ne_zero _),zero_add]

theorem analytic_dslope (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (dslope f 0) 0 := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨_,hp.has_fpower_series_dslope_fslope⟩

theorem dslope_sum (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    dslope (fun z => f z + g z) 0 = fun z => dslope f 0 z + dslope g 0 z := by
  funext z
  by_cases hz : z = 0
  · subst z
    rw [dslope_same,dslope_same,dslope_same,deriv_add hf.differentiableAt hg.differentiableAt]
  simp only [dslope_of_ne _ hz,slope_def_field]
  ring

theorem dslope_prod (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    dslope (fun z => f z * g z) 0 = fun z => dslope f 0 z * g z + f 0 * dslope g 0 z := by
  funext z
  by_cases hz : z = 0
  · subst z
    rw [dslope_same,dslope_same,dslope_same,deriv_mul hf.differentiableAt hg.differentiableAt]
  simp only [dslope_of_ne _ hz,slope_def_field]
  ring

theorem dslope_cst (c : ℂ) : dslope (fun _ : ℂ => c) 0 = fun _ => 0 := by
  funext z
  by_cases hz : z = 0
  · subst z
    rw [dslope_same,deriv_const]
  rw [dslope_of_ne _ hz,slope_def_field,sub_self,zero_div]

theorem taylor_const (c : ℂ) : Taylor (fun _ => c) = C ℂ c := by
  apply PowerSeries.ext
  intro n
  induction n generalizing c with
  | zero => rw [constant_term,coeff_C,if_pos rfl]
  | succ n ih =>
    rw [next_coeff,dslope_cst,ih,coeff_C,coeff_C,if_neg (Nat.succ_ne_zero _)]
    simp

theorem taylor_sum (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    Taylor (fun z => f z + g z) = Taylor f + Taylor g := by
  apply PowerSeries.ext
  intro n
  induction n generalizing f g with
  | zero => rw [map_add,constant_term,constant_term,constant_term]
  | succ n ih =>
    rw [next_coeff,dslope_sum hf hg,ih (analytic_dslope hf) (analytic_dslope hg),map_add,map_add,
      next_coeff,next_coeff]

theorem taylor_product (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    Taylor (fun z => f z * g z) = Taylor f * Taylor g := by
  apply PowerSeries.ext
  intro n
  induction n generalizing f g with
  | zero =>
    rw [constant_term,coeff_zero_eq_constantCoeff,map_mul]
    rfl
  | succ n ih =>
    rw [next_coeff,dslope_prod hf hg,
      taylor_sum (f:=fun z => dslope f 0 z * g z) (g:=fun z => f 0 * dslope g 0 z)
        ((analytic_dslope hf).mul hg) (analyticAt_const.mul (analytic_dslope hg)),
      map_add,ih (analytic_dslope hf) hg,ih analyticAt_const (analytic_dslope hg),taylor_const]
    conv => rhs; rw [expand f,add_mul,mul_assoc,map_add,coeff_succ_X_mul,coeff_C_mul,next_coeff]
    rw [coeff_C_mul,add_comm]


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

theorem taylor_id : Taylor id = X := by
  have hs : dslope (id : ℂ → ℂ) 0 = fun _ => 1 := by
    funext x
    by_cases hx : x = 0
    · subst x;rw [dslope_same,deriv_id]
    rw [dslope_of_ne _ hx,slope_def_field,id_eq,id_eq,sub_zero,div_self hx]
  rw [expand,hs,id_eq,map_zero,zero_add,taylor_const,map_one,mul_one]

theorem taylor_sub (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    Taylor (fun z => f z - g z) = Taylor f - Taylor g := by
  apply eq_sub_iff_add_eq.mpr
  rw [←taylor_sum (f:=fun z => f z - g z) (hf.sub hg) hg]
  simp only [sub_add_cancel]

theorem taylor_congr (h : f =ᶠ[𝓝 0] g) : Taylor f = Taylor g := by
  apply PowerSeries.ext
  intro n
  induction n generalizing f g with
  | zero => rw [constant_term,constant_term,h.eq_of_nhds]
  | succ n ih =>
    rw [next_coeff,next_coeff]
    apply ih
    filter_upwards [h] with x hx
    by_cases hz : x = 0
    · subst x;rw [dslope_same,dslope_same,h.deriv_eq]
    rw [dslope_of_ne _ hz,dslope_of_ne _ hz,slope_def_field,slope_def_field,hx,h.eq_of_nhds]

theorem taylor_zero (hf : AnalyticAt ℂ f 0) (h : Taylor f = 0) : ∀ᶠ x in 𝓝 0, f x = 0 := by
  obtain ⟨p,hp⟩ := hf
  apply hp.locally_zero_iff.mpr
  by_contra hn
  have ht := congrArg (coeff ℂ p.order) h
  rw [Taylor,coeff_mk,map_zero] at ht
  exact hp.iterate_dslope_fslope_ne_zero hn ht

theorem taylor_ext (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    Taylor f = Taylor g ↔ f =ᶠ[𝓝[≠] 0] g := by
  constructor
  · intro h
    have he : Taylor (fun z => f z - g z) = 0 := by rw [taylor_sub hf hg,h,sub_self]
    filter_upwards [(taylor_zero (hf.sub hg) he).filter_mono nhdsWithin_le_nhds] with x hx
    exact sub_eq_zero.mp hx
  · intro h
    exact taylor_congr ((hf.frequently_eq_iff_eventually_eq hg).mp h.frequently)

theorem scaled (hf : AnalyticAt ℂ f 0) (a : ℂ) : AnalyticAt ℂ (fun x => f (a*x)) 0 := by
  have ht : AnalyticAt ℂ (fun x => a*x) 0 := analyticAt_const.mul analyticAt_id
  exact (show AnalyticAt ℂ f (a*0) by rwa [mul_zero]).comp ht

theorem taylor_scale (hf : AnalyticAt ℂ f 0) {a : ℂ} (ha : a ≠ 0) :
    Taylor (fun z => f (a*z)) = rescale a (Taylor f) := by
  apply PowerSeries.ext
  intro n
  induction n generalizing f with
  | zero =>
    rw [constant_term,coeff_rescale,constant_term,mul_zero,pow_zero,one_mul]
  | succ n ih =>
    have hd : Taylor (dslope (fun z => f (a*z)) 0) =
        Taylor (fun z => a * dslope f 0 (a*z)) := by
      apply (taylor_ext (analytic_dslope (scaled hf a))
        (analyticAt_const.mul (scaled (analytic_dslope hf) a))).mpr
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h : z ≠ 0 := hz
      rw [Pi.mul_apply,dslope_of_ne _ h,dslope_of_ne _ (mul_ne_zero ha h),slope_def_field,slope_def_field,
        mul_zero,sub_zero,sub_zero,mul_comm a z,←div_div,mul_div_cancel₀ _ ha]
    rw [next_coeff,hd,taylor_product analyticAt_const (scaled (analytic_dslope hf) a),taylor_const,
      coeff_C_mul,ih (analytic_dslope hf),coeff_rescale,coeff_rescale,next_coeff,pow_succ',mul_assoc]


end BUFM.PoleProof.Branch
end

#print axioms BUFM.PoleProof.Branch.taylor_scale
