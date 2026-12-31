import PencilBranchFraction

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

variable {x y : E}

def Expansion (f : ℂ → ℂ) (x : E) : Prop :=
  ∃ a b : ℂ → ℂ, AnalyticAt ℂ a 0 ∧ AnalyticAt ℂ b 0 ∧ embed (Taylor b) ≠ 0 ∧
    embed (Taylor a) = x * embed (Taylor b) ∧ ∀ᶠ t in 𝓝[≠] 0, a t = f t * b t

theorem nonvanishing (hb : AnalyticAt ℂ g 0) (hh : embed (Taylor g) ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), g t ≠ 0 := by
  rcases hb.eventually_eq_zero_or_eventually_ne_zero with h|h
  · have e : g =ᶠ[𝓝 0] fun _ => 0 := h
    rw [taylor_congr e,taylor_const,map_zero,map_zero] at hh
    exact (hh rfl).elim
  · exact h

theorem expanded (hf : AnalyticAt ℂ f 0) : Expansion f (embed (Taylor f)) := by
  refine ⟨f,fun _ => 1,hf,analyticAt_const,?_,?_,Eventually.of_forall fun z => (mul_one _).symm⟩
  · rw [taylor_const,map_one,map_one]
    exact one_ne_zero
  · rw [taylor_const,map_one,map_one,mul_one]

theorem Expansion.const (c : ℂ) : Expansion (fun _ => c) (scalar c) := by
  have h := expanded (f:=fun _ => c) analyticAt_const
  rw [taylor_const] at h
  exact h

theorem Expansion.id : Expansion id (embed X) := by
  rw [←taylor_id];exact expanded analyticAt_id

theorem Expansion.congr (hf : Expansion f x) (h : f =ᶠ[𝓝[≠] 0] g) : Expansion g x := by
  obtain ⟨a,b,ha,hb,hc,he,ht⟩ := hf
  exact ⟨a,b,ha,hb,hc,he,by filter_upwards [ht,h] with t e h';rw [e,h']⟩

theorem Expansion.add (hf : Expansion f x) (hg : Expansion g y) :
    Expansion (fun t => f t + g t) (x+y) := by
  obtain ⟨a,b,ha,hb,hc,he,ht⟩ := hf
  obtain ⟨u,v,hu,hv,hw,hd,hl⟩ := hg
  refine ⟨fun t => a t*v t + u t*b t,fun t => b t*v t,(ha.mul hv).add (hu.mul hb),
    hb.mul hv,?_,?_,?_⟩
  · rw [taylor_product hb hv,map_mul]
    exact mul_ne_zero hc hw
  · rw [taylor_sum (f:=fun t => a t*v t) (g:=fun t => u t*b t) (ha.mul hv) (hu.mul hb),
      taylor_product ha hv,taylor_product hu hb,taylor_product hb hv,map_add,map_mul,map_mul,
      map_mul,he,hd]
    ring
  · filter_upwards [ht,hl] with t h₁ h₂
    rw [h₁,h₂];ring

theorem Expansion.mul (hf : Expansion f x) (hg : Expansion g y) :
    Expansion (fun t => f t * g t) (x*y) := by
  obtain ⟨a,b,ha,hb,hc,he,ht⟩ := hf
  obtain ⟨u,v,hu,hv,hw,hd,hl⟩ := hg
  refine ⟨fun t => a t*u t,fun t => b t*v t,ha.mul hu,hb.mul hv,?_,?_,?_⟩
  · rw [taylor_product hb hv,map_mul]
    exact mul_ne_zero hc hw
  · rw [taylor_product ha hu,taylor_product hb hv,map_mul,map_mul,he,hd]
    ring
  · filter_upwards [ht,hl] with t h₁ h₂
    rw [h₁,h₂];ring

theorem Expansion.iff (hf : Expansion f x) (hg : Expansion g y) :
    x = y ↔ f =ᶠ[𝓝[≠] 0] g := by
  obtain ⟨a,b,ha,hb,hc,he,ht⟩ := hf
  obtain ⟨u,v,hu,hv,hw,hd,hl⟩ := hg
  have h := taylor_ext (f:=fun t => a t*v t) (g:=fun t => u t*b t) (ha.mul hv) (hu.mul hb)
  rw [taylor_product ha hv,taylor_product hu hb,←faithful.eq_iff,map_mul,map_mul,he,hd,
    mul_assoc,mul_assoc,mul_comm (embed (Taylor v)),mul_left_inj' (mul_ne_zero hc hw)] at h
  rw [h]
  constructor
  · intro h'
    filter_upwards [ht,hl,h',nonvanishing hb hc, nonvanishing hv hw] with t h₁ h₂ e h₃ h₄
    rw [h₁,h₂,mul_assoc,mul_assoc,mul_comm (v t)] at e
    exact mul_right_cancel₀ (mul_ne_zero h₃ h₄) e
  · intro h'
    filter_upwards [ht,hl,h'] with t h₁ h₂ e
    rw [h₁,h₂,e];ring

theorem Expansion.unique (hf : Expansion f x) (hg : Expansion f y) : x = y :=
  (hf.iff hg).mpr EventuallyEq.rfl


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

variable {x y : E}

theorem scale_tendsto (a : ℂˣ) :
    Tendsto (fun z : ℂ => a.val*z) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have h : ContinuousAt (fun z : ℂ => a.val*z) 0 := continuous_const.continuousAt.mul continuousAt_id
    simpa only [mul_zero] using h.tendsto.mono_left
      (show 𝓝[≠] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero a.ne_zero ht

theorem Expansion.scale (hf : Expansion f x) (a : ℂˣ) :
    Expansion (fun z => f (a*z)) (spin a x) := by
  obtain ⟨b,c,hb,hc,hw,he,ht⟩ := hf
  refine ⟨fun z => b (a*z),fun z => c (a*z),scaled hb a,scaled hc a,?_,?_,?_⟩
  · rw [taylor_scale hc a.ne_zero,←spin_val]
    exact (map_ne_zero_iff _ (spin a).injective).mpr hw
  · rw [taylor_scale hb a.ne_zero,taylor_scale hc a.ne_zero,←spin_val,←spin_val,he,map_mul]
  · exact (scale_tendsto a).eventually ht

theorem Expansion.pow (hf : Expansion f x) (n : ℕ) :
    Expansion (fun t => f t ^ n) (x^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    simpa using Expansion.const 1
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

theorem Expansion.sub (hf : Expansion f x) (hg : Expansion g y) :
    Expansion (fun t => f t - g t) (x-y) := by
  simpa only [map_neg,map_one,neg_one_mul,sub_eq_add_neg] using hf.add ((Expansion.const (-1)).mul hg)

theorem expansion_of_bound {d : ℂ → ℂ} {A : ℝ} (hd : AnalyticAt ℂ d 0)
    (hn : ∀ᶠ t in 𝓝[≠] (0:ℂ), d t ≠ 0)
    (hf : ∀ᶠ t in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ f t)
    (he : ∀ᶠ t in 𝓝[≠] (0:ℂ), ‖f t * d t‖ ≤ A) : ∃ x : E, Expansion f x := by
  let F := fun t => f t * d t
  have e : ∀ᶠ t in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ F t ∧ ‖F t‖ ≤ A := by
    filter_upwards [hf,he,hd.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
      with t h₁ h₂ h₃
    exact ⟨h₁.mul h₃.differentiableAt,h₂⟩
  obtain ⟨s,hs,es⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp e
  have hdiff : DifferentiableOn ℂ F (s \ {0}) := fun t ht => (es ht).1.differentiableWithinAt
  have hbound : BddAbove (norm ∘ F '' (s \ {0})) := by
    refine ⟨A,?_⟩
    rintro z ⟨t,ht,rfl⟩
    exact (es ht).2
  have hT := (Complex.differentiableOn_update_limUnder_of_bddAbove hs hdiff hbound).analyticAt hs
  let G := update F 0 (limUnder (𝓝[≠] 0) F)
  have hw : embed (Taylor d) ≠ 0 := by
    intro h
    have hh := taylor_zero hd (faithful (h.trans (map_zero _).symm))
    obtain ⟨t,ht,ht'⟩ := (hn.and (hh.filter_mono nhdsWithin_le_nhds)).exists
    exact ht ht'
  refine ⟨embed (Taylor G) / embed (Taylor d),G,d,hT,hd,hw,(div_mul_cancel₀ _ hw).symm,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact update_of_ne (show t ≠ 0 from ht) _ F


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

variable {x y : E}

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
  {F G : ℂ → A →+* ℂ} {J : ℂ → B →+* ℂ}

def Regular (F : ℂ → A →+* ℂ) : Prop :=
  ∀ a : A, ∃ z : E, Expansion (fun t => F t a) z

def evaluate (h : Regular F) : A →+* E where
  toFun a := (h a).choose
  map_zero' := by
    have h' := (h 0).choose_spec
    have he := (h'.iff (Expansion.const 0)).mpr (Eventually.of_forall fun _ => map_zero _)
    rw [map_zero] at he
    exact he
  map_one' := by
    have h' := (h 1).choose_spec
    have he := (h'.iff (Expansion.const 1)).mpr (Eventually.of_forall fun _ => map_one _)
    rw [map_one] at he
    exact he
  map_add' a b := by
    have h' := (h (a+b)).choose_spec
    exact (h'.iff ((h a).choose_spec.add (h b).choose_spec)).mpr
      (Eventually.of_forall fun _ => map_add _ _ _)
  map_mul' a b := by
    have h' := (h (a*b)).choose_spec
    exact (h'.iff ((h a).choose_spec.mul (h b).choose_spec)).mpr
      (Eventually.of_forall fun _ => map_mul _ _ _)

theorem evaluate_value (h : Regular F) (a : A) :
    Expansion (fun t => F t a) (evaluate h a) := (h a).choose_spec

theorem evaluate_nat (h : Regular F) (k : Regular J) (φ : A →+* B)
    (e : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ a, F t a = J t (φ a)) :
    evaluate h = (evaluate k).comp φ := by
  ext a
  exact ((evaluate_value h a).iff (evaluate_value k (φ a))).mpr (e.mono fun _ h' => h' a)

theorem evaluate_spin (h : Regular F) (k : Regular G) (u : ℂˣ)
    (e : ∀ᶠ t in 𝓝[≠] (0:ℂ), F (u*t) = G t) :
    (spin u).comp (evaluate h) = evaluate k := by
  ext a
  apply (((evaluate_value h a).scale u).iff (evaluate_value k a)).mpr
  filter_upwards [e] with t ht
  rw [ht]

theorem evaluate_equal (R : Type v) [CommRing R] [Algebra R A] [Algebra.FiniteType R A]
    (h : Regular F) (k : Regular G)
    (e : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ r, F t (algebraMap R A r) = G t (algebraMap R A r))
    (hh : evaluate h = evaluate k) : F =ᶠ[𝓝[≠] 0] G := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R:=R) (A:=A)
  have hr : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ a ∈ s, F t a = G t a := by
    apply (s.eventually_all).mpr
    exact fun a _ => ((evaluate_value h a).iff (evaluate_value k a)).mp (DFunLike.congr_fun hh a)
  filter_upwards [e,hr] with t et rt
  ext a
  have ha : a ∈ Algebra.adjoin R (s : Set A) := by rw [hs];trivial
  exact Algebra.adjoin_induction (p:=fun x _ => F t x = G t x) rt et
    (fun x y _ _ h₁ h₂ => by dsimp only at h₁ h₂ ⊢;rw [map_add,map_add,h₁,h₂])
    (fun x y _ _ h₁ h₂ => by dsimp only at h₁ h₂ ⊢;rw [map_mul,map_mul,h₁,h₂]) ha


end BUFM.PoleProof.Branch
end

#print axioms BUFM.PoleProof.Branch.evaluate_equal
#print axioms BUFM.PoleProof.Branch.expansion_of_bound
