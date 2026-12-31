import PencilBranchRoute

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

universe w'
variable {Y : Type v} {c d : ℂ → S → Y}

theorem pow_tendsto (n : ℕ) [NeZero n] : Tendsto (fun u : ℂ => u^n) (𝓝 0) (𝓝 0) := by
  simpa only [id_eq,zero_pow (NeZero.ne n)] using ((continuousAt_id (x:=(0:ℂ))).pow n).tendsto

def Charts (c d : ℂ → S → Y) (P : ℂ → (S → Y) → Prop) : Prop :=
  ∀ᶠ w : ℂ in 𝓝 0, (w ∈ slitPlane → P (1-w) (c (1-w))) ∧
    (w.re < 0 → P (1-w) (d (1-w)))

theorem Charts.project {P : ℂ → (S → Y) → Prop} {Q : ℂ → (S → Y) → Prop}
    (hp : Charts c d P) (h : ∀ t u, P t u → Q t u) : Charts c d Q := by
  filter_upwards [hp] with w hw
  exact ⟨fun e => h _ _ (hw.1 e),fun e => h _ _ (hw.2 e)⟩

theorem route_property {P : ℂ → (S → Y) → Prop} (hp : Charts c d P)
    (he : ∀ t u (γ : Equiv.Perm S), P t u → P t (u ∘ γ)) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, P (line n z) (fun x => route n σ c d x z) := by
  filter_upwards [((pow_tendsto n).eventually hp).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z h hz
  by_cases hs : z^n ∈ slitPlane
  · simp only [route,if_pos hs]
    exact he _ _ _ (h.1 hs)
  simp only [route,if_neg hs]
  exact he _ _ _ (h.2 (left_of_not_slit (pow_ne_zero n (show z ≠ 0 from hz)) hs))

theorem route_inj (hp : Charts c d (fun _ u => Injective u)) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, Injective (fun x => route n σ c d x z) :=
  route_property hp (fun _ _ γ hu => hu.comp γ.injective)

theorem route_proj {p : Y → ℂ} (hp : Charts c d (fun t u => ∀ x, p (u x) = t)) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, ∀ x, p (route n σ c d x z) = line n z :=
  route_property hp (fun _ _ γ hu x => hu (γ x))

theorem route_diff {F : Y → ℂ} (hσ : σ ^ n = 1) (h : Matching σ c d)
    (hF : ∀ᶠ w : ℂ in 𝓝 0, (w ∈ slitPlane →
        ∀ x, DifferentiableAt ℂ (fun t => F (c t x)) (1-w)) ∧
      (w.re < 0 → ∀ x, DifferentiableAt ℂ (fun t => F (d t x)) (1-w))) (x : S) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, DifferentiableAt ℂ (fun t => F (route n σ c d x t)) z := by
  filter_upwards [((pow_tendsto n).eventually hF).filter_mono nhdsWithin_le_nhds,
    (route_left hσ h).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z he hr hz
  have hd : DifferentiableAt ℂ (line n) z :=
    (differentiableAt_const _).sub (differentiableAt_id.pow n)
  by_cases hs : z^n ∈ slitPlane
  · refine ((he.1 hs (tag n σ (principal n (z^n)) z x)).comp (f:=line n) z hd).congr_of_eventuallyEq ?_
    filter_upwards [route_slit (σ:=σ) (c:=c) (d:=d) hz hs x] with t ht
    exact congrArg F ht
  have hl := left_of_not_slit (pow_ne_zero n (show z ≠ 0 from hz)) hs
  refine ((he.2 hl (tag n σ (raised n (z^n)) z x)).comp (f:=line n) z hd).congr_of_eventuallyEq ?_
  filter_upwards [hr hl x] with t ht
  exact congrArg F ht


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

universe w'
variable {Y : Type v} {c d : ℂ → S → Y}

variable {T : Type u} {Z : Type v} {τ : Equiv.Perm T} {a b : ℂ → T → Z}
    {proj : S → T} {φ : Y → Z}

theorem tag_commute (h : ∀ x, proj (σ x) = τ (proj x)) (u z : ℂ) (x : S) :
    proj (tag n σ u z x) = tag n τ u z (proj x) := by
  change Semiconj proj σ τ at h
  rw [tag,tag,Equiv.Perm.coe_pow,Equiv.Perm.coe_pow]
  exact h.iterate_right _ x

theorem route_nat (h : ∀ x, proj (σ x) = τ (proj x))
    (hh : ∀ᶠ w : ℂ in 𝓝 0, (w ∈ slitPlane → ∀ x, φ (c (1-w) x) = a (1-w) (proj x)) ∧
      (w.re < 0 → ∀ x, φ (d (1-w) x) = b (1-w) (proj x))) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, ∀ x, φ (route n σ c d x z) = route n τ a b (proj x) z := by
  filter_upwards [((pow_tendsto n).eventually hh).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z he hz
  intro x
  unfold route line
  split_ifs with hs
  · rw [he.1 hs,tag_commute h]
  · rw [he.2 (left_of_not_slit (pow_ne_zero n (show z ≠ 0 from hz)) hs),tag_commute h]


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

universe w'
variable {Y : Type v} {c d : ℂ → S → Y}

theorem growth {D : ℂ → ℂ} {H : ℂ → ℝ} {B : ℂ → ℝ} {k : ℕ} {C : ℝ}
    (hD : AnalyticAt ℂ D 0)
    (hne : ∀ᶠ t in 𝓝[≠] (0:ℂ), D t ≠ 0)
    (hf : ∀ᶠ t in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ f t)
    (hC : 0 ≤ C) (hB : ContinuousAt B 0)
    (h : ∀ᶠ t in 𝓝[≠] (0:ℂ), ‖f t‖ ≤ C * H t ^ k ∧ 0 ≤ H t ∧ H t * ‖D t‖ ≤ B t) :
    ∃ x : E, Expansion f x := by
  apply expansion_of_bound (A:=C * (B 0 + 1)^k) (hD.fun_pow k)
    (hne.mono fun _ ht => pow_ne_zero k ht) hf
  filter_upwards [h,(hB.tendsto.eventually (gt_mem_nhds
    (lt_add_one (B 0)))).filter_mono nhdsWithin_le_nhds] with t ht hb
  rw [norm_mul,norm_pow]
  apply (mul_le_mul_of_nonneg_right ht.1 (pow_nonneg (norm_nonneg _) _)).trans
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ht.2.1 (norm_nonneg _))
    (ht.2.2.trans (le_of_lt hb)) _) hC

theorem exists_route {p : Y → ℂ} {F : Y → ℂ} {D : ℂ → ℂ} {B H : ℂ → ℝ}
    (hσ : σ ^ n = 1) (h : Matching σ c d)
    (hp : Charts c d (fun t u => ∀ x, p (u x) = t))
    (hF : ∀ᶠ w : ℂ in 𝓝 0, (w ∈ slitPlane →
        ∀ x, DifferentiableAt ℂ (fun t => F (c t x)) (1-w)) ∧
      (w.re < 0 → ∀ x, DifferentiableAt ℂ (fun t => F (d t x)) (1-w)))
    (hD : AnalyticAt ℂ D 1) (hB : ContinuousAt B 1)
    (hne : ∀ y, D (p y) ≠ 0)
    (hH : ∀ t, 0 ≤ H t ∧ ‖D t‖ * H t ≤ B t)
    (hb : ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖F y‖ ≤ C * H (p y)^k)
    (x : S) : ∃ e : E, Expansion (fun t => F (route n σ c d x t)) e := by
  obtain ⟨k,C,hC,hg⟩ := hb
  have ht : AnalyticAt ℂ (line n) 0 :=
    analyticAt_const.sub (analyticAt_id.pow n)
  have hl : line n 0 = 1 := by rw [line,zero_pow (NeZero.ne n),sub_zero]
  rw [←hl] at hD hB
  apply growth (k:=k) (H:=H ∘ line n) (hD.comp ht) _ (route_diff hσ h hF x)
    hC (hB.comp ht.continuousAt)
  · filter_upwards [route_proj (n:=n) (σ:=σ) hp] with t he
    have hs := hg (route n σ c d x t)
    rw [he x] at hs
    exact ⟨hs,(hH _).1,(mul_comm _ _).le.trans (hH _).2⟩
  · filter_upwards [route_proj (n:=n) (σ:=σ) hp] with t he
    rw [Function.comp_apply,←he x]
    exact hne (route n σ c d x t)


end BUFM.PoleProof.Branch
end

#print axioms BUFM.PoleProof.Branch.exists_route
#print axioms BUFM.PoleProof.Branch.route_nat
