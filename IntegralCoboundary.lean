import OddSpecialization

/-! # Integral de Rham solutions of the extension problem -/

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

open Matrix Module
universe w z
variable {R : Type v} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {D : Type w} [Field D] [Algebra ℚ_[p] D]
    {σ : R →ₐ[ℚ_[p]] D} {O : Subring D} {φ : R →ₐ[ℚ_[p]] R}

variable {ι : Type u} [Fintype ι] {ρ : G → Matrix ι ι ℚ_[p]}
    {α : G → R →ₐ[ℚ_[p]] R} {β : G → D →ₐ[ℚ_[p]] D}

variable {V : Type z} [AddCommGroup V] [Module ℚ_[p] V]
    {X : V →ₗ[ℚ_[p]] ι → R} {Y : V →ₗ[ℚ_[p]] ι → D}

variable [CompactSpace G] {K : Type u} [Field K] [NumberField K]
    [LinearOrder ι] [FiniteDimensional ℚ_[p] V]
    {d : ℕ} {χ : ι → G →* ℤ_[p]}

/-- The finite upper bound and the fundamental exact sequence force every
continuous extension class to have a crystalline period. -/
theorem realize_integral
    (hr : ∀ g h, ρ (g*h) = ρ g * ρ h)
    (ha : ∀ g h x, α (g*h) x = α g (α h x))
    (hα : ∀ g x, φ (α g x) = α g (φ x))
    (hs : ∀ g x, σ (α g x) = β g (σ x))
    (hβ : ∀ g x, x ∈ O → β g x ∈ O)
    (hsc : ∀ a, σ (algebraMap ℚ_[p] R a) ∈ O)
    (hc : ∀ a, φ a = a → σ a ∈ O → ∃ c, algebraMap ℚ_[p] R c = a)
    (hn : ∀ x : ι → R, (∀ j, φ (x j) = x j) → (∀ g, move ρ α g x = x) → x = 0)
    (ht : ∀ x f, represents ρ α x f → ∀ j, Continuous (fun g ↦ f g j))
    (hφ : ∀ a, ∃ b, σ b ∈ O ∧ φ b - b = a)
    (hd : ∀ d, ∃ b, σ b - d ∈ O)
    (hY : ∀ a g, move ρ β g (Y a) = Y a)
    (hi : ∀ a, (∀ j, Y a j ∈ O) → a = 0)
    (hup : ∀ g i j, j < i → ρ g i j = 0)
    (hdiag : ∀ g i, ρ g i i = ((χ i g : ℤ_[p]) : ℚ_[p]))
    (he : ∀ i, estimate K (χ i) (d+1))
    (hsize : finrank ℚ_[p] V = Fintype.card ι * d)
    {f : G → ι → ℚ_[p]} (hf : law ρ f) :
    ∃ x : ι → D, (∀ j, x j ∈ O) ∧ represents ρ β x f := by
  obtain ⟨X,hX,hfix,ho⟩ := period_family hsc hφ hd hi
  obtain ⟨F,hF,hc₁,hc₂⟩ := faithful_family (Y:=Y.comp (LinearMap.fst ℚ_[p] V (ι → ℚ_[p])))
    hr ha hα hs hβ hsc hc hn ht hfix (fun a ↦ hY a.1) ho hX
  have hp : finrank ℚ_[p] (V × (ι → ℚ_[p])) = Fintype.card ι * (d+1) := by
    rw [finrank_prod,hsize,finrank_pi,mul_add,mul_one]
  obtain ⟨a,rfl⟩ := saturate hup hdiag he F hF hc₁ hp hf
  refine ⟨(σ ∘ X a) - Y a.1,ho a,?_⟩
  intro g j
  have h := congrArg σ (hc₂ a g j)
  rw [map_sub,hY,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_right]
  simpa only [Pi.sub_apply,movement,map_sub,map_sum,map_mul,AlgHom.commutes,hs,Function.comp_apply] using h

end BUFM.PositiveBG.Signed.LocalBound
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

open Matrix Module
universe w z
variable {R : Type v} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {D : Type w} [Field D] [Algebra ℚ_[p] D]
    {σ : R →ₐ[ℚ_[p]] D} {O : Subring D} {φ : R →ₐ[ℚ_[p]] R}

variable {ι : Type u} [Fintype ι] {ρ : G → Matrix ι ι ℚ_[p]}
    {α : G → R →ₐ[ℚ_[p]] R} {β : G → D →ₐ[ℚ_[p]] D}

variable {F : Type z} [Field F] [Algebra ℚ_[p] F] {κ : F →ₐ[ℚ_[p]] D}
    {T : Matrix ι ι R}

variable [CompactSpace G] {K : Type u} [Field K] [NumberField K]
    [LinearOrder ι] [FiniteDimensional ℚ_[p] F]
    {χ : ι → G →* ℤ_[p]}

/-- One ordinary column. Only the diagonal Frobenius tests are needed. -/
theorem ordinary_integral
    (hr : ∀ g h, ρ (g*h) = ρ g * ρ h)
    (ha : ∀ g h x, α (g*h) x = α g (α h x))
    (hα : ∀ g x, φ (α g x) = α g (φ x))
    (hs : ∀ g x, σ (α g x) = β g (σ x))
    (hβ : ∀ g x, x ∈ O → β g x ∈ O)
    (hsc : ∀ a, σ (algebraMap ℚ_[p] R a) ∈ O)
    (hc : ∀ a, φ a = a → σ a ∈ O → ∃ c, algebraMap ℚ_[p] R c = a)
    (ht : ∀ x f, represents ρ α x f → ∀ j, Continuous (fun g ↦ f g j))
    (hφ : ∀ a, ∃ b, σ b ∈ O ∧ φ b - b = a)
    (hd : ∀ d, ∃ b, σ b - d ∈ O)
    (hk : ∀ a, κ a ∈ O) (hκ : ∀ g a, β g (κ a) = κ a)
    (hup : ∀ g i j, j < i → ρ g i j = 0)
    (hdiag : ∀ g i, ρ g i i = ((χ i g : ℤ_[p]) : ℚ_[p]))
    (he : ∀ i, estimate K (χ i) (finrank ℚ_[p] F+1))
    (hT : ∀ j g, move ρ α g (fun i ↦ T i j) = fun i ↦ T i j)
    (htri : ∀ i j, j < i → T i j = 0)
    (hneg : ∀ i, σ (T i i) ∉ O)
    (hunit : ∀ i, IsUnit (T i i))
    (ψ : R →ₐ[ℚ_[p]] R) (hψ : ∀ x, φ x = x → ψ x = x)
    (hG : ∀ x, (∀ g, α g x = x) → ψ x = x)
    (heig : ∀ i, ∃ a : ℚ_[p], a ≠ 1 ∧ ψ (T i i) = algebraMap ℚ_[p] R a * T i i)
    {f : G → ι → ℚ_[p]} (hf : law ρ f) :
    ∃ x : ι → D, (∀ j, x j ∈ O) ∧ represents ρ β x f := by
  have hdi (i : ι) (g : G) :
      algebraMap ℚ_[p] R (ρ g i i) * α g (T i i) = T i i := by
    have h := congrFun (hT i g) i
    rw [movement,Finset.sum_eq_single i] at h
    · exact h
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hj | hj
      · rw [hup g i j hj,map_zero,zero_mul]
      · rw [htri j i hj,map_zero,mul_zero]
    · simp
  have hl (i : ι) (x : R) (hx : φ x = x)
      (hy : ∀ g, algebraMap ℚ_[p] R (ρ g i i) * α g x = x) : x = 0 := by
    obtain ⟨a,ha,ha'⟩ := heig i
    exact fixed_line (fun g ↦ ρ g i i) (hunit i).unit (hdi i) ψ hψ hG a ha ha' x hx hy
  exact realize_integral (Y:=combine σ κ T) (V:=ι → F) (d:=finrank ℚ_[p] F) (χ:=χ) (K:=K)
    hr ha hα hs hβ hsc hc (fixed_last hup hl) ht hφ hd
    (combine_invariant (T:=T) (ρ:=ρ) (σ:=σ) (κ:=κ) hs hκ hT) (combine_negative (T:=T) (O:=O) (σ:=σ) hk htri hneg) hup hdiag he
    (by rw [finrank_pi_fintype]; simp) hf

end BUFM.PositiveBG.Signed.LocalBound
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]

open Matrix Module
universe w z
variable {R : Type v} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {D : Type w} [Field D] [Algebra ℚ_[p] D]
    {σ : R →ₐ[ℚ_[p]] D} {O : Subring D} {φ : R →ₐ[ℚ_[p]] R}

variable {ι : Type u} [Fintype ι] {ρ : G → Matrix ι ι ℚ_[p]}
    {α : G → R →ₐ[ℚ_[p]] R} {β : G → D →ₐ[ℚ_[p]] D}

variable {n : ι → ℕ} {i : ι}


variable {F : Type z} [Field F] [Algebra ℚ_[p] F] {κ : F →ₐ[ℚ_[p]] D}
    {K : Type u} [Field K] [NumberField K]
    {ψ : R →ₐ[ℚ_[p]] R} {t : ι → Rˣ} {d : ι → G →* ℚ_[p]}


variable [CompactSpace G] [FiniteDimensional ℚ_[p] F]
    (P : PeriodFacts σ O φ ψ α β κ)
    (H : DiagonalFacts K (finrank ℚ_[p] F) σ O ψ α ρ n t d)


def upper_solution (ρ : G → Matrix ι ι ℚ_[p]) (n : ι → ℕ)
    (β : G → D →ₐ[ℚ_[p]] D) (O : Subring D) (i : ι) (x : ι → D) : Prop :=
  (∀ j, x j ∈ O) ∧ x i = 1 ∧ (∀ j, j ≠ i → n i ≤ n j → x j = 0) ∧
    ∀ g j, move ρ β g x j = x j * algebraMap ℚ_[p] D (ρ g i i)

include P H

theorem integral_step (i : ι) (c : Earlier n i → ι → R)
    (hc : ∀ j, good_column ρ n α t j.val (c j)) :
    ∃ x, upper_solution ρ n β O i x := by
  let r := rotated ρ (d i)
  let A := block r n i
  let T := normalized n i t c
  have hr := rotated_mul H.mul (d i)
  have hu := rotated_weight H.wt (d i)
  have ht := rotated_cont H.ct (H.char i)
  have hd : ∀ g, r g i i = 1 := H.diag i
  have hv (j : Earlier n i) :
      T j j = (↑((t i)⁻¹) : R) * (t j.val).val := by
    change (↑((t i)⁻¹) : R) * c j j.val = _
    rw [(hc j).1]
  have hσ (j : Earlier n i) : σ (T j j) ∉ O := by
    rw [hv]
    exact (H.ht i j.val j.property).1
  have hψ (j : Earlier n i) :
      ∃ a : ℚ_[p], a ≠ 1 ∧ ψ (T j j) = algebraMap ℚ_[p] R a * T j j := by
    rw [hv]
    exact (H.ht i j.val j.property).2
  have hunit (j : Earlier n i) : IsUnit (T j j) := by
    rw [hv]
    exact ((t i)⁻¹).isUnit.mul (t j.val).isUnit
  obtain ⟨ord,hm⟩ := can_order (fun j : Earlier n i ↦ n j.val)
  letI : LinearOrder (Earlier n i) := ord
  have hup (g : G) (j k : Earlier n i) (h : k < j) : A g j k = 0 :=
    hu g j.val k.val (fun e ↦ h.ne' (Subtype.ext e)) (hm h.le)
  have htri (j k : Earlier n i) (h : k < j) : T j k = 0 := by
    change (↑((t i)⁻¹) : R) * c k j.val = 0
    rw [(hc k).2.1 j.val (fun e ↦ h.ne' (Subtype.ext e)) (hm h.le),mul_zero]
  choose χ hχ he using fun j : Earlier n i ↦ H.bound i j.val j.property
  have hdiag (g : G) (j : Earlier n i) : A g j j = (χ j g : ℚ_[p]) := hχ j g
  have hct (j k : Earlier n i) : Continuous (fun g ↦ A g j k) := ht j.val k.val
  obtain ⟨x,hO,hx⟩ := ordinary_integral (ρ:=A) (T:=T) (χ:=χ) (K:=K) (κ:=κ)
    (block_mul hr hu i) P.act P.commute P.compare P.stable P.scalar P.constants
    (P.continuous hct) P.onto P.dense P.field P.fixed hup hdiag he
    (normalized_fixed H.wt (H.eigen i) c hc) htri hσ hunit ψ P.power P.periodic hψ
    (block_cocycle hr hu ht hd)
  refine ⟨prolong n i x,?_,prolong_self _,fun j hj hn => prolong_late x hj hn,?_⟩
  · intro j
    unfold prolong
    split
    · exact hO _
    split
    · exact O.one_mem
    exact O.zero_mem
  intro g j
  have hh := congrFun (prolong_fixed hu hd x hx g) j
  rw [← hh,movement,movement,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = algebraMap ℚ_[p] D (d i g * ρ g j k) * _ * _
  rw [mul_right_comm,← map_mul,mul_right_comm (d i g),H.diag i,one_mul]

end BUFM.PositiveBG.Signed.LocalBound
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Signed.LocalBound
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
    {p b : ℕ} [Fact p.Prime]
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue

open scoped NumberField
open GlobalBrauer GlobalBrauer.Fibre Completions Primes.Catalogue Primes.Catalogue.FinalArrow
open CompactSecond.Infinite AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {A₀ : CompactSupport.Action (decomp w) M}
    {D : CompactSupport.Action (decomp w) (Mu K p b)}

open SinglePlace.Induction SinglePlace.OrdinaryGrading Matrix Module
universe w'
attribute [local instance] structureMap
variable {R : Type v} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {E : Type w'} [Field E] [Algebra ℚ_[p] E]
    {σ : R →ₐ[ℚ_[p]] E} {O : Subring E} {φ ψ : R →ₐ[ℚ_[p]] R}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem solved_local (v : PointAt K p)
    {ρ : decomp v.w → Matrix ι ι ℚ_[p]}
    {α : decomp v.w → R →ₐ[ℚ_[p]] R} {β : decomp v.w → E →ₐ[ℚ_[p]] E}
    {κ : localField v →ₐ[ℚ_[p]] E} {n : ι → ℕ} {t : ι → Rˣ}
    {d : ι → decomp v.w →* ℚ_[p]}
    (P : PeriodFacts σ O φ ψ α β κ)
    (hr : ∀ g h, ρ (g*h) = ρ g * ρ h)
    (hc : ∀ j k, Continuous (fun g ↦ ρ g j k))
    (hu : weight_condition ρ n)
    (hd : ∀ i g, d i g * ρ g i i = 1) (hct : ∀ i, Continuous (d i))
    (he : ∀ i g, α g (t i).val = algebraMap ℚ_[p] R (d i g) * (t i).val)
    (ht : ∀ i j, n j < n i →
      let x := (↑((t i)⁻¹) : R) * (t j).val
      σ x ∉ O ∧ ∃ a : ℚ_[p], a ≠ 1 ∧ ψ x = algebraMap ℚ_[p] R a * x)
    (hn : ∀ i j, n j < n i → ∃ g, d i g * ρ g j j ≠ (canonical v.w p g : ℚ_[p])) :
    ∀ j, ∃ x, upper_solution ρ n β O j x := by
  haveI := compact_decomp v.w
  haveI := SinglePlace.OrdinaryGrading.finite v
  have H : DiagonalFacts K (Module.finrank ℚ_[p] (localField v)) σ O ψ α ρ n t d :=
    ⟨hr,hc,hu,hd,hct,he,ht,fun i j h ↦
      ratio_lift v (hct i) (hct j) (fun g ↦ ρ g j j) (hd j) (hn i j h)⟩
  intro i
  choose c hx using all_columns P H
  exact integral_step P H i (fun j => c j.val) (fun j => hx j.val)

end BUFM.PositiveBG.Signed.LocalBound
end




