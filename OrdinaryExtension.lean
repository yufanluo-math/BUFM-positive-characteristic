import TriangularCocycles

/-! # Constructing crystalline periods from finite cohomology estimates -/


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

theorem select_period (hsc : ∀ a, σ (algebraMap ℚ_[p] R a) ∈ O)
    (hφ : ∀ a, ∃ b, σ b ∈ O ∧ φ b - b = a)
    (hd : ∀ d, ∃ b, σ b - d ∈ O) :
    ∃ l : D →ₗ[ℚ_[p]] R, ∀ d, φ (l d) = l d ∧ σ (l d) - d ∈ O := by
  let E := LinearMap.ker (φ.toLinearMap - LinearMap.id)
  let U : Submodule ℚ_[p] D := {
    O.toAddSubgroup with
    smul_mem' := by
      intro a x hx
      rw [Algebra.smul_def,← σ.commutes a]
      exact O.mul_mem (hsc a) hx }
  let q := U.mkQ.comp (σ.toLinearMap.comp E.subtype)
  have hq : Function.Surjective q := by
    intro v
    obtain ⟨d,rfl⟩ := U.mkQ_surjective v
    obtain ⟨a,ha⟩ := hd d
    obtain ⟨b,hb,h⟩ := hφ (a - φ a)
    have hE : a + b ∈ E := by
      change φ (a+b) - (a+b) = 0
      rw [map_add,add_sub_add_comm,h]
      abel
    refine ⟨⟨a+b,hE⟩,(Submodule.Quotient.eq U).mpr ?_⟩
    change σ (a+b) - d ∈ O
    rw [map_add,add_sub_right_comm]
    exact O.add_mem ha hb
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hq)
  refine ⟨E.subtype.comp (s.comp U.mkQ),fun d ↦ ⟨?_,?_⟩⟩
  · exact sub_eq_zero.mp (s (U.mkQ d)).property
  · exact (Submodule.Quotient.eq U).mp (LinearMap.congr_fun hs (U.mkQ d))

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

def move (ρ : G → Matrix ι ι ℚ_[p]) (α : G → R →ₐ[ℚ_[p]] R) (g : G) :
    (ι → R) →ₗ[ℚ_[p]] ι → R where
  toFun x := ((ρ g).map (algebraMap ℚ_[p] R)) *ᵥ (fun j ↦ α g (x j))
  map_add' x y := by
    change _ *ᵥ (fun j ↦ α g (x j + y j)) = _
    simp only [map_add]
    exact mulVec_add _ (fun j ↦ α g (x j)) (fun j ↦ α g (y j))
  map_smul' a x := by
    change _ *ᵥ (fun j ↦ α g (a • x j)) = _
    simp only [map_smul]
    exact mulVec_smul _ a (fun j ↦ α g (x j))

theorem movement (g : G) (x : ι → R) (j : ι) :
    move ρ α g x j = ∑ k, algebraMap ℚ_[p] R (ρ g j k) * α g (x k) := rfl

theorem move_scalar (g : G) (x : ι → ℚ_[p]) (j : ι) :
    move ρ α g (fun k ↦ algebraMap ℚ_[p] R (x k)) j =
      algebraMap ℚ_[p] R ((ρ g *ᵥ x) j) := by
  simp only [movement,AlgHom.commutes,Matrix.mulVec,dotProduct,map_sum,map_mul]

theorem move_mul (hr : ∀ g h, ρ (g*h) = ρ g * ρ h)
    (ha : ∀ g h x, α (g*h) x = α g (α h x)) (g h : G) (x : ι → R) :
    move ρ α (g*h) x = move ρ α g (move ρ α h x) := by
  let v := fun j ↦ α (g*h) (x j)
  have hv : (fun j ↦ α g (move ρ α h x j)) =
      ((ρ h).map (algebraMap ℚ_[p] R)) *ᵥ v := by
    ext1 j
    simp only [movement,map_sum,map_mul,AlgHom.commutes,mulVec,dotProduct,v,ha,map_apply]
  change (ρ (g*h)).map _ *ᵥ v = (ρ g).map _ *ᵥ (fun j ↦ α g (move ρ α h x j))
  rw [hr,Matrix.map_mul,hv,mulVec_mulVec]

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

theorem move_integral (hsc : ∀ a, σ (algebraMap ℚ_[p] R a) ∈ O)
    (hβ : ∀ g x, x ∈ O → β g x ∈ O)
    (g : G) (x : ι → D) (hx : ∀ j, x j ∈ O) (j : ι) : move ρ β g x j ∈ O := by
  rw [movement]
  refine O.sum_mem (fun k _ ↦ O.mul_mem ?_ (hβ g _ (hx k)))
  rw [← σ.commutes]
  exact hsc _

theorem move_constant
    (hsc : ∀ a, σ (algebraMap ℚ_[p] R a) ∈ O)
    (hc : ∀ a, φ a = a → σ a ∈ O → ∃ c, algebraMap ℚ_[p] R c = a)
    (hα : ∀ g x, φ (α g x) = α g (φ x))
    (hs : ∀ g x, σ (α g x) = β g (σ x))
    (hβ : ∀ g x, x ∈ O → β g x ∈ O)
    (x : ι → R) (y : ι → D)
    (hx : ∀ j, φ (x j) = x j) (hy : ∀ g, move ρ β g y = y)
    (hxy : ∀ j, σ (x j) - y j ∈ O) (g : G) (j : ι) :
    ∃ c, algebraMap ℚ_[p] R c = (move ρ α g x - x) j := by
  apply hc
  · simp only [Pi.sub_apply,movement,map_sub,map_sum,map_mul,AlgHom.commutes,hα,hx]
  · have h := move_integral (ρ:=ρ) hsc hβ g ((σ ∘ x)-y) hxy j
    rw [map_sub,hy] at h
    have hk : σ (move ρ α g x j) = move ρ β g (σ ∘ x) j := by
      simp only [movement,map_sum,map_mul,AlgHom.commutes,hs,Function.comp_apply]
    rw [Pi.sub_apply,map_sub,hk,← sub_sub_sub_cancel_right _ _ (y j)]
    exact O.sub_mem h (hxy j)

def represents (ρ : G → Matrix ι ι ℚ_[p]) (α : G → R →ₐ[ℚ_[p]] R)
    (x : ι → R) (f : G → ι → ℚ_[p]) : Prop :=
  ∀ g j, algebraMap ℚ_[p] R (f g j) = (move ρ α g x - x) j

theorem represents.law_of (hr : ∀ g h, ρ (g*h) = ρ g * ρ h)
    (ha : ∀ g h x, α (g*h) x = α g (α h x))
    {x : ι → R} {f : G → ι → ℚ_[p]} (hf : represents ρ α x f)
    (hcont : ∀ j, Continuous (fun g ↦ f g j)) : law ρ f := by
  refine ⟨hcont,fun g h ↦ ?_⟩
  ext1 j
  apply (algebraMap ℚ_[p] R).injective
  rw [hf, Pi.add_apply,map_add,hf,← move_scalar (α:=α)]
  have hfun : (fun k ↦ algebraMap ℚ_[p] R (f h k)) = move ρ α h x - x := funext (hf h)
  rw [hfun,map_sub,move_mul hr ha]
  simp only [Pi.sub_apply]
  abel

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

variable {V : Type z} [AddCommGroup V] [Module ℚ_[p] V]
    {X : V →ₗ[ℚ_[p]] ι → R} {Y : V →ₗ[ℚ_[p]] ι → D}

theorem realize_family (hX : ∀ a g j, ∃ c, algebraMap ℚ_[p] R c =
    (move ρ α g (X a) - X a) j) :
    ∃ F : V →ₗ[ℚ_[p]] G → ι → ℚ_[p], ∀ a, represents ρ α (X a) (F a) := by
  obtain ⟨L,hL⟩ := (Algebra.linearMap ℚ_[p] R).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ_[p] R).injective)
  let F : V →ₗ[ℚ_[p]] G → ι → ℚ_[p] := LinearMap.pi (fun g ↦
    LinearMap.pi fun j ↦ L.comp ((LinearMap.proj j).comp ((move ρ α g).comp X - X)))
  refine ⟨F,fun a g j ↦ ?_⟩
  change algebraMap ℚ_[p] R (L ((move ρ α g (X a) - X a) j)) = _
  obtain ⟨c,hc⟩ := hX a g j
  rw [← hc,show L (algebraMap ℚ_[p] R c) = c from LinearMap.congr_fun hL c]

theorem faithful_family
    (hr : ∀ g h, ρ (g*h) = ρ g * ρ h)
    (ha : ∀ g h x, α (g*h) x = α g (α h x))
    (hα : ∀ g x, φ (α g x) = α g (φ x))
    (hs : ∀ g x, σ (α g x) = β g (σ x))
    (hβ : ∀ g x, x ∈ O → β g x ∈ O)
    (hsc : ∀ a, σ (algebraMap ℚ_[p] R a) ∈ O)
    (hc : ∀ a, φ a = a → σ a ∈ O → ∃ c, algebraMap ℚ_[p] R c = a)
    (hn : ∀ x : ι → R, (∀ j, φ (x j) = x j) → (∀ g, move ρ α g x = x) → x = 0)
    (ht : ∀ x f, represents ρ α x f → ∀ j, Continuous (fun g ↦ f g j))
    (hX : ∀ a j, φ (X a j) = X a j) (hY : ∀ a g, move ρ β g (Y a) = Y a)
    (ho : ∀ a j, σ (X a j) - Y a j ∈ O) (hi : Function.Injective X) :
    ∃ F : V →ₗ[ℚ_[p]] G → ι → ℚ_[p], Function.Injective F ∧
       (∀ a, law ρ (F a)) ∧ ∀ a, represents ρ α (X a) (F a) := by
  obtain ⟨F,hF⟩ := realize_family (fun a ↦
    move_constant hsc hc hα hs hβ (X a) (Y a) (hX a) (hY a) (ho a))
  refine ⟨F,?_,fun a ↦ (hF a).law_of hr ha (ht _ _ (hF a)),hF⟩
  rw [injective_iff_map_eq_zero]
  intro a h
  apply hi
  rw [map_zero]
  refine hn _ (hX a) (fun g ↦ sub_eq_zero.mp ?_)
  ext1 j
  rw [← hF a g j,h,Pi.zero_apply,Pi.zero_apply,map_zero,Pi.zero_apply]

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

variable {V : Type z} [AddCommGroup V] [Module ℚ_[p] V]
    {X : V →ₗ[ℚ_[p]] ι → R} {Y : V →ₗ[ℚ_[p]] ι → D}

theorem period_family
    (hsc : ∀ a, σ (algebraMap ℚ_[p] R a) ∈ O)
    (hφ : ∀ a, ∃ b, σ b ∈ O ∧ φ b - b = a)
    (hd : ∀ d, ∃ b, σ b - d ∈ O)
    (hi : ∀ a, (∀ j, Y a j ∈ O) → a = 0) :
    ∃ X : (V × (ι → ℚ_[p])) →ₗ[ℚ_[p]] ι → R, Function.Injective X ∧
      (∀ a j, φ (X a j) = X a j) ∧ ∀ a j, σ (X a j) - Y a.1 j ∈ O := by
  obtain ⟨l,hl⟩ := select_period hsc hφ hd
  let X : (V × (ι → ℚ_[p])) →ₗ[ℚ_[p]] ι → R :=
    (LinearMap.pi fun j ↦ l.comp ((LinearMap.proj j).comp Y)).coprod
    (LinearMap.pi fun j ↦ (Algebra.linearMap ℚ_[p] R).comp (LinearMap.proj j))
  have hX (a : V × (ι → ℚ_[p])) (j : ι) :
      X a j = l (Y a.1 j) + algebraMap ℚ_[p] R (a.2 j) := rfl
  have ho (a : V × (ι → ℚ_[p])) (j : ι) : σ (X a j) - Y a.1 j ∈ O := by
    rw [hX,map_add,add_sub_right_comm]
    exact O.add_mem (hl _).2 (hsc _)
  refine ⟨X,?_,fun a j ↦ ?_,ho⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    have ha₀ := hi a.1 fun j ↦ by
      have h := ho a j
      rw [ha,Pi.zero_apply,map_zero,zero_sub] at h
      exact O.neg_mem_iff.mp h
    refine Prod.ext ha₀ (funext fun j ↦ (algebraMap ℚ_[p] R).injective ?_)
    have h := congrFun ha j
    rw [hX,ha₀,map_zero,Pi.zero_apply,map_zero,zero_add,Pi.zero_apply] at h
    exact h.trans (map_zero _).symm
  · rw [hX,map_add,(hl _).1,AlgHom.commutes]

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

variable {V : Type z} [AddCommGroup V] [Module ℚ_[p] V]
    {X : V →ₗ[ℚ_[p]] ι → R} {Y : V →ₗ[ℚ_[p]] ι → D}

variable [CompactSpace G] {K : Type u} [Field K] [NumberField K]
    [LinearOrder ι] [FiniteDimensional ℚ_[p] V]
    {d : ℕ} {χ : ι → G →* ℤ_[p]}

/-- The finite upper bound and the fundamental exact sequence force every
continuous extension class to have a crystalline period. -/
theorem realize_extension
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
    ∃ x : ι → R, (∀ j, φ (x j) = x j) ∧ represents ρ α x f := by
  obtain ⟨X,hX,hfix,ho⟩ := period_family hsc hφ hd hi
  obtain ⟨F,hF,hc₁,hc₂⟩ := faithful_family (Y:=Y.comp (LinearMap.fst ℚ_[p] V (ι → ℚ_[p])))
    hr ha hα hs hβ hsc hc hn ht hfix (fun a ↦ hY a.1) ho hX
  have hp : finrank ℚ_[p] (V × (ι → ℚ_[p])) = Fintype.card ι * (d+1) := by
    rw [finrank_prod,hsize,finrank_pi,mul_add,mul_one]
  obtain ⟨a,rfl⟩ := saturate hup hdiag he F hF hc₁ hp hf
  exact ⟨X a,hfix a,hc₂ a⟩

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

variable [LinearOrder ι]

theorem exists_last {X : Type z} [Zero X] {x : ι → X} (h : x ≠ 0) :
    ∃ j, x j ≠ 0 ∧ ∀ k, j < k → x k = 0 := by
  let s := Finset.univ.filter fun j ↦ x j ≠ 0
  have hn : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  refine ⟨s.max' hn,(Finset.mem_filter.mp (s.max'_mem hn)).2,fun k hk ↦ ?_⟩
  by_contra hk₁
  exact not_le_of_gt hk (s.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk₁⟩))

theorem fixed_last
    (hup : ∀ g i j, j < i → ρ g i j = 0)
    (hl : ∀ i (x : R), φ x = x →
      (∀ g, algebraMap ℚ_[p] R (ρ g i i) * α g x = x) → x = 0)
    (x : ι → R) (hx : ∀ j, φ (x j) = x j) (hinv : ∀ g, move ρ α g x = x) :
    x = 0 := by
  by_contra hn
  obtain ⟨i,hi,h⟩ := exists_last hn
  refine hi (hl i _ (hx i) (fun g ↦ ?_))
  have hg := congrFun (hinv g) i
  rw [movement,Finset.sum_eq_single i] at hg
  · exact hg
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [hup g i j hj,map_zero,zero_mul]
    · rw [h j hj,map_zero,mul_zero]
  · simp

theorem fixed_line (χ : G → ℚ_[p]) (t : Rˣ)
    (he : ∀ g, algebraMap ℚ_[p] R (χ g) * α g t.val = t.val)
    (ψ : R →ₐ[ℚ_[p]] R) (hψ : ∀ x, φ x = x → ψ x = x)
    (hG : ∀ x, (∀ g, α g x = x) → ψ x = x)
    (a : ℚ_[p]) (ha : a ≠ 1)
    (ht : ψ t.val = algebraMap ℚ_[p] R a * t.val)
    (x : R) (hx : φ x = x) (hy : ∀ g, algebraMap ℚ_[p] R (χ g) * α g x = x) :
    x = 0 := by
  let y := (↑(t⁻¹) : R) * x
  have hty : t.val * y = x := by simp [y,← mul_assoc]
  have hfy : ψ y = y := by
    refine hG _ (fun g ↦ t.isUnit.mul_right_inj.mp ?_)
    rw [hty,← he g, mul_assoc,← map_mul,hty,hy]
  have hax : algebraMap ℚ_[p] R a * x = x := by
    have h := congrArg ψ hty
    rw [map_mul,ht,hfy,mul_assoc,hty,hψ x hx] at h
    exact h
  have ha' : IsUnit (algebraMap ℚ_[p] R (a-1)) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ha)).map _
  apply ha'.mul_right_inj.mp
  rw [map_sub,map_one,sub_mul,hax,one_mul,sub_self,mul_zero]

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

def combine (σ : R →ₐ[ℚ_[p]] D) (κ : F →ₐ[ℚ_[p]] D)
    (T : Matrix ι ι R) : (ι → F) →ₗ[ℚ_[p]] ι → D where
  toFun a := T.map σ *ᵥ (κ ∘ a)
  map_add' a b := by
    have h : (κ ∘ (a+b)) = κ ∘ a + κ ∘ b := funext fun i ↦ map_add κ (a i) (b i)
    rw [h,mulVec_add]
  map_smul' c a := by
    have h : (κ ∘ (c • a)) = c • (κ ∘ a) := funext fun i ↦ map_smul κ c (a i)
    rw [h,mulVec_smul];rfl

theorem combine_apply (a : ι → F) (i : ι) :
    combine σ κ T a i = ∑ j, σ (T i j) * κ (a j) := rfl

theorem combine_invariant
    (hs : ∀ g x, σ (α g x) = β g (σ x))
    (hk : ∀ g a, β g (κ a) = κ a)
    (hT : ∀ j g, move ρ α g (fun i ↦ T i j) = fun i ↦ T i j)
    (a : ι → F) (g : G) : move ρ β g (combine σ κ T a) = combine σ κ T a := by
  ext1 i
  rw [movement,combine_apply]
  simp only [combine_apply,map_sum,map_mul,hk,← hs,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  have h := congrFun (hT j g) i
  rw [movement] at h
  calc
    _ = σ (∑ k, algebraMap ℚ_[p] R (ρ g i k) * α g (T k j)) * κ (a j) := by
      simp only [map_sum,map_mul,AlgHom.commutes,Finset.sum_mul,mul_assoc]
    _ = _ := by rw [h]

theorem combine_negative [LinearOrder ι]
    (hk : ∀ a, κ a ∈ O)
    (hup : ∀ i j, j < i → T i j = 0)
    (hneg : ∀ i, σ (T i i) ∉ O)
    (a : ι → F) (ha : ∀ i, combine σ κ T a i ∈ O) :
    a = 0 := by
  by_contra h
  obtain ⟨i,hi,h⟩ := exists_last h
  have hi' := ha i
  rw [combine_apply,Finset.sum_eq_single i] at hi'
  · have h' := O.mul_mem hi' (hk (a i)⁻¹)
    rw [mul_assoc,← map_mul,mul_inv_cancel₀ hi,map_one,mul_one] at h'
    exact hneg i h'
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [hup i j hj,map_zero,zero_mul]
    · rw [h j hj,map_zero,mul_zero]
  · simp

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
theorem ordinary_extension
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
    ∃ x : ι → R, (∀ j, φ (x j) = x j) ∧ represents ρ α x f := by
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
  exact realize_extension (Y:=combine σ κ T) (V:=ι → F) (d:=finrank ℚ_[p] F) (χ:=χ) (K:=K)
    hr ha hα hs hβ hsc hc (fixed_last hup hl) ht hφ hd
    (combine_invariant (T:=T) (ρ:=ρ) (σ:=σ) (κ:=κ) hs hκ hT) (combine_negative (T:=T) (O:=O) (σ:=σ) hk htri hneg) hup hdiag he
    (by rw [finrank_pi_fintype]; simp) hf

end BUFM.PositiveBG.Signed.LocalBound
end




#print axioms BUFM.PositiveBG.Signed.LocalBound.realize_extension

#print axioms BUFM.PositiveBG.Signed.LocalBound.ordinary_extension

