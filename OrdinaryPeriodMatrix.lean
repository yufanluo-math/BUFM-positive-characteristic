import OrdinaryExtension

/-! # Invariant period matrices for ordinary representations, with repeated weights -/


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


abbrev Earlier (n : ι → ℕ) (i : ι) := {j // n j < n i}

def block (ρ : G → Matrix ι ι ℚ_[p]) (n : ι → ℕ) (i : ι) (g : G) :
    Matrix (Earlier n i) (Earlier n i) ℚ_[p] :=
  (ρ g).submatrix Subtype.val Subtype.val

def differenceColumn (ρ : G → Matrix ι ι ℚ_[p]) (n : ι → ℕ) (i : ι) (g : G) :
    Earlier n i → ℚ_[p] := fun j ↦ -ρ g j.val i

def weight_condition (ρ : G → Matrix ι ι ℚ_[p]) (n : ι → ℕ) : Prop :=
  ∀ g j k, j ≠ k → n k ≤ n j → ρ g j k = 0

lemma sum_earlier {X : Type z} [AddCommMonoid X] (f : ι → X)
    (h : ∀ j, n i ≤ n j → f j = 0) :
    (∑ j, f j) = ∑ j : Earlier n i, f j.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j ↦ n j < n i) f]
  exact (congrArg ((∑ j : Earlier n i, f j.val) + ·)
    (Finset.sum_eq_zero (fun j _ ↦ h j.val (le_of_not_gt j.property)))).trans (add_zero _)

lemma sum_earlier_self {X : Type z} [AddCommMonoid X] (f : ι → X)
    (h : ∀ j, j ≠ i → n i ≤ n j → f j = 0) :
    (∑ j, f j) = (∑ j : Earlier n i, f j.val) + f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j ↦ n j < n i) f]
  congr 1
  let a : {j // ¬ n j < n i} := ⟨i,lt_irrefl _⟩
  exact Finset.sum_eq_single a
    (fun j _ hj ↦ h j.val (fun e ↦ hj (Subtype.ext e)) (le_of_not_gt j.property))
    (fun hn ↦ (hn (Finset.mem_univ a)).elim)

theorem block_mul (hr : ∀ g h, ρ (g*h) = ρ g * ρ h) (hu : weight_condition ρ n)
    (i : ι) (g h : G) : block ρ n i (g*h) = block ρ n i g * block ρ n i h := by
  ext j k
  change ρ (g*h) j.val k.val = ∑ a : Earlier n i, ρ g j.val a.val * ρ h a.val k.val
  rw [hr,mul_apply]
  refine sum_earlier (n:=n) (i:=i) _ fun a ha ↦ ?_
  have hk := k.property.trans_le ha
  rw [hu h a k.val (ne_of_apply_ne n hk.ne') hk.le,mul_zero]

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


theorem block_cocycle
    (hr : ∀ g h, ρ (g*h) = ρ g * ρ h) (hu : weight_condition ρ n)
    (hc : ∀ j k, Continuous (fun g ↦ ρ g j k)) (hi : ∀ g, ρ g i i = 1) :
    law (block ρ n i) (differenceColumn ρ n i) := by
  refine ⟨fun j ↦ (hc j.val i).neg,fun g h ↦ ?_⟩
  ext1 j
  change -ρ (g*h) j.val i = -ρ g j.val i +
    ∑ k : Earlier n i, ρ g j.val k.val * -ρ h k.val i
  rw [hr,mul_apply,sum_earlier_self (n:=n) (i:=i) _ (fun k hk hnk ↦ by
    rw [hu h k i hk hnk,mul_zero]),hi h,mul_one]
  simp only [mul_neg,Finset.sum_neg_distrib,neg_add_rev]

def prolong (n : ι → ℕ) (i : ι) (x : Earlier n i → R) (j : ι) : R :=
  if h : n j < n i then x ⟨j,h⟩ else if j = i then 1 else 0

lemma prolong_early (x : Earlier n i → R) (j : Earlier n i) :
    prolong n i x j.val = x j := dif_pos j.property

lemma prolong_self (x : Earlier n i → R) : prolong n i x i = 1 := by
  simp [prolong]

lemma prolong_late (x : Earlier n i → R) {j : ι} (h : j ≠ i)
    (hj : n i ≤ n j) : prolong n i x j = 0 := by
  simp [prolong,not_lt_of_ge hj,h]

theorem prolong_fixed
    (hu : weight_condition ρ n) (hi : ∀ g, ρ g i i = 1)
    (x : Earlier n i → R)
    (hx : represents (block ρ n i) α x (differenceColumn ρ n i)) (g : G) :
    move ρ α g (prolong n i x) = prolong n i x := by
  ext1 j
  rw [movement,sum_earlier_self (n:=n) (i:=i) _ (fun k hk hnk ↦ by
    rw [prolong_late x hk hnk,map_zero,mul_zero]),prolong_self,map_one,mul_one]
  simp only [prolong_early]
  by_cases hj : n j < n i
  · let a : Earlier n i := ⟨j,hj⟩
    have h := hx g a
    rw [Pi.sub_apply,movement] at h
    change algebraMap ℚ_[p] R (-ρ g j i) =
      (∑ k : Earlier n i, algebraMap ℚ_[p] R (ρ g j k.val) * α g (x k)) - x a at h
    rw [map_neg] at h
    rw [← neg_neg (algebraMap ℚ_[p] R (ρ g j i))]
    rw [h]
    change _ = prolong n i x a.val
    rw [prolong_early]
    abel
  · have he : (∑ k : Earlier n i,
        algebraMap ℚ_[p] R (ρ g j k.val) * α g (x k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := k.property.trans_le (le_of_not_gt hj)
      rw [hu g j k.val (ne_of_apply_ne n hk.ne') hk.le,map_zero,zero_mul]
    rw [he,zero_add]
    by_cases h : j = i
    · rw [h,hi,map_one,prolong_self]
    · rw [hu g j i h (le_of_not_gt hj),map_zero,prolong_late x h (le_of_not_gt hj)]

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


def rotated (ρ : G → Matrix ι ι ℚ_[p]) (d : G →* ℚ_[p]) (g : G) := d g • ρ g

theorem rotated_mul (hr : ∀ g h, ρ (g*h) = ρ g * ρ h) (d : G →* ℚ_[p]) (g h : G) :
    rotated ρ d (g*h) = rotated ρ d g * rotated ρ d h := by
  rw [rotated,rotated,rotated,hr,map_mul,smul_mul_assoc,mul_smul_comm,MulAction.mul_smul]

theorem rotated_weight (hu : weight_condition ρ n) (d : G →* ℚ_[p]) :
    weight_condition (rotated ρ d) n := by
  intro g j k hj hk
  change d g * ρ g j k = 0
  rw [hu g j k hj hk,mul_zero]

theorem rotated_cont (hc : ∀ j k, Continuous (fun g ↦ ρ g j k))
    {d : G →* ℚ_[p]} (hd : Continuous d) (j k : ι) :
    Continuous (fun g ↦ rotated ρ d g j k) :=
  hd.mul (hc j k)

theorem rotated_action (ρ : G → Matrix ι ι ℚ_[p]) {d : G →* ℚ_[p]}
    {t : Rˣ} (ht : ∀ g, α g t.val = algebraMap ℚ_[p] R (d g) * t.val)
    (g : G) (x : ι → R) :
    move ρ α g (t.val • x) = t.val • move (rotated ρ d) α g x := by
  ext1 j
  rw [movement,Pi.smul_apply,smul_eq_mul,movement,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  change algebraMap ℚ_[p] R (ρ g j k) * α g (t.val * x k) =
    t.val * (algebraMap ℚ_[p] R (d g * ρ g j k) * α g (x k))
  rw [map_mul,ht,map_mul]
  ring

theorem untwist_action {d : G →* ℚ_[p]}
    {t : Rˣ} (ht : ∀ g, α g t.val = algebraMap ℚ_[p] R (d g) * t.val)
    {x : ι → R} (hx : ∀ g, move ρ α g x = x) (g : G) :
    move (rotated ρ d) α g ((↑(t⁻¹) : R) • x) = (↑(t⁻¹) : R) • x := by
  have h := rotated_action ρ ht g ((↑(t⁻¹) : R) • x)
  rw [smul_smul,Units.mul_inv,one_smul,hx] at h
  have k := congrArg (fun v : ι → R ↦ (↑(t⁻¹) : R) • v) h
  dsimp at k
  rw [smul_smul,Units.inv_mul,one_smul] at k
  exact k.symm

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


def good_column (ρ : G → Matrix ι ι ℚ_[p]) (n : ι → ℕ)
    (α : G → R →ₐ[ℚ_[p]] R) (t : ι → Rˣ) (i : ι) (x : ι → R) : Prop :=
  x i = (t i).val ∧ (∀ j, j ≠ i → n i ≤ n j → x j = 0) ∧ ∀ g, move ρ α g x = x

variable {t : ι → Rˣ} {d : ι → G →* ℚ_[p]}

theorem extend_column (hu : weight_condition ρ n)
    (hd : ∀ g, d i g * ρ g i i = 1)
    (ht : ∀ g, α g (t i).val = algebraMap ℚ_[p] R (d i g) * (t i).val)
    (x : Earlier n i → R)
    (hx : represents (block (rotated ρ (d i)) n i) α x
      (differenceColumn (rotated ρ (d i)) n i)) :
    good_column ρ n α t i ((t i).val • prolong n i x) := by
  refine ⟨?_,fun j hj hjn ↦ ?_,fun g ↦ ?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,prolong_self,mul_one]
  · rw [Pi.smul_apply,smul_eq_mul,prolong_late x hj hjn,mul_zero]
  · rw [rotated_action ρ ht,prolong_fixed (rotated_weight hu _) hd x hx]

theorem restrict_column (hu : weight_condition ρ n)
    {x : ι → R} (hx : ∀ k, n i ≤ n k → x k = 0)
    (hf : ∀ g, move ρ α g x = x) (g : G) :
    move (block ρ n i) α g (fun k ↦ x k.val) = fun k ↦ x k.val := by
  ext1 j
  have h := congrFun (hf g) j.val
  rw [movement,sum_earlier (n:=n) (i:=i) _ (fun k hk ↦ by
    rw [hx k hk,map_zero,mul_zero])] at h
  exact h

def normalized (n : ι → ℕ) (i : ι) (t : ι → Rˣ)
    (c : Earlier n i → ι → R) : Matrix (Earlier n i) (Earlier n i) R :=
  Matrix.of fun j k ↦ (↑((t i)⁻¹) : R) * c k j.val

theorem normalized_fixed (hu : weight_condition ρ n)
    (ht : ∀ g, α g (t i).val = algebraMap ℚ_[p] R (d i g) * (t i).val)
    (c : Earlier n i → ι → R)
    (hc : ∀ j, good_column ρ n α t j.val (c j))
    (j : Earlier n i) (g : G) :
    move (block (rotated ρ (d i)) n i) α g (fun k ↦ normalized n i t c k j) =
      fun k ↦ normalized n i t c k j := by
  refine restrict_column (i:=i) (rotated_weight hu (d i)) ?_
    (untwist_action ht (hc j).2.2) g
  intro k hk
  have h := j.property.trans_le hk
  rw [Pi.smul_apply,(hc j).2.1 k (ne_of_apply_ne n h.ne') h.le,smul_zero]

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


structure PeriodFacts (σ : R →ₐ[ℚ_[p]] D) (O : Subring D) (φ ψ : R →ₐ[ℚ_[p]] R)
    (α : G → R →ₐ[ℚ_[p]] R) (β : G → D →ₐ[ℚ_[p]] D) (κ : F →ₐ[ℚ_[p]] D) : Prop where
  act : ∀ g h x, α (g*h) x = α g (α h x)
  commute : ∀ g x, φ (α g x) = α g (φ x)
  compare : ∀ g x, σ (α g x) = β g (σ x)
  stable : ∀ g x, x ∈ O → β g x ∈ O
  scalar : ∀ a, σ (algebraMap ℚ_[p] R a) ∈ O
  constants : ∀ a, φ a = a → σ a ∈ O → ∃ c, algebraMap ℚ_[p] R c = a
  continuous : ∀ {I : Type u} [Fintype I] {r : G → Matrix I I ℚ_[p]},
    (∀ j k, Continuous (fun g ↦ r g j k)) → ∀ x f, represents r α x f →
      ∀ j, Continuous (fun g ↦ f g j)
  onto : ∀ a, ∃ b, σ b ∈ O ∧ φ b - b = a
  dense : ∀ a, ∃ b, σ b - a ∈ O
  field : ∀ a, κ a ∈ O
  fixed : ∀ g a, β g (κ a) = κ a
  power : ∀ x, φ x = x → ψ x = x
  periodic : ∀ x, (∀ g, α g x = x) → ψ x = x

structure DiagonalFacts (K : Type u) [Field K] [NumberField K] (rank : ℕ)
    (σ : R →ₐ[ℚ_[p]] D) (O : Subring D) (ψ : R →ₐ[ℚ_[p]] R)
    (α : G → R →ₐ[ℚ_[p]] R) (ρ : G → Matrix ι ι ℚ_[p]) (n : ι → ℕ)
    (t : ι → Rˣ) (d : ι → G →* ℚ_[p]) : Prop where
  mul : ∀ g h, ρ (g*h) = ρ g * ρ h
  ct : ∀ j k, Continuous (fun g ↦ ρ g j k)
  wt : weight_condition ρ n
  diag : ∀ i g, d i g * ρ g i i = 1
  char : ∀ i, Continuous (d i)
  eigen : ∀ i g, α g (t i).val = algebraMap ℚ_[p] R (d i g) * (t i).val
  ht : ∀ i j, n j < n i →
    let x := (↑((t i)⁻¹) : R) * (t j).val
    σ x ∉ O ∧ ∃ a : ℚ_[p], a ≠ 1 ∧ ψ x = algebraMap ℚ_[p] R a * x
  bound : ∀ i j, n j < n i → ∃ χ : G →* ℤ_[p],
    (∀ g, d i g * ρ g j j = ((χ g : ℤ_[p]) : ℚ_[p])) ∧ estimate K χ (rank+1)

lemma can_order (n : ι → ℕ) : ∃ _h : LinearOrder ι, Monotone n := by
  let f := fun i ↦ toLex (n i,Fintype.equivFin ι i)
  have hi : Function.Injective f := fun i j h ↦
    (Fintype.equivFin ι).injective (congrArg (fun x ↦ (ofLex x).2) h)
  letI : LinearOrder ι := LinearOrder.lift' f hi
  refine ⟨inferInstance,fun i j h ↦ ?_⟩
  change toLex (n i,Fintype.equivFin ι i) ≤ toLex (n j,Fintype.equivFin ι j) at h
  exact (Prod.Lex.toLex_le_toLex.mp h).elim le_of_lt (fun a ↦ a.1.le)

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

include P H

theorem column_step (i : ι) (c : Earlier n i → ι → R)
    (hc : ∀ j, good_column ρ n α t j.val (c j)) :
    ∃ x, good_column ρ n α t i x := by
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
  obtain ⟨x,_,hx⟩ := ordinary_extension (ρ:=A) (T:=T) (χ:=χ) (K:=K) (κ:=κ)
    (block_mul hr hu i) P.act P.commute P.compare P.stable P.scalar P.constants
    (P.continuous hct) P.onto P.dense P.field P.fixed hup hdiag he
    (normalized_fixed H.wt (H.eigen i) c hc) htri hσ hunit ψ P.power P.periodic hψ
    (block_cocycle hr hu ht hd)
  exact ⟨_,extend_column H.wt (H.diag i) (H.eigen i) x hx⟩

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

include P H

theorem all_columns (i : ι) : ∃ x, good_column ρ n α t i x := by
  induction i using (measure n).wf.induction with
  | h i ih =>
    choose c hc using fun j : Earlier n i ↦ ih j.val j.property
    exact column_step P H i c hc

theorem period_matrix [DecidableEq ι] :
    ∃ T : Matrix ι ι R, IsUnit T ∧ ∀ j, good_column ρ n α t j (fun i ↦ T i j) := by
  choose c hc using all_columns P H
  let T := Matrix.of fun i j ↦ c j i
  refine ⟨T,?_,hc⟩
  obtain ⟨ord,hm⟩ := can_order n
  letI : LinearOrder ι := ord
  have htri : T.BlockTriangular id := by
    intro i j h
    change j < i at h
    exact (hc j).2.1 i h.ne' (hm h.le)
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_of_upperTriangular htri]
  refine IsUnit.prod_iff.mpr (fun j _ ↦ ?_)
  change IsUnit (c j j)
  rw [(hc j).1]
  exact (t j).isUnit

end BUFM.PositiveBG.Signed.LocalBound
end




#print axioms BUFM.PositiveBG.Signed.LocalBound.period_matrix

#print axioms BUFM.PositiveBG.Signed.LocalBound.all_columns

