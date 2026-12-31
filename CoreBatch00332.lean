import BUFM.CompletionFacts
import CoreBatch00313
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import BUFM.CompletionJets
import BUFM.CompletionValues
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.ReesAlgebra
import CoreBatch00327
import CoreBatch00308
import BUFM.RealSubgroup
import BUFM.TateLaws
import BUFM.CharacterLift
import BUFM.FiniteCharacters
import BUFM.ArtinEvaluation


-- Positive.FlatCompletion
section




/-! # Flatness of the specified completion morphism -/
noncomputable section
namespace BUFM.Incidence
open Geometry IsLocalRing
universe u

theorem flat_of_completion {S T : Type u} [CommRing S] [IsNoetherianRing S] [CommRing T]
    {q : PrimeSpectrum S} {f : S →+* T} (h : Completes q f) : Flat f := by
  obtain ⟨e,he⟩ := h
  letI := f.toAlgebra
  let a : AdicCompletion q.asIdeal S ≃ₐ[S] T := AlgEquiv.ofRingEquiv (f := e) he
  exact Module.Flat.of_linearEquiv a.symm.toLinearEquiv

structure DimensionFormulas.{w} : Prop where
  completion : ∀ {S T : Type w} [CommRing S] [IsNoetherianRing S] [CommRing T]
    {q : PrimeSpectrum S} {f : S →+* T}, q.asIdeal.IsMaximal → Completes q f →
    ∀ p : Ideal S, p ≤ q.asIdeal →
      ringKrullDim (T ⧸ Ideal.map f p) = ringKrullDim (layer p q.asIdeal)
  formula : ∀ {R S : Type w} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [CommRing S] (j : R →+* S), j.FiniteType →
    ∀ p q : PrimeSpectrum S, q.asIdeal.IsMaximal → Ideal.comap j q.asIdeal = maximalIdeal R →
    p ≤ q → finiteAt j p →
      ringKrullDim (layer p.asIdeal q.asIdeal) = ringKrullDim (R ⧸ Ideal.comap j p.asIdeal)

theorem DimensionFormulas.derive (h : DimensionFormulas.{u}) : LocalDimensions.{u} :=
  ⟨fun _ ht ↦ flat_of_completion ht,h.completion,h.formula⟩

end BUFM.Incidence

end
end


-- Positive.KernelsOfCompletion
section



/-! # Kernels of the evaluation maps on an adic completion -/
noncomputable section
namespace BUFM.Incidence

universe u v w
set_option maxHeartbeats 1200000

open AdicCompletion IsLocalRing TameGeometry
open scoped Classical TensorProduct
namespace Completion

variable {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} {n : ℕ}
set_option maxHeartbeats 2900000

abbrev toCompletion (I : Ideal A) := algebraMap A (AdicCompletion I A)

theorem modulo_zero {a : AdicCompletion I A} (h : evalₐ I n a = 0) :
    AdicCompletion.map I (I^n).mkQ a = 0 := by
  obtain ⟨z,rfl⟩ := mk_surjective I A a
  rw [evalₐ_mk] at h
  rw [AdicCompletion.map_mk]
  apply mk_zero_of
  refine ⟨n,fun m hm ↦ ⟨m,le_rfl,m,le_rfl,?_⟩⟩
  have hz := (AdicCompletion.Ideal.mk_eq_mk I hm z).trans h
  change (Ideal.Quotient.mk (I^n)) (z m) ∈ _
  rw [hz]
  exact Submodule.zero_mem _

theorem ideal_image [IsNoetherianRing A] (J : Ideal A) (z : AdicCompletion I J) :
    AdicCompletion.map I J.subtype z ∈ J.map (toCompletion I) := by
  obtain ⟨x,rfl⟩ := ofTensorProduct_surjective_of_finite I J z
  rw [← LinearMap.comp_apply,ofTensorProduct_naturality]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    rw [map_add]
    exact Ideal.add_mem _ ha hb
  | tmul a b =>
    rw [LinearMap.comp_apply,TensorProduct.AlgebraTensorModule.map_tmul,ofTensorProduct_tmul]
    exact Ideal.mul_mem_left _ a (Ideal.mem_map_of_mem _ b.prop)

theorem kernel_eval [IsNoetherianRing A] (I : Ideal A) (n : ℕ) :
    RingHom.ker (evalₐ I n).toRingHom = Ideal.map (toCompletion I) I ^ n := by
  rw [← Ideal.map_pow]
  apply le_antisymm
  · intro x hx
    let J := I^n
    have h : Function.Exact J.subtype J.mkQ := by
      intro y
      exact (Submodule.Quotient.mk_eq_zero J).trans
        ⟨fun hy ↦ ⟨⟨y,hy⟩,rfl⟩,by rintro ⟨z,rfl⟩; exact z.prop⟩
    obtain ⟨z,rfl⟩ := (AdicCompletion.map_exact (I := I) J.subtype_injective h
      J.mkQ_surjective x).mp (modulo_zero (show evalₐ I n x = 0 from hx))
    exact ideal_image _ _
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  exact (show (Ideal.Quotient.mk (I^n)) a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha)

theorem completion_jets [IsNoetherianRing A] (I : Ideal A) :
    SameJets (toCompletion I) I (Ideal.map (toCompletion I) I) :=
  fun n ↦ ⟨(evalₐ I n).toRingHom,rfl,kernel_eval _ _⟩

end Completion
end BUFM.Incidence

end
end


-- Positive.CompleteAtIdeal
section




/-! # Adic completeness and residue fields of a Noetherian completion -/
noncomputable section
namespace BUFM.Incidence

universe u v w
set_option maxHeartbeats 1200000

open AdicCompletion IsLocalRing TameGeometry
open scoped Classical TensorProduct
namespace Completion

variable {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} {n : ℕ}
set_option maxHeartbeats 2900000

abbrev extension (I : Ideal A) := Ideal.map (toCompletion I) I

variable [IsNoetherianRing A]

theorem complete (I : Ideal A) : IsAdicComplete (extension I) (AdicCompletion I A) where
  haus' x hx := by
    apply same_values
    intro n
    have h := hx n
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top] at h
    exact (same_jet_iff (q := fun n ↦ (evalₐ I n).toRingHom) (kernel_eval I) _ _ _).mpr h
  prec' x hx := by
    choose a ha using fun n ↦ Ideal.Quotient.mk_surjective (evalₐ I n (x n))
    have h₀ (i : ℕ) : x i - toCompletion I (a i) ∈ extension I ^ i :=
      (same_jet_iff (q := fun n ↦ (evalₐ I n).toRingHom) (kernel_eval I) _ _ _).mp
        (ha i).symm
    have hs : a ∈ AdicCauchySequence.submodule I A := by
      intro i j hij
      have hv := hx hij
      rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top] at hv
      have he : toCompletion I (a i) - toCompletion I (a j) ∈ extension I ^ i := by
        have ht := (extension I ^ i).add_mem ((extension I ^ i).sub_mem hv (h₀ i))
          (Ideal.pow_le_pow_right hij (h₀ j))
        convert ht using 1
        abel
      rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq]
      exact (same_jet_iff (q := fun n ↦ (evalₐ I n).toRingHom) (kernel_eval I) _ _ _).mpr he
    refine ⟨mk I A ⟨a,hs⟩,fun n ↦ ?_⟩
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top]
    apply (same_jet_iff (q := fun n ↦ (evalₐ I n).toRingHom) (kernel_eval I) _ _ _).mp
    exact ((evalₐ_mk I n ⟨a,hs⟩).trans (ha n)).symm

theorem maximal (h : I.IsMaximal) : (extension I).IsMaximal := by
  have h₁ : (I^1).IsMaximal := by rwa [pow_one]
  letI := Ideal.Quotient.field (I^1)
  have h₂ : Function.Surjective (evalₐ I 1).toRingHom := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨toCompletion I a,rfl⟩
  have hk : RingHom.ker (evalₐ I 1).toRingHom = extension I := (kernel_eval I 1).trans (pow_one _)
  rw [← hk]
  exact RingHom.ker_isMaximal_of_surjective _ h₂

end Completion
end BUFM.Incidence

end
end


-- Positive.InitialReesTerms
section



/-! # Homogeneous terms for an ideal in a completed ring -/
noncomputable section
namespace BUFM.Incidence

universe u v w
set_option maxHeartbeats 1200000

open AdicCompletion IsLocalRing TameGeometry
open scoped Classical TensorProduct
namespace Completion

variable {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} {n : ℕ}
set_option maxHeartbeats 2900000

open Polynomial Finset
variable {c : A →+* B} {P J : Ideal B}

namespace Initial


theorem select [IsNoetherianRing A] {X : Type u} (u : X → A) :
    ∃ s : Finset X, ∀ i, u i ∈ Ideal.span (Set.range fun x : s ↦ u x) := by
  let V := fun s : Finset X ↦ Ideal.span (Set.range fun x : s ↦ u x)
  obtain ⟨_,⟨s,rfl⟩,h⟩ := wellFounded_gt.has_min (Set.range V) ⟨_,∅,rfl⟩
  refine ⟨s,fun i ↦ ?_⟩
  have hl : V s ≤ V (insert i s) := by
    apply Ideal.span_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x,mem_insert_of_mem x.prop⟩,rfl⟩
  have he : V s = V (insert i s) :=
    by_contra fun hn ↦ h _ ⟨insert i s,rfl⟩ (lt_of_le_of_ne hl hn)
  change u i ∈ V s
  rw [he]
  exact Ideal.subset_span ⟨⟨i,mem_insert_self _ _⟩,rfl⟩

structure Term (c : A →+* B) (I : Ideal A) (P J : Ideal B) where
  deg : ℕ
  a : A
  mem : a ∈ I^deg
  b : B
  inside : b ∈ J
  agree : c a - b ∈ P^(deg+1)

def source (t : Term c I P J) : reesAlgebra I :=
  ⟨monomial t.deg t.a,(mem_reesAlgebra_iff I _).mpr fun i ↦ by
    rw [coeff_monomial]
    split
    · rename_i e
      rw [← e]
      exact t.mem
    exact Ideal.zero_mem _⟩

def factor (v : reesAlgebra I) (t : Term c I P J) (n : ℕ) : A :=
  if t.deg ≤ n then v.val.coeff (n-t.deg) else 0

theorem factor_mem (v : reesAlgebra I) (t : Term c I P J) (n : ℕ) :
    factor v t n ∈ I^(n-t.deg) := by
  unfold factor
  split
  · exact (mem_reesAlgebra_iff I _).mp v.prop _
  exact Ideal.zero_mem _

theorem coeff_source (v : reesAlgebra I) (t : Term c I P J) (n : ℕ) :
    (v * source t).val.coeff n = factor v t n * t.a := by
  change (v.val * monomial t.deg t.a).coeff n = _
  rw [← C_mul_X_pow_eq_monomial,← mul_assoc,coeff_mul_X_pow',coeff_mul_C]
  simp [factor,ite_mul]

end Initial

end Completion
end BUFM.Incidence

end
end


-- Positive.LiftReesCoefficients
section


/-! # A degree-by-degree expansion with control of all coefficients -/
noncomputable section
namespace BUFM.Incidence

universe u v w
set_option maxHeartbeats 1200000

open AdicCompletion IsLocalRing TameGeometry
open scoped Classical TensorProduct
namespace Completion

variable {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} {n : ℕ}
set_option maxHeartbeats 2900000

open Polynomial Finset
variable {c : A →+* B} {P J : Ideal B}

namespace Initial


theorem respects (h : SameJets c I P) (a : A) (n : ℕ) : c a ∈ P^n ↔ a ∈ I^n := by
  obtain ⟨q,hq,hk⟩ := h n
  rw [← hk,RingHom.mem_ker,← RingHom.comp_apply,hq,Ideal.Quotient.eq_zero_iff_mem]

theorem lift_term (h : SameJets c I P) (x : B) (hx : x ∈ J) (h₁ : x ∈ P^n) :
    ∃ t : Term c I P J, t.deg = n ∧ t.b = x := by
  obtain ⟨a,ha⟩ := h.dense x (n+1)
  have h₂ : c a - x ∈ P^(n+1) := by simpa using (P^(n+1)).neg_mem ha
  have hv : c a ∈ P^n := ((P^n).sub_mem_iff_left h₁).mp
    (Ideal.pow_le_pow_right (Nat.le_succ n) h₂)
  exact ⟨⟨n,a,(respects h a n).mp hv,x,hx,h₂⟩,rfl,rfl⟩

theorem expansion (s : Finset (Term c I P J)) (t : Term c I P J)
    (ht : source t ∈ Ideal.span (Set.range fun x : s ↦ source x.val)) :
    ∃ a : s → A, (∀ i, a i ∈ I^(t.deg-i.val.deg)) ∧
      ∑ i, a i * i.val.a = t.a := by
  obtain ⟨v,hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp ht
  refine ⟨fun i ↦ factor (v i) i.val t.deg,fun i ↦ factor_mem _ _ _,?_⟩
  have he := congrArg (reesAlgebra I).val hv
  rw [map_sum] at he
  have hh := congrArg (fun p : A[X] ↦ p.coeff t.deg) he
  dsimp only at hh
  rw [finset_sum_coeff] at hh
  change (∑ i, (v i * source i.val).val.coeff t.deg) =
    (monomial t.deg t.a).coeff t.deg at hh
  simpa only [coeff_source,coeff_monomial,if_pos rfl] using hh

theorem refine_term (h : SameJets c I P) (s : Finset (Term c I P J)) (t : Term c I P J)
    (ht : source t ∈ Ideal.span (Set.range fun x : s ↦ source x.val)) :
    ∃ b : s → B, (∀ i, b i ∈ P^(t.deg-i.val.deg)) ∧
      t.b - ∑ i, b i * i.val.b ∈ P^(t.deg+1) := by
  obtain ⟨a,ha,hs⟩ := expansion s t ht
  refine ⟨fun i ↦ c (a i),fun i ↦ (respects h _ _).mpr (ha i),?_⟩
  have hsum : ∑ i, c (a i * i.val.a) - ∑ i, c (a i) * i.val.b ∈ P^(t.deg+1) := by
    rw [← sum_sub_distrib]
    apply Ideal.sum_mem
    intro i _
    rw [map_mul,← mul_sub]
    have h₀ := Ideal.mul_mem_mul ((respects h _ _).mpr (ha i)) i.val.agree
    rw [← pow_add] at h₀
    exact Ideal.pow_le_pow_right (by omega) h₀
  rw [← map_sum,hs] at hsum
  convert (P^(t.deg+1)).sub_mem hsum t.agree using 1
  abel

end Initial

end Completion
end BUFM.Incidence

end
end


-- Positive.InitialTermLimits
section


/-! # Limits with a separate filtration shift for each generator -/
noncomputable section
namespace BUFM.Incidence

universe u v w
set_option maxHeartbeats 1200000

open AdicCompletion IsLocalRing TameGeometry
open scoped Classical TensorProduct
namespace Completion

variable {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} {n : ℕ}
set_option maxHeartbeats 2900000

open Polynomial Finset
variable {c : A →+* B} {P J : Ideal B}

namespace Initial


theorem limit_shift [IsPrecomplete P B] (d : ℕ) (u : ℕ → B)
    (h : ∀ n, u (n+1) - u n ∈ P^(n-d)) :
    ∃ b, ∀ n, u n - b ∈ P^(n-d) := by
  have hc {m n : ℕ} (hle : m ≤ n) : u n - u m ∈ P^(m-d) := by
    induction n, hle using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have h₁ := Ideal.pow_le_pow_right (Nat.sub_le_sub_right hn d) (h n)
      simpa using (P^(m-d)).add_mem h₁ ih
  have hs {m n : ℕ} (hle : m ≤ n) :
      u (m+d) ≡ u (n+d) [SMOD (P^m • ⊤ : Ideal B)] := by
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top]
    have h₁ := hc (Nat.add_le_add_right hle d)
    rw [Nat.add_sub_cancel] at h₁
    simpa using (P^m).neg_mem h₁
  obtain ⟨b,hb⟩ := IsPrecomplete.prec (I := P) (M := B) inferInstance
    (f := fun n ↦ u (n+d)) hs
  refine ⟨b,fun n ↦ ?_⟩
  by_cases h₀ : d ≤ n
  · have h₁ := hb (n-d)
    rwa [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,Nat.sub_add_cancel h₀] at h₁
  simp [Nat.sub_eq_zero_of_le (le_of_not_ge h₀)]

theorem term_order (h : SameJets c I P) (t : Term c I P J) :
    t.b ∈ P^t.deg := by
  have h₁ := Ideal.pow_le_pow_right (Nat.le_succ _) t.agree
  exact ((P^t.deg).sub_mem_iff_right ((respects h _ _).mpr t.mem)).mp h₁

theorem exact_expansion [IsAdicComplete P B] (h : SameJets c I P)
    (s : Finset (Term c I P J)) {x : B} (a : ℕ → s → B)
    (ha : ∀ n, x - ∑ i, a n i * i.val.b ∈ P^n)
    (hb : ∀ n i, a (n+1) i - a n i ∈ P^(n-i.val.deg)) :
    x ∈ Ideal.span (Set.range fun i : s ↦ i.val.b) := by
  choose b hc using fun i : s ↦ limit_shift (P := P) i.val.deg (fun n ↦ a n i) (fun n ↦ hb n i)
  refine Ideal.mem_span_range_iff_exists_fun.mpr ⟨b,?_⟩
  symm
  apply sub_eq_zero.mp
  apply IsHausdorff.haus (I := P) inferInstance
  intro n
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,sub_zero]
  have h₁ : (∑ i, a n i * i.val.b) - ∑ i : s, b i * i.val.b ∈ P^n := by
    rw [← sum_sub_distrib]
    apply Ideal.sum_mem
    intro i _
    rw [← sub_mul]
    have h₂ := Ideal.mul_mem_mul (hc i n) (term_order h i.val)
    rw [← pow_add] at h₂
    exact Ideal.pow_le_pow_right (by omega) h₂
  simpa using (P^n).add_mem (ha n) h₁

end Initial

end Completion
end BUFM.Incidence

end
end


-- Positive.NoetherianByJets
section


/-! # Noetherianity via homogeneous generators in the source Rees algebra -/
noncomputable section
namespace BUFM.Incidence

universe u v w
set_option maxHeartbeats 1200000

open AdicCompletion IsLocalRing TameGeometry
open scoped Classical TensorProduct
namespace Completion

variable {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} {n : ℕ}
set_option maxHeartbeats 2900000

open Polynomial Finset
variable {c : A →+* B} {P J : Ideal B}

namespace Initial


theorem expand_all [IsAdicComplete P B] (h : SameJets c I P)
    (s : Finset (Term c I P J))
    (hs : ∀ t : Term c I P J, source t ∈ Ideal.span (Set.range fun i : s ↦ source i.val)) :
    J = Ideal.span (Set.range fun i : s ↦ i.val.b) := by
  apply le_antisymm _ (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ i.val.inside))
  intro x hx
  let r (a : s → B) := x - ∑ i, a i * i.val.b
  have hr (a : s → B) : r a ∈ J :=
    J.sub_mem hx (J.sum_mem fun i _ ↦ J.mul_mem_left _ i.val.inside)
  have step (n : ℕ) (a : s → B) :
      ∃ b : s → B, (∀ i, b i - a i ∈ P^(n-i.val.deg)) ∧
        (r a ∈ P^n → r b ∈ P^(n+1)) := by
    by_cases he : r a ∈ P^n
    · obtain ⟨t,ht,ht'⟩ := lift_term h _ (hr a) he
      obtain ⟨d,hd,hd'⟩ := refine_term h s t (hs t)
      rw [ht,ht'] at hd'
      refine ⟨a+d,fun i ↦ ?_,fun _ ↦ ?_⟩
      · simpa [ht] using hd i
      simpa only [r,Pi.add_apply,add_mul,sum_add_distrib,sub_add_eq_sub_sub] using hd'
    exact ⟨a,by simp,fun hh ↦ (he hh).elim⟩
  choose b hb h₁ using step
  let a : ℕ → s → B := Nat.rec 0 b
  have ha : ∀ n, r (a n) ∈ P^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact h₁ n (a n) ih
  exact exact_expansion h s a ha fun n ↦ hb n (a n)

theorem noetherian [IsNoetherianRing A] [IsAdicComplete P B] (h : SameJets c I P) :
    IsNoetherianRing B := by
  apply (isNoetherianRing_iff_ideal_fg _).mpr
  intro J
  obtain ⟨s,hs⟩ := select (source (I := I) (J := J) (P := P) (c := c))
  rw [expand_all h s hs]
  exact Submodule.fg_span (Set.finite_range _)

end Initial

end Completion
end BUFM.Incidence

end
end


-- Positive.CompletePowerSeries
section



/-! # Completeness and Noetherianity of finite-variable formal power series -/
noncomputable section
namespace BUFM.Series

universe u v w
set_option maxHeartbeats 1200000

open IsLocalRing MvPowerSeries Finset
open scoped Classical
namespace Filtration
variable {A σ : Type u} [CommRing A] [IsLocalRing A] {n m : ℕ}
    {f g : MvPowerSeries σ A}
set_option maxHeartbeats 2850000

variable [Fintype σ]

theorem at_origin (f : MvPowerSeries σ A) :
    f ∈ maximalIdeal (MvPowerSeries σ A) ^ n ↔ orderAtLeast n f := by
  rw [ideal_order]
  rfl

theorem series_complete [IsAdicComplete (maximalIdeal A) A] :
    IsAdicComplete (maximalIdeal (MvPowerSeries σ A)) (MvPowerSeries σ A) where
  haus' f hf := by
    apply MvPowerSeries.ext
    intro d
    rw [map_zero]
    apply IsHausdorff.haus (I := maximalIdeal A) inferInstance
    intro n
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,sub_zero]
    have h := hf (n+d.degree)
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,sub_zero,at_origin] at h
    simpa using h d
  prec' a ha := by
    have ht (d : σ →₀ ℕ) (n : ℕ) :
        coeff A d (a (n+1)) - coeff A d (a n) ∈ maximalIdeal A ^ (n-d.degree) := by
      have h := ha (Nat.le_succ n)
      rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,at_origin] at h
      simpa using (maximalIdeal A ^ _).neg_mem (h d)
    choose b hb using fun d : σ →₀ ℕ ↦
      Incidence.Completion.Initial.limit_shift (P := maximalIdeal A) d.degree
        (fun n ↦ coeff A d (a n)) (ht d)
    refine ⟨b,fun n ↦ ?_⟩
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,at_origin]
    intro d
    rw [map_sub]
    exact hb d n

theorem series_noetherian [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] :
    IsNoetherianRing (MvPowerSeries σ A) := by
  haveI := series_complete (A := A) (σ := σ)
  exact Incidence.Completion.Initial.noetherian (Incidence.BasisSpace.jets (A := A) σ)

end Filtration
end BUFM.Series

end
end


-- Positive.DividingMonomials
section


/-! # Division by a prescribed subset of the formal variables -/
noncomputable section
namespace BUFM.Series

universe u v w
set_option maxHeartbeats 1200000

open IsLocalRing MvPowerSeries Finset Geometry TameGeometry
open scoped Classical
namespace Variables

variable {A σ : Type u} [CommRing A] {n m : ℕ} {f g : MvPowerSeries σ A}
set_option maxHeartbeats 2600000

/-- Choose once which variable to divide out of each surviving monomial. -/
theorem divide {τ : Type v} [Fintype τ] (e : τ → σ)
    (h : ∀ d : σ →₀ ℕ, coeff A d f ≠ 0 → ∃ i, d (e i) ≠ 0) :
    ∃ g : τ → MvPowerSeries σ A, f = ∑ i, X (e i) * g i ∧
      ∀ i d, coeff A d (g i) = 0 ∨
        coeff A d (g i) = coeff A (Finsupp.single (e i) 1 + d) f := by
  let v (i : τ) : MvPowerSeries σ A := fun d ↦
    if hd : coeff A d f ≠ 0 then if (h d hd).choose = i then coeff A d f else 0 else 0
  have hv (i : τ) : X (e i) ∣ v i := by
    apply X_dvd_iff.mpr
    intro d hd
    rw [coeff_apply]
    unfold v
    split_ifs with h₁ h₂
    · exact False.elim ((h d h₁).choose_spec (by rw [h₂,hd]))
    all_goals rfl
  choose a ha using hv
  refine ⟨a,?_,?_⟩
  · simp_rw [← ha]
    apply MvPowerSeries.ext
    intro d
    rw [map_sum]
    by_cases hd : coeff A d f = 0
    · simp only [hd,coeff_apply,v]
      simp [show f d = 0 from hd]
    · have h₀ : f d ≠ 0 := hd
      simp [coeff_apply,v,h₀]
  intro i d
  have he : coeff A (Finsupp.single (e i) 1 + d) (v i) = coeff A d (a i) := by
    rw [ha,X,coeff_add_monomial_mul,one_mul]
  rw [← he,coeff_apply]
  unfold v
  split_ifs <;> simp

def avoid (S : Set σ) (d : σ →₀ ℕ) := ∀ i ∈ S, d i = 0

def restriction (S : Set σ) (A : Type u) [CommRing A] : Ideal (MvPowerSeries σ A) where
  carrier := {f | ∀ d, avoid S d → coeff A d f = 0}
  zero_mem' := by intro d _; simp
  add_mem' := by
    intro x y hx hy d hd
    rw [map_add,hx d hd,hy d hd,zero_add]
  smul_mem' := by
    intro x y hy d hd
    rw [smul_eq_mul,coeff_mul]
    apply sum_eq_zero
    intro b hb
    have hv : avoid S b.2 := by
      intro i hi
      have he := hd i hi
      rw [← mem_antidiagonal.mp hb,Finsupp.add_apply] at he
      exact (Nat.add_eq_zero_iff.mp he).2
    rw [hy b.2 hv,mul_zero]

theorem variable_ideal [Finite σ] (S : Set σ) :
    Ideal.span (X '' S) = restriction S A := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩ d hd
    have h := hd i hi
    rw [coeff_X]
    split
    · rename_i e
      have h₁ := congrArg (fun z : σ →₀ ℕ ↦ z i) e
      simp [h] at h₁
    rfl
  intro x hx
  letI := Fintype.ofFinite S
  have h (d : σ →₀ ℕ) (hd : coeff A d x ≠ 0) : ∃ i : S, d i ≠ 0 := by
    by_contra! hm
    exact hd (hx d fun i hi ↦ hm ⟨i,hi⟩)
  obtain ⟨g,hg,_⟩ := divide (f := x) (fun i : S ↦ i.val) h
  rw [hg]
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_,i.prop,rfl⟩)

end Variables
end BUFM.Series

end
end


-- Positive.SeriesBounds
section



/-! # Power series ring inputs after completion and the parameter argument -/
noncomputable section
namespace BUFM.Series
open Geometry Conormal IsLocalRing MvPowerSeries
universe u

structure SeriesBounds.{v} : Prop where
  flat : FlatSequence.{v}
  normal : NormalAscent.{v}
  bounds : Parameters.DimensionTheorems.{v}
  dim : ∀ (A σ : Type v) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [Fintype σ] {d : ℕ}, ringKrullDim A = d →
    ringKrullDim (MvPowerSeries σ A) = ↑(d + Fintype.card σ)
  ambient : ∀ (A σ : Type v) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [Fintype σ],
    ∀ (Q : Ideal (MvPowerSeries σ A)) [Q.IsPrime], Ambient (C σ A) Q

theorem SeriesBounds.theory (H : SeriesBounds.{u}) : PowerSeriesTheory.{u} :=
  ⟨H.flat,H.normal,H.bounds,fun _ _ _ _ _ _ _ ↦
    ⟨Filtration.series_noetherian,Filtration.series_complete⟩,H.dim,H.ambient⟩

end BUFM.Series

end
end


-- Positive.CanonicalAdicCompletion
section



/-! # The required complete local ring at a closed point -/
noncomputable section
namespace BUFM.Incidence

universe u v w
set_option maxHeartbeats 1200000

open AdicCompletion IsLocalRing TameGeometry
open scoped Classical TensorProduct
namespace Completion

variable {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} {n : ℕ}
set_option maxHeartbeats 2900000

/-- The ring and all quotient maps are the canonical ones. -/
theorem at_maximal : AtMaximal.{u} := by
  intro A _ _ I hi
  letI := complete I
  haveI := maximal hi
  letI := isLocalRing_of_isAdicComplete_maximal (extension I)
  have hj := completion_jets I
  refine ⟨AdicCompletion I A,inferInstance,inferInstance,toCompletion I,
    Initial.noetherian hj,?_,?_⟩
  · rw [← eq_maximalIdeal (maximal hi)]
    exact complete I
  rw [← eq_maximalIdeal (maximal hi)]
  exact hj

end Completion
end BUFM.Incidence

end
end


-- Positive.TwoRealElements
section



/-! # The order-two decomposition group and its two cochain coordinates -/
noncomputable section
namespace BUFM.CompactSupport.AtReal
open Primes
universe u v w
set_option maxHeartbeats 1200000

variable {G M W : Type u} [Group G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {c : G} {b : G → G → M}


structure Involution (c : G) : Prop where
  ne : c ≠ 1
  square : c * c = 1
  split : ∀ x : G, x = 1 ∨ x = c

theorem real_generator {K : Type u} [Field K] [CharZero K]
    {σ : K →+* ℂ} {g : GK K} (h : RealLift σ g) : Involution h.generator := by
  refine ⟨?_,Subtype.ext h.square,h.cases⟩
  intro he
  have eg : g = 1 := congrArg Subtype.val he
  have a := h.cyclo 2
  rw [eg,map_one,Units.val_one] at a
  have ha := eq_neg_iff_add_eq_zero.mp a
  norm_num at ha

def coordinates (M : Type u) (hc : Involution c) : (G → M) ≃ M × M := by
  classical
  exact {
    toFun a := (a 1,a c)
    invFun x g := if g = 1 then x.1 else x.2
    left_inv a := by funext x; rcases hc.split x with rfl|rfl <;> simp [hc.ne]
    right_inv x := by simp [hc.ne]
  }

theorem has_finite (hc : Involution c) : Finite G := by
  classical
  exact Finite.of_surjective (fun b : Bool ↦ if b then c else 1) (fun x ↦ by
    rcases hc.split x with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩)

end BUFM.CompactSupport.AtReal

end
end


-- Positive.RealCochainCounts
section


/-! # Counting two-cocycles and two-coboundaries in the continuous cochain model -/
noncomputable section
namespace BUFM.CompactSupport.AtReal
open Primes
universe u v w
set_option maxHeartbeats 1200000

variable {G M W : Type u} [Group G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {c : G} {b : G → G → M}


def second (A : Action G M) : AddSubgroup (G → G → M) where
  carrier := {b | ∀ g h k, d₂ A b g h k = 0}
  zero_mem' := fun _ _ _ ↦ by simp [d₂]
  add_mem' := by
    intro a b ha hb g h k
    have h₁ := ha g h k
    have h₂ := hb g h k
    simp only [d₂,Pi.add_apply,map_add] at h₁ h₂ ⊢
    refine Eq.trans ?_ ((congrArg₂ (· + ·) h₁ h₂).trans (add_zero _))
    abel
  neg_mem' := by
    intro a ha g h k
    have h₁ := ha g h k
    simp only [d₂,Pi.neg_apply,map_neg] at h₁ ⊢
    exact (by abel : _ = -(A g (a h k) - a (g*h) k + a g (h*k) - a g h)).trans
      (by rw [h₁,neg_zero])

def cob (A : Action G M) : (G → M) →+ (G → G → M) where
  toFun := d₁ A
  map_zero' := by funext g h; simp [d₁]
  map_add' := by
    intro a b
    funext g h
    simp only [Pi.add_apply,d₁,map_add]
    abel

variable [TopologicalSpace G] [DiscreteTopology G]

theorem second_card (A : Action G M) :
    Nat.card (second A) = h₂ A * Nat.card (twoBoundaries A) := by
  have h : twoBoundaries A ≤ second A := by
    rintro _ ⟨f,_,rfl⟩
    exact d₂_d₁ A f
  have e : ((toClasses (twoBoundaries A) (second A)).range : Set _) =
      (QuotientAddGroup.mk' (twoBoundaries A)) ''
      {b | LC₂ b ∧ ∀ g h k, d₂ A b g h k = 0} := by
    ext v
    exact ⟨fun ⟨a,ha⟩ ↦ ⟨a.val,⟨.of_discrete _,a.property⟩,ha⟩,
      fun ⟨a,ha,hb⟩ ↦ ⟨⟨a,ha.2⟩,hb⟩⟩
  rw [count_classes h,h₂,← e]
  rfl

theorem boundary_card (A : Action G M) :
    Nat.card (G → M) = Nat.card (twoBoundaries A) * Nat.card (cocycles A) := by
  have hr : (cob A).range = twoBoundaries A := by
    ext b
    exact ⟨fun ⟨a,ha⟩ ↦ ⟨a,.of_discrete _,ha.symm⟩,fun ⟨a,_,ha⟩ ↦ ⟨a,ha.symm⟩⟩
  have hk : (cob A).ker = cocycles A := by
    ext a
    exact ⟨fun h ↦ ⟨.of_discrete _,fun g k ↦ congrFun (congrFun (AddMonoidHom.mem_ker.mp h) g) k⟩,
      fun h ↦ AddMonoidHom.mem_ker.mpr (funext fun g ↦ funext (h.2 g))⟩
  rw [card_hom (cob A),hr,hk]

end BUFM.CompactSupport.AtReal

end
end


-- Positive.NormCharacters
section





/-! # Characters vanishing on the kernel of the norm -/
noncomputable section
namespace BUFM.CompactSupport.AtReal
open Primes
universe u v w
set_option maxHeartbeats 1200000

variable {G M W : Type u} [Group G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {c : G} {b : G → G → M}


theorem factor_norm {K : Type u} [Field K] {p b : ℕ} (hn : ∀ x : M, p^b • x = 0)
    (n : M →+ M) (y : M →+ Mu K p b) (h : ∀ v, n v = 0 → y v = 0) :
    ∃ x : M →+ Mu K p b, ∀ v, x (n v) = y v := by
  have hk : n.rangeRestrict.ker ≤ y.ker := fun v hv ↦
    AddMonoidHom.mem_ker.mpr (h v (congrArg Subtype.val (AddMonoidHom.mem_ker.mp hv)))
  let t : ↥n.range →+ Mu K p b :=
    n.rangeRestrict.liftOfSurjective n.rangeRestrict_surjective ⟨y,hk⟩
  have he (v : M) : t (n.rangeRestrict v) = y v := by
    simp [t]
  obtain ⟨ψ,hψ⟩ := Induction.extend_bound n.range.subtype Subtype.val_injective
    ((Mu K p b).subtype.comp t) hn
  refine ⟨ψ,fun v ↦ Subtype.ext ?_⟩
  exact (hψ (n.rangeRestrict v)).trans (congrArg Subtype.val (he v))

def norm (A : Action G M) (c : G) : M →+ M :=
  (1 + A c : AddMonoid.End M)

theorem norm_eq (v : M) : norm A c v = v + A c v := rfl

end BUFM.CompactSupport.AtReal

end
end


-- Positive.RealNormalizedCocycles
section


/-! # Normalizing a two-cocycle for the real decomposition group -/
noncomputable section
namespace BUFM.CompactSupport.AtReal
open Primes
universe u v w
set_option maxHeartbeats 1200000

variable {G M W : Type u} [Group G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {c : G} {b : G → G → M}


theorem left_unit (h : b ∈ second A) (g : G) : b 1 g = b 1 1 := by
  simpa [d₂,sub_eq_zero] using (show d₂ A b 1 1 g = 0 from h _ _ _)

theorem right_unit (h : b ∈ second A) (g : G) : b g 1 = A g (b 1 1) := by
  have e := h g 1 1
  simp only [d₂,mul_one,sub_add_cancel,sub_eq_zero] at e
  exact e.symm

theorem difference (hc : Involution c) (h : b ∈ second A) :
    b c c - A c (b 1 1) ∈ invariants A := by
  refine (mem_invariants _).mpr fun g ↦ ?_
  rcases hc.split g with rfl|hg
  · rw [map_one,AddMonoid.End.one_apply]
  subst g
  have e := h c c c
  rw [d₂,hc.square,left_unit h c,right_unit h c] at e
  rw [map_sub,← act_mul,hc.square,map_one,AddMonoid.End.one_apply]
  exact eq_sub_iff_add_eq.mpr (sub_eq_zero.mp e)

open scoped Classical
def normalForm (A : Action G M) (r : M) (x : invariants A) (g h : G) : M :=
  A g r + if g = 1 ∨ h = 1 then 0 else x.val

theorem normal_is_cycle (hc : Involution c) (A : Action G M) (r : M) (x : invariants A) :
    normalForm A r x ∈ second A := by
  intro g h k
  rcases hc.split g with rfl|rfl <;> rcases hc.split h with rfl|rfl <;>
    rcases hc.split k with rfl|rfl <;>
    simp only [d₂,normalForm,map_add,map_zero,← act_mul,hc.square,one_mul,mul_one,
      (mem_invariants _).mp x.property,hc.ne,or_self,if_true,if_false,true_or,or_true,
      map_one,AddMonoid.End.one_apply] <;> abel

end BUFM.CompactSupport.AtReal

end
end


-- Positive.RealTwoCoordinates
section


/-! # Two-cocycles at infinity as a free coordinate and an invariant -/
noncomputable section
namespace BUFM.CompactSupport.AtReal
open Primes
universe u v w
set_option maxHeartbeats 1200000

variable {G M W : Type u} [Group G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {c : G} {b : G → G → M}


def secondEquiv (hc : Involution c) (A : Action G M) :
    ↥(second A) ≃ M × invariants A where
  toFun t := (t.val 1 1,⟨t.val c c - A c (t.val 1 1),difference hc t.property⟩)
  invFun x := ⟨normalForm A x.1 x.2,normal_is_cycle hc _ _ _⟩
  left_inv t := by
    apply Subtype.ext
    funext g h
    change normalForm A (t.val 1 1) _ g h = t.val g h
    rcases hc.split g with rfl|hg
    · simp [normalForm,left_unit t.property h]
    subst g
    rcases hc.split h with rfl|hh
    · simp [normalForm,right_unit t.property c]
    subst h
    simp [normalForm,hc.ne]
  right_inv x := by
    apply Prod.ext
    · simp [normalForm]
    · apply Subtype.ext
      simp [normalForm,hc.ne]

theorem second_order (hc : Involution c) (A : Action G M) :
    Nat.card (second A) = Nat.card M * h₀ A := by
  rw [Nat.card_congr (secondEquiv hc A),Nat.card_prod]

end BUFM.CompactSupport.AtReal

end
end
