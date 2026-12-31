import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Adjoin.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

open Polynomial
namespace Dense
variable {K : Type u} [Field K] (β : K →+* ℂ) {A : Subring ℂ}

variable {R : Type v} [CommRing R] [IsDomain R]
variable (F : Polynomial R →+* ℂ)

def Least (p : Polynomial R) := p ≠ 0 ∧ F p = 0 ∧
  ∀ q, q ≠ 0 → F q = 0 → p.natDegree ≤ q.natDegree

theorem exists_least (h : ∃ p, p ≠ 0 ∧ F p = 0) : ∃ p, Least F p := by
  have h' : ∃ n : ℕ, ∃ p, p ≠ 0 ∧ F p = 0 ∧ p.natDegree = n := by
    obtain ⟨p,hp,hh⟩ := h
    exact ⟨_,p,hp,hh,rfl⟩
  obtain ⟨p,hp,hf,hd⟩ := Nat.find_spec h'
  exact ⟨p,hp,hf,fun q hq hg => hd.trans_le (Nat.find_min' h' ⟨q,hq,hg,rfl⟩)⟩

theorem descent {p q : Polynomial R} (hp : p ≠ 0) (hq : q ≠ 0) (hd : p.natDegree ≤ q.natDegree) :
    (C p.leadingCoeff * q - C q.leadingCoeff * (Polynomial.X ^ (q.natDegree-p.natDegree) * p)).degree
       < q.degree := by
  have he := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hf := Polynomial.leadingCoeff_ne_zero.mpr hq
  have h₁ : C p.leadingCoeff * q ≠ 0 := mul_ne_zero (C_ne_zero.mpr he) hq
  have h₂ : C q.leadingCoeff * (Polynomial.X ^ (q.natDegree-p.natDegree) * p) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hf) (mul_ne_zero (pow_ne_zero _ X_ne_zero) hp)
  have hh : (C p.leadingCoeff * q).degree = q.degree := by
    rw [degree_eq_natDegree h₁,natDegree_C_mul he,degree_eq_natDegree hq]
  refine (degree_sub_lt ?_ h₁ ?_).trans_eq hh
  · rw [hh,degree_eq_natDegree h₂,natDegree_C_mul hf,natDegree_mul (pow_ne_zero _ X_ne_zero) hp,
      natDegree_X_pow,Nat.sub_add_cancel hd,degree_eq_natDegree hq]
  · simp [leadingCoeff_mul,mul_comm]

theorem Least.annihilate {p : Polynomial R} (h : Least F p) (g : Polynomial R →+* K)
    (hg : g (C p.leadingCoeff) ≠ 0) (he : g p = 0) :
    ∀ q, F q = 0 → g q = 0 := by
  intro q hq
  generalize hd : q.natDegree = n
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    by_cases hh : q = 0
    · rw [hh,map_zero]
    let d := q.natDegree-p.natDegree
    let r := C p.leadingCoeff * q - C q.leadingCoeff * (Polynomial.X ^ d * p)
    have hr : F r = 0 := by simp [r,hq,h.2.1]
    have hs : g r = 0 := by
      by_cases h₀ : r = 0
      · rw [h₀,map_zero]
      have hl : r.degree < q.degree := descent h.1 hh (h.2.2 q hh hq)
      exact ih _ ((natDegree_lt_natDegree h₀ hl).trans_eq hd) r hr rfl
    simp only [r,map_sub,map_mul,he,mul_zero,sub_zero] at hs
    exact (mul_eq_zero.mp hs).resolve_left hg
end Dense
end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

open Polynomial
namespace Dense
variable {K : Type u} [Field K] (β : K →+* ℂ) {A : Subring ℂ}

variable {R : Type v} [CommRing R] [IsDomain R]
variable (F : Polynomial R →+* ℂ)

variable [IsAlgClosed K] {x : ℂ} {δ : ℝ}

theorem product_lower (s : Multiset K) (hδ : 0 < δ) (h : ∀ y ∈ s, δ ≤ ‖x-β y‖) :
    δ^s.card ≤ ‖(s.map fun y => x-β y).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,norm_mul,pow_succ']
    exact mul_le_mul (h a (Multiset.mem_cons_self _ _))
      (ih fun y hy => h y (Multiset.mem_cons_of_mem hy)) (by positivity) (norm_nonneg _)

theorem near_root {q : Polynomial K} {n : ℕ} (h : q ≠ 0) (hn : q.natDegree ≤ n)
    (hδ : 0 < δ) (hle : δ ≤ 1) (hε :
      ‖eval₂ β x q‖ < ‖β q.leadingCoeff‖ * δ^n) :
    ∃ y : K, q.eval y = 0 ∧ ‖x-β y‖ < δ := by
  by_contra! hu
  have hh : ∀ y ∈ q.roots, δ ≤ ‖x-β y‖ := fun y hy => hu y ((mem_roots h).mp hy)
  have he := (pow_le_pow_of_le_one hδ.le hle ((card_roots' q).trans hn)).trans
    (product_lower β q.roots hδ hh)
  rw [eval₂_eq_eval_map,eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits _),
    leadingCoeff_map,roots_map β (IsAlgClosed.splits q),Multiset.map_map,norm_mul] at hε
  exact not_le.mpr hε (mul_le_mul_of_nonneg_left he (norm_nonneg _))

theorem eval_limit (u : ℕ → R →+* ℂ) (v : R →+* ℂ)
    (hu : ∀ a, Tendsto (fun n => u n a) atTop (𝓝 (v a))) (y : ℕ → ℂ)
    (hy : Tendsto y atTop (𝓝 x)) (p : Polynomial R) :
    Tendsto (fun n => eval₂ (u n) (y n) p) atTop (𝓝 (eval₂ v x p)) := by
  induction p using Polynomial.induction_on with
  | C a => simpa only [eval₂_C] using hu a
  | add p q hp hq => simpa only [eval₂_add] using hp.add hq
  | monomial n a ih =>
    rw [pow_succ,←mul_assoc]
    simpa only [eval₂_mul,eval₂_X] using ih.mul hy
end Dense
end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

open Polynomial
namespace Dense
variable {K : Type u} [Field K] (β : K →+* ℂ) {A : Subring ℂ}

variable [IsAlgClosed K]

def project (A : Subring ℂ) (z : ℂ) := eval₂RingHom A.subtype z

theorem extension_point (hβ : DenseRange β) (x : ℂ) (s : ℕ → A →+* K)
    (hs : ∀ a, Tendsto (fun n => β (s n a)) atTop (𝓝 (a:ℂ))) {δ : ℝ}
    (hδ : 0 < δ) (hle : δ ≤ 1) :
    ∀ᶠ n in atTop, ∃ y : K, ‖x-β y‖ < δ ∧
      ∀ q, project A x q = 0 → eval₂RingHom (s n) y q = 0 := by
  by_cases ht : ∃ p, p ≠ 0 ∧ project A x p = 0
  · obtain ⟨p,hp⟩ := exists_least (project A x) ht
    have hn : (p.leadingCoeff : ℂ) ≠ 0 := by
      intro he
      exact (leadingCoeff_ne_zero.mpr hp.1) (Subtype.ext he)
    have he := eval_limit (fun n => β.comp (s n)) A.subtype hs
      (fun _ => x) tendsto_const_nhds p
    rw [show eval₂ A.subtype x p = 0 from hp.2.1] at he
    have hc := (hs p.leadingCoeff).norm.mul_const (δ ^ p.natDegree)
    have hh := he.norm.eventually_lt hc (by rw [norm_zero]; exact mul_pos (norm_pos_iff.mpr hn) (pow_pos hδ _))
    filter_upwards [hh,(hs p.leadingCoeff).eventually_ne hn] with n hh hn'
    have hn₀ : s n p.leadingCoeff ≠ 0 := fun e => hn' (by rw [e,map_zero])
    have hL := leadingCoeff_map_of_leadingCoeff_ne_zero (s n) hn₀
    have hq : p.map (s n) ≠ 0 := leadingCoeff_ne_zero.mp (hL ▸ hn₀)
    obtain ⟨y,hy,hy'⟩ := near_root β hq (natDegree_map_le (f:=s n) (p:=p))
      hδ hle (by rw [eval₂_map,hL];exact hh)
    refine ⟨y,hy',Least.annihilate _ hp _ ?_ ?_⟩
    · simpa only [coe_eval₂RingHom,eval₂_C] using hn₀
    · simpa only [coe_eval₂RingHom,eval_map] using hy
  · obtain ⟨y,hy⟩ := hβ.exists_dist_lt x hδ
    rw [dist_eq_norm] at hy
    refine Eventually.of_forall fun n => ⟨y,hy,fun q hq => ?_⟩
    by_cases hq' : q = 0
    · rw [hq',map_zero]
    exact (ht ⟨q,hq',hq⟩).elim

theorem subsequence (hβ : DenseRange β) (x : ℂ) (s : ℕ → A →+* K)
    (hs : ∀ a, Tendsto (fun n => β (s n a)) atTop (𝓝 (a:ℂ))) :
    ∃ (t : ℕ → ℕ) (y : ℕ → K), Tendsto t atTop atTop ∧ Tendsto (fun n => β (y n)) atTop (𝓝 x) ∧
      ∀ n q, project A x q = 0 → eval₂RingHom (s (t n)) (y n) q = 0 := by
  have h (n : ℕ) := ((eventually_ge_atTop n).and
    (extension_point β hβ x s hs (by positivity : 0 < 1/((n:ℝ)+1))
      (div_le_self zero_le_one (by simp)))).exists
  choose t ht y hy hh using h
  refine ⟨t,y,tendsto_atTop_mono ht tendsto_id,Metric.tendsto_nhds.mpr ?_,hh⟩
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_comm,dist_eq_norm]
  exact (hy n).trans hn
end Dense
end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

open Polynomial
namespace Dense
variable {K : Type u} [Field K] (β : K →+* ℂ) {A : Subring ℂ}

open Complex

theorem dense [IsAlgClosed K] : DenseRange β := by
  haveI := β.charZero
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) (by decide : 0 < 2)
  have hi : ∃ i, β i = I := by
    have he : (β c)^2 = I^2 := by rw [←map_pow,hc,map_neg,map_one,I_sq]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h|h
    · exact ⟨c,h⟩
    · exact ⟨-c,by rw [map_neg,h,neg_neg]⟩
  obtain ⟨i,hi⟩ := hi
  refine Metric.denseRange_iff.mpr fun x r hr => ?_
  obtain ⟨a,ha⟩ := Rat.denseRange_cast.exists_dist_lt x.re (half_pos hr)
  obtain ⟨b,hb⟩ := Rat.denseRange_cast.exists_dist_lt x.im (half_pos hr)
  refine ⟨a+b*i,?_⟩
  rw [dist_eq_norm,map_add,map_mul,hi,map_ratCast,map_ratCast]
  have he : x - (a + b*I) =
      ((x.re - a:ℝ) : ℂ) + ((x.im - b : ℝ) : ℂ) * I := by
    push_cast
    nth_rw 1 [←Complex.re_add_im x]
    ring
  rw [he]
  apply (norm_add_le _ _).trans_lt
  rw [norm_mul,Complex.norm_I,mul_one,norm_real,norm_real]
  rw [dist_eq_norm] at ha hb
  linarith

def Approx (A : Subring ℂ) := ∃ s : ℕ → A →+* K,
    ∀ a, Tendsto (fun n => β (s n a)) atTop (𝓝 (a:ℂ))

theorem origin : Approx β β.range := by
  let e := RingEquiv.ofBijective β.rangeRestrict
      (show Bijective β.rangeRestrict from
        ⟨fun _ _ h => β.injective (congrArg Subtype.val h),β.rangeRestrict_surjective⟩)
  refine ⟨fun _ => e.symm.toRingHom,fun a => ?_⟩
  have h : β (e.symm a) = a := congrArg Subtype.val (e.apply_symm_apply a)
  exact h ▸ tendsto_const_nhds

theorem extension [IsAlgClosed K] (h : Approx β A) (x : ℂ) :
    Approx β (project A x).range := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,y,ht,hy,hq⟩ := subsequence β (dense β) x s hs
  let F := (project A x).rangeRestrict
  have hf : Surjective F := RingHom.rangeRestrict_surjective _
  let G (n : ℕ) : Polynomial A →+* K := eval₂RingHom (s (t n)) (y n)
  have hk (n : ℕ) : RingHom.ker F ≤ RingHom.ker (G n) := by
    intro q h
    exact RingHom.mem_ker.mpr (hq n q (congrArg Subtype.val (RingHom.mem_ker.mp h)))
  let φ (n : ℕ) := F.liftOfSurjective hf ⟨G n,hk n⟩
  have he (n : ℕ) (q : Polynomial A) : φ n (F q) = G n q :=
    RingHom.liftOfRightInverse_comp_apply F (surjInv hf) (rightInverse_surjInv hf)
      ⟨G n,hk n⟩ q
  refine ⟨φ,fun a => ?_⟩
  obtain ⟨q,rfl⟩ := hf a
  simp only [he]
  have hv (n : ℕ) : β (G n q) = eval₂ (β.comp (s (t n))) (β (y n)) q := by
    unfold G
    rw [coe_eval₂RingHom,eval₂_eq_eval_map,←eval₂_at_apply,eval₂_map]
  simp only [hv]
  exact eval_limit _ A.subtype (fun a => (hs a).comp ht) _ hy q

theorem enough [IsAlgClosed K] (S : Finset ℂ) :
    ∃ A : Subring ℂ, Approx β A ∧ ∀ x ∈ S, x ∈ A := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,origin β,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨A,hA,h⟩ := ih
    refine ⟨_,extension β hA a,fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with e|e
    · subst x; exact ⟨Polynomial.X,by simp [project]⟩
    · exact ⟨C ⟨x,h x e⟩,by simp [project]⟩
end Dense
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Dense.enough
