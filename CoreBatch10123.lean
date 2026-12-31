import ChRegular
import PencilJacobiPair
import Mathlib.Data.Nat.Multiplicity
import CoreBatch00116


-- ChComparison
section


noncomputable section
namespace BUFM.Cheb
open NumberField Module
open scoped NumberField Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
universe u
variable {K : Type u} [Field K] [NumberField K]

open scoped nonZeroDivisors Topology
open Set Filter
variable {I J : Ideal (𝓞 K)}


universe v w
theorem compare_fibers {α : Type v} {β : Type w} (f : α → β) (n : ℕ)
    {a b : α → ℝ} {c : β → ℝ} (ha : Summable a) (hb : Summable b) (hc : Summable c)
    (hn : ∀ y, 0 ≤ c y)
    (hf : ∀ y, Finite ↥(f ⁻¹' {y}) ∧ Nat.card ↥(f ⁻¹' {y}) ≤ n)
    (h : ∀ x, a x ≤ c (f x) + b x) :
    ∑' x, a x ≤ n * (∑' y, c y) + ∑' x, b x := by
  rw [← sub_le_iff_le_add, ← ha.tsum_sub hb]
  have hs := (ha.sub hb).hasSum.tsum_fiberwise f
  apply hs.tsum_eq.symm.le.trans
  rw [← tsum_mul_left]
  apply hs.summable.tsum_le_tsum _ (hc.mul_left _)
  intro y
  letI : Finite ↥(f ⁻¹' {y}) := (hf y).1
  letI : Fintype ↥(f ⁻¹' {y}) := Fintype.ofFinite _
  rw [tsum_fintype]
  apply le_trans (b := ∑ _ : ↥(f ⁻¹' {y}), c y)
  · refine Finset.sum_le_sum fun x _ ↦ sub_le_iff_le_add.mpr ?_
    have he : f x.val = y := x.property
    simpa only [he] using h x.val
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hf y).2) (hn _)

theorem drop_exp {f g H : ℝ → ℂ} {B : ℝ}
    (hf : NonzeroLimit f) (hg : Limit g) (hh : ∃ c, Filter.Tendsto H (𝓝[>] 1) (𝓝 c))
    (h : ∀ᶠ s in 𝓝[>] (1:ℝ), ‖f s‖ ≤ Real.exp B * ‖g s‖ * ‖H s‖) :
    NonzeroLimit g := by
  obtain ⟨x,hx,hf⟩ := hf
  obtain ⟨y,hg⟩ := hg
  obtain ⟨z,hh⟩ := hh
  refine ⟨y,?_,hg⟩
  have hle := le_of_tendsto_of_tendsto hf.norm
    ((hg.norm.const_mul (Real.exp B)).mul hh.norm) h
  intro he
  rw [he,norm_zero,mul_zero,zero_mul] at hle
  exact not_lt_of_ge hle (norm_pos_iff.mpr hx)

theorem NonzeroLimit.congr {f g : ℝ → ℂ} (h : NonzeroLimit f)
    (e : ∀ s, 1 < s → f s = g s) : NonzeroLimit g := by
  obtain ⟨c,hc,hl⟩ := h
  exact ⟨c,hc,hl.congr' (eventuallyEq_iff_exists_mem.mpr ⟨Ioi 1,self_mem_nhdsWithin,e⟩)⟩

theorem Limit.prod {ι : Type*} {t : Finset ι} {f : ι → ℝ → ℂ}
    (h : ∀ i ∈ t, Limit (f i)) : Limit (fun s ↦ ∏ i ∈ t, f i s) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1,by simp only [Finset.prod_empty]; exact tendsto_const_nhds⟩
  | @insert i t hi ih =>
    obtain ⟨c,hc⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨d,hd⟩ := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    exact ⟨_,(hc.mul hd).congr' (Eventually.of_forall (fun s ↦ (Finset.prod_insert hi).symm))⟩

end BUFM.Cheb
end


end


-- ChRationalResidue
section


noncomputable section
namespace BUFM.Cheb
open NumberField Module
open scoped NumberField Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
universe u
variable {K : Type u} [Field K] [NumberField K]

open scoped nonZeroDivisors Topology
open Set Filter
variable {I J : Ideal (𝓞 K)}


theorem residue_repr {v : Place K} (h : (Primes.norm v).Prime) (x : 𝓞 K) :
    ∃ n : ℤ, x - n ∈ pid v := by
  let A := 𝓞 K ⧸ pid v
  let F := AddSubgroup.zmultiples (1 : A)
  letI : Finite A := residue_finite (pid_prime v).ne_zero
  letI : Nontrivial A := Ideal.Quotient.nontrivial v.property.1.ne_top
  have e : F = ⊤ := by
    rcases (Nat.dvd_prime h).mp F.card_addSubgroup_dvd_card with he|he
    · have h₁ : (1:A) ∈ F := AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_zsmul _⟩
      rw [F.eq_bot_of_card_eq he] at h₁
      exact (one_ne_zero h₁).elim
    exact F.eq_top_of_card_eq he
  have h₀ : Ideal.Quotient.mk (pid v) x ∈ F := by rw [e];exact AddSubgroup.mem_top _
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h₀
  rw [zsmul_one] at hn
  exact ⟨n,Ideal.Quotient.eq.mp (by rw [map_intCast];exact hn.symm)⟩

theorem residue_fixed {v : Place K} (h : (Primes.norm v).Prime)
    (f : 𝓞 K →+* 𝓞 K) (hf : ∀ y ∈ pid v, f y ∈ pid v) (x : 𝓞 K) :
    f x - x ∈ pid v := by
  obtain ⟨n,hn⟩ := residue_repr h x
  have h' := hf _ hn
  rw [map_sub,map_intCast] at h'
  simpa only [sub_sub_sub_cancel_right] using (pid v).sub_mem h' hn

variable {L : Type u} [Field L] [NumberField L] [Algebra K L]

theorem moved_integer (g : L ≃ₐ[K] L) (hg : g ≠ 1) :
    ∃ x : 𝓞 L, RingOfIntegers.mapRingHom (g.restrictScalars ℚ) x - x ≠ 0 := by
  by_contra! h
  apply hg
  apply AlgEquiv.ext
  intro y
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  have e (x : 𝓞 L) : g (algebraMap (𝓞 L) L x) = algebraMap (𝓞 L) L x :=
    congrArg (fun z : 𝓞 L ↦ (z:L)) (sub_eq_zero.mp (h x))
  rw [map_div₀,e,e]
  rfl

theorem only_identity (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : ∀ᶠ w : Place L in cofinite,
    ∀ g : L ≃ₐ[K] L, (Primes.norm w).Prime →
    (∀ x ∈ pid w, RingOfIntegers.mapRingHom (g.restrictScalars ℚ) x ∈ pid w) → g = 1 := by
  rw [eventually_all]
  intro g
  by_cases he : g = 1
  · exact Eventually.of_forall fun _ _ _ ↦ he
  obtain ⟨x,hx⟩ := moved_integer g he
  filter_upwards [(finite_dvd (mt Ideal.span_singleton_eq_bot.mp hx)).compl_mem_cofinite]
    with w hw hp hf
  exact (hw (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr
    (residue_fixed hp _ hf x)))).elim

end BUFM.Cheb
end

end


-- ChNormChange
section


noncomputable section
namespace BUFM.Cheb
open NumberField Module
open scoped NumberField Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
universe u
variable {K : Type u} [Field K] [NumberField K]

open scoped nonZeroDivisors Topology
open Set Filter
variable {I J : Ideal (𝓞 K)}


variable {L : Type u} [Field L] [NumberField L] {v : Place K} {w : Place L}

theorem norm_mono (f : 𝓞 K →+* 𝓞 L)
    (h : ∀ x, x ∈ pid v ↔ f x ∈ pid w) : Primes.norm v ≤ Primes.norm w := by
  let φ := Ideal.Quotient.lift (pid v) ((Ideal.Quotient.mk (pid w)).comp f)
    (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ((h x).mp hx))
  have hf : Function.Injective φ := by
    intro a b he
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
    change Ideal.Quotient.mk (pid w) (f x) = Ideal.Quotient.mk (pid w) (f y) at he
    rw [Ideal.Quotient.eq,h,map_sub]
    exact Ideal.Quotient.eq.mp he
  haveI := residue_finite (pid_prime w).ne_zero
  have ht := Nat.card_le_card_of_injective φ hf
  exact ht

theorem norm_pow (K : Type u) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable fun v : Place K ↦ (Primes.norm v : ℝ) ^ (-s) := by
  have h := (zeta_sum K hs).comp_injective pid_inj
  simpa only [Function.comp_def,N_pid] using h

def pure (v : Place K) (s : ℝ) := (Primes.norm v : ℝ) ^ (-s)
theorem pure_nn (v : Place K) (s : ℝ) : 0 ≤ pure v s :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _
theorem pure_le (v : Place K) {s t : ℝ} (ht : t ≤ s) : pure v s ≤ pure v t :=
  Real.rpow_le_rpow_of_exponent_le (by rw [← N_pid]; exact (N_gt_one (pid_prime _)).le) (neg_le_neg ht)

theorem pure_down (h : Primes.norm v ≤ Primes.norm w) {s : ℝ} (hs : 1 < s) :
    pure w s ≤ pure v s :=
  Real.rpow_le_rpow_of_nonpos
    (show 0 < (Primes.norm v : ℝ) from (N_pid v) ▸ N_pos (pid_prime _).ne_zero)
    (by exact_mod_cast h) (by linarith)

theorem norm_outside (S : Finset (Place K)) {s : ℝ} (hs : 1 < s) :
    Summable fun v : outside S ↦ pure v.val s := by
  have h : Summable (fun v : Place K ↦ pure v s) := norm_pow K hs
  exact h.subtype {v | v ∉ S}

end BUFM.Cheb
end


end


-- ChCounting
section


noncomputable section
namespace BUFM.Cheb
open NumberField Module
open scoped NumberField Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
universe u
variable {K : Type u} [Field K] [NumberField K]

open scoped nonZeroDivisors Topology
open Set Filter
variable {I J : Ideal (𝓞 K)}

variable {L : Type u} [Field L] [NumberField L] {G : Type u} [Group G]
variable {S : Finset (Place K)} {T : Finset (Place L)} {g : outside S → G}

structure AboveMap (g : outside S → G) (T : Finset (Place L)) where
  down : outside T → outside S
  bound : ∀ v, Finite ↥(down ⁻¹' {v}) ∧ Nat.card ↥(down ⁻¹' {v}) ≤ Nat.card G
  mono : ∀ w, Primes.norm (down w).val ≤ Primes.norm w.val
  split : ∀ w, (Primes.norm w.val).Prime → g (down w) = 1

def firstSum (S : Finset (Place K)) (s : ℝ) := ∑' v : outside S, pure v.val s

def selected (g : outside S → G) (s : ℝ) (v : outside S) : ℝ :=
  if g v = 1 then pure v.val s else 0

def splitSum (g : outside S → G) (s : ℝ) := ∑' v, selected g s v

def high (v : Place K) : ℝ := if (Primes.norm v).Prime then 0 else pure v 1

def highSum (T : Finset (Place L)) : ℝ := ∑' w : outside T, high w.val

theorem selected_nn (g : outside S → G) (s : ℝ) (v : outside S) : 0 ≤ selected g s v := by
  unfold selected
  split
  · exact pure_nn _ _
  · rfl

theorem selected_summable (g : outside S → G) {s : ℝ} (hs : 1 < s) :
    Summable (selected g s) := by
  apply Summable.of_nonneg_of_le (selected_nn _ _) _ (norm_outside S hs)
  intro v
  unfold selected
  split
  · exact le_rfl
  · exact pure_nn _ _

theorem prime_bound (f : AboveMap g T) (h : Summable (high (K:=L))) {s : ℝ}
    (hs : 1 < s) :
    firstSum T s ≤ (Nat.card G : ℝ) * splitSum g s + highSum T := by
  apply compare_fibers f.down (Nat.card G) (norm_outside T hs)
    (show Summable fun w : outside T ↦ high w.val from h.subtype {w | w ∉ T})
    (selected_summable g hs) (selected_nn g s) f.bound
  intro w
  by_cases hp : (Primes.norm w.val).Prime
  · rw [high,if_pos hp, add_zero,selected,if_pos (f.split w hp)]
    exact pure_down (f.mono w) hs
  · rw [high,if_neg hp]
    exact (pure_le _ hs.le).trans (le_add_of_nonneg_left (selected_nn _ _ _))

end BUFM.Cheb
end

end


-- PencilJBasic
section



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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

variable {F : Type u} [Field F] [Fintype F] [CharP F p]

theorem choose_complete {n k : ℕ} (hk : k < p^n) :
    ((p^n - 1).choose k : F) ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : p ∣ (p^n).choose (k+1) :=
      (Fact.out : p.Prime).dvd_choose_pow (Nat.succ_ne_zero _) hk.ne
    have he := (CharP.cast_eq_zero_iff F p _).mpr h
    have h₀ : 0 < p^n := by omega
    have e := Nat.choose_succ_succ (p^n-1) k
    rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one,Nat.sub_add_cancel h₀] at e
    intro hz
    rw [e,Nat.cast_add,hz,add_zero] at he
    exact ih (by omega) he

theorem choose_digit {n r : ℕ} (hn : p ∣ n) (hr : r < p) :
    ((n+r).choose r : F) ≠ 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e : (n+r).choose r * (n+r+1) = (n+r+1).choose (r+1) * (r+1) := by
      rw [←Nat.choose_symm (show r ≤ n+r by omega),Nat.add_sub_cancel,
        Nat.choose_mul_succ_eq,←Nat.choose_symm (show n ≤ n+r+1 by omega),
        show n+r+1-n = r+1 by omega]
    have ht := congrArg (Nat.cast : ℕ → F) e
    simp only [Nat.cast_mul] at ht
    have hx : ((n+r+1:ℕ):F) ≠ 0 := by
      rw [Nat.add_assoc,Nat.cast_add,(CharP.cast_eq_zero_iff F p _).mpr hn,zero_add]
      exact mt (CharP.cast_eq_zero_iff F p _).mp (Nat.not_dvd_of_pos_of_lt (by omega) hr)
    intro hz
    rw [← Nat.add_assoc] at hz
    rw [hz,zero_mul] at ht
    exact mul_ne_zero (ih (by omega)) hx ht

theorem choose_nocarry {n a r : ℕ} (ha : p ∣ a) (hr : r < p) (h : a+r < p^n) :
    ((p^n-1-r).choose a : F) ≠ 0 := by
  have e := Nat.choose_mul (show a+r ≤ p^n-1 by omega) (show r ≤ a+r by omega)
  rw [Nat.add_sub_cancel] at e
  have ht := congrArg (Nat.cast : ℕ → F) e
  intro hz
  simp only [Nat.cast_mul,hz,mul_zero] at ht
  exact mul_ne_zero (choose_complete h) (choose_digit ha hr) ht

end General
end Jacobi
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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]
variable {F : Type u} [Field F] [Fintype F] {q : ℕ} (hq : Fintype.card F = q)
include hq
theorem power_sum {k : ℕ} (hk : 0 < k) (h : k < 2*(q-1)) :
    (∑ x : F, x ^ k) = if k = q-1 then -1 else 0 := by
  have hp : 1 < q := by rw [← hq]; exact Fintype.one_lt_card
  rcases lt_trichotomy k (q-1) with hl|hl|hl
  · rw [if_neg hl.ne]
    exact FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [hq]; exact hl)
  · rw [if_pos hl,hl]
    have hs (x : F) : x^(q-1) = (1 : F) - (if x = 0 then 1 else 0) := by
      by_cases hx : x = 0
      · rw [hx,if_pos rfl,zero_pow (by omega),sub_self]
      rw [if_neg hx, sub_zero]
      simpa only [hq] using FiniteField.pow_card_sub_one_eq_one x hx
    simp_rw [hs]
    simp [sum_sub_distrib,←hq,FiniteField.cast_card_eq_zero]
  rw [if_neg hl.ne']
  have hs (x : F) : x^k = x^(k-(q-1)) := by
    by_cases hx : x = 0
    · rw [hx,zero_pow hk.ne',zero_pow (by omega)]
    have hv : x^(q-1)=1 := by
      simpa only [hq] using FiniteField.pow_card_sub_one_eq_one x hx
    conv_lhs => rw [← Nat.sub_add_cancel hl.le, pow_add,hv,mul_one]
  simp_rw [hs]
  exact FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [hq]; omega)

theorem jacobi_nonzero {a b : ℕ} (ha : 0 < a) (ha' : a < q-1) (hb : b < q-1)
    (h : q-1 ≤ a+b) (hc : (b.choose (q-1-a) : F) ≠ 0) : (∑ x : F, x^a * (1-x)^b) ≠ 0 := by
  have he (x : F) :
      x^a * (1-x)^b = ∑ k ∈ range (b+1),
        ((-1:F)^k * (b.choose k : F)) * x^(a+k) := by
    rw [sub_eq_add_neg,add_comm (1:F),add_pow,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [one_pow,← neg_one_mul x,mul_pow,pow_add]
    ring
  let f := fun k ↦ (-1:F)^k * (b.choose k : F)
  have hz : (∑ x : F, x^a * (1-x)^b) =
      ∑ k ∈ range (b+1), f k * (∑ x : F, x^(a+k)) := by
    simp_rw [he]
    rw [sum_comm]
    simp only [f,mul_sum]
  rw [hz,sum_eq_single_of_mem (q-1-a) (mem_range.mpr (by omega))]
  · rw [power_sum hq (by omega) (by omega),if_pos (by omega)]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      hc) (neg_ne_zero.mpr one_ne_zero)
  intro k hk hk'
  rw [Finset.mem_range] at hk
  rw [power_sum hq (by omega) (by omega),if_neg (by omega),mul_zero]



theorem binary [CharP F p] {n a b : ℕ} (he : q = p^n)
    (ha : 0 < a) (hb : 0 < b) (hd : p ∣ a ∨ a+b < p)
    (hb' : b < p) (h : a+b < q-1) :
    (∑ x : F, x^(q-1-a) * (1-x)^(q-1-b)) ≠ 0 := by
  apply jacobi_nonzero hq (by omega) (by omega) (by omega) (by omega)
  rw [show q-1-(q-1-a)=a by omega]
  rw [he] at h ⊢
  rcases hd with hd|hd
  · exact choose_nocarry hd hb' (by omega)
  · have e := Nat.choose_mul (show a+b ≤ p^n-1 by omega) (show b ≤ a+b by omega)
    rw [Nat.add_sub_cancel] at e
    have ht := congrArg (Nat.cast : ℕ → F) e
    intro hz
    simp only [Nat.cast_mul,hz,mul_zero] at ht
    have ht' : ((a+b).choose b : F) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff F p]
      exact mt (CharP.cast_eq_zero_iff (ZMod p) p _).mpr (binomial_nonzero hd (by omega))
    exact mul_ne_zero (choose_complete (n:=n) (p:=p) (k:=a+b) (by omega)) ht' ht

end General
end Jacobi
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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

variable {F : Type u} [Field F] [Fintype F]
  {E : Type v} [Field E] [CharZero E] {ψ φ : AddChar F E} {χ : MulChar F E}

theorem additive_shift (hψ : ψ.IsPrimitive) (hφ : φ ≠ 1) :
    ∃ a : Fˣ, ψ.mulShift a.val = φ := by
  have he : (∑ a : F, ∑ x, (ψ.mulShift a * φ⁻¹) x) = (Fintype.card F : E) := by
    rw [sum_comm]
    simp only [AddChar.mul_apply,AddChar.mulShift_apply,←sum_mul,
      AddChar.sum_mulShift _ hψ]
    rw [sum_eq_single 0]
    · simp
    · intro x _ h
      simp [h]
    · simp
  by_contra! h
  have hne (a : F) : ψ.mulShift a * φ⁻¹ ≠ 1 := by
    rw [Ne,mul_inv_eq_one]
    by_cases ha : a = 0
    · rw [ha,AddChar.mulShift_zero]
      exact Ne.symm hφ
    · exact h (Units.mk0 a ha)
  have hz : (Fintype.card F : E) = 0 := by
    rw [←he]
    exact Finset.sum_eq_zero (fun a _ => AddChar.sum_eq_zero_of_ne_one (hne a))
  exact (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') hz

theorem frobenius_shift [CharP F p] (hψ : ψ.IsPrimitive) :
    ∃ a : Fˣ, ∀ x : F, ψ (a.val * x) = ψ (x^p) := by
  let φ := ψ.compAddMonoidHom (frobeniusEquiv F p).toAddMonoidHom
  have hh : φ ≠ 1 := by
    intro h
    apply hψ one_ne_zero
    apply AddChar.ext
    intro x
    rw [AddChar.mulShift_apply,one_mul,AddChar.one_apply]
    obtain ⟨y,rfl⟩ := (frobeniusEquiv F p).surjective x
    exact DFunLike.congr_fun h y
  obtain ⟨a,ha⟩ := additive_shift hψ hh
  exact ⟨a,fun x => DFunLike.congr_fun ha x⟩

theorem gauss_shift [CharP F p] (hψ : ψ.IsPrimitive) (χ : MulChar F E) :
    ∃ a : Fˣ, gaussSum (χ^p) ψ = (χ^p) a.val * gaussSum χ ψ := by
  obtain ⟨a,ha⟩ := frobenius_shift (p:=p) hψ
  refine ⟨a,?_⟩
  have he : gaussSum (χ^p) (ψ.mulShift a.val) = gaussSum χ ψ := by
    apply Fintype.sum_equiv (frobeniusEquiv F p).toEquiv
    intro x
    change (χ^p) x * ψ (a.val*x) = χ (x^p) * ψ (x^p)
    rw [MulChar.pow_apply' _ (Fact.out : p.Prime).ne_zero,ha,map_pow χ]
  rw [←he,gaussSum_mulShift]

end General
end Jacobi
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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

variable {F : Type u} [Field F] [Fintype F]
  {E : Type v} [Field E] [CharZero E] {ψ φ : AddChar F E} {χ : MulChar F E}

variable {R : Type w} [CommRing R]
variable {k : Type*} [Field k]

structure Teich (f : R →+* E) (r : R →+* k) (ι : F →+* k) (χ : MulChar F E) : Prop where
  mono : Injective f
  lift : ∀ x : F, ∃ c, f c = χ x ∧ r c = ι (x⁻¹)

structure Order (f : R →+* E) (r : R →+* k) (V : E → ℤ) : Prop where
  mul : ∀ {a b : E}, a ≠ 0 → b ≠ 0 → V (a*b) = V a + V b
  unit : ∀ {c}, r c ≠ 0 → V (f c) = 0

variable {f : R →+* E} {r : R →+* k} {ι : F →+* k} {V : E → ℤ}
  (t : Teich f r ι χ) (v : Order f r V)

include t in
theorem Teich.not_one {a : ℕ} (ha : 0 < a) (hb : a < Fintype.card F - 1) : χ^a ≠ 1 := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Fˣ)
  rw [Nat.card_units,Nat.card_eq_fintype_card] at hx
  obtain ⟨c,hc,hr⟩ := t.lift x.val
  intro he
  have he' : c^a = 1 := by
    apply t.mono
    rw [map_pow f,hc,map_one f,←MulChar.pow_apply' _ ha.ne',he,MulChar.one_apply x.isUnit]
  have ht : (x.val⁻¹)^a = 1 := ι.injective (by
    rw [map_pow ι,←hr,←map_pow r,he',map_one,map_one])
  rw [inv_pow,inv_eq_one] at ht
  have h₁ : x^a = 1 := Units.ext ht
  exact Nat.not_dvd_of_pos_of_lt ha hb (hx ▸ orderOf_dvd_of_pow_eq_one h₁)

include t in
theorem Teich.digit {a : ℕ} (ha : 0 < a) (hb : a < Fintype.card F - 1) (x : F) :
    ∃ c, f c = (χ^a) x ∧ r c = ι (x^(Fintype.card F - 1 - a)) := by
  obtain ⟨c,hc,hr⟩ := t.lift x
  refine ⟨c^a,by rw [map_pow f,hc,MulChar.pow_apply' _ ha.ne'],?_⟩
  rw [map_pow r,hr,←map_pow ι]
  apply congrArg ι
  by_cases hx : x = 0
  · rw [hx,inv_zero,zero_pow ha.ne',zero_pow (by omega)]
  · apply mul_right_cancel₀ (pow_ne_zero a hx)
    rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero a hx),←pow_add,Nat.sub_add_cancel hb.le,
      FiniteField.pow_card_sub_one_eq_one x hx]

include v in
theorem Order.one : V 1 = 0 := by simpa using v.unit (c:=1) (by simp)

include v in
theorem Order.pow {x : E} (h : x ≠ 0) (a : ℕ) : V (x^a) = a * V x := by
  induction a with
  | zero => rw [pow_zero,v.one,Nat.cast_zero,zero_mul]
  | succ a ih =>
    rw [pow_succ,v.mul (pow_ne_zero _ h) h,ih,Nat.cast_add_one,add_mul,one_mul]

include v in
theorem Order.val_unit (χ : MulChar F E) (x : Fˣ) : V (χ x.val) = 0 := by
  have ht : χ x.val ^ Fintype.card Fˣ = 1 := by
    rw [← map_pow χ,←Units.val_pow_eq_pow_val,pow_card_eq_one,Units.val_one,map_one]
  have he := v.pow (isUnit_iff_ne_zero.mp (x.isUnit.map χ)) (Fintype.card Fˣ)
  rw [ht,v.one] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

end General
end Jacobi
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Jacobi.General.binary
#print axioms BUFM.PoleProof.Jacobi.General.gauss_shift

end


-- PencilJStickelberger
section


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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

variable {F : Type u} [Field F] [Fintype F]
  {E : Type v} [Field E] [CharZero E] {ψ φ : AddChar F E} {χ : MulChar F E}

variable {R : Type w} [CommRing R]
variable {k : Type*} [Field k]

variable {f : R →+* E} {r : R →+* k} {ι : F →+* k} {V : E → ℤ}
    [CharP F p] (t : Teich f r ι χ) (v : Order f r V) (hψ : ψ.IsPrimitive)

variable {a b : ℕ}

include t v in
theorem unit_order (ha : 0 < a) (hb : 0 < b)
    (hd : p ∣ a ∨ a+b < p) (hb' : b < p) (h : a+b < Fintype.card F-1) :
    pairSum (χ^a) (χ^b) ≠ 0 ∧ V (pairSum (χ^a) (χ^b)) = 0 := by
  obtain ⟨n,-,he⟩ := FiniteField.card F p
  choose c hc hr using t.digit ha (by omega)
  choose d hd' hr' using t.digit hb (by omega)
  let S := ∑ x, c x * d (1-x)
  have hS : f S = pairSum (χ^a) (χ^b) := by
    simp only [S,pairSum,map_sum,map_mul,hc,hd']
  have h₁ : r S ≠ 0 := by
    have hh := binary (F:=F) rfl he ha hb hd hb' h
    have hu := (map_ne_zero_iff ι ι.injective).mpr hh
    simpa only [S,map_sum,map_mul,hr,hr'] using hu
  rw [←hS]
  exact ⟨(map_ne_zero_iff f t.mono).mpr (fun e => h₁ (by rw [e,map_zero])),v.unit h₁⟩

include t hψ in
theorem gauss_ne (ha : 0 < a) (hb : a < Fintype.card F-1) :
    gaussSum (χ^a) ψ ≠ 0 :=
  gaussSum_ne_zero_of_nontrivial (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    (t.not_one ha hb) hψ

include t v hψ in
theorem add_step (ha : 0 < a) (hb : 0 < b)
    (hd : p ∣ a ∨ a+b < p) (hb' : b < p) (h : a+b < Fintype.card F-1) :
    V (gaussSum (χ^(a+b)) ψ) = V (gaussSum (χ^a) ψ) + V (gaussSum (χ^b) ψ) := by
  have hne : χ^a * χ^b ≠ 1 := by rw [←pow_add]; exact t.not_one (by omega) h
  have hs := gauss_pair hne ψ
  rw [←pow_add] at hs
  obtain ⟨hu,hv⟩ := unit_order t v ha hb hd hb' h
  have he := congrArg V hs
  rw [v.mul (gauss_ne t hψ ha (by omega)) (gauss_ne t hψ hb (by omega)),
    v.mul (gauss_ne t hψ (by omega) h) hu,hv,add_zero] at he
  exact he.symm

include t v hψ in
theorem rotate (ha : 0 < a) (hb : a < Fintype.card F-1) :
    V (gaussSum (χ^(p*a)) ψ) = V (gaussSum (χ^a) ψ) := by
  obtain ⟨x,hx⟩ := gauss_shift (p:=p) hψ (χ^a)
  rw [Nat.mul_comm,pow_mul,hx,v.mul (isUnit_iff_ne_zero.mp (x.isUnit.map _))
    (gauss_ne t hψ ha hb),v.val_unit,zero_add]

end General
end Jacobi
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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

variable {F : Type u} [Field F] [Fintype F]
  {E : Type v} [Field E] [CharZero E] {ψ φ : AddChar F E} {χ : MulChar F E}

variable {R : Type w} [CommRing R]
variable {k : Type*} [Field k]

variable {f : R →+* E} {r : R →+* k} {ι : F →+* k} {V : E → ℤ}
    [CharP F p] (t : Teich f r ι χ) (v : Order f r V) (hψ : ψ.IsPrimitive)

variable {a b : ℕ}

include t v hψ in
theorem small (ha : 0 < a) (hb : a < Fintype.card F-1) (hp : a < p) :
    V (gaussSum (χ^a) ψ) = (a:ℤ) * V (gaussSum χ ψ) := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h : a = 0
    · simp [h]
    rw [add_step t v hψ (by omega) (by omega) (Or.inr hp) (Fact.out : p.Prime).one_lt hb,
      ih (by omega) (by omega) (by omega),pow_one,Nat.cast_add_one,add_mul,one_mul]

include t v hψ in
theorem digits (ha : 0 < a) (hb : a < Fintype.card F-1) :
    V (gaussSum (χ^a) ψ) = ((Nat.digits p a).sum:ℤ) * V (gaussSum χ ψ) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    have hp := (Fact.out : p.Prime).one_lt
    by_cases hl : a < p
    · rw [small t v hψ ha hb hl,Nat.digits_of_lt p a ha.ne' hl]
      simp
    have hl' := Nat.div_lt_self ha hp
    have hr := Nat.mod_lt a (zero_lt_one.trans hp)
    have hg : 0 < a/p := Nat.div_pos (by omega) (by omega)
    have he : p * (a/p) + a%p = a := Nat.div_add_mod a p
    have hs := ih _ hl' hg (hl'.trans hb)
    have hf : V (gaussSum (χ^(p*(a/p))) ψ) =
        ((Nat.digits p (a/p)).sum:ℤ) * V (gaussSum χ ψ) :=
      (rotate t v hψ hg (hl'.trans hb)).trans hs
    rw [Nat.digits_eq_cons_digits_div hp ha.ne',List.sum_cons,Nat.cast_add,add_mul]
    by_cases h₀ : a%p = 0
    · rw [h₀,add_zero] at he
      rw [he] at hf
      rw [h₀,Nat.cast_zero,zero_mul,zero_add,hf]
    have hx := add_step t v hψ (Nat.mul_pos (zero_lt_one.trans hp) hg) (Nat.pos_of_ne_zero h₀)
      (Or.inl (dvd_mul_right _ _)) hr (by omega)
    rw [he,hf,small t v hψ (Nat.pos_of_ne_zero h₀) (by omega) hr] at hx
    exact hx.trans (add_comm _ _)

theorem cycle (F : Type u) [Field F] [Fintype F] (χ : MulChar F E) :
    χ ^ (Fintype.card F-1) = 1 := by
  apply MulChar.eq_one_iff.mpr
  intro x
  rw [MulChar.pow_apply' _ (by have := Fintype.one_lt_card (α:=F);omega),←map_pow χ,
    FiniteField.pow_card_sub_one_eq_one x.val x.ne_zero,map_one]

include t v hψ in
theorem opposite_order (ha : 0 < a) (hb : a < Fintype.card F-1) :
    V (gaussSum (χ^a) ψ) + V (gaussSum (χ^(Fintype.card F-1-a)) ψ) =
      V (Fintype.card F:E) := by
  have he : χ^(Fintype.card F-1-a) = (χ^a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_add,Nat.sub_add_cancel hb.le,cycle]
  have hneq : gaussSum (χ^a)⁻¹ ψ⁻¹ ≠ 0 :=
    right_ne_zero_of_mul (by
      rw [gaussSum_mul_gaussSum_eq_card (t.not_one ha hb) hψ]
      exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have hv : V ((χ^a)⁻¹ (-1)) = 0 := v.val_unit (χ^a)⁻¹ (-1:Fˣ)
  rw [he,←mul_gaussSum_inv_eq_gaussSum (χ^a)⁻¹ ψ,
    v.mul (isUnit_iff_ne_zero.mp (isUnit_neg_one.map _)) hneq,
    hv,zero_add,
    ←v.mul (gauss_ne t hψ ha hb) hneq,gaussSum_mul_gaussSum_eq_card (t.not_one ha hb) hψ]

end General
end Jacobi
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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

variable {F : Type u} [Field F] [Fintype F]
  {E : Type v} [Field E] [CharZero E] {ψ φ : AddChar F E} {χ : MulChar F E}

variable {R : Type w} [CommRing R]
variable {k : Type*} [Field k]

variable {f : R →+* E} {r : R →+* k} {ι : F →+* k} {V : E → ℤ}
    [CharP F p] (t : Teich f r ι χ) (v : Order f r V) (hψ : ψ.IsPrimitive)

variable {a b : ℕ}

theorem full_digits (p n : ℕ) [Fact p.Prime] :
    (Nat.digits p (p^n-1)).sum = n*(p-1) := by
  have hp := (Fact.out : p.Prime).one_lt
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : 0 < p^n := pow_pos (by omega) _
    have e : p^(n+1)-1 = p-1+p*(p^n-1) := by
      rw [pow_succ',Nat.mul_sub,mul_one]
      have h : p ≤ p*p^n := Nat.le_mul_of_pos_right _ ha
      omega
    rw [e,Nat.digits_add _ hp _ _ (by omega) (Or.inl (by omega)),List.sum_cons,ih,
      Nat.succ_mul,add_comm]

theorem previous_digits {n : ℕ} (h : 2 < p^n) :
    (Nat.digits p (p^n-2)).sum + 1 = n*(p-1) := by
  have hp := (Fact.out : p.Prime).one_lt
  cases n with
  | zero => simp at h
  | succ n =>
    have ha : 0 < p^n := pow_pos (by omega) _
    have e : p^(n+1)-2 = p-2+p*(p^n-1) := by
      rw [pow_succ',Nat.mul_sub,mul_one]
      have h : p ≤ p*p^n := Nat.le_mul_of_pos_right _ ha
      omega
    have hn : p-2 ≠ 0 ∨ p^n-1 ≠ 0 := by
      by_contra! hx
      rw [hx.1,hx.2,mul_zero,add_zero] at e
      omega
    rw [e,Nat.digits_add _ hp _ _ (by omega) hn,List.sum_cons,full_digits,Nat.succ_mul]
    omega

include t v hψ in
theorem first_digit (hq : 2 < Fintype.card F) :
    (p-1:ℤ) * V (gaussSum χ ψ) = V (p:E) := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨n,-,he⟩ := FiniteField.card F p
  have hh := opposite_order t v hψ (a:=1) (by omega) (by omega)
  have hw := previous_digits (p:=p) (n:=n.val) (by omega)
  have hx : Fintype.card F-1-1 = p^n.val-2 := by omega
  rw [pow_one,digits (p:=p) t v hψ (by omega) (by omega),hx,he,Nat.cast_pow,
    v.pow (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)] at hh
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R:=ℤ) |>.mpr n.prop.ne')
  have hu := congrArg (Nat.cast : ℕ → ℤ) hw
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 1 ≤ p by omega),Nat.cast_one] at hu
  erw [←mul_assoc,←hu,add_mul,one_mul,add_comm]
  exact hh

include t v hψ in
theorem stickelberger (ha : 0 < a) (hb : a < Fintype.card F-1) :
    (p-1:ℤ) * V (gaussSum (χ^a) ψ) = (Nat.digits p a).sum * V (p:E) := by
  rw [digits (p:=p) t v hψ ha hb,mul_left_comm,first_digit t v hψ (by omega)]

end General
end Jacobi
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Jacobi.General.stickelberger

end


-- PencilJGauss
section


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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

variable {n m t a : ℕ}

theorem digits_sum (h : a < p^n) :
    (Nat.digits p a).sum = ∑ j ∈ Finset.range n, a / p^j % p := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero] at h
    simp [show a = 0 by omega]
  | succ n ih =>
    by_cases ha : a = 0
    · simp [ha]
    have hp := (Fact.out : p.Prime).one_lt
    have h' : a/p < p^n := by rwa [Nat.div_lt_iff_lt_mul (by omega),←pow_succ]
    rw [Nat.digits_eq_cons_digits_div hp ha,List.sum_cons,ih h',sum_range_succ',
      pow_zero,Nat.div_one,add_comm]
    simp only [Nat.div_div_eq_div_mul,pow_succ']

theorem divide (ht : t < m) (he : m*a + t = t*p^n) {i : ℕ} (hi : i ≤ n) :
    t*p^(n-i)/m = a/p^i := by
  have hp := (Fact.out : p.Prime).pos
  have hA : (m*a+t)/m = a := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt ht,zero_add]
  have hB : (t*p^n)/p^i = t*p^(n-i) := by
    rw [Nat.mul_div_assoc _ (pow_dvd_pow p hi),Nat.pow_div hi hp]
  rw [←hB,Nat.div_div_eq_div_mul,mul_comm (p^i),←Nat.div_div_eq_div_mul,←he,hA]

theorem digit (ht : t < m) (he : m*a + t = t*p^n) {i : ℕ} (hi : i < n) :
    p * ((t*p^i)%m) = m*(a/p^(n-1-i)%p) + ((t*p^(i+1))%m) := by
  have hu : t*p^i/m = a/p^(n-i) := by
    simpa only [Nat.sub_sub_self hi.le] using divide ht he (show n-i ≤ n by omega)
  have hv : t*p^(i+1)/m = a/p^(n-1-i) := by
    have h := divide (p:=p) ht he (show n-1-i ≤ n by omega)
    rwa [show n-(n-1-i)=i+1 by omega] at h
  have h₁ := congrArg (fun x => p*x) (Nat.mod_add_div (t*p^i) m)
  have h₂ := Nat.mod_add_div (t*p^(i+1)) m
  have h₃ := congrArg (fun x => m*x) (Nat.mod_add_div (a/p^(n-1-i)) p)
  dsimp only at h₁ h₃
  rw [hu,mul_add,mul_left_comm p m,
    show p * (t*p^i) = t*p^(i+1) by rw [pow_succ',mul_left_comm]] at h₁
  rw [hv] at h₂
  rw [Nat.div_div_eq_div_mul,←pow_succ,show n-1-i+1=n-i by omega,mul_add] at h₃
  omega

end General
end Jacobi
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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

variable {n m t a : ℕ}

theorem rotate_weight (ht : t < m) (he : m*a + t = t*p^n) (ha : a < p^n) :
    m * (Nat.digits p a).sum = (p-1) * ∑ i ∈ Finset.range n, t*p^i%m := by
  let f i := t*p^i%m
  have h₀ : f n = f 0 := by
    rw [show f n = (a*m+t)%m by rw [mul_comm a m,he]]
    simp [f,mul_comm a m]
  have h₁ : (∑ i ∈ Finset.range n, f (i+1)) = ∑ i ∈ Finset.range n, f i := by
    have h := sum_range_succ f n
    rw [sum_range_succ',h₀] at h
    exact Nat.add_right_cancel h
  have hu := Finset.sum_congr (s₁:=Finset.range n) rfl
    (fun i hi => digit (p:=p) ht he (Finset.mem_range.mp hi))
  change (∑ i ∈ Finset.range n, p*f i) =
    ∑ i ∈ Finset.range n, (m*(a/p^(n-1-i)%p) + f (i+1)) at hu
  rw [sum_add_distrib,←mul_sum,←mul_sum,h₁,
    sum_range_reflect (fun i => a/p^i%p) n,←digits_sum ha] at hu
  rw [Nat.sub_mul,one_mul]
  exact (Nat.eq_sub_of_add_eq hu.symm)

end General
end Jacobi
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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

variable {F : Type u} [Field F] [Fintype F]
  {E : Type v} [Field E] [CharZero E] {ψ φ : AddChar F E} {χ : MulChar F E}

variable {R : Type w} [CommRing R]
variable {k : Type*} [Field k]

variable {f : R →+* E} {r : R →+* k} {ι : F →+* k} {V : E → ℤ}
    [CharP F p] (t : Teich f r ι χ) (v : Order f r V) (hψ : ψ.IsPrimitive)

variable {a b : ℕ}

variable {n m : ℕ} [NeZero m]

def weight (p n : ℕ) (x : ZMod m) : ℤ :=
  ∑ i ∈ Finset.range n, ((x * p^i).val : ℤ)

def exponent (q : ℕ) (x : ZMod m) : ℕ := (q-1)/m*x.val

theorem exponent_eq {q : ℕ} (hq : 1 < q) (hm : m ∣ q-1) (x : ZMod m) :
    m * exponent q x + x.val = x.val * q := by
  rw [exponent,←mul_assoc,Nat.mul_div_cancel' hm,mul_comm (q-1),
    ←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]

theorem exponent_nontrivial {q : ℕ} (hq : 1 < q) (hm : m ∣ q-1) {x : ZMod m} (hx : x ≠ 0) :
    0 < exponent q x ∧ exponent q x < q-1 := by
  have hd : 0 < (q-1)/m := Nat.div_pos (Nat.le_of_dvd (by omega) hm) (NeZero.pos m)
  unfold exponent
  refine ⟨Nat.mul_pos hd (Nat.pos_of_ne_zero fun h => hx (ZMod.val_injective m (by
    rw [h,ZMod.val_zero]))),?_⟩
  exact (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) hd).trans_eq (Nat.div_mul_cancel hm)

include t v hψ in
theorem formula (hq : Fintype.card F = p^n) (hm : m ∣ Fintype.card F-1)
    {x : ZMod m} (hx : x ≠ 0) :
    m * V (gaussSum (χ^(exponent (Fintype.card F) x)) ψ) = weight p n x * V (p:E) := by
  have hq' := Fintype.one_lt_card (α:=F)
  obtain ⟨ha,hb⟩ := exponent_nontrivial hq' hm hx
  have h₁ := stickelberger (p:=p) t v hψ ha hb
  have h₂ := rotate_weight (p:=p) (n:=n) (ZMod.val_lt x)
    (exponent_eq hq' hm x |>.trans (congrArg _ hq)) (by omega)
  have h₃ := congrArg (Nat.cast : ℕ → ℤ) h₂
  have hp := (Fact.out : p.Prime).one_lt
  simp only [Nat.cast_mul,Nat.cast_sum,Nat.cast_sub hp.le,Nat.cast_one] at h₃
  have he : weight p n x = ∑ i ∈ Finset.range n, ((x.val*p^i%m:ℕ):ℤ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((x * (p:ZMod m)^i).val:ℤ) = _
    have e := ZMod.val_natCast (n:=m) (x.val*p^i)
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_pow] at e
    exact congrArg _ e
  apply mul_left_cancel₀ (show (p:ℤ)-1 ≠ 0 by omega)
  rw [he,mul_left_comm,h₁,←mul_assoc,←mul_assoc,h₃]

end General
end Jacobi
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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

variable {F : Type u} [Field F] [Fintype F]
  {E : Type v} [Field E] [CharZero E] {ψ φ : AddChar F E} {χ : MulChar F E}

variable {R : Type w} [CommRing R]
variable {k : Type*} [Field k]

variable [IsDomain R] (f : R →+* E) (r : R →+* k) (ι : F →+* k)

theorem one_of_red {n : ℕ} (hn : (n:k) ≠ 0) {x : R} (hx : x^n = 1)
    (he : r x = 1) : x = 1 := by
  have hh : (∑ i ∈ Finset.range n, x^i) ≠ 0 := by
    intro h
    apply hn
    simpa only [map_sum,map_pow,he,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,map_zero]
      using congrArg r h
  have h := geom_sum_mul x n
  rw [hx,sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hh)

theorem roots_inj {n : ℕ} (hn : (n:k) ≠ 0) {x y : R} (hx : x^n = 1) (hy : y^n = 1)
    (he : r x = r y) : x = y := by
  have hp : n ≠ 0 := fun e => hn (e ▸ Nat.cast_zero)
  have hh : x*y^(n-1) = 1 := by
    apply one_of_red r hn
    · rw [mul_pow,hx,one_mul,←pow_mul,Nat.mul_comm,pow_mul,hy,one_pow]
    · rw [map_mul,he,←map_mul,←pow_succ',Nat.sub_add_cancel (Nat.pos_of_ne_zero hp),hy,map_one]
  calc x = x * y^n := by rw [hy,mul_one]
       _ = x * y^(n-1) * y := by
         rw [mul_assoc,←pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)]
       _ = y := by rw [hh,one_mul]

theorem prime_root {n : ℕ} (hn : (n:k) ≠ 0) {u : R} (hu : IsPrimitiveRoot u n) :
    IsPrimitiveRoot (r u) n := by
  refine ⟨by rw [←map_pow,hu.pow_eq_one,map_one],fun a ha => hu.dvd_of_pow_eq_one a ?_⟩
  apply one_of_red r hn
  · rw [←pow_mul,Nat.mul_comm,pow_mul,hu.pow_eq_one,one_pow]
  · rw [map_pow,ha]

theorem teichmuller (hf : Injective f) (hζ : ∃ ζ : R, IsPrimitiveRoot ζ (Fintype.card F-1)) :
    ∃ χ : MulChar F E, Teich f r ι χ := by
  let n := Fintype.card F-1
  have hn : (n:k) ≠ 0 := by
    have he : (Fintype.card F:k) = 0 := by
      simpa only [map_natCast,map_zero] using congrArg ι (FiniteField.cast_card_eq_zero F)
    rw [show n = _ from rfl,Nat.cast_sub Fintype.card_pos,Nat.cast_one,he,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  haveI : NeZero n := ⟨fun e => hn (by rw [e,Nat.cast_zero])⟩
  obtain ⟨ζ,hζ⟩ := hζ
  have hx (x : Fˣ) : ∃ y : R, y^n = 1 ∧ r y = ι (x.val⁻¹) := by
    have he : ι (x.val⁻¹)^n = 1 := by
      rw [←map_pow,inv_pow,FiniteField.pow_card_sub_one_eq_one x.val x.ne_zero,inv_one,map_one]
    obtain ⟨i,_,hi⟩ := (prime_root r hn hζ).eq_pow_of_pow_eq_one he
    exact ⟨ζ^i,by rw [←pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow],by rw [map_pow,hi]⟩
  choose y hy hy' using hx
  let c : Fˣ →* R := {
    toFun := y
    map_one' := one_of_red r hn (hy 1) (by rw [hy',Units.val_one,inv_one,map_one])
    map_mul' := fun x z => roots_inj r hn (hy (x*z))
      (by rw [mul_pow,hy,hy,one_mul]) (by
        rw [map_mul,hy',hy',hy',Units.val_mul,mul_inv,map_mul]) }
  let χ := MulChar.ofUnitHom (f.toMonoidHom.comp c).toHomUnits
  refine ⟨χ,hf,fun x => ?_⟩
  by_cases hx' : x = 0
  · exact ⟨0,by rw [hx',map_zero,MulChar.map_zero],by rw [hx',inv_zero,map_zero,map_zero]⟩
  let u := Units.mk0 x hx'
  refine ⟨y u,?_,hy' u⟩
  exact (MulChar.ofUnitHom_coe (f.toMonoidHom.comp c).toHomUnits u).symm

end General
end Jacobi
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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

variable {F : Type u} [Field F] [Fintype F]
  {E : Type v} [Field E] [CharZero E] {ψ φ : AddChar F E} {χ : MulChar F E}

variable {R : Type w} [CommRing R]
variable {k : Type*} [Field k]

variable {f : R →+* E} {r : R →+* k} {ι : F →+* k} {V : E → ℤ}
    [CharP F p] (t : Teich f r ι χ) (v : Order f r V) (hψ : ψ.IsPrimitive)

variable {a b : ℕ}

variable [IsDomain R] {φ₀ : MulChar F E} {m n : ℕ} [NeZero m]

def reduces (f : R →+* E) (r : R →+* k) (ι : F →+* k)
    (φ : MulChar F E) (x : ZMod m) : Prop :=
  ∀ u : Fˣ, ∃ c, f c = φ u.val ∧ r c = ι (u.val⁻¹ ^ exponent (Fintype.card F) x)

theorem root_on (φ : MulChar F E) (u : Fˣ) : φ u.val ^ (Fintype.card F-1) = 1 := by
  rw [←map_pow φ,FiniteField.pow_card_sub_one_eq_one _ u.ne_zero,map_one]

include t in
theorem reduces.eq {x : ZMod m} (h : reduces f r ι φ₀ x)
    (hm : m ∣ Fintype.card F-1) (hx : x ≠ 0) : φ₀ = χ^(exponent (Fintype.card F) x) := by
  have hn : ((Fintype.card F-1:ℕ):k) ≠ 0 := by
    have he : (Fintype.card F:k) = 0 := by
      simpa only [map_natCast,map_zero] using congrArg ι (FiniteField.cast_card_eq_zero F)
    rw [Nat.cast_sub Fintype.card_pos,Nat.cast_one,he,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨ha,-⟩ := exponent_nontrivial Fintype.one_lt_card hm hx
  apply MulChar.ext
  intro u
  obtain ⟨c,hc,hr⟩ := h u
  obtain ⟨d,hd,hs⟩ := t.lift u.val
  rw [←hc,MulChar.pow_apply' _ ha.ne',←hd,←map_pow f]
  apply congrArg f
  apply roots_inj r hn
  · apply t.mono
    rw [map_pow f,hc,root_on,map_one]
  · apply t.mono
    rw [←pow_mul,Nat.mul_comm,pow_mul,map_pow f,map_pow f,hd,root_on,one_pow,map_one]
  · rw [map_pow r,hs,hr,map_pow ι]

include v hψ in
theorem value (hf : Injective f) (hζ : ∃ ζ : R, IsPrimitiveRoot ζ (Fintype.card F-1))
    (hq : Fintype.card F = p^n) (hm : m ∣ Fintype.card F-1)
    {x : ZMod m} (hx : x ≠ 0) (h : reduces f r ι φ₀ x) :
    m * V (gaussSum φ₀ ψ) = weight p n x * V (p:E) := by
  obtain ⟨χ,t⟩ := teichmuller f r ι hf hζ
  rw [reduces.eq t h hm hx]
  exact formula t v hψ hq hm hx

end General
end Jacobi
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Jacobi.General.value

end


-- PencilJProduct
section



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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open BUFM.Dwork.Fermat
variable {m : ℕ} [NeZero m] {J : Type w} [Fintype J]
  {F : Type u} [Field F] [Fintype F] {E : Type u} [Field E]
  {s : J → ZMod m} {χ : AddChar (ZMod m) (MulChar F E)} {ψ : AddChar F E}

def at_sum {A : Type*} [CommRing A] (X : J → F → A) (b : F) : A :=
  ∑ x : J → F, if ∑ i, x i = b then ∏ i, X i (x i) else 0

def num {A : Type*} [CommRing A] (X : J → F → A) : A :=
  (-1:A)^Fintype.card J * (at_sum X 0 - at_sum X 1)

def jac (χ : AddChar (ZMod m) (MulChar F E)) (s : J → ZMod m) : E :=
  num (fun i => χ (s i)) / Fintype.card F

theorem at_nonzero (χ : AddChar (ZMod m) (MulChar F E)) (hs : ∑ i, s i = 0)
    {u : F} (hu : u ≠ 0) :
    at_sum (fun i => χ (s i)) u = at_sum (fun i => χ (s i)) 1 := by
  let a := Units.mk0 u hu
  have he : ∏ i, χ (s i) u = 1 := by
    change ∏ i, χ (s i) a = 1
    rw [← eval_product (fun i => χ (s i)),← sum_to_prod,hs,χ.map_zero_eq_one,MulChar.one_apply_coe]
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl J) (Equiv.mulLeft₀ u hu))
  intro x
  change (if ∑ i, x i = 1 then ∏ i, χ (s i) (x i) else 0) =
    (if ∑ i, u * x i = u then ∏ i, χ (s i) (u * x i) else 0)
  simp only [map_mul,prod_mul_distrib,he,one_mul,←mul_sum]
  have ht : u * ∑ i, x i = u ↔ ∑ i, x i = 1 := by
    rw [mul_eq_left₀ hu]
  rw [ht]

theorem sum_formula (χ : AddChar (ZMod m) (MulChar F E)) (s : J → ZMod m) (ψ : AddChar F E) :
    (∏ i,gaussSum (χ (s i)) ψ) = ∑ y, at_sum (fun i => χ (s i)) y * ψ y := by
  have hh := fourier_line (fun i => χ (s i)) ψ 1
  simp only [AddChar.mulShift_one,one_mul] at hh
  rw [hh]
  simp only [at_sum,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  simp only [Fintype.sum_ite_eq]

theorem frequency (χ : AddChar (ZMod m) (MulChar F E)) (hs : ∑ i, s i = 0)
    (hψ : ψ.IsPrimitive) :
    (∏ i,gaussSum (χ (s i)) ψ) =
      at_sum (fun i => χ (s i)) 0 - at_sum (fun i => χ (s i)) 1 := by
  let f := at_sum (fun i => χ (s i))
  have he : ψ ≠ 1 := by simpa only [AddChar.mulShift_one] using hψ one_ne_zero
  have hs' : ∑ y, f 1 * ψ y = 0 := by rw [←mul_sum,AddChar.sum_eq_zero_of_ne_one he,mul_zero]
  rw [sum_formula]
  change ∑ y, f y * ψ y = _
  rw [← sub_zero (∑ y, f y * ψ y),←hs',←sum_sub_distrib,
    sum_eq_single_of_mem 0 (mem_univ _),ψ.map_zero_eq_one,mul_one,mul_one]
  intro y _ hy
  exact sub_eq_zero.mpr (congrArg (· * ψ y) (at_nonzero χ hs hy))

end General
end Jacobi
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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open BUFM.Dwork.Fermat
variable {m : ℕ} [NeZero m] {J : Type w} [Fintype J]
  {F : Type u} [Field F] [Fintype F] {E : Type u} [Field E]
  {s : J → ZMod m} {χ : AddChar (ZMod m) (MulChar F E)} {ψ : AddChar F E}

theorem trivial (hψ : ψ.IsPrimitive) : gaussSum 1 ψ = -1 := by
  have he : ψ ≠ 1 := by simpa only [AddChar.mulShift_one] using hψ one_ne_zero
  have ht (x : F) : (1:MulChar F E) x * ψ x = ψ x - if x=0 then 1 else 0 := by
    by_cases hx : x = 0
    · rw [hx,MulChar.map_zero,ψ.map_zero_eq_one,if_pos rfl];simp
    · rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hx),one_mul,if_neg hx,sub_zero]
  simp only [gaussSum,ht,sum_sub_distrib,AddChar.sum_eq_zero_of_ne_one he]
  simp

theorem normalized (χ : AddChar (ZMod m) (MulChar F E)) (hψ : ψ.IsPrimitive)
    (a : ZMod m) : gauss χ ψ a = -gaussSum (χ a) ψ := by
  by_cases ha : a = 0
  · rw [ha,gauss,if_pos rfl,χ.map_zero_eq_one,trivial hψ,neg_neg]
  · rw [gauss,if_neg ha]

theorem numerator (χ : AddChar (ZMod m) (MulChar F E)) (hs : ∑ i, s i = 0)
    (hψ : ψ.IsPrimitive) :
    num (fun i => χ (s i)) = ∏ i, gauss χ ψ (s i) := by
  simp only [normalized χ hψ,prod_neg,card_univ,frequency χ hs hψ,num]

theorem quotient [CharZero E] (χ : AddChar (ZMod m) (MulChar F E)) (hs : ∑ i, s i = 0)
    (hψ : ψ.IsPrimitive) :
    jac χ s * Fintype.card F = ∏ i, gauss χ ψ (s i) := by
  rw [jac,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'),numerator χ hs hψ]

theorem map_num {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {X : J → F → A} {Y : J → F → B} (h : ∀ i x, f (X i x) = Y i x) :
    f (num X) = num Y := by
  simp only [num,at_sum,map_mul,map_pow,map_neg,map_one,map_sub,map_sum,map_prod,apply_ite,
    map_zero,h]

theorem map_jac {D : Type u} [Field D] (f : E →+* D) {m' : ℕ} [NeZero m']
    {η : AddChar (ZMod m') (MulChar F D)} {t : J → ZMod m'}
    (h : ∀ i x, f (χ (s i) x) = η (t i) x) :
    f (jac χ s) = jac η t := by
  rw [jac,jac,map_div₀,map_natCast,map_num f h]

theorem gauss_nz [CharZero E] (χ : AddChar (ZMod m) (MulChar F E))
    (hψ : ψ.IsPrimitive) (a : ZMod m) : gauss χ ψ a ≠ 0 := by
  rw [normalized χ hψ,neg_ne_zero]
  by_cases h : χ a = 1
  · rw [h,trivial hψ]
    exact neg_ne_zero.mpr one_ne_zero
  · exact gaussSum_ne_zero_of_nontrivial (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') h hψ

theorem jac_nz [CharZero E] (χ : AddChar (ZMod m) (MulChar F E)) (hs : ∑ i, s i = 0)
    (hψ : ψ.IsPrimitive) : jac χ s ≠ 0 := by
  rw [jac,numerator χ hs hψ]
  exact div_ne_zero (prod_ne_zero_iff.mpr fun _ _ => gauss_nz χ hψ _)
    (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

end General
end Jacobi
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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open BUFM.Dwork.Fermat
variable {m : ℕ} [NeZero m] {J : Type w} [Fintype J]
  {F : Type u} [Field F] [Fintype F] {E : Type u} [Field E]
  {s : J → ZMod m} {χ : AddChar (ZMod m) (MulChar F E)} {ψ : AddChar F E}

variable {R : Type v} [CommRing R] [IsDomain R] {k : Type*} [Field k]
    {f : R →+* E} {r : R →+* k} {ι : F →+* k}
    [CharZero E] {V : E → ℤ} (v : Order f r V)

def total (s : J → ZMod m) (a : ZMod m) : ℤ :=
  (∑ i, ((a*s i).val:ℤ)) - m

include v in
theorem Order.prod {I : Type*} [Fintype I] (x : I → E) (h : ∀ i, x i ≠ 0) :
    V (∏ i, x i) = ∑ i, V (x i) := by
  suffices ∀ A : Finset I, V (∏ i ∈ A,x i) = ∑ i ∈ A, V (x i) from this _
  intro A
  induction A using Finset.induction_on with
  | empty => simp [v.one]
  | insert i A hi ih =>
    rw [prod_insert hi,sum_insert hi,v.mul (h _) (prod_ne_zero_iff.mpr fun j _ => h j),ih]

include v in
theorem Order.neg {x : E} (h : x ≠ 0) : V (-x) = V x := by
  have ht := v.pow (neg_ne_zero.mpr (one_ne_zero : (1:E) ≠ 0)) 2
  rw [neg_one_sq,v.one] at ht
  rw [←neg_one_mul,v.mul (neg_ne_zero.mpr one_ne_zero) h]
  omega

include v in
theorem gauss_value [CharP F p] (hf : Injective f)
    (hζ : ∃ ζ : R, IsPrimitiveRoot ζ (Fintype.card F-1))
    (hψ : ψ.IsPrimitive) {n : ℕ} (hq : Fintype.card F = p^n) (hm : m ∣ Fintype.card F-1)
    (u : (ZMod m)ˣ) (h : ∀ a, reduces f r ι (χ a) (u.val*a)) (x : ZMod m) :
    m * V (gauss χ ψ x) = weight p n (u.val*x) * V (p:E) := by
  by_cases hx : x = 0
  · simp [gauss,hx,v.one,weight]
  have he := gauss_nz χ hψ x
  rw [normalized χ hψ,neg_ne_zero] at he
  rw [normalized χ hψ,v.neg he]
  exact value v hψ hf hζ hq hm (fun e =>
    hx ((u.isUnit.mul_right_inj).mp (by rw [mul_zero,e]))) (h x)

include v in
theorem jac_value [CharP F p] (hf : Injective f)
    (hζ : ∃ ζ : R, IsPrimitiveRoot ζ (Fintype.card F-1))
    (hψ : ψ.IsPrimitive) {n : ℕ} (hq : Fintype.card F = p^n) (hm : m ∣ Fintype.card F-1)
    (u : (ZMod m)ˣ) (h : ∀ a, reduces f r ι (χ a) (u.val*a)) (hs : ∑ i,s i = 0) :
    m * V (jac χ s) = (∑ j ∈ Finset.range n, total s (u.val*p^j)) * V (p:E) := by
  have he := congrArg V (quotient χ hs hψ)
  have hv : V (Fintype.card F:E) = n * V (p:E) := by
    rw [hq,Nat.cast_pow,v.pow (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]
  rw [v.mul (jac_nz χ hs hψ) (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'),hv,
    v.prod _ (fun i => gauss_nz χ hψ (s i))] at he
  have hh := congrArg (fun x : ℤ => m*x) he
  dsimp only at hh
  rw [mul_add,mul_sum] at hh
  simp only [gauss_value v hf hζ hψ hq hm u h,weight,←sum_mul] at hh
  rw [Finset.sum_comm] at hh
  simp only [total,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_mul]
  simp only [mul_right_comm u.val _ (p^_ : ZMod m)] at hh
  rw [mul_assoc (n:ℤ),mul_left_comm (n:ℤ) (m:ℤ)]
  exact eq_sub_of_add_eq hh

end General
end Jacobi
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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open BUFM.Dwork.Fermat
variable {m : ℕ} [NeZero m] {J : Type w} [Fintype J]
  {F : Type u} [Field F] [Fintype F] {E : Type u} [Field E]
  {s : J → ZMod m} {χ : AddChar (ZMod m) (MulChar F E)} {ψ : AddChar F E}

def count (s : J → ZMod m) : ℕ :=
  (Finset.univ.filter (fun i => s i ≠ 0)).card

theorem opposites [CharZero E] (hm : Odd m) (hc : Injective χ)
    (hψ : ψ.IsPrimitive) (hs : ∑ i,s i = 0) :
    jac χ s * jac χ (-s) * (Fintype.card F:E)^2 = (Fintype.card F:E)^(count s) := by
  rw [sq,mul_mul_mul_comm,quotient χ hs hψ,quotient χ (s:=-s)
    (by simp only [Pi.neg_apply,sum_neg_distrib,hs,neg_zero]) hψ,←prod_mul_distrib]
  have he (i : J) : gauss χ ψ (s i) * gauss χ ψ ((-s) i) =
      if s i ≠ 0 then (Fintype.card F:E) else 1 := by
    by_cases h : s i = 0
    · simp [gauss,h]
    · rw [if_pos h]
      exact opposite hc hm hψ _ h
  simp only [he,← Finset.prod_filter,prod_const,count]

theorem signed_root (χ : AddChar (ZMod m) (MulChar F E)) (a : ZMod m) (u : Fˣ) :
    χ a u.val ^ m = 1 := by
  have hh : (χ a)^m = 1 := by
    rw [←AddChar.map_nsmul_eq_pow,show m • a = 0 by simp [nsmul_eq_mul],χ.map_zero_eq_one]
  rw [←MulChar.pow_apply' _ (NeZero.ne m),hh,MulChar.one_apply_coe]

theorem invert (χ : AddChar (ZMod m) (MulChar F E)) (x : ZMod m) (a : Fˣ) :
    χ (-x) a.val = (χ x a.val)⁻¹ := by
  have h : χ x a.val * χ (-x) a.val = 1 := by
    rw [←MulChar.mul_apply,←χ.map_add_eq_mul,add_neg_cancel,χ.map_zero_eq_one,MulChar.one_apply_coe]
  exact eq_inv_of_mul_eq_one_right h

end General
end Jacobi
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Jacobi.General.jac_value
#print axioms BUFM.PoleProof.Jacobi.General.opposites

end


-- PencilJLinear
section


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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

variable {J : Type w} [Fintype J]
  {F : Type u} [Field F] [Fintype F] {A : Type v} [CommRing A]

def simple (x : F) : A := if x = 0 then 0 else 1

theorem linearize (x : J → A) (h : ∀ i j, (x i - 1)*(x j - 1) = 0) :
    ∏ i, x i = 1 + ∑ i, (x i - 1) := by
  suffices ∀ s : Finset J, ∏ i ∈ s, x i = 1 + ∑ i ∈ s, (x i - 1) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have he : (x i - 1)*(∑ j ∈ s, (x j - 1)) = 0 := by simp only [mul_sum,h,sum_const_zero]
    rw [prod_insert hi,sum_insert hi,ih]
    linear_combination he

def allowed (b : F) (x : J → F) : Prop := ∑ i,x i = b ∧ ∀ i, x i ≠ 0

theorem allowed_swap (b : F) (x : J → F) (e : Equiv.Perm J) :
    allowed b (x ∘ e) ↔ allowed b x := by
  simp only [allowed,Function.comp_apply,Equiv.sum_comp]
  exact and_congr_right' (e.forall_congr_right (q:=fun i => x i ≠ 0))

theorem total_swap (b : F) (c : F → A) (i j : J) :
    (∑ x : J → F, if allowed b x then c (x i) else 0) =
      (∑ x : J → F, if allowed b x then c (x j) else 0) := by
  let e := Equiv.swap i j
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl F))
  intro x
  change (if allowed b x then c (x i) else 0) =
    if allowed b (x ∘ e) then c (x (e j)) else 0
  rw [allowed_swap,show e j = i from Equiv.swap_apply_right i j]

theorem symmetric (b : F) (Y : J → F → A) (h : ∀ u : F, u ≠ 0 → ∑ i, Y i u = 0) :
    (∑ x : J → F, if allowed b x then ∑ i, Y i (x i) else 0) = 0 := by
  cases isEmpty_or_nonempty J with
  | inl => simp
  | inr hj =>
    let j := Classical.choice hj
    have he (x : J → F) (f : J → A) : (if allowed b x then ∑ i, f i else 0) =
        ∑ i, if allowed b x then f i else 0 := by simp only [sum_ite_irrel,sum_const_zero]
    simp_rw [he]
    rw [sum_comm]
    simp_rw [fun i => total_swap b (Y i) i j]
    rw [sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [←he]
    split
    · next hx => exact h _ (hx.2 j)
    · rfl

end General
end Jacobi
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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

variable {J : Type w} [Fintype J]
  {F : Type u} [Field F] [Fintype F] {A : Type v} [CommRing A]

variable (X : J → F → A)
    (h₀ : ∀ i, X i 0 = 0)
    (h₁ : ∀ (u : F), u ≠ 0 → ∏ i, X i u = 1)
    (h₂ : ∀ i j u v, u ≠ 0 → v ≠ 0 → (X i u - 1) * (X j v - 1) = 0)

include h₀ h₁ h₂ in
theorem same (b : F) : at_sum X b = at_sum (fun _ : J => simple) b := by
  let Y := fun i x => X i x - 1
  have hy (u : F) (hu : u ≠ 0) : ∑ i,Y i u = 0 := by
    have hh := linearize (fun i => X i u) (fun i j => h₂ i j _ _ hu hu)
    rw [h₁ u hu] at hh
    exact (add_eq_left.mp hh.symm)
  apply sub_eq_zero.mp
  unfold at_sum
  rw [←sum_sub_distrib]
  refine Eq.trans ?_ (symmetric b Y hy)
  apply sum_congr rfl
  intro x _
  by_cases hx : ∑ i, x i = b
  · rw [if_pos hx,if_pos hx]
    by_cases hu : ∀ i,x i ≠ 0
    · rw [if_pos (show allowed b x from ⟨hx,hu⟩),linearize (fun i => X i (x i))
        (fun i j => h₂ i j _ _ (hu i) (hu j))]
      simp only [simple,if_neg (hu _),prod_const_one,add_sub_cancel_left,Y]
    · push_neg at hu
      obtain ⟨i,hi⟩ := hu
      have hn : ¬ allowed b x := fun h => h.2 i hi
      rw [if_neg hn,prod_eq_zero (mem_univ i) (hi ▸ h₀ i),
        prod_eq_zero (mem_univ i) (by simp [hi,simple]),sub_zero]
  · rw [if_neg hx,if_neg hx,if_neg (fun e : allowed b x => hx e.1),sub_zero]

include h₀ h₁ h₂ in
theorem congruent : num X = num (fun _ : J => simple (F:=F) (A:=A)) := by
  rw [num,num,same X h₀ h₁ h₂,same X h₀ h₁ h₂]

end General
end Jacobi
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
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

variable {F : Type u} [Field F] [Fintype F] {E : Type u} [Field E]
    {R : Type v} [CommRing R] {A : Type*} [CommRing A]
    {J : Type w} [Fintype J]

theorem num_simple (f : R →+* E) (hf : Injective f)
    {ψ : AddChar F E} (hψ : ψ.IsPrimitive) :
    num (fun _ : J => simple (F:=F) (A:=R)) = 1 := by
  let χ : AddChar (ZMod 2) (MulChar F E) := 1
  let s : J → ZMod 2 := 0
  have hc (i : J) (x : F) : f (simple x) = χ (s i) x := by
    change f (simple x) = χ 0 x
    rw [χ.map_zero_eq_one]
    by_cases hx : x = 0
    · rw [hx,simple,if_pos rfl,map_zero,MulChar.map_zero]
    · rw [simple,if_neg hx,map_one,MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
  apply hf
  rw [map_num f hc,map_one,numerator χ (s:=s) (by simp [s]) hψ]
  simp [BUFM.Dwork.Fermat.gauss,s]

theorem num_reduction (f : R →+* E) (hf : Injective f)
    {ψ : AddChar F E} (hψ : ψ.IsPrimitive) (r : R →+* A)
    {X : J → F → R} (h₀ : ∀ i, X i 0 = 0)
    (h₁ : ∀ (u : F), u ≠ 0 → ∏ i, X i u = 1)
    (h₂ : ∀ i j u v, u ≠ 0 → v ≠ 0 → (r (X i u) - 1) * (r (X j v) - 1) = 0) :
    r (num X) = 1 := by
  rw [map_num r (Y:=fun i x => r (X i x)) (fun _ _ => rfl)]
  rw [congruent _ (fun i => by rw [h₀,map_zero]) (fun u hu => by rw [←map_prod,h₁ u hu,map_one]) h₂,
    ← map_num r (X:=fun (_:J) => simple (F:=F)) (fun i x => by by_cases hx : x = 0 <;> simp [simple,hx]),
    num_simple f hf hψ,map_one]

end General
end Jacobi
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Jacobi.General.num_reduction

end
