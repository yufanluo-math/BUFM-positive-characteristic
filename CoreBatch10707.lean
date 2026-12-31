import PencilCoordinates
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination


-- PencilHodgeColumn
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Finset Module Matrix
open scoped TensorProduct
namespace HodgeColumn
variable {K E W V I : Type u} [Field K] [Field E] [Algebra K E] [Fintype I] [Fintype W]
    [AddCommGroup V] [Module K V]
    (T : V ≃ₗ[K] (I → K)) (B : Basis I E (W → E))
    (M : Matrix W W E)
def period : (E ⊗[K] V) ≃ₗ[E] (W → E) :=
  (extend E T).trans B.equivFun.symm

theorem period_formula (v : V) :
    period T B (1 ⊗ₜ[K] v) = ∑ i, algebraMap K E (T v i) • B i := by
  simp only [period,LinearEquiv.trans_apply,Basis.equivFun_symm_apply,extend_tmul,mul_one]

theorem equivariant (d : Module.End K V) (a : I → K)
    (hd : ∀ v i, T (d v) i = a i * T v i)
    (hm : ∀ i, M *ᵥ B i = algebraMap K E (a i) • B i) (v : V) :
    M *ᵥ period T B (1 ⊗ₜ[K] v) = period T B (1 ⊗ₜ[K] d v) := by
  rw [period_formula,period_formula]
  change M.mulVecLin _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_smul,hm,hd,_root_.map_mul,smul_smul,mul_comm]

theorem tate (σ : E →+* E) (χ : ℤ → E) (w : I → ℤ)
    (hs : ∀ c, σ (algebraMap K E c) = algebraMap K E c)
    (hm : ∀ i, M *ᵥ (σ ∘ B i) = χ (w i) • B i)
    (d : ℤ → Module.End K V)
    (hd : ∀ j v i, T (d j v) i = if j = w i then T v i else 0)
    (j : ℤ) (v : V) :
    M *ᵥ (σ ∘ period T B (1 ⊗ₜ[K] d j v)) =
      χ j • period T B (1 ⊗ₜ[K] d j v) := by
  rw [period_formula]
  have hσ : σ ∘ (∑ i, algebraMap K E (T (d j v) i) • B i) =
      ∑ i, algebraMap K E (T (d j v) i) • (σ ∘ B i) := by
    funext l
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
      _root_.map_mul,hs]
  rw [hσ,Finset.smul_sum]
  change M.mulVecLin _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_smul,hm,hd]
  by_cases e : j = w i
  · rw [e,smul_comm]
  rw [if_neg e,_root_.map_zero,zero_smul,zero_smul,smul_zero]

end HodgeColumn
end BUFM.PoleProof
end

end


-- PencilTaylorBound
section





set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Finset Function Filter
open scoped Topology
namespace Taylor
variable {p m n k r : ℕ} [Fact p.Prime]
    {E : Type u} [NormedField E] [hn : NormedAlgebra ℚ_[p] E]

def rising {R : Type*} [CommRing R] (z : R) (n : ℕ) : R :=
  ∏ i ∈ Finset.range n, (z+i)

theorem rising_succ {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    rising z (n+1) = (z+n)*rising z n := by rw [rising,rising,prod_range_succ,mul_comm]

theorem rising_nat {R : Type*} [CommRing R] (a n : ℕ) :
    rising (a : R) n = a.ascFactorial n := by
  induction n with
  | zero => simp [rising]
  | succ n h => rw [rising_succ,h,Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add]

theorem map_rising {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) (n : ℕ) :
    f (rising a n) = rising (f a) n := by
  simp only [rising,map_prod,map_add,map_natCast]

theorem rising_padic (a : ℤ_[p]) (n : ℕ) :
    ‖rising a n‖ ≤ ‖(n.factorial : ℤ_[p])‖ := by
  refine PadicInt.denseRange_natCast.induction_on (p:=fun z : ℤ_[p] ↦ ‖rising z n‖ ≤ ‖(n.factorial : ℤ_[p])‖) a ?_ ?_
  · exact isClosed_le ((continuous_finset_prod (Finset.range n) (fun i _ ↦
      continuous_id.add (continuous_const (y:=(i : ℤ_[p]))))).norm) continuous_const
  intro b
  rw [rising_nat,Nat.ascFactorial_eq_factorial_mul_choose',Nat.cast_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)

include hn in
theorem norm_number (a : ℕ) : ‖(a:E)‖ ≤ 1 := by
  have h := PadicInt.norm_le_one (a:ℤ_[p])
  rw [PadicInt.norm_def,PadicInt.coe_natCast] at h
  rw [←map_natCast (algebraMap ℚ_[p] E),norm_algebraMap']
  exact h

include hn in
theorem norm_formula (a : ℕ) (ha : a ≠ 0) :
    ‖(a:E)‖ = (p:ℝ) ^ (-(padicValNat p a : ℤ)) := by
  rw [←map_natCast (algebraMap ℚ_[p] E),norm_algebraMap',Padic.norm_eq_zpow_neg_valuation
    (Nat.cast_ne_zero.mpr ha),Padic.valuation_natCast]

include hn in
theorem norm_rising (hm : ¬p ∣ m) (a n : ℕ) :
    ‖rising ((a:E)/m) n‖ ≤ ‖(n.factorial:E)‖ := by
  have h₀ : ‖(m : ℤ_[p])‖ = 1 := by
    rw [PadicInt.norm_def,PadicInt.coe_natCast,norm_formula (p:=p) _ (by intro e;exact hm (e ▸ dvd_zero _)),
      padicValNat.eq_zero_of_not_dvd hm,Int.ofNat_zero,neg_zero,zpow_zero]
  let u := (PadicInt.isUnit_iff.mpr h₀).unit
  let f : ℤ_[p] →+* ℚ_[p] := algebraMap _ _
  let b := (a:ℤ_[p]) * (u⁻¹).val
  have he : f b = (a:ℚ_[p])/m := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (show m ≠ 0 by intro h;exact hm (h ▸ dvd_zero _)))]
    rw [← map_natCast f,← map_mul]
    change f (_ * u.val) = _
    rw [show b * u.val = (a:ℤ_[p]) by unfold b;rw [mul_assoc,Units.inv_mul,mul_one],
      map_natCast]
  have h := rising_padic b n
  rw [PadicInt.norm_def,PadicInt.norm_def,PadicInt.coe_natCast] at h
  change ‖f (rising b n)‖ ≤ _ at h
  rw [map_rising,he] at h
  let g := algebraMap ℚ_[p] E
  rw [←norm_algebraMap' E (rising _ _),←norm_algebraMap' E (n.factorial:ℚ_[p]),
    map_rising,map_div₀,map_natCast,map_natCast,map_natCast] at h
  exact h

theorem quotient_bound (hr : r < m) (k : ℕ) {q : ℕ} (hq : 0 < q) :
    (m*k+r) / q ≤ m*(k/q) + m := by
  have h₁ : k+1 ≤ (k/q+1)*q := by
    rw [add_mul,one_mul]
    have ha := Nat.mod_lt k hq
    have hb := Nat.div_add_mod k q
    rw [mul_comm (k/q)] 
    omega
  have h₂ := Nat.mul_le_mul_left m h₁
  rw [←mul_assoc,mul_add,mul_one,mul_add,mul_one] at h₂
  rw [Nat.div_le_iff_le_mul hq]
  omega

theorem valuation_bound (hm : 0 < m) (hr : r < m) (k : ℕ) :
    padicValNat p (m*k+r).factorial ≤
      m * padicValNat p k.factorial + m * Nat.log p (m*k+r) := by
  have hn : k ≤ m*k+r := by
    have := Nat.mul_le_mul_right k (show 1 ≤ m from hm)
    simpa only [one_mul] using this.trans (Nat.le_add_right _ r)
  let d := Nat.log p (m*k+r)
  rw [padicValNat_factorial (show Nat.log p (m*k+r) < d+1 from Nat.lt_succ_self d),
    padicValNat_factorial (show Nat.log p k < d+1 from Nat.lt_succ_of_le (Nat.log_mono_right hn))]
  apply le_trans (Finset.sum_le_sum (g:=fun i ↦ m*(k / p^i) + m)
    (fun i _ ↦ quotient_bound hr _ (pow_pos (Fact.out : p.Prime).pos i)))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Nat.card_Ico,smul_eq_mul]
  simp [d,mul_comm]

include hn in
theorem norm_ratio (hm : 0 < m) (hr : r < m) (k : ℕ) :
    ‖(k.factorial:E)‖ ^ m / ‖((m*k+r).factorial:E)‖ ≤ ((m*k+r : ℕ)+1:ℝ)^m := by
  let d := Nat.log p (m*k+r)
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h : (p:ℝ)^d ≤ ((m*k+r : ℕ)+1:ℝ) := by
    have h₀ : p^d ≤ m*k+r+1 := calc
      _ ≤ p ^ Nat.log p (m*k+r+1) :=
        Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.log_mono_right (Nat.le_succ _))
      _ ≤ _ := Nat.pow_log_le_self _ (Nat.succ_ne_zero _)
    exact_mod_cast h₀
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h m)
  rw [norm_formula (p:=p) _ k.factorial_ne_zero,norm_formula (p:=p) _ (Nat.factorial_ne_zero _),
    ← zpow_natCast ((p:ℝ)^(_ : ℤ)) m,← zpow_mul,← zpow_sub₀ (by positivity : (p:ℝ) ≠ 0),
    ← pow_mul,← zpow_natCast]
  apply zpow_le_zpow_right₀ hp
  have H := valuation_bound (p:=p) hm hr k
  change padicValNat p (m*k+r).factorial ≤ m * padicValNat p k.factorial + m*d at H
  have e : ((padicValNat p (m*k+r).factorial):ℤ) ≤
      (m:ℤ) * (padicValNat p k.factorial) + m*d := by exact_mod_cast H
  push_cast
  linarith

def major (m : ℕ) (r : ℝ) (n : ℕ) := (n+1:ℝ)^m * r^n

theorem major_nonneg (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ major m r n := by
  unfold major
  positivity

theorem major_add (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (n k : ℕ) :
    major m r (n+k) ≤ major m r n * major m r k := by
  unfold major
  rw [pow_add,mul_mul_mul_comm _ _ (_ ^ m),← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  nlinarith [(show 0 ≤ (n:ℝ)*k from by positivity)]

theorem major_summable (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (h : r < 1) : Summable (major m r) := by
  by_cases e : r = 0
  · rw [e]
    exact summable_of_ne_finset_zero (s:={0}) fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn
      simp [major,zero_pow hn]
  have hr' : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr]
  have H := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one m hr')
  refine (H.mul_right r⁻¹).congr fun n ↦ ?_
  rw [major,Nat.cast_add,Nat.cast_one,pow_succ,mul_assoc,mul_assoc,mul_inv_cancel₀ e,mul_one]

variable [CompleteSpace E]

def binomial (f : ℕ → E) (x : ℕ × ℕ) : E :=
  (-1:E)^x.1 * ((x.1+x.2).choose x.1 : E) * f (x.1+x.2)

include hn in
theorem double_summable (m : ℕ) {r c : ℝ} (hr : 0 ≤ r) (h : r < 1) (hc : 0 ≤ c)
    {f : ℕ → E} (hf : ∀ n, ‖f n‖ ≤ c * major m r n) :
    Summable (binomial f) := by
  have hs := major_summable m hr h
  have h₀ : 0 ≤ major m r := fun n ↦ major_nonneg m hr n
  apply Summable.of_norm_bounded _ ((hs.mul_of_nonneg hs h₀ h₀).mul_left c)
  intro x
  rw [binomial,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_number (p:=p) _)).trans
    ((hf _).trans (mul_le_mul_of_nonneg_left (major_add m hr _ _) hc))

theorem anti_sum {f : ℕ × ℕ → E} (h : Summable f) :
    (∑' x, f x) = ∑' n, ∑ y ∈ Finset.antidiagonal n, f y := by
  conv_rhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype]
  rw [← sigmaAntidiagonalEquivProd.tsum_eq f]
  exact (Finset.sigmaAntidiagonalEquivProd.summable_iff.mpr h).tsum_sigma

theorem anti_binomial (f : ℕ → E) (n : ℕ) :
    (∑ y ∈ Finset.antidiagonal n, binomial f y) = (0:E)^n * f n := by
  rw [show (0:E) = -1+1 from (neg_add_cancel 1).symm,add_pow,Finset.sum_mul]
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k ↦ ((-1:E)^j * 1^k * (n.choose j:E)) * f n) n]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [binomial,mem_antidiagonal.mp hx,one_pow,mul_one]

include hn in
theorem double_cancel (m : ℕ) {r c : ℝ} (hr : 0 ≤ r) (h : r < 1) (hc : 0 ≤ c)
    {f : ℕ → E} (hf : ∀ n, ‖f n‖ ≤ c * major m r n) :
    (∑' j, ∑' k, binomial f (j,k)) = f 0 := by
  have hs := double_summable (p:=p) m hr h hc hf
  rw [← hs.tsum_prod,anti_sum hs]
  simp_rw [anti_binomial]
  rw [tsum_eq_single 0, pow_zero, one_mul]
  intro n hn
  rw [zero_pow hn,zero_mul]

end Taylor
end BUFM.PoleProof
end

#print axioms BUFM.PoleProof.Taylor.double_cancel
#print axioms BUFM.PoleProof.Taylor.norm_rising
#print axioms BUFM.PoleProof.Taylor.norm_ratio

end
