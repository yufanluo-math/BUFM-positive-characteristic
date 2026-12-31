import CoreBatch10040
import CoreBatch00576
import CoreBatch10459
import CoreBatch10354
import CoreBatch00330
import CoreBatch00198
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.SumPrimeReciprocals
import CoreBatch10086
import CoreBatch10398
import Mathlib.GroupTheory.Nilpotent


-- RedIKCountable
section




/-! # Schur's lemma from sigma-compactness of the local group -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Jacquet.Whittaker.GK
open Module LinearMap Filter Topology
open scoped Classical
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 410000
variable {F V G H : Type u} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [Group G] [Group H]
    {r : G →* Module.End F V} {v w : V}

open BUFM.PositiveBG FormTests
variable [TopologicalSpace G] [IsTopologicalGroup G] [SigmaCompactSpace G]

omit [CharZero F] in
theorem field_sigma [TopologicalSpace F] [ContinuousMul F]
    {O : Subring F} {π : F} (hn : π ≠ 0) (hO : IsCompact (O:Set F))
    (hc : ∀ x : F, ∃ m : ℕ, π^m*x ∈ O) : SigmaCompactSpace F := by
  let S (j : ℕ) := (fun x : F ↦ (π^j)⁻¹*x) '' (O:Set F)
  have he : (Set.univ : Set F) = ⋃ j, S j := by
    symm
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n,h⟩ := hc x
    exact Set.mem_iUnion.mpr ⟨n,π^n*x,h,inv_mul_cancel_left₀ (pow_ne_zero n hn) _⟩
  rw [← isSigmaCompact_univ_iff,he]
  exact isSigmaCompact_iUnion S fun j ↦
    (hO.image ((continuous_const (y:=(π^j)⁻¹)).mul continuous_id)).isSigmaCompact

theorem countable_orbit (smooth : ∀ x, ∀ᶠ g in 𝓝 (1:G), r g x = x) (v : V) :
    (Set.range (fun g ↦ r g v)).Countable := by
  apply locally_constant_countable
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have ht : Tendsto (fun x ↦ g⁻¹*x) (𝓝 g) (𝓝 1) := by
    simpa using ((continuous_const (y:=g⁻¹)).mul continuous_id).tendsto g
  filter_upwards [ht.eventually (smooth v)] with y hy
  change r (g⁻¹*y) v = v at hy
  exact (show r y v = r g (r (g⁻¹*y) v) by
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left]).trans (congrArg (r g) hy)

theorem irreducible_of_smooth [Uncountable F] [IsAlgClosed F] [Nontrivial V]
    (simple : ∀ M : Submodule F V, (∀ g, ∀ z ∈ M, r g z ∈ M) → M = ⊥ ∨ M = ⊤)
    (smooth : ∀ x, ∀ᶠ g in 𝓝 (1:G), r g x = x) : Irreducible r := by
  refine ⟨simple,?_,smooth⟩
  intro T hT
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  let S := Set.range (fun g ↦ r g v)
  have hs : Submodule.span F S = ⊤ := by
    refine (simple _ ?_).resolve_left ?_
    · intro g x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a,rfl⟩ := hy
        exact Submodule.subset_span ⟨g*a,by dsimp;rw [map_mul];rfl⟩
      | zero => rw [map_zero];exact zero_mem _
      | add x y _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [map_smul];exact Submodule.smul_mem _ c hx
    intro h
    have hm : v ∈ Submodule.span F S := Submodule.subset_span ⟨1,by dsimp;rw [map_one];rfl⟩
    rw [h,Submodule.mem_bot] at hm
    exact hv hm
  have small := CountableSchur.small_of_countable (F:=F) S (countable_orbit smooth v) hs
  obtain ⟨c,hc⟩ := CountableSchur.scalar T small (fun M hM ↦
    simple M fun g ↦ hM (r g) (LinearMap.ext (hT g)))
  exact ⟨c,fun z ↦ DFunLike.congr_fun hc z⟩


end BUFM.Jacquet.Whittaker.GK
end


end


-- ChebNorm
section





/-! # Prime norm estimates for the number field places used by BUFM

The summation by fibres adapts the argument of
GroundTheory.GlobalFields.TateThesis.DegreeOnePrimes.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 350000
set_option Elab.async false
noncomputable section
open scoped BigOperators Classical Topology
open Filter Set
namespace BUFM.PositiveBG.PrimeSums
universe u v w
open Primes Reduction SinglePlace SinglePlace.Induction
open ArtinCoordinates Completions Sites SinglePlace.OrdinaryGrading
open scoped NumberField
variable {K : Type u} [Field K] [NumberField K]

theorem residue_power (v : Place K) :
    ∃ e : ℕ, 0 < e ∧ Primes.norm v = Primes.below v ^ e := by
  haveI : Fact (Primes.below v).Prime := ⟨RationalSet.prime v⟩
  let r := rational (Primes.below v)
  haveI : r.IsMaximal := rational_max _
  haveI : (idealOf v).LiesOver r := lies v
  exact ⟨_,Ideal.inertiaDeg_pos r (idealOf v),PlaceRing.norm_count v⟩

theorem below_le (v : Place K) : Primes.below v ≤ Primes.norm v := by
  obtain ⟨e,he,h⟩ := residue_power v
  rw [h]
  exact Nat.le_self_pow he.ne' _

theorem two_le (v : Place K) : 2 ≤ Primes.norm v :=
  (RationalSet.prime v).two_le.trans (below_le v)

theorem square_le {v : Place K} (hv : ¬ (Primes.norm v).Prime) :
    Primes.below v ^ 2 ≤ Primes.norm v := by
  obtain ⟨e,he,h⟩ := residue_power v
  rw [h] at hv ⊢
  have h1 : e ≠ 1 := fun h ↦ hv (by rw [h,pow_one]; exact RationalSet.prime v)
  exact Nat.pow_le_pow_right (RationalSet.prime v).pos (by omega)

theorem fibre_bound (n : ℕ) :
    Finite {v : Place K // Primes.below v = n} ∧
      Nat.card {v : Place K // Primes.below v = n} ≤ Module.finrank ℚ K := by
  classical
  rcases isEmpty_or_nonempty {v : Place K // Primes.below v = n} with h|h
  · exact ⟨inferInstance,by simp⟩
  obtain ⟨v,hv⟩ := h.some
  haveI : Fact n.Prime := ⟨hv ▸ RationalSet.prime v⟩
  let T := aboveEll K n
  let i : {v : Place K // Primes.below v = n} → T := fun w ↦ ⟨_,(above_iff _).mpr w.2⟩
  have hi : Function.Injective i := fun _ _ h ↦ Subtype.ext (congrArg (fun t : T ↦ t.val) h)
  refine ⟨Finite.of_injective i hi,(Nat.card_le_card_of_injective i hi).trans ?_⟩
  rw [Nat.card_eq_fintype_card, ← total_degree K n, Fintype.card_eq_sum_ones]
  exact Finset.sum_le_sum fun w _ ↦ degree_positive w.val

theorem summable_of_le_below (g : Place K → ℝ) {h : ℕ → ℝ}
    (hg : ∀ w, 0 ≤ g w) (hh0 : ∀ n, 0 ≤ h n) (hh : Summable h)
    (hgh : ∀ w, g w ≤ h (Primes.below w)) : Summable g := by
  classical
  rw [← (Equiv.sigmaFiberEquiv (Primes.below (K := K))).summable_iff]
  refine (summable_sigma_of_nonneg
    (f := fun x => g (Equiv.sigmaFiberEquiv (Primes.below (K := K)) x))
    (fun _ => hg _)).mpr ⟨fun n => ?_, ?_⟩
  · have := (fibre_bound (K := K) n).1
    exact Summable.of_finite
  refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => hg _) (fun n => ?_)
    (hh.mul_left ((Module.finrank ℚ K : ℕ) : ℝ))
  obtain ⟨hfin, hcard⟩ := fibre_bound (K := K) n
  let _ := Fintype.ofFinite {w : Place K // Primes.below w = n}
  rw [tsum_fintype]
  calc ∑ y : {w : Place K // Primes.below w = n},
        g (Equiv.sigmaFiberEquiv Primes.below ⟨n, y⟩)
      ≤ ∑ _y : {w : Place K // Primes.below w = n}, h n :=
        Finset.sum_le_sum fun y _ => by
          simpa [Equiv.sigmaFiberEquiv, y.2] using hgh y.1
    _ = (Nat.card {w : Place K // Primes.below w = n} : ℝ) * h n := by
        simp [Nat.card_eq_fintype_card]
    _ ≤ (Module.finrank ℚ K : ℝ) * h n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hh0 n)

theorem one_le_absNorm (w : Place K) : 1 ≤ Primes.norm w :=
  (RationalSet.prime w).one_le.trans (below_le w)

theorem summable_absNorm_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable fun w : Place K => (Primes.norm w : ℝ) ^ (-s) := by
  refine summable_of_le_below _ (h := fun n : ℕ => (n : ℝ) ^ (-s))
    (fun _ => by positivity) (fun _ => by positivity)
    (Real.summable_nat_rpow.mpr (by linarith)) (fun w => ?_)
  exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (RationalSet.prime w).pos)
    (by exact_mod_cast below_le w) (by linarith)

theorem summable_absNorm_rpow_neg_of_not_prime {s : ℝ} (hs : 1 / 2 < s) :
    Summable fun w : {w : Place K // ¬ (Primes.norm w).Prime} =>
      (Primes.norm w.1 : ℝ) ^ (-s) := by
  refine (summable_subtype_iff_indicator
    (s := {w : Place K | ¬ (Primes.norm w).Prime})
    (f := fun w : Place K => (Primes.norm w : ℝ) ^ (-s))).mpr ?_
  refine summable_of_le_below _ (h := fun n : ℕ => (n : ℝ) ^ (-(2 * s)))
    (fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _) (fun _ => by positivity)
    (Real.summable_nat_rpow.mpr (by linarith)) (fun w => ?_)
  by_cases hw : w ∈ {w : Place K | ¬ (Primes.norm w).Prime}
  · rw [Set.indicator_of_mem hw]
    have hp : (0 : ℝ) < Primes.below w := by exact_mod_cast (RationalSet.prime w).pos
    have hle : ((Primes.below w : ℕ) : ℝ) ^ (2 : ℝ) ≤ (Primes.norm w : ℝ) := by
      rw [Real.rpow_two]
      exact_mod_cast square_le hw
    calc (Primes.norm w : ℝ) ^ (-s)
        ≤ (((Primes.below w : ℕ) : ℝ) ^ (2 : ℝ)) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
      _ = ((Primes.below w : ℕ) : ℝ) ^ (-(2 * s)) := by
          rw [← Real.rpow_mul hp.le]; ring_nf
  · rw [Set.indicator_of_not_mem hw]
    positivity


end BUFM.PositiveBG.PrimeSums
end

end


-- RedIRPlaces
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace BUFM.PositiveBG.Rankin
open Filter Topology Set
open scoped ComplexOrder ComplexConjugate Classical
universe u v w z


open Primes Reduction SinglePlace SinglePlace.Induction
open ArtinCoordinates Completions Sites SinglePlace.OrdinaryGrading
open scoped NumberField
namespace Euler
variable {K : Type u} [Field K] [NumberField K]

def lengths (S : Set (Place K)) (v : ↥(Sᶜ : Set (Place K))) := Real.log (Primes.norm v.val : ℝ)

lemma lengths_pos (S : Set (Place K)) (v : ↥(Sᶜ : Set (Place K))) : 0 < lengths S v := by
  apply Real.log_pos
  exact_mod_cast (show 1 < Primes.norm v.val from PrimeSums.two_le _)

lemma above (K : Type u) [Field K] [NumberField K] (p : Nat.Primes) :
    ∃ v : Place K, Primes.below v = p.val ∧
      Real.log (Primes.norm v:ℝ) ≤ Module.finrank ℚ K * Real.log p.val := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  let T := aboveEll K p.val
  have hs : ∑ i : T, degree i.val = Module.finrank ℚ K := total_degree _ _
  have hp := hs.trans_ne (ne_of_gt Module.finrank_pos)
  obtain ⟨i,hi,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  let v : Place K := i.val
  have he : Primes.below v = p.val := (above_iff _).mp i.property
  refine ⟨v,he,?_⟩
  have hl : degree v ≤ Module.finrank ℚ K :=
    (Finset.single_le_sum (f:=fun j : T => degree j.val) (fun _ _ => Nat.zero_le _) hi).trans_eq hs
  have h : (rational (Primes.below v)).inertiaDeg (idealOf v) ≤ Module.finrank ℚ K :=
    (Nat.le_of_dvd (degree_positive v) (dvd_mul_left _ _)).trans hl
  rw [PlaceRing.norm_count,Nat.cast_pow,Real.log_pow]
  apply le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h : 
    ((rational (Primes.below v)).inertiaDeg (idealOf v):ℝ) ≤ Module.finrank ℚ K)
    (Real.log_natCast_nonneg _))
  rw [he]

theorem abundant {S : Set (Place K)} (hS : S.Finite) : Abundance (lengths S) := by
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 < d := by unfold d; exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K))
  refine ⟨-d⁻¹,neg_neg_of_pos (inv_pos.mpr hd),fun h => ?_⟩
  let F (v : Place K) := Real.exp (Real.log (Primes.norm v : ℝ) * -(d⁻¹))
  haveI : Fintype S := hS.fintype
  have hs : Summable F := (summable_subtype_and_compl (s:=S)).mp ⟨Summable.of_finite,h⟩
  choose v hv hle using above K
  have hi : Function.Injective v := by
    intro p q e
    exact Subtype.ext ((hv p).symm.trans ((congrArg Primes.below e).trans (hv q)))
  apply Nat.Primes.not_summable_one_div
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) (hs.comp_injective hi)
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  change 1 / (p.val:ℝ) ≤ F (v p)
  rw [one_div,← Real.exp_log hp,← Real.exp_neg]
  unfold F
  rw [Real.exp_le_exp]
  have hh : Real.log (Primes.norm (v p):ℝ) ≤ d * Real.log p.val := hle p
  apply le_trans _ (mul_le_mul_of_nonpos_right hh (neg_nonpos.mpr (inv_nonneg.mpr hd.le)))
  rw [mul_neg,mul_right_comm,mul_inv_cancel₀ hd.ne',one_mul]

end Euler


end BUFM.PositiveBG.Rankin
end

end


-- ChebEuler
section



/-! # Bounds for Euler factors and their linear terms -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 350000
set_option Elab.async false
noncomputable section
open scoped BigOperators Classical Topology
open Filter Set
namespace BUFM.PositiveBG.PrimeSums
open Rankin
universe u v w
open Primes
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
abbrev Outside (T : Set (Place K)) := ↥(Tᶜ : Set (Place K))

def weight (v : Place K) (s : ℝ) : ℝ := (Primes.norm v : ℝ) ^ (-s)

theorem norm_ge_two (v : Place K) : (2:ℝ) ≤ ↑(Primes.norm v) := by
  exact_mod_cast two_le v

theorem weight_nonneg (v : Place K) (s : ℝ) : 0 ≤ weight v s :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem weight_le (v : Place K) {s t : ℝ} (h : t ≤ s) : weight v s ≤ weight v t :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [norm_ge_two v]) (neg_le_neg h)

theorem weight_half (v : Place K) {s : ℝ} (h : 1 ≤ s) : weight v s ≤ 1 / 2 := by
  apply (weight_le v h).trans
  rw [weight, Real.rpow_neg_one, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (norm_ge_two v)

theorem weight_sq (v : Place K) : weight v 1 ^ 2 = weight v 2 := by
  unfold weight
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem weight_continuous (v : Place K) : Continuous (weight v) := by
  have h : (0:ℝ) < ↑(Primes.norm v) := by linarith [norm_ge_two v]
  exact continuous_const.rpow continuous_id.neg (fun _ ↦ Or.inl h.ne')

theorem weighted_norm {a : ℂ} (ha : ‖a‖ = 1) (v : Place K) (s : ℝ) :
    ‖a * (weight v s : ℂ)‖ = weight v s := by
  rw [norm_mul,ha,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg ..)]

def tailTerm (z : ℂ) := -Complex.log (1 - z) - z

theorem tail_bound {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖tailTerm z‖ ≤ ‖z‖ ^ 2 := by
  have hz' : ‖-z‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_one_add_sub_self_le hz'
  rw [norm_neg] at h
  have hi : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - ‖z‖)]
    linarith
  rw [show tailTerm z = -(Complex.log (1 + -z) - -z) by unfold tailTerm; rw [sub_eq_add_neg 1]; abel,
    norm_neg]
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖z‖)])

theorem slit {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : 1 - z ∈ Complex.slitPlane := by
  rw [sub_eq_add_neg]
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_neg]
  linarith


variable (a : Outside S → ℂ)
def atom (v : Outside S) (s : ℝ) : ℂ := a v * (weight v.val s : ℂ)
def linear (s : ℝ) := ∑' v, atom a v s
def tailSum (s : ℝ) := ∑' v, tailTerm (atom a v s)
def euler (s : ℝ) (v : Outside S) := (1 - atom a v s)⁻¹

theorem continuous_atom (v : Outside S) : Continuous (atom a v) :=
  continuous_const.mul (Complex.continuous_ofReal.comp (weight_continuous v.val))

variable {a} (ha : ∀ v, ‖a v‖ = 1)
include ha

theorem atom_half (v : Outside S) {s : ℝ} (hs : 1 ≤ s) : ‖atom a v s‖ ≤ 1 / 2 := by
  rw [atom,weighted_norm (ha v)]
  exact weight_half _ hs

theorem atom_summable {s : ℝ} (hs : 1 < s) : Summable fun v ↦ atom a v s :=
  Summable.of_norm_bounded _ ((summable_absNorm_rpow_neg (K:=K) hs).subtype Sᶜ)
    fun v ↦ (weighted_norm (ha v) v.val s).le

theorem linear_continuous : ContinuousOn (linear a) (Ioi 1) := by
  apply continuousOn_of_locally_continuousOn
  intro x hx
  obtain ⟨y,hy,hxy⟩ := exists_between (show 1 < x from hx)
  refine ⟨Ioi y,isOpen_Ioi,hxy,?_⟩
  refine continuousOn_tsum (f := atom a) (fun v ↦ (continuous_atom a v).continuousOn)
    ((summable_absNorm_rpow_neg (K:=K) hy).subtype Sᶜ) ?_
  intro v s hs
  exact (weighted_norm (ha v) v.val s).le.trans (weight_le _ (le_of_lt hs.2))

theorem tail_dom (v : Outside S) {s : ℝ} (hs : 1 ≤ s) :
    ‖tailTerm (atom a v s)‖ ≤ weight v.val 2 := by
  refine (tail_bound (atom_half ha v hs)).trans ?_
  rw [atom,weighted_norm (ha v),← weight_sq]
  exact pow_le_pow_left₀ (weight_nonneg ..) (weight_le _ hs) _

theorem tail_summable {s : ℝ} (hs : 1 ≤ s) : Summable fun v ↦ tailTerm (atom a v s) :=
  Summable.of_norm_bounded _ ((summable_absNorm_rpow_neg (K:=K)
    (show 1 < (2:ℝ) by norm_num)).subtype Sᶜ) fun v ↦ tail_dom ha v hs

theorem tail_continuous : ContinuousOn (tailSum a) (Ici 1) := by
  refine continuousOn_tsum (f := fun v s ↦ tailTerm (atom a v s)) ?_
    ((summable_absNorm_rpow_neg (K:=K) (show 1 < (2:ℝ) by norm_num)).subtype Sᶜ)
    (fun v s hs ↦ tail_dom ha v hs)
  intro v
  have h : ContinuousOn (atom a v) (Ici 1) := (continuous_atom a v).continuousOn
  exact ((continuousOn_const.sub h).clog fun s hs ↦ slit (atom_half ha v hs)).neg.sub h

end BUFM.PositiveBG.PrimeSums
end

end


-- ChebLimit
section


/-! # Taking logarithms of the degree-one Euler products -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 350000
set_option Elab.async false
noncomputable section
open scoped BigOperators Classical Topology
open Filter Set
namespace BUFM.PositiveBG.PrimeSums
open Rankin
universe u v w
open Primes
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}

def AtOne (f : ℝ → ℂ) : Prop := ∃ c : ℂ, Tendsto f (𝓝[>] 1) (𝓝 c)

theorem AtOne.sub {f g : ℝ → ℂ} (hf : AtOne f) (hg : AtOne g) : AtOne (fun s ↦ f s - g s) := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hg
  exact ⟨_,hx.sub hy⟩

theorem of_right {f : ℝ → ℂ} (hf : ContinuousOn f (Ici 1)) : AtOne f :=
  ⟨_, ((hf 1 (by simp)).mono Ioi_subset_Ici_self).tendsto⟩

variable {a : Outside S → ℂ} (ha : ∀ v, ‖a v‖ = 1)
include ha

theorem euler_prod {s : ℝ} (hs : 1 < s) :
    HasProd (euler a s) (Complex.exp (linear a s + tailSum a s)) := by
  have h := (atom_summable ha hs).hasSum.add (tail_summable ha hs.le).hasSum
  have hc := Complex.continuous_exp.continuousAt.tendsto.comp h
  refine hc.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro v _
  rw [tailTerm,add_sub_cancel,Complex.exp_neg,Complex.exp_log (Complex.slitPlane_ne_zero
    (slit (atom_half ha v hs.le)))]
  rfl

theorem normalized {D : ℝ → ℂ} (hl : ProductLimit (euler a) D) :
    ∃ z : ℂ, z ≠ 0 ∧ Tendsto (fun s ↦ D s * Complex.exp (linear a s + tailSum a s))
      (𝓝[>] 1) (𝓝 z) := by
  obtain ⟨L,z,hz,hL,hd⟩ := hl
  refine ⟨_,hz,hd.congr' ?_⟩
  filter_upwards [hL,self_mem_nhdsWithin] with s h hs
  exact congrArg (D s * ·) (h.unique (euler_prod ha hs))

theorem regular (hl : ProductLimit (euler a) 1) : AtOne (linear a) := by
  obtain ⟨z,hz,h⟩ := normalized ha hl
  simp only [Pi.one_apply,one_mul] at h
  have hlog := logarithm_limit
    ((linear_continuous ha).add ((tail_continuous ha).mono Ioi_subset_Ici_self)) hz h
  have hsum : AtOne (fun s ↦ linear a s + tailSum a s) := hlog
  simpa only [add_sub_cancel_right] using hsum.sub (of_right (tail_continuous ha))

theorem singular (hl : ProductLimit (euler a) Rankin.pole) : ¬ AtOne (linear a) := by
  obtain ⟨z,hz,h⟩ := normalized ha hl
  rintro ⟨c,hc⟩
  obtain ⟨b,hb⟩ := of_right (tail_continuous ha)
  have ht : Tendsto Rankin.pole (𝓝[>] 1) (𝓝 0) := by
    have ht : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa [Rankin.pole,Function.comp_def,id_def] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).sub_const (1:ℂ)
  exact hz ((tendsto_nhds_unique h
    (ht.mul (Complex.continuous_exp.continuousAt.tendsto.comp (hc.add hb)))).trans (zero_mul _))


end BUFM.PositiveBG.PrimeSums
end

end


-- RedGWild
section



/-! # Finite quotients of a group with the usual tame and wild inertia sequences -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LocalRank
open Tame PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 340000
set_option synthInstance.maxHeartbeats 160000

theorem cyclic_image {H D : Type u} [Group H] [Group D]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
    [TopologicalSpace D] [T2Space D] (π : H →* D) (hπ : Continuous π)
    (σ : H) (hd : Dense (Subgroup.zpowers (π σ) : Set D)) : IsSolvable D := by
  let Z := Subgroup.zpowers σ
  let J := Z.topologicalClosure
  letI : CommGroup J := Z.commGroupTopologicalClosure (by
    intro x y
    apply Subtype.ext
    change x.val*y.val = y.val*x.val
    obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp x.property
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp y.property
    rw [← hm,← hn,← zpow_add,← zpow_add,add_comm])
  have hc : IsClosed (π '' (J : Set H)) :=
    (Z.isClosed_topologicalClosure.isCompact.image hπ).isClosed
  have hb : (Subgroup.zpowers (π σ) : Set D) ⊆ π '' (J : Set H) := by
    intro x hx
    obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact ⟨σ^n,Z.le_topologicalClosure (Z.zpow_mem (Subgroup.mem_zpowers _) n),map_zpow _ _ _⟩
  apply solvable_of_surjective (f:=π.comp J.subtype)
  intro x
  obtain ⟨y,hy,hx⟩ := closure_minimal hb hc (hd x)
  exact ⟨⟨y,hy⟩,hx⟩

variable {G F : Type u} [Group G] [TopologicalSpace G] [Group F]
    {ℓ q : ℕ} [Fact ℓ.Prime] {I P : G → Prop}

omit [Fact ℓ.Prime] in
theorem tame_soluble (S : TameSequence ℓ q I P) : IsSolvable S.H := by
  haveI : IsSolvable S.D := cyclic_image S.π S.groups.cont S.σ S.groups.unramified
  haveI : CompactSpace S.π.ker := isCompact_iff_compactSpace.mp
    ((isClosed_singleton.preimage S.groups.cont : IsClosed (S.π ⁻¹' {1})).isCompact)
  haveI : IsSolvable S.π.ker :=
    cyclic_image (MonoidHom.id S.π.ker) continuous_id S.τ S.groups.inertia
  exact solvable_of_ker_le_range S.π.ker.subtype S.π S.π.ker.range_subtype.ge

theorem wild_soluble [Finite F] (S : TameSequence ℓ q I P)
    (f : G →* F) (hf : IsLocallyConstant f) (hs : Function.Surjective f) : IsSolvable F := by
  let W := S.β.ker
  let r := f.comp W.subtype
  have hr : IsLocallyConstant r := hf.comp_continuous continuous_subtype_val
  have hW : IsPGroup ℓ (W ⧸ r.ker) := S.wild r.ker (hr.isOpen_fiber 1)
  let e := QuotientGroup.quotientKerEquivRange r
  haveI := (hW.of_surjective e.toMonoidHom e.surjective).isNilpotent
  haveI : r.range.Normal := by
    change (f.comp W.subtype).range.Normal
    rw [← MonoidHom.map_range,W.range_subtype]
    exact (inferInstance : W.Normal).map f hs
  let b := QuotientGroup.mk' r.range
  have hk : S.β.ker ≤ (b.comp f).ker := by
    intro x hx
    exact (QuotientGroup.eq_one_iff (f x)).mpr ⟨⟨x,hx⟩,rfl⟩
  let a := MonoidHom.liftOfSurjective (G₃:=F ⧸ r.range) S.β S.quotient.surjective
  let t := a ⟨b.comp f,hk⟩
  have h : t.comp S.β = b.comp f := congrArg Subtype.val (a.symm_apply_apply ⟨b.comp f,hk⟩)
  have ht : Function.Surjective t := by
    intro x
    obtain ⟨y,rfl⟩ := ((QuotientGroup.mk'_surjective r.range).comp hs) x
    exact ⟨S.β y,DFunLike.congr_fun h y⟩
  haveI := tame_soluble S
  haveI := solvable_of_surjective ht
  exact solvable_of_ker_le_range r.range.subtype b
    ((QuotientGroup.ker_mk' r.range).le.trans r.range.range_subtype.ge)

end BUFM.PositiveBG.LocalRank
end

end
