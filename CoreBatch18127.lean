import RedKLarge
import CoreBatch18115


-- RedKEquation
section


/-! # The distinguished value of the omitted coordinate -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Equation
open Branch
variable {m : ℕ} [NeZero m] {A P : ℂ} {M : ℝ}

structure Large (m : ℕ) (M : ℝ) (A P : ℂ) : Prop where
  pos : 0 < M
  upper : ‖A‖ ≤ m*M^m
  lower : 4 * (m:ℝ)*M^m ≤ ‖P*(M:ℂ)‖

def a (M : ℝ) (A P : ℂ) := A/(P*(M:ℂ))
def b (m : ℕ) (M : ℝ) (P : ℂ) := (M:ℂ)^m/(P*(M:ℂ))
def value (m : ℕ) (M : ℝ) (A P : ℂ) := (M:ℂ) * solve m (a M A P) (b m M P)

namespace Large
variable (h : Large m M A P)
include h

theorem nonzero : P*(M:ℂ) ≠ 0 := by
  have p := h.pos
  have t : 0 < (m:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne m))
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h.lower)

theorem coefficients : ‖a M A P‖ ≤ 1/4 ∧ (m:ℝ) * ‖b m M P‖ ≤ 1/4 := by
  have k := norm_pos_iff.mpr h.nonzero
  constructor
  · rw [a,norm_div,div_le_iff₀ k]
    linarith [h.upper,h.lower]
  rw [b,norm_div,←mul_div_assoc,div_le_iff₀ k,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg h.pos.le]
  linarith [h.lower]

theorem sizes : ‖a M A P‖ + ‖b m M P‖ ≤ 1/2 := by
  have p : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (NeZero.one_le (n:=m))
  have u := le_mul_of_one_le_left (norm_nonneg (b m M P)) p
  linarith [h.coefficients.1,h.coefficients.2]

theorem small : Small m (a M A P) (b m M P) :=
  ⟨h.sizes.trans (by norm_num),h.coefficients.2.trans (by norm_num)⟩

theorem strict : ‖value m M A P‖ < M := by
  let y := solve m (a M A P) (b m M P)
  have e : y = a M A P + b m M P*y^m := solves h.small
  have h' : ‖y‖ ≤ 1/2 := by
    calc
      _ = ‖a M A P + b m M P*y^m‖ := congrArg _ e
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul,norm_pow]
        exact (add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (bound h.small)))).trans h.sizes
  rw [value,norm_mul,Complex.norm_real,Real.norm_of_nonneg h.pos.le]
  exact mul_lt_of_lt_one_right h.pos (h'.trans_lt (by norm_num))

theorem solves_eq : P * value m M A P = A + value m M A P ^ m := by
  have e := solves h.small
  let y := solve m (a M A P) (b m M P)
  have u : y * (P*(M:ℂ)) = A + (M:ℂ)^m*y^m := by
    calc
      _ = (a M A P + b m M P * y^m) * (P*(M:ℂ)) := congrArg (· * _) e
      _ = _ := by rw [add_mul,a,b,div_mul_cancel₀ _ h.nonzero,mul_right_comm _ (y^m),
        div_mul_cancel₀ _ h.nonzero]
  change P * ((M:ℂ)*y) = A + ((M:ℂ)*y)^m
  rw [mul_pow,←u,mul_comm y,mul_assoc]

end Large
end Equation

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKUnique
section


/-! # Characterization and continuity of the omitted coordinate -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Equation
open Branch
variable {m : ℕ} [NeZero m] {A P : ℂ} {M : ℝ}

theorem Large.unique (h : Large m M A P) {x : ℂ} (hx : ‖x‖ ≤ M) (e : P*x = A+x^m) :
    value m M A P = x := by
  have ne : (M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.pos.ne'
  have t : ‖x/(M:ℂ)‖ ≤ 1 := by
    rwa [norm_div,Complex.norm_real,Real.norm_of_nonneg h.pos.le,div_le_iff₀ h.pos,one_mul]
  have p : x/(M:ℂ) = a M A P + b m M P * (x/(M:ℂ))^m := by
    apply mul_right_cancel₀ h.nonzero
    rw [add_mul,a,b,div_mul_cancel₀ _ h.nonzero,mul_right_comm _ ((x/(M:ℂ))^m),
      div_mul_cancel₀ _ h.nonzero,←mul_pow,mul_div_cancel₀ _ ne,←e,
      mul_comm P (M:ℂ),←mul_assoc,div_mul_cancel₀ _ ne,mul_comm]
  rw [value,Branch.unique h.small t p,mul_div_cancel₀ _ ne]

theorem continuous {Y : Type u} [TopologicalSpace Y] {A P : Y → ℂ} {M : Y → ℝ}
    (ca : Continuous A) (cp : Continuous P) (cm : Continuous M)
    (h : ∀ y, Large m (M y) (A y) (P y)) :
    Continuous fun y ↦ value m (M y) (A y) (P y) := by
  have c := Complex.continuous_ofReal.comp cm
  have n := fun y ↦ (h y).nonzero
  have u : Continuous fun y ↦ a (M y) (A y) (P y) := ca.div (cp.mul c) n
  have v : Continuous fun y ↦ b m (M y) (P y) := (c.pow m).div (cp.mul c) n
  exact c.mul (Branch.cont u v fun y ↦ (h y).small)

end Equation

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKLanding
section


/-! # Completing the missing coordinate on the wide region -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
open Pencil Milnor Topology
open unitInterval
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] {z : ℂ} {i j k : J}


namespace Wide
open Zone Pivot Branch
variable {x : J → ℂ} {L : ℝ}

def eqn (m : ℕ) (z : ℂ) (s : ℝ) (x : J → ℂ) :=
  total m x = (m:ℂ)*param z s * ∏ l, x l

def value (m : ℕ) (z : ℂ) (s : ℝ) (k : J) (x : J → ℂ) :=
  Equation.value m ‖x‖ (partialSum m k x) (coeff m z s k x)

def land (m : ℕ) (z : ℂ) (s : ℝ) (k : J) (x : J → ℂ) (l : J) :=
  if l = k then value m z s k x else x l

variable {s : ℝ} {y : J → ℂ}

theorem land_at (m : ℕ) (z : ℂ) (s : ℝ) (k : J) (x : J → ℂ) :
    land m z s k x k = value m z s k x := if_pos rfl

theorem land_off (hi : i ≠ k) : land m z s k x i = x i := if_neg hi

theorem eqn_iff (h : ∀ l, l ≠ k → y l = x l) :
    eqn m z s y ↔ coeff m z s k x * y k = partialSum m k x + y k^m := by
  have a : ∑ l ∈ rest k, y l^m = partialSum m k x :=
    sum_congr rfl fun l hl ↦ congrArg (·^m) (h l (mem_erase.mp hl).1)
  have b : ∏ l ∈ rest k, y l = ∏ l ∈ rest k, x l :=
    prod_congr rfl fun l hl ↦ h l (mem_erase.mp hl).1
  unfold rest at a b
  rw [eqn,total,coeff,rest,←sum_erase_add _ _ (mem_univ k),
    ←prod_erase_mul _ _ (mem_univ k),a,b,mul_assoc ((m:ℂ)*param z s),eq_comm]

theorem eqn_scale (hc : Fintype.card J = m) (h : eqn m z s x) (d : ℂ) :
    eqn m z s (d • x) := by
  rw [eqn,total_scale]
  rw [eqn] at h
  simp only [Pi.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,card_univ,hc,h]
  ring

theorem data (hc : Fintype.card J = m) (lp : 1 ≤ L) (hz : 4*L^m ≤ ‖z‖)
    (h : x ∈ (zone k L).test) (hx : x ≠ 0) (s : ℝ) :
    Equation.Large m ‖x‖ (partialSum m k x) (coeff m z s k x) :=
  ⟨norm_pos_iff.mpr hx,upper hc _ _,large hc h lp hz _⟩

theorem identifies (hc : Fintype.card J = m) (lp : 1 ≤ L) (hz : 4*L^m ≤ ‖z‖)
    (h : x ∈ (zone k L).test) (hx : x ≠ 0) (hy : eqn m z s y)
    (e : ∀ l, l ≠ k → y l = x l) (u : ‖y k‖ ≤ ‖x‖) : land m z s k x = y := by
  funext l
  by_cases t : l = k
  · subst l
    rw [land_at]
    exact (data hc lp hz h hx s).unique u ((eqn_iff e).mp hy)
  exact (land_off t).trans (e l t).symm

theorem landed (hc : Fintype.card J = m) (lp : 1 ≤ L) (hz : 4*L^m ≤ ‖z‖)
    (h : x ∈ (zone k L).test) (hx : x ≠ 0) (s : ℝ) :
    eqn m z s (land m z s k x) ∧ ‖land m z s k x k‖ < ‖x‖ := by
  have t := data hc lp hz h hx s
  rw [eqn_iff (k:=k) (x:=x) (fun _ h ↦ land_off h),land_at]
  exact ⟨t.solves_eq,t.strict⟩

end Wide

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKRegular
section


/-! # Equivariance and regularity of the completion map -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
open Pencil Milnor Topology
open unitInterval
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] {z : ℂ} {i j k : J}


namespace Wide
open Zone Pivot Branch
variable {x : J → ℂ} {L : ℝ}

variable (hc : Fintype.card J = m) (lp : 1 ≤ L) (hz : 4*L^m ≤ ‖z‖)
include hc lp hz

theorem land_scale (h : x ∈ (zone k L).test) (hx : x ≠ 0) (s : ℝ) {d : ℂ} (hd : d ≠ 0) :
    land m z s k (d • x) = d • land m z s k x := by
  obtain ⟨e,t⟩ := landed hc lp hz h hx s
  apply identifies hc lp hz (((zone k L).scales _ _ hd).mpr h)
    (smul_ne_zero hd hx) (eqn_scale hc e d)
  · intro l hl
    rw [Pi.smul_apply,land_off hl,Pi.smul_apply]
  rw [Pi.smul_apply,norm_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left t.le (norm_nonneg _)

theorem land_eq (h : x ∈ (zone k L).test) (hx : x ≠ 0) {s : ℝ} (e : eqn m z s x) :
    land m z s k x = x :=
  identifies hc lp hz h hx e (fun _ _ ↦ rfl) (norm_le_pi_norm _ _)

theorem lower_norm (h : x ∈ (zone k L).test) (hx : x ≠ 0) {s : ℝ} (e : eqn m z s x) :
    ‖x k‖ < ‖x‖ := by
  have t := (landed hc lp hz h hx s).2
  rwa [land_eq hc lp hz h hx e] at t

theorem preserves_norm (h : x ∈ (zone k L).test) (hx : x ≠ 0) (s : ℝ)
    (v : ‖x k‖ < ‖x‖) : ‖land m z s k x‖ = ‖x‖ := by
  letI : Nonempty J := ⟨k⟩
  apply le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_)
  · obtain ⟨l,hl⟩ := maximum x
    have r : l ≠ k := fun e ↦ v.ne ((congrArg (fun i ↦ ‖x i‖) e.symm).trans hl)
    exact le_trans (show ‖x‖ ≤ ‖land m z s k x l‖ by rw [land_off r,hl]) (norm_le_pi_norm _ _)
  intro l
  by_cases a : l=k
  · subst l
    exact (landed hc lp hz h hx s).2.le
  rw [land_off a]
  exact norm_le_pi_norm _ _

theorem land_cont {Y : Type v} [TopologicalSpace Y] {x : Y → J → ℂ} {s : Y → ℝ}
    (c : Continuous x) (d : Continuous s) (h : ∀ y, x y ∈ (zone k L).test)
    (hx : ∀ y, x y ≠ 0) : Continuous fun y ↦ land m z (s y) k (x y) := by
  have u : Continuous fun y ↦ partialSum m k (x y) :=
    continuous_finset_sum _ fun l _ ↦ ((continuous_apply l).comp c).pow _
  have p : Continuous fun y ↦ coeff m z (s y) k (x y) :=
    (continuous_const.mul ((phase_continuous.comp d).mul continuous_const)).mul
      (continuous_finset_prod _ fun l _ ↦ (continuous_apply l).comp c)
  refine continuous_pi fun l ↦ ?_
  by_cases a : l=k
  · subst l
    simp only [land_at]
    exact Equation.continuous u p c.norm (fun y ↦ data hc lp hz (h y) (hx y) (s y))
  simp only [land_off a]
  exact (continuous_apply l).comp c

end Wide

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKRotate
section


/-! # The correction of a rotation in a non-omitted coordinate -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
open Pencil Milnor Topology
open unitInterval
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] {z : ℂ} {i j k : J}


namespace Wide
open Zone Pivot Branch
variable {x : J → ℂ} {L : ℝ}

theorem twist_norm (i : J) (u : I) (x : J → ℂ) (l : J) :
    ‖twist i (spin m u) x l‖ = ‖x l‖ := by
  by_cases h : l=i
  · subst l
    rw [twist_self,norm_mul,spin_norm,one_mul]
  rw [twist_away h]

theorem normed (i : J) (u : I) (x : J → ℂ) : ‖twist i (spin m u) x‖ = ‖x‖ := by
  exact le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l ↦
      (twist_norm _ _ _ _).trans_le (norm_le_pi_norm _ _))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l ↦
      (twist_norm _ _ _ _).symm.trans_le (norm_le_pi_norm _ _))

theorem still (i : J) (u : I) (h : x ∈ (zone k L).test) :
    twist i (spin m u) x ∈ (zone k L).test :=
  ((zone k L).units _ _ (twist_norm i u x)).mpr h

theorem spun {s : ℝ} (h : eqn m z s x) (i : J) :
    eqn m z (s + amount m 1) (twist i (spin m 1) x) := by
  rw [eqn,total_twist,spin_pow,sub_self,zero_mul,add_zero,
    prod_twist,←mul_assoc,mul_assoc (m:ℂ),compensation]
  exact h

def roll (hc : Fintype.card J = m) (lp : 1 ≤ L) (hz : 4*L^m ≤ ‖z‖) (k i : J) :
    Motion (zone k L) m z i where
  move u s x := land m z (s + amount m u) k (twist i (spin m u) x)
  cont := land_cont hc lp hz (twist_cont i ((spin_cont _).comp continuous_fst)
    (cv.comp continuous_snd)) ((ct.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
        (fun p ↦ still i p.1 (test_of p.2)) (fun p ↦ twist_ne (vec_ne p.2) (spin_ne _ _))
  nonzero u x := by
    have h := lower_norm hc lp hz (test_of x) (vec_ne x) (s:=time x) (Zone.eqn x)
    have h' : ‖twist i (spin m u) (vec x) k‖ < ‖twist i (spin m u) (vec x)‖ := by
      rw [normed,twist_norm]; exact h
    have e := preserves_norm hc lp hz (still i u (test_of x))
      (twist_ne (vec_ne x) (spin_ne m u)) (time x + amount m u) h'
    exact norm_ne_zero_iff.mp (e.trans_ne (norm_ne_zero_iff.mpr
      (twist_ne (vec_ne x) (spin_ne m u))))
  preserves u x := (landed hc lp hz (still i u (test_of x))
    (twist_ne (vec_ne x) (spin_ne m u)) _).1
  scales u x y d hd hs e := by
    rw [←hs,e,twist_scale,land_scale hc lp hz (still i u (test_of x))
      (twist_ne (vec_ne x) (spin_ne m u)) _ hd]
  first x := by
    rw [spin_zero,twist_one,show amount m 0 = 0 by simp [amount],add_zero]
    exact land_eq hc lp hz (test_of x) (vec_ne x) (Zone.eqn x)
  last x := land_eq hc lp hz (still i 1 (test_of x)) (twist_ne (vec_ne x) (spin_ne m 1))
    (spun (Zone.eqn x) i)

end Wide

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKAnnihilator
section


/-! # An annihilating product avoiding any prescribed coordinate -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
open Pencil Milnor Topology
open unitInterval
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] {z : ℂ} {i j k : J}


namespace Wide
open Zone Pivot Branch
variable {x : J → ℂ} {L : ℝ}

def threshold (m : ℕ) := 4 * (2 * level (m*m))^m

theorem high (hc : Fintype.card J = m) (k : J) (hz : threshold m ≤ ‖z‖) :
    4 * (2 * level (Fintype.card (Keys k)))^m ≤ ‖z‖ := by
  have b : Fintype.card (Keys k) ≤ m * m := by
    unfold Keys
    rw [Fintype.card_prod,←hc]
    exact Nat.mul_le_mul_right _ (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
  apply le_trans _ hz
  unfold threshold level
  gcongr
  all_goals norm_num

theorem band_retained (hc : Fintype.card J = m) (lp : 1 ≤ L) (hz : 4*L^m ≤ ‖z‖)
    (x : (zone k L).Sources m z) (i : J) (u : I) (r : ℕ)
    (h : point x.val ∈ covers m z k r) :
    point ((roll hc lp hz k i).lift u x) ∈ covers m z k r := by
  obtain ⟨l,hl⟩ := (covers_iff _ _ _).mp h
  refine (covers_iff _ _ _).mpr ⟨l,?_⟩
  let y := twist i (spin m u) (vec x)
  let s := time x + amount m u
  have tiny : ‖y k‖ < ‖y‖ := by
    dsimp only [y]
    rw [normed,twist_norm]
    exact lower_norm hc lp hz (test_of x) (vec_ne x) (s:=time x) (Zone.eqn x)
  have e : ‖land m z s k y‖ = ‖y‖ := preserves_norm hc lp hz (still i u (test_of x))
    (twist_ne (vec_ne x) (spin_ne m u)) s tiny
  change level r * ‖land m z s k y l.val‖ < ‖land m z s k y‖
  rw [land_off l.prop,e]
  dsimp only [y]
  rw [twist_norm,normed]
  exact hl

/-- For every coordinate to be avoided, some word in variations of the other
coordinates kills every positive-dimensional integral homology class of the
angular pullback. -/
theorem annihilator (hc : Fintype.card J = m) (hm : 1 < m) (k : J)
    (hz : threshold m ≤ ‖z‖) :
    ∃ l : List (Others k), ∀ n x, applyWord (operators m z k) n l x = 0 := by
  letI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hc]; exact hm)
  obtain ⟨i,hi⟩ := exists_ne k
  let r := Fintype.card (Keys k)
  have p : 1 ≤ 2 * level r := by linarith [level_bound r]
  have u := high hc k hz
  obtain ⟨F,e⟩ := (roll hc p u k i).descend hc
  refine (trapped hc k z).full ⟨i,hi⟩
    (band_open (f:=region (k:=k) m z) (fun l _ ↦ Zone.isOpen _) univ r)
    (Zone.isOpen _) (Set.Subset.refl _) ?_ F ?_ (covers_or _ _)
  · rintro x ⟨l,hl,t⟩
    exact ⟨l,hl,(thin l.1.val l.2 r).turn_preserves i t⟩
  intro t y
  obtain ⟨x,rfl⟩ := Zone.onto _ y
  rw [e]
  exact band_retained hc p u x i t _


end Wide

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKIteration
section


/-! # A retraction obtained by a uniform step toward height zero -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Retract
open Filter Topology
variable {X : Type u} [TopologicalSpace X] {p : X → ℝ} {g : X → X} {d : ℝ}

structure Steps (p : X → ℝ) (g : X → X) (d : ℝ) : Prop where
  delta : 0 < d
  fixed : ∀ x, p x = 0 → g x = x
  step : ∀ x, |p (g x)| ≤ max (|p x|-d) 0

namespace Steps
variable (H : Steps p g d)
include H

theorem reaches (x : X) (n : ℕ) (h : |p x| ≤ n*d) : p (g^[n] x) = 0 := by
  induction n generalizing x with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine ih _ ((H.step x).trans (max_le ?_ (mul_nonneg (Nat.cast_nonneg n) H.delta.le)))
    rw [Nat.cast_succ] at h
    linarith

theorem same (x : X) {n m : ℕ} (hn : |p x| ≤ n*d) (hm : |p x| ≤ m*d) :
    g^[n] x = g^[m] x := by
  have e {a b : ℕ} (h : |p x| ≤ a*d) (t : a ≤ b) : g^[b] x = g^[a] x := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
    rw [add_comm,Function.iterate_add_apply]
    exact Function.iterate_fixed (H.fixed _ (H.reaches x a h)) _
  rcases le_total n m with t|t
  · exact (e hn t).symm
  exact e hm t

theorem retraction (cp : Continuous p) (cg : Continuous g) :
    ∃ r : C(X,↥(p ⁻¹' {0})), ∀ x, p x = 0 → (r x).val = x := by
  have a (x : X) : ∃ n : ℕ, |p x| < n*d := by
    obtain ⟨n,hn⟩ := exists_nat_gt (|p x|/d)
    exact ⟨n,(div_lt_iff₀ H.delta).mp hn⟩
  choose N hN using a
  let f : X → X := fun x ↦ g^[N x] x
  have c : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have e : f =ᶠ[𝓝 x] g^[N x] := by
      filter_upwards [((isOpen_lt cp.abs continuous_const).mem_nhds (hN x))] with y hy
      exact H.same y (hN y).le (le_of_lt hy)
    exact (cg.iterate (N x)).continuousAt.congr e.symm
  exact ⟨⟨fun x ↦ ⟨f x,H.reaches x (N x) (hN x).le⟩,c.subtype_mk _⟩,
    fun x hx ↦ Function.iterate_fixed (H.fixed _ hx) _⟩

end Steps
end Retract

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedDSmall
section


/-! # Small singular chains for an arbitrary open cover -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

def Covers (F : Set X → Prop) := ∀ x : X, ∃ A, IsOpen A ∧ x ∈ A ∧ F A

def tiny (F : Set X → Prop) (n : ℕ) : AddSubgroup (Chain X n) where
  carrier c := ∀ B : AddSubgroup (Chain X n), (∀ A, F A → supported A n ≤ B) → c ∈ B
  zero_mem' := fun B _ ↦ B.zero_mem
  add_mem' := fun a b B h ↦ B.add_mem (a B h) (b B h)
  neg_mem' := fun a B h ↦ B.neg_mem (a B h)

theorem tiny_support (h : F A) : supported A n ≤ tiny F n := fun _ e B t ↦ t _ h e

theorem tiny_map {G : Type v} [AddCommGroup G] (f : Chain X n →+ G)
    (B : AddSubgroup G) (h : ∀ A, F A → ∀ c ∈ supported A n, f c ∈ B)
    {c : Chain X n} (hc : c ∈ tiny F n) : f c ∈ B :=
  hc (B.comap f) fun A ha c h' ↦ h A ha c h'

theorem filler {c : Chain X n} (h : c ∈ tiny F n) (k : ℕ) :
    fillIn k n c ∈ tiny F (n+1) := by
  refine tiny_map _ _ ?_ h
  rintro A a _ ⟨b,rfl⟩
  exact tiny_support a ⟨_,(fillIn_chain k _ b).symm⟩

theorem tiny_edge {c : Chain X (n+1)} (h : c ∈ tiny F (n+1)) :
    boundary n c ∈ tiny F n := tiny_map _ _ (fun _ a _ e ↦ tiny_support a (support_edge e)) h

theorem tiny_simplex (h : Covers F) (s : C(Simplex n,X)) :
    ∀ᶠ k : ℕ in atTop, cut k n (of s) ∈ tiny F n := by
  choose U ho hu hf using h
  let A (x : X) := s ⁻¹' U x
  have o (x : X) : IsOpen (A x) := (ho x).preimage s.continuous
  have c : Set.univ ⊆ ⋃ x, A x := fun t _ ↦ Set.mem_iUnion.mpr ⟨s t,hu _⟩
  obtain ⟨δ,hδ,g⟩ := lebesgue_number_lemma_of_metric isCompact_univ o c
  have e := tendsto_pow_atTop_nhds_zero_of_lt_one (factor_pos n) (factor_lt n)
  filter_upwards [e.eventually (gt_mem_nhds hδ)] with k hk
  rw [cut_of]
  refine (iterated_mesh n k).inside (realize n s) _ ?_
  intro a ha
  rw [realize_of]
  obtain ⟨x,hx⟩ := g (a 0) (Set.mem_univ _)
  apply tiny_support (hf x)
  exact support_of fun t ↦ hx
    (Metric.mem_ball.mpr ((span_radius (pow_nonneg (factor_pos n) k) ha t).trans_lt hk))

theorem tiny_cut (h : Covers F) (c : Chain X n) :
    ∀ᶠ k : ℕ in atTop, cut k n c ∈ tiny F n := by
  induction c using FreeAbelianGroup.induction_on with
  | C0 => exact Eventually.of_forall fun _ ↦ by rw [map_zero]; exact AddSubgroup.zero_mem _
  | C1 s => exact tiny_simplex h s
  | Cn s hs =>
    filter_upwards [hs] with k hk
    rw [map_neg]
    exact (tiny F n).neg_mem hk
  | Cp a b ha hb =>
    filter_upwards [ha,hb] with k h₁ h₂
    rw [map_add]
    exact (tiny F n).add_mem h₁ h₂
end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDGerms
section


/-! # Ambient cochains and germs along closed sets -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

abbrev Form (X : Type u) [TopologicalSpace X] (p : ℕ) := Chain X p →+ ℤ

def diff : Form X p →+ Form X (p+1) where
  toFun a := a.comp (boundary p)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem diff_sq (a : Form X p) : diff (diff a) = 0 := by
  apply AddMonoidHom.ext
  intro c
  change a (boundary p (boundary _ c)) = 0
  rw [square,map_zero]

def ZeroOn (A : Set X) (a : Form X p) : Prop := ∀ c ∈ supported A p, a c = 0

variable {a b c : Form X p}

theorem ZeroOn.smaller (h : ZeroOn B a) (f : A ⊆ B) : ZeroOn A a :=
  fun c hc ↦ h c (support_mono f _ hc)
theorem ZeroOn.diff (h : ZeroOn A a) : ZeroOn A (diff a) :=
  fun _ hc ↦ h _ (support_edge hc)
theorem ZeroOn.sub (h : ZeroOn A a) (k : ZeroOn A b) : ZeroOn A (a-b) := by
  intro c hc
  rw [AddMonoidHom.sub_apply,h _ hc,k _ hc,sub_self]
theorem ZeroOn.pull (h : ZeroOn A a) : a.comp (chains p (inclusion A)) = 0 :=
  AddMonoidHom.ext fun c ↦ h _ ⟨c,rfl⟩

def Off (a : Form X p) : Set X := {x | ∃ U, IsOpen U ∧ x ∈ U ∧ ZeroOn U a}

theorem off_open (a : Form X p) : IsOpen (Off a) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨U,o,xu,h⟩
  exact ⟨U,fun _ hu ↦ ⟨U,o,hu,h⟩,o,xu⟩

def Vanish (K : Set X) (a : Form X p) := K ⊆ Off a
def Cocycle (K : Set X) (a : Form X p) := Vanish K (diff a)

theorem vanish_zero (K : Set X) : Vanish K (0 : Form X p) :=
  fun _ _ ↦ ⟨_,isOpen_univ,Set.mem_univ _,fun _ _ ↦ rfl⟩

theorem Vanish.smaller (h : Vanish K a) (f : L ⊆ K) : Vanish L a := f.trans h
theorem Vanish.union (h : Vanish K a) (k : Vanish L a) : Vanish (K ∪ L) a := Set.union_subset h k

theorem Vanish.sub (h : Vanish K a) (k : Vanish K b) : Vanish K (a-b) := by
  intro x hx
  obtain ⟨U,o,u,t⟩ := h hx
  obtain ⟨V,w,v,s⟩ := k hx
  exact ⟨U ∩ V,o.inter w,⟨u,v⟩,
    (t.smaller Set.inter_subset_left).sub (s.smaller Set.inter_subset_right)⟩
theorem Vanish.neg (h : Vanish K a) : Vanish K (-a) := by
  rw [←zero_sub]
  exact (vanish_zero K).sub h
theorem Vanish.add (h : Vanish K a) (k : Vanish K b) : Vanish K (a+b) := by
  rw [←sub_neg_eq_add]
  exact h.sub k.neg
theorem Vanish.closed (h : Vanish K a) : Cocycle K a := by
  intro x hx
  obtain ⟨U,o,u,t⟩ := h hx
  exact ⟨U,o,u,t.diff⟩

theorem closed_zero (K : Set X) : Cocycle K (0 : Form X p) := (vanish_zero K).closed

theorem Cocycle.smaller (h : Cocycle K a) (f : L ⊆ K) : Cocycle L a := Vanish.smaller h f
theorem Cocycle.union (h : Cocycle K a) (k : Cocycle L a) : Cocycle (K ∪ L) a := Vanish.union h k
theorem Cocycle.sub (h : Cocycle K a) (k : Cocycle K b) : Cocycle K (a-b) := by
  rw [Cocycle,map_sub]
  exact Vanish.sub h k
theorem Cocycle.neg (h : Cocycle K a) : Cocycle K (-a) := by
  rw [Cocycle,map_neg]
  exact Vanish.neg h
theorem Cocycle.add (h : Cocycle K a) (k : Cocycle K b) : Cocycle K (a+b) := by
  rw [Cocycle,map_add]
  exact Vanish.add h k

theorem closed_of (K : Set X) (t : diff a = 0) : Cocycle K a := by
  rw [Cocycle,t]
  exact vanish_zero K
theorem closed_diff (K : Set X) (a : Form X p) : Cocycle K (diff a) := closed_of K (diff_sq _)
end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDExact
section


/-! # Exact cochains on germs -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}

def Boundary : {p : ℕ} → Form X p → Prop
  | 0, a => a = 0
  | _+1, a => ∃ b, diff b = a

theorem zero_boundary : Boundary (0 : Form X p) := by
  cases p with
  | zero => exact rfl
  | succ p => exact ⟨0,map_zero _⟩

theorem Boundary.closed (h : Boundary a) : diff a = 0 := by
  cases p with
  | zero =>
    change a = 0 at h
    rw [h,map_zero]
  | succ p =>
    obtain ⟨b,rfl⟩ := h
    exact diff_sq b

theorem Boundary.sub (h : Boundary a) (k : Boundary b) : Boundary (a-b) := by
  cases p with
  | zero =>
    change a = 0 at h
    change b = 0 at k
    exact show a-b = 0 by rw [h,k,sub_self]
  | succ p =>
    obtain ⟨x,rfl⟩ := h
    obtain ⟨y,rfl⟩ := k
    exact ⟨x-y,map_sub _ _ _⟩

def Exact (K : Set X) (a : Form X p) : Prop :=
  ∃ b : Form X p, Boundary b ∧ Vanish K (a-b)

theorem Vanish.exact (h : Vanish K a) : Exact K a :=
  ⟨0,zero_boundary,by rw [_root_.sub_zero]; exact h⟩

theorem boundary_exact (K : Set X) (h : Boundary a) : Exact K a :=
  ⟨a,h,by rw [sub_self]; exact vanish_zero K⟩

theorem diff_exact (K : Set X) (a : Form X p) : Exact K (diff a) :=
  boundary_exact K ⟨a,rfl⟩

theorem Exact.closed (h : Exact K a) : Cocycle K a := by
  obtain ⟨b,e,f⟩ := h
  rw [←sub_add_cancel a b]
  exact f.closed.add (closed_of K e.closed)

theorem Exact.sub (h : Exact K a) (k : Exact K b) : Exact K (a-b) := by
  obtain ⟨x,e,f⟩ := h
  obtain ⟨y,g,t⟩ := k
  exact ⟨x-y,e.sub g,by rw [sub_sub_sub_comm]; exact f.sub t⟩

theorem Exact.primitive {a : Form X (p+1)} (h : Exact K a) :
    ∃ b : Form X p, Vanish K (a-diff b) := by
  obtain ⟨_,⟨b,rfl⟩,e⟩ := h
  exact ⟨b,e⟩

theorem Exact.zero {a : Form X 0} (h : Exact K a) : Vanish K a := by
  obtain ⟨b,e,f⟩ := h
  change b = 0 at e
  rwa [e,_root_.sub_zero] at f

end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDPartition
section


/-! # Splitting germs at the intersection of two supports -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}

def localized (V : Set X) (a : Form X p) : Form X p :=
  FreeAbelianGroup.lift fun s ↦ if s (centre p) ∈ V then a (of s) else 0

theorem localized_of (V : Set X) (a : Form X p) (s : C(Simplex p,X)) :
    localized V a (of s) = if s (centre p) ∈ V then a (of s) else 0 :=
  FreeAbelianGroup.lift.of _ _

theorem zero_test (h : ∀ s : C(Simplex p,X), (∀ x, s x ∈ A) → a (of s) = 0) :
    ZeroOn A a := by
  intro c hc
  exact AddSubgroup.mem_bot.mp (support_test a ⊥ (fun s hs ↦
    AddSubgroup.mem_bot.mpr (h s hs)) hc)

theorem localized_off (V : Set X) (h : ZeroOn U a) : ZeroOn U (localized V a) := by
  refine zero_test fun s hs ↦ ?_
  rw [localized_of,h _ (support_of hs),ite_self]

theorem Vanish.split [NormalSpace X] (h : Vanish (K ∩ L) a) (hk : IsClosed K) (hl : IsClosed L) :
    ∃ b c : Form X p, a = b+c ∧ Vanish K b ∧ Vanish L c := by
  have f : Disjoint (K \ Off a) (L \ Off a) :=
    Set.disjoint_left.mpr fun _ u v ↦ u.2 (h ⟨u.1,v.1⟩)
  obtain ⟨U,V,o,t,i,j,g⟩ := normal_separation (hk.inter (off_open a).isClosed_compl) (hl.inter (off_open a).isClosed_compl) f
  refine ⟨localized V a,a-localized V a,(add_sub_cancel _ _).symm,?_,?_⟩
  · intro x hx
    by_cases e : x ∈ Off a
    · obtain ⟨W,p,q,r⟩ := e
      exact ⟨W,p,q,localized_off _ r⟩
    refine ⟨U,o,i ⟨hx,e⟩,zero_test fun s hs ↦ ?_⟩
    rw [localized_of,if_neg (Set.disjoint_left.mp g (hs _))]
  intro x hx
  by_cases e : x ∈ Off a
  · obtain ⟨W,p,q,r⟩ := e
    exact ⟨W,p,q,r.sub (localized_off _ r)⟩
  refine ⟨V,t,j ⟨hx,e⟩,zero_test fun s hs ↦ ?_⟩
  rw [AddMonoidHom.sub_apply,localized_of,if_pos (hs _),sub_self]

theorem Cocycle.split [NormalSpace X] (h : Cocycle (K ∩ L) a) (hk : IsClosed K)
    (hl : IsClosed L) : ∃ b c : Form X (p+1), diff a = b+c ∧ Vanish K b ∧ Vanish L c :=
  Vanish.split h hk hl

theorem boundary_union {r s : Form X (p+1)}
    (e : diff a = r+s) (h : Vanish K r) (k : Vanish L s) : Cocycle (K ∪ L) r := by
  apply h.closed.union
  rw [show r = diff a - s by rw [e,add_sub_cancel_right]]
  exact (closed_diff _ _).sub k.closed

end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDCapping
section


/-! # Capping small chains with a germ -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}

def Suitable (K : Set X) (a : Form X p) (U : Set X) := U ⊆ Kᶜ ∨ ZeroOn U a

theorem Vanish.covers (h : Vanish K a) (hk : IsClosed K) : Covers (Suitable K a) := by
  intro x
  by_cases e : x ∈ K
  · obtain ⟨U,o,k,u⟩ := h e
    exact ⟨U,o,k,Or.inr u⟩
  exact ⟨Kᶜ,hk.isOpen_compl,e,Or.inl Set.Subset.rfl⟩

theorem cap_support (h : p+q=d) {t : Chain X d} (a : Form X p)
    (ht : t ∈ tiny (Suitable K a) d) : capChain h a t ∈ supported Kᶜ q := by
  refine tiny_map _ _ ?_ ht
  rintro A g _ ⟨c,rfl⟩
  rw [cap_chain_natural]
  rcases g with f|f
  · exact support_mono f _ ⟨_,rfl⟩
  rw [f.pull,cap_vanish,map_zero]
  exact AddSubgroup.zero_mem _

theorem cap_valid (h : p+q=d) (a : Form X p) (t : Chain X (d+1))
    (ht : t ∈ tiny (Suitable K (diff a)) (d+1)) (he : boundary d t = 0) :
    Good Kᶜ (capChain (lastStep h) a t) := by
  have e := cap_boundary h a t
  rw [he,map_zero] at e
  have r : sign p • boundary q (capChain (lastStep h) a t) =
      -capChain (firstStep h) (diff a) t := eq_neg_of_add_eq_zero_left
        (by rw [add_comm]; exact e.symm)
  have g := (supported Kᶜ q).zsmul_mem
    ((supported Kᶜ q).neg_mem (cap_support (firstStep h) (diff a) ht)) (sign p)
  rw [←r,smul_smul,sign_sq,one_smul] at g
  exact g

theorem cap_null (h : p+q=d) (a : Form X p) (t : Chain X (d+2))
    (ht : t ∈ tiny (Suitable K (diff a)) (d+2)) :
    capChain (lastStep h) a (boundary (d+1) t) ∈ nulls Kᶜ (q+1) := by
  rw [cap_boundary]
  exact (nulls _ _).add_mem (trivial_support (cap_support _ (diff a) ht))
    ((nulls _ _).zsmul_mem (trivial_bdy _ _) _)

theorem cap_change (h : p+q=d) (a : Form X p) (g : Covers (Suitable K (diff a)))
    {t s : Chain X (d+1)} (ht : t ∈ tiny (Suitable K (diff a)) (d+1))
    (hs : s ∈ tiny (Suitable K (diff a)) (d+1)) (b : Chain X (d+2))
    (e : boundary (d+1) b = t-s) :
    capChain (lastStep h) a t - capChain (lastStep h) a s ∈ nulls Kᶜ (q+1) := by
  obtain ⟨k,hk⟩ := (tiny_cut g b).exists
  have u := cap_null h a _ ((tiny _ _).sub_mem hk (filler ((tiny _ _).sub_mem ht hs) k))
  have v : boundary d (t-s) = 0 := by rw [←e,square]
  rw [map_sub (boundary _),cut_boundary,e,deformation,v,map_zero,_root_.sub_zero,
    sub_sub_cancel] at u
  rw [←map_sub]
  exact u

end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDDualise
section


/-! # The eventual class of a cap product -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}

variable {x y : GroupAt K q} {z : cycles X d} {h : p+q=d}

def evaluate (z : cycles X d) (h : p+q=d) (a : Form X p) (k : ℕ) :=
  capChain (lastStep h) a (cut k (d+1) z.val)

def Emits (z : cycles X d) (h : p+q=d) (a : Form X p) (x : GroupAt K q) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ g : Good Kᶜ (evaluate z h a k), box g = x

theorem Emits.unique (f : Emits z h a x) (g : Emits z h a y) : x = y := by
  obtain ⟨_,⟨_,rfl⟩,_,e⟩ := (f.and g).exists
  exact e

theorem cycle_cut (z : cycles X d) (k : ℕ) :
    boundary d (cut k (d+1) z.val) = 0 := by rw [cut_boundary,show boundary _ z.val = 0 from z.prop,map_zero]

theorem cycle_change (z : cycles X d) (k : ℕ) :
    boundary (d+1) (fillIn k (d+1) z.val) = cut k (d+1) z.val - z.val := by
  rw [deformation,show boundary _ z.val = 0 from z.prop,map_zero,_root_.sub_zero]

theorem exists_emission (z : cycles X d) (h : p+q=d) (hk : IsClosed K) (ha : Cocycle K a) :
    ∃ x : GroupAt K q, Emits z h a x := by
  have f := Vanish.covers ha hk
  have g := tiny_cut f z.val
  obtain ⟨k,hk'⟩ := g.exists
  refine ⟨box (cap_valid h a _ hk' (cycle_cut z k)),?_⟩
  unfold Emits
  filter_upwards [g] with l hl
  refine ⟨cap_valid h a _ hl (cycle_cut z l),?_⟩
  rw [same]
  exact cap_change h a f hl hk' (fillIn l _ z.val - fillIn k _ z.val)
    (by rw [map_sub,cycle_change,cycle_change,sub_sub_sub_cancel_right])

def dual (z : cycles X d) (h : p+q=d) (hk : IsClosed K) (ha : Cocycle K a) :
    GroupAt K q := (exists_emission z h hk ha).choose

theorem emits (z : cycles X d) (h : p+q=d) (hk : IsClosed K) (ha : Cocycle K a) :
    Emits z h a (dual z h hk ha) := (exists_emission z h hk ha).choose_spec

theorem Emits.shrink (f : Emits z h a x) (i : L ⊆ K) :
    Emits z h a (Supports.shrink i q x) := by
  unfold Emits at *
  filter_upwards [f] with k t
  obtain ⟨g,rfl⟩ := t
  exact ⟨_,(shrink_box i g).symm⟩

theorem dual_shrink (z : cycles X d) (h : p+q=d) (hk : IsClosed K) (hl : IsClosed L)
    (ha : Cocycle K a) (i : L ⊆ K) :
    shrink i q (dual z h hk ha) = dual z h hl (ha.smaller i) :=
  ((emits z h hk ha).shrink i).unique (emits z h hl _)
end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDLinear
section


/-! # Linearity on germ cocycles -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}
variable {x y : GroupAt K q} {z : cycles X d} {h : p+q=d}

theorem box_sub {a b c : Chain X (n+1)} (ga : Good A a) (gb : Good A b) (e : c = a-b) :
    ∃ g : Good A c, box g = box ga - box gb := by
  subst c
  let u : Pair.Z A n := ⟨a,ga⟩
  let v : Pair.Z A n := ⟨b,gb⟩
  exact ⟨(u-v).prop,map_sub (proj A n) u v⟩

theorem box_smul {a c : Chain X (n+1)} (r : ℤ) (ga : Good A a) (e : c = r • a) :
    ∃ g : Good A c, box g = r • box ga := by
  subst c
  let u : Pair.Z A n := ⟨a,ga⟩
  exact ⟨(r • u).prop,map_zsmul (proj A n) r u⟩

theorem Emits.sub (f : Emits z h a x) (g : Emits z h b y) : Emits z h (a-b) (x-y) := by
  unfold Emits at *
  filter_upwards [f,g] with k u v
  obtain ⟨ga,rfl⟩ := u
  obtain ⟨gb,rfl⟩ := v
  exact box_sub ga gb (map_sub (capAt (lastStep h) (cut k _ z.val)) a b)

theorem Emits.smul (r : ℤ) (f : Emits z h a x) : Emits z h (r • a) (r • x) := by
  unfold Emits at *
  filter_upwards [f] with k u
  obtain ⟨ga,rfl⟩ := u
  exact box_smul r ga (map_zsmul (capAt (lastStep h) (cut k _ z.val)) r a)

theorem Emits.add (f : Emits z h a x) (g : Emits z h b y) : Emits z h (a+b) (x+y) := by
  simpa only [neg_one_smul,sub_neg_eq_add] using f.sub (g.smul (-1))

theorem Cocycle.smul (r : ℤ) (ha : Cocycle K a) : Cocycle K (r • a) := by
  rw [Cocycle,map_zsmul]
  intro x hx
  obtain ⟨U,u,t,g⟩ := ha hx
  exact ⟨U,u,t,fun c hc ↦ by rw [AddMonoidHom.smul_apply,g c hc,smul_zero]⟩

theorem dual_sub (z : cycles X d) (h : p+q=d) (hk : IsClosed K)
    (ha : Cocycle K a) (hb : Cocycle K b) :
    dual z h hk (ha.sub hb) = dual z h hk ha - dual z h hk hb :=
  (emits _ _ _ _).unique ((emits z h hk ha).sub (emits z h hk hb))

theorem dual_add (z : cycles X d) (h : p+q=d) (hk : IsClosed K)
    (ha : Cocycle K a) (hb : Cocycle K b) :
    dual z h hk (ha.add hb) = dual z h hk ha + dual z h hk hb :=
  (emits _ _ _ _).unique ((emits z h hk ha).add (emits z h hk hb))

theorem dual_smul (z : cycles X d) (h : p+q=d) (hk : IsClosed K)
    (r : ℤ) (ha : Cocycle K a) :
    dual z h hk (ha.smul r) = r • dual z h hk ha :=
  (emits _ _ _ _).unique ((emits z h hk ha).smul r)
end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDActual
section


/-! # Exact cochains and comparison with the fixed singular cap -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

variable {a b c : Form X p}
variable {x y : GroupAt K q} {z : cycles X d} {h : p+q=d}

theorem Vanish.dual_zero (ha : Vanish K a) (z : cycles X d) (h : p+q=d) (hk : IsClosed K) :
    dual z h hk ha.closed = 0 := by
  obtain ⟨k,⟨g,e⟩,t⟩ := ((emits z h hk ha.closed).and (tiny_cut (ha.covers hk) z.val)).exists
  exact e.symm.trans ((zero g).mpr (trivial_support (cap_support _ a t)))

theorem dual_diff (z : cycles X d) (h : p+1+q=d) (hk : IsClosed K) (a : Form X p) :
    dual z h hk (closed_diff K a) = 0 := by
  obtain ⟨k,g,e⟩ := (emits z h hk (closed_diff K a)).exists
  have t : p+(q+1)=d := by omega
  have eq := cap_boundary t a (cut k (d+1) z.val)
  rw [cycle_cut,map_zero,eq_comm,add_eq_zero_iff_eq_neg] at eq
  refine e.symm.trans ((zero g).mpr ?_)
  change capChain (firstStep t) (a.comp (boundary p)) (cut k (d+1) z.val) ∈ _
  rw [eq]
  exact (nulls _ _).neg_mem ((nulls _ _).zsmul_mem (trivial_bdy _ _) _)

theorem Boundary.dual_zero (g : Boundary a) (z : cycles X d) (h : p+q=d)
    (hk : IsClosed K) : dual z h hk (closed_of K g.closed) = 0 := by
  cases p with
  | zero =>
    change a = 0 at g
    subst a
    exact (vanish_zero K).dual_zero _ _ _
  | succ p =>
    obtain ⟨b,rfl⟩ := g
    exact dual_diff _ _ _ _

theorem Exact.dual_zero (ha : Exact K a) (z : cycles X d) (h : p+q=d) (hk : IsClosed K) :
    dual z h hk ha.closed = 0 := by
  obtain ⟨b,hb,t⟩ := ha
  have e := t.dual_zero z h hk
  have g := t.closed.add (closed_of K hb.closed)
  rw [sub_add_cancel] at g
  rw [dual_sub z h hk g (closed_of K hb.closed),hb.dual_zero,_root_.sub_zero] at e
  exact e

theorem dual_congr (z : cycles X d) (h : p+q=d) (hk : IsClosed K)
    (ha : Cocycle K a) (hb : Cocycle K b) (f : Exact K (a-b)) :
    dual z h hk ha = dual z h hk hb :=
  sub_eq_zero.mp ((dual_sub z h hk ha hb).symm.trans (f.dual_zero _ _ _))

theorem actual (z : cycles X d) (h : p+1+q=d) (hk : IsClosed K) (a : Integral.closed X p) :
    dual z h hk (closed_of K (show diff a.val = 0 from Integral.vanishes a)) =
      value K q (cap (lastStep h) (cl d z) (cls p a)) := by
  obtain ⟨k,g,e⟩ := (emits z h hk (closed_of K (show diff a.val = 0 from Integral.vanishes a))).exists
  rw [←e,cap_classes]
  let t := capCycles (lastStep h) z a
  change box g = box ((incl Kᶜ q t).prop)
  rw [same]
  have f := cap_boundary (lastStep h) a.val (fillIn k (d+1) z.val)
  rw [cycle_change,Integral.vanishes,cap_vanish,zero_add,map_sub] at f
  exact f.symm ▸ (nulls _ _).zsmul_mem (trivial_bdy _ _) _

end Germ

end BUFM.Singular.Central.Join
end


end


-- RedDConnecting
section


/-! # The Mayer–Vietoris connecting map in terms of supported chains -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

namespace Germ
open Integral Supports Rel FreeAbelianGroup Filter Topology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {K L U V A B : Set X} {p q d n i j : ℕ} {F : Set X → Prop}

/-- A relation among homology classes described by chains.
The sign is fixed by using the summand supported off K. -/
def Connects (K L : Set X) (x : GroupAt (K ∩ L) (n+1)) (y : GroupAt (K ∪ L) n) : Prop :=
  ∃ (c : Chain X (n+2)) (u v : Chain X (n+1)),
    ∃ (hc : Good (K ∩ L)ᶜ c) (hu : Good (K ∪ L)ᶜ u),
    boundary (n+1) c = u+v ∧ u ∈ supported Kᶜ (n+1) ∧ v ∈ supported Lᶜ (n+1) ∧
    box hc = x ∧ box hu = y

theorem Connects.kernel {x : GroupAt (K ∩ L) (n+1)}
    (e : Connects K L x 0) :
    ∃ (a : GroupAt K (n+1)) (b : GroupAt L (n+1)),
      x = shrink Set.inter_subset_left (n+1) a + shrink Set.inter_subset_right (n+1) b := by
  obtain ⟨c,u,v,g,h,he,hu,hv,rfl,t⟩ := e
  obtain ⟨_,⟨a,rfl⟩,w,hw,t⟩ := AddSubgroup.mem_sup.mp ((zero h).mp t)
  have k : Good Kᶜ a := by
    rw [Good,show boundary (n+1) a = u-w from eq_sub_iff_add_eq.mpr t]
    exact (supported _ _).sub_mem hu (support_mono
      (Set.compl_subset_compl.mpr Set.subset_union_left) _ hw)
  have l : Good Lᶜ (c-a) := by
    rw [Good,map_sub,he,←t,add_assoc _ w v,add_sub_cancel_left]
    exact (supported _ _).add_mem
      (support_mono (Set.compl_subset_compl.mpr Set.subset_union_right) _ hw) hv
  refine ⟨box k,box l,?_⟩
  rw [shrink_box,shrink_box,box,box,box,←map_add]
  exact congrArg (proj _ _) (Subtype.ext (add_sub_cancel a c).symm)

theorem Connects.lift (y : GroupAt (K ∪ L) n)
    (e : shrink Set.subset_union_left n y = 0)
    (f : shrink Set.subset_union_right n y = 0) :
    ∃ x : GroupAt (K ∩ L) (n+1), Connects K L x y := by
  obtain ⟨t,g,rfl⟩ := rep y
  rw [shrink_box,zero] at e f
  obtain ⟨_,⟨a,rfl⟩,u,hu,ea⟩ := AddSubgroup.mem_sup.mp e
  obtain ⟨_,⟨b,rfl⟩,v,hv,eb⟩ := AddSubgroup.mem_sup.mp f
  have eq : boundary (n+1) (b-a) = u + -v := by
    rw [map_sub,show boundary (n+1) b = t-v from eq_sub_iff_add_eq.mpr eb,
      show boundary (n+1) a = t-u from eq_sub_iff_add_eq.mpr ea]
    abel
  have gc : Good (K ∩ L)ᶜ (b-a) := by
    rw [Good,eq]
    exact (supported _ _).add_mem
      (support_mono (Set.compl_subset_compl.mpr Set.inter_subset_left) _ hu)
      ((supported _ _).neg_mem
        (support_mono (Set.compl_subset_compl.mpr Set.inter_subset_right) _ hv))
  have gu : Good (K ∪ L)ᶜ u := by
    rw [Good,←ea,map_add,square,zero_add] at g
    exact g
  refine ⟨box gc,b-a,u,-v,gc,gu,eq,hu,(supported _ _).neg_mem hv,rfl,?_⟩
  rw [same,←ea,show u - (boundary (n+1) a + u) = -(boundary (n+1) a) by abel]
  exact (nulls _ _).neg_mem (trivial_bdy _ _)
end Germ

end BUFM.Singular.Central.Join
end


end
