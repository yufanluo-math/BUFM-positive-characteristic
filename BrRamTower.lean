import CoreBatch18131



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

namespace KRam
variable {p b n : ℕ} [Fact p.Prime]

variable {G : Type u} [Group G] [TopologicalSpace G] {S : Set (Place K)}
    {π : GK K →* G} {a x y : Scalars K} {H J : Subgroup (GK K)}

open PadicInt

lemma infinite_at (p : ℕ) [Fact p.Prime] (hw : Above w v) :
    ∃ g ∈ decomp w, ¬ IsOfFinOrder (epsilon K p g) := by
  by_cases h : (p : OK K) ∈ v.val
  · let F : IntermediateField ℚ K := ⊥
    haveI := NumberField.of_module_finite ℚ F
    have hF : Module.finrank ℚ F = 1 := IntermediateField.finrank_bot
    obtain ⟨g,hg⟩ := Completions.infinite_inertia (FieldView.choose F K)
      (Rational.rational_inertia F hF p) h hw
    exact ⟨g.val,inertia_le _ g.prop,hg⟩
  obtain ⟨g,hg⟩ := IntegralLevels.frobenius v w hw
  refine ⟨g,frob_decomp hg,?_⟩
  intro e
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp e
  have hv : (epsilon K p g).val = Primes.norm v :=
    frobenius_law K p ⟨v,w,g,hg⟩ (prime_below h)
  have ha := congrArg Units.val he
  rw [Units.val_pow_eq_pow_val,hv,Units.val_one] at ha
  have h' : Primes.norm v ^ n = 1 := by exact_mod_cast ha
  exact norm_ne_one _ ((pow_eq_one_iff hn.ne').mp h')

def level (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) :
    GK K →* (ZMod (p^n))ˣ :=
  (Units.map (toZModPow n).toMonoidHom).comp (epsilon K p)

lemma level_val (p n : ℕ) [Fact p.Prime] (g : GK K) :
    (level K p n g).val = toZModPow n (epsilon K p g).val := rfl

lemma level_open (K : Type u) [Field K] (p n : ℕ) [Fact p.Prime] :
    IsOpen ((level K p n).ker : Set (GK K)) := by
  have hl : IsLocallyConstant (level K p n) :=
    IsLocallyConstant.desc _ Units.val
      ((finite_levels (show Continuous (Primes.cyclotomic K p) from
        Units.continuous_val.comp (epsilon_continuous K))) n) (fun _ _ he ↦ Units.ext he)
  exact hl.isOpen_fiber 1

lemma lower_level {i j : ℕ} (hij : i ≤ j) {g : GK K} (h : g ∈ (level K p j).ker) :
    g ∈ (level K p i).ker := by
  apply Units.ext
  rw [level_val,Units.val_one,← cast_toZModPow i j hij,
    ← level_val,show level K p j g = 1 from h,Units.val_one]
  simpa only [map_one] using cast_toZModPow i j hij (1 : ℤ_[p])

lemma detects_neg (p : ℕ) [Fact p.Prime] :
    ∃ i : ℕ, toZModPow i (-1 : ℤ_[p]) ≠ 1 := by
  by_contra! h
  have he : (-1:ℤ_[p]) = 1 := ext_of_toZModPow.mp (fun i ↦ by rw [h,map_one])
  have : (2:ℤ_[p]) = 0 := by rw [one_add_one_eq_two.symm,← neg_eq_iff_add_eq_zero];exact he
  exact two_ne_zero this

lemma large_level (b : ℕ) {e : ℤ_[p]ˣ} (he : ¬ IsOfFinOrder e) :
    ∃ i : ℕ, ∀ m : ℕ, (toZModPow i e.val)^m = 1 → p^b ∣ m := by
  have hp : p.Prime := Fact.out
  let x : ℤ_[p] := e.val ^ (p-1)
  have hx : toZMod x = 1 := by
    rw [show x = e.val ^ (p-1) from rfl,map_pow]
    exact ZMod.pow_card_sub_one_eq_one (e.isUnit.map toZMod).ne_zero
  obtain ⟨i,hi⟩ : ∃ i, (toZModPow i x)^(p^b) ≠ 1 := by
    by_contra! hn
    have hm : x^(p^b) = 1 := ext_of_toZModPow.mp (fun i ↦ by rw [map_pow,hn,map_one])
    apply he
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨(p-1)*p^b,Nat.mul_pos (by have := hp.one_lt;omega) (pow_pos hp.pos b),Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val,pow_mul]
    exact hm
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow hp).mp
    (orderOf_dvd_of_pow_eq_one (Polar.cyclo_exponent (b:=i) hx))
  have hbr : b ≤ r := by
    by_contra! hr'
    apply hi
    exact orderOf_dvd_iff_pow_eq_one.mp (hr.symm ▸ Nat.pow_dvd_pow p hr'.le)
  refine ⟨i,fun m hm ↦ (Nat.pow_dvd_pow p hbr).trans ?_⟩
  rw [← hr]
  apply orderOf_dvd_of_pow_eq_one
  rw [show x = e.val ^ (p-1) from rfl,map_pow,← pow_mul,mul_comm,pow_mul,hm,one_pow]

end KRam

end BUFM.PositiveBG.GlobalBrauer
end


