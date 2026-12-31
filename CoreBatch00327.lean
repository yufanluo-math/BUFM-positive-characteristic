import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Henselian
import CoreBatch00300
import CoreBatch00313
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import BUFM.AffineOrigin
import CoreBatch00260
import CoreBatch00288


-- Positive.ValuationIntegerPowers
section



/-! # Powers of the maximal ideal measured by an integer-valued valuation -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.LocalIntegers
open Filter Topology IsLocalRing Multiplicative
universe u
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 330000

abbrev Values := WithZero (Multiplicative ℤ)
def radius : Values := ↑(ofAdd (-1 : ℤ))

theorem radius_pos : 0 < radius := bot_lt_iff_ne_bot.mpr WithZero.coe_ne_zero

theorem discrete (z : Values) : z < 1 ↔ z ≤ radius := by
  cases z using WithZero.recZeroCoe with
  | zero => exact iff_of_true zero_lt_one radius_pos.le
  | coe a =>
    rw [radius,← WithZero.coe_one,WithZero.coe_lt_coe,WithZero.coe_le_coe]
    change a.toAdd < (0:ℤ) ↔ a.toAdd ≤ -1
    omega

theorem radius_lt : radius < 1 := (discrete _).mpr le_rfl

theorem powers_small {z : Values} (hz : z ≠ 0) : ∃ n : ℕ, radius^n < z := by
  obtain ⟨a,rfl⟩ := WithZero.ne_zero_iff_exists.mp hz
  refine ⟨(-a.toAdd).toNat + 1,?_⟩
  rw [radius,← WithZero.coe_pow,WithZero.coe_lt_coe,← ofAdd_nsmul]
  change (((-a.toAdd).toNat+1:ℕ) • (-1:ℤ)) < a.toAdd
  rw [nsmul_eq_mul]
  omega

variable {L : Type u} [Field L] (w : Valuation L Values)

theorem dvd_iff (x y : w.valuationSubring) (hy : y.val ≠ 0) :
    y ∣ x ↔ w x.val ≤ w y.val := by
  constructor
  · rintro ⟨z,rfl⟩
    change w (y.val*z.val) ≤ _
    rw [map_mul]
    exact mul_le_of_le_one_right bot_le z.prop
  intro h
  have hv : x.val/y.val ∈ w.valuationSubring := by
    rw [w.mem_valuationSubring_iff,w.map_div,div_le_one₀
      (bot_lt_iff_ne_bot.mpr ((w.ne_zero_iff).mpr hy))]
    exact h
  exact ⟨⟨_,hv⟩,Subtype.ext (mul_div_cancel₀ _ hy).symm⟩

variable {w} {π : w.valuationSubring} (hπ : w π.val = radius)
include hπ

theorem generator : maximalIdeal w.valuationSubring = Ideal.span {π} := by
  have hn : π.val ≠ 0 := (w.ne_zero_iff).mp (hπ ▸ radius_pos.ne' : w π.val ≠ 0)
  ext x
  rw [w.mem_maximalIdeal_iff,discrete,Ideal.mem_span_singleton,dvd_iff w _ π hn,hπ]

theorem power_iff (n : ℕ) (x : w.valuationSubring) :
    x ∈ (maximalIdeal w.valuationSubring)^n ↔ w x.val ≤ radius^n := by
  have hn : π.val ≠ 0 := (w.ne_zero_iff).mp (hπ ▸ radius_pos.ne' : w π.val ≠ 0)
  rw [generator hπ,Ideal.span_singleton_pow,Ideal.mem_span_singleton,
    dvd_iff w _ _ (show (π^n).val ≠ 0 from pow_ne_zero n hn)]
  change w x.val ≤ w (π.val^n) ↔ _
  rw [map_pow,hπ]

theorem congruent (n : ℕ) (x y : w.valuationSubring) :
    x ≡ y [SMOD (maximalIdeal w.valuationSubring)^n • (⊤ : Ideal w.valuationSubring)] ↔
      w (x.val-y.val) ≤ radius^n := by
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,power_iff hπ]
  rfl

end BUFM.PositiveBG.SinglePlace.Induction.LocalIntegers

end
end


-- Positive.CompleteLocalIntegers
section


/-! # Adic completeness of the ring of integers in a complete discretely valued field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.LocalIntegers
open Filter Topology IsLocalRing Multiplicative
universe u
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 330000


variable {L : Type u} [Field L] [Valued L Values]

abbrev W (L : Type u) [Field L] [Valued L Values] : Valuation L Values := Valued.v
abbrev D (L : Type u) [Field L] [Valued L Values] := (W L).valuationSubring

variable {π : D L} (hπ : W L π.val = radius)
include hπ

theorem separated : IsHausdorff (maximalIdeal (D L)) (D L) := by
  constructor
  intro x hx
  apply Subtype.ext
  change x.val = 0
  by_contra h
  obtain ⟨n,hn⟩ := powers_small (((W L).ne_zero_iff).mpr h)
  have hu := (congruent hπ n x 0).mp (hx n)
  change W L (x.val-0) ≤ _ at hu
  rw [sub_zero] at hu
  exact (not_le.mpr hn) hu

omit hπ in
theorem metric_cauchy (f : ℕ → L)
    (hf : ∀ m n : ℕ, m ≤ n → W L (f m - f n) ≤ radius^m) : CauchySeq f := by
  apply Valued.cauchy_iff.mpr
  refine ⟨inferInstance,fun γ ↦ ?_⟩
  obtain ⟨a,ha⟩ := powers_small γ.ne_zero
  refine ⟨f '' Set.Ici a,mem_map.mpr (mem_atTop_sets.mpr
    ⟨a,fun i hi ↦ ⟨i,hi,rfl⟩⟩),?_⟩
  rintro _ ⟨m,hm,rfl⟩ _ ⟨n,hn,rfl⟩
  rcases le_total n m with h|h
  · exact lt_of_le_of_lt ((hf n m h).trans
      (pow_le_pow_of_le_one radius_pos.le radius_lt.le hn)) ha
  rw [Valued.v.map_sub_swap]
  exact lt_of_le_of_lt ((hf m n h).trans
    (pow_le_pow_of_le_one radius_pos.le radius_lt.le hm)) ha

omit hπ in
theorem limit_estimate {x : L} {f : ℕ → L} (ht : Tendsto f atTop (𝓝 x))
    (hf : ∀ m n : ℕ, m ≤ n → W L (f m - f n) ≤ radius^m) (m : ℕ) :
    W L (f m - x) ≤ radius^m := by
  have he : ∀ᶠ n in atTop, W L (f n - x) < radius^m := by
    have h : {y : L | W L (y-x) < radius^m} ∈ 𝓝 x :=
      Valued.mem_nhds.mpr ⟨Units.mk0 _ (pow_ne_zero m radius_pos.ne'),Set.Subset.rfl⟩
    exact ht h
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop m).and he).exists
  rw [← sub_sub_sub_cancel_right (f m) x (f n)]
  refine ((W L).map_sub _ _).trans (max_le (hf m n hn) ?_)
  rw [(W L).map_sub_swap]
  exact hn'.le

theorem complete [CompleteSpace L] : IsAdicComplete (maximalIdeal (D L)) (D L) := by
  haveI := separated hπ
  suffices IsPrecomplete (maximalIdeal (D L)) (D L) from ⟨⟩
  constructor
  intro f hf
  let z (k : ℕ) := (f k).val
  have hh (m n : ℕ) (h : m ≤ n) : W L (z m - z n) ≤ radius^m :=
    (congruent hπ _ _ _).mp (hf h)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (metric_cauchy z hh)
  have hu : x ∈ D L := by
    have h := limit_estimate hx hh 0
    rw [pow_zero] at h
    change W L x ≤ 1
    rw [← sub_sub_cancel (z 0) x]
    exact ((W L).map_sub _ _).trans (max_le (f 0).prop h)
  exact ⟨⟨x,hu⟩,fun n ↦ (congruent hπ n _ _).mpr (limit_estimate hx hh n)⟩

end BUFM.PositiveBG.SinglePlace.Induction.LocalIntegers

end
end


-- Positive.CompactCompleteIntegers
section


/-! # Compactness of a complete valuation ring with finite residue field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.LocalIntegers
open Filter Topology IsLocalRing Multiplicative
universe u
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 330000


variable {L : Type u} [Field L] [Valued L Values]
    {π : D L} (hπ : W L π.val = radius)

include hπ

theorem finite_cover [Finite (ResidueField (D L))] (n : ℕ) :
    ∃ S : Set (D L), S.Finite ∧ ∀ x : D L, ∃ y ∈ S, W L (x.val-y.val) ≤ radius^n := by
  induction n with
  | zero =>
    refine ⟨{0},Set.finite_singleton _,fun x ↦ ⟨0,rfl,?_⟩⟩
    change W L (x.val-0) ≤ _
    rw [sub_zero,pow_zero]
    exact x.prop
  | succ n ih =>
    obtain ⟨S,hS,hs⟩ := ih
    choose r hr using (residue_surjective (R:=D L))
    let f (a b : D L) := a + π*b
    refine ⟨Set.image2 f (Set.range r) S,(Set.finite_range r).image2 _ hS,fun x ↦ ?_⟩
    let a := r (residue _ x)
    have hm : x - a ∈ maximalIdeal (D L) := by
      rw [← residue_eq_zero_iff,map_sub,hr,sub_self]
    rw [generator hπ,Ideal.mem_span_singleton] at hm
    obtain ⟨z,hz⟩ := hm
    obtain ⟨b,hb,h⟩ := hs z
    refine ⟨f a b,⟨a,⟨_,rfl⟩,b,hb,rfl⟩,?_⟩
    have he : x - f a b = π*(z-b) := by dsimp only [f];rw [← sub_sub,hz,mul_sub]
    change W L (x - f a b : D L).val ≤ _
    rw [he]
    change W L (π.val*(z.val-b.val)) ≤ _
    rw [map_mul,hπ,pow_succ']
    exact mul_le_mul_of_nonneg_left h radius_pos.le

theorem compact [CompleteSpace L] [Finite (ResidueField (D L))] :
    CompactSpace (D L) := by
  apply isCompact_iff_compactSpace.mp
  rw [isCompact_iff_totallyBounded_isComplete]
  constructor
  · intro d hd
    obtain ⟨γ,_,hγ⟩ := (Valued.hasBasis_uniformity L Values).mem_iff.mp hd
    obtain ⟨n,hn⟩ := powers_small γ.ne_zero
    obtain ⟨S,hS,hs⟩ := finite_cover hπ n
    refine ⟨Subtype.val '' S,hS.image _,fun x hx ↦ ?_⟩
    obtain ⟨y,hy,h⟩ := hs ⟨x,hx⟩
    apply Set.mem_iUnion₂.mpr
    refine ⟨y.val,⟨y,hy,rfl⟩,hγ ?_⟩
    change W L (y.val-x) < _
    rw [(W L).map_sub_swap]
    exact lt_of_le_of_lt h hn
  apply IsClosed.isComplete
  refine isClosed_iff_frequently.mpr (fun x hx ↦ ?_)
  change W L x ≤ 1
  by_cases h : W L x = 0
  · rw [h]; exact bot_le
  obtain ⟨y,hy,hy'⟩ := (hx.and_eventually (Valued.loc_const h)).exists
  exact (show W L y = W L x from hy') ▸ (show W L y ≤ 1 from hy)

end BUFM.PositiveBG.SinglePlace.Induction.LocalIntegers

end
end


-- Positive.InitialEquations
section


/-! # The ordered ideals generated by initial segments of a finite list -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 115000


variable (y : Fin n → B)

def preceding (k : ℕ) : Ideal B := Ideal.span (y '' {i | i.val < k})

theorem zero : preceding y 0 = ⊥ := by simp [preceding]

theorem last : preceding y n = equations y := by
  have he : {i : Fin n | i.val < n} = Set.univ := Set.eq_univ_of_forall fun i ↦ i.isLt
  rw [preceding,he,Set.image_univ,equations]

theorem before (j : Fin n) : preceding y j.val = Ideal.span (y '' Set.Iio j) := rfl

theorem after (j : Fin n) : preceding y (j.val+1) = preceding y j.val ⊔ Ideal.span {y j} := by
  have he : {i : Fin n | i.val < j.val+1} = {i : Fin n | i.val < j.val} ∪ {j} := by
    ext i
    simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_singleton_iff,Fin.ext_iff]
    omega
  rw [preceding,he,Set.image_union,Set.image_singleton,Ideal.span_union,preceding]

theorem le_last (k : ℕ) : preceding y k ≤ equations y :=
  Ideal.span_mono (Set.image_subset_range _ _)

theorem map_preceding (q : B →+* D) (k : ℕ) :
    preceding (q ∘ y) k = Ideal.map q (preceding y k) := by
  rw [preceding,Set.image_comp,preceding,Ideal.map_span]

theorem criterion : Sequence y ↔ equations y ≠ ⊤ ∧
    ∀ j : Fin n, RegularMod (preceding y j.val) (y j) := by
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun h j t ht ↦ h j t (mem_colon.mp ht), fun h j t ht ↦ h j (mem_colon.mpr ht)⟩

end BUFM.Geometry.FlatCut

end
end


-- Positive.FlatSequencesProved
section


/-! # The local regular-sequence criterion for a flat ring homomorphism -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 115000


variable [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing B] {y : Fin n → B}

omit [IsNoetherianRing A] [IsNoetherianRing B] in
theorem special_condition (h : Sequence (special f ∘ y)) :
    equations y ≠ ⊤ ∧
      ∀ j : Fin n, RegularMod (preceding y j.val ⊔ Ideal.map f (closed f)) (y j) := by
  let q := special f
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  obtain ⟨he,hr⟩ := (criterion _).mp h
  rw [← last,map_preceding,last] at he
  constructor
  · exact fun e ↦ he (by rw [e,Ideal.map_top])
  · intro j
    have h' := hr j
    rw [map_preceding,Function.comp_apply,regular_quotient hq,
      show RingHom.ker q = _ from Ideal.mk_ker] at h'
    exact h'

theorem cuts (hf : Flat f) (h : Sequence (special f ∘ y)) :
    Sequence y ∧ quotFlat f (equations y) := by
  obtain ⟨he,hr⟩ := special_condition h
  have one (j : Fin n) := step (ne_top_of_le_ne_top he (le_last y j.val)) (after y j)
    (f:=f) (x:=y j)
  have hi (k : ℕ) (hk : k ≤ n) : quotFlat f (preceding y k) := by
    induction k with
    | zero => rw [zero]; exact flat_zero hf
    | succ k ih =>
      let j : Fin n := ⟨k,hk⟩
      exact (one j (ih (Nat.le_of_succ_le hk)) (hr j)).2
  exact ⟨(criterion y).mpr ⟨he,fun j ↦ (one j (hi _ j.isLt.le) (hr j)).1⟩,
    last y ▸ hi n le_rfl⟩

theorem flat_sequence : FlatSequence.{u} := by
  intro A B _ _ _ _ _ n f y hf h
  exact cuts hf h

end BUFM.Geometry.FlatCut

end
end


-- Positive.RegularDimensionLower
section





/-! # A regular sequence lowers dimension by at least its length -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 115000

open Parameters Parameters.Punctured
variable {y : Fin n → A} {d : ℕ}


theorem nonzerodivisor {t : A} (h : RegularMod I t) :
    Ideal.Quotient.mk I t ∈ nonZeroDivisors (A ⧸ I) := by
  rw [mem_nonZeroDivisors_iff]
  intro z hz
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (h (mem_colon.mpr hz))

theorem decrease (hy : Sequence y) (j : Fin n) :
    ringKrullDim (A ⧸ preceding y (j.val+1)) + 1 ≤ ringKrullDim (A ⧸ preceding y j.val) := by
  have ht : preceding y j.val ≤ preceding y (j.val+1) := by rw [after];exact le_sup_left
  refine ringKrullDim_succ_le_of_surjective _ (Ideal.Quotient.factor_surjective ht)
    (nonzerodivisor (((criterion y).mp hy).2 j)) ?_
  rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem,after]
  exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))

theorem lower (hy : Sequence y) :
    ringKrullDim (A ⧸ equations y) + n ≤ ringKrullDim A := by
  have aux (k : ℕ) (hk : k ≤ n) :
      ringKrullDim (A ⧸ preceding y k) + k ≤ ringKrullDim A := by
    induction k with
    | zero => rw [zero,Nat.cast_zero,add_zero,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)]
    | succ k ih =>
      rw [Nat.cast_succ,add_comm (k : WithBot ℕ∞),← add_assoc]
      exact (add_le_add_right (decrease hy ⟨k,hk⟩) _).trans (ih (Nat.le_of_succ_le hk))
  rw [← last]
  exact aux n le_rfl

end BUFM.Geometry.FlatCut

end
end


-- Positive.LiftParameterCut
section


/-! # Lifting a system of parameters through a quotient -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 115000

open Parameters Parameters.Punctured
variable {y : Fin n → A} {d : ℕ}


variable [IsLocalRing A] [IsNoetherianRing A]

theorem lift (h : equations y ≠ ⊤) (hd : ringKrullDim (A ⧸ equations y) = d) :
    ∃ a : Fin (n+d) → A, maximalIdeal A ∈ (equations a).minimalPrimes := by
  haveI := Ideal.Quotient.nontrivial h
  let q := Ideal.Quotient.mk (equations y)
  let D := A ⧸ equations y
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  haveI := IsLocalRing.of_surjective' q hq
  have hl : Lower (⊥ : Ideal D) 0 := by intro P _ _ _; rw [Nat.cast_zero]; exact bot_le
  obtain ⟨z,hz,ht⟩ := cut (k:=d) hd hl (by omega)
  choose a ha using fun i ↦ hq (z i)
  have he : Ideal.map q (equations a) = equations z := by
    unfold equations
    rw [Ideal.map_span,← Set.range_comp]
    exact congrArg (fun w : Fin d → D ↦ Ideal.span (Set.range w)) (show q ∘ a = z from funext ha)
  have hm := eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective q hq (K:=maximalIdeal D))
  have hy := le_maximalIdeal h
  refine ⟨Fin.append y a,?_⟩
  rw [appended]
  refine ⟨⟨inferInstance,sup_le hy ?_⟩,?_⟩
  · rw [← hm,← Ideal.map_le_iff_le_comap,he]
    exact hz
  · rintro P ⟨hp,hP⟩ _
    have hk : RingHom.ker q ≤ P := by
      rw [show RingHom.ker q = equations y from Ideal.mk_ker]
      exact le_sup_left.trans hP
    haveI := Ideal.map_isPrime_of_surjective hq hk
    have hb : (⊥ : Ideal D) ⊔ equations z ≤ Ideal.map q P := by
      rw [bot_sup_eq,← he]
      exact Ideal.map_mono (le_sup_right.trans hP)
    have e := Ideal.comap_map_of_surjective q hq P
    rw [ht _ hb,hm,show Ideal.comap q ⊥ = RingHom.ker q from rfl,sup_eq_left.mpr hk] at e
    exact e.le

end BUFM.Geometry.FlatCut

end
end


-- Positive.RegularDimensionEquality
section


/-! # Exact dimension drop using the height theorem and a lifted parameter cut -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 115000

open Parameters Parameters.Punctured
variable {y : Fin n → A} {d : ℕ}


variable [IsLocalRing A] [IsNoetherianRing A]

theorem dimension (H : DimensionTheorems.{u}) (h : Sequence y) :
    ∃ d : ℕ, ringKrullDim (A ⧸ equations y) = d ∧ ringKrullDim A = ↑(d+n) := by
  haveI := Ideal.Quotient.nontrivial h.1
  haveI := IsLocalRing.of_surjective' (Ideal.Quotient.mk (equations y)) Ideal.Quotient.mk_surjective
  obtain ⟨d,hd⟩ := finite_dimension (R:=A ⧸ equations y) H
  obtain ⟨a,ha⟩ := lift h.1 hd
  refine ⟨d,hd,le_antisymm ?_ ?_⟩
  · have hh := H.krull a _ ha
    rw [localization_max _ le_rfl,Nat.add_comm n d] at hh
    exact hh
  · rw [Nat.cast_add,← hd]
    exact lower h

end BUFM.Geometry.FlatCut

end
end


-- Positive.OrderAtOrigin
section


/-! # Coefficient bounds in the maximal-ideal filtration of a formal series ring -/
noncomputable section
namespace BUFM.Series

universe u v w
set_option maxHeartbeats 1200000

open IsLocalRing MvPowerSeries Finset
open scoped Classical
namespace Filtration
variable {A σ : Type u} [CommRing A] [IsLocalRing A] {n m : ℕ}
    {f g : MvPowerSeries σ A}
local notation "M" => (maximalIdeal (MvPowerSeries σ A))
local notation "m₀" => (maximalIdeal A)
set_option maxHeartbeats 2850000

def orderAtLeast (n : ℕ) (f : MvPowerSeries σ A) : Prop :=
  ∀ d : σ →₀ ℕ, coeff A d f ∈ m₀^(n-d.degree)

theorem order_mul (hf : orderAtLeast n f) (hg : orderAtLeast m g) :
    orderAtLeast (n+m) (f*g) := by
  intro d
  rw [coeff_mul]
  apply Ideal.sum_mem
  intro x hx
  have he : x.1.degree + x.2.degree = d.degree := by
    rw [← Finsupp.degree_add,mem_antidiagonal.mp hx]
  have h := Ideal.mul_mem_mul (hf x.1) (hg x.2)
  rw [← pow_add] at h
  exact Ideal.pow_le_pow_right (by omega) h

theorem trivial_order (f : MvPowerSeries σ A) : orderAtLeast 0 f := by
  intro d
  simp

def level (σ A : Type u) [CommRing A] [IsLocalRing A] (n : ℕ) :
    Ideal (MvPowerSeries σ A) where
  carrier := {f | orderAtLeast n f}
  zero_mem' := by intro d; simp
  add_mem' := by
    intro a b ha hb d
    rw [map_add]
    exact Ideal.add_mem _ (ha d) (hb d)
  smul_mem' := by
    intro a b hb
    change orderAtLeast n (a*b)
    simpa only [zero_add] using order_mul (trivial_order a) (show orderAtLeast n b from hb)

theorem first_level : M ≤ level σ A 1 := by
  intro f hf d
  by_cases e : d = 0
  · subst d
    rw [Finsupp.degree_zero,Nat.sub_zero,pow_one,coeff_zero_eq_constantCoeff_apply]
    exact fun hu ↦ hf (isUnit_iff_constantCoeff.mpr hu)
  have hd : d.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff d).mp e
  simp [show 1-d.degree = 0 by omega]

theorem order_of_mem : M^n ≤ level σ A n := by
  induction n with
  | zero => exact fun f _ ↦ trivial_order f
  | succ n ih =>
    rw [pow_succ]
    exact Ideal.mul_le.mpr fun _ hf _ hg ↦ order_mul (n := n) (m := 1) (ih hf) (first_level hg)

end Filtration
end BUFM.Series

end
end


-- Positive.ExactOrderAtOrigin
section


/-! # The precise maximal-ideal filtration by splitting monomials -/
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

theorem peel (h : orderAtLeast (n+1) f) :
    ∃ g : σ → MvPowerSeries σ A, (∀ i, orderAtLeast n (g i)) ∧
      f = C σ A (constantCoeff σ A f) + ∑ i, X i * g i := by
  have sel : ∀ d : σ →₀ ℕ, d ≠ 0 → ∃ i, d i ≠ 0 := by
    intro d hd
    by_contra! he
    exact hd (Finsupp.ext he)
  let v (i : σ) : MvPowerSeries σ A := fun d ↦
    if hd : d ≠ 0 then if (sel d hd).choose = i then coeff A d f else 0 else 0
  have hv (i : σ) : X i ∣ v i := by
    apply X_dvd_iff.mpr
    intro d hd
    rw [coeff_apply]
    unfold v
    split_ifs with h₁ h₂
    · exact False.elim ((sel d h₁).choose_spec (by rw [h₂,hd]))
    all_goals rfl
  choose g hg using hv
  refine ⟨g,?_,?_⟩
  · intro i d
    let e := Finsupp.single i 1 + d
    have ht : orderAtLeast (n+1) (v i) := by
      intro b
      rw [coeff_apply]
      unfold v
      split_ifs
      · exact h b
      all_goals exact Ideal.zero_mem _
    have he := ht e
    unfold e at he
    rw [hg,X,coeff_add_monomial_mul,one_mul,Finsupp.degree_add,
      Finsupp.degree_single,show n+1-(1+d.degree) = n-d.degree by omega] at he
    exact he
  simp_rw [← hg]
  apply MvPowerSeries.ext
  intro d
  rw [map_add,coeff_C,map_sum]
  by_cases hd : d = 0
  · subst d
    simp [v,coeff_apply]
    rfl
  simp [v,coeff_apply,hd]

theorem ideal_order : (maximalIdeal (MvPowerSeries σ A))^n = level σ A n := by
  apply le_antisymm order_of_mem
  induction n with
  | zero => simp
  | succ n ih =>
    intro f hf
    obtain ⟨g,hg,he⟩ := peel (show orderAtLeast (n+1) f from hf)
    rw [he]
    apply Ideal.add_mem
    · have hl : Ideal.map (C σ A) (maximalIdeal A) ≤ (maximalIdeal (MvPowerSeries σ A)) := by
        apply Ideal.map_le_iff_le_comap.mpr
        intro a ha hu
        exact ha (by simpa using isUnit_iff_constantCoeff.mp hu)
      apply pow_le_pow_left' hl
      rw [← Ideal.map_pow]
      have h₀ := (show orderAtLeast (n+1) f from hf) 0
      rw [Finsupp.degree_zero,Nat.sub_zero,coeff_zero_eq_constantCoeff_apply] at h₀
      exact Ideal.mem_map_of_mem _ h₀
    rw [pow_succ']
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_mul (variable_mem i) (ih (hg i))

end Filtration
end BUFM.Series

end
end


-- Positive.HodgeAndWeil
section



/-! # Operations on de Rham representations with split Weil parameters -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric
universe u v w
set_option maxHeartbeats 1200000

variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
set_option maxHeartbeats 3000000

/-- Labelled Hodge--Tate numbers and the pairs in a split semisimple
Weil representation. The order of the weights is independent for each
label. Only the two Weil coordinates must follow the same permutation. -/
structure Entry (I S F : Type u) where
  weight : S → ℤ
  frob : F
  inertia : I → F

def neutral : Entry I S F := ⟨fun _ ↦ 0,1,fun _ ↦ 1⟩

def product (a b : Entry I S F) : Entry I S F :=
  ⟨fun s ↦ a.weight s + b.weight s,a.frob * b.frob,fun t ↦ a.inertia t * b.inertia t⟩

/-- The tensor and direct-sum rules for de Rham representations and
their Weil and Hodge--Tate data. The direct-sum rule has arbitrary
finite multiplicities and retains the action in the original basis. -/
structure Theory (H I S F : Type u) [Group H] [Field F] where
  character : (H →* Fˣ) → Entry I S F → Prop
  occurs : ∀ {n : ℕ}, (H →* Matrix (Fin n) (Fin n) F) → (Fin n → Entry I S F) → Prop
  trivial : character 1 neutral
  mul : ∀ {ξ η x y}, character ξ x → character η y → character (ξ*η) (product x y)
  twist : ∀ {n : ℕ} {r : H →* Matrix (Fin n) (Fin n) F} {ξ x y},
    character ξ x → occurs r y → occurs (tensor (values ξ) r) (fun i ↦ product x (y i))
  sum : ∀ {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ} {n : ℕ}
    (e : Fin n ≃ Index d) {r : ∀ i, H →* Matrix (Fin (d i)) (Fin (d i)) F}
    {x : ∀ i, Fin (d i) → Entry I S F}, (∀ i, occurs (r i) (x i)) →
      occurs (orthogonal e r) (fun k ↦ x (e k).1 (e k).2)

end BUFM.Periods.LocalComparison

end
end


-- Positive.FilteredRealization
section


/-! # Consecutive weights and the filtered comparison with descent -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric
universe u v w
set_option maxHeartbeats 1200000

variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
set_option maxHeartbeats 3000000

def regular (x : Fin n → Entry I S F) : Prop :=
  ∀ s, ∃ e : Equiv.Perm (Fin n), ∀ i, (x i).weight s = (e i).val

def support (x : Fin n → Entry I S F) : SmoothPrincipal.Support I F n :=
  ⟨fun i ↦ (x i).frob,fun i ↦ (x i).inertia⟩

/-- The filtered comparison with descent, in a basis for the split
Weil semisimplification. It is only invoked at consecutive weights.
No ordinarity or Galois stable flag is assumed. -/
def Theory.comparison (T : Theory H I S F) (u : I →* H) (ε : I → F) (ν : Slope F q) : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (e : ι ≃ Fin (Fintype.card ι)) (r : H →* Matrix ι ι F)
    (x : Fin (Fintype.card ι) → Entry I S F), T.occurs (reorder e r) x →
    regular x → SmoothPrincipal.FromWeil (support x) r u ε ν

def tate (x : Fˣ) (j : ℕ) : Entry I S F :=
  ⟨fun _ ↦ -(j:ℤ),(x ^ j).val,fun _ ↦ 1⟩

variable {T : Theory H I S F} {χ : H →* Fˣ} {x : Fˣ}

omit [Group I] in
theorem powers (h : T.character χ (tate x 1)) (n : ℕ) :
    T.character (χ ^ n) (tate x n) := by
  induction n with
  | zero =>
    simpa only [pow_zero,tate,Nat.cast_zero,neg_zero,Units.val_one] using
      (show T.character 1 ⟨fun _ ↦ 0,1,fun _ ↦ 1⟩ from T.trivial)
  | succ n ih =>
    rw [pow_succ]
    have e : (tate x (n+1) : Entry I S F) = product (tate x n) (tate x 1) := by
      unfold product tate
      simp only [Nat.cast_add,Nat.cast_one,neg_add,pow_succ,pow_zero,one_mul,Units.val_mul]
    rw [e]
    exact T.mul ih h

end BUFM.Periods.LocalComparison

end
end


-- Positive.WeightsAndWeilMatrices
section


/-! # Hodge multiplicities and the full semisimple Weil representation -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 320000

variable {H G I S F : Type u} [Group H] [Group G] [Field F]
    {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}

/-- The labels enter the multiplicity function. The matrices have an
independent basis. The local data have no ordering of Weil constituents. -/
structure DeRhamData (H G S F : Type u) [Group H] [Group G] [Field F] where
  line : (H →* Fˣ) → (S → ℤ) → (G →* F) → Prop
  realizes : ∀ {n : ℕ}, (H →* Matrix (Fin n) (Fin n) F) → (S → ℤ → ℕ) →
    (G →* Matrix (Fin n) (Fin n) F) → Prop
  unit : line 1 (fun _ ↦ 0) 1
  mul : ∀ {ξ η x y α β}, line ξ x α → line η y β → line (ξ*η) (x+y) (α*β)
  twist : ∀ {n : ℕ} {r : H →* Matrix (Fin n) (Fin n) F} {ξ x α c w},
    line ξ x α → realizes r c w →
      realizes (tensor (values ξ) r) (fun s k ↦ c s (k - x s)) (tensor α w)
  sum : ∀ {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ} {n : ℕ}
    (e : Fin n ≃ Index d) {r : ∀ i, H →* Matrix (Fin (d i)) (Fin (d i)) F}
    {c : A → S → ℤ → ℕ} {w : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) F},
      (∀ i, realizes (r i) (c i) (w i)) →
        realizes (orthogonal e r) (fun s k ↦ ∑ i, c i s k) (orthogonal e w)

namespace DeRhamData

def counts {ι : Type u} [Fintype ι] (c : ι → ℤ) (k : ℤ) : ℕ :=
  ∑ i, if c i = k then 1 else 0

def weights (x : Fin n → Entry I S F) (s : S) := counts (fun i ↦ (x i).weight s)

theorem counts_reindex {ι : Type u} [Fintype ι] (p : Equiv.Perm ι) (c : ι → ℤ) :
    counts (c ∘ p) = counts c := by
  funext k
  exact Equiv.sum_comp p (fun i ↦ if c i = k then (1:ℕ) else 0)

theorem weights_twist (x : Entry I S F) (y : Fin n → Entry I S F) :
    weights (fun i ↦ product x (y i)) = fun s k ↦ weights y s (k - x.weight s) := by
  funext s k
  simp only [weights,counts,product,eq_sub_iff_add_eq',Function.comp_apply]

omit [Field F] [DecidableEq A] in
theorem weights_sum (e : Fin n ≃ Index d) (x : ∀ i, Fin (d i) → Entry I S F) :
    weights (fun k ↦ x (e k).1 (e k).2) = fun s k ↦ ∑ i, weights (x i) s k := by
  funext s k
  let f : Index d → ℕ := fun i ↦ if (x i.1 i.2).weight s = k then 1 else 0
  exact (e.sum_comp f).trans (Fintype.sum_sigma f)

end DeRhamData
end BUFM.Periods.LocalComparison

end
end


-- Positive.CuspidalPeriodInputs
section



/-! # The individual de Rham inputs with the two rank corrections -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric
universe u v w
set_option maxHeartbeats 1200000

variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
set_option maxHeartbeats 3000000

variable [TopologicalSpace G] [TopologicalSpace F] {σ : G →* G} {ε : G →* Fˣ}
    {C : Ranks ι} {P : C.Choices σ ε} {π : H →* G}
    {T : Theory H I S F} {U : Type u} [CommGroup U] {v : U} {δ : I →* U}
    {x : ∀ i, Fin (C.a i) → U →* F} {w₀ : Fˣ} {Y : C.InfinityType S}
    {η : C.A → U → Fˣ}


def cusp (Y : C.InfinityType S) (x : ∀ i, Fin (C.a i) → U →* F)
    (η : C.A → U → Fˣ) (v : U) (δ : I →* U) (w : Fˣ)
    (i : C.A) (k : Fin (C.a i)) : Entry I S F :=
  ⟨fun s ↦ Y.weight s i k, (w^(C.a i-1) * η i v).val * x i k v,
    fun t ↦ (η i (δ t)).val * x i k (δ t)⟩

def adjust (Y : C.InfinityType S) (η : C.A → U → Fˣ) (v : U) (δ : I →* U)
    (w : Fˣ) (i : C.A) : Entry I S F :=
  ⟨fun s ↦ Y.correction s i, (correcting (C.a i) (C.b i) (Fintype.card ι) w (η i v)).val,
    fun t ↦ ((η i (δ t))⁻¹).val⟩

/-- The inputs for a cuspidal constituent are the labelled weights
and the split semisimple Weil parameter of its algebraic twist. -/
structure Inputs (T : Theory H I S F) (Y : C.InfinityType S)
    (P : C.Choices σ ε) (π : H →* G) (x : ∀ i, Fin (C.a i) → U →* F)
    (η : C.A → U → Fˣ) (v : U) (δ : I →* U) (w : Fˣ) : Prop where
  cyc : T.character (ε.comp π) (tate ((w^2)⁻¹) 1)
  algebraic : ∀ i, T.character ((P i).ψ.comp π) (adjust Y η v δ w i)
  cuspidal : ∀ i, T.occurs ((P i).s.comp π) (cusp Y x η v δ w i)

def layer (Y : C.InfinityType S) (x : ∀ i, Fin (C.a i) → U →* F)
    (η : C.A → U → Fˣ) (v : U) (δ : I →* U) (w : Fˣ) (u : C.Members) (k : Fin (C.width u)) :=
  product (tate ((w^2)⁻¹) u.2.val)
    (product (adjust Y η v δ w u.1) (cusp Y x η v δ w u.1 k))

end BUFM.Periods.LocalComparison

end
end


-- Positive.MembersAtP
section


/-! # Hodge numbers and both Weil coordinates of a single string member -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric
universe u v w
set_option maxHeartbeats 1200000

variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
set_option maxHeartbeats 3000000

variable [TopologicalSpace G] [TopologicalSpace F] {σ : G →* G} {ε : G →* Fˣ}
    {C : Ranks ι} {P : C.Choices σ ε} {π : H →* G}
    {T : Theory H I S F} {U : Type u} [CommGroup U] {v : U} {δ : I →* U}
    {x : ∀ i, Fin (C.a i) → U →* F} {w₀ : Fˣ} {Y : C.InfinityType S}
    {η : C.A → U → Fˣ}


variable (Y x η v δ w₀) (i : C.A) (k : Fin (C.a i)) (j : Fin (C.b i))

omit [DecidableEq ι] [TopologicalSpace F]
theorem weights (s : S) :
    (layer Y x η v δ w₀ ⟨i,j⟩ k).weight s = (Y.order s (C.index i k j)).val := by
  change -(j.val:ℤ) + (Y.correction s i + Y.weight s i k) = _
  exact Eq.trans (by ring) (Y.string_weight s i k j)

theorem frobenius [Nonempty ι] :
    (layer Y x η v δ w₀ ⟨i,j⟩ k).frob =
      (w₀ ^ (Fintype.card ι-1)).val *
        localString (C.b i) w₀ (fun l ↦ x i l v) j k := by
  change (((w₀^2)⁻¹)^j.val).val * ((correcting (C.a i) (C.b i) (Fintype.card ι) w₀ (η i v)).val *
    ((w₀^(C.a i - 1) * η i v).val * x i k v)) =
    (w₀ ^ (Fintype.card ι-1)).val * ((stringScalar (C.b i) j w₀).val * x i k v)
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← Units.val_mul,← Units.val_mul,← Units.val_mul]
  exact congrArg (fun a : Fˣ ↦ a.val * x i k v)
    ((mul_assoc _ _ _).trans (recombine (C.positive i) Fintype.card_pos w₀ (η i v) j))

theorem inertia (t : I) :
    (layer Y x η v δ w₀ ⟨i,j⟩ k).inertia t = x i k (δ t) := by
  change 1 * (((η i (δ t))⁻¹).val * ((η i (δ t)).val * x i k (δ t))) = _
  rw [one_mul,← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]

end BUFM.Periods.LocalComparison

end
end


-- Positive.AssembledPeriods
section


/-! # Consecutive weights for the entire representation in any ordering -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric
universe u v w
set_option maxHeartbeats 1200000

variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
set_option maxHeartbeats 3000000

variable [TopologicalSpace G] [TopologicalSpace F] {σ : G →* G} {ε : G →* Fˣ}
    {C : Ranks ι} {P : C.Choices σ ε} {π : H →* G}
    {T : Theory H I S F} {U : Type u} [CommGroup U] {v : U} {δ : I →* U}
    {x : ∀ i, Fin (C.a i) → U →* F} {w₀ : Fˣ} {Y : C.InfinityType S}
    {η : C.A → U → Fˣ}


def assembled (Y : C.InfinityType S) (x : ∀ i, Fin (C.a i) → U →* F)
    (η : C.A → U → Fˣ) (v : U) (δ : I →* U) (w : Fˣ) (k : ι) :=
  layer Y x η v δ w (C.spread k).1 (C.spread k).2

variable (Y x η v δ w₀)
omit [DecidableEq ι] [TopologicalSpace F] in
theorem assembled_at (i : C.A) (k : Fin (C.a i)) (j : Fin (C.b i)) :
    assembled Y x η v δ w₀ (C.index i k j) = layer Y x η v δ w₀ ⟨i,j⟩ k := by
  rw [assembled,C.spread_index]

omit [DecidableEq ι] [TopologicalSpace F] in
theorem consecutive (e : ι ≃ Fin (Fintype.card ι)) :
    regular (assembled Y x η v δ w₀ ∘ e.symm) := by
  intro s
  refine ⟨e.symm.trans (Y.order s),fun k ↦ ?_⟩
  change (assembled Y x η v δ w₀ (e.symm k)).weight s = (Y.order s (e.symm k)).val
  obtain ⟨i,l,j,h⟩ := C.index_surjective (e.symm k)
  rw [← h,assembled_at,weights]

variable {Y x η v δ w₀}
theorem Inputs.direct (h : Inputs T Y P π x η v δ w₀) (e : ι ≃ Fin (Fintype.card ι)) :
    T.occurs (reorder e ((C.packet P 1 1).comp π)) (assembled Y x η v δ w₀ ∘ e.symm) := by
  rw [Ranks.one_sum_order]
  exact T.sum (e.symm.trans C.spread) (x:=layer Y x η v δ w₀) (r:=Ranks.member P π)
    (fun b ↦ T.twist (powers h.cyc b.2.val) (T.twist (h.algebraic b.1) (h.cuspidal b.1)))

end BUFM.Periods.LocalComparison

end
end
