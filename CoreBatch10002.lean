import CoreBatch10001
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse


-- InertialTrace
section


/-! # Trace in a cyclic layer and its absolute gain -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable {p n : ℕ} {z : C}
variable [CompleteSpace C]

def tr (g : G) (n : ℕ) (x : C) := ∑ i ∈ Finset.range n, A.act (g^i) x

theorem tr_shift (he : A.act (g^p) x = x) : A.act g (A.tr g p x) = A.tr g p x := by
  let f := fun i : ℕ ↦ A.act (g^i) x
  have h := (Finset.sum_range_succ' f p).symm.trans (Finset.sum_range_succ f p)
  have he' : f p = f 0 := by unfold f;rw [he,pow_zero,A.unit]
  rw [he'] at h
  unfold tr
  rw [map_sum]
  exact Eq.trans (Finset.sum_congr rfl (fun i _ ↦ by
    rw [← A.comp,← pow_succ'])) (add_right_cancel h)

theorem tr_mem (T : Cycle U W g p) (hx : x ∈ A.K U) : A.tr g p x ∈ A.K W :=
  A.cyclic_fixed T (Subfield.sum_mem _ (fun i _ ↦ A.stable (T.stable.pow i) hx))
    (A.tr_shift (A.fix hx T.period.ret))

theorem tr_gain (hx : x ∈ A.K U) (hd : Deep a x) (ht : b ≤ A.t U g)
    (hb : b ≤ depth (p:C)) : Deep (a+b) (A.tr g p x) := by
  by_cases hz : x = 0
  · simp only [hz,tr,map_zero,Finset.sum_const_zero];exact Deep.zero _
  have hs : Deep (a+b) (∑ i ∈ Finset.range p, (A.act (g^i) x-x)) :=
    Deep.sum _ (fun i _ ↦ Deep.mono ((A.rate hx g).iter i) (add_le_add (hd.le hz) ht))
  have he := hs.add (show Deep (a+b) ((p:C)*x) from
    ((Deep.self _).mul hd).mono (by linarith))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,sub_add_cancel] at he
  exact he

theorem tr_signal (g : G) (n i : ℕ) (x z : C) (hf : A.act g z = z) :
    A.tr (g^n) i (A.act g x-x-z) =
      A.act g (A.tr (g^n) i x) - A.tr (g^n) i x - i*z := by
  have eq : ∀ j : ℕ, A.act ((g^n)^j) z = z := by
    intro j
    rw [← pow_mul]
    have ht := A.eigen_pow (x:=z) (z:=1) (by simpa using hf : A.act g z = 1*z)
      (map_one _) (n*j)
    simpa using ht
  have hc : ∀ j : ℕ, A.act ((g^n)^j) (A.act g x) = A.act g (A.act ((g^n)^j) x) := by
    intro j
    rw [← A.comp,← A.comp,← pow_mul,← pow_succ,← pow_succ']
  unfold tr
  rw [map_sum]
  simp only [map_sub,eq,hc,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end BUFM.Sen.Action
end

end


-- InertialSeries
section


/-! # Finite sequences of cyclic quotients of consecutive orders -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {G : Type v} [Group G] [TopologicalSpace G]
variable {U V W : OpenSubgroup G} {g h x y : G}
variable {n i j p : ℕ}

structure Series (F : ℕ → OpenSubgroup G) (g : G) (p r : ℕ) : Prop where
  start : g ∈ F 0
  stable : ∀ i ≤ r, Stable (F i) g
  layer : ∀ i < r, Cycle (F (i+1)) (F i) (g^(p^i)) p
  pair : ∀ i, i+1 < r → Period (F (i+2)) (g^(p^i)) (p*p)

namespace Series
variable {F : ℕ → OpenSubgroup G} {r : ℕ} (S : Series F g p r)

include S

theorem first (h : 0 < r) : Cycle (F 1) (F 0) g p := by
  simpa using S.layer 0 h

theorem down (h : i ≤ r) : F i ≤ F 0 := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact le_trans (S.layer _ h).le (ih (by omega))
end Series

end BUFM.Sen
end

end


-- TraceDescent
section


/-! # An obstruction to additive periods of high precision -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable {p n : ℕ} {z : C}
variable [CompleteSpace C]
variable (R : Roots C p)
variable {F : ℕ → OpenSubgroup G} {r : ℕ} (S : Series F g p r)
include S

theorem layer_rate (hz : R.z ∈ A.K (F 0)) (hb : R.Threshold b)
    (ht : b ≤ A.t (F 1) g) {i : ℕ} (hi : i < r) : b ≤ A.t (F (i+1)) (g^(p^i)) := by
  induction i with
  | zero => simpa using ht
  | succ i ih =>
    have hc := S.layer (i+1) hi
    rw [pow_succ,pow_mul] at hc ⊢
    exact A.cyclic_persist R hc ((S.layer i (by omega)).period.ne R.prime.one_lt)
      ((S.stable _ (by omega)).pow _) ((S.stable _ hi).pow _) (S.pair i hi)
      (A.of_le (S.down (by omega)) hz) (A.fix hz (pow_mem S.start _)) hb (ih (by omega))

theorem descent (hz : R.z ∈ A.K (F 0)) (hb : R.Threshold b)
    (ht : b ≤ A.t (F 1) g) {i : ℕ} (hi : i ≤ r)
    (hx : x ∈ A.K (F i)) (he : A.act g z = z) (hz' : z ∈ A.K (F 0))
    (hd : Deep a (A.act g x-x-z)) :
    Deep (a+(i:ℝ)*b) ((p:C)^i*z) := by
  induction i generalizing x z a with
  | zero =>
    rw [A.fix hx S.start,sub_self,zero_sub] at hd
    simpa using hd.neg
  | succ i ih =>
    have ht' := A.layer_rate R S hz hb ht hi
    let c := A.tr (g^(p^i)) p x
    have hm : A.act g x - x - z ∈ A.K (F (i+1)) :=
      sub_mem (sub_mem (A.stable (S.stable _ hi) hx) hx) (A.of_le (S.down hi) hz')
    have h := A.tr_gain hm hd ht' hb.2.1
    rw [A.tr_signal g (p^i) p x z he] at h
    have h' := ih (by omega) (A.tr_mem (S.layer _ hi) hx)
      (z:=(p:C)*z) (by rw [map_mul,map_natCast,he]) (mul_mem (natCast_mem _ _) hz') h
    rw [pow_succ,mul_assoc,Nat.cast_succ,add_mul,one_mul]
    exact h'.mono (by linarith)

theorem obstruction (hz : R.z ∈ A.K (F 0)) (hb : R.Threshold b)
    (ht : b ≤ A.t (F 1) g) (hx : x ∈ A.K (F r))
    (hz' : z ∈ A.K (F 0)) (hn : z ≠ 0) (h0 : depth z = 0)
    (hd : Deep a (A.act g x-x-z)) : a+(r:ℝ)*b ≤ (r:ℝ)*depth (p:C) := by
  have h := A.descent R S hz hb ht le_rfl hx (A.fix hz' S.start) hz' hd
  have hn' : (p:C) ≠ 0 := by
    intro he
    have he' := R.pos
    simp [he,depth] at he'
  have he := h.le (mul_ne_zero (pow_ne_zero _ hn') hn)
  rw [depth_mul (pow_ne_zero _ hn') hn,depth_pow,h0,add_zero] at he
  exact he

end BUFM.Sen.Action
end

end


-- PeriodObstruction
section


/-! # An obstruction for an approximate additive period in the completed field -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable {p n : ℕ} {z : C}
variable [CompleteSpace C]

/-- A uniform version of approximation, including almost invariants. -/
def Approx (c : ℝ) : Prop :=
  ∀ (U : OpenSubgroup G) (x : C) (d : ℝ),
    (∀ g ∈ U, Deep d (A.act g x-x)) → ∃ y ∈ A.K U, Deep (d-c) (y-x)

def Signal (p r : ℕ) (V U : OpenSubgroup G) (g : G) : Prop :=
  ∃ x z : C, z ∈ A.K V ∧ z ≠ 0 ∧ depth z = 0 ∧
    Deep ((r:ℝ)*depth (p:C)) (A.act g x-x-z) ∧
    ∀ h ∈ U, Deep ((r:ℝ)*depth (p:C)) (A.act h x-x)

theorem limit (R : Roots C p) {c : ℝ} (hc : 0 ≤ c) (hA : A.Approx c)
    {F : ℕ → OpenSubgroup G} {r : ℕ} (S : Series F g p r)
    (hz : R.z ∈ A.K (F 0)) (hb : R.Threshold b)
    (ht : b ≤ A.t (F 1) g) (hs : A.Signal p r (F 0) (F r) g) : (r:ℝ)*b ≤ c := by
  obtain ⟨x,z,hz',hn,hd,he,hm⟩ := hs
  obtain ⟨y,hy,h⟩ := hA _ _ _ hm
  have hl := ((A.translate g h).sub h).add
    (he.mono (show (r:ℝ)*depth (p:C)-c ≤ (r:ℝ)*depth (p:C) by linarith))
  rw [map_sub,show A.act g y-A.act g x-(y-x)+(A.act g x-x-z) = A.act g y-y-z by ring] at hl
  linarith [A.obstruction R S hz hb ht hy hz' hn hd hl]

end BUFM.Sen.Action
end

end


-- StableFiltration
section


/-! # Vanishing of all deep jumps from high-precision additive periods -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable {G : Type v} [Group G] [TopologicalSpace G]
namespace Action
variable (A : Action G C) {U V W : OpenSubgroup G} {g h : G} {x y : C}
variable [IsUltrametricDist C] {a b : ℝ}
set_option linter.unusedSectionVars false
variable {p n : ℕ} {z : C}
variable [CompleteSpace C]
variable (R : Roots C p)
variable [CompactSpace G] [ContinuousMul G]
variable {N Y : OpenSubgroup G}

def Lifts (p : ℕ) (H : ℕ → OpenSubgroup G) : Prop :=
  ∀ n ≥ 2, ∀ g ∈ H n, g ∉ H (n+1) → ∃ N Y U : OpenSubgroup G,
    H (n+1) ≤ N ∧ U ≤ Y ∧ H (n+2) ≤ U ∧ Cycle N (H n) g p ∧
    Cycle Y N (g^p) p ∧ Cycle U (H (n+1)) (g^p) p ∧ Stable Y g ∧ Period Y g (p*p)

def Periods (p : ℕ) (H : ℕ → OpenSubgroup G) : Prop :=
  ∀ r ≥ 2, ∀ k : ℕ, ∃ n ≥ k, ∀ g ∈ H n, g ∉ H (n+1) →
    ∃ F : ℕ → OpenSubgroup G, F 0 = H n ∧ H (n+1) ≤ F 1 ∧ Series F g p r ∧
      A.Signal p r (H n) (F r) g

variable {H : ℕ → OpenSubgroup G}

theorem persistent (hz : ∀ n, R.z ∈ A.K (H n)) (hl : Lifts p H)
    (hn : 2 ≤ n) (hg : g ∈ H n) (hg' : g ∉ H (n+1)) :
    ∃ b, R.Threshold b ∧ ∀ m ≥ n, A.Witness p b (H (m+1)) (H m) := by
  obtain ⟨N,_,_,hN,_,_,T,_⟩ := hl n hn g hg hg'
  have hp := A.t_pos R.prime R.small (T.period.ne R.prime.one_lt) T.period.ret
  obtain ⟨b,hb,ht⟩ := R.exists_threshold hp
  refine ⟨b,hb,?_⟩
  intro m hm
  induction m,hm using Nat.le_induction with
  | base => exact ⟨_,_,hN,T,ht⟩
  | succ i hi ih => exact A.carry R (hz i) hb ih _ (hl i (hn.trans hi))

theorem no_jump {c : ℝ} (hc : 0 ≤ c) (hA : A.Approx c)
    (hz : ∀ n, R.z ∈ A.K (H n)) (hl : Lifts p H) (hs : A.Periods p H)
    (hn : 2 ≤ n) : H n ≤ H (n+1) := by
  intro g hg
  by_contra hg'
  obtain ⟨b,hb,hw⟩ := A.persistent R hz hl hn hg hg'
  obtain ⟨l,hl'⟩ := exists_nat_gt (c/b)
  let r := l+2
  have hr : 2 ≤ r := by omega
  have hbc : c < (r:ℝ)*b := (div_lt_iff₀ hb.1).mp
    (hl'.trans_le (Nat.cast_le.mpr (show l ≤ r by omega)))
  obtain ⟨m,hm,h⟩ := hs r hr n
  obtain ⟨N,x,hN,T,_⟩ := hw m hm
  obtain ⟨y,hy,hy',ha⟩ := A.maximal (le_trans hN T.le)
    ⟨x,T.mem,fun he ↦ T.period.ne R.prime.one_lt (hN he)⟩
  obtain ⟨F,hF,h₁,S,hp⟩ := h y hy hy'
  have hf := S.first (by omega)
  rw [hF] at hf
  have ht := A.peak_detects R.prime h₁ hf ha (hw m hm)
  apply not_le.mpr hbc
  exact A.limit R hc hA S (by rw [hF];exact hz m) hb ht (by rw [hF];exact hp)

theorem stable_at_two {c : ℝ} (hc : 0 ≤ c) (hA : A.Approx c)
    (hz : ∀ n, R.z ∈ A.K (H n)) (hl : Lifts p H) (hs : A.Periods p H)
    (hn : 2 ≤ n) : H 2 ≤ H n := by
  induction n,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih => exact le_trans ih (A.no_jump R hc hA hz hl hs hi)

end BUFM.Sen.Action
end

end


-- RationalPrecision
section



/-! # Additive precision and division by powers of p -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
namespace Rational
variable {p n r i j : ℕ} [hp : Fact p.Prime] {x y : ℚ_[p]}
set_option linter.unusedSectionVars false

abbrev B (p : ℕ) [Fact p.Prime] := depth (p:ℚ_[p])

abbrev val (p : ℕ) [Fact p.Prime] (n : ℕ) := (n:ℝ)*B p

abbrev atLevel (n : ℕ) (x : ℚ_[p]) := Deep (val p n) x

theorem prime_ne : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero

theorem norm_p : ‖(p:ℚ_[p])‖ = (p:ℝ)⁻¹ := by
  rw [← PadicInt.coe_natCast,← PadicInt.norm_def,PadicInt.norm_p]

theorem positive (p : ℕ) [hp : Fact p.Prime] : 0 < B p := by
  rw [B,depth_gt prime_ne,norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

theorem scale : Real.exp (-val p n) = (p:ℝ)^(-(n:ℤ)) := by
  rw [← show depth ((p:ℚ_[p])^n) = val p n from depth_pow _ _,
    depth_exp (pow_ne_zero _ prime_ne),norm_pow,norm_p,inv_pow,zpow_neg,zpow_natCast]

theorem precision : atLevel n x ↔ ‖x‖ ≤ (p:ℝ)^(-(n:ℤ)) := by rw [atLevel,Deep,scale]

theorem digit (hx : Deep 0 x) (n : ℕ) : ∃ a : ℕ, atLevel n (x-(a:ℚ_[p])) := by
  let z : ℤ_[p] := ⟨x,integral_iff.mp hx⟩
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow (z-(z.appr n:ℤ_[p])) n).mpr (PadicInt.appr_spec _ _)
  rw [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_natCast] at h
  exact ⟨_,precision.mpr h⟩

theorem nat_criterion (k : ℕ) : atLevel (p:=p) n k ↔ p^n ∣ k := by
  rw [precision,← PadicInt.coe_natCast,← PadicInt.norm_def]
  have h : ‖((k:ℤ):ℤ_[p])‖ ≤ (p:ℝ)^(-(n:ℤ)) ↔ (p:ℤ)^n ∣ (k:ℤ) :=
    PadicInt.norm_int_le_pow_iff_dvd
  rwa [Int.cast_natCast,← Int.natCast_pow,Int.natCast_dvd_natCast] at h

theorem gap (h : ‖x‖ < 1) : atLevel 1 x := by
  let z : ℤ_[p] := ⟨x,h.le⟩
  have ht := (PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one z 0).mp (by rw [zpow_zero];exact h)
  rw [precision,Nat.cast_one];simpa using ht

theorem zero_level (x : ℚ_[p]) : atLevel 0 x ↔ ‖x‖ ≤ 1 := by simp [atLevel,val,integral_iff]

theorem smaller (h : atLevel n x) (hle : i ≤ n) : atLevel i x :=
  h.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (positive p).le)

theorem combine (h : atLevel i x) (k : atLevel j y) : atLevel (i+j) (x*y) := by
  rw [atLevel,val,Nat.cast_add,add_mul]
  exact h.mul k

theorem divide (i j : ℕ) (x : ℚ_[p]) :
    atLevel j (x/(p:ℚ_[p])^i) ↔ atLevel (i+j) x := by
  have he : val p (i+j) = val p i + val p j := by simp [val,add_mul]
  have hi : depth ((p:ℚ_[p])^i) = val p i := depth_pow _ _
  constructor
  · intro h
    rw [atLevel,he,← hi]
    simpa only [mul_div_cancel₀ _ (pow_ne_zero i (prime_ne (p:=p)))] using
      (Deep.self ((p:ℚ_[p])^i)).mul h
  · intro h
    rw [atLevel,he] at h
    simpa only [hi,add_sub_cancel_left] using h.div ((p:ℚ_[p])^i)

theorem exact_digit (h : atLevel i x) (hne : ¬ atLevel (i+1) x) :
    ‖x/(p:ℚ_[p])^i‖ = 1 := by
  have h₀ := (zero_level _).mp ((divide i 0 x).mpr h)
  exact le_antisymm h₀ (not_lt.mp (fun he ↦ hne ((divide i 1 x).mp (gap he))))

theorem rigid (h : ∀ n ≥ 2, atLevel (n+1) x) : x = 0 := by
  by_contra ne
  obtain ⟨n,hn⟩ := exists_nat_gt (depth x/B p)
  have ht := (h (n+2) (by omega)).le ne
  have hl := (div_lt_iff₀ (positive p)).mp hn
  unfold val at ht
  push_cast at ht
  linarith [positive p]

end BUFM.Sen.Rational
end

end


-- PrecisionClasses
section


/-! # Consecutive precision classes of a rational additive coordinate -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
namespace Rational
variable {p n r i j : ℕ} [hp : Fact p.Prime] {x y : ℚ_[p]}
set_option linter.unusedSectionVars false

theorem agree (h : atLevel n (x-y)) : atLevel n x ↔ atLevel n y := by
  exact ⟨fun hx ↦ by simpa only [sub_sub_cancel] using hx.sub h,
    fun hy ↦ by simpa only [sub_add_cancel] using h.add hy⟩

theorem scale_unit (hy : ‖y‖ = 1) (n : ℕ) : atLevel n (x*y) ↔ atLevel n x := by
  rw [precision,precision,norm_mul,hy,mul_one]

theorem remove_factor (i j k : ℕ) (hy : ‖y‖ = 1) :
    atLevel (i+j) (((p^i*k:ℕ):ℚ_[p])*y) ↔ p^j ∣ k := by
  rw [scale_unit hy,nat_criterion,pow_add]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.out.pos _),mul_dvd_mul_left _⟩

theorem multiple (h : atLevel i x) (hy : ‖y‖ = 1) :
    ∃ k : ℕ, atLevel (i+1) (x-((p^i*k:ℕ):ℚ_[p])*y) := by
  have hn := pow_ne_zero i (prime_ne (p:=p))
  have hy' := norm_ne_zero_iff.mp (show ‖y‖ ≠ 0 by rw [hy];exact one_ne_zero)
  have h₀ : Deep 0 (x/(p:ℚ_[p])^i/y) := by
    rw [integral_iff,norm_div,hy,div_one]
    exact (zero_level _).mp ((divide i 0 x).mpr h)
  obtain ⟨k,hk⟩ := digit h₀ 1
  refine ⟨k,(divide i 1 _).mp ?_⟩
  have he : (x-((p^i*k:ℕ):ℚ_[p])*y)/(p:ℚ_[p])^i =
      (x/(p:ℚ_[p])^i/y - (k:ℚ_[p]))*y := by
    rw [Nat.cast_mul,Nat.cast_pow,sub_mul,div_mul_cancel₀ _ hy',sub_div,
      mul_assoc,mul_div_cancel_left₀ _ hn]
  rw [he,scale_unit hy]
  exact hk

theorem open_level (n : ℕ) : IsOpen {x : ℚ_[p] | atLevel n x} := by
  have h : {x : ℚ_[p] | atLevel n x} = Metric.closedBall 0 (Real.exp (-val p n)) := by
    ext x
    rw [Set.mem_setOf_eq,Metric.mem_closedBall,dist_zero_right];rfl
  rw [h]
  exact IsUltrametricDist.isOpen_closedBall _ (Real.exp_pos _).ne'

end BUFM.Sen.Rational
end

end


-- LocalCoordinate
section


/-! # Precision kernels of a continuous approximate homomorphism -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {G : Type v} [Group G] [TopologicalSpace G]
variable {U V W : OpenSubgroup G} {g h x y : G}
namespace Rational
variable {p n r i j : ℕ} [hp : Fact p.Prime]
set_option linter.unusedSectionVars false

structure Coordinate (V : OpenSubgroup G) (p r : ℕ) [Fact p.Prime] where
  f : G → ℚ_[p]
  cont : Continuous f
  zero : f 1 = 0
  bounded : ∀ g ∈ V, atLevel 0 (f g)
  add : ∀ g ∈ V, ∀ h ∈ V, atLevel r (f (g*h) - (f g + f h))

namespace Coordinate
variable (D : Coordinate V p r)

theorem level_eq (hi : i ≤ r) (hx : x ∈ V) (hy : y ∈ V) :
    atLevel i (D.f (x*y)) ↔ atLevel i (D.f x + D.f y) :=
  agree (smaller (D.add _ hx _ hy) hi)

def ker (i : ℕ) : OpenSubgroup G where
  carrier := {x | x ∈ V ∧ atLevel (min i r) (D.f x)}
  one_mem' := ⟨one_mem V,by rw [D.zero];exact Deep.zero _⟩
  mul_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,k⟩
    exact ⟨mul_mem hx hy,(D.level_eq (min_le_right _ _) hx hy).mpr (Deep.add h k)⟩
  inv_mem' := by
    rintro x ⟨hx,h⟩
    have he := D.add x⁻¹ (inv_mem hx) x hx
    rw [inv_mul_cancel,D.zero,zero_sub] at he
    have hh := Deep.neg (smaller he (min_le_right i r))
    rw [neg_neg] at hh
    exact ⟨inv_mem hx,by simpa only [add_sub_cancel_right] using hh.sub h⟩
  isOpen' := V.isOpen.inter ((open_level _).preimage D.cont)

theorem mem (hi : i ≤ r) : x ∈ D.ker i ↔ x ∈ V ∧ atLevel i (D.f x) := by
  change x ∈ V ∧ atLevel (min i r) (D.f x) ↔ _
  rw [min_eq_left hi]

theorem base : D.ker 0 = V := by
  ext x
  rw [D.mem (Nat.zero_le r)]
  exact ⟨And.left,fun hx ↦ ⟨hx,D.bounded _ hx⟩⟩

theorem le (i : ℕ) : D.ker i ≤ V := fun _ h ↦ h.1

theorem sub (h : i ≤ j) : D.ker j ≤ D.ker i :=
  fun _ hx ↦ ⟨hx.1,smaller hx.2 (min_le_min_right _ h)⟩

theorem eq (hi : i ≤ r) (hx : x ∈ V) (hy : y ∈ V) :
    q (D.ker i) x = q (D.ker i) y ↔ atLevel i (D.f x - D.f y) := by
  rw [eq_comm,qe,D.mem hi,and_iff_right (mul_mem (inv_mem hy) hx)]
  have h := smaller (D.add y hy _ (mul_mem (inv_mem hy) hx)) hi
  rw [mul_inv_cancel_left,← sub_sub] at h
  exact (agree h).symm

theorem stable (hg : g ∈ V) (hi : i ≤ r) : Stable (D.ker i) g := by
  intro t ht
  obtain ⟨ht,hf⟩ := (D.mem hi).mp ht
  rw [D.eq hi (mul_mem ht hg) hg]
  have h := (smaller (D.add _ ht _ hg) hi).add hf
  simpa only [sub_add_eq_sub_sub_swap,sub_add_cancel] using h

theorem linear (hg : g ∈ V) (k : ℕ) : atLevel r (D.f (g^k) - (k:ℚ_[p])*D.f g) := by
  induction k with
  | zero => rw [pow_zero,D.zero,Nat.cast_zero,zero_mul,sub_self];exact Deep.zero _
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    have h := Deep.add (D.add _ (pow_mem hg k) _ hg) ih
    rw [show D.f (g^k*g) - (D.f (g^k)+D.f g)+(D.f (g^k)-(k:ℚ_[p])*D.f g) =
      D.f (g^k*g)-((k:ℚ_[p])*D.f g+D.f g) by ring] at h
    exact h

end Coordinate

end BUFM.Sen.Rational
end

end


-- CoordinateSeries
section


/-! # A unit coordinate gives every consecutive cyclic layer -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {G : Type v} [Group G] [TopologicalSpace G]
variable {U V W : OpenSubgroup G} {g h x y : G}
namespace Rational
variable {p n r i j : ℕ} [hp : Fact p.Prime]
set_option linter.unusedSectionVars false
namespace Coordinate
variable (D : Coordinate V p r)

theorem powers (hg : g ∈ V) (hu : ‖D.f g‖ = 1) (hi : i+j ≤ r) :
    Period (D.ker (i+j)) (g^(p^i)) (p^j) := by
  intro k
  rw [← pow_mul,D.mem hi,and_iff_right (pow_mem hg _),
    agree (smaller (D.linear hg (p^i*k)) hi),remove_factor i j k hu]

theorem first_return (hg : g ∈ V) (hu : ‖D.f g‖ = 1) (hi : i ≤ r) :
    Period (D.ker i) g (p^i) := by
  simpa using D.powers (i:=0) (j:=i) hg hu (by omega)

theorem lift_digit (hg : g ∈ V) (hu : ‖D.f g‖ = 1)
    (hi : i < r) (hx : x ∈ D.ker i) :
    ∃ k : ℕ, q (D.ker (i+1)) x = q (D.ker (i+1)) ((g^(p^i))^k) := by
  obtain ⟨hx,hx'⟩ := (D.mem hi.le).mp hx
  obtain ⟨k,hk⟩ := multiple hx' hu
  refine ⟨k,?_⟩
  rw [← pow_mul,D.eq hi hx (pow_mem hg _)]
  exact (show atLevel (i+1) (D.f x-D.f (g^(p^i*k))) by
    have h := hk.sub (smaller (D.linear hg (p^i*k)) hi)
    rwa [sub_sub_sub_cancel_right] at h)

theorem series (hg : g ∈ V) (hu : ‖D.f g‖ = 1) : Series D.ker g p r := by
  refine ⟨by rwa [D.base],fun _ ↦ D.stable hg,?_,?_⟩
  · intro i hi
    refine ⟨hp.out.pos,D.sub (Nat.le_succ i),(D.first_return hg hu hi.le).ret,
      D.stable (pow_mem hg _) hi,?_,fun _ hx ↦ D.lift_digit hg hu hi hx⟩
    simpa using D.powers (i:=i) (j:=1) hg hu hi
  · intro i hi
    simpa only [pow_two] using D.powers (i:=i) (j:=2) hg hu hi

theorem second (hg : g ∈ V) (hu : ‖D.f g‖ = 1) (hr : 2 ≤ r)
    (hW : W ≤ D.ker 1) (hw : g^p ∈ W) : Cycle (W ⊓ D.ker 2) W (g^p) p := by
  have T := (D.series hg hu).layer 1 hr
  rw [pow_one] at T
  refine ⟨hp.out.pos,inf_le_left,hw,?_,?_,?_⟩
  · intro h hh
    rw [qe]
    exact ⟨show (h*g^p)⁻¹*g^p ∈ W from mul_mem (inv_mem (mul_mem (show h ∈ W from hh.1) hw)) hw,qe.mp (T.stable h hh.2)⟩
  · intro k
    exact ⟨fun h ↦ (T.period k).mp h.2,fun h ↦ ⟨pow_mem hw k,(T.period k).mpr h⟩⟩
  · intro x hx
    obtain ⟨k,hk⟩ := T.cover x (hW hx)
    exact ⟨k,qe.mpr ⟨show x⁻¹*(g^p)^k ∈ W from mul_mem (inv_mem hx) (pow_mem hw _),qe.mp hk⟩⟩

theorem data (hg : g ∈ V) (hu : ‖D.f g‖ = 1) (hr : 2 ≤ r)
    (hW : W ≤ D.ker 1) (hw : g^p ∈ W) (h₁ : U ≤ W) (h₂ : U ≤ D.ker 2) :
    ∃ N Y J : OpenSubgroup G, W ≤ N ∧ J ≤ Y ∧ U ≤ J ∧ Cycle N V g p ∧
       Cycle Y N (g^p) p ∧ Cycle J W (g^p) p ∧ Stable Y g ∧ Period Y g (p*p) := by
  have S := D.series hg hu
  refine ⟨D.ker 1,D.ker 2,W ⊓ D.ker 2,hW,inf_le_right,le_inf h₁ h₂,?_,?_,
    D.second hg hu hr hW hw,S.stable _ hr,?_⟩
  · simpa only [D.base] using S.first (by omega)
  · simpa only [pow_one] using S.layer 1 hr
  · simpa using S.pair 0 (by omega)

end BUFM.Sen.Rational.Coordinate
end

end


-- CongruenceGroups
section



/-! # Congruence groups of inverse rational matrices -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {G : Type v} [Group G] [TopologicalSpace G]
variable {U V W : OpenSubgroup G} {g h x y : G}
namespace Rational
variable {p n r i j : ℕ} [hp : Fact p.Prime]
set_option linter.unusedSectionVars false
variable {ι : Type w} [Fintype ι] [DecidableEq ι] [ContinuousInv G]
open Matrix

/-- The matrix of the inverse representation, convenient for periods. -/
structure System (G : Type v) [Group G] [TopologicalSpace G] (ι : Type w)
    [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] where
  M : G → Matrix ι ι ℚ_[p]
  one : M 1 = 1
  op : ∀ g h, M (g*h) = M h * M g
  cont : ∀ i j, Continuous (fun g ↦ M g i j)

namespace System
variable (D : System G ι p) (V : OpenSubgroup G)

def d (g : G) := D.M g - 1

def close (n : ℕ) (g : G) : Prop := ∀ i j, atLevel n (D.d g i j)

theorem zero (i j : ι) : D.d 1 i j = 0 := by rw [d,D.one,sub_self,Matrix.zero_apply]

theorem defect (hg : D.close n g) (hh : D.close n h) (i j : ι) :
    atLevel (n+n) (D.d (g*h) i j-(D.d g i j + D.d h i j)) := by
  have he : D.d (g*h) - (D.d g + D.d h) = D.d h * D.d g := by
    rw [d,d,d,D.op,mul_sub,sub_mul,Matrix.one_mul,Matrix.mul_one]
    abel
  rw [← Matrix.add_apply,← Matrix.sub_apply,he,Matrix.mul_apply]
  exact Deep.sum _ (fun k _ ↦ combine (hh _ _) (hg _ _))

theorem product (hg : D.close n g) (hh : D.close n h) : D.close n (g*h) :=
  fun i j ↦ (agree (smaller (D.defect hg hh i j) (Nat.le_add_right n n))).mpr
    ((hg i j).add (hh i j))

theorem open_close (n : ℕ) : IsOpen {g | D.close n g} := by
  have he : {g | D.close n g} = ⋂ i, ⋂ j, {g | atLevel n (D.d g i j)} := by
    ext x; simp [close]
  rw [he]
  exact isOpen_iInter_of_finite (fun i ↦ isOpen_iInter_of_finite (fun j ↦
    (open_level n).preimage ((D.cont i j).sub (continuous_const (y:=(1:Matrix ι ι ℚ_[p]) i j)))))

def H (n : ℕ) : OpenSubgroup G where
  carrier := {g | g ∈ V ∧ D.close (n+1) g ∧ D.close (n+1) g⁻¹}
  one_mem' := by
    have h : D.close (n+1) 1 := fun i j ↦ by rw [D.zero];exact Deep.zero _
    rw [Set.mem_setOf_eq,inv_one];exact ⟨one_mem _,h,h⟩
  mul_mem' := by
    rintro g h ⟨hg,hg₁,hg₂⟩ ⟨hh,hh₁,hh₂⟩
    exact ⟨mul_mem hg hh,D.product hg₁ hh₁,by rw [_root_.mul_inv_rev];exact D.product hh₂ hg₂⟩
  inv_mem' := by
    rintro g ⟨hg,h₁,h₂⟩
    exact ⟨inv_mem hg,h₂,by rw [inv_inv];exact h₁⟩
  isOpen' := V.isOpen.inter ((D.open_close _).inter ((D.open_close _).preimage continuous_inv))

theorem mem (n : ℕ) : g ∈ D.H V n ↔ g ∈ V ∧ D.close (n+1) g ∧ D.close (n+1) g⁻¹ := Iff.rfl

theorem mono {i j : ℕ} (h : i ≤ j) : D.H V j ≤ D.H V i := by
  intro g hg
  obtain ⟨hv,h₁,h₂⟩ := (D.mem V j).mp hg
  exact ⟨hv,fun k l ↦ smaller (h₁ k l) (by omega),fun k l ↦ smaller (h₂ k l) (by omega)⟩

end BUFM.Sen.Rational.System
end

end


-- MatrixCoordinate
section


/-! # Coordinate homomorphisms on deep congruence groups -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {G : Type v} [Group G] [TopologicalSpace G]
variable {U V W : OpenSubgroup G} {g h x y : G}
namespace Rational
variable {p n r i j : ℕ} [hp : Fact p.Prime]
set_option linter.unusedSectionVars false
variable {ι : Type w} [Fintype ι] [DecidableEq ι] [ContinuousInv G]
open Matrix
namespace System
variable (D : System G ι p) (V : OpenSubgroup G)

abbrev scaled (n : ℕ) (i j : ι) (g : G) :=
  D.d g i j/(p:ℚ_[p])^(n+1)

def coord (n : ℕ) (i j : ι) (hr : r ≤ n+1) : Coordinate (D.H V n) p r where
  f := D.scaled n i j
  zero := by rw [scaled,D.zero,zero_div]
  cont := ((D.cont i j).sub (continuous_const (y:=(1:Matrix ι ι ℚ_[p]) i j))).div_const _
  bounded g hg := (divide (n+1) 0 _).mpr (((D.mem V n).mp hg).2.1 i j)
  add g hg h hh := by
    change atLevel r (D.d (g*h) i j / _ - (D.d g i j / _ + D.d h i j / _))
    rw [← add_div,← sub_div,divide]
    exact smaller (D.defect ((D.mem V n).mp hg).2.1 ((D.mem V n).mp hh).2.1 i j)
      (by omega)

theorem detects (hg : g ∈ D.H V n) (hj : g ∉ D.H V (n+1)) :
    ∃ i j, ‖D.scaled n i j g‖ = 1 := by
  obtain ⟨hv,h₁,h₂⟩ := (D.mem V n).mp hg
  have h : ¬ D.close (n+1+1) g := by
    intro h
    apply hj
    refine ⟨hv,h,?_⟩
    intro i j
    have h' := smaller (D.defect h₁ h₂ i j) (show n+1+1 ≤ n+1+(n+1) by omega)
    rw [mul_inv_cancel,D.zero,zero_sub] at h'
    have k := (Deep.neg h').sub (h i j)
    rwa [neg_neg,add_sub_cancel_left] at k
  unfold close at h
  push_neg at h
  obtain ⟨i,j,hne⟩ := h
  exact ⟨i,j,exact_digit (h₁ _ _) hne⟩

theorem level_one {W : OpenSubgroup G} (d : Coordinate W p 1)
    (hg : g ∈ W) : atLevel 1 (d.f (g^p)) := by
  have h : atLevel 1 (p:ℚ_[p]) := (nat_criterion (p:=p) (n:=1) p).mpr (by rw [pow_one])
  have k : atLevel 1 ((p:ℚ_[p])*d.f g) := by
    have m := combine h (d.bounded g hg)
    rw [Nat.add_zero] at m
    exact m
  exact (agree (d.linear hg p)).mpr k

theorem power_close (hg : g ∈ D.H V n) : D.close (n+1+1) (g^p) := by
  intro i j
  have h := level_one (D.coord V n i j (show 1 ≤ n+1 by omega)) hg
  simp only [coord,scaled] at h
  exact (divide (n+1) 1 (D.d (g^p) i j)).mp h

theorem power (hg : g ∈ D.H V n) : g^p ∈ D.H V (n+1) := by
  refine ⟨pow_mem ((D.mem V n).mp hg).1 _,D.power_close V hg,?_⟩
  rw [← _root_.inv_pow]
  exact D.power_close V (inv_mem hg)

theorem next_ker (n : ℕ) (i j : ι) (hr : r ≤ n+1) (k : ℕ) (hk : k ≤ r) :
    D.H V (n+k) ≤ (D.coord V n i j hr).ker k := by
  intro g hg
  rw [(D.coord V n i j hr).mem hk]
  refine ⟨D.mono V (by omega) hg,(divide (n+1) k _).mpr ?_⟩
  exact smaller (((D.mem V (n+k)).mp hg).2.1 _ _) (by omega)

theorem lifts : Action.Lifts p (D.H V) := by
  intro n hn g hg hg'
  obtain ⟨i,j,hu⟩ := D.detects V hg hg'
  have hr : 2 ≤ n+1 := by omega
  exact (D.coord V n i j hr).data hg hu le_rfl
    (D.next_ker V n i j hr 1 (by omega)) (D.power V hg)
    (D.mono V (by omega)) (D.next_ker V n i j hr 2 le_rfl)

end BUFM.Sen.Rational.System
end

end


-- PeriodBounds
section


/-! # Uniform entrywise estimates for products of period matrices -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {C : Type u} [NormedField C]
variable [IsUltrametricDist C] {ι : Type w} [Fintype ι] {α : Type v} [Fintype α]
variable {β : Type*} {a b : ℝ}
open Matrix
set_option linter.unusedSectionVars false

def Bound (a : ℝ) (M : Matrix ι α C) : Prop := ∀ i j, Deep a (M i j)

theorem Bound.exists_lower (M : Matrix ι α C) : ∃ a : ℝ, Bound a M := by
  let s := insert 0 (Finset.univ.image (fun i : ι × α ↦ depth (M i.1 i.2)))
  refine ⟨s.min' (Finset.insert_nonempty _ _),fun i j ↦ (Deep.self _).mono ?_⟩
  exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem
    (fun k : ι × α ↦ depth (M k.1 k.2)) (Finset.mem_univ (i,j))))

theorem Bound.mono {M : Matrix ι α C} (h : Bound a M) (e : b ≤ a) : Bound b M :=
  fun i j ↦ (h i j).mono e

theorem Bound.mul {β : Type*} [Fintype β] {M : Matrix ι α C} {N : Matrix α β C}
    (h : Bound a M) (k : Bound b N) : Bound (a+b) (M*N) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Deep.sum _ (fun l _ ↦ (h i l).mul (k l j))

theorem Bound.map {K : Type*} [NormedField K] {M : Matrix ι α K} (f : K →+* C)
    (hf : ∀ x, ‖f x‖ = ‖x‖) (h : Bound a M) : Bound a (M.map f) := by
  intro i j
  rw [Matrix.map_apply,Deep,hf];exact h i j

end BUFM.Sen
end

end


-- RationalFrame
section



/-! # An invariant basis in coordinates over the completed field -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {G : Type v} [Group G] [TopologicalSpace G]
variable {U V W : OpenSubgroup G} {g h x y : G}
namespace Rational
variable {p n r i j : ℕ} [hp : Fact p.Prime]
set_option linter.unusedSectionVars false
variable {ι : Type w} [Fintype ι] [DecidableEq ι] [ContinuousInv G]
open Matrix
variable {C : Type u} [NormedField C] [IsUltrametricDist C]
variable {A : Action G C} {κ : Type*} [Fintype κ] [DecidableEq κ]

structure Scalars (A : Action G C) (p : ℕ) [Fact p.Prime] where
  val : ℚ_[p] →+* C
  norm : ∀ y, ‖val y‖ = ‖y‖
  fixed : ∀ g y, A.act g (val y) = val y

namespace Scalars
variable (E : Scalars A p)

theorem lift {y : ℚ_[p]} {a : ℝ} (hy : Deep a y) : Deep a (E.val y) := by
  rw [Deep,E.norm];exact hy

include E in
theorem prime : depth (p:C) = B p := by
  have h := E.norm p
  rw [map_natCast] at h
  rw [B,depth,depth,h]
end Scalars

/-- T changes coordinates from an invariant basis to a rational basis.
The index types of the two bases may differ. -/
structure Frame (D : System G ι p) (E : Scalars A p) (κ : Type*) [Fintype κ] [DecidableEq κ] where
  T : Matrix ι κ C
  S : Matrix κ ι C
  TS : T*S = 1
  ST : S*T = 1
  period : ∀ g, T.map (A.act g) = E.val.mapMatrix (D.M g) * T

variable {D : System G ι p} {E : Scalars A p}

namespace Frame
variable (F : Frame D E κ)

theorem change (g : G) :
    F.S.map (A.act g) = F.S * E.val.mapMatrix (D.M g⁻¹) := by
  have h : (F.S.map (A.act g)) * F.T.map (A.act g) = 1 := by
    change F.S.map (A.act g).toRingHom * F.T.map (A.act g).toRingHom = _
    rw [← Matrix.map_mul,F.ST,Matrix.map_one _ (map_zero _) (map_one _)]
  have h' : E.val.mapMatrix (D.M g)*E.val.mapMatrix (D.M g⁻¹) = 1 := by
    rw [← map_mul,← D.op,inv_mul_cancel,D.one,map_one]
  have ht := congrArg (fun m : Matrix κ κ C ↦ m * F.S * E.val.mapMatrix (D.M g⁻¹)) h
  dsimp only at ht
  rw [Matrix.one_mul,F.period,Matrix.mul_assoc _ _ F.S,Matrix.mul_assoc _ F.T F.S,
    F.TS,Matrix.mul_one,Matrix.mul_assoc,h',Matrix.mul_one] at ht
  exact ht

theorem move (g : G) :
    F.S.map (A.act g) - F.S = F.S * E.val.mapMatrix (D.d g⁻¹) := by
  rw [F.change,System.d,map_sub,map_one,Matrix.mul_sub,Matrix.mul_one]

theorem small_change (V : OpenSubgroup G) {b : ℝ} (hb : Bound b F.S)
    (hg : g ∈ D.H V n) : Bound (b + val p (n+1)) (F.S.map (A.act g)-F.S) := by
  rw [F.move]
  exact hb.mul (Bound.map E.val E.norm (show Bound (val p (n+1)) (D.d g⁻¹)
    from ((D.mem V n).mp hg).2.2))

end BUFM.Sen.Rational.Frame
end

end


-- ApproximateFrame
section


/-! # A single invariant approximation to the inverse period matrix -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {G : Type v} [Group G] [TopologicalSpace G]
variable {U V W : OpenSubgroup G} {g h x y : G}
namespace Rational
variable {p n r i j : ℕ} [hp : Fact p.Prime]
set_option linter.unusedSectionVars false
variable {ι : Type w} [Fintype ι] [DecidableEq ι] [ContinuousInv G]
open Matrix
variable {C : Type u} [NormedField C] [IsUltrametricDist C]
variable {A : Action G C} {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {D : System G ι p} {E : Scalars A p}
namespace Frame
variable (F : Frame D E κ) {V : OpenSubgroup G}

variable {c : ℝ}

theorem fixed_approx (V : OpenSubgroup G) (hA : A.Approx c) (n : ℕ)
    {b : ℝ} (hb : Bound b F.S) :
    ∃ L : Matrix κ ι C, (∀ i j, L i j ∈ A.K (D.H V n)) ∧
      Bound (b+val p (n+1)-c) (L-F.S) := by
  have h : ∀ i j, ∃ y ∈ A.K (D.H V n),
      Deep (b+val p (n+1)-c) (y-F.S i j) :=
    fun i j ↦ hA _ _ _ (fun g hg ↦ F.small_change V hb hg i j)
  choose L hL hbound using h
  exact ⟨Matrix.of L,hL,hbound⟩

theorem accuracy (V : OpenSubgroup G) (hA : A.Approx c) (r k : ℕ) :
    ∃ n ≥ k, r ≤ n+1 ∧ ∃ L : Matrix κ ι C, (∀ i j, L i j ∈ A.K (D.H V n)) ∧
      Bound (val p r) (F.T * L - 1) := by
  obtain ⟨a,ha⟩ := Bound.exists_lower F.T
  obtain ⟨b,hb⟩ := Bound.exists_lower F.S
  obtain ⟨m,hm⟩ := exists_nat_ge ((val p r-a-b+c)/B p)
  let n := m+k+r
  obtain ⟨L,hL,hB⟩ := F.fixed_approx V hA n hb
  refine ⟨n,by omega,by omega,L,hL,?_⟩
  have he := ha.mul hB
  rw [Matrix.mul_sub,F.TS] at he
  refine he.mono ?_
  have hnp : (m:ℝ) * B p ≤ val p (n+1) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (positive p).le
  linarith [(div_le_iff₀ (positive p)).mp hm]

theorem error_equation {L : Matrix κ ι C} (hL : ∀ i j, A.act g (L i j) = L i j) :
    (F.T * L).map (A.act g) - F.T * L - E.val.mapMatrix (D.d g) =
      E.val.mapMatrix (D.d g) * (F.T * L - 1) := by
  have h : L.map (A.act g).toRingHom = L := by ext i j; exact hL i j
  have he : (F.T*L).map (A.act g) = E.val.mapMatrix (D.M g) * (F.T*L) := by
    change (F.T*L).map (A.act g).toRingHom = _
    rw [Matrix.map_mul,h,← Matrix.mul_assoc]
    exact congrArg (· * L) (F.period g)
  rw [he,System.d,map_sub,map_one,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul]

theorem matrix_error {L : Matrix κ ι C} (hL : ∀ i j, L i j ∈ A.K (D.H V n))
    (h : Bound (val p r) (F.T*L-1)) (hg : g ∈ D.H V n) :
    Bound (val p (n+1)+val p r)
      ((F.T*L).map (A.act g) - F.T*L - E.val.mapMatrix (D.d g)) := by
  rw [F.error_equation (fun i j ↦ A.fix (hL _ _) hg)]
  exact (Bound.map E.val E.norm (show Bound (val p (n+1)) (D.d g)
    from ((D.mem V n).mp hg).2.1)).mul h

end BUFM.Sen.Rational.Frame
end

end


-- MatrixSignal
section


/-! # A high precision additive period from a moving matrix coefficient -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {G : Type v} [Group G] [TopologicalSpace G]
variable {U V W : OpenSubgroup G} {g h x y : G}
namespace Rational
variable {p n r i j : ℕ} [hp : Fact p.Prime]
set_option linter.unusedSectionVars false
variable {ι : Type w} [Fintype ι] [DecidableEq ι] [ContinuousInv G]
open Matrix
variable {C : Type u} [NormedField C] [IsUltrametricDist C]
variable {A : Action G C} {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {D : System G ι p} {E : Scalars A p}
namespace Frame
variable (F : Frame D E κ) {V : OpenSubgroup G}

theorem divided_error {L : Matrix κ ι C} (hL : ∀ i j, L i j ∈ A.K (D.H V n))
    (h : Bound (val p r) (F.T*L-1)) (hg : g ∈ D.H V n) (i j : ι) :
    let x := (F.T*L) i j/(p:C)^(n+1)
    Deep (val p r) (A.act g x-x-E.val (D.scaled n i j g)) := by
  let he := F.matrix_error hL h hg i j
  have he' : Deep (val p (n+1) + val p r)
      (A.act g ((F.T*L) i j)-(F.T*L) i j-E.val (D.d g i j)) := he
  have ht := he'.div ((p:C)^(n+1))
  rw [depth_pow,E.prime,show ((n+1:ℕ):ℝ)*B p = val p (n+1) from rfl,add_sub_cancel_left] at ht
  dsimp only
  rw [System.scaled,map_div₀,map_pow,map_natCast,map_div₀,map_pow,map_natCast,
    ← sub_div,← sub_div]
  exact ht

theorem signal {L : Matrix κ ι C} (hL : ∀ i j, L i j ∈ A.K (D.H V n))
    (h : Bound (val p r) (F.T*L-1)) (hg : g ∈ D.H V n) (i j : ι)
    (hr : r ≤ n+1) (hu : ‖D.scaled n i j g‖ = 1) :
    A.Signal p r (D.H V n) ((D.coord V n i j hr).ker r) g := by
  let z := E.val (D.scaled n i j g)
  have hn : ‖z‖ = 1 := (E.norm _).trans hu
  refine ⟨(F.T*L) i j/(p:C)^(n+1),z,fun t _ ↦ E.fixed t _,norm_ne_zero_iff.mp
    (by rw [hn];exact one_ne_zero),by simp [depth,hn],?_,?_⟩
  · rw [E.prime];exact F.divided_error hL h hg i j
  intro t ht
  obtain ⟨ht',he⟩ := ((D.coord V n i j hr).mem le_rfl).mp ht
  have hm := F.divided_error hL h ht' i j
  have h₁ : atLevel r (D.scaled n i j t) := he
  have h₂ := Deep.add hm (E.lift h₁)
  rw [E.prime]
  simpa only [sub_add_cancel] using h₂

include F in
theorem all_periods (V : OpenSubgroup G) {c : ℝ} (hA : A.Approx c) :
    A.Periods p (D.H V) := by
  intro r hr k
  obtain ⟨n,hn,h₁,L,hL,h⟩ := F.accuracy V hA r k
  refine ⟨n,hn,?_⟩
  intro g hg hg'
  obtain ⟨i,j,hu⟩ := D.detects V hg hg'
  let d := D.coord V n i j h₁
  exact ⟨d.ker,d.base,D.next_ker V n i j h₁ 1 (by omega),d.series hg hu,
    F.signal hL h hg i j h₁ hu⟩

end BUFM.Sen.Rational.Frame
end

end
