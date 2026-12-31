import Lean
import Verify
import CoreBatch10906


-- IntegralCrystallineSeries
section





/-! # The two crystalline actions from one integral divided power ring -/

noncomputable section
namespace BUFM.Periods.DividedPowers

open scoped Classical
open BUFM.Periods.Truncated
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000
variable {E : Type u} [Field E] [CharZero E]
    {R : Type v} [CommRing R] {W : Type w} [CommRing W]
    {p : ℕ}

/-- Coefficients of (1-X)^m - 1 - m log(1-X) in divided powers. -/
def residue (m : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => (-1 : ℤ)^(i+1) * (m.descFactorial (i+1) : ℤ) + m * (i.factorial : ℤ)

theorem falling (m i : ℕ) :
    (m.descFactorial (i+1) : ℤ) = ((m:ℤ)-i) * (m.descFactorial i : ℤ) := by
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  rcases le_or_gt i m with h|h
  · rw [Nat.cast_sub h]
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr h,Nat.cast_zero,mul_zero,mul_zero]

theorem residue_step (m i : ℕ) :
    residue m (i+2) = ((i:ℤ)+1-m)*residue m (i+1)+(m:ℤ)^2*i.factorial := by
  rw [residue,residue,falling m (i+1),pow_succ _ (i+1),Nat.factorial_succ]
  push_cast
  ring

theorem square_dvd (m i : ℕ) : (m:ℤ)^2 ∣ residue m i := by
  cases i with
  | zero => exact dvd_zero _
  | succ i =>
    induction i with
    | zero => simp [residue]
    | succ i ih =>
      rw [residue_step]
      exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

def correction (m i : ℕ) : ℤ := residue m i / (m:ℤ)^2

theorem correction_spec (m i : ℕ) :
    residue m i = (m:ℤ)^2 * correction m i :=
  (Int.mul_ediv_cancel' (square_dvd m i)).symm

def Null (p : ℕ) (f : ℕ → W) : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ i ≥ N, (p:W)^d ∣ f i

theorem correction_null {m : ℕ} (hm : 0 < m) (hp : 0 < p) :
    Null p (correction m) := by
  intro d
  refine ⟨m^2*p^d + m + 1,?_⟩
  rintro (_|i) h
  · omega
  have ht : m < i+1 := by omega
  have he : residue m (i+1) = (m:ℤ)*i.factorial := by
    rw [residue,Nat.descFactorial_eq_zero_iff_lt.mpr ht]
    simp
  have hd : (m:ℤ)^2*(p:ℤ)^d ∣ (i.factorial:ℤ) := by
    exact_mod_cast Nat.dvd_factorial (show 0 < m^2*p^d by positivity) (show m^2*p^d ≤ i by omega)
  have e : (m:ℤ)^2*(p:ℤ)^d ∣ (m:ℤ)^2 * correction m (i+1) := by
    rw [← correction_spec,he]
    exact dvd_mul_of_dvd_right hd _
  exact (mul_dvd_mul_iff_left (show (m:ℤ)^2 ≠ 0 by positivity)).mp e

def scaled (m : ℕ) (a : W) (i : ℕ) : W := (correction m i : W) * a^i

theorem scaled_null {m : ℕ} (hm : 0 < m) (hp : 0 < p) (a : W) :
    Null p (scaled m a) := by
  intro d
  obtain ⟨n,hn⟩ := correction_null hm hp d
  refine ⟨n,fun i hi ↦ ?_⟩
  obtain ⟨b,hb⟩ := hn i hi
  rw [scaled,hb,Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_assoc]
  exact dvd_mul_right _ _

theorem coefficient (m i : ℕ) (x : E) :
    (-x)^i * (m.choose i:E) + (m:E) * (x^i / (i:E)) =
      (if i = 0 then 1 else 0) +
        (m:E)^2 * ((correction m i : E) * (x^i / (i.factorial:E))) := by
  cases i with
  | zero =>
    have h : (correction m 0 : E) = 0 := by simp [correction,residue]
    simp [h]
  | succ i =>
    have h := congrArg (Int.cast (R:=E)) (correction_spec m (i+1))
    rw [residue,Nat.descFactorial_eq_factorial_mul_choose,Nat.factorial_succ] at h
    push_cast at h
    rw [if_neg (Nat.succ_ne_zero i),zero_add,← mul_assoc,← h,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,neg_pow]
    have hf : (i.factorial:E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn : (i:E)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    field_simp
    ring

omit [CharZero E] in
theorem binomial (m n : ℕ) (hn : m < n) (x : E) :
    ∑ i ∈ Finset.range n, (-x)^i * (m.choose i:E) = (1-x)^m := by
  conv_rhs => rw [show 1-x = -x+1 by ring,add_pow]
  simp only [one_pow,mul_one]
  symm
  apply Finset.sum_subset (Finset.range_mono hn)
  intro i _ hi
  rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (Nat.not_lt.mp
      (mt Finset.mem_range.mpr hi))),Nat.cast_zero,mul_zero]

def partialSum (j : W →+* E) (q : W) (f : ℕ → W) (n : ℕ) : E :=
  ∑ i ∈ Finset.range n, j (f i) * (j q ^ i / (i.factorial:E))

theorem power_log (j : W →+* E) (q a : W) (m n : ℕ) (hn : m < n) :
    (1-j (q*a))^m + (m:E) * jet n (j (q*a)) =
      1 + (m:E)^2 * partialSum j q (scaled m a) n := by
  have e := Finset.sum_congr (s₁:=Finset.range n) (s₂:=Finset.range n) rfl
    (fun i _ ↦ coefficient m i (j (q*a)))
  rw [Finset.sum_add_distrib,binomial m n hn,← Finset.mul_sum,
    Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',
    if_pos (Finset.mem_range.mpr ((Nat.zero_le m).trans_lt hn))] at e
  rw [jet,e]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [scaled,map_mul,map_mul,map_intCast,map_pow,mul_pow]
  ring

def Expansion (D : Subring E) (j : W →+* E) (q : W) (f : ℕ → W) (x : E) : Prop :=
  ∀ n : ℕ, ∃ z ∈ D, x = partialSum j q f n + (j q)^n*z

theorem correction_in_ring {D : Subring E} {j : W →+* E} {q a : W}
    {β t : E} (hb : β ∈ D)
    (sep : ∀ x : E, (∀ n : ℕ, ∃ z ∈ D, x = β^n*z) → x = 0)
    (hq : j q = (p:E)*β)
    (ht : satisfies D β (1-j (q*a)) t)
    {m : ℕ} {y : E} (hy : Expansion D j q (scaled m a) y) :
    (1-j (q*a))^m - 1 - (m:E)*t = (m:E)^2 * y := by
  apply sub_eq_zero.mp
  apply sep
  intro n
  let N := n + (m+1)
  have hN : m < N := by unfold N;omega
  obtain ⟨z,hz,ez⟩ := hy N
  obtain ⟨u,hu,eu⟩ := ht N
  rw [sub_sub_cancel] at eu
  have eh := power_log j q a m N hN
  rw [hq,mul_pow] at ez
  refine ⟨β^(m+1) * (-(m:E)*u - (m:E)^2*(p:E)^N*z),?_,?_⟩
  · exact mul_mem (pow_mem hb _) (sub_mem (mul_mem (neg_mem (natCast_mem D _)) hu)
      (mul_mem (mul_mem (pow_mem (natCast_mem D _) _) (pow_mem (natCast_mem D _) _)) hz))
  conv_rhs => rw [← mul_assoc,← pow_add]
  change _ = β^N * _
  linear_combination eh - (m:E)*eu - (m:E)^2*ez

theorem denominators_clear (j : W →+* E) (q : W) (f : ℕ → W) (n : ℕ) :
    ∃ w : W, j w = (n.factorial:E) * partialSum j q f n := by
  refine ⟨∑ i ∈ Finset.range n, (↑(n.factorial / i.factorial) : W) * f i * q^i, ?_⟩
  rw [map_sum,partialSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : ((n.factorial / i.factorial : ℕ):E) * i.factorial = (n.factorial:E) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Finset.mem_range.mp hi).le)
  rw [map_mul,map_mul,map_natCast,map_pow,← h]
  have hn : (i.factorial:E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  ring

/-- The two descriptions of the same integral ring. One concerns sums
in the de Rham filtration. The other gives finite approximations to an
integral element in the p-adic topology of the divided power envelope. -/
structure Integral (p : ℕ) (j : W →+* R) (ι : R →+* E) (q : W)
    (D : Subring E) (A : Subring R) : Prop where
  separated : ∀ x : R, (∀ n : ℕ, ∃ y ∈ A, x = (p:R)^n * y) → x = 0
  images : ∀ x ∈ A, ∃ f : ℕ → W, Expansion D (ι.comp j) q f (ι x) ∧
    ∀ d : ℕ, ∃ n : ℕ, ∃ y ∈ A, ι x = partialSum (ι.comp j) q f n + (p:E)^d * ι y
  series : ∀ f : ℕ → W, Null p f → ∃ x ∈ A, Expansion D (ι.comp j) q f (ι x)

variable {j : W →+* R} {ι : R →+* E} {q : W}
    {D : Subring E} {A : Subring R}

theorem cancel (hi : Function.Injective ι) {m : ℕ} (hm : m ≠ 0) {x y : R}
    (h : (m:R)*x = (m:R)*y) : x = y := by
  have e := congrArg ι h
  rw [map_mul,map_mul,map_natCast] at e
  exact hi (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm) e)

theorem Integral.unique (H : Integral p j ι q D A) (hi : Function.Injective ι)
    (φ ψ : R →+* R) (hφ : ∀ x ∈ A, φ x ∈ A) (hψ : ∀ x ∈ A, ψ x ∈ A)
    (hw : ∀ a, φ (j a) = ψ (j a)) (x : R) (hx : x ∈ A) : φ x = ψ x := by
  obtain ⟨f,_,h⟩ := H.images x hx
  apply sub_eq_zero.mp
  apply H.separated
  intro d
  obtain ⟨n,y,hy,e⟩ := h d
  obtain ⟨w,hw'⟩ := denominators_clear (ι.comp j) q f n
  have h' : (n.factorial:R)*(x-(p:R)^d*y) = j w := by
    apply hi
    rw [map_mul,map_natCast,map_sub,map_mul,map_pow,map_natCast,e,add_sub_cancel_right]
    exact hw'.symm
  have hh : φ (x-(p:R)^d*y) = ψ (x-(p:R)^d*y) := by
    apply cancel hi (Nat.factorial_ne_zero n)
    simpa only [← h',map_mul,map_natCast] using hw w
  simp only [map_sub,map_mul,map_pow,map_natCast] at hh
  refine ⟨φ y - ψ y, sub_mem (hφ y hy) (hψ y hy), ?_⟩
  linear_combination hh

theorem Integral.on_fraction_ring (H : Integral p j ι q D A) (hi : Function.Injective ι)
    (φ ψ : R →+* R) (hφ : ∀ x ∈ A, φ x ∈ A) (hψ : ∀ x ∈ A, ψ x ∈ A)
    (hw : ∀ a, φ (j a) = ψ (j a)) (t : Rˣ) (ht : t.val ∈ A)
    (h : ∀ x, ∃ n : ℕ, t.val^n * x ∈ A) (x : R) : φ x = ψ x := by
  obtain ⟨n,hn⟩ := h x
  have e := H.unique hi φ ψ hφ hψ hw _ hn
  rw [map_mul,map_mul,map_pow,map_pow,H.unique hi φ ψ hφ hψ hw _ ht] at e
  exact ((t.isUnit.map ψ).pow n).mul_right_inj.mp e

theorem Integral.estimate (H : Integral p j ι q D A) (hi : Function.Injective ι)
    (hp : p > 0) {β : E} (hb : β ∈ D)
    (sep : ∀ x : E, (∀ n : ℕ, ∃ z ∈ D, x = β^n*z) → x = 0)
    (hq : ι (j q) = (p:E)*β)
    {u : W} (hd : q ∣ 1-u) {t : R}
    (ht : satisfies D β (ι (j u)) (ι t)) {m : ℕ} (hm : 0 < m) :
    ∃ y ∈ A, j u ^ m - 1 - (m:R)*t = (m:R)^2*y := by
  obtain ⟨a,e⟩ := hd
  have eu : 1-(ι.comp j) (q*a) = ι (j u) := by
    rw [← e,map_sub,map_one,sub_sub_cancel];rfl
  obtain ⟨y,hy,he⟩ := H.series _ (scaled_null hm hp a)
  have l := correction_in_ring (p:=p) (j:=ι.comp j) (q:=q) (a:=a)
    hb sep hq (show satisfies D β (1-(ι.comp j) (q*a)) (ι t) by rw [eu];exact ht) he
  rw [eu] at l
  refine ⟨y,hy,hi ?_⟩
  rw [map_sub,map_sub,map_one,map_pow,map_mul,map_natCast,map_mul,map_pow,map_natCast]
  exact l

theorem Integral.frobenius_period (H : Integral p j ι q D A) (hi : Function.Injective ι)
    (hp : p > 0) (φ : R →+* R) (hφ : ∀ x ∈ A, φ x ∈ A)
    {u t : R} (hu : φ u = u^p)
    (h : ∀ m : ℕ, 0 < m → ∃ y ∈ A, u^m - 1 - (m:R)*t = (m:R)^2 * y) :
    φ t = (p:R)*t := by
  apply sub_eq_zero.mp
  apply H.separated
  intro n
  let m := p^n
  have hm : m > 0 := pow_pos hp _
  obtain ⟨y,hy,ey⟩ := h m hm
  obtain ⟨z,hz,ez⟩ := h (p*m) (Nat.mul_pos hp hm)
  have e := congrArg φ ey
  simp only [map_sub,map_mul,map_pow,map_one,map_natCast,hu,← pow_mul] at e
  rw [Nat.cast_mul] at ez
  refine ⟨(p:R)^2*z-φ y, sub_mem (mul_mem (pow_mem (natCast_mem A _) 2) hz) (hφ _ hy),?_⟩
  rw [← Nat.cast_pow]
  change _ = (m:R) * _
  apply cancel hi hm.ne'
  linear_combination ez - e

open BUFM.Periods.LogSeries

/-- The one integral ring used for every expansion. -/
structure Presentation (p : ℕ) (j : W →+* R) (ι : R →+* E) (q : W)
    (D : Subring E) (A : Subring R) : Prop where
  images : ∀ x ∈ A, ∃ f : ℕ → W, Expansion D (ι.comp j) q f (ι x) ∧
    ∀ d : ℕ, ∃ n : ℕ, ∃ y ∈ A, ι x = partialSum (ι.comp j) q f n + (p:E)^d * ι y
  series : ∀ f : ℕ → W, Null p f → ∃ x ∈ A, Expansion D (ι.comp j) q f (ι x)

omit [CharZero E] in
theorem Expansion.divided {f : ℕ → W} {x : E} {k : W →+* E}
    (h : Expansion D k q f x) :
    Digits.divided k.range D (k q) x := by
  constructor
  · obtain ⟨z,hz,e⟩ := h 0
    simpa [e,partialSum] using hz
  intro n
  obtain ⟨z,hz,e⟩ := h n
  exact ⟨fun i ↦ k (f i),fun i _ ↦ ⟨f i,rfl⟩,z,hz,e⟩

theorem Presentation.integral (H : Presentation p j ι q D A) (hp : p.Prime)
    (hi : Function.Injective ι) {β : E} (hq : ι (j q) = (p:E)*β)
    (dig : Digits p β (ι.comp j).range D) : Integral p j ι q D A := by
  refine ⟨?_, H.images, H.series⟩
  intro x h
  apply hi
  rw [map_zero]
  apply dig.valid.totally_separated
  intro n
  obtain ⟨y,hy,e⟩ := h n
  obtain ⟨f,he,_⟩ := H.images y hy
  rw [e,map_mul,map_pow,map_natCast,mul_div_cancel_left₀ _
    (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero))]
  apply dig.has_jets hp
  rw [← hq]
  exact he.divided

omit [CharZero E] in
theorem Integral.contains (H : Integral p j ι q D A) (hi : Function.Injective ι)
    {β : E} (hb : β ∈ D) (hq : ι (j q) = (p:E)*β)
    (sep : ∀ x : E, (∀ n : ℕ, ∃ b ∈ D, x = β^n*b) → x = 0)
    (a : W) : j a ∈ A := by
  let f (i : ℕ) : W := if i = 0 then a else 0
  have hf : Null p f := by
    intro d
    refine ⟨1,fun i hi ↦ ?_⟩
    rw [show f i = 0 from if_neg (by omega)]
    exact dvd_zero _
  obtain ⟨y,hy,e⟩ := H.series f hf
  have ha : y = j a := by
    apply hi
    apply sub_eq_zero.mp
    apply sep
    intro n
    obtain ⟨z,hz,eq⟩ := e (n+1)
    have he : partialSum (ι.comp j) q f (n+1) = ι (j a) := by
      unfold partialSum
      rw [Finset.sum_range_succ']
      simp [f]
    rw [he,RingHom.comp_apply,hq,mul_pow,pow_succ β] at eq
    refine ⟨(p:E)^(n+1)*β*z,mul_mem (mul_mem (pow_mem (natCast_mem D _) _) hb) hz,?_⟩
    rw [eq]
    ring
  exact ha ▸ hy

theorem Integral.common (H : Integral p j ι q D A) (hi : Function.Injective ι)
    (hp : p.Prime) {β : E} (dig : BUFM.Periods.LogSeries.Digits p β (ι.comp j).range D)
    (hq : ι (j q) = (p:E)*β)
    {u : W} (hd : q ∣ 1-u) {t : R}
    (ht : satisfies D β (ι (j u)) (ι t))
    (φ : R →+* R) (hφ : ∀ x ∈ A, φ x ∈ A) (hu : φ (j u) = j u^p) :
    t ∈ A ∧ φ t = (p:R)*t := by
  have h (m : ℕ) (hm : m > 0) :=
    H.estimate hi hp.pos dig.parameter dig.intersection hq hd ht hm
  refine ⟨?_, H.frobenius_period hi hp.pos φ hφ hu h⟩
  obtain ⟨y,hy,e⟩ := h 1 Nat.one_pos
  rw [pow_one,Nat.cast_one,one_mul,one_pow,one_mul] at e
  rw [show t = j u - 1 - y by linear_combination -e]
  exact sub_mem (sub_mem (H.contains hi dig.parameter hq dig.intersection u) A.one_mem) hy
end BUFM.Periods.DividedPowers
end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v w
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 560000
variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B} {t : B.Rˣ}
attribute [local instance] cpBase

open BUFM.Periods.Truncated
namespace Radicals
open IsLocalRing
namespace Tilt

attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants

variable (C : Package.{u})

open BUFM.Periods.DividedPowers
namespace Envelope

/-- An integral crystalline subring inside the same ambient period field.
The two operations need only preserve this ring. -/
structure Data (C : Package.{u}) (p : ℕ) [Fact p.Prime]
    (A : Subring (C.F.crystal p).R) : Prop where
  presentation : Presentation p (C.F.crystal p).j (C.atPrime p).V.ι (ξ p)
    (C.atPrime p).O.toSubring A
  stable : ∀ g x, x ∈ A → (C.F.crystal p).σ g x ∈ A
  frobenius : ∀ x, x ∈ A → (C.F.crystal p).φ x ∈ A
  invert : ∀ x, ∃ n : ℕ, (C.F.crystal p).t.val^n * x ∈ A

theorem parameter (h : integralAt C p) :
    (C.atPrime p).V.ι ((C.F.crystal p).j (ξ p)) =
      (p:(C.atPrime p).V.Y) * (β C h).val :=
  (congrArg Subtype.val (scale_β C h)).symm

theorem divides_unity (h : integralAt C p) (r : ReductionLaws C h) :
    ξ p ∣ 1 - rep p (unity (chosen p)) := by
  apply divides C h r
  have he := ((chosen p).primitive 0).pow_eq_one
  rw [pow_zero,pow_one] at he
  rw [map_sub,map_one,r.eval,show (unity (chosen p)).val 0 = 1 from he,map_one,sub_self]

theorem agreement (B : Crystal p) (g : G p) (x : Witt p) :
    B.φ (B.σ g (B.j x)) = B.σ g (B.φ (B.j x)) := by
  rw [B.galois,B.frob,B.frob,B.galois,action_commutes]

theorem everywhere (A : Subring (C.F.crystal p).R)
    (H : Data C p A) (h : integralAt C p) (r : ReductionLaws C h)
    (ht : satisfies (C.atPrime p).O.toSubring (β C h).val
      (mapInto C p (rep p (unity (chosen p)))) (C.atPrime p).τ)
    (hf : fractions (C.F.crystal p)) :
    Laws (C.F.crystal p) := by
  letI : CharZero (C.atPrime p).V.Y := Algebra.charZero_of_charZero ℚ_[p] (C.atPrime p).V.Y
  have dig := ((C.atPrime p).at_maximal (root_conditions C h r)).2.1
  have hi := (C.atPrime p).V.injective
  have e := H.presentation.integral (Fact.out : p.Prime) hi (parameter C h) dig
  let B := C.F.crystal p
  have hφ : B.φ (B.j (rep p (unity (chosen p)))) = B.j (rep p (unity (chosen p))) ^ p := by
    rw [B.frob,rep_frob,map_pow]
  obtain ⟨hm,he⟩ := e.common hi Fact.out dig (parameter C h) (divides_unity C h r)
    (t:=B.t.val) ht B.φ.toRingHom H.frobenius hφ
  refine ⟨he,?_,hf⟩
  intro g x
  let s := (B.σ g).toRingEquiv.toRingHom
  exact e.on_fraction_ring hi (B.φ.toRingHom.comp s) (s.comp B.φ.toRingHom)
    (fun z hz ↦ H.frobenius _ (H.stable g z hz)) (fun z hz ↦ H.stable g _ (H.frobenius z hz))
    (agreement B g) B.t hm H.invert x

structure Logarithms (C : Package.{u}) (h : integralAt C p) : Prop where
  t : satisfies (C.atPrime p).O.toSubring (β C h).val
    (mapInto C p (rep p (unity (chosen p)))) (C.atPrime p).τ
  x : expansion (C.atPrime p).O.toSubring (β C h).val (C.atPrime p).V.x

theorem expansions (A : Subring (C.F.crystal p).R)
    (H : Data C p A) (h : integralAt C p) (hlog : Logarithms C h) :
    Expansions C h := by
  refine ⟨hlog.t,hlog.x,?_⟩
  intro a
  obtain ⟨n,hn⟩ := H.invert a
  obtain ⟨f,hf,_⟩ := H.presentation.images _ hn
  refine ⟨0,n,?_⟩
  rw [pow_zero,one_mul]
  rw [map_mul,map_pow] at hf
  exact hf.divided

def AtAll (C : Package.{u}) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ h : integralAt C p,
    Division.FirstOrder C h ∧ Logarithms C h ∧ ∃ A, Data C p A

theorem AtAll.density {C : Package.{u}} (H : AtAll C) : Division.density C := by
  intro p hp
  obtain ⟨h,r,t,A,e⟩ := H p
  exact ⟨h,r,expansions C A e h t⟩

theorem AtAll.laws {C : Package.{u}} (H : AtAll C)
    (hf : ∀ (p : ℕ) [Fact p.Prime], fractions (C.F.crystal p)) :
    ∀ (p : ℕ) [Fact p.Prime], Laws (C.F.crystal p) := by
  intro p hp
  obtain ⟨h,r,t,A,e⟩ := H p
  exact everywhere C A e h (Division.reduction_laws r) t.t (hf p)

end Envelope
end Tilt
end Radicals
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.CuspidalFunctions W)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.theorems.fields Λ.flags W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : (Published.withFiniteData d.theorems.fields Λ.flags W).core.localAndDefinite)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromSamples (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.theorems.fields Λ.flags W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenFromSamples.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_integral_crystalline_series : Boston.Inertial.{u,u} :=
  torsion_from_global_trace_character d Λ W E₁ L T
    U iC m₁ B P hs hf hx.density ⟨hx.laws hΦ.1,hΦ.2⟩ hP hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_integral_crystalline_series : Boston.FiniteImage.{u,u} :=
  away_from_global_trace_character d Λ W E₁ L T
    U iC m₁ B P hs hf hx.density ⟨hx.laws hΦ.1,hΦ.2⟩ hP hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_integral_crystalline_series : Boston.FullResults.{u} :=
  statements_from_global_trace_character d Λ W E₁ L T
    U iC m₁ B P hs hf hx.density ⟨hx.laws hΦ.1,hΦ.2⟩ hP hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_integral_crystalline_series : Deformation.FullWittCorollary.{u} :=
  witt_from_global_trace_character d Λ W E₁ L T
    U iC m₁ B P hs hf hx.density ⟨hx.laws hΦ.1,hΦ.2⟩ hP hL hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end


-- AdelicOperators
section





/-! # The cyclic hypotheses on the same cuspidal modules -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus

open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module

open LocalType.Logarithm

open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors

open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {W : CuspidalData.{u}}

namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor

open Matrix IsDedekindDomain

attribute [local instance 4000] instDecidableEqIx

variable {L : Type u} [Field L] [NumberField L] {D E : Type u}
    {X : Space D K n} {Y : Space E L n}

open SinglePlace.Induction.IdeleOrder

/-- An intertwining operator on the space of global cusp functions,
tested only under the finite adelic action. -/
def Space.intertwinesTwist (X : Space D K n) (χ : ClassChar K) : Prop :=
  ∃ T : Module.End (ULift.{u} ℂ) X.functions, T ≠ 0 ∧
    ∀ (g : FiniteGL K n) x, X.action g (T x) =
      complexLift.{u} (χ.fin (GeneralLinearGroup.det g)).val • T (X.action g x)

theorem Space.intertwinesTwist.local_eq {v : Place K} {V : LocalSpace (panel v) (Ix.{u} n)}
    {χ : ClassChar K} (h : X.intertwinesTwist χ) (hV : V.simple)
    (e : Realizes (v:=v) X V) : smoothTwist (b:=v) χ.fin V V := by
  obtain ⟨T,hT,ht⟩ := h
  obtain ⟨F⟩ := e
  let c (g : LocalGL n v) := Units.map complexLift.{u}.toMonoidHom
    (χ.fin (slot v (GeneralLinearGroup.det g)))
  refine F.compare F (isSimple hV) (isSimple hV) id Function.surjective_id
    (fun g ↦ (c g).val) (fun g ↦ (c g).ne_zero) T hT ?_
  intro g x
  have h := ht (onePlace v n g) x
  rw [determinant] at h
  exact h

theorem euler_of_operator {A : SingleCopies W.factors}
    (h : W.localAndDefinite) (g : Whittaker W.factors A.models)
    {π : (W.factors.all K n).Rep} {C : ClassChar K}
    (ht : (A.π π).intertwinesTwist C) :
    EulerFixed W.packets.spectrum π C := by
  have ho : Occurs W.factors := ⟨A.models,⟨fun x ↦ (g.fourier x).localize,g.dual,g.centre,
    g.twist,g.fields,g.line⟩⟩
  have hW := Occurs.equivariant (W:=W) ho h.1 h.2.1
  obtain ⟨b,hj,_⟩ := h.2.2
  have ht' : LocalTwist W.symbols.family.weilSystem (W.packets.spectrum.systems K n) π π C.fin := by
    intro v
    obtain ⟨O,hO⟩ := hj v
    let F := W.factors.all K n
    letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,F.positive π⟩⟩⟩
    have hw := onFin_whittaker W.correspondence (W.inductionFromParameters b)
      (F.parameter W.correspondence π v) (F.space π v) (F.simple π v)
      (F.parameter_label W.correspondence π v) (hW.generic n π v)
    obtain ⟨s,hn,hs,h⟩ := O.ordered.composition.generic
      (F.positive π) _ (W.semisimple_at π v) hw
    have eq := raw_code (v:=v) W π
    have hh := h.trans (congrArg (fun x : CodeAt v ↦ ({x} : FactorsAt v)) eq)
    change Twisted W.symbols.family.weilSystem
      (((W.packets.classes K n).finitePart π).localAt v)
      (((W.packets.classes K n).finitePart π).localAt v) C.fin
    apply twist_of_all_operators
    rw [eq]
    exact commonParabolic.identified W.correspondence (W.inductionFromParameters b)
      (degreeOneLaw.isomorphic hW.naturality) O.ordered O.layers (hO C)
      (F.space π v) (F.space π v) (F.simple π v) (F.simple π v) (ht.local_eq (F.simple π v) (A.models.tensor π v)) hn hs hh
  filter_upwards [good_units C.smooth] with v hu
  exact ht'.polynomial hu

structure Family (R : Realizations.{u}) where
  cusps : SingleCopies R
  laws : Whittaker R cusps.models

theorem Family.realizes {R : Realizations.{u}} (A : Family R) : CuspidalFunctions R :=
  ⟨A.cusps,A.laws⟩

def Family.centralUnit {R : Realizations.{u}} (A : Family R) (π : (R.all K n).Rep) : Prop :=
  ∃ χ : ClassChar K, IsUnitary χ ∧
    (∀ s w, twistAt χ s w = ∏ i, ((R.all K n).arch π s i).χ w) ∧
    (A.cusps.π π).central χ.fin

theorem Family.central_unit (A : Family W.factors) (π : (W.factors.all K n).Rep)
    (h : unitary W.packets.spectrum π) : A.centralUnit π := by
  obtain ⟨χ,he,hχ⟩ := A.laws.centre π
  obtain ⟨C,hC,hu⟩ := h
  have e : LocalDet (W.packets.spectrum.systems K n) π χ :=
    Infinity.LocalType.Logarithm.central (Z:=W.packets.classes K n) he
  exact ⟨χ,(central_iff (X:=(W.packets.spectrum.systems K n).classes) (π:=π) e.differential).mpr
    ((central_iff (X:=(W.packets.spectrum.systems K n).classes) (π:=π) hC.differential).mp hu),
    he,hχ⟩

open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

/-- Prime degree base change expressed on the very same cuspidal
spaces as those used for the twists. -/
def BaseChangeAt (W : CuspidalData.{u}) (A : Family W.factors) : Prop :=
  ∀ {N K : Type u} [Field N] [NumberField N] [Field K] [NumberField K] [Algebra N K]
    [IsGalois N K] [IsCyclic (K ≃ₐ[N] K)] {n : ℕ}
    (π : (W.packets.classes N n).Rep), A.centralUnit π → (finrank N K).Prime →
    ∀ C : ClassChar N, (∀ a, C.full a = 1 ↔ Infinity.Global.PrincipalNorm K a) →
    ¬ (A.cusps.π π).intertwinesTwist C →
      ∃ σ : (W.packets.classes K n).Rep, (∀ᶠ v in cofinite,
        ((((W.packets.classes N n).finitePart π).raw (Reduction.below N v)).val ^
          residuePower N v).charpoly = (((W.packets.classes K n).finitePart σ).raw v).val.charpoly) ∧
      ∀ s : Emb K, ∀ w,
        total ((W.packets.classes N n).arch π (s.comp (IsScalarTower.toAlgHom ℚ N K))) w =
          total ((W.packets.classes K n).arch σ s) w

theorem BaseChangeAt.polynomials {A : Family W.factors}
    (h : BaseChangeAt W A) (l : W.localAndDefinite) :
    PrimeCyclicPolynomials W.packets := by
  intro N K _ _ _ _ _ _ _ n π hu hp C hc _ _ hn
  exact h (K:=K) (n:=n) π (Family.central_unit (W:=W) A π hu) hp C hc
    (fun ht ↦ hn (euler_of_operator (A:=A.cusps) l A.laws ht))

def Space.fixedBy (X : Space D K n) (s : K ≃ₐ[ℚ] K) : Prop :=
  letI := s.symm.toRingEquiv.toRingHom.toAlgebra
  ∃ T : Module.End (ULift.{u} ℂ) X.functions, T ≠ 0 ∧
    ∀ g x, T (X.action g x) = X.action (moveGroup s.symm (fun _ ↦ rfl) n g) (T x)

theorem Family.byField {R : Realizations.{u}} {A : Family R}
    (π : (R.all K n).Rep) (s : K ≃ₐ[ℚ] K) (h : (A.cusps.π π).fixedBy s) :
    (R.all K n).viaAutomorphism s π π := by
  letI := s.symm.toRingEquiv.toRingHom.toAlgebra
  let hf : ∀ x, s.symm x = algebraMap K K x := fun _ ↦ rfl
  obtain ⟨T,hT,e⟩ := h
  intro w
  let v := Conjugation.moved s.toRingEquiv w
  have he : Reduction.below K w = v := (Polar.place_of_inverse s w).1
  have ew := (placeMap_spec s.symm hf).mpr he
  let f := components s.symm hf v w ew
  have er : (over_moved s w).ring = f :=
    complete_unique (relabel_integers s w) (completion_over_iso s.symm hf he).choose_spec
  rw [er]
  let t := matrixIso (fractions (v:=v) (w:=w) f) (Ix.{u} n)
  obtain ⟨F⟩ := A.cusps.models.tensor π w
  obtain ⟨M⟩ := A.cusps.models.tensor π v
  refine F.link M (isSimple ((R.all K n).simple π w)) (isSimple ((R.all K n).simple π v))
    t t.surjective T hT ?_
  intro g x
  have eq := e (onePlace w n g) x
  have ee : moveGroup s.symm hf n (onePlace w n g) = onePlace v n (t g) :=
    change_slot (components s.symm hf) ew g
  rw [ee] at eq
  exact eq

theorem Family.moved_eq (A : Family W.factors) (hd : W.localAndDefinite)
    (m : SatakeChoice.Independence W.system) (π : (W.factors.all K n).Rep)
    (s : K ≃ₐ[ℚ] K) (h : (A.cusps.π π).fixedBy s) :
    (W.packets.spectrum.catalogue.cusps K n).move s π = π := by
  have ha := Family.byField (A:=A) π s h
  have ht := LocalFactorsOfCusps.viaAutomorphism.good (W.factors.all K n) hd.1 ha
  exact Independence.recover m π ht.fits

/-- No finite adelic intertwiner with a nontrivial conjugate. -/
def freeOrbit {R : Realizations.{u}} (A : Family R)
    (F : Type u) [Field F] [NumberField F] [Algebra F K] (π : (R.all K n).Rep) :=
  ∀ a : K ≃ₐ[F] K, (A.cusps.π π).fixedBy (a.restrictScalars ℚ) → a = 1

def InduceAt (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  let W := Y.packets
  ∀ {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D]
    [Algebra F D] [IsGalois F D] [IsCyclic (D ≃ₐ[F] D)]
    (J : FieldView F D) {n : ℕ} (π : (W.spectrum.catalogue.cusps D n).Rep), (finrank F D).Prime →
    A.centralUnit π → freeOrbit A F π →
    ∃ (σ : (W.spectrum.catalogue.cusps F (finrank F D * n)).Rep),
      CuspOrbit.archSum (F:=F) (D:=D) (n:=n) (m:=finrank F D * n) W π σ ∧
      CuspOrbit.awayPolynomials (n:=n) (m:=finrank F D * n) W J π σ ∧
      CuspOrbit.oneProduct (n:=n) (m:=finrank F D * n) Y J π σ

theorem InduceAt.orbit {A : Family W.factors}
    (h : InduceAt W A) (l : W.localAndDefinite)
    (m : SatakeChoice.Independence W.system) : OrbitByPlaces W := by
  intro F D _ _ _ _ _ _ _ J n π hp hu hi
  exact h J (n:=n) π hp (Family.central_unit (W:=W) A π hu)
    (fun a ha ↦ hi a (Family.moved_eq (W:=W) A l m π _ ha))

end CuspidalModel
end Published
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Family W)
    (iC : Published.CuspidalModel.BaseChangeAt (Published.withFiniteData d.theorems.fields Λ.flags W).core U) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.theorems.fields Λ.flags W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : (Published.withFiniteData d.theorems.fields Λ.flags W).core.localAndDefinite)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromSamples (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InduceAt (Published.withFiniteData d.theorems.fields Λ.flags W).core U)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenFromSamples.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_adelic_operators : Boston.Inertial.{u,u} :=
  torsion_from_integral_crystalline_series d Λ W E₁ L T
    U.realizes (iC.polynomials hL) m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g (c'.orbit hL m₁) a₀ r e M

theorem away_from_adelic_operators : Boston.FiniteImage.{u,u} :=
  away_from_integral_crystalline_series d Λ W E₁ L T
    U.realizes (iC.polynomials hL) m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g (c'.orbit hL m₁) a₀ r e M

theorem statements_from_adelic_operators : Boston.FullResults.{u} :=
  statements_from_integral_crystalline_series d Λ W E₁ L T
    U.realizes (iC.polynomials hL) m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g (c'.orbit hL m₁) a₀ r e M

theorem witt_from_adelic_operators : Deformation.FullWittCorollary.{u} :=
  witt_from_integral_crystalline_series d Λ W E₁ L T
    U.realizes (iC.polynomials hL) m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g (c'.orbit hL m₁) a₀ r e M

end BUFM.PositiveBG

end


end


-- FunctionalAttachment
section





/-! # Galois attachment, potential automorphy and lifting for one family of cusps -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus

open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module

open LocalType.Logarithm

open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors

open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {W : CuspidalData.{u}}

namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor

open Matrix IsDedekindDomain

attribute [local instance 4000] instDecidableEqIx

variable {L : Type u} [Field L] [NumberField L] {D E : Type u}
    {X : Space D K n} {Y : Space E L n}

open SinglePlace.Induction.IdeleOrder
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses

open SatakeChoice

open SinglePlace.Induction.CMNorm

def Space.byDual (X Y : Space D K n) : Prop :=
  ∃ σ : D ≃ D, X.contains Y σ Hermitian.dual (fun _ _ ↦ 1)

def Space.byMove (X Y : Space D K n) (s : K ≃ₐ[ℚ] K) : Prop :=
  letI := s.symm.toRingEquiv.toRingHom.toAlgebra
  ∃ σ : D ≃ D, X.contains Y σ (moveGroup s.symm (fun _ ↦ rfl) n) (fun _ _ ↦ 1)

theorem Family.identify_dual (A : Family W.factors) (hd : W.localAndDefinite)
    (hm : SatakeChoice.Independence W.system) {π τ : (W.factors.all K n).Rep}
    (h : (A.cusps.π π).byDual (A.cusps.π τ)) :
    (W.packets.spectrum.systems K n).dual π = τ := by
  obtain ⟨σ,h⟩ := h
  let F := W.factors.all K n
  have hp : LocalFactorsOfCusps.paired (F:=F) π τ :=
    fun v ↦ dual_local (F.simple π v) (F.simple τ v)
      (A.cusps.models.tensor π v) (A.cusps.models.tensor τ v) σ.surjective h
  have hw := (A.laws.fourier π).localize
  have ht := dual_unramified_class (W.system.data K n)
    (π:=π) (τ:=τ) (fun v ↦ (LocalFactorsOfCusps.paired.gives (F:=F) hp
      (degreeOneLaw.isomorphic hd.1) (hw.generic (A.cusps.models.tensor π v))).identify hd.2.1)
  exact Independence.recover hm π ht.fits

theorem Family.identify_move (A : Family W.factors) (hd : W.localAndDefinite)
    (hm : SatakeChoice.Independence W.system) {π τ : (W.factors.all K n).Rep}
    {s : K ≃ₐ[ℚ] K} (h : (A.cusps.π π).byMove (A.cusps.π τ) s) :
    (W.packets.spectrum.systems K n).move s π = τ := by
  letI := s.symm.toRingEquiv.toRingHom.toAlgebra
  let hf : ∀ x, s.symm x = algebraMap K K x := fun _ ↦ rfl
  obtain ⟨σ,h⟩ := h
  let F := W.factors.all K n
  have hp : F.viaAutomorphism s π τ := by
    intro w
    exact change_local s.symm hf (Polar.place_of_inverse s w).1 _ (relabel_integers s w)
      (F.simple π _) (F.simple τ w) (A.cusps.models.tensor π _) (A.cusps.models.tensor τ w)
      σ.surjective h
  have ht := LocalFactorsOfCusps.viaAutomorphism.good F hd.1 hp
  exact Independence.recover hm π ht.fits

theorem Family.paired (A : Family W.factors) (hd : W.localAndDefinite)
    (hm : SatakeChoice.Independence W.system) (π : (W.factors.all K n).Rep) :
    (A.cusps.π π).byDual (A.cusps.π ((W.packets.spectrum.systems K n).dual π)) := by
  obtain ⟨τ,σ,h⟩ := A.laws.dual π
  rw [A.identify_dual hd hm (π:=π) (τ:=τ) ⟨σ,h⟩]
  exact ⟨σ,h⟩

theorem Family.transported (A : Family W.factors) (hd : W.localAndDefinite)
    (hm : SatakeChoice.Independence W.system) (π : (W.factors.all K n).Rep)
    (s : K ≃ₐ[ℚ] K) :
    (A.cusps.π π).byMove (A.cusps.π ((W.packets.spectrum.systems K n).move s π)) s := by
  letI := s.symm.toRingEquiv.toRingHom.toAlgebra
  let hf : ∀ x, s.symm x = algebraMap K K x := fun _ ↦ rfl
  obtain ⟨τ,σ,_,h⟩ := A.laws.fields π s.symm hf
  rw [A.identify_move hd hm (π:=π) (τ:=τ) (s:=s) ⟨σ,h⟩]
  exact ⟨σ,h⟩

def Space.byTwist (X Y : Space D K n) (χ : Ideles K →* ℂˣ) : Prop :=
  ∃ a : D → (ULift.{u} ℂ)ˣ, X.contains Y id (MulEquiv.refl _) (weight a χ)

theorem Family.actual_twist (A : Family W.factors) (l : W.localAndDefinite)
    {π τ : (W.factors.all K n).Rep} {C : ClassChar K}
    (ht : (A.cusps.π π).byTwist (A.cusps.π τ) C.fin) :
    LocalTwist W.symbols.family.weilSystem (W.packets.spectrum.systems K n) π τ C.fin := by
  obtain ⟨a,ha⟩ := ht
  have ho := A.realizes.irreducible.occurs
  have hW := Occurs.equivariant (W:=W) ho l.1 l.2.1
  obtain ⟨b,hj,_⟩ := l.2.2
  intro v
  obtain ⟨O,hO⟩ := hj v
  let F := W.factors.all K n
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,F.positive π⟩⟩⟩
  have hw := onFin_whittaker W.correspondence (W.inductionFromParameters b)
    (F.parameter W.correspondence π v) (F.space π v) (F.simple π v)
    (F.parameter_label W.correspondence π v) (hW.generic n π v)
  obtain ⟨s,hn,hs,h⟩ := O.ordered.composition.generic
    (F.positive π) _ (W.semisimple_at π v) hw
  have eq := raw_code (v:=v) W π
  have hh := h.trans (congrArg (fun x : CodeAt v ↦ ({x} : FactorsAt v)) eq)
  change Twisted W.symbols.family.weilSystem
    (((W.packets.classes K n).finitePart π).localAt v)
    (((W.packets.classes K n).finitePart τ).localAt v) C.fin
  apply twist_of_all_operators
  rw [eq,raw_code W τ]
  exact commonParabolic.identified W.correspondence (W.inductionFromParameters b)
    (degreeOneLaw.isomorphic hW.naturality) O.ordered O.layers (hO C)
    (F.space π v) (F.space τ v) (F.simple π v) (F.simple τ v)
    (local_twist (F.simple π v) (F.simple τ v)
      (A.cusps.models.tensor π v) (A.cusps.models.tensor τ v) ha) hn hs hh

theorem Family.matches_twist (A : Family W.factors) (l : W.localAndDefinite)
    (hm : SatakeChoice.Independence W.system)
    {P : PlaceRing.ReciprocitySystem.{u}} {R : PlaceRing.LocalWeil.Reciprocity P}
    {π τ : (W.factors.all K n).Rep} {C : ClassChar K}
    (ht : LocalTwist R (W.packets.spectrum.systems K n) π τ C.fin) :
    (A.cusps.π π).byTwist (A.cusps.π τ) C.fin := by
  obtain ⟨ρ,a,_,ha⟩ := A.laws.twist π C
  have hρ := A.actual_twist l (π:=π) (τ:=ρ) (C:=C) ⟨a,ha⟩
  have e : τ = ρ := by
    apply Catalogue.IndependentTraces.single (X:=W.packets.spectrum.catalogue)
      (K:=K) (n:=n) hm.traces
    filter_upwards [good_units C.smooth] with v hu
    exact (ht.polynomial hu).trans (hρ.polynomial hu).symm
  rw [e]
  exact ⟨a,ha⟩

def CMFunctions {R : Realizations.{u}} (A : Family R) (π : (R.all K n).Rep) : Prop :=
  ∃ (F : Type u) (_ : Field F) (_ : NumberField F) (_ : Algebra F K)
    (j : K ≃ₐ[ℚ] K) (h : RealPart F j) (C : ClassChar F), AlgebraicSigns n C ∧
    ∃ ρ τ : (R.all K n).Rep,
      (A.cusps.π π).byDual (A.cusps.π ρ) ∧
      (A.cusps.π π).byMove (A.cusps.π τ) j ∧
      (A.cusps.π ρ).byTwist (A.cusps.π τ) (C.fin.comp (relNorm h))

theorem Family.algebraicPair (A : Family W.factors) (l : W.localAndDefinite)
    (hm : SatakeChoice.Independence W.system)
    {P : PlaceRing.ReciprocitySystem.{u}} {R : PlaceRing.LocalWeil.Reciprocity P}
    {π : (W.factors.all K n).Rep}
    (ht : Infinity.AlgebraicPair W.packets.spectrum R π) :
    CMFunctions A π := by
  obtain ⟨F,i,g,a,s,h,C,hC,ht⟩ := ht
  refine ⟨F,i,g,a,s,h,C,hC,_,_,A.paired l hm π,A.transported l hm π s,?_⟩
  have hm' := (polar_iff (χ:=C.fin)).mpr ⟨C,rfl,hC.parallel h.real⟩
  obtain ⟨d,hd⟩ := hm'.algebraic h
  obtain ⟨χ,hfin,_⟩ := Infinity.algebraic_global hd
  rw [← hfin] at ht ⊢
  exact A.matches_twist l hm (C:=χ) ht

def ConjugateDual {R : Realizations.{u}} (A : Family R) (π : (R.all K n).Rep)
    (s : K ≃ₐ[ℚ] K) : Prop :=
  ∃ τ : (R.all K n).Rep, (A.cusps.π π).byMove (A.cusps.π τ) s ∧
    (A.cusps.π π).byDual (A.cusps.π τ)

theorem Family.conjugateDual (A : Family W.factors) (l : W.localAndDefinite)
    (hm : SatakeChoice.Independence W.system)
    {π : (W.factors.all K n).Rep} {s : K ≃ₐ[ℚ] K}
    (he : (W.packets.spectrum.systems K n).move s π =
      (W.packets.spectrum.systems K n).dual π) : ConjugateDual A π s := by
  have ht := A.transported l hm π s
  rw [he] at ht
  exact ⟨_,ht,A.paired l hm π⟩

theorem Family.selfDual (A : Family W.factors) (l : W.localAndDefinite)
    (hm : SatakeChoice.Independence W.system)
    {π : (W.factors.all K n).Rep}
    (he : π = (W.packets.spectrum.systems K n).dual π) :
    (A.cusps.π π).byDual (A.cusps.π π) := by
  have ht := A.paired l hm π
  rw [← he] at ht
  exact ht

theorem Family.of_functions (A : Family W.factors) (l : W.localAndDefinite)
    (hm : SatakeChoice.Independence W.system)
    {π : (W.factors.all K n).Rep} (ht : CMFunctions A π) :
    Infinity.AlgebraicPair W.packets.spectrum W.symbols.family.weilSystem π := by
  obtain ⟨F,i,g,a,s,h,C,hC,ρ,τ,hρ,hτ,ht⟩ := ht
  refine ⟨F,i,g,a,s,h,C,hC,?_⟩
  obtain ⟨d,hd⟩ :=
    ((polar_iff (χ:=C.fin)).mpr ⟨C,rfl,hC.parallel h.real⟩).algebraic h
  obtain ⟨χ,hfin,_⟩ := Infinity.algebraic_global hd
  rw [A.identify_dual l hm hρ,A.identify_move l hm hτ,← hfin]
  rw [← hfin] at ht
  exact A.actual_twist l (C:=χ) ht

theorem Family.euler (A : Family W.factors) (l : W.localAndDefinite)
    (hm : SatakeChoice.Independence W.system)
    {π : (W.factors.all K n).Rep} (ht : CMFunctions A π) :
    Infinity.AlgebraicEulerPair W.packets.spectrum π := by
  obtain ⟨F,i,g,a,s,h,C,hC,ht⟩ := A.of_functions l hm ht
  refine ⟨F,i,g,a,s,h,C,hC,?_⟩
  obtain ⟨d,hd⟩ :=
    ((polar_iff (χ:=C.fin)).mpr ⟨C,rfl,hC.parallel h.real⟩).algebraic h
  filter_upwards [good_units hd.1] with v hu
  exact ht.polynomial hu

theorem Family.of_euler (A : Family W.factors) (l : W.localAndDefinite)
    (hm : SatakeChoice.Independence W.system)
    {π : (W.factors.all K n).Rep} (ht : Infinity.AlgebraicEulerPair W.packets.spectrum π) :
    CMFunctions A π := by
  obtain ⟨F,i,g,a,s,h,C,hC,ht⟩ := ht
  let S := W.packets.spectrum.systems K n
  refine ⟨F,i,g,a,s,h,C,hC,_,_,A.paired l hm π,A.transported l hm π s,?_⟩
  obtain ⟨d,hd⟩ :=
    ((polar_iff (χ:=C.fin)).mpr ⟨C,rfl,hC.parallel h.real⟩).algebraic h
  obtain ⟨χ,hfin,_⟩ := Infinity.algebraic_global hd
  rw [← hfin] at ht ⊢
  obtain ⟨ρ,b,_,hb⟩ := A.laws.twist (S.dual π) χ
  have hρ := A.actual_twist l (π:=S.dual π) (τ:=ρ) (C:=χ) ⟨b,hb⟩
  have e : (W.packets.spectrum.systems K n).move s π = ρ := by
    apply Catalogue.IndependentTraces.single (X:=W.packets.spectrum.catalogue)
      (K:=K) (n:=n) hm.traces
    filter_upwards [good_units χ.smooth,ht] with v hu hv
    exact hv.trans (hρ.polynomial hu).symm
  rw [e]
  exact ⟨b,hb⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}

open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil

open Rational.Logarithm.Change.AttachedParameter
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000

open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule
open PlaceRing.DirectArtin

open Induction
namespace FinitePairs
variable {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
  [Algebra L N] {Q : FieldView L N} {n : ℕ}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

/-- Each eligible multiplier acts on the same representation. Neither a
common real lift nor simultaneous choices of forms are postulated. -/
def HasFunctionalPolarizations (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors) (Q : FieldView L N)
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (c : Coefficient.Comparison V.D)
    (t : GK N →* GL ι (Closure V.D)) : Prop :=
    1 < Fintype.card ι →
    ∀ (s : N ≃ₐ[ℚ] N) (h : RealPart L s),
    ConjugateDual A π s →
    ∀ (C : Infinity.ClassChar L) (ψ : GK L →* ℂˣ),
      (WithSeparateMaps fun Q' ↦
        Infinity.FinitePolarization Q'.family.weilSystem h (Fintype.card ι) C ψ) →
      let κ := (Coefficient.canonical p V.D).exists.choose
        ∃ (τ : L →+* ℂ) (g : GK L), RealLift τ g ∧
          Nonempty (CMSign.Pairing Q g (multiplier c.j.toRingHom ψ
            (AtCoefficient.Tate.pass (Closure V.D) (AtCoefficient.Tate.cyc L κ)) (Fintype.card ι)) (indexed t))

/-- One semisimple representation realizes the local comparisons,
the labelled dimensions, the period test and the polarizations. -/
structure FunctionalAttachment (Φ : Rational.PeriodRings) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors)
    : Prop where
  real : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep),
    RealBase N → (A.cusps.π π).byDual (A.cusps.π π) →
    ∀ a : Highest.Weight N (Fintype.card ι), Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      ∃ t : GK N →* GL ι (Closure V.D),
        (WithSeparateMaps fun Q' ↦ AtReference Q'.family.weilSystem Y.packets.spectrum π c t) ∧
        Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t
          (Highest.numbers a) ∧
        (a = 0 → WithSeparateMaps fun Q' ↦ OrdinaryComparison Y.packets.spectrum Q'.family π c t)
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι)),
    ∀ _ : CM Q, CMFunctions A π →
       Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      ∃ t : GK N →* GL ι (Closure V.D),
        (WithSeparateMaps fun Q' ↦ AtReference Q'.family.weilSystem Y.packets.spectrum π c t) ∧
        Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t (Highest.numbers a) ∧
        (WithSeparateMaps fun Q' ↦ ReferencePeriods Φ Q'.family.weilSystem Y.packets.spectrum π c t) ∧
        HasFunctionalPolarizations Y A Q π c t

theorem FunctionalAttachment.common (D : FunctionalAttachment Φ Y A)
    (l : Y.localAndDefinite) (m : SatakeChoice.Independence Y.system) :
    CommonAttachment Φ Y.packets.spectrum where
  real := by
    intro N i _ _ _ _ π hN he a ha p _ V _ c
    exact D.real (ι:=i) π hN (A.selfDual l m he) a ha V c
  cm := by
    intro L N i _ _ _ _ _ _ _ Q π a hN hπ ha p _ V _ c
    obtain ⟨E,_,h⟩ := hπ
    obtain ⟨t,ht,hg,hp,hq⟩ :=
      D.cm (ι:=i) Q π a hN (A.algebraicPair l m h) ha V c
    refine ⟨t,ht,hg,hp,?_⟩
    intro hi s hs he C ψ hc
    exact hq hi s hs (A.conjugateDual l m he) C ψ hc

namespace FunctionalAttachment
variable (D : FunctionalAttachment Φ Y A) (c : Coefficient.Comparison V.D)
    {x : (Y.packets.spectrum.systems K (Fintype.card ι)).Rep}
    {a : Highest.Weight K (Fintype.card ι)}

include D in
theorem chooseCM (hp : CMFunctions A x)
    (hw : Highest.OfWeight (Y.packets.spectrum.systems K _).classes x a) :
    ∃ t : GK K →* GL ι (Closure V.D),
      WithSeparateMaps fun Q' ↦ AtReference Q'.family.weilSystem Y.packets.spectrum x c t := by
  have hp' := hp
  obtain ⟨F,i,g,m,s,h,_⟩ := hp'
  obtain ⟨t,ht,_⟩ := D.cm (ι:=ι) (FieldView.choose F K) x a
    ⟨h.real,h.imaginary,h.degree⟩ hp hw V c
  exact ⟨t,ht⟩

def atCM (hp : CMFunctions A x)
    (hw : Highest.OfWeight (Y.packets.spectrum.systems K _).classes x a) :
    GK K →* GL ι (Closure V.D) :=
  (D.chooseCM c hp hw).choose

theorem atCM_attached (A₀ : ArtinInputs.{u}) (hp : CMFunctions A x)
    (hw : Highest.OfWeight (Y.packets.spectrum.systems K _).classes x a) :
    AttachedAt Y.packets.spectrum c x (D.atCM c hp hw) :=
  reference_attached A₀ (D.chooseCM c hp hw).choose_spec

def atReal (h : RealBase K) (hp : (A.cusps.π x).byDual (A.cusps.π x))
    (hw : Highest.OfWeight (Y.packets.spectrum.systems K _).classes x 0) :
    GK K →* GL ι (Closure V.D) :=
  (D.real (ι:=ι) x h hp 0 hw V c).choose

theorem atReal_attached (A₀ : ArtinInputs.{u}) (h : RealBase K)
    (hp : (A.cusps.π x).byDual (A.cusps.π x))
    (hw : Highest.OfWeight (Y.packets.spectrum.systems K _).classes x 0) :
    AttachedAt Y.packets.spectrum c x (D.atReal c h hp hw) :=
  reference_attached A₀ (D.real (ι:=ι) x h hp 0 hw V c).choose_spec.1

end FunctionalAttachment

end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace
open Matrix Module IsLocalRing Reduction Primes Completions
open Specialization AuxiliaryPrime Coefficient CyclicTower OrderedFlag Dwork.Hecke
open Induction SingleBlock Reduction.Avoidance Dwork.Binary
open AtCoefficient CutAt Crystalline
namespace Potential
open BaseChange BaseChange.Satake.Cuspidal BaseChange.Satake.Cuspidal.LocalWD
open BaseChange.OrdinaryDual BaseChange.OrdinaryDual.OrdinaryPair PlaceRing
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 465000
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {E₀ : ArtinInputs.{u}} {W : LocalWD.Polar.Spectra.{u}}
    {Z : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity Z}
    {Φ : RationalTheory.{u}}
    {r : GK K →* GL ι V.D} {C : AlgebraicField K}
    {c : Closure V.D ≃+* Cplx.{u}} {π : (W.systems K (Fintype.card ι)).Rep}
    {a : Highest.Weight K (Fintype.card ι)}
    {t : GK K →* GL ι (Closure V.D)}
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {P₁ : DirectArtin.Family.{u}} {U : LocalWD.Polar.Operations W P₁.weilSystem}
    {D₀ : RawSystems P₁}

variable {E L : Type u} [Field E] [Field L] [CharZero E] [IsAlgClosed E]
    {κ : ℤ_[p] →+* V.D} {j : FractionRing V.D →+* E}
open BUFM.Periods.Weil.Splitting
variable {G : Type u} [Group G]

open LargeResidual LargeResidual.CompactSylow

open Hodge.TensorLabel.Weights
open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData

open LocalWD.Polar Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {Φ₀ : Rational.PeriodRings} {J : FinitePairs.FunctionalAttachment Φ₀ Y A}

/-- The isomorphism in potential automorphy uses the representation
chosen from the common attachment. -/
inductive FromCMForms (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {Φ : Rational.PeriodRings} (J : FinitePairs.FunctionalAttachment Φ Y A)
    (r : GK K →* GL ι V.D) (D : Coefficient.Comparison V.D) (C : AlgebraicField K) : Prop
  | over (N : AlgebraicField K) [NumberField N] [IsGalois K N] (hz : N.LinearDisjoint C)
      (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι))
      (hp : CMFunctions A π)
      (hw : Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a)
      (X : GL ι (Closure V.D))
      (hx : ∀ g : GK N, X * J.atCM (ι:=ι) D hp hw g * X⁻¹ =
        scalarExtension (base V) (r.comp (FieldView.fromSubfield N).emb) g)

omit [NumberField K] in
theorem FromCMForms.read {D : Coefficient.Comparison V.D}
    (E : ArtinInputs.{u}) (l : Y.localAndDefinite) (m : SatakeChoice.Independence Y.system)
    (h : FromCMForms Y A J r D C) :
    PolarizedOver Y.packets.spectrum r D C := by
  cases h with
  | over N hz π a hp hw X hx =>
    exact .over N hz π a (A.euler l m hp) hw _ (J.atCM_attached D E hp hw) X hx

def CMOnForms (M : Rational.Models) (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {Φ : Rational.PeriodRings} (J : FinitePairs.FunctionalAttachment Φ Y A) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K H : Type u} [Field K] [NumberField K]
    [Field H] [NumberField H] [Algebra H K]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {Q : FieldView H K}
    {r : GK K →* GL ι V.D},
    let κ := (Coefficient.canonical p V.D).exists.choose
    RealBase H → Nonreal K → finrank H K = 2 →
    0 < Fintype.card ι → 2 < p →
    ∀ m : ℕ, 0 < m → IsGreatest (sectionSizes
      ((sylowPart (GK K) p).map (geometric (LargeResidual.reduction r)))) m → 2*(m+1) ≤ p →
    FiniteRamification r →
    LocalCoefficients κ (base V) →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ p) →
    (∀ F : FieldView K (cyclotomicField K p),
      let H' := ((geometric (LargeResidual.reduction r)).comp F.emb).range
      Finite H' ∧ Simple H' ∧ Simple ((scalarExtension (base V) r).comp F.emb).range) →
    Simple (scalarExtension (base V) r).range →
    Rational.Completion.isCrystalline M κ r →
    Hodge.TensorLabel.LocalGround.regular ((base V).comp ((inc V).comp κ)) (scalarExtension (base V) r) → Rational.Completion.hasLines (base V) r →
    ∀ C : AlgebraicField K, FiniteDimensional K C → IsGalois K C →
    ∀ D : Coefficient.Comparison V.D, Crystalline.AtComparison κ D →
    (∃ (d : ℤ) (χ : GK H →* V.Dˣ),
      (∀ g, χ g = (Units.map κ.toMonoidHom (epsilon H p g)) ^ (-d)) ∧
      Polarization.TotallyOdd D Q.emb (scalarExtension (base V) r) (Polarization.extended χ)) →
      FromCMForms Y A J r D C

theorem CMOnForms.read {M : Rational.Models} (H : CMOnForms M Y A J)
    (E : ArtinInputs.{u}) (l : Y.localAndDefinite) (m : SatakeChoice.Independence Y.system) :
    OverCompletions M Y.packets.spectrum := by
  intro p hp K H₀ _ _ _ _ _ V _ ι _ _ Q r κ hK hi hd hn hp' t hm hm' hb
    hr hκ ho hres hsimple hx hR ht C he hg D hc hD
  exact (H (Q:=Q) (r:=r) hK hi hd hn hp' t hm hm' hb hr hκ ho hres hsimple
    hx hR ht C he hg D hc hD).read E l m

end Potential
end BUFM.PositiveBG.SinglePlace
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange
open Matrix Module Primes Reduction Dwork.Correction AtCoefficient
open Coefficient OrderedFlag
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
namespace OrdinaryDual
open Satake.Cuspidal Satake.Cuspidal.LocalWD
open Seed Specialization AuxiliaryPrime Avoidance LargeResidual
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {κ : ℤ_[ℓ] →+* V.D} {r : GK K →* GL ι V.D} {J : GL ι V.D}
    {W : LocalWD.Polar.Spectra.{u}} {c : Closure V.D ≃+* Cplx.{u}}
    {π : (W.systems K (Fintype.card ι)).Rep} {z : Frobenius K}

open PlaceRing OrdinaryGrading
variable {Z : ReciprocitySystem.{u}} {b : Fin (Fintype.card ι) → ℤ}

open Matrix Module IsLocalRing Completions CyclicTower
open Dwork.Hecke SingleBlock Avoidance CutAt
variable {A₀ : ArtinInputs.{u}} {O : (W.catalogue.intrinsic A₀).OrdinaryClasses}
open LocalComparison.Common
namespace OrdinaryPair

open IntegralModels Dwork.Binary PadicInt
variable {μ : GK K →* V.Dˣ} {P₁ : PlaceRing.DirectArtin.Family.{u}}

open IsLocalRing Potential.Polarization
variable {t : GK K →* GL ι (Closure V.D)} {D : Coefficient.Comparison V.D}
    {w : GK K →* GL ι (Integers V.D (Closure V.D))}
    {f : Integers V.D (Closure V.D) →+* AlgebraicClosure (ResidueField V.D)}

open PlaceRing.DirectArtin

open LocalWD.Polar Published Published.CuspidalModel Crystalline
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {Φ₀ : Rational.PeriodRings} {J : FinitePairs.FunctionalAttachment Φ₀ Y A}

/-- A single integral comparison for the chosen self-dual cusp. -/
def ModOnForms (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {Φ : Rational.PeriodRings} (J : FinitePairs.FunctionalAttachment Φ Y A)
    (hK : RealBase K) (D : Coefficient.Comparison V.D)
    (s : GK K →* GL ι (AlgebraicClosure (ResidueField V.D)))
    (η : GK K →* (AlgebraicClosure (ResidueField V.D))ˣ) : Prop :=
  ResiduallyOdd s η ∧
  ∃ (π : (Y.packets.spectrum.systems K (Fintype.card ι)).Rep)
    (he : (A.cusps.π π).byDual (A.cusps.π π))
    (hw : Highest.OfWeight (Y.packets.spectrum.systems K _).classes π 0),
    (Y.packets.spectrum.systems K _).classes.level ℓ π ∧
    (∀ v : Place K, (ℓ : OK K) ∈ v.val → OrdinaryOperators.UniformMaximal V
      D.j v (((Y.packets.spectrum.systems K _).finitePart π).raw v)) ∧
    MatchesAt D s η (J.atReal (ι:=ι) D hK he hw)

theorem OrdinaryMod.single (E : ArtinInputs.{u}) (l : Y.localAndDefinite)
    (m : SatakeChoice.Independence Y.system) {D : Coefficient.Comparison V.D}
    {s : GK K →* GL ι (AlgebraicClosure (ResidueField V.D))}
    {η : GK K →* (AlgebraicClosure (ResidueField V.D))ˣ}
    (hK : RealBase K) (h : OrdinaryMod Y.packets.spectrum D s η) :
    ModOnForms Y A J hK D s η := by
  obtain ⟨ho,π,he,hw,hl,hu,_,ht⟩ := h
  have hπ := A.selfDual l m he
  exact ⟨ho,π,hπ,hw,hl,hu,ht _ (J.atReal_attached D E hK hπ hw)⟩

def OrdinaryOnForms (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {Φ : Rational.PeriodRings} (J : FinitePairs.FunctionalAttachment Φ Y A) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K ι : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {κ : ℤ_[ℓ] →+* V.D}
    {μ : GK K →* V.Dˣ},
    ∀ hK : RealBase K, 0 < Fintype.card ι → 2 < ℓ →
    (∀ g, μ g = (Units.map κ.toMonoidHom (epsilon K ℓ g)) ^ ((1:ℤ)-Fintype.card ι)) →
    FiniteRamification r →
    (WithSeparateMaps fun Q ↦ OnField Q.family (fieldInc κ) (scalarExtension (base V) r)) →
    Simple (geometric (LargeResidual.reduction r)).range →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) →
    (∀ F : FieldView K (cyclotomicField K ℓ),
      let H := ((geometric (LargeResidual.reduction r)).comp F.emb).range
      Finite H ∧ Adequate H ℓ) →
    Simple (scalarExtension (base V) r).range →
    ∀ D : Coefficient.Comparison V.D, Crystalline.AtComparison κ D →
    Potential.Polarization.TotallyOdd D (MonoidHom.id (GK K))
      (scalarExtension (base V) r) (Potential.Polarization.extended μ) →
    ModOnForms Y A J hK D (geometric (LargeResidual.reduction r)) (specialCharacter μ) →
      OrdinaryOutput Y.packets.spectrum D r

theorem OrdinaryOnForms.read (H : OrdinaryOnForms Y A J)
    (E : ArtinInputs.{u}) (l : Y.localAndDefinite) (m : SatakeChoice.Independence Y.system) :
    OrdinaryWithLocalWitness Y.packets.spectrum := by
  intro p hp K ι _ _ _ _ V _ r κ μ hK hn hp' hμ hr hO hs ho hz ht D hd hodd hres
  exact H (r:=r) (κ:=κ) (μ:=μ) hK hn hp' hμ hr hO hs ho hz ht D hd hodd
    (OrdinaryMod.single E l m hK hres)

end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Family W)
    (iC : Published.CuspidalModel.BaseChangeAt (Published.withFiniteData d.theorems.fields Λ.flags W).core U) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.theorems.fields Λ.flags W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : (Published.withFiniteData d.theorems.fields Λ.flags W).core.localAndDefinite)
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags W).core U)

variable (A : Potential.CMOnForms (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags W).core U hr)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromSamples (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InduceAt (Published.withFiniteData d.theorems.fields Λ.flags W).core U)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOnForms (Published.withFiniteData d.theorems.fields Λ.flags W).core U hr)
    (e : RealCohomology.IntegralPencil.EvenFromSamples.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_functional_attachment : Boston.Inertial.{u,u} :=
  let E := E₁.artinFromExtensions d.theorems
    (fun K _ _ ↦ (B K).normGroups d.theorems.fields.test)
  torsion_from_adelic_operators d Λ W E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL (hr.common hL m₁)
    (A.read E hL m₁) S T₀ g c' a₀ (r.read E hL m₁) e M

theorem away_from_functional_attachment : Boston.FiniteImage.{u,u} :=
  let E := E₁.artinFromExtensions d.theorems
    (fun K _ _ ↦ (B K).normGroups d.theorems.fields.test)
  away_from_adelic_operators d Λ W E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL (hr.common hL m₁)
    (A.read E hL m₁) S T₀ g c' a₀ (r.read E hL m₁) e M

theorem statements_from_functional_attachment : Boston.FullResults.{u} :=
  let E := E₁.artinFromExtensions d.theorems
    (fun K _ _ ↦ (B K).normGroups d.theorems.fields.test)
  statements_from_adelic_operators d Λ W E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL (hr.common hL m₁)
    (A.read E hL m₁) S T₀ g c' a₀ (r.read E hL m₁) e M

theorem witt_from_functional_attachment : Deformation.FullWittCorollary.{u} :=
  let E := E₁.artinFromExtensions d.theorems
    (fun K _ _ ↦ (B K).normGroups d.theorems.fields.test)
  witt_from_adelic_operators d Λ W E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL (hr.common hL m₁)
    (A.read E hL m₁) S T₀ g c' a₀ (r.read E hL m₁) e M

end BUFM.PositiveBG

end



end
