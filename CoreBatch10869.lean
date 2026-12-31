import Lean
import Verify


-- AnalyticLogarithm
section



/-!
# The logarithm and the crystalline ring

We use finite jets of the logarithm of 1 minus the parameter. The
exceptional denominator at p^(j+1) detects divisibility of every
possible multiplier. Closure in the parameter topology then permits
iteration without choosing a least nonintegral coefficient.
-/

noncomputable section
namespace BUFM.Periods.Translation
open Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 3400000
variable {E : Type u} [Field E] {k : Subfield E} {x : E}

/-- Translation adds the degree times the displacement to the coefficient
immediately below the leading coefficient of a monic polynomial. -/
theorem below_lead {P : E[X]} (hP : P.Monic) {n : ℕ} (hn : P.natDegree = n + 1)
    (a : E) : (taylor a P).coeff n = P.coeff n + ((n+1 : ℕ) : E) * a := by
  have hd : (hasseDeriv n P).natDegree < 2 :=
    (natDegree_hasseDeriv_le P n).trans_lt (by omega)
  have ht : P.coeff (n+1) = 1 := hn ▸ hP.coeff_natDegree
  rw [taylor_coeff,eval_eq_sum_range' hd]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hasseDeriv_coeff,
    Nat.zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,pow_one]
  rw [Nat.add_comm 1 n,Nat.choose_succ_self_right,ht,mul_one]

end BUFM.Periods.Translation

end


noncomputable section
namespace BUFM.Periods.Translation
open Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 3400000
variable {E : Type u} [Field E] {k : Subfield E} {x : E}

/-- The automorphism of the ambient field need only carry the coefficient
field into itself. The displacement lies in that same field. -/
theorem translated_minpoly (hx : IsIntegral k x) (g : E →+* E)
    (ρ : k →+* k) (hg : ∀ a : k, (ρ a : E) = g a)
    (b : k) (hb : g x = x + (b : E)) :
    taylor b ((minpoly k x).map ρ) = minpoly k x := by
  let P := minpoly k x
  have hp : P.Monic := minpoly.monic hx
  have hm : (taylor b (P.map ρ)).Monic := by
    unfold Monic
    rw [taylor_apply,leadingCoeff_comp (by simp),(hp.map ρ).leadingCoeff]
    simp
  refine minpoly.unique k x hm ?_ ?_
  · have hh : (algebraMap k E).comp ρ = g.comp (algebraMap k E) := RingHom.ext hg
    rw [aeval_def,taylor_apply,eval₂_comp,eval₂_add,eval₂_X,eval₂_C]
    change eval₂ _ (x + (b:E)) _ = _
    rw [← hb,eval₂_map,hh,← eval₂_map,eval₂_at_apply,← eval₂_eq_eval_map,
      ← aeval_def]
    change g (aeval x (minpoly k x)) = 0
    rw [minpoly.aeval,map_zero]
  · intro q hq h
    have hd : (taylor b (P.map ρ)).degree = P.degree := by
      rw [degree_eq_natDegree hm.ne_zero,degree_eq_natDegree hp.ne_zero,
        natDegree_taylor,natDegree_map_eq_of_injective ρ.injective]
    exact hd.trans_le (minpoly.min k x hq h)

end BUFM.Periods.Translation

end


noncomputable section
namespace BUFM.Periods.Translation
open Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 3400000
variable {E : Type u} [Field E] {k : Subfield E} {x : E}

/-- A family of translations modulo a subfield has no algebraic lift
outside that subfield when the fixed field lies in the subfield. -/
theorem transcendental_of_translations [CharZero E] {I : Type v} (g : I → E →+* E)
    (hg : ∀ i, ∀ a ∈ k, g i a ∈ k)
    (hfix : ∀ y : E, (∀ i, g i y = y) → y ∈ k)
    (hb : ∀ i, g i x - x ∈ k) (hx : x ∉ k) : Transcendental k x := by
  intro h
  have hi : IsIntegral k x := h.isIntegral
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (minpoly.natDegree_pos hi).ne'
  let a : k := (minpoly k x).coeff n
  let m : E := ((n+1 : ℕ) : E)
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hc : (a : E) + m*x ∈ k := by
    apply hfix
    intro i
    let ρ : k →+* k := ((g i).comp k.subtype).codRestrict k (fun y ↦ hg i y y.property)
    let b : k := ⟨g i x - x,hb i⟩
    have h' := translated_minpoly hi (g i) ρ (fun _ ↦ rfl) b
      (show g i x = x + (g i x - x) by abel)
    have hd : ((minpoly k x).map ρ).natDegree = n + 1 := by
      rw [natDegree_map_eq_of_injective ρ.injective,hn]
    have he := below_lead ((minpoly.monic hi).map ρ) hd b
    rw [h',coeff_map] at he
    have hh := congrArg k.subtype he
    rw [map_add,map_mul,map_natCast] at hh
    change (a:E) = g i a + m * (g i x - x) at hh
    rw [map_add,map_mul,show g i m = m from map_natCast _ _]
    linear_combination -hh
  apply hx
  have ht := k.div_mem (k.sub_mem hc a.property) (show m ∈ k by simpa [m] using ((↑(n+1 : ℕ) : k).property))
  rwa [add_sub_cancel_left,mul_div_cancel_left₀ _ hm] at ht

end BUFM.Periods.Translation

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
variable {E : Type u} [Field E] [CharZero E] {p : ℕ} {D S : Subring E} {β x : E}

/-- In the range below twice a power of p, only the central positive
index can still have a denominator after multiplication by p^j. -/
theorem away_from_centre (hp : p.Prime)
    (hS : ∀ a : ℕ, ¬p ∣ a → (a:E)⁻¹ ∈ S)
    {i j : ℕ} (hi : i < 2 * p^(j+1)) (hne : i ≠ p^(j+1)) :
    (p:E)^j / i ∈ S := by
  by_cases h0 : i = 0
  · rw [h0,Nat.cast_zero,div_zero]
    exact S.zero_mem
  obtain ⟨e,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.ne_one
  have he : e ≤ j := by
    by_contra! h
    obtain ⟨b,hb⟩ : p^(j+1) ∣ p^e * u :=
      dvd_mul_of_dvd_left (pow_dvd_pow p h) _
    rw [hb] at hi hne h0
    have hb' : b < 2 := by
      rw [mul_comm 2] at hi
      exact Nat.lt_of_mul_lt_mul_left hi
    interval_cases b <;> simp_all
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le he
  have hpn : (p:E)^e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [Nat.cast_mul,Nat.cast_pow,pow_add,mul_div_mul_left _ _ hpn,div_eq_mul_inv]
  exact S.mul_mem (S.pow_mem (natCast_mem S _) _) (hS _ hu)

end BUFM.Periods.LogSeries

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
variable {E : Type u} [Field E] [CharZero E] {p : ℕ} {D S : Subring E} {β x : E}

/-- The logarithm is specified by its finite jets. The index zero
contributes zero by the convention for division in a field. -/
def expansion (D : Subring E) (β x : E) : Prop :=
  ∀ N : ℕ, ∃ z ∈ D, x + ∑ i ∈ Finset.range N, β^i / (i:E) = β^N * z

theorem exceptional_term (hp : p.Prime) (hβ : β ∈ S)
    (hS : ∀ a : ℕ, ¬p ∣ a → (a:E)⁻¹ ∈ S) (j : ℕ) :
    let m := p^(j+1)
    ∃ f ∈ S, (p:E)^j * (∑ i ∈ Finset.range (2*m), β^i / (i:E)) =
      f + β^m / (p:E) := by
  intro m
  let F (i : ℕ) := (p:E)^j * (β^i / (i:E))
  have hm : m ∈ Finset.range (2*m) := Finset.mem_range.mpr (by
    have hpos : 0 < m := pow_pos hp.pos _
    omega)
  refine ⟨∑ i ∈ (Finset.range (2*m)).erase m, F i,S.sum_mem ?_,?_⟩
  · intro i hi
    obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp hi
    rw [show F i = β^i * ((p:E)^j / i) by unfold F; ring]
    exact S.mul_mem (S.pow_mem hβ _) (away_from_centre hp hS (Finset.mem_range.mp hi') hne)
  · rw [Finset.mul_sum]
    change ∑ i ∈ Finset.range (2*m), F i = _
    rw [← Finset.sum_erase_add _ _ hm]
    congr 1
    have hpn : (p:E) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    unfold F m
    rw [Nat.cast_pow,pow_succ (p:E)]
    field_simp
    ring

end BUFM.Periods.LogSeries

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
variable {E : Type u} [Field E] [CharZero E] {p : ℕ} {D S : Subring E} {β x : E}

/-- A subring closed for the parameter topology, with the induced
filtration and p-adically separated residue image. -/
structure Coefficients (p : ℕ) (β : E) (S D : Subring E) : Prop where
  sub : S ≤ D
  parameter : β ∈ S
  inverse : (p:E)⁻¹ ∈ D
  away : ∀ a : ℕ, ¬p ∣ a → (a:E)⁻¹ ∈ S
  divide : ∀ y ∈ D, β*y ∈ S → y ∈ S
  complete : ∀ y ∈ D, (∀ n : ℕ, ∃ a ∈ S, ∃ b ∈ D, y = a + β^n*b) → y ∈ S
  separated : ∀ y : E, (∀ n : ℕ, y / (p:E)^n ∈ S) → ∃ b ∈ D, y = β*b
  intersection : ∀ y : E, (∀ n : ℕ, ∃ b ∈ D, y = β^n*b) → y = 0

namespace Coefficients
variable (C : Coefficients p β S D)
include C

omit [CharZero E] in
theorem remove_power (n : ℕ) {y : E} (hy : y ∈ D) (h : β^n*y ∈ S) : y ∈ S := by
  induction n with
  | zero => simpa only [pow_zero,one_mul] using h
  | succ n ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (C.divide _ (D.mul_mem (D.pow_mem (C.sub C.parameter) _) hy) h)
end Coefficients

end BUFM.Periods.LogSeries

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
variable {E : Type u} [Field E] [CharZero E] {p : ℕ} {D S : Subring E} {β x : E}
namespace Coefficients
variable (C : Coefficients p β S D)
include C

omit [CharZero E] in
theorem totally_separated (a : E) (ha : ∀ n : ℕ, a / (p:E)^n ∈ S) : a = 0 := by
  suffices ∀ m : ℕ, ∀ y : E, (∀ n : ℕ, y / (p:E)^n ∈ S) → ∃ b ∈ D, y = β^m*b from
    C.intersection _ (fun n ↦ this n _ ha)
  intro m
  induction m with
  | zero =>
    intro y h
    refine ⟨y,C.sub ?_,by simp⟩
    simpa using h 0
  | succ m ih =>
    intro y h
    obtain ⟨b,hb,rfl⟩ := C.separated _ h
    have hu : ∀ n : ℕ, b / (p:E)^n ∈ S := by
      intro n
      apply C.divide
      · rw [div_eq_mul_inv,← inv_pow]
        exact D.mul_mem hb (D.pow_mem C.inverse _)
      · rw [← mul_div_assoc]
        exact h n
    obtain ⟨z,hz,hb'⟩ := ih b hu
    exact ⟨z,hz,by rw [hb',pow_succ',mul_assoc]⟩

end Coefficients

end BUFM.Periods.LogSeries

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
variable {E : Type u} [Field E] [CharZero E] {p : ℕ} {D S : Subring E} {β x : E}
namespace Coefficients
variable (C : Coefficients p β S D)
include C

/-- Integrality of one scalar multiple of ax forces a/p into the
coefficient subring. Varying the index gives all jets of a/p. -/
theorem divide_once (hp : p.Prime) (hx : expansion D β x)
    {a : E} (ha : a ∈ S) (n : ℕ) (hax : (p:E)^n * a * x ∈ S) : a / (p:E) ∈ S := by
  have hap : a / (p:E) ∈ D := by
    rw [div_eq_mul_inv]
    exact D.mul_mem (C.sub ha) C.inverse
  apply C.complete _ hap
  intro k
  let j := n + k
  let m := p^(j+1)
  have hkm : k ≤ m := by
    have h : 2^(j+1) ≤ m := Nat.pow_le_pow_left hp.two_le _
    have h' : n+k+1 < 2^(n+k+1) := Nat.lt_two_pow_self
    unfold j at h
    omega
  obtain ⟨f,hf,hf'⟩ := exceptional_term hp C.parameter C.away j
  obtain ⟨z,hz,hz'⟩ := hx (2*m)
  have hd : β ∈ D := C.sub C.parameter
  have hpa : (p:E)^j * a * x ∈ S := by
    rw [show (p:E)^j * a * x = (p:E)^k * ((p:E)^n * a * x) by
      unfold j; rw [pow_add]; ring]
    exact S.mul_mem (S.pow_mem (natCast_mem S _) _) hax
  let u := (p:E)^j * a * z
  have hu : u ∈ D := D.mul_mem (D.mul_mem (D.pow_mem (natCast_mem D _) _) (C.sub ha)) hz
  have hc : β^m * (a/(p:E) - β^m*u) ∈ S := by
    have hr : β^m * (a/(p:E) - β^m*u) = -((p:E)^j * a * x + a*f) := by
      change (p:E)^j * (∑ i ∈ Finset.range (2*m), β^i / (i:E)) = f + β^m / (p:E) at hf'
      rw [two_mul,pow_add] at hz'
      rw [two_mul] at hf'
      unfold u
      linear_combination (p:E)^j * a * hz' - a * hf'
    rw [hr]
    exact S.neg_mem (S.add_mem hpa (S.mul_mem ha hf))
  refine ⟨_,C.remove_power m (D.sub_mem hap (D.mul_mem (D.pow_mem hd _) hu)) hc,
    β^(m-k)*u,D.mul_mem (D.pow_mem hd _) hu,?_⟩
  rw [← mul_assoc (β^k) (β^(m-k)) u,← pow_add,Nat.add_sub_of_le hkm,sub_add_cancel]

end Coefficients

end BUFM.Periods.LogSeries

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
variable {E : Type u} [Field E] [CharZero E] {p : ℕ} {D S : Subring E} {β x : E}
namespace Coefficients
variable (C : Coefficients p β S D)
include C

/-- No nonzero multiplier from the coefficient ring can absorb the
logarithm. The argument works at two as well. -/
theorem no_denominator (hp : p.Prime) (hx : expansion D β x)
    {a : E} (ha : a ∈ S) (hax : a*x ∈ S) : a = 0 := by
  apply C.totally_separated
  intro n
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    have hpn : (p:E)^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [pow_succ,← div_div]
    apply C.divide_once hp hx ih n
    rwa [mul_div_cancel₀ _ hpn]

end Coefficients

end BUFM.Periods.LogSeries

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
variable {E : Type u} [Field E] {p : ℕ} {D S : Subring E} {β x : E}
variable {W : Subring E}

def polynomials (W : Subring E) (β : E) : Subring E :=
  Subring.closure ((W : Set E) ∪ {β})

theorem generators (W : Subring E) (β : E) :
    W ≤ polynomials W β ∧ β ∈ polynomials W β :=
  ⟨fun _ hy ↦ Subring.subset_closure (Or.inl hy),Subring.subset_closure (Or.inr rfl)⟩

theorem in_base (h : W ≤ D) (hb : β ∈ D) : polynomials W β ≤ D :=
  Subring.closure_le.mpr (by
    rintro a (ha|ha)
    · exact h ha
    · obtain rfl : a = β := ha
      exact hb)

/-- Split off the constant term of any polynomial expression. -/
theorem split_constant (hx : x ∈ polynomials W β) :
    ∃ a ∈ W, ∃ b ∈ polynomials W β, x = a + β*b := by
  let A := polynomials W β
  obtain ⟨h,hb⟩ := generators W β
  induction hx using Subring.closure_induction with
  | mem y hy =>
    rcases hy with hy|hy
    · exact ⟨y,hy,0,A.zero_mem,by ring⟩
    · obtain rfl : y = β := hy
      exact ⟨0,W.zero_mem,1,A.one_mem,by ring⟩
  | zero => exact ⟨_,W.zero_mem,_,A.zero_mem,by ring⟩
  | one => exact ⟨_,W.one_mem,_,A.zero_mem,by ring⟩
  | add y z _ _ ih ik =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ih
    obtain ⟨c,hc,d,hd,rfl⟩ := ik
    exact ⟨_,W.add_mem ha hc,_,A.add_mem hb hd,by ring⟩
  | neg y _ ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ih
    exact ⟨_,W.neg_mem ha,_,A.neg_mem hb,by ring⟩
  | mul y z _ hz ih ik =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ih
    obtain ⟨c,hc,d,hd,rfl⟩ := ik
    exact ⟨_,W.mul_mem ha hc,_,A.add_mem (A.mul_mem (h ha) hd) (A.mul_mem hb hz),by ring⟩

end BUFM.Periods.LogSeries

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
variable {E : Type u} [Field E] {p : ℕ} {D S : Subring E} {β x : E}
variable {W : Subring E}

/-- Closure of the polynomial expressions under taking finite jets. -/
def jetRing (A D : Subring E) (β : E) (h : A ≤ D) : Subring E where
  carrier := {y | y ∈ D ∧ ∀ n : ℕ, ∃ a ∈ A, ∃ b ∈ D, y = a + β^n*b}
  zero_mem' := ⟨D.zero_mem,fun n ↦ ⟨_,A.zero_mem,_,D.zero_mem,by ring⟩⟩
  one_mem' := ⟨D.one_mem,fun n ↦ ⟨_,A.one_mem,_,D.zero_mem,by ring⟩⟩
  neg_mem' := by
    rintro y ⟨hy,iy⟩
    refine ⟨D.neg_mem hy,fun n ↦ ?_⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := iy n
    exact ⟨_,A.neg_mem ha,_,D.neg_mem hb,by ring⟩
  add_mem' := by
    rintro y z ⟨hy,iy⟩ ⟨hz,iz⟩
    refine ⟨D.add_mem hy hz,fun n ↦ ?_⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := iy n
    obtain ⟨c,hc,d,hd,rfl⟩ := iz n
    exact ⟨_,A.add_mem ha hc,_,D.add_mem hb hd,by ring⟩
  mul_mem' := by
    rintro y z ⟨hy,iy⟩ ⟨hz,iz⟩
    refine ⟨D.mul_mem hy hz,fun n ↦ ?_⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := iy n
    obtain ⟨c,hc,d,hd,rfl⟩ := iz n
    exact ⟨_,A.mul_mem ha hc,_,D.add_mem (D.mul_mem (h ha) hd) (D.mul_mem hb hz),by ring⟩

theorem contains {A : Subring E} (h : A ≤ D) (β : E) : A ≤ jetRing A D β h :=
  fun y hy ↦ ⟨h hy,fun _ ↦ ⟨y,hy,_,D.zero_mem,by ring⟩⟩

theorem jet_closed {A : Subring E} (h : A ≤ D) (hy : x ∈ D)
    (hf : ∀ n : ℕ, ∃ a ∈ jetRing A D β h, ∃ b ∈ D, x = a + β^n*b) :
    x ∈ jetRing A D β h := by
  refine ⟨hy,fun n ↦ ?_⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := hf n
  obtain ⟨c,hc,d,hd,rfl⟩ := ha.2 n
  exact ⟨c,hc,_,D.add_mem hd hb,by ring⟩

end BUFM.Periods.LogSeries

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
variable {E : Type u} [Field E] {p : ℕ} {D S : Subring E} {β x : E}
variable {W : Subring E}

/-- W is the image of the coefficient ring. The two assertions about
its residues concern only the leading term. -/
structure Digits (p : ℕ) (β : E) (W D : Subring E) : Prop where
  sub : W ≤ D
  parameter : β ∈ D
  nonzero : β ≠ 0
  inverse : (p:E)⁻¹ ∈ D
  away : ∀ a : ℕ, ¬p ∣ a → (a:E)⁻¹ ∈ W
  kernel : ∀ a ∈ W, ∀ b ∈ D, a = β*b → ∃ c ∈ W, a = β*c
  separated : ∀ y ∈ D, (∀ n : ℕ, ∃ a ∈ W, ∃ b ∈ D, y / (p:E)^n = a + β*b) →
    ∃ b ∈ D, y = β*b
  intersection : ∀ y : E, (∀ n : ℕ, ∃ b ∈ D, y = β^n*b) → y = 0

namespace Digits
variable (H : Digits p β W D)

abbrev ring : Subring E :=
  jetRing (polynomials W β) D β (in_base H.sub H.parameter)

theorem first (hx : x ∈ H.ring) : ∃ a ∈ W, ∃ b ∈ D, x = a + β*b := by
  obtain ⟨c,hc,d,hd,hcd⟩ := hx.2 1
  obtain ⟨a,ha,b,hb,hc'⟩ := split_constant hc
  rw [hc',pow_one] at hcd
  exact ⟨_,ha,_,D.add_mem (in_base H.sub H.parameter hb) hd,by rw [hcd]; ring⟩

end Digits

end BUFM.Periods.LogSeries

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
variable {E : Type u} [Field E] {p : ℕ} {D S : Subring E} {β x : E}
variable {W : Subring E}

namespace Digits
variable (H : Digits p β W D)

theorem induced (y : E) (hy : y ∈ D) (h : β*y ∈ H.ring) : y ∈ H.ring := by
  refine ⟨hy,fun n ↦ ?_⟩
  obtain ⟨z,hz,d,hd,he⟩ := h.2 (n+1)
  obtain ⟨a,ha,b,hb,hz'⟩ := split_constant hz
  rw [hz',pow_succ'] at he
  have h' : a = β * (y - b - β^n*d) := by linear_combination -he
  have hm : y - b - β^n*d ∈ D :=
    D.sub_mem (D.sub_mem hy (in_base H.sub H.parameter hb))
      (D.mul_mem (D.pow_mem H.parameter _) hd)
  obtain ⟨c,hc,hc'⟩ := H.kernel a ha _ hm h'
  refine ⟨_,(polynomials W β).add_mem ((generators W β).1 hc) hb,d,hd,?_⟩
  apply mul_left_cancel₀ H.nonzero
  rw [he,hc']
  ring

theorem valid : Coefficients p β H.ring D where
  sub := fun _ hy ↦ hy.1
  parameter := contains _ _ (generators W β).2
  inverse := H.inverse
  away a ha := contains _ _ ((generators W β).1 (H.away a ha))
  divide := H.induced
  complete _ hy h := jet_closed _ hy h
  separated y h := H.separated _ (by simpa using (h 0).1) (fun n ↦ H.first (h n))
  intersection := H.intersection

end Digits

end BUFM.Periods.LogSeries

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
variable {E : Type u} [Field E] {p : ℕ} {D S : Subring E} {β x : E}
variable {W : Subring E}

namespace Digits
variable (H : Digits p β W D)
variable [CharZero E]

include H in
/-- The factorial in a divided power of p times the parameter can be
absorbed in W at every rational prime. -/
theorem factorial_integral (hp : p.Prime) (i : ℕ) :
    (p:E)^i / (i.factorial:E) ∈ W := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨e,u,hu,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero i) p hp.ne_one
  have he : e ≤ i := by
    have hd := ((padicValNat_dvd_iff (p:=p) e i.factorial).mp ⟨u,h⟩).resolve_left
      (Nat.factorial_ne_zero i)
    have h₁ : 1 ≤ p - 1 := by have := hp.two_le; omega
    have h₂ := Nat.mul_le_mul_right (padicValNat p i.factorial) h₁
    rw [one_mul,sub_one_mul_padicValNat_factorial] at h₂
    exact hd.trans (h₂.trans (Nat.sub_le _ _))
  have hpn : (p:E)^e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [h,Nat.cast_mul,Nat.cast_pow,show (p:E)^i = (p:E)^e * (p:E)^(i-e) by
    rw [← pow_add,Nat.add_sub_of_le he],mul_div_mul_left _ _ hpn,div_eq_mul_inv]
  exact W.mul_mem (W.pow_mem (natCast_mem W _) _) (H.away _ hu)

end Digits

end BUFM.Periods.LogSeries

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
variable {E : Type u} [Field E] {p : ℕ} {D S : Subring E} {β x : E}
variable {W : Subring E}

namespace Digits
variable (H : Digits p β W D)
variable [CharZero E]

/-- The only condition on the series for the crystalline divided
powers is agreement to every finite precision in the parameter. -/
def divided (W D : Subring E) (ξ x : E) : Prop :=
  x ∈ D ∧ ∀ n : ℕ, ∃ f : ℕ → E, (∀ i < n, f i ∈ W) ∧
    ∃ z ∈ D, x = (∑ i ∈ Finset.range n, f i * (ξ^i / (i.factorial:E))) + ξ^n*z

theorem has_jets (hp : p.Prime) (h : divided W D ((p:E)*β) x) : x ∈ H.ring := by
  refine ⟨h.1,fun n ↦ ?_⟩
  obtain ⟨f,hf,z,hz,hx⟩ := h.2 n
  let A := polynomials W β
  refine ⟨_,show (∑ i ∈ Finset.range n, f i * (((p:E)*β)^i / (i.factorial:E))) ∈ A from
    A.sum_mem ?_,_,D.mul_mem (D.pow_mem (natCast_mem D p) n) hz,?_⟩
  · intro i hi
    have hi' := hf i (Finset.mem_range.mp hi)
    rw [mul_pow,mul_comm ((p:E)^i),mul_div_assoc]
    exact A.mul_mem ((generators W β).1 hi')
      (A.mul_mem (A.pow_mem (generators W β).2 _) ((generators W β).1 (H.factorial_integral hp i)))
  · rw [hx,mul_pow]
    ring

end Digits

end BUFM.Periods.LogSeries

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
variable {E : Type u} [Field E] {p : ℕ} {D S : Subring E} {β x : E}
variable {W : Subring E}

/-- Clearing denominators is stable under field operations, including
inversion at the zero element. -/
theorem common_denominator {A : Set E}
    (h : ∀ y ∈ A, ∃ a ∈ S, a ≠ 0 ∧ a*y ∈ S)
    (hx : x ∈ Subfield.closure A) : ∃ a ∈ S, a ≠ 0 ∧ a*x ∈ S := by
  induction hx using Subfield.closure_induction with
  | mem y hy => exact h y hy
  | one => exact ⟨1,S.one_mem,one_ne_zero,by simpa using S.one_mem⟩
  | add y z _ _ ih ik =>
    obtain ⟨a,ha,ha',hay⟩ := ih
    obtain ⟨b,hb,hb',hbz⟩ := ik
    refine ⟨_,S.mul_mem ha hb,mul_ne_zero ha' hb',?_⟩
    rw [show a*b*(y+z) = b*(a*y)+a*(b*z) by ring]
    exact S.add_mem (S.mul_mem hb hay) (S.mul_mem ha hbz)
  | neg y _ ih =>
    obtain ⟨a,ha,ha',hay⟩ := ih
    exact ⟨a,ha,ha',by rw [mul_neg]; exact S.neg_mem hay⟩
  | inv y _ ih =>
    obtain ⟨a,ha,ha',hay⟩ := ih
    by_cases hy : y = 0
    · exact ⟨1,S.one_mem,one_ne_zero,by simpa [hy] using S.zero_mem⟩
    exact ⟨_,hay,mul_ne_zero ha' hy,by rw [mul_assoc,mul_inv_cancel₀ hy,mul_one];exact ha⟩
  | mul y z _ _ ih ik =>
    obtain ⟨a,ha,ha',hay⟩ := ih
    obtain ⟨b,hb,hb',hbz⟩ := ik
    exact ⟨_,S.mul_mem ha hb,mul_ne_zero ha' hb',by rw [mul_mul_mul_comm];exact S.mul_mem hay hbz⟩

end BUFM.Periods.LogSeries

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
variable {E : Type u} [Field E] {p : ℕ} {D S : Subring E} {β x : E}
variable {W : Subring E}

namespace Digits
variable (H : Digits p β W D)
variable [CharZero E]
variable {R : Type v} [CommRing R] {ι : R →+* E} {t : E}

/-- The image of the crystalline ring is obtained by inverting p
and the Tate period in the ring of crystalline divided powers.
Only containment in the resulting localization is used. -/
def localized (W D : Subring E) (p : ℕ) (β t : E) (ι : R →+* E) : Prop :=
  t ≠ 0 ∧ divided W D ((p:E)*β) t ∧
    ∀ a : R, ∃ i j : ℕ, divided W D ((p:E)*β) ((p:E)^i * t^j * ι a)

include H in
theorem outside (hp : p.Prime) (hl : localized W D p β t ι)
    (hx : expansion D β x) : x ∉ Subfield.closure (Set.range ι) := by
  intro hm
  have ht := H.has_jets hp hl.2.1
  obtain ⟨a,ha,hne,hax⟩ := common_denominator (S:=H.ring) (by
    rintro _ ⟨b,rfl⟩
    obtain ⟨i,j,hb⟩ := hl.2.2 b
    exact ⟨_,H.ring.mul_mem (H.ring.pow_mem (natCast_mem _ p) i)
      (H.ring.pow_mem ht j),
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)) (pow_ne_zero _ hl.1),
      H.has_jets hp hb⟩) hm
  exact hne (H.valid.no_denominator hp hx ha hax)

end Digits

end BUFM.Periods.LogSeries

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
variable {E : Type u} [Field E] {p : ℕ} {D S : Subring E} {β x : E}
variable {W : Subring E}

namespace Digits
variable (H : Digits p β W D)
variable [CharZero E]
variable {R : Type v} [CommRing R] {ι : R →+* E} {t : E}

include H in
/-- A form of the logarithm lemma with all the ambient rings named.
There is no prior polynomial algebra or independence assumption. -/
theorem transcendental {I : Type*} (hp : p.Prime) (hl : localized W D p β t ι)
    (hx : expansion D β x) (hi : Function.Injective ι)
    (g : I → E →+* E) (hg : ∀ i a, g i (ι a) ∈ Set.range ι)
    (hfix : ∀ y, (∀ i, g i y = y) → y ∈ Set.range ι)
    (hb : ∀ i, g i x - x ∈ Set.range ι) :
    letI := ι.toAlgebra
    Transcendental R x := by
  let k := Subfield.closure (Set.range ι)
  have hk : ∀ i, ∀ a ∈ k, g i a ∈ k := by
    intro i a ha
    apply (show k ≤ k.comap (g i) from ?_) ha
    apply Subfield.closure_le.mpr
    rintro _ ⟨b,rfl⟩
    exact Subfield.subset_closure (hg i b)
  have h := Translation.transcendental_of_translations g hk
    (fun y hy ↦ Subfield.subset_closure (hfix y hy)) (fun i ↦ Subfield.subset_closure (hb i))
    (H.outside hp hl hx)
  let j := ι.codRestrict k (fun a ↦ Subfield.subset_closure ⟨a,rfl⟩)
  letI := j.toAlgebra
  letI := ι.toAlgebra
  haveI : IsScalarTower R k E := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  exact h.restrictScalars (fun a b hab ↦ hi (congrArg k.subtype hab))

end Digits

end BUFM.Periods.LogSeries

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
open IsLocalRing
variable {E : Type u} [Field E] [CharZero E] {p : ℕ} {D S : Subring E} {β x : E}
variable {W : Subring E} {C : Type v} [NormedField C] {θ : D →+* C}

omit [CharZero E] in
theorem separated_parameter {J : Ideal D} [IsHausdorff J D] {b : D} (hb : b ∈ J)
    (y : E) (hy : ∀ n : ℕ, ∃ z ∈ D, y = (b:E)^n*z) : y = 0 := by
  have hD : y ∈ D := by
    obtain ⟨z,hz,he⟩ := hy 0
    simpa [he] using hz
  let u : D := ⟨y,hD⟩
  have h : u = 0 := by
    apply (inferInstance : IsHausdorff J D).haus
    intro n
    rw [SModEq.zero]
    obtain ⟨z,hz,he⟩ := hy n
    have he' : u = b^n • (⟨z,hz⟩ : D) := Subtype.ext he
    rw [he']
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hb n) (Submodule.mem_top)
  exact congrArg Subtype.val h

end BUFM.Periods.LogSeries

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
open IsLocalRing
variable {E : Type u} [Field E] [CharZero E] {p : ℕ} {D S : Subring E} {β x : E}
variable {W : Subring E} {C : Type v} [NormedField C] {θ : D →+* C}

/-- p-adic separation of the residue image follows just from a norm bound. -/
theorem separated_residue {b : D} (hbn : RingHom.ker θ = Ideal.span {b})
    (hp : p.Prime) (ht : ‖(p:C)‖ < 1)
    (hW : W ≤ D) (hw : ∀ a : D, (a:E) ∈ W → ‖θ a‖ ≤ 1)
    (y : E) (hy : y ∈ D) (h : ∀ n : ℕ, ∃ a ∈ W, ∃ z ∈ D,
      y / (p:E)^n = a + (b:E)*z) :
    ∃ z ∈ D, y = (b:E)*z := by
  let u : D := ⟨y,hy⟩
  have hb : θ b = 0 :=
    (RingHom.mem_ker.mp (hbn.symm ▸ Ideal.subset_span (Set.mem_singleton b)))
  have ht' : θ u = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht)
    apply Filter.Eventually.of_forall
    intro n
    obtain ⟨a,ha,z,hz,he⟩ := h n
    let A : D := ⟨a,hW ha⟩
    have hn : (p:E)^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    have he' : u = (A+b*⟨z,hz⟩)*(p:D)^n := by
      apply Subtype.ext
      simpa only [Subring.coe_mul,Subring.coe_add,Subring.coe_pow,Subring.coe_natCast] using
        (div_eq_iff hn).mp he
    rw [he',map_mul,map_add,map_mul,hb,zero_mul,add_zero,map_pow,map_natCast,norm_mul,norm_pow]
    exact mul_le_of_le_one_left (by positivity) (hw A ha)
  have hm := RingHom.mem_ker.mpr ht'
  rw [hbn,Ideal.mem_span_singleton] at hm
  obtain ⟨v,hv⟩ := hm
  exact ⟨v,v.property,congrArg Subtype.val hv⟩

end BUFM.Periods.LogSeries

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
open IsLocalRing
variable {E : Type u} [Field E] [CharZero E] {p : ℕ} {D S : Subring E} {β x : E}
variable {W : Subring E} {C : Type v} [NormedField C] {θ : D →+* C}

/-- Residue conditions for the integral coefficient ring. Here b is
the quotient of a generator of the integral kernel by p. -/
structure IntegralModel (p : ℕ) (W : Subring E) (D : Subring E)
    (θ : D →+* C) (b : D) : Prop where
  included : W ≤ D
  primeTo : ∀ a : ℕ, ¬p ∣ a → (a:E)⁻¹ ∈ W
  bounded : ∀ a : D, (a:E) ∈ W → ‖θ a‖ ≤ 1
  uniformizer : RingHom.ker θ = Ideal.span {b}
  nonzero : b ≠ 0
  kernel : ∀ a : D, (a:E) ∈ W → θ a = 0 → ∃ c ∈ W, (a:E) = (p:E)*b*c

theorem IntegralModel.digits {b : D} [IsHausdorff (RingHom.ker θ) D]
    (M : IntegralModel p W D θ b) (hp : p.Prime) (ht : ‖(p:C)‖ < 1) (hinv : (p:E)⁻¹ ∈ D) :
    Digits p (b:E) W D := by
  have hb : b ∈ RingHom.ker θ := by rw [M.uniformizer]; exact Ideal.subset_span rfl
  refine ⟨M.included,b.property,fun h ↦ M.nonzero (Subtype.ext h),hinv,M.primeTo,?_,
    separated_residue M.uniformizer hp ht M.included M.bounded,separated_parameter hb⟩
  intro a ha z hz he
  have he' : (⟨a,M.included ha⟩ : D) = b * ⟨z,hz⟩ := Subtype.ext he
  have ht' : θ ⟨a,M.included ha⟩ = 0 := by rw [he',map_mul,RingHom.mem_ker.mp hb,zero_mul]
  obtain ⟨c,hc,hc'⟩ := M.kernel _ ha ht'
  refine ⟨_,W.mul_mem (natCast_mem W p) hc,?_⟩
  change a = (p:E)*b*c at hc'
  rw [hc'];ring

end BUFM.Periods.LogSeries

end


noncomputable section
namespace BUFM.Periods.LogSeries
open scoped Classical
universe u v
set_option maxHeartbeats 3400000
open IsLocalRing
variable {E : Type u} [Field E] [CharZero E] {p : ℕ} {D S : Subring E} {β x : E}
variable {W : Subring E} {C : Type v} [NormedField C] {θ : D →+* C}

theorem IntegralModel.transcendental {R : Type*} [CommRing R] {ι : R →+* E}
    {I : Type*} {b : D} {t : E} [IsHausdorff (RingHom.ker θ) D]
    (M : IntegralModel p W D θ b) (hp : p.Prime) (ht : ‖(p:C)‖ < 1) (hinv : (p:E)⁻¹ ∈ D)
    (hl : Digits.localized W D p b t ι) (hx : expansion D b x) (hi : Function.Injective ι)
    (g : I → E →+* E) (hg : ∀ i a, g i (ι a) ∈ Set.range ι)
    (hfix : ∀ y, (∀ i, g i y = y) → y ∈ Set.range ι)
    (hb : ∀ i, g i x - x ∈ Set.range ι) :
    letI := ι.toAlgebra
    Transcendental R x :=
  (M.digits hp ht hinv).transcendental hp hl hx hi g hg hfix hb

end BUFM.Periods.LogSeries

end


end


-- PeriodConstruction
section





/-!
# The same filtered period rings from the integral expansions
The auxiliary fixed-field argument precedes all polynomial embeddings.
The input on completed constants is stated once, before the logarithm
construction. Four applications use the resulting evaluation maps.
-/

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

/-- The value and the crystalline homomorphism before proving
injectivity of evaluation on the polynomial ring. -/
structure Ambient (B : Model p) where
  Y : Type u
  [field : Field Y]
  ι : B.R →+* Y
  injective : Function.Injective ι
  x : Y

attribute [instance] Ambient.field

def Ambient.eval (V : Ambient.{u} B) : rawRing.{u} B →+* V.Y :=
  (eval₂RingHom V.ι V.x).comp (down B).toRingEquiv.toRingHom

def Ambient.base (V : Ambient.{u} B) : Algebra ℚ_[p] V.Y :=
  rationalOver V.eval

attribute [local instance] Ambient.base

theorem Ambient.on_scalars (V : Ambient.{u} B) (a : ℚ_[p]) :
    V.ι (algebraMap ℚ_[p] B.R a) = algebraMap ℚ_[p] V.Y a := by
  change _ = eval₂ V.ι V.x (down B (C (ULift.up (algebraMap ℚ_[p] B.R a))))
  rw [down_C,eval₂_C]

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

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
attribute [local instance] Ambient.base

/-- Complete valuation ring data without an independence assertion
for the logarithm. -/
structure FilteredAmbient (D : Logarithm B) (t : B.Rˣ) where
  V : Ambient.{u} B
  ρ : G p →* (V.Y ≃ₐ[ℚ_[p]] V.Y)
  onC : ∀ g a, ρ g (V.ι a) = V.ι (B.σ g a)
  onX : ∀ g, ρ g V.x = V.x + V.ι (D.c g)
  O : Subalgebra ℚ_[p] V.Y
  [valuation : IsDiscreteValuationRing O]
  [complete : IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [fractions : IsFractionRing O V.Y]
  θ : letI := cpBase (standardCp p)
      O →ₐ[ℚ_[p]] (standardCp p).C
  onto : Function.Surjective θ
  positive : V.ι t.val ∈ O
  generator : RingHom.ker θ = Ideal.span {⟨V.ι t.val,positive⟩}
  onPlus : letI := cpBase (standardCp p)
           ∀ g (x : O), ∃ y : O,
             y.val = ρ g x.val ∧ auto (standardCp p) g (θ x) = θ y
  onTate : ∀ g, B.σ g t.val = algebraMap ℚ_[p] B.R (χ g).val * t.val
  constants : ∀ a, D.φ a = a → V.ι a ∈ O → ∃ c : ℚ_[p], algebraMap ℚ_[p] B.R c = a

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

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
attribute [local instance] Ambient.base
attribute [local instance] FilteredAmbient.valuation FilteredAmbient.complete FilteredAmbient.fractions
namespace FilteredAmbient
variable (P : FilteredAmbient.{u} D t)

abbrev τ := P.V.ι t.val

theorem τ_ne : P.τ ≠ 0 := by
  intro h
  exact t.ne_zero (P.V.injective (h.trans (map_zero P.V.ι).symm))

theorem on_τ (g : G p) :
    P.ρ g P.τ = algebraMap ℚ_[p] P.V.Y (χ g).val * P.τ := by
  unfold τ
  rw [P.onC,P.onTate,map_mul,P.V.on_scalars]

theorem coefficient_of_order {x y : P.V.Y} {n : ℤ} (h : P.τ^n * y = x) :
    P.τ^(-n) * x = y := by
  rw [← h,← mul_assoc,← zpow_add₀ P.τ_ne,neg_add_cancel,zpow_zero,one_mul]

end FilteredAmbient

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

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
attribute [local instance] Ambient.base
attribute [local instance] FilteredAmbient.valuation FilteredAmbient.complete FilteredAmbient.fractions
namespace FilteredAmbient
variable (P : FilteredAmbient.{u} D t)

theorem leading_action {x : P.V.Y} {n : ℤ} {y : P.O} (h : P.τ^n * y.val = x)
    (g : G p) (hx : P.ρ g x = x) :
    operation (standardCp p) g (P.θ y) =
      Inertial.factor (standardCp p) g (-n) * P.θ y := by
  obtain ⟨u,hu,hθ⟩ := P.onPlus g y
  let a : ℚ_[p] := (χ g).val
  have he : u = algebraMap ℚ_[p] P.O (a^(-n)) * y := by
    apply Subtype.ext
    change u.val = algebraMap ℚ_[p] P.V.Y (a^(-n)) * y.val
    have hc := P.coefficient_of_order h
    rw [hu,← hc,map_mul,map_zpow₀,P.on_τ,hx,mul_zpow, mul_assoc,map_zpow₀]
  have hf : algebraMap ℚ_[p] (standardCp p).C (a^(-n)) =
      Inertial.factor (standardCp p) g (-n) := by
    let μ := Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom
    have hμ : a ^ (-n) = (μ (χ g ^ (-n))).val := by
      rw [map_zpow,Units.val_zpow_eq_zpow_val]
      rfl
    rw [hμ]
    rfl
  change auto (standardCp p) g (P.θ y) = _
  rw [hθ,he,map_mul,P.θ.commutes,hf]

theorem invariant_unit (hs : senRational) (L : IntermediateField ℚ_[p] (A p))
    [FiniteDimensional ℚ_[p] L] (x : P.V.Y) (hx : x ≠ 0)
    (h : ∀ g ∈ L.fixingSubgroup, P.ρ g x = x) :
    ∃ y : P.O, y.val = x ∧ P.θ y ≠ 0 := by
  obtain ⟨n,y,hy,he⟩ := AlgebraicSection.order P.O P.θ P.onto P.generator x hx
  have hn : n = 0 := by
    by_contra hn
    refine hy (Unprojected.Total.vanishing_here hs (standardCp p) L inferInstance
      (-n) (neg_ne_zero.mpr hn) (P.θ y) ?_)
    intro g hg _
    exact P.leading_action he g (h g ((IntermediateField.mem_fixingSubgroup_iff L g).mpr
      fun z hz ↦ hg ⟨z,hz⟩))
  rw [hn,zpow_zero,one_mul] at he
  exact ⟨y,he,hy⟩

theorem invariant_residue (L : IntermediateField ℚ_[p] (A p))
    (y : P.O) (h : ∀ g ∈ L.fixingSubgroup, P.ρ g y.val = y.val) :
    ∀ g ∈ L.fixingSubgroup, operation (standardCp p) g (P.θ y) = P.θ y := by
  intro g hg
  obtain ⟨u,hu,hθ⟩ := P.onPlus g y
  have he : u = y := Subtype.ext (hu.trans (h g hg))
  exact hθ.trans (congrArg P.θ he)

end FilteredAmbient

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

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
attribute [local instance] Ambient.base
attribute [local instance] FilteredAmbient.valuation FilteredAmbient.complete FilteredAmbient.fractions
namespace FilteredAmbient
variable (P : FilteredAmbient.{u} D t)

/-- Descend an invariant by subtracting its scalar residue. The Sen
criterion is used on the rational representation and on no chosen line
over a larger coefficient field. -/
theorem fixed_in_image (hs : senRational) (hf : completedFixed p)
    (x : P.V.Y) (hx : ∀ g, P.ρ g x = x) : x ∈ Set.range P.V.ι := by
  let L : IntermediateField ℚ_[p] (A p) := ⊥
  haveI : FiniteDimensional ℚ_[p] L := by unfold L; infer_instance
  by_cases hx' : x = 0
  · exact ⟨0,(map_zero _).trans hx'.symm⟩
  obtain ⟨y,hy,_⟩ := P.invariant_unit hs L x hx' (fun g _ ↦ hx g)
  obtain ⟨z,hz⟩ := hf L (P.θ y) (P.invariant_residue L y (fun g _ ↦ by rw [hy,hx]))
  obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp z.property
  rw [← ha] at hz
  let c : P.O := algebraMap ℚ_[p] P.O a
  have hc : P.θ c = P.θ y := (P.θ.commutes a).trans hz
  refine ⟨algebraMap ℚ_[p] B.R a,?_⟩
  rw [P.V.on_scalars]
  by_contra he
  have ih : ∀ g, P.ρ g (algebraMap ℚ_[p] P.V.Y a - x) =
      algebraMap ℚ_[p] P.V.Y a - x := fun g ↦ by rw [map_sub,AlgEquiv.commutes,hx]
  obtain ⟨v,hv,hv'⟩ := P.invariant_unit hs L _ (sub_ne_zero.mpr he) (fun g _ ↦ ih g)
  have hev : v = c-y := Subtype.ext (by
    change v.val = algebraMap ℚ_[p] P.V.Y a - y.val
    rw [hv,hy])
  apply hv'
  rw [hev,map_sub,hc,sub_self]

end FilteredAmbient

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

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
attribute [local instance] Ambient.base
attribute [local instance] FilteredAmbient.valuation FilteredAmbient.complete FilteredAmbient.fractions
namespace FilteredAmbient
variable (P : FilteredAmbient.{u} D t)

theorem rational_prime_small (p : ℕ) [Fact p.Prime] :
    ‖(p:(standardCp p).C)‖ < 1 := by
  have h := (standardCp p).norm (p:ℤ_[p])
  rw [map_natCast,map_natCast,PadicInt.norm_p] at h
  rw [h]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem prime_inverse : (p:P.V.Y)⁻¹ ∈ P.O.toSubring := by
  have h := P.O.algebraMap_mem ((p:ℚ_[p])⁻¹)
  rwa [map_inv₀,map_natCast] at h

/-- The integral input only records the residue map on W and the
two finite-order expansions for the crystalline ring and the logarithm. -/
def series : Prop :=
  ∃ (W : Subring P.V.Y) (b : P.O),
    IntegralModel p W P.O.toSubring P.θ.toRingHom b ∧
    Digits.localized W P.O.toSubring p b.val P.τ P.V.ι ∧
    expansion P.O.toSubring b.val P.V.x

end FilteredAmbient

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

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
attribute [local instance] Ambient.base
attribute [local instance] FilteredAmbient.valuation FilteredAmbient.complete FilteredAmbient.fractions
namespace FilteredAmbient
variable (P : FilteredAmbient.{u} D t)

/-- The logarithm is transcendental on the very field and action
used for the de Rham comparison. -/
theorem free (hs : senRational) (hf : completedFixed p) (h : P.series) :
    letI := P.V.ι.toAlgebra
    Transcendental B.R P.V.x := by
  obtain ⟨W,b,hW,hc,hx⟩ := h
  letI : CharZero P.V.Y := Algebra.charZero_of_charZero ℚ_[p] P.V.Y
  have hsep : IsHausdorff (RingHom.ker P.θ.toRingHom) P.O := by
    change IsHausdorff (RingHom.ker P.θ) P.O
    rw [AlgebraicSection.kernel P.O P.θ P.onto]
    infer_instance
  refine @IntegralModel.transcendental P.V.Y _ _ p P.O.toSubring P.V.x W _ _ P.θ.toRingHom
    B.R _ P.V.ι (G p) b P.τ hsep hW (Fact.out : p.Prime) (rational_prime_small p)
    P.prime_inverse hc hx P.V.injective (fun g ↦ (P.ρ g).toRingEquiv.toRingHom)
    (fun g a ↦ ⟨B.σ g a,(P.onC g a).symm⟩) (P.fixed_in_image hs hf) ?_
  intro g
  refine ⟨D.c g,?_⟩
  change _ = P.ρ g P.V.x - P.V.x
  rw [P.onX,add_sub_cancel_left]

end FilteredAmbient

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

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
attribute [local instance] Ambient.base
attribute [local instance] FilteredAmbient.valuation FilteredAmbient.complete FilteredAmbient.fractions
namespace FilteredAmbient
variable (P : FilteredAmbient.{u} D t)

/-- Evaluation is now a realization of the semistable polynomial ring.
All actions and the discrete valuation ring are unchanged. -/
def promote (hs : senRational) (hf : completedFixed p) (h : P.series) :
    DeRham.{u} D t where
  V := ⟨P.V.Y,P.V.ι,P.V.x,P.free hs hf h⟩
  ρ := P.ρ
  onC := P.onC
  onX := P.onX
  O := P.O
  valuation := P.valuation
  complete := P.complete
  fractions := P.fractions
  θ := P.θ
  onto := P.onto
  positive := P.positive
  generator := P.generator
  onPlus := P.onPlus
  onTate := P.onTate
  constants := P.constants

theorem same_evaluation (hs : senRational) (hf : completedFixed p) (h : P.series) :
    (P.promote hs hf h).V.inclusion = P.V.eval := rfl

end FilteredAmbient

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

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

structure AnalyticRings.{a} where
  base : OverUnramified.Constants.System
  atPrime : ∀ (p : ℕ) [Fact p.Prime],
    FilteredAmbient.{a} (base.rings.periods.log p) (base.rings.t p)

def AnalyticRings.expansions (P : AnalyticRings.{u}) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], (P.atPrime p).series

def AnalyticRings.realize (P : AnalyticRings.{u})
    (hs : RationalSen.tensorCriterion) (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p)
    (hx : P.expansions) : Rings.{u} where
  base := P.base
  atPrime p := (P.atPrime p).promote hs.inertia (hf p) (hx p)

theorem AnalyticRings.same (P : AnalyticRings.{u})
    (hs : RationalSen.tensorCriterion) (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p)
    (hx : P.expansions) (p : ℕ) [Fact p.Prime] :
    ((P.realize hs hf hx).family.field p).j = (P.atPrime p).V.eval := rfl

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground

end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Module IsLocalRing Reduction PositiveBG
universe u
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 700000
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open Crystalline Rational.AtLabel Rational.Logarithm Rational.OverUnramified Rational.RationalLT
open Rational.Logarithm.Change LocalModel.ScalarPeriods.FieldData Rational.Logarithm.LocalCrystal
open LocalIndices.Roster.CMFactors
namespace LocalIndices.Roster.CMFactors
namespace SplitComparison
namespace AtPrime
variable {p : ℕ} [Fact p.Prime]


def OtherPeriodTests (T : Ground.Rings.{u}) : Prop :=
  let F := T.family
  (∀ (p : ℕ) [Fact p.Prime], (T.atPrime p).algebraicRatios) ∧ (∀ (p : ℕ) [Fact p.Prime],
    Shared.onRoots (F.base.atPrime p) (F.field p) (F.order p)) ∧
  ∀ (p : ℕ) [Fact p.Prime] (hs : senRational) (hf : completedFixed p),
    let Y := (F.order p).asPeriods hs hf
    let V₀ := (F.order p).asValuation hs hf
    (∀ {V : Curves.Valuation.{u} p} [CharZero V.D] (γ : Coefficient.Comparison V.D),
      solutionTestAt F.base.rings.periods Y V₀ γ) ∧ separatePeriod F.base.rings.periods Y V₀


theorem OtherPeriodTests.combine {T : Ground.Rings.{u}} (h : OtherPeriodTests T)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p) : TestsOnConstants T :=
  ⟨h.1,h.2.1,hf,h.2.2⟩

theorem separate_period_tests (T : Ground.Rings.{u}) :
    TestsOnConstants T ↔ (∀ (p : ℕ) [Fact p.Prime], completedFixed p) ∧ OtherPeriodTests T :=
  ⟨fun h ↦ ⟨h.2.2.1,h.1,h.2.1,h.2.2.2⟩,fun h ↦ h.2.combine h.1⟩
end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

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
variable (W : Published.DiscreteCusps.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor W.core)
    (iC : Published.PrimeCyclicPolynomials W.core.packets) (m₁ : LocalWD.SatakeChoice.Independence W.core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (P : Rational.Logarithm.Change.Ground.AnalyticRings.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : P.expansions)

variable (hΦ : P.base.FrobeniusLaws ∧ (P.realize hs hf hx).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.OtherPeriodTests (P.realize hs hf hx))
    (hL : W.core.withPrimeTests)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment W.core.packets.spectrum ∧
      LocalWD.Polar.ReferenceAttachmentsWithSeparateMaps P.base.rings.periods W.core.packets.spectrum)

variable (A : ∀ h : Rational.Valid P.base.rings.cris,
      Potential.WithPowerMultiplier (Rational.theory.{u} P.base.rings.cris h) W.core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.OddCrystals (P.realize hs hf hx))
    (c' : Published.OrbitByPlaces W.core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness W.core.packets.spectrum)
    (e : ∀ h : Rational.Valid P.base.rings.cris,
      RealCohomology.IntegralPencil.EvenRationalFibre
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Rational.theory.{u} P.base.rings.cris h))
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_the_finite_jets : Boston.Inertial.{u,u} :=
  torsion_from_the_discrete_flag_quotient W E₁ L T U iC m₁ B (P.realize hs hf hx) hΦ (hP.combine hf) hs hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_the_finite_jets : Boston.FiniteImage.{u,u} :=
  away_from_the_discrete_flag_quotient W E₁ L T U iC m₁ B (P.realize hs hf hx) hΦ (hP.combine hf) hs hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_the_finite_jets : Boston.FullResults.{u} :=
  statements_from_the_discrete_flag_quotient W E₁ L T U iC m₁ B (P.realize hs hf hx) hΦ (hP.combine hf) hs hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_the_finite_jets : Deformation.FullWittCorollary.{u} :=
  witt_from_the_discrete_flag_quotient W E₁ L T U iC m₁ B (P.realize hs hf hx) hΦ (hP.combine hf) hs hL hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end


-- RootActions
section





/-!
# Logarithms on the two integral systems of roots
We prove the product formula to arbitrary finite order. Divided
powers and separatedness give linearity on the p-adic integers.
The equivariant period formulas follow from the actions on roots.
-/


noncomputable section
namespace BUFM.Periods.Truncated
open Polynomial
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
variable {A : Type u} [CommRing A] {d : ℕ → A}

/-- Polynomial truncation of minus the logarithm of 1 minus U. -/
def harmonic (d : ℕ → A) (n : ℕ) (U : A[X]) : A[X] :=
  ∑ i ∈ Finset.range n, C (d (i+1)) * U^(i+1)

theorem derivative_harmonic (hd : ∀ i : ℕ, d (i+1) * ((i+1:ℕ):A) = 1)
    (n : ℕ) (U : A[X]) :
    (1-U) * derivative (harmonic d n U) = (1-U^n) * derivative U := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    have h : harmonic d (n+1) U = harmonic d n U + C (d (n+1)) * U^(n+1) :=
      Finset.sum_range_succ _ n
    rw [h,map_add,derivative_C_mul,derivative_pow,Nat.add_sub_cancel,
      ← mul_assoc,← mul_assoc,← map_mul,hd,map_one,one_mul,mul_add,ih,pow_succ]
    ring

theorem harmonic_zero (n : ℕ) {U : A[X]} (h : U.eval 0 = 0) :
    (harmonic d n U).eval 0 = 0 := by
  unfold harmonic
  rw [eval_finset_sum]
  exact Finset.sum_eq_zero (fun i _ ↦ by rw [eval_mul,eval_pow,h,zero_pow (Nat.succ_ne_zero i),mul_zero])

end BUFM.Periods.Truncated

end


noncomputable section
namespace BUFM.Periods.Truncated
open Polynomial
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
variable {A : Type u} [CommRing A] {d : ℕ → A}

theorem integral_order (hd : ∀ i : ℕ, d (i+1) * ((i+1:ℕ):A) = 1)
    {U : A[X]} {n : ℕ} (h : X^n ∣ derivative U) (hu : U.eval 0 = 0) :
    X^(n+1) ∣ U := by
  rw [X_pow_dvd_iff] at h ⊢
  rintro (_|i) hi
  · simpa only [coeff_zero_eq_eval_zero] using hu
  have hh := h i (Nat.lt_of_succ_lt_succ hi)
  rw [coeff_derivative,← Nat.cast_succ] at hh
  calc
    U.coeff (i+1) = U.coeff (i+1) * (d (i+1) * ((i+1:ℕ):A)) := by rw [hd,mul_one]
    _ = d (i+1) * (U.coeff (i+1) * ((i+1:ℕ):A)) := by ring
    _ = 0 := by rw [hh,mul_zero]

theorem coprime_one_sub {U : A[X]} (h : X ∣ U) : IsCoprime X (1-U) := by
  obtain ⟨V,rfl⟩ := h
  exact ⟨V,1,by ring⟩

end BUFM.Periods.Truncated

end


noncomputable section
namespace BUFM.Periods.Truncated
open Polynomial
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
variable {A : Type u} [CommRing A] {d : ℕ → A}

/-- The truncation law holds before evaluating the variable. In
particular it does not require a topology on the coefficient ring. -/
theorem product (hd : ∀ i : ℕ, d (i+1) * ((i+1:ℕ):A) = 1)
    (n : ℕ) (U V : A[X]) (hu : X ∣ U) (hv : X ∣ V) :
    X^(n+1) ∣ harmonic d n (U+V-U*V) - harmonic d n U - harmonic d n V := by
  let W := U+V-U*V
  have hw : X ∣ W := dvd_sub (dvd_add hu hv) (dvd_mul_of_dvd_left hu V)
  have he {R : A[X]} (h : X ∣ R) : R.eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero]
    exact X_dvd_iff.mp h
  apply integral_order hd
  · apply (coprime_one_sub hw).pow_left.dvd_of_dvd_mul_left
    rw [map_sub,map_sub]
    have heq : (1-W) *
        (derivative (harmonic d n W) - derivative (harmonic d n U) -
          derivative (harmonic d n V)) =
        (1-V) * (U^n * derivative U) + (1-U) * (V^n * derivative V) -
          W^n * derivative W := by
      have h' : derivative W = (1-V)*derivative U + (1-U)*derivative V := by
        unfold W
        rw [map_sub,map_add,derivative_mul]
        ring
      have hh : 1-W = (1-U)*(1-V) := by unfold W; ring
      rw [mul_sub,mul_sub,derivative_harmonic hd,hh,
        mul_right_comm (1-U) (1-V),mul_assoc (1-U) (1-V),
        derivative_harmonic hd,derivative_harmonic hd,h']
      ring
    rw [heq]
    exact dvd_sub (dvd_add
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hu n) _) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hv n) _) _))
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hw n) _)
  · rw [eval_sub,eval_sub,harmonic_zero _ (he hw),harmonic_zero _ (he hu),
      harmonic_zero _ (he hv),sub_zero,sub_zero]

end BUFM.Periods.Truncated

end


noncomputable section
namespace BUFM.Periods.Truncated
open Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 4400000
variable {E : Type u} [Field E] [CharZero E] {D : Subring E} {β x y a b : E}

def jet (n : ℕ) (u : E) := ∑ i ∈ Finset.range n, u^i / (i:E)

def denominators (D : Subring E) : Prop := ∀ i : ℕ, (i:E)⁻¹ ∈ D

def inverse (h : denominators D) (i : ℕ) : D := ⟨_,h i⟩

theorem inverse_succ (h : denominators D) (i : ℕ) :
    inverse h (i+1) * ((i+1:ℕ):D) = 1 := by
  apply Subtype.ext
  rw [Subring.coe_mul,Subring.coe_natCast]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))

omit [CharZero E] in
theorem evaluation (h : denominators D) (n : ℕ) (U : D[X]) (t : D) :
    ((harmonic (inverse h) n U).eval t).val = jet (n+1) (U.eval t).val := by
  unfold harmonic jet
  rw [eval_finset_sum,Finset.sum_range_succ',show (U.eval t).val^0/(↑(0:ℕ):E) = 0 by simp,
    add_zero,← D.subtype_apply,map_sum]
  simp only [eval_mul,eval_C,eval_pow,Subring.subtype_apply,Subring.coe_mul,Subring.coe_pow,
    div_eq_mul_inv,inverse,mul_comm]

end BUFM.Periods.Truncated

end


noncomputable section
namespace BUFM.Periods.Truncated
open Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 4400000
variable {E : Type u} [Field E] [CharZero E] {D : Subring E} {β x y a b : E}

theorem combine (h : denominators D) (ht : β ∈ D) (n : ℕ)
    (ha : ∃ u ∈ D, a = β*u) (hb : ∃ v ∈ D, b = β*v) :
    ∃ z ∈ D, jet n (a+b-a*b) - jet n a - jet n b = β^n*z := by
  cases n with
  | zero => exact ⟨0,D.zero_mem,by simp [jet]⟩
  | succ n =>
    obtain ⟨u,hu,rfl⟩ := ha
    obtain ⟨v,hv,rfl⟩ := hb
    let U := X * C (⟨u,hu⟩ : D)
    let V := X * C (⟨v,hv⟩ : D)
    let t : D := ⟨β,ht⟩
    obtain ⟨R,hR⟩ := product (inverse_succ h) n U V (dvd_mul_right _ _) (dvd_mul_right _ _)
    have he := congrArg (fun F : D[X] ↦ (F.eval t).val) hR
    dsimp only at he
    rw [eval_sub,eval_sub,← D.subtype_apply,map_sub,map_sub] at he
    simp only [Subring.subtype_apply] at he
    rw [evaluation,evaluation,evaluation] at he
    refine ⟨_,(R.eval t).property,?_⟩
    simp only [U,V,t,eval_sub,eval_add,eval_mul,eval_X,eval_C,eval_pow,Subring.coe_pow,Subring.coe_mul] at he
    exact he

end BUFM.Periods.Truncated

end


noncomputable section
namespace BUFM.Periods.Truncated
open Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 4400000
variable {E : Type u} [Field E] [CharZero E] {D : Subring E} {β x y a b : E}

/-- Logarithm of a unit congruent to one, expressed relative to
a fixed parameter throughout the calculation. -/
def satisfies (D : Subring E) (β y x : E) : Prop :=
  ∀ n : ℕ, ∃ z ∈ D, x + jet n (1-y) = β^n*z

def neighbourhood (D : Subring E) (β y : E) : Prop :=
  ∃ z ∈ D, 1-y = β*z

theorem satisfies.mul (h : denominators D) (ht : β ∈ D)
    (ha : neighbourhood D β a) (hb : neighbourhood D β b)
    (hx : satisfies D β a x) (hy : satisfies D β b y) :
    satisfies D β (a*b) (x+y) := by
  intro n
  obtain ⟨z,hz,he⟩ := combine h ht n ha hb
  rw [show 1-a+(1-b)-(1-a)*(1-b) = 1-a*b by ring] at he
  obtain ⟨u,hu,hx'⟩ := hx n
  obtain ⟨v,hv,hy'⟩ := hy n
  exact ⟨_,D.add_mem hz (D.add_mem hu hv),by linear_combination he + hx' + hy'⟩

omit [CharZero E] in
theorem satisfies.unique (sep : ∀ u : E, (∀ n : ℕ, ∃ z ∈ D, u = β^n*z) → u = 0)
    (hx : satisfies D β a x) (hy : satisfies D β a y) : x = y := by
  apply sub_eq_zero.mp
  apply sep
  intro n
  obtain ⟨u,hu,he⟩ := hx n
  obtain ⟨v,hv,hf⟩ := hy n
  exact ⟨_,D.sub_mem hu hv,by linear_combination he - hf⟩

end BUFM.Periods.Truncated

end


noncomputable section
namespace BUFM.Periods.Truncated
open Polynomial
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
variable {A : Type u} [CommRing A] {d : ℕ → A}

/-- Convergence in the algebraic completion only. -/
theorem series_limit (t : A) [IsPrecomplete (Ideal.span {t}) A] (u : A) (f : ℕ → A) :
    ∃ x : A, ∀ n : ℕ, ∃ z : A,
      x + ∑ i ∈ Finset.range n, (t*u)^i * f i = t^n * z := by
  let I := Ideal.span {t}
  let F (i : ℕ) := (t*u)^i * f i
  let s (n : ℕ) := -(∑ i ∈ Finset.range n, F i)
  have hc : ∀ {m n : ℕ}, m ≤ n → s m ≡ s n [SMOD I^m • (⊤ : Ideal A)] := by
    intro m n mn
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le mn
    rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top]
    unfold s
    rw [Finset.sum_range_add,sub_neg_eq_add,neg_add_cancel_left]
    apply Ideal.sum_mem
    intro i _
    rw [show F (m+i) = (t*u)^m * ((t*u)^i * f (m+i)) by
      unfold F;rw [pow_add,mul_assoc]]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (I.mul_mem_right _ (Ideal.subset_span rfl)) m)
  obtain ⟨x,hx⟩ := (inferInstance : IsPrecomplete I A).prec hc
  refine ⟨x,fun n ↦ ?_⟩
  have h := (hx n).symm
  rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top] at h
  unfold I s at h
  rw [sub_neg_eq_add,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
  exact h

end BUFM.Periods.Truncated

end


noncomputable section
namespace BUFM.Periods.Truncated
open Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 4400000
variable {E : Type u} [Field E] [CharZero E] {D : Subring E} {β x y a b : E}

omit [CharZero E] in
theorem exists_log (h : denominators D) (t : D)
    [IsPrecomplete (Ideal.span {t}) D] (ha : neighbourhood D t.val a) :
    ∃ x : E, satisfies D t.val a x := by
  obtain ⟨u,hu,he⟩ := ha
  obtain ⟨y,hy⟩ := series_limit t ⟨u,hu⟩ (inverse h)
  refine ⟨y.val,fun n ↦ ?_⟩
  obtain ⟨z,hz⟩ := hy n
  refine ⟨z,z.property,?_⟩
  have he' := congrArg D.subtype hz
  rw [map_add,map_sum,map_mul,map_pow] at he'
  simp only [map_mul,map_pow,Subring.subtype_apply,inverse] at he'
  simp only [jet,he,div_eq_mul_inv]
  exact he'

omit [CharZero E] in
theorem satisfies.transport (g : E →+* E) (hD : ∀ y ∈ D, g y ∈ D)
    (hβ : ∃ u ∈ D, g β = β*u) (hx : satisfies D β a x) :
    satisfies D β (g a) (g x) := by
  obtain ⟨u,hu,he⟩ := hβ
  intro n
  obtain ⟨v,hv,hv'⟩ := hx n
  refine ⟨_,D.mul_mem (D.pow_mem hu n) (hD v hv),?_⟩
  have h := congrArg g hv'
  simp only [jet,map_add,map_sum,map_div₀,map_natCast,map_pow,map_mul,he,map_one,map_sub,
    mul_pow,mul_assoc] at h
  exact h

end BUFM.Periods.Truncated

end


noncomputable section
namespace BUFM.Periods.Truncated
open Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 4400000
variable {E : Type u} [Field E] [CharZero E] {D : Subring E} {β x y a b : E}

open BUFM.Periods.LogSeries
variable {p : ℕ} {W : Subring E} 

/-- The logarithm of a unit in the integral residue kernel has divided
power expansions to every finite order. -/
theorem satisfies.divided (hp : p.Prime) (hinv : (p:E)⁻¹ ∈ D)
    (ha : ∃ u ∈ W, 1-a = (p:E)*β*u) (hx : satisfies D β a x) :
    Digits.divided W D ((p:E)*β) x := by
  obtain ⟨u,hu,he⟩ := ha
  let f (i : ℕ) := if i = 0 then (0:E) else -((i-1).factorial:E) * u^i
  have hm (i : ℕ) :
      f i * (((p:E)*β)^i / (i.factorial:E)) = - ((1-a)^i / (i:E)) := by
    cases i with
    | zero => simp [f]
    | succ i =>
      have h2 : (i.factorial:E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [f,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,he,Nat.factorial_succ,
        Nat.cast_mul,mul_pow]
      rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]
      linear_combination 
        - (u^(i+1) * (p:E)^(i+1) * β^(i+1) * (↑(i+1:ℕ):E)⁻¹) *
          mul_inv_cancel₀ h2
  constructor
  · obtain ⟨z,hz,h⟩ := hx 0
    simp only [jet,Finset.range_zero,Finset.sum_empty,add_zero,pow_zero,one_mul] at h
    exact h.symm ▸ hz
  · intro n
    obtain ⟨z,hz,h⟩ := hx n
    refine ⟨f,?_,_,D.mul_mem (D.pow_mem hinv n) hz,?_⟩
    · intro i _
      unfold f
      split
      · exact W.zero_mem
      · exact W.mul_mem (W.neg_mem (natCast_mem W _)) (W.pow_mem hu _)
    simp_rw [hm]
    rw [Finset.sum_neg_distrib,mul_pow,← mul_assoc,mul_right_comm _ (β^n),
      ← mul_pow,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero),one_pow,one_mul]
    unfold jet at h
    linear_combination h

end BUFM.Periods.Truncated

end


noncomputable section
namespace BUFM.Periods.Truncated
open Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 4400000
variable {E : Type u} [Field E] [CharZero E] {D : Subring E} {β x y a b : E}

open BUFM.Periods.LogSeries
variable {p : ℕ} {W : Subring E} 
variable [Fact p.Prime] {σ : ℤ_[p] →+* E}

/-- An additive map to the separated subring is linear over the
p-adic integers once scalar multiplication preserves that subring. -/
theorem scalar_extension {S : Subring E} (H : LogSeries.Coefficients p β S D)
    (hσ : ∀ u, σ u ∈ S) (f : ℤ_[p] →+ E) (h : ∀ u, f u ∈ S)
    (u : ℤ_[p]) : f u = σ u * f 1 := by
  apply sub_eq_zero.mp
  apply H.totally_separated
  intro n
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n u)
  have hu : u = (p:ℤ_[p])^n * v + u.appr n := (sub_eq_iff_eq_add).mp hv
  have hnat (a : ℕ) (z : ℤ_[p]) : f (a * z) = (a:E) * f z := by
    rw [← nsmul_eq_mul, map_nsmul,nsmul_eq_mul]
  have he : f u - σ u * f 1 = (p:E)^n * (f v - σ v * f 1) := by
    have hh : f ((p:ℤ_[p])^n * v) = (p:E)^n * f v := by
      simpa only [Nat.cast_pow] using hnat (p^n) v
    have hc : f (u.appr n) = (u.appr n:E) * f 1 := by
      simpa only [mul_one] using hnat (u.appr n) 1
    rw [hu,map_add,hh,hc,map_add,map_mul,map_pow,map_natCast,map_natCast]
    ring
  rw [he,mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))]
  exact S.sub_mem (h _) (S.mul_mem (hσ v) (h _))

end BUFM.Periods.Truncated

end


noncomputable section
namespace BUFM.Periods.Truncated
open Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 4400000
variable {E : Type u} [Field E] [CharZero E] {D : Subring E} {β x y a b : E}

open BUFM.Periods.LogSeries
variable {p : ℕ} {W : Subring E} 
variable [Fact p.Prime] {σ : ℤ_[p] →+* E}

/-- The Teichmüller elements associated to a compatible system and
its powers, formulated before applying a logarithm. -/
structure System (p : ℕ) [Fact p.Prime] (W : Subring E) (β : E) where
  e : ℤ_[p] → E
  add : ∀ u v, e (u+v) = e u * e v
  near : ∀ u, ∃ c ∈ W, 1-e u = (p:E)*β*c

namespace System
variable (T : System p W β)

omit [CharZero E] in
theorem near_one (H : Digits p β W D) (u : ℤ_[p]) : neighbourhood D β (T.e u) := by
  obtain ⟨c,hc,he⟩ := T.near u
  exact ⟨_,D.mul_mem (natCast_mem D p) (H.sub hc),by rw [he]; ring⟩

theorem multiples (H : Digits p β W D) (hσ : ∀ u, σ u ∈ W)
    (h : denominators D) (t : D) [IsPrecomplete (Ideal.span {t}) D] (ht : t.val = β)
    (h1 : satisfies D β (T.e 1) x) (u : ℤ_[p]) :
    satisfies D β (T.e u) (σ u * x) := by
  subst β
  choose f hf using fun z ↦ exists_log h t (T.near_one H z)
  let F : ℤ_[p] →+ E := AddMonoidHom.mk' f (by
    intro y z
    apply satisfies.unique H.intersection (hf (y+z))
    rw [T.add]
    exact satisfies.mul h H.parameter (T.near_one H _) (T.near_one H _) (hf y) (hf z))
  have hw : W ≤ H.ring := (generators W t.val).1.trans (contains _ _)
  have hF (z) : F z ∈ H.ring :=
    H.has_jets Fact.out ((hf z).divided Fact.out H.inverse (T.near z))
  have hf1 : F 1 = x := satisfies.unique H.intersection (hf 1) h1
  rw [← hf1,← scalar_extension H.valid (fun z ↦ hw (hσ z)) F hF u]
  exact hf u
end System

end BUFM.Periods.Truncated

end


noncomputable section
namespace BUFM.Periods.Truncated
open Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 4400000
variable {E : Type u} [Field E] [CharZero E] {D : Subring E} {β x y a b : E}

open BUFM.Periods.LogSeries
variable {p : ℕ} {W : Subring E} 
variable [Fact p.Prime] {σ : ℤ_[p] →+* E}

namespace System
variable (T : System p W β)

omit [CharZero E] in
theorem displaced (H : Digits p β W D)
    (g : E →+* E) (u : ℤ_[p]) (hu : g (1-β) = T.e u * (1-β)) :
    ∃ a ∈ D, g β = β * a := by
  obtain ⟨a,ha,he⟩ := T.near_one H u
  rw [map_sub,map_one] at hu
  refine ⟨_,D.add_mem ha (D.sub_mem D.one_mem (D.mul_mem H.parameter ha)),?_⟩
  linear_combination -(hu) + (1-β)*he

/-- Galois action on both logarithms from its action on the two
systems of roots. -/
theorem actions (H : Digits p β W D) (hσ : ∀ u, σ u ∈ W)
    (h : denominators D) (t : D) [IsPrecomplete (Ideal.span {t}) D] (ht : t.val = β)
    (h1 : satisfies D β (T.e 1) x) (hy : expansion D β y)
    (g : E →+* E) (hg : ∀ a ∈ D, g a ∈ D)
    (u v : ℤ_[p]) (hu : g (1-β) = T.e u * (1-β)) (hv : g (T.e 1) = T.e v) :
    g x = σ v * x ∧ g y = y + σ u * x := by
  have hb := T.displaced H g u hu
  have he : satisfies D β (1-β) y := by
    intro n
    rw [sub_sub_cancel]
    exact hy n
  have hgx := h1.transport g hg hb
  have hgy := he.transport g hg hb
  rw [hv] at hgx
  rw [hu] at hgy
  constructor
  · exact hgx.unique H.intersection (T.multiples H hσ h t ht h1 v)
  · rw [add_comm]
    exact hgy.unique H.intersection
      (satisfies.mul h H.parameter (T.near_one H _) ⟨_,D.one_mem,by ring⟩
        (T.multiples H hσ h t ht h1 u) he)
end System

end BUFM.Periods.Truncated

end


noncomputable section
namespace BUFM.Periods.Truncated
open Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 4400000
variable {E : Type u} [Field E] [CharZero E] {D : Subring E} {β x y a b : E}

open BUFM.Periods.LogSeries
variable {p : ℕ} {W : Subring E} 
variable [Fact p.Prime] {σ : ℤ_[p] →+* E}

omit [CharZero E] in
theorem inverse_away (hσ : ∀ u, σ u ∈ W) (a : ℕ) (ha : ¬p ∣ a) :
    (a:E)⁻¹ ∈ W := by
  have hp : IsUnit (a:ℤ_[p]) := by
    rw [PadicInt.isUnit_iff,PadicInt.norm_def,PadicInt.coe_natCast,
      ← Rat.cast_natCast a,padicNormE.eq_padicNorm,(padicNorm.nat_eq_one_iff a).mpr ha,Rat.cast_one]
  obtain ⟨x,hx⟩ := hp.exists_left_inv
  rw [← map_natCast σ a,inv_eq_of_mul_eq_one_left (show σ x * σ (a:ℤ_[p]) = 1 by
    rw [← map_mul,hx,map_one])]
  exact hσ x

omit [CharZero E] in
theorem all_inverses (H : Digits p β W D) : denominators D := by
  intro i
  by_cases hi : i = 0
  · rw [hi,Nat.cast_zero,inv_zero]
    exact D.zero_mem
  obtain ⟨j,b,hb,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi p (Fact.out : p.Prime).ne_one
  rw [Nat.cast_mul,Nat.cast_pow,mul_inv,← inv_pow]
  exact D.mul_mem (D.pow_mem H.inverse _) (H.sub (H.away _ hb))

end BUFM.Periods.Truncated

end


noncomputable section
namespace BUFM.Periods.Truncated
open Polynomial
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
variable {A : Type u} [CommRing A] {d : ℕ → A}
open IsLocalRing
variable [IsDomain A] [IsLocalRing A] {C₀ : Type v} [Field C₀] {θ : A →+* C₀}

omit [IsDomain A] in
theorem detect_unit (h : RingHom.ker θ = maximalIdeal A) {a : A} (ha : θ a ≠ 0) :
    IsUnit a := by
  by_contra hn
  have hm : a ∈ maximalIdeal A := (mem_maximalIdeal a).mpr hn
  rw [← h] at hm
  exact ha (RingHom.mem_ker.mp hm)

/-- The first two terms of the logarithm detect a uniformizer. The
only input about the cyclotomic polynomial is divisibility by its
value at a chosen p-th root. -/
theorem cyclotomic_parameter (h : RingHom.ker θ = maximalIdeal A)
    {p : ℕ} {t b r : A} (hb : b ≠ 0) (hp : IsUnit (p:A))
    (hθ : θ b = 0) (hr : θ r ≠ 1) (h₁ : b ∣ r^p-1)
    (h₂ : (∑ i ∈ Finset.range p, r^i) ∣ (p:A)*b)
    (h₃ : b^2 ∣ t-(r^p-1)) :
    Ideal.span {t} = Ideal.span {b} := by
  have hr' : IsUnit (r-1) :=
    detect_unit h (by rw [map_sub,map_one]; exact sub_ne_zero.mpr hr)
  have ht : r^p-1 ∣ b := by
    rw [← mul_geom_sum]
    have hu' : r-1 ∣ 1 := hr'.dvd
    simpa only [one_mul] using mul_dvd_mul hu' (hp.dvd_mul_left.mp h₂)
  obtain ⟨a,ha⟩ := h₁
  have hu : IsUnit a := by
    obtain ⟨z,hz⟩ := ht
    exact isUnit_of_dvd_one ⟨z,mul_left_cancel₀ hb (by rw [mul_one,← mul_assoc,← ha]; exact hz)⟩
  obtain ⟨z,hz⟩ := h₃
  have hq : t = b*(a+b*z) := by rw [(sub_eq_iff_eq_add.mp hz),ha]; ring
  rw [hq]
  apply Ideal.span_singleton_mul_right_unit
  apply detect_unit h
  rw [map_add,map_mul,hθ,zero_mul,add_zero]
  exact (hu.map θ).ne_zero

end BUFM.Periods.Truncated

end


noncomputable section
namespace BUFM.Periods.Truncated
open Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 4400000
variable {E : Type u} [Field E] [CharZero E] {D : Subring E} {β x y a b : E}

open BUFM.Periods.LogSeries
variable {p : ℕ} {W : Subring E} 
variable [Fact p.Prime] {σ : ℤ_[p] →+* E}
open IsLocalRing
variable {C₀ : Type*} [Field C₀] {θ : D →+* C₀}

omit [CharZero E] in
theorem satisfies.nonnegative (hx : satisfies D β a x) : x ∈ D := by
  obtain ⟨z,hz,he⟩ := hx 0
  simp [jet] at he
  exact he.symm ▸ hz

omit [CharZero E] in
theorem satisfies.initial_term (t r : D) (n : ℕ) (hx : satisfies D t.val (r.val ^ n) x) :
    t^2 ∣ (⟨x,hx.nonnegative⟩ : D) - (r^n-1) := by
  obtain ⟨z,hz,he⟩ := hx 2
  simp only [jet,Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_zero,div_zero,
    add_zero,Nat.cast_one,div_one,pow_one,zero_add] at he
  refine ⟨⟨z,hz⟩,Subtype.ext ?_⟩
  change x - (r.val^n-1) = t.val^2*z
  linear_combination he

end BUFM.Periods.Truncated

end


noncomputable section
namespace BUFM.Periods.Truncated
open Polynomial
open scoped Classical
universe u
set_option maxHeartbeats 4400000
variable {E : Type u} [Field E] [CharZero E] {D : Subring E} {β x y a b : E}

open BUFM.Periods.LogSeries
variable {p : ℕ} {W : Subring E} 
variable [Fact p.Prime] {σ : ℤ_[p] →+* E}
open IsLocalRing
variable {C₀ : Type*} [Field C₀] {θ : D →+* C₀}

theorem System.parameter [IsLocalRing D] {t : D} (T : System p W t.val)
    (H : Digits p t.val W D) (h : RingHom.ker θ = maximalIdeal D)
    (hθ : θ t = 0) (r : D) (hr : θ r ≠ 1) (he : r.val^p = T.e 1)
    (hv : (∑ i ∈ Finset.range p, r^i) ∣ (p:D)*t)
    (hx : satisfies D t.val (T.e 1) x) :
    Ideal.span {(⟨x,hx.nonnegative⟩:D)} = Ideal.span {t} := by
  have hu : IsUnit (p:D) := by
    apply isUnit_of_dvd_one
    refine ⟨⟨_,H.inverse⟩,Subtype.ext ?_⟩
    rw [Subring.coe_one,Subring.coe_mul,Subring.coe_natCast]
    exact (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).symm
  have ht : t ≠ 0 := fun h₀ ↦ H.nonzero (congrArg Subtype.val h₀)
  have hd : t ∣ r^p-1 := by
    obtain ⟨z,hz,hz'⟩ := T.near_one H 1
    refine ⟨-⟨z,hz⟩,Subtype.ext ?_⟩
    change r.val^p-1 = t.val * -z
    rw [he]
    linear_combination -hz'
  refine cyclotomic_parameter h ht hu hθ hr hd hv ?_
  have h' : satisfies D t.val (r.val^p) x := by rwa [he]
  exact h'.initial_term t r p

end BUFM.Periods.Truncated

end


end
