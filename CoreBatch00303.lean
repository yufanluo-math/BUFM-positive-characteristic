import CoreBatch00290
import CoreBatch00293
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import BUFM.CurvePoint
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import CoreBatch00258
import CoreBatch00118
import BUFM.SameRealization
import CoreBatch00284
import CoreBatch00268


-- Positive.ComparisonField
section





/-! # A common field for the spectral and integral realizations -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient
open IsLocalRing IsDiscreteValuationRing
universe u v w
set_option maxHeartbeats 1200000

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] {π : R}
    {a : ResidueField R → R} {d e : ℕ → ResidueField R}

variable {E : Type u} [Field E] [Algebra R E]

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]

abbrev Closure (R : Type u) [CommRing R] [IsDomain R] := AlgebraicClosure (FractionRing R)

structure Comparison where
  A : ValuationSubring (Closure R)
  bounded : ∀ x, algebraMap R (Closure R) x ∈ A.toSubring
  loc : IsLocalHom ((algebraMap R (Closure R)).codRestrict A.toSubring bounded)
  j : ℂ ≃+* Closure R

omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] in
theorem closure_algebraic : Algebra.IsAlgebraic R (Closure R) :=
  (IsFractionRing.comap_isAlgebraic_iff (K:=FractionRing R)).mpr inferInstance

omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] in
theorem closure_injective : Function.Injective (algebraMap R (Closure R)) :=
  (algebraMap (FractionRing R) (Closure R)).injective.comp (IsFractionRing.injective R _)

theorem comparison_exists : Nonempty (Comparison R) := by
  haveI := closure_algebraic R
  obtain ⟨j⟩ := complex (closure_injective R)
  obtain ⟨A,h,hl⟩ := exists_factor_valuationRing (algebraMap R (Closure R))
  exact ⟨A,h,hl,j⟩

variable {R}

omit [CharZero R] in
theorem Comparison.topology (C : Comparison R) :
    letI := Valued.mk' C.A.valuation
    letI := TopologicalSpace.induced (algebraMap R (Closure R)) inferInstance
    CompactSpace R ∧ T2Space R ∧ IsTopologicalRing R ∧ Continuous (algebraMap R (Closure R)) := by
  haveI := closure_algebraic R
  letI := Valued.mk' C.A.valuation
  exact induced (closure_injective R) (compact_range C.loc)

end BUFM.PositiveBG.Coefficient

end
end


-- Positive.UnramifiedCoefficientRing
section





/-! # A characteristic-zero complete discrete valuation ring at any auxiliary prime -/
noncomputable section
namespace BUFM.PositiveBG
open IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace SinglePlace.BaseChange
variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [Finite k] [CharP k p]
open WittVector
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 55000


omit [Finite k] in
theorem witt_zero : CharZero (WittVector p k) := by
  obtain ⟨m,hm⟩ := CharP.exists (WittVector p k)
  by_cases he : m=0
  · subst m
    exact CharP.charP_to_charZero _
  have h := CharP.of_ringHom_of_ne_zero (constantCoeff : WittVector p k →+* k) m he
  have hp : p=m := CharP.eq k inferInstance h
  apply (p_nonzero p k (by simpa only [← hp] using CharP.cast_eq_zero (WittVector p k) m)).elim

theorem witt_ring (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [Finite k] [CharP k p] :
    ∃ V : Curves.Valuation.{u} p, CharZero V.D := by
  let R := WittVector p k
  haveI : IsDiscreteValuationRing R := WittVector.isDiscreteValuationRing
  haveI : IsAdicComplete (maximalIdeal R) R := by
    rw [(WittVector.irreducible (k:=k) p).maximalIdeal_eq]
    exact WittVector.isAdicCompleteIdealSpanP
  let q : R →+* k := constantCoeff
  have hs : Function.Surjective q := fun a ↦ ⟨WittVector.mk p (fun _ ↦ a),rfl⟩
  have he := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective q hs)
  let j : ResidueField R →+* k := (RingHom.kerLift q).comp (Ideal.quotEquivOfEq he.symm).toRingHom
  haveI : Finite (ResidueField R) := Finite.of_injective j j.injective
  haveI : CharP (ResidueField R) p :=
    ⟨fun n ↦ by rw [← (map_eq_zero_iff _ j.injective),map_natCast,CharP.cast_eq_zero_iff k p]⟩
  exact ⟨⟨R⟩,witt_zero⟩
end SinglePlace.BaseChange
end BUFM.PositiveBG

end
end


-- Positive.RationalOrders
section



/-! # Rational orders on the divisible hull of a cyclic group of values -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace RationalOrder
variable {Γ : Type v} [LinearOrderedCommGroupWithZero Γ] {a x y : Γ} {s t : ℚ}
    {F : Type u} [Field F] {R : Type u} [CommRing R] [Algebra R F]
set_option maxHeartbeats 2000000

def HasOrder (a x : Γ) (s : ℚ) : Prop :=
  ∃ (m : ℤ) (n : ℕ), 0 < n ∧ x^n = a^m ∧ s = (m:ℚ) / n

theorem HasOrder.unique (hp : 0 < a) (ha : a < 1)
    (h : HasOrder a x s) (h' : HasOrder a x t) : s = t := by
  obtain ⟨m,n,hn,hx,rfl⟩ := h
  obtain ⟨k,l,hl,hy,rfl⟩ := h'
  have he : m * l = k * n := by
    apply zpow_right_injective₀ hp ha.ne
    change a ^ (m * (l:ℤ)) = a ^ (k * (n:ℤ))
    rw [zpow_mul,zpow_mul a k,zpow_natCast,zpow_natCast,← hx,← hy,← pow_mul,← pow_mul,mul_comm]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  exact_mod_cast he

theorem HasOrder.add (hp : a ≠ 0) (h : HasOrder a x s) (h' : HasOrder a y t) :
    HasOrder a (x*y) (s+t) := by
  obtain ⟨m,n,hn,hx,rfl⟩ := h
  obtain ⟨k,l,hl,hy,rfl⟩ := h'
  refine ⟨m*l+k*n,n*l,Nat.mul_pos hn hl,?_,?_⟩
  · rw [mul_pow,pow_mul,hx,zpow_add₀ hp,zpow_mul,zpow_mul a k,zpow_natCast,
      zpow_natCast,← hy,← pow_mul,mul_comm n]
  push_cast
  field_simp

theorem HasOrder.nonneg (hp : 0 < a) (ha : a < 1)
    (h : HasOrder a x s) (hx : x ≤ 1) : 0 ≤ s := by
  obtain ⟨m,n,hn,he,rfl⟩ := h
  have h₁ : 0 ≤ m := (zpow_le_one_iff_right_of_lt_one₀ hp ha).mp
    (he ▸ (pow_le_one₀ zero_le' hx : x^n ≤ 1))
  exact div_nonneg (by exact_mod_cast h₁) (by positivity)

theorem base (a : Γ) : HasOrder a a 1 :=
  ⟨1,1,by decide,by rw [pow_one,zpow_one],by norm_num⟩

end RationalOrder
end BUFM.PositiveBG.Coefficient

end
end


-- Positive.DominantTerms
section


/-! # Two terms of equal maximal value in a polynomial relation -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace RationalOrder
variable {Γ : Type v} [LinearOrderedCommGroupWithZero Γ] {a x y : Γ} {s t : ℚ}
    {F : Type u} [Field F] {R : Type u} [CommRing R] [Algebra R F]
set_option maxHeartbeats 2000000

variable (v : Valuation F Γ)

theorem two_terms {t : Finset ℕ} (f : ℕ → F) (ht : t.Nonempty)
    (hn : ∀ i ∈ t, f i ≠ 0) (he : ∑ i ∈ t, f i = 0) :
    ∃ i ∈ t, ∃ j ∈ t, i < j ∧ v (f i) = v (f j) := by
  obtain ⟨j,hj,hm⟩ := t.exists_max_image (fun i ↦ v (f i)) ht
  by_contra! h
  have h₀ : v (f j) ≠ 0 := mt v.zero_iff.mp (hn _ hj)
  refine h₀ ((v.map_sum_eq_of_lt (f:=f) hj h₀ ?_).symm.trans (by rw [he,map_zero]))
  intro i hi
  letI : DecidableEq ℕ := fun x y ↦ Classical.propDecidable (x=y)
  obtain ⟨hi,hij⟩ := Finset.mem_sdiff.mp hi
  refine lt_of_le_of_ne (hm i hi) ?_
  rcases lt_or_gt_of_ne (show i ≠ j from fun he ↦ hij (Finset.mem_singleton.mpr he)) with hi'|hi'
  · exact h i hi j hj hi'
  exact (h j hj i hi hi').symm

open Polynomial

theorem coefficients (hi : Function.Injective (algebraMap R F))
    {x : F} (hx : x ≠ 0) (ha : IsAlgebraic R x) :
    ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ ∃ i j : ℕ, i < j ∧
      v (algebraMap R F a) * v x ^ i = v (algebraMap R F b) * v x ^ j := by
  obtain ⟨f,hf,he⟩ := ha
  rw [aeval_def,eval₂_eq_sum,sum_def] at he
  obtain ⟨i,hi',j,hj,hij,heq⟩ := two_terms v
    (fun i ↦ algebraMap R F (f.coeff i) * x^i) (support_nonempty.mpr hf)
    (fun i h ↦ mul_ne_zero ((map_ne_zero_iff _ hi).mpr (mem_support_iff.mp h))
      (pow_ne_zero _ hx)) he
  rw [map_mul,map_mul,map_pow,map_pow] at heq
  exact ⟨_,_,mem_support_iff.mp hi',mem_support_iff.mp hj,i,j,hij,heq⟩

end RationalOrder
end BUFM.PositiveBG.Coefficient

end
end


-- Positive.OrdersFromAlgebraicity
section


/-! # Existence of normalized rational orders throughout an algebraic extension -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace RationalOrder
variable {Γ : Type v} [LinearOrderedCommGroupWithZero Γ] {a x y : Γ} {s t : ℚ}
    {F : Type u} [Field F] {R : Type u} [CommRing R] [Algebra R F]
set_option maxHeartbeats 2000000

theorem separate_powers {m l i j : ℕ} (ha : a ≠ 0) (hx : x ≠ 0) (hij : i < j)
    (h : a^m * x^i = a^l * x^j) :
    x^(j-i) = a^((m:ℤ)-l) := by
  apply mul_left_cancel₀ (pow_ne_zero i hx)
  apply mul_left_cancel₀ (pow_ne_zero l ha)
  rw [← pow_add,Nat.add_sub_of_le hij.le,← h,mul_left_comm (a^l),
    zpow_sub₀ ha,zpow_natCast,zpow_natCast,mul_div_cancel₀ _ (pow_ne_zero l ha),mul_comm]

theorem ratio_of_powers {i d : ℕ} {m : ℤ} (hi : 0 < i) (hd : 0 < d)
    (h : x^i = a^m) : ∃ s, HasOrder (a^d) x s := by
  refine ⟨_,m,i*d,Nat.mul_pos hi hd,?_,rfl⟩
  rw [pow_mul,h,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]

theorem order_algebraic (v : Valuation F Γ) (hi : Function.Injective (algebraMap R F))
    (ha : a ≠ 0) (h : ∀ x : R, x ≠ 0 → ∃ m : ℕ, v (algebraMap R F x) = a^m)
    {d : ℕ} (hd : 0 < d) {z : F} (hz : z ≠ 0) (hal : IsAlgebraic R z) :
    ∃ s, HasOrder (a^d) (v z) s := by
  obtain ⟨b,c,hb,hc,i,j,hij,he⟩ := coefficients v hi hz hal
  obtain ⟨m,hm⟩ := h b hb
  obtain ⟨l,hl⟩ := h c hc
  rw [hm,hl] at he
  exact ratio_of_powers (Nat.sub_pos_of_lt hij) hd
    (separate_powers ha (mt v.zero_iff.mp hz) hij he)

end RationalOrder
end BUFM.PositiveBG.Coefficient

end
end


-- Positive.ValueOnTheDVR
section


/-! # The chosen valuation on the comparison field above the coefficient DVR -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


open RationalOrder IsDiscreteValuationRing Jacquet
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {x y π : R} {q : ℕ}
namespace Comparison
variable (D : Comparison R)

abbrev incl := (algebraMap R (Closure R)).codRestrict D.A.toSubring D.bounded

omit [IsDiscreteValuationRing R] in
theorem smaller (h : ¬IsUnit x) : D.A.valuation (algebraMap R (Closure R) x) < 1 := by
  apply (D.A.valuation_lt_one_iff (D.incl x)).mp
  haveI : IsLocalHom D.incl := D.loc
  exact fun hu ↦ h (isUnit_of_map_unit D.incl x hu)

omit [IsDiscreteValuationRing R] in
theorem one_of_unit (h : IsUnit x) : D.A.valuation (algebraMap R (Closure R) x) = 1 :=
  (D.A.valuation_eq_one_iff (D.incl x)).mp (h.map D.incl)

omit [IsDiscreteValuationRing R] in
theorem positive (h : x ≠ 0) : 0 < D.A.valuation (algebraMap R (Closure R) x) :=
  zero_lt_iff.mpr (mt D.A.valuation.zero_iff.mp
    ((map_ne_zero_iff _ (closure_injective R)).mpr h))

theorem values (hπ : Irreducible π) (x : R) (hx : x ≠ 0) :
    ∃ m : ℕ, D.A.valuation (algebraMap R (Closure R) x) =
      D.A.valuation (algebraMap R (Closure R) π)^m := by
  obtain ⟨m,u,rfl⟩ := eq_unit_mul_pow_irreducible hx hπ
  exact ⟨m,by rw [map_mul,map_mul,D.one_of_unit u.isUnit,map_pow,map_pow,one_mul]⟩

theorem rational (hx : x ≠ 0) (hu : ¬IsUnit x) {z : Closure R} (hz : z ≠ 0) :
    ∃ s, HasOrder (D.A.valuation (algebraMap R (Closure R) x)) (D.A.valuation z) s := by
  obtain ⟨π,hπ⟩ := exists_irreducible R
  obtain ⟨m,hm⟩ := D.values hπ x hx
  have hp : 0 < m := by
    by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf,pow_zero] at hm
    exact (D.smaller hu).ne hm
  rw [hm]
  haveI := closure_algebraic R
  exact order_algebraic D.A.valuation (closure_injective R) (D.positive hπ.ne_zero).ne'
    (D.values hπ) hp hz (Algebra.IsAlgebraic.isAlgebraic z)

end Comparison
end BUFM.PositiveBG.Coefficient

end
end


-- Positive.ComparisonSlope
section


/-! # The rational slope normalized by the cardinality of the residue field -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


open RationalOrder IsDiscreteValuationRing Jacquet
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {x y π : R} {q : ℕ}
namespace Comparison
variable (D : Comparison R)

variable (hx : (q:R) ≠ 0) (hu : ¬IsUnit (q:R))

def reading (z : Closure R) : ℚ := by
  classical
  exact if hz : z = 0 then 0 else (D.rational hx hu hz).choose

include hx hu in
theorem reading_spec {z : Closure R} (hz : z ≠ 0) :
    HasOrder (D.A.valuation (q : Closure R)) (D.A.valuation z) (D.reading hx hu z) := by
  rw [reading,dif_neg hz,← map_natCast (algebraMap R (Closure R)) q]
  exact (D.rational hx hu hz).choose_spec

omit [IsDiscreteValuationRing R] in
include hx in
theorem qpos : 0 < D.A.valuation (q : Closure R) := by
  rw [← map_natCast (algebraMap R (Closure R)) q]
  exact D.positive hx

omit [IsDiscreteValuationRing R] in
include hu in
theorem qlt : D.A.valuation (q : Closure R) < 1 := by
  rw [← map_natCast (algebraMap R (Closure R)) q]
  exact D.smaller hu


def slope : Slope (Closure R) q where
  val := D.reading hx hu
  residue := by
    rw [← map_natCast (algebraMap R (Closure R)) q]
    exact (map_ne_zero_iff _ (closure_injective R)).mpr hx
  scale := by
    have h : (q:Closure R) ≠ 0 := mt D.A.valuation.zero_iff.mpr (D.qpos hx).ne'
    exact HasOrder.unique (D.qpos hx) (D.qlt hu) (D.reading_spec hx hu h) (RationalOrder.base _)
  product a b ha hb := by
    have h := (D.reading_spec hx hu ha).add (D.qpos hx).ne' (D.reading_spec hx hu hb)
    rw [← map_mul] at h
    exact HasOrder.unique (D.qpos hx) (D.qlt hu)
      (D.reading_spec hx hu (mul_ne_zero ha hb)) h

theorem above : (D.slope hx hu).AboveRing R := by
  refine ⟨D.A,D.bounded,fun z hz h ↦ ?_⟩
  exact HasOrder.nonneg (D.qpos hx) (D.qlt hu) (D.reading_spec hx hu hz)
    ((D.A.valuation_le_one_iff z).mpr h)

end Comparison
end BUFM.PositiveBG.Coefficient

end
end


-- Positive.AResidueMapOnTheIntegralClosure
section



/-! # A geometric residue homomorphism on the full integral closure -/
noncomputable section
namespace BUFM.PositiveBG.IntegralModels
open IsLocalRing Matrix Module
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 340000
variable {R E k G ι : Type u} [CommRing R] [IsLocalRing R] [Field E] [Algebra R E]
    [Field k] [Group G] [Fintype ι] [DecidableEq ι]

abbrev Integers (R E : Type u) [CommRing R] [Field E] [Algebra R E] :=
  integralClosure R E

def geometricMap (R : Type u) [CommRing R] [IsLocalRing R] :
    R →+* AlgebraicClosure (ResidueField R) :=
  (algebraMap _ _).comp (residue R)

def Extends (f : Integers R E →+* AlgebraicClosure (ResidueField R)) : Prop :=
  ∀ x : R, f (algebraMap R (Integers R E) x) = geometricMap R x

theorem residue_extension (R E : Type u) [CommRing R] [IsLocalRing R] [Field E] [Algebra R E]
    (hi : Function.Injective (algebraMap R E)) :
    ∃ f : Integers R E →+* AlgebraicClosure (ResidueField R), Extends f := by
  let A := Integers R E
  have he : Function.Injective (algebraMap R A) :=
    fun _ _ h ↦ hi (congrArg Subtype.val h)
  have h₀ : (⊥ : Ideal A).comap (algebraMap R A) ≤ maximalIdeal R := by
    intro x hx
    have h : x = 0 := he ((show algebraMap R A x = 0 from hx).trans (map_zero _).symm)
    rw [h]
    exact Ideal.zero_mem _
  haveI : Algebra.IsIntegral R A := ⟨fun x ↦ integralClosure.isIntegral x⟩
  obtain ⟨P,_,hp,h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ _ h₀
  letI : Algebra (ResidueField R) (A ⧸ P) :=
    Ideal.Quotient.algebraQuotientOfLEComap h.ge
  haveI : IsScalarTower R (ResidueField R) (A ⧸ P) :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  haveI : Algebra.IsIntegral (ResidueField R) (A ⧸ P) :=
    Algebra.IsIntegral.tower_top R
  let j : (A ⧸ P) →ₐ[ResidueField R] AlgebraicClosure (ResidueField R) := IsAlgClosed.lift
  exact ⟨j.toRingHom.comp (Ideal.Quotient.mk P),fun x ↦ j.commutes (residue R x)⟩

end BUFM.PositiveBG.IntegralModels

end
end


-- Positive.IntegralModelsOverTheAlgebraicExtension
section



/-! # All integral models inside the algebraic closure -/
noncomputable section
namespace BUFM.PositiveBG.IntegralModels
open IsLocalRing Matrix Module
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 340000
variable {R E k G ι : Type u} [CommRing R] [IsLocalRing R] [Field E] [Algebra R E]
    [Field k] [Group G] [Fintype ι] [DecidableEq ι]

variable {s : G →* GL ι R} {t : G →* GL ι E}

def Model (t : G →* GL ι E) (w : G →* GL ι (Integers R E)) : Prop :=
  ∃ X : GL ι E, ∀ g, X * t g * X⁻¹ =
    Matrix.GeneralLinearGroup.map (integralClosure R E).val.toRingHom (w g)

omit [IsLocalRing R] in
theorem extend_model (s : G →* GL ι R) (X : GL ι E)
    (h : ∀ g, X * t g * X⁻¹ = Matrix.GeneralLinearGroup.map (algebraMap R E) (s g)) :
    Model t ((Matrix.GeneralLinearGroup.map (algebraMap R (Integers R E))).comp s) := by
  refine ⟨X,fun g ↦ ?_⟩
  rw [h]
  apply Units.ext
  ext i j
  exact (Subalgebra.coe_algebraMap (integralClosure R E) _).symm

variable {A B : Type u} [CommRing A] [CommRing B]

theorem trace_map (f : A →+* B) (x : GL ι A) :
    (Matrix.GeneralLinearGroup.map f x).val.trace = f x.val.trace :=
  (AddMonoidHom.map_trace f x.val).symm

theorem trace_conjugate {X a b : GL ι A} (h : X * a * X⁻¹ = b) : b.val.trace = a.val.trace := by
  rw [← h]
  exact Matrix.trace_units_conj _ _

omit [IsLocalRing R] in
theorem Model.integral_trace {w : G →* GL ι (Integers R E)} (h : Model t w)
    {X : GL ι E} (hs : ∀ g, X * t g * X⁻¹ = Matrix.GeneralLinearGroup.map (algebraMap R E) (s g))
    (g : G) : (w g).val.trace = algebraMap R (Integers R E) (s g).val.trace := by
  obtain ⟨Y,hY⟩ := h
  have he := (trace_conjugate (hY g)).trans (trace_conjugate (hs g)).symm
  rw [trace_map,trace_map] at he
  exact Subtype.ext (he.trans (Subalgebra.coe_algebraMap (integralClosure R E) _).symm)

end BUFM.PositiveBG.IntegralModels

end
end


-- Positive.GeometricReductionOfEveryIntegralModel
section


/-! # The same absolutely irreducible reduction for every integral model -/
noncomputable section
namespace BUFM.PositiveBG.IntegralModels
open IsLocalRing Matrix Module
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 340000
variable {R E k G ι : Type u} [CommRing R] [IsLocalRing R] [Field E] [Algebra R E]
    [Field k] [Group G] [Fintype ι] [DecidableEq ι]

variable {s : G →* GL ι R} {t : G →* GL ι E}
    {r : G →* GL ι (AlgebraicClosure (ResidueField R))}
    {w : G →* GL ι (Integers R E)} {f : Integers R E →+* AlgebraicClosure (ResidueField R)}

theorem Model.residue_trace (hw : Model t w) (hf : Extends f)
    {X : GL ι E} (hs : ∀ g, X * t g * X⁻¹ = Matrix.GeneralLinearGroup.map (algebraMap R E) (s g))
    {T : GL ι (AlgebraicClosure (ResidueField R))}
    (ht : ∀ g, r g * T = T * Matrix.GeneralLinearGroup.map (geometricMap R) (s g))
    (g : G) : (Matrix.GeneralLinearGroup.map f (w g)).val.trace = (r g).val.trace := by
  have hh : T * Matrix.GeneralLinearGroup.map (geometricMap R) (s g) * T⁻¹ = r g :=
    mul_inv_eq_iff_eq_mul.mpr (ht g).symm
  rw [trace_map,hw.integral_trace hs,hf _,trace_conjugate hh,trace_map]

theorem Model.unique_reduction [Nonempty ι] (hw : Model t w) (hf : Extends f)
    (hr : SingleBlock.Simple r.range)
    {X : GL ι E} (hs : ∀ g, X * t g * X⁻¹ = Matrix.GeneralLinearGroup.map (algebraMap R E) (s g))
    {T : GL ι (AlgebraicClosure (ResidueField R))}
    (ht : ∀ g, r g * T = T * Matrix.GeneralLinearGroup.map (geometricMap R) (s g)) :
    ∃ Q : GL ι (AlgebraicClosure (ResidueField R)),
      ∀ g, r g * Q = Q * Matrix.GeneralLinearGroup.map f (w g) := by
  obtain ⟨Q,hQ⟩ := SingleBlock.same_realization
    (r:=(Matrix.GeneralLinearGroup.map f).comp w) Reduction.Density.image_spanning hr
    (hw.residue_trace hf hs ht)
  exact ⟨Q,fun g ↦ (mul_inv_eq_iff_eq_mul.mp (hQ g)).symm⟩

structure Residual (r : G →* GL ι (AlgebraicClosure (ResidueField R)))
    (t : G →* GL ι E) : Prop where
  lattice : ∃ w : G →* GL ι (Integers R E), Model t w
  reduction : ∃ f : Integers R E →+* AlgebraicClosure (ResidueField R), Extends f
  agrees : ∀ w : G →* GL ι (Integers R E), Model t w →
    ∀ f : Integers R E →+* AlgebraicClosure (ResidueField R), Extends f →
      ∃ Q : GL ι (AlgebraicClosure (ResidueField R)),
        ∀ g, r g * Q = Q * Matrix.GeneralLinearGroup.map f (w g)

theorem residual [Nonempty ι] (hi : Function.Injective (algebraMap R E))
    (hr : SingleBlock.Simple r.range)
    {X : GL ι E} (hs : ∀ g, X * t g * X⁻¹ = Matrix.GeneralLinearGroup.map (algebraMap R E) (s g))
    {T : GL ι (AlgebraicClosure (ResidueField R))}
    (ht : ∀ g, r g * T = T * Matrix.GeneralLinearGroup.map (geometricMap R) (s g)) :
    Residual r t :=
  ⟨⟨_,extend_model s X hs⟩,residue_extension R E hi,
    fun _ hw _ hf ↦ hw.unique_reduction hf hr hs ht⟩

end BUFM.PositiveBG.IntegralModels

end
end


-- Positive.MonicPolynomialsHaveRootsInTheFullIntegralClosure
section


/-! # Roots of monic polynomials in the full integral closure -/
noncomputable section
namespace BUFM.PositiveBG.IntegralModels
open IsLocalRing Polynomial
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 330000
variable {R E k : Type u} [CommRing R] [Field E] [Algebra R E] [IsAlgClosed E] [Field k]

theorem integral_root {p : (Integers R E)[X]} (h : p.Monic) (hd : p.natDegree ≠ 0) :
    ∃ a, p.IsRoot a := by
  let i := algebraMap (Integers R E) E
  have he : (p.map i).degree ≠ 0 := by
    rw [degree_eq_natDegree (h.map i).ne_zero,h.natDegree_map]
    exact_mod_cast hd
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (p.map i) he
  rw [Polynomial.IsRoot,eval_map] at hx
  have hi : IsIntegral (Integers R E) x := ⟨p,h,hx⟩
  let a : Integers R E := ⟨x,isIntegral_trans x hi⟩
  have hu : eval₂ i (i a) p = 0 := hx
  rw [eval₂_at_apply] at hu
  exact ⟨a,Subtype.val_injective (hu.trans (map_zero i).symm)⟩

omit [IsAlgClosed E] in
theorem one_if_constant {p : (Integers R E)[X]} (h : p.Monic) (hd : p.natDegree = 0) :
    p = 1 := by
  rw [eq_C_of_natDegree_eq_zero hd]
  rw [← hd, ← leadingCoeff, h, map_one]

end BUFM.PositiveBG.IntegralModels

end
end


-- Positive.EveryResidualRootOfAMonicPolynomialComesFromTheIntegralClosure
section


/-! # Lifting a specified residual root by separating all the factors -/
noncomputable section
namespace BUFM.PositiveBG.IntegralModels
open IsLocalRing Polynomial
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 330000
variable {R E k : Type u} [CommRing R] [Field E] [Algebra R E] [IsAlgClosed E] [Field k]

theorem in_image_of_monic (f : Integers R E →+* k) (x : k)
    (p : (Integers R E)[X]) (h : p.Monic) (hx : (p.map f).IsRoot x) :
    ∃ y, f y = x := by
  by_cases hd : p.natDegree = 0
  · rw [one_if_constant h hd,Polynomial.map_one,IsRoot,eval_one] at hx
    exact False.elim (one_ne_zero hx)
  obtain ⟨a,ha⟩ := integral_root h hd
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr ha
  have hm := (monic_X_sub_C a).of_mul_monic_left (hq ▸ h : ((X - C a)*q).Monic)
  rw [hq,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
    IsRoot,eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero] at hx
  rcases hx with h₁ | h₂
  · exact ⟨a,(sub_eq_zero.mp h₁).symm⟩
  exact in_image_of_monic f x q hm h₂
termination_by p.natDegree
decreasing_by
  rw [hq,natDegree_mul (monic_X_sub_C _).ne_zero hm.ne_zero,natDegree_X_sub_C]
  omega

end BUFM.PositiveBG.IntegralModels

end
end


-- Positive.TheResidueMapOfEveryGeometricLatticeIsOnto
section


/-! # Surjectivity of the reduction map to the geometric residue field -/
noncomputable section
namespace BUFM.PositiveBG.IntegralModels
open IsLocalRing Polynomial
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 330000
variable {R E k : Type u} [CommRing R] [Field E] [Algebra R E] [IsAlgClosed E] [Field k]

theorem Extends.onto [IsLocalRing R] {f : Integers R E →+* AlgebraicClosure (ResidueField R)}
    (h : Extends f) : Function.Surjective f := by
  intro x
  obtain ⟨p,hp,hx⟩ := Algebra.IsIntegral.isIntegral (R:=ResidueField R) x
  have hl : p ∈ lifts (residue R) := (mem_lifts _).mpr (Polynomial.map_surjective _ residue_surjective p)
  obtain ⟨q,hq,_,hm⟩ := lifts_and_natDegree_eq_and_monic hl hp
  apply in_image_of_monic f x (q.map (algebraMap R _)) (hm.map _)
  have he : f.comp (algebraMap R (Integers R E)) = geometricMap R := RingHom.ext h
  rw [Polynomial.map_map,he,geometricMap,← Polynomial.map_map,hq,IsRoot,eval_map]
  exact hx

end BUFM.PositiveBG.IntegralModels

end
end


-- Positive.SimpleOldWeil
section




/-! # Comparison for the old type on a single simple local subrepresentation -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

open Levels
variable {F V W : Type u} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F V}
    {R : ProductGroup L ι →* Module.End F W}
    {z : GroupOf (J × ι) (p^j) →* F} {v : V} {w : W}

variable {G : Type u} [Group G] {ρ : G →* Matrix ι ι F} {τ : G}
    {Z₀ : MarkedSet p J} {A : ResidueMaps Z₀ P L}
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 190000

open Adeles.CompactPoints Jacquet.UnitaryForm
variable {A₁ : Type u} {T₀ : CompactPoints A₁} {M₀ : Submodule F (A₁ → F)}
    {a : T₀.AutomorphicPart M₀} {q : Selector T₀.H (ProductGroup L ι)}
    {Q₁ : Submodule F M₀}
structure OldWeil {H₀ : Type u} [Group H₀] [TopologicalSpace H₀]
    (A : ResidueMaps Z₀ P L) (k : J)
    (m : localGL L ι k →* H₀) (r : localGL L ι k →* Module.End F W)
    (ρ : G →* Matrix ι ι F) (τ : G) where
  [zero : CharZero F]
  [top : TopologicalSpace (localGL L ι k)]
  [group : IsTopologicalGroup (localGL L ι k)]
  [ut : TopologicalSpace (L k).Fˣ]
  [ug : IsTopologicalGroup (L k).Fˣ]
  n : ℕ
  D : Frame (L k) ι n
  choice : (L k).residueUnits D.unit = A.unit k
  w₀ : F
  B : BorelModel (A.chars.levels ι) k D w₀
  support : D.PrincipalCriterion B.ord B.ne
  continuous : Continuous m
  Weil : Type u
  [gw : Group Weil]
  π : Weil →* G
  recip : Weil →* (L k).Fˣ
  tw : Weil →* F
  f : Weil
  u : Weil
  inertia : π u = τ
  uniformizer : recip f = (L k).uniformizer⁻¹
  value : recip u = (L k).unitEmbed D.unit
  unramified : tw u = 1
  comparison : ∀ ψ, D.PrincipalEmbedding B.ord B.ne r ψ →
    Nonempty (Monodromy.Data ρ π (fun i ↦ galoisCharacter B.ord B.ne recip tw n (ψ i)))



def InertiaOnSimple (A : ResidueMaps Z₀ P L) (k : J) (a : T₀.AutomorphicPart M₀)
    (q : Selector T₀.H (ProductGroup L ι)) (ρ : G →* Matrix ι ι F) (τ : G) : Prop :=
  ∀ D : Submodule F M₀, ∀ h : SimplePart (a.atPlace (q.inl.comp (enter L ι k))) D,
    Nonempty (OldWeil (W:=↥D) A k (q.inl.comp (enter L ι k)) h.2.1.subaction ρ τ)

omit [Fintype J] in
theorem InertiaOnSimple.recognize (h : InertiaOnSimple A k a q ρ τ)
    (b : SimplePart (a.atPlace (q.inl.comp (enter L ι k))) Q₁)
    (hf : Module.Finite F (FixSpace (F:=F) (V:=↥Q₁)
      (b.2.1.subaction.comp ((A.chars.levels ι).localLevel k).subtype))) :
    Nonempty (OldFactor (W:=↥M₀) A k (a.atPlace q.inl) ρ τ) := by
  obtain ⟨B⟩ := h Q₁ b
  letI := B.top
  letI := B.group
  letI := B.ut
  letI := B.ug
  obtain ⟨f,he,hs⟩ := (q.comp (single L ι k)).projections (R:=a.whole) (D:=Q₁)
    a.irreducible b
  have hi := on_subspace (a:=a) (m:=q.inl.comp (enter L ι k)) (k:=k) (L:=L) (ι:=ι) b B.continuous
  exact ⟨{ B with
    V := ↥Q₁
    r := b.2.1.subaction
    irr := hi
    adm := hf
    test := ⟨T₀.H,f,he,hs⟩ }⟩

end BUFM.Control.Panel

end
end


-- Positive.DoubleDepthSelector
section



/-! # The local kernel at double depth for the fixed tame type -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

open Levels
variable {F V W : Type u} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F V}
    {R : ProductGroup L ι →* Module.End F W}
    {z : GroupOf (J × ι) (p^j) →* F} {v : V} {w : W}

variable {G : Type u} [Group G] {ρ : G →* Matrix ι ι F} {τ : G}
    {Z₀ : MarkedSet p J} {A : ResidueMaps Z₀ P L}
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 190000

open Adeles.CompactPoints Jacquet.UnitaryForm
variable {A₁ : Type u} {T₀ : CompactPoints A₁} {M₀ : Submodule F (A₁ → F)}
    {a : T₀.AutomorphicPart M₀} {q : Selector T₀.H (ProductGroup L ι)}
    {Q₁ : Submodule F M₀}

omit [Fact p.Prime] [Fintype J] in
theorem one_isolates (S : Levels P L ι) (k : J) :
    (single L ι k).Isolates (kernelGroup S.χ) (S.localLevel k) :=
  ⟨fun _ hg ↦ S.enter_level (k:=k) hg, fun g hg ↦ ⟨g,hg,rfl⟩⟩

omit [Fintype J] [DecidableEq J] [Fact p.Prime] in
theorem twice_level (S : Levels P L ι) :
    kernelGroup S.χ ≤ kernelGroup S.oldMap := by
  rintro _ ⟨u,hu,rfl⟩
  apply kernel_mem u
  change S.χ u = 1 at hu
  rw [Levels.oldMap,MonoidHom.comp_apply,hu,map_one]

end BUFM.Control.Panel

end
end


-- Positive.OldAtLevel
section


/-! # The old comparison on the automorphic summand at its original level -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

open Levels
variable {F V W : Type u} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F V}
    {R : ProductGroup L ι →* Module.End F W}
    {z : GroupOf (J × ι) (p^j) →* F} {v : V} {w : W}

variable {G : Type u} [Group G] {ρ : G →* Matrix ι ι F} {τ : G}
    {Z₀ : MarkedSet p J} {A : ResidueMaps Z₀ P L}
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 190000

open Adeles.CompactPoints Jacquet.UnitaryForm
variable {A₁ : Type u} {T₀ : CompactPoints A₁} {M₀ : Submodule F (A₁ → F)}
    {a : T₀.AutomorphicPart M₀} {q : Selector T₀.H (ProductGroup L ι)}
    {Q₁ : Submodule F M₀}

variable [CharZero F] {U₀ : Subgroup T₀.H} {Y₀ : Type u} {P₀ : Level A₁ Y₀}
    (j₀ : ℂ ≃+* F)

include j₀ in
omit [Fintype J] in
theorem InertiaOnSimple.at_level (h : InertiaOnSimple A k a q ρ τ)
    (hl : T₀.At P₀ U₀) (hn : M₀.comap (pull F P₀.π) ≠ ⊥)
    (hk : q.Isolates U₀ (kernelGroup (A.chars.levels ι).oldMap))
    (ho : IsOpen (((kernelGroup (A.chars.levels ι).χ).comap q.out) : Set T₀.H)) :
    Nonempty (OldFactor (W:=↥M₀) A k (a.atPlace q.inl) ρ τ) := by
  have he := (hk.refine (twice_level _)).comp (one_isolates _ k)
  obtain ⟨D,b,hb⟩ := a.deeper j₀ _ hl inf_le_left (hl.opn.inter ho) he hn
  exact h.recognize b hb

end BUFM.Control.Panel

end
end
