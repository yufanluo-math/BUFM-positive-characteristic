import Packed743.B0034
import CoreBatch00200
import CoreBatch00108
import BUFM.Stabilization
import CoreBatch10364
import Mathlib.RingTheory.Norm.Transitivity
import Packed743.B0033
import CoreBatch10404
import CoreBatch00359
import CoreBatch00474
import CoreBatch10458


-- Extended755.E288
section



/-! # A reciprocal monic polynomial for the deep unit equation -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open Polynomial
variable {R : Type u} [CommRing R] [Nontrivial R]

theorem shifted_power (a : R) (m : ℕ) :
    ∃ P : R[X], P.natDegree ≤ m ∧
      (X + C a) ^ (m+1) = X^(m+1) + C (↑(m+1 : ℕ) * a) * X^m + (C a)^2 * P := by
  induction m with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨P,hP,he⟩ := ih
    refine ⟨C (↑(m+1 : ℕ) : R) * X^m + P * (X + C a), ?_, ?_⟩
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · apply natDegree_mul_le.trans
        rw [natDegree_C,natDegree_X_pow,zero_add]
        exact Nat.le_succ _
      · apply natDegree_mul_le.trans
        apply Nat.add_le_add hP
        apply (natDegree_add_le _ _).trans
        simp
    · rw [pow_succ (X + C a),he]
      simp only [Nat.cast_succ,map_add,map_mul,map_one,pow_succ]
      ring
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open Polynomial
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]

theorem solve_shifted_power (m : ℕ) {c : R} (hc : c ∈ maximalIdeal R)
    {P : R[X]} (hP : P.natDegree ≤ m) :
    ∃ t : R, residue R t = 1 ∧ t^(m+1) = t^m + c * P.eval t := by
  let f : R[X] := X^(m+1) - (X^m + C c * P)
  have hm : f.Monic := by
    apply monic_X_pow_sub
    apply lt_of_le_of_lt degree_le_natDegree
    apply WithBot.coe_lt_coe.mpr
    apply Nat.lt_succ_of_le
    apply (natDegree_add_le _ _).trans
    apply max_le (natDegree_X_pow m).le
    apply natDegree_mul_le.trans
    simpa only [natDegree_C,zero_add] using hP
  rw [← residue_eq_zero_iff] at hc
  have he : f.eval 1 ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [f,hc]
  have hd : IsUnit (residue R (f.derivative.eval 1)) := by
    simp only [f,derivative_sub,derivative_add,derivative_mul,derivative_X_pow,
      derivative_C,zero_mul,zero_add,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,
      one_pow,mul_one,map_sub,map_add,map_mul,hc,Nat.cast_succ,map_one,zero_mul,add_zero,
      add_sub_cancel_left]
    simp
  obtain ⟨t,ht,ht'⟩ := HenselianRing.is_henselian (I := maximalIdeal R) f hm 1 he hd
  rw [← residue_eq_zero_iff,map_sub,map_one,sub_eq_zero] at ht'
  exact ⟨t,ht',by simpa only [IsRoot.def,f,eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X,
    sub_eq_zero] using ht⟩
end BUFM.PositiveBG.PlaceRing.DirectArtin
end
end


-- Extended755.E289
section




/-! # Local constancy of all finite characters on the units of a mixed characteristic field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open Polynomial
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]

/-- The power map contains the principal units congruent to one modulo
the square of the exponent times the maximal ideal, even in residue
characteristic dividing the exponent. -/
theorem deep_unit_power {n : ℕ} (hn : 0 < n) (x : Rˣ) (c : R)
    (hc : c ∈ maximalIdeal R) (hx : x.val = 1 + (n:R)^2 * c) :
    ∃ z : Rˣ, z^n = x := by
  cases n with
  | zero => cases hn
  | succ m =>
    let a : R := ↑(m+1 : ℕ)
    obtain ⟨P,hP,h⟩ := shifted_power (a*c) m
    obtain ⟨t,ht,he⟩ := solve_shifted_power m hc hP
    have e : (t + a*c)^(m+1) = x.val * t^(m+1) := by
      have hh := congrArg (fun f : R[X] ↦ f.eval t) h
      simp only [eval_pow,eval_mul,eval_add,eval_X,eval_C] at hh
      change x.val = 1 + a^2 * c at hx
      change (t + a*c)^(m+1) = t^(m+1) + a * (a*c) * t^m + (a*c)^2 * P.eval t at hh
      rw [hh,hx,he]
      ring
    rw [← residue_eq_zero_iff] at hc
    have ht' : IsUnit t := (residue_ne_zero_iff_isUnit _).mp (by rw [ht]; exact one_ne_zero)
    have hu : IsUnit (t + a*c) := (residue_ne_zero_iff_isUnit _).mp (by
      rw [map_add,map_mul,ht,hc,mul_zero,add_zero]; exact one_ne_zero)
    refine ⟨hu.unit / ht'.unit,?_⟩
    rw [div_pow,div_eq_mul_inv,mul_inv_eq_iff_eq_mul]
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val,Units.val_mul,IsUnit.unit_spec] using e
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]

theorem finite_units_lc {H : Type*} [Group H] [Finite H] (χ : Rˣ →* H) :
    IsLocallyConstant χ := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hn : 0 < Nat.card H := Nat.card_pos
  let a : R := (Nat.card H:R)^2 * π
  have ha : a ≠ 0 := mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')) hπ.ne_zero
  haveI := BUFM.KernelSize.index_finite ha
  let f := Ideal.Quotient.mk (Ideal.span {a})
  have h : IsLocallyConstant (fun x : Rˣ ↦ f x.val) :=
    (BUFM.Patch.Coefficients.principal_open a).comp_continuous Units.continuous_val
  apply BUFM.Marked.lc_of_open
  apply χ.ker.isOpen_of_mem_nhds (g := 1)
  apply Filter.mem_of_superset ((h {f 1}).mem_nhds (show (1:Rˣ) ∈ _ from rfl))
  intro x hx
  change f x.val = f 1 at hx
  rw [Ideal.Quotient.eq,Ideal.mem_span_singleton] at hx
  obtain ⟨z,hz⟩ := hx
  obtain ⟨y,hy⟩ := deep_unit_power hn x (π*z)
    ((maximalIdeal R).mul_mem_right z hπ.not_isUnit) (by
      rw [add_comm,← sub_eq_iff_eq_add,← mul_assoc]
      exact hz)
  change χ x = 1
  rw [← hy,map_pow]
  exact pow_card_eq_one'
end BUFM.PositiveBG.PlaceRing.DirectArtin
end
end


-- Extended755.E290
section


/-! # A test on one local map by norms of auxiliary uniformizers -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols

/-- A condition on one local map. Test its values on norms of prime
elements against finite abelian quotients which become unramified.
No reciprocity map for the auxiliary field occurs in this test. -/
def CompleteSymbol.PrimeTest (A : CompleteSymbol R) : Prop :=
  ∀ {S : Type u}
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [CharZero S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsTopologicalRing S]
    (j : R →+* S) [IsLocalHom j] (f : FractionRing R →+* FractionRing S),
    f.Finite → (∀ x, f (into R x) = into S (j x)) →
    letI := f.toAlgebra
    ∀ (J : FieldView (FractionRing R) (FractionRing S))
      {H : Type u} [CommGroup H] [Finite H]
      (χ : TopologicalAbelianization (LocalGroup R) →* H), IsLocallyConstant χ →
      (∀ γ : LocalGroup S, ResiduePower S γ 1 → χ (projection _ (J.emb γ)) = 1) →
      ∀ β : LocalGroup S, ResiduePower S β (Nat.card (ResidueField S)) →
      ∀ y : S, ∀ hy : Irreducible y,
      χ (A.art (Units.map (Algebra.norm (FractionRing R)) (parameterUnit y hy))) =
        (χ (projection _ (J.emb β)))⁻¹
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols

theorem LocalSymbols.FiniteNorm.prime_test {P : LocalSymbols.{u}} (N : P.FiniteNorm) :
    (P.localMap R).PrimeTest := by
  intro S _ _ _ _ _ _ _ _ _ _ j _ f hf he
  letI := f.toAlgebra
  intro J H _ _ χ _ hI β hb y hy
  let x := parameterUnit y hy
  obtain ⟨γ,hγ,eg⟩ := ((P.localMap S).image _).mp ((P.localMap S).normalized y hy β hb)
  have hh := hI γ hγ
  obtain ⟨σ,hσ⟩ := projection_onto _ ((P.localMap S).art x)
  obtain ⟨τ,hτ⟩ := projection_onto _
    ((P.localMap R).art (Units.map (Algebra.norm (FractionRing R)) x))
  have e := test (σ:=J.emb σ) (τ:=τ) (N j f hf he J x σ τ hσ hτ)
  erw [hτ,← apply_ab J.emb J.continuous,hσ] at e
  apply eq_inv_of_mul_eq_one_left
  erw [← apply_ab J.emb J.continuous,eg,map_mul,e,
    apply_ab J.emb J.continuous,map_mul] at hh
  exact hh
end BUFM.PositiveBG.PlaceRing.DirectArtin
end
end


-- Extended755.E291
section


/-! # Prime elements detect characters and auxiliary extensions test reciprocity -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols LocalSymbols.Comparison
variable {H : Type u} [CommGroup H] [Finite H]

omit [IsAdicComplete (maximalIdeal R) R] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R] in
theorem ext_on_prime_elements {G : Type*} [Group G] {p q : (FractionRing R)ˣ →* G}
    (h : ∀ π : R, ∀ hπ : Irreducible π, p (parameterUnit π hπ) = q (parameterUnit π hπ)) :
    p = q := by
  apply MonoidHom.ext
  intro x
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hu (u : Rˣ) : p (unitsInto R u) = q (unitsInto R u) := by
    have hπ' := (irreducible_mul_units u).mpr hπ
    have he : parameterUnit (π * u.val) hπ' = parameterUnit π hπ * unitsInto R u :=
      Units.ext (map_mul (into R) π u.val)
    have hh := h _ hπ'
    rw [he,map_mul,map_mul,h _ hπ] at hh
    exact mul_left_cancel hh
  obtain ⟨n,u,he⟩ := Local.factors hπ x.val x.ne_zero
  let v := Units.map (integralCopy R).symm.toRingHom.toMonoidHom u
  have hx : x = parameterUnit π hπ ^ n * unitsInto R v := by
    apply Units.ext
    rw [Units.val_mul,Units.val_zpow_eq_zpow_val]
    refine he.trans ?_
    have hv : (unitsInto R v).val = u.val.val :=
      congrArg Subtype.val ((integralCopy R).apply_symm_apply u.val)
    rw [hv]
    rfl
  rw [hx,map_mul,map_mul,map_zpow,map_zpow,h _ hπ,hu]
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols LocalSymbols.Comparison
variable {H : Type u} [CommGroup H] [Finite H]

def tests_over (χ : TopologicalAbelianization (LocalGroup R) →* H)
    (μ : (FractionRing R)ˣ →* H) : Prop :=
  ∀ d : Over R,
    (∀ γ : LocalGroup d.S, ResiduePower d.S γ 1 → χ (projection _ (d.resHom γ)) = 1) →
    ∀ β : LocalGroup d.S, ResiduePower d.S β (Nat.card (ResidueField d.S)) →
    ∀ y : d.S, ∀ hy : Irreducible y, μ (d.norm (parameterUnit y hy)) =
      (χ (projection _ (d.resHom β)))⁻¹

omit [Finite (ResidueField R)] [CharZero R] [CompactSpace R] [T2Space R]
    [IsTopologicalRing R] in
theorem CompleteSymbol.PrimeTest.tests {A : CompleteSymbol R} (h : A.PrimeTest)
    {χ : TopologicalAbelianization (LocalGroup R) →* H} (hc : IsLocallyConstant χ) :
    tests_over χ (χ.comp A.art) := by
  intro d
  haveI := FiniteDVR.is_local d.finite.to_isIntegral
  exact h d.j d.f d.relative d.over d.J χ hc
end BUFM.PositiveBG.PlaceRing.DirectArtin
end
end


-- Extended755.E292
section



/-! # A single local reciprocity map is determined by the unramified tests -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols LocalSymbols.Comparison
variable {H : Type u} [CommGroup H] [Finite H]

/-- The auxiliary unramified tests determine a finite character on the
multiplicative group. The two appearances of the Artin map belong to the
same base field. -/
theorem CompleteSymbol.PrimeTest.identify {A : CompleteSymbol R} (N : A.PrimeTest)
    {χ : TopologicalAbelianization (LocalGroup R) →* H} (hc : IsLocallyConstant χ)
    {μ : (FractionRing R)ˣ →* H} (M : tests_over χ μ) : μ = χ.comp A.art := by
  apply ext_on_prime_elements
  intro π h
  obtain ⟨α,hα,he⟩ := LocalSymbols.Comparison.lift A h
  obtain ⟨ψ,hψ,hp⟩ := A.complete μ (finite_units_lc _)
  obtain ⟨E,hE,ha,hi⟩ := auxiliary A h he (χ.prod ψ) (hc.prodMk hψ)
  obtain ⟨d,hd⟩ := integer_model E
  rw [← hd] at ha hi
  obtain ⟨β,hβ⟩ := ha
  obtain ⟨y,hy⟩ := IsDiscreteValuationRing.exists_irreducible d.S
  have hb : ResiduePower R (d.resHom β) (Nat.card (ResidueField R)) := by rw [hβ]; exact hα
  have hb' : ResiduePower d.S β (Nat.card (ResidueField d.S)) := by
    rw [d.same_card β hb]
    exact (d.power_iff β _).mp hb
  have hu (γ : LocalGroup d.S) (hg : ResiduePower d.S γ 1) :=
    hi (d.resHom γ) ⟨γ,rfl⟩ ((d.power_iff γ 1).mpr hg)
  have q := M d (fun g hg ↦ congrArg Prod.fst (hu g hg)) β hb' y hy
  have p := N.tests hψ d (fun g hg ↦ congrArg Prod.snd (hu g hg)) β hb' y hy
  rw [hp] at p
  rw [hβ,he,map_inv,inv_inv] at q p
  rw [← hp]
  exact p.symm.trans q
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols LocalSymbols.Comparison
variable {H : Type u} [CommGroup H] [Finite H]

theorem CompleteSymbol.PrimeTest.unique {A B : CompleteSymbol R}
    (N : A.PrimeTest) (M : B.PrimeTest) : A = B := by
  apply LocalSymbols.Comparison.symbol_ext
  apply MonoidHom.ext
  intro x
  apply mul_inv_eq_one.mp
  apply LocalSymbols.detect
  intro H _ _ χ hc
  rw [map_mul,map_inv,mul_inv_eq_one]
  exact DFunLike.congr_fun (M.identify hc (N.tests hc)) x
end BUFM.PositiveBG.PlaceRing.DirectArtin
end
end


-- Extended755.E293
section




/-! # Norm compatibility of independent local maps by transitivity in a tower -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols LocalSymbols.Comparison
variable {H : Type u} [CommGroup H] [Finite H]
variable {S : Type u}
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [CharZero S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsTopologicalRing S]

omit [Finite (ResidueField R)] [CharZero R] [CompactSpace R] [T2Space R]
    [IsTopologicalRing R] [IsAdicComplete (maximalIdeal S) S] [Finite (ResidueField S)]
    [CharZero S] [TopologicalSpace S] [CompactSpace S] [T2Space S] [IsTopologicalRing S] in
theorem CompleteSymbol.PrimeTest.pull {A : CompleteSymbol R} (N : A.PrimeTest)
    (j : R →+* S) [IsLocalHom j] (f : FractionRing R →+* FractionRing S)
    (hf : f.Finite) (he : ∀ x, f (into R x) = into S (j x)) :
    letI := f.toAlgebra
    ∀ (J : FieldView (FractionRing R) (FractionRing S))
      (χ : TopologicalAbelianization (LocalGroup R) →* H), IsLocallyConstant χ →
      tests_over (χ.comp (mapAb J.emb J.continuous))
        ((χ.comp A.art).comp (Units.map (Algebra.norm (FractionRing R)))) := by
  letI := f.toAlgebra
  intro J χ hc d hu β hb y hy
  letI := d.f.toAlgebra
  letI := (d.f.comp f).toAlgebra
  haveI : IsScalarTower (FractionRing R) (FractionRing S) (FractionRing d.S) :=
    IsScalarTower.of_algebraMap_eq' rfl
  haveI := FiniteDVR.is_local d.finite.to_isIntegral
  have h (x : R) : (d.f.comp f) (into R x) = into d.S ((d.j.comp j) x) := by
    rw [RingHom.comp_apply,he,d.over,RingHom.comp_apply]
  have hh (γ : LocalGroup d.S) (hg : ResiduePower d.S γ 1) :
      χ (projection _ ((J.tower d.J).emb γ)) = 1 := by
    rw [← J.tower_emb]
    exact hu γ hg
  have q := N (d.j.comp j) (d.f.comp f) (d.relative.comp hf) h (J.tower d.J)
    χ hc hh β hb y hy
  rw [← J.tower_emb] at q
  have en (x : (FractionRing d.S)ˣ) :
      Units.map (Algebra.norm (FractionRing R)) (d.norm x) =
      Units.map (Algebra.norm (FractionRing R)) x :=
    Units.ext Algebra.norm_norm
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,en]
  exact q
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols LocalSymbols.Comparison
variable {H : Type u} [CommGroup H] [Finite H]
variable {S : Type u}
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [CharZero S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsTopologicalRing S]

omit [Finite (ResidueField R)] [CompactSpace R] [T2Space R]
    [IsTopologicalRing R] in
/-- Norm compatibility for any two independently chosen local maps. -/
theorem CompleteSymbol.PrimeTest.norm {A : CompleteSymbol R} {B : CompleteSymbol S}
    (N : A.PrimeTest) (M : B.PrimeTest)
    (j : R →+* S) [IsLocalHom j] (f : FractionRing R →+* FractionRing S)
    (hf : f.Finite) (he : ∀ x, f (into R x) = into S (j x)) :
    letI := f.toAlgebra
    ∀ (J : FieldView (FractionRing R) (FractionRing S)) (x : (FractionRing S)ˣ),
    mapAb J.emb J.continuous (B.art x) =
      A.art (Units.map (Algebra.norm (FractionRing R)) x) := by
  letI := f.toAlgebra
  intro J x
  apply mul_inv_eq_one.mp
  apply LocalSymbols.detect
  intro H _ _ χ hc
  rw [map_mul,map_inv,mul_inv_eq_one]
  have he' := M.identify (χ:=χ.comp (mapAb J.emb J.continuous))
    (hc.comp_continuous (continuous_mapAb J.emb J.continuous))
    (N.pull j f hf he J χ hc)
  exact DFunLike.congr_fun he'.symm x
end BUFM.PositiveBG.PlaceRing.DirectArtin
end
end


-- Extended755.E294
section



/-! # Restriction on finite abelian extensions from separate single field tests -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols

theorem restrict_eq_of_projection {K E : Type u} [Field K] [Field E]
    [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (Z : FieldView K E) (hc : ∀ s t : E ≃ₐ[K] E, s * t = t * s)
    {σ τ : GK K} (he : projection _ σ = projection _ τ) :
    Step.restriction Z σ = Step.restriction Z τ := by
  letI : CommGroup (E ≃ₐ[K] E) := { (inferInstance : Group (E ≃ₐ[K] E)) with mul_comm := hc }
  haveI : FiniteDimensional K Z.subfield.fieldRange :=
    (AlgEquiv.ofInjectiveField Z.subfield).toLinearEquiv.finiteDimensional
  have ho : IsOpen ((Step.restriction Z).ker : Set (GK K)) := by
    rw [Step.kernel,Z.range_eq]
    exact IntermediateField.fixingSubgroup_isOpen _
  obtain ⟨g,_,hg⟩ := Global.abelian (χ:=Step.restriction Z) (BUFM.Marked.lc_of_open ho)
  rw [← hg,← hg,he]
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols

def LocalSymbols.SingleField (P : LocalSymbols.{u}) : Prop :=
  ∀ (R : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R], (P.localMap R).PrimeTest

theorem LocalSymbols.SingleField.norm {P : LocalSymbols.{u}} (h : P.SingleField) :
    P.FiniteNorm := by
  intro R S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j _ f hf he
  letI := f.toAlgebra
  intro J x σ τ hs ht E _ _ _ _ Z hz
  apply restrict_eq_of_projection Z hz
  rw [← apply_ab J.emb J.continuous,hs,ht]
  exact CompleteSymbol.PrimeTest.norm (h R) (h S) j f hf he J x

theorem LocalSymbols.singleField_iff {P : LocalSymbols.{u}} :
    P.SingleField ↔ P.FiniteNorm :=
  ⟨LocalSymbols.SingleField.norm,fun h _ _ _ _ _ _ _ _ _ _ _ ↦ h.prime_test⟩
end BUFM.PositiveBG.PlaceRing.DirectArtin
end
end


-- Extended755.E295
section


/-! # Assembling the local symbols one field at a time -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols

def WithLocalMap (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R]
    (C : CompleteSymbol R → Prop) : Prop :=
  ∃ A : CompleteSymbol R, A.PrimeTest ∧ C A

theorem WithLocalMap.iff {C : CompleteSymbol R → Prop} {A : CompleteSymbol R}
    (h : A.PrimeTest) : WithLocalMap R C ↔ C A := by
  refine ⟨?_,fun t ↦ ⟨A,h,t⟩⟩
  rintro ⟨B,g,t⟩
  rwa [h.unique g]

theorem WithLocalMap.atSystem {C : CompleteSymbol R → Prop} (t : WithLocalMap R C)
    {P : LocalSymbols.{u}} (h : P.FiniteNorm) : C (P.localMap R) :=
  (WithLocalMap.iff h.prime_test).mp t
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols

/-- One may choose the witnesses separately over the different base fields. -/
theorem LocalSymbols.assemble
    (C : ∀ (R : Type u)
      [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
      [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
      [CompactSpace R] [T2Space R] [IsTopologicalRing R], CompleteSymbol R → Prop)
    (h : ∀ (R : Type u)
      [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
      [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
      [CompactSpace R] [T2Space R] [IsTopologicalRing R], WithLocalMap R (C R)) :
    ∃ P : LocalSymbols.{u}, P.FiniteNorm ∧ ∀ (R : Type u)
      [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
      [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
      [CompactSpace R] [T2Space R] [IsTopologicalRing R], C R (P.localMap R) := by
  let P : LocalSymbols.{u} := ⟨fun R _ _ _ _ _ _ _ _ _ _ ↦ Classical.choose (h R)⟩
  have hP : P.SingleField := by
    intro R _ _ _ _ _ _ _ _ _ _
    exact (Classical.choose_spec (h R)).1
  refine ⟨P,hP.norm,?_⟩
  intro R _ _ _ _ _ _ _ _ _ _
  exact (Classical.choose_spec (h R)).2
end BUFM.PositiveBG.PlaceRing.DirectArtin
end
end


-- Extended755.E298
section




/-! # The invariant of each completion with its own normalization -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart


open CompactSupport.Segment
open CompactSupport
open NormSymbol.IntegralBoundary

open Primes.Catalogue

/-- Local data over one completion, in the arithmetic convention of
the evaluation of a class-formation invariant. -/
structure PlaceTrace (v : Place K) where
  C : CompleteSymbol (O v)
  test : C.PrimeTest
  pair : ClassPair C.art⁻¹

def PlaceTrace.value (D : PlaceTrace v) (h : Above w v) : Invariant (decomp w).subtype :=
  AtCompletion.induced (AtCompletion.geometric D.pair) (chart_exists h).some h

theorem PlaceTrace.change (D : PlaceTrace v)
    {A : CompleteSymbol (O v)} (h : A.PrimeTest) :
    ∃ t : ClassPair A.art⁻¹, ∀ (w : RootIdeal K) (hw : Above w v),
      AtCompletion.induced (AtCompletion.geometric t) (chart_exists hw).some hw = D.value hw := by
  rw [h.unique D.test]
  exact ⟨D.pair,fun _ _ ↦ rfl⟩

inductive TraceAt (D : ∀ v : Place K, PlaceTrace v) (R : Infinity K) :
    Place K ⊕ R.W → (H : Subgroup (GK K)) → Invariant H.subtype → Prop
  | finite (v : Place K) (w : RootIdeal K) (h : Above w v) :
    TraceAt D R (.inl v) (decomp w) ((D v).value h)
  | real (i : R.W) :
    TraceAt D R (.inr i) (R.lift i).subgroup (CompactSupport.AtReal.brauer (R.lift i))
end DirectArtin
end BUFM.PositiveBG.PlaceRing
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart


open CompactSupport.Segment
open CompactSupport
open NormSymbol.IntegralBoundary

open Primes.Catalogue

theorem traceAt_changes (D : ∀ v : Place K, PlaceTrace v)
    {P : LocalSymbols.{u}} (N : P.FiniteNorm) :
    ∃ I : P.ClassTraces K,
      ∀ (R : Infinity K) (x : Place K ⊕ R.W) (H : Subgroup (GK K)) (f : Invariant H.subtype),
      Invariants.At I.finite.withReal.assembled.invariants R x H f → TraceAt D R x H f := by
  have h (v : Place K) :=
    (D v).change (A:=P.localMap (O v)) N.prime_test
  let I : P.ClassTraces K := fun v ↦ Classical.choose (h v)
  refine ⟨I,?_⟩
  intro R x H f hx
  cases hx with
  | finite v w hw =>
    change TraceAt D R (.inl v) (decomp w)
      (AtCompletion.induced (AtCompletion.geometric (Classical.choose (h v)))
        (chart_exists hw).some hw)
    rw [Classical.choose_spec (h v) w hw]
    exact .finite v w hw
  | real i => exact .real i
end DirectArtin
end BUFM.PositiveBG.PlaceRing
end
end


-- Extended755.E299
section




/-! # Degree two exactness and local class formation pairings with separate symbols -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000
open PositiveBG.PlaceRing.DirectArtin
namespace FinalArrow
variable {K : Type u} [Field K] [NumberField K]

/-- Poitou–Tate at degree two using the invariant chosen at each
completion, independently of any system of Artin maps. -/
def ExactPerPlace (D : ∀ v : Place K, PlaceTrace v) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p → ∀ (R : Infinity K)
    {U : Type u} [Fintype U] (f : U → Place K ⊕ R.W), Invariants.Enumeration S R f →
    ∀ (d : U → Subgroup (GK K)) (φ : ∀ i, Invariant (d i).subtype),
      (∀ i, TraceAt D R (f i) (d i) (φ i)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : GK K →* G) (q : Restricted S π)
      (e : G →* ℤ_[p]), FiniteLevels e → ∀ he : ∀ g, e (π g) = cyclotomic K p g,
      ∀ b, 0 < b →
        Function.Exact (locTwo (Tate K e b) (collection d q.quotient.continuous))
          (pairing (sum_invariants d φ q.quotient.continuous he b) (Tate K e b))

theorem ExactPerPlace.fixed
    {D : ∀ v : Place K, PlaceTrace v} {I : Invariants K}
    (h : ∀ (R : Infinity K) (x : Place K ⊕ R.W) (H : Subgroup (GK K)) (f : Invariant H.subtype),
      Invariants.At I R x H f → TraceAt D R x H f)
    {p : ℕ} [Fact p.Prime] (t : ExactPerPlace D p) : ExactAtTwo I p := by
  intro S hs hp R U _ f hf d φ hφ G _ _ _ _ π q e hl he b hb
  exact t S hs hp R f hf d φ (fun i ↦ h R _ _ _ (hφ i)) π q e hl he b hb
end FinalArrow
end BUFM.Primes.Catalogue
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

namespace PlaceRing.DirectArtin
open Primes Primes.Catalogue
variable {P : LocalSymbols.{u}} {K : Type u} [Field K] [NumberField K]

open Sites Completions

structure PerPlacePairings (K : Type u) [Field K] [NumberField K] : Prop where
  finite : ∀ (p : ℕ) [Fact p.Prime], CompletedEuler K p
  global : ∀ (p : ℕ) [Fact p.Prime], ArchEuler K p
  three : RealBase K → ∀ (p : ℕ) [Fact p.Prime], RealLocalization K p
  exactness : ∃ D : ∀ v : Place K, PlaceTrace v, RealBase K →
    ∀ (p : ℕ) [Fact p.Prime], FinalArrow.ExactPerPlace D p
  cups : RealBase K → ∀ (p : ℕ) [Fact p.Prime], CompactSecond.FiniteRing.EachRing K p


theorem PerPlacePairings.fixed (h : PerPlacePairings K) (N : P.FiniteNorm) :
    RingPairings P K := by
  refine {h with exactness := ?_}
  obtain ⟨D,ht⟩ := h.exactness
  obtain ⟨I,hI⟩ := traceAt_changes D N
  exact ⟨I,fun t p _ ↦ FinalArrow.ExactPerPlace.fixed hI (ht t p)⟩
end PlaceRing.DirectArtin
end BUFM.PositiveBG
end
end
