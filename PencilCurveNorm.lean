import PencilCurveAffine

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
attribute [local instance] FractionRing.liftAlgebra
variable {D : Type v} [CommRing D] [IsDedekindDomain D] [Algebra k[X] D]
  [Module.Free k[X] D] [Module.Finite k[X] D]

open IntermediateField

theorem separable_of_rank {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] (h : (finrank K E : K) ≠ 0) :
    Algebra.IsSeparable K E := by
  constructor
  intro a
  have ha := Algebra.IsIntegral.isIntegral (R:=K) a
  rw [IsSeparable,Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible ha)]
  intro hd
  let f := minpoly K a
  have hp : 0 < f.natDegree := minpoly.natDegree_pos ha
  have hz := congrArg (fun g : K[X] => g.coeff (f.natDegree-1)) hd
  change (derivative f).coeff (f.natDegree-1) = coeff 0 (f.natDegree-1) at hz
  rw [coeff_derivative,coeff_zero,← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hp,
    coeff_natDegree,show f.leadingCoeff=1 from (minpoly.monic ha).leadingCoeff, one_mul] at hz
  unfold f at hz
  apply h
  rw [←Module.finrank_mul_finrank K K⟮a⟯ E,Nat.cast_mul,IntermediateField.adjoin.finrank ha,hz, zero_mul]

variable [NoZeroSMulDivisors k[X] D]
theorem sep (h : (finrank k[X] D : k) ≠ 0) :
    Algebra.IsSeparable (FractionRing k[X]) (FractionRing D) := by
  let R := k[X]
  let K := FractionRing k[X]
  let L := FractionRing D
  haveI : IsIntegralClosure D k[X] L := IsIntegralClosure.of_isIntegrallyClosed D k[X] L
  haveI : Algebra.IsAlgebraic K L := isAlgebraic_of_isFractionRing (R:=k[X]) (S:=D) K L
  haveI : IsLocalization (Algebra.algebraMapSubmonoid D k[X]⁰) L :=
    IsIntegralClosure.isLocalization k[X] K L D
  haveI : FiniteDimensional K L := Module.Finite_of_isLocalization k[X] D K L k[X]⁰
  let b := Basis.localizationLocalization K k[X]⁰ L (Module.Free.chooseBasis k[X] D)
  apply separable_of_rank
  have h' : finrank k[X] D = finrank K L := by
    rw [Module.finrank_eq_card_chooseBasisIndex, Module.finrank_eq_card_basis b]
  rw [←h']
  let j := (algebraMap k[X] K).comp C
  rw [←map_natCast j]
  exact (map_ne_zero_iff _ j.injective).mpr h


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
attribute [local instance] FractionRing.liftAlgebra
variable {D : Type v} [CommRing D] [IsDedekindDomain D] [Algebra k[X] D]
  [Module.Free k[X] D] [Module.Finite k[X] D]

def Power (n : ℕ) (a : S) : Prop := ∃ I : Ideal S, I^n = Ideal.span {a}

theorem Power.map {a : S} (h : Power n a) (f : S →+* R) : Power n (f a) := by
  obtain ⟨I,hi⟩ := h
  exact ⟨I.map f,by rw [←Ideal.map_pow,hi,Ideal.map_span,Set.image_singleton]⟩

theorem power_mul {a b : S} (ha : Power n a) (hb : Power n b) : Power n (a*b) := by
  obtain ⟨I,hi⟩ := ha
  obtain ⟨J,hj⟩ := hb
  exact ⟨I*J,by rw [mul_pow,hi,hj,Ideal.span_singleton_mul_span_singleton]⟩

theorem norm_power [NoZeroSMulDivisors k[X] D] {a : D}
    (h : (finrank k[X] D : k) ≠ 0) (ha : Power n a) :
    ∃ (g : k[X]) (c : k), c ≠ 0 ∧ Algebra.norm k[X] a = g^n * C c := by
  haveI := sep h
  obtain ⟨I,hi⟩ := ha
  let J := Ideal.relNorm k[X] I
  obtain ⟨g,hg⟩ := (IsPrincipalIdealRing.principal J).principal
  change Ideal.relNorm k[X] I = Ideal.span {g} at hg
  have e : Ideal.span {g^n} = Ideal.span {Algebra.norm k[X] a} := by
    rw [←Ideal.span_singleton_pow,←hg,←map_pow,hi,Ideal.relNorm_singleton,Algebra.intNorm_eq_norm]
  obtain ⟨v,hv⟩ := Ideal.span_singleton_eq_span_singleton.mp e
  obtain ⟨c,hc,he⟩ := Polynomial.isUnit_iff.mp v.isUnit
  exact ⟨g,c,hc.ne_zero,by rw [he,hv]⟩


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
attribute [local instance] FractionRing.liftAlgebra
variable {D : Type v} [CommRing D] [IsDedekindDomain D] [Algebra k[X] D]
  [Module.Free k[X] D] [Module.Finite k[X] D]

theorem power_ratio [NoZeroSMulDivisors k[X] D] {a : D}
    (h : (finrank k[X] D : k) ≠ 0) (ha : Power n a) (c d : k) :
    ∃ b : k, Polynomial.eval c (Algebra.norm k[X] a) /
      Polynomial.eval d (Algebra.norm k[X] a) = b^n := by
  obtain ⟨g,r,hr,e⟩ := norm_power h ha
  refine ⟨Polynomial.eval c g / Polynomial.eval d g,?_⟩
  rw [e,eval_mul,eval_mul,eval_pow,eval_pow,eval_C,eval_C,mul_div_mul_right _ _ hr,div_pow]


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.power_ratio
