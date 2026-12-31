import CoreBatch00341
import Positive.EqualityOfTheAffineTameComponentsAtTwoConjugateNilpotents
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Ideal.GoingUp


-- Positive.TheIntegralEquationFromTheMinimalPolynomialOnTheLastVectors
section




/-! # Descending the polynomial relation to the integral closure -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module Polynomial
universe u v w z
set_option maxHeartbeats 3250000
variable {A : Type u} [CommRing A] {k : Type v} [Field k] {R : Type w} [CommRing R]
    {ι : Type z} [Fintype ι] [DecidableEq ι] {a b n q p h : ℕ}
theorem integral_factor [Algebra A k] (R : A[X]) (hr : R.Monic) (P : k[X])
    (hp : P.Monic) (hd : P ∣ R.map (algebraMap A k)) :
    ∃ H : (integralClosure A k)[X], H.Monic ∧ H.natDegree = P.natDegree ∧
      H.map (algebraMap (integralClosure A k) k) = P := by
  obtain ⟨H,hH⟩ := integralClosure.mem_lifts_of_monic_of_dvd_map k hr hp hd
  let i := algebraMap (integralClosure A k) k
  have hi : Function.Injective i := Subtype.val_injective
  change H.map i = P at hH
  have he := (Polynomial.natDegree_map_eq_of_injective hi H).symm.trans
    (congrArg Polynomial.natDegree hH)
  refine ⟨H,?_,he,hH⟩
  change H.coeff H.natDegree = 1
  apply hi
  rw [← Polynomial.coeff_map,he,hH,hp.coeff_natDegree,map_one]

theorem orbit_equation_map (f : A →+* R) (q n : ℕ) (P : A[X])
    (F N : Matrix ι ι A) (a : ℕ) :
    f.mapMatrix (aeval F (orbitPolynomial q n P) * N ^ a) =
      aeval (f.mapMatrix F) (orbitPolynomial q n (P.map f)) * f.mapMatrix N ^ a := by
  rw [_root_.map_mul,_root_.map_pow,aeval_matrix_map,orbitPolynomial_map]
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module Polynomial
universe u v w z
set_option maxHeartbeats 3250000
variable {A : Type u} [CommRing A] {k : Type u} [Field k] {R : Type w} [CommRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {a b n q p h : ℕ}
theorem orbit_over_integral_closure [Algebra A k] (F N : Matrix ι ι A)
    (ht : intertwines q ((algebraMap A k).mapMatrix F) ((algebraMap A k).mapMatrix N))
    (hq : (q : k) ≠ 0) (hn : (algebraMap A k).mapMatrix N ^ n = 0) (a : ℕ) :
    ∃ H : (integralClosure A k)[X], H.Monic ∧
      H.natDegree + ((algebraMap A k).mapMatrix N ^ (a+1)).rank ≤
        ((algebraMap A k).mapMatrix N ^ a).rank ∧
      aeval ((algebraMap A (integralClosure A k)).mapMatrix F) (orbitPolynomial q n H) *
        (algebraMap A (integralClosure A k)).mapMatrix N ^ a = 0 := by
  obtain ⟨P,hp,hd,hl,hw⟩ := matrix_annihilator ht hq hn a
  rw [RingHom.mapMatrix_apply,Matrix.charpoly_map] at hd
  obtain ⟨H,hH,he,hh⟩ := integral_factor _ F.charpoly_monic _ hp hd
  let i := algebraMap (integralClosure A k) k
  let c := algebraMap A (integralClosure A k)
  have hi : Function.Injective i := Subtype.val_injective
  have hm : Function.Injective (i.mapMatrix (m := ι)) := Matrix.map_injective hi
  have hi' (U : Matrix ι ι A) : i.mapMatrix (c.mapMatrix U) = (algebraMap A k).mapMatrix U :=
    rfl
  refine ⟨H,hH,by rw [he]; exact hl,hm ?_⟩
  change i.mapMatrix (aeval (c.mapMatrix F) (orbitPolynomial q n H) * c.mapMatrix N ^ a) = _
  rw [orbit_equation_map,hi',hi',map_zero]
  change H.map i = P at hh
  rw [hh]
  exact hw
end BUFM.TameGeometry.JordanLabel
end
end


-- Positive.TheMixedCharacteristicRankDropAtAPrimeAboveTheDetector
section



/-! # Specialization of the integral relation to a Frobenius power -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module Polynomial
universe u v w z
set_option maxHeartbeats 3250000
variable {A : Type u} [CommRing A] {k : Type u} [Field k] {R : Type w} [CommRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {a b n q p h : ℕ}
theorem integral_point_over [Algebra A k] {P : Ideal A} (hp : P.IsPrime)
    (h : RingHom.ker (algebraMap A k) ≤ P) :
    ∃ (L : Type u) (_ : Field L) (g : integralClosure A k →+* L),
      RingHom.ker (g.comp (algebraMap A (integralClosure A k))) = P := by
  let B := integralClosure A k
  let c := algebraMap A B
  have hh : Ideal.comap c ⊥ ≤ P := by
    intro a ha
    apply h
    rw [RingHom.mem_ker]
    change c a = 0 at ha
    exact congrArg (algebraMap B k) ha
  obtain ⟨Q,_,hQ,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P _ hh
  obtain ⟨L,_,g,hg⟩ := field_at_prime hQ
  refine ⟨L,inferInstance,g,?_⟩
  rw [← he,← hg]
  rfl

theorem power_rank_after_specialization [Algebra A k] {L : Type u} [Field L]
    {g : integralClosure A k →+* L} (F N : Matrix ι ι A)
    (ht : intertwines q ((algebraMap A k).mapMatrix F) ((algebraMap A k).mapMatrix N))
    (hq : (q : k) ≠ 0) (hn : (algebraMap A k).mapMatrix N ^ (p^h) = 0)
    [Fact p.Prime] [CharP L p] (h₁ : (q : L) = 1) (a r : ℕ)
    (hi : let f := g.comp (algebraMap A (integralClosure A k))
          LinearIndependent L (fun i : Fin r ↦
            (f.mapMatrix F ^ (p^h)) ^ i.val * f.mapMatrix N ^ a)) :
    r + ((algebraMap A k).mapMatrix N ^ (a+1)).rank ≤
      ((algebraMap A k).mapMatrix N ^ a).rank := by
  obtain ⟨H,hH,he,hw⟩ := orbit_over_integral_closure F N ht hq hn a
  have hh := congrArg g.mapMatrix hw
  rw [map_zero,orbit_equation_map,orbitPolynomial_at_one _ _ h₁,_root_.map_pow] at hh
  let f := g.comp (algebraMap A (integralClosure A k))
  change aeval (f.mapMatrix F) (H.map g) ^ (p^h) * f.mapMatrix N ^ a = 0 at hh
  let E : Matrix ι ι L ≃ₐ[L] Module.End L (ι → L) := Matrix.toLinAlgEquiv'
  obtain ⟨Q,hQ,hd,ha⟩ := powered_polynomial p (E (f.mapMatrix F)) h _ (hH.map g)
  have hv : aeval (f.mapMatrix F ^ (p^h)) Q * f.mapMatrix N ^ a = 0 := by
    apply E.injective
    rw [_root_.map_mul,← aeval_algHom_apply,_root_.map_pow E,ha,aeval_algHom_apply,
      ← _root_.map_pow,← _root_.map_mul,hh]
  have hr := degree_of_independent_powers hQ hv hi
  rw [hd,hH.natDegree_map g] at hr
  exact (Nat.add_le_add_right hr _).trans he
end BUFM.TameGeometry.JordanLabel
end
end
