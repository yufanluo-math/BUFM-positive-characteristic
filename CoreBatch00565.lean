import BUFM.PolynomialTwist
import BUFM.IntegralPowers
import Mathlib.Algebra.MvPolynomial.Monad
import BUFM.GraphAction
import BUFM.SignedExponents
import BUFM.LocalHecke
import CoreBatch00279
import BUFM.LocalSupport
import BUFM.LatticeOpen
import BUFM.SpecialFlags
import CoreBatch00112
import CoreBatch00264
import BUFM.CMPreparation
import CoreBatch00116


-- Positive.UniversalSymmetricCoefficientsOfAClearedProduct
section




/-! # Universal elementary coefficients of a cleared mixed product -/
noncomputable section
namespace BUFM.Diagonal

open Polynomial 
variable {α B R : Type*} [Fintype α] [CommRing B] [CommRing R] [Algebra B R]
  {N : ℕ}
set_option maxHeartbeats 2200000

def cleared (x : α → R) (u : Fin N → B) (r s t : ℕ) : R[X] :=
  ∏ i, (C (x i ^ s) * X - C (x i ^ r * (value u (x i)) ^ t))

theorem cleared_map {S : Type*} [CommRing S] [Algebra B S]
    (f : R →ₐ[B] S) (x : α → R) (u : Fin N → B) (r s t : ℕ) :
    (cleared x u r s t).map f.toRingHom = cleared (fun i ↦ f (x i)) u r s t := by
  simp only [cleared,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_X]
  simp only [value, map_mul, map_pow,map_add,map_one,map_sum,
    AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,AlgHom.commutes]

theorem cleared_symmetric (α : Type*) [Fintype α] (u : Fin N → B) (r s t k : ℕ) :
    ((cleared (MvPolynomial.X : α → MvPolynomial α B) u r s t).coeff k).IsSymmetric := by
  intro σ
  change (MvPolynomial.rename σ).toRingHom _ = _
  rw [← coeff_map,cleared_map]
  simp only [MvPolynomial.rename_X,cleared]
  apply congrArg (fun p : (MvPolynomial α B)[X] ↦ p.coeff k)
  exact Equiv.prod_comp σ (fun i ↦ C ((MvPolynomial.X i : MvPolynomial α B)^s) * X -
    C (MvPolynomial.X i ^ r * value u (MvPolynomial.X i) ^ t))

end BUFM.Diagonal

end

noncomputable section
namespace BUFM.Diagonal

open Polynomial 
variable {α B R : Type*} [Fintype α] [CommRing B] [CommRing R] [Algebra B R]
  {N : ℕ}
set_option maxHeartbeats 2200000

theorem elementary_clear (α : Type*) [Fintype α] (u : Fin N → B) (r s t k : ℕ) :
    ∃ P : MvPolynomial (Fin (Fintype.card α)) B,
      ∀ (R : Type*) [CommRing R] [Algebra B R] (x : α → R),
      (cleared x u r s t).coeff k =
        MvPolynomial.aeval (fun j : Fin (Fintype.card α) ↦
          (Finset.univ.val.map x).esymm (j.val+1)) P := by
  let F := cleared (MvPolynomial.X : α → MvPolynomial α B) u r s t
  obtain ⟨P,hP⟩ := MvPolynomial.esymmAlgHom_surjective B (le_refl (Fintype.card α))
    ⟨F.coeff k,cleared_symmetric α u r s t k⟩
  have he : (MvPolynomial.bind₁ (fun i : Fin (Fintype.card α) ↦
      MvPolynomial.esymm α B (i.val+1))) P = F.coeff k := by
    rw [MvPolynomial.bind₁,← MvPolynomial.esymmAlgHom_apply]
    exact congrArg Subtype.val hP
  refine ⟨P,fun R _ _ x ↦ ?_⟩
  have h := congrArg (MvPolynomial.aeval (R := B) x) he
  rw [MvPolynomial.aeval_bind₁] at h
  simp_rw [MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  rw [← h.symm]
  change _ = (MvPolynomial.aeval (R := B) x).toRingHom _
  rw [← coeff_map]
  simp only [F,cleared_map,MvPolynomial.aeval_X]

end BUFM.Diagonal

end
end


-- Positive.OnlyTheInverseDeterminantIsNeededForSignedTranslations
section


/-! # Negative translations require only the inverse determinant -/
noncomputable section
namespace BUFM.Diagonal

open Polynomial 
variable {α B R : Type*} [Fintype α] [CommRing B] [CommRing R] [Algebra B R]
  {N : ℕ}
set_option maxHeartbeats 2200000

theorem reduced_exponent {D : Type*} [Group D] {m : ℕ} [NeZero m]
    (h : D) (hm : h ^ m = 1) (b : ℤ) :
    h ^ b = h ^ (b % (m : ℤ)).toNat := by
  have h₀ : h ^ (m : ℤ) = 1 := by rw [zpow_natCast,hm]
  rw [zpow_eq_zpow_emod b h₀,← zpow_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne m))]

theorem clear_unit (x : Rˣ) (a : ℤ) :
    (x : R) ^ (-a).toNat * ↑(x ^ a) = (x : R) ^ a.toNat := by
  have e : x ^ (-a).toNat * x ^ a = x ^ a.toNat := by
    rw [← zpow_natCast,← zpow_natCast,← zpow_add]
    congr 1
    omega
  simpa using congrArg (Units.val : Rˣ → R) e

theorem clear_coeff (x : α → Rˣ) (u : Fin N → B) (a : ℤ) (t k : ℕ) :
    (cleared (fun i ↦ (x i : R)) u a.toNat (-a).toNat t).coeff k =
    (∏ i, (x i : R)) ^ (-a).toNat *
      (∏ i, (X - C (value u (x i : R) ^ t * ((x i ^ a : Rˣ) : R)))).coeff k := by
  rw [← coeff_C_mul,← Finset.prod_pow,map_prod,cleared,← Finset.prod_mul_distrib]
  apply congrArg (fun p : R[X] ↦ p.coeff k)
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_sub,← map_mul, mul_comm (value _ _ ^ _),← mul_assoc,clear_unit]

end BUFM.Diagonal

end

noncomputable section
namespace BUFM.Diagonal

open Polynomial 
variable {α B R : Type*} [Fintype α] [CommRing B] [CommRing R] [Algebra B R]
  {N : ℕ}
set_option maxHeartbeats 2200000

def signedAt (x : α → R) (j : Fin (Fintype.card α)) : R :=
  (-1 : R) ^ (j.val+1) * (∏ i, (X - C (x i))).coeff (Fintype.card α - (j.val+1))

theorem signedAt_eq (x : α → R) (j : Fin (Fintype.card α)) :
    signedAt x j = (Finset.univ.val.map x).esymm (j.val+1) := by
  let s := Finset.univ.val.map x
  have hc : s.card = Fintype.card α := Multiset.card_map _ _
  have he : (∏ i, (X - C (x i))) = (s.map fun c ↦ X - C c).prod := by
    simp only [s,Multiset.map_map]
    rfl
  rw [signedAt,he,Multiset.prod_X_sub_C_coeff s (by rw [hc]; omega),hc,
    Nat.sub_sub_self j.isLt,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

theorem elementary_laurent (α : Type*) [Fintype α] (u : Fin N → B) (a : ℤ) (t k : ℕ) :
    ∃ P : MvPolynomial (Fin (Fintype.card α)) B,
      ∀ (R : Type*) [CommRing R] [Algebra B R] (x : α → Rˣ),
      (∏ i, (X - C (value u (x i : R) ^ t * ((x i ^ a : Rˣ) : R)))).coeff k =
        (((∏ i, x i)⁻¹ : Rˣ) : R) ^ (-a).toNat *
          MvPolynomial.aeval (signedAt (fun i ↦ (x i : R))) P := by
  obtain ⟨P,h⟩ := elementary_clear α u a.toNat (-a).toNat t k
  refine ⟨P,fun R _ _ x ↦ ?_⟩
  have h' := h R fun i ↦ (x i : R)
  rw [show signedAt (fun i ↦ (x i : R)) = _ from funext (signedAt_eq _),← h',clear_coeff,← mul_assoc,← mul_pow,← Units.coe_prod,Units.inv_mul,one_pow,one_mul]

end BUFM.Diagonal

end
end


-- Positive.SignedFactorsOnTheGraphOfTheDiagonalAction
section




/-! # Both signs of the powers on the diagonal graph quotient -/
noncomputable section
namespace BUFM.Diagonal
open Polynomial Matrix RegularAction Jacquet

variable {Λ J : Type*} [CommRing Λ] [Fintype J] [DecidableEq J]

set_option maxHeartbeats 2300000

variable {B R ι α Δ : Type*} [CommRing B] [CommRing R]
  [Fintype ι] [DecidableEq ι] [Fintype Δ] [DecidableEq Δ] [CommGroup Δ]

theorem through_powers {I D : Type*} [Fintype I] [DecidableEq I] [Group D]
    (τ : Matrix J J Λ →+* Matrix I I B) (f : D →* Matrix I I B)
    {M : Matrix J J Λ} (hM : IsUnit M) {x : D} (hx : τ M = f x) (a : ℤ) :
    τ (ipow M a) = f (x^a) := by
  have he : τ M⁻¹ = f x⁻¹ := by
    have e : τ M * τ M⁻¹ = 1 := by
      rw [← _root_.map_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM),
        map_one]
    have e' : τ M * f x⁻¹ = 1 := by
      rw [hx,← _root_.map_mul,mul_inv_cancel,map_one]
    exact (hM.map τ).mul_left_cancel (e.trans e'.symm)
  cases a with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast,map_pow]
    exact (map_pow τ M n).trans (congrArg (fun z ↦ z ^ n) hx)
  | negSucc n =>
    rw [zpow_negSucc,← inv_pow,map_pow]
    exact (map_pow τ M⁻¹ (n+1)).trans (congrArg (fun z ↦ z ^ (n+1)) he)

theorem commute_z {M : Type*} [Monoid M] (f : R →* M) (A : M)
    (x : Rˣ) (h : Commute A (f x)) (a : ℤ) :
    Commute A (f (x^a : Rˣ)) := by
  have hi : Commute A (f (x⁻¹ : Rˣ)) :=
    Commute.units_inv_right (u := Units.map f x) h
  cases a with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast]
    simpa using h.pow_right n
  | negSucc n =>
    rw [zpow_negSucc,← inv_pow]
    simpa only [Units.val_pow_eq_pow_val,map_pow] using hi.pow_right (n+1)

end BUFM.Diagonal

end

noncomputable section
namespace BUFM.Diagonal
open Polynomial Matrix RegularAction Jacquet

variable {Λ J : Type*} [CommRing Λ] [Fintype J] [DecidableEq J]

set_option maxHeartbeats 2300000

variable {B R ι α Δ : Type*} [CommRing B] [CommRing R]
  [Fintype ι] [DecidableEq ι] [Fintype Δ] [DecidableEq Δ] [CommGroup Δ]

theorem exponent_torus {m : ℕ} (d : GroupOf α m) : d ^ m = 1 := by
  funext i
  rw [Pi.pow_apply,Pi.one_apply]
  apply Multiplicative.toAdd.injective
  simp [nsmul_eq_mul]

theorem signed_factor {m : ℕ} [NeZero m]
    (δ u : Δ →* Mat Δ ι B) (hc : ∀ g h, Commute (u g) (δ h))
    (Q : RegularAction.Quotient (twist δ u hc))
    (τ : Matrix J J Λ →+* Mat Δ ι B) (φ : R →+* Mat Δ ι B)
    {D U : Matrix J J Λ} (hD : IsUnit D) (hU : IsUnit U)
    {d : Δ} (hd : d ^ m = 1) (hδ : τ D = δ d)
    {x : Rˣ} (hx : τ U = φ x) {y : R} (hy : u d = φ y)
    (h₁ : ∀ g, Commute (δ g) (φ x)) (h₂ : ∀ g, Commute (u g) (φ x))
    (a b : ℤ) :
    ∃ S : Matrix ι ι B, Q.π * τ (ipow D b * ipow U a) = S * Q.π ∧
      Q.π * φ (y ^ (b % (m : ℤ)).toNat * ((x^a : Rˣ) : R)) = S * Q.π := by
  let t := (b % (m : ℤ)).toNat
  let z := φ ((x^a : Rˣ) : R)
  have hn : Normalizes (twist δ u hc) (u (d^t) * z) :=
    twist_commutes δ u hc
      (fun g ↦ (hc _ g).mul_left (commute_z φ.toMonoidHom (δ g) x (h₁ g) a).symm)
      (fun g ↦ ((Commute.all (d^t) g).map u).mul_left
        (commute_z φ.toMonoidHom (u g) x (h₂ g) a).symm)
  refine ⟨Q.onQuotient (u (d^t) * z),?_,?_⟩
  · rw [Q.factor hn,_root_.map_mul,through_powers τ δ hD hδ,
      through_powers τ (φ.toMonoidHom.comp (Units.coeHom R)) hU (x := x) hx,
      reduced_exponent d hd b,← Matrix.mul_assoc,identify,Matrix.mul_assoc]
    rfl
  · rw [Q.factor hn,map_pow u,hy,_root_.map_mul,map_pow]

end BUFM.Diagonal

end
end


-- Positive.EvaluationByTheSphericalAlgebraAndItsInverseDeterminant
section


/-! # Evaluating the symmetric expression on the spherical algebra -/
noncomputable section
namespace BUFM.Diagonal
open Matrix Polynomial

variable {B R V T α : Type*} [CommRing B] [CommRing R] [CommRing V] [Ring T]
    [Algebra B R] [Algebra B V]
set_option maxHeartbeats 2200000

theorem substitution (a : V →+* T) (φ : R →+* T)
    (h : ∀ b, a (algebraMap B V b) = φ (algebraMap B R b))
    (v : α → V) (x : α → R) (hx : ∀ i, a (v i) = φ (x i)) (P : MvPolynomial α B) :
    a (MvPolynomial.aeval v P) = φ (MvPolynomial.aeval x P) := by
  suffices e : a.comp (MvPolynomial.aeval (R := B) v).toRingHom =
      φ.comp (MvPolynomial.aeval (R := B) x).toRingHom from DFunLike.congr_fun e P
  apply MvPolynomial.ringHom_ext
  · intro b
    simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      MvPolynomial.aeval_C,h]
  · intro i
    simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      MvPolynomial.aeval_X,hx]

theorem constant_product [Fintype α] (x : α → R) :
    (-1 : R) ^ Fintype.card α * (∏ i, (X - C (x i))).coeff 0 = ∏ i, x i := by
  rw [coeff_zero_eq_eval_zero,eval_prod]
  simp only [eval_sub,eval_X,eval_C,zero_sub]
  rw [← Finset.card_univ,← Finset.prod_const,← Finset.prod_mul_distrib]
  simp

end BUFM.Diagonal

end

noncomputable section
namespace BUFM.Diagonal
open Matrix Polynomial

variable {B R V T α : Type*} [CommRing B] [CommRing R] [CommRing V] [Ring T]
    [Algebra B R] [Algebra B V]
set_option maxHeartbeats 2200000

def elementary_word (α : Type*) [Fintype α] (d : V) (c : ℕ → V) (r : ℤ)
    (P : MvPolynomial (Fin (Fintype.card α)) B) : V :=
  d ^ (-r).toNat * MvPolynomial.aeval (fun i : Fin (Fintype.card α) ↦
    (-1 : V) ^ (i.val+1) * c (Fintype.card α - (i.val+1))) P

theorem word_image [Fintype α] (a : V →+* T) (φ : R →+* T)
    (h : ∀ b, a (algebraMap B V b) = φ (algebraMap B R b))
    (d : V) (c : ℕ → V) (x : α → Rˣ)
    (hd : d * ((-1 : V) ^ Fintype.card α * c 0) = 1)
    (hc : ∀ k, a (c k) = φ ((∏ i, (X - C (x i : R))).coeff k))
    (r : ℤ) (P : MvPolynomial (Fin (Fintype.card α)) B) :
    a (elementary_word α d c r P) =
      φ ((((∏ i, x i)⁻¹ : Rˣ) : R) ^ (-r).toNat *
        MvPolynomial.aeval (signedAt (fun i ↦ (x i : R))) P) := by
  have hdet : a ((-1 : V) ^ Fintype.card α * c 0) = φ ((∏ i, x i : Rˣ) : R) := by
    rw [Units.coe_prod,← constant_product]
    simp only [_root_.map_mul,map_pow,map_neg,map_one,hc]
  have hi : a d = φ (((∏ i, x i)⁻¹ : Rˣ) : R) := by
    apply ((∏ i, x i).isUnit.map φ).mul_right_cancel
    rw [← _root_.map_mul φ,Units.inv_mul,map_one,← hdet,← _root_.map_mul,hd,map_one]
  rw [elementary_word,_root_.map_mul,_root_.map_mul,map_pow,map_pow,hi]
  congr 1
  apply substitution _ _ h
  intro i
  simp only [signedAt,_root_.map_mul,map_pow,map_neg,map_one,hc]

end BUFM.Diagonal

end
end


-- Positive.AllCoefficientsUnderAProjectionOfOrderedMatrixProducts
section


/-! # Coefficient comparison under an arbitrary projection of matrix products -/
noncomputable section
namespace BUFM.Diagonal
open Polynomial Matrix

variable {Λ J : Type*} [CommRing Λ] [Fintype J] [DecidableEq J]

set_option maxHeartbeats 2300000

def orderedPoly {α : Type*} (M : α → Matrix J J Λ) (l : List α) : Matrix J J Λ[X] :=
  (l.map fun i ↦ (X : Λ[X]) • (1 : Matrix J J Λ[X]) - C.mapMatrix (M i)).prod

theorem linear_coeff (M : Matrix J J Λ) (A : Matrix J J Λ[X]) (k : ℕ) :
    (((X : Λ[X]) • (1 : Matrix J J Λ[X]) - C.mapMatrix M) * A).map (fun p ↦ p.coeff k) =
      (if k = 0 then 0 else A.map (fun p ↦ p.coeff (k-1))) -
        M * A.map (fun p ↦ p.coeff k) := by
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul]
  ext i j
  cases k <;> simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    coeff_sub,Matrix.mul_apply,finset_sum_coeff,RingHom.mapMatrix_apply,coeff_C_mul,
    coeff_X_mul_zero,coeff_X_mul,if_true,Nat.succ_ne_zero,if_false,Matrix.zero_apply,
    Nat.succ_sub_one]

theorem scalar_coeff (z : Λ) (A : Λ[X]) (k : ℕ) :
    ((X - C z) * A).coeff k =
      (if k = 0 then 0 else A.coeff (k-1)) - z * A.coeff k := by
  rw [sub_mul,coeff_sub,coeff_C_mul]
  cases k <;> simp

end BUFM.Diagonal

end

noncomputable section
namespace BUFM.Diagonal
open Polynomial Matrix

variable {Λ J : Type*} [CommRing Λ] [Fintype J] [DecidableEq J]

set_option maxHeartbeats 2300000

theorem descend_coeff {α I L R B : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [DecidableEq L] [CommRing R] [CommRing B]
    (M : α → Matrix J J Λ) (y : α → R) (τ : Matrix J J Λ →+* Matrix I I B)
    (φ : R →+* Matrix I I B) (π : Matrix L I B)
    (h : ∀ i, ∃ S : Matrix L L B, π * τ (M i) = S * π ∧ π * φ (y i) = S * π)
    (l : List α) (k : ℕ) :
    π * τ ((orderedPoly M l).map (fun p ↦ p.coeff k)) =
      π * φ ((l.map fun i ↦ X - C (y i)).prod.coeff k) := by
  induction l generalizing k with
  | nil =>
    simp only [orderedPoly,List.map_nil,List.prod_nil]
    have e : (1 : Matrix J J Λ[X]).map (fun p ↦ p.coeff k) =
        if k = 0 then 1 else 0 := by
      ext i j
      by_cases hi : i = j <;> by_cases hk : k = 0 <;> simp [hi,hk,Matrix.one_apply,coeff_one]
    rw [e]
    by_cases hk : k = 0 <;> simp [hk,coeff_one]
  | cons i l ih =>
    obtain ⟨S,h₁,h₂⟩ := h i
    rw [show orderedPoly M (i::l) = _ * orderedPoly M l from List.prod_cons,
      linear_coeff,List.map_cons,List.prod_cons,scalar_coeff,_root_.map_sub,
      _root_.map_sub,_root_.map_mul,_root_.map_mul,Matrix.mul_sub,Matrix.mul_sub,
      ← Matrix.mul_assoc π (τ _),← Matrix.mul_assoc π (φ _),h₁,h₂,
      Matrix.mul_assoc,Matrix.mul_assoc,ih]
    split
    · rw [map_zero,map_zero]
    · rw [ih]

end BUFM.Diagonal

end
end


-- Positive.TheUnitsOfTheFiniteTranslationAlgebra
section



/-! # Inverse translations and characteristic coefficients in the finite algebra -/
noncomputable section
namespace BUFM.Diagonal
open Polynomial Matrix RegularAction Jacquet

variable {Λ J : Type*} [CommRing Λ] [Fintype J] [DecidableEq J]

set_option maxHeartbeats 2300000

variable {B R ι α Δ : Type*} [CommRing B] [CommRing R]
  [Fintype ι] [DecidableEq ι] [Fintype Δ] [DecidableEq Δ] [CommGroup Δ]

omit [CommGroup Δ] in
theorem translate_inside [Finite B] (φ : R →+* Mat Δ ι B) (hφ : Function.Injective φ)
    (τ : Matrix J J Λ →+* Mat Δ ι B) {X : Matrix J J Λ}
    (hX : IsUnit X) {z : R} (hz : τ X = φ z) : IsUnit z := by
  haveI : Finite R := Finite.of_injective φ hφ
  have hinj : Function.Injective (fun r ↦ z * r) := by
    intro a b h
    apply hφ
    apply (hX.map τ).mul_left_cancel
    rw [hz,← _root_.map_mul,← _root_.map_mul]
    exact congrArg φ h
  obtain ⟨r,hr⟩ := Finite.surjective_of_injective hinj 1
  exact isUnit_of_mul_eq_one _ _ hr

theorem regular_coeff [Fintype α] {I : Type*} [Fintype I] [DecidableEq I]
    (τ : Matrix J J Λ →+* Matrix I I B) (φ : R →+* Matrix I I B)
    (U : α → Matrix J J Λ) (x : α → R)
    (hx : ∀ i, τ (U i) = φ (x i)) (k : ℕ) :
    τ ((orderedPoly U Finset.univ.toList).map (fun p ↦ p.coeff k)) =
      φ ((∏ i, (X - C (x i))).coeff k) := by
  have h := descend_coeff U x τ φ (1 : Matrix I I B)
    (fun i ↦ ⟨φ (x i),by rw [Matrix.one_mul,Matrix.mul_one,hx],by rw [Matrix.one_mul,Matrix.mul_one]⟩)
    Finset.univ.toList k
  simpa only [Matrix.one_mul,Finset.prod_map_toList] using h

end BUFM.Diagonal

end

noncomputable section
namespace BUFM.Diagonal
open Polynomial Matrix RegularAction Jacquet

variable {Λ J : Type*} [CommRing Λ] [Fintype J] [DecidableEq J]

set_option maxHeartbeats 2300000

variable {B R ι α Δ : Type*} [CommRing B] [CommRing R]
  [Fintype ι] [DecidableEq ι] [Fintype Δ] [DecidableEq Δ] [CommGroup Δ]

theorem graph_coefficients [Fintype α] [Algebra B R] {m N : ℕ} [NeZero m]
    (δ u : Δ →* Mat Δ ι B) (hc : ∀ g h, Commute (u g) (δ h))
    (Q : RegularAction.Quotient (twist δ u hc))
    (τ : Matrix J J Λ →+* Mat Δ ι B) (φ : R →+* Mat Δ ι B)
    (D U : α → Matrix J J Λ) (hD : ∀ i, IsUnit (D i)) (hU : ∀ i, IsUnit (U i))
    (d : α → Δ) (hd : ∀ i, d i ^ m = 1) (hδ : ∀ i, τ (D i) = δ (d i))
    (x : α → Rˣ) (hx : ∀ i, τ (U i) = φ (x i))
    (v : Fin N → B) (hy : ∀ i, u (d i) = φ (value v (x i : R)))
    (h₁ : ∀ i g, Commute (δ g) (φ (x i))) (h₂ : ∀ i g, Commute (u g) (φ (x i)))
    (a b : ℤ) (k : ℕ) :
    Q.π * τ ((orderedPoly (fun i ↦ ipow (D i) b * ipow (U i) a)
      Finset.univ.toList).map (fun p ↦ p.coeff k)) =
    Q.π * φ ((∏ i, (X - C (value v (x i : R) ^ (b % (m : ℤ)).toNat *
      ((x i^a : Rˣ) : R)))).coeff k) := by
  rw [← Finset.prod_map_toList]
  refine descend_coeff _ _ τ φ Q.π ?_ _ _
  intro i
  exact signed_factor δ u hc Q τ φ (hD i) (hU i) (hd i)
      (hδ i) (x := x i) (hx i) (hy i) (h₁ i) (h₂ i) a b

end BUFM.Diagonal

end
end


-- Positive.OneCoefficientPolynomialBeforeTakingTheWeylImage
section



/-! # Uniform polynomial evaluation on the original graph quotient -/
noncomputable section
namespace BUFM.Diagonal
open Polynomial Matrix RegularAction Jacquet

variable {Λ J : Type*} [CommRing Λ] [Fintype J] [DecidableEq J]

set_option maxHeartbeats 2300000

variable {B R ι α Δ : Type*} [CommRing B] [CommRing R]
  [Fintype ι] [DecidableEq ι] [Fintype Δ] [DecidableEq Δ] [CommGroup Δ]

variable {V : Type*} [CommRing V] [Algebra B V] [Algebra B R]
    [Fintype α] {m N : ℕ} [NeZero m]
/-- The polynomial is independent of the coefficient algebra, its
matrix realization and the operator lattice. The two sides can be
compared after the quotient and before taking the Weyl image. -/
theorem graph_word (α : Type*) [Fintype α] (m : ℕ) [NeZero m]
    (v : Fin N → B) (a b : ℤ) (k : ℕ) :
    ∃ P : MvPolynomial (Fin (Fintype.card α)) B,
    ∀ (δ u : Δ →* Mat Δ ι B) (hc : ∀ g h, Commute (u g) (δ h))
      (Q : RegularAction.Quotient (twist δ u hc))
      (τ : Matrix J J Λ →+* Mat Δ ι B) (φ : R →+* Mat Δ ι B)
      (f : V →+* Mat Δ ι B)
      (D U : α → Matrix J J Λ) (_ : ∀ i, IsUnit (D i)) (_ : ∀ i, IsUnit (U i))
      (d : α → Δ) (_ : ∀ i, d i ^ m = 1) (_ : ∀ i, τ (D i) = δ (d i))
      (x : α → Rˣ) (_ : ∀ i, τ (U i) = φ (x i))
      (_ : ∀ i, u (d i) = φ (value v (x i : R)))
      (_ : ∀ i g, Commute (δ g) (φ (x i))) (_ : ∀ i g, Commute (u g) (φ (x i)))
      (_ : ∀ z, f (algebraMap B V z) = φ (algebraMap B R z))
      (e : V) (c : ℕ → V)
      (_ : e * ((-1 : V) ^ Fintype.card α * c 0) = 1)
      (_ : ∀ n, f (c n) = τ ((orderedPoly U Finset.univ.toList).map (fun p ↦ p.coeff n))),
    Q.π * τ ((orderedPoly (fun i ↦ ipow (D i) b * ipow (U i) a)
      Finset.univ.toList).map (fun p ↦ p.coeff k)) =
    Q.π * f (elementary_word α e c a P) := by
  obtain ⟨P,hP⟩ := elementary_laurent α v a (b % (m : ℤ)).toNat k
  refine ⟨P,?_⟩
  intro δ u hc Q τ φ f D U hD hU d hd hδ x hx hy h₁ h₂ h e c he hC
  have h' (n : ℕ) : f (c n) = φ ((∏ i, (X - C (x i : R))).coeff n) :=
    (hC n).trans (regular_coeff τ φ U (fun i ↦ (x i : R)) hx n)
  rw [graph_coefficients δ u hc Q τ φ D U hD hU d hd hδ x hx v hy h₁ h₂,
    hP R x,word_image f φ h e c x he h']

end BUFM.Diagonal

end
end


-- BUFM.LatticePlaces
section




set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Curve.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace SinglePrime
variable (P : SinglePrime U V) (T : Transversal e J)
open HalfAction Polar Catalogue Catalogue.FullSpace Ordinary
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : DualHalf (P.model T) H τ) (E : Multiplier H τ η O)
    (Z : SplitOver j τ W.emb σ c) (D : Small P T j O τ η k N)
variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

variable (hu : LocalChoice W σ N S₀ S) (hk : 1 ≤ k)


structure AtPlaces (r : Reps X (Rows (J × Fin n) O) U.D.D) : Prop where
  cont : ∀ i, Tame.TrivialLift (r i)
  values : ∀ i (g : X.oldGroup i), (r i g) = (lattice L E Z.source g.val).mat

include D hu hk in
omit [NumberField A] in
theorem at_places (X : Catalogue S T₀) (hl : AdicPoints (lattice L E Z.source)) :
    ∃ r : Reps X (Rows (J × Fin n) O) U.D.D, P.AtPlaces T L E Z r := by
  have hv := LocalChoice.trivial P T L E Z D hu hk (X := X)
  have ht (i : T₀) (g : X.oldGroup i) : (lattice L E Z.source g.val).tag = 1 :=
    congrArg Point.tag (hv i g)
  let r : Reps X (Rows (J × Fin n) O) U.D.D := fun i ↦
    { toFun g := (lattice L E Z.source g.val).mat
      map_one' := by rw [Subgroup.coe_one,map_one]; rfl
      map_mul' g y := by
        rw [Subgroup.coe_mul,map_mul,Point.positive _ _ (by rw [ht,map_one])] }
  refine ⟨r,fun i ↦ ⟨?_,fun g ↦ Units.ext ?_⟩,fun _ _ ↦ rfl⟩
  · exact fun m ↦ ((hl m).comp_continuous continuous_subtype_val).comp Point.mat
  · have hh := DFunLike.congr_fun (agreement L E Z.source) g.val
    have he := congrArg (fun x ↦ x.mat.val) hh
    change (residue U.D.D).mapMatrix (lattice L E Z.source g.val).mat.val = 1
    exact he.symm.trans (congrArg (fun x ↦ x.mat.val) (residual_of_level L E Z.source hk (hv i g)))

end SinglePrime
end BUFM.Reduction

end
end


-- BUFM.SplitAligned
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Curve.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace SinglePrime
variable (P : SinglePrime U V) (T : Transversal e J)
open HalfAction Polar Catalogue Catalogue.FullSpace Ordinary
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : DualHalf (P.model T) H τ) (E : Multiplier H τ η O)
    (Z : SplitOver j τ W.emb σ c) (D : Small P T j O τ η k N)
variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

variable (hu : LocalChoice W σ N S₀ S) (hk : 1 ≤ k)
variable {r : Reps X (Rows (J × Fin n) O) U.D.D} (hr : P.AtPlaces T L E Z r)
    (hf : ∀ d, j (e d) = V.emb d) (hH : H = (epsilon F p).ker.comap j)
    (hI : FullInertia F p) (hc : (epsilon F p).ker ≤ j.range)


include hu hr in
omit [NumberField A] in
theorem aligned {i : T₀} {o : Index (Rows (J × Fin n) O)}
    {Y : GL (Rows (J × Fin n) O) U.D.D}
    (hy : P.Preserves T j N (W.pullPrime (X.w i)) τ η o Y) :
    AlignedFlag (fun g : X.oldGroup i ↦ InertiaAt (X.w i) g.val) (r i) o Y := by
  have h (g : X.oldGroup i) : Supports o Y (r i g).val ∧
      (InertiaAt (X.w i) g.val → Inert Y (r i g).val) := by
    obtain ⟨hp,hn⟩ := hu.split _ (X.primes i).property _ (X.above i) _ g.property
    have hm : Z.part g.val ∈ localSlice j N (W.pullPrime (X.w i)) := by
      rw [localSlice,Subgroup.mem_comap,Z.pos hp]
      exact ⟨W.decomp_down g.property,hn⟩
    have hh := hy _ hm
    rw [hr.values i g,lattice_at L E Z.source hp]
    refine ⟨hh.1,fun hi ↦ hh.2 ?_⟩
    rw [inertSlice,Subgroup.mem_comap,Z.pos hp]
    exact W.inert_down hi
  exact ⟨fun x ↦ (h x).1,fun x ↦ (h x).2⟩

include hu hr hf D in
theorem unramifies {i : T₀} (hx : (p : OK A) ∉ (X.primes i).val.val)
    {g : X.oldGroup i} (hg : InertiaAt (X.w i) g.val) : r i g = 1 := by
  obtain ⟨hp,hn⟩ := hu.split _ (X.primes i).property _ (X.above i) _ g.property
  rw [hr.values i g,P.local_away T L E Z D hf hx (X.above i) hg hp hn]
  rfl
end SinglePrime
end BUFM.Reduction

end
end


-- BUFM.SiteChoices
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Curve.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace SinglePrime
variable (P : SinglePrime U V) (T : Transversal e J)
open HalfAction Polar Catalogue Catalogue.FullSpace Ordinary
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : DualHalf (P.model T) H τ) (E : Multiplier H τ η O)
    (Z : SplitOver j τ W.emb σ c) (D : Small P T j O τ η k N)
variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

variable (hu : LocalChoice W σ N S₀ S) (hk : 1 ≤ k)
variable {r : Reps X (Rows (J × Fin n) O) U.D.D} (hr : P.AtPlaces T L E Z r)
    (hf : ∀ d, j (e d) = V.emb d) (hH : H = (epsilon F p).ker.comap j)
    (hI : FullInertia F p) (hc : (epsilon F p).ker ≤ j.range)

variable {b : ℕ} {R : Type u} [CommRing R]
    {Y : FullSpace X p b (Rows (J × Fin n) O) R}
    (hY : Positioned Y)

include hu hr hf D hY

theorem special_of_frames {Z₁ : Y.Frames U.D.D}
    (h : ∀ i : Y.t, AlignedFlag (actualInertia X i) (r i) (Y.idx i) (Z₁ i)) :
    Y.Special r Z₁ ∧ ∀ (S₁ : Y.Directions) (w : Y.WeightIndex), prescribed S₁ r Z₁ w = 1 := by
  refine ⟨hY.special hr.cont h (fun i ↦ ?_),hY.weights hr.cont h⟩
  exact P.unramifies T L E Z D hu hr hf (hY.off_p i) (Y.away i).pair.inert

include hH hI hc

theorem mobile_place (i : Y.t) (o : Index (Rows (J × Fin n) O)) :
    ∃ B : GL (Rows (J × Fin n) O) U.D.D, On (parts (HalfAction.coarse (P.model T) H)) B.val ∧
      AlignedFlag (actualInertia X i) (r i) o B := by
  have hw := W.above_below (X.above i)
  have hx := (FieldView.residue_below (F := F) (X.primes i).val p).mpr (hY.on_p i)
  obtain ⟨B,hb,hy⟩ := P.mobile_basis T Z.faithful hf L hH Z.conj D hI hc hw hx o
  exact ⟨B,hb,P.aligned T L E Z hu hr hy⟩

theorem fixed_place [IsEmpty O] (i : Y.t) (a : Bool) :
    ∃ B : Anchored (PairedModel.half (O := O)) (parts (HalfAction.coarse (P.model T) H))
      a U.D.D, AlignedFlag (actualInertia X i) (r i) B.idx B.U := by
  have hw := W.above_below (X.above i)
  have hx := (FieldView.residue_below (F := F) (X.primes i).val p).mpr (hY.on_p i)
  obtain ⟨B,hy⟩ := P.fixed_basis T Z.faithful hf L hH Z.conj D hI hc hw hx a
  exact ⟨B,P.aligned T L E Z hu hr hy⟩

end SinglePrime
end BUFM.Reduction

end
end


-- BUFM.IntegralPlans
section



set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Curve.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace SinglePrime
variable (P : SinglePrime U V) (T : Transversal e J)
open HalfAction Polar Catalogue Catalogue.FullSpace Ordinary
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : DualHalf (P.model T) H τ) (E : Multiplier H τ η O)
    (Z : SplitOver j τ W.emb σ c) (D : Small P T j O τ η k N)
variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

variable (hu : LocalChoice W σ N S₀ S) (hk : 1 ≤ k)
variable {r : Reps X (Rows (J × Fin n) O) U.D.D} (hr : P.AtPlaces T L E Z r)
    (hf : ∀ d, j (e d) = V.emb d) (hH : H = (epsilon F p).ker.comap j)
    (hI : FullInertia F p) (hc : (epsilon F p).ker ≤ j.range)

variable {b : ℕ} {R : Type u} [CommRing R]
    {Y : FullSpace X p b (Rows (J × Fin n) O) R}
    (hY : Positioned Y)

open Flags

include D hu hr hf hH hI hc hY

theorem mobile_plan :
    Nonempty (MobilePlan Y (parts (HalfAction.coarse (P.model T) H)) r) := by
  choose B hb h using fun i : Y.t ↦ P.mobile_place T L E Z D hu hr hf hH hI hc hY i (Y.idx i)
  have hu' := P.special_of_frames T L E Z D hu hr hf hY (Z₁ := B) h
  exact ⟨⟨B,hb,hu'.1,hu'.2⟩⟩

variable {V' B' : Type u} [IsLocalRing R]

theorem odd_plan [IsEmpty O] (M : Quartering Y.deg V' B')
    (hm : ∀ v b, M.fixed v b ∈ Y.t)
    (ι₀ : ResidueField U.D.D →+* ResidueField R) :
    ∃ a : ∀ b, HalfOrder (PairedModel.half (ι := J × Fin n) (O := O)) b,
      Nonempty (OddPlan Y M (parts (HalfAction.coarse (P.model T) H)) a r ι₀) := by
  have hx (b : Bool) : ∃ i : Rows (J × Fin n) O, PairedModel.half i = b := by
    cases b
    · exact ⟨right L.origin,rfl⟩
    exact ⟨left L.origin,rfl⟩
  let a := fun b ↦ Classical.choice (HalfOrder.choose _ (hx b))
  choose C hC using fun i : Y.t ↦ P.fixed_place T L E Z D hu hr hf hH hI hc hY i (M.side i)
  choose B hB hv using fun i : Y.t ↦ P.mobile_place T L E Z D hu hr hf hH hI hc hY i
    (a (M.side i)).idx
  let o := oddOrders M (anchoredCharts M C ι₀) a (parts (HalfAction.coarse (P.model T) H))
  have he := P.special_of_frames T L E Z D hu hr hf (hY.orders o)
    (Z₁ := selectFrame M C B) (select_aligned M C ι₀ a B hC hv)
  exact ⟨a,⟨⟨anchoredCharts M C ι₀,selectFrame M C B,fixed_charts M C ι₀ hm,
    select_mobile M C B hB,select_fixed M C ι₀ B,he.1,he.2⟩⟩⟩
end SinglePrime
end BUFM.Reduction

end
end


-- BUFM.FiniteOverExtension
section

set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Curve.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace SinglePrime
variable (P : SinglePrime U V) (T : Transversal e J)
open HalfAction
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : DualHalf (P.model T) H τ) (E : Multiplier H τ η O)

variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

open Polar Avoidance
variable {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] {V' : FieldView A K}
    (B : CMStep j τ W V' X)
    [Fintype (Cells (parts (O := O) (coarse (P.model T) H)))]
    (D : Lock p j (P.model T) H τ η O)

theorem by_cosets {M E' Q : Type*} [Monoid M] [Group E'] [Group Q] (r : G →* M)
    (s : Q →* E') [Finite (E' ⧸ s.range)] (a : G →* E')
    (h : (r '' { g | a g ∈ s.range }).Finite) : (Set.range r).Finite := by
  let y : G → E' ⧸ s.range := fun g ↦ a g
  choose z hz using fun u : Set.range y ↦ u.property
  apply (((Set.finite_range (r ∘ z)).prod h).image (fun w ↦ w.1 * w.2)).subset
  rintro _ ⟨g,rfl⟩
  let u : Set.range y := ⟨_,Set.mem_range_self g⟩
  have hm : a ((z u)⁻¹*g) ∈ s.range := by
    rw [map_mul,map_inv]
    exact QuotientGroup.eq.mp (hz u)
  exact ⟨(r (z u),r ((z u)⁻¹*g)),⟨Set.mem_range_self u,⟨_,hm,rfl⟩⟩,by
    change r (z u) * r ((z u)⁻¹*g) = r g
    rw [← map_mul,mul_inv_cancel_left]⟩

omit [Fintype (Cells (parts (O := O) (coarse (P.model T) H)))] in
theorem infinite_lattice :
    ¬ (Set.range (lattice L E B.source)).Finite := by
  intro h
  haveI := (W.tower V').finite
  apply PairedModel.infinite O τ η L.infinite
  apply by_cosets _ (W.tower V').emb j
  apply (h.image (fun z ↦ z.mat.val)).subset
  rintro _ ⟨g,⟨x,hx⟩,rfl⟩
  obtain ⟨hp,he⟩ := B.value x
  refine ⟨_,Set.mem_range_self (V'.emb x),?_⟩
  exact (lattice_at L E B.source hp).trans
    (congrArg (PairedModel.matrix O (P.model T) τ η) (B.faithful (he.trans hx)))
end SinglePrime
end BUFM.Reduction

end
end


-- BUFM.MeasuredLattice
section




set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Curve.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace SinglePrime
variable (P : SinglePrime U V) (T : Transversal e J)
open HalfAction
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : DualHalf (P.model T) H τ) (E : Multiplier H τ η O)

variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

open Polar Avoidance
variable {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] {V' : FieldView A K}
    (B : CMStep j τ W V' X)
    [Fintype (Cells (parts (O := O) (coarse (P.model T) H)))]
    (D : Lock p j (P.model T) H τ η O)

open Primes.Marking Catalogue Catalogue.FullSpace
variable (hm : Small P T j O τ η D.n N) (hb : BadPlaces N p S₀)
    (hu : LocalChoice W B.sign N S₀ S)

include hm hb hu in
omit [NumberField K] in
theorem lattice_exact (hf : ∀ d, j (e d) = V.emb d) (hl : AdicPoints (lattice L E B.source)) :
    ExactLift (reduced L E B.source) S (lattice L E B.source) (RingHom.id _) := by
  refine ⟨hl,fun v hv ↦ LocalChoice.clear P T L E B.split hm hb hu hf
    (fun hp ↦ hv (hu.contains hb _ hp)),shared_tag L E B.source,fun x i m ↦ ?_⟩
  exact congrArg (fun z ↦ z.mat.val i m) (DFunLike.congr_fun (agreement L E B.source) x).symm

end SinglePrime
end BUFM.Reduction

end
end
