import CoreBatch00737
import CoreBatch00202
import BUFM.QuadraticSign
import CoreBatch00209
import Mathlib.RingTheory.FractionalIdeal.Norm
import CoreBatch00191
import CoreBatch00236
import BUFM.LocalPrimes
import Mathlib.RingTheory.Smooth.Basic
import CoreBatch00231
import CoreBatch00726
import BUFM.RealOrigin
import CoreBatch00732
import CoreBatch00198


-- Positive.ImaginaryAvoidance
section


/-! # Imaginary quadratic extensions disjoint from the required field -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes
universe u v w
set_option maxHeartbeats 1200000


variable {K : Type u} [Field K] [NumberField K]
open scoped IntermediateField

open Avoidance
variable {F : Type u} [Field F] [NumberField F] [Algebra F K]

omit [NumberField F] in
theorem imaginary_avoid (F : Type u) [Field F] [Algebra F K]
    {C : AlgebraicField K} (hC : FiniteDimensional K C) :
    ∃ (N : Type u) (_ : Field N) (_ : NumberField N) (_ : Algebra K N)
      (_ : Algebra F N) (_ : IsScalarTower F K N) (Q : FieldView K N),
      Nonreal N ∧ finrank K N = 2 ∧ Q.subfield.fieldRange ⊓ C = ⊥ := by
  haveI : NumberField C := NumberField.of_module_finite K C
  obtain ⟨p,hp⟩ := nonsquare_prime C
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-(p.val : AlgebraicClosure K)) (show 0 < 2 by decide)
  have h (y : AlgebraicClosure K) (hy : y^2 = -(p.val : AlgebraicClosure K)) : y ∉ C := by
    intro hc
    exact hp ⟨y,hc⟩ (Subtype.ext hy)
  have ha := Algebra.IsIntegral.isIntegral (R := K) z
  have hn : z ∉ (⊥ : AlgebraicField K) := fun ht ↦ h z hz ((bot_le : (⊥ : AlgebraicField K) ≤ C) ht)
  let N := K⟮z⟯
  haveI : FiniteDimensional K N := adjoin.finiteDimensional ha
  haveI : NumberField N := NumberField.of_module_finite K N
  let q : N := ⟨z,mem_adjoin_simple_self K z⟩
  have hq : q^2 = -(p.val : N) := Subtype.ext hz
  have hd : finrank K N = 2 := adjoin_negative ha hn hz
  let Q := choose K N
  refine ⟨N,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    Q,imaginary_of_square p.prop.pos hq,hd,?_⟩
  let e := AlgEquiv.ofInjectiveField Q.subfield
  haveI : FiniteDimensional K Q.subfield.fieldRange :=
    FiniteDimensional.of_surjective e.toLinearMap e.surjective
  apply disjoint_degree_two (e.toLinearEquiv.finrank_eq.symm.trans hd)
  intro hh
  apply h (Q.subfield q) _ (hh ⟨q,rfl⟩)
  rw [← map_pow,hq,map_neg,map_natCast]

end BUFM.Reduction.FieldView

end
end


-- Positive.CMInvolution
section




/-! # The common conjugation on a totally imaginary quadratic extension -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField Classical
variable (c : K ≃ₐ[ℚ] K)

open Module Reduction PositiveBG.Completions
variable {H : Type u} [Field H] [NumberField H] [Algebra H K]

theorem same_other {S : Type*} {a b d : S} (h : Nat.card S = 2)
    (hb : b ≠ a) (hd : d ≠ a) : b = d := by
  obtain ⟨x,y,_,he⟩ := Nat.card_eq_two_iff.mp h
  have hv (z : S) : z = x ∨ z = y := by
    change z ∈ ({x,y} : Set S)
    rw [he]
    trivial
  rcases hv a with rfl|rfl <;> rcases hv b with rfl|rfl <;>
    rcases hv d with rfl|rfl <;> first | rfl | contradiction

theorem conjugates_over_real (hr : RealBase H) (hi : Nonreal K)
    (hd : finrank H K = 2) (σ : K ≃ₐ[H] K) (hσ : σ ≠ 1) :
    ActsAsConjugation (σ.restrictScalars ℚ) := by
  intro φ x
  letI : Algebra H ℂ := (φ.comp (algebraMap H K)).toAlgebra
  haveI : FiniteDimensional H K := Module.finite_of_finrank_pos (by omega)
  let j : K →ₐ[H] ℂ := ⟨φ,fun _ ↦ rfl⟩
  let l : K →ₐ[H] ℂ := ⟨(starRingEnd ℂ).comp φ,hr (φ.comp (algebraMap H K))⟩
  have h₁ : j.comp σ.toAlgHom ≠ j := by
    intro he
    exact hσ (AlgEquiv.ext fun y ↦ φ.injective (DFunLike.congr_fun he y))
  have h₂ : l ≠ j := by
    obtain ⟨y,hy⟩ := hi φ
    exact fun he ↦ hy (DFunLike.congr_fun he y)
  have h := same_other (by rw [Nat.card_eq_fintype_card,AlgHom.card,hd]) h₁ h₂
  exact DFunLike.congr_fun h x

theorem cm_involution (hr : RealBase H) (hi : Nonreal K) (hd : finrank H K = 2) :
    ∃ c : K ≃ₐ[ℚ] K, ActsAsConjugation c := by
  letI : Algebra.IsQuadraticExtension H K := ⟨hd⟩
  have hn : Nontrivial (K ≃ₐ[H] K) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [IsGalois.card_aut_eq_finrank,hd]; decide)
  obtain ⟨σ,hσ⟩ := exists_ne (1 : K ≃ₐ[H] K)
  exact ⟨_,conjugates_over_real hr hi hd σ hσ⟩
end BUFM.Dwork.Hecke

end
end


-- Positive.ConjugateLabels
section



/-! # The label on the conjugate embedding is the negative residue -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField Classical
variable (c : K ≃ₐ[ℚ] K)

variable {m : ℕ} [NeZero m] {ζ : K} {ξ : Ω}
    {u : (K →ₐ[ℚ] Ω) → (ZMod m)ˣ}

theorem conjugate_root (hc : ActsAsConjugation c) (h : IsPrimitiveRoot ζ m) :
    c ζ = ζ⁻¹ := by
  let φ : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  apply φ.injective
  rw [hc,map_inv₀]
  exact (Complex.inv_eq_conj ((h.map_of_injective φ.injective).norm'_eq_one (NeZero.ne _))).symm

omit [IsAlgClosed Ω] in
theorem conjugate_indices (hc : ActsAsConjugation c)
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
    (he : ∀ φ, φ ζ = ξ ^ (u φ).val.val)
    (φ : K →ₐ[ℚ] Ω) : u (conjugates c Ω φ) = -u φ := by
  have h : ξ ^ ((u (conjugates c Ω φ)).val.val + (u φ).val.val) = 1 := by
    rw [pow_add,← he,← he]
    change φ (c ζ) * φ ζ = 1
    rw [conjugate_root c hc hz,map_inv₀]
    exact inv_mul_cancel₀ ((map_ne_zero φ).mpr (hz.ne_zero (NeZero.ne _)))
  have hd := (hx.pow_eq_one_iff_dvd _).mp h
  have h₀ := (CharP.cast_eq_zero_iff (ZMod m) m _).mpr hd
  rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at h₀
  exact Units.ext (eq_neg_of_add_eq_zero_left h₀)

omit [IsAlgClosed Ω] in
theorem embedding_indices (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m) :
    ∃ u : (K →ₐ[ℚ] Ω) → (ZMod m)ˣ, ∀ φ, φ ζ = ξ ^ (u φ).val.val := by
  have h (φ : K →ₐ[ℚ] Ω) : ∃ a : (ZMod m)ˣ, φ ζ = ξ ^ a.val.val := by
    have hp := hz.map_of_injective φ.injective
    obtain ⟨i,hi,he⟩ := hx.eq_pow_of_pow_eq_one hp.pow_eq_one
    have hd := (hx.pow_iff_coprime (NeZero.pos m) i).mp (he.symm ▸ hp)
    exact ⟨ZMod.unitOfCoprime i hd,by rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt hi,he];rfl⟩
  choose u hu using h
  exact ⟨u,hu⟩
end BUFM.Dwork.Hecke

end
end


-- Positive.PositiveCMNorm
section


/-! # The norm of a principal fractional ideal in a CM field -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField Classical
variable (c : K ≃ₐ[ℚ] K)

open Finset Reduction

theorem conjugate_product {S : Type*} [Fintype S] (σ : S → S)
    (hσ : Function.Involutive σ) (hf : ∀ x, σ x ≠ x)
    (f : S → ℂ) (hc : ∀ x, f (σ x) = starRingEnd ℂ (f x)) :
    ∃ z : ℂ, ∏ x, f x = z * starRingEnd ℂ z := by
  letI := LinearOrder.lift' (Fintype.equivFin S) (Fintype.equivFin S).injective
  let p (x : S) := x < σ x
  refine ⟨∏ x ∈ univ.filter p, f x,?_⟩
  rw [← prod_filter_mul_prod_filter_not univ p f,map_prod]
  congr 1
  symm
  refine prod_bij (fun x _ ↦ σ x) ?_ (fun _ _ _ _ e ↦ hσ.injective e) ?_ (fun x _ ↦ (hc x).symm)
  · intro x hx
    have h : x < σ x := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,by unfold p;rw [hσ]; exact not_lt.mpr h.le⟩
  intro x hx
  have h : ¬ x < σ x := (mem_filter.mp hx).2
  refine ⟨σ x,mem_filter.mpr ⟨mem_univ _,?_⟩,hσ x⟩
  unfold p
  rw [hσ]
  exact lt_of_le_of_ne (not_lt.mp h) (hf x)

theorem norm_nonnegative (hc : ActsAsConjugation c) (hn : Nonreal K) (x : K) :
    0 ≤ Algebra.norm ℚ x := by
  let σ := conjugates c ℂ
  have ht (φ : K →ₐ[ℚ] ℂ) (t : K) : σ φ t = starRingEnd ℂ (φ t) := hc φ.toRingHom t
  have hi : Function.Involutive σ := by
    intro φ
    ext t
    rw [ht,ht]
    exact star_star _
  have hne (φ : K →ₐ[ℚ] ℂ) : σ φ ≠ φ := by
    obtain ⟨y,hy⟩ := hn φ.toRingHom
    exact fun h ↦ hy ((ht φ y).symm.trans (DFunLike.congr_fun h y))
  obtain ⟨z,hz⟩ := conjugate_product σ hi hne (fun φ ↦ φ x) (fun φ ↦ ht φ x)
  rw [← Algebra.norm_eq_prod_embeddings,Complex.mul_conj] at hz
  have hv : (↑(Algebra.norm ℚ x) : ℝ) = Complex.normSq z := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_ratCast]
    exact hz
  have h : (0 : ℝ) ≤ ↑(Algebra.norm ℚ x) := hv.symm ▸ Complex.normSq_nonneg z
  exact_mod_cast h
end BUFM.Dwork.Hecke

end
end


-- Positive.NormHeckeCharacter
section




/-! # The inverse norm Hecke character in the geometric Frobenius convention -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField Classical
variable (c : K ≃ₐ[ℚ] K)

open Reduction FractionalIdeal
open scoped nonZeroDivisors
variable {v : Place K} {q : ℕ}

def inverseNorm (K : Type u) [Field K] [NumberField K]
    (Ω : Type v) [Field Ω] [CharZero Ω] : Ideals K →* Ωˣ :=
  (Units.map ((algebraMap ℚ Ω).toMonoidHom.comp absNorm.toMonoidHom))⁻¹

omit [IsAlgClosed Ω] in
theorem inverseNorm_value (A : Ideals K) :
    (inverseNorm K Ω A).val = (algebraMap ℚ Ω (absNorm A.val))⁻¹ := by
  rw [inverseNorm,MonoidHom.inv_apply,Units.val_inv_eq_inv_val]
  rfl

theorem inverseNorm_type (hc : ActsAsConjugation c) (hn : Nonreal K) (q : ℕ) :
    InfinityType q (fun _ ↦ -1) (inverseNorm K Ω) := by
  intro x _
  apply Units.ext
  rw [inverseNorm_value,principal,coe_toPrincipalIdeal,absNorm_span_singleton (𝓞 K),
    abs_of_nonneg (norm_nonnegative c hc hn _),Algebra.norm_eq_prod_embeddings ℚ Ω,
    monomial_eval]
  simp only [zpow_neg,zpow_one,Finset.prod_inv_distrib]

def primeIdeal (v : Place K) : Ideals K :=
  Units.mk0 (↑(show Ideal (𝓞 K) from v.val) : FractionalIdeal (𝓞 K)⁰ K)
    ((FractionalIdeal.coeIdeal_ne_zero (R := 𝓞 K) (K := K)).mpr v.prop.2)

omit [IsAlgClosed Ω] in
theorem inverseNorm_prime (v : Place K) :
    (inverseNorm K Ω (primeIdeal v)).val = (Primes.norm v : Ω)⁻¹ := by
  rw [inverseNorm_value,primeIdeal,Units.val_mk0,coeIdeal_absNorm,map_natCast]
  rfl
end BUFM.Dwork.Hecke

end
end


-- Positive.FiltrationOrientation
section



/-! # The cyclotomic embedding and the first Hodge index -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [CharZero Ω] {m : ℕ} [NeZero m] {ζ : K} {ξ : Ω}
    {u : (K →ₐ[ℚ] Ω) → (ZMod m)ˣ}
open Fermat

/-- If the base root maps to ξ^w, an eigenvalue ξ^a has exponent
w⁻¹a relative to that root. In Katz's convention the sum of the
residues gives the second Hodge index. The first is obtained by
negating the exponents. This conversion is an involution. -/
def filtrationIndex (w : (ZMod m)ˣ) : (ZMod m)ˣ := -(w⁻¹)

omit [NeZero m] in
theorem filtrationIndex_neg (w : (ZMod m)ˣ) :
    filtrationIndex (-w) = -filtrationIndex w := by
  rw [filtrationIndex,filtrationIndex,inv_neg]

omit [NeZero m] in
theorem filtrationIndex_twice (w : (ZMod m)ˣ) :
    filtrationIndex (filtrationIndex w) = w := by
  rw [filtrationIndex,filtrationIndex,inv_neg,inv_inv,neg_neg]

omit [NeZero m] in
theorem filtrationIndex_injective : Function.Injective (filtrationIndex (m:=m)) :=
  Function.LeftInverse.injective filtrationIndex_twice

theorem embedding_filtration (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m) :
    ∃ a : (K →ₐ[ℚ] Ω) → (ZMod m)ˣ, ∀ φ, φ ζ = ξ ^ (filtrationIndex (a φ)).val.val := by
  obtain ⟨w,hw⟩ := embedding_indices hz hx
  exact ⟨fun φ ↦ filtrationIndex (w φ),fun φ ↦ by rw [filtrationIndex_twice,hw]⟩

theorem conjugate_filtration (c : K ≃ₐ[ℚ] K) (hc : ActsAsConjugation c)
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
    (he : ∀ φ, φ ζ = ξ ^ (filtrationIndex (u φ)).val.val)
    (φ : K →ₐ[ℚ] Ω) : u (conjugates c Ω φ) = -u φ := by
  apply filtrationIndex_injective
  rw [filtrationIndex_neg]
  exact conjugate_indices (u:=fun φ ↦ filtrationIndex (u φ)) c hc hz hx he φ

end BUFM.Dwork.Hecke

end
end


-- Positive.PrimeIdealAway
section




/-! # Good Frobenius ideals are prime to the ray modulus -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField Classical
variable (c : K ≃ₐ[ℚ] K)

open Reduction FractionalIdeal
open scoped nonZeroDivisors
variable {v : Place K} {q : ℕ}

theorem in_prime_congruent (I : Ideal (𝓞 K)) (hp : I.IsPrime) (hi : I ≠ ⊥)
    (hq : (q : 𝓞 K) ∉ I) : ∃ a ∈ I, a ≠ 0 ∧ (q : 𝓞 K) ∣ a - 1 := by
  have h : I ⊔ Ideal.span {(q:𝓞 K)} = ⊤ := by
    by_contra hn
    have he := ((hp.isMaximal hi).eq_of_le hn le_sup_left).ge
    exact hq ((Ideal.span_singleton_le_iff_mem I).mp (le_trans le_sup_right he))
  obtain ⟨a,ha,b,hb,he⟩ := Ideal.isCoprime_iff_exists.mp (Ideal.isCoprime_iff_sup_eq.mpr h)
  have hb' := Ideal.mem_span_singleton.mp hb
  by_cases hy : a = 0
  · rw [hy,zero_add] at he
    rw [he] at hb'
    obtain ⟨x,hx,hx'⟩ := not_forall₂.mp (mt (Submodule.eq_bot_iff I).mpr hi)
    exact ⟨x,hx,hx',hb'.trans (one_dvd _)⟩
  refine ⟨a,ha,hy,?_⟩
  rw [show a - 1 = -b by rw [← he]; ring]
  exact dvd_neg.mpr hb'

theorem prime_away (h : v ∉ atPrime K q) : primeIdeal v ∈ away K q := by
  obtain ⟨a,ha,ha',hd⟩ := in_prime_congruent v.val v.prop.1 v.prop.2 h
  constructor
  · refine ⟨a,ha',hd,?_⟩
    exact (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mpr ⟨a,ha,rfl⟩
  refine ⟨1,one_ne_zero,by simp,?_⟩
  have h₀ : (primeIdeal v).val ≤ 1 := coeIdeal_le_one
  have hv : 1 ≤ ((primeIdeal v)⁻¹).val := by
    have h' := FractionalIdeal.mul_left_mono ((primeIdeal v)⁻¹).val h₀
    dsimp only at h'
    rwa [mul_one,← Units.val_mul,inv_mul_cancel,Units.val_one] at h'
  change algebraMap (𝓞 K) K 1 ∈ _
  rw [map_one]
  exact hv (one_mem_one _)
end BUFM.Dwork.Hecke

end
end


-- Positive.PullbackHodgeIndex
section


/-! # Pullback eigencharacters and the labelled Hodge weight -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [CharZero Ω] {m : ℕ} [NeZero m] {ζ : K} {ξ : Ω}
    {u : (K →ₐ[ℚ] Ω) → (ZMod m)ˣ}
open Fermat

omit [CharZero Ω] in
theorem pullback_exponent {x : Ω} {w : (ZMod m)ˣ}
    (hx : IsPrimitiveRoot ξ m) (h : x = ξ ^ w.val.val) (a : ZMod m) :
    x ^ ((w⁻¹).val * a).val = ξ ^ a.val := by
  rw [h,← pow_mul,pow_eq_pow_mod _ hx.pow_eq_one]
  have hm : w.val.val * ((w⁻¹).val * a).val ≡ a.val [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,← mul_assoc,Units.mul_inv,one_mul]
  rw [hm,Nat.mod_eq_of_lt (ZMod.val_lt a)]

/-- Katz, Lemma 3.1, for the pullback character. In the convention
HT(ε) = -1 the labelled weight is the first Hodge index. -/
theorem first_hodge {ι : Type u} [Fintype ι] {s : ι → ZMod m} (w : (ZMod m)ˣ)
    (hs : ∑ i, s i = 0) (hi : Function.Injective s) (hn : ∀ i, s i ≠ 0)
    (ho : Odd m) (i : ι) :
    (m:ℤ) - 2 - hodgeAt w⁻¹ s i = hodgeAt (filtrationIndex w) s i :=
  hodge_opposite w⁻¹ hs hi hn ho i

end BUFM.Dwork.Hecke

end
end


-- Positive.AffineApproximation
section



/-! # Affine approximation with avoidance at a finite set of rational primes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Avoidance
open scoped TensorProduct
namespace Specialization
variable {K L : Type u} [Field K] [Field L]

/-- The quotient x / y belongs to the maximal ideal at v, with y nonzero.
Both integrality and membership are expressed in the localization of OK L. -/
def Small (v : Place L) (x y : L) :=
  y ≠ 0 ∧ ∃ a b : OK L, a ∈ v.val ∧ b ∉ v.val ∧ x * b.val = y * a.val

def RealPoints (K A : Type u) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∀ σ : K →+* ℂ, ∃ P : A →+* ℂ, P.comp (algebraMap K A) = σ ∧ ∀ a, star (P a) = P a

/-- A restricted form of BLGGT, Annals (2014), Proposition 3.1.1.
For each rational prime q, the algebraic point in the hypothesis
is defined over a finite extension. Take local Galois closures and impose
that a/b is in the maximal ideal, an invariant open condition at this point.
At the real places take the entire space of real points. -/
def Approximation.{a} : Prop :=
  ∀ (K : Type a) [Field K] [NumberField K], RealBase K →
  ∀ (A : Type a) [CommRing A] [Algebra K A], Algebra.Smooth K A →
    IsDomain (A ⊗[K] AlgebraicClosure K) → RealPoints K A →
  ∀ (S : Finset ℕ) (a b : ℕ → A),
    (∀ q ∈ S, Nat.Prime q ∧ ∃ P : A →ₐ[K] AlgebraicClosure K,
      P (b q) ≠ 0 ∧ P (a q) = (q : AlgebraicClosure K) * P (b q)) →
  ∀ B : AlgebraicField K, FiniteDimensional K B → IsGalois K B →
    ∃ (L : Type a) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (_ : IsGalois K L) (W : FieldView K L) (P : A →ₐ[K] L),
      RealBase L ∧ W.subfield.fieldRange ⊓ B = ⊥ ∧
      ∀ q ∈ S, ∀ v : Place L, Primes.below v = q → Small v (P (a q)) (P (b q))

end Specialization

end BUFM.PositiveBG

end
end


-- Positive.AffineParameter
section


/-! # Finite local witnesses on a cover of the punctured affine line -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Avoidance
open scoped TensorProduct
namespace Specialization
variable {K L : Type u} [Field K] [Field L]

structure Family (K : Type u) [Field K] where
  A : Type u
  [ring : CommRing A]
  [alg : Algebra K A]
  smooth : Algebra.Smooth K A
  connected : IsDomain (A ⊗[K] AlgebraicClosure K)
  degree : ℕ
  pos : 0 < degree
  t : A
  omitted : IsUnit (t ^ degree - 1)
  onto : ∀ z : AlgebraicClosure K, z^degree ≠ 1 →
    ∃ P : A →ₐ[K] AlgebraicClosure K, P t = z

attribute [instance] Family.ring Family.alg

namespace Family
variable (X : Family K) [NumberField K] {q : ℕ}

omit [NumberField K] in
theorem smooth_parameter [Algebra K L] (P : X.A →ₐ[K] L) : (P X.t)^X.degree ≠ 1 := by
  have h := X.omitted.map P
  rw [map_sub,map_one,map_pow,isUnit_iff_ne_zero,sub_ne_zero] at h
  exact h

theorem nonroot (X : Family K) (hq : q.Prime) :
    (q : AlgebraicClosure K)^X.degree ≠ 1 := by
  rw [← Nat.cast_pow,← Nat.cast_one (R := AlgebraicClosure K),Ne,Nat.cast_inj]
  exact (one_lt_pow₀ hq.one_lt X.pos.ne').ne'

theorem positive (hq : q.Prime) :
    ∃ P : X.A →ₐ[K] AlgebraicClosure K, P 1 ≠ 0 ∧ P X.t = (q : AlgebraicClosure K) * P 1 := by
  obtain ⟨P,hP⟩ := X.onto _ (X.nonroot hq)
  exact ⟨P,by rw [map_one]; exact one_ne_zero,by rw [map_one,mul_one,hP]⟩

theorem negative (hq : q.Prime) :
    ∃ P : X.A →ₐ[K] AlgebraicClosure K,
    P X.t ≠ 0 ∧ P 1 = (q : AlgebraicClosure K) * P X.t := by
  have hn : (q : AlgebraicClosure K) ≠ 0 := by exact_mod_cast hq.ne_zero
  obtain ⟨P,hP⟩ := X.onto (q : AlgebraicClosure K)⁻¹
    (by rw [inv_pow,Ne,inv_eq_one]; exact X.nonroot hq)
  exact ⟨P,by rw [hP]; exact inv_ne_zero hn,by rw [map_one,hP,mul_inv_cancel₀ hn]⟩

end Family

end Specialization

end BUFM.PositiveBG

end
end


-- Positive.FurtherPrime
section


/-! # A further odd place and the three signs of the Dwork parameter -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Avoidance
open scoped TensorProduct
namespace Specialization
variable {K L : Type u} [Field K] [Field L]

variable {p ℓ r : ℕ}

structure Further (p ℓ m : ℕ) (bad : Set ℕ) (r : ℕ) : Prop where
  prime : r.Prime
  odd : 2 < r
  away : r ≠ p
  aux : r ≠ ℓ
  degree : m < r
  fresh : r ∉ bad

theorem further (p ℓ m : ℕ) {bad : Set ℕ} (h : bad.Finite) :
    ∃ r, Further p ℓ m bad r := by
  obtain ⟨d,hd⟩ := h.bddAbove
  obtain ⟨r,hr,hrp⟩ := Nat.exists_infinite_primes (p+ℓ+m+d+3)
  exact ⟨r,hrp,by omega,by omega,by omega,by omega,fun h ↦ not_le_of_gt (show d < r by omega) (hd h)⟩

structure Signs (p ℓ r : ℕ) (t : L) : Prop where
  target : ∀ v : Place L, Primes.below v = p → Small v 1 t
  further : ∀ v : Place L, Primes.below v = r → Small v 1 t
  auxiliary : ∀ v : Place L, Primes.below v = ℓ → Small v t 1

namespace Family
variable (X : Family K) [NumberField K]

def num (ℓ q : ℕ) : X.A := if q = ℓ then X.t else 1
def den (ℓ q : ℕ) : X.A := if q = ℓ then 1 else X.t

theorem local_points (hp : p.Prime) (hl : ℓ.Prime) (hr : r.Prime) :
    ∀ q ∈ ({p,ℓ,r} : Finset ℕ), q.Prime ∧
      ∃ P : X.A →ₐ[K] AlgebraicClosure K,
      P (X.den ℓ q) ≠ 0 ∧ P (X.num ℓ q) = (q : AlgebraicClosure K) * P (X.den ℓ q) := by
  intro q hq
  have h : q.Prime := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> assumption
  refine ⟨h,?_⟩
  by_cases he : q = ℓ
  · simp only [den,num,if_pos he]
    exact X.positive h
  simp only [den,num,if_neg he]
  exact X.negative h

end Family

end Specialization

end BUFM.PositiveBG

end
end


-- Positive.SignedSpecialization
section


/-! # Simultaneous specialization at the target, auxiliary and further prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Avoidance
open scoped TensorProduct
namespace Specialization
variable {K L : Type u} [Field K] [Field L]

namespace Family
variable (X : Family K) [NumberField K] {p ℓ r : ℕ} {bad : Set ℕ} {B : AlgebraicField K}

theorem specialize (M : Approximation.{u}) (hK : RealBase K) (hX : RealPoints K X.A)
    (hp : p.Prime) (hl : ℓ.Prime) (hne : p ≠ ℓ) (hr : Further p ℓ X.degree bad r)
    (hf : FiniteDimensional K B) (hg : IsGalois K B) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (_ : IsGalois K L) (W : FieldView K L) (P : X.A →ₐ[K] L),
      RealBase L ∧ W.subfield.fieldRange ⊓ B = ⊥ ∧ Signs p ℓ r (P X.t) := by
  obtain ⟨L,f,n,a,g,W,P,hL,hd,hs⟩ :=
    M K hK X.A X.smooth X.connected hX _ _ _ (X.local_points hp hl hr.prime) B hf hg
  refine ⟨L,f,n,a,g,W,P,hL,hd,?_⟩
  constructor
  · simpa only [num,den,if_neg hne,map_one] using hs p (by simp)
  · simpa only [num,den,if_neg hr.aux,map_one] using hs r (by simp)
  simpa [num,den] using hs ℓ (by simp)

end Family

end Specialization

end BUFM.PositiveBG

end
end


-- Positive.SpecializationPlaces
section





/-! # Archimedean descent and a Frobenius above the further prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Avoidance
open scoped TensorProduct
namespace Specialization
variable {K L : Type u} [Field K] [Field L]

variable [NumberField K]

theorem real_points (hK : RealBase K) (A : Type u) [CommRing A] [Algebra K A]
    (h : ∀ (σ : K →+* ℂ) (c : GK K), RealLift σ c →
      ∃ P : A →ₐ[K] AlgebraicClosure K, ∀ a, actOn c (P a) = P a) : RealPoints K A := by
  intro σ
  obtain ⟨c,hc⟩ := real_at (hK σ)
  obtain ⟨P,hP⟩ := h σ c hc
  obtain ⟨ι,he,hg⟩ := hc.lift
  refine ⟨ι.comp P.toRingHom,?_,?_⟩
  · apply RingHom.ext
    intro x
    change ι (P (algebraMap K A x)) = σ x
    rw [P.commutes,he]
  intro x
  change star (ι (P x)) = ι (P x)
  rw [← hg,hP]

theorem at_prime (A : Arithmetic.{u}) (K : Type u) [Field K] [NumberField K]
    {q : ℕ} (hq : q.Prime) : ∃ z : Frobenius K, Primes.below z.v = q := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨v,_,hv⟩ := FieldView.place_over K q
  obtain ⟨w,hw⟩ := prime_above v
  obtain ⟨g,hg⟩ := A.fields.frobenius K v w hw
  exact ⟨⟨v,w,g,hg⟩,hv⟩

end Specialization

end BUFM.PositiveBG

end
end


-- Positive.EtaleLine
section


/-! # Finite étale sets on the affine line with the roots of unity removed -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK K}
    {Y : Type u} {ρ : Γ →* Equiv.Perm Y} {m : ℕ}

/-- The fibre functor at a geometric point over a rational parameter, using
a specified path from the base point. -/
structure EtaleFibre (ρ : Γ →* Equiv.Perm Y) (X : Specialization.Family K)
    (j : GK H →* Γ) (t : H) where
  e : Y ≃ {P : X.A →ₐ[K] AlgebraicClosure H // P X.t = algebraMap H _ t}
  equivariant : ∀ (g : GK H) (y : Y) (a : X.A),
    actOn g ((e y).val a) = (e (ρ (j g) y)).val a

/-- The zero section and paths to geometric points over number fields.
These choices precede the choice of a finite set or local system. -/
structure LinePaths (pr : Γ →* GK K) (m : ℕ) where
  zero : GK K →* Γ
  proj : ∀ x, pr (zero x) = x
  cont : Continuous zero
  path : ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H],
    FieldView K H → ∀ t : H, t^m ≠ 1 → (GK H →* Γ)
  continuous : ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H]
    (W : FieldView K H) (t : H) (ht : t^m ≠ 1), Continuous (path W t ht)
  square : ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H]
    (W : FieldView K H) (t : H) (ht : t^m ≠ 1) (g : GK H), pr (path W t ht g) = W.emb g

namespace LinePaths

structure Model (P : LinePaths pr m) (ρ : Γ →* Equiv.Perm Y) where
  X : Specialization.Family K
  degree : X.degree = m
  zero : EtaleFibre ρ X P.zero (0 : K)
  fibre : ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H]
    (W : FieldView K H) (t : H) (ht : t^m ≠ 1), EtaleFibre ρ X (P.path W t ht) t

/-- The geometrically transitive part of the classification of finite
étale covers by finite continuous fundamental group sets. -/
def Classifies (P : LinePaths pr m) : Prop :=
  ∀ (Y : Type u) [Finite Y] [Nonempty Y] (ρ : Γ →* Equiv.Perm Y),
    IsLocallyConstant ρ → (∀ x y : Y, ∃ g ∈ pr.ker, ρ g x = y) →
      Nonempty (P.Model ρ)

end LinePaths

end BUFM.PositiveBG

end
end


-- Positive.BlocksOver
section





/-! # Persistence of a full inertia block under extension of the ground field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Avoidance
open scoped TensorProduct
namespace Specialization
variable {K L : Type u} [Field K] [Field L]

open SingleBlock SinglePlace
variable {ι k : Type u} [Field k] [Fintype ι] [LinearOrder ι]
  {T : GK K →* GL ι k} {q : ℕ}

def BlocksOver (q : ℕ) (T : GK K →* GL ι k) : Prop :=
  ∀ v : Place K, Primes.below v = q → ∀ w, Above w v →
    ∃ g : GK K, InertiaAt w g ∧ SingleBlock.Block (T g)

theorem BlocksOver.at_frobenius (h : BlocksOver q T) {z : Frobenius K}
    (hz : Primes.below z.v = q) : InertiaBlock T z := by
  obtain ⟨g,hg,he⟩ := h z.v hz z.w z.frob.1
  exact ⟨⟨g,hg⟩,he⟩

theorem BlocksOver.restrict [NumberField K] [NumberField L] [Algebra K L] [CharZero k]
    (h : BlocksOver q T) (W : FieldView K L) : BlocksOver q (T.comp W.emb) := by
  intro v hv w hw
  obtain ⟨g,hg,he⟩ := h _ ((RationalSet.same K v).trans hv) _ (W.above_below hw)
  have hd : W.emb.range.index ≠ 0 := by
    rw [W.index]
    exact (Module.finrank_pos (R := K) (M := L)).ne'
  obtain ⟨m,hm,_,y,hy⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hd g
  refine ⟨y,?_,?_⟩
  · have hg' : InertiaAt (W.pullPrime w) (W.emb y) := by
      rw [hy]
      exact (inertia _).pow_mem hg m
    rwa [W.inert,W.transfer_back] at hg'
  rw [MonoidHom.comp_apply,hy,map_pow]
  exact he.power hm

end Specialization

end BUFM.PositiveBG

end
end


-- Positive.AtInfinity
section



/-! # The minimal polynomial criterion for a single block on inertia -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Avoidance
open scoped TensorProduct
namespace Specialization
variable {K L : Type u} [Field K] [Field L]

open Polynomial SingleBlock SinglePlace
variable {ι k : Type u} [Field k] [Fintype ι] [LinearOrder ι]

theorem minimum_block {A : GL ι k}
    (h : minpoly k (action A) = (X - 1)^Fintype.card ι) : Block A := by
  have hd : (X - 1 : Polynomial k).natDegree = 1 := by
    simpa only [map_one] using natDegree_X_sub_C (1 : k)
  constructor
  · have he := minpoly.aeval k (action A)
    rw [h,map_pow,map_sub,aeval_X,map_one] at he
    rw [Module.finrank_pi]
    exact he
  intro i hi hz
  have he : aeval (action A) ((X - 1 : Polynomial k)^i) = 0 := by
    rw [map_pow,map_sub,aeval_X,map_one,hz]
  have hn : (X - 1 : Polynomial k) ≠ 0 := fun h₀ ↦ by simp [h₀] at hd
  have ht := natDegree_le_of_dvd (minpoly.dvd k (action A) he) (pow_ne_zero _ hn)
  rw [h,natDegree_pow,natDegree_pow,hd,mul_one,mul_one] at ht
  rw [Module.finrank_pi] at hi
  exact not_le_of_gt hi ht

/-- The unipotent assertion in BLGHT, Lemma 5.1(2), with the
residue characteristic away from 2, the family degree and the coefficients. -/
def AtInfinity (m ℓ : ℕ) (t : K) (T : GK K →* GL ι k) :=
  ∀ z : Frobenius K, 2 < Primes.below z.v → m < Primes.below z.v →
    Primes.below z.v ≠ ℓ → Small z.v 1 t →
    ∃ g : inertia z.w, minpoly k (action (T g.val)) = (X - 1)^Fintype.card ι

variable {p ℓ m r : ℕ} {t : K} {T : GK K →* GL ι k} {bad : Set ℕ}

theorem AtInfinity.block (h : AtInfinity m ℓ t T) (hr : Further p ℓ m bad r)
    (ht : Signs p ℓ r t) {z : Frobenius K} (hz : Primes.below z.v = r) : InertiaBlock T z := by
  obtain ⟨g,hg⟩ := h z (hz ▸ hr.odd) (hz ▸ hr.degree) (hz ▸ hr.aux) (ht.further z.v hz)
  exact ⟨g,minimum_block hg⟩

end Specialization

end BUFM.PositiveBG

end
end
