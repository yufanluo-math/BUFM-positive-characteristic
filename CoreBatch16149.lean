import CoreBatch10918
import CoreBatch16136
import Mathlib.Data.Fintype.Units
import CoreBatch16104
import CoreBatch16107
import CoreBatch10919
import CoreBatch16108
import CoreBatch10926


-- RedINArch
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


open Counting NumberField NumberField.InfinitePlace
variable {n : ℕ}

lemma positive_power (hn : 0 < n) (x : components K) (hx : x ∈ positives K) :
    ∃ y : components K, y^n = x := by
  obtain ⟨z,hz,rfl⟩ := positive_log x hx
  refine ⟨Infinity.line hz (n:ℝ)⁻¹,?_⟩
  apply Subtype.ext
  funext j
  apply Units.ext
  change (Complex.exp (((n : ℝ)⁻¹ : ℝ) * z j)) ^ n = Complex.exp (z j)
  rw [← Complex.exp_nat_mul,Complex.ofReal_inv,Complex.ofReal_natCast,← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),one_mul]

lemma real_bound (K : Type u) [Field K] [NumberField K] :
    Nat.card (K →+* ℝ) ≤ nrRealPlaces K := by
  let i (f : K →+* ℝ) : {g : K →+* ℂ // ComplexEmbedding.IsReal g} :=
    ⟨Complex.ofRealHom.comp f,ComplexEmbedding.isReal_iff.mpr
      (RingHom.ext (fun x => Complex.conj_ofReal (f x)))⟩
  have hi : Function.Injective i := by
    intro f g e
    exact RingHom.ext fun x =>
      Complex.ofReal_injective (DFunLike.congr_fun (congrArg Subtype.val e) x)
  rw [← card_real_embeddings,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ hi

def signSet (x : components K) := {τ : K →+* ℝ | 0 < realEval τ x}

lemma positive_ratio {x y : components K} (h : signSet x = signSet y) :
    x/y ∈ positives K := by
  intro t
  have hx : 0 < realEval t x ↔ 0 < realEval t y := Set.ext_iff.mp h t
  have he : realEval t (x/y) * realEval t y = realEval t x := by rw [← map_mul,div_mul_cancel]
  rcases lt_or_gt_of_ne (realEval_ne t y) with hy|hy
  · apply pos_of_mul_neg_left _ hy.le
    rw [he]
    exact lt_of_le_of_ne (not_lt.mp (mt hx.mp (not_lt.mpr hy.le))) (realEval_ne t x)
  exact (mul_pos_iff_of_pos_right hy).mp (he.symm ▸ hx.mpr hy)

lemma covered_arch (K : Type u) [Field K] [NumberField K] (hn : 2 ≤ n) :
    Covered n (n ^ nrRealPlaces K) (components K) := by
  let I := Set.range (signSet (K:=K))
  choose x hx using (fun i : I => i.prop)
  letI := Fintype.ofFinite I
  refine ⟨Finset.univ.image x,?_,?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_univ,← Nat.card_eq_fintype_card]
    have h₁ : Nat.card I ≤ Nat.card (Set (K →+* ℝ)) := Nat.card_le_card_of_injective
      (Subtype.val : I → Set (K →+* ℝ)) Subtype.val_injective
    apply h₁.trans
    letI := Fintype.ofFinite (K →+* ℝ)
    rw [Nat.card_eq_fintype_card,Fintype.card_set,← Nat.card_eq_fintype_card]
    exact (Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right (by omega) (real_bound K))
  · intro u
    let i : I := ⟨signSet u, u, rfl⟩
    obtain ⟨y,hy⟩ := positive_power (show 0 < n by omega) (u / x i) (positive_ratio (hx i).symm)
    exact ⟨x i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,y,by rw [hy,mul_comm,div_mul_cancel]⟩


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrInfinity
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
open NumberField.InfinitePlace

abbrev RealHom (K : Type u) [Field K] [NumberField K] := {j : Emb K // mate j = j}

def realEquiv (K : Type u) [Field K] [NumberField K] :
    RealHom K ≃ {g : K →+* ℂ // ComplexEmbedding.IsReal g} where
  toFun j := ⟨j.val.toRingHom, ComplexEmbedding.isReal_iff.mpr (congrArg AlgHom.toRingHom j.prop)⟩
  invFun g := ⟨g.val.toRatAlgHom, AlgHom.ext (fun x =>
    DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp g.prop) x)⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma real_card (K : Type u) [Field K] [NumberField K] :
    Nat.card (RealHom K) = nrRealPlaces K := by
  rw [Nat.card_congr (realEquiv K),Nat.card_eq_fintype_card,card_real_embeddings]

lemma rank_twice (K : Type u) [Field K] [NumberField K] :
    2 * (NumberField.Units.rank K + 1) = finrank ℚ K + Nat.card (RealHom K) := by
  have h₀ : 0 < finrank ℚ K := Module.finrank_pos
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,real_card]
  have he := card_add_two_mul_card_eq_rank K
  omega

def prolong (i : Emb L) (s : L ≃ₐ[K] L) := i.comp (s.restrictScalars ℚ).toAlgHom

lemma prolong_mate (i : Emb L) (s : L ≃ₐ[K] L) :
    mate (prolong i s) = prolong (mate i) s := rfl

lemma prolong_injective (i : Emb L) :
    Function.Injective (prolong i (K:=K)) := by
  intro s t h
  exact AlgEquiv.ext fun x => i.injective (DFunLike.congr_fun h x)

lemma prolong_restrict (i : Emb L) (s : L ≃ₐ[K] L) : under K (prolong i s) = under K i :=
  AlgHom.ext fun x => congrArg i (s.commutes x)

def realUnder (K : Type u) [Field K] [NumberField K] [Algebra K L]
    (i : RealHom L) : RealHom K := ⟨under K i.val,congrArg (under K) i.prop⟩

def Extends (L : Type u) [Field L] [NumberField L] [Algebra K L] (i : RealHom K) :=
  mate (above L i.val) = above L i.val

abbrev Bad (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :=
  {i : RealHom K // ¬ Extends L i}

abbrev Good (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :=
  {i : RealHom K // Extends L i}

variable [IsGalois K L]

def goodMap (x : Good K L × (L ≃ₐ[K] L)) : RealHom L :=
  ⟨prolong (above L x.1.val.val) x.2,congrArg (fun j => prolong j x.2) x.1.prop⟩

lemma goodMap_under (x : Good K L × (L ≃ₐ[K] L)) : realUnder K (goodMap x) = x.1.val :=
  Subtype.ext ((prolong_restrict _ _).trans (above_spec _))

lemma goodMap_bijective : Function.Bijective (goodMap (K:=K) (L:=L)) := by
  constructor
  · rintro ⟨a,s⟩ ⟨b,t⟩ h
    have e : a = b := Subtype.ext ((goodMap_under _).symm.trans
      ((congrArg (realUnder K) h).trans (goodMap_under _)))
    subst b
    exact Prod.ext rfl (prolong_injective _ (congrArg Subtype.val h))
  intro i
  let j := realUnder K i
  obtain ⟨s,hs⟩ := align (above_spec (L:=L) (under K i.val))
  change prolong (above L j.val) s = i.val at hs
  have h₀ : Extends L j := by
    have he : prolong (mate (above L j.val)) s = prolong (above L j.val) s := by
      rw [← prolong_mate,hs,i.prop]
    exact AlgHom.ext fun x => by
      obtain ⟨y,rfl⟩ := s.surjective x
      exact DFunLike.congr_fun he y
  exact ⟨(⟨j,h₀⟩,s),Subtype.ext hs⟩

lemma real_degree : Nat.card (RealHom L) = Nat.card (Good K L) * finrank K L := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (goodMap_bijective (K:=K) (L:=L))),Nat.card_prod,
    Nat.card_eq_fintype_card (α:=L ≃ₐ[K] L),IsGalois.card_aut_eq_finrank]

lemma real_sum : Nat.card (RealHom K) = Nat.card (Good K L) + Nat.card (Bad K L) := by
  rw [Nat.card_congr (Equiv.sumCompl (Extends L (K:=K))).symm,Nat.card_sum]

lemma involution (i : Bad K L) : ∃ s : L ≃ₐ[K] L, orderOf s = 2 ∧
    prolong (above L i.val.val) s = mate (above L i.val.val) := by
  let j := above L i.val.val
  have e : under K j = under K (mate j) := by
    change under K j = mate (under K j)
    rw [show under K j = i.val.val from above_spec _,i.val.prop]
  obtain ⟨s,hs⟩ := align e
  change prolong j s = mate j at hs
  refine ⟨s,orderOf_eq_prime ?_ ?_,hs⟩
  · apply prolong_injective j
    rw [sq]
    change prolong (prolong j s) s = j
    rw [hs,← prolong_mate,hs,twice]
  · rintro rfl
    exact i.prop hs.symm

lemma bad_degree (hp : (finrank K L).Prime) (i : Bad K L) : finrank K L = 2 := by
  obtain ⟨s,h,_⟩ := involution i
  have hd := orderOf_dvd_card (x:=s)
  rw [h,IsGalois.card_aut_eq_finrank] at hd
  exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm

lemma infinity_rank (hp : (finrank K L).Prime) :
    NumberField.Units.rank L + 1 + (finrank K L - 1) * Nat.card (Bad K L) =
    finrank K L * (NumberField.Units.rank K + 1) := by
  have hk := rank_twice K
  have hl := rank_twice L
  rw [real_sum (L:=L)] at hk
  rw [real_degree (K:=K),← Module.finrank_mul_finrank ℚ K L] at hl
  by_cases h : Nonempty (Bad K L)
  · rw [bad_degree hp h.some] at hl ⊢
    omega
  have e : Nat.card (Bad K L) = 0 := Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp h))
  rw [e,add_zero] at hk
  rw [e,mul_zero,add_zero]
  nlinarith [congrArg (fun n => n * finrank K L) hk]
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrSigns
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
def realPart (i : RealHom K) (x : components K) := (x.val i.val).val.re

lemma of_realPart (i : RealHom K) (x : components K) : (realPart i x : ℂ) = (x.val i.val).val :=
  Complex.conj_eq_iff_re.mp ((x.prop i.val).symm.trans (by rw [i.prop]))

lemma realPart_ne (i : RealHom K) (x : components K) : realPart i x ≠ 0 := by
  intro h
  exact (x.val i.val).ne_zero ((of_realPart i x).symm.trans (by rw [h,Complex.ofReal_zero]))

lemma realPart_mul (i : RealHom K) (x y : components K) :
    realPart i (x*y) = realPart i x * realPart i y := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,of_realPart,of_realPart,of_realPart]
  rfl

def sign (i : RealHom K) : components K →* ℤˣ where
  toFun x := if 0 < realPart i x then 1 else -1
  map_one' := if_pos (show (0:ℝ) < (1:ℂ).re by simp)
  map_mul' x y := by
    rw [realPart_mul]
    rcases lt_or_gt_of_ne (realPart_ne i x) with hx|hx <;>
      rcases lt_or_gt_of_ne (realPart_ne i y) with hy|hy <;>
      simp [mul_pos_iff,hx,hy,not_lt.mpr hx.le,not_lt.mpr hy.le]

def signs (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    components K →* (Bad K L → ℤˣ) where
  toFun x i := sign i.val x
  map_one' := funext fun i => map_one (sign i.val)
  map_mul' x y := funext fun i => map_mul (sign i.val) x y

def pattern (a : Bad K L → ℤˣ) (j : Emb K) : ℂˣ :=
  if ∃ i : Bad K L, i.val.val = j ∧ a i = -1 then -1 else 1

lemma pattern_mate (a : Bad K L → ℤˣ) (j : Emb K) : pattern a (mate j) = pattern a j := by
  have he (i : Bad K L) : i.val.val = mate j ↔ i.val.val = j :=
    ⟨fun h => i.val.prop.symm.trans ((congrArg mate h).trans (twice j)),by
      intro h
      rw [← h,i.val.prop]⟩
  simp only [pattern,he]

def assigned (a : Bad K L → ℤˣ) : components K :=
  ⟨pattern a,by
    intro j
    rw [pattern_mate]
    unfold pattern
    split <;> simp⟩

lemma signs_onto : Function.Surjective (signs K L) := by
  intro a
  refine ⟨assigned a,funext fun i => ?_⟩
  have he : (∃ j : Bad K L, j.val.val = i.val.val ∧ a j = -1) ↔ a i = -1 := by
    refine ⟨?_,fun h => ⟨i,rfl,h⟩⟩
    rintro ⟨j,hj,h⟩
    exact (show j = i from Subtype.ext (Subtype.ext hj)) ▸ h
  change (if 0 < (pattern a i.val.val).val.re then (1:ℤˣ) else -1) = a i
  rcases Int.units_eq_one_or (a i) with ha|ha
  · have hb : a i ≠ -1 := ha.symm ▸ (by decide : (1:ℤˣ) ≠ -1)
    simp [pattern,he,hb,ha]
  simp [pattern,he,ha]

variable [IsGalois K L]

lemma norm_signs (hp : (finrank K L).Prime) (x : fullGroup L) :
    signs K L (normFull K x).2 = 1 := by
  funext i
  obtain ⟨s,hs,he⟩ := involution i
  let j := above L i.val.val
  have hn : (normFull K x).2.val i.val.val = x.2.val j * x.2.val (mate j) := by
    change infinityAt j (productFull K x) = _
    rw [product_arch]
    change ∏ a : L ≃ₐ[K] L, x.2.val (prolong j a) = _
    rw [cyclic_prod hs ((bad_degree hp i).symm.trans (IsGalois.card_aut_eq_finrank K L).symm)]
    rw [Finset.prod_range_succ,Finset.prod_range_one,pow_zero,pow_one,show prolong j s = mate j from he]
    rfl
  change (if 0 < ((normFull K x).2.val i.val.val).val.re then (1:ℤˣ) else -1) = 1
  rw [hn,Units.val_mul,x.2.prop,Complex.mul_conj,Complex.ofReal_re,if_pos
    (Complex.normSq_pos.mpr (x.2.val j).ne_zero)]

lemma signs_card (hp : (finrank K L).Prime) :
    Nat.card (Bad K L → ℤˣ) = finrank K L ^ Nat.card (Bad K L) := by
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=ℤˣ),Fintype.card_units_int]
  by_cases h : Nonempty (Bad K L)
  · rw [bad_degree hp h.some]
  have e : Nat.card (Bad K L) = 0 := Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp h))
  rw [e,pow_zero,pow_zero]
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrRank
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
variable {S : Finset (Place K)} {T : Finset (Place L)}
variable [IsGalois K L]

def count (L : Type u) [Field L] [NumberField L] [Algebra K L] (v : Place K) : ℕ :=
  if Nat.card (D K (topOf L v)) = 1 then 0 else 1

def mass (L : Type u) [Field L] [NumberField L] [Algebra K L] (S : Finset (Place K)) : ℕ :=
  Nat.card (Bad K L) + ∑ v : ↥S, count L v.val

lemma count_fiber (hp : (finrank K L).Prime) (v : Place K) :
    Nat.card (D K (topOf L v)) = finrank K L ^ count L v ∧
    Nat.card (Fiber L v) + (finrank K L - 1) * count L v = finrank K L := by
  have he := fiber_card (below_top L v)
  rcases hp.eq_one_or_self_of_dvd _ ⟨_,he.symm⟩ with h|h
  · rw [h,one_mul] at he
    simp only [count,h,he,if_true,pow_zero,mul_zero,add_zero,and_self]
  rw [h] at he
  have hf : Nat.card (Fiber L v) = 1 := mul_left_cancel₀ hp.ne_zero (he.trans (mul_one _).symm)
  rw [count,h,if_neg hp.ne_one,pow_one,hf,mul_one]
  have hp' := hp.pos
  omega

lemma mass_le (S : Finset (Place K)) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] : mass L S ≤ placesRank S + 1 := by
  have hb : Nat.card (Bad K L) ≤ NumberField.Units.rank K + 1 := by
    have h := real_sum (K:=K) (L:=L)
    rw [real_card] at h
    rw [NumberField.Units.rank,NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    omega
  have hc : ∑ v : ↥S, count L v.val ≤ S.card := by
    calc
      _ ≤ ∑ _v : ↥S, 1 := Finset.sum_le_sum (fun i _ => by unfold count; split <;> omega)
      _ = _ := by simp
  unfold mass placesRank
  omega

lemma Spread.compute (h : Spread S T) (hp : (finrank K L).Prime) :
    placesRank T + 1 + (finrank K L - 1) * mass L S =
    finrank K L * (placesRank S + 1) := by
  have hc : T.card + (finrank K L - 1) * ∑ v : ↥S, count L v.val = finrank K L * S.card := by
    rw [h.card,Finset.mul_sum,← Finset.sum_add_distrib]
    simp_rw [(count_fiber hp _).2]
    simp [Nat.mul_comm]
  have ha := infinity_rank hp
  unfold placesRank mass
  rw [mul_add (finrank K L - 1),add_right_comm _ S.card,mul_add]
  omega

lemma Spread.rank (h : Spread S T) (hp : (finrank K L).Prime) :
    placesRank T = placesRank S + (placesRank S + 1 - mass L S) * (finrank K L - 1) := by
  have he := h.compute hp
  have he' := congrArg (fun x => x * (finrank K L - 1))
    (Nat.sub_add_cancel (mass_le S L))
  have h₀ : finrank K L - 1 + 1 = finrank K L := Nat.sub_add_cancel hp.pos
  nlinarith only [he,he',congrArg (fun x => x * (placesRank S + 1)) h₀]

lemma Spread.norm_mass (h : Spread S T) (hp : (finrank K L).Prime)
    (u : Unramified S L) (c : Covers S) :
    finrank K L * (h.norm u).range.index = finrank K L ^ mass L S := by
  let p := finrank K L
  haveI : Fact (finrank K L).Prime := ⟨hp⟩
  haveI : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card (p:=finrank K L)
    (by rw [Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank])
  obtain ⟨σ,hσ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=L ≃ₐ[K] L)
  rw [Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank] at hσ
  have hb := units_power T hp.pos
  rw [h.rank hp,pow_add,pow_mul] at hb
  let q := placesRank S + 1 - mass L S
  have hn : p ^ q * (h.norm u).range.index = p ^ placesRank S :=
    (h.cyclic u c hσ).norm_index hp (units_power S hp.pos) hb
  apply mul_left_cancel₀ (pow_ne_zero q hp.ne_zero)
  change p ^ q * (p * (h.norm u).range.index) = p ^ q * (p ^ mass L S)
  rw [mul_left_comm,hn,← pow_succ',← pow_add,Nat.sub_add_cancel (mass_le S L)]
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINIndex
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.BaseChange.Conjugation
variable {v : Place K} {w t : Place L}

/-- The norm index bound restricted to extensions of prime degree. -/
def PrimeBound.{a} : Prop :=
  ∀ (K : Type a) [Field K] [NumberField K]
    (L : Type a) [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    (finrank K L).Prime → (classNorm K L).index ∣ finrank K L

variable {M : Type u} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

lemma classNorm_tower [IsGalois K L] [IsGalois K M] [IsGalois L M] :
    classNorm K M = (classNorm L M).map (normClass K L) := by
  rw [← normClass_range,← normClass_range,← MonoidHom.range_comp,
    show (normClass K L).comp (normClass L M) = normClass K M from MonoidHom.ext normClass_tower]

lemma classNorm_index_tower [IsGalois K L] [IsGalois K M] [IsGalois L M] :
    (classNorm K M).index ∣ (classNorm K L).index * (classNorm L M).index := by
  rw [classNorm_tower (L:=L),Subgroup.index_map,normClass_range,Nat.mul_comm]
  exact mul_dvd_mul dvd_rfl (Subgroup.index_dvd_of_le le_sup_left)

variable [IsGalois K L]

lemma subextension (hc : commutative K L) (h : finrank K L ≠ 1) :
    ∃ E : IntermediateField K L, IsGalois K E ∧ commutative K E ∧
      (finrank E L).Prime ∧ finrank K E < finrank K L := by
  letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := hc }
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,hs⟩ := exists_prime_orderOf_dvd_card (G:=L ≃ₐ[K] L) p
    (by rw [IsGalois.card_aut_eq_finrank]; exact hd)
  let H := Subgroup.zpowers s
  let E := IntermediateField.fixedField H
  have he : finrank E L = p := by
    rw [show E = IntermediateField.fixedField H from rfl,
      IntermediateField.finrank_fixedField_eq_card,← Nat.card_eq_fintype_card]
    exact (Nat.card_zpowers s).trans hs
  refine ⟨E,inferInstance,?_,he.symm ▸ hp,?_⟩
  · let e := IsGalois.normalAutEquivQuotient H
    intro a b
    obtain ⟨x,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := e.surjective b
    rw [← map_mul,← map_mul,mul_comm x y]
  · rw [← Module.finrank_mul_finrank K E L,he]
    simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (show 0 < finrank K E from Module.finrank_pos)

lemma PrimeBound.all (u : PrimeBound.{u}) (hc : commutative K L) :
    (classNorm K L).index ∣ finrank K L := by
  suffices ∀ m, finrank K L ≤ m → (classNorm K L).index ∣ finrank K L from this _ le_rfl
  intro m
  induction m using Nat.strong_induction_on generalizing L with
  | h m ih =>
    intro hm
    by_cases hs : finrank K L = 1
    · have he : classNorm K L = ⊤ := by
        rw [← normClass_range]
        apply MonoidHom.range_eq_top.mpr
        intro a
        exact ⟨extendClass K L a,by rw [normClass_extend,hs,pow_one]⟩
      rw [he,Subgroup.index_top];exact one_dvd _
    obtain ⟨E,g,c,hp,he⟩ := subextension hc hs
    have hk := ih (finrank K E) (he.trans_le hm) (L:=E) c le_rfl
    have hl := u E L hp
    rw [← Module.finrank_mul_finrank K E L]
    exact (classNorm_index_tower (L:=E)).trans (mul_dvd_mul hk hl)


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINRecognition
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


variable [IsGalois K L]

lemma Matches.contains (N : P.FiniteNorm) (V : FieldView K L)
    {H : Type u} [CommGroup H] {q : GK K →* H} {r : classes K →* H}
    (hr : IsLocallyConstant r) (hm : Matches P r q) (h : V.emb.range ≤ q.ker) :
    classNorm K L ≤ r.ker := by
  have ht : r.comp (normClass K L) = 1 := by
    refine classes_ext (r:=r.comp (normClass K L)) (s:=1) ?_ ?_ ?_
    · exact hr.comp_continuous normClass_continuous
    · exact (IsLocallyConstant.iff_eventually_eq _).mpr fun _ => Eventually.of_forall fun _ => rfl
    intro w x
    obtain ⟨σ,hσ⟩ := Global.projection_onto L (P.contribution w x)
    exact ((hm.norm N V) w x σ hσ).trans (h ⟨σ,rfl⟩)
  rw [← normClass_range]
  rintro _ ⟨x,rfl⟩
  exact DFunLike.congr_fun ht x

theorem Artin.exact (N : P.FiniteNorm) (u : PrimeBound.{u}) (hc : commutative K L)
    {r : classes K →* (L ≃ₐ[K] L)} (hr : Artin P Z r) : r.ker = classNorm K L := by
  letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := hc }
  have hm : Matches P r (Step.restriction Z) := hr.compatible
  have hle := hm.contains N Z hr.smooth (Step.kernel Z).symm.le
  have hi : r.ker.index = finrank K L := by
    rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr hr.onto,Subgroup.card_top,
      Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  have h := u.all hc
  rw [← hi] at h
  have e := Nat.dvd_antisymm h (Subgroup.index_dvd_of_le hle)
  refine le_antisymm (Subgroup.relindex_eq_one.mp ?_) hle
  have hh := Subgroup.relindex_mul_index hle
  rw [e,hi] at hh
  exact (Nat.eq_of_mul_eq_mul_right Module.finrank_pos (hh.trans (one_mul _).symm))

lemma symbol_bound {r : classes K →* (L ≃ₐ[K] L)} (hr : Artin P Z r)
    (hk : r.ker = classNorm K L) : (classNorm K L).index = finrank K L := by
  rw [← hk,Subgroup.index_ker,MonoidHom.range_eq_top.mpr hr.onto,Subgroup.card_top,
    Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINMaximal
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


variable {H : Type u} [CommGroup H] [Finite H]

theorem prime_quotient (D : Subgroup H) (hd : D ≠ ⊤) :
    ∃ M : Subgroup H, D ≤ M ∧ M.index.Prime := by
  obtain ⟨M,hM,hD⟩ := (eq_top_or_exists_le_coatom D).resolve_left hd
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (mt Subgroup.index_eq_one.mp hM.1)
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,hs⟩ := exists_prime_orderOf_dvd_card' (G:=H ⧸ M) p hd
  let f := QuotientGroup.mk' M
  let S := Subgroup.zpowers s
  have hle : M ≤ S.comap f := by
    intro x hx
    change f x ∈ S
    rw [show f x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
    exact S.one_mem
  have ht : S = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective M x
    change y ∈ S.comap f
    have hj : M < S.comap f := by
      refine lt_of_le_of_ne hle (fun he => ?_)
      obtain ⟨z,hz⟩ := QuotientGroup.mk'_surjective M s
      have h : z ∈ M := by
        rw [he]
        change QuotientGroup.mk' M z ∈ S
        rw [hz]
        exact Subgroup.mem_zpowers s
      have hs' : s = 1 := hz.symm.trans ((QuotientGroup.eq_one_iff _).mpr h)
      rw [hs',orderOf_one] at hs
      exact hp.ne_one hs.symm
    rw [hM.2 _ hj]
    exact Subgroup.mem_top _
  have he : M.index = p := by
    rw [Subgroup.index_eq_card,← Subgroup.card_top,← ht]
    exact (Nat.card_zpowers s).trans hs
  exact ⟨M,hD,he.symm ▸ hp⟩


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINSeparate
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.BaseChange.Conjugation
variable {v : Place K} {w t : Place L}

/-- Some finite place fails to split in each Galois extension of prime degree. -/
def PrimeSplit.{a} : Prop :=
  ∀ (K : Type a) [Field K] [NumberField K]
    (L : Type a) [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
      (finrank K L).Prime → ∃ w : Place L, LocalBase.D K w ≠ ⊥

variable {H : Type u} [CommGroup H] [Finite H] {q : GK K →* H} {r : classes K →* H}
variable (d : EveryField.{u}) (split : PrimeSplit.{u})

include d split in
theorem prime_nontrivial (hq : IsLocallyConstant q) (hs : Function.Surjective q)
    (hp : (Nat.card H).Prime) :
    ∃ (v : Place K) (x : Locals v), localValue d.theorems.fields.allFields hq v x ≠ 1 := by
  obtain ⟨Y⟩ := realization (H:=q.ker) (hq.isOpen_fiber 1)
  haveI := galois (χ:=q) (Z:=Y.view) Y.image
  obtain ⟨f,hf,he⟩ := faithful (χ:=q) (Z:=Y.view) Y.image
  have ho : Function.Surjective f := by
    intro x
    obtain ⟨a,rfl⟩ := hs x
    exact ⟨_,he a⟩
  have hp' : (finrank K Y.E).Prime := by
    rw [← IsGalois.card_aut_eq_finrank,← Nat.card_eq_fintype_card,
      Nat.card_congr (Equiv.ofBijective f ⟨hf,ho⟩)]
    exact hp
  obtain ⟨w,hw⟩ := split K Y.E hp'
  obtain ⟨l,A,hA⟩ := LocalBase.restriction_range Y.view
    (show Reduction.below K w = Reduction.below K w from rfl)
  by_contra! h
  apply hw
  rw [← hA]
  apply bot_unique
  rintro _ ⟨a,rfl⟩
  apply (map_eq_one_iff _ hf).mp
  rw [MonoidHom.comp_apply,he]
  have ha : q (A.ρ a) ∈ (localValue d.theorems.fields.allFields hq (Reduction.below K w)).range := by
    rw [evaluate_range d hq A]
    exact ⟨a,rfl⟩
  obtain ⟨x,hx⟩ := ha
  exact hx.symm.trans (h _ x)

include split in
theorem Matches.onto (hq : IsLocallyConstant q) (hs : Function.Surjective q)
    (hm : Matches d.theorems.fields.allFields r q) : Function.Surjective r := by
  by_contra hn
  obtain ⟨M,hM,hp⟩ := prime_quotient r.range (mt MonoidHom.range_eq_top.mp hn)
  let f := QuotientGroup.mk' M
  obtain ⟨v,x,hx⟩ := prime_nontrivial d split (q:=f.comp q) (hq.comp f)
    ((QuotientGroup.mk'_surjective M).comp hs) hp
  obtain ⟨a,ha⟩ := Global.projection_onto K (d.theorems.fields.allFields.contribution v x)
  apply hx
  rw [evaluate_apply _ ha,MonoidHom.comp_apply,← hm v x a ha]
  exact (QuotientGroup.eq_one_iff _).mpr (hM ⟨_,rfl⟩)


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINReduction
section





set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


theorem commutative_prime [IsGalois K L] (h : (finrank K L).Prime) : commutative K L := by
  haveI : Fact (finrank K L).Prime := ⟨h⟩
  haveI : IsCyclic (L ≃ₐ[K] L) :=
    isCyclic_of_prime_card (p:=finrank K L)
      (by rw [Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank])
  exact IsCyclic.commutative.comm

theorem AllSymbols.bound (h : AllSymbols P) : PrimeBound.{u} := by
  intro K _ _ L _ _ _ _ hp
  obtain ⟨r,hr,hk⟩ := h K L (FieldView.choose K L) (commutative_prime hp)
  exact dvd_of_eq (symbol_bound hr hk)

theorem AllSymbols.nonsplit (d : EveryField.{u}) (h : AllSymbols d.theorems.fields.allFields) :
    PrimeSplit.{u} := by
  intro K _ _ L _ _ _ _ hp
  have hc : commutative K L := commutative_prime hp
  letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := hc }
  let V := FieldView.choose K L
  obtain ⟨r,hr,hk⟩ := h K L V hc
  have hm : Matches d.theorems.fields.allFields r (Step.restriction V) := hr.compatible
  by_contra! hn
  have e : r = 1 := by
    refine classes_ext hr.smooth ?_ ?_
    · exact (IsLocallyConstant.iff_eventually_eq _).mpr fun _ => Eventually.of_forall fun _ => rfl
    intro v x
    obtain ⟨w,hw⟩ := IdeleBase.places_onto K L v
    obtain ⟨l,A,hA⟩ := LocalBase.restriction_range V hw
    have eq := evaluate_range d (restrict_locally V) A
    rw [hA,hn] at eq
    have he : localValue d.theorems.fields.allFields (restrict_locally V) v x ∈
        (⊥ : Subgroup (L ≃ₐ[K] L)) := eq ▸ ⟨x,rfl⟩
    exact ((matches_evaluate (restrict_locally V)).mp hm v x).trans he
  have ht : r.ker = ⊤ := by rw [e];exact MonoidHom.ker_one
  have he := symbol_bound hr hk
  rw [← hk,ht,Subgroup.index_top] at he
  exact hp.ne_one he.symm

theorem Transfer.symbols (d : EveryField.{u}) (U : PrimeBound.{u}) (D : PrimeSplit.{u})
    (T : Transfer d.theorems.fields.allFields) : AllSymbols d.theorems.fields.allFields := by
  intro K _ _ L _ _ _ _ V hc
  letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := hc }
  obtain ⟨r,hr,hm⟩ := T K (restrict_locally V)
  have ha : Artin d.theorems.fields.allFields V r :=
    ⟨hr,Matches.onto d D (restrict_locally V) (Step.onto V) hm,hm⟩
  exact ⟨r,ha,Artin.exact d.theorems.fields.test.norm U hc ha⟩

theorem PositiveIdentity.full (d : EveryField.{u}) (U : PrimeBound.{u}) (D : PrimeSplit.{u})
    (h : PositiveIdentity d.theorems.fields.allFields) : FiniteArtin.{u} :=
  AllSymbols.full d (Transfer.symbols d U D h.transfer)

theorem iff_positive (d : EveryField.{u}) :
    FiniteArtin.{u} ↔ PrimeBound.{u} ∧ PrimeSplit.{u} ∧ PositiveIdentity d.theorems.fields.allFields := by
  refine ⟨?_,fun ⟨u,s,h⟩ => PositiveIdentity.full d u s h⟩
  intro h
  have s := (iff_symbols d).mp h
  exact ⟨s.bound,AllSymbols.nonsplit d s,s.positive⟩

#print axioms PositiveIdentity.full
#print axioms iff_positive


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrProjection
section





set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
variable [IsGalois K L]
variable {S : Finset (Place K)} {H : Type u} [CommGroup H]
variable (f : ∀ v : Place K, Locals v →* H)

abbrev Result (L : Type u) [Field L] [NumberField L] [Algebra K L] (S : Finset (Place K)) :=
  (Bad K L → ℤˣ) × ∀ v : ↥S, (f v.val).range

def imageMap (L : Type u) [Field L] [NumberField L] [Algebra K L] (S : Finset (Place K)) :
    fullGroup K →* Result f L S where
  toFun x := (signs K L x.2, fun v => (f v.val).rangeRestrict (localPart v.val x.1))
  map_one' := Prod.ext (map_one (signs K L)) (funext fun v => by
    change (f v.val).rangeRestrict (localPart v.val 1) = 1
    rw [map_one,map_one])
  map_mul' x y := Prod.ext (map_mul (signs K L) x.2 y.2) (funext fun v => by
    change (f v.val).rangeRestrict (localPart v.val (x.1 * y.1)) = _
    rw [map_mul,map_mul]
    rfl)

def combine (S : Finset (Place K)) (x : ∀ v : ↥S, Locals v.val) :=
  ∏ v : ↥S, slot v.val (x v)

lemma combine_support (x : ∀ v : ↥S, Locals v.val) {v : Place K} (hv : v ∉ S) :
    localPart v (combine S x) = 1 := by
  rw [combine,map_prod]
  exact Finset.prod_eq_one fun t _ => local_else (v:=v) (w:=t.val) (fun e => hv (e.symm ▸ t.prop)) (x t)

lemma combine_here (x : ∀ v : ↥S, Locals v.val) (v : ↥S) :
    localPart v.val (combine S x) = x v := by
  rw [combine,map_prod,Finset.prod_eq_single v]
  · exact local_here _ _
  · exact fun w _ he => local_else (fun h => he (Subtype.ext h.symm)) _
  exact fun h => False.elim (h (Finset.mem_univ _))

lemma image_onto : Function.Surjective ((imageMap f L S).comp (supported S).subtype) := by
  rintro ⟨a,b⟩
  obtain ⟨c,hc⟩ := signs_onto (K:=K) (L:=L) a
  choose x hx using (fun v : ↥S => (f v.val).rangeRestrict_surjective (b v))
  have hu : ((combine S x,c) : fullGroup K) ∈ supported S := by
    intro v hv
    apply (localPart_zero v (combine S x)).mpr
    exact ⟨1,by rw [map_one,combine_support x hv]⟩
  refine ⟨⟨_,hu⟩,?_⟩
  change imageMap f L S (combine S x,c) = (a,b)
  apply Prod.ext
  · exact hc
  funext v
  change (f v.val).rangeRestrict (localPart v.val (combine S x)) = b v
  rw [combine_here]
  exact hx v

variable {Q : Type u} [CommGroup Q]

structure Projection (L : Type u) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (S : Finset (Place K)) (r : fullGroup K →* Q) : Prop where
  onto : Function.Surjective (r.comp (supported S).subtype)
  card : Nat.card Q = finrank K L ^ mass L S
  kills (x : fullGroup L) : r (normFull K x) = 1

theorem projection (hp : (finrank K L).Prime)
    (hr : ∀ v : Place K, Nat.card (f v).range = Nat.card (D K (topOf L v)))
    (hk : ∀ v : Place K, (f v).ker = (localNorm (below_top L v)).range) :
    Projection L S (imageMap f L S) := by
  refine ⟨image_onto f,?_,?_⟩
  · unfold Result
    rw [Nat.card_prod,signs_card hp,Nat.card_pi,mass,pow_add,← Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.prod_congr rfl fun v _ => (hr v.val).trans (count_fiber hp v.val).1
  intro x
  refine Prod.ext (norm_signs hp x) (funext fun v => Subtype.ext ?_)
  change localPart v.val (normFinite K x.1) ∈ (f v.val).ker
  rw [hk]
  exact norm_local_part _ _

theorem projection_exists (d : EveryField.{u}) (hp : (finrank K L).Prime) (S : Finset (Place K)) :
    ∃ (Q : Type u) (_ : CommGroup Q) (r : fullGroup K →* Q), Projection L S r := by
  have hc : commutative K L := commutative_prime hp
  letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := hc }
  let V := FieldView.choose K L
  let f (v : Place K) := localValue d.theorems.fields.allFields (restrict_locally V) v
  refine ⟨Result f L S,inferInstance,imageMap f L S,projection f hp ?_ ?_⟩
  · intro v
    exact congrArg (fun H : Subgroup (L ≃ₐ[K] L) => Nat.card ↥H) (local_range d V hc (below_top L v))
  intro v
  exact local_kernel d V (restrict_locally V) (Step.kernel V) (below_top L v)
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrLower
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
variable [IsGalois K L] {S : Finset (Place K)} {T : Finset (Place L)}
variable {Q : Type u} [CommGroup Q] {r : fullGroup K →* Q}

def imageUnits (S : Finset (Place K)) (r : fullGroup K →* Q) : unitsAt S →* Q :=
  (r.comp (Infinity.principal K)).comp (unitsAt S).subtype

lemma Projection.contains (e : Projection L S r) (h : Spread S T) (u : Unramified S L) :
    (h.norm u).range ≤ (imageUnits S r).ker := by
  rintro _ ⟨x,rfl⟩
  change r (Infinity.principal K (nr K L x.val)) = 1
  rw [← norm_principal,e.kills]

lemma Projection.divides (e : Projection L S r) (h : Spread S T) (u : Unramified S L)
    (c : Covers S) (d : Covers T) :
    (imageUnits S r).range.index ∣ (classNorm K L).index := by
  have he : (classNorm K L).comap (projectS S) ≤
      (imageUnits S r).range.comap (r.comp (supported S).subtype) := by
    intro x hx
    obtain ⟨y,a,ha⟩ := h.lift_class u d x.prop hx
    change r x.val ∈ (imageUnits S r).range
    rw [ha,map_mul,e.kills,one_mul]
    exact ⟨a,rfl⟩
  have hd := Subgroup.index_dvd_of_le he
  rwa [Subgroup.index_comap_of_surjective _ e.onto,
    Subgroup.index_comap_of_surjective _ (surjective_projectS c)] at hd

lemma Projection.index (e : Projection L S r) (hp : (finrank K L).Prime)
    (h : Spread S T) (u : Unramified S L) (c : Covers S) :
    (imageUnits S r).range.index =
    finrank K L * (h.norm u).range.relindex (imageUnits S r).ker := by
  have hz : Nat.card Q ≠ 0 := e.card.symm ▸ pow_ne_zero _ hp.ne_zero
  have hc := Subgroup.card_mul_index (imageUnits S r).range
  have hv : Nat.card (imageUnits S r).range ≠ 0 :=
    left_ne_zero_of_mul (hc.symm ▸ hz)
  apply mul_left_cancel₀ hv
  rw [hc,e.card,← h.norm_mass hp u c,← Subgroup.relindex_mul_index (e.contains h u),
    Subgroup.index_ker]
  ac_rfl

lemma Projection.hasse (e : Projection L S r) (hp : (finrank K L).Prime) (h : Spread S T)
    (u : Unramified S L) (c : Covers S) (d : Covers T) (b : (classNorm K L).index ∣ finrank K L) :
    (imageUnits S r).ker = (h.norm u).range := by
  have hv := (e.divides h u c d).trans b
  rw [e.index hp h u c] at hv
  have ht : (h.norm u).range.relindex (imageUnits S r).ker ∣ 1 :=
    (mul_dvd_mul_iff_left hp.ne_zero).mp (by rw [mul_one];exact hv)
  exact le_antisymm (Subgroup.relindex_eq_one.mp (Nat.eq_one_of_dvd_one ht)) (e.contains h u)

lemma spread_large (d : EveryField.{u}) (hc : commutative K L) (A : Finset (Place K))
    (B : Finset (Place L)) :
    ∃ (S : Finset (Place K)) (T : Finset (Place L)), A ⊆ S ∧ B ⊆ T ∧ Spread S T ∧
      Unramified S L ∧ Covers S ∧ Covers T := by
  obtain ⟨R,hR⟩ := covers_some K
  obtain ⟨W,hW⟩ := covers_some L
  let f := eventually_cofinite.mp (almost_all d (FieldView.choose K L) hc)
  let S := A ∪ R ∪ f.toFinset ∪ ((B ∪ W).image (Reduction.below K))
  obtain ⟨T,h⟩ := spread_exists S L
  have hw : B ∪ W ⊆ T := by
    intro w hw
    exact (h w).mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))
  refine ⟨S,T,?_,Finset.subset_union_left.trans hw,h,?_,?_,?_⟩
  · exact (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  · intro v hv
    by_contra he
    exact hv (Finset.mem_union_left _ (Finset.mem_union_right _ (f.mem_toFinset.mpr he)))
  · intro x
    obtain ⟨a,ha⟩ := hR x
    exact ⟨a,fun v hv => ha _ (fun e => hv (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ e))))⟩
  intro y
  obtain ⟨a,ha⟩ := hW y
  exact ⟨a,fun w hwt => ha _ (fun e => hwt (hw (Finset.mem_union_right _ e)))⟩

theorem lower (d : EveryField.{u}) (hp : (finrank K L).Prime) :
    finrank K L ∣ (classNorm K L).index := by
  obtain ⟨S,T,_,_,h,u,c,t⟩ := spread_large d (commutative_prime hp) ∅ ∅
  obtain ⟨Q,i,r,e⟩ := projection_exists d hp S
  have hd := e.divides h u c t
  rw [e.index hp h u c] at hd
  exact (dvd_mul_right _ _).trans hd

theorem nonsurjective (d : EveryField.{u}) (hp : (finrank K L).Prime) :
    classNorm K L ≠ ⊤ := by
  intro e
  have hd := lower d hp
  rw [e,Subgroup.index_top] at hd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hd)
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINRanges
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


variable {H G : Type u} [CommGroup H] [CommGroup G] {p q : GK K →* H} {r : classes K →* H}

lemma finite_image (hq : IsLocallyConstant q) : Finite q.range := by
  obtain ⟨Y⟩ := realization (H:=q.ker) (hq.isOpen_fiber 1)
  haveI := galois (χ:=q) (Z:=Y.view) Y.image
  obtain ⟨f,hf,he⟩ := faithful (χ:=q) (Z:=Y.view) Y.image
  have h : q.range ≤ f.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,he x⟩
  exact Finite.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)

lemma restrict_image (hq : IsLocallyConstant q) : IsLocallyConstant q.rangeRestrict := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro a
  filter_upwards [hq.eventually_eq a] with b hb
  exact Subtype.ext hb

lemma Matches.image_le (hr : IsLocallyConstant r) (hm : Matches P r q) : r.range ≤ q.range := by
  let π := QuotientGroup.mk' q.range
  have he : π.comp r = 1 := by
    refine classes_ext (r:=π.comp r) (s:=1) ?_ ?_ ?_
    · exact hr.comp π
    · exact (IsLocallyConstant.iff_eventually_eq _).mpr fun _ => Eventually.of_forall fun _ => rfl
    intro v x
    obtain ⟨a,ha⟩ := Global.projection_onto K (P.contribution v x)
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a,(hm _ _ _ ha).symm⟩
  rintro _ ⟨x,rfl⟩
  exact (QuotientGroup.eq_one_iff _).mp (DFunLike.congr_fun he x)

variable (d : EveryField.{u}) (D : PrimeSplit.{u})
include D

theorem Matches.ranges (hr : IsLocallyConstant r) (hq : IsLocallyConstant q)
    (hm : Matches d.theorems.fields.allFields r q) : r.range = q.range := by
  haveI := finite_image hq
  have h := hm.image_le hr
  let f := r.codRestrict q.range (fun a => h ⟨a,rfl⟩)
  have hm' : Matches d.theorems.fields.allFields f q.rangeRestrict :=
    fun v x g hg => Subtype.ext (hm _ _ _ hg)
  have ho := Matches.onto d D (restrict_image hq) q.rangeRestrict_surjective hm'
  refine le_antisymm h ?_
  intro a ha
  obtain ⟨b,hb⟩ := ho ⟨a,ha⟩
  exact ⟨b,congrArg Subtype.val hb⟩

theorem Matches.agree (hp : IsLocallyConstant p) (hq : IsLocallyConstant q)
    (h₁ : Matches d.theorems.fields.allFields r p)
    (h₂ : Matches d.theorems.fields.allFields r q) : p = q := by
  have hm : Matches d.theorems.fields.allFields 1 (p / q) := by
    intro v x a ha
    exact (div_eq_one.mpr ((h₁ v x a ha).symm.trans (h₂ v x a ha))).symm
  have he := Matches.ranges d D (r:=1)
    ((IsLocallyConstant.iff_eventually_eq _).mpr fun _ => Eventually.of_forall fun _ => rfl)
    (hp.div hq) hm
  apply div_eq_one.mp
  apply MonoidHom.ext
  intro a
  have ha : (p/q) a ∈ (1 : classes K →* H).range := by rw [he]; exact ⟨a,rfl⟩
  obtain ⟨b,hb⟩ := ha
  exact hb.symm

theorem Matches.sharper {f : classes K →* G} (hr : IsLocallyConstant r)
    (hq : IsLocallyConstant q) (hm : Matches d.theorems.fields.allFields r q)
    (hk : r.ker ≤ f.ker) :
    ∃ t : GK K →* G, IsLocallyConstant t ∧ Matches d.theorems.fields.allFields f t := by
  have he := hm.ranges d D hr hq
  let a := q.codRestrict r.range (fun x => by rw [he]; exact ⟨x,rfl⟩)
  have ha : IsLocallyConstant a := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [hq.eventually_eq x] with y hy
    exact Subtype.ext hy
  obtain ⟨t,ht⟩ := through r.rangeRestrict r.rangeRestrict_surjective f
    (fun x hx => hk (show r x = 1 from congrArg Subtype.val hx))
  refine ⟨t.comp a,ha.comp t,?_⟩
  intro v x g hg
  rw [← ht,MonoidHom.comp_apply]
  exact congrArg t (Subtype.ext (hm v x g hg))


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINNarrow
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental

open FiniteUnits IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
variable {H : Type u} [CommGroup H] {r : classes K →* H}
variable {S : Finset (Place K)}

def NarrowCovers (S : Finset (Place K)) : Prop :=
  ∀ t : Ideles K, ∃ y ∈ GlobalArtin.narrow K, ∀ v : Place K, v ∉ S → values (t/y) v = 0

lemma suitable_positive {n : ℕ} (hn : 0 < n) (hr : IsLocallyConstant r) :
    ∃ S : Finset (Place K), Covers S ∧ NarrowCovers S ∧ Coprime S n ∧ Supported S r := by
  obtain ⟨S,hS,hc,hs⟩ := suitable hn hr
  obtain ⟨R,hR,h⟩ := sign_classes K
  let T := ⋃ t ∈ R, Function.support (values t)
  have ht : T.Finite := hR.biUnion fun t _ => IdeleOrder.support t
  refine ⟨S ∪ ht.toFinset,?_,?_,?_,hs.monotone Finset.subset_union_left⟩
  · intro t
    obtain ⟨x,hx⟩ := hS t
    exact ⟨x,fun v hv => hx v (fun h' => hv (Finset.mem_union_left _ h'))⟩
  · intro t
    obtain ⟨x,hx⟩ := hS t
    obtain ⟨z,hz,y,hy,e⟩ := h x
    refine ⟨y,hy,?_⟩
    intro v hv
    rw [Finset.mem_union,not_or] at hv
    have he : values z v = 0 := by
      by_contra h₀
      exact hv.2 (ht.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨z,hz,h₀⟩))
    have he' := hx v hv.1
    rwa [e,val_div,val_mul,he,zero_add,← val_div] at he'
  exact fun v hv => hc v (fun h' => hv (Finset.mem_union_left _ h'))

lemma narrow_trivial (hr : IsLocallyConstant r) {y : Ideles K}
    (hy : y ∈ GlobalArtin.narrow K) : restrictFinite r y = 1 := by
  obtain ⟨χ,hχ,hχ',e⟩ := from_idele_classes r hr
  exact (e y).symm.trans (hχ' y hy)

lemma narrow_ext {s : classes K →* H} (hr : IsLocallyConstant r) (ht : IsLocallyConstant s)
    (h : NarrowCovers S) (hs : Supported S r) (hu : Supported S s)
    (he : ∀ v : ↥S, ∀ y, r (placeClass v.val y) = s (placeClass v.val y)) :
    r = s := by
  apply classes_ext hr ht
  intro v x
  let t := slot v x
  obtain ⟨y,hy,ha⟩ := h t
  have hr' := evaluate hr hs _ ha
  have hs' := evaluate ht hu _ ha
  rw [map_div,narrow_trivial hr hy,div_one] at hr'
  rw [map_div,narrow_trivial ht hy,div_one] at hs'
  change restrictFinite r t = restrictFinite s t
  rw [hr',hs',standard_formula,standard_formula]
  exact Finset.prod_congr rfl fun i _ => he i _


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrOpen
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
variable [IsGalois K L]

instance normNormal (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] : (classNorm K L).Normal :=
  Subgroup.normal_of_comm (G:=classes K) (classNorm K L)

def modNorm (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] : classes K →* (classes K ⧸ classNorm K L) :=
  QuotientGroup.mk' (classNorm K L)

lemma map_norm (x : classes L) : modNorm K L (normClass K L x) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (by rw [← normClass_range];exact ⟨x,rfl⟩)

lemma exponent (a : classes K) : modNorm K L a ^ finrank K L = 1 := by
  rw [← map_pow,← normClass_extend]
  exact map_norm _

lemma modNorm_one (a : classes K) : modNorm K L a = 1 ↔ a ∈ classNorm K L :=
  QuotientGroup.eq_one_iff _

lemma full_power (a : fullGroup K) : modNorm K L (project K (a ^ finrank K L)) = 1 := by
  rw [map_pow,map_pow]
  exact exponent _

lemma norm_surjective_iff : classNorm K L = ⊤ ↔ modNorm K L = 1 := by
  rw [MonoidHom.ext_iff,Subgroup.eq_top_iff']
  exact forall_congr' fun _ => (modNorm_one _).symm

lemma positive_kill (x : components K) (hx : x ∈ positives K) :
    modNorm K L (project K (1,x)) = 1 := by
  obtain ⟨y,hy⟩ := positive_power (show 0 < finrank K L from Module.finrank_pos) x hx
  have e : ((1,y) : fullGroup K) ^ finrank K L = (1,x) :=
    Prod.ext (one_pow _) hy
  rw [← e]
  exact full_power _

lemma units_kill (x : Ideles K) (hx : x ∈ normUnits K L) :
    modNorm K L (project K (finitePart K x)) = 1 := by
  obtain ⟨a,rfl⟩ := hx
  rw [MonoidHom.comp_apply,← finite_part,← normClass_project,map_norm]

lemma modNorm_lc (d : EveryField.{u}) (hc : commutative K L) :
    IsLocallyConstant (modNorm K L) := by
  letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := hc }
  let V := FieldView.choose K L
  let f := (modNorm K L).comp (project K)
  have ho := normUnits_open d V (restrict_locally V) (Step.kernel V)
  haveI := top_ideles K
  have h : IsOpen (f.ker : Set (fullGroup K)) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g:=1)
    apply mem_of_superset ((ho.prod (open_positives K)).mem_nhds
      (show (1 : fullGroup K) ∈ (normUnits K L : Set (Ideles K)) ×ˢ (positives K : Set (components K))
      from ⟨(normUnits K L).one_mem,(positives K).one_mem⟩))
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have he : ((x,y) : fullGroup K) = finitePart K x * (1,y) :=
      Prod.ext (mul_one _).symm (one_mul _).symm
    change modNorm K L (project K (x,y)) = 1
    rw [he,map_mul,map_mul,units_kill _ hx,positive_kill _ hy,mul_one]
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have hx : x / x ∈ f.ker := by rw [div_self'];exact f.ker.one_mem
    filter_upwards [((continuous_id.div_const x).tendsto x) (h.mem_nhds hx)] with y hy
    exact div_eq_one.mp ((map_div f y x).symm.trans hy)
  exact IsLocallyConstant.iff_isOpen_fiber.mpr fun t =>
    (QuotientGroup.isQuotientMap_mk (Infinity.principal K).range).isOpen_preimage.mp (hf.isOpen_fiber t)
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end
