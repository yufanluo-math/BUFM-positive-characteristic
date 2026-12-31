import Packed743.B0045
import CoreBatch00300


-- Extended755.E046
section


/-! # A change of scalar on each operator preserves sums and indecomposables -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
open scoped Classical
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 430000

open Matrix
variable {I : Type u} {m n : ℕ}

namespace Scaling
def rescale (w : I → ℂˣ) (A : I → Square m) : I → Square m :=
  fun i ↦ (w i).val • A i

theorem congruent (w : I → ℂˣ) {A : I → Square m} {B : I → Square n}
    (h : EquiAction A B) : EquiAction (rescale w A) (rescale w B) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,fun i x ↦ ?_⟩
  simp only [rescale,Matrix.smul_mulVec_assoc,hf,map_smul]

def change (w : I → ℂˣ) : Class I → Class I :=
  Quotient.lift (fun a : Σ n : ℕ, I → Square n ↦ code (rescale w a.2))
    (fun _ _ h ↦ equal.mpr (congruent w h))

theorem on_code (w : I → ℂˣ) (A : I → Square m) :
    change w (code A) = code (rescale w A) := rfl

theorem scalar_blocks (r : ℂ) (A : Square m) (B : Square n) :
    r • blocks A B = blocks (r • A) (r • B) := by
  unfold blocks
  rw [← map_smul]
  congr 1
  ext (i | i) (j | j) <;> simp
end Scaling
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
open scoped Classical
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 430000

open Matrix
variable {I : Type u} {m n : ℕ}

namespace Scaling
theorem inverse (w : I → ℂˣ) (c : Class I) :
    change w⁻¹ (change w c) = c := by
  refine by_code (P:=fun z ↦ change w⁻¹ (change w z) = z) c fun n A ↦ ?_
  dsimp only
  rw [on_code,on_code]
  congr 1
  funext i
  simp only [rescale,Pi.inv_apply,smul_smul,Units.inv_mul,one_smul]

def automorphism (w : I → ℂˣ) : Class I ≃+ Class I where
  toFun := change w
  invFun := change w⁻¹
  left_inv := inverse w
  right_inv := by simpa using inverse w⁻¹
  map_add' x y := by
    refine by_code (P:=fun z ↦ change w (z+y) = change w z + change w y) x fun m A ↦ ?_
    refine by_code (P:=fun z ↦ change w (code A + z) = change w (code A) + change w z) y
      fun n B ↦ ?_
    dsimp only
    rw [add_code,on_code,on_code,on_code,add_code]
    congr 1
    funext i
    exact scalar_blocks _ _ _

theorem indecomposable_image {X : Type u} [AddCommMonoid X] (e : X ≃+ X)
    (x : X) (h : x ≠ 0 ∧ ∀ a b, a + b = x → a = 0 ∨ b = 0) :
    e x ≠ 0 ∧ ∀ a b, a + b = e x → a = 0 ∨ b = 0 := by
  refine ⟨(map_ne_zero_iff _ e.injective).mpr h.1,?_⟩
  intro a b hab
  have g : e.symm a + e.symm b = x := by rw [← map_add,hab,e.symm_apply_apply]
  simpa using h.2 _ _ g
end Scaling
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
end
end


-- Extended755.E060
section


/-! # The dimension homomorphism of simultaneous operator classes -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
open scoped Classical
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 430000

open Matrix
variable {I : Type u} {m n : ℕ}

open Module
def operatorDimension (I : Type u) : Class I →+ ℕ where
  toFun := Quotient.lift (fun s ↦ s.1) (by
    rintro A B ⟨e,_⟩
    have h := e.finrank_eq
    simpa only [VectorAt,finrank_pi,Fintype.card_fin] using h.symm)
  map_zero' := rfl
  map_add' x y := by
    induction x using by_code
    induction y using by_code
    rfl

theorem operatorDimension_code (A : I → Square n) :
    operatorDimension I (code A) = n := rfl
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
end
end


-- Extended755.E016
section



/-! # From multiplicity one at a common positive rank to the independence tests -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil Dwork.Correction Conjugation
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 340000
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {n : ℕ} {X : Catalogue.{u}} {Q : FieldView K L}

open Polynomial
namespace SatakeChoice
open Infinity Infinity.LocalType Infinity.LocalType.Logarithm

variable {W : System.{u}}

theorem independence_of_trace_laws (h : W.packets.spectrum.catalogue.IndependentTraces) :
    Independence W := by
  intro L I _ _ _ d π _ hi S hS hr c ht i
  let r : I → W.packets.spectrum.catalogue.Term L := fun a ↦ ⟨d a,π a⟩
  have hin : Function.Injective r := hi
  let f := Function.extend r c (fun _ ↦ 0)
  let s := Finset.univ.image r
  have h₀ : ∀ a ∈ s, ∀ v ∉ S, ((termData a).localAt v).unramified := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    exact hr x
  have h₁ : ∀ v ∉ S, ∀ m : ℕ, 0 < m → ∑ a ∈ s, f a * powerTrace v m a = 0 := by
    intro v hv m hm
    rw [Finset.sum_image hin.injOn]
    simp only [f,hin.extend_apply]
    exact ht v hv m hm
  have he := h s f S hS h₀ h₁ (r i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact (hin.extend_apply c (fun _ ↦ 0) i).symm.trans he

end SatakeChoice
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil Dwork.Correction Conjugation
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 340000
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {n : ℕ} {X : Catalogue.{u}} {Q : FieldView K L}

open Polynomial
namespace SatakeChoice
open Infinity Infinity.LocalType Infinity.LocalType.Logarithm

variable {W : System.{u}}

def totalRank (s : Multiset (X.Term K)) := (s.map Sigma.fst).sum

theorem rank_of_euler (v : Place K) (s : Multiset (X.Term K)) :
    (euler s v).natDegree = totalRank s := by
  induction s using Multiset.induction_on with
  | empty => simp [euler,totalRank]
  | cons a s ih =>
    have he : euler (a ::ₘ s) v = localFactor v a * euler s v := by
      rw [euler,Multiset.map_cons,Multiset.prod_cons]
      rfl
    rw [he,natDegree_mul (show localFactor v a ≠ 0 from (Matrix.charpoly_monic _).ne_zero) (euler_ne _ _),ih]
    simp only [totalRank,Multiset.map_cons,Multiset.sum_cons,localFactor,
      Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]

theorem zero_rank {s : Multiset (X.Term K)} (hz : totalRank s = 0) : s = 0 := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s _ =>
    simp only [totalRank,Multiset.map_cons,Multiset.sum_cons] at hz
    have ha : 0 < a.1 := (termData a).positive
    omega

def isobaricUniqueness (X : Catalogue.{u}) : Prop :=
  ∀ {K : Type u} [Field K] [NumberField K] (a b : Multiset (X.Term K)),
    0 < totalRank a → totalRank a = totalRank b →
    (∀ᶠ v in cofinite, Euler.product a v = Euler.product b v) → a = b

end SatakeChoice
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil Dwork.Correction Conjugation
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 340000
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {n : ℕ} {X : Catalogue.{u}} {Q : FieldView K L}

open Polynomial
namespace SatakeChoice
open Infinity Infinity.LocalType Infinity.LocalType.Logarithm

variable {W : System.{u}}

theorem infinitely_many_places (h : IntegralLevels.InfiniteFrobenius K) : Infinite (Place K) := by
  have hi := h (⊥ : IntegralLevels.Layer K) 1
  letI := hi.to_subtype
  exact Infinite.of_injective Subtype.val (Subtype.val_injective (p:=fun v ↦
    v ∈ IntegralLevels.primesFor (⊥ : IntegralLevels.Layer K) 1))

theorem isobaricUniqueness.products (h : isobaricUniqueness X)
    (hi : ∀ (K : Type u) [Field K] [NumberField K], IntegralLevels.InfiniteFrobenius K) :
    Euler.Factors X := by
  intro L _ _ a b he
  letI := infinitely_many_places (hi L)
  obtain ⟨v,hv⟩ := he.exists
  have hh := congrArg natDegree ((Euler.product_equiv v).mp hv)
  rw [rank_of_euler,rank_of_euler] at hh
  rcases Nat.eq_zero_or_pos (totalRank a) with hz|ha
  · exact (zero_rank hz).trans (zero_rank (hh.symm.trans hz)).symm
  exact h a b ha hh he

theorem independence_of_isobaric_uniqueness
    (h : isobaricUniqueness W.packets.spectrum.catalogue)
    (hi : ∀ (K : Type u) [Field K] [NumberField K], IntegralLevels.InfiniteFrobenius K) :
    Independence W :=
  independence_of_trace_laws (Euler.factors_iff.mp (h.products hi))

end SatakeChoice
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

end
end


-- Extended755.E259
section


/-! # Indecomposability even for arbitrary simultaneous summands -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open LocalSegments LocalComparison.Common
open scoped Classical
universe u
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 650000
variable {I : Type u} {m n k : ℕ}

/-- A vector killed by some power is killed in at most the dimension
of the representation. -/
theorem bound_length (A : Square m) (x : VectorAt m) {d e : ℕ} (he : m ≤ e)
    (hx : (A ^ d) *ᵥ x = 0) : (A ^ e) *ᵥ x = 0 := by
  let T := Matrix.toLinAlgEquiv' (n:=Fin m) (R:=ℂ)
  have h (j : ℕ) : ((T A)^j) x = (A^j) *ᵥ x := by rw [← map_pow]; rfl
  have hg : finrank ℂ (VectorAt m) = m := by simp only [VectorAt,finrank_pi,Fintype.card_fin]
  have hd : x ∈ LinearMap.ker ((T A)^d) := LinearMap.mem_ker.mpr ((h d).trans hx)
  have hb : x ∈ LinearMap.ker ((T A)^e) := by
    rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le (hg.le.trans he)]
    exact Module.End.ker_pow_le_ker_pow_finrank _ _ hd
  rw [← h e,LinearMap.mem_ker.mp hb]

theorem carry_powers {A : Square m} {B : Square n} {F : Square k}
    (t : VectorAt k ≃ₗ[ℂ] VectorAt (m+n))
    (ht : ∀ x, blocks A B *ᵥ t x = t (F *ᵥ x)) (x : VectorAt k) (j : ℕ) :
    decompose m n (t ((F^j) *ᵥ x)) =
      ((A^j) *ᵥ (decompose m n (t x)).1,(B^j) *ᵥ (decompose m n (t x)).2) := by
  induction j with
  | zero => simp only [pow_zero,one_mulVec]
  | succ j ih =>
    rw [pow_succ',pow_succ' A,pow_succ' B,← mulVec_mulVec,← ht,decompose_blocks,ih,
      mulVec_mulVec,mulVec_mulVec]

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open LocalSegments LocalComparison.Common
open scoped Classical
universe u
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 650000
variable {I : Type u} {m n k : ℕ}

theorem both_blocks_die {A : Square m} {B : Square n} {F : Square k}
    (t : VectorAt k ≃ₗ[ℂ] VectorAt (m+n))
    (ht : ∀ x, blocks A B *ᵥ t x = t (F *ᵥ x))
    (hm : 0 < m) (hn : 0 < n) (hf : F^k = 0) : F^(k-1) = 0 := by
  have hk := t.finrank_eq
  simp only [VectorAt,finrank_pi,Fintype.card_fin] at hk
  have kill (x : VectorAt k) : (F^(k-1)) *ᵥ x = 0 := by
    have h := (carry_powers t ht x k).symm
    rw [hf,zero_mulVec,map_zero,map_zero,Prod.mk_eq_zero] at h
    apply t.injective
    apply (decompose m n).injective
    rw [map_zero,map_zero,carry_powers t ht,Prod.mk_eq_zero]
    exact ⟨bound_length _ _ (by omega) h.1,bound_length _ _ (by omega) h.2⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [kill,zero_mulVec]

/-- The index of one operator detects indecomposability in the entire
monoid of simultaneous matrix classes. The potential summands need not
be Weil–Deligne parameters in advance. -/
theorem one_block (F : I → Square k) (i : I) (hk : 0 < k)
    (hz : F i ^ k = 0) (hl : F i ^ (k-1) ≠ 0) :
    indecomposable (code F) := by
  refine ⟨code_ne_zero F hk,?_⟩
  intro a b
  induction a using by_code with
  | h m A =>
    induction b using by_code with
    | h n B =>
      intro h
      by_cases hm : m = 0
      · subst m
        left
        exact congrArg code (show A = fun _ ↦ (0 : Square 0) from Subsingleton.elim _ _)
      by_cases hn : n = 0
      · subst n
        right
        exact congrArg code (show B = fun _ ↦ (0 : Square 0) from Subsingleton.elim _ _)
      rw [add_code] at h
      obtain ⟨t,ht⟩ := equal.mp h
      exact (hl (both_blocks_die t (ht i) (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hz)).elim

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
end
end
