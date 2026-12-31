import CoreBatch00316
import CoreBatch00327
import BUFM.DepthCriteria
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import CoreBatch00297
import CoreBatch00303
import CoreBatch00198
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Basis.VectorSpace
import BUFM.CommutingCone
import Mathlib.Combinatorics.Enumerative.Partition
import BUFM.UnramifiedClosed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel


-- Positive.RegularLengthCons
section




/-! # The ideals of initial segments after adjoining a first term -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}


theorem cons_prefix (a : A) (y : Fin n → A) (h : k ≤ n) :
    preceding (Fin.cons a y : Fin (n+1) → A) (k+1) = Ideal.span {a} ⊔ preceding y k := by
  induction k with
  | zero =>
    rw [show 0+1=(0 : Fin (n+1)).val+1 from rfl,after,Fin.cons_zero,Fin.val_zero,
      zero,zero,sup_bot_eq,bot_sup_eq]
  | succ k ih =>
    let j : Fin n := ⟨k,h⟩
    rw [show k+1+1=j.succ.val+1 from rfl,after,Fin.cons_succ,Fin.val_succ,
      ih (by omega),after y j,sup_assoc]

theorem RegularLength.list (h : RegularLength I n) :
    ∃ y : Fin n → A, I ⊔ equations y ≠ ⊤ ∧
      ∀ j, RegularMod (I ⊔ preceding y j.val) (y j) := by
  induction n generalizing I with
  | zero =>
    refine ⟨Fin.elim0,?_,fun j ↦ Fin.elim0 j⟩
    rw [← last,zero,sup_bot_eq]
    exact h.proper
  | succ n ih =>
    obtain ⟨a,ha,h⟩ := h
    obtain ⟨y,hy,hr⟩ := ih h
    refine ⟨Fin.cons a y,?_,?_⟩
    · rwa [← last,cons_prefix a y le_rfl,last,← sup_assoc]
    · intro j
      cases j using Fin.cases with
      | zero => rwa [Fin.cons_zero,Fin.val_zero,zero,sup_bot_eq]
      | succ j =>
        rw [Fin.cons_succ,Fin.val_succ,cons_prefix a y j.isLt.le,← sup_assoc]
        exact hr j

end BUFM.Geometry.FlatCut

end
end


-- Positive.LengthAndDepth
section


/-! # The recursive bound agrees with depth defined by ordered finite sequences -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}


theorem length_suffix {y : Fin n → A} (h : Sequence y) (he : k+m=n) :
    RegularLength (preceding y k) m := by
  induction m generalizing k with
  | zero =>
    rw [Nat.add_zero] at he
    rw [he,last]
    exact h.1
  | succ m ih =>
    let j : Fin n := ⟨k,by omega⟩
    refine ⟨y j,((criterion y).mp h).2 j,?_⟩
    have ht := ih (k:=j.val+1) (by dsimp [j]; omega)
    rw [after] at ht
    exact ht

theorem length_iff_depth :
    RegularLength (⊥ : Ideal A) n ↔ Deep A n := by
  constructor
  · intro h
    obtain ⟨y,hy,hr⟩ := h.list
    simp only [bot_sup_eq] at hy hr
    exact ⟨n,le_rfl,y,(criterion y).mpr ⟨hy,hr⟩⟩
  · rintro ⟨m,hm,y,hy⟩
    have h := length_suffix hy (Nat.zero_add m)
    rw [zero] at h
    exact h.shorten hm

end BUFM.Geometry.FlatCut

end
end


-- Positive.DepthAfterSequence
section


/-! # The depth bound drops by at most the length of any given regular sequence -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

variable [IsLocalRing A] [IsNoetherianRing A]


theorem length_prefix {y : Fin n → A} (h : Sequence y) (hk : k ≤ n)
    (hd : Deep A (k+m)) : RegularLength (preceding y k) m := by
  induction k generalizing m with
  | zero =>
    rw [zero,length_iff_depth]
    rwa [Nat.zero_add] at hd
  | succ k ih =>
    let j : Fin n := ⟨k,hk⟩
    have hr := ((criterion y).mp h).2 j
    have ha : y j ∈ maximalIdeal A :=
      le_maximalIdeal h.1 (Ideal.subset_span (Set.mem_range_self j))
    have he := ih (m:=m+1) (by omega) (by rwa [show k+(m+1)=k+1+m by omega])
    rw [show k+1=j.val+1 from rfl,after]
    exact he.drop hr ha

theorem depth (y : Fin n → A) (h : Sequence y) (hd : Deep A (n+m)) :
    Deep (A ⧸ equations y) m := by
  have hl := length_prefix h le_rfl hd
  rw [last] at hl
  exact length_iff_depth.mp hl.quotient

end BUFM.Geometry.FlatCut

end
end


-- Positive.LocalQuotientSizes
section



/-! # The cardinality of each integral quotient in terms of the residue degree -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open Sites Completions Control
set_option synthInstance.maxHeartbeats 120000

theorem at_max (v : Place K) (n : ℕ) :
    Nat.card (O v ⧸ maximalIdeal (O v)^n) = Nat.card (𝓞 K ⧸ (idealOf v)^n) := by
  have ho : Function.Surjective (eval v.val n) := by
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective (I:=v.val^n) x
    exact ⟨incl _ y,rfl⟩
  exact Nat.card_congr (((Ideal.quotEquivOfEq (eval_kernel v n).symm).trans
    (RingHom.quotientKerEquivOfSurjective ho)).toEquiv)

theorem power_count (v : Place K) (n : ℕ) :
    Nat.card (O v ⧸ maximalIdeal (O v)^n) = (Primes.norm v)^n := by
  rw [at_max]
  exact map_pow Ideal.absNorm (idealOf v) n

theorem norm_count (v : Place K) :
    Primes.norm v = Primes.below v ^ (rational (Primes.below v)).inertiaDeg (idealOf v) := by
  let p := Primes.below v
  let l := rational p
  haveI : Fact p.Prime := ⟨RationalSet.prime v⟩
  haveI : l.IsMaximal := rational_max p
  haveI : (idealOf v).LiesOver l := lies v
  letI := Ideal.Quotient.field l
  let e : (ℤ ⧸ l) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
  haveI : Finite (ℤ ⧸ l) := Finite.of_injective e e.injective
  haveI : Finite (𝓞 K ⧸ idealOf v) := res_finite v
  haveI : Module.Finite (ℤ ⧸ l) (𝓞 K ⧸ idealOf v) := Module.Finite.of_finite
  have hc : Nat.card (ℤ ⧸ l) = p :=
    (Nat.card_congr e.toEquiv).trans (Nat.card_eq_fintype_card.trans (ZMod.card _))
  change Nat.card (𝓞 K ⧸ idealOf v) = p ^ l.inertiaDeg (idealOf v)
  rw [Module.natCard_eq_pow_finrank (K:=ℤ ⧸ l),hc,Ideal.inertiaDeg_algebraMap]

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.RamifiedMatrixBound
section


/-! # An exact stabilizer bound over ramified local fields -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open Sites Completions Control
set_option synthInstance.maxHeartbeats 120000

theorem at_two (v : Place K) (h : Primes.below v = p) :
    Nat.card (O v ⧸ modulus p (O v)^2) = (p^2)^degree v := by
  rw [modulus_exact v h,← pow_mul,power_count,norm_count,← pow_mul,← pow_mul]
  rw [← h]
  congr 1
  change _ = 2 * (ram v * _)
  ring

theorem bound_at_two (v : Place K) (h : Primes.below v = p)
    (ι : Type u) [Fintype ι] {j : ℕ} (hj : degree v ≤ j) :
    bound p (O v) ι ≤ sizeBound p j (Fintype.card ι) := by
  have hp : p.Prime := h ▸ RationalSet.prime v
  rw [bound,Nat.card_congr Matrix.of.symm,Nat.card_fun,Nat.card_fun,
    Nat.card_eq_fintype_card (α := ι),at_two v h]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (pow_pos hp.pos 2) hj) _) _


end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.SlopeAtPrime
section




/-! # Normalizing the coefficient valuation at a prime over p -/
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

variable {K : Type u} [Field K] [NumberField K] {v : Place K} {p : ℕ}

theorem divides_norm (hv : Primes.below v = p) : p ∣ Primes.norm v := by
  rw [← hv,PlaceRing.norm_count]
  refine dvd_pow_self _ (fun h ↦ ?_)
  have e := PlaceRing.norm_count v
  rw [h,pow_zero] at e
  exact (Completions.positive_norm v).ne' e

variable [CharP (ResidueField R) p] [CharZero R]

omit [CharZero R] in
theorem nonunit (hv : Primes.below v = p) : ¬ IsUnit (Primes.norm v : R) := by
  intro h
  have he := h.map (residue R)
  rw [map_natCast, (CharP.cast_eq_zero_iff _ p _).mpr (divides_norm hv)] at he
  exact he.ne_zero rfl

def atPrime (hv : Primes.below v = p) : Slope (Closure R) (Primes.norm v) :=
  D.slope (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans Nat.zero_lt_one
    (Completions.positive_norm v)))) (nonunit hv)

theorem above_atPrime (hv : Primes.below v = p) : (D.atPrime hv).AboveRing R :=
  D.above _ _


end Comparison
end BUFM.PositiveBG.Coefficient

end
end


-- Positive.TheDeterminantOfAStableSubspaceFromAnAmbientPeriodComparison
section




/-! # A determinant period for a subspace by a split maximal minor -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Inertia
open Matrix Module
universe u v w z t
set_option maxHeartbeats 3100000

variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]
    {W : Type w} [Fintype W]

/-- A split injection over an arbitrary nonzero commutative ring has
a nonzero maximal minor. No integrality of a tensor product is needed. -/
theorem minor_of_split [Nontrivial R] (C : Matrix W ι R)
    (D : Matrix ι W R) (h : D * C = 1) :
    ∃ f : ι → W, (C.submatrix f id).det ≠ 0 := by
  classical
  by_contra! hzero
  let L := (detRowAlternating (n:=ι) (R:=R)).toMultilinearMap
  let g : ι → W → ι → R := fun i w ↦ D i w • C w
  have hs : L (fun i ↦ ∑ w, g i w) = 0 := by
    rw [L.map_sum (α:=fun _ ↦ W) g]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    change L (fun i ↦ D i (f i) • C (f i)) = 0
    rw [L.map_smul_univ (fun i ↦ D i (f i)) (fun i ↦ C (f i))]
    change _ • (C.submatrix f id).det = 0
    rw [hzero,smul_zero]
  have he : (fun i ↦ ∑ w, g i w) = (D * C : Matrix ι ι R) := by
    funext i j
    simp only [Finset.sum_apply,g,Pi.smul_apply,smul_eq_mul,Matrix.mul_apply]
  rw [he] at hs
  change (D * C).det = 0 at hs
  rw [h,det_one] at hs
  exact one_ne_zero hs
end BUFM.PositiveBG.Crystalline.Inertia
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Inertia
open Matrix Module
universe u v w z t
set_option maxHeartbeats 3100000

variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]
    {W : Type w} [Fintype W]

omit [Fintype W] in
theorem transformed_minor {C : Matrix W ι R} {M : Matrix ι ι R}
    {s : R →+* R} (h : C.map s = C * M) (f : ι → W) :
    s (C.submatrix f id).det = (C.submatrix f id).det * M.det := by
  rw [s.map_det]
  change ((C.map s).submatrix f id).det = _
  rw [h,Matrix.submatrix_mul C M f id id Function.bijective_id,
    Matrix.submatrix_id_id,Matrix.det_mul]

variable {F : Type z} [Field F] {I : Type t}

theorem scalar_cancel [Algebra F R] {x : R} (hx : x ≠ 0)
    {a b : F} (h : algebraMap F R a * x = algebraMap F R b * x) : a = b := by
  exact smul_left_injective F hx (by simpa only [Algebra.smul_def] using h)
end BUFM.PositiveBG.Crystalline.Inertia
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Inertia
open Matrix Module
universe u v w z t
set_option maxHeartbeats 3100000

variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]
    {W : Type w} [Fintype W]

variable {F : Type z} [Field F] {I : Type t}

/-- A determinant on a stable subspace can be compared to a period
without choosing a crystalline basis of the subspace. -/
theorem determinant_from_subgroup [Nontrivial R] [Algebra F R]
    (s : I → R →+* R) (U : Set I)
    (hU : ∀ x : R, (∀ g ∈ U, s g x = x) → ∀ g, s g x = x)
    (C : Matrix W ι R) (D : Matrix ι W R) (hDC : D * C = 1)
    (M : I → Matrix ι ι F)
    (hC : ∀ g, C.map (s g) = C * (algebraMap F R).mapMatrix (M g))
    (b : I → F) (t : Rˣ) (ht : ∀ g, s g t.val = algebraMap F R (b g) * t.val)
    (hb : ∀ g ∈ U, (M g).det = b g) : ∀ g, (M g).det = b g := by
  obtain ⟨f,hf⟩ := minor_of_split C D hDC
  let d := (C.submatrix f id).det
  have hd : ∀ g, s g d = algebraMap F R (M g).det * d := by
    intro g
    rw [show s g d = _ from transformed_minor (hC g) f, ← RingHom.map_det, mul_comm]
  have hfix : ∀ g, s g (d * t.inv) = d * t.inv := by
    apply hU
    intro g hg
    apply (t.isUnit.map (s g)).mul_right_cancel
    rw [← map_mul, mul_assoc, t.inv_val, mul_one, hd, hb g hg, ht]
    rw [mul_assoc, mul_comm t.inv, mul_assoc _ t.val, t.val_inv, mul_one, mul_comm]
  intro g
  apply scalar_cancel (R:=R) (x:=d) hf
  rw [← hd, show s g d = s g (d * t.inv) * s g t.val by
    rw [← map_mul,mul_assoc,t.inv_val,mul_one], hfix, ht]
  calc
    _ = algebraMap F R (b g) * d * (t.inv * t.val) := by ring
    _ = _ := by rw [t.inv_val,mul_one]
end BUFM.PositiveBG.Crystalline.Inertia

end
end


-- Positive.TheCharactersAndEveryDeterminantInADecreasingFiltration
section





/-! # A matrix of the action on each filtration step with its prescribed determinant -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Inertia
open Matrix Module
universe u v w z
set_option maxHeartbeats 3700000
variable {n : ℕ} {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    {ι : Type w} [Fintype ι] {G : Type z}

def tailProd {A : Type*} [CommMonoid A] (f : Fin n → A) (j : ℕ) :=
  ∏ i : Fin n with j ≤ i.val, f i

theorem tailProd_end {A : Type*} [CommMonoid A] (f : Fin n → A) : tailProd f n = 1 := by
  have h : (Finset.univ.filter fun i : Fin n ↦ n ≤ i.val) = ∅ := by
    ext a
    simp [not_le_of_gt a.isLt]
  rw [tailProd,h,Finset.prod_empty]

theorem tailProd_next {A : Type*} [CommMonoid A] (f : Fin n → A) (a : Fin n) :
    tailProd f a.val = f a * tailProd f (a.val + 1) := by
  have he : (Finset.univ.filter fun i : Fin n ↦ a.val ≤ i.val) =
      insert a (Finset.univ.filter fun i : Fin n ↦ a.val + 1 ≤ i.val) := by
    ext b
    simp only [Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  rw [tailProd,he,Finset.prod_insert (by simp),tailProd]

theorem tailProd_unique {A : Type*} [CommGroup A] {f h : Fin n → A}
    (he : ∀ j ≤ n, tailProd f j = tailProd h j) : ∀ i, f i = h i := by
  intro i
  apply mul_right_cancel (b:=tailProd h (i.val+1))
  rw [← tailProd_next h i,← he i.val i.isLt.le,tailProd_next f i,he (i.val+1) i.isLt]
end BUFM.PositiveBG.Crystalline.Inertia
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Inertia
open Matrix Module
universe u v w z
set_option maxHeartbeats 3700000
variable {n : ℕ} {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    {ι : Type w} [Fintype ι] {G : Type z}

omit [Fintype ι] in
theorem adjoin_vector {x : V} {b : ι → V} (hi : LinearIndependent F b)
    (hx : x ∉ Submodule.span F (Set.range b)) :
    LinearIndependent F (Sum.elim (fun _ : Unit ↦ x) b) := by
  have h0 : x ≠ 0 := fun h ↦ hx (h.symm ▸ Submodule.zero_mem _)
  refine linearIndependent_sum.mpr ⟨(linearIndependent_unique_iff _).mpr h0,hi,?_⟩
  change Disjoint (Submodule.span F (Set.range (fun _ : Unit ↦ x)))
    (Submodule.span F (Set.range b))
  rw [Set.range_const,disjoint_comm,Submodule.disjoint_span_singleton' h0]
  exact hx

theorem add_one_matrix [DecidableEq ι] {b : ι → V}
    (x : V) (T : V →ₗ[F] V) (c : F) (r : ι → F)
    (hr : ∑ i, r i • b i = T x - c • x) (A : Matrix ι ι F)
    (hA : ∀ j, T (b j) = ∑ i, A i j • b i) :
    ∃ M : Matrix (Unit ⊕ ι) (Unit ⊕ ι) F,
      M.det = c * A.det ∧ ∀ j, T (Sum.elim (fun _ : Unit ↦ x) b j) =
        ∑ i, M i j • Sum.elim (fun _ : Unit ↦ x) b i := by
  refine ⟨Matrix.fromBlocks (of (fun _ _ : Unit ↦ c)) 0
    (of (fun i _ ↦ r i)) A,?_,?_⟩
  · rw [det_fromBlocks_zero₁₂,det_unique]
    rfl
  rintro (⟨⟩|j)
  · simp only [Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
      fromBlocks_apply₁₁, fromBlocks_apply₂₁, of_apply]
    rw [hr,add_sub_cancel]
  · simp [Fintype.sum_sum_type,hA]
end BUFM.PositiveBG.Crystalline.Inertia
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Inertia
open Matrix Module
universe u v w z
set_option maxHeartbeats 3700000
variable {n : ℕ} {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    {ι : Type w} [Fintype ι] {G : Type z}

/-- For a decreasing filtration with one-dimensional graded pieces, only
the determinant of the action on each step will be needed. -/
theorem tail_basis [FiniteDimensional F V]
    (T : G → V →ₗ[F] V) (H : ℕ → Submodule F V) (hH : Antitone H)
    (hD : ∀ j, finrank F (H j) = n - j) (c : G → Fin n → Fˣ)
    (h : ∀ i : Fin n, ∀ g, ∀ x ∈ H i.val, T g x - (c g i).val • x ∈ H (i.val+1))
    (j : ℕ) (hj : j ≤ n) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (b : α → V) (M : G → Matrix α α F),
      LinearIndependent F b ∧ Submodule.span F (Set.range b) = H j ∧
      (∀ g, (M g).det = (tailProd (c g) j).val) ∧
      ∀ g a, T g (b a) = ∑ i, M g i a • b i := by
  classical
  induction hj using Nat.decreasingInduction with
  | self =>
    refine ⟨Empty,inferInstance,inferInstance,Empty.elim,fun _ ↦ 1,
      linearIndependent_empty_type,?_,fun g ↦ ?_,fun g a ↦ a.elim⟩
    · rw [Set.range_eq_empty,Submodule.span_empty]
      exact (Submodule.finrank_eq_zero.mp (by rw [hD,Nat.sub_self])).symm
    · rw [det_one,tailProd_end,Units.val_one]
  | of_succ j hj ih =>
    obtain ⟨α,hα,dα,b,M,hi,he,hd,hm⟩ := ih
    have hn : ¬ H j ≤ H (j+1) := by
      intro hs
      have hh := Submodule.finrank_mono hs
      rw [hD,hD] at hh
      omega
    obtain ⟨x,hx,hx'⟩ : ∃ x ∈ H j, x ∉ H (j+1) := by
      by_contra! he
      exact hn (fun _ h ↦ he _ h)
    let a := (⟨j,hj⟩ : Fin n)
    have ha := adjoin_vector (x:=x) hi (by rwa [he])
    have hs : Submodule.span F (Set.range (Sum.elim (fun _ : Unit ↦ x) b)) = H j := by
      apply Submodule.eq_of_le_of_finrank_eq
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨(_|i),rfl⟩
        · exact hx
        · apply hH (Nat.le_succ j)
          rw [← he]
          exact Submodule.subset_span (Set.mem_range_self i)
      · have hi' := finrank_span_eq_card hi
        rw [he,hD] at hi'
        rw [finrank_span_eq_card ha,Fintype.card_sum,Fintype.card_unit,hD]
        omega
    have ht (g : G) := h a g x hx
    choose r hr using fun g ↦ (Submodule.mem_span_range_iff_exists_fun F (v:=b)).mp
      (show T g x - (c g a).val • x ∈ Submodule.span F (Set.range b) by rw [he]; exact ht g)
    choose N hN hN' using fun g ↦ add_one_matrix x (T g) (c g a).val (r g) (hr g) (M g) (hm g)
    refine ⟨Unit ⊕ α,inferInstance,inferInstance,_,N,ha,hs,fun g ↦ ?_,hN'⟩
    rw [hN,hd,show j = a.val from rfl,tailProd_next]
    rfl
end BUFM.PositiveBG.Crystalline.Inertia

end
end


-- Positive.AllTheGradedInertialCharactersFromTheFullAmbientPeriodBasis
section





/-! # Comparison on all graded characters without a crystalline basis of the summand -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Inertia
open Matrix Module
universe u v w z r t
set_option maxHeartbeats 3700000
variable {n : ℕ} {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    {ι : Type w} [Fintype ι] {G : Type z}

variable {W : Type r} [Fintype W] [DecidableEq W] [DecidableEq ι]
    {R : Type t} [CommRing R]

theorem column_retraction (X : Matrix W ι F) (hi : LinearIndependent F X.col) :
    ∃ D : Matrix ι W F, D * X = 1 := by
  have hX : Function.Injective (toLin' X) := mulVec_injective_iff.mpr hi
  obtain ⟨D,hD⟩ := LinearMap.exists_leftInverse_of_injective (toLin' X)
    (LinearMap.ker_eq_bot.mpr hX)
  refine ⟨LinearMap.toMatrix' D,?_⟩
  apply Matrix.toLin'.injective
  rw [toLin'_mul,Matrix.toLin'_toMatrix',hD,toLin'_one]

theorem adapted_columns [FiniteDimensional F V]
    (e : V →ₗ[F] (W → F)) (he : Function.Injective e)
    (T : G → V →ₗ[F] V) (H : ℕ → Submodule F V) (hH : Antitone H)
    (hD : ∀ j, finrank F (H j) = n - j) (c : G → Fin n → Fˣ)
    (h : ∀ i : Fin n, ∀ g, ∀ x ∈ H i.val, T g x - (c g i).val • x ∈ H (i.val+1))
    (A : G → Matrix W W F)
    (hA : ∀ g x, A g *ᵥ e x = e (T g x)) (j : ℕ) (hj : j ≤ n) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α)
      (X : Matrix W α F) (D : Matrix α W F) (M : G → Matrix α α F),
      D * X = 1 ∧ (∀ g, (M g).det = (tailProd (c g) j).val) ∧
        ∀ g, A g * X = X * M g := by
  obtain ⟨α,_,_,b,M,hi,_,hd,hm⟩ := tail_basis T H hH hD c h j hj
  let X : Matrix W α F := of fun i a ↦ e (b a) i
  obtain ⟨D,hDX⟩ := column_retraction X (hi.map' e (LinearMap.ker_eq_bot.mpr he))
  refine ⟨α,_,_,X,D,M,hDX,hd,fun g ↦ ?_⟩
  ext i a
  change (A g *ᵥ e (b a)) i = _
  rw [hA,hm,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Matrix.mul_apply,X,of_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
end BUFM.PositiveBG.Crystalline.Inertia
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Inertia
open Matrix Module
universe u v w z r t
set_option maxHeartbeats 3700000
variable {n : ℕ} {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    {ι : Type w} [Fintype ι] {G : Type z}

variable {W : Type r} [Fintype W] [DecidableEq W] [DecidableEq ι]
    {R : Type t} [CommRing R]

variable [Algebra F R]

theorem in_period_coordinates (s : R →+* R)
    (hs : ∀ a, s (algebraMap F R a) = algebraMap F R a)
    (Y : GL W R) (A : Matrix W W F)
    (hY : (algebraMap F R).mapMatrix A * s.mapMatrix Y.val = Y.val)
    (X : Matrix W ι F) (M : Matrix ι ι F) (hX : A * X = X * M) :
    (Y.inv * X.map (algebraMap F R)).map s =
      Y.inv * X.map (algebraMap F R) * (algebraMap F R).mapMatrix M := by
  let j := algebraMap F R
  have he : (Y.inv).map s = Y.inv * A.map j := by
    change s.mapMatrix Y.inv = Y.inv * j.mapMatrix A
    have hu : s.mapMatrix Y.val * s.mapMatrix Y.inv = 1 := by
      rw [← map_mul,Y.val_inv,map_one]
    calc
      s.mapMatrix Y.inv = Y.inv * Y.val * s.mapMatrix Y.inv := by rw [Y.inv_val,one_mul]
      _ = Y.inv * (j.mapMatrix A * s.mapMatrix Y.val) * s.mapMatrix Y.inv := by rw [hY]
      _ = _ := by rw [Matrix.mul_assoc,Matrix.mul_assoc,hu,mul_one]
  have hf : (X.map j).map s = X.map j := by ext; exact hs _
  change (Y.inv * X.map j).map s = Y.inv * X.map j * M.map j
  rw [Matrix.map_mul,he,hf,Matrix.mul_assoc,← Matrix.map_mul,hX,Matrix.map_mul,Matrix.mul_assoc]

omit [Fintype ι] in
theorem columns_left_inverse (Y : GL W R)
    (X : Matrix W ι F) (D : Matrix ι W F) (h : D * X = 1) :
    (D.map (algebraMap F R) * Y.val) * (Y.inv * X.map (algebraMap F R)) = 1 := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Y.val,Y.val_inv,Matrix.one_mul,← Matrix.map_mul,h]
  exact Matrix.map_one _ (map_zero _) (map_one _)
end BUFM.PositiveBG.Crystalline.Inertia
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Inertia
open Matrix Module
universe u v w z r t
set_option maxHeartbeats 3700000
variable {n : ℕ} {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    {ι : Type w} [Fintype ι] {G : Type z}

variable {W : Type r} [Fintype W] [DecidableEq W] [DecidableEq ι]
    {R : Type t} [CommRing R]

theorem tail_period [Algebra F R] (s : R →+* R)
    (b : Fin n → Fˣ) (t : Fin n → Rˣ)
    (h : ∀ i, s (t i).val = algebraMap F R (b i).val * (t i).val) (j : ℕ) :
    s (tailProd t j).val = algebraMap F R (tailProd b j).val * (tailProd t j).val := by
  change s (Units.coeHom R (tailProd t j)) = algebraMap F R (Units.coeHom F (tailProd b j)) *
    Units.coeHom R (tailProd t j)
  simp only [tailProd,map_prod,Units.coeHom_apply,h,Finset.prod_mul_distrib]

/-- Assume a fixed basis on the ambient representation. For a preserved
subspace with an ordinary flag, each graded character agreeing with a
period on the subgroup agrees on the whole group. -/
theorem graded_on_all_inertia [Algebra F R] [Nontrivial R] [FiniteDimensional F V]
    (s : G → R →+* R) (hs : ∀ g a, s g (algebraMap F R a) = algebraMap F R a)
    (U : Set G) (hU : ∀ x : R, (∀ g ∈ U, s g x = x) → ∀ g, s g x = x)
    (e : V →ₗ[F] (W → F)) (he : Function.Injective e)
    (T : G → V →ₗ[F] V) (H : ℕ → Submodule F V) (hH : Antitone H)
    (hD : ∀ j, finrank F (H j) = n - j) (c : G → Fin n → Fˣ)
    (h : ∀ i : Fin n, ∀ g, ∀ x ∈ H i.val, T g x - (c g i).val • x ∈ H (i.val+1))
    (A : G → Matrix W W F)
    (hA : ∀ g x, A g *ᵥ e x = e (T g x)) (Y : GL W R)
    (hY : ∀ g, (algebraMap F R).mapMatrix (A g) * (s g).mapMatrix Y.val = Y.val)
    (b : G → Fin n → Fˣ) (t : Fin n → Rˣ)
    (ht : ∀ g i, s g (t i).val = algebraMap F R (b g i).val * (t i).val)
    (hb : ∀ g ∈ U, ∀ i, c g i = b g i) : ∀ g i, c g i = b g i := by
  intro g
  apply tailProd_unique
  intro j hj
  obtain ⟨α,_,_,X,D,M,hD',hd,hM⟩ := adapted_columns e he T H hH hD c h A hA j hj
  apply Units.ext
  rw [← hd]
  refine determinant_from_subgroup s U hU _ _ (columns_left_inverse Y X D hD') M
    (fun g ↦ in_period_coordinates (s g) (hs g) Y _ (hY g) X _ (hM g))
    (fun g ↦ (tailProd (b g) j).val) (tailProd t j)
    (fun g ↦ tail_period (s g) (b g) t (ht g) j) ?_ g
  intro u hu
  rw [hd,show c u = b u from funext (hb u hu)]
end BUFM.PositiveBG.Crystalline.Inertia

end
end


-- Positive.TheJordanPartitionFromTheVanishingOfPowerMinors
section



/-! # The rank tests for a nilpotent Jordan partition -/

noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix IsLocalRing Geometry Curves
universe u
set_option maxHeartbeats 1500000
variable {A R : Type u} [CommRing A] [CommRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : Ideal R} {a : A}
    {n p q h : ℕ}
/-- Rank of the a-th power of the standard nilpotent of shape d. -/
def jordanRank (d : Nat.Partition n) (a : ℕ) :=
  (d.parts.map fun b ↦ b-a).sum

/-- Determinantal tests in the residue field of a prime, evaluated before passage to a fraction field. -/
def Pattern (P : Ideal R) (J : Matrix ι ι R) (d : Nat.Partition (Fintype.card ι)) : Prop :=
  ∀ a r : ℕ, (∀ i j : Fin r → ι, ((J ^ a).submatrix i j).det ∈ P) ↔ jordanRank d a < r

theorem pattern_comap (f : A →+* R) (J : Matrix ι ι A)
    (d : Nat.Partition (Fintype.card ι)) :
    Pattern (P.comap f) J d ↔ Pattern P (f.mapMatrix J) d := by
  unfold Pattern
  simp only [Ideal.mem_comap, RingHom.map_det, ← map_pow f.mapMatrix J]
  rfl

end BUFM.TameGeometry.JordanLabel

end


noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix IsLocalRing Geometry Curves
universe u
set_option maxHeartbeats 1500000
variable {A R : Type u} [CommRing A] [CommRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : Ideal R} {a : A}
    {n p q h : ℕ}
theorem second_difference (m : Multiset ℕ) (a : ℕ) :
    (m.map (fun b ↦ b - a)).sum + (m.map (fun b ↦ b - (a + 2))).sum =
    2 * (m.map (fun b ↦ b - (a+1))).sum + m.count (a+1) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons]
    split <;> omega

theorem ranks_determine {d e : Nat.Partition n} (h : ∀ a, jordanRank d a = jordanRank e a) :
    d = e := by
  apply Nat.Partition.ext
  refine Multiset.ext.mpr ?_
  rintro (_|a)
  · rw [Multiset.count_eq_zero.mpr fun w ↦ (lt_irrefl _) (d.parts_pos w),
        Multiset.count_eq_zero.mpr fun w ↦ (lt_irrefl _) (e.parts_pos w)]
  · have hd := second_difference d.parts a
    have he := second_difference e.parts a
    unfold jordanRank at h
    rw [h a, h (a+2), h (a+1)] at hd
    exact Nat.add_left_cancel (hd.symm.trans he)

theorem Pattern.unique {J : Matrix ι ι R} {d e : Nat.Partition (Fintype.card ι)}
    (hd : Pattern P J d) (he : Pattern P J e) : d = e := by
  apply ranks_determine
  intro a
  have left := ((hd a _).mp ((he a _).mpr (Nat.lt_succ_self _)))
  have right := ((he a _).mp ((hd a _).mpr (Nat.lt_succ_self _)))
  omega

end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.RankInequalitiesForAPermutationOfPartitions
section


/-! # Specialization cannot decrease ranks in a permutation of the partitions -/

noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix IsLocalRing Geometry Curves
universe u
set_option maxHeartbeats 1500000
variable {A R : Type u} [CommRing A] [CommRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : Ideal R} {a : A}
    {n p q h : ℕ}
theorem Pattern.drop {J : Matrix ι ι R} {d e : Nat.Partition (Fintype.card ι)} {Q : Ideal R}
    (hd : Pattern P J d) (he : Pattern Q J e) (hs : P ≤ Q) (a : ℕ) :
    jordanRank e a ≤ jordanRank d a := by
  exact Nat.lt_succ_iff.mp ((he a _).mp fun i j ↦ hs ((hd a _).mpr (Nat.lt_succ_self _) i j))

/-- A permutation of the partitions cannot decrease any of the ranks
without increasing at least one rank somewhere. -/
theorem no_rank_loss {f : Nat.Partition n → Nat.Partition n} (hf : Function.Injective f)
    (hl : ∀ d a, jordanRank d a ≤ jordanRank (f d) a) (d) : f d = d := by
  classical
  letI := Fintype.ofFinite (Nat.Partition n)
  let g := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  apply ranks_determine
  intro a
  have H : (∑ b, jordanRank b a) = ∑ b, jordanRank (f b) a :=
    (g.sum_comp (fun b ↦ jordanRank b a)).symm
  exact ((Finset.sum_eq_sum_iff_of_le (fun x _ ↦ hl x a)).mp H d (Finset.mem_univ _)).symm

end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.TheOnesPartitionInTheCompletedSpecialFibre
section



/-! # The all-ones partition and the unramified locus -/

noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix IsLocalRing Geometry Curves
universe u
set_option maxHeartbeats 1500000
variable {A R : Type u} [CommRing A] [CommRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : Ideal R} {a : A}
    {n p q h : ℕ}
def ones (n : ℕ) : Nat.Partition n where
  parts := Multiset.replicate n 1
  parts_pos h := by rw [(Multiset.mem_replicate.mp h).2]; exact zero_lt_one
  parts_sum := by simp

theorem unramified_label {W : Ideal (AmbientRing ι A)}
    (hW : W ∈ (closedType ι a q).minimalPrimes)
    (hm : Pattern W (mat MvPowerSeries.X true) (ones (Fintype.card ι)))
    (hu : unr ι A ⊔ Ideal.span {base ι A a} ∈ (closedType ι a q).minimalPrimes) :
    W = unr ι A ⊔ Ideal.span {base ι A a} := by
  have h : unr ι A ≤ W := by
    rw [unr, Ideal.span_le]
    rintro _ ⟨⟨i,j⟩,rfl⟩
    have hr : jordanRank (ones (Fintype.card ι)) 1 < 1 := by simp [jordanRank,ones]
    have hh := (hm 1 1).mpr hr (fun _ ↦ i) (fun _ ↦ j)
    rw [pow_one,det_fin_one] at hh
    exact hh
  have hl := sup_le h (le_sup_right.trans hW.1.2)
  exact le_antisymm (hW.2 hu.1 hl) hl

end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.EvaluatingTheAnnihilatorOnAnotherPrimaryBlock
section







/-! # Evaluating an annihilating polynomial on a second summand -/
noncomputable section
namespace BUFM.TameGeometry.Cyclic
open Matrix Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 360000
variable {R : Type u} [CommRing R]
    {ι κ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ]
theorem scalar_rect (a : R) (Z : Matrix ι κ R) :
    algebraMap R (Matrix ι ι R) a * Z = Z * algebraMap R (Matrix κ κ R) a := by
  simp only [Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one]

theorem polynomial_rect {A : Matrix ι ι R} {B : Matrix κ κ R} {Z : Matrix ι κ R}
    (h : A * Z = Z * B) (p : R[X]) : aeval A p * Z = Z * aeval B p := by
  have hp (n : ℕ) : A^n * Z = Z * B^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ' B,Matrix.mul_assoc,ih,← Matrix.mul_assoc,h,Matrix.mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q ha hb => rw [map_add,map_add,Matrix.add_mul,Matrix.mul_add,ha,hb]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,
      aeval_X,aeval_X,aeval_C,aeval_C,Matrix.mul_assoc,hp,← Matrix.mul_assoc,scalar_rect,
      Matrix.mul_assoc]

theorem scalar_change {S : Type*} [CommRing S] (f : R →+* S) (a : R) :
    f.mapMatrix (algebraMap R (Matrix ι ι R) a) = algebraMap S (Matrix ι ι S) (f a) := by
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
  ext i j
  by_cases hij : i = j <;> simp [RingHom.mapMatrix_apply, Matrix.one_apply, hij]

theorem reduce_aeval {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix ι ι R) (p : R[X]) :
    f.mapMatrix (aeval A p) = aeval (f.mapMatrix A) (p.map f) := by
  induction p using Polynomial.induction_on' with
  | add p q ha hb => rw [map_add,map_add,Polynomial.map_add,map_add,ha,hb]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C]
    simp only [map_mul,map_pow,aeval_X,aeval_C,scalar_change]

theorem nil_power [IsReduced R] {A : Matrix ι ι R} (h : IsNilpotent A) :
    A ^ Fintype.card ι = 0 := by
  have hp : A.charpoly = X ^ Fintype.card ι := by
    apply sub_eq_zero.mp
    ext i
    rw [coeff_zero]
    exact isNilpotent_iff_eq_zero.mp (Polynomial.isNilpotent_iff.mp
      (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h) i)
  have hc := Matrix.aeval_self_charpoly A
  rw [hp,map_pow,aeval_X] at hc
  exact hc

theorem annihilator_unit [IsLocalRing R] (A : Matrix ι ι R) (B : Matrix κ κ R)
    (ha : IsNilpotent ((residue R).mapMatrix A))
    (hb : IsUnit ((residue R).mapMatrix B)) :
    IsUnit (aeval B A.charpoly).det := by
  have hp : A.charpoly.map (residue R) = X ^ Fintype.card ι := by
    rw [← Matrix.charpoly_map]
    exact sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp
      (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ha))
  rw [← residue_ne_zero_iff_isUnit, RingHom.map_det,reduce_aeval,hp,map_pow,aeval_X]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (hb.pow _)).ne_zero
end BUFM.TameGeometry.Cyclic

end
end
