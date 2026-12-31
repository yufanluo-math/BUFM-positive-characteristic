import DPeriodEisenstein
import CoreBatch10532
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Discriminant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Compare


-- DPeriodChain
section

/-! # Compatible division points and their minimal polynomials -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
open Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000
variable {R : Type u} [CommRing R] {S : Type v} [Field S] {q : ℕ}

structure Chain (a : S) (q : ℕ) where
  index : 2 ≤ q
  x : ℕ → S
  base : x 0 = 0
  first : (x 1)^(q-1) = -a
  recur : ∀ n, step a q (x (n+1)) = x n

theorem Chain.exists [IsAlgClosed S] (a : S) (hq : 2 ≤ q) : Nonempty (Chain a q) := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (-a) (by omega : 0 < q-1)
  have ht (b : S) : ∃ x, step a q x = b := by
    have hd : (step (C a) q X).natDegree = q :=
      (polynomial_order a hq monic_X (by simp)).2.trans (by simp)
    have h : 0 < (step (C a) q X - C b).natDegree := by
      rw [sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt,hd]
      · omega
      · rw [natDegree_neg,natDegree_C,hd]; omega
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ (fun e ↦ h.ne'
      (by rw [natDegree, e]; rfl))
    exact ⟨x,by simpa [IsRoot,step,sub_eq_zero] using hx⟩
  choose k hk using ht
  let x : ℕ → S := fun n ↦ Nat.casesOn n 0 (fun j ↦ k^[j] w)
  have he (n : ℕ) : x (n+1) = k^[n] w := rfl
  refine ⟨⟨hq,x,rfl,hw,?_⟩⟩
  intro n
  cases n with
  | zero =>
    change a*w + w^q = 0
    conv_lhs => rhs; rw [←Nat.sub_add_cancel (by omega : 1 ≤ q),pow_succ,hw]
    ring
  | succ n => rw [he,he,Function.iterate_succ_apply',hk]

namespace Chain
variable {a : S} (C : Chain a q)

theorem lower (m n : ℕ) : (step a q)^[m] (C.x (n+m)) = C.x n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show n+(m+1) = n+m+1 from rfl,Function.iterate_succ_apply,C.recur,ih]

theorem torsion (n : ℕ) : (step a q)^[n] (C.x n) = 0 := by
  simpa only [zero_add,C.base] using C.lower n 0

theorem primitive_at (n : ℕ) : ((step a q)^[n] (C.x (n+1)))^(q-1) = -a := by
  rw [Nat.add_comm n 1,C.lower,C.first]

theorem nonzero_of (ha : a ≠ 0) (n : ℕ) : C.x (n+1) ≠ 0 := by
  intro h
  have he := C.primitive_at n
  have hq := C.index
  rw [h,step.zero _ (by omega : 0 < q),zero_pow (by omega : q-1 ≠ 0)] at he
  exact neg_ne_zero.mpr ha he.symm

variable [Algebra R S] {b : R} (Y : Chain (algebraMap R S b) q)

theorem primitive_vanish (n : ℕ) :
    aeval (Y.x (n+1)) (primitive b q n) = 0 := by
  rw [aeval_def,primitive.eval,Y.primitive_at,neg_add_cancel]

theorem integral [IsDomain R] (n : ℕ) : IsIntegral R (Y.x n) := by
  cases n with
  | zero => rw [Y.base]; exact isIntegral_zero
  | succ n => exact ⟨_,(primitive.order b Y.index n).1,Y.primitive_vanish n⟩

theorem minimal [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra K S] [IsScalarTower R K S] (hb : Irreducible b) (n : ℕ) :
    minpoly K (Y.x (n+1)) = (primitive b q n).map (algebraMap R K) := by
  apply Eq.symm
  exact minpoly.eq_of_irreducible_of_monic (primitive.irred K hb Y.index n)
    (by rw [aeval_map_algebraMap,Y.primitive_vanish]) ((primitive.order b Y.index n).1.map _)

end Chain
end BUFM.Periods.DivisionTower
end

end


-- DPeriodTiltDigit
section


/-! # The tilt digit has exactly the stabilizer of the compatible chain -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 175000
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]
variable {q p f e : ℕ} {a : R}

def Sep (a : R) : Prop := ∀ z : R, (∀ n : ℕ, a^n ∣ z) → z = 0

theorem Sep.of_dvd {a b : R} (h : Sep b) (ha : b ∣ a^e) : Sep a := by
  intro z hz
  exact h z fun n ↦ (pow_dvd_pow_of_dvd ha n).trans (by rw [←pow_mul]; exact hz _)

theorem back {z : ℕ → R} (h : ∀ n, step a q (z (n+1)) = z n) (k n : ℕ) :
    (step a q)^[k] (z (n+k)) = z n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show n+(k+1) = n+k+1 from rfl,Function.iterate_succ_apply,h,ih]

theorem rigid (hs : Sep a) (hq : 0 < q) (hd : a ∣ (q:R)) {x y : ℕ → R}
    (hx : ∀ n, step a q (x (n+1)) = x n) (hy : ∀ n, step a q (y (n+1)) = y n)
    (h : ∀ n, a ∣ x n-y n) : ∀ n, x n = y n := by
  intro n
  apply sub_eq_zero.mp
  apply hs
  intro k
  have hk := step.iterate_gain hq hd k (h (n+k))
  rw [back hx,back hy] at hk
  exact (pow_dvd_pow _ (Nat.le_succ _)).trans hk

theorem q_dvd (hp : a ∣ (p:R)) (hf : 0 < f) : a ∣ ((p^f : ℕ):R) := by
  rw [Nat.cast_pow]
  exact hp.trans (dvd_pow_self _ hf.ne')

theorem tilt_digit (hp : 0 < p) (hf : 0 < f) (h₁ : a ∣ (p:R)) (h₂ : (p:R) ∣ a^e)
    (z : ℕ → R) (h : ∀ n, step a (p^f) (z (n+1)) = z n)
    (r : R →+* S) (hr : r p = 0) :
    ∃ (t : ℕ → S) (w : ℕ → R),
      (∀ n, t (n+1)^p = t n) ∧ (∀ n, t (f*n) = r (w n)) ∧
      (∀ n, a ∣ w n-z n) ∧
      (∀ n, t n = r (z (n+e)) ^ ((p^f)^e * p^(n*(f-1)))) := by
  obtain ⟨w,ha,hb,hc⟩ := approximate (pow_pos hp f) (q_dvd h₁ hf) h₂ z h
  have he (n : ℕ) : r (w (n+1)) ^ (p^f) = r (w n) := by
    obtain ⟨c,hc⟩ := hb n
    apply sub_eq_zero.mp
    rw [←map_pow,←map_sub,hc,map_mul,hr,zero_mul]
  obtain ⟨t,ht,hw,hz⟩ := interpolate hf (fun n ↦ r (w n)) he
  exact ⟨t,w,ht,hw,ha,fun n ↦ by rw [hz,hc,map_pow,pow_mul (r (z (n+e)))]⟩

theorem tilt_nonzero (hs : Sep a) (hp : 0 < p) (hf : 0 < f) (h₁ : a ∣ (p:R))
    {z w : ℕ → R} (h : ∀ n, step a (p^f) (z (n+1)) = z n) (h₂ : z 1 ≠ 0)
    (ha : ∀ n, a ∣ w n-z n) (hw : ∀ n, (p:R) ∣ w n) : False := by
  apply h₂
  apply rigid hs (pow_pos hp f) (q_dvd h₁ hf) h (y:=fun _ ↦ 0) _ _ 1
  · intro n
    simp [step,zero_pow (pow_pos hp f).ne']
  intro n
  rw [sub_zero]
  simpa using dvd_sub (h₁.trans (hw n)) (ha n)

theorem tilt_fix (hs : Sep a) (hp : 0 < p) (hf : 0 < f) (h₁ : a ∣ (p:R))
    {z w : ℕ → R} (h : ∀ n, step a (p^f) (z (n+1)) = z n)
    (ha : ∀ n, a ∣ w n-z n) (g : R →+* R) (hg : g a = a)
    (hw : ∀ n, (p:R) ∣ g (w n)-w n) : ∀ n, g (z n) = z n := by
  apply rigid hs (pow_pos hp f) (q_dvd h₁ hf) (x:=fun n ↦ g (z n)) _ h
  · intro n
    have ht := map_dvd g (ha n)
    rw [hg,map_sub] at ht
    simpa only [sub_add_sub_cancel,sub_sub_sub_cancel_left] using
      dvd_sub (dvd_add (h₁.trans (hw n)) (ha n)) ht
  intro n
  dsimp only
  conv_rhs => rw [← h n,step.map,hg]

end BUFM.Periods.DivisionTower
end

end


-- DPeriodFiniteFree
section





/-! # Adic limits in finite free algebras over possibly non-Noetherian rings -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v w
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 175000
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] {a b : R}

theorem adic_of (hs : Sep a)
    (hl : ∀ f : ℕ → R, (∀ m n, m ≤ n → a^m ∣ f n - f m) → ∃ x, Approx a f x) :
    Adic a := by
  haveI : IsHausdorff (Ideal.span {a}) R := by
    constructor
    intro x h
    apply hs
    intro n
    specialize h n
    rwa [SModEq.sub_mem,sub_zero,Ideal.smul_eq_mul,Ideal.mul_top,
      Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
  haveI : IsPrecomplete (Ideal.span {a}) R := by
    constructor
    intro f h
    obtain ⟨x,hx⟩ := hl f fun m n hmn ↦ by
      have k := (h hmn).symm
      rwa [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,
        Ideal.span_singleton_pow,Ideal.mem_span_singleton] at k
    refine ⟨x,fun n ↦ ?_⟩
    apply SModEq.symm
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,
        Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact hx n
  exact IsAdicComplete.mk

theorem adic_of_tails (hs : Sep a)
    (ht : ∀ z : ℕ → R, ∃ b : ℕ → R, ∀ i, b i = z i + a * b (i+1)) :
    Adic a := by
  apply adic_of hs
  intro f h
  choose z hz using fun n ↦ h n (n+1) (Nat.le_succ _)
  obtain ⟨b,hb⟩ := ht z
  refine ⟨f 0 + b 0,fun n ↦ ⟨b n,?_⟩⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hb n,mul_add,←hz n] at ih
    rw [pow_succ,mul_assoc]
    linear_combination ih

theorem adic_change [Adic b] (h : a ∣ b) {e : ℕ} (he : 0 < e) (ha : b ∣ a^e) :
    Adic a := by
  have hs : Sep b := fun _ h₀ ↦ adic_zero h₀
  apply adic_of (hs.of_dvd ha)
  intro f hf
  obtain ⟨x,hx⟩ := limit b (fun n ↦ f (e*n)) (fun n ↦ by
    have hk := pow_dvd_pow_of_dvd ha n
    rw [←pow_mul] at hk
    exact hk.trans (hf _ _ (Nat.mul_le_mul_left _ (Nat.le_succ _))))
  refine ⟨x,fun n ↦ ?_⟩
  rw [←sub_add_sub_cancel x (f (e*n)) (f n)]
  exact dvd_add ((pow_dvd_pow_of_dvd h n).trans (hx n))
    (hf _ _ (Nat.le_mul_of_pos_left _ he))

variable [Algebra R S]
theorem adic_free [Adic a] {ι : Type w} [Fintype ι] (b : Basis ι R S) :
    Adic (algebraMap R S a) := by
  let E := b.equivFun
  have he (x : S) (n : ℕ) :
      (algebraMap R S a)^n ∣ x ↔ ∀ i, a^n ∣ E x i := by
    rw [←map_pow]
    constructor
    · rintro ⟨z,rfl⟩ i
      rw [←Algebra.smul_def,map_smul,Pi.smul_apply,smul_eq_mul]
      exact dvd_mul_right _ _
    intro h
    choose z hz using h
    refine ⟨E.symm z,E.injective ?_⟩
    rw [←Algebra.smul_def,map_smul,LinearEquiv.apply_symm_apply]
    exact funext hz
  have hs : Sep (algebraMap R S a) := by
    intro z hz
    apply E.injective
    rw [map_zero]
    exact funext fun i ↦ adic_zero (a:=a) fun n ↦ (he _ _).mp (hz n) i
  apply adic_of hs
  intro f hf
  have hout (i : ι) : ∃ x : R, Approx a (fun n ↦ E (f n) i) x := by
    apply limit
    intro n
    have h := (he _ _).mp (hf _ _ (Nat.le_succ n)) i
    rwa [map_sub,Pi.sub_apply] at h
  choose x hx using hout
  refine ⟨E.symm x,fun n ↦ (he _ _).mpr ?_⟩
  rw [map_sub,LinearEquiv.apply_symm_apply]
  exact fun i ↦ hx i n

end BUFM.Periods.DivisionTower
end

end


-- DPeriodNormMap
section




/-! # Norm transport under a compatible pair of bases and reduction of coordinates -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v w z k
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 175000
variable {R : Type u} {S : Type v} {A : Type w} {B : Type z}
  [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra S B] {ι : Type k} [Fintype ι]

section transfer
variable (b : Basis ι R A) (c : Basis ι S B) (φ : R →+* S) (j : A →+* B)
    (hp : ∀ r, j (algebraMap R A r) = algebraMap S B (φ r))
    (hb : ∀ i, j (b i) = c i)

include hp hb in
theorem repr_map (x : A) (i : ι) : c.repr (j x) i = φ (b.repr x i) := by
  let y := fun i ↦ φ (b.repr x i)
  have he : j x = c.equivFun.symm y := by
    rw [c.equivFun_symm_apply]
    conv_lhs => rw [←b.sum_repr x,map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Algebra.smul_def,map_mul,hp,hb,Algebra.smul_def]
  rw [he]
  exact congrFun (c.equivFun.apply_symm_apply y) i

include hp hb in
theorem injective_map (hi : Function.Injective φ) : Function.Injective j := by
  intro x y e
  apply b.ext_elem
  intro i
  apply hi
  rw [←repr_map b c φ j hp hb,←repr_map b c φ j hp hb,e]

include hp hb in
theorem norm_map (x : A) : Algebra.norm S (j x) = φ (Algebra.norm R x) := by
  rw [Algebra.norm_eq_matrix_det c,Algebra.norm_eq_matrix_det b,φ.map_det]
  congr 1
  ext i k
  change Algebra.leftMulMatrix c (j x) i k = φ (Algebra.leftMulMatrix b x i k)
  rw [Algebra.leftMulMatrix_eq_repr_mul,Algebra.leftMulMatrix_eq_repr_mul,←hb,←map_mul,
    repr_map b c φ j hp hb]

end transfer

theorem unit_of_norm (b : Basis ι R A) {x : A} (h : IsUnit (Algebra.norm R x)) :
    IsUnit x := by
  rw [Algebra.norm_eq_matrix_det b,Algebra.leftMulMatrix_apply] at h
  obtain ⟨y,hy⟩ := (LinearEquiv.ofIsUnitDet h).surjective 1
  exact isUnit_of_mul_eq_one x y hy

theorem norm_congruent {a : R} (b : Basis ι R A) (φ : R →+* S) (ha : φ a = 0)
    {x y : A} (h : algebraMap R A a ∣ x-y) :
    φ (Algebra.norm R x) = φ (Algebra.norm R y) := by
  rw [Algebra.norm_eq_matrix_det b,Algebra.norm_eq_matrix_det b,φ.map_det,φ.map_det]
  congr 1
  ext i k
  change φ (Algebra.leftMulMatrix b x i k) = φ (Algebra.leftMulMatrix b y i k)
  rw [Algebra.leftMulMatrix_eq_repr_mul,Algebra.leftMulMatrix_eq_repr_mul]
  obtain ⟨z,hz⟩ := h
  apply sub_eq_zero.mp
  rw [←map_sub,←Finsupp.sub_apply,←map_sub,←sub_mul,hz,mul_assoc,←Algebra.smul_def,
    map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,ha,zero_mul]

theorem norm_not_zero {a : A} {p e : ℕ} [Fact p.Prime] [CharP S p]
    (b : Basis ι R A) (φ : R →+* S) (hπ : (p:A) ∣ a^e)
    {x : A} {w : R} (h : a ∣ x - algebraMap R A w)
    (hw : ∀ n : ℕ, φ w ^ n ≠ 0) :
    Algebra.norm R x ≠ 0 := by
  let r := Ideal.Quotient.mk (Ideal.span {(p:A)})
  have hp : r p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hd : (p:A) ∣ x^(p^e) - algebraMap R A (w^(p^e)) := by
    have he : e ≤ p^e := (Nat.lt_two_pow_self (n:=e)).le.trans
      (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le e)
    have hh := hπ.trans ((pow_dvd_pow _ he).trans (pow_dvd_pow_of_dvd h (p^e)))
    rw [←Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem] at hh ⊢
    rcases subsingleton_or_nontrivial (A ⧸ Ideal.span {(p:A)}) with hs | hs
    · exact Subsingleton.elim _ _
    haveI : CharP (A ⧸ Ideal.span {(p:A)}) p :=
      (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by rw [←map_natCast r]; exact hp)
    rw [map_pow,map_sub,sub_pow_expChar_pow] at hh
    rwa [map_pow (algebraMap R A),map_sub,map_pow,map_pow]
  have he := norm_congruent (a:=(p:R)) b φ
    (by rw [map_natCast,CharP.cast_eq_zero]) (by rw [map_natCast]; exact hd :
      algebraMap R A (p:R) ∣ x^(p^e) - algebraMap R A (w^(p^e)))
  intro hz
  rw [map_pow,Algebra.norm_algebraMap_of_basis b,hz,zero_pow (NeZero.ne _),
    map_zero,map_pow,map_pow,←pow_mul] at he
  exact hw _ he.symm

end BUFM.Periods.DivisionTower
end

end


-- DPeriodTensor
section

/-! # Endomorphisms of the coefficient tensor, regularity and adic completeness -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower.Ext
open scoped Classical TensorProduct
universe u v w z k
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 175000
variable {O : Type u} {R : Type v} {S : Type w} {V : Type z}
    [CommRing O] [CommRing R] [CommRing S] [CommRing V]
    [Algebra O R] [Algebra O S] [Algebra O V] {ι : Type k} [Fintype ι]

abbrev left (O R V : Type*) [CommRing O] [CommRing R] [CommRing V]
    [Algebra O R] [Algebra O V] : R →+* R ⊗[O] V := algebraMap _ _
abbrev right (O R V : Type*) [CommRing O] [CommRing R] [CommRing V]
    [Algebra O R] [Algebra O V] : V →+* R ⊗[O] V :=
  Algebra.TensorProduct.includeRight.toRingHom

def op (V : Type z) [CommRing V] [Algebra O V] (φ : R →ₐ[O] S) :
    (R ⊗[O] V) →+* (S ⊗[O] V) :=
  (Algebra.TensorProduct.map φ (AlgHom.id O V)).toRingHom

def equiv (V : Type z) [CommRing V] [Algebra O V] (φ : R ≃ₐ[O] R) :
    R ⊗[O] V ≃+* R ⊗[O] V :=
  (Algebra.TensorProduct.congr φ (AlgEquiv.refl (R:=O) (A₁:=V))).toRingEquiv

theorem op_tmul (φ : R →ₐ[O] S) (x : R) (v : V) :
    op V φ (x ⊗ₜ[O] v) = (φ x) ⊗ₜ[O] v := rfl

theorem op_left (V : Type z) [CommRing V] [Algebra O V] (φ : R →ₐ[O] S) (x : R) :
    op V φ (left O R V x) = left O S V (φ x) := by
  change op V φ (x ⊗ₜ[O] (1:V)) = φ x ⊗ₜ[O] (1:V)
  exact op_tmul _ _ _

theorem op_right (φ : R →ₐ[O] S) (v : V) :
    op V φ (right O R V v) = right O S V v := by
  change op V φ ((1:R) ⊗ₜ[O] v) = (1:S) ⊗ₜ[O] v
  rw [op_tmul,map_one]

theorem op_commute (i : R →ₐ[O] S) (φ : R →ₐ[O] R) (ψ : S →ₐ[O] S)
    (h : ∀ x, ψ (i x) = i (φ x)) (x : R ⊗[O] V) :
    op V ψ (op V i x) = op V i (op V φ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp only [op_tmul,h]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem of_basis (b : Basis ι O V) (φ : R →ₐ[O] S) (i : ι) :
    op V φ ((b.baseChange R) i) = (b.baseChange S) i := by
  rw [Basis.baseChange_apply,Basis.baseChange_apply,op_tmul,map_one]

theorem op_injective (b : Basis ι O V) (φ : R →ₐ[O] S) (h : Function.Injective φ) :
    Function.Injective (op V φ) :=
  injective_map (b.baseChange R) (b.baseChange S) φ.toRingHom (op V φ)
    (op_left _ _) (of_basis _ _) h

theorem op_norm (b : Basis ι O V) (φ : R →ₐ[O] S) (x : R ⊗[O] V) :
    Algebra.norm S (op V φ x) = φ (Algebra.norm R x) :=
  norm_map (b.baseChange R) (b.baseChange S) φ.toRingHom (op V φ)
    (op_left _ _) (of_basis _ _) x

theorem change (R : Type v) [CommRing R] [Algebra O R] (b : Basis ι O V) (x : V) :
    Algebra.norm R (right O R V x) = algebraMap O R (Algebra.norm O x) :=
  norm_map b (b.baseChange R) (algebraMap O R) (right O R V)
    (fun y ↦ by
      change (1:R) ⊗ₜ[O] (algebraMap O V y) = algebraMap O R y ⊗ₜ[O] (1:V)
      rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
      exact (TensorProduct.smul_tmul y (1:R) (1:V)).symm)
    (fun i ↦ (b.baseChange_apply R i).symm) x

variable {p e : ℕ} {a : V}

theorem regular (b : Basis ι O V) (hp : IsLeftRegular (p:R)) (ha : a ∣ (p:V)) :
    IsLeftRegular (right O R V a) := by
  have hr : IsLeftRegular (p:R ⊗[O] V) := by
    intro x y h
    change (p:R ⊗[O] V)*x = p*y at h
    rw [←map_natCast (algebraMap R (R ⊗[O] V)),←Algebra.smul_def,←Algebra.smul_def] at h
    have ht := congrArg (b.baseChange R).repr h
    rw [map_smul,map_smul] at ht
    apply (b.baseChange R).ext_elem
    intro i
    apply hp
    exact DFunLike.congr_fun ht i
  obtain ⟨v,hv⟩ := map_dvd (right O R V) ha
  rw [map_natCast,mul_comm] at hv
  rw [hv] at hr
  exact hr.of_mul

theorem adic (R : Type v) [CommRing R] [Algebra O R] (b : Basis ι O V)
    [Adic (p:R)] (he : 0 < e) (ha : a ∣ (p:V)) (h : (p:V) ∣ a^e) :
    Adic (right O R V a) := by
  haveI : Adic (p:R ⊗[O] V) := by
    rw [← map_natCast (algebraMap R (R ⊗[O] V))]
    exact adic_free (b.baseChange R)
  apply adic_change (b:=(p:R ⊗[O] V)) _ he
  · simpa only [map_natCast,map_pow] using map_dvd (right O R V) h
  · simpa only [map_natCast] using map_dvd (right O R V) ha

end BUFM.Periods.DivisionTower.Ext
end

end


-- DPeriodPair
section


/-! # Pairings over the ground ring -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower.Ext
open scoped Classical TensorProduct
universe u v w z k
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 175000
variable {O : Type u} {R : Type v} {S : Type w} {V : Type z}
    [CommRing O] [CommRing R] [CommRing S] [CommRing V]
    [Algebra O R] [Algebra O V]
    {T : Type k} [CommRing T]

def pair (O : Type u) [CommRing O] [Algebra O R] [Algebra O V] (j : R →+* S) (k : V →+* S)
    (h : ∀ x : O, j (algebraMap O R x) = k (algebraMap O V x)) : R ⊗[O] V →+* S :=
  letI := (j.comp (algebraMap O R)).toAlgebra
  (Algebra.TensorProduct.productMap (R:=O) ({j with commutes' := fun _ ↦ rfl} : R →ₐ[O] S)
    ({k with commutes' := fun x ↦ (h x).symm} : V →ₐ[O] S)).toRingHom

variable {j : R →+* S} {k : V →+* S} {h : ∀ x : O, j (algebraMap O R x) = k (algebraMap O V x)}

theorem pair_mul (x : R) (v : V) : pair O j k h (x ⊗ₜ[O] v) = j x * k v := rfl

theorem pair_left (x : R) : pair O j k h (left O R V x)=j x := by
  change pair O j k h (x ⊗ₜ[O] (1:V))=_
  rw [pair_mul,map_one,mul_one]

theorem pair_right (v : V) : pair O j k h (right O R V v)=k v := by
  change pair O j k h ((1:R) ⊗ₜ[O] v)=_
  rw [pair_mul,map_one,one_mul]

theorem pure (x : R) (y : V) : left O R V x * right O R V y = x ⊗ₜ[O] y := by
  change (x ⊗ₜ[O] (1:V))*((1:R) ⊗ₜ[O] y)=_
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem compare (j j' : R ⊗[O] V →+* S)
    (h : ∀ x, j (left O R V x) = j' (left O R V x))
    (h' : ∀ x, j (right O R V x) = j' (right O R V x))
    (x : R ⊗[O] V) : j x = j' x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul x y => rw [←pure,map_mul,map_mul,h,h']

theorem op_add (φ : R →ₐ[O] R) (n m : ℕ) (x : R ⊗[O] V) :
    op V (φ ^ (n+m)) x = op V (φ^n) (op V (φ^m) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul x y => simp only [op_tmul,pow_add]; rfl

theorem op_zero (φ : R →ₐ[O] R) (x : R ⊗[O] V) : op V (φ ^ 0) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy]
  | tmul x y => simp only [op_tmul,pow_zero]; rfl

theorem prime_scalar {p : ℕ} [Fact p.Prime] [CharP S p] (j k : ℤ_[p] →+* S) (x : ℤ_[p]) :
    j x = k x := by
  have ht (v : ℤ_[p] →+* S) : v x = (x.appr 1 : S) := by
    have h := PadicInt.appr_spec 1 x
    rw [pow_one,Ideal.mem_span_singleton] at h
    obtain ⟨y,hy⟩ := h
    have e := congrArg v hy
    rw [map_sub,map_natCast,map_mul,map_natCast,CharP.cast_eq_zero _ p,zero_mul] at e
    exact sub_eq_zero.mp e
  exact (ht j).trans (ht k).symm

end BUFM.Periods.DivisionTower.Ext
end

end


-- DPeriodProduct
section


/-! # Norm and stabilizer of the cyclic product -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower.Ext
open scoped Classical TensorProduct
open Module
universe u v w z k
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 175000
variable {O : Type u} {R : Type v} {S : Type w} {V : Type z}
    [CommRing O] [CommRing R] [CommRing S] [CommRing V]
    [Algebra O R] [Algebra O V] {ι : Type k} [Fintype ι]
    {f : ℕ} {d y : R ⊗[O] V} {π : V}

def orbit (φ : R →ₐ[O] R) (x : R ⊗[O] V) (n : ℕ) := op V (φ^n) x

variable {φ : R →ₐ[O] R}

theorem orbit_add (φ : R →ₐ[O] R) (x : R ⊗[O] V) (i j : ℕ) :
    orbit φ x (i+j) = orbit φ (orbit φ x j) i := op_add _ _ _ _

theorem orbit_zero (φ : R →ₐ[O] R) (x : R ⊗[O] V) : orbit φ x 0 = x := op_zero φ x

theorem orbit_step (φ : R →ₐ[O] R) (x : R ⊗[O] V) (i : ℕ) :
    op V φ (orbit φ x i) = orbit φ x (i+1) := by
  rw [add_comm,orbit_add,orbit,orbit,pow_one]

def product (φ : R →ₐ[O] R) (d y : R ⊗[O] V) (f : ℕ) :=
  assemble (orbit φ d) (orbit φ y) f

theorem product_step (hd : Partition (orbit φ d) f) (hf : 0 < f)
    (hc : orbit φ d f = d) (hy : orbit φ y f = right O R V π*y) :
    op V φ (product φ d y f) = patch d (right O R V π)*product φ d y f := by
  have h := advance hd hf (op V φ) (orbit_step φ d) (orbit_step φ y)
    (hc.trans (orbit_zero φ d).symm)
    (hy.trans (congrArg (right O R V π * ·) (orbit_zero φ y).symm))
  rw [orbit_zero] at h
  exact h

theorem product_shift (hd : Partition (orbit φ d) f)
    (hc : orbit φ d f = d) (hy : orbit φ y f = right O R V π*y) :
    orbit φ (product φ d y f) f = right O R V π*product φ d y f := by
  apply assemble_eigen hd
  · intro i
    change orbit φ (orbit φ d i) f=_
    rw [←orbit_add,add_comm,orbit_add,hc]
  intro i _
  change _ * orbit φ (orbit φ y i) f = _
  rw [←orbit_add,add_comm,orbit_add,hy,orbit,orbit,orbit,map_mul,op_right]

theorem product_corner (hd : Partition (orbit φ d) f) (hf : 0 < f) :
    d*product φ d y f = d*y := by
  have h := hd.atIndex (orbit φ y) 0 hf
  rw [orbit_zero,orbit_zero] at h
  exact h

theorem product_unit (hd : Partition (orbit φ d) f) (hf : 0 < f)
    (g : R →ₐ[O] R) (hg : ∀ x, g (φ x) = φ (g x)) (hg' : op V g d=d) :
    op V g (product φ d y f)=product φ d y f ↔ d*op V g y=d*y := by
  have h (x : R ⊗[O] V) (i : ℕ) : op V g (orbit φ x i)=orbit φ (op V g x) i := by
    induction i with
    | zero => rw [orbit_zero,orbit_zero]
    | succ i ih =>
      rw [←orbit_step,←orbit_step,op_commute φ g g hg,ih]
  constructor
  · intro he
    have hv := congrArg (op V g) (product_corner (y:=y) hd hf)
    rw [map_mul,map_mul,hg',he,product_corner hd hf] at hv
    exact hv.symm
  intro he
  rw [product,assemble_map]
  simp only [h,hg']
  apply assemble_eq hd
  intro i _
  unfold orbit
  rw [←map_mul,he,map_mul]

theorem product_norm [IsDomain R] (b : Basis ι O V) (hd : Partition (orbit φ d) f)
    (hy : orbit φ y f = right O R V π*y)
    (hπ : algebraMap O R (Algebra.norm O π) ≠ 0) (hn : Algebra.norm R y ≠ 0) :
    Algebra.norm R (product φ d y f) ≠ 0 := by
  unfold product assemble
  rw [map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have hk : Algebra.norm R (orbit φ y i) ≠ 0 := by
    intro h
    have he : Algebra.norm R (orbit φ y f) ≠ 0 := by
      rw [hy,map_mul,change R b]
      exact mul_ne_zero hπ hn
    apply he
    have hh : orbit φ y f = orbit φ (orbit φ y i) (f-i) := by
      rw [←orbit_add,Nat.sub_add_cancel (Finset.mem_range.mp hi).le]
    rw [hh,orbit,op_norm b,h,map_zero]
  intro he
  apply hk
  rw [←patch_complement (hd.idem i) (orbit φ y i),map_mul,he,zero_mul]

end BUFM.Periods.DivisionTower.Ext
end

end


-- DPeriodMatrix
section



/-! # Splitting the rational tensor and reading back its coordinates -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical TensorProduct Matrix
open Module
universe u v w z k h
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 180000
variable {K : Type u} {M : Type v} {A : Type w} {D : Type z} {S : Type h}
    [Field K] [Field M] [Field A] [Field D] [CommRing S]
    [Algebra K M] [Algebra K A] [Algebra K S] [Module.Finite K M]
    [Algebra.IsSeparable K M] [IsAlgClosed A] {ι : Type k} [Fintype ι] [DecidableEq ι]

def reading (b : Basis ι K M) (e : ι ≃ (M →ₐ[K] A)) : Matrix ι ι A :=
  (Algebra.embeddingsMatrixReindex K A b e)ᵀ

theorem reading_at (b : Basis ι K M) (e : ι ≃ (M →ₐ[K] A)) (i j : ι) :
    reading b e i j = e i (b j) := rfl

theorem reading_det (b : Basis ι K M) (e : ι ≃ (M →ₐ[K] A)) :
    IsUnit (reading b e).det := by
  rw [reading,Matrix.det_transpose]
  apply isUnit_iff_ne_zero.mpr
  intro h
  have he := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K A b e
  rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at he
  exact (Algebra.discr_not_zero_of_basis K b) ((algebraMap K A).injective (he.trans (map_zero _).symm))

variable (b : Basis ι K M) (e : ι ≃ (M →ₐ[K] A)) (r : S →+* D) (s : A →+* D)
    (J : (M →ₐ[K] A) → S ⊗[K] M →+* D)
    (hL : ∀ i x, J i (Ext.left K S M x)=r x)
    (hR : ∀ i x, J i (Ext.right K S M x)=s (i x))
include b e hL hR

theorem read_vector (x : S ⊗[K] M) :
    (fun i ↦ J (e i) x) =
      s.mapMatrix (reading b e) *ᵥ (fun j ↦ r ((b.baseChange S).repr x j)) := by
  funext i
  conv_lhs => rw [←(b.baseChange S).sum_repr x]
  rw [map_sum,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def,map_mul,hL,Basis.baseChange_apply]
  change r _ * J _ (Ext.right K S M _) = s (reading b e i j) * _
  rw [hR,reading_at,mul_comm]

theorem recover (x : S ⊗[K] M) :
    (fun j ↦ r ((b.baseChange S).repr x j)) =
    s.mapMatrix (reading b e)⁻¹ *ᵥ (fun i ↦ J (e i) x) := by
  rw [read_vector b e r s J hL hR,Matrix.mulVec_mulVec,←map_mul,
    Matrix.nonsing_inv_mul _ (reading_det b e),map_one,Matrix.one_mulVec]

theorem integral_coeff (U : Subring D) (hs : ∀ x, s x ∈ U)
    (x : S ⊗[K] M) (hx : ∀ i, J i x ∈ U) (j : ι) :
    r ((b.baseChange S).repr x j) ∈ U := by
  have hh := congrFun (recover b e r s J hL hR x) j
  rw [hh,Matrix.mulVec,dotProduct]
  exact U.sum_mem fun i _ ↦ U.mul_mem (hs _) (hx _)

theorem read_norm (x : S ⊗[K] M) :
    r (Algebra.norm S x) = ∏ i, J (e i) x := by
  let L := Algebra.leftMulMatrix (b.baseChange S) x
  let B := reading b e
  have he : s.mapMatrix B * r.mapMatrix L = Matrix.diagonal (fun i ↦ J (e i) x) * s.mapMatrix B := by
    ext i j
    rw [Matrix.diagonal_mul]
    have hv := congrFun (read_vector b e r s J hL hR (x * (b.baseChange S j))) i
    rw [map_mul,Basis.baseChange_apply] at hv
    change J (e i) x * J (e i) (Ext.right K S M (b j)) = _ at hv
    rw [hR] at hv
    rw [Matrix.mul_apply]
    rw [Matrix.mulVec,dotProduct] at hv
    change _ = J (e i) x * s (e i (b j))
    rw [hv]
    apply Finset.sum_congr rfl
    intro k _
    change _ * r (Algebra.leftMulMatrix (b.baseChange S) x k j) = _
    rw [Algebra.leftMulMatrix_eq_repr_mul,Basis.baseChange_apply]
  have hn := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,←s.map_det,mul_comm _ (s B.det)] at hn
  rw [Algebra.norm_eq_matrix_det (b.baseChange S),r.map_det]
  exact ((reading_det b e).map s).mul_left_cancel hn

end BUFM.Periods.DivisionTower
end

end


-- DPeriodCorner
section

/-! # Restricting an endomorphism to one idempotent summand -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {A : Type u} [CommRing A] {S : Type v} [CommRing S]
variable {e : A} {d : S}

def corner (h : IsIdempotentElem e) (g : A →+* A) : A →+* A where
  toFun x := e * g x + (1-e)*x
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intros; rw [map_add]; ring
  map_mul' := by
    intro x y
    have he : e^2 = e := (pow_two _).trans h
    rw [map_mul]
    ring_nf
    simp only [he]
    ring

theorem corner_apply (h : IsIdempotentElem e) (g : A →+* A) (x : A) :
    corner h g x = e * g x + (1-e)*x := rfl

theorem corner_sub (h : IsIdempotentElem e) (g : A →+* A) (x : A) :
    corner h g x - x = e * (g x - x) := by
  rw [corner_apply]
  ring

theorem corner_fix (h : IsIdempotentElem e) (g : A →+* A) (x : A) :
    corner h g x = x ↔ e * g x = e * x := by
  rw [←sub_eq_zero,corner_sub,mul_sub,sub_eq_zero]

theorem corner_map (h : IsIdempotentElem e) (k : IsIdempotentElem d)
    (j : A →+* S) (g : A →+* A) (r : S →+* S)
    (he : j e = d) (hg : ∀ x, r (j x) = j (g x)) (x : A) :
    corner k r (j x) = j (corner h g x) := by
  rw [corner_apply,corner_apply,map_add,map_mul,map_mul,map_sub,map_one,he,hg]

theorem corner_commutes (h : IsIdempotentElem e)
    (j : A →+* A) (g : A →+* A) (he : j e = e)
    (hg : ∀ x, g (j x) = j (g x)) (x : A) :
    corner h g (j x) = j (corner h g x) :=
  corner_map h h j g g he hg x

theorem corner_mod (h : IsIdempotentElem e) (g : A →+* A)
    (j : A →+* S) {a x : A} (he : j e = 1) (ha : j a = 0)
    (hc : j (g x) = j x → a ∣ g x - x) :
    a ∣ corner h g x - x ↔ j (g x) = j x := by
  rw [corner_sub]
  constructor
  · intro hx
    have ht := map_dvd j hx
    rwa [ha,map_mul,map_sub,he,one_mul,zero_dvd_iff,sub_eq_zero] at ht
  exact fun hv ↦ dvd_mul_of_dvd_right (hc hv) _

end BUFM.Periods.DivisionTower
end

end


-- DPeriodTensorEigen
section

/-! # A division eigenvector with nonzero determinant in the coefficient tensor -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower.Ext
open scoped Classical TensorProduct
universe u v w z k h
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
variable {O : Type u} {R : Type v} {S : Type w} {V : Type z}
    [CommRing O] [CommRing R] [CommRing S] [CommRing V]
    [Algebra O R] [Algebra O S] [Algebra O V] {ι : Type k} [Fintype ι]
variable {C : Type h} [CommRing C] {p e q : ℕ} {a : V}

theorem equiv_op (V : Type z) [CommRing V] [Algebra O V] (φ : R ≃ₐ[O] R) :
    (equiv V φ).toRingHom = op V φ.toAlgHom := rfl

theorem norm_iterate (b : Basis ι O V) (φ : R ≃ₐ[O] R)
    (x : R ⊗[O] V) (hx : Algebra.norm R x ≠ 0) (n : ℕ) :
    Algebra.norm R ((equiv V φ)^[n] x) ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change Algebra.norm R (op V φ.toAlgHom _) ≠ _
    rw [op_norm b]
    exact (map_ne_zero_iff _ φ.injective).mpr ih

theorem associated_nonzero (r : S ⊗[O] V) {s t : S ⊗[O] V} (h : Associated s (r*t))
    (hs : Algebra.norm S s ≠ 0) : Algebra.norm S t ≠ 0 := by
  obtain ⟨u,hu⟩ := h
  have he : Algebra.norm S s * Algebra.norm S u.val =
      Algebra.norm S r * Algebra.norm S t := by rw [←map_mul,hu,map_mul]
  intro ht
  rw [ht,mul_zero] at he
  exact hs ((u.isUnit.map (Algebra.norm S)).mul_left_eq_zero.mp he)

variable [Fact p.Prime] [CharP C p]
theorem tensor_eigen (b : Basis ι O V) (hp : 0 < e) (hq' : p ∣ q) (hq₂ : 2 ≤ q)
    (ha : a ∣ (p:V)) (ha' : (p:V) ∣ a^e)
    [Adic (p:R)] [Adic (p:S)] (hr : IsLeftRegular (p:S))
    (σ : R ≃ₐ[O] R) (φ : S →ₐ[O] S) (i : R →ₐ[O] S)
    (hi : Function.Injective i) (hc : ∀ x, φ (i x) = i (σ x))
    (r : R →+* C) (x : R) (hx : σ x = x^q)
    (hn : ∀ n : ℕ, r x ^ n ≠ 0) (hz : ∃ m : ℕ, (p:S) ∣ (i x)^m) :
    ∃ (v : R ⊗[O] V) (n : ℕ) (y : S ⊗[O] V),
      right O R V a ∣ v - left O R V x ∧
      equiv V σ v = step (right O R V a) q v ∧
      op V φ y = right O S V a * y ∧ Algebra.norm S y ≠ 0 ∧
      Associated (op V i ((equiv V σ)^[n] v)) ((right O S V a)^2*y) ∧
      ∀ (g : S ⊗[O] V →+* S ⊗[O] V) (k : R ⊗[O] V →+* R ⊗[O] V),
        g (right O S V a) = right O S V a → k (right O R V a) = right O R V a →
        (∀ u, g (op V i u) = op V i (k u)) → (∀ u, k (equiv V σ u) = equiv V σ (k u)) →
          (g y = y ↔ right O R V a ∣ k (left O R V x) - left O R V x) := by
  haveI := adic R b hp ha ha'
  haveI := adic S b hp ha ha'
  have hq₁ : right O R V a ∣ (q:R ⊗[O] V) := by
    have hd := map_dvd (right O R V) ha
    rw [map_natCast] at hd
    exact hd.trans (Nat.cast_dvd_cast hq')
  have he : right O R V a ∣ (left O R V x)^q - equiv V σ (left O R V x) := by
    change right O R V a ∣ (left O R V x)^q - op V σ.toAlgHom (left O R V x)
    rw [op_left,show σ.toAlgHom x = x^q from hx,map_pow,sub_self]
    exact dvd_zero _
  obtain ⟨m,hm⟩ := hz
  have hy : right O S V a ∣ (op V i (left O R V x))^m := by
    rw [op_left,←map_pow]
    have h₁ := map_dvd (right O S V) ha
    have h₂ := map_dvd (left O S V) hm
    rw [map_natCast] at h₁ h₂
    exact h₁.trans h₂
  obtain ⟨v,n,y,hv,hψ,hφ,hz,hg⟩ := lifted_eigen hq₂ (op_right φ a) (regular b hr ha)
    (equiv V σ) (op_right σ.toAlgHom a) hq₁ (op V i) (op_injective b i hi)
    (op_right i a) (op_commute i σ.toAlgHom φ hc) _ he ⟨m,hy⟩
  refine ⟨v,n,y,hv,hψ,hφ,associated_nonzero _ hz ?_,hz,hg⟩
  rw [op_norm b]
  apply (map_ne_zero_iff _ hi).mpr
  apply norm_iterate b
  have hm := map_dvd (right O R V) ha'
  rw [map_natCast,map_pow] at hm
  exact norm_not_zero (b.baseChange R) r hm hv hn

#print axioms tensor_eigen
end BUFM.Periods.DivisionTower.Ext
end

end


-- DPeriodConstWitt
section








/-! # Unramified constants and their Frobenius -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower.Unram
open scoped Classical TensorProduct
open Polynomial
universe u v w
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 190000
variable {p f : ℕ} [Fact p.Prime] {k : Type v} [Field k] [CharP k p] [PerfectRing k p]

theorem diff_root {q : ℕ} (hq : 1 < q) {E : Type w} [Field E] [IsAlgClosed E] (x : E) :
    ∃ y : E, y^q-y-x=0 := by
  have hd : (X^q-X-C x).natDegree = q := by
    rw [natDegree_sub_C,natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
    rwa [natDegree_X,natDegree_X_pow]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (X^q-X-C x) (by
    intro he
    have he' := natDegree_eq_of_degree_eq_some (n:=0) he
    omega)
  exact ⟨z,by simpa only [IsRoot.def,eval_sub,eval_pow,eval_X,eval_C] using hz⟩

def base (p : ℕ) [Fact p.Prime] (k : Type v) [Field k] [CharP k p] :
    ℤ_[p] →+* WittVector p k :=
  (WittVector.map (ZMod.castHom (dvd_refl p) k)).comp (WittVector.fromPadicInt p)

def alg (p : ℕ) [Fact p.Prime] (k : Type v) [Field k] [CharP k p] :
    Algebra ℤ_[p] (WittVector p k) := (base p k).toAlgebra

attribute [local instance] alg

def frob (p : ℕ) [Fact p.Prime] (k : Type v) [Field k] [CharP k p] :
    WittVector p k →ₐ[ℤ_[p]] WittVector p k where
  toRingHom := WittVector.frobenius
  commutes' x := by
    change WittVector.frobenius (base p k x) = base p k x
    apply WittVector.ext
    intro i
    rw [WittVector.coeff_frobenius_charP,base,RingHom.comp_apply,WittVector.map_coeff,
      ←map_pow,ZMod.pow_card]

theorem atCoeff (x : WittVector p k) (f i : ℕ) :
    ((frob p k ^ f) x).coeff i = (x.coeff i)^(p^f) := by
  induction f with
  | zero => rw [pow_zero,pow_zero,pow_one]; rfl
  | succ n ih =>
    rw [pow_succ']
    change (WittVector.frobenius ((frob p k ^ n) x)).coeff i = _
    rw [WittVector.coeff_frobenius_charP,ih,pow_succ p,pow_mul]

theorem atTeich (x : k) (f : ℕ) :
    (frob p k ^ f) (WittVector.teichmuller p x) = WittVector.teichmuller p (x^(p^f)) := by
  induction f with
  | zero => rw [pow_zero,pow_zero,pow_one]; rfl
  | succ n ih =>
    rw [pow_succ']
    change WittVector.frobenius ((frob p k ^ n) _) = _
    rw [ih,WittVector.frobenius_eq_map_frobenius,WittVector.map_teichmuller,frobenius_def,
      pow_succ p,pow_mul]

theorem surj [IsAlgClosed k] (hf : 0 < f) : AdditiveSurj (frob p k ^ f).toRingHom (p:WittVector p k) := by
  intro x
  obtain ⟨y,hy⟩ := diff_root (Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt) (x.coeff 0)
  refine ⟨WittVector.teichmuller p y,?_⟩
  rw [←Ideal.mem_span_singleton,WittVector.mem_span_p_iff_coeff_zero_eq_zero,
    ←WittVector.constantCoeff_apply,map_sub,map_sub]
  change ((frob p k ^ f) (WittVector.teichmuller p y)).coeff 0 -
    (WittVector.teichmuller p y).coeff 0 - x.coeff 0=0
  rw [atCoeff,WittVector.teichmuller_coeff_zero,hy]

theorem residue_factor {S : Type w} [CommRing S] (j : WittVector p k →+* S)
    (hj : j p = 0) : ∃ s : k →+* S, ∀ x, s x = j (WittVector.teichmuller p x) := by
  let c : WittVector p k →+* k := WittVector.constantCoeff
  let t := WittVector.teichmuller (R:=k) p
  have ht : Function.RightInverse t c := WittVector.teichmuller_coeff_zero p
  have h : RingHom.ker c ≤ RingHom.ker j := by
    intro x hx
    have hd : (p:WittVector p k) ∣ x := by
      rw [←Ideal.mem_span_singleton,WittVector.mem_span_p_iff_coeff_zero_eq_zero]
      exact hx
    obtain ⟨y,rfl⟩ := hd
    rw [RingHom.mem_ker,map_mul,hj,zero_mul]
  exact ⟨c.liftOfRightInverse t ht ⟨j,h⟩,fun _ ↦ rfl⟩

end BUFM.Periods.DivisionTower.Unram
end

end


-- DPeriodConstTensor
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower.Unram
open scoped Classical TensorProduct
open Module
universe u v w z
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] alg
set_option linter.unusedSectionVars false
variable {p f e : ℕ} [Fact p.Prime] {k : Type v} [Field k] [CharP k p] [PerfectRing k p]
    {V : Type u} [CommRing V] [Algebra ℤ_[p] V] {π : V}
    {F : Type w} [Field F] [CharP F p] [Finite F] {ι : Type z} [Fintype ι]
local notation "Wi" => WittVector p k
local notation "T₀" => Wi ⊗[ℤ_[p]] V
local notation "L" => Ext.left ℤ_[p] Wi V
local notation "R" => Ext.right ℤ_[p] Wi V
local notation "φ" => fun n : ℕ ↦ Ext.op V (frob p k ^ n)
local notation "τ" => WittVector.teichmuller p

theorem tensor_surj [IsAlgClosed k] (hf : 0 < f) (hp : π ∣ (p:V)) :
    AdditiveSurj (φ f) (R π) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add x y hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    refine ⟨u+v,?_⟩
    rw [map_add,add_sub_add_comm,add_sub_add_comm]
    exact dvd_add hu hv
  | tmul x y =>
    obtain ⟨u,hu⟩ := surj hf x
    refine ⟨u ⊗ₜ[ℤ_[p]] y,?_⟩
    have hd := map_dvd R hp
    have ht := map_dvd L hu
    rw [map_natCast] at hd
    rw [map_sub,map_sub,map_natCast] at ht
    apply hd.trans
    have hh := dvd_mul_of_dvd_left ht (R y)
    rw [sub_mul,sub_mul] at hh
    have hL (w : Wi) : L w * R y = w ⊗ₜ[ℤ_[p]] y := by
      change (w ⊗ₜ[ℤ_[p]] (1:V)) * ((1:Wi) ⊗ₜ[ℤ_[p]] y)=_
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    simp only [hL] at hh
    exact hh

theorem op_add (i j : ℕ) (x : T₀) : φ (i+j) x = φ i (φ j x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul x y => simp only [Ext.op_tmul,pow_add]; rfl

theorem op_zero (x : T₀) : φ 0 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy]
  | tmul x y => simp only [Ext.op_tmul,pow_zero]; rfl

theorem op_teich (i : ℕ) (x : k) : φ i (L (τ x)) = L (τ (x^(p^i))) := by
  rw [Ext.op_left,atTeich]

def ratio (p : ℕ) [Fact p.Prime] {k : Type v} [Field k] [CharP k p]
    {V : Type u} [CommRing V] [Algebra ℤ_[p] V] (x : k) (z : Vˣ) : WittVector p k ⊗[ℤ_[p]] V :=
  Ext.left ℤ_[p] (WittVector p k) V (WittVector.teichmuller p x) *
    Ext.right ℤ_[p] (WittVector p k) V (z⁻¹).val

theorem ratio_eq (x : k) (z : Vˣ) : ratio p x z * R z.val = L (τ x) := by
  rw [ratio,mul_assoc,←map_mul,Units.inv_mul,map_one,mul_one]

theorem ratio_power {x : k} {z : Vˣ} {m : ℕ} (hx : x^m=1) (hz : z.val^m=1) :
    ratio p x z ^ m=1 := by
  apply ((z.isUnit.map R).pow m).mul_right_cancel
  rw [←mul_pow,ratio_eq,←map_pow,←map_pow τ x,hx,map_one,map_one,←map_pow R,hz,map_one,one_mul]

theorem ratio_at (x : k) (z : Vˣ) (i : ℕ) :
    φ i (ratio p x z) * R z.val = L (τ x) ^ (p^i) := by
  rw [←Ext.op_right (frob p k ^ i) z.val,←map_mul,ratio_eq,op_teich,map_pow,map_pow]

end BUFM.Periods.DivisionTower.Unram
end

end


-- DPeriodConstMarker
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower.Unram
open scoped Classical TensorProduct
open Module
universe u v w z
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] alg
set_option linter.unusedSectionVars false
variable {p f e : ℕ} [Fact p.Prime] {k : Type v} [Field k] [CharP k p] [PerfectRing k p]
    {V : Type u} [CommRing V] [Algebra ℤ_[p] V] {π : V}
    {F : Type w} [Field F] [CharP F p] [Finite F] {ι : Type z} [Fintype ι]
local notation "Wi" => WittVector p k
local notation "T₀" => Wi ⊗[ℤ_[p]] V
local notation "L" => Ext.left ℤ_[p] Wi V
local notation "R" => Ext.right ℤ_[p] Wi V
local notation "φ" => fun n : ℕ ↦ Ext.op V (frob p k ^ n)
local notation "τ" => WittVector.teichmuller p

variable {r : V →+* F} {z₀ : Vˣ} {b : ι → V}

theorem marked (b : Basis ι ℤ_[p] V) (hf : 0 < f) (he : 0 < e)
    (hp : π ∣ (p:V)) (hp' : (p:V) ∣ π^e)
    (hr : Function.Surjective r) (hk : ∀ x, r x=0 → π ∣ x)
    (j : F →+* k) (hl : f = Nat.log p (Nat.card F))
    (hz : z₀.val^(p^f-1)=1) (hz' : IsPrimitiveRoot (r z₀.val) (p^f-1)) :
    ∃ d : T₀, Average (ratio p (j (r z₀.val)) z₀) (p^f-1) d ∧
        Partition (fun i ↦ φ i d) f ∧ φ f d=d := by
  haveI := Ext.adic Wi b he hp hp'
  haveI : Adic (p:T₀) := by
    rw [←map_natCast L]
    exact adic_free (b.baseChange Wi)
  have hm : (j (r z₀.val))^(p^f-1)=1 := by rw [←map_pow,hz'.pow_eq_one,map_one]
  obtain ⟨d,hd⟩ := average (unit_order (p:=p) T₀ hf) (ratio_power (p:=p) hm hz)
  refine ⟨d,hd,?_,?_⟩
  · refine marker hd φ (z₀.isUnit.map R) (ratio_at _ _) hz' hl ?_
    intro E _ J hJ
    have h₀ := closed_zero (R π) J hJ
    have h₁ : (J.comp L) p=0 := by
      obtain ⟨t,ht⟩ := hp
      rw [RingHom.comp_apply,map_natCast,←map_natCast R,ht,map_mul,map_mul,h₀,zero_mul]
    obtain ⟨s,hs⟩ := residue_factor (J.comp L) h₁
    have hv : RingHom.ker r ≤ RingHom.ker (J.comp R) := by
      intro x hx
      obtain ⟨y,rfl⟩ := hk x hx
      rw [RingHom.mem_ker,RingHom.comp_apply,map_mul,map_mul,h₀,zero_mul]
    exact ⟨r.liftOfSurjective hr ⟨J.comp R,hv⟩,s.comp j,
      (r.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hr) ⟨J.comp R,hv⟩ z₀.val).symm,
      (hs (j (r z₀.val))).symm⟩
  · apply hd.fixed
    apply (z₀.isUnit.map R).mul_right_cancel
    rw [ratio_at,ratio_eq,←map_pow L,←map_pow τ (j (r z₀.val))]
    have hp₀ := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
    rw [show p^f=p^f-1+1 by omega,pow_succ,hm,one_mul]

end BUFM.Periods.DivisionTower.Unram
end

end


-- DPeriodThetaGeneral
section

/-! # The theta coordinate of a compatible lift -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]
variable {q : ℕ} {a x : R}

theorem iter_inv (φ : R ≃+* R) (ha : φ a = a)
    (hx : φ x = step a q x) (n : ℕ) : (step a q)^[n] (φ.symm^[n] x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he (k : ℕ) (x : R) :
        φ.symm ((step a q)^[k] x) = (step a q)^[k] (φ.symm x) := by
      have h' := step.iterate_map φ.symm.toRingHom a x q k
      change _ = (step (φ.symm a) q)^[k] (φ.symm x) at h'
      rwa [show φ.symm a = a from φ.symm_apply_eq.mpr ha.symm] at h'
    have hy : step a q (φ.symm x) = x := by
      simpa only [Function.iterate_one,←hx,RingEquiv.symm_apply_apply] using
        (he 1 x).symm
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ n,←he,ih,hy]

theorem theta_zero_of_sep (φ : R ≃+* R) (ha : φ a = a) (hx : φ x = step a q x)
    (j : R →+* S) (hs : Sep (j a)) (hq : 0 < q) (hq' : j a ∣ (q:S))
    (z : ℕ → S) (hz : ∀ n, (step (j a) q)^[n] (z n) = 0)
    (w : R) (hw : a ∣ x-w) (h : ∀ n, j a ∣ j (φ.symm^[n] w) - z n) : j x = 0 := by
  apply hs
  intro n
  have hr (m : ℕ) : a ∣ φ.symm^[m] x - φ.symm^[m] w := by
    induction m with
    | zero => exact hw
    | succ m ih =>
      have ht := map_dvd φ.symm ih
      have hi : φ.symm a = a := φ.symm_apply_eq.mpr ha.symm
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      rwa [hi,map_sub] at ht
  have ht := map_dvd j (hr n)
  rw [map_sub] at ht
  have hd := dvd_add ht (h n)
  rw [sub_add_sub_cancel] at hd
  have hg := step.iterate_gain hq hq' n hd
  rw [hz,sub_zero,←step.iterate_map,iter_inv φ ha hx] at hg
  exact (pow_dvd_pow _ (Nat.le_succ _)).trans hg

end BUFM.Periods.DivisionTower
end

end


-- DPeriodControl
section

/-! # Tilt control on one residue summand of the logarithm -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower.Ext
open scoped Classical TensorProduct
universe u v w z k h
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
variable {O : Type u} {R : Type v} {S : Type w} {V : Type z}
    [CommRing O] [CommRing R] [CommRing S] [CommRing V]
    [Algebra O R] [Algebra O S] [Algebra O V] {ι : Type k} [Fintype ι]
variable {C : Type h} [CommRing C] {p e q : ℕ} {a : V}

def Controls (i : R →ₐ[O] S) (σ : R ≃ₐ[O] R)
    (a : V) (x : R) (y : S ⊗[O] V) : Prop :=
  ∀ (g : S ⊗[O] V →+* S ⊗[O] V) (k : R ⊗[O] V →+* R ⊗[O] V),
    g (right O S V a) = right O S V a → k (right O R V a) = right O R V a →
    (∀ u, g (op V i u) = op V i (k u)) → (∀ u, k (equiv V σ u) = equiv V σ (k u)) →
      (g y = y ↔ right O R V a ∣ k (left O R V x) - left O R V x)

variable {i : R →ₐ[O] S} {σ : R ≃ₐ[O] R}
    {x : R} {y : S ⊗[O] V} {d : R ⊗[O] V}

theorem Controls.test (h : Controls i σ a x y) (ha : a ∣ (p:V))
    (r : R →+* C) (hr : ∀ w, r w = 0 → (p:R) ∣ w)
    (j : R ⊗[O] V →+* C) (hj : ∀ w, j (left O R V w) = r w)
    (hz : j (right O R V a) = 0)
    (he : IsIdempotentElem d) (hd : equiv V σ d = d) (hu : j d = 1)
    (α : R →ₐ[O] R) (β : S →ₐ[O] S)
    (hc : ∀ x, β (i x) = i (α x)) (hσ : ∀ x, α (σ x) = σ (α x)) :
    op V i d * op V β y = op V i d * y ↔ r (α x) = r x := by
  have hk : IsIdempotentElem (op V i d) := by
    change op V i d * op V i d = op V i d
    rw [←map_mul,show d*d = d from he]
  have hc' : ∀ z, corner hk (op V β) (op V i z) = op V i (corner he (op V α) z) :=
    corner_map he hk (op V i) (op V α) (op V β) rfl (op_commute i α β hc)
  have hσ' : ∀ z, corner he (op V α) (equiv V σ z) =
      equiv V σ (corner he (op V α) z) :=
    corner_commutes he (op V σ.toAlgHom) (op V α) hd
      (op_commute σ.toAlgHom α α (by exact hσ))
  have ha' : corner he (op V α) (right O R V a) = right O R V a :=
    (corner_fix _ _ _).mpr (by rw [op_right])
  have hb' : corner hk (op V β) (right O S V a) = right O S V a :=
    (corner_fix _ _ _).mpr (by rw [op_right])
  have ht : j (op V α (left O R V x)) = j (left O R V x) →
       right O R V a ∣ op V α (left O R V x) - left O R V x := by
    rw [op_left,hj,hj,←map_sub]
    intro h
    have hd := map_dvd (left O R V) (hr (α x-x) (by rw [map_sub,h,sub_self]))
    have ha₁ := map_dvd (right O R V) ha
    rw [map_natCast] at hd ha₁
    exact ha₁.trans hd
  rw [←corner_fix hk (op V β),h _ _ hb' ha' hc' hσ',
    corner_mod he _ _ hu hz ht,op_left,hj,hj]

end BUFM.Periods.DivisionTower.Ext
end

end


-- DPeriodTeichTwist
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.DivisionTower.Unram
open scoped Classical TensorProduct
open Module
universe u v w z
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] alg
set_option linter.unusedSectionVars false
variable {p f e : ℕ} [Fact p.Prime] {k : Type v} [Field k] [CharP k p] [PerfectRing k p]
    {V : Type u} [CommRing V] [Algebra ℤ_[p] V] {π : V}
    {F : Type w} [Field F] [CharP F p] [Finite F] {ι : Type z} [Fintype ι]
local notation "Wi" => WittVector p k
local notation "T₀" => Wi ⊗[ℤ_[p]] V
local notation "L" => Ext.left ℤ_[p] Wi V
local notation "R" => Ext.right ℤ_[p] Wi V
local notation "φ" => fun n : ℕ ↦ Ext.op V (frob p k ^ n)
local notation "τ" => WittVector.teichmuller p

variable [IsAlgClosed k] {d : T₀} {x : k} {z₀ : Vˣ}

theorem teich_unit (hf : 0 < f) (hx : x ≠ 0) :
    ∃ b : Wi, IsUnit b ∧ (frob p k ^ f) b = τ x * b := by
  have hp₀ := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq x (n:=p^f-1) (by omega)
  have hn : y ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega : p^f-1 ≠ 0)] at hy
    exact hx hy.symm
  refine ⟨τ y,(isUnit_iff_ne_zero.mpr hn).map (WittVector.teichmuller p),?_⟩
  rw [atTeich,show p^f=p^f-1+1 by omega,pow_succ,hy,map_mul]

theorem teich_twist {d : T₀} (hf : 0 < f) (hx : x ≠ 0)
    (hd : Average (ratio p x z₀) (p^f-1) d)
    (hP : Partition (fun i ↦ φ i d) f) (hc : φ f d = d) (m : ℕ) :
    ∃ b : T₀, IsUnit b ∧ φ f b = R (z₀.val ^ m) * b := by
  obtain ⟨s,hs,he⟩ := teich_unit (p:=p) hf hx
  have h : d * φ f (L s) = d * (R z₀.val * L s) := by
    rw [Ext.op_left,he,map_mul,←ratio_eq x z₀,←mul_assoc,←mul_assoc,hd.onRatio,mul_assoc]
  let y := fun i ↦ φ i (L s)
  have hi : φ f (assemble (fun i ↦ φ i d) y f) = R z₀.val * assemble (fun i ↦ φ i d) y f := by
    apply assemble_eigen hP
    · intro i
      rw [←op_add,add_comm,op_add,hc]
    intro i _
    unfold y
    rw [←op_add,add_comm,op_add,←map_mul,h,map_mul,map_mul,Ext.op_right]
  have hu : IsUnit (assemble (fun i ↦ φ i d) y f) :=
    assemble_unit hP y fun i ↦ (hs.map L).map (φ i)
  exact ⟨_,hu.pow m,by rw [map_pow,hi,mul_pow,map_pow]⟩

end BUFM.Periods.DivisionTower.Unram
end

end
