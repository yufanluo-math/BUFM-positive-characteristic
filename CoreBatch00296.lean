import BUFM.SpectralList
import BUFM.SingleSemisimple
import Positive.LinearHull
import BUFM.SpectralPowers
import BUFM.FixedPower
import BUFM.LocalPrimes
import BUFM.RootsUnchanged
import BUFM.DworkNumbers
import CoreBatch00287
import BUFM.SameRealization
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection


-- Positive.PowerSumMultiplicity
section



/-! # Recovering multiplicities in characteristic zero by interpolation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
namespace TracePairing
variable {ι : Type u} [Fintype ι] [DecidableEq ι] 
    {E : Type v} [Field E] [CharZero E] [IsAlgClosed E]
    {M N : Matrix ι ι E} {G : Type w} [Group G] {s : G →* GL ι E}

open Polynomial
omit [DecidableEq ι] [IsAlgClosed E] in
theorem multiset {x y : ι → E} (h : ∀ n : ℕ, ∑ i, x i ^ n = ∑ i, y i ^ n) :
    Finset.univ.val.map x = Finset.univ.val.map y := by
  classical
  have hp (p : E[X]) : ∑ i, p.eval (x i) = ∑ i, p.eval (y i) := by
    induction p using Polynomial.induction_on' with
    | add p q ha hb => simp only [eval_add, Finset.sum_add_distrib, ha, hb]
    | monomial n a => simp only [eval_monomial, ← Finset.mul_sum, h n]
  apply Multiset.ext'
  intro a
  let S := Finset.univ.image x ∪ Finset.univ.image y
  let p : E[X] := ∏ b ∈ S.erase a, C ((a - b)⁻¹) * (X - C b)
  have he (t : E) (ht : t ∈ S) : p.eval t = if a = t then 1 else 0 := by
    simp only [p, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
    split_ifs with e
    · subst t
      apply Finset.prod_eq_one
      intro b hb
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm)
    · exact Finset.prod_eq_zero_iff.mpr ⟨t, Finset.mem_erase.mpr ⟨Ne.symm e,ht⟩,
        by rw [sub_self, mul_zero]⟩
  have hx (i) := he (x i) (Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hy (i) := he (y i) (Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  specialize hp p
  simp only [hx, hy, Finset.sum_boole, Nat.cast_inj] at hp
  rw [Multiset.count_map, Multiset.count_map]
  exact hp

end TracePairing
end BUFM.PositiveBG

end
end


-- Positive.PowerSumCharpoly
section


/-! # Characteristic polynomials determined by the positive power traces -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
namespace TracePairing
variable {ι : Type u} [Fintype ι] [DecidableEq ι] 
    {E : Type v} [Field E] [CharZero E] [IsAlgClosed E]
    {M N : Matrix ι ι E} {G : Type w} [Group G] {s : G →* GL ι E}

open Polynomial
variable [Nonempty ι]

theorem charpoly (h : ∀ n : ℕ, 0 < n → trace (M ^ n) = trace (N ^ n)) :
    M.charpoly = N.charpoly := by
  obtain ⟨x,hx⟩ := Patch.eigen_list M
  obtain ⟨y,hy⟩ := Patch.eigen_list N
  have hm : Finset.univ.val.map x = Finset.univ.val.map y := by
    apply multiset
    intro n
    rw [← Patch.eigen_trace hx,← Patch.eigen_trace hy]
    by_cases hn : n = 0
    · rw [hn, pow_zero, pow_zero]
    exact h n (Nat.pos_of_ne_zero hn)
  rw [hx,hy,LocalBasis.diagonal_poly,LocalBasis.diagonal_poly]
  have he := congrArg (fun s : Multiset E ↦ (s.map fun a ↦ (X - C a : E[X])).prod) hm
  simp only [Multiset.map_map] at he
  exact he

theorem nil (h : ∀ n : ℕ, 0 < n → trace (M ^ n) = 0) : IsNilpotent M := by
  have he : M.charpoly = (diagonal (fun _ : ι ↦ (0 : E))).charpoly := by
    apply charpoly
    intro n hn
    rw [h n hn,diagonal_zero,zero_pow hn.ne',trace_zero]
  rw [LocalBasis.diagonal_poly] at he
  simp only [map_zero, sub_zero, Finset.prod_const, Finset.card_univ] at he
  have ht := Matrix.aeval_self_charpoly M
  rw [he, Polynomial.aeval_X_pow] at ht
  exact ⟨_,ht⟩

end TracePairing
end BUFM.PositiveBG

end
end


-- Positive.PowerSumRadical
section



/-! # Nilpotence in the radical of the trace pairing -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
namespace TracePairing
variable {ι : Type u} [Fintype ι] [DecidableEq ι] 
    {E : Type v} [Field E] [CharZero E] [IsAlgClosed E]
    {M N : Matrix ι ι E} {G : Type w} [Group G] {s : G →* GL ι E}

abbrev envelope (s : G →* GL ι E) := Lattice.hull ((Units.coeHom (Matrix ι ι E)).comp s)

omit [CharZero E] [IsAlgClosed E] in
theorem generator (s : G →* GL ι E) (g : G) : (s g).val ∈ envelope s :=
  Lattice.gen_mem _ _

omit [CharZero E] [IsAlgClosed E] in
theorem test (h : ∀ g, trace ((s g).val * M) = 0) (hx : N ∈ envelope s) :
    trace (N * M) = 0 := by
  change N ∈ Submodule.span E (Set.range fun g ↦ (s g).val) at hx
  induction hx using Submodule.span_induction with
  | mem _ h₀ => obtain ⟨g,rfl⟩ := h₀; exact h g
  | zero => rw [zero_mul,trace_zero]
  | add X Y _ _ hx hy => rw [add_mul, trace_add,hx,hy,add_zero]
  | smul a X _ hx => rw [smul_mul_assoc,trace_smul,hx,smul_zero]

theorem nil_right [Nonempty ι] (hm : M ∈ envelope s)
    (h : ∀ g, trace ((s g).val * M) = 0) (hx : N ∈ envelope s) :
    IsNilpotent (N * M) := by
  apply nil
  intro k hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ, ← mul_assoc]
  exact test h ((envelope s).mul_mem ((envelope s).pow_mem ((envelope s).mul_mem hx hm) n) hx)

end TracePairing
end BUFM.PositiveBG

end
end


-- Positive.CyclicImageSubspace
section


/-! # Cyclic subspaces of the matrix algebra generated by a group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
namespace TracePairing
variable {ι : Type u} [Fintype ι] [DecidableEq ι] 
    {E : Type v} [Field E] [CharZero E] [IsAlgClosed E]
    {M N : Matrix ι ι E} {G : Type w} [Group G] {s : G →* GL ι E}

def orbit (s : G →* GL ι E) (x : ι → E) : Submodule E (ι → E) where
  carrier := {y | ∃ T ∈ envelope s, T *ᵥ x = y}
  zero_mem' := ⟨0,(envelope s).zero_mem,zero_mulVec _⟩
  add_mem' := by
    rintro _ _ ⟨T,ht,rfl⟩ ⟨U,hu,rfl⟩
    exact ⟨T+U, (envelope s).add_mem ht hu, add_mulVec _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨T,ht,rfl⟩
    exact ⟨a • T, (envelope s).smul_mem ht a, smul_mulVec_assoc _ _ _⟩

omit [CharZero E] [IsAlgClosed E]

theorem self_mem (s : G →* GL ι E) (x : ι → E) : x ∈ orbit s x :=
  ⟨1,(envelope s).one_mem,one_mulVec _⟩

theorem stable (s : G →* GL ι E) (x : ι → E) : Invariant s.range (orbit s x) := by
  rintro _ ⟨g,rfl⟩ _ ⟨T,ht,rfl⟩
  exact ⟨_,(envelope s).mul_mem (generator s g) ht,(mulVec_mulVec _ _ _).symm⟩

theorem apply_mem {W : Submodule E (ι → E)} (hs : Invariant s.range W)
    {x : ι → E} (hx : x ∈ W) (hm : M ∈ envelope s) : M *ᵥ x ∈ W := by
  change M ∈ Submodule.span E (Set.range fun g ↦ (s g).val) at hm
  induction hm using Submodule.span_induction with
  | mem _ h => obtain ⟨g,rfl⟩ := h; exact hs _ ⟨g,rfl⟩ _ hx
  | zero => rw [zero_mulVec]; exact W.zero_mem
  | add X Y _ _ ha hb => rw [add_mulVec]; exact W.add_mem ha hb
  | smul a X _ ha => rw [smul_mulVec_assoc]; exact W.smul_mem a ha

theorem nil_fixed {x : ι → E} (hm : IsNilpotent M) (he : M *ᵥ x = x) : x = 0 := by
  have hp (n : ℕ) : (M ^ n) *ᵥ x = x := by
    induction n with
    | zero => rw [pow_zero, one_mulVec]
    | succ n h => rw [pow_succ,← mulVec_mulVec,he,h]
  obtain ⟨n,hn⟩ := hm
  exact (hp n).symm.trans (by rw [hn,zero_mulVec])

end TracePairing
end BUFM.PositiveBG

end
end


-- Positive.DetectTraceKernel
section


/-! # The trace pairing on the image algebra of a semisimple representation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
namespace TracePairing
variable {ι : Type u} [Fintype ι] [DecidableEq ι] 
    {E : Type v} [Field E] [CharZero E] [IsAlgClosed E]
    {M N : Matrix ι ι E} {G : Type w} [Group G] {s : G →* GL ι E}

variable [Nonempty ι]

/-- Project a vector to the cyclic subspace generated by its image.
A nonzero projection would be fixed by a nilpotent endomorphism. -/
theorem detects (hs : Semisimple s.range) (hm : M ∈ envelope s)
    (h : ∀ g, trace ((s g).val * M) = 0) : M = 0 := by
  suffices ∀ x, M *ᵥ x = 0 by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [zero_mulVec,this]
  intro x
  let U := orbit s (M *ᵥ x)
  have hu : Invariant s.range U := stable _ _
  obtain ⟨W,hw,hc⟩ := hs U hu
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp
    (show x ∈ U ⊔ W by rw [hc.sup_eq_top]; trivial)
  have hz0 : M *ᵥ z = 0 := by
    have hy' : M *ᵥ z ∈ U := by
      have hg : M *ᵥ x ∈ U := self_mem _ _
      rw [← he, mulVec_add] at hg
      simpa only [add_sub_cancel_left] using U.sub_mem hg (apply_mem hu hy hm)
    have hf : M *ᵥ z ∈ U ⊓ W := ⟨hy',apply_mem hw hz hm⟩
    rwa [hc.inf_eq_bot, Submodule.mem_bot] at hf
  have hu' : M *ᵥ x = M *ᵥ y := by rw [← he, mulVec_add,hz0,add_zero]
  obtain ⟨T,ht,htx⟩ := hy
  have hy0 : y = 0 := nil_fixed (nil_right hm h ht)
    (by rw [← mulVec_mulVec,← hu']; exact htx)
  rw [hu',hy0,mulVec_zero]

theorem identity (hs : Semisimple s.range) {g : G}
    (h : ∀ x, trace (s (x*g)).val = trace (s x).val) : s g = 1 := by
  have hm := (envelope s).sub_mem (generator s g) (envelope s).one_mem
  refine Units.ext (sub_eq_zero.mp (detects hs hm ?_))
  intro x
  rw [mul_sub,Units.val_one,mul_one,trace_sub,← Units.val_mul,← map_mul,h,sub_self]

end TracePairing
end BUFM.PositiveBG

end
end


-- Positive.DualCharacteristic
section


/-! # Characteristic polynomials of inverse matrices -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module
universe u v w
set_option maxHeartbeats 1200000

namespace TracePairing
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
    {E : Type v} [Field E] {M N : GL ι E}

open Polynomial

theorem reciprocal_det (M : GL ι E) :
    M⁻¹.val.charpoly * C M.val.det = (-1 : E[X]) ^ Fintype.card ι * M.val.charpoly.reverse := by
  rw [Matrix.reverse_charpoly,Matrix.charpolyRev,← Matrix.det_neg,Matrix.charpoly,
    RingHom.map_det,← Matrix.det_mul]
  apply congrArg Matrix.det
  rw [charmatrix,Matrix.sub_mul,← map_mul,Units.inv_mul,map_one,
    scalar_apply,← smul_one_eq_diagonal,Matrix.smul_mul,one_mul,neg_sub]
  rfl

theorem inverse_characteristic (h : M.val.charpoly = N.val.charpoly) :
    M⁻¹.val.charpoly = N⁻¹.val.charpoly := by
  have hd : M.val.det = N.val.det := by
    rw [det_eq_sign_charpoly_coeff,det_eq_sign_charpoly_coeff,h]
  have hM : M.val.det ≠ 0 := (GeneralLinearGroup.det M).ne_zero
  apply mul_right_cancel₀ (show C M.val.det ≠ 0 by exact C_ne_zero.mpr hM)
  rw [reciprocal_det,hd,reciprocal_det,h]

end TracePairing
end BUFM.PositiveBG

end
end


-- Positive.DualSatakePolynomial
section



/-! # Recovering a dual Satake polynomial from two systems of power sums -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module
universe u v w
set_option maxHeartbeats 1200000

namespace TracePairing
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
    {E : Type v} [Field E] {M N : GL ι E}

open Polynomial

variable [IsAlgClosed E] [CharZero E] [Nonempty ι] {A : GL ι E} {q : E}

omit [CharZero E] in
theorem powers_of_characteristic {U V : Matrix ι ι E} (h : U.charpoly = V.charpoly)
    (m : ℕ) : (U ^ m).trace = (V ^ m).trace := by
  rw [trace_eq_neg_charpoly_coeff,trace_eq_neg_charpoly_coeff,Patch.spectral_powers h]

omit [IsAlgClosed E] [CharZero E] [Nonempty ι] in
theorem scalar_trace (q : E) (M : Matrix ι ι E) (m : ℕ) :
    ((q • M) ^ m).trace = q ^ m * (M ^ m).trace := by
  rw [smul_pow,trace_smul,smul_eq_mul]

/-- The auxiliary matrix need not itself be semisimple, and eigenvalues
may be repeated. -/
theorem dual_test (h : ∀ m : ℕ, 0 < m →
    (M.val ^ m).trace = (A.val ^ m).trace ∧
    (N.val ^ m).trace = q ^ m * (A⁻¹.val ^ m).trace) :
    N.val.charpoly = (q • M⁻¹.val).charpoly := by
  have he : M.val.charpoly = A.val.charpoly := charpoly fun m hm ↦ (h m hm).1
  apply charpoly
  intro m hm
  rw [scalar_trace,powers_of_characteristic (inverse_characteristic he)]
  exact (h m hm).2

end TracePairing
end BUFM.PositiveBG

end
end


-- Positive.ReadingEveryInverseCoefficientByReversingThePolynomial
section


/-! # The inverse matrix polynomial in every degree, including degrees above the rank -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module
universe u v w
set_option maxHeartbeats 1200000

namespace TracePairing
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
    {E : Type v} [Field E] {M N : GL ι E}

open Polynomial

theorem reciprocal_coefficient (M : GL ι E) (j : ℕ) :
    M⁻¹.val.charpoly.coeff j =
      (M.val.charpoly.coeff 0)⁻¹ * M.val.charpoly.coeff (revAt (Fintype.card ι) j) := by
  have hd : M.val.det ≠ 0 := (GeneralLinearGroup.det M).ne_zero
  rw [det_eq_sign_charpoly_coeff] at hd
  have h₀ := right_ne_zero_of_mul hd
  have h := congrArg (fun p : E[X] ↦ p.coeff j) (reciprocal_det M)
  dsimp only at h
  have he : (-1 : E[X]) ^ Fintype.card ι = C ((-1 : E) ^ Fintype.card ι) := by
    rw [map_pow,map_neg,map_one]
  rw [he,coeff_mul_C,coeff_C_mul,coeff_reverse,charpoly_natDegree_eq_dim,
    det_eq_sign_charpoly_coeff,mul_left_comm] at h
  rw [← mul_left_cancel₀ (left_ne_zero_of_mul hd) h,mul_comm _ (M.val.charpoly.coeff 0),
    inv_mul_cancel_left₀ h₀]

end TracePairing
end BUFM.PositiveBG

end
end


-- Positive.IntegralUnipotenceFromAllPositivePowerTraces
section


/-! # The full nilpotence bound on the original integral lattice -/
noncomputable section
namespace BUFM.PositiveBG.TracePairing
open Matrix Polynomial
universe u v
set_option maxHeartbeats 1200000
theorem integral_unipotent {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {R : Type v} [CommRing R] {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {j : R →+* k} (hj : Function.Injective j)
    {M : Matrix ι ι R} (h : ∀ m : ℕ, 0 < m → j ((M ^ m).trace) = Fintype.card ι) :
    (M - 1) ^ Fintype.card ι = 0 := by
  have hp : (j.mapMatrix M).charpoly = (1 : Matrix ι ι k).charpoly := by
    apply TracePairing.charpoly
    intro m hm
    rw [← map_pow,one_pow,Matrix.trace_one]
    simpa [Matrix.trace] using h m hm
  have he := Matrix.aeval_self_charpoly (j.mapMatrix M)
  have ho : (1 : Matrix ι ι k).charpoly = (X - 1)^Fintype.card ι := by
    rw [← Matrix.diagonal_one,LocalBasis.diagonal_poly]
    simp
  rw [hp,ho,map_pow,map_sub,aeval_X,map_one] at he
  have hx : j.mapMatrix ((M - 1) ^ Fintype.card ι) = j.mapMatrix 0 := by
    rw [map_pow,map_sub,map_one,map_zero,he]
  ext i b
  exact hj (congrArg (fun Y ↦ Y i b) hx)
end BUFM.PositiveBG.TracePairing

end
end


-- Positive.AMatrixDeterminantFromThePowerTracesOfBlocksOfDifferentSizes
section


/-! # Determinant of a matrix from the traces of an arbitrary list of blocks -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.TracePairing
open Matrix
universe u v w z
set_option maxHeartbeats 2100000
variable {E : Type z} [Field E] [CharZero E] [IsAlgClosed E]
    {ι : Type v} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {I : Type u} [Fintype I] {d : I → Type w} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)]
omit [CharZero E] [IsAlgClosed E] [Nonempty ι] in
theorem det_from_diagonal (A : Matrix ι ι E) (a : ι → E)
    (ha : A.charpoly = (diagonal a).charpoly) : A.det = ∏ t, a t := by
  rw [det_eq_sign_charpoly_coeff,ha,← det_eq_sign_charpoly_coeff,det_diagonal]

/-- Positive and zeroth power traces on an arbitrary list of
matrices give the product formula for the determinant, even when
the matrices are not semisimple. -/
theorem determinant_of_summed_traces (M : Matrix ι ι E) (N : ∀ i, Matrix (d i) (d i) E)
    (h : ∀ n : ℕ, trace (M ^ n) = ∑ i, trace (N i ^ n)) :
    M.det = ∏ i, (N i).det := by
  classical
  obtain ⟨x,hx⟩ := Patch.eigen_list M
  choose y hy using fun i ↦ Patch.eigen_list (N i)
  let ys : (Σ i, d i) → E := fun a ↦ y a.1 a.2
  have he (n : ℕ) : ∑ i, x i ^ n = ∑ a, ys a ^ n := by
    rw [← Patch.eigen_trace hx,h,Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ Patch.eigen_trace (hy i) n
  have h₀ := he 0
  simp only [pow_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    Nat.cast_inj] at h₀
  let e := Fintype.equivOfCardEq h₀
  have hm : Finset.univ.val.map x = Finset.univ.val.map (ys ∘ e) := by
    apply multiset
    intro n
    rw [he]
    exact (Equiv.sum_comp e (fun a ↦ ys a ^ n)).symm
  have hp : ∏ i, x i = ∏ i, ys (e i) := congrArg Multiset.prod hm
  rw [det_from_diagonal M x hx,hp,Equiv.prod_comp e ys,Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ ↦ (det_from_diagonal _ _ (hy i)).symm
end BUFM.PositiveBG.TracePairing

end
end


-- Positive.FermatResidueOrder
section





/-! # The degree of the Fermat pencil at almost every prime of the CM field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Dwork
variable {N : Type u} [Field N] [NumberField N] {ζ : N} {m : ℕ} [NeZero m]

theorem congruent (h : IsPrimitiveRoot ζ m) (v : Place N)
    (hv : v ∉ atPrime N m) : m ∣ Nat.card (residueAt v) - 1 := by
  classical
  haveI := res_max v
  letI := Ideal.Quotient.field v.val
  haveI := res_finite v
  letI := Fintype.ofFinite (residueAt v)
  let z : OK N := ⟨ζ,h.isIntegral (NeZero.pos _)⟩
  have hz : IsPrimitiveRoot z m :=
    ⟨Subtype.ext h.pow_eq_one,fun i hi ↦ h.dvd_of_pow_eq_one i (congrArg Subtype.val hi)⟩
  have hn : (m : residueAt v) ≠ 0 := by
    rw [← map_natCast (Ideal.Quotient.mk v.val),Ne,Ideal.Quotient.eq_zero_iff_mem]
    exact hv
  have hp := reduce_primitive (Ideal.Quotient.mk v.val) hn hz
  obtain ⟨e,he⟩ := hp.isUnit (NeZero.pos _)
  rw [← he] at hp
  have hh : m ∣ Nat.card (residueAt v)ˣ :=
    (IsPrimitiveRoot.coe_units_iff.mp hp).eq_orderOf ▸ orderOf_dvd_natCard e
  rwa [Nat.card_eq_fintype_card,Fintype.card_units,← Nat.card_eq_fintype_card] at hh

theorem bad_places (N : Type u) [Field N] [NumberField N] (D : Numbers) :
    (atPrime N D.m).Finite := by
  haveI : Fact D.q.Prime := ⟨D.q_prime⟩
  haveI : Fact D.t.Prime := ⟨D.t_prime⟩
  refine ((atPrime_finite N D.q).union (atPrime_finite N D.t)).subset ?_
  intro v hv
  apply v.prop.1.mem_or_mem
  rw [← Nat.cast_mul]
  exact hv

end BUFM.PositiveBG

end
end


-- Positive.OpenInside
section


/-! # Openness of a local factor of an open adelic level -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


open MulAction
namespace CompactPoints
variable {T : CompactPoints A} {B : Type u} [Group B] [MulAction B A]

variable {U V : Subgroup T.H} {e : T.Part G} {f : T.Part B}

theorem Box.open_factor [TopologicalSpace G] (h : Box e U K V)
    (hc : Continuous e.incl) (ho : IsOpen (U : Set T.H)) : IsOpen (K : Set G) := by
  have he : (K : Set G) = e.incl ⁻¹' (U : Set T.H) := by
    ext g
    refine ⟨h.isolates.enter _,fun hg ↦ ?_⟩
    have hm : e.proj (e.incl g) ∈ K := h.isolates.exit _ hg
    rwa [e.left] at hm
  rw [he]
  exact ho.preimage hc

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.InvariantProjection
section




/-! # Equivariant projections on direct summands -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace TraceCriterion
open Submodule
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {r s : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

def Stable (r : G →* Module.End k V) (U : Submodule k V) :=
  ∀ g, ∀ x ∈ U, r g x ∈ U

def Split (r : G →* Module.End k V) :=
  ∀ U, Stable r U → ∃ W, Stable r W ∧ IsCompl U W

def Map (r s : G →* Module.End k V) (A : Module.End k V) :=
  ∀ g x, A (r g x) = s g (A x)

def project (h : IsCompl U W) : Module.End k V :=
  U.subtype.comp (U.linearProjOfIsCompl W h)

theorem projected (h : IsCompl U W) (x : V) : project h x ∈ U :=
  (U.linearProjOfIsCompl W h x).property

theorem project_left (h : IsCompl U W) (hx : x ∈ U) : project h x = x :=
  congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left h ⟨x,hx⟩)

theorem project_right (h : IsCompl U W) (hx : x ∈ W) : project h x = 0 :=
  congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_right' h x hx)

theorem complementary (h : IsCompl U W) (x : V) : project h x + project h.symm x = x :=
  Submodule.linear_proj_add_linearProjOfIsCompl_eq_self h x

theorem remaining (h : IsCompl U W) (x : V) : x - project h x ∈ W := by
  rw [← eq_sub_of_add_eq' (complementary h x)]
  exact projected h.symm x

theorem compatible (h : IsCompl U W) (hu : Stable r U) (hw : Stable r W) :
    Map r r (project h) := by
  intro g x
  have he := project_right h (hw g _ (remaining h x))
  rw [map_sub,map_sub,project_left h (hu g _ (projected h x))] at he
  exact sub_eq_zero.mp he

theorem Split.projection (h : Split r) (hu : Stable r U) :
    ∃ P : Module.End k V, Map r r P ∧ (∀ x, P x ∈ U) ∧ ∀ x ∈ U, P x = x := by
  obtain ⟨W,hw,hh⟩ := h _ hu
  exact ⟨project hh,compatible hh hu hw,projected hh,fun _ ↦ project_left hh⟩

end TraceCriterion
end BUFM.PositiveBG

end
end


-- Positive.GraphSection
section


/-! # A linear section for a relation with prescribed first coordinate -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace TraceCriterion
open Submodule
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {r s : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

variable {D : Submodule k (V × V)}
def first (D : Submodule k (V × V)) : D →ₗ[k] V :=
  (LinearMap.fst k V V).comp D.subtype

def vertical (D : Submodule k (V × V)) : Submodule k V :=
  D.comap (LinearMap.inr k V V)

theorem in_vertical : y ∈ vertical D ↔ ((0 : V),y) ∈ D := Iff.rfl

theorem in_first : x ∈ LinearMap.range (first D) ↔ ∃ y, (x,y) ∈ D := by
  constructor
  · rintro ⟨⟨⟨x,y⟩,h⟩,rfl⟩
    exact ⟨y,h⟩
  · rintro ⟨y,hy⟩
    exact ⟨⟨_,hy⟩,rfl⟩

theorem section_to_range {M : Type u} [AddCommGroup M] [Module k M]
    (A : M →ₗ[k] V) (B : Module.End k V) (h : ∀ x, B x ∈ LinearMap.range A) :
    ∃ C : V →ₗ[k] M, ∀ x, A (C x) = B x := by
  obtain ⟨f,hf⟩ := LinearMap.exists_rightInverse_of_surjective A.rangeRestrict
    (LinearMap.range_rangeRestrict A)
  let B' := B.codRestrict (LinearMap.range A) h
  exact ⟨f.comp B', fun x ↦ congrArg Subtype.val (LinearMap.congr_fun hf (B' x))⟩

theorem graph_section (h : ∀ x, A x ∈ LinearMap.range (first D)) :
    ∃ T : Module.End k V, ∀ x, (A x,T x) ∈ D := by
  obtain ⟨f,hf⟩ := section_to_range _ _ h
  refine ⟨(LinearMap.snd k V V).comp (D.subtype.comp f),fun x ↦ ?_⟩
  rw [← hf]
  exact (f x).property

end TraceCriterion
end BUFM.PositiveBG

end
end


-- Positive.SeparateRelation
section


/-! # Separating the two coordinates of an invariant relation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace TraceCriterion
open Submodule
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {r s : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

variable {D : Submodule k (V × V)}

def IsRelation (r s : G →* Module.End k V) (D : Submodule k (V × V)) :=
  ∀ g x y, (x,y) ∈ D → (r g x,s g y) ∈ D

def Separated (r s : G →* Module.End k V) (U W : Submodule k V) :=
  ∀ A : Module.End k V, Map r s A → ∀ x ∈ U, A x ∈ W → A x = 0

theorem IsRelation.range (h : IsRelation r s D) : Stable r (LinearMap.range (first D)) := by
  intro g v hv
  obtain ⟨w,hw⟩ := in_first.mp hv
  exact in_first.mpr ⟨_,h g _ _ hw⟩

theorem IsRelation.ker (h : IsRelation r s D) : Stable s (vertical D) := by
  intro g v hv
  have hr := h g _ _ (in_vertical.mp hv)
  rw [map_zero] at hr
  exact hr

theorem IsRelation.split (h : IsRelation r s D) (hr : Split r) (hs : Split s)
    (h₀ : Separated r s U W) (hw : ∀ v w, (v,w) ∈ D → w ∈ W)
    (hx : x ∈ U) (hxy : (x,y) ∈ D) : ((0 : V),y) ∈ D := by
  obtain ⟨P,hP,hp,hp'⟩ := hr.projection h.range
  obtain ⟨Q,hQ,hq,hq'⟩ := hs.projection h.ker
  obtain ⟨T,ht⟩ := graph_section hp
  let A := T - Q*T
  have ha (z : V) : (P z,A z) ∈ D := by
    simpa only [Prod.mk_sub_mk,sub_zero, A,LinearMap.sub_apply,Module.End.mul_apply] using
      D.sub_mem (ht z) (in_vertical.mp (hq (T z)))
  have hi : Map r s A := by
    intro g z
    have hd := D.sub_mem (ht (r g z)) (h g _ _ (ht z))
    rw [Prod.mk_sub_mk,hP,sub_self] at hd
    have he := hq' _ (in_vertical.mpr hd)
    dsimp only [A,LinearMap.sub_apply,Module.End.mul_apply]
    rw [map_sub,hQ] at he
    rw [map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp he.symm
  have he := h₀ A hi x hx (hw _ _ (ha x))
  have hxx := ha x
  rw [he,hp' x (in_first.mpr ⟨y,hxy⟩)] at hxx
  simpa only [Prod.mk_sub_mk,sub_self,sub_zero] using D.sub_mem hxy hxx

end TraceCriterion
end BUFM.PositiveBG

end
end


-- Positive.SimultaneousAlgebra
section


/-! # The joint algebra of two group representations -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace TraceCriterion
open Submodule
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {r s : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

variable {Z : Module.End k V × Module.End k V}

def joint (r s : G →* Module.End k V) :=
  Algebra.adjoin k (MonoidHom.mrange (r.prod s) : Set (Module.End k V × Module.End k V))

theorem pair_mem (r s : G →* Module.End k V) (g) : (r g,s g) ∈ joint r s :=
  Algebra.subset_adjoin ⟨g,rfl⟩

theorem by_span {P : Module.End k V × Module.End k V → Prop} (h : Z ∈ joint r s)
    (hp : ∀ g : G, P (r g,s g)) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hm : ∀ (a : k) x, P x → P (a • x)) : P Z := by
  change Z ∈ (joint r s).toSubmodule at h
  rw [joint,Algebra.adjoin_eq_span,Submonoid.closure_eq] at h
  exact Submodule.span_induction (p := fun x _ ↦ P x) (by rintro _ ⟨g,rfl⟩; exact hp g)
    hz (fun x y _ _ ↦ ha x y) (fun a x _ ↦ hm a x) h

theorem preserves (hu : Stable r U) (hw : Stable s W) (h : Z ∈ joint r s)
    (hx : x ∈ U) (hy : y ∈ W) : Z.1 x ∈ U ∧ Z.2 y ∈ W := by
  refine by_span (P := fun Z ↦ Z.1 x ∈ U ∧ Z.2 y ∈ W) h
    (fun g ↦ ⟨hu g _ hx,hw g _ hy⟩) ⟨U.zero_mem,W.zero_mem⟩ ?_ ?_
  · exact fun _ _ h₁ h₂ ↦ ⟨U.add_mem h₁.1 h₂.1,W.add_mem h₁.2 h₂.2⟩
  · exact fun a _ h₁ ↦ ⟨U.smul_mem a h₁.1,W.smul_mem a h₁.2⟩

theorem same_trace (he : ∀ g, LinearMap.trace k V (r g) = LinearMap.trace k V (s g))
    (h : Z ∈ joint r s) : LinearMap.trace k V Z.1 = LinearMap.trace k V Z.2 := by
  apply by_span (P := fun Z ↦ LinearMap.trace k V Z.1 = LinearMap.trace k V Z.2) h he rfl
  · intro a b ha hb
    rw [Prod.fst_add,Prod.snd_add,map_add,map_add,ha,hb]
  · intro a b hb
    rw [Prod.smul_fst,Prod.smul_snd,map_smul,map_smul,hb]

end TraceCriterion
end BUFM.PositiveBG

end
end
