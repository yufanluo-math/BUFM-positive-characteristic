import PencilDuality
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import CoreBatch00285
import CoreBatch00104
import CoreBatch00116
import CoreBatch00136
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Rat.Lemmas


-- PencilIntegral
section


/-! Integral descent of the unnormalised Fourier formula at every precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Matrix Finset
variable {E : Type u} {R S : Type*} [CommRing R] [CommRing S] [Field E]
  {W I : Type v} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {G : Type w} [CommGroup G] [Fintype G]

namespace Fourier

theorem map_smul (f : R →+* S) (x : R) (M : Matrix W W R) :
    f.mapMatrix (x • M) = f x • f.mapMatrix M := by
  ext i j
  exact map_mul f x (M i j)

theorem map_trace (f : R →+* S) (M : Matrix W W R) :
    f M.trace = (f.mapMatrix M).trace := by
  rw [Matrix.trace,map_sum]
  rfl

theorem map_recover (f : R →+* S) (A : G → Matrix W W R) (t : G → R) :
    f.mapMatrix (recover A t) = recover (fun g ↦ f.mapMatrix (A g)) (fun g ↦ f (t g)) := by
  simp only [recover,map_sum,map_smul]

theorem map_average (f : R →+* S) (A : G → Matrix W W R) (X : Matrix W W R) :
    f.mapMatrix (averaging A X) = averaging (fun g ↦ f.mapMatrix (A g)) (f.mapMatrix X) := by
  simp only [averaging,map_sum,map_mul]

theorem transpose_map (f : R →+* S) (M : Matrix W W R) :
    f.mapMatrix Mᵀ = (f.mapMatrix M)ᵀ := rfl

def act (E : Type*) [CommRing E] (A : G → Matrix W W ℤ) (g : G) :=
  (Int.castRingHom E).mapMatrix (A g)

variable [CharZero E] {A : G → Matrix W W ℤ} {c : I → G →* E}
    (B : Table (act E A) c)
include B

theorem average_integral (X : Matrix W W ℤ) :
    averaging A X = recover A (fun g ↦ (X * A g).trace) := by
  apply (show Injective (Int.castRingHom E).mapMatrix from Matrix.map_injective Int.cast_injective)
  rw [map_average,map_recover]
  simp only [map_trace,map_mul]
  exact B.average _

theorem average_mod {n : ℕ} (X : Matrix W W (ZMod n)) :
    averaging (act (ZMod n) A) X =
      recover (act (ZMod n) A) (fun g ↦ (X * act (ZMod n) A g).trace) := by
  choose f hf using fun i j ↦ ZMod.intCast_surjective (X i j)
  let Y := Matrix.of f
  have h : X = (Int.castRingHom (ZMod n)).mapMatrix Y := Matrix.ext fun i j ↦ (hf i j).symm
  have e := congrArg (Int.castRingHom (ZMod n)).mapMatrix (average_integral B Y)
  rw [map_average,map_recover] at e
  simp only [map_trace,map_mul] at e
  rw [h]
  exact e

theorem recover_mod {n : ℕ} {X : Matrix W W (ZMod n)}
    (hA : ∀ g, A g * A g⁻¹ = 1)
    (hc : ∀ g, Commute X (act (ZMod n) A g))
    (t : G → ℤ) (ht : ∀ g, (X * act (ZMod n) A g).trace = (t g : ZMod n)) :
    (Int.castRingHom (ZMod n)).mapMatrix (recover A t) = (Fintype.card G : ZMod n) • X := by
  have e := average_mod B X
  simp_rw [ht] at e
  rw [map_recover]
  refine e.symm.trans ?_
  have inv (g : G) : act (ZMod n) A g * act (ZMod n) A g⁻¹ = 1 := by
    rw [act,act,←map_mul,hA,map_one]
  have fixed (g : G) : act (ZMod n) A g * X * act (ZMod n) A g⁻¹ = X := by
    rw [← (hc g).eq,Matrix.mul_assoc,inv,Matrix.mul_one]
  simp only [averaging,fixed,sum_const,card_univ,Nat.cast_smul_eq_nsmul]

theorem anti_integral (J C : Matrix W W ℤ)
    (h : ∀ g, (A g)ᵀ * J * A g = J)
    (hj : Jᵀ = -J) (hC : C * C = 1) (hA : ∀ g, C * A g = A g⁻¹ * C)
    (ha : ∀ g, A g * A g⁻¹ = 1) : Cᵀ * J * C = -J := by
  let f := Int.castRingHom E
  apply (show Injective f.mapMatrix from Matrix.map_injective Int.cast_injective)
  rw [map_mul,map_mul,transpose_map,map_neg]
  apply anti B
  · intro g
    rw [act,← transpose_map,← map_mul,← map_mul,h]
  · rw [← transpose_map,hj,map_neg]
  · rw [←map_mul,hC,map_one]
  · intro g
    rw [act,act,←map_mul,←map_mul,hA]
  intro g
  rw [act,act,←map_mul,ha,map_one]

theorem recover_sim (J : Matrix W W ℤ) (h : ∀ g, (A g)ᵀ * J * A g = J)
    (t : G → ℤ) (a : ℕ)
    (ha : ∀ i j, (∀ g, c i g * c j g = 1) →
      coeff (fun g ↦ (t g:E)) (c i) * coeff (fun g ↦ (t g:E)) (c j) =
        (Fintype.card G:E)^2 * a) :
    (recover A t)ᵀ * J * recover A t = ((Fintype.card G:ℤ)^2 * a) • J := by
  let f := Int.castRingHom E
  apply (show Injective f.mapMatrix from Matrix.map_injective Int.cast_injective)
  rw [map_mul,map_mul,transpose_map,map_recover,map_smul,map_mul,map_pow,
     map_natCast,map_natCast]
  refine similitude B (fun g ↦ ?_) _ _ ha
  rw [act,← transpose_map,← map_mul,← map_mul,h]

end Fourier
end BUFM.PoleProof
end


end


-- PencilMultiplier
section


/-! Symplectic multipliers from character sums at split Frobenius and at infinity. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Matrix Finset
variable {E : Type u} {R S : Type*} [CommRing R] [CommRing S] [Field E]
  {W I : Type v} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {G : Type w} [CommGroup G] [Fintype G]

namespace Fourier

def transposeAverage (A : G → Matrix W W R) (X : Matrix W W R) :=
  ∑ g, (A g)ᵀ * X * A g⁻¹

theorem transposeAverage_map (f : R →+* S) (A : G → Matrix W W R) (X : Matrix W W R) :
    f.mapMatrix (transposeAverage A X) =
      transposeAverage (fun g ↦ f.mapMatrix (A g)) (f.mapMatrix X) := by
  simp only [transposeAverage,map_sum,map_mul,transpose_map]

variable {c : I → G →* E}

theorem symmetric_average {A : G → Matrix W W E} (B : Table A c) (X : Matrix W W E) :
    (transposeAverage A X)ᵀ = transposeAverage A X := by
  apply B.decongr
  have hs : B.Uᵀ * transposeAverage A X * B.U =
      ∑ g, spectrumAt c g * (B.Uᵀ * X * B.U) * spectrumAt c g⁻¹ := by
    rw [transposeAverage,Matrix.mul_sum,Matrix.sum_mul]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←Matrix.transpose_mul,B.eigen,Matrix.transpose_mul,
      Matrix.diagonal_transpose,Matrix.mul_assoc _ (A g⁻¹),B.eigen]
    simp only [Matrix.mul_assoc,spectrumAt]
  have ee : (B.Uᵀ * transposeAverage A X * B.U)ᵀ = B.Uᵀ * transposeAverage A X * B.U := by
    rw [hs,diagonal_average B.sep,Matrix.transpose_sum]
    exact sum_congr rfl (fun g _ ↦ by simp only [Matrix.transpose_smul,spectrumAt,Matrix.diagonal_transpose])
  rwa [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,←Matrix.mul_assoc] at ee

variable [CharZero E] {A : G → Matrix W W ℤ} (B : Table (act E A) c) {n : ℕ}
include B

theorem symmetric_mod (X : Matrix W W (ZMod n)) :
    (transposeAverage (act (ZMod n) A) X)ᵀ = transposeAverage (act (ZMod n) A) X := by
  choose f hf using fun i j ↦ ZMod.intCast_surjective (X i j)
  let Y := Matrix.of f
  have h : X = (Int.castRingHom (ZMod n)).mapMatrix Y := Matrix.ext fun i j ↦ (hf i j).symm
  have hi : (transposeAverage A Y)ᵀ = transposeAverage A Y := by
    apply (show Injective (Int.castRingHom E).mapMatrix from Matrix.map_injective Int.cast_injective)
    rw [transpose_map,transposeAverage_map]
    exact symmetric_average B _
  have e := congrArg (Int.castRingHom (ZMod n)).mapMatrix hi
  rw [transpose_map,transposeAverage_map] at e
  rw [h]
  exact e

theorem anti_mod (J : Matrix W W ℤ) (h : ∀ g, (A g)ᵀ * J * A g = J)
    (hj : Jᵀ = -J) (hG : IsUnit (Fintype.card G : ZMod n))
    {C : Matrix W W (ZMod n)} (hC : C * C = 1)
    (hc : ∀ g, C * act (ZMod n) A g = act (ZMod n) A g⁻¹ * C) :
    Cᵀ * (Int.castRingHom (ZMod n)).mapMatrix J * C = -(Int.castRingHom (ZMod n)).mapMatrix J := by
  let f := Int.castRingHom (ZMod n)
  let X := f.mapMatrix J * C
  have e (g : G) : (act (ZMod n) A g)ᵀ * X * act (ZMod n) A g⁻¹ = X := by
    rw [show X = f.mapMatrix J * C from rfl,Matrix.mul_assoc,
      Matrix.mul_assoc (f.mapMatrix J),hc,inv_inv,←Matrix.mul_assoc (f.mapMatrix J),
      ←Matrix.mul_assoc,←Matrix.mul_assoc,act,←transpose_map,←map_mul,←map_mul,h]
  have hsym := symmetric_mod B X
  simp only [transposeAverage,e,sum_const,card_univ,← Nat.cast_smul_eq_nsmul (R:=ZMod n),
    Matrix.transpose_smul] at hsym
  have ht := hG.smul_left_cancel.mp hsym
  unfold X at ht
  rw [Matrix.transpose_mul,←transpose_map,hj,map_neg,Matrix.mul_neg] at ht
  have hv := congrArg Neg.neg ht
  rw [neg_neg] at hv
  rw [hv,Matrix.neg_mul,Matrix.mul_assoc,hC,Matrix.mul_one]

theorem similitude_mod (J : Matrix W W ℤ) (h : ∀ g, (A g)ᵀ * J * A g = J)
    (hG : IsUnit (Fintype.card G : ZMod n)) (hA : ∀ g, A g * A g⁻¹ = 1)
    (t : G → ℤ) (a : ℕ)
    (ha : ∀ i j, (∀ g, c i g * c j g = 1) →
      coeff (fun g ↦ (t g:E)) (c i) * coeff (fun g ↦ (t g:E)) (c j) =
        (Fintype.card G:E)^2 * a)
    {X : Matrix W W (ZMod n)} (hc : ∀ g, Commute X (act (ZMod n) A g))
    (ht : ∀ g, (X * act (ZMod n) A g).trace = (t g : ZMod n)) :
    Xᵀ * (Int.castRingHom (ZMod n)).mapMatrix J * X =
       (a:ZMod n) • (Int.castRingHom (ZMod n)).mapMatrix J := by
  have e := congrArg (Int.castRingHom (ZMod n)).mapMatrix (recover_sim B J h t a ha)
  rw [map_mul,map_mul,transpose_map,map_smul,map_mul,map_pow,map_natCast,map_natCast,
    recover_mod B hA hc t ht,Matrix.transpose_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,← sq,MulAction.mul_smul] at e
  exact (hG.pow 2).smul_left_cancel.mp e

end Fourier
end BUFM.PoleProof
end


end


-- PencilInverse
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Matrix Finset
variable {E : Type u} {R S : Type*} [CommRing R] [CommRing S] [Field E]
  {W I : Type v} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {G : Type w} [CommGroup G] [Fintype G]

namespace Fourier

variable [CharZero E] {U : Type*} [Fintype U] {c : U → G →* E}

theorem dual_sum (hi : Injective c) (hd : Fintype.card U = Fintype.card G) (g h : G) :
    (∑ i, c i g⁻¹ * c i h) = if g = h then (Fintype.card G:E) else 0 := by
  let A : Matrix U G E := of fun i x ↦ c i x
  let B : Matrix G U E := of fun x i ↦ c i x⁻¹
  let d := (Fintype.card G:E)
  have hz : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hAB : A * B = d • (1:Matrix U U E) := by
    ext i j
    simp only [A,B,Matrix.mul_apply,Matrix.of_apply,orthogonal hi,
      Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero]
    rfl
  have hBA : B * A = d • (1:Matrix G G E) := by
    have hr : (d⁻¹ • A) * B = 1 := by
      rw [Matrix.smul_mul,hAB,inv_smul_smul₀ hz]
    rw [Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hd),Matrix.mul_smul] at hr
    simpa only [smul_inv_smul₀ hz] using congrArg (d • ·) hr
  change (B * A) g h = _
  rw [hBA,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  simp [d]

theorem inversion (hi : Injective c) (hd : Fintype.card U = Fintype.card G)
    (t : G → E) (g : G) :
    (∑ i, coeff t (c i) * c i g) = (Fintype.card G:E) * t g := by
  simp only [coeff,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← Finset.mul_sum,dual_sum hi hd,mul_ite,mul_zero]
  simp [mul_comm]

theorem trace_recovered {A : G → Matrix W W E}
    (j : I → U) (hj : Injective j) (B : Table A (c ∘ j))
    (hi : Injective c) (hd : Fintype.card U = Fintype.card G)
    (t : G → E) (ht : ∀ i ∉ Set.range j, coeff t (c i) = 0) (g : G) :
    (recover A t * A g).trace = (Fintype.card G:E) * t g := by
  rw [B.trace,Matrix.mul_assoc B.L,B.recovered,←Matrix.mul_assoc B.L B.U,B.lu,Matrix.one_mul,
    ←inversion hi hd]
  simp only [spectrumAt,Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal,Matrix.diagonal_apply_eq]
  exact Fintype.sum_of_injective j hj _ _ (fun i h ↦ by rw [ht i h,zero_mul]) (fun _ ↦ rfl)

end Fourier
end BUFM.PoleProof
end


end


-- PencilGauss
section






/-! Unnormalised products of inverse twists of the middle-dimensional Fermat trace. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Finset BUFM.Dwork.Fermat
namespace Fermat

variable {J G : Type u} [Fintype J] [Nonempty J] [CommGroup G] [Fintype G]
    {m : ℕ} [NeZero m] {F E Ω : Type u} [Field F] [Field E] [Field Ω]
    [Fintype F] [IsAlgClosed E] [CharZero Ω]
    {β : rootsOfUnity m E →* Ω}

def twisted (q : ℕ) (e : G ≃ (J → rootsOfUnity m E)) (a : ℤ) (g : G) : ℤ :=
  a - (Nat.card (FixedLine q (e g)) : ℤ)

theorem gauss_coeff (f : F →+* E) (d : m ∣ Fintype.card F - 1)
    (e : G ≃ (J → rootsOfUnity m E)) (hβ : Injective β) {s : J → ZMod m}
    (hn : ∀ i, s i ≠ 0) (hs : ∑ i, s i = 0) {ψ : AddChar F Ω} (hψ : ψ.IsPrimitive)
    {w : G →* Ω} (hw : ∀ g, w g⁻¹ = weight (fun b ↦ twist β b) s (e g)) (a : ℤ) :
    (Fintype.card F:Ω) * Fourier.coeff (fun g ↦ (twisted (Fintype.card F) e a g:Ω)) w =
      -(Fintype.card G:Ω) * ((-1:Ω)^Fintype.card J * ∏ i, gauss (orbit f d β) ψ (s i)) := by
  have hc := orbit_distinct f d hβ
  have hX := orbit_agree f d β
  let M : ZMod m → rootsOfUnity m E → Ω := fun b ↦ twist β b
  have hz : ∀ i, ∑ z, M (s i) z = 0 := fun i ↦ cancellation hc hX (hn i)
  let t : (J → rootsOfUnity m E) → ℕ := fun z ↦ Nat.card (FixedLine (Fintype.card F) z)
  have hproj : projected M s t = jacobi (fun i ↦ orbit f d β (s i)) /
      (Fintype.card F - 1) := projected_eq hz (fun i y ↦ hX _ y) (projective_count f d)
  have hG : (Fintype.card G:Ω) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have htw : Fourier.coeff (fun g ↦ (twisted (Fintype.card F) e a g:Ω)) w =
      -(Fintype.card G:Ω) * projected M s t := by
    have he : (∑ g, (twisted (Fintype.card F) e a g:Ω) * w g⁻¹) =
        ∑ z, weight M s z * ((a:Ω) - t z) := by
      refine Fintype.sum_equiv e _ _ fun g ↦ ?_
      rw [hw,mul_comm,twisted,Int.cast_sub,Int.cast_natCast]
    rw [Fourier.coeff,he,projected,←Fintype.card_congr e,neg_mul,mul_div_cancel₀ _ hG]
    simp only [mul_sub,sum_sub_distrib,←sum_mul,weight_sum hz,zero_mul,zero_sub]
  rw [htw,hproj,signed_product hc hn hs hψ,← mul_assoc ((-1:Ω)^Fintype.card J),
    ←mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  ring


theorem opposite_weight (s : J → ZMod m) (z : J → rootsOfUnity m E) :
    weight (fun b ↦ twist β b) s z * weight (fun b ↦ twist β b) (-s) z = 1 := by
  rw [weight,weight,←prod_mul_distrib]
  refine prod_eq_one fun i _ ↦ ?_
  rw [Pi.neg_apply,←twist_add,add_neg_cancel]
  change β ((z i)^(0:ZMod m).val) = 1
  rw [ZMod.val_zero,pow_zero,map_one]

theorem product_coeff [IsAlgClosed Ω] (ho : Odd m) (hm : 2 ≤ m) (hj : Fintype.card J = m)
    (f : F →+* E) (d : m ∣ Fintype.card F - 1)
    (e : G ≃ (J → rootsOfUnity m E)) (hβ : Injective β) {s : J → ZMod m}
    (hn : ∀ i, s i ≠ 0) (hs : ∑ i, s i = 0)
    {w w' : G →* Ω} (hw : ∀ g, w g⁻¹ = weight (fun b ↦ twist β b) s (e g))
    (hw' : ∀ g, w g * w' g = 1) (a : ℤ) :
    Fourier.coeff (fun g ↦ (twisted (Fintype.card F) e a g:Ω)) w *
      Fourier.coeff (fun g ↦ (twisted (Fintype.card F) e a g:Ω)) w' =
      (Fintype.card G:Ω)^2 * (Fintype.card F)^(m-2) := by
  obtain ⟨ψ,hψ⟩ := exists_primitive F Ω
  have hw₁ : ∀ g, w' g⁻¹ = weight (fun b ↦ twist β b) (-s) (e g) := by
    intro g
    apply mul_left_cancel₀ (show w g⁻¹ ≠ 0 from (isUnit_iff_ne_zero.mp (Group.isUnit _ |>.map w)))
    rw [hw',hw,opposite_weight]
  have H := gauss_coeff f d e hβ hn hs hψ hw a
  have H' := gauss_coeff f d e hβ (fun i ↦ neg_ne_zero.mpr (hn i))
    (by rw [sum_neg_distrib,hs,neg_zero]) hψ hw₁ a
  have hmul : (∏ i,gauss (orbit f d β) ψ (s i)) *
      (∏ i,gauss (orbit f d β) ψ (-(s i))) = (Fintype.card F:Ω)^m := by
    rw [←prod_mul_distrib]
    simp only [Pi.neg_apply,opposite (orbit_distinct f d hβ) ho hψ _ (hn _),prod_const,card_univ,hj]
  have hq : (Fintype.card F:Ω) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have he : (Fintype.card F:Ω)^m = (Fintype.card F:Ω)^2 * (Fintype.card F:Ω)^(m-2) := by
    rw [←pow_add,Nat.add_sub_of_le hm]
  apply mul_left_cancel₀ (pow_ne_zero 2 hq)
  rw [sq,mul_mul_mul_comm,H,H',mul_mul_mul_comm,neg_mul_neg,
    mul_mul_mul_comm ((-1:Ω)^Fintype.card J),hmul,←mul_pow,neg_mul_neg,one_mul,one_pow,one_mul,
    he]
  ring

end Fermat
end BUFM.PoleProof
end


end


-- PencilScalar
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Matrix Finset
variable {E : Type u} {R S : Type*} [CommRing R] [CommRing S] [Field E]
  {W I : Type v} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {G : Type w} [CommGroup G] [Fintype G]

namespace Fourier

variable {A : G → Matrix W W ℤ} [CharZero E] {c : I → G →* E}
    (B : Table (act E A) c)

include B in
theorem average_ring (X : Matrix W W R) :
    averaging (act R A) X = recover (act R A) (fun g ↦ (X * act R A g).trace) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp [averaging,recover]
  | h_add X Y hX hY =>
    simp only [averaging,recover,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add,
      add_smul,Finset.sum_add_distrib] at *
    rw [hX,hY]
  | h_std_basis i j x =>
    have h := congrArg (Int.castRingHom R).mapMatrix
      (average_integral B (Matrix.stdBasisMatrix i j 1))
    rw [map_average,map_recover] at h
    simp only [map_trace,map_mul] at h
    have e : stdBasisMatrix i j x =
        x • (Int.castRingHom R).mapMatrix (Matrix.stdBasisMatrix i j 1) := by
      rw [RingHom.mapMatrix_apply,map_stdBasisMatrix,smul_stdBasisMatrix,map_one,smul_eq_mul,mul_one]
    rw [e]
    simp only [averaging,recover,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,
      smul_assoc,← Finset.smul_sum,act] at *
    exact congrArg (x • ·) h

def reconstruct (hG : IsUnit (Fintype.card G:R)) (A : G → Matrix W W ℤ) (t : G → ℤ) :
    Matrix W W R :=
  (↑hG.unit⁻¹:R) • (Int.castRingHom R).mapMatrix (recover A t)

theorem rescale (hG : IsUnit (Fintype.card G:R)) (A : G → Matrix W W ℤ) (t : G → ℤ) :
    (Fintype.card G:R) • reconstruct hG A t = (Int.castRingHom R).mapMatrix (recover A t) := by
  rw [reconstruct,smul_smul,hG.mul_val_inv,one_smul]

theorem map_reconstruct (hG : IsUnit (Fintype.card G:R)) (hG' : IsUnit (Fintype.card G:S))
    (f : R →+* S) (A : G → Matrix W W ℤ) (t : G → ℤ) :
    f.mapMatrix (reconstruct hG A t) = reconstruct hG' A t := by
  apply hG'.smul_left_cancel.mp
  rw [rescale,← map_natCast f (Fintype.card G),← map_smul,rescale,
    ←RingHom.comp_apply,RingHom.mapMatrix_comp]
  congr 2
  exact Subsingleton.elim _ _

theorem commutes (hG : IsUnit (Fintype.card G:R)) (t : G → ℤ)
    (hA : ∀ g h, Commute (A g) (A h)) (g : G) :
    Commute (reconstruct hG A t) (act R A g) := by
  show _ * _ = _ * _
  rw [reconstruct,act,Matrix.smul_mul,Matrix.mul_smul,← map_mul,← map_mul]
  have e : recover A t * A g = A g * recover A t := by
    rw [recover,Matrix.sum_mul,Matrix.mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [Matrix.smul_mul,Matrix.mul_smul,(hA _ _).eq]
  rw [e]

include B in
theorem reconstruct_eq (hG : IsUnit (Fintype.card G:R)) (hA : ∀ g, A g * A g⁻¹ = 1)
    (t : G → ℤ) {X : Matrix W W R}
    (hc : ∀ g, Commute X (act R A g))
    (ht : ∀ g, (X * act R A g).trace = (t g:R)) :
    reconstruct hG A t = X := by
  apply hG.smul_left_cancel.mp
  have e := average_ring B X
  simp_rw [ht] at e
  rw [rescale,map_recover]
  refine e.symm.trans ?_
  have inv (g : G) : act R A g * act R A g⁻¹ = 1 := by
    rw [act,act,←map_mul,hA,map_one]
  have fixed (g : G) : act R A g * X * act R A g⁻¹ = X := by
    rw [← (hc g).eq,Matrix.mul_assoc,inv,Matrix.mul_one]
  simp only [averaging,fixed,sum_const,card_univ,Nat.cast_smul_eq_nsmul]

end Fourier
end BUFM.PoleProof
end


end


-- PencilScalarTests
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Matrix Finset
variable {E : Type u} {R S : Type*} [CommRing R] [CommRing S] [Field E]
  {W I : Type v} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {G : Type w} [CommGroup G] [Fintype G]

namespace Fourier

variable {A : G → Matrix W W ℤ} [CharZero E] {U : Type*} [Fintype U] {c : U → G →* E}

theorem reconstruct_trace (hG : IsUnit (Fintype.card G:R))
    (j : I → U) (hj : Injective j) (B : Table (act E A) (c ∘ j))
    (hi : Injective c) (hd : Fintype.card U = Fintype.card G)
    (t : G → ℤ) (ht : ∀ i ∉ Set.range j, coeff (fun g ↦ (t g:E)) (c i) = 0) (g : G) :
    (reconstruct hG A t * act R A g).trace = (t g:R) := by
  have H : (recover A t * A g).trace = (Fintype.card G:ℤ) * t g := by
    apply (show Injective (Int.castRingHom E) from Int.cast_injective)
    rw [map_trace,map_mul,map_recover,map_mul,map_natCast]
    exact trace_recovered j hj B hi hd _ ht g
  rw [reconstruct,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,act,
    ←map_mul,←map_trace,H,map_mul,map_natCast,←mul_assoc,hG.val_inv_mul,one_mul]
  rfl

theorem reconstruct_sim (hG : IsUnit (Fintype.card G:R))
    {c : I → G →* E} (B : Table (act E A) c)
    (J : Matrix W W ℤ) (h : ∀ g, (A g)ᵀ * J * A g = J)
    (t : G → ℤ) (a : ℕ)
    (ha : ∀ i j, (∀ g, c i g * c j g = 1) →
      coeff (fun g ↦ (t g:E)) (c i) * coeff (fun g ↦ (t g:E)) (c j) =
        (Fintype.card G:E)^2 * a) :
    (reconstruct hG A t)ᵀ * (Int.castRingHom R).mapMatrix J * reconstruct hG A t =
      (a:R) • (Int.castRingHom R).mapMatrix J := by
  have e := congrArg (Int.castRingHom R).mapMatrix (recover_sim B J h t a ha)
  rw [map_mul,map_mul,transpose_map,map_smul,map_mul,map_pow,map_natCast,map_natCast,
    ←rescale hG,Matrix.transpose_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,← sq,MulAction.mul_smul] at e
  exact (hG.pow 2).smul_left_cancel.mp e

theorem isUnit_of_sim {X J : Matrix W W R} {a : R} (ha : IsUnit a) (hj : IsUnit J)
    (h : Xᵀ * J * X = a • J) : IsUnit X := by
  apply Matrix.isUnit_of_left_inverse
    (B:=(↑ha.unit⁻¹ : R) • ((↑hj.unit⁻¹ : Matrix W W R) * (Xᵀ * J)))
  rw [Matrix.smul_mul,Matrix.mul_assoc _ (Xᵀ * J),h,Matrix.mul_smul,
    smul_smul,ha.val_inv_mul,hj.val_inv_mul,one_smul]

end Fourier
end BUFM.PoleProof
end


end


-- PencilAvoidance
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Matrix Finset
variable {E : Type u} {R S : Type*} [CommRing R] [CommRing S] [Field E]
  {W I : Type v} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {G : Type w} [CommGroup G] [Fintype G]

namespace Fourier

variable [CharZero E] {D : Type*} [AddCommGroup D]

theorem avoidance (f : I → D →+ E) (h : ∀ i, ∃ x, f i x ≠ 0) :
    ∃ x, ∀ i, f i x ≠ 0 := by
  suffices ∀ t : Finset I, ∃ x, ∀ i ∈ t, f i x ≠ 0 by
    simpa only [mem_univ,forall_true_left] using this univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := h i
    let bad (j : I) : Set ℕ := {n | f j (x + n • y) = 0}
    have hfin (j : {j // j ∈ insert i t}) : (bad j.val).Finite := by
      apply Set.Subsingleton.finite
      intro a ha b hb
      change f j.val _ = 0 at ha hb
      simp only [map_add,map_nsmul,nsmul_eq_mul] at ha hb
      by_cases h₀ : f j.val y = 0
      · rw [h₀,mul_zero,add_zero] at ha
        rcases mem_insert.mp j.prop with he|he
        · rw [he] at h₀
          exact (hy h₀).elim
        exact (hx _ he ha).elim
      have he := mul_right_cancel₀ h₀ (add_left_cancel (ha.trans hb.symm))
      exact_mod_cast he
    have hne : ∃ a, a ∉ ⋃ j : {j // j ∈ insert i t}, bad j.val := by
      by_contra! hw
      exact Set.infinite_univ ((Set.finite_iUnion hfin).subset (fun a _ ↦ hw a))
    obtain ⟨a,ha⟩ := hne
    exact ⟨x+a • y,fun j hj hz ↦ ha (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hz⟩)⟩

def spectral (B : G → Matrix W W E) (χ : G →* E) : Matrix W W E :=
  ∑ g, χ g⁻¹ • B g

theorem trace_spectral (B : G → Matrix W W E) (Y : Matrix W W E) (χ : G →* E) :
    (Y * spectral B χ).trace = coeff (fun g ↦ (Y * B g).trace) χ := by
  simp only [spectral,Matrix.mul_sum,Matrix.trace_sum,Matrix.mul_smul,Matrix.trace_smul,
    coeff,smul_eq_mul,mul_comm]

def intertwine (A B : G → Matrix W W R) (X : Matrix W W R) : Matrix W W R :=
  ∑ g, B g * X * A g⁻¹

theorem intertwines {A B : G → Matrix W W R} (ha : ∀ g h, A (g * h) = A g * A h)
    (hb : ∀ g h, B (g * h) = B g * B h) (X : Matrix W W R) (g : G) :
    B g * intertwine A B X = intertwine A B X * A g := by
  simp only [intertwine,Matrix.mul_sum,Matrix.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x ↦ ?_
  change B g * (B x * X * A x⁻¹) = B (g * x) * X * A (g * x)⁻¹ * A g
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←hb,Matrix.mul_assoc _ (A _),←ha,_root_.mul_inv_rev,
    inv_mul_cancel_right]

theorem map_intertwine (A B : G → Matrix W W R) (X : Matrix W W R) (φ : R →+* S) :
    φ.mapMatrix (intertwine A B X) =
      intertwine (fun g ↦ φ.mapMatrix (A g)) (fun g ↦ φ.mapMatrix (B g)) (φ.mapMatrix X) := by
  simp only [intertwine,map_sum,map_mul]

end Fourier
end BUFM.PoleProof
end


end


-- PencilFrequency
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Finset BUFM.Dwork.Fermat
namespace Fermat
variable {J F Ω : Type u} [Fintype J] [Field F] [Fintype F] [Field Ω] [CharZero Ω]
    {m : ℕ} [NeZero m] {s : J → ZMod m}
    {χ : AddChar (ZMod m) (MulChar F Ω)}

def kernel (χ : AddChar (ZMod m) (MulChar F Ω)) (b : ZMod m) (x : F) : Ω :=
  if b = 0 then 1 else χ b x

def balanced (χ : AddChar (ZMod m) (MulChar F Ω)) (s : J → ZMod m) :=
  ∑ x : J → F, if ∑ i, x i = 0 then ∏ i, kernel χ (s i) (x i) else 0

theorem frequencies (χ : AddChar (ZMod m) (MulChar F Ω)) (s : J → ZMod m)
    {ψ : AddChar F Ω} (hψ : ψ.IsPrimitive) :
    (∑ a : F, ∏ i, ∑ y : F, kernel χ (s i) y * ψ (a*y)) =
      Fintype.card F * balanced χ s := by
  have h (a : F) : (∏ i, ∑ y : F, kernel χ (s i) y * ψ (a*y)) =
      ∑ x : J → F, (∏ i, kernel χ (s i) (x i)) * ψ (a * ∑ i, x i) := by
    rw [Fintype.prod_sum (κ:=fun _ ↦ F)]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [prod_mul_distrib,Finset.mul_sum,sum_to_prod]
  simp_rw [h]
  rw [sum_comm,balanced,Finset.mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [←Finset.mul_sum,AddChar.sum_mulShift _ hψ]
  split <;> simp [mul_comm]

theorem at_zero_coordinate [IsAlgClosed Ω] (hc : Injective χ) (i : J) (hi : s i = 0) :
    Fintype.card F * balanced χ s =
      if s = 0 then (Fintype.card F : Ω)^Fintype.card J else 0 := by
  obtain ⟨ψ,hψ⟩ := exists_primitive F Ω
  rw [← frequencies χ s hψ,sum_eq_single_of_mem (0:F) (mem_univ _)]
  · simp only [zero_mul,ψ.map_zero_eq_one,mul_one]
    split
    · next he => simp [he,kernel]
    next hn =>
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
      change s j ≠ 0 at hj
      apply Finset.prod_eq_zero (mem_univ j)
      simp only [kernel,if_neg hj]
      exact MulChar.sum_eq_zero_of_ne_one (character_nontrivial hc hj)
  intro a _ ha
  refine prod_eq_zero (mem_univ i) ?_
  simp only [hi,kernel,if_true,one_mul,mul_comm a]
  rw [AddChar.sum_mulShift _ hψ,if_neg ha,Nat.cast_zero]

theorem nonzero_sum (hc : Injective χ) (hn : ∀ i, s i ≠ 0)
    (hs : ∑ i, s i ≠ 0) : balanced χ s = 0 := by
  by_contra h
  apply hs
  apply hc
  rw [χ.map_zero_eq_one]
  apply MulChar.ext
  intro u
  rw [MulChar.one_apply_coe]
  apply mul_right_cancel₀ h
  rw [one_mul,balanced,Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.piCongrRight (fun _ : J ↦ Equiv.mulLeft₀ (u:F) u.ne_zero)) _ _ fun x ↦ ?_
  simp only [Equiv.piCongrRight_apply,Pi.map,Equiv.mulLeft₀_apply,kernel,if_neg (hn _),←Finset.mul_sum]
  rw [mul_eq_zero,or_iff_right u.ne_zero]
  split
  · rw [sum_to_prod,eval_product,←prod_mul_distrib]
    exact prod_congr rfl fun _ _ ↦ (map_mul _ _ _).symm
  · rw [mul_zero]

end Fermat
end BUFM.PoleProof
end


end


-- PencilNonvanishing
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Matrix Finset
variable {E : Type u} {R S : Type*} [CommRing R] [CommRing S] [Field E]
  {W I : Type v} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {G : Type w} [CommGroup G] [Fintype G]

namespace Fourier

variable [CharZero E] {A B : G → Matrix W W E} {c : I → G →* E}
    (T : Table A c)
include T

theorem column_intertwine (B : G → Matrix W W E) (X : Matrix W W E) (i : I) (j : W) :
    (intertwine A B X * T.U) j i = (spectral B (c i) * X * T.U) j i := by
  simp only [intertwine,spectral,Matrix.sum_mul,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Matrix.mul_assoc _ (A _),T.eigen,←Matrix.mul_assoc,Matrix.mul_diagonal,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem column_witness (i : I) : ∃ j, T.U j i ≠ 0 := by
  by_contra! h
  have e := congrArg (fun M : Matrix I I E ↦ M i i) T.lu
  simp [Matrix.mul_apply,h] at e

theorem simultaneous (φ : R →+* E) (B : G → Matrix W W E) (hs : ∀ i, spectral B (c i) ≠ 0) :
    ∃ X : Matrix W W R, ∃ k : I → W, ∀ i,
      (intertwine A B (φ.mapMatrix X) * T.U) (k i) i ≠ 0 := by
  have h : ∀ i, ∃ j k, spectral B (c i) j k ≠ 0 := by
    intro i
    by_contra! h
    exact hs i (Matrix.ext h)
  choose j k hk using h
  choose a ha using column_witness T
  let U (i : I) : Matrix W W R →+ E := {
    toFun := fun X ↦ (spectral B (c i) * φ.mapMatrix X * T.U) (j i) i
    map_zero' := by simp
    map_add' := by intro X Y; simp only [map_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply] }
  have hn : ∀ i, ∃ X, U i X ≠ 0 := by
    intro i
    refine ⟨Matrix.stdBasisMatrix (k i) (a i) 1,?_⟩
    change (spectral B (c i) * φ.mapMatrix (stdBasisMatrix (k i) (a i) 1) * T.U) (j i) i ≠ 0
    rw [RingHom.mapMatrix_apply,map_stdBasisMatrix,map_one]
    simp [Matrix.mul_apply,stdBasisMatrix,ite_and,hk i,ha i]
  obtain ⟨X,hX⟩ := avoidance U hn
  exact ⟨X,j,fun i ↦ by rw [column_intertwine]; exact hX i⟩

theorem spectral_acts {S : Matrix W W E} (hs : ∀ g, B g * S = S * A g)
    (i j : I) (k : W) :
    (spectral B (c i) * S * T.U) k j = (S * T.U) k j *
      (if j = i then (Fintype.card G:E) else 0) := by
  rw [←orthogonal T.sep,Finset.mul_sum,spectral,Matrix.sum_mul,Matrix.sum_mul,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Matrix.smul_mul,Matrix.smul_mul,hs,Matrix.mul_assoc,T.eigen,
    ←Matrix.mul_assoc,Matrix.smul_apply,Matrix.mul_diagonal,smul_eq_mul,mul_comm,mul_assoc]

theorem isUnit_intertwiner {S : Matrix W W E} (hs : ∀ g, B g * S = S * A g)
    (k : I → W) (hk : ∀ i, (S * T.U) (k i) i ≠ 0) :
    IsUnit S := by
  let L : Matrix I W E := of fun i j ↦ spectral B (c i) (k i) j
  let d : I → E := fun i ↦ (S * T.U) (k i) i * Fintype.card G
  have hd (i : I) : d i ≠ 0 := mul_ne_zero (hk i) (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have e : L * S * T.U = diagonal d := by
    ext i j
    change (spectral B (c i) * S * T.U) (k i) j = _
    rw [spectral_acts T hs,Matrix.diagonal_apply]
    by_cases h : i = j
    · subst j
      simp [d]
    simp [h,Ne.symm h]
  have eq : diagonal (fun i ↦ (d i)⁻¹) * L * S * T.U = 1 := by
    rw [Matrix.mul_assoc _ L S,Matrix.mul_assoc _ (L * S),e,diagonal_mul_diagonal]
    simp [hd]
  have v := congrArg (fun M : Matrix I I E ↦ T.U * M * T.L) eq
  dsimp only at v
  rw [Matrix.mul_one,T.ul,Matrix.mul_assoc _ _ T.L,Matrix.mul_assoc _ T.U T.L,T.ul,
    Matrix.mul_one,←Matrix.mul_assoc T.U] at v
  exact Matrix.isUnit_of_left_inverse v

end Fourier
end BUFM.PoleProof
end


end


-- PencilCommon
section




set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Matrix Finset
variable {E : Type u} {R S : Type*} [CommRing R] [CommRing S] [Field E]
  {W I : Type v} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {G : Type w} [CommGroup G] [Fintype G]

namespace Fourier

variable {A : G → Matrix W W ℤ} {c : I → G →* E}

theorem map_act (φ : R →+* S) (A : G → Matrix W W ℤ) (g : G) :
    φ.mapMatrix (act R A g) = act S A g := by
  rw [act,act,←RingHom.comp_apply,RingHom.mapMatrix_comp]
  congr 2
  exact Subsingleton.elim _ _

def Table.lift {Ω : Type*} [Field Ω] (T : Table (act E A) c) (φ : E →+* Ω) :
    Table (act Ω A) (fun i ↦ φ.toMonoidHom.comp (c i)) where
  U := T.U.map φ
  L := T.L.map φ
  ul := by rw [← Matrix.map_mul,T.ul,Matrix.map_one _ (map_zero φ) (map_one φ)]
  lu := by rw [← Matrix.map_mul,T.lu,Matrix.map_one _ (map_zero φ) (map_one φ)]
  eigen g := by
    rw [← map_act φ,RingHom.mapMatrix_apply,← Matrix.map_mul,T.eigen,Matrix.map_mul,
      Matrix.diagonal_map (map_zero φ)]
    rfl
  sep := by
    intro i j h
    exact T.sep (MonoidHom.ext fun g ↦ φ.injective (DFunLike.congr_fun h g))

open scoped TensorProduct
theorem common (E : Type u) (k : Type w) [Field E] [Field k] [CharZero k] [CharZero E] :
    ∃ Ω : Type (max u w), ∃ _ : Field Ω, ∃ _ : CharZero Ω, Nonempty (E →+* Ω) ∧ Nonempty (k →+* Ω) := by
  let T := E ⊗[ℚ] k
  haveI : Nontrivial T := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain ℚ E k
      (algebraMap ℚ E).injective (algebraMap ℚ k).injective
  obtain ⟨P,hP⟩ := Ideal.exists_maximal T
  letI := Ideal.Quotient.field P
  let φ : E →+* T ⧸ P := (Ideal.Quotient.mk P).comp Algebra.TensorProduct.includeLeftRingHom
  let ψ : k →+* T ⧸ P := (Ideal.Quotient.mk P).comp Algebra.TensorProduct.includeRight.toRingHom
  refine ⟨T ⧸ P,inferInstance,?_,⟨φ⟩,⟨ψ⟩⟩
  exact ⟨fun a b h ↦ Nat.cast_injective (R:=E) (φ.injective (by rw [map_natCast,map_natCast,h]))⟩

end Fourier
end BUFM.PoleProof
end


end


-- PencilConjugacy
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open Matrix Finset
variable {E : Type u} {R S : Type*} [CommRing R] [CommRing S] [Field E]
  {W I : Type v} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {G : Type w} [CommGroup G] [Fintype G]

namespace Fourier

variable [CharZero E] {A B : G → Matrix W W E} {c : I → G →* E}
    (T : Table A c)
include T in
theorem trace_nonzero (ha : ∀ g, A g * A g⁻¹ = 1)
    {X : Matrix W W E} (hx : IsUnit X) (hc : ∀ g, Commute X (A g)) (i : I) :
    coeff (fun g ↦ (X * A g).trace) (c i) ≠ 0 := by
  let t : G → E := fun g ↦ (X * A g).trace
  have h : recover A t = (Fintype.card G:E) • X := by
    have fixed (g : G) : A g * X * A g⁻¹ = X := by
      rw [← (hc g).eq,Matrix.mul_assoc,ha,Matrix.mul_one]
    rw [show recover A t = averaging A X from (T.average X).symm]
    simp only [averaging,fixed,sum_const,card_univ,Nat.cast_smul_eq_nsmul]
  have e := T.recovered t
  rw [h,Matrix.smul_mul] at e
  have f := congrArg (fun M ↦ (↑hx.unit⁻¹ : Matrix W W E) * M) e
  dsimp only at f
  rw [Matrix.mul_smul,←Matrix.mul_assoc,hx.val_inv_mul,Matrix.one_mul,←Matrix.mul_assoc] at f
  intro hz
  change coeff t (c i) = 0 at hz
  obtain ⟨j,hj⟩ := column_witness T i
  have v := congrArg (fun M : Matrix W I E ↦ M j i) f
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,hz,mul_zero] at v
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') hj v

include T in
theorem support_transfer (ha : ∀ g, A g * A g⁻¹ = 1)
    {X Y : Matrix W W E} (hx : IsUnit X) (hc : ∀ g, Commute X (A g))
    (ht : ∀ g, (Y * B g).trace = (X * A g).trace) (i : I) : spectral B (c i) ≠ 0 := by
  intro hh
  apply trace_nonzero T ha hx hc i
  simp only [← ht,←trace_spectral,hh,Matrix.mul_zero,Matrix.trace_zero]

variable {k : Type*} [Field k] [CharZero k]
  {A₀ : G →* Matrix W W ℤ} {B₀ : G → Matrix W W k} {X Y : Matrix W W k}

theorem conjugacy_over (φ : k →+* E) (T : Table (act E A₀) c)
    (hb : ∀ g h, B₀ (g * h) = B₀ g * B₀ h)
    (hx : IsUnit X) (hc : ∀ g, Commute X (act k A₀ g))
    (ht : ∀ g, (Y * B₀ g).trace = (X * act k A₀ g).trace) :
    ∃ S : Matrix W W k, IsUnit S ∧ ∀ g, B₀ g * S = S * act k A₀ g := by
  let B : G → Matrix W W E := fun g ↦ φ.mapMatrix (B₀ g)
  have ha₁ (g : G) : act E A₀ g * act E A₀ g⁻¹ = 1 := by
    rw [act,act,←map_mul,←map_mul,mul_inv_cancel,map_one,map_one]
  have ha₂ (g h : G) : act k A₀ (g*h) = act k A₀ g * act k A₀ h := by
    rw [act,act,act,map_mul,map_mul]
  have hc' (g : G) : Commute (φ.mapMatrix X) (act E A₀ g) := by
    rw [←map_act φ]
    exact (hc g).map _
  have ht' (g : G) : (φ.mapMatrix Y * B g).trace = (φ.mapMatrix X * act E A₀ g).trace := by
    have e := congrArg φ (ht g)
    rw [map_trace,map_trace,map_mul,map_mul,map_act] at e
    exact e
  have hs := support_transfer T ha₁ (hx.map φ.mapMatrix) hc' ht'
  obtain ⟨M,j,hj⟩ := simultaneous T φ B hs
  let S := intertwine (act k A₀) B₀ M
  have he : ∀ g, B₀ g * S = S * act k A₀ g := intertwines ha₂ hb M
  have he' (g : G) : B g * φ.mapMatrix S = φ.mapMatrix S * act E A₀ g := by
    rw [←map_act φ,←map_mul,he,map_mul]
  have ej : ∀ i, (φ.mapMatrix S * T.U) (j i) i ≠ 0 := by
    simp only [S,map_intertwine,map_act]
    exact hj
  have hu := isUnit_intertwiner T he' j ej
  refine ⟨S,?_,he⟩
  rw [Matrix.isUnit_iff_isUnit_det,←RingHom.map_det,isUnit_iff_ne_zero,map_ne_zero_iff φ φ.injective] at hu
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu)

theorem conjugacy (T : Table (act E A₀) c)
    (hb : ∀ g h, B₀ (g * h) = B₀ g * B₀ h)
    (hx : IsUnit X) (hc : ∀ g, Commute X (act k A₀ g))
    (ht : ∀ g, (Y * B₀ g).trace = (X * act k A₀ g).trace) :
    ∃ S : Matrix W W k, IsUnit S ∧ ∀ g, B₀ g * S = S * act k A₀ g := by
  obtain ⟨Ω,h₁,h₂,⟨f⟩,⟨g⟩⟩ := common E k
  exact conjugacy_over g (T.lift f) hb hx hc ht

theorem complete_conjugacy (T : Table (act E A₀) c)
    (hb : ∀ g h, B₀ (g * h) = B₀ g * B₀ h)
    (hx : IsUnit X) (hc : ∀ g, Commute X (act k A₀ g))
    (hy : ∀ g, Commute Y (B₀ g)) (t : G → ℤ)
    (ht : ∀ g, (X * act k A₀ g).trace = (t g:k))
    (ht' : ∀ g, (Y * B₀ g).trace = (t g:k)) :
    ∃ S : Matrix W W k, IsUnit S ∧ Y * S = S * X ∧ ∀ g, B₀ g * S = S * act k A₀ g := by
  obtain ⟨S,hu,he⟩ := conjugacy T hb hx hc (fun g ↦ (ht' g).trans (ht g).symm)
  let V := (↑hu.unit⁻¹ : Matrix W W k)
  have hv : S * V = 1 := hu.mul_val_inv
  have hV (g : G) : V * B₀ g = act k A₀ g * V := by
    rw [←Matrix.one_mul (act k A₀ g),←show V * S = 1 from hu.val_inv_mul,
      Matrix.mul_assoc V S,←he,←Matrix.mul_assoc V _ S,Matrix.mul_assoc _ S V,hv,Matrix.mul_one]
  have hG : IsUnit (Fintype.card G : k) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have hA (g : G) : A₀ g * A₀ g⁻¹ = 1 := by rw [←map_mul,mul_inv_cancel,map_one]
  have h₁ := reconstruct_eq T hG hA t hc ht
  have h₂ : V * Y * S = X := by
    refine Eq.trans (reconstruct_eq T hG hA t ?_ ?_).symm h₁
    · intro g
      show _ * _ = _ * _
      rw [Matrix.mul_assoc _ S,←he,←Matrix.mul_assoc,Matrix.mul_assoc V Y,
        (hy g).eq,←Matrix.mul_assoc V (B₀ g),hV]
      simp only [Matrix.mul_assoc]
    intro g
    rw [Matrix.mul_assoc _ S,←he,Matrix.mul_assoc V Y,Matrix.trace_mul_comm V,
      Matrix.mul_assoc Y,Matrix.mul_assoc (B₀ g),hv,Matrix.mul_one,ht']
  exact ⟨S,hu,by rw [←h₂,←Matrix.mul_assoc,←Matrix.mul_assoc,hv,Matrix.one_mul],he⟩

end Fourier
end BUFM.PoleProof
end


end


-- RedUContraction
section

/-! # Inverting a polynomial congruent to the identity in an adically complete ring -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open IsLocalRing
variable {R : Type u} [CommRing R] {p : ℕ}

open Polynomial

theorem solve_complete (I : Ideal R) [IsAdicComplete I R] (t : R) (ht : t ∈ I)
    (f : R[X]) (b : R) : ∃ x, x + t * f.eval x = b := by
  let F := fun x ↦ b - t * f.eval x
  have hF (n : ℕ) (a c : R) (h : a ≡ c [SMOD I^n]) :
      F a ≡ F c [SMOD I^(n+1)] := by
    rw [SModEq.sub_mem,pow_succ']
    change b - t * f.eval a - (b - t * f.eval c) ∈ _
    rw [sub_sub_sub_cancel_left,←mul_sub]
    exact Ideal.mul_mem_mul ht (SModEq.sub_mem.mp (h.symm.eval f))
  let u := fun n : ℕ ↦ Nat.rec (motive:=fun _ ↦ R) b (fun _ y ↦ F y) n
  have hu (n : ℕ) : u (n+1) = F (u n) := rfl
  have step (n : ℕ) : u n ≡ u (n+1) [SMOD I^n] := by
    induction n with
    | zero => rw [pow_zero,Ideal.one_eq_top,SModEq.sub_mem];exact Submodule.mem_top
    | succ n ih => exact hF n _ _ ih
  have hc (m n : ℕ) (h : m ≤ n) : u m ≡ u n [SMOD (I^m • ⊤ : Ideal R)] := by
    rw [←Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one]
    induction n,h using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      apply ih.trans
      exact SModEq.sub_mem.mpr (Ideal.pow_le_pow_right hn (SModEq.sub_mem.mp (step n)))
  obtain ⟨x,hx⟩ := IsPrecomplete.prec' u (hc _ _)
  have he (m : ℕ) : u m ≡ x [SMOD I^m] := by
    specialize hx m
    rwa [←Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one] at hx
  have h : F x - x = 0 := by
    apply IsHausdorff.haus' (I:=I)
    intro n
    rw [←Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one,SModEq.zero]
    have h' : F x ≡ x [SMOD I^(n+1)] := (hF n _ _ (he n).symm).trans (he (n+1))
    exact Ideal.pow_le_pow_right (Nat.le_succ n) (SModEq.sub_mem.mp h')
  exact ⟨x,(sub_eq_iff_eq_add.mp (sub_eq_zero.mp h)).symm⟩

end BUFM.PositiveBG.ProPresentation
end

end


-- DualPrincipal
section


/-! # Deep units in a complete local domain -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation.Deep
open scoped Classical
open IsLocalRing Polynomial
universe u
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 160000
variable {R : Type u} [CommRing R] {p : ℕ}

theorem expansion (s : R) (n : ℕ) :
    ∃ f : R[X], ∀ x : R,
      (1+s*x)^n = 1 + n*(s*x) + (s*x)^2 * f.eval x := by
  induction n with
  | zero =>
    refine ⟨0,fun x ↦ ?_⟩
    simp
  | succ n ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨C (n:R) + P * (1 + C s * X),fun x ↦ ?_⟩
    rw [pow_succ,hP,Nat.cast_succ]
    simp only [eval_add,eval_C,eval_mul,eval_X,eval_one]
    ring

variable [IsDomain R] [CharZero R] [IsLocalRing R]

theorem pow_near (hp : (p:R) ∈ maximalIdeal R) :
    ∃ f : R[X], ∀ x : R,
      (1 + (p:R)^2 * x)^p = 1 + (p:R)^3 * (x + (p:R) * x^2 * f.eval x) := by
  obtain ⟨P,hP⟩ := expansion ((p:R)^2) p
  refine ⟨P,fun x ↦ ?_⟩
  rw [hP]
  ring

theorem near_rigid (hp : (p:R) ∈ maximalIdeal R) (hn : p ≠ 0)
    (x : R) (h : (1 + (p:R)^2 * x)^p = 1) : x = 0 := by
  obtain ⟨P,hP⟩ := pow_near hp
  rw [hP,add_eq_left] at h
  have ha : (p:R)^3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hn)
  have hz := (mul_eq_zero.mp h).resolve_left ha
  have hb : 1 + (p:R) * (x * P.eval x) ≠ 0 := by
    intro he
    have hh := congrArg (residue R) he
    rw [map_add,map_one,map_mul,(residue_eq_zero_iff _).mpr hp,zero_mul,add_zero,map_zero] at hh
    exact one_ne_zero hh
  exact (mul_eq_zero.mp (show x * (1 + (p:R) * (x * P.eval x)) = 0 by
    convert hz using 1
    ring)).resolve_right hb

theorem power_near (x : R) : (p:R)^3 ∣ (1 + (p:R)^2 * x)^p - 1 := by
  obtain ⟨P,hP⟩ := expansion ((p:R)^2) p
  refine ⟨x + (p:R) * x^2 * P.eval x,?_⟩
  rw [hP]
  ring

variable [IsAdicComplete (maximalIdeal R) R]
theorem lift_near (hp : (p:R) ∈ maximalIdeal R) (b : R) :
    ∃ x : R, (1 + (p:R)^2*x)^p = 1 + (p:R)^3*b := by
  obtain ⟨P,hP⟩ := pow_near hp
  obtain ⟨x,hx⟩ := solve_complete (maximalIdeal R) p hp (X^2 * P) b
  simp only [eval_mul,eval_pow,eval_X] at hx
  refine ⟨x,?_⟩
  rw [hP,mul_assoc (p:R) (x^2),hx]

end BUFM.PositiveBG.ProPresentation.Deep
end

end


-- DualRoot
section



/-! # The finite-level kernel of the power map -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation.Deep
open scoped Classical
open IsLocalRing
universe u
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 160000
variable {R : Type u} [CommRing R] {p : ℕ}

def red (R : Type u) [CommRing R] (p j : ℕ) : Rˣ →* (R ⧸ Ideal.span {(p:R)^j})ˣ :=
  Units.map (Ideal.Quotient.mk (Ideal.span {(p:R)^j})).toMonoidHom

theorem red_eq (j : ℕ) {x y : Rˣ} :
    red R p j x = red R p j y ↔ (p:R)^j ∣ x.val - y.val := by
  rw [←Ideal.mem_span_singleton,←Ideal.Quotient.eq]
  exact ⟨fun h ↦ congrArg Units.val h,fun h ↦ Units.ext h⟩

theorem red_one (j : ℕ) {x : Rˣ} :
    red R p j x = 1 ↔ ∃ a : R, x.val = 1 + (p:R)^j*a := by
  rw [←map_one (red R p j),red_eq,Units.val_one]
  exact exists_congr fun a ↦ by rw [sub_eq_iff_eq_add,add_comm]

variable [IsLocalRing R]
def near (hp : (p:R) ∈ maximalIdeal R) (x : R) : Rˣ :=
  ((residue_ne_zero_iff_isUnit (1 + (p:R)^2*x)).mp
    (by rw [map_add,map_one,map_mul,map_pow,(residue_eq_zero_iff _).mpr hp,zero_pow (by decide),
      zero_mul,add_zero]; exact one_ne_zero)).unit

theorem near_val (hp : (p:R) ∈ maximalIdeal R) (x : R) :
    (near hp x).val = 1 + (p:R)^2*x := rfl

theorem near_two (hp : (p:R) ∈ maximalIdeal R) (x : R) : red R p 2 (near hp x) = 1 :=
  (red_one 2).mpr ⟨x,rfl⟩

variable [IsDomain R] [CharZero R]

theorem near_three (hp : (p:R) ∈ maximalIdeal R) (x : R) : red R p 3 ((near hp x)^p) = 1 := by
  rw [←map_one (red R p 3),red_eq,Units.val_one,Units.val_pow_eq_pow_val,near_val]
  exact power_near x

theorem red_near (hp : (p:R) ∈ maximalIdeal R) (hn : p ≠ 0) (x y : R) :
    red R p 3 (near hp x) = red R p 3 (near hp y) ↔
    Ideal.Quotient.mk (Ideal.span {(p:R)}) x = Ideal.Quotient.mk (Ideal.span {(p:R)}) y := by
  rw [red_eq,near_val,near_val,add_sub_add_left_eq_sub,←mul_sub,
    Ideal.Quotient.eq,Ideal.mem_span_singleton,pow_succ]
  exact mul_dvd_mul_iff_left (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn))

theorem red_inj (hp : (p:R) ∈ maximalIdeal R) (hn : p ≠ 0)
    (u v : rootsOfUnity p R) (h : red R p 2 u.val = red R p 2 v.val) : u = v := by
  have he : red R p 2 (u.val/v.val) = 1 := by rw [map_div,h,div_self']
  obtain ⟨x,hx⟩ := (red_one 2).mp he
  have hpow : (1 + (p:R)^2*x)^p = 1 := by
    rw [←hx,←Units.val_pow_eq_pow_val,div_pow,(mem_rootsOfUnity _ _).mp u.prop,
      (mem_rootsOfUnity _ _).mp v.prop,div_self',Units.val_one]
  rw [near_rigid hp hn x hpow,mul_zero,add_zero] at hx
  exact Subtype.ext (div_eq_one.mp (Units.ext hx))

theorem red_pair (hp : (p:R) ∈ maximalIdeal R) (hn : p ≠ 0)
    (u v : rootsOfUnity p R) (x y : R)
    (h : red R p 3 (u.val * near hp x) = red R p 3 (v.val * near hp y)) :
    u = v ∧ Ideal.Quotient.mk (Ideal.span {(p:R)}) x =
      Ideal.Quotient.mk (Ideal.span {(p:R)}) y := by
  have h₂ : red R p 2 (u.val * near hp x) = red R p 2 (v.val * near hp y) :=
    (red_eq 2).mpr ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans ((red_eq 3).mp h))
  rw [map_mul,map_mul,near_two,near_two,mul_one,mul_one] at h₂
  have huv := red_inj hp hn u v h₂
  subst v
  rw [map_mul,map_mul,mul_right_inj] at h
  exact ⟨rfl,(red_near hp hn _ _).mp h⟩

variable [IsAdicComplete (maximalIdeal R) R]
theorem red_power (hp : (p:R) ∈ maximalIdeal R) {x : Rˣ} (h : red R p 3 x = 1) :
    ∃ y : R, x = near hp y ^ p := by
  obtain ⟨b,hb⟩ := (red_one 3).mp h
  obtain ⟨y,hy⟩ := lift_near hp b
  exact ⟨y,Units.ext (by rw [Units.val_pow_eq_pow_val,near_val,hy,hb])⟩

theorem red_complete (hp : (p:R) ∈ maximalIdeal R) {x : Rˣ} (h : red R p 3 (x^p) = 1) :
    ∃ u : rootsOfUnity p R, ∃ y : R, x = u.val * near hp y := by
  obtain ⟨y,hy⟩ := red_power hp h
  exact ⟨⟨x / near hp y,(mem_rootsOfUnity _ _).mpr (by rw [div_pow,hy,div_self'])⟩,
    y,(div_mul_cancel _ _).symm⟩

end BUFM.PositiveBG.ProPresentation.Deep
end

end


-- DualIndex
section

/-! # Computing the unit index on a finite quotient -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation.Deep
open scoped Classical
open IsLocalRing
universe u v
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 160000

abbrev power (p : ℕ) (G : Type u) [CommGroup G] : G →* G := powMonoidHom p

theorem index_pow {G : Type u} {L : Type v} [CommGroup G] [CommGroup L] (p : ℕ)
    (f : G →* L) (h : Function.Surjective f) (hk : f.ker ≤ (power p G).range) :
    (power p G).range.index = (power p L).range.index := by
  rw [←Subgroup.index_map_eq _ h hk]
  have hm : (power p G).range.map f = (power p L).range := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨f y,(map_pow f y p).symm⟩
    rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := h y
    exact ⟨z^p,⟨z,rfl⟩,map_pow _ _ _⟩
  rw [hm]

theorem index_ker (p : ℕ) (G : Type u) [CommGroup G] [Finite G] :
    (power p G).range.index = Nat.card (power p G).ker := by
  let f := power p G
  have hi := f.ker.card_mul_index
  rw [Subgroup.index_ker] at hi
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=f.range))
    (f.range.index_mul_card.trans hi.symm)

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R] [CharZero R]
    [IsAdicComplete (maximalIdeal R) R] {p : ℕ}

theorem red_count (hp : (p:R) ∈ maximalIdeal R) (hn : p ≠ 0) :
    Nat.card (power p (red R p 3).range).ker =
    Nat.card (rootsOfUnity p R) * Nat.card (R ⧸ Ideal.span {(p:R)}) := by
  let f := red R p 3
  let I := Ideal.span {(p:R)}
  choose s hs using (Ideal.Quotient.mk_surjective (I:=I))
  let e : rootsOfUnity p R × (R ⧸ I) → (power p f.range).ker := fun t ↦
    ⟨f.rangeRestrict (t.1.val * near hp (s t.2)),by
      apply Subtype.ext
      change f (t.1.val * near hp (s t.2)) ^ p = 1
      rw [←map_pow,mul_pow,(mem_rootsOfUnity _ _).mp t.1.prop,one_mul]
      exact near_three _ _⟩
  have hi : Function.Injective e := by
    rintro ⟨u,x⟩ ⟨v,y⟩ h
    have he : f (u.val * near hp (s x)) = f (v.val * near hp (s y)) :=
      congrArg (fun z ↦ z.val.val) h
    obtain ⟨hu,hx⟩ := red_pair hp hn u v (s x) (s y) he
    exact Prod.ext hu ((hs x).symm.trans (hx.trans (hs y)))
  have ho : Function.Surjective e := by
    rintro ⟨⟨_,⟨x,rfl⟩⟩,hx⟩
    have hz : red R p 3 (x^p) = 1 := by
      rw [map_pow]
      exact congrArg Subtype.val (show (power p f.range) (f.rangeRestrict x) = 1 from hx)
    obtain ⟨u,y,rfl⟩ := red_complete hp hz
    refine ⟨(u,Ideal.Quotient.mk I y),Subtype.ext (Subtype.ext ?_)⟩
    change f (u.val * near hp (s (Ideal.Quotient.mk I y))) = f (u.val * near hp y)
    rw [map_mul,map_mul,mul_right_inj]
    exact (red_near hp hn _ _).mpr (hs _)
  rw [←Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective e ⟨hi,ho⟩)).symm

theorem units_index (hp : (p:R) ∈ maximalIdeal R) (hn : p ≠ 0)
    [Finite (R ⧸ Ideal.span {(p:R)^3})] :
    (power p Rˣ).range.index = Nat.card (rootsOfUnity p R) * Nat.card (R ⧸ Ideal.span {(p:R)}) := by
  let f := red R p 3
  have hk : f.rangeRestrict.ker ≤ (power p Rˣ).range := by
    intro x hx
    have he : f x = 1 := congrArg Subtype.val (show f.rangeRestrict x = 1 from hx)
    obtain ⟨y,hy⟩ := red_power hp he
    exact ⟨near hp y,hy.symm⟩
  rw [index_pow p f.rangeRestrict f.rangeRestrict_surjective hk,index_ker,red_count hp hn]

end BUFM.PositiveBG.ProPresentation.Deep
end

end


-- DyadSets
section











set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
variable {G : Type u} [Group G] {a b c g x y z : G}

abbrev cen (a : G) := Subgroup.centralizer ({a} : Set G)

theorem mem_cen : b ∈ cen a ↔ a*b = b*a := by simp [cen,Subgroup.mem_centralizer_iff]

def TransitiveCommute (G : Type u) [Group G] : Prop :=
  ∀ {a b : G}, a ≠ 1 → b ≠ 1 → b ∈ cen a → cen b = cen a

def club (a : G) : Set G :=
  {y | y ≠ 1 ∧ ∃ r : G, r⁻¹ * y * r ∈ cen a}

theorem inside (hx : x ≠ 1) (e : x ∈ cen a) : x ∈ club a :=
  ⟨hx,1,by simpa using e⟩

theorem center (ha : a ≠ 1) : a ∈ club a := inside ha (mem_cen.mpr rfl)

theorem conj_cen (g : G) : g*b*g⁻¹ ∈ cen (g*a*g⁻¹) ↔ b ∈ cen a := by
  rw [mem_cen,mem_cen,show g*a*g⁻¹*(g*b*g⁻¹) = g*(a*b)*g⁻¹ by group,
    show g*b*g⁻¹*(g*a*g⁻¹) = g*(b*a)*g⁻¹ by group,mul_left_inj,mul_right_inj]

theorem inv_conj_cen (g : G) : g⁻¹*b*g ∈ cen a ↔ b ∈ cen (g*a*g⁻¹) := by
  rw [← conj_cen g]
  congr 1
  group

theorem club_conj (g : G) : club (g*a*g⁻¹) = club a := by
  ext y
  exact ⟨fun ⟨h,r,e⟩ ↦ ⟨h,r*g,by
    rw [show (r*g)⁻¹*y*(r*g) = g⁻¹*(r⁻¹*y*r)*g by group]
    exact (inv_conj_cen g).mpr e⟩,fun ⟨h,r,e⟩ ↦ ⟨h,r*g⁻¹,by
      rw [← inv_conj_cen,show g⁻¹*((r*g⁻¹)⁻¹*y*(r*g⁻¹))*g = r⁻¹*y*r by group]
      exact e⟩⟩

theorem conj_ne (g : G) (ha : a ≠ 1) : g*a*g⁻¹ ≠ 1 := by
  intro e
  exact ha (mul_left_cancel (a:=g) (by rw [mul_one,← mul_inv_eq_one]; exact e))

theorem TransitiveCommute.same (h : TransitiveCommute G) (ha : a ≠ 1) (hx : x ∈ club a) :
    club x = club a := by
  obtain ⟨hx,r,e⟩ := hx
  have t := h (conj_ne r ha) hx ((inv_conj_cen r).mp e)
  rw [← club_conj (a:=a) r]
  simp only [club,t]

theorem TransitiveCommute.disjoint (h : TransitiveCommute G) (ha : a ≠ 1) (hb : b ≠ 1)
    (x : b ∉ club a) : Disjoint (club a) (club b) := by
  apply Set.disjoint_left.mpr
  intro y hy h'
  apply x
  rw [← h.same ha hy,h.same hb h']
  exact center hb

theorem TransitiveCommute.normalizes (h : TransitiveCommute G) (ha : a ≠ 1)
    (hx : x ≠ 1) (mem : x ∈ cen a) (mem' : g*x*g⁻¹ ∈ cen a) :
    g ∈ (cen a).normalizer := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro u
  conv_lhs => rw [← h ha hx mem]
  conv_rhs => rw [← h ha (conj_ne _ hx) mem']
  exact (conj_cen _).symm

variable [Finite G]

theorem TransitiveCommute.club_card (h : TransitiveCommute G) (ha : a ≠ 1) :
    (club a).ncard * Nat.card ((cen a).normalizer) =
      Nat.card G * (Nat.card (cen a) - 1) := by
  let C := (cen a : Set G) \ {1}
  choose r hr using fun y : club a ↦ y.property.2
  let f : club a × (cen a).normalizer → G × C := fun ⟨y,n⟩ ↦
    (r y*n,⟨(r y*n)⁻¹*y.val*(r y*n),by
      refine ⟨?_,?_⟩
      · rw [show (r y*n)⁻¹*y.val*(r y*n) = (n:G)⁻¹*((r y)⁻¹*y.val*r y)*((n:G)⁻¹)⁻¹ by group]
        exact (Subgroup.mem_normalizer_iff.mp ((cen a).normalizer.inv_mem n.property) _).mp (hr y)
      · change _ ≠ (1:G)
        simpa using conj_ne (r y*n)⁻¹ y.property.1⟩)
  have sur : Surjective f := by
    rintro ⟨g,x⟩
    let y : club a := ⟨g*x.val*g⁻¹,conj_ne _ x.property.2,
      g,by rw [show g⁻¹*(g*x.val*g⁻¹)*g = x.val by group]; exact x.property.1⟩
    have m : (r y)⁻¹*g ∈ (cen a).normalizer := by
      refine h.normalizes ha x.property.2 x.property.1 ?_
      rw [show (r y)⁻¹*g*x.val*((r y)⁻¹*g)⁻¹ = (r y)⁻¹*(g*x.val*g⁻¹)*r y by group]
      exact hr y
    refine ⟨(y,⟨_,m⟩),Prod.ext (show r y*((r y)⁻¹*g) = g by group) (Subtype.ext ?_)⟩
    change (r y*((r y)⁻¹*g))⁻¹*(g*x.val*g⁻¹)*(r y*((r y)⁻¹*g)) = x.val
    group
  have inj : Injective f := by
    rintro ⟨x,n⟩ ⟨y,m⟩ e
    have e₁ : r x*n = r y*m := congrArg Prod.fst e
    have e₂ : (r x*n)⁻¹*x.val*(r x*n) = (r y*m)⁻¹*y.val*(r y*m) :=
      congrArg (fun t ↦ t.2.val) e
    rw [e₁,mul_left_inj,mul_right_inj] at e₂
    obtain rfl := Subtype.ext e₂
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e₁))
  have c := Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  rw [Nat.card_prod,Nat.card_prod] at c
  have ec : Nat.card C = Nat.card (cen a) - 1 :=
    Set.ncard_diff_singleton_of_mem (cen a).one_mem
  rw [ec] at c
  exact c

end BUFM.Dwork.Pencils.Dyad
end


end
