import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.NumberField.Basic
import CoreBatch00105
import CoreBatch00260
import CoreBatch00327
import CoreBatch00293
import CoreBatch00357
import CoreBatch00304
import Positive.BorelLaws
import BUFM.SmallHull


-- Positive.OddIndexPrime
section


/-! # A cyclic quotient of even order with nontrivial complex conjugation -/
namespace BUFM.PositiveBG.SinglePlace.Induction

theorem odd_index_prime (B n : ℕ) (hn : 0 < n) (he : Even n) :
    ∃ q : ℕ, q.Prime ∧ B < q ∧ 2 < q ∧ ∃ b, Odd b ∧ q-1 = n*b := by
  haveI : NeZero (2*n) := ⟨by omega⟩
  have hc : IsUnit ((↑(n+1) : ZMod (2*n))) := by
    rw [ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.mul_right (Nat.coprime_two_right.mpr ?_)
      (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left n))
    obtain ⟨a,h⟩ := he
    exact ⟨a,by omega⟩
  obtain ⟨q,hq,hprime,h⟩ := Nat.forall_exists_prime_gt_and_eq_mod hc (B+n+2)
  have hd : 2*n ∣ q-(n+1) :=
    (Nat.modEq_iff_dvd' (by omega)).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp h.symm)
  obtain ⟨m,hm⟩ := hd
  refine ⟨q,hprime,by omega,by omega,2*m+1,⟨m,rfl⟩,?_⟩
  calc
    q-1 = n + 2*n*m := by omega
    _ = n*(2*m+1) := by ring

end BUFM.PositiveBG.SinglePlace.Induction

end


-- Positive.LargePrimeValue
section


/-! # Arbitrarily large prime divisors of values of a nonconstant integral polynomial -/
noncomputable section
namespace BUFM.PositiveBG
open Polynomial Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace CompletionPrime
variable {f : ℤ[X]} {p b : ℕ}

theorem large_factor (b : ℕ) {z : ℤ} (hz : z ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ b < p ∧ (p:ℤ) ∣ (↑(b+3).factorial * z + 1 : ℤ) := by
  have hn : 3 ≤ (b+3).factorial := le_trans (by omega) (Nat.self_le_factorial _)
  have hu : 3 ≤ ((↑(b+3).factorial : ℤ) * z).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_ofNat]
    exact hn.trans (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hz))
  have hw : (↑(b+3).factorial * z + 1 : ℤ).natAbs ≠ 1 := by omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hw
  have hd' := Int.natCast_dvd.mpr hd
  refine ⟨p,hp,?_,hd'⟩
  by_contra! he
  have hm := Int.ofNat_dvd.mpr (Nat.dvd_factorial hp.pos (show p ≤ b+3 by omega))
  have hc : (p:ℤ) ∣ (1:ℤ) := (dvd_add_right (dvd_mul_of_dvd_left hm z)).mp hd'
  exact hp.not_dvd_one (by exact_mod_cast hc)

theorem schur (hd : 0 < f.natDegree) (b : ℕ) :
    ∃ (p : ℕ) (x : ℤ), p.Prime ∧ b < p ∧ (p:ℤ) ∣ f.eval x := by
  by_cases hc : f.coeff 0 = 0
  · obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (b+1)
    exact ⟨p,0,hq,hp,by rw [← coeff_zero_eq_eval_zero,hc]; exact dvd_zero _⟩
  have hf : f.divX ≠ 0 := by
    intro he
    have h := congrArg Polynomial.natDegree (divX_eq_zero_iff.mp he)
    rw [natDegree_C] at h
    omega
  let y := f.coeff 0 * (↑(b+3).factorial : ℤ)
  have hy : y ≠ 0 := mul_ne_zero hc (by exact_mod_cast (Nat.factorial_pos (b+3)).ne')
  have ht : ∃ t : ℤ, y*t ∉ insert 0 {x | f.divX.IsRoot x} := by
    by_contra! he
    exact (Set.infinite_range_of_injective (mul_right_injective₀ hy))
      (((finite_setOf_isRoot hf).insert 0).subset (by rintro _ ⟨t,rfl⟩;exact he t))
  obtain ⟨t,ht⟩ := ht
  rw [Set.mem_insert_iff,not_or] at ht
  have h₁ : t ≠ 0 := fun h ↦ ht.1 (by rw [h,mul_zero])
  have h₂ : f.divX.eval (y*t) ≠ 0 := ht.2
  obtain ⟨p,hp,hb,he⟩ := large_factor b (mul_ne_zero h₁ h₂)
  refine ⟨p,y*t,hp,hb,?_⟩
  have hv := congrArg (eval (y*t)) (X_mul_divX_add f)
  rw [eval_add,eval_mul,eval_X,eval_C] at hv
  rw [← hv]
  convert dvd_mul_of_dvd_right he (f.coeff 0) using 1
  unfold y
  ring

end CompletionPrime
end BUFM.PositiveBG

end
end


-- Positive.SimplePrimeValue
section




/-! # Avoiding primes of inseparable reduction using a cleared Bezout identity -/
noncomputable section
namespace BUFM.PositiveBG
open Polynomial Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace CompletionPrime
variable {f : ℤ[X]} {p b : ℕ}

open scoped nonZeroDivisors
open IsLocalization

theorem bezout (h : (f.map (algebraMap ℤ ℚ)).Separable) :
    ∃ (d : ℤ) (u v : ℤ[X]), d ≠ 0 ∧ u * f + v * derivative f = C d := by
  obtain ⟨a,b,hab⟩ := h
  rw [derivative_map] at hab
  obtain ⟨⟨c,hc⟩,he⟩ := integerNormalization_map_to_map ℤ⁰ a
  obtain ⟨⟨d,hd⟩,hg⟩ := integerNormalization_map_to_map ℤ⁰ b
  rw [Algebra.smul_def,Polynomial.algebraMap_apply,Subtype.coe_mk] at he hg
  rw [mem_nonZeroDivisors_iff_ne_zero] at hc hd
  refine ⟨c*d,C d * integerNormalization ℤ⁰ a,C c * integerNormalization ℤ⁰ b,
    mul_ne_zero hc hd,?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective _ _) _
  simp only [Polynomial.map_add,Polynomial.map_mul,he,hg,map_C,RingHom.map_mul]
  calc
    _ = C (algebraMap ℤ ℚ c) * C (algebraMap ℤ ℚ d) *
      (a * f.map (algebraMap ℤ ℚ) + b * (derivative f).map (algebraMap ℤ ℚ)) := by ring
    _ = _ := by rw [hab,mul_one]

theorem large_simple (hd : 0 < f.natDegree) (hf : (f.map (algebraMap ℤ ℚ)).Separable)
    (b : ℕ) : ∃ (p : ℕ) (x : ℤ), p.Prime ∧ b < p ∧ (p:ℤ) ∣ f.eval x ∧
      ¬ (p:ℤ) ∣ (derivative f).eval x := by
  obtain ⟨d,u,v,hn,he⟩ := bezout hf
  obtain ⟨p,x,hp,hb,hx⟩ := schur hd (max b d.natAbs)
  refine ⟨p,x,hp,by omega,hx,fun hy ↦ ?_⟩
  have hy' : (p:ℤ) ∣ d := by
    have hm := congrArg (eval x) he
    rw [eval_add,eval_mul,eval_mul,eval_C] at hm
    rw [← hm]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)
  have hw := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hy')
  omega

end CompletionPrime
end BUFM.PositiveBG

end
end


-- Positive.SimpleRootAtPrime
section




/-! # A simple integral root in the completion at some arbitrarily large prime -/
noncomputable section
namespace BUFM.PositiveBG
open Polynomial Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace CompletionPrime
variable {f : ℤ[X]} {p b : ℕ}

open PadicInt
variable [Fact p.Prime] {x : ℤ}

theorem padic_nonunit (z : ℤ) :
    ¬ IsUnit (algebraMap ℤ ℤ_[p] z) ↔ (p:ℤ) ∣ z := by
  rw [← mem_nonunits_iff,← mem_maximalIdeal,← ker_toZMod,RingHom.mem_ker]
  change toZMod (z : ℤ_[p]) = 0 ↔ _
  rw [map_intCast,CharP.intCast_eq_zero_iff (ZMod p) p]

theorem root_completion (hx : (p:ℤ) ∣ f.eval x)
    (hy : ¬ (p:ℤ) ∣ (derivative f).eval x) :
    ∃ z : ℚ_[p], aeval z f = 0 := by
  let r := algebraMap ℤ ℤ_[p]
  have h : ‖(f.map r).eval (r x)‖ < ‖(derivative (f.map r)).eval (r x)‖^2 := by
    rw [derivative_map,eval_map,eval_map,eval₂_at_apply,eval₂_at_apply]
    have hu : IsUnit (r ((derivative f).eval x)) :=
      not_not.mp fun h ↦ hy ((padic_nonunit _).mp h)
    rw [PadicInt.isUnit_iff.mp hu,one_pow]
    exact PadicInt.not_isUnit_iff.mp ((padic_nonunit _).mpr hx)
  obtain ⟨z,hz,_⟩ := hensels_lemma h
  let i := IsScalarTower.toAlgHom ℤ ℤ_[p] ℚ_[p]
  rw [show r = algebraMap ℤ ℤ_[p] from rfl,eval_map_algebraMap] at hz
  exact ⟨i z,by rw [aeval_algHom_apply,hz,map_zero]⟩

omit [Fact p.Prime] in
theorem exists_root (hd : 0 < f.natDegree) (hf : (f.map (algebraMap ℤ ℚ)).Separable)
    (b : ℕ) : ∃ (p : ℕ) (_ : Fact p.Prime), b < p ∧ ∃ z : ℚ_[p], aeval z f = 0 := by
  obtain ⟨p,t,hp,ht,hx,hy⟩ := large_simple hd hf b
  haveI : Fact p.Prime := ⟨hp⟩
  exact ⟨p,inferInstance,ht,root_completion hx hy⟩

end CompletionPrime
end BUFM.PositiveBG

end
end


-- Positive.IntegralPrimitive
section




/-! # Integral primitive elements and embeddings into rational completions -/
noncomputable section
namespace BUFM.PositiveBG
open Polynomial Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace CompletionPrime
variable {f : ℤ[X]} {p b : ℕ}

open IntermediateField

theorem primitive_integral (K : Type u) [Field K] [NumberField K] :
    ∃ x : K, IsIntegral ℤ x ∧ ℚ⟮x⟯ = ⊤ := by
  obtain ⟨a,ha⟩ := Field.exists_primitive_element ℚ K
  have h : IsAlgebraic ℤ a := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
    (Algebra.IsAlgebraic.isAlgebraic a)
  obtain ⟨z,hz,he⟩ := h.exists_integral_multiple
  refine ⟨_,he,top_le_iff.mp ?_⟩
  rw [← ha,adjoin_simple_le_iff]
  have hi : (z : K) ≠ 0 := by exact_mod_cast hz
  have hm := (ℚ⟮z • a⟯).div_mem (mem_adjoin_simple_self ℚ _) ((ℚ⟮z • a⟯).intCast_mem z)
  rw [zsmul_eq_mul,mul_div_cancel_left₀ _ hi] at hm
  rwa [zsmul_eq_mul]

theorem prime_embedding (K : Type u) [Field K] [NumberField K] (b : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), b < p ∧ Nonempty (K →ₐ[ℚ] ℚ_[p]) := by
  obtain ⟨x,hx,h⟩ := primitive_integral K
  have he := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  have hs : ((minpoly ℤ x).map (algebraMap ℤ ℚ)).Separable := by
    rw [← he]
    exact Algebra.IsSeparable.isSeparable ℚ x
  obtain ⟨p,hp,hb,z,hz⟩ := exists_root (minpoly.natDegree_pos hx) hs b
  have hr : aeval z (minpoly ℚ x) = 0 := by rw [he,aeval_map_algebraMap,hz]
  let e := ((adjoinRootEquivAdjoin ℚ (α := x) hx.tower_top).trans
    (IntermediateField.equivOfEq h)).trans IntermediateField.topEquiv
  exact ⟨p,hp,hb,⟨(AdjoinRoot.liftHom _ z hr).comp e.symm.toAlgHom⟩⟩

end CompletionPrime
end BUFM.PositiveBG

end
end


-- Positive.OrderOfWeilCharacters
section


/-! # Changing the order of the characters without changing the Galois action -/
noncomputable section
namespace BUFM.Patch.Monodromy
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {H G F : Type u} {ι : Type w} [Group H] [Group G] [Fintype ι] [DecidableEq ι] [Field F]
    {r : H →* Matrix ι ι F} {χ : ι → H →* F}

namespace Expansion
variable {E : Expansion H F} {A : Type v} [Fintype A]
    {J : A → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {s : ∀ i, H →* Matrix (J i) (J i) F} {c : ∀ i, J i → H →* F}
set_option maxHeartbeats 2850000

def permuteFrame (V : GL ι F) (e : Equiv.Perm ι) : GL ι F where
  val := V.val.submatrix (Equiv.refl _) e
  inv := V.inv.submatrix e (Equiv.refl _)
  val_inv := by rw [submatrix_mul_equiv,V.val_inv,submatrix_one_equiv]
  inv_val := by rw [submatrix_mul_equiv,V.inv_val,submatrix_one_equiv]

theorem permute_diagonal (V : GL ι F) (e : Equiv.Perm ι) (v : ι → F) :
    (permuteFrame V e).val * diagonal (v ∘ e) * (permuteFrame V e).inv =
      V.val * diagonal v * V.inv := by
  rw [← submatrix_diagonal_equiv]
  unfold permuteFrame
  dsimp only
  rw [submatrix_mul_equiv,submatrix_mul_equiv]
  rfl

def Model.permute (D : Model E r χ) (e : Equiv.Perm ι) {ψ : ι → H →* F}
    (h : ∀ i g, ψ i g = χ (e i) g) : Model E r ψ where
  w := D.w
  N := D.N
  nil := D.nil
  twist := D.twist
  comparison := D.comparison
  ss := D.ss
  unip := D.unip
  frame := permuteFrame D.frame e
  parameter g := by
    rw [D.parameter,show (fun i ↦ ψ i g) = (fun i ↦ χ i g) ∘ e from funext fun i ↦ h i g]
    exact (permute_diagonal _ _ _).symm

end Expansion

end BUFM.Patch.Monodromy

end
end


-- Positive.CuspidalMonodromy
section



/-! # Assembly from cuspidal comparisons and the rank-one corrections -/
noncomputable section
namespace BUFM.Patch.Monodromy
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {H G F : Type u} {ι : Type w} [Group H] [Group G] [Fintype ι] [DecidableEq ι] [Field F]
    {r : H →* Matrix ι ι F} {χ : ι → H →* F}

namespace Expansion
variable {E : Expansion H F} {A : Type v} [Fintype A]
    {J : A → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {s : ∀ i, H →* Matrix (J i) (J i) F} {c : ∀ i, J i → H →* F}
set_option maxHeartbeats 2850000

open Isobaric
variable {κ : Type u} [Fintype κ] [DecidableEq κ] [TopologicalSpace G] [TopologicalSpace F]
    {π : H →* G} {ε : G →* Fˣ} {σ : G →* G}
    {D : Ranks κ} {P : D.Choices σ ε} {w₀ : H → Fˣ}
set_option maxHeartbeats 3600000

/-- Cuspidal compatibility is specified separately for each constituent,
with the correcting rank-one character and a common monodromy parameter. -/
structure Components (P : D.Choices σ ε) (π : H →* G) (w₀ : H → Fˣ)
    (x : ∀ i, Fin (D.a i) → H → F) where
  E : Expansion H F
  u : D.A → H → Fˣ
  z : ∀ i, Fin (D.a i) → H →* F
  input : ∀ i, Model E ((P i).s.comp π) (z i)
  value : ∀ i k g, z i k g = ((w₀ g)^(D.a i - 1) * u i g).val * x i k g
  character : ∀ i g, (P i).ψ (π g) =
    correcting (D.a i) (D.b i) (Fintype.card κ) (w₀ g) (u i g)

variable {x : ∀ i, Fin (D.a i) → H → F} (C : Components P π w₀ x)

def terms (D : Ranks κ) (x : ∀ i, Fin (D.a i) → H → F) (w₀ : H → Fˣ) (g : H) :=
  arrange D.e (fun i ↦ localString (D.b i) (w₀ g) (fun k ↦ x i k g))

def Components.chars (g : H) :=
  fun k ↦ arrange D.e (fun i ↦ shifted π ε (P i).ψ (C.z i)) k g

omit [DecidableEq κ] in
theorem Components.normal [Nonempty κ] (hc : ∀ g, ε (π g) = ((w₀ g)^2)⁻¹)
    (g : H) (k : κ) :
    C.chars g k = ((w₀ g)^(Fintype.card κ-1)).val * terms D x w₀ g k := by
  let i := (D.e k).1
  let b := (D.e k).2
  exact normalized (D.positive i) Fintype.card_pos hc (C.value i) (C.character i)
    (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm b).1 g

end Expansion

end BUFM.Patch.Monodromy

end
end


-- Positive.AssembleCuspidalData
section


/-! # Getting the parameter of the actual representation with arbitrary ordering -/
noncomputable section
namespace BUFM.Patch.Monodromy
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {H G F : Type u} {ι : Type w} [Group H] [Group G] [Fintype ι] [DecidableEq ι] [Field F]
    {r : H →* Matrix ι ι F} {χ : ι → H →* F}

namespace Expansion
variable {E : Expansion H F} {A : Type v} [Fintype A]
    {J : A → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {s : ∀ i, H →* Matrix (J i) (J i) F} {c : ∀ i, J i → H →* F}
set_option maxHeartbeats 2850000

open Isobaric
variable {κ : Type u} [Fintype κ] [DecidableEq κ] [TopologicalSpace G] [TopologicalSpace F]
    {π : H →* G} {ε : G →* Fˣ} {σ : G →* G}
    {D : Ranks κ} {P : D.Choices σ ε} {w₀ : H → Fˣ}
set_option maxHeartbeats 3600000

variable {x : ∀ i, Fin (D.a i) → H → F} (C : Components P π w₀ x)

def Components.full [Nonempty κ] (hc : ∀ g, ε (π g) = ((w₀ g)^2)⁻¹)
    {y : κ → H →* F} (e : Equiv.Perm κ)
    (h : ∀ k g, y k g = ((w₀ g)^(Fintype.card κ-1)).val * terms D x w₀ g (e k)) :
    Data ((D.packet P 1 1).comp π) (MonoidHom.id H) y := by
  rw [Ranks.packet,twist_one,base_one]
  let W := discreteModel π ε (fun i ↦ (P i).ψ) D.e C.input
  exact (W.permute e (ψ:=y) (fun k g ↦ (h k g).trans (C.normal hc g (e k)).symm)).data

end Expansion

end BUFM.Patch.Monodromy

end
end


-- Positive.CoordinatesAtP
section



/-! # Recovering Frobenius and inertia from the full system of inducing characters -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric
universe u v w
set_option maxHeartbeats 1200000

variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
set_option maxHeartbeats 3000000

variable [TopologicalSpace G] [TopologicalSpace F] {σ : G →* G} {ε : G →* Fˣ}
    {C : Ranks ι} {P : C.Choices σ ε} {π : H →* G}
    {T : Theory H I S F} {U : Type u} [CommGroup U] {v : U} {δ : I →* U}
    {x : ∀ i, Fin (C.a i) → U →* F} {w₀ : Fˣ} {Y : C.InfinityType S}
    {η : C.A → U → Fˣ}


open Patch.Monodromy.Expansion
variable (C x)
omit [DecidableEq ι] [Fintype ι] [TopologicalSpace F] in
theorem terms_at (w : U → Fˣ) (u : U) (i : C.A) (k : Fin (C.a i)) (j : Fin (C.b i)) :
    terms C (fun i l ↦ ⇑(x i l)) w u (C.index i k j) =
      localString (C.b i) (w u) (fun l ↦ x i l u) j k := by
  unfold terms arrange
  rw [Ranks.index,Equiv.apply_symm_apply]
  simp only [Isobaric.segment,Equiv.symm_apply_apply]

variable {C x} (Y x η v δ w₀)
omit [DecidableEq ι] [TopologicalSpace F]
theorem full_frob [Nonempty ι] (w : U → Fˣ) (hv : w v = w₀) (k : ι) :
    (assembled Y x η v δ w₀ k).frob = w₀.val^(Fintype.card ι - 1) *
      terms C (fun i l ↦ ⇑(x i l)) w v k := by
  obtain ⟨i,l,j,rfl⟩ := C.index_surjective k
  rw [assembled_at,frobenius,terms_at,hv,Units.val_pow_eq_pow_val]

theorem full_inertia (w : U → Fˣ) (hu : ∀ t, w (δ t) = 1) (k : ι) (t : I) :
    (assembled Y x η v δ w₀ k).inertia t =
      terms C (fun i l ↦ ⇑(x i l)) w (δ t) k := by
  obtain ⟨i,l,j,rfl⟩ := C.index_surjective k
  rw [assembled_at,inertia,terms_at,hu,localString,stringScalar,one_zpow,Units.val_one,one_smul]

end BUFM.Periods.LocalComparison

end
end


-- Positive.CuspidalComparisonAtP
section


/-! # The filtered Weil module of the full system before the final twist -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric
universe u v w
set_option maxHeartbeats 1200000

variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
set_option maxHeartbeats 3000000

variable [TopologicalSpace G] [TopologicalSpace F] {σ : G →* G} {ε : G →* Fˣ}
    {C : Ranks ι} {P : C.Choices σ ε} {π : H →* G}
    {T : Theory H I S F} {U : Type u} [CommGroup U] {v : U} {δ : I →* U}
    {x : ∀ i, Fin (C.a i) → U →* F} {w₀ : Fˣ} {Y : C.InfinityType S}
    {η : C.A → U → Fˣ}


open Patch.Monodromy.Expansion
variable {ν : Slope F q} {u : I →* H} {ε₀ : I → F}

theorem Inputs.periods [Nonempty ι]
    (h : Inputs T Y P π x η v δ w₀)
    (hT : T.comparison u ε₀ ν) (e : ι ≃ Fin (Fintype.card ι))
    {ψ : ι → U →* F} (w : U → Fˣ) (hv : w v = w₀)
    (hu : ∀ t, w (δ t) = 1) (σ : Equiv.Perm ι)
    (hp : ∀ i t, ψ i t = terms C (fun j l ↦ ⇑(x j l)) w t (σ i)) :
    SmoothPrincipal.FromWeil
      ⟨fun i ↦ w₀.val^(Fintype.card ι-1) * ψ (e.symm i) v,
        fun i t ↦ ψ (e.symm i) (δ t)⟩
      ((C.packet P 1 1).comp π) u ε₀ ν := by
  let b := σ.symm.trans e
  have hl := hT b _ _ (h.direct b) (consecutive _ _ _ _ _ _ b)
  have hf : (fun i ↦ w₀.val^(Fintype.card ι-1) * ψ (e.symm i) v) =
      fun i ↦ (assembled Y x η v δ w₀ (b.symm i)).frob := by
    funext i
    rw [hp]
    exact (full_frob (Y:=Y) (x:=x) (η:=η) (v:=v) (δ:=δ) (w₀:=w₀) w hv (σ (e.symm i))).symm
  have hi : (fun i t ↦ ψ (e.symm i) (δ t)) =
      fun i ↦ (assembled Y x η v δ w₀ (b.symm i)).inertia := by
    funext i t
    rw [hp]
    exact (full_inertia (Y:=Y) (x:=x) (η:=η) (v:=v) (δ:=δ) (w₀:=w₀) w hu (σ (e.symm i)) t).symm
  rw [hf,hi]
  exact hl

end BUFM.Periods.LocalComparison

end
end


-- Positive.OneSphericalConstituent
section



/-! # One spherical constituent for all the local copies -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000
open Control Control.Panel Adeles Jacquet Jacquet.UnitaryForm Jacquet.Series
variable {A Y F ι : Type u} [Field F] [Fintype ι] {w : Fˣ} {z : ι → F}
    {Q : Level A Y} {R : ℕ → Translates A} {s : Set (Y → F)} {y : Y → F} {j q : ℕ}
    {T : CompactPoints A} {U : Subgroup T.H} {M : Submodule F (A → F)}
    {a : T.AutomorphicPart M}
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 140000


namespace SphericalSite
variable (S : SphericalSite T ι q R)

def component (a : T.AutomorphicPart M) (w : Fˣ) (z : ι → F) : Prop :=
  ∃ D : Submodule F M, ∃ b : SimplePart (a.atPlace S.factor.incl) D,
    FixSpace (V:=↥D) (F:=F) (b.2.1.subaction.comp (S.P.hyp S.κ).subtype) ≠ ⊥ →
      Nonempty (PrincipalOccurrence (W:=↥D) S.d w (z ∘ S.e) b.2.1.subaction)

variable {S}
theorem component.realizes (h : S.component a w z) : S.realizes a w z := by
  obtain ⟨D,b,hb⟩ := h
  intro E c hE
  obtain ⟨f,hf,he⟩ := S.factor.factorMap.between (R:=a.whole) a.irreducible b c
  have hD : FixSpace (V:=↥D) (F:=F) (b.2.1.subaction.comp (S.P.hyp S.κ).subtype) ≠ ⊥ := by
    obtain ⟨x,hx,hn⟩ := (Submodule.ne_bot_iff _).mp hE
    obtain ⟨v,rfl⟩ := hf.2 x
    refine (Submodule.ne_bot_iff _).mpr ⟨v,fun g ↦ hf.1 ?_,fun hv ↦ ?_⟩
    · exact (he g.val v).trans (hx g)
    · exact hn (by rw [hv,map_zero])
  obtain ⟨B⟩ := hb hD
  exact ⟨B.quot f hf.2 he⟩

end SphericalSite

end BUFM.Isobaric.Chamber

end
end


-- Positive.OneSpecialConstituent
section



/-! # A single special constituent at the product of the places at p -/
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

variable {F : Type u} [Field F]

variable {D E : T.FreeOpen} {x y : A → F}

variable (j : ℂ ≃+* F)
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2600000

open Jacquet Jacquet.UnitaryForm
variable {M : Submodule F (A → F)} {a : T.AutomorphicPart M}

variable {C : Grid.{u}} [MulAction C.GroupAt A] {W : C.Shape}
    {c : T.Part C.GroupAt}
    [TopologicalSpace C.GroupAt] [IsTopologicalGroup C.GroupAt]
open scoped Classical

def SpecialConstituent (c : T.Part C.GroupAt) (a : T.AutomorphicPart M) :=
  ∃ D : Submodule F M, ∃ b : SimplePart (a.atPlace c.incl) D,
    ∃ η : C.UnitsAtAll →* F, Grid.UnramifiedTwist η ∧
      ∃ i : C.special F →ₗ[F] D, Function.Injective i ∧
        ∀ g x, i (Grid.onSpecial η g x) = b.2.1.subaction g (i x)

theorem SpecialConstituent.special (h : SpecialConstituent c a) : SpecialType c a := by
  obtain ⟨D,b,η,hu,i,hi,hg⟩ := h
  intro E hE
  obtain ⟨f,hf,he⟩ := c.factorMap.between (R:=a.whole) a.irreducible b hE
  refine ⟨η,hu,f.comp i,hf.1.comp hi,fun g x ↦ ?_⟩
  rw [LinearMap.comp_apply,hg,he,LinearMap.comp_apply]

end CompactPoints

end BUFM.Control.Adeles

end
end


-- Positive.FiniteCoversByTranslationsOfAPrincipalOpen
section



/-! # Finitely many translates of a nonempty principal open cover the group -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

def locus (H : Subgroup (GL ι k)) (p : Pol ι k) : Set H :=
  {x | plug x.val p ≠ 0}

def vanish (S : Set H) : Ideal (Pol ι k) where
  carrier := {p | ∀ x ∈ S, plug x.val p = 0}
  add_mem' := fun hp hq x hx ↦ by rw [map_add, hp x hx, hq x hx, add_zero]
  zero_mem' := fun _ _ ↦ map_zero _
  smul_mem' := fun _ _ hp x hx ↦ by rw [smul_eq_mul, map_mul, hp x hx, mul_zero]

theorem restrictVanish {S T : Set H} (h : S ⊆ T) : vanish T ≤ vanish S :=
  fun _ hp x hx ↦ hp x (h hx)

theorem locus_mul (p q : Pol ι k) : locus H (p*q) = locus H p ∩ locus H q := by
  ext x
  change plug x.val (p*q) ≠ 0 ↔ plug x.val p ≠ 0 ∧ plug x.val q ≠ 0
  rw [map_mul, mul_ne_zero_iff]

theorem translateCover {p : Pol ι k} (h : (locus H p).Nonempty) :
    ∃ F : Finset H, ∀ x : H, ∃ g ∈ F, g*x ∈ locus H p := by
  let Z := fun F : Finset H ↦ {x : H | ∀ g ∈ F, g*x ∉ locus H p}
  let T := {I : Ideal (Pol ι k) | ∃ F : Finset H, I = vanish (Z F)}
  obtain ⟨J,⟨F,rfl⟩,hmax⟩ := wellFounded_gt.has_min T ⟨_,∅,rfl⟩
  refine ⟨F,fun x ↦ ?_⟩
  by_contra! hx
  obtain ⟨c,hc⟩ := h
  let g := c*x⁻¹
  have hsub : Z (insert g F) ⊆ Z F :=
    fun _ hy a ha ↦ hy a (Finset.mem_insert_of_mem ha)
  have he := (restrictVanish hsub).eq_of_not_lt (hmax _ ⟨_,rfl⟩)
  obtain ⟨q,hq⟩ := ((morph_const g.val).mul morph_id).pull p
  have hq' : q ∈ vanish (Z F) := by
    rw [he]
    intro y hy
    rw [hq]
    exact not_ne_iff.mp (hy g (Finset.mem_insert_self _ _))
  have he' := hq' x hx
  rw [hq] at he'
  change plug (g*x).val p = 0 at he'
  rw [show g*x = c by simp [g]] at he'
  exact hc he'

theorem finiteFromOpen (B : Subgroup (GL ι k)) {p : Pol ι k}
    (h : (locus H p).Nonempty) (hle : ∀ x ∈ locus H p, x.val ∈ B) :
    B.relindex H ≠ 0 := by
  obtain ⟨F,hF⟩ := translateCover h
  let f : ↥F → H ⧸ B.subgroupOf H := fun g ↦ QuotientGroup.mk g.val⁻¹
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨g,hg,hm⟩ := hF x
    refine ⟨⟨g,hg⟩,QuotientGroup.eq.mpr ?_⟩
    change g⁻¹⁻¹ * x ∈ B.subgroupOf H
    rw [inv_inv]
    exact hle _ hm
  letI := Finite.of_surjective f hs
  exact Subgroup.index_ne_zero_of_finite (H := B.subgroupOf H)
end Components
end BUFM.SingleBlock

end
end


-- Positive.TheClosedStabilizerOfTheEquationsOfASubset
section


/-! # Closed stabilizers of the equations of arbitrary subsets -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

def respects (S : Set H) (g : GL ι k) : Prop :=
  ∀ q ∈ vanish S, ∀ x ∈ S, plug (g*x.val) q = 0

theorem respects_mul {S : Set H} {g h : GL ι k} (hg : respects S g) (hh : respects S h) :
    respects S (g*h) := by
  intro q hq x hx
  obtain ⟨r,hr⟩ := ((morph_const g).mul morph_id).pull q
  have hr' : r ∈ vanish S := fun y hy ↦ (hr y.val).trans (hg q hq y hy)
  rw [mul_assoc]
  exact (hr (h*x.val)).symm.trans (hh r hr' x hx)

def stabilizer (S : Set H) : Subgroup (GL ι k) where
  carrier := {g | g ∈ H ∧ respects S g ∧ respects S g⁻¹}
  mul_mem' := by
    intro g h hg hh
    refine ⟨H.mul_mem hg.1 hh.1,respects_mul hg.2.1 hh.2.1,?_⟩
    rw [_root_.mul_inv_rev]
    exact respects_mul hh.2.2 hg.2.2
  one_mem' := by
    have h : respects S 1 := fun q hq x hx ↦ by rw [one_mul, hq x hx]
    exact ⟨H.one_mem,h,by rw [inv_one]; exact h⟩
  inv_mem' := by
    intro g hg
    exact ⟨H.inv_mem hg.1,hg.2.2,by rw [inv_inv]; exact hg.2.1⟩

theorem stabilizer_le (S : Set H) : stabilizer S ≤ H := fun _ hg ↦ hg.1

theorem stabilizer_closed (hH : hull H = H) (S : Set H) :
    hull (stabilizer S) = stabilizer S := by
  refine le_antisymm ?_ (le_hull _)
  intro g hg
  refine ⟨hH.le (hull_mono (stabilizer_le S) hg),?_,?_⟩
  · intro q hq x hx
    exact test (morph_id.mul (morph_const x.val)) hg q
      fun _ ha ↦ ha.2.1 q hq x hx
  · intro q hq x hx
    exact test (morph_id.inv.mul (morph_const x.val)) hg q
      fun _ ha ↦ ha.2.2 q hq x hx

def denseOpens (S : Set H) : Prop :=
  ∀ r : Pol ι k, (S ∩ locus H r).Nonempty → vanish S = vanish (S ∩ locus H r)

theorem existsDenseOpens (H : Subgroup (GL ι k)) :
    ∃ p : Pol ι k, (locus H p).Nonempty ∧ denseOpens (locus H p) := by
  let T := {I : Ideal (Pol ι k) | ∃ p : Pol ι k,
    (locus H p).Nonempty ∧ I = vanish (locus H p)}
  have hne : (locus H 1).Nonempty := ⟨1, (map_one _).trans_ne one_ne_zero⟩
  obtain ⟨J,⟨p,hp,rfl⟩,hmax⟩ := wellFounded_gt.has_min T ⟨_,1,hne,rfl⟩
  refine ⟨p,hp,fun r hr ↦ ?_⟩
  exact (restrictVanish Set.inter_subset_left).eq_of_not_lt
    (hmax _ ⟨p*r,by rw [locus_mul]; exact hr,by rw [locus_mul]⟩)
end Components
end BUFM.SingleBlock

end
end


-- Positive.AConnectedClosedMatrixGroupHasAPrimeIdeal
section


/-! # The vanishing ideal of a connected closed matrix group is prime -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

variable {p : Pol ι k}

theorem translate_respects (hd : denseOpens (locus H p)) {g x : H}
    (hx : x ∈ locus H p) (hy : g*x ∈ locus H p) : respects (locus H p) g.val := by
  obtain ⟨r,hr⟩ := ((morph_const g.val).mul morph_id).pull p
  have hr' (z : H) : z ∈ locus H r ↔ g*z ∈ locus H p :=
    by
      change plug z.val r ≠ 0 ↔ _
      rw [hr]
      rfl
  have he := hd r ⟨x,hx,(hr' x).mpr hy⟩
  intro q hq t ht
  obtain ⟨s,hs⟩ := ((morph_const g.val).mul morph_id).pull q
  have hs' : s ∈ vanish (locus H p) := by
    rw [he]
    intro y hy'
    exact (hs y.val).trans (hq (g*y) ((hr' y).mp hy'.2))
  exact (hs t.val).symm.trans (hs' t ht)

theorem stabilizer_finite (hd : denseOpens (locus H p)) (hne : (locus H p).Nonempty) :
    (stabilizer (locus H p)).relindex H ≠ 0 := by
  obtain ⟨c,hc⟩ := hne
  obtain ⟨r,hr⟩ := (morph_id.mul (morph_const c.val)).pull p
  have hr' (g : H) : g ∈ locus H r ↔ g*c ∈ locus H p :=
    by
      change plug g.val r ≠ 0 ↔ _
      rw [hr]
      rfl
  refine finiteFromOpen _ (p := r) ⟨1,(hr' 1).mpr (by rwa [one_mul])⟩ ?_
  intro g hg
  have hm := (hr' g).mp hg
  exact ⟨g.property,translate_respects hd hc hm,
    translate_respects (g := g⁻¹) hd hm (by rwa [inv_mul_cancel_left])⟩

theorem denseInGroup (hcl : hull H = H) (ht : Connected H)
    (hd : denseOpens (locus H p)) (hne : (locus H p).Nonempty) :
    vanish (locus H p) = equations H := by
  have hall := ht _ (stabilizer_le _) (stabilizer_closed hcl _) (stabilizer_finite hd hne)
  obtain ⟨c,hc⟩ := hne
  refine le_antisymm ?_ (fun _ hq y _ ↦ hq _ y.property)
  intro q hq g hg
  have h := (hall (H.mul_mem hg (H.inv_mem c.property))).2.1 q hq c hc
  rwa [inv_mul_cancel_right] at h

theorem primeOfConnected (hcl : hull H = H) (ht : Connected H) :
    (equations H).IsPrime := by
  obtain ⟨p,hne,hd⟩ := existsDenseOpens H
  have he := denseInGroup hcl ht hd hne
  refine Ideal.isPrime_iff.mpr ⟨(Ideal.ne_top_iff_one _).mpr ?_,?_⟩
  · intro h
    exact one_ne_zero ((map_one (plug (1 : GL ι k))).symm.trans (h 1 H.one_mem))
  intro a b hab
  rw [← he]
  by_cases ha : (locus H p ∩ locus H a).Nonempty
  · right
    rw [hd a ha]
    intro x hx
    have h := hab x.val x.property
    rw [map_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hx.2
  · exact Or.inl (fun x hx ↦ Classical.byContradiction fun hx' ↦ ha ⟨x,hx,hx'⟩)
end Components
end BUFM.SingleBlock

end
end


-- Positive.PrimeVanishingIdealsExcludeProperClosedSubgroupsOfFiniteIndex
section


/-! # Primality excludes proper closed subgroups of finite index -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

theorem separateCosets (B : Subgroup (GL ι k)) {p : Pol ι k}
    (hp : p ∈ equations B) {t : GL ι k} (ht : t ∈ H) (hnt : plug t p ≠ 0)
    (z : H ⧸ B.subgroupOf H) : ∃ q : Pol ι k, q ∉ equations H ∧
      ∀ y : H, QuotientGroup.mk y = z → plug y.val q = 0 := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨q,hq⟩ := ((morph_const g.val⁻¹).mul morph_id).pull p
  refine ⟨q,fun h ↦ hnt ?_,fun y hy ↦ ?_⟩
  · have he := h (g.val*t) (H.mul_mem g.property ht)
    rw [hq, id_eq, inv_mul_cancel_left] at he
    exact he
  · exact (hq y.val).trans (hp (g.val⁻¹*y.val) ((QuotientGroup.eq (s := B.subgroupOf H) (a := g) (b := y)).mp hy.symm))

theorem connectedOfPrime (h : (equations H).IsPrime) : Connected H := by
  intro B _ hcl hi t ht
  by_contra hn
  have hn' : ¬ Satisfies B t := fun hm ↦ hn (hcl.le hm)
  unfold Satisfies at hn'
  push_neg at hn'
  obtain ⟨p,hp,hnt⟩ := hn'
  letI : (B.subgroupOf H).FiniteIndex := ⟨hi⟩
  letI : Fintype (H ⧸ B.subgroupOf H) := Fintype.ofFinite _
  choose q hq hz using separateCosets B hp ht hnt
  have hzero : (∏ z, q z) ∈ equations H := by
    intro y hy
    rw [map_prod]
    let w : H := ⟨y,hy⟩
    exact Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk w : H ⧸ B.subgroupOf H))
      (hz _ w rfl)
  obtain ⟨z,_,hm⟩ := Ideal.IsPrime.prod_mem_iff.mp hzero
  exact hq z hm

theorem primeIffConnected (hcl : hull H = H) :
    (equations H).IsPrime ↔ Connected H :=
  ⟨connectedOfPrime, primeOfConnected hcl⟩
end Components
end BUFM.SingleBlock

end
end
