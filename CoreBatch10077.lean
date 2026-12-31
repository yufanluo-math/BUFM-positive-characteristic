import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import CoreBatch10009
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Algebra.GeomSum
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Module.End


-- LCNormalBasis
section





open Polynomial IntermediateField Matrix
open scoped BigOperators Classical

/-! # A normal basis over an infinite ground field

Take a primitive element a and the polynomial whose roots are all conjugates
of a except a itself. The group matrix built from the conjugate polynomials
is nonsingular at a. Choose a scalar in the ground field outside the roots
of its determinant. The corresponding values form a normal basis. -/

noncomputable section
namespace PadicField.OrbitBasis
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 360000
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
local notation "G" => L ≃ₐ[K] L

theorem sep {a : L} (ha : K⟮a⟯ = ⊤) (g : G) (hg : g ≠ 1) : a ≠ g a := by
  intro e
  have hs : Algebra.adjoin K ({a} : Set L) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_integral
      (IsGalois.integral K a), ha, IntermediateField.top_toSubalgebra]
  apply hg
  have he : g.toAlgHom = (1 : G).toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top hs
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact e.symm
  ext z
  exact DFunLike.congr_fun he z

variable (K) in
def aux (a : L) : L[X] :=
  ∏ g ∈ Finset.univ.erase (1 : G), (X - C (g a))

theorem diag {a : L} (ha : K⟮a⟯ = ⊤) : (aux K a).eval a ≠ 0 := by
  rw [aux, eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun g hg => ?_
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (sep ha g (Finset.mem_erase.mp hg).1)

theorem off (a : L) {g : G} (hg : g ≠ 1) :
    ((aux K a).map g.toRingEquiv.toRingHom).eval a = 0 := by
  rw [aux, Polynomial.map_prod, eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨inv_ne_one.mpr hg,Finset.mem_univ g⁻¹⟩)
  rw [Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
  change a - g (g.symm a) = 0
  simp

def matrix (P : L[X]) : Matrix (G) (G) L[X] :=
  Matrix.of fun g h => P.map (g⁻¹ * h).toRingEquiv.toRingHom

theorem det_ne {a : L} (ha : K⟮a⟯ = ⊤) : (matrix (K:=K) (aux K a)).det ≠ 0 := by
  have hd : (evalRingHom a).mapMatrix (matrix (K:=K) (aux K a)) =
      diagonal (fun _ => (aux K a).eval a) := by
    ext g h
    change ((aux K a).map (g⁻¹*h).toRingEquiv.toRingHom).eval a = _
    by_cases he : g = h
    · subst h
      rw [diagonal_apply_eq,inv_mul_cancel]
      exact congrArg (eval a) (Polynomial.map_id (p:=aux K a))
    · rw [diagonal_apply_ne _ he]
      exact off a (mt inv_mul_eq_one.mp he)
  intro hz
  have e := (evalRingHom a).map_det (matrix (K:=K) (aux K a))
  rw [hz,map_zero,hd,det_diagonal] at e
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => diag ha) e.symm

theorem evaluate (P : L[X]) (g h : G) (t : K) :
    ((evalRingHom (algebraMap K L t)).mapMatrix (matrix (K:=K) P)) g h =
      g⁻¹ (h (P.eval (algebraMap K L t))) := by
  change (P.map (g⁻¹*h).toRingEquiv.toRingHom).eval (algebraMap K L t) = _
  rw [eval_map]
  have e := eval₂_at_apply (p:=P) (g⁻¹*h).toRingEquiv.toRingHom (algebraMap K L t)
  change eval₂ _ ((g⁻¹*h) (algebraMap K L t)) _ = _ at e
  rw [AlgEquiv.commutes] at e
  exact e

theorem basis_exists (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [Infinite K] :
    ∃ b : Basis (L ≃ₐ[K] L) K L, ∀ g, b g = g (b 1) := by
  obtain ⟨a,ha⟩ := Field.exists_primitive_element K L
  let P := aux K a
  let M := matrix (K:=K) P
  have he : ∃ t : K, M.det.eval (algebraMap K L t) ≠ 0 := by
    by_contra! hn
    apply (Set.infinite_range_of_injective (algebraMap K L).injective)
    apply (finite_setOf_isRoot (det_ne ha)).subset
    rintro _ ⟨t,rfl⟩
    exact hn t
  obtain ⟨t,ht⟩ := he
  let x := P.eval (algebraMap K L t)
  let N := (evalRingHom (algebraMap K L t)).mapMatrix M
  have hn : IsUnit N := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply isUnit_iff_ne_zero.mpr
    unfold N
    rw [←RingHom.map_det]
    exact ht
  have hl : LinearIndependent K (fun g : L ≃ₐ[K] L => g x) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have hz : N.mulVec (fun g => algebraMap K L (c g)) = N.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      ext g
      change (∑ h, N g h * algebraMap K L (c h)) = 0
      have hh := congrArg (fun z : L => g⁻¹ z) hc
      simp only [_root_.map_sum, _root_.map_zero, _root_.map_smul, Algebra.smul_def, _root_.map_mul, AlgEquiv.commutes] at hh
      rw [←hh]
      apply Finset.sum_congr rfl
      intro h _
      exact (congrArg (fun z => z * algebraMap K L (c h)) (evaluate P g h t)).trans (mul_comm _ _)
    have hj : algebraMap K L (c j) = 0 := congrFun (Matrix.mulVec_injective_of_isUnit hn hz) j
    exact (map_eq_zero_iff _ (algebraMap K L).injective).mp hj
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hl (IsGalois.card_aut_eq_finrank K L), ?_⟩
  intro g
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

#print axioms basis_exists

end PadicField.OrbitBasis
end



end


-- KMIntegral
section


/-! # Positive and negative integer witnesses to complex incidence relations -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped BigOperators Classical

namespace BUFM.PositiveBG.Rankin.Integral
universe u
variable {I : Type u} [Fintype I]

lemma separating {x : ℂ} (h : x ≠ 0) : ∃ f : ℂ →ₗ[ℚ] ℚ, f x ≠ 0 := by
  let b := Module.Free.chooseBasis ℚ ℂ
  have hn : b.repr x ≠ 0 := by
    rw [←map_zero b.repr]
    exact fun e => h (b.repr.injective e)
  obtain ⟨i,hi⟩ : ∃ i, b.repr x i ≠ 0 := by
    by_contra ha
    push_neg at ha
    exact hn (Finsupp.ext ha)
  exact ⟨(Finsupp.lapply i).comp b.repr.toLinearMap,hi⟩

lemma clear_denominators (q : I → ℚ) :
    ∃ (D : ℚ) (b : I → ℤ), D ≠ 0 ∧ ∀ i, (b i : ℚ) = D * q i := by
  let D := ∏ i, ((q i).den : ℚ)
  refine ⟨D,fun i => (∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ)) * (q i).num,
    Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.cast_ne_zero.mpr (q i).den_nz),?_⟩
  intro i
  unfold D
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),mul_assoc,Rat.den_mul_eq_num]
  push_cast
  rfl

lemma integerWitness (c : I → ℂ) {k : I} (h : c k ≠ 0) :
    ∃ b : I → ℤ, b k ≠ 0 ∧ ∀ f : I → ℕ, (∑ i, c i * (f i : ℂ)) = 0 →
      (∑ i, b i * (f i : ℤ)) = 0 := by
  obtain ⟨φ,hφ⟩ := separating h
  obtain ⟨D,b,hD,hb⟩ := clear_denominators fun i => φ (c i)
  refine ⟨b,fun he => mul_ne_zero hD hφ ((hb k).symm.trans (by simp [he])),?_⟩
  intro f hf
  have he : ∑ i, φ (c i) * (f i : ℚ) = 0 := by
    have he := congrArg φ hf
    refine (Finset.sum_congr rfl (g:=fun i => φ (c i * (f i : ℂ))) ?_).trans ?_
    · intro i _
      dsimp only;rw [mul_comm,← nsmul_eq_mul,mul_comm (c i),← nsmul_eq_mul,map_nsmul]
    · rwa [map_sum,map_zero] at he
  apply (Int.cast_injective : Function.Injective ((↑) : ℤ → ℚ))
  push_cast
  simp_rw [hb,mul_assoc]
  rw [← Finset.mul_sum,he,mul_zero]

theorem naturalWitness (c : I → ℂ) {k : I} (h : c k ≠ 0) :
    ∃ b d : I → ℕ, 0 < b k ∧ (∀ i, b i = 0 ∨ d i = 0) ∧
      ∀ f : I → ℕ, (∑ i, c i * (f i : ℂ)) = 0 → (∑ i, b i * f i) = ∑ i, d i * f i := by
  obtain ⟨w,hw,hwf⟩ := integerWitness c h
  let b := fun i => (w i).toNat
  let d := fun i => (-w i).toNat
  have hd (i) : b i = 0 ∨ d i = 0 := by unfold b d; omega
  have he (f : I → ℕ) (hf : ∑ i, c i * (f i : ℂ) = 0) :
      (∑ i, b i * f i) = ∑ i,d i * f i := by
    apply Nat.cast_injective (R:=ℤ)
    push_cast
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl ?_).trans (hwf f hf)
    intro i _
    rw [← sub_mul,show (b i : ℤ) - (d i : ℤ) = w i from Int.toNat_sub_toNat_neg _]
  rcases lt_or_gt_of_ne hw with hl|hg
  · exact ⟨d,b,by unfold d;omega,fun i => (hd i).symm,fun f hf => (he f hf).symm⟩
  exact ⟨b,d,by unfold b;omega,hd,he⟩

end BUFM.PositiveBG.Rankin.Integral
end

#print axioms BUFM.PositiveBG.Rankin.Integral.naturalWitness

end


-- KMPolynomials
section


/-! # Disjoint equal-degree Euler products from a complex relation -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped BigOperators Classical

namespace BUFM.PositiveBG.Rankin.Integral
universe u v w z

variable {I : Type u} [Fintype I] {J : I → Type v} [∀ i, Fintype (J i)]

def multiplicity (a : ∀ i, J i → ℂ) (z : ℂ) (i : I) : ℕ :=
  (Finset.univ.filter (fun j => a i j = z)).card

lemma incidence {a : ∀ i, J i → ℂ} {c : I → ℂ}
    (hn : ∀ i j, a i j ≠ 0)
    (h : ∀ m : ℕ, 0 < m → ∑ i, c i * ∑ j, a i j ^ m = 0) (z : ℂ) :
    ∑ i, c i * (multiplicity a z i : ℂ) = 0 := by
  by_cases hz : z = 0
  · subst z
    simp [multiplicity,hn]
  have he := test_functions a c h (fun t => if t = z then 1 else 0)
    (by simp [Ne.symm hz])
  simpa only [multiplicity,Finset.sum_boole] using he

lemma degrees {a : ∀ i, J i → ℂ} {c : I → ℂ}
    (hn : ∀ i j, a i j ≠ 0)
    (h : ∀ m : ℕ, 0 < m → ∑ i, c i * ∑ j, a i j ^ m = 0) :
    ∑ i, c i * (Fintype.card (J i) : ℂ) = 0 := by
  have he := test_functions a c h (fun t => if t = 0 then 0 else 1) (by simp)
  simpa [hn] using he

lemma by_root {M : Type z} [CommMonoid M] (a : ∀ i, J i → ℂ)
    (s : Finset ℂ) (hs : ∀ i j, a i j ∈ s) (f : ℂ → M) (b : I → ℕ) :
    (∏ i, (∏ j, f (a i j)) ^ b i) =
      ∏ t ∈ s, f t ^ ∑ i, b i * multiplicity a t i := by
  have hi (i : I) : (∏ j, f (a i j)) ^ b i =
      ∏ t ∈ s, f t ^ (b i * multiplicity a t i) := by
    rw [← Finset.prod_pow]
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := s) (g := a i)
      (fun j _ => hs i j)]
    refine Finset.prod_congr rfl ?_
    intro t _
    rw [pow_mul]
    change _ = (f t ^ b i) ^ (Finset.univ.filter fun j => a i j = t).card
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  simp_rw [hi]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl (fun t _ => Finset.prod_pow_eq_pow_sum _ _ _)

lemma weighted_product {M : Type z} [CommMonoid M] {a : ∀ i, J i → ℂ}
    (f : ℂ → M) {b d : I → ℕ}
    (h : ∀ t, (∑ i, b i * multiplicity a t i) = ∑ i, d i * multiplicity a t i) :
    (∏ i, (∏ j, f (a i j)) ^ b i) = ∏ i, (∏ j, f (a i j)) ^ d i := by
  let s := Set.finite_range (fun p : Σ i, J i => a p.1 p.2)
  have hs (i : I) (j : J i) : a i j ∈ s.toFinset := s.mem_toFinset.mpr ⟨⟨i,j⟩,rfl⟩
  rw [by_root _ _ hs _ b, by_root _ _ hs _ d]
  simp_rw [h]

open Polynomial in
theorem product_relation {V : Type w} (v₀ : V) {a : ∀ i, V → J i → ℂ} {c : I → ℂ}
    (hn : ∀ i v j, a i v j ≠ 0) {k : I} (hk : c k ≠ 0)
    (h : ∀ (v : V) (m : ℕ), 0 < m → ∑ i, c i * ∑ j, a i v j ^ m = 0) :
    ∃ b d : I → ℕ, 0 < b k ∧ (∀ i, b i = 0 ∨ d i = 0) ∧
      (∑ i, b i * Fintype.card (J i)) = (∑ i, d i * Fintype.card (J i)) ∧
      ∀ v, (∏ i, (∏ j, (X - C (a i v j))) ^ b i) =
        ∏ i, (∏ j, (X - C (a i v j))) ^ d i := by
  obtain ⟨b,d,hb,hd,he⟩ := naturalWitness c hk
  refine ⟨b,d,hb,hd,he _ (degrees (a := fun i => a i v₀) (fun i => hn i v₀) (h v₀)), ?_⟩
  exact fun v => weighted_product (a := fun i => a i v) (fun t => X - C t) fun t =>
    he _ (incidence (a := fun i => a i v) (fun i => hn i v) (h v) t)

end BUFM.PositiveBG.Rankin.Integral
end

#print axioms BUFM.PositiveBG.Rankin.Integral.product_relation

end


-- ChHeight
section


/-! # Archimedean height and integral unit orbits -/
noncomputable section
namespace BUFM.Cheb
open NumberField Module
open scoped NumberField Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
universe u
variable {K : Type u} [Field K] [NumberField K]


def H (x : 𝓞 K) : ℝ := ‖canonicalEmbedding K (x : K)‖

theorem nnH (x : 𝓞 K) : 0 ≤ H x := norm_nonneg _

@[simp] theorem H_zero : H (0 : 𝓞 K) = 0 := by simp [H]

theorem arch_le (x : 𝓞 K) (w : InfinitePlace K) : w (x : K) ≤ H x := by
  rw [← w.norm_embedding_eq]
  exact (canonicalEmbedding.norm_le_iff (x : K) _).mp le_rfl _

theorem H_le {x : 𝓞 K} {b : ℝ} (h : ∀ w : InfinitePlace K, w (x : K) ≤ b) : H x ≤ b :=
  (canonicalEmbedding.norm_le_iff _ _).mpr (fun σ ↦ h (InfinitePlace.mk σ))

theorem peak (x : 𝓞 K) : ∃ w : InfinitePlace K, H x = w (x : K) := by
  obtain ⟨w, -, hw⟩ := Finset.exists_max_image Finset.univ (fun w : InfinitePlace K ↦ w (x : K))
    Finset.univ_nonempty
  exact ⟨w, le_antisymm (H_le fun z ↦ hw z (Finset.mem_univ _)) (arch_le x w)⟩

theorem H_pos {x : 𝓞 K} (hx : x ≠ 0) : 0 < H x := by
  obtain ⟨w, hw⟩ := peak x
  rw [hw, InfinitePlace.pos_iff]
  exact fun h ↦ hx (Subtype.ext h)

theorem H_add (x y : 𝓞 K) : H (x + y) ≤ H x + H y := by
  unfold H
  change ‖canonicalEmbedding K ((x : K) + (y : K))‖ ≤ _
  rw [map_add]
  exact norm_add_le _ _

theorem H_sub (x y : 𝓞 K) : |H x - H y| ≤ H (x - y) := by
  unfold H
  change _ ≤ ‖canonicalEmbedding K ((x : K) - (y : K))‖
  rw [map_sub]
  exact abs_norm_sub_norm_le _ _

theorem H_mul (x y : 𝓞 K) : H (x * y) ≤ H x * H y := by
  obtain ⟨w, hw⟩ := peak (x * y)
  rw [hw]
  change w ((x : K) * (y : K)) ≤ _
  rw [map_mul]
  exact mul_le_mul (arch_le x w) (arch_le y w) (apply_nonneg _ _) (nnH _)

theorem finite_height (K : Type u) [Field K] [NumberField K] (b : ℝ) :
    {x : 𝓞 K | H x ≤ b}.Finite := by
  refine ((Embeddings.finite_of_norm_le K ℂ b).preimage
    (Set.injOn_of_injective (Subtype.val_injective (p := fun a : K ↦ IsIntegral ℤ a)))).subset ?_
  exact fun x hx ↦ ⟨x.property, (canonicalEmbedding.norm_le_iff _ _).mp hx⟩

theorem finite_units (K : Type u) [Field K] [NumberField K] (b : ℝ) :
    {u : (𝓞 K)ˣ | H u.val ≤ b}.Finite :=
  (finite_height K b).preimage (Set.injOn_of_injective (f := fun u : (𝓞 K)ˣ ↦ u.val)
    (fun _ _ h ↦ Units.ext h))

theorem minimizing (x : 𝓞 K) :
    ∃ u : (𝓞 K)ˣ, ∀ v : (𝓞 K)ˣ, H (u.val * x) ≤ H (v.val * x) := by
  by_cases hx : x = 0
  · exact ⟨1, by simp [hx]⟩
  have hi : Function.Injective (fun u : (𝓞 K)ˣ ↦ u.val * x) :=
    fun _ _ e ↦ Units.ext (mul_right_cancel₀ hx e)
  have hf := (finite_height K (H x)).preimage (Set.injOn_of_injective hi)
  have h₁ : (1 : (𝓞 K)ˣ) ∈ hf.toFinset := by simp
  obtain ⟨u,hu,he⟩ := Finset.exists_min_image _ (fun v : (𝓞 K)ˣ ↦ H (v.val * x)) ⟨1,h₁⟩
  refine ⟨u,fun v ↦ ?_⟩
  by_cases hv : H (v.val * x) ≤ H x
  · exact he v (hf.mem_toFinset.mpr hv)
  · exact (show H (u.val * x) ≤ H x from hf.mem_toFinset.mp hu).trans (le_of_not_ge hv)

def least (x : 𝓞 K) := H ((minimizing x).choose.val * x)

theorem least_le (x : 𝓞 K) (u : (𝓞 K)ˣ) : least x ≤ H (u.val * x) :=
  (minimizing x).choose_spec u

theorem least_le_H (x : 𝓞 K) : least x ≤ H x := by simpa using least_le x 1

theorem least_pos {x : 𝓞 K} (hx : x ≠ 0) : 0 < least x :=
  H_pos (mul_ne_zero (Units.ne_zero _) hx)

theorem least_mul (x : 𝓞 K) (u : (𝓞 K)ˣ) : least (u.val * x) = least x := by
  apply le_antisymm
  · simpa [mul_assoc] using least_le (u.val * x) ((minimizing x).choose * u⁻¹)
  · simpa [mul_assoc] using least_le x ((minimizing (u.val * x)).choose * u)

end BUFM.Cheb
end


end


-- ChHeightNorm
section



/-! # Bounds for the absolute field norm in terms of the house -/
noncomputable section
namespace BUFM.Cheb
open NumberField Module
open scoped NumberField Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
universe u
variable {K : Type u} [Field K] [NumberField K]


abbrev deg (K : Type u) [Field K] [NumberField K] := finrank ℚ K

theorem deg_pos (K : Type u) [Field K] [NumberField K] : 0 < deg K := finrank_pos

def mass (x : 𝓞 K) : ℝ := ((Algebra.norm ℤ x).natAbs : ℝ)

theorem mass_prod (x : 𝓞 K) : mass x = ∏ w : InfinitePlace K, w (x : K) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm,mass,Int.cast_natAbs,Int.cast_abs]
  rw [← Algebra.coe_norm_int, Rat.cast_abs]
  simp

theorem mass_le (x : 𝓞 K) : mass x ≤ H x ^ deg K := by
  rw [mass_prod, deg, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _)
    (fun w _ ↦ pow_le_pow_left₀ (apply_nonneg _ _) (arch_le x w) _)

theorem le_mass {a : ℝ} (ha : 0 ≤ a) {x : 𝓞 K}
    (h : ∀ w : InfinitePlace K, a ≤ w (x : K)) : a ^ deg K ≤ mass x := by
  rw [mass_prod, deg, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun _ _ ↦ pow_nonneg ha _)
    (fun w _ ↦ pow_le_pow_left₀ ha (h w) _)

theorem mass_one_le {x : 𝓞 K} (hx : x ≠ 0) : 1 ≤ mass x := by
  have h := Int.natAbs_pos.mpr ((Algebra.norm_ne_zero_iff (R := ℤ)).mpr hx)
  unfold mass
  exact_mod_cast h

theorem mass_pos {x : 𝓞 K} (hx : x ≠ 0) : 0 < mass x := zero_lt_one.trans_le (mass_one_le hx)

theorem H_one_le {x : 𝓞 K} (hx : x ≠ 0) : 1 ≤ H x := by
  by_contra! e
  exact (not_lt.mpr ((mass_one_le hx).trans (mass_le x)))
    (pow_lt_one₀ (nnH x) e (deg_pos K).ne')

theorem mass_mul (x y : 𝓞 K) : mass (x * y) = mass x * mass y := by
  simp [mass, map_mul, Int.natAbs_mul]

@[simp] theorem mass_one : mass (1 : 𝓞 K) = 1 := by simp [mass]

theorem mass_unit (u : (𝓞 K)ˣ) : mass u.val = 1 := by
  have h : mass u.val * mass (u⁻¹).val = 1 := by rw [← mass_mul,Units.mul_inv,mass_one]
  have h₁ := mass_one_le u.ne_zero
  have h₂ := mass_one_le (u⁻¹).ne_zero
  exact le_antisymm ((le_mul_of_one_le_right (zero_le_one.trans h₁) h₂).trans h.le) h₁

end BUFM.Cheb
end


end


-- ChBalance
section


/-! # A quantitatively balanced representative in each unit orbit -/
noncomputable section
namespace BUFM.Cheb
open NumberField Module
open scoped NumberField Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
universe u
variable {K : Type u} [Field K] [NumberField K]


theorem balancing (K : Type u) [Field K] [NumberField K] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (x : 𝓞 K), least x = H x →
      ∀ w : InfinitePlace K, H x ≤ B * w (x : K) := by
  choose ε hε using NumberField.Units.dirichletUnitTheorem.exists_unit K
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ (fun w ↦ H (ε w).val)
    Finset.univ_nonempty
  refine ⟨H (ε v).val, H_one_le (ε v).ne_zero, ?_⟩
  intro x h w
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨z,hz⟩ := peak ((ε w).val * x)
  have hL := least_le x (ε w)
  rw [h,hz] at hL
  change H x ≤ z (((ε w).val : K) * (x : K)) at hL
  rw [map_mul] at hL
  have he : z = w := by
    by_contra e
    have hp : 0 < z ((ε w).val : K) := InfinitePlace.pos_iff.mpr
      (fun e' ↦ (ε w).ne_zero (Subtype.ext e'))
    have hm := (Real.log_neg_iff hp).mp (hε w z e)
    exact (not_lt.mpr hL) ((mul_lt_of_lt_one_left
      (InfinitePlace.pos_iff.mpr (fun g ↦ hx (Subtype.ext g))) hm).trans_le (arch_le x z))
  subst z
  exact hL.trans (mul_le_mul_of_nonneg_right
    ((arch_le _ _).trans (hv w (Finset.mem_univ w))) (apply_nonneg _ _))

def B (K : Type u) [Field K] [NumberField K] : ℝ := (balancing K).choose
theorem B_one (K : Type u) [Field K] [NumberField K] : 1 ≤ B K := (balancing K).choose_spec.1
theorem B_pos (K : Type u) [Field K] [NumberField K] : 0 < B K := lt_of_lt_of_le zero_lt_one (B_one K)

theorem minimal_le {x : 𝓞 K} (h : least x = H x) (w : InfinitePlace K) :
    H x ≤ B K * w (x : K) :=
  (balancing K).choose_spec.2 x h w

def low (x : 𝓞 K) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun w : InfinitePlace K ↦ w (x : K))

theorem low_le (x : 𝓞 K) (w : InfinitePlace K) : low x ≤ w (x : K) :=
  Finset.inf'_le _ (Finset.mem_univ w)

theorem trough (x : 𝓞 K) : ∃ w : InfinitePlace K, low x = w (x : K) := by
  obtain ⟨w,-,he⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := InfinitePlace K))
    (fun w ↦ w (x : K))
  exact ⟨w,he⟩

theorem low_nn (x : 𝓞 K) : 0 ≤ low x := by
  obtain ⟨w,hw⟩ := trough x
  rw [hw]
  exact apply_nonneg _ _

theorem low_shift (x y : 𝓞 K) : low x ≤ low y + H (x - y) := by
  obtain ⟨w,hw⟩ := trough y
  rw [hw]
  apply (low_le x w).trans
  calc
    _ = w ((y : K) + ((x : K) - (y : K))) := by rw [add_sub_cancel]
    _ ≤ w (y : K) + w ((x : K) - (y : K)) := by
      simp only [← w.norm_embedding_eq,map_add]; exact norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl (arch_le (x - y) w)

theorem low_move (x y : 𝓞 K) : |low x - low y| ≤ H (x - y) := by
  have h₁ := low_shift x y
  have h₂ := low_shift y x
  have he : H (y - x) = H (x - y) := by
    rw [← neg_sub]; unfold H
    change ‖canonicalEmbedding K (-((x - y : 𝓞 K) : K))‖ = _
    rw [map_neg, norm_neg]
  rw [he] at h₂
  rw [abs_le]
  constructor <;> linarith

end BUFM.Cheb
end


end


-- ChRaw
section


/-! # A Lipschitz cutoff for a fundamental set -/
noncomputable section
namespace BUFM.Cheb
open NumberField Module
open scoped NumberField Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
universe u
variable {K : Type u} [Field K] [NumberField K]


def C (K : Type u) [Field K] [NumberField K] := 2 * B K
theorem C_one (K : Type u) [Field K] [NumberField K] : 1 ≤ C K := by
  unfold C; linarith [B_one K]
theorem C_pos (K : Type u) [Field K] [NumberField K] : 0 < C K :=
  zero_lt_one.trans_le (C_one K)

def raw (x : 𝓞 K) := max (C K * low x - H x) 0

theorem raw_nonneg (x : 𝓞 K) : 0 ≤ raw x := le_max_right _ _

@[simp] theorem raw_zero : raw (0 : 𝓞 K) = 0 := by
  have hl : low (0 : 𝓞 K) = 0 := by
    obtain ⟨w,h⟩ := trough (0 : 𝓞 K)
    simpa using h
  simp [raw,hl]

theorem raw_bound {x : 𝓞 K} (h : raw x ≠ 0) : H x ≤ C K * low x := by
  by_contra! e
  exact h (max_eq_right (sub_nonpos.mpr e.le))

theorem low_pos {x : 𝓞 K} (hx : x ≠ 0) : 0 < low x := by
  obtain ⟨w,hw⟩ := trough x
  rw [hw, InfinitePlace.pos_iff]
  exact fun h ↦ hx (Subtype.ext h)

theorem low_mul (x y : 𝓞 K) : H y * low x ≤ H (y * x) := by
  obtain ⟨w,hw⟩ := peak y
  rw [hw]
  apply le_trans _ (arch_le _ w)
  change _ ≤ w ((y : K) * (x : K))
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left (low_le _ _) (apply_nonneg _ _)

theorem low_le_least (x : 𝓞 K) : low x ≤ least x :=
  (le_mul_of_one_le_left (low_nn x) (H_one_le (minimizing x).choose.ne_zero)).trans
    (low_mul x _)

theorem raw_minimizer (x : 𝓞 K) : least x ≤ raw ((minimizing x).choose.val * x) := by
  let y := (minimizing x).choose.val * x
  have hy : least y = H y := least_mul x _
  obtain ⟨w,hw⟩ := trough y
  change H y ≤ max (2 * B K * low y - H y) 0
  rw [hw]
  exact le_max_of_le_left (by linarith [minimal_le hy w])

theorem raw_upper (x : 𝓞 K) (u : (𝓞 K)ˣ) (h : raw (u.val * x) ≠ 0) :
    H u.val * low x ≤ C K * H x := by
  apply (low_mul x _).trans
  refine (raw_bound h).trans (mul_le_mul_of_nonneg_left ?_ (C_pos K).le)
  exact (low_le_least _).trans ((least_mul x u).trans_le (least_le_H _))

theorem raw_support (x : 𝓞 K) : (Function.support fun u : (𝓞 K)ˣ ↦ raw (u.val * x)).Finite := by
  by_cases hx : x = 0
  · simp [hx]
  apply (finite_units K (C K * H x / low x)).subset
  intro u hu
  exact (le_div_iff₀ (low_pos hx)).mpr (raw_upper x u hu)

theorem raw_move (x y : 𝓞 K) :
    |raw x - raw y| ≤ (C K + 1) * H (x - y) := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [show C K * low x - H x - (C K * low y - H y) =
    C K * (low x - low y) - (H x - H y) from by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (C_pos K), add_mul, one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (low_move x y) (C_pos K).le) (H_sub x y)

end BUFM.Cheb
end

end


-- ChWeight
section


/-! # A partition of unity over the integral units -/
noncomputable section
namespace BUFM.Cheb
open NumberField Module
open scoped NumberField Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
universe u
variable {K : Type u} [Field K] [NumberField K]


def den (x : 𝓞 K) := ∑' u : (𝓞 K)ˣ, raw (u.val * x)

def W (x : 𝓞 K) := raw x / den x

theorem raw_sum (x : 𝓞 K) : HasSum (fun u : (𝓞 K)ˣ ↦ raw (u.val * x)) (den x) := by
  apply Summable.hasSum
  apply summable_of_ne_finset_zero (s := (raw_support x).toFinset)
  intro u hu
  exact not_not.mp (fun he ↦ hu ((raw_support x).mem_toFinset.mpr he))

theorem raw_le_den (x : 𝓞 K) (u : (𝓞 K)ˣ) : raw (u.val * x) ≤ den x :=
  (raw_sum x).summable.le_tsum u (fun _ _ ↦ raw_nonneg _)

theorem raw_le (x : 𝓞 K) : raw x ≤ den x := by simpa using raw_le_den x 1

theorem least_le_den (x : 𝓞 K) : least x ≤ den x :=
  (raw_minimizer x).trans (raw_le_den x _)

theorem den_pos {x : 𝓞 K} (hx : x ≠ 0) : 0 < den x :=
  (least_pos hx).trans_le (least_le_den x)

theorem den_inv (x : 𝓞 K) (u : (𝓞 K)ˣ) : den (u.val * x) = den x := by
  simpa only [den,Equiv.coe_mulRight,Units.val_mul,mul_assoc] using
    (Equiv.mulRight u).tsum_eq (fun v : (𝓞 K)ˣ ↦ raw (v.val * x))

theorem W_nonneg (x : 𝓞 K) : 0 ≤ W x :=
  div_nonneg (raw_nonneg x) ((raw_nonneg x).trans (raw_le x))

@[simp] theorem W_zero : W (0 : 𝓞 K) = 0 := by simp [W]

theorem W_le (x : 𝓞 K) : W x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (div_le_one (den_pos hx)).mpr (raw_le x)

theorem W_mul_den (x : 𝓞 K) : W x * den x = raw x := by
  by_cases hx : x = 0
  · simp [hx]
  exact div_mul_cancel₀ _ (den_pos hx).ne'

theorem W_sum {x : 𝓞 K} (hx : x ≠ 0) : HasSum (fun u : (𝓞 K)ˣ ↦ W (u.val * x)) 1 := by
  simpa only [W,den_inv,div_self (den_pos hx).ne'] using (raw_sum x).div_const (den x)

def Good (b : ℝ) (x : 𝓞 K) := H x ≤ b * low x

theorem good_W {x : 𝓞 K} (hx : W x ≠ 0) : Good (C K) x := by
  apply raw_bound
  exact fun h ↦ hx (by simp [W,h])

theorem Good.mono {b c : ℝ} {x : 𝓞 K} (hx : Good b x) (h : b ≤ c) :
    Good c x := hx.trans (mul_le_mul_of_nonneg_right h (low_nn _))

theorem Good.den {b : ℝ} (hb : 0 ≤ b) {x : 𝓞 K} (hx : Good b x) :
    H x ≤ b * den x :=
  hx.trans (mul_le_mul_of_nonneg_left ((low_le_least _).trans (least_le_den _)) hb)

theorem Good.norm {b : ℝ} (hb : 0 ≤ b) {x : 𝓞 K} (hx : Good b x) :
    H x ^ deg K ≤ b ^ deg K * mass x := by
  refine (pow_le_pow_left₀ (nnH x) hx _).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_mass (low_nn x) (low_le _)) (pow_nonneg hb _)

end BUFM.Cheb
end

end


-- ChWeightMove
section


noncomputable section
namespace BUFM.Cheb
open NumberField Module
open scoped NumberField Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
universe u
variable {K : Type u} [Field K] [NumberField K]

def smallUnits (K : Type u) [Field K] [NumberField K] (b : ℝ) :=
  (finite_units K (C K * b)).toFinset

theorem Good.sum {b : ℝ} {x : 𝓞 K} (hx : Good b x) :
    Cheb.den x = ∑ u ∈ smallUnits K b, raw (u.val * x) := by
  apply tsum_eq_sum
  intro u hu
  by_contra ha
  have hx0 : x ≠ 0 := fun h ↦ ha (by simp [h])
  apply hu
  apply (finite_units K (C K * b)).mem_toFinset.mpr
  show H u.val ≤ C K * b
  apply le_of_mul_le_mul_right _ (low_pos hx0)
  rw [mul_assoc]
  exact (raw_upper x u ha).trans (mul_le_mul_of_nonneg_left hx (C_pos K).le)

def lip (K : Type u) [Field K] [NumberField K] (b : ℝ) :=
  ∑ u ∈ smallUnits K b, (C K + 1) * H u.val

theorem lip_nn (K : Type u) [Field K] [NumberField K] (b : ℝ) : 0 ≤ lip K b :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by linarith [C_one K]) (nnH _)

theorem den_move {b : ℝ} {x y : 𝓞 K} (hx : Good b x) (hy : Good b y) :
    |den x - den y| ≤ lip K b * H (x - y) := by
  rw [hx.sum,hy.sum,← Finset.sum_sub_distrib,lip,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun u _ ↦ (raw_move _ _).trans ?_
  rw [← mul_sub,mul_assoc]
  exact mul_le_mul_of_nonneg_left (H_mul _ _) (by linarith [C_one K])

theorem W_change {b : ℝ} (hb : 0 ≤ b) {x y : 𝓞 K} (hx : Good b x) (hy : Good b y) :
    |W x - W y| * H x ≤ b * (C K + 1 + lip K b) * H (x - y) := by
  calc
    _ ≤ |W x - W y| * (b * den x) :=
      mul_le_mul_of_nonneg_left (hx.den hb) (abs_nonneg _)
    _ = b * |(W x - W y) * den x| := by
      rw [abs_mul,abs_of_nonneg ((raw_nonneg x).trans (raw_le x))]; ring
    _ = b * |(raw x - raw y) - W y * (den x - den y)| := by
      congr 2
      rw [← W_mul_den,← W_mul_den y]
      ring
    _ ≤ b * ((C K + 1) * H (x - y) + lip K b * H (x - y)) := by
      apply mul_le_mul_of_nonneg_left _ hb
      apply (abs_sub _ _).trans
      apply add_le_add (raw_move x y)
      rw [abs_mul,abs_of_nonneg (W_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (W_le _)).trans (den_move hx hy)
    _ = _ := by ring

end BUFM.Cheb
end



end


-- ChClose
section


noncomputable section
namespace BUFM.Cheb
open NumberField Module
open scoped NumberField Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
universe u
variable {K : Type u} [Field K] [NumberField K]

/-- Control of all conjugates when at least one weight contributes. -/
def Close (x y : 𝓞 K) :=
  4 * C K * H (x - y) < H x ∧ (W x ≠ 0 ∨ W y ≠ 0)

theorem Close.delta {x y : 𝓞 K} (h : Close x y) : H (x - y) < H x :=
  lt_of_le_of_lt (le_mul_of_one_le_left (nnH _) (by linarith [C_one K])) h.1

theorem Close.left {x y : 𝓞 K} (h : Close x y) : x ≠ 0 := by
  have hx := (nnH _).trans_lt h.delta
  rintro rfl
  simp at hx

theorem Close.right {x y : 𝓞 K} (h : Close x y) : y ≠ 0 := by
  have hd := h.delta
  rintro rfl
  simp at hd

theorem Close.bounds {x y : 𝓞 K} (h : Close x y) :
    H x ≤ 2 * C K * low x ∧ H x ≤ 2 * C K * low y := by
  have m := (abs_le.mp (H_sub x y)).2
  obtain ⟨a,b⟩ := abs_le.mp (low_move x y)
  have ha := mul_le_mul_of_nonneg_left a (C_pos K).le
  have hb := mul_le_mul_of_nonneg_left b (C_pos K).le
  have hc := le_mul_of_one_le_left (nnH (x - y)) (C_one K)
  rcases h.2 with hx | hy
  · have g : H x ≤ C K * low x := good_W hx
    constructor <;> linarith only [h.1,hb,hc,g,nnH (x - y)]
  · have g : H y ≤ C K * low y := good_W hy
    constructor <;> linarith only [h.1,ha,hc,g,m,nnH (x - y)]

theorem Close.both {x y : 𝓞 K} (h : Close x y) : Good (4 * C K) x ∧ Good (4 * C K) y := by
  obtain ⟨a,b⟩ := h.bounds
  exact ⟨show H x ≤ 4 * C K * low x by linarith [nnH x],
    show H y ≤ 4 * C K * low y by linarith [h.delta,(abs_le.mp (H_sub x y)).1]⟩

theorem Close.lt_low {x y : 𝓞 K} (h : Close x y) : H (x - y) < low x := by
  apply lt_of_mul_lt_mul_left _ (C_pos K).le
  linarith [h.bounds.1,h.1,H_pos h.left]

def relErr (x y : 𝓞 K) := 2 * C K * H (x - y) / H x

theorem Close.rel {x y : 𝓞 K} (h : Close x y) :
    0 ≤ relErr x y ∧ relErr x y ≤ 1 := by
  unfold relErr
  refine ⟨div_nonneg (mul_nonneg (by linarith [C_one K]) (nnH _)) (nnH _),
    (div_le_one (H_pos h.left)).mpr ?_⟩
  linarith [h.1,H_pos h.left]

theorem arch_delta (x y : 𝓞 K) (w : InfinitePlace K) :
    |w (x : K) - w (y : K)| ≤ H (x - y) := by
  apply le_trans _ (arch_le (x - y) w)
  rw [← w.norm_embedding_eq,← w.norm_embedding_eq,← w.norm_embedding_eq]
  change _ ≤ ‖w.embedding ((x : K) - (y : K))‖
  rw [map_sub]
  exact abs_norm_sub_norm_le _ _

end BUFM.Cheb
end

end


-- ChMassRatio
section


noncomputable section
namespace BUFM.Cheb
open NumberField Module
open scoped NumberField Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
universe u
variable {K : Type u} [Field K] [NumberField K]

theorem ratio_mass {x y : 𝓞 K} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ w : InfinitePlace K, w (x : K) ≤ (1 + r) * w (y : K)) :
    mass x ≤ (1 + r) ^ deg K * mass y := by
  rw [mass_prod,mass_prod,deg,← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _)
  intro w _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (apply_nonneg _ _) (h w) _

theorem Close.err_le {x y : 𝓞 K} (h : Close x y) {v : ℝ} (hv : H x ≤ 2 * C K * v) :
    H (x - y) ≤ relErr x y * v := by
  rw [relErr,div_mul_eq_mul_div,le_div_iff₀ (H_pos h.left)]
  apply (mul_le_mul_of_nonneg_left hv (nnH (x - y))).trans
  exact le_of_eq (by ring)

theorem Close.ratios {x y : 𝓞 K} (h : Close x y) :
    mass x ≤ (1 + relErr x y) ^ deg K * mass y ∧
    mass y ≤ (1 + relErr x y) ^ deg K * mass x := by
  constructor
  · refine ratio_mass h.rel.1 fun w ↦ ?_
    have he := h.err_le (h.bounds.2.trans
      (mul_le_mul_of_nonneg_left (low_le _ w) (by linarith [C_one K])))
    linarith only [he,(abs_le.mp (arch_delta x y w)).2]
  · refine ratio_mass h.rel.1 fun w ↦ ?_
    have he := h.err_le (h.bounds.1.trans
      (mul_le_mul_of_nonneg_left (low_le _ w) (by linarith [C_one K])))
    linarith only [he,(abs_le.mp (arch_delta x y w)).1]

theorem small_pow {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (d : ℕ) :
    (1 + r)^d ≤ 1 + 2^d * r := by
  induction d with
  | zero => simp [hr]
  | succ d ih =>
    rw [pow_succ,pow_succ]
    have h : (1 + r) ^ d ≤ 2 ^ d :=
      pow_le_pow_left₀ (by linarith) (by linarith) d
    linarith only [ih, mul_le_mul_of_nonneg_right h hr]

end BUFM.Cheb
end

end


-- LCHerbrandBasic
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file Herbrand/Basic.lean.
Local changes include the imports, Lean syntax and proofs.
-/














set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 3800
set_option linter.unusedSectionVars false

/-!
# Concrete Tate groups and Herbrand quotients for cyclic actions

Let `M` be an additive commutative group and `σ : AddMonoid.End M` an endomorphism with
`σ ^ n = 1` (think of a generator of a cyclic group of order `n` acting on `M`). We put
`D σ = σ - 1` and `N σ n = ∑ i ∈ range n, σ ^ i`, and define the (concrete) Tate groups

* `Herbrand.H0 σ n = ker D ⧸ im N` (`Ĥ⁰`),
* `Herbrand.Hm1 σ n = ker N ⧸ im D` (`Ĥ⁻¹`),

and the Herbrand quotient `Herbrand.herbrand σ n = |Ĥ⁰| / |Ĥ⁻¹| : ℚ` (only meaningful when both
groups are finite; theorems carry finiteness hypotheses).

Both groups are instances of a generic construction `Herbrand.TateQuot P Q = ker P ⧸ im Q` for two
endomorphisms `P`, `Q` (the image is intersected with `ker P`, so that no hypothesis is needed to
form the quotient). When `P ∘ Q = 0 = Q ∘ P` this is the homology of the 2-periodic complex
`⋯ → M →Q M →P M →Q ⋯`, and most results are proved in that generality.

## Main definitions

* `Herbrand.TateQuot P Q`, with functoriality `Herbrand.TateQuot.map` and
  `Herbrand.TateQuot.mapEquiv`.
* `Herbrand.D`, `Herbrand.N`, `Herbrand.H0`, `Herbrand.Hm1`, `Herbrand.herbrand`.
* `Herbrand.ofMonoidEnd`, `Herbrand.unitsEnd`: the endomorphism of `Additive G` induced by an
  endomorphism of a commutative group `G`, resp. of `Additive Rˣ` induced by a ring
  endomorphism of `R`. For instance, for a field automorphism `τ` of `L` of order `n`, use
  `Herbrand.H0 (Herbrand.unitsEnd (τ : L →+* L)) n` (`Ĥ⁰` of `Lˣ`), together with
  `Herbrand.unitsEnd_pow_eq_one`.

## Main results

* `Herbrand.mem_ker_D_iff`, `Herbrand.D_N_apply`, `Herbrand.N_D_apply`: basic identities.
* `Herbrand.subsingleton_H0_iff`, `Herbrand.subsingleton_Hm1_iff`: triviality criteria.
* `Herbrand.card_H0_eq_card_Hm1_of_finite`, `Herbrand.herbrand_eq_one_of_finite`: the Herbrand
  quotient of a finite module is `1`.
* `Herbrand.H0.mapEquiv`, `Herbrand.Hm1.mapEquiv`, `Herbrand.herbrand_congr`: transport along
  equivariant isomorphisms.
-/

open Finset

namespace Herbrand

section Generic

variable {M M' : Type*} [AddCommGroup M] [AddCommGroup M']

/-- The generic "Tate quotient" `ker P ⧸ im Q` (more precisely `ker P ⧸ (im Q ∩ ker P)`) attached
to two endomorphisms `P`, `Q` of `M`. -/
abbrev TateQuot (P Q : M →+ M) : Type _ :=
  AddMonoidHom.ker P ⧸ (AddMonoidHom.range Q).addSubgroupOf (AddMonoidHom.ker P)

namespace TateQuot

variable {P Q : M →+ M} {P' Q' : M' →+ M'}

theorem mk_eq_zero_iff (x : AddMonoidHom.ker P) :
    (x : TateQuot P Q) = 0 ↔ ∃ y, Q y = x := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]

theorem mk_eq_mk_iff (x y : AddMonoidHom.ker P) :
    (x : TateQuot P Q) = y ↔ ∃ z, Q z = (x : M) - y := by
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, mk_eq_zero_iff]
  rfl

theorem subsingleton_iff :
    Subsingleton (TateQuot P Q) ↔ ∀ x, P x = 0 → ∃ y, Q y = x := by
  constructor
  · intro h x hx
    exact (mk_eq_zero_iff (Q := Q) ⟨x, hx⟩).1 (Subsingleton.elim _ _)
  · intro h
    refine ⟨fun a b => ?_⟩
    induction a using QuotientAddGroup.induction_on with | H a => ?_
    induction b using QuotientAddGroup.induction_on with | H b => ?_
    rw [mk_eq_mk_iff]
    exact h _ (by rw [map_sub, a.2, b.2, sub_zero])

/-- `|ker P ⧸ im Q| * |im Q| = |ker P|` when `im Q ⊆ ker P` (as an identity of `Nat.card`s, so
with the convention that infinite cardinals are `0`). -/
theorem card_mul_card_range (hPQ : ∀ y, P (Q y) = 0) :
    Nat.card (TateQuot P Q) * Nat.card (AddMonoidHom.range Q) =
      Nat.card (AddMonoidHom.ker P) := by
  have hle : AddMonoidHom.range Q ≤ AddMonoidHom.ker P := by
    rintro _ ⟨y, rfl⟩
    exact hPQ y
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    ((AddMonoidHom.range Q).addSubgroupOf (AddMonoidHom.ker P)),
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle).toEquiv]

theorem _root_.Herbrand.card_ker_mul_card_range (P : M →+ M) :
    Nat.card (AddMonoidHom.ker P) * Nat.card (AddMonoidHom.range P) = Nat.card M := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (AddMonoidHom.ker P), mul_comm,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange P).toEquiv]

/-- For a finite group, the two Tate quotients of a pair `P`, `Q` with `P ∘ Q = 0 = Q ∘ P` have
the same order. -/
theorem card_eq_of_finite [Finite M] (hPQ : ∀ y, P (Q y) = 0) (hQP : ∀ y, Q (P y) = 0) :
    Nat.card (TateQuot P Q) = Nat.card (TateQuot Q P) := by
  have h1 := card_mul_card_range hPQ
  have h2 := card_mul_card_range hQP
  have h3 := card_ker_mul_card_range P
  have h4 := card_ker_mul_card_range Q
  have hP : 0 < Nat.card (AddMonoidHom.range P) := Nat.card_pos
  have hQ : 0 < Nat.card (AddMonoidHom.range Q) := Nat.card_pos
  have key : Nat.card (TateQuot P Q) * (Nat.card (AddMonoidHom.range Q) *
      Nat.card (AddMonoidHom.range P)) = Nat.card (TateQuot Q P) *
      (Nat.card (AddMonoidHom.range Q) * Nat.card (AddMonoidHom.range P)) := by
    calc _ = Nat.card M := by rw [← h3, ← h1]; ring
      _ = _ := by rw [← h4, ← h2]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hQ hP) key

/-- Functoriality of `TateQuot` along a homomorphism intertwining the endomorphisms. -/
noncomputable def map (f : M →+ M') (hP : ∀ x, f (P x) = P' (f x))
    (hQ : ∀ x, f (Q x) = Q' (f x)) : TateQuot P Q →+ TateQuot P' Q' :=
  QuotientAddGroup.map _ _
    ((f.comp (AddMonoidHom.ker P).subtype).codRestrict (AddMonoidHom.ker P') fun x => by
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, AddSubgroup.coe_subtype,
        Function.comp_apply, ← hP]
      rw [x.2.out, map_zero])
    (by
      rintro x hx
      rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range] at hx
      obtain ⟨y, hy⟩ := hx
      rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
      exact ⟨f y, by simp [← hQ, hy]⟩)

@[simp]
theorem map_mk (f : M →+ M') (hP : ∀ x, f (P x) = P' (f x)) (hQ : ∀ x, f (Q x) = Q' (f x))
    (x : AddMonoidHom.ker P) :
    map f hP hQ (x : TateQuot P Q) =
      ((⟨f x, by rw [AddMonoidHom.mem_ker, ← hP, x.2.out, map_zero]⟩ :
        AddMonoidHom.ker P') : TateQuot P' Q') :=
  rfl

/-- Transport of `TateQuot` along an isomorphism intertwining the endomorphisms. -/
noncomputable def mapEquiv (e : M ≃+ M') (hP : ∀ x, e (P x) = P' (e x))
    (hQ : ∀ x, e (Q x) = Q' (e x)) : TateQuot P Q ≃+ TateQuot P' Q' :=
  have hP' : ∀ x, e.symm (P' x) = P (e.symm x) := fun x => by
    rw [e.symm_apply_eq, hP, e.apply_symm_apply]
  have hQ' : ∀ x, e.symm (Q' x) = Q (e.symm x) := fun x => by
    rw [e.symm_apply_eq, hQ, e.apply_symm_apply]
  { map (e : M →+ M') hP hQ with
    invFun := map (e.symm : M' →+ M) hP' hQ'
    left_inv := fun x => by
      induction x using QuotientAddGroup.induction_on with | H x => ?_
      simp only [ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, map_mk]
      congr 2
      exact e.symm_apply_apply _
    right_inv := fun x => by
      induction x using QuotientAddGroup.induction_on with | H x => ?_
      simp only [ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, map_mk]
      congr 2
      exact e.apply_symm_apply _ }

end TateQuot

end Generic

section Cyclic

variable {M M' : Type*} [AddCommGroup M] [AddCommGroup M']
variable (σ : AddMonoid.End M) (n : ℕ)

/-- `D = σ - 1`. -/
def D : M →+ M := (σ - 1 : AddMonoid.End M)

/-- The norm `N = ∑_{i < n} σ ^ i`. -/
def N : M →+ M := ∑ i ∈ range n, ((σ ^ i : AddMonoid.End M) : M →+ M)

/-- The Tate group `Ĥ⁰ = ker (σ - 1) ⧸ im N`. -/
abbrev H0 : Type _ := TateQuot (D σ) (N σ n)

/-- The Tate group `Ĥ⁻¹ = ker N ⧸ im (σ - 1)`. -/
abbrev Hm1 : Type _ := TateQuot (N σ n) (D σ)

/-- The Herbrand quotient `|Ĥ⁰| / |Ĥ⁻¹|` (meaningful only when both groups are finite). -/
noncomputable def herbrand : ℚ := Nat.card (H0 σ n) / Nat.card (Hm1 σ n)

variable {σ n}

@[simp]
theorem D_apply (x : M) : D σ x = σ x - x := rfl

theorem N_apply (x : M) : N σ n x = ∑ i ∈ range n, (σ ^ i) x := by
  unfold N
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact congrArg (fun z ↦ z + (σ ^ n) x) ih

theorem mem_ker_D_iff {x : M} : x ∈ AddMonoidHom.ker (D σ) ↔ σ x = x := by
  rw [AddMonoidHom.mem_ker, D_apply, sub_eq_zero]

theorem mem_ker_N_iff {x : M} : x ∈ AddMonoidHom.ker (N σ n) ↔ N σ n x = 0 :=
  AddMonoidHom.mem_ker

theorem D_N_apply_eq (x : M) : D σ (N σ n x) = (σ ^ n) x - x := by
  change ((σ - 1) * ∑ i ∈ range n, σ ^ i : AddMonoid.End M) x = _
  rw [mul_geom_sum]
  rfl

theorem N_D_apply_eq (x : M) : N σ n (D σ x) = (σ ^ n) x - x := by
  change ((∑ i ∈ range n, σ ^ i) * (σ - 1) : AddMonoid.End M) x = _
  rw [geom_sum_mul]
  rfl

theorem D_N_apply (hσ : σ ^ n = 1) (x : M) : D σ (N σ n x) = 0 := by
  rw [D_N_apply_eq, hσ, sub_eq_zero]
  rfl

theorem N_D_apply (hσ : σ ^ n = 1) (x : M) : N σ n (D σ x) = 0 := by
  rw [N_D_apply_eq, hσ, sub_eq_zero]
  rfl

theorem N_apply_apply (x : M) : N σ n (σ x) = σ (N σ n x) := by
  change ((∑ i ∈ range n, σ ^ i) * σ : AddMonoid.End M) x =
    (σ * ∑ i ∈ range n, σ ^ i : AddMonoid.End M) x
  rw [Finset.sum_mul, Finset.mul_sum]
  simp only [← pow_succ, ← pow_succ']

theorem subsingleton_H0_iff :
    Subsingleton (H0 σ n) ↔ ∀ x, σ x = x → ∃ y, N σ n y = x := by
  rw [TateQuot.subsingleton_iff]
  simp only [D_apply, sub_eq_zero]

theorem subsingleton_Hm1_iff :
    Subsingleton (Hm1 σ n) ↔ ∀ x, N σ n x = 0 → ∃ y, σ y - y = x := by
  rw [TateQuot.subsingleton_iff]
  simp only [D_apply]

theorem H0.mk_eq_zero_iff (x : AddMonoidHom.ker (D σ)) :
    (x : H0 σ n) = 0 ↔ ∃ y, N σ n y = x :=
  TateQuot.mk_eq_zero_iff x

theorem Hm1.mk_eq_zero_iff (x : AddMonoidHom.ker (N σ n)) :
    (x : Hm1 σ n) = 0 ↔ ∃ y, σ y - y = x :=
  TateQuot.mk_eq_zero_iff x

/-- For a finite module, `|Ĥ⁰| = |Ĥ⁻¹|`. -/
theorem card_H0_eq_card_Hm1_of_finite [Finite M] (hσ : σ ^ n = 1) :
    Nat.card (H0 σ n) = Nat.card (Hm1 σ n) :=
  TateQuot.card_eq_of_finite (D_N_apply hσ) (N_D_apply hσ)

/-- The Herbrand quotient of a finite module is `1`. -/
theorem herbrand_eq_one_of_finite [Finite M] (hσ : σ ^ n = 1) : herbrand σ n = 1 := by
  rw [herbrand, card_H0_eq_card_Hm1_of_finite hσ]
  exact div_self (Nat.cast_ne_zero.2 Nat.card_pos.ne')

/-! ### Equivariant maps -/

section Equivariant

variable {σ' : AddMonoid.End M'}

theorem map_pow_apply (f : M →+ M') (hf : ∀ x, f (σ x) = σ' (f x)) (k : ℕ) (x : M) :
    f ((σ ^ k) x) = (σ' ^ k) (f x) := by
  simp only [AddMonoid.End.coe_pow]
  exact (Function.Semiconj.iterate_right (f := f) hf k x)

theorem map_D_apply (f : M →+ M') (hf : ∀ x, f (σ x) = σ' (f x)) (x : M) :
    f (D σ x) = D σ' (f x) := by
  rw [D_apply, D_apply, map_sub, hf]

theorem map_N_apply (f : M →+ M') (hf : ∀ x, f (σ x) = σ' (f x)) (x : M) :
    f (N σ n x) = N σ' n (f x) := by
  simp only [N_apply, map_sum, map_pow_apply f hf]

theorem pow_eq_one_of_injective (f : M →+ M') (hinj : Function.Injective f)
    (hf : ∀ x, f (σ x) = σ' (f x)) (hσ' : σ' ^ n = 1) : σ ^ n = 1 := by
  apply AddMonoidHom.ext
  intro x
  apply hinj
  rw [map_pow_apply f hf, hσ']
  rfl

theorem pow_eq_one_of_surjective (f : M →+ M') (hsurj : Function.Surjective f)
    (hf : ∀ x, f (σ x) = σ' (f x)) (hσ : σ ^ n = 1) : σ' ^ n = 1 := by
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  rw [← map_pow_apply f hf, hσ]
  rfl

/-- The map `Ĥ⁰(M) → Ĥ⁰(M')` induced by an equivariant homomorphism. -/
noncomputable def H0.map (f : M →+ M') (hf : ∀ x, f (σ x) = σ' (f x)) :
    H0 σ n →+ H0 σ' n :=
  TateQuot.map f (map_D_apply f hf) (map_N_apply f hf)

/-- The map `Ĥ⁻¹(M) → Ĥ⁻¹(M')` induced by an equivariant homomorphism. -/
noncomputable def Hm1.map (f : M →+ M') (hf : ∀ x, f (σ x) = σ' (f x)) :
    Hm1 σ n →+ Hm1 σ' n :=
  TateQuot.map f (map_N_apply f hf) (map_D_apply f hf)

/-- Transport of `Ĥ⁰` along an equivariant isomorphism. -/
noncomputable def H0.mapEquiv (e : M ≃+ M') (he : ∀ x, e (σ x) = σ' (e x)) :
    H0 σ n ≃+ H0 σ' n :=
  TateQuot.mapEquiv e (map_D_apply (e : M →+ M') he) (map_N_apply (e : M →+ M') he)

/-- Transport of `Ĥ⁻¹` along an equivariant isomorphism. -/
noncomputable def Hm1.mapEquiv (e : M ≃+ M') (he : ∀ x, e (σ x) = σ' (e x)) :
    Hm1 σ n ≃+ Hm1 σ' n :=
  TateQuot.mapEquiv e (map_N_apply (e : M →+ M') he) (map_D_apply (e : M →+ M') he)

theorem card_H0_congr (e : M ≃+ M') (he : ∀ x, e (σ x) = σ' (e x)) :
    Nat.card (H0 σ n) = Nat.card (H0 σ' n) :=
  Nat.card_congr (H0.mapEquiv e he).toEquiv

theorem card_Hm1_congr (e : M ≃+ M') (he : ∀ x, e (σ x) = σ' (e x)) :
    Nat.card (Hm1 σ n) = Nat.card (Hm1 σ' n) :=
  Nat.card_congr (Hm1.mapEquiv e he).toEquiv

theorem subsingleton_H0_congr (e : M ≃+ M') (he : ∀ x, e (σ x) = σ' (e x)) :
    Subsingleton (H0 σ n) ↔ Subsingleton (H0 σ' n) :=
  (H0.mapEquiv e he).toEquiv.subsingleton_congr

theorem subsingleton_Hm1_congr (e : M ≃+ M') (he : ∀ x, e (σ x) = σ' (e x)) :
    Subsingleton (Hm1 σ n) ↔ Subsingleton (Hm1 σ' n) :=
  (Hm1.mapEquiv e he).toEquiv.subsingleton_congr

theorem herbrand_congr (e : M ≃+ M') (he : ∀ x, e (σ x) = σ' (e x)) :
    herbrand σ n = herbrand σ' n := by
  rw [herbrand, herbrand, card_H0_congr e he, card_Hm1_congr e he]

end Equivariant

/-! ### Subgroups and quotients -/

section Restrict

variable (σ) (A : AddSubgroup M) (hA : ∀ x ∈ A, σ x ∈ A)

/-- The restriction of `σ` to a `σ`-stable subgroup `A`. -/
def restrict : AddMonoid.End A :=
  ((σ : M →+ M).comp A.subtype).codRestrict A fun x => hA x x.2

/-- The endomorphism of `M ⧸ A` induced by `σ`, for a `σ`-stable subgroup `A`. -/
def quotientEnd : AddMonoid.End (M ⧸ A) :=
  QuotientAddGroup.map A A (σ : M →+ M) fun x hx => hA x hx

variable {σ A}

@[simp]
theorem coe_restrict_apply (x : A) : (restrict σ A hA x : M) = σ x := rfl

@[simp]
theorem quotientEnd_mk (x : M) : quotientEnd σ A hA (x : M ⧸ A) = (σ x : M ⧸ A) := rfl

theorem restrict_pow_eq_one (hσ : σ ^ n = 1) : restrict σ A hA ^ n = 1 :=
  pow_eq_one_of_injective A.subtype Subtype.val_injective (fun _ => rfl) hσ

theorem quotientEnd_pow_eq_one (hσ : σ ^ n = 1) : quotientEnd σ A hA ^ n = 1 :=
  pow_eq_one_of_surjective (QuotientAddGroup.mk' A) (QuotientAddGroup.mk'_surjective A)
    (fun _ => rfl) hσ

end Restrict

end Cyclic

/-! ### Multiplicative groups -/

section Multiplicative

variable {G : Type*} [CommGroup G]

/-- The endomorphism of `Additive G` induced by an endomorphism of the commutative group `G`. -/
def ofMonoidEnd (f : Monoid.End G) : AddMonoid.End (Additive G) := MonoidHom.toAdditive f

@[simp]
theorem ofMonoidEnd_apply (f : Monoid.End G) (x : Additive G) :
    ofMonoidEnd f x = Additive.ofMul (f x.toMul) := rfl

theorem ofMonoidEnd_pow (f : Monoid.End G) (k : ℕ) : ofMonoidEnd f ^ k = ofMonoidEnd (f ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, ih]; rfl

theorem ofMonoidEnd_pow_eq_one {f : Monoid.End G} {n : ℕ} (h : f ^ n = 1) :
    ofMonoidEnd f ^ n = 1 := by
  rw [ofMonoidEnd_pow, h]
  rfl

variable {R : Type*} [CommMonoid R]

/-- The endomorphism of `Additive Rˣ` induced by a monoid endomorphism of `R` (e.g. a ring
endomorphism, via `RingHom.toMonoidHom`). -/
def unitsEnd (f : R →* R) : AddMonoid.End (Additive Rˣ) := ofMonoidEnd (Units.map f)

@[simp]
theorem coe_toMul_unitsEnd_apply (f : R →* R) (x : Additive Rˣ) :
    ((unitsEnd f x).toMul : R) = f (x.toMul : R) := rfl

theorem unitsEnd_pow_eq_one {f : R →* R} {n : ℕ} (h : ∀ x, f^[n] x = x) :
    unitsEnd f ^ n = 1 := by
  apply ofMonoidEnd_pow_eq_one
  apply MonoidHom.ext
  intro x
  rw [Monoid.End.coe_pow]
  have : (fun u : Rˣ => (u : R)) ∘ (Units.map f)^[n] = f^[n] ∘ fun u : Rˣ => (u : R) :=
    Function.Semiconj.iterate_right (f := fun u : Rˣ => (u : R)) (fun _ => rfl) n |>.comp_eq
  apply Units.ext
  exact (congrFun this x).trans (h x)

end Multiplicative

end Herbrand

end


-- LCHerbrandExact
section
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Adapted for BUFM, Lean 4.19. Original file Herbrand/Exact.lean.
Local changes include the imports, Lean syntax and proofs.
-/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 3800
set_option linter.unusedSectionVars false

/-!
# Multiplicativity of the Herbrand quotient in short exact sequences

Let `0 → A →i B →π C → 0` be a short exact sequence of additive commutative groups compatible
with endomorphisms `σ_A`, `σ_B`, `σ_C` (with `σ_B ^ n = 1`). We construct the exact hexagon

`Ĥ⁰(A) → Ĥ⁰(B) → Ĥ⁰(C) →δ Ĥ⁻¹(A) → Ĥ⁻¹(B) → Ĥ⁻¹(C) →δ Ĥ⁰(A)`

and deduce `|Ĥ⁰(B)| |Ĥ⁻¹(A)| |Ĥ⁻¹(C)| = |Ĥ⁻¹(B)| |Ĥ⁰(A)| |Ĥ⁰(C)|`, i.e. `h(B) = h(A) h(C)`.

Everything is done for the generic Tate quotients `TateQuot P Q = ker P ⧸ im Q` of a pair of
endomorphisms with `P ∘ Q = 0 = Q ∘ P` on `B`: the structure `Herbrand.SES` bundles the short
exact sequence, and `Herbrand.SES.swap` exchanges the roles of `P` and `Q`, so that only three
exactness statements have to be proved (`SES.exact_mapB`, `SES.exact_mapC`, `SES.exact_delta`).

## Main results

* `Herbrand.card_mul_card_eq_of_hexagon`: for an exact cycle of six groups, the alternating
  product of the orders is `1`.
* `Herbrand.card_H0_mul_card_Hm1_eq`: the cardinality identity for a short exact sequence.
* `Herbrand.finite_H0_of_ses`, `Herbrand.finite_Hm1_of_ses`: finiteness of the middle term.
* `Herbrand.herbrand_eq_mul_of_ses`: `h(B) = h(A) h(C)`.
* `Herbrand.herbrand_eq_of_finite_quotient`: `h(B) = h(A)` when `A ≤ B` has finite index.
-/

open Function

namespace Herbrand

/-! ### Exact sequences of finite groups -/

section ExactCard

variable {X Y Z : Type*} [AddGroup X] [AddGroup Y] [AddGroup Z]

theorem card_eq_card_range_mul_card_range (f : X →+ Y) (g : Y →+ Z)
    (h : f.range = g.ker) : Nat.card Y = Nat.card f.range * Nat.card g.range := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker, mul_comm,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv, h]

theorem finite_of_exact [Finite X] [Finite Z] (f : X →+ Y) (g : Y →+ Z)
    (h : f.range = g.ker) : Finite Y := by
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  apply Nat.finite_of_card_ne_zero
  rw [card_eq_card_range_mul_card_range f g h]
  exact Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'

/-- For an exact cycle `G₀ → G₁ → ⋯ → G₅ → G₀` of groups, the alternating product of the orders
is `1` (as an identity of `Nat.card`s, valid without finiteness hypotheses). -/
theorem card_mul_card_eq_of_hexagon {G₀ G₁ G₂ G₃ G₄ G₅ : Type*} [AddGroup G₀] [AddGroup G₁]
    [AddGroup G₂] [AddGroup G₃] [AddGroup G₄] [AddGroup G₅]
    (f₀ : G₀ →+ G₁) (f₁ : G₁ →+ G₂) (f₂ : G₂ →+ G₃) (f₃ : G₃ →+ G₄) (f₄ : G₄ →+ G₅)
    (f₅ : G₅ →+ G₀) (h₀ : f₅.range = f₀.ker) (h₁ : f₀.range = f₁.ker) (h₂ : f₁.range = f₂.ker)
    (h₃ : f₂.range = f₃.ker) (h₄ : f₃.range = f₄.ker) (h₅ : f₄.range = f₅.ker) :
    Nat.card G₀ * Nat.card G₂ * Nat.card G₄ = Nat.card G₁ * Nat.card G₃ * Nat.card G₅ := by
  rw [card_eq_card_range_mul_card_range _ _ h₀, card_eq_card_range_mul_card_range _ _ h₁,
    card_eq_card_range_mul_card_range _ _ h₂, card_eq_card_range_mul_card_range _ _ h₃,
    card_eq_card_range_mul_card_range _ _ h₄, card_eq_card_range_mul_card_range _ _ h₅]
  ring

end ExactCard

/-! ### The exact hexagon for generic Tate quotients -/

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- A short exact sequence `0 → A → B → C → 0` compatible with pairs of endomorphisms
`(P_A, Q_A)`, `(P_B, Q_B)`, `(P_C, Q_C)`, where `P_B ∘ Q_B = 0 = Q_B ∘ P_B`. -/
structure SES (PA QA : A →+ A) (PB QB : B →+ B) (PC QC : C →+ C) where
  /-- The injection `A → B`. -/
  i : A →+ B
  /-- The surjection `B → C`. -/
  π : B →+ C
  inj : Injective i
  surj : Surjective π
  exact : i.range = π.ker
  iP : ∀ x, i (PA x) = PB (i x)
  iQ : ∀ x, i (QA x) = QB (i x)
  πP : ∀ x, π (PB x) = PC (π x)
  πQ : ∀ x, π (QB x) = QC (π x)
  PQ : ∀ x, PB (QB x) = 0
  QP : ∀ x, QB (PB x) = 0

namespace SES

variable {PA QA : A →+ A} {PB QB : B →+ B} {PC QC : C →+ C}
variable (S : SES PA QA PB QB PC QC)

/-- Exchange the roles of `P` and `Q`. -/
def swap : SES QA PA QB PB QC PC where
  i := S.i
  π := S.π
  inj := S.inj
  surj := S.surj
  exact := S.exact
  iP := S.iQ
  iQ := S.iP
  πP := S.πQ
  πQ := S.πP
  PQ := S.QP
  QP := S.PQ

theorem exists_of_π_eq_zero {b : B} (hb : S.π b = 0) : ∃ a, S.i a = b := by
  have : b ∈ S.i.range := S.exact ▸ hb
  exact this

theorem π_i (a : A) : S.π (S.i a) = 0 := by
  have : S.i a ∈ S.π.ker := S.exact ▸ ⟨a, rfl⟩
  exact this

/-- `Ĥ(A) → Ĥ(B)`. -/
noncomputable def mapA : TateQuot PA QA →+ TateQuot PB QB := TateQuot.map S.i S.iP S.iQ

/-- `Ĥ(B) → Ĥ(C)`. -/
noncomputable def mapB : TateQuot PB QB →+ TateQuot PC QC := TateQuot.map S.π S.πP S.πQ

theorem exists_delta (c : AddMonoidHom.ker PC) :
    ∃ a : AddMonoidHom.ker QA, ∃ b, S.π b = c ∧ S.i a = PB b := by
  obtain ⟨b, hb⟩ := S.surj c
  have h1 : S.π (PB b) = 0 := by rw [S.πP, hb]; exact c.2
  obtain ⟨a, ha⟩ := S.exists_of_π_eq_zero h1
  refine ⟨⟨a, ?_⟩, b, hb, ha⟩
  apply S.inj
  rw [map_zero, S.iQ, ha, S.QP]

/-- The connecting map on representatives. -/
noncomputable def deltaAux (c : AddMonoidHom.ker PC) : TateQuot QA PA :=
  ((S.exists_delta c).choose : TateQuot QA PA)

theorem deltaAux_eq {c : AddMonoidHom.ker PC} (a : AddMonoidHom.ker QA) (b : B)
    (hb : S.π b = c) (ha : S.i a = PB b) : S.deltaAux c = (a : TateQuot QA PA) := by
  obtain ⟨b', hb', ha'⟩ := (S.exists_delta c).choose_spec
  rw [deltaAux, TateQuot.mk_eq_mk_iff]
  obtain ⟨x, hx⟩ := S.exists_of_π_eq_zero (b := b' - b) (by rw [map_sub, hb, hb', sub_self])
  refine ⟨x, S.inj ?_⟩
  rw [S.iP, hx, map_sub, map_sub, ha, ha']

/-- The connecting homomorphism `δ : Ĥ_{(P,Q)}(C) → Ĥ_{(Q,P)}(A)`. -/
noncomputable def delta : TateQuot PC QC →+ TateQuot QA PA :=
  QuotientAddGroup.lift _
    { toFun := S.deltaAux
      map_zero' := by
        rw [S.deltaAux_eq 0 0 (map_zero _) (by simp)]
        rfl
      map_add' := fun c₁ c₂ => by
        obtain ⟨a₁, b₁, hb₁, ha₁⟩ := S.exists_delta c₁
        obtain ⟨a₂, b₂, hb₂, ha₂⟩ := S.exists_delta c₂
        rw [S.deltaAux_eq a₁ b₁ hb₁ ha₁, S.deltaAux_eq a₂ b₂ hb₂ ha₂,
          S.deltaAux_eq (a₁ + a₂) (b₁ + b₂) (by rw [map_add, hb₁, hb₂]; rfl)
            (by rw [AddSubgroup.coe_add, map_add, map_add, ha₁, ha₂])]
        rfl }
    (by
      intro c hc
      rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range] at hc
      obtain ⟨c', hc'⟩ := hc
      obtain ⟨b', rfl⟩ := S.surj c'
      rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        S.deltaAux_eq 0 (QB b') (by rw [S.πQ, hc']) (by simp [S.PQ])]
      rfl)

theorem delta_mk {c : AddMonoidHom.ker PC} (a : AddMonoidHom.ker QA) (b : B)
    (hb : S.π b = c) (ha : S.i a = PB b) : S.delta (c : TateQuot PC QC) = (a : TateQuot QA PA) :=
  S.deltaAux_eq a b hb ha

/-- Exactness at `Ĥ(B)`. -/
theorem exact_mapB : S.mapA.range = S.mapB.ker := by
  ext x
  induction x using QuotientAddGroup.induction_on with | H b => ?_
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, mapB, TateQuot.map_mk,
    TateQuot.mk_eq_zero_iff]
  constructor
  · rintro ⟨y, hy⟩
    induction y using QuotientAddGroup.induction_on with | H a => ?_
    rw [mapA, TateQuot.map_mk, TateQuot.mk_eq_mk_iff] at hy
    obtain ⟨z, hz⟩ := hy
    refine ⟨-S.π z, ?_⟩
    simp [← S.πQ, hz, S.π_i]
  · rintro ⟨c', hc'⟩
    obtain ⟨b', rfl⟩ := S.surj c'
    obtain ⟨a, ha⟩ := S.exists_of_π_eq_zero (b := b - QB b')
      (by rw [map_sub, S.πQ, hc']; exact sub_self _)
    refine ⟨((⟨a, ?_⟩ : AddMonoidHom.ker PA) : TateQuot PA QA), ?_⟩
    · apply S.inj
      rw [map_zero, S.iP, ha, map_sub, S.PQ, AddMonoidHom.mem_ker.1 b.2, sub_zero]
    · rw [mapA, TateQuot.map_mk, TateQuot.mk_eq_mk_iff]
      exact ⟨-b', by simp [ha]⟩

/-- Exactness at `Ĥ(C)`. -/
theorem exact_mapC : S.mapB.range = S.delta.ker := by
  ext x
  induction x using QuotientAddGroup.induction_on with | H c => ?_
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨y, hy⟩
    induction y using QuotientAddGroup.induction_on with | H b => ?_
    rw [← hy, mapB, TateQuot.map_mk, S.delta_mk 0 b rfl (by simp [AddMonoidHom.mem_ker.1 b.2])]
    rfl
  · intro h
    obtain ⟨a, b, hb, ha⟩ := S.exists_delta c
    rw [S.delta_mk a b hb ha, TateQuot.mk_eq_zero_iff] at h
    obtain ⟨a', ha'⟩ := h
    refine ⟨((⟨b - S.i a', ?_⟩ : AddMonoidHom.ker PB) : TateQuot PB QB), ?_⟩
    · rw [AddMonoidHom.mem_ker, map_sub, ← S.iP, ha', ← ha, sub_self]
    · rw [mapB, TateQuot.map_mk]
      congr 1
      ext
      simp [S.π_i, hb]

/-- Exactness at `Ĥ_{(Q,P)}(A)`. -/
theorem exact_delta : S.delta.range = S.swap.mapA.ker := by
  ext x
  induction x using QuotientAddGroup.induction_on with | H a => ?_
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, mapA, TateQuot.map_mk,
    TateQuot.mk_eq_zero_iff]
  constructor
  · rintro ⟨y, hy⟩
    induction y using QuotientAddGroup.induction_on with | H c => ?_
    obtain ⟨a', b, hb, ha'⟩ := S.exists_delta c
    rw [S.delta_mk a' b hb ha', TateQuot.mk_eq_mk_iff] at hy
    obtain ⟨z, hz⟩ := hy
    refine ⟨b - S.i z, ?_⟩
    change PB (b - S.i z) = S.i a
    rw [map_sub, ← S.iP, hz, map_sub, ← ha', sub_sub_cancel]
  · rintro ⟨b, hb⟩
    refine ⟨((⟨S.π b, ?_⟩ : AddMonoidHom.ker PC) : TateQuot PC QC), ?_⟩
    · rw [AddMonoidHom.mem_ker, ← S.πP]
      change S.π (PB b) = 0
      rw [show PB b = S.i a from hb, S.π_i]
    · exact S.delta_mk a b rfl hb.symm

/-- The cardinality identity coming from the exact hexagon. -/
theorem card_mul_card_eq (S : SES PA QA PB QB PC QC) :
    Nat.card (TateQuot PA QA) * Nat.card (TateQuot PC QC) * Nat.card (TateQuot QB PB) =
      Nat.card (TateQuot PB QB) * Nat.card (TateQuot QA PA) * Nat.card (TateQuot QC PC) :=
  card_mul_card_eq_of_hexagon S.mapA S.mapB S.delta S.swap.mapA S.swap.mapB S.swap.delta
    S.swap.exact_delta S.exact_mapB S.exact_mapC S.exact_delta S.swap.exact_mapB
    S.swap.exact_mapC

theorem finite_B (S : SES PA QA PB QB PC QC) [Finite (TateQuot PA QA)] [Finite (TateQuot PC QC)] :
    Finite (TateQuot PB QB) :=
  finite_of_exact S.mapA S.mapB S.exact_mapB

end SES

/-! ### Short exact sequences of cyclic modules -/

section Cyclic

variable {σA : AddMonoid.End A} {σB : AddMonoid.End B} {σC : AddMonoid.End C} {n : ℕ}

/-- The `SES` of generic Tate quotients `(D, N)` attached to a short exact sequence of modules
with compatible endomorphisms. -/
def SES.ofCyclic (hσB : σB ^ n = 1) (i : A →+ B) (π : B →+ C) (hi : Injective i)
    (hπ : Surjective π) (hex : i.range = π.ker) (hiσ : ∀ x, i (σA x) = σB (i x))
    (hπσ : ∀ x, π (σB x) = σC (π x)) :
    SES (D σA) (N σA n) (D σB) (N σB n) (D σC) (N σC n) where
  i := i
  π := π
  inj := hi
  surj := hπ
  exact := hex
  iP := map_D_apply i hiσ
  iQ := map_N_apply i hiσ
  πP := map_D_apply π hπσ
  πQ := map_N_apply π hπσ
  PQ := D_N_apply hσB
  QP := N_D_apply hσB

variable (hσB : σB ^ n = 1) (i : A →+ B) (π : B →+ C) (hi : Injective i) (hπ : Surjective π)
  (hex : i.range = π.ker) (hiσ : ∀ x, i (σA x) = σB (i x)) (hπσ : ∀ x, π (σB x) = σC (π x))
include hσB hi hπ hex hiσ hπσ

/-- For a short exact sequence `0 → A → B → C → 0` of modules with compatible endomorphisms,
`|Ĥ⁰(B)| |Ĥ⁻¹(A)| |Ĥ⁻¹(C)| = |Ĥ⁻¹(B)| |Ĥ⁰(A)| |Ĥ⁰(C)|` (as `Nat.card`s; this is unconditional,
but only meaningful when all groups are finite). -/
theorem card_H0_mul_card_Hm1_eq :
    Nat.card (H0 σB n) * Nat.card (Hm1 σA n) * Nat.card (Hm1 σC n) =
      Nat.card (Hm1 σB n) * Nat.card (H0 σA n) * Nat.card (H0 σC n) := by
  have := (SES.ofCyclic hσB i π hi hπ hex hiσ hπσ).card_mul_card_eq
  simp only [H0, Hm1] at this ⊢
  linarith

theorem finite_H0_of_ses [Finite (H0 σA n)] [Finite (H0 σC n)] : Finite (H0 σB n) :=
  (SES.ofCyclic hσB i π hi hπ hex hiσ hπσ).finite_B

theorem finite_Hm1_of_ses [Finite (Hm1 σA n)] [Finite (Hm1 σC n)] : Finite (Hm1 σB n) :=
  (SES.ofCyclic hσB i π hi hπ hex hiσ hπσ).swap.finite_B

/-- The Herbrand quotient is multiplicative in short exact sequences. -/
theorem herbrand_eq_mul_of_ses [Finite (H0 σA n)] [Finite (Hm1 σA n)] [Finite (H0 σC n)]
    [Finite (Hm1 σC n)] : herbrand σB n = herbrand σA n * herbrand σC n := by
  have := finite_Hm1_of_ses hσB i π hi hπ hex hiσ hπσ
  have key := card_H0_mul_card_Hm1_eq hσB i π hi hπ hex hiσ hπσ
  have h1 : (Nat.card (Hm1 σA n) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h2 : (Nat.card (Hm1 σB n) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h3 : (Nat.card (Hm1 σC n) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [herbrand, herbrand, herbrand, div_mul_div_comm, div_eq_div_iff h2 (mul_ne_zero h1 h3)]
  exact_mod_cast (by linarith [key] : _)

end Cyclic

/-! ### Subgroups of finite index -/

section FiniteIndex

variable {M : Type*} [AddCommGroup M] {σ : AddMonoid.End M} {n : ℕ}
variable (hσ : σ ^ n = 1) (A : AddSubgroup M) (hA : ∀ x ∈ A, σ x ∈ A)

theorem range_subtype_eq_ker_mk' : A.subtype.range = (QuotientAddGroup.mk' A).ker := by
  rw [AddSubgroup.range_subtype, QuotientAddGroup.ker_mk']

include hσ

theorem finite_H0_of_finite_quotient [Finite (M ⧸ A)] [Finite (H0 (restrict σ A hA) n)] :
    Finite (H0 σ n) :=
  finite_H0_of_ses hσ A.subtype (QuotientAddGroup.mk' A) Subtype.val_injective
    (QuotientAddGroup.mk'_surjective A) (range_subtype_eq_ker_mk' A)
    (σA := restrict σ A hA) (σC := quotientEnd σ A hA) (fun _ => rfl) (fun _ => rfl)

theorem finite_Hm1_of_finite_quotient [Finite (M ⧸ A)] [Finite (Hm1 (restrict σ A hA) n)] :
    Finite (Hm1 σ n) :=
  finite_Hm1_of_ses hσ A.subtype (QuotientAddGroup.mk' A) Subtype.val_injective
    (QuotientAddGroup.mk'_surjective A) (range_subtype_eq_ker_mk' A)
    (σA := restrict σ A hA) (σC := quotientEnd σ A hA) (fun _ => rfl) (fun _ => rfl)

/-- Passing to a `σ`-stable subgroup of finite index does not change the Herbrand quotient. -/
theorem herbrand_eq_of_finite_quotient [Finite (M ⧸ A)] [Finite (H0 (restrict σ A hA) n)]
    [Finite (Hm1 (restrict σ A hA) n)] : herbrand σ n = herbrand (restrict σ A hA) n := by
  rw [herbrand_eq_mul_of_ses hσ A.subtype (QuotientAddGroup.mk' A) Subtype.val_injective
    (QuotientAddGroup.mk'_surjective A) (range_subtype_eq_ker_mk' A)
    (σA := restrict σ A hA) (σC := quotientEnd σ A hA) (fun _ => rfl) (fun _ => rfl),
    herbrand_eq_one_of_finite (quotientEnd_pow_eq_one hA hσ), mul_one]

end FiniteIndex

end Herbrand

end
