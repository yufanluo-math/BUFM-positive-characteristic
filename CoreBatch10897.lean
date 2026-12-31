import CoreBatch10887
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Topology.Instances.Matrix
import CoreBatch10018
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.LinearAlgebra.Trace


-- GKSymmetricConjugator
section






set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
open Polynomial
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
open Submodule.IsPrincipal
theorem socle_contains {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {p : R} (hp : Irreducible p) (n : ℕ) {a : R} (ha : ¬ p^(n+1) ∣ a) :
    ∃ b c : R, b * a + c * p^(n+1) = p^n := by
  let I := Ideal.span {a,p^(n+1)}
  have hi (x : R) : x ∈ I ↔ generator I ∣ x := by
    rw [← Ideal.mem_span_singleton]
    exact Iff.of_eq (congrArg (x ∈ ·) (span_singleton_generator I).symm)
  have hd : generator I ∣ p^(n+1) :=
    (hi _).mp (Ideal.subset_span (by simp))
  obtain ⟨j,hj,he⟩ := (dvd_prime_pow hp.prime _).mp hd
  have hs : j ≤ n := by
    by_contra! hn
    have e : j = n+1 := by omega
    exact ha (e ▸ he.dvd'.trans ((hi a).mp (Ideal.subset_span (by simp))))
  exact Ideal.mem_span_pair.mp ((hi _).mpr (he.dvd.trans (pow_dvd_pow p hs)))

abbrev Primary (p : F[X]) (e : ℕ) := F[X] ⧸ Ideal.span {p^e}

theorem primary_pair {p : F[X]} (hp : Irreducible p) (e : ℕ) :
    ∃ f : Module.Dual F (Primary p e), ∀ x : Primary p e, (∀ y, f (x*y) = 0) → x = 0 := by
  cases e with
  | zero =>
    refine ⟨0,fun x _ ↦ ?_⟩
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr (by simp)
  | succ n =>
    let q : F[X] →+* Primary p (n+1) := Ideal.Quotient.mk _
    have hq : q (p^n) ≠ 0 := by
      rw [Ne,show q (p^n) = 0 ↔ _ from Ideal.Quotient.eq_zero_iff_dvd _ _,
        pow_dvd_pow_iff hp.ne_zero hp.not_isUnit]
      omega
    obtain ⟨f,hf⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff F _).mp hq)
    refine ⟨f,fun x hx ↦ ?_⟩
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Classical.byContradiction
    intro h
    obtain ⟨b,c,hb⟩ := socle_contains (a:=a) hp n (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr h)
    have hz : q (p^(n+1)) = 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
    apply hf
    rw [← hb,map_add,map_mul,map_mul,hz,mul_zero,add_zero,mul_comm]
    exact hx (q b)

end BUFM.Jacquet.Transpose
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
open Polynomial
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
variable {I : Type v} [Fintype I] {p : I → F[X]} {e : I → ℕ}

theorem primary_sum (hp : ∀ i, Irreducible (p i)) (e : I → ℕ) :
    ∃ B : LinearMap.BilinForm F (∀ i, Primary (p i) (e i)),
      B.Nondegenerate ∧ (∀ x y, B x y = B y x) ∧ ∀ x y, B ((X : F[X]) • x) y = B x ((X : F[X]) • y) := by
  choose f hf using fun i ↦ primary_pair (hp i) (e i)
  let B : LinearMap.BilinForm F (∀ i, Primary (p i) (e i)) :=
    LinearMap.mk₂ F (fun x y ↦ ∑ i, f i (x i * y i))
      (by intros; simp only [Pi.add_apply,add_mul,map_add,Finset.sum_add_distrib])
      (by intros; simp only [Pi.smul_apply,smul_mul_assoc,map_smul,Finset.smul_sum])
      (by intros; simp only [Pi.add_apply,mul_add,map_add,Finset.sum_add_distrib])
      (by intros; simp only [Pi.smul_apply,mul_smul_comm,map_smul,Finset.smul_sum])
  refine ⟨B,?_,?_,?_⟩
  · intro x hx
    funext i
    apply hf i
    intro y
    have h := hx (Pi.single i y)
    change (∑ j, f j (x j * (Pi.single i y : ∀ k, Primary (p k) (e k)) j)) = 0 at h
    rw [Finset.sum_eq_single i] at h
    · simpa only [Pi.single_eq_same] using h
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj,mul_zero,map_zero]
    simp
  · intro x y
    change (∑ i, f i (x i * y i)) = ∑ i, f i (y i * x i)
    simp_rw [mul_comm]
  · intro x y
    change (∑ i, f i (((X : F[X]) • x i) * y i)) = ∑ i, f i (x i * ((X : F[X]) • y i))
    simp_rw [smul_mul_assoc,mul_smul_comm]

end BUFM.Jacquet.Transpose
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
open Polynomial
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
variable [FiniteDimensional F V]
theorem torsion_end (a : Module.End F V) : Module.IsTorsion F[X] (AEval F V a) := by
  intro x
  refine ⟨⟨minpoly F a,mem_nonZeroDivisors_iff_ne_zero.mpr (minpoly.ne_zero_of_finite F a)⟩,?_⟩
  change minpoly F a • x = 0
  apply (AEval.of F V a).symm.injective
  rw [AEval.of_symm_smul,minpoly.aeval,zero_smul,map_zero]

theorem symmetric_pair (a : Module.End F V) :
    ∃ B : LinearMap.BilinForm F V,
      B.Nondegenerate ∧ (∀ x y, B x y = B y x) ∧ ∀ x y, B (a x) y = B x (a y) := by
  let E := AEval.of F V a
  letI : Module.Finite F (AEval F V a) := Module.Finite.equiv E
  letI := Module.Finite.of_restrictScalars_finite F F[X] (AEval F V a)
  obtain ⟨I,hI,p,hp,e,⟨L⟩⟩ := Module.equiv_directSum_of_isTorsion (torsion_end a)
  let R := L.trans (DirectSum.linearEquivFunOnFintype F[X] I (fun i ↦ Primary (p i) (e i)))
  let J := E.trans (R.restrictScalars F)
  obtain ⟨B,hB,hs,hX⟩ := primary_sum hp e
  have he (x : V) : E (a x) = (X : F[X]) • E x := by
    apply E.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    unfold E
    rw [AEval.of_symm_smul,LinearEquiv.symm_apply_apply,aeval_X]
    rfl
  have ht (x : V) : J (a x) = (X : F[X]) • J x := by
    change R (E (a x)) = _ • R (E x)
    rw [he,map_smul]
  refine ⟨B.comp J.toLinearMap J.toLinearMap,?_,fun x y ↦ hs _ _,?_⟩
  · intro x hx
    apply J.injective
    rw [map_zero]
    apply hB
    intro y
    obtain ⟨z,rfl⟩ := J.surjective y
    exact hx z
  intro x y
  change B (J (a x)) (J y) = B (J x) (J (a y))
  rw [ht,ht,hX]

end BUFM.Jacquet.Transpose
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
open Polynomial
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
theorem symmetric_conjugator {I : Type u} [Fintype I] [DecidableEq I] (a : Matrix I I F) :
    ∃ s : GL I F, s.valᵀ = s.val ∧ s.val * a = aᵀ * s.val := by
  obtain ⟨B,hB,hs,ht⟩ := symmetric_pair (Matrix.toLin' a)
  let b := LinearMap.BilinForm.toMatrix' B
  have hu : IsUnit b := (Matrix.isUnit_iff_isUnit_det b).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.nondegenerate_iff_det_ne_zero.mp hB.toMatrix'))
  refine ⟨hu.unit,?_,?_⟩
  · change bᵀ = b
    ext i j
    rw [transpose_apply]
    simp only [b,LinearMap.BilinForm.toMatrix'_apply]
    exact hs _ _
  have e : B.compRight a.toLin' = B.compLeft a.toLin' :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ (ht x y).symm
  have H := congrArg LinearMap.BilinForm.toMatrix' e
  rw [LinearMap.BilinForm.toMatrix'_compRight,LinearMap.BilinForm.toMatrix'_compLeft,
      LinearMap.toMatrix'_toLin'] at H
  exact H

#print axioms symmetric_conjugator

end BUFM.Jacquet.Transpose
end


end


-- GKRankFiltration
section




set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
open Polynomial
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
/-- Change coordinates before comparing kernels, without choosing minors. -/
theorem split_operator (T : Module.End F V) :
    ∃ b : Module.End F V, ∀ v : V, T (b (T v)) = T v := by
  obtain ⟨f,hf⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨b,hb⟩ := f.exists_extend
  refine ⟨b,fun v ↦ ?_⟩
  have e : b (T v) = f (T.rangeRestrict v) := LinearMap.congr_fun hb (T.rangeRestrict v)
  rw [e]
  exact congrArg Subtype.val (LinearMap.congr_fun hf (T.rangeRestrict v))

open LinearMap
def adjust (T b L : Module.End F V) : Module.End F V :=
  LinearMap.id + b.comp (L - T)

@[simp] theorem adjust_initial (T b : Module.End F V) :
    adjust T b T = LinearMap.id := by simp [adjust]

theorem adjusted_kernel [FiniteDimensional F V] (T b L : Module.End F V)
    (hb : ∀ x, T (b (T x)) = T x) (hs : Function.Surjective (adjust T b L))
    (hr : finrank F (range L) ≤ finrank F (range T)) :
    ker L = ker (T.comp (adjust T b L)) := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    change L x = 0 at hx
    rw [LinearMap.mem_ker,LinearMap.comp_apply,adjust,LinearMap.add_apply,LinearMap.id_apply,LinearMap.comp_apply,LinearMap.sub_apply,
      hx,zero_sub,map_neg,map_add,map_neg,hb,add_neg_cancel]
  have e := (T.comp (adjust T b L)).finrank_range_add_finrank_ker
  rw [range_comp_of_range_eq_top _ (range_eq_top.mpr hs)] at e
  exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right hr _).trans
    (e.le.trans (L.finrank_range_add_finrank_ker.symm.le)))

end BUFM.Jacquet.Transpose
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 134000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {F I : Type u} [Field F] [Fintype I] [DecidableEq I]
variable {A B : Matrix I I F}
variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] 
variable {S : Type v} [TopologicalSpace S]

theorem repr_std (B : Matrix I I F) (ij : I × I) :
    (Matrix.stdBasis F I I).repr B ij = B ij.1 ij.2 := by
  rcases ij with ⟨i,j⟩
  simp [Matrix.stdBasis]

theorem apply_cont {A : S → Matrix (I × I) (I × I) F} {M : S → Matrix I I F}
    {s : S} (hA : ContinuousAt A s) (hM : ContinuousAt M s) :
    ContinuousAt (fun y ↦ Matrix.toLin (Matrix.stdBasis F I I) (Matrix.stdBasis F I I)
      (A y) (M y)) s := by
  have hc : Continuous (fun p : Matrix (I × I) (I × I) F × Matrix I I F ↦
      Matrix.toLin (Matrix.stdBasis F I I) (Matrix.stdBasis F I I) p.1 p.2) := by
    let T := Matrix (I × I) (I × I) F × Matrix I I F
    have hr : Continuous (fun p : T ↦ ⇑((Matrix.stdBasis F I I).repr p.2)) := by
      apply continuous_pi
      intro j
      simp only [repr_std]
      exact continuous_snd.matrix_elem _ _
    have hm := Continuous.matrix_mulVec (A:=fun p : T ↦ p.1) continuous_fst hr
    simp only [Matrix.toLin_apply]
    apply continuous_finset_sum
    intro i _
    exact ((continuous_apply i).comp hm).smul continuous_const
  have ht := hc.continuousAt.comp (hA.prodMk hM)
  exact ht

theorem continuous_op (T : Module.End F (Matrix I I F)) : Continuous T := by
  let b := Matrix.stdBasis F I I
  apply continuous_iff_continuousAt.mpr
  intro M
  have e := apply_cont (A:=fun _ : Matrix I I F ↦ LinearMap.toMatrix b b T)
    (M:=id) (s:=M) continuousAt_const continuousAt_id
  simp only [b,toLin_toMatrix,id_eq] at e
  exact e

variable [HasContinuousInv₀ F]
theorem cont_inverse {A : S → Matrix I I F} {s : S} (hA : ContinuousAt A s)
    (hd : (A s).det ≠ 0) : ContinuousAt (fun x ↦ (A x)⁻¹) s := by
  have hi : ContinuousAt Ring.inverse (A s).det := by
    rw [show (Ring.inverse : F → F) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hd
  exact (continuousAt_matrix_inv _ hi).comp hA

theorem solve_near {f : S → Module.End F (Matrix I I F)} {s : S}
    (hf : ∀ M, ContinuousAt (fun t ↦ f t M) s) (hs : f s = LinearMap.id)
    (M : Matrix I I F) :
    ∃ g : S → Matrix I I F, ContinuousAt g s ∧ g s = M ∧
      ∀ᶠ t in 𝓝 s, Function.Surjective (f t) ∧ f t (g t) = M := by
  let b := Matrix.stdBasis F I I
  let C := fun x ↦ LinearMap.toMatrix b b (f x)
  have hc : ContinuousAt C s := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    simp only [C,b,LinearMap.toMatrix_apply,repr_std]
    exact continuousAt_pi.mp (continuousAt_pi.mp (hf (b j)) i.1) i.2
  have e : C s = 1 := by simp only [C,hs,LinearMap.toMatrix_id]
  have hd : (C s).det ≠ 0 := by rw [e,Matrix.det_one]; exact one_ne_zero
  refine ⟨fun x ↦ Matrix.toLin b b (C x)⁻¹ M,
    apply_cont (cont_inverse hc hd) continuousAt_const,?_,?_⟩
  · simp [e]
  have hd' : ContinuousAt (fun y ↦ (C y).det) s := continuous_id.matrix_det.continuousAt.comp hc
  filter_upwards [hd'.eventually_ne hd] with t ht
  have hall (N : Matrix I I F) : f t (Matrix.toLin b b (C t)⁻¹ N) = N := by
    have hh := congrArg (Matrix.toLin b b) (Matrix.mul_nonsing_inv (C t) (isUnit_iff_ne_zero.mpr ht))
    rw [Matrix.toLin_mul b b b,Matrix.toLin_one] at hh
    rw [show Matrix.toLin b b (C t) = f t from Matrix.toLin_toMatrix _ _ _] at hh
    exact LinearMap.congr_fun hh N
  exact ⟨fun N ↦ ⟨_,hall N⟩,hall M⟩

end BUFM.Jacquet.Transpose
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {F I : Type u} [Field F] [Fintype I] [DecidableEq I]
variable {A B : Matrix I I F}
variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] 
/-- Space of all intertwiners with the transpose, without a symmetry restriction. -/
def equation (x : Matrix I I F) : Module.End F (Matrix I I F) where
  toFun s := s*x - xᵀ*s
  map_add' s t := by rw [add_mul,mul_add]; abel
  map_smul' r s := by simp only [RingHom.id_apply,smul_mul_assoc,mul_smul_comm,smul_sub]

def complexity (x : GL I F) : ℕ := finrank F (LinearMap.range (equation x.val))

theorem complexity_bounded (x : GL I F) : complexity x ≤ finrank F (Matrix I I F) :=
  LinearMap.finrank_range_le _

variable [HasContinuousInv₀ F]
theorem varying (x : GL I F) (s : Matrix I I F) (hs : s*x.val = x.valᵀ*s) :
    ∃ q : GL I F → Matrix I I F, ContinuousAt q x ∧ q x = s ∧
      ∀ᶠ y in 𝓝 x, complexity y ≤ complexity x → q y * y.val = y.valᵀ * q y := by
  let T := equation x.val
  obtain ⟨b,hb⟩ := split_operator T
  let U := fun y : GL I F ↦ adjust T b (equation y.val)
  have hu (M : Matrix I I F) : ContinuousAt (fun y ↦ U y M) x := by
    have hc : Continuous (fun y : GL I F ↦ M * y.val - y.valᵀ * M) :=
      (continuous_const.mul Units.continuous_val).sub
        (Units.continuous_val.matrix_transpose.mul continuous_const)
    have hk := (continuous_const (y:=M)).add ((continuous_op b).comp
      (hc.sub (continuous_const (y:=T M))))
    exact hk.continuousAt
  obtain ⟨q,hq,hx,h⟩ := solve_near hu (adjust_initial T b) s
  refine ⟨q,hq,hx,?_⟩
  filter_upwards [h] with y hy hr
  apply sub_eq_zero.mp
  change q y ∈ LinearMap.ker (equation y.val)
  rw [adjusted_kernel T b _ hb hy.1 hr,LinearMap.mem_ker,LinearMap.comp_apply,hy.2]
  exact sub_eq_zero.mpr hs

end BUFM.Jacquet.Transpose
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {F I : Type u} [Field F] [Fintype I] [DecidableEq I]
variable {A B : Matrix I I F}
variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] 
variable [HasContinuousInv₀ F]
theorem as_unit_near {Y : Type v} [TopologicalSpace Y] {x : Y}
    {q : Y → Matrix I I F} (hq : ContinuousAt q x)
    (s : GL I F) (hs : q x = s.val) :
    ∃ p : Y → GL I F, ContinuousAt p x ∧ p x = s ∧ ∀ᶠ y in 𝓝 x, (p y).val = q y := by
  let p (y : Y) : GL I F := if h : IsUnit (q y) then h.unit else 1
  have hd : (q x).det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (hs.symm ▸ s.isUnit))
  have hdet : ContinuousAt (fun y ↦ (q y).det) x :=
    continuous_id.matrix_det.continuousAt.comp hq
  have he : ∀ᶠ y in 𝓝 x, (p y).val = q y := by
    filter_upwards [hdet.eventually_ne hd] with y hy
    have hu := (Matrix.isUnit_iff_isUnit_det (q y)).mpr (isUnit_iff_ne_zero.mpr hy)
    unfold p
    rw [dif_pos hu]
    rfl
  have h0 : p x = s := Units.ext (he.self_of_nhds.trans hs)
  refine ⟨p,?_,h0,he⟩
  apply Units.isInducing_embedProduct.continuousAt_iff.mpr
  have h₁ : ContinuousAt (fun y ↦ (p y).val) x := hq.congr (he.mono fun _ e ↦ e.symm)
  have h₂ : ContinuousAt (fun y ↦ ((p y)⁻¹).val) x := by
    simp only [Matrix.coe_units_inv]
    exact cont_inverse h₁ (by rw [he.self_of_nhds];exact hd)
  exact h₁.prodMk (MulOpposite.continuous_op.continuousAt.comp h₂)

end BUFM.Jacquet.Transpose
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
/-- A rank filtration for local conjugation of an anti-involution. At a
point of maximal rank on a set, a fixed inner translate becomes small
conjugation all along that set. -/
structure Ranked (σ : G ≃* G) where
  involutive : Function.Involutive σ
  cont : Continuous σ
  rank : G → ℕ
  bound : ℕ
  le : ∀ g, rank g ≤ bound
  localConj : ∀ x : G, ∃ s : G, σ s = s⁻¹ ∧ s⁻¹ * (σ x)⁻¹ * s = x ∧
    ∀ U ∈ 𝓝 (1 : G), ∀ᶠ y in 𝓝 x, rank y ≤ rank x →
      ∃ u ∈ U, s⁻¹ * (σ y)⁻¹ * s = u * y * u⁻¹

end BUFM.Jacquet.Transpose
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {F I : Type u} [Field F] [Fintype I] [DecidableEq I]
variable {A B : Matrix I I F}
variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] 
open BUFM.PositiveBG
variable [HasContinuousInv₀ F]

theorem twist_eq {g s : GL I F} (hs : s.val * g.val = g.valᵀ * s.val) :
    (Hermitian.dual g)⁻¹ = s * g * s⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq).mpr
  exact Units.ext hs.symm

def transpose_ranked : Ranked (Hermitian.dual : GL I F ≃* GL I F) where
  involutive := Hermitian.flip_twice
  cont := Hermitian.dual_continuous
  rank := complexity
  bound := finrank F (Matrix I I F)
  le := complexity_bounded
  localConj := by
    intro x
    obtain ⟨s,hs,hx⟩ := symmetric_conjugator x.val
    have hss : Hermitian.dual s = s⁻¹ := by
      apply inv_injective
      rw [inv_inv]
      exact Units.ext hs
    refine ⟨s,hss,?_,?_⟩
    · rw [twist_eq hx];group
    obtain ⟨q,hq,h₀,h⟩ := varying x s.val hx
    obtain ⟨p,hp,he,hv⟩ := as_unit_near hq s h₀
    intro U hU
    have ht : Tendsto (fun y ↦ s⁻¹ * p y) (𝓝 x) (𝓝 (1 : GL I F)) := by
      have hh : ContinuousAt (fun y ↦ s⁻¹ * p y) x := continuousAt_const.mul hp
      rwa [ContinuousAt,he,inv_mul_cancel] at hh
    filter_upwards [ht.eventually hU,hv,h] with y hy hy' hcy hr
    refine ⟨s⁻¹ * p y,hy,?_⟩
    have e : (p y).val * y.val = y.valᵀ * (p y).val := by rw [hy'];exact hcy hr
    rw [twist_eq e];group
#print axioms transpose_ranked

end BUFM.Jacquet.Transpose
end


end


-- GKInvariantDistributions
section



set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
open Function
variable {G F : Type u} [TopologicalSpace G] [Field F] {f g : G → F}
structure Basic (f : G → F) : Prop where
  lc : IsLocallyConstant f
  cp : IsCompact (support f)

theorem basic_of_le {U : Set G} (h : IsLocallyConstant f) (hc : IsCompact U)
    (hl : support f ⊆ U) : Basic f :=
  ⟨h,hc.of_isClosed_subset (h.isClopen_fiber 0).isOpen.isClosed_compl hl⟩

theorem Basic.zero : Basic (0 : G → F) := by
  refine ⟨IsLocallyConstant.iff_eventually_eq _ |>.mpr (fun _ ↦ Eventually.of_forall fun _ ↦ rfl),?_⟩
  have e : support (0 : G → F) = ∅ := by ext; simp [Function.support]
  rw [e]; exact isCompact_empty

theorem Basic.add (hf : Basic f) (hg : Basic g) : Basic (f+g) :=
  basic_of_le (hf.lc.add hg.lc) (hf.cp.union hg.cp) (support_add _ _)

theorem Basic.sub (hf : Basic f) (hg : Basic g) : Basic (f-g) :=
  basic_of_le (hf.lc.sub hg.lc) (hf.cp.union hg.cp) (support_sub _ _)

theorem Basic.smul (c : F) (hf : Basic f) : Basic (c • f) :=
  basic_of_le (hf.lc.comp (c • ·)) hf.cp (support_smul_subset_right (fun _ ↦ c) f)

theorem Basic.compose (hf : Basic f) (e : G ≃ₜ G) : Basic (f ∘ e) :=
  ⟨hf.lc.comp_continuous e.continuous,e.isCompact_preimage.mpr hf.cp⟩

theorem Basic.mask (hf : Basic f) {U : Set G} (hu : IsClopen U) :
    Basic (U.indicator f) := by
  have h : IsLocallyConstant (U.indicator f) :=
    (LocallyConstant.indicator ⟨f,hf.lc⟩ hu).isLocallyConstant
  apply basic_of_le h hf.cp
  intro x hx
  by_cases he : x ∈ U
  · exact fun hz ↦ hx (by rw [Set.indicator_of_mem he];exact hz)
  exact (hx (Set.indicator_of_not_mem he _)).elim

def tests (G F : Type u) [TopologicalSpace G] [Field F] : Submodule F (G → F) where
  carrier := {f | Basic f}
  zero_mem' := Basic.zero
  add_mem' := fun hf hg ↦ Basic.add hf hg
  smul_mem' c _ := Basic.smul c

end BUFM.Jacquet.Transpose
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
open Function
variable {G F : Type u} [TopologicalSpace G] [Field F] {f g : G → F}
variable (D : (G → F) →ₗ[F] F)
def kills (U : Set G) : Prop := ∀ f : G → F, Basic f → support f ⊆ U → D f = 0
def active (x : G) : Prop := ∀ U : Set G, IsClopen U → x ∈ U →
    ∃ f : G → F, Basic f ∧ support f ⊆ U ∧ D f ≠ 0

theorem kills_union {U W : Set G} (hu : IsClopen U)
    (h : kills D U) (k : kills D W) : kills D (U ∪ W) := by
  intro f hf hs
  have he := hf.mask hu
  have hz : D (U.indicator f) = 0 := h _ he (by
    intro x hx
    exact by_contra fun ht ↦ hx (Set.indicator_of_not_mem ht _))
  have hz' : D (f - U.indicator f) = 0 := by
    apply k _ (hf.sub he)
    intro x hx
    have hx' : x ∉ U := fun h ↦ hx (by rw [Pi.sub_apply,Set.indicator_of_mem h,sub_self])
    exact (hs (show x ∈ support f from fun he ↦ hx (by
       rw [Pi.sub_apply,Set.indicator_of_not_mem hx',sub_zero,he]))).resolve_left hx'
  rwa [map_sub,hz,sub_zero] at hz'

theorem detection (hf : Basic f) (hd : D f ≠ 0) : ∃ x ∈ support f, active D x := by
  by_contra! hn
  let P (s : Set G) := ∃ t : Set G, s ⊆ t ∧ IsClopen t ∧ kills D t
  suffices h : P (support f) by
    obtain ⟨t,ht,_,he⟩ := h
    exact hd (he _ hf ht)
  apply hf.cp.induction_on (p:=P)
  · refine ⟨∅,Set.Subset.rfl,isClopen_empty,fun g _ hg ↦ ?_⟩
    have he : g = 0 := funext fun x ↦ not_ne_iff.mp fun h ↦ hg (show x ∈ support g from h)
    rw [he,map_zero]
  · rintro s t h ⟨u,hu,h₁,h₂⟩
    exact ⟨u,h.trans hu,h₁,h₂⟩
  · rintro s t ⟨u,hu,h₁,h₂⟩ ⟨v,hv,h₃,h₄⟩
    exact ⟨u ∪ v,Set.union_subset_union hu hv,h₁.union h₃,kills_union D h₁ h₂ h₄⟩
  intro x hx
  have hh := hn x hx
  unfold active at hh
  push_neg at hh
  obtain ⟨t,ht,hxt,hk⟩ := hh
  exact ⟨t,mem_nhdsWithin_of_mem_nhds (ht.isOpen.mem_nhds hxt),t,Set.Subset.rfl,ht,hk⟩

end BUFM.Jacquet.Transpose
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
open Function
variable {G F : Type u} [TopologicalSpace G] [Field F] {f g : G → F}
theorem active_image {D : (G → F) →ₗ[F] F} (e : G ≃ₜ G)
    (h : ∀ g : G → F, Basic g → D g = 0 → D (g ∘ e) = 0)
    {x : G} (ha : active D x) : active D (e x) := by
  intro U hu hx
  obtain ⟨f,hf,hU,hd⟩ := ha _ (hu.preimage e.continuous) hx
  refine ⟨f ∘ e.symm, hf.compose _,?_,fun hz ↦ hd ?_⟩
  · intro y hy
    have hc : e (e.symm y) ∈ U := hU hy
    rwa [e.apply_symm_apply] at hc
  have hh := h _ (hf.compose _) hz
  rwa [Function.comp_assoc,e.symm_comp_self,Function.comp_id] at hh

theorem Basic.stays {H : Type v} [TopologicalSpace H] (hf : Basic f)
    (x : H) (a : H → G → G) (ha : Continuous (fun p : H × G ↦ a p.1 p.2))
    (he : ∀ y, a x y = y) : ∀ᶠ u in 𝓝 x, ∀ y ∈ support f, f (a u y) = f y := by
  let R := {p : H × G | f (a p.1 p.2) = f p.2}
  have ho : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have h₁ := (IsLocallyConstant.iff_eventually_eq _).mp (hf.lc.comp_continuous ha) p
    have h₂ := (IsLocallyConstant.iff_eventually_eq _).mp (hf.lc.comp_continuous
      (continuous_snd : Continuous (Prod.snd : H × G → G))) p
    exact (h₁.and h₂).mono fun _ h ↦ h.1.trans ((show f (a p.1 p.2) = f p.2 from hp).trans h.2.symm)
  have hh : {x} ×ˢ support f ⊆ R := by
    rintro ⟨z,y⟩ ⟨hz,hy⟩
    change f (a z y) = f y
    rw [show z = x from hz,he]
  obtain ⟨U,V,hu,_,hx,hv,h⟩ := generalized_tube_lemma isCompact_singleton hf.cp ho hh
  filter_upwards [hu.mem_nhds (hx (Set.mem_singleton x))] with u hU y hy
  exact h (show (u,y) ∈ U ×ˢ V from ⟨hU,hv hy⟩)

theorem Basic.uniform {H : Type v} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
    (hf : Basic f) (a : H → G → G) (ha : Continuous (fun p : H × G ↦ a p.1 p.2))
    (he : ∀ y, a 1 y = y) (hi : ∀ z y, a z⁻¹ (a z y) = y) :
    ∀ᶠ u in 𝓝 (1:H), ∀ y, f (a u y) = f y := by
  have h := hf.stays 1 a ha he
  have hi' : Tendsto Inv.inv (𝓝 (1 : H)) (𝓝 1) := by simpa using continuous_inv.tendsto (1:H)
  filter_upwards [h,hi'.eventually h] with u h₁ h₂ y
  by_cases hy : f y = 0
  · by_cases hz : f (a u y) = 0
    · exact hz.trans hy.symm
    have e := h₂ _ hz
    rw [hi] at e
    exact e.symm
  exact h₁ _ hy

end BUFM.Jacquet.Transpose
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
def byConj (F : Type u) [Field F] (K : Subgroup G) : K →* End F (G → F) where
  toFun k := {
    toFun f := fun x ↦ f (k.val⁻¹ * x * k.val)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := LinearMap.ext fun f ↦ funext fun x ↦ by
    change f ((1:G)⁻¹ * x * 1) = f x
    rw [inv_one,one_mul,mul_one]
  map_mul' k j := LinearMap.ext fun f ↦ funext fun x ↦ by
    change f ((k.val * j.val)⁻¹ * x * (k.val*j.val)) = f (j.val⁻¹ * (k.val⁻¹*x*k.val) * j.val)
    rw [_root_.mul_inv_rev]
    simp only [mul_assoc]

def invariant (D : (G → F) →ₗ[F] F) : Prop :=
  ∀ (f : G → F), Basic f → ∀ k : G, D (fun x ↦ f (k⁻¹*x*k)) = D f

def conjHomeo (k : G) : G ≃ₜ G := (Homeomorph.mulLeft k⁻¹).trans (Homeomorph.mulRight k)

theorem active_conj (h : invariant D) {x : G} (hx : active D x) (k : G) :
    active D (k⁻¹*x*k) :=
  active_image (conjHomeo k) (fun f hf hz ↦ (h f hf k).trans hz) hx

theorem average_basic {K : Subgroup G} (hf : Basic f) (w : Average (byConj F K) f g) :
    Basic g := by
  change g ∈ tests G F
  by_contra h
  obtain ⟨l,hl,he⟩ := Submodule.exists_dual_map_eq_bot_of_nmem h inferInstance
  apply hl
  apply w.mix l 0
  intro i
  have hh : l (byConj F K i f) ∈ Submodule.map l (tests G F) :=
    ⟨_,hf.compose (conjHomeo i.val),rfl⟩
  rwa [he,Submodule.mem_bot] at hh

theorem average_support {K : Subgroup G} {x : G} (h : g x ≠ 0)
    (w : Average (byConj F K) f g) :
    ∃ k : K, f (k.val⁻¹*x*k.val) ≠ 0 := by
  by_contra! hc
  exact h (w.mix (LinearMap.proj x) 0 hc)

theorem conjugate_average {K : Subgroup G} (hK : IsCompact (K : Set G)) (hf : Basic f) :
    ∃ g, Average (byConj F K) f g := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply average_exists
  apply smooth_vector
  have ha := hf.uniform (fun k : K ↦ fun y ↦ k.val⁻¹ * y * k.val)
    (by fun_prop) (by intro y; simp) (by intro z y; simp;group)
  filter_upwards [ha] with k hk
  exact funext hk

end BUFM.Jacquet.Transpose
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
def reversedBy (σ : G ≃* G) (s : G) (x : G) : G := s⁻¹ * (σ x)⁻¹ * s

theorem rev_mul (σ : G ≃* G) (s x y : G) :
    reversedBy σ s (x*y) = reversedBy σ s y * reversedBy σ s x := by
  simp only [reversedBy,map_mul,_root_.mul_inv_rev]
  group

theorem rev_flip (R : Ranked σ) {s : G} (hs : σ s = s⁻¹) : Flip (reversedBy σ s) := by
  refine ⟨rev_mul σ s,?_⟩
  intro x
  simp only [reversedBy,map_mul,map_inv,hs,R.involutive x,_root_.mul_inv_rev,inv_inv]
  group

theorem rev_cont (R : Ranked σ) (s : G) : Continuous (reversedBy σ s) :=
  (continuous_const.mul R.cont.inv).mul continuous_const

def reversal (R : Ranked σ) {s : G} (hs : σ s = s⁻¹) : G ≃ₜ G where
  toFun := reversedBy σ s
  invFun := reversedBy σ s
  left_inv := (rev_flip R hs).inv
  right_inv := (rev_flip R hs).inv
  continuous_toFun := rev_cont R s
  continuous_invFun := rev_cont R s

def skew (σ : G ≃* G) (D : (G → F) →ₗ[F] F) : Prop :=
  ∀ f : G → F, Basic f → D (fun x ↦ f (σ x)⁻¹) = -D f

theorem skew_rev (h : invariant D) (ha : skew σ D) {s : G} (hf : Basic f) :
    D (f ∘ reversedBy σ s) = -D f := by
  have he := ha _ (hf.compose (conjHomeo s))
  exact he.trans (congrArg Neg.neg (h f hf s))

theorem rev_equal {s : G} (R : Ranked σ) (hs : σ s = s⁻¹)
    {K : Subgroup G} (hK : Level K (reversedBy σ s))
    {z : G} (w : Average (byConj F K) f g)
    (hz : ∃ k : K, f (k.val⁻¹*z*k.val) ≠ 0)
    (ht : ∀ k : K, f (k.val⁻¹*z*k.val) ≠ 0 →
      ∃ u ∈ K, reversedBy σ s (k.val⁻¹*z*k.val) = u * (k.val⁻¹*z*k.val) * u⁻¹) :
    g (reversedBy σ s z) = g z := by
  obtain ⟨k,hk⟩ := hz
  obtain ⟨u,hu,he⟩ := ht k hk
  have inv (a : G) (ha : a ∈ K) (x : G) : g (a⁻¹*x*a) = g x :=
    congrFun (w.fixed ⟨a,ha⟩) x
  let t := reversedBy σ s
  have hk' : t k.val ∈ K := hK.stable _ k.property
  have e (a : G) (ha : a ∈ K) (x : G) : g (a*x*a⁻¹) = g x := by
    simpa only [inv_inv] using inv a⁻¹ (K.inv_mem ha) x
  rw [← inv k.val k.property z, ← e (u) hu (k.val⁻¹*z*k.val), ← he,
    rev_mul,rev_mul,(rev_flip R hs).inverse,← mul_assoc]
  exact (e _ hk' _).symm

end BUFM.Jacquet.Transpose
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
theorem top_active (R : Ranked σ) {D : (G → F) →ₗ[F] F}
    (hh : ∃ y, active D y) : ∃ x, active D x ∧ ∀ y, active D y → R.rank y ≤ R.rank x := by
  obtain ⟨y,hy⟩ := hh
  let P (n : ℕ) := ∃ z, active D z ∧ R.rank z = n
  have h : P (R.rank y) := ⟨y,hy,rfl⟩
  obtain ⟨x,hx,e⟩ := Nat.findGreatest_spec (P:=P) (R.le y) h
  refine ⟨x,hx,fun z hz ↦ ?_⟩
  rw [e]
  exact Nat.le_findGreatest (P:=P) (R.le z) ⟨z,hz,rfl⟩

variable [T2Space G] [NonarchimedeanGroup G]
structure CompactLevel (G : Type u) [Group G] [TopologicalSpace G] where
  sub : Subgroup G
  compact : IsCompact (sub : Set G)
  opened : IsOpen (sub : Set G)

theorem clopen_refine (L : CompactLevel G) {x : G} {U : Set G} (hu : U ∈ 𝓝 x) :
    ∃ V : Set G, IsClopen V ∧ x ∈ V ∧ V ⊆ U := by
  have hv : (fun t ↦ x*t) ⁻¹' U ∈ 𝓝 (1:G) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hu)
  have hi : Flip (Inv.inv : G → G) := ⟨_root_.mul_inv_rev,inv_inv⟩
  obtain ⟨K,hk,hK⟩ := hi.basis continuous_inv L.compact L.opened _ hv
  have hc : IsClopen (K:Set G) := ⟨hK.compact.isClosed,hK.opened⟩
  refine ⟨(fun t ↦ x⁻¹*t) ⁻¹' (K:Set G),hc.preimage (continuous_const.mul continuous_id),?_,?_⟩
  · change x⁻¹ * x ∈ K
    rw [inv_mul_cancel]
    exact K.one_mem
  intro z hz
  have h : x * (x⁻¹ * z) ∈ U := hk hz
  rwa [mul_inv_cancel_left] at h

theorem local_test (L : CompactLevel G) {x : G} (ha : active D x)
    (P : G → Prop) (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ f : G → F, Basic f ∧ (∀ y, f y ≠ 0 → P y) ∧ D f ≠ 0 := by
  obtain ⟨V,hv,hx,he⟩ := clopen_refine L (x:=x) (U:={y | P y}) h
  obtain ⟨f,hf,hs,hd⟩ := ha V hv hx
  exact ⟨f,hf,fun y hy ↦ he (hs hy),hd⟩

end BUFM.Jacquet.Transpose
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
variable [T2Space G] [NonarchimedeanGroup G]

/-- A rank drop on the support of a hypothetical skew distribution. -/
theorem no_skew (R : Ranked σ) (L : CompactLevel G) (h : invariant D)
    (ha : skew σ D) (hf₀ : Basic f) : D f = 0 := by
  by_contra h₀
  obtain ⟨x,hx,hmax⟩ := top_active R (D:=D) (by
    obtain ⟨y,_,hy⟩ := detection D hf₀ h₀
    exact ⟨y,hy⟩)
  obtain ⟨s,hs,_,hl⟩ := R.localConj x
  obtain ⟨K,_,hK⟩ := (rev_flip R hs).basis (rev_cont R s) L.compact L.opened Set.univ univ_mem
  obtain ⟨φ,hφ,hS,hD⟩ := local_test L hx _ (hl K (hK.opened.mem_nhds K.one_mem))
  obtain ⟨g,hg⟩ := conjugate_average hK.compact hφ
  have hb := average_basic hφ hg
  have hd : D g = D φ := hg.mix D _ (fun k ↦ h φ hφ k.val)
  let e := reversal R hs
  have hi (y : G) : e (e y) = y := (rev_flip R hs).inv y
  have hp (z : G) (hz : active D z) (hn : g z ≠ 0) : g (e z) = g z := by
    apply rev_equal R hs hK hg (average_support hn hg)
    intro k hk
    exact hS _ hk (hmax _ (active_conj h hz k.val))
  have he : D (g - g ∘ e) ≠ 0 := by
    have he₀ : D (g ∘ e) = -D g := skew_rev (s:=s) h ha hb
    rw [map_sub,he₀,sub_neg_eq_add,←two_mul,hd]
    exact mul_ne_zero two_ne_zero hD
  obtain ⟨z,hz,ha'⟩ := detection D (hb.sub (hb.compose e)) he
  change g z - g (e z) ≠ 0 at hz
  apply hz
  apply sub_eq_zero.mpr
  by_cases hz' : g z = 0
  · have hh : active D (e z) := active_image e (by
      intro t ht ht₀
      exact (skew_rev (s:=s) h ha ht).trans (by rw [ht₀,neg_zero])) ha'
    have hne : g (e z) ≠ 0 := fun h ↦ hz (by rw [hz',h,sub_zero])
    simpa only [hi] using hp _ hh hne
  exact (hp z ha' hz').symm
#print axioms no_skew

end BUFM.Jacquet.Transpose
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
def anti (σ : G ≃* G) (x : G) := (σ x)⁻¹

theorem Ranked.flip (R : Ranked σ) : Flip (anti σ) := by
  refine ⟨fun x y ↦ ?_,fun x ↦ ?_⟩
  · rw [anti,map_mul,_root_.mul_inv_rev];rfl
  rw [anti,anti,map_inv,inv_inv,R.involutive]

def Ranked.homeo (R : Ranked σ) : G ≃ₜ G where
  toFun := anti σ
  invFun := anti σ
  left_inv := R.flip.inv
  right_inv := R.flip.inv
  continuous_toFun := R.cont.inv
  continuous_invFun := R.cont.inv

theorem distribution [T2Space G] [NonarchimedeanGroup G]
    (R : Ranked σ) (L : CompactLevel G) (h : invariant D) (hf : Basic f) :
    D f = D (f ∘ anti σ) := by
  let D' : (G → F) →ₗ[F] F :=
    D - D.comp (LinearMap.funLeft F F (anti σ))
  have he (t : G → F) : D' t = D t - D (t ∘ anti σ) := rfl
  have hd : invariant D' := by
    intro t ht k
    rw [he,he,h _ ht]
    have e : (fun x ↦ t (k⁻¹*x*k)) ∘ anti σ =
        fun x ↦ (t ∘ anti σ) ((σ k)⁻¹ * x * σ k) := by
      funext y
      simp only [Function.comp_apply,R.flip.rev,R.flip.inverse,anti,R.involutive (k),inv_inv,
        map_mul,map_inv,_root_.mul_inv_rev,mul_assoc]
    rw [e]
    exact congrArg (D t - ·) (h _ (ht.compose R.homeo) (σ k))
  have ha : skew σ D' := by
    intro t _
    rw [he,he,neg_sub]
    have e : (fun x ↦ t (σ x)⁻¹) ∘ anti σ = t := funext fun x ↦ congrArg t (R.flip.inv x)
    rw [e]
    rfl
  exact sub_eq_zero.mp (show D f - D (f ∘ anti σ) = 0 from no_skew R L hd ha hf)
#print axioms distribution

end BUFM.Jacquet.Transpose
end


end


-- GKIntegration
section




set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
open MeasureTheory Measure 
open scoped ENNReal NNReal
variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
theorem preserving_involution (L : CompactLevel G) (e : G ≃* G) (hc : Continuous e)
    (he : Involutive e) : MeasurePreserving e μ μ := by
  have hes : Continuous e.symm := by
    have h : ⇑e.symm = e := funext fun y ↦ e.injective (by rw [e.apply_symm_apply,he y])
    rwa [h]
  let a : G ≃ₜ G := ⟨e.toEquiv,hc,hes⟩
  let S : Set G := (L.sub : Set G) ∪ e ⁻¹' (L.sub : Set G)
  have hso : IsOpen S := L.opened.union (L.opened.preimage hc)
  have hsc : IsCompact S := L.compact.union (a.isCompact_preimage.mpr L.compact)
  have hsi : e ⁻¹' S = S := by
    ext y
    simp only [S,Set.mem_preimage,Set.mem_union,he y,or_comm]
  haveI : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ hc hes
  haveI : (μ.map e).Regular := Measure.Regular.map a
  have ht : (μ S).toReal ≠ 0 := (ENNReal.toReal_pos
    (hso.measure_pos μ ⟨1,Or.inl L.sub.one_mem⟩).ne' hsc.measure_ne_top).ne'
  have h := Measure.isMulLeftInvariant_eq_smul_of_regular (μ.map e) μ
  have hp : (μ.map e).haarScalarFactor μ = 1 := by
    have eq := congrArg (fun ν : Measure G ↦ (ν S).toReal) h.symm
    dsimp only at eq
    rw [Measure.smul_apply,Measure.map_apply hc.measurable hso.measurableSet,hsi,
        ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul,ENNReal.coe_toReal] at eq
    exact NNReal.eq (mul_right_cancel₀ ht (eq.trans (one_mul _).symm))
  rw [hp,one_smul] at h
  exact ⟨hc.measurable,h⟩

end BUFM.Jacquet.Transpose
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
open MeasureTheory Measure 
open scoped ENNReal NNReal
variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
theorem preserving_conj (L : CompactLevel G) (R : Ranked σ) (x : G) :
    MeasurePreserving (conjHomeo x) μ μ := by
  obtain ⟨s,hs,hx,_⟩ := R.localConj x
  let a : G ≃* G := σ.trans (MulAut.conj s⁻¹)
  have eq (z : G) : a z = s⁻¹ * σ z * s := by simp only [a,MulEquiv.trans_apply,MulAut.conj_apply,inv_inv]
  have ha : Continuous a := by
    simp_rw [show ⇑a = (fun z ↦ s⁻¹ * σ z * s) from funext eq]
    exact (continuous_const.mul R.cont).mul continuous_const
  have hi : Involutive a := by
    intro z
    rw [eq,eq,map_mul,map_mul,map_inv,hs,R.involutive,inv_inv]
    group
  have he : a x = x⁻¹ := by
    rw [← _root_.inv_inj,eq,_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,inv_inv,← mul_assoc]
    exact hx
  let b : G ≃* G := a.trans (MulAut.conj x⁻¹)
  have eq' (z : G) : b z = x⁻¹ * a z * x := by simp only [b,MulEquiv.trans_apply,MulAut.conj_apply,inv_inv]
  have hb : Continuous b := by
    rw [show ⇑b = (fun z ↦ x⁻¹ * a z * x) from funext eq']
    exact (continuous_const.mul ha).mul continuous_const
  have hj : Involutive b := by
    intro z
    rw [eq',eq',map_mul,map_mul,map_inv,he,hi,inv_inv]
    group
  have hm : ⇑(conjHomeo x) = b ∘ a := by
    funext z
    rw [Function.comp_apply,eq',hi]
    rfl
  rw [hm]
  exact (preserving_involution (μ:=μ) L b hb hj).comp (preserving_involution L a ha hi)

theorem int_conj (L : CompactLevel G) (R : Ranked σ) (x : G) (f : G → ℂ) :
    (∫ g, f (x⁻¹ * g * x) ∂μ) = ∫ g, f g ∂μ :=
  (preserving_conj (μ:=μ) L R x).integral_comp (conjHomeo x).measurableEmbedding f

end BUFM.Jacquet.Transpose
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
open MeasureTheory Measure 
open scoped ENNReal NNReal
variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
variable {V : Type u} [AddCommGroup V] [Module F V]
variable {r : G →* Module.End F V} {j : F ≃+* ℂ} {T P : Module.End F V}
def smooth (r : G →* Module.End F V) : Prop :=
  ∀ x, ∀ᶠ g in 𝓝 (1:G), r g x = x

theorem smooth.lc (h : smooth r) (x : V) : IsLocallyConstant (fun z ↦ r z x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  have ht : Tendsto (fun y ↦ z⁻¹*y) (𝓝 z) (𝓝 1) := by
    simpa using (continuous_const (y:=z⁻¹) |>.mul continuous_id).tendsto z
  filter_upwards [ht.eventually (h x)] with y hy
  have e := congrArg (fun v ↦ r z v) hy
  change (r z * r (z⁻¹ * y)) x = _ at e
  rwa [← map_mul,mul_inv_cancel_left] at e

theorem lc_finset {A : Type v} {b : G → A} (hb : IsLocallyConstant b)
    {C : Set G} (hc : IsCompact C) : ∃ s : Finset A, ∀ g ∈ C, b g ∈ s := by
  apply hc.induction_on (p:=fun C ↦ ∃ s : Finset A, ∀ g ∈ C, b g ∈ s)
  · exact ⟨∅,by simp⟩
  · rintro U W h ⟨s,hs⟩
    exact ⟨s,fun g hg ↦ hs g (h hg)⟩
  · rintro U W ⟨s,hs⟩ ⟨t,ht⟩
    refine ⟨s ∪ t,?_⟩
    rintro g (hg|hg)
    · exact Finset.mem_union_left _ (hs g hg)
    exact Finset.mem_union_right _ (ht g hg)
  intro x _
  have ht : {y | b y = b x} ∈ 𝓝 x := (IsLocallyConstant.iff_eventually_eq _).mp hb x
  exact ⟨_,mem_nhdsWithin_of_mem_nhds ht,{b x},fun _ hy ↦ Finset.mem_singleton.mpr hy⟩

theorem Basic.can_integrate (hf : Basic f) (j : F ≃+* ℂ) :
    Integrable (fun y ↦ j (f y)) μ :=
  (hf.lc.comp j).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro' hf.cp (hf.lc.isClopen_fiber 0).isOpen.isClosed_compl
      fun _ hx ↦ (congrArg j (not_ne_iff.mp hx)).trans (map_zero j))

theorem Basic.coeff (hf : Basic f) (hr : smooth r)
    (j : F ≃+* ℂ) (x : V) (l : Module.Dual F V) :
    Integrable (fun y ↦ j (f y) * j (l (r y x))) μ := by
  have hc : IsLocallyConstant (fun y ↦ j (f y) * j (l (r y x))) :=
    (hf.lc.comp j).mul ((hr.lc x).comp (j ∘ l))
  apply hc.continuous.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro' hf.cp (hf.lc.isClopen_fiber 0).isOpen.isClosed_compl
  intro y hy
  rw [show f y = 0 from not_ne_iff.mp hy,map_zero,zero_mul]

theorem sep (j : F ≃+* ℂ) {x y : V}
    (h : ∀ l : Module.Dual F V, j (l x) = j (l y)) : x = y := by
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff F]
  intro l
  rw [map_sub]
  exact sub_eq_zero.mpr (j.injective (h l))

end BUFM.Jacquet.Transpose
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
open MeasureTheory Measure 
open scoped ENNReal NNReal
variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
variable {V : Type u} [AddCommGroup V] [Module F V]
variable {r : G →* Module.End F V} {j : F ≃+* ℂ} {T P : Module.End F V}
theorem integrate_vector (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (j : F ≃+* ℂ)
    (hf : Basic f) (hr : smooth r) (x : V) :
    ∃ v : V, ∀ l : Module.Dual F V, j (l v) =
      ∫ y, j (f y) * j (l (r y x)) ∂μ := by
  obtain ⟨s,hs⟩ := lc_finset (hr.lc x) hf.cp
  let φ (v : V) := {y : G | r y x = v}.indicator f
  have hp (v : V) : Basic (φ v) := hf.mask ((hr.lc x).isClopen_fiber v)
  let b (v : V) := ∫ y, j (φ v y) ∂μ
  refine ⟨∑ v ∈ s, j.symm (b v) • v,fun l ↦ ?_⟩
  have h (y : G) : j (f y) * j (l (r y x)) = ∑ v ∈ s, j (φ v y) * j (l v) := by
    by_cases hy : f y = 0
    · have hz (v : V) : φ v y = 0 := by simp [φ,Set.indicator,hy]
      simp only [hy,hz,map_zero,zero_mul,Finset.sum_const_zero]
    rw [Finset.sum_eq_single (r y x)]
    · simp [φ]
    · intro v _ hv
      have h' : y ∉ {a : G | r a x = v} := Ne.symm hv
      rw [show φ v y = 0 from Set.indicator_of_not_mem h' _,map_zero,zero_mul]
    exact fun hv ↦ (hv (hs y hy)).elim
  simp_rw [h]
  rw [integral_finset_sum _ (fun v _ ↦ ((hp v).can_integrate (μ:=μ) j).mul_const _)]
  simp only [_root_.map_sum,_root_.map_smul,smul_eq_mul,map_mul,RingEquiv.apply_symm_apply,integral_mul_const,b]

def acts (μ : Measure G) (j : F ≃+* ℂ) (r : G →* Module.End F V)
    (f : G → F) (T : Module.End F V) : Prop :=
  ∀ (x : V) (l : Module.Dual F V), j (l (T x)) =
    ∫ y, j (f y) * j (l (r y x)) ∂μ

theorem acts.unique (hT : acts μ j r f T) (hP : acts μ j r f P) : T = P :=
  LinearMap.ext fun x ↦ sep j (fun l ↦ (hT x l).trans (hP x l).symm)

end BUFM.Jacquet.Transpose
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
open MeasureTheory 
open scoped ENNReal NNReal
variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
variable {V : Type u} [AddCommGroup V] [Module F V]
variable {r : G →* Module.End F V} {j : F ≃+* ℂ} {T P : Module.End F V}
theorem operator_exists (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (j : F ≃+* ℂ)
    (hf : Basic f) (hr : smooth r) : ∃ T, acts μ j r f T := by
  choose A hA using integrate_vector μ j hf hr
  let B : Module.End F V := {
    toFun := A
    map_add' := by
      intro x y
      apply sep j
      intro l
      rw [map_add,map_add,hA,hA,hA,← integral_add (hf.coeff hr j x l) (hf.coeff hr j y l)]
      simp only [map_add,mul_add]
    map_smul' := by
      intro a x
      apply sep j
      intro l
      rw [RingHom.id_apply,map_smul,smul_eq_mul,map_mul,hA,hA,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      rw [map_smul,map_smul,smul_eq_mul,map_mul,mul_left_comm] }
  exact ⟨B,hA⟩

theorem acts.add (hr : smooth r) (hf : Basic f) (hg : Basic g)
    (hT : acts μ j r f T) (hP : acts μ j r g P) : acts μ j r (f+g) (T+P) := by
  intro x l
  rw [LinearMap.add_apply,map_add,map_add,hT,hP,← integral_add
    (hf.coeff hr j x l) (hg.coeff hr j x l)]
  simp only [Pi.add_apply,map_add,add_mul]

theorem acts.smul (c : F) (hT : acts μ j r f T) : acts μ j r (c • f) (c • T) := by
  intro x l
  rw [LinearMap.smul_apply,map_smul,smul_eq_mul,map_mul,hT,← integral_const_mul]
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]

def op (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (j : F ≃+* ℂ)
    (hr : smooth r) : tests G F →ₗ[F] Module.End F V where
  toFun f := (operator_exists μ j f.property hr).choose
  map_add' f g := (operator_exists μ j (f+g).property hr).choose_spec.unique <|
    acts.add hr f.property g.property (operator_exists μ j f.property hr).choose_spec
      (operator_exists μ j g.property hr).choose_spec
  map_smul' c f := (operator_exists μ j (c • f).property hr).choose_spec.unique <|
    acts.smul c (operator_exists μ j f.property hr).choose_spec

theorem op_acts (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (j : F ≃+* ℂ)
    (hr : smooth r) (f : tests G F) : acts μ j r f.val (op μ j hr f) :=
  (operator_exists μ j f.property hr).choose_spec

end BUFM.Jacquet.Transpose
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
open MeasureTheory 
open scoped ENNReal NNReal
variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
variable {V : Type u} [AddCommGroup V] [Module F V]
variable {r : G →* Module.End F V} {j : F ≃+* ℂ} {T P : Module.End F V}
theorem acts.left (h : acts μ j r f T) (k : G) :
    acts μ j r (fun y ↦ f (k⁻¹*y)) (r k * T) := by
  intro x l
  have hh := h x (l.comp (r k))
  rw [← integral_mul_left_eq_self _ k]
  simpa only [inv_mul_cancel_left,map_mul,Module.End.mul_apply,LinearMap.comp_apply] using hh

theorem acts.conjugate (L : CompactLevel G) (R : Ranked σ) (h : acts μ j r f T) (k : G) :
    acts μ j r (fun y ↦ f (k⁻¹*y*k)) (r k * T * r k⁻¹) := by
  intro x l
  have hh := h (r k⁻¹ x) (l.comp (r k))
  rw [← int_conj L R k⁻¹]
  simp only [inv_inv,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_left,inv_mul_cancel_right,map_mul,
      Module.End.mul_apply,LinearMap.comp_apply] at hh ⊢
  exact hh

theorem acts.fixes (h : acts μ j r f T) (k : G)
    (hk : ∀ y, f (k⁻¹*y) = f y) (x : V) : r k (T x) = T x := by
  have hp := h.left k
  rw [show (fun y ↦ f (k⁻¹*y)) = f from funext hk] at hp
  exact LinearMap.congr_fun (hp.unique h) x

def fixed (r : G →* Module.End F V) (K : Subgroup G) : Submodule F V :=
  FixSpace (r.comp K.subtype)

def admissible (r : G →* Module.End F V) : Prop :=
  ∀ K : CompactLevel G, FiniteDimensional F (fixed r K.sub)

theorem acts.finite [T2Space G] [NonarchimedeanGroup G] (L : CompactLevel G)
    (ha : admissible r) (hf : Basic f) (h : acts μ j r f T) :
    FiniteDimensional F (LinearMap.range T) := by
  have hv := hf.uniform (fun k y ↦ k⁻¹*y) (by fun_prop) (by simp) (by intro z y;simp)
  have hi : Flip (Inv.inv : G → G) := ⟨_root_.mul_inv_rev,inv_inv⟩
  obtain ⟨K,hk,hK⟩ := hi.basis continuous_inv L.compact L.opened _ hv
  have hle : LinearMap.range T ≤ fixed r K := by
    rintro _ ⟨x,rfl⟩ k
    exact h.fixes k.val (hk k.property) x
  letI : FiniteDimensional F (fixed r K) := ha ⟨K,hK.compact,hK.opened⟩
  exact Submodule.finiteDimensional_of_le hle

end BUFM.Jacquet.Transpose
end

end


-- GKCharacterFormula
section



set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {V W : Type u} {F : Type u} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] {A B : Module.End F V} {P Q : Submodule F V}
open LinearMap
def finiteTrace (A : Module.End F V) :=
  LinearMap.trace F (LinearMap.range A)
    (A.rangeRestrict.comp (LinearMap.range A).subtype)

theorem trace_factor [FiniteDimensional F W] (f : W →ₗ[F] V) (g : V →ₗ[F] W) :
    finiteTrace (f.comp g) = LinearMap.trace F W (g.comp f) := by
  let U := LinearMap.range g
  let T := LinearMap.range (f.comp g)
  haveI : FiniteDimensional F T := by
    change FiniteDimensional F (LinearMap.range (f.comp g))
    rw [LinearMap.range_comp]
    infer_instance
  let a := g.rangeRestrict.comp T.subtype
  let b : U →ₗ[F] T := (f.comp U.subtype).codRestrict T (by
    rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := hy
    exact ⟨z,rfl⟩)
  have e₁ : (f.comp g).rangeRestrict.comp T.subtype = b.comp a :=
    LinearMap.ext fun _ ↦ Subtype.ext rfl
  have e₂ : a.comp b = (g.rangeRestrict.comp f).comp U.subtype :=
    LinearMap.ext fun _ ↦ Subtype.ext rfl
  change LinearMap.trace F T ((f.comp g).rangeRestrict.comp T.subtype) = _
  rw [e₁,LinearMap.trace_comp_comm',e₂,LinearMap.trace_comp_comm']
  rfl

theorem trace_on [FiniteDimensional F P] (h : ∀ v, A v ∈ P) :
    finiteTrace A = LinearMap.trace F P ((A.codRestrict P h).comp P.subtype) := by
  have he : P.subtype.comp (A.codRestrict P h) = A := LinearMap.ext fun _ ↦ rfl
  exact (congrArg finiteTrace he.symm).trans (trace_factor _ _)

theorem trace_exchange (h : FiniteDimensional F (LinearMap.range A)) (B : Module.End F V) :
    finiteTrace (B * A) = finiteTrace (A * B) := by
  let Q := LinearMap.range A
  have e : B * A = (B.comp Q.subtype).comp A.rangeRestrict := LinearMap.ext fun _ ↦ rfl
  have e' : A * B = Q.subtype.comp (A.rangeRestrict.comp B) := LinearMap.ext fun _ ↦ rfl
  rw [e,e',trace_factor,trace_factor,LinearMap.comp_assoc]

end BUFM.Jacquet.Transpose
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {V W : Type u} {F : Type u} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] {A B : Module.End F V} {P Q : Submodule F V}
open LinearMap
theorem trace_add (hA : FiniteDimensional F (LinearMap.range A))
    (hB : FiniteDimensional F (LinearMap.range B)) :
    finiteTrace (A + B) = finiteTrace A + finiteTrace B := by
  let P := LinearMap.range A ⊔ LinearMap.range B
  have ha : ∀ y, A y ∈ P := fun y ↦ Submodule.mem_sup_left ⟨y,rfl⟩
  have hb : ∀ y, B y ∈ P := fun y ↦ Submodule.mem_sup_right ⟨y,rfl⟩
  have hc : ∀ y, (A+B) y ∈ P := fun y ↦ P.add_mem (ha y) (hb y)
  rw [trace_on hc,trace_on ha,trace_on hb,← map_add]
  rfl

theorem trace_smul (hA : FiniteDimensional F (LinearMap.range A)) (c : F) :
    finiteTrace (c • A) = c • finiteTrace A := by
  let P := LinearMap.range A
  have ha : ∀ y, A y ∈ P := fun y ↦ ⟨y,rfl⟩
  have hc : ∀ y, (c • A) y ∈ P := fun y ↦ P.smul_mem _ (ha y)
  rw [trace_on hc,trace_on ha,← map_smul]
  rfl

theorem trace_switch (hA : FiniteDimensional F (LinearMap.range A))
    (L R : Module.End F V) (he : R * L = 1) : finiteTrace (L*A*R) = finiteTrace A := by
  let P := LinearMap.range A
  have e : L*A*R = (L.comp P.subtype).comp (A.rangeRestrict.comp R) :=
    LinearMap.ext fun _ ↦ rfl
  have hv : (A.rangeRestrict.comp R).comp (L.comp P.subtype) = A.rangeRestrict.comp P.subtype := by
    apply LinearMap.ext
    intro v
    change A.rangeRestrict ((R * L) v.val) = _
    rw [he]
    rfl
  rw [e,trace_factor,hv]
  rfl

end BUFM.Jacquet.Transpose
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
open MeasureTheory 
open scoped ENNReal NNReal
variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
variable {V : Type u} [AddCommGroup V] [Module F V]
variable {r : G →* Module.End F V} {j : F ≃+* ℂ} {T P : Module.End F V}
variable [T2Space G] [NonarchimedeanGroup G]

theorem extend_trace (L : CompactLevel G) (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (j : F ≃+* ℂ) (hr : smooth r) (ha : admissible r) :
    ∃ D : (G → F) →ₗ[F] F, ∀ f, Basic f →
      ∀ A, acts μ j r f A → D f = finiteTrace A := by
  let B := op μ j hr
  have h (t : tests G F) : FiniteDimensional F (LinearMap.range (B t)) :=
    (op_acts μ j hr t).finite L ha t.property
  let d : tests G F →ₗ[F] F := {
    toFun t := finiteTrace (B t)
    map_add' t u := by rw [map_add,trace_add (h t) (h u)]
    map_smul' a t := by rw [map_smul,trace_smul (h t),RingHom.id_apply] }
  obtain ⟨D,hD⟩ := d.exists_extend
  refine ⟨D,?_⟩
  intro f hf A hA
  let t : tests G F := ⟨f,hf⟩
  rw [hA.unique (op_acts μ j hr t)]
  exact LinearMap.congr_fun hD t

theorem trace_transpose (R : Ranked σ) (L : CompactLevel G)
    (hr : smooth r) (ha : admissible r) (hf : Basic f)
    (hT : acts μ j r f T) (hP : acts μ j r (f ∘ anti σ) P) :
    finiteTrace T = finiteTrace P := by
  obtain ⟨D,hD⟩ := extend_trace L μ j hr ha
  have inv : invariant D := by
    intro φ hφ k
    obtain ⟨A,hA⟩ := operator_exists μ j hφ hr
    change D (φ ∘ conjHomeo k) = D φ
    rw [hD _ (hφ.compose (conjHomeo k)) _ (hA.conjugate L R k), hD _ hφ _ hA]
    exact trace_switch (hA.finite L ha hφ) _ _ (by rw [← map_mul,inv_mul_cancel,map_one])
  rw [← hD _ hf _ hT,← hD _ (hf.compose R.homeo) _ hP]
  exact distribution R L inv hf
#print axioms trace_transpose

end BUFM.Jacquet.Transpose
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
open MeasureTheory 
open scoped ENNReal NNReal
variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
variable {V : Type u} [AddCommGroup V] [Module F V]
variable {r : G →* Module.End F V} {j : F ≃+* ℂ} {T P : Module.End F V}
theorem acts.right (L : CompactLevel G) (R : Ranked σ) (h : acts μ j r f T) (k : G) :
    acts μ j r (fun y ↦ f (y*k⁻¹)) (T * r k) := by
  have hh := (h.left k).conjugate L R k⁻¹
  rw [inv_inv,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul] at hh
  simp only [inv_inv,← mul_assoc,inv_mul_cancel,one_mul] at hh
  exact hh

def marker (F : Type u) [Field F] (K : Subgroup G) (x : G) : F :=
  if x ∈ K then 1 else 0

theorem marker_basic (F : Type u) [Field F] (L : CompactLevel G) :
    Basic (marker F L.sub) := by
  have hc : IsClopen (L.sub:Set G) := ⟨L.sub.isClosed_of_isOpen L.opened,L.opened⟩
  have ht : IsLocallyConstant (fun _ : G ↦ (1 : F)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  have h : IsLocallyConstant (marker F L.sub) :=
    (LocallyConstant.indicator ⟨_,ht⟩ hc).isLocallyConstant
  exact basic_of_le h L.compact fun _ hx ↦ by_contra fun hn ↦ hx (if_neg hn)

theorem marker_rev (F : Type u) [Field F] {K : Subgroup G} (R : Ranked σ)
    (hk : Level K (anti σ)) (g : G) :
    marker F K (anti σ g) = marker F K g := by
  have h : anti σ g ∈ K ↔ g ∈ K :=
    ⟨fun t ↦ (R.flip.inv g) ▸ hk.stable _ t,hk.stable g⟩
  simp only [marker,h]

theorem marker_range {K : Subgroup G} (h : acts μ j r (marker F K) P) :
    ∀ z, P z ∈ fixed r K := by
  intro z a
  apply h.fixes a.val _ z
  intro y
  simp only [marker]
  rw [K.mul_mem_cancel_left (K.inv_mem a.property)]

theorem marker_right {K : Subgroup G} (L : CompactLevel G) (R : Ranked σ)
    (h : acts μ j r (marker F K) P) (k : G) (hk : k ∈ K) (z : V) : P (r k z) = P z := by
  have hh := h.right L R k
  simp only [marker,K.mul_mem_cancel_right (K.inv_mem hk)] at hh
  exact LinearMap.congr_fun (hh.unique h) z

end BUFM.Jacquet.Transpose
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Function Whittaker.GK
variable {F : Type u} [Field F] [CharZero F] {f g : G → F}
variable {σ : G ≃* G} {D : (G → F) →ₗ[F] F}
open MeasureTheory 
open scoped ENNReal NNReal
variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
variable {V : Type u} [AddCommGroup V] [Module F V]
variable {r : G →* Module.End F V} {j : F ≃+* ℂ} {T P : Module.End F V}
theorem marker_scale (L : CompactLevel G) (h : acts μ j r (marker F L.sub) P) :
    ∃ c : F, c ≠ 0 ∧ ∀ z ∈ fixed r L.sub, P z = c • z := by
  let c := j.symm (μ.real (L.sub : Set G) : ℂ)
  have hc : c ≠ 0 := by
    have hp : μ.real (L.sub : Set G) ≠ 0 := (ENNReal.toReal_pos
      (L.opened.measure_pos μ ⟨1,L.sub.one_mem⟩).ne' L.compact.measure_ne_top).ne'
    exact (map_ne_zero_iff j.symm j.symm.injective).mpr (Complex.ofReal_ne_zero.mpr hp)
  refine ⟨c,hc,?_⟩
  intro z hz
  apply sep j
  intro l
  have hh (x : G) : j (marker F L.sub x) * j (l (r x z)) =
      (L.sub : Set G).indicator (fun _ ↦ j (l z)) x := by
    by_cases he : x ∈ L.sub
    · rw [Set.indicator_of_mem he,marker,if_pos he,map_one,one_mul,show r x z = z from hz ⟨x,he⟩]
    rw [Set.indicator_of_not_mem he,marker,if_neg he,map_zero,zero_mul]
  rw [h,map_smul,smul_eq_mul,map_mul]
  simp_rw [hh]
  rw [integral_indicator L.opened.measurableSet,setIntegral_const,Complex.real_smul,
    show j c = _ from j.apply_symm_apply _]

theorem marker_trace [T2Space G] [NonarchimedeanGroup G] (R : Ranked σ)
    (K : CompactLevel G) (hk : Level K.sub (anti σ))
    (hr : smooth r) (ha : admissible r) (h : acts μ j r (marker F K.sub) P) (g : G) :
    finiteTrace (P * r g) = finiteTrace (P * r (anti σ g)) := by
  have hb := (marker_basic F K).compose (Homeomorph.mulLeft g⁻¹)
  have ht := h.left g
  have hq : acts μ j r ((fun x ↦ marker F K.sub (g⁻¹*x)) ∘ anti σ)
      (P * r (anti σ g)) := by
    have he (x : G) : marker F K.sub (g⁻¹ * anti σ x) = marker F K.sub (x*(anti σ g)⁻¹) := by
      rw [← marker_rev F R hk (g⁻¹ * anti σ x),R.flip.rev,R.flip.inv,R.flip.inverse]
    rw [show ((fun x ↦ marker F K.sub (g⁻¹*x)) ∘ anti σ) =
      (fun x ↦ marker F K.sub (x*(anti σ g)⁻¹)) from funext he]
    exact h.right K R _
  rw [← trace_exchange (h.finite K ha (marker_basic F K)) (r g)]
  exact trace_transpose R K hr ha hb ht hq

end BUFM.Jacquet.Transpose
end


end
