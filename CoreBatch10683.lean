import CoreBatch10662
import CoreBatch10678
import Mathlib.Algebra.Field.ULift
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import CoreBatch10353
import CoreBatch10417
import Mathlib.RingTheory.Noetherian.Basic
import CoreBatch10670
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.Submodule
import RedSCover
import RedSGradedFibre
import CoreBatch10613
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import CoreBatch10601
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import CoreBatch00349


-- RedQConstruct
section



/-! # Every affine domain in characteristic zero admits a monic chart -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial
open scoped Polynomial nonZeroDivisors TensorProduct
namespace Chart
variable {k A E : Type u} [Field k] [CommRing A] [Algebra k A] [Field E]
    {σ : Type u}

theorem injection {R : Type u} [CommRing R] [Nontrivial R] [IsDomain A]
    {f : R[X]} (hm : f.Monic) [IsDomain (AdjoinRoot f)] {s : R →+* A}
    (hs : Injective s) {y : A} (h : f.eval₂ s y = 0) :
    Injective (AdjoinRoot.lift s y h) := by
  haveI := (AdjoinRoot.powerBasis' hm).finite
  rw [RingHom.injective_iff_ker_eq_bot]
  apply Ideal.eq_bot_of_comap_eq_bot (R:=R)
  rw [RingHom.comap_ker,AdjoinRoot.algebraMap_eq,AdjoinRoot.lift_comp_of]
  exact (RingHom.injective_iff_ker_eq_bot s).mp hs

theorem over_map [CharZero k] [IsDomain A] (x : MvPolynomial σ k →ₐ[k] A)
    (hx : Injective x) (hf : x.Finite) : Nonempty (Data k A σ) := by
  letI := x.toRingHom.toAlgebra
  haveI : Module.Finite (MvPolynomial σ k) A := hf
  have h : Injective (algebraMap (MvPolynomial σ k) A) := hx
  obtain ⟨y,d,hd,g⟩ := primitive h
  have hy := Algebra.IsIntegral.isIntegral (R:=MvPolynomial σ k) y
  let f := minpoly (MvPolynomial σ k) y
  haveI : IsDomain (AdjoinRoot f) := AdjoinRoot.isDomain_of_prime (minpoly.irreducible hy).prime
  have e : f.eval₂ x.toRingHom y = 0 := minpoly.aeval _ _
  exact ⟨⟨x,y,f,d,minpoly.monic hy,minpoly.natDegree_pos hy,hd,e,
    injection (minpoly.monic hy) hx e,g⟩⟩

theorem exists_data (k A : Type u) [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ (σ : Type u) (_ : Fintype σ), Nonempty (Data k A σ) := by
  obtain ⟨σ,u,x,h,f⟩ := normalization k A
  exact ⟨σ,u,over_map x h f⟩

#print axioms exists_data
end Chart

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTBertini
section



/-! # Reduction of split approximation to regular arcs of absolutely irreducible monic plane curves -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial Filter Topology
open scoped Polynomial TensorProduct
open Plane Lines

variable {I k A σ ι : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Fintype I] [Nonempty I] {F : I → Type u} [∀ i, NontriviallyNormedField (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, Algebra k (F i)]

namespace Plane

def Splitting.{a} : Prop :=
  ∀ (k : Type a) [Field k] [CharZero k] (I : Type a) [Fintype I] [Nonempty I]
    (F : I → Type a) [∀ i, NontriviallyNormedField (F i)] [∀ i, CompleteSpace (F i)]
    [∀ i, LocallyCompactSpace (F i)] [∀ i, Algebra k (F i)],
    Approximation.Independent (fun i ↦ algebraMap k (F i)) →
    (∀ i, DenseRange (algebraMap k (F i))) →
    ∀ f : k[X][X], f.Monic → 0 < f.natDegree → Absolute f →
    ∀ V : ∀ i, Arc f (algebraMap k (F i)), Solution f V

theorem smooth_of_plane (M : Splitting.{u}) [∀ i, LocallyCompactSpace (F i)]
    [Algebra.Smooth k A] [IsDomain (A ⊗[k] AlgebraicClosure k)]
    (h : Approximation.Independent (fun i ↦ algebraMap k (F i)))
    (d : ∀ i, DenseRange (algebraMap k (F i)))
    (x : ι → A) (U : ∀ i, Set (ι → F i)) (ho : ∀ i, IsOpen (U i))
    (p : ∀ i, ∃ P : A →ₐ[k] F i, P ∘ x ∈ U i) :
    ∃ (N : IntermediateField k (AlgebraicClosure k)) (_ : FiniteDimensional k N)
      (_ : IsGalois k N) (P : A →ₐ[k] N),
      ∀ i, ∃ j : N →ₐ[k] F i, ∀ τ : N ≃ₐ[k] N, (fun r ↦ j (τ (P (x r)))) ∈ U i := by
  haveI : IsDomain A := Injective.isDomain
    (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] AlgebraicClosure k)
    (Algebra.TensorProduct.includeLeft_injective (algebraMap k (AlgebraicClosure k)).injective)
  obtain ⟨σ,n,⟨w⟩⟩ := Chart.exists_data k A
  obtain ⟨z,hz,_,v⟩ := w.select h d x U ho p
  choose V hV using v
  have a : 0 < (w.plane z).natDegree := by
    rw [Chart.Data.plane,w.monic.natDegree_map]
    exact w.degree
  exact w.transfer z x U V hV (M k I F h d _ (w.monic.map _) a hz V)

#print axioms smooth_of_plane
#print axioms Newton.density
#print axioms Newton.simple
#print axioms Approximation.Independent.weak

end Plane

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTTarget
section


/-! # Bundling the finite and archimedean places into one approximation problem -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Filter Topology
open scoped TensorProduct
namespace Approximation
variable {k A I J ι : Type u} [Field k] [CommRing A] [Algebra k A]

structure Target (k : Type u) [Field k] where
  F : Type u
  [normed : NontriviallyNormedField F]
  [complete : CompleteSpace F]
  [compact : LocallyCompactSpace F]
  [base : Algebra k F]
  dense : DenseRange (algebraMap k F)

attribute [instance] Target.normed Target.complete Target.compact Target.base

namespace Target

abbrev into (T : Target k) := algebraMap k T.F

def separates (T U : Target k) := ∃ x, 1 < ‖T.into x‖ ∧ ‖U.into x‖ < 1

theorem separates.symm {T U : Target k} (h : T.separates U) : U.separates T := by
  obtain ⟨x,hx,gx⟩ := h
  have z : x ≠ 0 := fun e ↦ by rw [e,map_zero,norm_zero] at hx; exact (not_lt.mpr zero_le_one) hx
  have hz : 0 < ‖U.into x‖ := norm_pos_iff.mpr ((map_ne_zero_iff _ U.into.injective).mpr z)
  refine ⟨x⁻¹,?_,?_⟩
  · rw [map_inv₀,norm_inv]
    exact one_lt_inv₀ hz |>.mpr gx
  · rw [map_inv₀,norm_inv]
    exact inv_lt_one_of_one_lt₀ hx

structure Request (T : Target k) (x : ι → A) where
  U : Set (ι → T.F)
  openSet : IsOpen U
  point : ∃ P : A →ₐ[k] T.F, P ∘ x ∈ U

def Met (T : Target k) {x : ι → A} (V : T.Request x) {N : Type u} [Field N] [Algebra k N]
    (P : A →ₐ[k] N) : Prop :=
  ∃ j : N →ₐ[k] T.F, ∀ τ : N ≃ₐ[k] N, (fun r ↦ j (τ (P (x r)))) ∈ V.U

theorem combine [Fintype I] [Fintype J] [Nonempty J] [CharZero k]
    [Algebra.Smooth k A] [IsDomain (A ⊗[k] AlgebraicClosure k)]
    (M : Plane.Splitting.{u}) (X : I → Target k) (Y : J → Target k)
    (hX : Pairwise (fun i j ↦ (X i).separates (X j)))
    (hY : Pairwise (fun i j ↦ (Y i).separates (Y j)))
    (h : ∀ i j, (X i).separates (Y j))
    (x : ι → A) (U : ∀ i, (X i).Request x) (V : ∀ j, (Y j).Request x) :
    ∃ (N : IntermediateField k (AlgebraicClosure k)) (_ : FiniteDimensional k N)
      (_ : IsGalois k N) (P : A →ₐ[k] N),
      (∀ i, (X i).Met (U i) P) ∧ (∀ j, (Y j).Met (V j) P) := by
  let Z := Sum.elim X Y
  let W : ∀ i, (Z i).Request x := Sum.rec U V
  have a : Independent (fun i ↦ (Z i).into) := by
    rintro (i|i) (j|j) e
    · exact hX (fun f ↦ e (congrArg Sum.inl f))
    · exact h i j
    · exact (h j i).symm
    · exact hY (fun f ↦ e (congrArg Sum.inr f))
  obtain ⟨N,g,r,P,d⟩ := Plane.smooth_of_plane (F:=fun i ↦ (Z i).F) M a
    (fun i ↦ (Z i).dense) x (fun i ↦ (W i).U) (fun i ↦ (W i).openSet) (fun i ↦ (W i).point)
  exact ⟨N,g,r,P,fun i ↦ d (.inl i),fun j ↦ d (.inr j)⟩

end Target
end Approximation

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTReal
section





/-! # Real embeddings as complete locally compact targets -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Filter Topology
open scoped TensorProduct
namespace Approximation
variable {k A I J ι : Type u} [Field k] [CommRing A] [Algebra k A]

def realNorm : NontriviallyNormedField (ULift.{u} ℝ) :=
  { NormedField.induced (ULift.{u} ℝ) ℝ ULift.ringEquiv ULift.ringEquiv.injective with
    non_trivial := ⟨ULift.up 2, by change 1 < ‖(2:ℝ)‖; norm_num⟩ }

theorem dense_real [CharZero k] (s : k →+* ℝ) : DenseRange s := by
  refine Rat.denseRange_cast.mono ?_
  rintro _ ⟨q,rfl⟩
  exact ⟨q,map_ratCast s q⟩

def arch [CharZero k] (s : k →+* ℝ) : Target k := by
  letI := realNorm.{u}
  let r : ULift.{u} ℝ ≃+* ℝ := ULift.ringEquiv
  have hr : Isometry r := by
    apply Isometry.of_dist_eq
    intro a b
    rw [dist_eq_norm,dist_eq_norm]
    rfl
  have ht : Isometry r.symm := fun a b ↦ by simpa using (hr (r.symm a) (r.symm b)).symm
  letI : CompleteSpace (ULift.{u} ℝ) :=
    hr.isUniformInducing.completeSpace (by rw [Set.range_eq_univ.mpr r.surjective]; exact isClosed_univ.isComplete)
  letI : LocallyCompactSpace (ULift.{u} ℝ) :=
    hr.isUniformInducing.isInducing.locallyCompactSpace (by
      rw [Set.range_eq_univ.mpr r.surjective]
      exact isClosed_univ.isLocallyClosed)
  exact { F := ULift.{u} ℝ
          normed := realNorm.{u}
          base := (r.symm.toRingHom.comp s).toAlgebra
          dense := r.symm.surjective.denseRange.comp (dense_real s) ht.continuous }

variable [CharZero k]

theorem arch_norm (s : k →+* ℝ) (a : k) : ‖(arch s).into a‖ = |s a| := Real.norm_eq_abs _

def infinity (s : k →+* ℝ) (x : ι → A) (p : A →+* ℝ) (e : p.comp (algebraMap k A) = s) :
    (arch s).Request x := by
  let u : ℝ ≃+* (arch s).F := ULift.ringEquiv.symm
  let g : A →ₐ[k] (arch s).F :=
    { (u.toRingHom.comp p) with
      commutes' := fun r ↦ congrArg u (DFunLike.congr_fun e r) }
  exact ⟨Set.univ,isOpen_univ,g,Set.mem_univ _⟩

theorem descends (s : k →+* ℝ) {N : Type u} [Field N] [Algebra k N] (j : N →ₐ[k] (arch s).F) :
    ∃ q : N →+* ℝ, q.comp (algebraMap k N) = s := by
  let u : (arch s).F ≃+* ℝ := ULift.ringEquiv
  exact ⟨u.toRingHom.comp j.toRingHom,RingHom.ext fun x ↦ congrArg u (j.commutes x)⟩

end Approximation

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTDistinct
section


/-! # Distinct real embeddings induce independent absolute values -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Filter Topology
open scoped TensorProduct
namespace Approximation
variable {k A I J ι : Type u} [Field k] [CommRing A] [Algebra k A]

variable [CharZero k]

theorem arch_distinct : Pairwise (fun s t : k →+* ℝ ↦ (arch s).separates (arch t)) := by
  intro s t ne
  have a : ∃ x, s x ≠ t x := by
    by_contra! h
    exact ne (RingHom.ext h)
  obtain ⟨x,hx⟩ := a
  have h : 0 < |s x - t x| := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_dist_lt (t x) (half_pos h)
  rw [Real.dist_eq] at hq
  let y := x - (q:k)
  have lt : |t y| < |s y| := by
    unfold y
    rw [map_sub,map_sub,map_ratCast,map_ratCast]
    have e := abs_sub_le (s x) (q:ℝ) (t x)
    rw [abs_sub_comm (q:ℝ)] at e
    linarith
  obtain ⟨r,hr,hs⟩ := exists_rat_btwn lt
  have pos : 0 < (r:ℝ) := (abs_nonneg _).trans_lt hr
  refine ⟨y / (r:k),?_,?_⟩
  · rw [arch_norm,map_div₀,map_ratCast,abs_div,abs_of_pos pos]
    exact (one_lt_div pos).mpr hs
  · rw [arch_norm,map_div₀,map_ratCast,abs_div,abs_of_pos pos]
    exact (div_lt_one pos).mpr hr

theorem arch_prime (s : k →+* ℝ) {p : ℕ} (hp : p.Prime) : 1 < ‖(arch s).into (p:k)‖ := by
  rw [arch_norm,map_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hp.one_lt

end Approximation

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTAdic
section




/-! # The finite places as complete locally compact approximation targets -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open NumberField Reduction Primes Completions Avoidance
open SinglePlace.Induction FiniteUnits CompletedPoints
open Module Function
open scoped TensorProduct NumberField
variable {K E L N : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K E] [Algebra K L] [Algebra K N]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {ι κ : Type u} [Fintype ι] [Fintype κ]

open Filter Topology
namespace Approximation

open SinglePlace.Induction.LocalIntegers

theorem locally_compact (v : Place K) : LocallyCompactSpace (fieldAt v) := by
  haveI := compact_ring v
  have h : IsCompact (Set.range (fun a : integers v ↦ a.val)) := isCompact_range continuous_subtype_val
  apply h.locallyCompactSpace_of_mem_nhds_of_addGroup (x:=0)
  refine Valued.mem_nhds.mpr ⟨1,?_⟩
  intro a ha
  change W (fieldAt v) (a - 0) < 1 at ha
  rw [sub_zero] at ha
  exact ⟨⟨a,ha.le⟩,rfl⟩

def finiteTarget (v : Place K) : Target K where
  F := (actual v).F
  compact := locally_compact v
  dense := (actual v).dense

theorem across (v : Place K) (s : K →+* ℝ) : (finiteTarget v).separates (arch s) := by
  apply Target.separates.symm
  have hp := RationalSet.prime v
  refine ⟨(Primes.below v : K),arch_prime s hp,?_⟩
  rw [map_natCast]
  exact (actual v).place.at_prime hp rfl

theorem find_integral {v w : Place K} (h : v ≠ w) :
    ∃ a : OK K, a ∈ v.val ∧ a ∉ w.val := by
  by_contra! hn
  have le : v.val ≤ w.val := fun a ha ↦ hn _ ha
  exact h (Subtype.ext ((res_max v).eq_of_le (res_max w).ne_top le))

theorem adic_distinct : Pairwise (fun v w : Place K ↦ (finiteTarget v).separates (finiteTarget w)) := by
  intro v w ne
  obtain ⟨a,ha,hb⟩ := find_integral ne
  obtain ⟨b,hc,hd⟩ := find_integral ne.symm
  refine ⟨b.val / a.val,?_,?_⟩
  · have h : a ≠ 0 := fun e ↦ hb (e.symm ▸ w.val.zero_mem)
    have z : 0 < ‖algebraMap K (actual v).F a.val‖ :=
      norm_pos_iff.mpr ((map_ne_zero_iff _ (algebraMap K (actual v).F).injective).mpr
        (fun e ↦ h (Subtype.ext e)))
    change 1 < ‖algebraMap K (actual v).F (b.val / a.val)‖
    rw [map_div₀,norm_div,(actual v).place.outside hd,one_lt_div z]
    exact ((actual v).place.reduction _).mpr ha
  · change ‖algebraMap K (actual w).F (b.val / a.val)‖ < 1
    rw [map_div₀,norm_div,(actual w).place.outside hb,div_one]
    exact ((actual w).place.reduction _).mpr hc

end Approximation

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedGTruncatedProduct
section

/-! # Detecting a product over truncated discrete valuation rings -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {k D K : Type u} [Field k] [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [CommRing K] [Algebra k K] [Algebra k D] [Finite (ResidueField D)]
    {n m a b : ℕ} {t : D}

open IsDiscreteValuationRing

omit [Finite (ResidueField D)] in
theorem truncate_dvd (ht : Irreducible t) (hn : a ≤ n) {x : D}
    (h : Ideal.Quotient.mk (maximalIdeal D ^ n) t ^ a ∣
      Ideal.Quotient.mk (maximalIdeal D ^ n) x) : x ∈ maximalIdeal D ^ a := by
  let f := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I:=maximalIdeal D) hn)
  have hh := map_dvd f h
  rw [map_pow,show ∀ z : D, f (Ideal.Quotient.mk _ z) =
    Ideal.Quotient.mk (maximalIdeal D ^ a) z from fun z ↦ Ideal.Quotient.factor_mk _ z,
    show f (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk (maximalIdeal D ^ a) x from
      Ideal.Quotient.factor_mk _ x,←map_pow] at hh
  have h₀ : t ^ a ∈ maximalIdeal D ^ a := by
    rw [(irreducible_iff_uniformizer t).mp ht,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr h₀,zero_dvd_iff] at hh
  exact Ideal.Quotient.eq_zero_iff_mem.mp hh

theorem truncated_product (hg : ClosedIntegral k K) (hn : 0 < n)
    {x y : (D ⧸ maximalIdeal D ^ n) ⊗[k] K} (φ ψ : K →ₗ[k] k)
    {c d : D} (hc : c ∉ maximalIdeal D ^ a) (hd : d ∉ maximalIdeal D ^ b)
    (hab : a + b ≤ n)
    (hx : slice (D ⧸ maximalIdeal D ^ n) φ x = Ideal.Quotient.mk _ c)
    (hy : slice (D ⧸ maximalIdeal D ^ n) ψ y = Ideal.Quotient.mk _ d) :
    x * y ≠ 0 := by
  obtain ⟨t,ht⟩ := exists_irreducible D
  let I := maximalIdeal D ^ n
  let B := D ⧸ I
  let q := Ideal.Quotient.mk I
  let T := firstMap k B K (q t)
  let s : B →ₐ[k] ResidueField D := {
    Ideal.Quotient.factor (Ideal.pow_le_self (I:=maximalIdeal D) hn.ne') with
    commutes' := fun _ ↦ rfl }
  haveI : Module.Finite k (ResidueField D) := Module.Finite.of_finite
  haveI : IsDomain (K ⊗[k] ResidueField D) := hg _
  let e := Algebra.TensorProduct.comm k (ResidueField D) K
  haveI : IsDomain (ResidueField D ⊗[k] K) := Function.Injective.isDomain e e.injective
  have ht' := (irreducible_iff_uniformizer t).mp ht
  have hq (r : D) : s (q r) = 0 ↔ t ∣ r := by
    change residue D r = 0 ↔ _
    rw [residue_eq_zero_iff,ht',Ideal.mem_span_singleton]
  have hs (r : B) (h : s r = 0) : q t ∣ r := by
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
    exact map_dvd q ((hq r).mp h)
  have hm {m : ℕ} (hm : m < n) (r : B) (h : (q t)^m * r = 0) : s r = 0 := by
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
    apply (hq r).mpr
    change (q t)^m * q r = 0 at h
    rw [←map_pow,←map_mul] at h
    have he := Ideal.Quotient.eq_zero_iff_mem.mp h
    change t ^ m * r ∈ maximalIdeal D ^ n at he
    rw [ht',Ideal.span_singleton_pow,Ideal.mem_span_singleton] at he
    apply (mul_dvd_mul_iff_left (pow_ne_zero m ht.ne_zero)).mp
    rw [←pow_succ]
    exact (pow_dvd_pow t hm).trans he
  have h (m : ℕ) {z w : B ⊗[k] K} (hm' : m < n) (h : T ^ m * (z*w) = 0) :
      T ∣ z ∨ T ∣ w := drop_order s hs (hm hm') h
  have ha : ¬ T ^ a ∣ x := by
    intro hh
    unfold T at hh
    rw [← map_pow] at hh
    have he := slice_divides hh φ
    rw [hx] at he
    exact hc (truncate_dvd ht (by omega : a ≤ n) he)
  have hb : ¬ T ^ b ∣ y := by
    intro hh
    unfold T at hh
    rw [← map_pow] at hh
    have he := slice_divides hh ψ
    rw [hy] at he
    exact hd (truncate_dvd ht (by omega : b ≤ n) he)
  simpa only [pow_zero,one_mul] using bounded_mul (t:=T) (n:=n)
    (fun {m} _ _ ↦ h m) ha hb (by omega : 0+a+b ≤ n)

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedSBox
section




/-! # A saturated finite lattice from a separating family -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

variable {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
  {x : R} [IsLocalization.Away x S]
variable {V : Type u} [CommRing V] [Algebra S V] [Algebra R V] [IsScalarTower R S V]

variable {ι : Type v} [Fintype ι]
def box (f : ι → V →ₗ[R] S) : Submodule R V :=
  Submodule.comap (LinearMap.pi f)
    (LinearMap.range (LinearMap.pi (fun i : ι ↦
      (Algebra.linearMap R S).comp (LinearMap.proj i : (ι → R) →ₗ[R] R))))

omit [IsDomain R] [Algebra S V] [IsScalarTower R S V] [Fintype ι] in
theorem box_mem (f : ι → V →ₗ[R] S) (v : V) :
    v ∈ box f ↔ ∀ i, ∃ a : R, algebraMap R S a = f i v := by
  constructor
  · rintro ⟨w,hw⟩ i
    exact ⟨w i,congrFun hw i⟩
  · intro h
    choose w hw using h
    exact ⟨w,funext hw⟩

omit [IsDomain R] [Algebra S V] [IsScalarTower R S V] in
theorem box_finite [IsNoetherianRing R] (f : ι → V →ₗ[R] S)
    (hf : ∀ v : V, (∀ i, f i v=0) → v=0) : Module.Finite R (box f) := by
  let ell := LinearMap.pi (fun i : ι ↦
    (Algebra.linearMap R S).comp (LinearMap.proj i : (ι → R) →ₗ[R] R))
  let g : box f →ₗ[R] LinearMap.range ell :=
    ((LinearMap.pi f).comp (box f).subtype).codRestrict _ (fun z ↦ z.property)
  apply Module.Finite.of_injective g
  intro a b he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply hf
  intro i
  rw [map_sub,sub_eq_zero]
  exact congrFun (congrArg Subtype.val he) i

omit [Algebra S V] [IsScalarTower R S V] [Fintype ι] in
theorem box_sat [hp : (Ideal.span ({x} : Set R)).IsPrime] (hx : x≠0)
    (f : ι → V →ₗ[R] S) {y : R} (hy : ¬x∣y) (v : V)
    (h : y • v ∈ box f) : v ∈ box f := by
  rw [box_mem] at h ⊢
  intro i
  apply remove_scalar hx hy
  rw [← Algebra.smul_def,← map_smul]
  exact h i

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSGeo
section




/-! # Clearing denominators in the geometric generic fibre -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

variable {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
  {x : R} [IsLocalization.Away x S]
variable {V : Type u} [CommRing V] [Algebra S V] [Algebra R V] [IsScalarTower R S V]

theorem away_bound [Algebra.Etale S V] (hx : x≠0)
    {ι : Type v} [Fintype ι] (f : ι → V →ₗ[S] S) :
    ∃ a : R, a ≠ 0 ∧ ∀ j v, IsIntegral R v → IsIntegral R (a • f j v) := by
  let F := FractionRing R
  let K := AlgebraicClosure F
  haveI : Algebra.IsAlgebraic R K := (IsFractionRing.comap_isAlgebraic_iff
    (A:=R) (K:=F) (C:=K)).mpr inferInstance
  have hi : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective R F)
  have hu : IsUnit (algebraMap R K x) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hi).mpr hx)
  let ψ : S →+* K := IsLocalization.Away.lift x hu
  have he : Function.Injective ψ := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers x)]
    intro a b
    rw [IsLocalization.Away.lift_eq,IsLocalization.Away.lift_eq,hi.eq_iff,(away_inj S hx).eq_iff]
  letI := ψ.toAlgebra
  haveI : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq'
    (IsLocalization.Away.lift_comp (S:=S) x hu).symm
  exact integral_bound (K:=K) he f

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSStable
section




/-! # A finite lattice containing integral elements and saturated outside the divisor -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

variable {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
  {x : R} [IsLocalization.Away x S]
variable {V : Type u} [CommRing V] [Algebra S V] [Algebra R V] [IsScalarTower R S V]

variable [IsNoetherianRing R] [hp : (Ideal.span ({x} : Set R)).IsPrime]
    [Module.Finite S V] [Module.Flat S V] [Algebra.Etale S V]

include S in
theorem stable_box (hx : x≠0) :
    ∃ M : Submodule R V, Module.Finite R M ∧
      (∀ v : V, IsIntegral R v → v ∈ M) ∧
      ∀ y : R, ¬x∣y → ∀ v : V, y • v ∈ M → v ∈ M := by
  haveI : IsNoetherianRing S :=
    IsLocalization.isNoetherianRing (Submonoid.powers x) S inferInstance
  haveI : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors R (M:=Submonoid.powers x)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
  obtain ⟨n,g,hg⟩ := separating_forms S V
  obtain ⟨a,ha,hb⟩ := away_bound (S:=S) hx g
  let f : Fin n → V →ₗ[R] S := fun i ↦ a • ((g i).restrictScalars R)
  have he : ∀ v : V, (∀ i, f i v = 0) → v=0 := by
    intro v hv
    apply hg
    intro i
    have h : a • g i v = 0 := hv i
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero_iff _ (away_inj S hx)).mpr ha)
  refine ⟨box f,box_finite f he,fun v hv ↦ ?_,fun y hy v ↦ box_sat hx f hy v⟩
  apply (box_mem f v).mpr
  intro i
  exact away_integral hx (hb i v hv)

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSNormal
section



/-! # Finiteness and saturation of the integral closure on the puncture -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

variable {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
  {x : R} [IsLocalization.Away x S]
variable {V : Type u} [CommRing V] [Algebra S V] [Algebra R V] [IsScalarTower R S V]

variable [IsNoetherianRing R] [hp : (Ideal.span ({x} : Set R)).IsPrime]
    [Module.Finite S V] [Module.Flat S V] [Algebra.Etale S V]

include S in
theorem cover_of_etale (hx : x≠0) : Cover x V := by
  obtain ⟨M,hM,hm,hs⟩ := stable_box (S:=S) (V:=V) hx
  refine ⟨?_,clear_open (S:=S),?_,?_⟩
  · rw [IsScalarTower.algebraMap_apply R S V]
    exact (IsLocalization.Away.algebraMap_isUnit (S:=S) x).map _
  · let f : (integralClosure R V) →ₗ[R] M :=
      (integralClosure R V).toSubmodule.subtype.codRestrict M (fun v ↦ hm _ v.property)
    exact Module.Finite.of_injective f
      (fun a b h ↦ Subtype.ext (congrArg (fun z : M ↦ z.val) h))
  · intro y hy v hv
    apply pow_test M
    intro n
    have h : y^n • v^n ∈ M := by
      rw [← smul_pow]
      exact hm _ (hv.pow n)
    suffices hh : ∀ m : ℕ, y^m • v^n ∈ M → v^n ∈ M from hh n h
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',mul_smul]
      exact fun h ↦ ih (hs y hy _ h)

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSHomNil
section



/-! # Reducedness on homogeneous vectors in the generic fibre -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {V : Type u} [CommRing V] [Nontrivial V] [Algebra R V]

variable {z : Lat d x V}

variable {I : Type v} [Fintype I] {b : Basis I (Root d x) (Lat d x V)}
  {g : I → ZMod d}

open scoped TensorProduct
variable {F : Type u} [Field F] [Algebra (Root d x) F]

theorem Coordinated.lift_vector (hb : Coordinated b g)
    (hF : ∀ f : I → F, ∃ u : F, u ≠ 0 ∧ ∃ r : I → R,
      (∀ i, algebraMap (Root d x) F (algebraMap R (Root d x) (r i)) = u * f i) ∧
      ∀ i, f i = 0 → r i = 0)
    {s : ZMod d} {y : F ⊗[Root d x] Lat d x V} (hy : Homog (b.baseChange F) g s y) :
    ∃ u : F, u ≠ 0 ∧ ∃ z : Lat d x V, Pure s z.val ∧ (1:F) ⊗ₜ[Root d x] z = u • y := by
  obtain ⟨u,hu,r,hr,he⟩ := hF fun i ↦ (b.baseChange F).repr y i
  obtain ⟨z,hz,hz'⟩ := hb.lin_lift (s:=s) r (fun i hi ↦ he _ (hy i hi))
  refine ⟨u,hu,z,hz,?_⟩
  apply (b.baseChange F).repr.injective
  ext i
  rw [Basis.baseChange_repr_tmul,hz',Algebra.smul_def,mul_one,hr,map_smul,
    Finsupp.smul_apply,smul_eq_mul]

theorem Coordinated.homogeneous_reduced (hb : Coordinated b g)
    (h : Cover x V) (hd : Divisible (Fintype.card I) d)
    (hk : ∀ a : Root d x, algebraMap (Root d x) F a = 0 ↔ reduce d x a = 0)
    (hF : ∀ f : I → F, ∃ u : F, u ≠ 0 ∧ ∃ r : I → R,
      (∀ i, algebraMap (Root d x) F (algebraMap R (Root d x) (r i)) = u * f i) ∧
      ∀ i, f i = 0 → r i = 0)
    (s : ZMod d) (y : F ⊗[Root d x] Lat d x V) (hy : Homog (b.baseChange F) g s y)
    (hn : IsNilpotent y) : y = 0 := by
  obtain ⟨u,hu,z,hz,e⟩ := hb.lift_vector hF hy
  obtain ⟨w,hw⟩ := h.nil_lift b hd (fun a ↦ (hk a).mp) hz (e.symm ▸ hn.smul u)
  apply (smul_eq_zero.mp (show u • y = 0 from ?_)).resolve_left hu
  rw [← e,hw,← TensorProduct.smul_tmul,Algebra.smul_def,(hk _).mpr (reduce_rad _ _),
    zero_mul,TensorProduct.zero_tmul]

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSPerfect
section



/-! # An etale finite free algebra has perfect trace -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Module Matrix
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {ι : Type v} [Fintype ι] {b : Basis ι R A} {c : ι → A}

theorem unit_of_geometric_points {x : R}
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (f : R →+* K), f x ≠ 0) : IsUnit x := by
  by_contra hn
  obtain ⟨m,hm,hx⟩ := exists_max_ideal_of_mem_nonunits (a := x) hn
  letI := Ideal.Quotient.field m
  let K := AlgebraicClosure (R ⧸ m)
  apply h K ((algebraMap (R ⧸ m) K).comp (Ideal.Quotient.mk m))
  rw [RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]

theorem etale_gram [Algebra.Etale R A] (b : Basis ι R A) : IsUnit (gram b).det := by
  apply unit_of_geometric_points
  intro K _ _ f
  letI := f.toAlgebra
  change algebraMap R K (gram b).det ≠ 0
  rw [gram_base]
  exact split_gram _

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSOpenBounds
section




/-! # Bound on the rank and discriminant after restriction to the open -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open scoped TensorProduct
variable {U S V T A : Type u} [CommRing U] [Nontrivial U] [CommRing S] [CommRing V]
    [CommRing T] [CommRing A] [Algebra T A] [Algebra S V] [Algebra S U] [Algebra T U]

theorem open_bound {I : Type v} [Fintype I] (b : Basis I T A) {n : ℕ}
    (f : (Fin n → S) →ₗ[S] V) (hf : Function.Surjective f)
    (e : (U ⊗[S] V) ≃ₐ[U] (U ⊗[T] A)) : Fintype.card I ≤ n := by
  let g := e.toLinearMap.comp (f.baseChange U)
  have hg : Function.Surjective g :=
    e.surjective.comp (f.lTensor_surjective U hf)
  choose c hc using fun i ↦ hg (b.baseChange U i)
  have hi : LinearIndependent U c := by
    apply LinearIndependent.of_comp g
    rw [show g ∘ c = b.baseChange U from funext hc]
    exact (b.baseChange U).linearIndependent
  simpa only [Fintype.card_fin] using
    ((Pi.basisFun S (Fin n)).baseChange U).card_le_card_of_linearIndependent hi

omit [Nontrivial U] in
theorem open_gram [Algebra.Etale S V] {I : Type v} [Fintype I] (b : Basis I T A)
    (e : (U ⊗[S] V) ≃ₐ[U] (U ⊗[T] A)) :
    IsUnit (algebraMap T U (gram b).det) := by
  haveI := Algebra.Etale.of_equiv e
  rw [gram_base]
  exact etale_gram _

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSPoint
section




/-! # Clearing homogeneous coordinates at the generic point of the divisor -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}

open scoped nonZeroDivisors
variable [hp : (Ideal.span ({x}:Set R)).IsPrime]

abbrev Generic (x : R) := FractionRing (Closed x)

def genericPoint (d : ℕ) [NeZero d] (x : R) [hp : (Ideal.span ({x}:Set R)).IsPrime] :
    Root d x →+* Generic x :=
  (algebraMap (Closed x) (Generic x)).comp (reduce d x)

theorem generic_zero (a : Root d x) :
    genericPoint d x a = 0 ↔ reduce d x a = 0 :=
  by rw [genericPoint,RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective _ _)]

theorem generic_rad (d : ℕ) [NeZero d] (x : R) [hp : (Ideal.span ({x}:Set R)).IsPrime] :
    genericPoint d x (rad d x) = 0 :=
  (generic_zero _).mpr (reduce_rad d x)

omit [Nontrivial R] in
theorem generic_clear (d : ℕ) [NeZero d] {I : Type v} [Fintype I] (f : I → Generic x) :
    ∃ u : Generic x, u ≠ 0 ∧ ∃ r : I → R,
      (∀ i, genericPoint d x (algebraMap R (Root d x) (r i)) = u * f i) ∧
      ∀ i, f i = 0 → r i = 0 := by
  obtain ⟨a,ha⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Closed x)) f
  let u := algebraMap (Closed x) (Generic x) a
  have hu : u ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp a.property)
  have hh (i : I) : ∃ r : R,
      genericPoint d x (algebraMap R (Root d x) r) = u * f i ∧
      (f i = 0 → r=0) := by
    by_cases hi : f i=0
    · exact ⟨0,by rw [map_zero,map_zero,hi,mul_zero],fun _ ↦ rfl⟩
    obtain ⟨b,hb⟩ := ha i
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨r,?_,fun e ↦ (hi e).elim⟩
    rw [genericPoint,RingHom.comp_apply,reduce_const]
    rw [Algebra.smul_def] at hb
    exact hb
  choose r hr he using hh
  exact ⟨u,hu,r,hr,he⟩

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedGOldCharacters
section

/-! # From the explicit matrix cases to the tame residue characters -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open MatrixTheorem

theorem characters_of_matrix (H : MatrixTheorem.Thorne.{u} p) :
    CharacterStatements.{u} p := by
  intro A ι F _ _ _ _ _ _ _ _ _ _ _ _ g a q ha hq hm hF hg
  obtain ⟨h₁,h₂⟩ := H (ι:=ι) ha hq hm
  refine ⟨?_,?_⟩
  · rwa [characterEquations_eq q (α:=fun _ ↦ 1) (fun i ↦ by simp [MatrixTheorem.value])]
  intro χ hi hr
  let α := fun i ↦ MatrixTheorem.value g (χ i)
  rw [characterEquations_eq q (α:=α) (fun _ ↦ rfl)]
  apply h₂
  · intro i j h
    apply hi
    apply (MonoidHom.eq_iff_eq_on_generator hg _ _).2
    exact inv_injective (Units.ext h)
  · intro i
    have he := congrArg (residue A) (χ i g).inv_mul
    rwa [map_mul,hr,mul_one,map_one] at he
  intro i
  rw [← hF]
  have he : g ^ (Nat.card F - 1) = 1 := by
    rw [← Nat.card_units]
    exact pow_card_eq_one'
  unfold α
  rw [← value_pow,he]
  simp [MatrixTheorem.value]

end BUFM.TameGeometry.Direct
end


end
