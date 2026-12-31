import BUFM.FirstDigit
import BUFM.RationalStart
import BUFM.ViewBelow
import BUFM.QuadraticTower
import Mathlib.FieldTheory.PrimitiveElement
import BUFM.DisjointFields
import CoreBatch00191
import BUFM.MatrixDensity
import CoreBatch00110
import BUFM.PolarMap
import CoreBatch00101
import CoreBatch00190


-- Positive.CyclotomicInertiaOrder
section




/-! # An inertia element of infinite cyclotomic order after any finite extension -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

theorem infinite_unit (p : ℕ) [Fact p.Prime] : ∃ u : ℤ_[p]ˣ, ¬ IsOfFinOrder u := by
  have hu : IsUnit (((p+1 : ℕ) : ℤ_[p])) :=
    unit_digit.mpr (by rw [map_natCast,Nat.cast_add,Nat.cast_one,ZMod.natCast_self,zero_add]; exact one_ne_zero)
  refine ⟨hu.unit,fun ha ↦ ?_⟩
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
  have h : (((p+1 : ℕ) : ℤ_[p])) ^ n = 1 :=
    (Units.val_pow_eq_pow_val hu.unit n).symm.trans (congrArg Units.val he)
  have he' : (p+1 : ℕ)^n = 1 := by exact_mod_cast h
  exact (one_lt_pow₀ (Nat.succ_lt_succ (Fact.out : p.Prime).pos) hn.ne').ne' he'

theorem infinite_inertia (R : FieldView L A) (hf : SinglePrime.FullInertia L p)
    {y : Place A} {m : RootIdeal A} (hy : (p : OK A) ∈ y.val) (hm : Above m y) :
    ∃ z : inertia m, ¬ IsOfFinOrder (epsilon A p z.val) := by
  obtain ⟨u,hu⟩ := infinite_unit p
  obtain ⟨g,hg,he⟩ := hf _ ((FieldView.residue_below y p).mpr hy) _ (R.above_below hm) u
  haveI := R.finite
  haveI : R.emb.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let H := R.emb.range.normalCore
  have hi : H.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨x,hx⟩ := R.emb.range.normalCore_le (H.pow_index_mem g)
  have hm' : InertiaAt m x := by
    rw [← R.transfer_back m,← R.inert,hx]
    exact (inertia _).pow_mem hg _
  refine ⟨⟨x,hm'⟩,fun ha ↦ hu ?_⟩
  obtain ⟨k,hk,hK⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨H.index * k,Nat.mul_pos (Nat.pos_of_ne_zero hi) hk,?_⟩
  rw [pow_mul,← he,← map_pow,← hx,R.cyclotomic]
  exact hK

end Completions

end BUFM.PositiveBG

end
end


-- Positive.AvoidanceFields
section



/-! # Combining both finite fields of avoidance over the auxiliary field -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes
universe u v w
set_option maxHeartbeats 1200000

variable {M N K : Type u} [Field M] [Field N] [Field K]
    [NumberField M] [NumberField N] [NumberField K] [Algebra M N]
    [Algebra N K] [Algebra M K] [IsScalarTower M N K]
    {C : IntermediateField M (AlgebraicClosure M)}
    {D L : IntermediateField N (AlgebraicClosure N)}
    (Y : FieldView M N) (Z : FieldView N K)

omit [NumberField N] in
theorem enlarge (hC : FiniteDimensional M C) (hD : FiniteDimensional N D) :
    ∃ L : IntermediateField N (AlgebraicClosure N),
      FiniteDimensional N L ∧ D ≤ L ∧ ∀ z ∈ C, Y.e z ∈ L := by
  let f : C →ₐ[M] AlgebraicClosure N := Y.e.toAlgHom.comp C.val
  obtain ⟨a,ha⟩ := Field.exists_primitive_element M C
  let B := IntermediateField.adjoin N ({f a} : Set (AlgebraicClosure N))
  haveI : FiniteDimensional N B :=
    finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  have he : (⊤ : IntermediateField M C) ≤ (B.restrictScalars M).comap f := by
    rw [← ha,adjoin_simple_le_iff]
    exact mem_adjoin_simple_self N (f a)
  refine ⟨D ⊔ B,finiteDimensional_sup D B,le_sup_left,?_⟩
  intro z hz
  have hx : f ⟨z,hz⟩ ∈ B := he (show (⟨z,hz⟩ : C) ∈ (⊤ : IntermediateField M C) from mem_top)
  exact (show B ≤ D ⊔ B from le_sup_right) hx

omit [NumberField M] [NumberField N] [NumberField K] in
theorem tower_subfield (x : K) : Y.e ((Y.tower Z).subfield x) = Z.subfield x := by
  apply Z.e.injective
  exact ((Y.tower Z).over x).trans (Z.over x).symm

end BUFM.Reduction.FieldView

end
end


-- Positive.AvoidanceInTowers
section


/-! # Preservation of the first choice under a second disjoint extension -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes
universe u v w
set_option maxHeartbeats 1200000

variable {M N K : Type u} [Field M] [Field N] [Field K]
    [NumberField M] [NumberField N] [NumberField K] [Algebra M N]
    [Algebra N K] [Algebra M K] [IsScalarTower M N K]
    {C : IntermediateField M (AlgebraicClosure M)}
    {D L : IntermediateField N (AlgebraicClosure N)}
    (Y : FieldView M N) (Z : FieldView N K)

omit [NumberField M] [NumberField N] [NumberField K] in
theorem avoids_tower (hY : Y.subfield.fieldRange ⊓ C = ⊥)
    (hZ : Z.subfield.fieldRange ⊓ L = ⊥) (hc : ∀ z ∈ C, Y.e z ∈ L) :
    (Y.tower Z).subfield.fieldRange ⊓ C = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨⟨x,rfl⟩,hx⟩ := mem_inf.mp hz
  have hZ' : Y.e ((Y.tower Z).subfield x) ∈ Z.subfield.fieldRange ⊓ L :=
    mem_inf.mpr ⟨⟨x,(Y.tower_subfield Z x).symm⟩,hc _ hx⟩
  rw [hZ,mem_bot] at hZ'
  obtain ⟨y,hy⟩ := hZ'
  rw [← hY]
  exact mem_inf.mpr ⟨⟨y,Y.e.injective ((Y.over y).trans hy)⟩,hx⟩

omit [NumberField N] in
theorem simultaneous_avoidance (hY : Y.subfield.fieldRange ⊓ C = ⊥)
    (hC : FiniteDimensional M C) (hD : FiniteDimensional N D) :
    ∃ L : IntermediateField N (AlgebraicClosure N), FiniteDimensional N L ∧
      ∀ (K : Type u) [Field K] [Algebra N K] [Algebra M K] [IsScalarTower M N K]
        (Z : FieldView N K), Z.subfield.fieldRange ⊓ L = ⊥ →
        Z.subfield.fieldRange ⊓ D = ⊥ ∧
          (Y.tower Z).subfield.fieldRange ⊓ C = ⊥ := by
  obtain ⟨L,hL,hd,hc⟩ := Y.enlarge hC hD
  refine ⟨L,hL,?_⟩
  intro K _ _ _ _ Z hZ
  exact ⟨eq_bot_iff.mpr ((inf_le_inf_left _ hd).trans hZ.le),Y.avoids_tower Z hY hZ hc⟩

end BUFM.Reduction.FieldView

end
end


-- Positive.NormalAvoidance
section



/-! # A single Galois avoidance field over the totally real base -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes
universe u v w
set_option maxHeartbeats 1200000

variable {M N K : Type u} [Field M] [Field N] [Field K]
    [NumberField M] [NumberField N] [NumberField K] [Algebra M N]
    [Algebra N K] [Algebra M K] [IsScalarTower M N K]
    {C : IntermediateField M (AlgebraicClosure M)}
    {D L : IntermediateField N (AlgebraicClosure N)}
    (Y : FieldView M N) (Z : FieldView N K)

open InfiniteGalois Avoidance
open scoped Pointwise

theorem normal_control (hL : FiniteDimensional N L) :
    ∃ B : Subgroup (GK M), B.Normal ∧ IsOpen (B : Set (GK M)) ∧ B ≤ L.fixingSubgroup.map Y.emb := by
  haveI := compact_galois (K := M)
  haveI := top_group (K := M)
  let W : OpenSubgroup (GK M) :=
    ⟨L.fixingSubgroup.map Y.emb,Y.open_embedding.isOpenMap _ ((isOpen_iff_finite L).mpr hL)⟩
  letI := Subgroup.quotient_finite_of_isOpen W.toSubgroup W.isOpen
  letI : W.toSubgroup.FiniteIndex := W.finiteIndex_of_finite_quotient
  exact ⟨W.toSubgroup.normalCore,inferInstance,
    Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (W.toSubgroup.normalCore_isClosed W.isClosed),W.toSubgroup.normalCore_le⟩

omit [NumberField M] [NumberField K] [Algebra M K] [IsScalarTower M N K] in
theorem field_intersection (h : ∀ g : GK N, ∃ (x : GK K) (z : GK N),
    z ∈ L.fixingSubgroup ∧ Z.emb x * z = g) :
    Z.subfield.fieldRange ⊓ L = ⊥ := by
  apply eq_bot_iff.mpr
  intro y hy
  rw [← fixedField_bot,mem_fixedField_iff]
  intro g _
  obtain ⟨x,z,hz,rfl⟩ := h g
  have hx : Z.emb x ∈ Z.subfield.fieldRange.fixingSubgroup := by
    rw [← Z.range_eq]
    exact ⟨x,rfl⟩
  have ha := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hx y (mem_inf.mp hy).1
  have hb := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hz y (mem_inf.mp hy).2
  exact (congrArg (actOn (Z.emb x)) hb).trans ha

end BUFM.Reduction.FieldView

end
end


-- Positive.QuadraticIntersection
section


/-! # The intersection of the real and CM Galois subgroups -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes
universe u v w
set_option maxHeartbeats 1200000

variable {M N K : Type u} [Field M] [Field N] [Field K]
    [NumberField M] [NumberField N] [NumberField K] [Algebra M N]
    [Algebra N K] [Algebra M K] [IsScalarTower M N K]
    {C : IntermediateField M (AlgebraicClosure M)}
    {D L : IntermediateField N (AlgebraicClosure N)}
    (Y : FieldView M N) (Z : FieldView N K)

open InfiniteGalois Avoidance
open scoped Pointwise

variable {F : Type u} [Field F] [NumberField F] [Algebra M F]
    [Algebra F K] [IsScalarTower M F K] (V : FieldView M F) (T : FieldView F K)
    {x : GK F}

omit [NumberField M] [NumberField N] [NumberField K] [Algebra M K]
    [IsScalarTower M N K] [IsScalarTower M F K] in
theorem real_preimage (ht : ∀ g, Y.emb (Z.emb g) = V.emb (T.emb g))
    (hq : Module.finrank F K = 2) (hx : V.emb x ∉ Y.emb.range)
    {g : GK F} (hg : V.emb g ∈ Y.emb.range) : g ∈ T.emb.range := by
  let δ := T.quadratic hq
  have hd : ∀ a : GK F, δ a = 1 → a ∈ T.emb.range := by
    intro a h
    rw [← quadratic_kernel (V' := T) hq]
    exact h
  have hm : ∀ a : GK F, δ a = 1 → V.emb a ∈ Y.emb.range := by
    intro a h
    obtain ⟨z,rfl⟩ := hd a h
    exact ⟨Z.emb z,ht z⟩
  rcases Int.units_eq_one_or (δ g) with h|h
  · exact hd g h
  rcases Int.units_eq_one_or (δ x) with h'|h'
  · exact (hx (hm _ h')).elim
  have hy := hm (x*g) (by rw [map_mul,h,h']; simp)
  rw [map_mul] at hy
  exact (hx ((Y.emb.range.mul_mem_cancel_right hg).mp hy)).elim

omit [NumberField K] [NumberField F] [NumberField N] in
theorem real_control (h : Module.finrank M N = 2) (hn : Nonreal N)
    {φ : M →+* ℂ} (hc : RealLift φ (V.emb x)) : V.emb x ∉ Y.emb.range := by
  rw [← quadratic_kernel (V' := Y) h,MonoidHom.mem_ker,negative h hn hc]
  decide

end BUFM.Reduction.FieldView

end
end


-- Positive.RealAvoidance
section


/-! # Scalar extension of the avoided fields through a CM quadratic square -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes
universe u v w
set_option maxHeartbeats 1200000

variable {M N K : Type u} [Field M] [Field N] [Field K]
    [NumberField M] [NumberField N] [NumberField K] [Algebra M N]
    [Algebra N K] [Algebra M K] [IsScalarTower M N K]
    {C : IntermediateField M (AlgebraicClosure M)}
    {D L : IntermediateField N (AlgebraicClosure N)}
    (Y : FieldView M N) (Z : FieldView N K)

open InfiniteGalois Avoidance
open scoped Pointwise

variable {F : Type u} [Field F] [NumberField F] [Algebra M F]
    [Algebra F K] [IsScalarTower M F K] (V : FieldView M F) (T : FieldView F K)
    {x : GK F}
omit [NumberField K] [Algebra M K] [IsScalarTower M N K] [IsScalarTower M F K] in
theorem descends {B : Subgroup (GK M)} [B.Normal] (ho : IsOpen (B : Set (GK M)))
    (hb : B ≤ L.fixingSubgroup.map Y.emb)
    (ht : ∀ g, Y.emb (Z.emb g) = V.emb (T.emb g))
    (hq : Module.finrank F K = 2) (hx : V.emb x ∉ Y.emb.range)
    (hd : V.subfield.fieldRange ⊓ fixedField B = ⊥) :
    Z.subfield.fieldRange ⊓ L = ⊥ := by
  apply Z.field_intersection
  intro g
  have h : Y.emb g ∈ (V.emb.range : Set (GK M)) * (B : Set (GK M)) := by
    rw [← Subgroup.mul_normal,sup_top ho V hd]
    exact Subgroup.mem_top _
  obtain ⟨_,⟨a,rfl⟩,k,hk,hg⟩ := h
  obtain ⟨z,hz,rfl⟩ := hb hk
  have hy : V.emb a ∈ Y.emb.range :=
    (Y.emb.range.mul_mem_cancel_right (show Y.emb z ∈ Y.emb.range from ⟨z,rfl⟩)).mp ⟨g,hg.symm⟩
  obtain ⟨w,rfl⟩ := Y.real_preimage Z V T ht hq hx hy
  exact ⟨w,z,hz,Y.injective (by rw [map_mul,ht]; exact hg)⟩

theorem avoid_over_real (hL : FiniteDimensional N L) (h : Module.finrank M N = 2)
    (hn : Nonreal N) :
    ∃ B : AlgebraicField M, FiniteDimensional M B ∧ IsGalois M B ∧
    ∀ (F K : Type u) [Field F] [NumberField F] [Field K] [Algebra M F] [Algebra F K] [Algebra N K]
      (Z : FieldView N K) (V : FieldView M F) (T : FieldView F K) {x : GK F} {φ : M →+* ℂ},
      (∀ g, Y.emb (Z.emb g) = V.emb (T.emb g)) → Module.finrank F K = 2 →
      RealLift φ (V.emb x) → V.subfield.fieldRange ⊓ B = ⊥ → Z.subfield.fieldRange ⊓ L = ⊥ := by
  obtain ⟨B,hB,ho,hb⟩ := Y.normal_control hL
  obtain ⟨hf,hg⟩ := finite_galois ho hB
  refine ⟨_,hf,hg,?_⟩
  intro F K _ _ _ _ _ _ Z V T x φ ht hq hc hd
  exact Y.descends Z V T ho hb ht hq (Y.real_control V h hn hc) hd

end BUFM.Reduction.FieldView

end
end


-- Positive.JointAvoidance
section


/-! # One real avoidance condition preserves both representations -/
noncomputable section
namespace BUFM.Reduction.FieldView
open IntermediateField Module Primes
universe u v w
set_option maxHeartbeats 1200000

variable {M N K : Type u} [Field M] [Field N] [Field K]
    [NumberField M] [NumberField N] [NumberField K] [Algebra M N]
    [Algebra N K] [Algebra M K] [IsScalarTower M N K]
    {C : IntermediateField M (AlgebraicClosure M)}
    {D L : IntermediateField N (AlgebraicClosure N)}
    (Y : FieldView M N) (Z : FieldView N K)

open InfiniteGalois Avoidance
open scoped Pointwise

variable {A : Type u} [Field A] [NumberField A] [Algebra A N] (V : FieldView A N)

/-- The first prescribed intersection is over M. The new control is
over N. After the real extension both controls still hold over their
original bases. -/
theorem both_avoid (hY : Y.subfield.fieldRange ⊓ C = ⊥)
    (hC : FiniteDimensional M C) (hD : FiniteDimensional N D)
    (h : Module.finrank A N = 2) (hn : Nonreal N) :
    ∃ B : AlgebraicField A, FiniteDimensional A B ∧ IsGalois A B ∧
    ∀ (F K : Type u) [Field F] [NumberField F] [Field K] [Algebra A F] [Algebra F K]
      [Algebra M K] [Algebra N K] [IsScalarTower M N K]
      (Z : FieldView N K) (W : FieldView A F) (T : FieldView F K) {x : GK F} {φ : A →+* ℂ},
      (∀ g, V.emb (Z.emb g) = W.emb (T.emb g)) → Module.finrank F K = 2 →
      RealLift φ (W.emb x) → W.subfield.fieldRange ⊓ B = ⊥ →
      Z.subfield.fieldRange ⊓ D = ⊥ ∧ (Y.tower Z).subfield.fieldRange ⊓ C = ⊥ := by
  obtain ⟨L,hL,hs⟩ := Y.simultaneous_avoidance hY hC hD
  obtain ⟨B,hB,hg,hb⟩ := V.avoid_over_real hL h hn
  refine ⟨B,hB,hg,?_⟩
  intro F K _ _ _ _ _ _ _ _ Z W T x φ ht hq hc hd
  exact hs K Z (hb F K Z W T ht hq hc hd)

end BUFM.Reduction.FieldView

end
end


-- Positive.MatchingAfterTwist
section


/-! # Matching after the algebraic weight twist and a finite-order correction -/
noncomputable section
namespace BUFM.Dwork.Correction
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {k O ι : Type u} [Field k] [CommRing O] [Fintype ι] [DecidableEq ι]
    {G : Type v} [Group G] {q : O →+* k}

variable {P : GL ι O} {S : GL ι k} {W : G →* GL ι O} {r : G → GL ι k}
    {θ : G →* Oˣ} {σ : G → G}

variable [CharP k 2] [Finite k] [IsLocalHom q]

theorem adjustWithDet [Nonempty ι] {ν μ : G →* Oˣ} (h : Equation σ W P ν)
    (hn : Odd (Fintype.card ι)) (hq : Function.Surjective q)
    (hw : ∀ g, μ (σ g) * μ g * ν g = θ g)
    (hf : (Set.range θ).Finite)
    (hd : (Set.range (GeneralLinearGroup.det.comp (twist W μ))).Finite)
    (hP' : P.valᵀ = P.val) {τ : G →* kˣ}
    (hl : ∀ g, q (μ g) * (τ g).val = 1)
    (hW : ∀ g, q.mapMatrix (W g).val = (τ g).val • (r g).val)
    {a : kˣ} (hP : q.mapMatrix P.val = a.val • S.val)
    (hS : ∀ g, (r (σ g)).val * S.val * (r g).valᵀ = S.val) :
    ∃ (χ : G →* Oˣ) (u : Oˣ), (∃ b, χ = repair (twist W μ) b) ∧
      (Set.range χ).Finite ∧
      Equation σ (twist (twist W μ) χ) (scale u P) 1 ∧
      (scale u P).valᵀ = (scale u P).val ∧ q.mapMatrix (scale u P).val = S.val ∧
      ∀ g, q.mapMatrix (twist (twist W μ) χ g).val = (r g).val := by
  have he : Equation σ (twist W μ) P θ := by
    have ht : scale (1:Oˣ) P = P := Units.ext (one_smul O P.val)
    simpa only [ht] using h.twist hw 1
  have hm (g) : q.mapMatrix (twist W μ g).val = (r g).val := by
    change q.mapMatrix (scale (μ g) (W g)).val = _
    rw [reduce_scale,hW,smul_smul,hl,one_smul]
  obtain ⟨b,u,hb⟩ := he.exact_match hn hq hf hd hP' hm hP hS
  exact ⟨_,u,⟨b,rfl⟩,hb⟩

end BUFM.Dwork.Correction

end
end


-- Positive.IntegralBasis
section



/-! # An integral change of frame for a polarized representation -/
noncomputable section
namespace BUFM.Dwork.Correction
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {k O ι : Type u} [Field k] [CommRing O] [Fintype ι] [DecidableEq ι]
    {G : Type v} [Group G] {q : O →+* k}

def rebasis (P : GL ι O) (W : G →* GL ι O) : G →* GL ι O where
  toFun g := P⁻¹ * W g * P
  map_one' := by simp
  map_mul' g h := by simp only [map_mul,mul_assoc,mul_inv_cancel_left]

def congruent (P J : GL ι O) := P⁻¹ * J * Polar.twist 1 P

theorem congruent_val (P J : GL ι O) :
    (congruent P J).val = P.inv * J.val * P.invᵀ := by
  change P.inv * J.val * ((1:O) • P.invᵀ) = _
  rw [one_smul]

theorem congruent_symm (P J : GL ι O) (h : J.valᵀ = J.val) :
    (congruent P J).valᵀ = (congruent P J).val := by
  rw [congruent_val,transpose_mul,transpose_mul,transpose_transpose,h,mul_assoc]

theorem re_det (P : GL ι O) (W : G →* GL ι O) :
    GeneralLinearGroup.det.comp (rebasis P W) = GeneralLinearGroup.det.comp W := by
  apply MonoidHom.ext
  intro g
  change GeneralLinearGroup.det (P⁻¹ * W g * P) = GeneralLinearGroup.det (W g)
  rw [map_mul,map_mul,map_inv,mul_comm _ (GeneralLinearGroup.det (W g)),mul_assoc,
    inv_mul_cancel,mul_one]

end BUFM.Dwork.Correction

end
end


-- Positive.PolarizedBasis
section


/-! # Equivariance under simultaneous change of basis -/
noncomputable section
namespace BUFM.Dwork.Correction
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {k O ι : Type u} [Field k] [CommRing O] [Fintype ι] [DecidableEq ι]
    {G : Type v} [Group G] {q : O →+* k}

variable {P : GL ι O} {S : GL ι k} {W : G →* GL ι O} {r : G → GL ι k}
    {θ : G →* Oˣ} {σ : G → G}

theorem twist_re (P : GL ι O) (W : G →* GL ι O) (χ : G →* Oˣ) :
    twist (rebasis P W) χ = rebasis P (twist W χ) := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  change (χ g).val • (P.inv * (W g).val * P.val) =
    P.inv * ((χ g).val • (W g).val) * P.val
  rw [Matrix.mul_smul,Matrix.smul_mul]

theorem Equation.change (h : Equation σ W P θ) (M : GL ι O) :
    Equation σ (rebasis M W) (congruent M P) θ := by
  intro g
  rw [congruent_val]
  change (M.inv * (W (σ g)).val * M.val) * (M.inv * P.val * M.invᵀ) *
    (M.inv * (W g).val * M.val)ᵀ = _
  have hm : M.invᵀ * M.valᵀ = 1 := by rw [← transpose_mul,M.val_inv,transpose_one]
  rw [transpose_mul,transpose_mul]
  have le : ∀ x : Matrix ι ι O, M.val * (M.inv * x) = x := by
    intro x; rw [← mul_assoc,M.val_inv,one_mul]
  have re : ∀ x : Matrix ι ι O, M.invᵀ * (M.valᵀ * x) = x := by
    intro x; rw [← mul_assoc,hm,one_mul]
  simp only [mul_assoc,le,re]
  rw [← mul_assoc P.val,← mul_assoc (W (σ g)).val,← mul_assoc (W (σ g)).val,h,
    Matrix.smul_mul,Matrix.mul_smul]

end BUFM.Dwork.Correction

end
end


-- Positive.ChangeFrameSimple
section



/-! # Transporting simplicity from the matching basis -/
noncomputable section
namespace BUFM.Dwork.Correction
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {n : ℕ} {k : Type} [Field k] {L : Type} [Field L]
    {G : Type w} [Group G] {r : G →* GLn n k}

theorem simple_rebasis (P : GLn n k)
    (h : SimpleOver (rebasis P r)) : SimpleOver r := by
  intro V hv
  let B := P.val.mulVecLin
  have hs : Function.Surjective B := mulVec_surjective_iff_isUnit.mpr P.isUnit
  have hw : ∀ g : G, ∀ x ∈ V.comap B, (rebasis P r g).val *ᵥ x ∈ V.comap B := by
    intro g x hx
    change P.val *ᵥ (P.inv * (r g).val * P.val) *ᵥ x ∈ V
    rw [mulVec_mulVec,← mul_assoc,← mul_assoc,P.val_inv,one_mul,← mulVec_mulVec]
    exact hv g _ hx
  rcases h _ hw with hb|ht
  · left
    rw [← Submodule.map_comap_eq_of_surjective hs V,hb,Submodule.map_bot]
  right
  apply Submodule.comap_injective_of_surjective hs
  rw [Submodule.comap_top,ht]

theorem change_rebasis (f : k →+* L) (P : GLn n k) (r : G →* GLn n k) :
    Reduction.change f (rebasis P r) =
      rebasis (GeneralLinearGroup.map f P) (Reduction.change f r) := by
  apply MonoidHom.ext
  intro g
  change GeneralLinearGroup.map f (P⁻¹ * r g * P) =
    (GeneralLinearGroup.map f P)⁻¹ * GeneralLinearGroup.map f (r g) * _
  rw [map_mul,map_mul,map_inv]

end BUFM.Dwork.Correction

end
end


-- Positive.SwitchPairing
section


/-! # Alternating and symmetric forms associated to the same involution -/
noncomputable section
namespace BUFM.Dwork.Correction
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {k O ι : Type u} [Field k] [CommRing O] [Fintype ι] [DecidableEq ι]
    {G : Type v} [Group G] {q : O →+* k}

variable {P : GL ι O} {S : GL ι k} {W : G →* GL ι O} {r : G → GL ι k}
    {θ : G →* Oˣ} {σ : G → G}

variable {c : G} {τ : G → G}

theorem Equation.switch (h : Equation σ W P θ)
    (hc : ∀ g, τ g * c = c * σ g) : Equation τ W (W c * P) θ := by
  intro g
  have hv := congrArg Units.val (congrArg W (hc g))
  rw [map_mul,map_mul,Units.val_mul,Units.val_mul] at hv
  rw [Units.val_mul,← Matrix.mul_assoc,hv,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc (W (σ g)).val,h,Matrix.mul_smul]

theorem Equation.across (h : Equation σ W P θ) (hs : c*c = 1) (hx : σ c = c)
    (ho : θ c = -1) : P.val * (W c).valᵀ = - (W c * P).val := by
  have he := congrArg (fun M ↦ (W c).val * M) (h c)
  have hw : (W c).val * (W c).val = 1 := by
    rw [← Units.val_mul,← map_mul,hs,map_one,Units.val_one]
  dsimp only at he
  rw [hx,ho,Units.val_neg,Units.val_one,neg_smul,one_smul,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,hw,one_mul,Matrix.mul_neg] at he
  exact he

theorem Equation.alternating (h : Equation σ W P θ) (hs : c*c = 1) (hx : σ c = c)
    (ho : θ c = -1) (hp : P.valᵀ = P.val) : (W c * P).valᵀ = - (W c * P).val := by
  rw [Units.val_mul,transpose_mul,hp]
  exact h.across hs hx ho

theorem Equation.symmetric (h : Equation σ W P θ) (hs : c*c = 1) (hx : σ c = c)
    (ho : θ c = -1) (hp : P.valᵀ = -P.val) : (W c * P).valᵀ = (W c * P).val := by
  rw [Units.val_mul,transpose_mul,hp,Matrix.neg_mul,h.across hs hx ho,neg_neg]
  rfl

theorem Equation.restrict {C : Type w} [Group C] (h : Equation σ W P θ)
    (j : C →* G) {σ₀ : C → C} (ha : ∀ g, j (σ₀ g) = σ (j g)) :
    Equation σ₀ (W.comp j) P (θ.comp j) := by
  intro g
  rw [MonoidHom.comp_apply,ha]
  exact h (j g)

end BUFM.Dwork.Correction

end
end


-- Positive.ResidualSimilitude
section


/-! # Change of coefficients in the symplectic equation -/
noncomputable section
namespace BUFM.Dwork.Correction
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {k O ι : Type u} [Field k] [CommRing O] [Fintype ι] [DecidableEq ι]
    {G : Type v} [Group G] {q : O →+* k}

variable {P : GL ι O} {S : GL ι k} {W : G →* GL ι O} {r : G → GL ι k}
    {θ : G →* Oˣ} {σ : G → G}

variable {B : Type u} [CommRing B]

theorem Equation.extend (h : Equation σ W P θ) (f : O →+* B) :
    Equation σ ((GeneralLinearGroup.map (n := ι) f).comp W)
      (GeneralLinearGroup.map f P) ((Units.map f.toMonoidHom).comp θ) := by
  intro g
  change f.mapMatrix (W (σ g)).val * f.mapMatrix P.val *
    (f.mapMatrix (W g).val)ᵀ = f (θ g).val • f.mapMatrix P.val
  have he : f.mapMatrix (W g).valᵀ = (f.mapMatrix (W g).val)ᵀ := rfl
  rw [← he,← map_mul,← map_mul,h]
  exact Matrix.map_smul' f _ _ (map_mul f)

theorem skew_extend (hp : P.valᵀ = - P.val) (f : O →+* B) :
    (GeneralLinearGroup.map f P).valᵀ = - (GeneralLinearGroup.map f P).val := by
  change f.mapMatrix P.valᵀ = - f.mapMatrix P.val
  rw [hp,map_neg]

theorem even_skew [IsDomain O] (h₂ : (2 : O) ≠ 0) (hp : P.valᵀ = - P.val) (i : ι) :
    P.val i i = 0 := by
  have hs : P.val i i = - P.val i i := congrArg (fun x : Matrix ι ι O ↦ x i i) hp
  apply (mul_eq_zero.mp (show 2 * P.val i i = 0 by rw [two_mul,← sub_neg_eq_add,← hs,sub_self])).resolve_left
  exact h₂

end BUFM.Dwork.Correction

end
end


-- Positive.PointSystem
section



/-! # From a signed residual representation to the projective comparison system -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

open Polar
variable {Z : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {ν : Z →* kˣ}

def System.ofPoint (δ : Γ →* ℤ) (f : k →+* L) (t : Γ →* Point d ν)
    (he : ∀ g, d.δ (t g).tag = δ g) : System δ ι L where
  ν := ((Units.map f.toMonoidHom).comp ν).comp (Point.tags.comp t)
  mat g := GeneralLinearGroup.map f (t g).mat
  one := by rw [map_one,Point.mat_one,map_one]
  mul g h := by
    let a := Point.map d f (ν := ν) (μ := (Units.map f.toMonoidHom).comp ν) (fun _ ↦ rfl)
    change (a (t (g*h))).mat = (a (t g)).mat *
      act δ (((Units.map f.toMonoidHom).comp ν).comp (Point.tags.comp t)) g h (a (t h)).mat
    rw [map_mul,map_mul]
    change (a (t g)).mat * act d.δ ((Units.map f.toMonoidHom).comp ν)
      (t g).tag (t h).tag (a (t h)).mat = _
    rw [act,he,act]
    rfl

theorem System.ofPoint_lc [TopologicalSpace Γ] (f : k →+* L) {t : Γ →* Point d ν}
    (he : ∀ g, d.δ (t g).tag = δ g) (h : IsLocallyConstant t) :
    IsLocallyConstant (ofPoint δ f t he).mat :=
  h.comp fun x ↦ GeneralLinearGroup.map f x.mat

end BUFM.Dwork.Matching

end
end


-- Positive.DyadicSystem
section




/-! # The second input to the projective comparison at the dyadic prime -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Dwork.Matching
variable {Γ C : Type u} [Group Γ] [Group C] (t : SignedSource Γ (D.conjugate c))
    {a : C →* Γ} {x : Γ} {j : C →* D.A} {σ : C → C}
    {R : Type u} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (f : ResidueField U.D.D →+* ResidueField R)

abbrev component := (Units.coeHom ℤ).comp t.sign

def want : System (component t) (Rows (D.JAny × Fin n) O) (ResidueField R) :=
  System.ofPoint (component t) f (Whole.reduced Y.dual Y.factor t)
    (Whole.sign_of Y.dual Y.factor t)

omit [NumberField M] [IsAdicComplete (maximalIdeal R) R] in
theorem want_lc [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (ht : Continuous t.part) (he : IsLocallyConstant t.sign) :
    IsLocallyConstant (Y.want t f).mat := by
  haveI := top_group (K := F)
  exact System.ofPoint_lc f (Whole.sign_of Y.dual Y.factor t)
    (Whole.reduced_lc _ _ _
      (Whole.lattice_adic Y.dual Y.factor t (P.model_lc D.representativesAny D.open_map)
        Y.lc (D.cont c) ht he))

omit [NumberField M] [IsAdicComplete (maximalIdeal R) R] in
theorem want_trivial (g : Γ) : (Y.want t f).ν g = 1 := by
  change Units.map f.toMonoidHom (Whole.over Y.dual (1 : D.A →* U.D.Dˣ)
    (residue U.D.D) (Whole.reduced Y.dual Y.factor t g).tag) = 1
  rw [Whole.tag_of]
  change Units.map f.toMonoidHom (Units.map (residue U.D.D).toMonoidHom 1) = 1
  rw [map_one,map_one]

omit [NumberField M] [IsAdicComplete (maximalIdeal R) R] in
theorem want_at (g : Γ) (hg : t.sign g = 1) :
    ((Y.want t f).mat g).val = f.mapMatrix
      (reductionOf (matrix O (D.modelAny P) (D.conjugate c) 1) (t.part g)) :=
  congrArg f.mapMatrix (Whole.reduction_at Y.dual Y.factor t hg)

omit [NumberField M] [IsAdicComplete (maximalIdeal R) R] in
theorem want_arch (hx : t.sign x = -1) (hp : t.part x = 1) :
    ((Y.want t f).mat x).val = f.mapMatrix
      (perm PairedModel.flip : Matrix (Rows (D.JAny × Fin n) O)
        (Rows (D.JAny × Fin n) O) (ResidueField U.D.D)) :=
  congrArg f.mapMatrix (Whole.at_involution Y.dual Y.factor t hx hp).2.2.1

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SpecializedPairing
section


/-! # The exact pairing on the weight-zero target -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

variable {G : Type w} [Group G] [TopologicalSpace G] {j : G →* Γ}
    {c : Γ} {D S : System δ ι k} {O : Type u} [CommRing O] {q : O →+* k}

omit [TopologicalSpace G] in
theorem System.at_real {σ : G → G} (he : ∀ g, δ (j g) = 1) (hc : δ c = -1)
    (h : ∀ g, c * j g = j (σ g) * c) (hν : ∀ g, S.ν (j g) = 1) (g : G) :
    (S.mat (j (σ g))).val * (S.mat c).val * (S.mat (j g)).valᵀ = (S.mat c).val := by
  have e : S.mat (j (σ g)) * S.mat c =
      S.mat c * Polar.twist 1 (S.mat (j g)) := by
    rw [← S.mat_even (he (σ g)),← h,S.mul,Polar.act,if_neg (by omega),hν]
  rw [← Units.val_mul,e,Units.val_mul]
  change (S.mat c).val * ((1:k) • (S.mat (j g)).invᵀ) * (S.mat (j g)).valᵀ = _
  rw [one_smul,mul_assoc,← transpose_mul,Units.val_inv,transpose_one,mul_one]

end BUFM.Dwork.Matching

end
end
