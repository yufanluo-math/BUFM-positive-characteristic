import CoreBatch00741
import CoreBatch10395
import CoreBatch10403
import CoreBatch10385
import CoreBatch10405
import CoreBatch10362
import CoreBatch10306
import CoreBatch00506


-- Positive.NormOnNarrowPrincipals
section




/-! # Norm of a totally positive element, allowing complex places -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Cyclotomy
variable {p : ℕ} [Fact p.Prime]
open CMNorm

open ComplexEmbedding

theorem positive_product {ι : Type u} [Fintype ι] (σ : ι ≃ ι)
    (hi : Function.Involutive σ) (f : ι → ℂ) (hc : ∀ i, f (σ i) = starRingEnd ℂ (f i))
    (hr : ∀ i, σ i = i → ∃ x : ℝ, 0 ≤ x ∧ (x : ℂ) = f i) :
    ∃ z : ℂ, ∏ i, f i = z * starRingEnd ℂ z := by
  letI := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let g (i : ι) : ℂ := if σ i = i then (Real.sqrt (f i).re : ℂ)
    else if i < σ i then f i else 1
  have hh (i) : f i = g i * starRingEnd ℂ (g (σ i)) := by
    rcases lt_trichotomy i (σ i) with h|h|h
    · simp only [g,hi i,if_neg h.ne',if_neg h.ne,if_pos h,if_neg (not_lt.mpr h.le),
        map_one,mul_one]
    · rw [← h]
      obtain ⟨x,hx,he⟩ := hr i h.symm
      unfold g
      rw [if_pos h.symm,← he,Complex.ofReal_re,Complex.conj_ofReal,
        ← Complex.ofReal_mul,Real.mul_self_sqrt hx]
    · simp only [g,hi i,if_neg h.ne,if_neg h.ne',if_pos h,if_neg (not_lt.mpr h.le),
        hc i,one_mul]
      exact (star_star _).symm
  refine ⟨∏ i, g i,?_⟩
  conv_lhs => arg 2; ext i; rw [hh i]
  rw [Finset.prod_mul_distrib,← map_prod,Equiv.prod_comp]

theorem positive_norm (x : L) (h : ∀ τ : L →+* ℝ, 0 < τ x) :
    0 ≤ Algebra.norm ℚ x := by
  let σ (τ : L →ₐ[ℚ] ℂ) := (ComplexEmbedding.conjugate τ.toRingHom).toRatAlgHom
  have hi : Function.Involutive σ := by
    intro τ
    ext y
    exact star_star _
  let e : (L →ₐ[ℚ] ℂ) ≃ (L →ₐ[ℚ] ℂ) := ⟨σ,σ,hi,hi⟩
  have hr (τ : L →ₐ[ℚ] ℂ) (hτ : e τ = τ) : ∃ y : ℝ, 0 ≤ y ∧ (y:ℂ) = τ x := by
    have hh : ComplexEmbedding.IsReal τ.toRingHom :=
      ComplexEmbedding.isReal_iff.mpr (congrArg AlgHom.toRingHom hτ)
    exact ⟨_,(h hh.embedding).le,hh.coe_embedding_apply x⟩
  obtain ⟨z,hz⟩ := positive_product e hi (fun τ ↦ τ x) (fun _ ↦ rfl) hr
  rw [← Algebra.norm_eq_prod_embeddings,Complex.mul_conj] at hz
  have he : (↑(Algebra.norm ℚ x) : ℝ) = Complex.normSq z := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_ratCast]
    exact hz
  have ht : (0 : ℝ) ≤ ↑(Algebra.norm ℚ x) := he.symm ▸ Complex.normSq_nonneg z
  exact_mod_cast ht

end Cyclotomy
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.AllLocalNormFactors
section




/-! # The product of all coefficient embeddings divided by the ideal norm -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Cyclotomy
variable {p : ℕ} [Fact p.Prime]
open CMNorm

open Coefficient
variable {C : Type u} [Field C] [CharZero C] [Algebra ℤ_[p] C] {P : AdicPlace p C}
    (B : LocalEmbeddings L P)

def correction : Ideles L →* Cˣ :=
  (∏ τ, B.eval τ) / ((rationalUnits C).comp (content L))

theorem value (t : Ideles L) :
    correction B t = (∏ τ, B.eval τ t) / rationalUnits C (content L t) := by
  rw [correction,MonoidHom.div_apply,MonoidHom.finset_prod_apply,MonoidHom.comp_apply]

theorem trivial [IsAlgClosed C] (t : Ideles L) (h : t ∈ narrow L) :
    correction B t = 1 := by
  obtain ⟨x,hx,rfl⟩ := h
  rw [value,div_eq_one,principal_content]
  have e : normAbs (signedNorm L x) = signedNorm L x :=
    Units.ext ((abs_val _).trans (abs_of_nonneg (positive_norm x.val hx)))
  rw [e]
  apply Units.ext
  change (Units.coeHom C) (∏ τ, B.eval τ (diagonal L x)) = algebraMap ℚ C (Algebra.norm ℚ x.val)
  rw [map_prod,Algebra.norm_eq_prod_embeddings]
  exact Finset.prod_congr rfl fun τ _ ↦ B.extend τ x.val

theorem away (hv : Primes.below v ≠ p) (x : (panel v).Fˣ) :
    correction B (slot v x) = (rationalUnits C (content L (slot v x)))⁻¹ := by
  rw [value,Finset.prod_eq_one,one_div]
  intro τ _
  exact B.supported τ _ (slot_off v _ (fun e ↦ hv (e ▸ P.over_l τ.toRingHom)) x)

theorem continuous [TopologicalSpace C] [IsTopologicalRing C] [IsAlgClosed C]
    [Algebra.IsAlgebraic ℤ_[p] C] (A : AdicField (algebraMap ℤ_[p] C))
    (hA : RayAvatar.SmallBalls A) (hB : Chosen P B) : Continuous (correction B) := by
  haveI := top_units C
  have hx : Continuous (fun t ↦ ∏ τ, B.eval τ t) :=
    continuous_finset_prod _ fun τ _ ↦ FiniteAvatar.eval_continuous A hA hB τ
  have hy := ((smooth L).comp (rationalUnits C)).continuous
  rw [show ⇑(correction B) = _ from funext (value B)]
  exact hx.div' hy

end Cyclotomy
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.NormAtGeometricFrobenius
section


/-! # Agreement with cyclotomy on the geometric lifts of Frobenius -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Cyclotomy
variable {p : ℕ} [Fact p.Prime]
open CMNorm

open Coefficient
variable {C : Type u} [Field C] [CharZero C] [Algebra ℤ_[p] C] {P : AdicPlace p C}
    (B : LocalEmbeddings L P)

theorem slot_content (v : Place L) (x : (panel v).Fˣ) (hx : (panelVal v).order x = 1) :
    content L (slot v x) = CMNorm.q v := by
  have he : (panelVal v).order (x * (panel v).uniformizer⁻¹) = 0 := by
    rw [(panelVal v).mul,(panelVal v).inverse,hx,(panelVal v).uniformizer]
    decide
  obtain ⟨b,hb⟩ := LocalWeil.unit_of_zero (panelVal v) _ he
  obtain ⟨a,rfl⟩ := (unitsCopy v).surjective b
  rw [← prime_content,← mul_inv_eq_one,← map_inv,← map_mul,← map_inv,← map_mul,← hb,slot_unit]
  exact unit_content _ _

abbrev includeUnits (n : ℕ) [Fact n.Prime] (T : Type u) [Field T] [Algebra ℤ_[n] T] :
    ℤ_[n]ˣ →* Tˣ :=
  Units.map (algebraMap ℤ_[n] T).toMonoidHom

theorem at_prime (W : LocalWeil.Reciprocity R) (z : Frobenius L) (hv : Primes.below z.v ≠ p) :
    correction B (slot z.v ((W.atFrob z).toUnits (LocalWeil.frob z)⁻¹)) =
      includeUnits p C (epsilon L p z.φ⁻¹) := by
  have ho : (panelVal z.v).order ((W.atFrob z).toUnits (LocalWeil.frob z)⁻¹) = 1 := by
    rw [map_inv,(panelVal z.v).inverse,(W.atFrob z).valuation,neg_neg]
  rw [away B hv,slot_content z.v _ ho,map_inv,map_inv]
  apply congrArg Inv.inv
  apply Units.ext
  change algebraMap ℚ C (Primes.norm z.v : ℚ) = algebraMap ℤ_[p] C (epsilon L p z.φ).val
  rw [frobenius_law L p z hv,map_natCast,map_natCast]

end Cyclotomy
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ContinuousScalarUnits
section


/-! # Continuity of the cyclotomic values in the algebraic coefficient field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Cyclotomy
variable {p : ℕ} [Fact p.Prime]
open CMNorm

open Coefficient
variable {C : Type u} [Field C] [Algebra ℤ_[p] C]

variable [TopologicalSpace C]
    (A : AdicField (algebraMap ℤ_[p] C)) (hA : RayAvatar.SmallBalls A)

include A hA in
theorem scalars : Continuous (algebraMap ℤ_[p] C) := by
  rw [continuous_def]
  intro U hu
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨n,hn⟩ := hA U hu _ hx
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  filter_upwards [Metric.ball_mem_nhds x (show (0 : ℝ) < (p : ℝ)^(-(n : ℤ)) by positivity)]
    with y hy
  apply hn
  rw [Metric.mem_ball,dist_eq_norm] at hy
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp
    ((PadicInt.norm_le_pow_iff_mem_span_pow (y - x) n).mp hy.le)
  rw [← map_sub,ha,map_mul,map_pow,map_natCast,map_mul]
  exact mul_le_of_le_one_right zero_le' ((A.A.valuation_le_one_iff _).mpr (A.bounded a))

include A hA in
theorem unit_scalars : Continuous (includeUnits p C) := by
  have hc : Continuous (fun x : ℤ_[p]ˣ ↦ (includeUnits p C x).val) :=
    (scalars A hA).comp Units.continuous_val
  refine Units.continuous_iff.mpr ⟨hc,?_⟩
  simpa only [Function.comp_def,map_inv] using hc.comp (continuous_inv (G := ℤ_[p]ˣ))

end Cyclotomy
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CyclotomyByAllEmbeddings
section




/-! # Idelic formula for the cyclotomic character without a splitting hypothesis -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Cyclotomy
variable {p : ℕ} [Fact p.Prime]
open CMNorm

open Coefficient
variable {C : Type u} [Field C] [CharZero C] [Algebra ℤ_[p] C] {P : AdicPlace p C}
    (B : LocalEmbeddings L P)

variable [TopologicalSpace C] [IsTopologicalRing C] [IsAlgClosed C] [T2Space C]
    [Algebra.IsAlgebraic ℤ_[p] C] (A : AdicField (algebraMap ℤ_[p] C))
    (hA : RayAvatar.SmallBalls A) (hB : Chosen P B)
    (X : Symbol W L) (D : Chebotarev L)

include A hA hB X D in
theorem full (t : Ideles L) (g : GK L) (h : X.ρ t = NormSymbol.projection _ g) :
    includeUnits p C (epsilon L p g) = correction B t := by
  obtain ⟨φ,hφ,he⟩ := X.pull _ (continuous B A hA hB) (trivial B)
  have hc : Continuous ((includeUnits p C) ∘ (epsilon L p)) :=
    (unit_scalars A hA).comp (epsilon_continuous L)
  have hf : ⇑φ = (includeUnits p C) ∘ (epsilon L p) := by
    apply Continuous.ext_on (D.dense_outside (RationalSet.finite L (Set.finite_singleton p))) hφ hc
    rintro _ ⟨z,hz,rfl⟩
    exact (he _ _ (X.local_map z (LocalWeil.frob z)⁻¹)).trans (at_prime B W z hz)
  exact (congrFun hf g).symm.trans (he t g h)

include A hA hB X D in
theorem local_equality (w : ↥(ArtinCoordinates.aboveEll L p)) (x : (O w.val)ˣ) (g : GK L)
    (h : X.ρ (single w.val (onUnits w.val x)) = NormSymbol.projection _ g) :
    normOfUnit (atPlace w) x = algebraMap ℤ_[p] ℚ_[p] (epsilon L p g).val := by
  have he := full B A hA hB X D _ _ h
  rw [value,unit_content,map_one,div_one] at he
  apply (coeff (algebraMap ℤ_[p] C)).injective
  rw [← fibre_product P hB w x,← he]
  exact (IsFractionRing.lift_algebraMap (Coefficient.injective (algebraMap ℤ_[p] C)) _).symm

end Cyclotomy
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.NormLawFromIdeles
section



/-! # The local norm of the Artin unit determines the cyclotomic action on inertia -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Cyclotomy
variable {p : ℕ} [Fact p.Prime]
open CMNorm

open Coefficient

theorem norm_on_inertia (X : Symbol W L) (D : Chebotarev L) (v : PointAt L p)
    (g : inertia v.w) :
    normOfUnit v ((reciprocity v R).δ g) =
      algebraMap ℤ_[p] ℚ_[p] (epsilon L p g.val).val := by
  let V := OrdinaryGrading.integral v
  let κ := OrdinaryGrading.scalar v
  haveI : CharZero V.D := PlaceRing.char_zero v.v
  obtain ⟨γ⟩ := comparison_exists V.D
  letI := Valued.mk' γ.A.valuation
  letI := ((Coefficient.base V).comp ((OrderedFlag.inc V).comp κ)).toAlgebra
  haveI : Algebra.IsAlgebraic ℤ_[p] (Closure V.D) := closed_point κ
  obtain ⟨P⟩ := AdicPlace.exists_place p (Closure V.D)
  obtain ⟨B,hB⟩ := choose_maps (K:=L) P
  obtain ⟨_,A,hA⟩ := RayAvatar.practical
    (AlgebraicComparison.localField V κ γ (RingEquiv.refl _))
  let w : ↥(ArtinCoordinates.aboveEll L p) := ⟨v.v,(ArtinCoordinates.above_iff _).mpr v.char⟩
  exact local_equality B A hA hB X D w ((reciprocity v R).δ g) g.val (X.inertia_eq v.above g)

theorem norm_law (G : System W) (D : ∀ (L : Type u) [Field L] [NumberField L], Chebotarev L) :
    CyclotomicNorm R :=
  fun v g ↦ norm_on_inertia (G.symbol _) (D _) v g

end Cyclotomy
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ContinuityOnTheRationalLocalBase
section



/-! # Continuity on the rational local base from the integer ring -/
noncomputable section
namespace BUFM.Periods.LocalComparison.PeriodEquation
open Matrix Module Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 420000
variable {k : Type w} [NontriviallyNormedField k] [CompleteSpace k]
    {F H Y : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [Algebra k F] [T2Space F] [Group H] [TopologicalSpace H]
    {l : Y → H} {χ : H →* Fˣ}

variable {p : ℕ} [Fact p.Prime]

omit [T2Space F] in
theorem from_padics (i : ℚ_[p] →+* F)
    (h : Continuous (fun x : ℤ_[p] ↦ i x)) : Continuous i := by
  apply continuous_of_continuousAt_zero i
  rw [continuousAt_def]
  intro U hU
  have he : (fun x : ℤ_[p] ↦ i x) ⁻¹' U ∈ 𝓝 (0 : ℤ_[p]) :=
    h.continuousAt (by simpa only [PadicInt.coe_zero] using hU)
  obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp he
  refine Metric.mem_nhds_iff.mpr ⟨min 1 r, lt_min zero_lt_one hr, ?_⟩
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  let y : ℤ_[p] := ⟨x, (lt_min_iff.mp hx).1.le⟩
  exact hm (show y ∈ Metric.ball 0 r by
    rw [Metric.mem_ball,dist_zero_right,PadicInt.norm_def]
    exact (lt_min_iff.mp hx).2)

end BUFM.Periods.LocalComparison.PeriodEquation

end
end


-- Positive.RayClassesInIdeles
section



/-! # Embedding an ordinary ray class group into the corresponding idele quotient -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace RationalModulus
open Dwork.Hecke
open scoped nonZeroDivisors
variable {q : ℕ} {x : Lˣ} {I : Ideals L}

open CMNorm Symbol RayAvatar

theorem comparison_one (hq : q ≠ 0) (I : RayAvatar.Id L q) :
    cls (rayBase L q) (representative L I.val) = 1 ↔ toClass L q I = 1 := by
  rw [kernel_cls,principal_iff]
  constructor
  · rintro ⟨u,hu,x,hx⟩
    have hm := (rayBase L q).inv_mem hu
    obtain ⟨f,hf⟩ := ((rayBase_iff L q _).mp hm).1
    have he : integralUnits L f * representative L I.val = diagonal L x := by
      rw [hf,← hx,inv_mul_cancel_left]
    have t := principal_test hq I he
    exact ⟨x,t.2.mp (hf.symm ▸ hm),t.1⟩
  rintro ⟨x,hx,he⟩
  have hv : divisor (diagonal L x) = divisor (representative L I.val) := by
    apply Finsupp.ext
    intro v
    change values (diagonal L x) v = values (representative L I.val) v
    rw [← val_principal,he,val_representative]
  obtain ⟨f,hf⟩ := same hv
  have ht : integralUnits L f * representative L I.val = diagonal L x := by
    rw [hf,div_mul_cancel]
  exact ⟨_,(rayBase L q).inv_mem ((principal_test hq I ht).2.mpr hx),x,by
    rw [← ht,inv_mul_cancel_left]⟩

def comparison (L : Type u) [Field L] [NumberField L] (hq : q ≠ 0) :
    Classes L q →* Target (rayBase L q) :=
  QuotientGroup.lift (fromRay L q).range
    ((cls (rayBase L q)).comp ((representative L).comp (RayAvatar.Id L q).subtype))
    (by
      intro I hI
      exact (comparison_one hq I).mpr ((QuotientGroup.eq_one_iff _).mpr hI))

theorem comparison_on (hq : q ≠ 0) (I : RayAvatar.Id L q) :
    comparison L hq (toClass L q I) = cls (rayBase L q) (representative L I.val) := rfl

theorem faithful (L : Type u) [Field L] [NumberField L] (hq : q ≠ 0) :
    Function.Injective (comparison L hq) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro t ht
  obtain ⟨I,rfl⟩ := (show Function.Surjective (toClass L q) from QuotientGroup.mk'_surjective _) t
  exact (comparison_one hq I).mp ht

end RationalModulus
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ArtinPrimeGenerators
section



/-! # Comparison on geometric Frobenius elements at every prime away from the modulus -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace RationalModulus
open Dwork.Hecke
open scoped nonZeroDivisors
variable {q : ℕ} {x : Lˣ} {I : Ideals L}

open CMNorm Symbol

theorem off_level (hq : q ≠ 0) (h : v ∉ atPrime L q) (a : (integers v)ˣ) :
    single v a ∈ rayBase L q := by
  apply (in_base hq (Pi.mulSingle (f:=fun i : Place L ↦ (integers i)ˣ) v a)).mpr
  intro w hw
  rw [Pi.mulSingle_eq_of_ne (show w ≠ v by rintro rfl; exact h hw),Units.val_one,sub_self]
  exact dvd_zero _

theorem prime_slot (hq : q ≠ 0) (h : v ∉ atPrime L q) (x : (panel v).Fˣ)
    (hx : (panelVal v).order x = 1) :
    cls (rayBase L q) (slot v x) = cls (rayBase L q) (representative L (primeIdeal v)) := by
  have he : (panelVal v).order (x * (panel v).uniformizer⁻¹) = 0 := by
    rw [(panelVal v).mul,(panelVal v).inverse,hx,(panelVal v).uniformizer]
    decide
  obtain ⟨b,hb⟩ := LocalWeil.unit_of_zero (panelVal v) _ he
  obtain ⟨a,rfl⟩ := (unitsCopy v).surjective b
  rw [prime_representative,← mul_inv_eq_one,← map_inv,← map_mul,← map_inv,← map_mul,← hb,
    slot_unit]
  exact class_kill _ (off_level hq h _)

variable (A : Symbol W L) (hq : q ≠ 0) (D : Chebotarev L)
include A hq in
theorem on_geo (z : Primes.Frobenius L) (h : z.v ∉ atPrime L q) :
    A.quotient (rayBase L q) (rayBase_open L q) z.φ⁻¹ =
      comparison L hq (RayAvatar.toClass L q ⟨primeIdeal z.v,prime_away h⟩) := by
  rw [comparison_on]
  refine (A.at_idele _ _ (A.local_map z (LocalWeil.frob z)⁻¹)).trans (prime_slot hq h _ ?_)
  rw [map_inv,(panelVal z.v).inverse,(W.atFrob z).valuation,neg_neg]

include A hq D in
theorem onto_classes : Function.Surjective (comparison L hq) := by
  intro y
  obtain ⟨g,hg⟩ := A.onto (rayBase L q) (rayBase_open L q) y
  obtain ⟨z,hz,he⟩ := D.geometric (finite_modulus hq L)
    ((A.locally _ (rayBase_open L q)).isOpen_fiber y) ⟨g,hg⟩
  exact ⟨_,(on_geo A hq z hz).symm.trans he⟩

end RationalModulus
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.OrdinaryRaySymbols
section


/-! # The ray symbol without any sign condition at real places -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace RationalModulus
open Dwork.Hecke
open scoped nonZeroDivisors
variable {q : ℕ} {x : Lˣ} {I : Ideals L}

open CMNorm Symbol RayAvatar
variable (A : Symbol W L) (D : Chebotarev L) (hq : q ≠ 0)

def classEquiv : Classes L q ≃* Target (rayBase L q) :=
  MulEquiv.ofBijective (comparison L hq) ⟨faithful L hq,onto_classes A hq D⟩

def raySymbol : Artin L q where
  recMap := (classEquiv A D hq).symm.toMonoidHom.comp
    (A.quotient (rayBase L q) (rayBase_open L q))
  onto := (classEquiv A D hq).symm.surjective.comp (A.onto _ _)
  locally := (A.locally _ (rayBase_open L q)).comp (classEquiv A D hq).symm
  geometric z h := (classEquiv A D hq).symm_apply_eq.mpr (on_geo A hq z h)

theorem symbol_kernel :
    (raySymbol A D hq).recMap.ker = (A.quotient (rayBase L q) (rayBase_open L q)).ker := by
  ext g
  change (classEquiv A D hq).symm (A.quotient (rayBase L q) (rayBase_open L q) g) = 1 ↔ _
  rw [MulEquiv.symm_apply_eq,map_one]
  rfl

end RationalModulus
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.SeparatedIdeleCongruences
section


/-! # Rational congruence subgroups separate the integral ideles -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace RationalModulus
open Dwork.Hecke
open scoped nonZeroDivisors
variable {q : ℕ} {x : Lˣ} {I : Ideals L}

open CMNorm

theorem divisible (hq : q ≠ 0) (u : ∀ v : Place L, (integers v)ˣ)
    (h : integralUnits L u ∈ rayBase L q) (v : Place L) :
    (q : integers v) ∣ (u v).val - 1 := by
  have he := (all_components q (fun v ↦ (u v).val - 1)).mpr ((in_base hq u).mp h)
  obtain ⟨b,hb⟩ := he
  exact ⟨b v,congrFun hb v⟩

theorem monotone {r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) (h : q ∣ r) :
    rayBase L r ≤ rayBase L q := by
  intro t ht
  obtain ⟨a,rfl⟩ := ((rayBase_iff _ _ _).mp ht).1
  exact (in_base hq a).mpr fun v _ ↦ (Nat.cast_dvd_cast h).trans (divisible hr a ht v)

theorem not_unit (v : Place L) : ¬ IsUnit (Primes.below v : O v) := by
  have h : (Primes.below v : 𝓞 L) ∈ v.val := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    rw [map_natCast]
    exact CharP.cast_eq_zero (𝓞 L ⧸ v.val) (ringChar (𝓞 L ⧸ v.val))
  have e := Split.incl_mem v 1 (Primes.below v : 𝓞 L)
  rw [pow_one,pow_one,map_natCast] at e
  exact e.mpr h

theorem separate {u : ∀ v : Place L, (integers v)ˣ}
    (h : ∀ q : ℕ, q ≠ 0 → integralUnits L u ∈ rayBase L q) : u = 1 := by
  funext v
  let p := Primes.below v
  let j := (FiniteUnits.equiv v).symm
  have he : j ((u v).val - 1) ∈ ⨅ n : ℕ, (Ideal.span {(p : O v)}) ^ n := by
    rw [Ideal.mem_iInf]
    intro n
    have ht := map_dvd j (divisible (pow_ne_zero n (RationalSet.prime v).ne_zero) u
      (h _ (pow_ne_zero n (RationalSet.prime v).ne_zero)) v)
    rw [map_natCast,Nat.cast_pow] at ht
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact ht
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (mt Ideal.span_singleton_eq_top.mp (not_unit v)),
    Ideal.mem_bot,map_eq_zero_iff _ j.injective,sub_eq_zero] at he
  exact Units.ext he

end RationalModulus
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.RationalModuliAreCofinal
section


/-! # Cofinality of rational congruence conditions among idele neighborhoods -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace RationalModulus
open Dwork.Hecke
open scoped nonZeroDivisors
variable {q : ℕ} {x : Lˣ} {I : Ideals L}

open CMNorm

theorem small {V : Set (Ideles L)} (ho : IsOpen V) (h : 1 ∈ V) :
    ∃ q : ℕ, q ≠ 0 ∧ (rayBase L q : Set (Ideles L)) ⊆ V := by
  haveI := top_ideles L
  letI : Nonempty {q : ℕ // q ≠ 0} := ⟨⟨1,one_ne_zero⟩⟩
  let B : {q : ℕ // q ≠ 0} → Set (Ideles L) := fun q ↦ rayBase L q.val
  have ht (i) : IsClosed (B i) :=
    (rayBase L i.val).isClosed_of_isOpen (rayBase_open L i.val)
  have he : (Set.range (integralUnits L) \ V) ∩ (⋂ i, B i) = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    rintro _ ⟨⟨⟨u,rfl⟩,hu⟩,hi⟩
    have hf := separate (u:=u) (fun q hq ↦ Set.mem_iInter.mp hi ⟨q,hq⟩)
    apply hu
    rwa [hf,map_one]
  have hd : Directed (· ⊇ ·) B := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩
    have hab := mul_ne_zero ha hb
    exact ⟨⟨_,hab⟩,monotone ha hab (dvd_mul_right _ _),monotone hb hab (dvd_mul_left _ _)⟩
  obtain ⟨q,hq⟩ := ((compact_range L).diff ho).elim_directed_family_closed B ht he hd
  refine ⟨q.val,q.property,?_⟩
  intro t ht'
  refine Classical.byContradiction fun hn ↦ ?_
  exact Set.eq_empty_iff_forall_not_mem.mp hq t
    ⟨⟨((rayBase_iff L q.val t).mp ht').1,hn⟩,ht'⟩

end RationalModulus
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.RayReciprocityFromArtin
section



/-! # Ray reciprocity and cofinality from the full Artin homomorphism -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace RationalModulus
open Dwork.Hecke
open scoped nonZeroDivisors
variable {q : ℕ} {x : Lˣ} {I : Ideals L}

open CMNorm Symbol

theorem cofinal (A : Symbol W L) (D : Chebotarev L) (h : Nonreal L)
    (H : Subgroup (GK L)) (ho : IsOpen (H : Set (GK L))) (ha : commutator (GK L) ≤ H) :
    ∃ q : ℕ, q ≠ 0 ∧ ∃ B : RayAvatar.Artin L q, B.recMap.ker ≤ H := by
  let P := NormSymbol.projection (GK L)
  have hp : IsOpen (H.map P : Set (TopologicalAbelianization (GK L))) :=
    (show IsOpenMap P from QuotientGroup.isOpenMap_coe) _ ho
  have hπ : P.ker ≤ H := by
    rw [show P.ker = (commutator (GK L)).topologicalClosure from QuotientGroup.ker_mk' _]
    exact (commutator (GK L)).topologicalClosure_minimal ha (H.isClosed_of_isOpen ho)
  obtain ⟨q,hq,hu⟩ := small (hp.preimage A.continuous)
    (show A.ρ 1 ∈ H.map P by rw [map_one];exact Subgroup.one_mem _)
  refine ⟨q,hq,raySymbol A D hq,?_⟩
  rw [symbol_kernel]
  intro g hg
  obtain ⟨x,hx⟩ := A.surj (P g)
  have he : cls (rayBase L q) x = 1 := (A.at_idele _ (rayBase_open L q) hx).symm.trans hg
  obtain ⟨u,hm,a,rfl⟩ := (kernel_cls _ _).mp he
  have hk : A.ρ (diagonal L a) = 1 := by
    rw [A.kernel,signs h]
    exact subset_closure ⟨a,rfl⟩
  rw [map_mul,hk,mul_one] at hx
  rw [← Subgroup.comap_map_eq_self hπ]
  change P g ∈ H.map P
  rw [← hx]
  exact hu hm

theorem all_rays (G : System W)
    (D : ∀ (L : Type u) [Field L] [NumberField L], Chebotarev L) :
    RayAvatar.ClassFieldTheorem.{u} where
  exists_map L _ _ _ hq := ⟨raySymbol (G.symbol L) (D L) hq⟩
  cofinal L _ _ := cofinal (G.symbol L) (D L)

end RationalModulus
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.DivisorsOfAllFiniteIdeles
section


/-! # Realizing the divisor of any finite idele by a fractional ideal -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.GlobalArtin.RationalModulus
open IsLocalRing Reduction Primes Topology Filter NumberField PlaceRing
open FiniteUnits IdeleOrder ConjugateArtin IsDedekindDomain Dwork.Hecke
open scoped NumberField Classical
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
variable {K : Type u} [Field K] [NumberField K] {v w : Place K}

def divisorIdeal (t : Ideles K) : Ideals K :=
  ∏ v ∈ (IdeleOrder.support t).toFinset, primeIdeal v ^ values t v

def exponentMap (v : Place K) : Ideals K →* Multiplicative ℤ where
  toFun I := Multiplicative.ofAdd (valuation v I)
  map_one' := congrArg Multiplicative.ofAdd (show valuation v 1 = 0 from
    FractionalIdeal.count_one K _)
  map_mul' I J := congrArg Multiplicative.ofAdd (val_mul v I J)

theorem realization (t : Ideles K) (v : Place K) :
    valuation v (divisorIdeal t) = values t v := by
  change Multiplicative.toAdd (exponentMap v (divisorIdeal t)) = _
  rw [divisorIdeal,map_prod,Finset.prod_eq_single v]
  · rw [map_zpow,toAdd_zpow]
    change values t v • valuation v (primeIdeal v) = _
    rw [show valuation v (primeIdeal v) = 1 from FractionalIdeal.count_self K (spectrum v)]
    simp
  · intro w _ h
    have hw : spectrum w ≠ spectrum v := fun e ↦ h (Subtype.ext (congrArg (·.asIdeal) e))
    have he : exponentMap v (primeIdeal w) = 1 :=
      congrArg Multiplicative.ofAdd (show valuation v (primeIdeal w) = 0 from
        FractionalIdeal.count_maximal_coprime K _ hw)
    rw [map_zpow,he,one_zpow]
  intro h
  have e : values t v = 0 :=
    of_not_not (fun h' ↦ h ((IdeleOrder.support t).mem_toFinset.mpr h'))
  rw [e,zpow_zero,map_one]

theorem modulo_units (t : Ideles K) :
    t / representative K (divisorIdeal t) ∈ (integralUnits K).range := by
  apply IdeleOrder.same
  apply Finsupp.ext
  intro v
  exact ((val_representative v (divisorIdeal t)).trans (realization t v)).symm

end BUFM.PositiveBG.SinglePlace.Induction.GlobalArtin.RationalModulus

end
end


-- Positive.PrincipalClassesOfFiniteIdeles
section


/-! # Compact representatives modulo principal ideles from the ordinary ideal class group -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.GlobalArtin.RationalModulus
open IsLocalRing Reduction Primes Topology Filter NumberField PlaceRing
open FiniteUnits IdeleOrder ConjugateArtin IsDedekindDomain Dwork.Hecke
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
variable {K : Type u} [Field K] [NumberField K] {v w : Place K}

open scoped Pointwise

theorem principal_cases (K : Type u) [Field K] [NumberField K] :
    ∃ R : Set (Ideles K), R.Finite ∧ ∀ t : Ideles K,
    ∃ r ∈ R, ∃ x : Kˣ, t / (r * diagonal K x) ∈ (integralUnits K).range := by
  let T := (Dwork.Hecke.principal K).range
  haveI : Finite (Ideals K ⧸ T) :=
    Finite.of_equiv (ClassGroup (𝓞 K)) (ClassGroup.equiv (R := 𝓞 K) K).toEquiv
  choose a ha using QuotientGroup.mk'_surjective T
  refine ⟨Set.range ((representative K) ∘ a),Set.finite_range _,fun t ↦ ?_⟩
  let I := divisorIdeal t
  let i := QuotientGroup.mk' T I
  have e : (a i)⁻¹ * I ∈ T := QuotientGroup.eq.mp (ha i)
  obtain ⟨x,hx⟩ := e
  refine ⟨_,Set.mem_range_self i,x,IdeleOrder.same ?_⟩
  have he : I = a i * Dwork.Hecke.principal K x := by rw [hx,mul_inv_cancel_left]
  apply Finsupp.ext
  intro v
  change values t v = values (representative K (a i) * diagonal K x) v
  rw [← realization t v,show divisorIdeal t = _ from he,val_mul,val_principal,← val_representative]
  dsimp only [values]
  rw [map_mul,IdeleOrder.mul]

theorem compact_principal (K : Type u) [Field K] [NumberField K] :
    ∃ C : Set (Ideles K), IsCompact C ∧ ∀ t : Ideles K, ∃ r ∈ C, ∃ x : Kˣ,
      t = r * diagonal K x := by
  haveI := top_ideles K
  obtain ⟨R,hR,h⟩ := principal_cases K
  refine ⟨Set.range (integralUnits K) * R,(compact_range K).mul hR.isCompact,fun t ↦ ?_⟩
  obtain ⟨r,hr,x,hx⟩ := h t
  refine ⟨_,Set.mul_mem_mul (show t / (r * diagonal K x) ∈ Set.range (integralUnits K)
    from hx) hr,x,?_⟩
  rw [mul_assoc,div_mul_cancel]

end BUFM.PositiveBG.SinglePlace.Induction.GlobalArtin.RationalModulus

end
end


-- Positive.LocalFactorsGenerateIdeles
section



/-! # Single local factors topologically generate the group of finite ideles -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.GlobalArtin.RationalModulus
open IsLocalRing Reduction Primes Topology Filter NumberField PlaceRing
open FiniteUnits IdeleOrder ConjugateArtin IsDedekindDomain Dwork.Hecke
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
variable {K : Type u} [Field K] [NumberField K] {v w : Place K}

theorem generated (U : Subgroup (Ideles K)) (hc : IsClosed (U : Set (Ideles K)))
    (hs : ∀ (v : Place K) (x : (panel v).Fˣ), slot v x ∈ U) (t : Ideles K) : t ∈ U := by
  have hi : (integralUnits K).range ≤ U := by
    rintro _ ⟨x,rfl⟩
    apply hc.mem_of_tendsto (((integralUnits_open K).continuous.tendsto x).comp (supported_product x))
    apply Eventually.of_forall
    intro s
    simp only [Function.comp_apply,map_prod]
    apply Subgroup.prod_mem
    intro i _
    change single i (x i) ∈ U
    obtain ⟨a,e⟩ := (OrdinaryGrading.onUnits i).surjective (x i)
    rw [← e,← slot_unit]
    exact hs _ _
  have hr : representative K (divisorIdeal t) ∈ U := by
    rw [divisorIdeal,map_prod]
    apply Subgroup.prod_mem
    intro v _
    rw [map_zpow,prime_representative]
    exact U.zpow_mem (hs _ _) _
  have h := U.mul_mem (hi (modulo_units t)) hr
  rwa [div_mul_cancel] at h

end BUFM.PositiveBG.SinglePlace.Induction.GlobalArtin.RationalModulus

end
end
