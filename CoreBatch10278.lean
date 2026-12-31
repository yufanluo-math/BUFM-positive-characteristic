import CoreBatch00303
import CoreBatch10270
import CoreBatch00298
import Mathlib.NumberTheory.Padics.RingHoms
import CoreBatch00738
import CoreBatch10276
import BUFM.RootPlace
import BUFM.ViewPrimes
import Mathlib.RingTheory.Localization.Integral
import CoreBatch00749
import CoreBatch00349
import CoreBatch00344
import CoreBatch00134
import BUFM.Subbase
import Mathlib.RingTheory.DedekindDomain.IntegralClosure


-- Positive.AdicComparison
section



/-! # Continuity of the standard fraction-field comparison -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SinglePlace OrderedFlag Avoidance IsDiscreteValuationRing
namespace Coefficient
variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]

abbrev base (V : Curves.Valuation p) := algebraMap (FractionRing V.D) (Closure V.D)

omit [Fact p.Prime] in
theorem base_eval (V : Curves.Valuation p) (x : V.D) :
    base V (inc V x) = algebraMap V.D (Closure V.D) x := by
  rw [base,inc,IsScalarTower.algebraMap_apply V.D (FractionRing V.D) (Closure V.D)]

omit [CharZero V.D] [Fact p.Prime] in
theorem adic (C : Comparison V.D) :
    letI := Valued.mk' C.A.valuation
    AdicMap (base V) := by
  haveI := closure_algebraic V.D
  letI := Valued.mk' C.A.valuation
  intro U hU x hx
  rw [base_eval] at hx
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp (hU.mem_nhds hx)
  obtain ⟨π,hp⟩ := exists_irreducible V.D
  obtain ⟨n,hn⟩ := power_bound hp C.loc γ
  refine ⟨n,fun y hy ↦ ?_⟩
  rw [base_eval]
  apply hγ
  change C.A.valuation (algebraMap V.D (Closure V.D) y -
      algebraMap V.D (Closure V.D) x) < _
  rw [← map_sub]
  apply hn
  rw [truncate,Ideal.Quotient.eq,(irreducible_iff_uniformizer π).mp hp,
    Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hy
  exact hy

end Coefficient
end BUFM.PositiveBG

end
end


-- Positive.AdicFiniteness
section




/-! # Any mixed-characteristic coefficient ring is finite over the p-adic integers -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open IsDiscreteValuationRing
namespace Coefficient
variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {E : Type u} [Field E] {κ : ℤ_[p] →+* V.D} {j : FractionRing V.D →+* E}
open Avoidance
set_option synthInstance.maxHeartbeats 195000

omit [CharZero V.D] in
theorem local_scalar (κ : ℤ_[p] →+* V.D) : IsLocalHom κ := by
  apply ((local_hom_TFAE _).out 0 2).mpr
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast,
    Ideal.span_singleton_le_iff_mem, ← residue_eq_zero_iff, map_natCast]
  exact CharP.cast_eq_zero _ p

theorem finite_scalar_map (κ : ℤ_[p] →+* V.D) : κ.Finite := by
  haveI := local_scalar κ
  haveI : Finite (ResidueField ℤ_[p]) :=
    Finite.of_injective _ (PadicInt.residueField (p := p)).injective
  apply Series.Separate.finite_radical
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  obtain ⟨π,hπ⟩ := exists_irreducible V.D
  obtain ⟨n,hn⟩ := ideal_eq_span_pow_irreducible
    (show Ideal.span {(p : V.D)} ≠ ⊥ by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.mpr (NeZero.ne p)) hπ
  rw [(irreducible_iff_uniformizer _).mp hπ, Ideal.span_singleton_le_iff_mem, hn]
  exact ⟨n,Ideal.subset_span (Set.mem_singleton _)⟩

end Coefficient
end BUFM.PositiveBG

end
end


-- Positive.AdicCoefficientField
section



/-! # Algebraic p-adic coefficient fields and the choice of comparison -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open IsDiscreteValuationRing
namespace Coefficient
variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {E : Type u} [Field E] {κ : ℤ_[p] →+* V.D} {j : FractionRing V.D →+* E}
open Avoidance
set_option synthInstance.maxHeartbeats 195000

open SinglePlace OrderedFlag
variable [TopologicalSpace E] {i : ℤ_[p] →+* E}

/-- Data of a coefficient field algebraic over the p-adic numbers,
with a complex comparison and the valuation balls used in the proof. -/
structure AdicField (i : ℤ_[p] →+* E) where
  alg : letI := i.toAlgebra
        Algebra.IsAlgebraic ℤ_[p] E
  fromC : ℂ ≃+* E
  A : ValuationSubring E
  bounded : ∀ a, i a ∈ A
  balls : ∀ x : E, x ≠ 0 → IsOpen {y : E | A.valuation y < A.valuation x}

variable (C : AdicField (j.comp ((inc V).comp κ)))

theorem AdicField.comparison [IsAlgClosed E] (C : AdicField (j.comp ((inc V).comp κ))) :
    ∃ c : Comparison V.D, ∃ e : E ≃+* Closure V.D, (∀ x, e (j x) = base V x) ∧
      ∀ x, c.j x = e (C.fromC x) := by
  letI := (j.comp ((inc V).comp κ)).toAlgebra
  letI := ((inc V).comp κ).toAlgebra
  letI := j.toAlgebra
  letI : IsScalarTower ℤ_[p] (FractionRing V.D) E := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.IsAlgebraic ℤ_[p] E := C.alg
  haveI : Algebra.IsAlgebraic (FractionRing V.D) E :=
    Algebra.IsAlgebraic.extendScalars (R := ℤ_[p])
      ((IsFractionRing.injective V.D (FractionRing V.D)).comp (Coefficient.injective κ))
  haveI : IsAlgClosure (FractionRing V.D) E := ⟨inferInstance,inferInstance⟩
  let e := IsAlgClosure.equiv (FractionRing V.D) E (Closure V.D)
  obtain ⟨c⟩ := comparison_exists V.D
  exact ⟨{ c with j := C.fromC.trans e.toRingEquiv }, e.toRingEquiv, e.commutes, fun _ ↦ rfl⟩

end Coefficient
end BUFM.PositiveBG

end
end


-- Positive.AdicBound
section


/-! # Boundedness of all mixed-characteristic integral coefficients -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open IsDiscreteValuationRing
namespace Coefficient
variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {E : Type u} [Field E] {κ : ℤ_[p] →+* V.D} {j : FractionRing V.D →+* E}
open Avoidance
set_option synthInstance.maxHeartbeats 195000

open SinglePlace OrderedFlag
variable [TopologicalSpace E] {i : ℤ_[p] →+* E}

theorem AdicField.bound (C : AdicField (j.comp ((inc V).comp κ))) (x : V.D) :
    C.A.valuation (j (inc V x)) ≤ 1 := by
  let f := j.comp (inc V)
  let i := f.comp κ
  letI := i.toAlgebra
  letI := κ.toAlgebra
  letI := f.toAlgebra
  letI : IsScalarTower ℤ_[p] V.D E := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Module.Finite ℤ_[p] V.D := finite_scalar_map κ
  have hu : IsIntegral ℤ_[p] (j (inc V x)) :=
    (isIntegral_algebraMap_iff (R := ℤ_[p]) (B := E) (A := V.D)
      (j.injective.comp (IsFractionRing.injective V.D (FractionRing V.D)))).mpr
        (Algebra.IsIntegral.isIntegral x)
  letI : Algebra ℤ_[p] C.A := (i.codRestrict C.A.toSubring C.bounded).toAlgebra
  letI : IsScalarTower ℤ_[p] C.A E := IsScalarTower.of_algebraMap_eq' rfl
  exact (C.A.valuation.mem_integer_iff _).mp
    ((integers C.A).mem_of_integral (hu.tower_top (A := ↥C.A)))

end Coefficient
end BUFM.PositiveBG

end
end


-- Positive.AdicPrecision
section


/-! # Recovering every integral precision from a valuation neighbourhood -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open IsDiscreteValuationRing
namespace Coefficient
variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {E : Type u} [Field E] {κ : ℤ_[p] →+* V.D} {j : FractionRing V.D →+* E}
open Avoidance
set_option synthInstance.maxHeartbeats 195000

open SinglePlace OrderedFlag
variable [TopologicalSpace E] {i : ℤ_[p] →+* E}

open Polar

theorem AdicField.precision (C : AdicField (j.comp ((inc V).comp κ))) (n : ℕ) :
    ∃ U : Set E, IsOpen U ∧ 0 ∈ U ∧ ∀ x y : V.D,
      j (inc V x) - j (inc V y) ∈ U → truncate V.D n x = truncate V.D n y := by
  obtain ⟨π,hπ⟩ := exists_irreducible V.D
  have hi : Function.Injective (j.comp (inc V)) :=
    j.injective.comp (IsFractionRing.injective V.D _)
  have hn : j (inc V (π ^ n)) ≠ 0 :=
    fun h ↦ pow_ne_zero n hπ.ne_zero (hi (h.trans (map_zero _).symm))
  refine ⟨_,C.balls _ hn,?_,fun x y h ↦ ?_⟩
  · change C.A.valuation 0 < _
    rw [map_zero]
    exact lt_of_le_of_ne bot_le (C.A.valuation.ne_zero_iff.mpr hn).symm
  rw [truncate, Ideal.Quotient.eq, (irreducible_iff_uniformizer _).mp hπ,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rcases ValuationRing.dvd_total (π ^ n) (x-y) with h' | ⟨z,hz⟩
  · exact h'
  change C.A.valuation (j (inc V x) - j (inc V y)) < C.A.valuation (j (inc V (π ^ n))) at h
  rw [← map_sub, ← map_sub, hz, map_mul, map_mul, map_mul] at h
  exact False.elim (not_le_of_gt h (mul_le_of_le_one_right bot_le (C.bound z)))

end Coefficient
end BUFM.PositiveBG

end
end


-- Positive.LatticePrecision
section


/-! # Continuity of every reduction of a conjugate integral lattice -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open IsDiscreteValuationRing
namespace Coefficient
variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {E : Type u} [Field E] {κ : ℤ_[p] →+* V.D} {j : FractionRing V.D →+* E}
open Avoidance
set_option synthInstance.maxHeartbeats 195000

open SinglePlace OrderedFlag
variable [TopologicalSpace E] {i : ℤ_[p] →+* E}

open Primes SingleBlock
variable {K ι : Type u} [Field K] [Fintype ι] [LinearOrder ι] [IsTopologicalRing E]
    {r : GK K →* GL ι V.D} {s : GK K →* GL ι E} {B : GL ι E}

theorem AdicField.lattice (C : AdicField (j.comp ((inc V).comp κ)))
    (hs : Continuous fun g ↦ (s g).val) (hb : ∀ g, B * scalarExtension j r g * B⁻¹ = s g)
    (n : ℕ) : IsLocallyConstant (modLevel r n) := by
  have ht : Continuous fun g ↦ (scalarExtension j r g).val := by
    have he (g) : (scalarExtension j r g).val = (B⁻¹).val * (s g).val * B.val := by
      change _ = (B⁻¹ * s g * B).val
      rw [← hb, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]
    simp_rw [he]
    exact (continuous_const.matrix_mul hs).matrix_mul continuous_const
  obtain ⟨U,hu,h0,hU⟩ := C.precision n
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  suffices ∀ᶠ y in nhds g, ∀ i k, modLevel r n y i k = modLevel r n g i k from
    this.mono fun _ h ↦ Matrix.ext h
  refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun k ↦ ?_
  have ha : Continuous fun y ↦ (scalarExtension j r y).val i k -
      (scalarExtension j r g).val i k := (ht.matrix_elem i k).sub continuous_const
  filter_upwards [(hu.preimage ha).mem_nhds
    (show g ∈ _ from (show (scalarExtension j r g).val i k -
      (scalarExtension j r g).val i k ∈ U by rwa [sub_self]))] with y hy
  exact hU ((r y).val i k) ((r g).val i k) hy

end Coefficient
end BUFM.PositiveBG

end
end


-- Positive.AdicCoefficientMaps
section



/-! # Coefficient maps arising from an algebraic closure of a local field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace SinglePlace
open Coefficient OrderedFlag
inductive AlgebraicComparison {p : ℕ} [Fact p.Prime] :
    ∀ {E Ω : Type u} [Field E] [CharZero E] [IsAlgClosed E] [TopologicalSpace E]
      [T2Space E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω],
      (ℤ_[p] →+* E) → (E →+* Ω) → Prop
  | localField (V : Curves.Valuation.{u} p) [CharZero V.D] (κ : ℤ_[p] →+* V.D)
      (C : Coefficient.Comparison V.D) {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
      (j : Closure V.D ≃+* Ω) :
      letI := Valued.mk' C.A.valuation
      AlgebraicComparison ((base V).comp ((inc V).comp κ)) j.toRingHom

def adicParameters (B : Parameters.{u}) : Parameters.{u} where
  coefficients := AlgebraicComparison
  graded := Hodge.graded
  cusp := B.cusp

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.PrimeAboveComparison
section




/-! # The coefficient prime on integral elements of a comparison field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

open Primes Reduction IsLocalRing
namespace SinglePlace.Induction

variable {ℓ : ℕ} [Fact ℓ.Prime] {C K L : Type u} [Field C] [CharZero C] [Algebra ℤ_[ℓ] C]
    [Field K] [Field L]
set_option synthInstance.maxHeartbeats 290000

structure AdicPlace (ℓ : ℕ) [Fact ℓ.Prime] (C : Type u) [Field C] [Algebra ℤ_[ℓ] C] where
  P : Ideal (integralClosure ℤ_[ℓ] C)
  prime : P.IsPrime
  above : (ℓ : integralClosure ℤ_[ℓ] C) ∈ P

namespace AdicPlace

theorem exists_place (ℓ : ℕ) [Fact ℓ.Prime] (C : Type u) [Field C] [CharZero C]
    [Algebra ℤ_[ℓ] C] : Nonempty (AdicPlace ℓ C) := by
  let R := integralClosure ℤ_[ℓ] C
  have hi : Function.Injective (algebraMap ℤ_[ℓ] R) :=
    Coefficient.injective _
  have h : Ideal.comap (algebraMap ℤ_[ℓ] R) ⊥ ≤ maximalIdeal ℤ_[ℓ] := by
    rw [Ideal.comap_bot_of_injective _ hi]
    exact bot_le
  obtain ⟨P,_,hp,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ _ h
  refine ⟨P,hp,?_⟩
  have hl : (ℓ : ℤ_[ℓ]) ∈ maximalIdeal ℤ_[ℓ] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [← he,Ideal.mem_comap,map_natCast] at hl
  exact hl

def integers (f : K →+* C) : OK K →+* integralClosure ℤ_[ℓ] C :=
  (f.comp (algebraMap (OK K) K)).codRestrict _ fun x ↦
    (IsIntegral.map f.toIntAlgHom x.property).tower_top
end AdicPlace

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.PadicFractionCoefficients
section



/-! # The fraction field of a mixed-characteristic coefficient lattice -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 350000

open Reduction
variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]

abbrev rationalScalar (κ : ℤ_[p] →+* V.D) : ℚ_[p] →+* FractionRing V.D :=
  IsFractionRing.lift (g:=(algebraMap V.D (FractionRing V.D)).comp κ)
    ((IsFractionRing.injective V.D (FractionRing V.D)).comp (Coefficient.injective κ))

theorem finite_extension (κ : ℤ_[p] →+* V.D) :
    letI := (rationalScalar κ).toAlgebra
    Module.Finite ℚ_[p] (FractionRing V.D) := by
  letI := (rationalScalar κ).toAlgebra
  letI := κ.toAlgebra
  haveI : IsScalarTower ℤ_[p] ℚ_[p] (FractionRing V.D) :=
    IsScalarTower.of_algebraMap_eq (R:=ℤ_[p]) (S:=ℚ_[p]) (A:=FractionRing V.D) fun x ↦
      (IsFractionRing.lift_algebraMap (g:=(algebraMap V.D (FractionRing V.D)).comp κ)
        ((IsFractionRing.injective V.D (FractionRing V.D)).comp (Coefficient.injective κ)) x).symm
  haveI : Module.Finite ℤ_[p] V.D := Coefficient.finite_scalar_map κ
  haveI := isAlgebraic_of_isFractionRing (R:=ℤ_[p]) (S:=V.D) ℚ_[p] (FractionRing V.D)
  haveI : IsIntegralClosure V.D ℤ_[p] (FractionRing V.D) :=
    IsIntegralClosure.of_isIntegrallyClosed _ _ _
  haveI : IsLocalization (Algebra.algebraMapSubmonoid V.D (nonZeroDivisors ℤ_[p]))
      (FractionRing V.D) := IsIntegralClosure.isLocalization ℤ_[p] ℚ_[p] _ _
  exact Module.Finite_of_isLocalization ℤ_[p] V.D _ _ (nonZeroDivisors ℤ_[p])

end BUFM.PositiveBG.Crystalline

end
end


-- Positive.FixedCoefficientRing
section



/-! # A finite set of integral coefficients fixing the full coefficient ring -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Coefficient
open SinglePlace.Hodge
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {E : Type u} [Field E]
set_option synthInstance.maxHeartbeats 195000

theorem fixed_ring (κ : ℤ_[p] →+* V.D) (f : V.D →+* E) (D : CompletionData (f.comp κ)) :
    ∃ S : Finset E, ∀ (α : D.C ≃+* D.C),
      (∀ z, α (D.i (f (κ z))) = D.i (f (κ z))) →
      (∀ z ∈ S, α (D.i z) = D.i z) → ∀ z, α (D.i (f z)) = D.i (f z) := by
  letI := κ.toAlgebra
  haveI : Module.Finite ℤ_[p] V.D := finite_scalar_map κ
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R:=ℤ_[p]) (M:=V.D)
  refine ⟨s.image f,fun α h hS z ↦ ?_⟩
  have hm : z ∈ Submodule.span ℤ_[p] (s : Set V.D) := by rw [hs];exact Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx => exact hS _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul a x _ hx =>
    rw [Algebra.smul_def,map_mul,map_mul,map_mul,hx,show algebraMap ℤ_[p] V.D = κ from rfl,h a]

end Coefficient
end BUFM.PositiveBG

end
end


-- Positive.RingsOfIntegersOfTheLocalCoefficientFields
section



/-! # Recognizing the mixed-characteristic discrete valuation rings in the local statements -/
noncomputable section
namespace BUFM.TameGeometry
open IsLocalRing PositiveBG PositiveBG.Crystalline
open scoped Classical
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 350000
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]

structure PadicIntegers (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O] where
  [scalar : Algebra ℤ_[p] O]
  [extension : Algebra ℚ_[p] (FractionRing O)]
  [compatible : IsScalarTower ℤ_[p] ℚ_[p] (FractionRing O)]
  [finite : FiniteDimensional ℚ_[p] (FractionRing O)]
  [integers : IsIntegralClosure O ℤ_[p] (FractionRing O)]

theorem padic_integers (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [CharP (ResidueField O) p] : Nonempty (PadicIntegers p O) := by
  let V : Curves.Valuation p := ⟨O⟩
  let κ : ℤ_[p] →+* V.D := (Coefficient.canonical p V.D).exists.choose
  letI := κ.toAlgebra
  letI := (rationalScalar (V:=V) κ).toAlgebra
  haveI : IsScalarTower ℤ_[p] ℚ_[p] (FractionRing V.D) :=
    IsScalarTower.of_algebraMap_eq (R:=ℤ_[p]) (S:=ℚ_[p]) (A:=FractionRing V.D) fun x ↦
      (IsFractionRing.lift_algebraMap (g:=(algebraMap V.D (FractionRing V.D)).comp κ)
        ((IsFractionRing.injective V.D (FractionRing V.D)).comp (Coefficient.injective κ)) x).symm
  haveI : Module.Finite ℤ_[p] V.D := Coefficient.finite_scalar_map (V:=V) κ
  haveI : Module.Finite ℚ_[p] (FractionRing V.D) := finite_extension (V:=V) κ
  haveI : IsIntegralClosure V.D ℤ_[p] (FractionRing V.D) :=
    IsIntegralClosure.of_isIntegrallyClosed _ _ _
  change Nonempty (PadicIntegers p V.D)
  exact ⟨⟨⟩⟩

theorem some_padic_integers (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] :
    ∃ (l : ℕ) (_ : Fact l.Prime) (_ : CharP (ResidueField O) l), Nonempty (PadicIntegers l O) := by
  letI := Fintype.ofFinite (ResidueField O)
  let l := ringChar (ResidueField O)
  obtain ⟨_,hl,_⟩ := FiniteField.card (ResidueField O) l
  haveI : Fact l.Prime := ⟨hl⟩
  exact ⟨l, inferInstance, inferInstance, padic_integers l O⟩
end BUFM.TameGeometry

end
end


-- Positive.TheTameBaseWithPrescribedResidueField
section



/-! # The local field at the tame place and its residue field -/
noncomputable section
namespace BUFM.TameGeometry
open IsLocalRing PositiveBG PositiveBG.Crystalline
open scoped Classical
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 350000
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]

theorem tame_residue_field {F : Type u} [Field F] [Finite F] {q : ℕ}
    (h : q ≡ 1 [MOD p]) (card : Nat.card F = q) :
    ∃ (l : ℕ) (_ : Fact l.Prime) (V : Curves.Valuation.{u} l) (_ : CharZero V.D)
      (_ : PadicIntegers l V.D), l ≠ p ∧ Nonempty (F ≃+* ResidueField V.D) := by
  letI := Fintype.ofFinite F
  let l := ringChar F
  obtain ⟨n, hl, hn⟩ := FiniteField.card F l
  haveI : Fact l.Prime := ⟨hl⟩
  have hne : l ≠ p := by
    intro e
    apply (Fact.out : p.Prime).not_dvd_one
    apply (h.dvd_iff (dvd_refl p)).mp
    rw [← card, Nat.card_eq_fintype_card, hn, e]
    exact dvd_pow_self _ n.ne_zero
  obtain ⟨V,hz,j,_⟩ := CharacterPair.witt_residue l F
  exact ⟨l, inferInstance, V, hz, (padic_integers l V.D).some, hne, ⟨j⟩⟩
end BUFM.TameGeometry

end
end


-- Positive.TamePlacesAndIntegralCoefficientRings
section



/-! # Thorne's two character cases over rings of integers of local fields -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing
universe u v w
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 350000

variable {A : Type u} [CommRing A] {F : Type v} [Field F] [Finite F]
    {ι : Type w} {p q : ℕ}

/-- The two completed
local assertions of Proposition 3.16 for characters of residue units.
The argument g of the characters is the image of a full tame generator. -/
def LocalStatements (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {A ι : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
    [CharP (ResidueField A) p] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {l : ℕ} [Fact l.Prime] {V : Curves.Valuation.{u} l} [CharZero V.D]
    {g : (ResidueField V.D)ˣ} {a : A} {q : ℕ},
    PadicIntegers p A → PadicIntegers l V.D → l ≠ p →
    Irreducible a → IsPrimePow q → q ≡ 1 [MOD p] → Nat.card (ResidueField V.D) = q →
    (∀ z, z ∈ Subgroup.zpowers g) →
      CaseOne (characterEquations q g (fun _ : ι ↦ (1 : (ResidueField V.D)ˣ →* Aˣ)))
        (base ι A a) (Fintype.card ι ^ 2) ∧
      ∀ χ : ι → (ResidueField V.D)ˣ →* Aˣ, Function.Injective χ → (∀ i z, residue A (χ i z) = 1) →
        CaseTwo (characterEquations q g χ) (base ι A a) (Fintype.card ι ^ 2)

theorem LocalStatements.characters [Fact p.Prime] (h : LocalStatements.{u} p) :
    CharacterStatements.{u} p := by
  intro A ι F _ _ _ _ _ _ _ _ _ _ _ _ g a q ha hq hmod hc hg
  obtain ⟨l, hl, V, hz, J, hne, ⟨j⟩⟩ := tame_residue_field hmod hc
  let e := Units.mapEquiv j.toMulEquiv
  have hgen (z : (ResidueField V.D)ˣ) : z ∈ Subgroup.zpowers (e g) := by
    obtain ⟨m,hm⟩ := hg (e.symm z)
    exact ⟨m,(map_zpow e g m).symm.trans ((congrArg e hm).trans (e.apply_symm_apply z))⟩
  obtain ⟨triv, dist⟩ := h (ι:=ι) (V:=V) (padic_integers p A).some J hne
    ha hq hmod ((Nat.card_congr j.toEquiv).symm.trans hc) hgen
  refine ⟨?_,?_⟩
  · rw [characterEquations_eq q (α := fun _ ↦ 1) (fun i ↦ by simp [value])] at triv ⊢
    exact triv
  · intro χ hi hr
    let ψ (i : ι) := (χ i).comp e.symm.toMonoidHom
    have he (i : ι) (z : Fˣ) : ψ i (e z) = χ i z := by simp [ψ]
    have hp : Function.Injective ψ := by
      intro i k hik
      exact hi (MonoidHom.ext fun z ↦ by rw [← he i,← he k,hik])
    have hh := dist ψ hp (fun i z ↦ hr i (e.symm z))
    rw [characterEquations_eq q (α:=fun i ↦ value g (χ i)) (fun i ↦ by
      simp only [value, he])] at hh
    rw [characterEquations_eq q (α:=fun i ↦ value g (χ i)) (fun _ ↦ rfl)]
    exact hh

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.TheCoefficientExtensionsInGeometricIntegrality
section



/-! # Testing the generic components on rings of integers of finite extensions -/
noncomputable section
namespace BUFM.TameGeometry
open IsLocalRing PositiveBG PositiveBG.Crystalline
open scoped Classical
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 350000
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]

namespace TensorCompletion
open scoped TensorProduct

def ExtensionTest (B R : Type u) [CommRing B] [IsDomain B] [IsLocalRing B] [CommRing R] [Algebra B R] :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra B A] [Module.Finite B A] [FaithfulSMul B A]
    [IsLocalHom (algebraMap B A)] [IsAdicComplete (maximalIdeal A) A]
    [Finite (ResidueField A)] [Algebra (FractionRing B) (FractionRing A)]
    [IsScalarTower B (FractionRing B) (FractionRing A)]
    [FiniteDimensional (FractionRing B) (FractionRing A)]
    [IsIntegralClosure A B (FractionRing A)], IsDomain (R ⊗[B] A)

theorem extension_test {B R : Type u} [CommRing B] [IsDomain B] [IsLocalRing B]
    [CommRing R] [Algebra B R] : GenericIntegral B R ↔ ExtensionTest B R := by
  constructor
  · intro h A _ _ _ _ _ _ _ _ _ _ _ _ _
    exact h A
  intro h A _ _ _ _ _ _ _ _ _
  let i := algebraMap B (FractionRing A)
  have hi : Function.Injective i :=
    (IsFractionRing.injective A (FractionRing A)).comp (FaithfulSMul.algebraMap_injective B A)
  letI := (IsFractionRing.lift (K:=FractionRing B) hi).toAlgebra
  haveI : IsScalarTower B (FractionRing B) (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq (R:=B) (S:=FractionRing B) (A:=FractionRing A) fun x ↦
      (IsFractionRing.lift_algebraMap hi x).symm
  haveI := isAlgebraic_of_isFractionRing (R:=B) (S:=A) (FractionRing B) (FractionRing A)
  haveI : IsIntegralClosure A B (FractionRing A) := IsIntegralClosure.of_isIntegrallyClosed _ _ _
  haveI : IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors B))
      (FractionRing A) := IsIntegralClosure.isLocalization B (FractionRing B) _ _
  haveI : Module.Finite (FractionRing B) (FractionRing A) :=
    Module.Finite_of_isLocalization B A _ _ (nonZeroDivisors B)
  exact h A

end TensorCompletion
end BUFM.TameGeometry

end
end


-- Positive.TheThreeLocalTensorStatements
section



/-! # The three statements for completed tensor products in BLGHT, Lemma 3.3 -/
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry Series IsLocalRing
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000

variable {Λ R K A B T : Type u} [CommRing Λ] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing T]
    {I : Ideal A} {n : ℕ}


/-- The mixed-characteristic instances of parts (2) and (3)
and the instance over the finite residue field of part (4). -/
structure TensorStatements.{a} : Prop where
  dimension : ∀ {O R K : Type a} [CommRing O] [CommRing R] [CommRing K]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [PerfectField (ResidueField O)]
    [IsLocalRing R] [IsLocalRing K]
    [IsDomain R] [IsDomain K] [Algebra O R] [Algebra O K],
    OverRing (algebraMap O R) → OverRing (algebraMap O K) →
    Module.Flat O R → Module.Flat O K → ∀ {d e : ℕ},
    ringKrullDim R = ↑(d+1) → ringKrullDim K = ↑(e+1) →
      ringKrullDim (Completed O R K) = ↑(d+e+1)
  integral : ∀ {O R K : Type a} [CommRing O] [CommRing R] [CommRing K]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [PerfectField (ResidueField O)]
    [IsLocalRing R] [IsLocalRing K]
    [IsDomain R] [IsDomain K] [Algebra O R] [Algebra O K],
    OverRing (algebraMap O R) → OverRing (algebraMap O K) →
    Module.Flat O R → Module.Flat O K → ExtensionTest O R → ExtensionTest O K →
      Module.Flat O (Completed O R K) ∧ ExtensionTest O (Completed O R K)
  special : ∀ {F R K : Type a} [Field F] [Finite F] [PerfectField F]
    [CommRing R] [CommRing K] [IsLocalRing R] [IsLocalRing K] [IsDomain R] [IsDomain K]
    [Algebra F R] [Algebra F K],
    OverRing (algebraMap F R) → OverRing (algebraMap F K) →
    ClosedIntegral F R → ClosedIntegral F K → ClosedIntegral F (Completed F R K)

theorem TensorStatements.products (h : TensorStatements.{u}) : BLGHT.{u} := by
  constructor
  · intro O R K _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact h.dimension
  · intro O R K _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr hk fr fk gr gk
    obtain ⟨f,g⟩ := h.integral hr hk fr fk (extension_test.mp gr) (extension_test.mp gk)
    exact ⟨f,extension_test.mpr g⟩
  · intro F R K _ _ _ _ _ _ _ _ _ _
    exact h.special

end BUFM.TameGeometry.TensorCompletion

end
end


-- Positive.TestingGeometricIntegralityOnEveryFiniteFieldExtension
section





/-! # Testing geometric integrality on every finite extension of the fraction field -/
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry IsLocalRing
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 350000
variable {O R K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
  [CommRing R] [Algebra O R] [CommRing K] [Algebra O K]

def AllExtensions (B S : Type u) [CommRing B] [IsDomain B] [CommRing S] [Algebra B S] : Prop :=
  ∀ (E : Type u) [Field E] [Algebra (FractionRing B) E] [Algebra B E]
    [IsScalarTower B (FractionRing B) E] [FiniteDimensional (FractionRing B) E],
      IsDomain (S ⊗[B] integralClosure B E)

theorem on_integers (h : ExtensionTest O R) : AllExtensions O R := by
  intro E _ _ _ _ _
  let A := integralClosure O E
  haveI : CharZero (FractionRing O) := IsFractionRing.charZero O
  haveI : Module.Finite O A := IsIntegralClosure.finite O (FractionRing O) E A
  have hf : (algebraMap O A).Finite := by
    have he : (algebraMap O A).toAlgebra = (inferInstance : Algebra O A) :=
      Algebra.algebra_ext _ _ (fun _ ↦ rfl)
    unfold RingHom.Finite
    rw [he]
    exact inferInstanceAs (Module.Finite O A)
  obtain ⟨hl,hc⟩ := Patch.CompleteAlgebra.complete_finite _ hf
  haveI := Reduction.FiniteDVR.finite_residue hf
  haveI := Series.toward_finite (algebraMap O A)
  have hi : Function.Injective (algebraMap O E) := by
    rw [IsScalarTower.algebraMap_eq O (FractionRing O) E]
    exact (algebraMap _ E).injective.comp (IsFractionRing.injective O (FractionRing O))
  have hin : Function.Injective (algebraMap O A) := by
    rw [IsScalarTower.algebraMap_eq O A E] at hi
    exact fun _ _ h' ↦ hi (congrArg (algebraMap A E) h')
  haveI : FaithfulSMul O A := ⟨fun {a b} e ↦ hin (by
    simpa only [Algebra.smul_def,mul_one] using e (1 : A))⟩
  have he : ¬ IsField A := fun e ↦ IsDiscreteValuationRing.not_isField O
    (isField_of_isIntegral_of_isField hin e)
  haveI : IsDedekindDomain A := IsIntegralClosure.isDedekindDomain O (FractionRing O) E A
  haveI : IsDiscreteValuationRing A :=
    ((IsDiscreteValuationRing.TFAE A he).out 0 2).mpr ‹IsDedekindDomain A›
  exact (extension_test.mpr h) A

omit [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] in
theorem on_models (h : AllExtensions O R) : ExtensionTest O R := by
  intro A _ _ _ _ _ _ _ _ _ _ _ _ _
  haveI := h (FractionRing A)
  let e := IsIntegralClosure.equiv O A (FractionRing A) (integralClosure O (FractionRing A))
  let d := Algebra.TensorProduct.congr (AlgEquiv.refl (R := O) (A₁ := R)) e
  exact Function.Injective.isDomain d d.injective

end BUFM.TameGeometry.TensorCompletion

end
end
