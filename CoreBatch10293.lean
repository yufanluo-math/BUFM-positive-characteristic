import CoreBatch10272
import Mathlib.FieldTheory.Galois.Infinite
import CoreBatch00308
import CoreBatch10183
import CoreBatch00297
import CoreBatch00754
import BUFM.FrobDescent


-- Positive.ChartAtFinitePlace
section


/-! # Embeddings into a local algebraic closure inducing a prescribed prolongation -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 675000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

theorem integral_image {E F R : Type u} [Field E] [Field F] [CommRing R] [Algebra R F]
    (f : E →+* F) (x : OK E) : IsIntegral R (f x.val) :=
  (IsIntegral.map f.toIntAlgHom x.property).tower_top

def onInt (i : AlgebraicClosure K →+* Ω v) : AInt K →+* D v :=
  (i.comp (AInt K).val.toRingHom).codRestrict (D v)
    (fun x ↦ integral_image (R:=O v) i x)

def prime (i : AlgebraicClosure K →+* Ω v) : RootIdeal K :=
  (maximalIdeal (D v)).comap (onInt i)

def ground (v : Place K) := (algebraMap (FractionRing (O v)) (Ω v)).comp (atField v)

theorem above (i : AlgebraicClosure K →+* Ω v)
    (hi : ∀ x, i (algebraMap K (AlgebraicClosure K) x) = ground v x) :
    Above (prime i) v := by
  refine ⟨Ideal.comap_isPrime _ _,fun a ↦ ?_⟩
  have ha : incl v.val a ∈ maximalIdeal (O v) ↔ a ∈ v.val := by
    rw [← residue_eq_zero_iff, ← (residue_at v).map_eq_zero_iff, residue_first, first_incl]
    exact Ideal.Quotient.eq_zero_iff_mem
  have he (b : AInt K) (h : b.val = algebraMap K (AlgebraicClosure K) a.val) :
      b ∈ prime i ↔ a ∈ v.val := by
    change onInt i b ∈ maximalIdeal (D v) ↔ _
    have h' : onInt i b = algebraMap (O v) (D v) (incl v.val a) := by
      apply Subtype.ext
      change i b.val = algebraMap (O v) (Ω v) (incl v.val a)
      rw [h,hi]
      change algebraMap _ _ (atField v (algebraMap (OK K) K a)) = _
      rw [atField_int]
      rfl
    rw [h']
    change incl v.val a ∈ (maximalIdeal (D v)).comap (algebraMap (O v) (D v)) ↔ _
    rw [under v]
    exact ha
  constructor
  · intro h
    let b : AInt K := ⟨_, IsIntegral.map (algebraMap K (AlgebraicClosure K)).toIntAlgHom a.property⟩
    exact ⟨b,(he b rfl).mpr h,rfl⟩
  · rintro ⟨b,h,e⟩
    exact (he b e).mp h

structure Chart (v : Place K) (w : RootIdeal K) where
  i : AlgebraicClosure K →+* Ω v
  onK : ∀ x, i (algebraMap K (AlgebraicClosure K) x) = ground v x
  place : ∀ x : AInt K, onInt i x ∈ maximalIdeal (D v) ↔ x ∈ w

theorem chart_exists (hw : Above w v) : Nonempty (Chart v w) := by
  letI := (ground v).toAlgebra
  let j : AlgebraicClosure K →ₐ[K] Ω v := IsAlgClosed.lift
  have hj := above j.toRingHom j.commutes
  obtain ⟨s,hs⟩ := IntegralLevels.transitive v w _ hw hj
  refine ⟨j.toRingHom.comp (actOn s).toRingHom,fun x ↦ ?_,hs⟩
  change j (actOn s (algebraMap K (AlgebraicClosure K) x)) = ground v x
  rw [AlgEquiv.commutes]
  exact j.commutes x

end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.ChartDecomposition
section



/-! # Automorphisms of the local algebraic closure preserve the prescribed prime -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

variable {R L E : Type u} [CommRing R] [Field L] [Field E]
    [Algebra R L] [Algebra L E] [Algebra R E] [IsScalarTower R L E]
    [IsLocalRing (integralClosure R E)]

theorem in_maximal (α : E ≃ₐ[L] E) (x y : integralClosure R E)
    (e : α x.val = y.val) (hx : x ∈ maximalIdeal (integralClosure R E)) :
    y ∈ maximalIdeal (integralClosure R E) := by
  let f := α.symm.restrictScalars R
  let r := (f.toAlgHom.comp (integralClosure R E).val).toRingHom.codRestrict
    (integralClosure R E) (fun a ↦ IsIntegral.map f a.property)
  have er : r y = x := Subtype.ext (α.symm_apply_eq.mpr e.symm)
  intro h
  exact hx (show IsUnit x by rw [← er]; exact IsUnit.map r h)

namespace Chart
variable (C : Chart v w)
abbrev Loc (v : Place K) := Ω v ≃ₐ[FractionRing (O v)] Ω v

theorem restrict (α : Loc v) :
    ∃ g : decomp w, ∀ x, α (C.i x) = C.i (actOn g.val x) := by
  letI := C.i.toAlgebra
  letI := (C.i.comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  letI : IsScalarTower K (AlgebraicClosure K) (Ω v) := IsScalarTower.of_algebraMap_eq' rfl
  have h (x : K) : α (C.i (algebraMap K (AlgebraicClosure K) x)) =
      C.i (algebraMap K (AlgebraicClosure K) x) := by
    rw [C.onK]
    exact α.commutes (atField v x)
  let β : Ω v ≃ₐ[K] Ω v := {α.toRingEquiv with commutes' := h}
  let g : GK K := β.restrictNormal (AlgebraicClosure K)
  have hg (x) : α (C.i x) = C.i (actOn g x) :=
    (β.restrictNormal_commutes (AlgebraicClosure K) x).symm
  refine ⟨⟨g,?_⟩,hg⟩
  intro x
  rw [← C.place,← C.place]
  exact ⟨in_maximal α.symm _ _ (α.symm_apply_eq.mpr (hg x.val).symm),
    in_maximal α _ _ (hg x.val)⟩
end Chart

end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.ChartDescent
section




/-! # Descent of decomposition-invariant roots of unity to the units of the completed integers -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

theorem descend {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CharZero R]
    {n : ℕ} (hn : 0 < n) (x : Coefficient.Closure R) (hx : x ^ n = 1)
    (h : ∀ α : Coefficient.Closure R ≃ₐ[FractionRing R] Coefficient.Closure R, α x = x) :
    ∃ a : Rˣ, algebraMap R (Coefficient.Closure R) a.val = x := by
  have hm : x ∈ (⊥ : IntermediateField (FractionRing R) (Coefficient.Closure R)) := by
    rw [← InfiniteGalois.fixedField_bot, IntermediateField.mem_fixedField_iff]
    exact fun α _ ↦ h α
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp hm
  have he : b^n = 1 := by
    apply (algebraMap (FractionRing R) (Coefficient.Closure R)).injective
    rw [map_pow,hb,hx,map_one]
  have hi : IsIntegral R b := IsIntegral.of_pow hn (he.symm ▸ isIntegral_one)
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hu : a^n = 1 := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_pow,ha,he,map_one]
  refine ⟨(IsUnit.of_pow_eq_one hu hn.ne').unit,?_⟩
  change algebraMap (FractionRing R) (Coefficient.Closure R) (algebraMap R (FractionRing R) a) = x
  rw [ha,hb]

namespace Chart
variable (C : Chart v w)

theorem exists_unit (u : fixedRoots w) :
    ∃ y : (O v)ˣ, algebraMap (O v) (Ω v) y.val = C.i u.val.val := by
  obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp u.property.1
  apply descend hn
  · have he : u.val.val^n = 1 := by rw [← Units.val_pow_eq_pow_val,h];rfl
    rw [← map_pow,he,map_one]
  intro α
  obtain ⟨g,hg⟩ := C.restrict α
  rw [hg,u.property.2 g]

end Chart

end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.ApproximatingLocalCoefficients
section




/-! # Approximation of integral monic polynomials by number field polynomials -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

open Polynomial IntermediateField
open scoped Classical

theorem closure_total (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    (x : Coefficient.Closure R) :
    IsIntegral R x ∨ IsIntegral R x⁻¹ := by
  haveI := Coefficient.closure_algebraic R
  obtain ⟨c⟩ := Coefficient.comparison_exists R
  letI := Valued.mk' c.A.valuation
  letI := TopologicalSpace.induced (algebraMap R (Coefficient.Closure R)) inferInstance
  obtain ⟨hc₁,hc₂,hc₃,hu⟩ := c.topology
  exact Scaling.integral_or_inv (FractionRing R) (Coefficient.closure_injective R) hu x

theorem surj_mod (v : Place K) (n : ℕ) :
    Function.Surjective ((Ideal.Quotient.mk (maximalIdeal (O v) ^ n)).comp (incl v.val)) := by
  intro a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (eval v.val n b)
  refine ⟨z,Ideal.Quotient.eq.mpr ?_⟩
  rw [← eval_kernel, RingHom.mem_ker, map_sub, eval_incl, sub_eq_zero]
  exact hz

theorem monic_near (v : Place K) (n : ℕ) (f : (O v)[X]) (hf : f.Monic) :
    ∃ g : (OK K)[X], g.Monic ∧ g.natDegree = f.natDegree ∧
      (g.map (incl v.val)).map (Ideal.Quotient.mk (maximalIdeal (O v) ^ (n+1))) =
        f.map (Ideal.Quotient.mk (maximalIdeal (O v) ^ (n+1))) := by
  let q := Ideal.Quotient.mk (maximalIdeal (O v) ^ (n+1))
  letI : Nontrivial ((O v) ⧸ maximalIdeal (O v) ^ (n+1)) :=
    Ideal.Quotient.nontrivial (ne_top_of_le_ne_top (maximalIdeal.isMaximal (O v)).ne_top
      (Ideal.pow_le_self (Nat.succ_ne_zero n)))
  obtain ⟨g,hg,hd,hm⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts _).mpr (Polynomial.map_surjective _ (surj_mod v (n+1)) (f.map q))) (hf.map q)
  exact ⟨g,hm,hd.trans (hf.natDegree_map _),by rw [Polynomial.map_map]; exact hg⟩

end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.ApproximatingLocalRoots
section


/-! # Approximating integral local algebraic numbers by global algebraic numbers -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

open Polynomial IntermediateField
open scoped Classical

namespace Chart
variable (C : Chart v w)
def numbers (K : Type u) [Field K] : OK K →+* AlgebraicClosure K :=
  (algebraMap K (AlgebraicClosure K)).comp (algebraMap (OK K) K)

theorem agrees : C.i.comp (numbers K) =
    (algebraMap (O v) (Ω v)).comp (incl v.val) := by
  apply RingHom.ext
  intro a
  change C.i (algebraMap K (AlgebraicClosure K) (algebraMap (OK K) K a)) = _
  rw [C.onK,ground,RingHom.comp_apply,atField_int]
  rfl

theorem global_roots (f : (OK K)[X]) :
    ((f.map (incl v.val)).map (algebraMap (O v) (Ω v))).roots =
    ((f.map (numbers K)).roots.map C.i) := by
  rw [Polynomial.map_map, ← C.agrees, ← Polynomial.map_map, roots_map _ (IsAlgClosed.splits _)]

include C in
theorem approximate {π : O v} (hπ : Irreducible π) (n : ℕ) {x : Ω v}
    (hx : IsIntegral (O v) x) :
    ∃ y : AlgebraicClosure K, Scaling.Near π n x (C.i y) := by
  obtain ⟨f,hm,he⟩ := hx
  obtain ⟨g,hg,hd,hu⟩ := monic_near v (n*f.natDegree) f hm
  rw [← hd,← hg.natDegree_map (incl v.val)] at hu
  obtain ⟨y,hy,hn⟩ := Scaling.nearby_root hπ (Coefficient.closure_injective (O v))
    (closure_total (O v)) ⟨f,hm,he⟩ he (hg.map (incl v.val)) hu
  rw [C.global_roots, Multiset.mem_map] at hy
  obtain ⟨a,_,rfl⟩ := hy
  exact ⟨a,hn⟩
end Chart
end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.FractionsAtProlongations
section



/-! # Testing a fraction at a prolongation by descent to a number field -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

open Polynomial IntermediateField
open scoped Classical

open IntegralLevels NumberField Specialization

def Admissible (w : RootIdeal K) (x y : AlgebraicClosure K) : Prop :=
  ∃ a b : AInt K, b ∉ w ∧ x * b.val = y * a.val

theorem ratio_at (hw : Above w v) (x : AlgebraicClosure K) :
    Admissible w x 1 ∨ Admissible w 1 x := by
  let E := IntermediateField.adjoin K {x}
  haveI : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  haveI := NumberField.of_module_finite K E
  have h : atFinite E w ≠ ⊥ := by
    intro he
    have hu := IntegralLevels.under E hw
    rw [he, Ideal.under_bot] at hu
    exact v.property.2 hu.symm
  haveI := hw.1
  let t : Place E := ⟨atFinite E w,Ideal.comap_isPrime _ _,h⟩
  have hl (z u : E) (hr : LocalRatio t z u) : Admissible w z.val u.val := by
    obtain ⟨a,b,hb,he⟩ := hr
    exact ⟨embed E a,embed E b,hb,congrArg Subtype.val he⟩
  let z : E := ⟨x,IntermediateField.subset_adjoin K {x} (Set.mem_singleton _)⟩
  exact (ratio_total t z 1).imp (hl z 1) (hl 1 z)

end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.AlgebraicGroundApproximations
section


/-! # Congruences for integral elements in the local ground field -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

open Polynomial IntermediateField
open scoped Classical

theorem fixed_integer {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CharZero R]
    (x : Coefficient.Closure R) (hx : IsIntegral R x)
    (h : ∀ α : Coefficient.Closure R ≃ₐ[FractionRing R] Coefficient.Closure R, α x = x) :
    ∃ a : R, algebraMap R (Coefficient.Closure R) a = x := by
  have hm : x ∈ (⊥ : IntermediateField (FractionRing R) (Coefficient.Closure R)) := by
    rw [← InfiniteGalois.fixedField_bot, IntermediateField.mem_fixedField_iff]
    exact fun α _ ↦ h α
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp hm
  have hi : IsIntegral R b :=
    (isIntegral_algebraMap_iff (algebraMap (FractionRing R) (Coefficient.Closure R)).injective).mp
      (hb.symm ▸ hx)
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨a,?_⟩
  change algebraMap (FractionRing R) (Coefficient.Closure R) (algebraMap R (FractionRing R) a) = x
  rw [ha,hb]

theorem approx_ground (v : Place K) (a d : O v) (hd : d ≠ 0) :
    ∃ b : OK K, d ∣ a - incl v.val b := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (O v)
  obtain ⟨n,he⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (mt (Ideal.span_singleton_eq_bot (x := d)).mp hd) hπ
  obtain ⟨b,hb⟩ := surj_mod v n (Ideal.Quotient.mk _ a)
  refine ⟨b,Ideal.mem_span_singleton.mp ?_⟩
  rw [he,← Ideal.span_singleton_pow,← hπ.maximalIdeal_eq]
  exact Ideal.Quotient.eq.mp hb.symm

theorem denominator (v : Place K) {π : O v} (hπ : Irreducible π) (n : ℕ) :
    ∃ d : OK K, incl v.val d ≠ 0 ∧ π^n ∣ incl v.val d := by
  obtain ⟨t,ht,ht'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.prop.2
  have hm : incl v.val t ∈ maximalIdeal (O v) := by
    rw [← residue_eq_zero_iff, ← (residue_at v).map_eq_zero_iff, residue_first, first_incl]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
  rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
  refine ⟨t^n,(map_ne_zero_iff _ (integers_injective v)).mpr (pow_ne_zero _ ht'),?_⟩
  rw [map_pow]
  exact pow_dvd_pow_of_dvd hm n
end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.FaithfulLocalRestriction
section


/-! # Faithfulness of restriction from the completion at a specified prolongation -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

open Polynomial IntermediateField
open scoped Classical

namespace Chart
variable (C : Chart v w)

def action (α : Loc v) := (C.restrict α).choose

theorem applies (α : Loc v) (x : AlgebraicClosure K) :
    α (C.i x) = C.i (actOn (C.action α).val x) :=
  (C.restrict α).choose_spec x

def ρ : Loc v →* GK K where
  toFun α := (C.action α).val
  map_one' := by
    apply AlgEquiv.ext
    intro x
    exact C.i.injective (C.applies 1 x).symm
  map_mul' α β := by
    apply AlgEquiv.ext
    intro x
    apply C.i.injective
    exact (C.applies (α * β) x).symm.trans
      ((congrArg α (C.applies β x)).trans (C.applies α _))

theorem ρ_apply (α : Loc v) (x : AlgebraicClosure K) :
    α (C.i x) = C.i (actOn (C.ρ α) x) := C.applies α x

theorem faithful : Function.Injective C.ρ := by
  haveI := Coefficient.closure_algebraic (O v)
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (O v)
  intro α β e
  have hp (x : Ω v) (hx : IsIntegral (O v) x) : α x = β x := by
    by_contra hne
    obtain ⟨n,hn⟩ := Scaling.separated hπ (Coefficient.closure_injective _) hne
    obtain ⟨y,hy⟩ := C.approximate hπ n hx
    have ha : Scaling.Near π n (α x) (α (C.i y)) := hy.algebra (α.restrictScalars (O v))
    have hb : Scaling.Near π n (β x) (β (C.i y)) := hy.algebra (β.restrictScalars (O v))
    rw [C.ρ_apply,e,← C.ρ_apply] at ha
    exact hn (ha.common hb)
  apply AlgEquiv.ext
  intro x
  rcases closure_total (O v) x with h|h
  · exact hp _ h
  simpa only [map_inv₀, _root_.inv_inj] using hp _ h
end Chart
end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.IntegralityAtProlongations
section


/-! # Preservation of integrality by the stabilizer of a prime -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

open Polynomial IntermediateField
open scoped Classical

namespace Chart
variable (C : Chart v w)

theorem integral_iff (hw : Above w v) (x : AlgebraicClosure K) :
    IsIntegral (O v) (C.i x) ↔ Admissible w x 1 := by
  constructor
  · intro hx
    rcases ratio_at hw x with h|⟨a,b,hb,he⟩
    · exact h
    refine ⟨b,a,?_,he.symm⟩
    intro ha
    apply hb
    rw [← C.place]
    have hi : (⟨C.i x,hx⟩ : D v) * onInt C.i a = onInt C.i b := by
      apply Subtype.ext
      change C.i x * C.i a.val = C.i b.val
      rw [← map_mul,← he,one_mul]
    rw [← hi]
    exact Ideal.mul_mem_left _ _ ((C.place a).mpr ha)
  rintro ⟨a,b,hb,he⟩
  have hu : IsUnit (onInt C.i b) := by
    by_contra he'
    exact hb ((C.place b).mp he')
  obtain ⟨c,hc⟩ := hu.exists_right_inv
  have h : C.i b.val * c.val = 1 := congrArg Subtype.val hc
  have h' : C.i x = (onInt C.i a * c : D v).val := by
    change C.i x = C.i a.val * c.val
    rw [← one_mul a.val,← he, map_mul,mul_assoc,h,mul_one]
  rw [h']
  exact (onInt C.i a * c : D v).property

theorem stable (hw : Above w v) (g : decomp w) (x : AlgebraicClosure K)
    (hx : IsIntegral (O v) (C.i x)) :
    IsIntegral (O v) (C.i (actOn g.val x)) := by
  rw [C.integral_iff hw] at hx ⊢
  obtain ⟨a,b,hb,he⟩ := hx
  refine ⟨applyInt g.val a,applyInt g.val b,mt (g.property b).mp hb,?_⟩
  change actOn g.val x * actOn g.val b.val = 1 * actOn g.val a.val
  rw [← map_mul,he,one_mul,one_mul]
end Chart
end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.ContinuousLocalRestriction
section


/-! # Continuity of restriction for an embedding of algebraic closures -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

open Polynomial IntermediateField
open scoped Classical

theorem krull_embedding {K L : Type u} [Field K] [Field L] (f : GK L →* GK K) (e : AlgebraicClosure K →+* AlgebraicClosure L)
    (he : ∀ g x, e (actOn (f g) x) = actOn g (e x)) : Continuous f := by
  haveI := top_group (K := K)
  haveI := top_group (K := L)
  apply continuous_of_continuousAt_one f
  rw [ContinuousAt,map_one,Filter.tendsto_def]
  intro U hU
  obtain ⟨E,hE,hfix⟩ := (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K) U).mp hU
  obtain ⟨s,hs⟩ := hE.1
  let S := (fun x : E ↦ e x) '' (s : Set E)
  haveI : Finite S := (s.finite_toSet.image _).to_subtype
  let T := IntermediateField.adjoin L S
  have hT : FiniteDimensional L T := IntermediateField.finiteDimensional_adjoin
    (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  apply (krullTopology_mem_nhds_one_iff L (AlgebraicClosure L) _).mpr
  refine ⟨T,hT,?_⟩
  intro g hg
  apply hfix
  apply (IntermediateField.mem_fixingSubgroup_iff E _).mpr
  have hx : (actOn (f g)).toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap := by
    apply LinearMap.ext_on hs
    intro a ha
    apply e.injective
    change e (actOn (f g) a) = e a
    rw [he]
    exact (IntermediateField.mem_fixingSubgroup_iff T g).mp hg _
      (IntermediateField.subset_adjoin L S ⟨a,ha,rfl⟩)
  intro x hx'
  exact LinearMap.congr_fun hx ⟨x,hx'⟩


namespace Chart
variable (C : Chart v w)

theorem cont : Continuous C.ρ := by
  exact krull_embedding (L := FractionRing (O v)) C.ρ C.i (fun α x ↦ (C.ρ_apply α x).symm)

theorem le_stabilizer : C.ρ.range ≤ decomp w := by
  rintro _ ⟨α,rfl⟩
  exact (C.action α).property
end Chart
end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.LocalGroundCongruence
section



/-! # The action of the stabilizer on globally algebraic elements of the completion -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

open Polynomial IntermediateField
open scoped Classical

namespace Chart
variable (C : Chart v w)

theorem on_numbers (a : OK K) :
    C.i (numbers K a) = algebraMap (O v) (Ω v) (incl v.val a) :=
  DFunLike.congr_fun C.agrees a

theorem congruence (x : AlgebraicClosure K) (a : O v) (ha : algebraMap (O v) (Ω v) a = C.i x)
    (d : OK K) (hd : incl v.val d ≠ 0) :
    ∃ (b : OK K) (z : AlgebraicClosure K), IsIntegral (O v) (C.i z) ∧
      x - numbers K b = numbers K d * z := by
  obtain ⟨b,c,h⟩ := approx_ground v a _ hd
  have hd' : algebraMap (O v) (Ω v) (incl v.val d) ≠ 0 :=
    (map_ne_zero_iff _ (Coefficient.closure_injective (O v))).mpr hd
  let z := (x - numbers K b) / numbers K d
  have hz : C.i z = algebraMap (O v) (Ω v) c := by
    dsimp only [z]
    rw [map_div₀,map_sub,C.on_numbers,C.on_numbers,← ha,← map_sub,h,
      map_mul,mul_div_cancel_left₀ _ hd']
  refine ⟨b,z,by rw [hz];exact isIntegral_algebraMap,?_⟩
  apply C.i.injective
  rw [map_sub,map_mul,hz,C.on_numbers,C.on_numbers,← ha,← map_sub,h,map_mul]

theorem acts_trivially (hw : Above w v) (g : decomp w) (x : AlgebraicClosure K)
    (a : O v) (ha : algebraMap (O v) (Ω v) a = C.i x) : actOn g.val x = x := by
  haveI := Coefficient.closure_algebraic (O v)
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (O v)
  apply C.i.injective
  by_contra he
  obtain ⟨n,hn⟩ := Scaling.separated hπ (Coefficient.closure_injective _) he
  obtain ⟨d,hd,t,ht⟩ := denominator v hπ n
  obtain ⟨b,z,hz,hx⟩ := C.congruence x a ha d hd
  have hs (σ : decomp w) : Scaling.Near π n (C.i (actOn σ.val x)) (C.i (numbers K b)) := by
    have eq (r : OK K) : actOn σ.val (numbers K r) = numbers K r :=
      (actOn σ.val).commutes _
    refine ⟨_,(isIntegral_algebraMap (x := t)).mul (C.stable hw σ _ hz),?_⟩
    have h := congrArg (actOn σ.val) hx
    rw [map_sub,map_mul,eq,eq] at h
    rw [← map_sub,h,map_mul,C.on_numbers,ht,map_mul,map_pow,mul_assoc]
  exact hn ((hs g).common (hs 1))
end Chart
end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.ImageOfLocalRestriction
section



/-! # The image of local restriction is the full stabilizer of the prime -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

open Polynomial IntermediateField
open scoped Classical

namespace Chart
variable (C : Chart v w)

theorem fixed_by_stabilizer (hw : Above w v) (g : decomp w) (x : AlgebraicClosure K)
    (hx : ∀ α, actOn (C.ρ α) x = x) : actOn g.val x = x := by
  have aux (y : AlgebraicClosure K) (hy : ∀ α, actOn (C.ρ α) y = y)
      (hi : IsIntegral (O v) (C.i y)) : actOn g.val y = y := by
    obtain ⟨a,ha⟩ := fixed_integer (C.i y) hi (fun α ↦ by rw [C.ρ_apply,hy])
    exact C.acts_trivially hw g y a ha
  rcases closure_total (O v) (C.i x) with h|h
  · exact aux x hx h
  rw [← map_inv₀] at h
  simpa only [map_inv₀,_root_.inv_inj] using aux x⁻¹ (fun α ↦ by rw [map_inv₀,hx]) h

theorem full (hw : Above w v) : C.ρ.range = decomp w := by
  haveI : T2Space (GK K) := inferInstanceAs
    (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have hc : IsClosed (C.ρ.range : Set (GK K)) := (isCompact_range C.cont).isClosed
  have e : (IntermediateField.fixedField C.ρ.range).fixingSubgroup = C.ρ.range :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨C.ρ.range,hc⟩
  apply le_antisymm C.le_stabilizer
  intro g hg
  rw [← e]
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦
    C.fixed_by_stabilizer hw ⟨g,hg⟩ x ?_
  intro α
  exact (IntermediateField.mem_fixedField_iff _ _).mp hx _ ⟨α,rfl⟩
end Chart
end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.LocalGaloisEquivalence
section


/-! # The topological Galois group of a completion at any prescribed prolongation -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

open Polynomial IntermediateField
open scoped Classical

namespace Chart

def onto (C : Chart v w) (hw : Above w v) : Loc v ≃ₜ* decomp w := by
  haveI : T2Space (GK K) := inferInstanceAs
    (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  let f := C.ρ.codRestrict (decomp w) (fun α ↦ (C.action α).property)
  have hf : Function.Bijective f := by
    refine ⟨fun α β h ↦ C.faithful (congrArg Subtype.val h),?_⟩
    intro g
    obtain ⟨α,hα⟩ := (show g.val ∈ C.ρ.range by rw [C.full hw]; exact g.property)
    exact ⟨α,Subtype.ext hα⟩
  let e := MulEquiv.ofBijective f hf
  have hc : Continuous e := C.cont.subtype_mk _
  exact {e, e.toEquiv.toHomeomorphOfContinuousClosed hc hc.isClosedMap with}

theorem compatibility (C : Chart v w) (hw : Above w v) (α : Loc v) (x : AlgebraicClosure K) :
    α (C.i x) = C.i (actOn (C.onto hw α).val x) := C.ρ_apply α x

end Chart
end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.ProlongedResidueFractions
section


/-! # Approximating the residue of any integral element over the completion -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

open Chart
open scoped Classical

namespace Chart
variable (C : Chart v w)

theorem fraction_mod (hw : Above w v) {π : O v} (hπ : Irreducible π) (x : D v) :
    ∃ (a b : AInt K) (t : D v), b ∉ w ∧
      x * onInt C.i b = onInt C.i a + algebraMap (O v) (D v) π * t := by
  obtain ⟨y,z,hz,he⟩ := C.approximate hπ 1 (x := x.val) x.property
  rw [pow_one] at he
  have hi : IsIntegral (O v) (C.i y) := by
    have ht := IsIntegral.sub (show IsIntegral (O v) x.val from x.property)
      ((isIntegral_algebraMap (x := π)).mul hz)
    rwa [← he,sub_sub_cancel] at ht
  obtain ⟨a,b,hb,h⟩ := (C.integral_iff hw y).mp hi
  rw [one_mul] at h
  refine ⟨a,b,⟨z,hz⟩ * onInt C.i b,hb,?_⟩
  apply Subtype.ext
  change x.val * C.i b.val = C.i a.val + algebraMap (O v) (Ω v) π * (z * C.i b.val)
  rw [← h,map_mul,← mul_assoc,← add_mul, add_comm,← he, sub_add_cancel]

theorem reduction_eq (a b : AInt K) :
    residue (D v) (onInt C.i a) = residue (D v) (onInt C.i b) ↔
    Ideal.Quotient.mk w a = Ideal.Quotient.mk w b := by
  rw [← sub_eq_zero,← map_sub,← map_sub,residue_eq_zero_iff,C.place,Ideal.Quotient.eq]

end Chart
end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.ActionOnCompletedResidues
section


/-! # The power action on residues and its detection on global integers -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

open Chart
open scoped Classical

abbrev ValRing (R : Type u) [CommRing R] [IsDomain R] :=
  integralClosure R (Coefficient.Closure R)

abbrev LocalGroup (R : Type u) [CommRing R] [IsDomain R] :=
  Coefficient.Closure R ≃ₐ[FractionRing R] Coefficient.Closure R

section
variable {R : Type u} [CommRing R] [IsDomain R]

def integralAction (α : LocalGroup R) : ValRing R →+* ValRing R :=
  ((α.restrictScalars R).toAlgHom.comp (ValRing R).val).toRingHom.codRestrict (ValRing R)
    (fun z ↦ IsIntegral.map (α.restrictScalars R) z.property)

theorem over_ring (α : LocalGroup R) (a : R) :
    integralAction α (algebraMap R (ValRing R) a) = algebraMap R (ValRing R) a :=
  Subtype.ext ((α.restrictScalars R).commutes a)

def ResiduePower (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] (α : LocalGroup R) (n : ℕ) : Prop :=
  letI := integral_local R (ValRing R)
  ∀ x : ValRing R, residue (ValRing R) (integralAction α x) = residue (ValRing R) x ^ n

end

abbrev PowerAt (v : Place K) (α : Loc v) (n : ℕ) : Prop :=
  ResiduePower (O v) α n

theorem fractions_detect_power {A B F : Type u} [CommRing A] [CommRing B] [Field F]
    (i : A →+* B) (r : B →+* F) (α : B →+* B) {π : B} (hπ : r π = 0) (hfix : α π = π)
    (P : A → Prop) (hb : ∀ b, P b → r (i b) ≠ 0)
    (hs : ∀ x : B, ∃ (a b : A) (t : B), P b ∧ x * i b = i a + π * t)
    (n : ℕ) (h : ∀ a, r (α (i a)) = r (i a) ^ n) (x : B) :
    r (α x) = r x ^ n := by
  obtain ⟨a,b,t,hb',he⟩ := hs x
  apply mul_right_cancel₀ (pow_ne_zero n (hb b hb'))
  rw [← mul_pow,← map_mul,he,map_add,map_mul,hπ,zero_mul,add_zero,← h a,← h b,
    ← map_mul,← map_mul,he,map_add,map_mul,hfix,map_add,map_mul,hπ,zero_mul,add_zero]

theorem powers_read_on_subring {A B F F₀ : Type u} [CommRing A] [CommRing B] [Field F]
    [CommRing F₀] (i : A →+* B) (r : B →+* F) (s : A →+* F₀) (α : B →+* B) (σ : A → A)
    (hi : ∀ a, α (i a) = i (σ a)) (he : ∀ a b, r (i a) = r (i b) ↔ s a = s b)
    {π : B} (hπ : r π = 0) (hfix : α π = π)
    (P : A → Prop) (hb : ∀ b, P b → r (i b) ≠ 0)
    (hs : ∀ x : B, ∃ (a b : A) (t : B), P b ∧ x * i b = i a + π * t)
    (n : ℕ) :
    (∀ x, r (α x) = r x ^ n) ↔ ∀ a, s (σ a) = s a ^ n := by
  have hr (a) : r (α (i a)) = r (i a)^n ↔ s (σ a) = s a ^ n := by
    rw [hi,← map_pow,← map_pow,he,map_pow]
  exact ⟨fun h a ↦ (hr a).mp (h _),fun h ↦
    fractions_detect_power i r α hπ hfix P hb hs n (fun a ↦ (hr a).mpr (h a))⟩

namespace Chart
variable (C : Chart v w)

theorem on_integers (hw : Above w v) (α : Loc v) (a : AInt K) :
    integralAction α (onInt C.i a) = onInt C.i (applyInt (C.onto hw α).val a) :=
  Subtype.ext (C.compatibility hw α a.val)

theorem power_test (hw : Above w v) (α : Loc v) (n : ℕ) :
    PowerAt v α n ↔ ∀ a : AInt K,
      Ideal.Quotient.mk w (applyInt (C.onto hw α).val a) = Ideal.Quotient.mk w a ^ n := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (O v)
  have hp : residue (D v) (algebraMap (O v) (D v) π) = 0 := by
    apply (residue_eq_zero_iff _).mpr
    change π ∈ (maximalIdeal (D v)).comap (algebraMap (O v) (D v))
    rw [under,hπ.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hn (b : AInt K) (hb : b ∉ w) : residue (D v) (onInt C.i b) ≠ 0 :=
    fun he ↦ hb ((C.place b).mp ((residue_eq_zero_iff _).mp he))
  exact powers_read_on_subring (onInt C.i) (residue (D v)) (Ideal.Quotient.mk w)
    (integralAction α) (applyInt (C.onto hw α).val) (C.on_integers hw α) C.reduction_eq
    hp (over_ring α π) (fun b ↦ b ∉ w) hn (C.fraction_mod hw hπ) n
end Chart
end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.FrobeniusAtCompletion
section



/-! # Agreement of the arithmetic Frobenius and inertia conditions at a chosen prolongation -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

open Chart
open scoped Classical

namespace Chart
variable (C : Chart v w) (hw : Above w v)

theorem inertia_iff (α : Loc v) :
    PowerAt v α 1 ↔ InertiaAt w (C.onto hw α).val := by
  rw [C.power_test hw,inert_eq]
  simp only [pow_one]

theorem frobenius_iff (α : Loc v) :
    PowerAt v α (Primes.norm v) ↔ IsFrobenius w v (C.onto hw α).val := by
  rw [C.power_test hw]
  refine ⟨fun h ↦ ⟨hw,?_⟩,fun h ↦ frob_red h⟩
  intro a
  have he := h a
  rw [← map_pow,Ideal.Quotient.eq] at he
  exact ⟨_,he,rfl⟩

theorem inertia_back (g : decomp w) :
    PowerAt v ((C.onto hw).symm g) 1 ↔ InertiaAt w g.val := by
  rw [C.inertia_iff, ContinuousMulEquiv.apply_symm_apply]

theorem frobenius_back (g : decomp w) :
    PowerAt v ((C.onto hw).symm g) (Primes.norm v) ↔ IsFrobenius w v g.val := by
  rw [C.frobenius_iff,ContinuousMulEquiv.apply_symm_apply]
end Chart
end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end
