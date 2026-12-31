import Positive.BaseInclusionInCompletions
import CoreBatch10278
import CoreBatch00738
import BUFM.RootPlace
import CoreBatch10405
import CoreBatch10004
import CoreBatch10399
import CoreBatch10293
import CoreBatch10364
import CoreBatch10380
import CoreBatch10041
import CoreBatch10270
import CoreBatch10021


-- Positive.FiniteMapsOfLocalRings
section





/-! # Finiteness over the smaller completion -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open SinglePlace.Induction AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 270000
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {t : Place L} {w : RootIdeal K}

namespace Tower
open Coefficient
variable (ht : Reduction.below K t = v)

theorem finite_integers (ht : Reduction.below K t = v) : (Split.onO ht).Finite := by
  let p := Primes.below t
  haveI : Fact p.Prime := ⟨RationalSet.prime t⟩
  haveI : CharP (ResidueField (O t)) p := residue_char t rfl
  have hp : (p : OK K) ∈ (Reduction.below K t).val :=
    Reduction.below_p t ((not_iff_not.mp Primes.below_ne).mp (show Primes.below t = p from rfl))
  rw [ht] at hp
  haveI := residue_char v ((not_iff_not.mp Primes.below_ne).mpr hp)
  let κ := (Coefficient.canonical p (O v)).exists.choose
  let B : Curves.Valuation.{u} p := ⟨O t⟩
  haveI : CharZero B.D := char_zero t
  exact RingHom.Finite.of_comp_finite (f := κ)
    (finite_scalar_map (V := B) ((Split.onO ht).comp κ))

theorem finite_extension : (embed ht).Finite := by
  let R := O v
  let S := O t
  letI := (embed ht).toAlgebra
  letI := (Split.onO ht).toAlgebra
  haveI : IsScalarTower R (FractionRing R) (FractionRing S) :=
    IsScalarTower.of_algebraMap_eq (R:=R) (S:=FractionRing R) (A:=FractionRing S)
      fun x ↦ (on_integral ht x).symm
  haveI : Module.Finite R S := finite_integers ht
  haveI := isAlgebraic_of_isFractionRing (R:=R) (S:=S) (FractionRing R) (FractionRing S)
  haveI : IsIntegralClosure S R (FractionRing S) := IsIntegralClosure.of_isIntegrallyClosed _ _ _
  haveI : IsLocalization (Algebra.algebraMapSubmonoid S (nonZeroDivisors R))
      (FractionRing S) := IsIntegralClosure.isLocalization R (FractionRing R) _ _
  exact Module.Finite_of_isLocalization R S (FractionRing R) (FractionRing S) (nonZeroDivisors R)

end Tower
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.ExtendingTheChosenPrime
section




/-! # The automorphism comparing two local embeddings belongs to the chosen decomposition group -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open SinglePlace.Induction AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 270000
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {t : Place L} {w : RootIdeal K}

namespace Tower
variable {P : FieldView K L} (C : Chart v w) (C' : Chart t (P.transfer w))
    (ht : Reduction.below K t = v) (a : Ω v ≃+* Ω t)

include ht in
theorem stabilizes (ha : ∀ y, a (algebraMap (FractionRing (O v)) (Ω v) y) =
      algebraMap (FractionRing (O t)) (Ω t) (embed ht y))
    (g : GK K) (he : ∀ z, a (C.i z) = C'.i (P.e (actOn g z))) : g ∈ decomp w := by
  have hm : (algebraMap (O t) (Ω t)).comp (Split.onO ht) =
      a.toRingHom.comp (algebraMap (O v) (Ω v)) := by
    apply RingHom.ext
    intro b
    change algebraMap (FractionRing (O t)) (Ω t) (into (O t) (Split.onO ht b)) =
      a (algebraMap (FractionRing (O v)) (Ω v) (into (O v) b))
    rw [ha,on_integral]
  intro x
  have h := in_prime_iff (Split.onO ht) a.toRingHom hm (onInt C.i x)
    (onInt C'.i (P.integers (applyInt g x))) (he x.val)
  exact (P.transfer_iff (w:=w) (applyInt g x)).symm.trans
    ((C'.place _).symm.trans (h.trans (C.place _)))

end Tower
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.AlignedLocalClosures
section





/-! # Extending the completed field map with the specified action on all global algebraic numbers -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open SinglePlace.Induction AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 270000
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {t : Place L} {w : RootIdeal K}

namespace Tower
variable {P : FieldView K L} (C : Chart v w) (C' : Chart t (P.transfer w))
    (ht : Reduction.below K t = v)

def Extends (ht : Reduction.below K t = v) (a : Ω v ≃+* Ω t) : Prop :=
  ∀ y, a (algebraMap (FractionRing (O v)) (Ω v) y) =
    algebraMap (FractionRing (O t)) (Ω t) (embed ht y)

theorem aligned (hw : Above w v) :
    ∃ a : Ω v ≃+* Ω t, Extends ht a ∧ ∀ z, a (C.i z) = C'.i (P.e z) := by
  obtain ⟨a,ha⟩ := extend (embed ht) (finite_extension ht)
  have hb (x : K) :
      a (C.i (algebraMap K (AlgebraicClosure K) x)) =
        C'.i (P.e (algebraMap K (AlgebraicClosure K) x)) := by
    rw [C.onK,P.e.commutes]
    change a (ground v x) = C'.i (algebraMap L (AlgebraicClosure L) (algebraMap K L x))
    rw [C'.onK]
    exact (ha _).trans (congrArg (algebraMap (FractionRing (O t)) (Ω t))
      (DFunLike.congr_fun (commutes ht) x))
  obtain ⟨g,hg⟩ := compare C.i (C'.i.comp P.e.toRingEquiv.toRingHom) a.toRingHom hb
  let s : decomp w := ⟨g,stabilizes C C' ht a ha g hg⟩
  let σ := (C.onto hw).symm s
  have hs (z) : σ (C.i z) = C.i (g z) := by
    have h := C.compatibility hw σ z
    rw [show C.onto hw σ = s from (C.onto hw).apply_symm_apply s] at h
    exact h
  refine ⟨σ.symm.toRingEquiv.trans a,?_,?_⟩
  · intro y
    change a (σ.symm (algebraMap (FractionRing (O v)) (Ω v) y)) = _
    rw [σ.symm.commutes,ha]
  intro z
  obtain ⟨y,rfl⟩ := g.surjective z
  change a (σ.symm (C.i (g y))) = _
  rw [← hs,σ.symm_apply_apply]
  exact hg y

end Tower
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.RestrictionAtAlignedPlaces
section



/-! # The square of the absolute local groups and the two specified decomposition groups -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open SinglePlace.Induction AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 270000
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {t : Place L} {w : RootIdeal K}

namespace Tower
variable (P : FieldView K L) (C : Chart v w) (C' : Chart t (P.transfer w))

theorem square (hw : Above w v) (hw' : Above (P.transfer w) t) (ht : Reduction.below K t = v) :
    letI := (embed ht).toAlgebra
    ∃ J : FieldView (FractionRing (O v)) (FractionRing (O t)),
      ∀ y : Loc t, C.onto hw (J.emb y) = restrict P w (C'.onto hw' y) := by
  obtain ⟨a,ha,he⟩ := aligned C C' ht hw
  letI := (embed ht).toAlgebra
  let J : FieldView (FractionRing (O v)) (FractionRing (O t)) :=
    ⟨{a with commutes' := ha}⟩
  refine ⟨J,?_⟩
  intro y
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  apply C.i.injective
  change C.i (actOn (C.onto hw (J.emb y)).val x) =
    C.i (actOn (P.emb (C'.onto hw' y).val) x)
  rw [← C.compatibility]
  apply a.injective
  have hj : a (actOn (J.emb y) (C.i x)) = y (a (C.i x)) := J.compat y (C.i x)
  exact hj.trans (by rw [he,C'.compatibility,he,P.compat])

end Tower
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.ArtinPowersAtRelatedPlaces
section



/-! # Local degree powers at related primes and the associated restriction index -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open SinglePlace.Induction AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 270000
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {t : Place L} {w : RootIdeal K}

namespace LocalSymbols
open Tower
variable {A : LocalSymbols.{u}} (H : A.NormLaw)
    (P : FieldView K L) (C : Chart v w) (C' : Chart t (P.transfer w))

include H in
theorem NormLaw.at_related (hw : Above w v) (hw' : Above (P.transfer w) t)
    (ht : Reduction.below K t = v) (x : (panel v).Fˣ) :
    restriction P w ((A.localMap (O t)).atPrime C' hw' (CMNorm.up ht x)) =
      (A.localMap (O v)).atPrime C hw x ^ (restrict P w).range.index := by
  letI := (Tower.embed ht).toAlgebra
  letI : IsTopologicalGroup (GK (FractionRing (O v))) := top_group
  letI : IsTopologicalGroup (GK (FractionRing (O t))) := top_group
  obtain ⟨J,hJ⟩ := Tower.square P C C' hw hw' ht
  have hn := H (Split.onO ht) (Tower.embed ht) (Tower.finite_extension ht) (Tower.on_integral ht) J x
  have hu : Units.map (Tower.embed ht).toMonoidHom x = CMNorm.up ht x :=
    Units.ext (Tower.at_units ht x).symm
  rw [hu,← absolute_index J] at hn
  exact powers_in_square J.emb (restrict P w) (C'.onto hw') (C.onto hw) hJ
    J.continuous (restrict_continuous P w) _ _ hn

theorem NormLaw.base (H : A.NormLaw) : A.family.BaseNorm := by
  intro K L _ _ _ _ _ P v w hw x
  exact H.at_related P (chart_exists hw).some (chart_exists (P.transfer_above hw).choose_spec).some
    hw (P.transfer_above hw).choose_spec (Split.is_over hw P) x

end LocalSymbols
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.TheFullRangeOfRestrictionAtAnInducedProlongation
section



/-! # The full range at the induced place of a finite extension -/
noncomputable section
namespace BUFM.PositiveBG.Completions
open Module Reduction Primes Induction PadicInt
open RationalSet PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 370000
variable {L A : Type u} [Field L] [NumberField L] [Field A] [NumberField A]
    [Algebra L A] {v : Place L} {w : RootIdeal L} {t : Place A}
    {C : Chart v w} {R : FieldView L A}

theorem local_range (R : FieldView L A) (C : Chart v w)
    (hw : Above w v) (ht : Reduction.below L t = v) (ht' : Above (R.transfer w) t) :
    letI := (Tower.embed ht).toAlgebra
    ∃ J : FieldView (FractionRing (O v)) (FractionRing (O t)),
      J.emb.range = R.emb.range.comap C.ρ := by
  letI := (Tower.embed ht).toAlgebra
  obtain ⟨D⟩ := chart_exists ht'
  obtain ⟨J,hJ⟩ := Tower.square R C D hw ht' ht
  refine ⟨J,?_⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨(D.onto ht' y).val,congrArg Subtype.val (hJ y).symm⟩
  · rintro ⟨g,hg⟩
    have hd : g ∈ decomp (R.transfer w) :=
      R.stabilizes.mp (hg.symm ▸ (C.onto hw x).property)
    obtain ⟨y,hy⟩ := (D.onto ht').surjective ⟨g,hd⟩
    refine ⟨y,(C.onto hw).injective ?_⟩
    rw [hJ,hy]
    exact Subtype.ext hg

end BUFM.PositiveBG.Completions

end
end


-- Positive.TheCompletedFieldIsTheCompositeWithTheGlobalExtension
section


/-! # The completed field is exactly the composite with the ground completion -/
noncomputable section
namespace BUFM.PositiveBG.Completions
open Module Reduction Primes Induction PadicInt
open RationalSet PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 370000
variable {L A : Type u} [Field L] [NumberField L] [Field A] [NumberField A]
    [Algebra L A] {v : Place L} {w : RootIdeal L} {t : Place A}
    {C : Chart v w} {R : FieldView L A}

theorem completion_equiv (R : FieldView L A) (C : Chart v w)
    (hw : Above w v) (ht : Reduction.below L t = v) (ht' : Above (R.transfer w) t) :
    letI := (Tower.embed ht).toAlgebra
    Nonempty (FractionRing (O t) ≃ₐ[FractionRing (O v)] compositeAt C R) := by
  letI := (Tower.embed ht).toAlgebra
  obtain ⟨J,hJ⟩ := local_range R C hw ht ht'
  rw [J.range_eq,← fixing_composite hw C R] at hJ
  have he : J.subfield.fieldRange = compositeAt C R := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup J.subfield.fieldRange,hJ,
      InfiniteGalois.fixedField_fixingSubgroup]
  have e : FractionRing (O t) ≃ₐ[FractionRing (O v)] J.subfield.fieldRange :=
    AlgEquiv.ofInjectiveField J.subfield
  exact ⟨e.trans (IntermediateField.equivOfEq he)⟩

end BUFM.PositiveBG.Completions

end
end


-- Positive.FiniteGaloisExtensionsOfTheAdicCompletion
section


/-! # Finite Galois extensions of the completed base field -/
noncomputable section
namespace BUFM.PositiveBG.Completions
open Module Reduction Primes Induction PadicInt
open RationalSet PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 370000
variable {L A : Type u} [Field L] [NumberField L] [Field A] [NumberField A]
    [Algebra L A] {v : Place L} {w : RootIdeal L} {t : Place A}
    {C : Chart v w} {R : FieldView L A}

open SinglePlace.Induction FiniteUnits Avoidance

structure LocalExtension (k : Type u) [Field k] where
  E : Type u
  [field : Field E]
  [ground : Algebra k E]
  [finite : FiniteDimensional k E]
  [normal : IsGalois k E]

attribute [instance] LocalExtension.field LocalExtension.ground LocalExtension.finite LocalExtension.normal

namespace LocalExtension
variable {k k' E : Type u} [Field k] [Field k'] [Field E]
    [Algebra k E] [FiniteDimensional k E] [IsGalois k E]

def change (e : k ≃+* k') (E : Type u) [Field E] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E] : LocalExtension k' :=
  letI := e.toRingHom.toAlgebra
  letI := ((algebraMap k E).comp e.symm.toRingHom).toAlgebra
  haveI : IsScalarTower k k' E :=
    IsScalarTower.of_algebraMap_eq fun x ↦ congrArg (algebraMap k E) (e.symm_apply_apply x).symm
  { E := E
    finite := Module.Finite.of_restrictScalars_finite k k' E
    normal := IsGalois.tower_top_of_isGalois k k' E }

theorem change_scalar (e : k ≃+* k') (x : k) :
    algebraMap k' (change e E).E (e x) = algebraMap k E x :=
  congrArg (algebraMap k E) (e.symm_apply_apply x)

end LocalExtension

end BUFM.PositiveBG.Completions

end
end


-- Positive.IntegralCoordinatesAtAGoodReductionOfThePencil
section





/-! # A good parameter lifts to the absolute local ring with discriminant invertible -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace GoodFibre
open LinePaths.GeometricLine.Orbits IsLocalRing
open GoodPencil OpenLine
variable {A K R : Type u} [CommRing A] [Field K] [NumberField K] [CommRing R]
    [Algebra (AInt K) R] {v : Place K} {w : RootIdeal K} [w.IsPrime]
    [IsLocalization.AtPrime R w] {m p : ℕ} {t : K}

def inclusion (K R : Type u) [Field K] [CommRing R] [Algebra (AInt K) R] : OK K →+* R :=
  (algebraMap (AInt K) R).comp (PlaceRing.Split.basic K (AlgebraicClosure K))

omit [NumberField K] in
theorem local_unit (R : Type u) [CommRing R] [Algebra (AInt K) R] [IsLocalization.AtPrime R w]
    (hw : Above w v) {x : OK K} (hx : x ∉ v.val) : IsUnit (inclusion K R x) := by
  apply (IsLocalization.AtPrime.isUnit_to_map_iff R w _).mpr
  exact fun h ↦ hx ((hw.2 x).mpr ⟨_,h,rfl⟩)

variable [Algebra R (AlgebraicClosure K)] [IsScalarTower (AInt K) R (AlgebraicClosure K)]

omit [NumberField K] in
theorem local_value (x : OK K) :
    algebraMap R (AlgebraicClosure K) (inclusion K R x) =
      algebraMap K (AlgebraicClosure K) x.val := by
  rw [inclusion,RingHom.comp_apply,← IsScalarTower.algebraMap_apply]
  rfl

omit [NumberField K] in
theorem parameter_lift (R : Type u) [CommRing R] [Algebra (AInt K) R] [IsLocalization.AtPrime R w]
    [Algebra R (AlgebraicClosure K)] [IsScalarTower (AInt K) R (AlgebraicClosure K)]
    (hw : Above w v) (r : ReductionAt v t m) :
    ∃ z : R, algebraMap R (AlgebraicClosure K) z = algebraMap K (AlgebraicClosure K) t ∧
      IsUnit (z^m-1) := by
  have h := local_unit R hw r.integral
  obtain ⟨d,hd⟩ := h.exists_right_inv
  let z := inclusion K R r.a * d
  have he : z * inclusion K R r.b = inclusion K R r.a := by
    unfold z
    rw [mul_assoc,mul_comm d,hd,mul_one]
  refine ⟨z,?_,?_⟩
  · apply (h.map (algebraMap R (AlgebraicClosure K))).mul_left_inj.mp
    rw [← map_mul,he,local_value,local_value,← map_mul]
    exact congrArg (algebraMap K (AlgebraicClosure K)) r.represents.symm
  · apply isUnit_of_mul_isUnit_left (y:=(inclusion K R r.b)^m)
    rw [sub_mul,← mul_pow,he,one_mul,← map_pow,← map_pow,← map_sub]
    exact local_unit R hw r.smooth


end GoodFibre
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheIntegralBaseMapOfAPointAboveASmoothParameter
section


/-! # Factoring the point on the base through the localized integers -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace GoodFibre
open LinePaths.GeometricLine.Orbits IsLocalRing
open GoodPencil OpenLine
variable {A K R : Type u} [CommRing A] [Field K] [CommRing R]
    [Algebra (AInt K) R] {v : Place K} {w : RootIdeal K} [w.IsPrime]
    [IsLocalization.AtPrime R w] {m p : ℕ} {t : K}
variable {V : Type u} [CommRing V] [Algebra (OpenLine.Base A m p) V]
    {i : A →+* OK K} {α : V →+* AlgebraicClosure K}

theorem lift_base (R : Type u) [CommRing R] [Algebra (AInt K) R] [IsLocalization.AtPrime R w]
    [Algebra R (AlgebraicClosure K)] [IsScalarTower (AInt K) R (AlgebraicClosure K)]
    (hw : Above w v) (r : ReductionAt v t m) (hp : v ∉ atPrime K p)
    (ha : Over (atConstants i) (algebraMap K (AlgebraicClosure K) t) α m p) :
    ∃ f : OpenLine.Base A m p →+* R, α.comp (algebraMap _ _) =
      (algebraMap R (AlgebraicClosure K)).comp f := by
  obtain ⟨z,hz,hu⟩ := parameter_lift R hw r
  let j := (inclusion K R).comp i
  let ψ := Polynomial.eval₂RingHom j z
  have hx : ψ X = z := by simp [ψ]
  have hc : ∀ a, ψ (C a) = inclusion K R (i a) := by intro a; simp [ψ,j]
  have hd : IsUnit (ψ (denominator A m p)) := by
    rw [denominator,map_mul,map_natCast,Nat.cast_mul,map_sub,map_one,map_pow,hx]
    apply IsUnit.mul _ hu
    simpa only [map_natCast] using (local_unit R hw (x:=(m:OK K)) r.good).mul
      (local_unit R hw (x:=(p:OK K)) hp)
  refine ⟨IsLocalization.Away.lift _ hd,?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator A m p))
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply,IsLocalization.Away.lift_eq,hc,local_value]
    exact ha.scalar a
  · simp only [RingHom.comp_apply,IsLocalization.Away.lift_eq,hx,hz]
    exact ha.parameter_value


end GoodFibre
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TrivialityOfInertiaOnTheMarkedFibreOfAnIntegralTorsor
section


/-! # Every good section of a marked finite étale torsor is unramified -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace GoodFibre
open LinePaths.GeometricLine.Orbits IsLocalRing
open GoodPencil OpenLine
open scoped nonZeroDivisors
variable {A K G : Type u} [CommRing A] [Field K] [NumberField K] [Group G] [Finite G]
    {v : Place K} {w : RootIdeal K} {m p : ℕ} {t : K}
    {i : A →+* OK K} {U : Torsor A m p G} {s : GK K →* G} {g : GK K}

theorem unramified (hm : U.marked i t s)
    (r : ReductionAt v t m) (hp : v ∉ atPrime K p)
    (hw : Above w v) (hg : InertiaAt w g) : s g = 1 := by
  letI : w.IsPrime := hw.1
  let R := Localization.AtPrime w
  let B := OpenLine.Base A m p
  let E := AlgebraicClosure K
  letI := absolute_fractions K
  letI := absolute_normal K
  letI := isIntegrallyClosed_of_isLocalization R w.primeCompl w.primeCompl_le_nonZeroDivisors
  letI := IsLocalization.localizationAlgebraOfSubmonoidLe R E w.primeCompl
    (nonZeroDivisors (AInt K)) w.primeCompl_le_nonZeroDivisors
  letI := IsLocalization.localization_isScalarTower_of_submonoid_le R E w.primeCompl
    (nonZeroDivisors (AInt K)) w.primeCompl_le_nonZeroDivisors
  letI := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization w.primeCompl R E
  obtain ⟨α,hα,he⟩ := hm
  obtain ⟨f,hf⟩ := lift_base R hw r hp hα
  letI := f.toAlgebra
  letI := (α.comp (algebraMap B U.V)).toAlgebra
  letI : IsScalarTower B R E := IsScalarTower.of_algebraMap_eq' hf
  let x : U.V →ₐ[B] E := { α with commutes' := fun _ ↦ rfl }
  have hx := fixed_over R hg x (x.comp (U.r (s g))) (he g)
  apply (U.regular.bijective x).injective
  change x.comp (U.r (s g)) = x.comp (U.r 1)
  rw [← hx,map_one]
  rfl


end GoodFibre
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.CartesianTuplesOnTheGeometricFibreOfAFiniteEtaleModel
section


/-! # Empty powers and changes of coordinates on the geometric fibre -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Frames
open LinePaths.GeometricLine.Orbits
variable {B V A E G I : Type u} [CommRing B] [CommRing V] [CommRing A] [Algebra B V]
    [Algebra B A] [Field E] [Algebra B E] [Group G]


def power (B V E I : Type u) [CommRing B] [CommRing V] [Field E] [Algebra B V] [Algebra B E] :
    Prop :=
  ∃ (A : Type u) (_ : CommRing A) (_ : Algebra B A)
    (_ : Module.Finite B A) (_ : Module.Flat B A) (_ : Algebra.Etale B A)
    (s : I → (V →ₐ[B] A)), Function.Bijective fun x : A →ₐ[B] E ↦ fun i ↦ x.comp (s i)

theorem power.reindex {J : Type u} (e : I ≃ J) (h : power B V E I) : power B V E J := by
  obtain ⟨A,r,a,f,l,t,s,hs⟩ := h
  refine ⟨A,r,a,f,l,t,fun i ↦ s (e.symm i),?_,?_⟩
  · intro x y hi
    apply hs.1
    funext i
    simpa only [e.symm_apply_apply] using congrFun hi (e i)
  · intro y
    obtain ⟨x,hx⟩ := hs.2 (fun i ↦ y (e i))
    refine ⟨x,?_⟩
    funext i
    simpa only [e.apply_symm_apply] using congrFun hx (e.symm i)

theorem power.empty (B V E : Type u) [CommRing B] [CommRing V] [Field E] [Algebra B V]
    [Algebra B E] : power B V E PEmpty.{u+1} := by
  letI : IsLocalization.Away (1 : B) B :=
    IsLocalization.away_of_isUnit_of_bijective B isUnit_one ⟨fun _ _ h ↦ h,fun x ↦ ⟨x,rfl⟩⟩
  letI : Algebra.Etale B B := Algebra.Etale.of_isLocalization_Away (1:B)
  refine ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    PEmpty.elim,fun x y _ ↦ Subsingleton.elim _ _,?_⟩
  exact fun f ↦ ⟨Algebra.ofId B E,funext (fun x ↦ x.elim)⟩


end Frames
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheSummandCutOutByAnIdempotentIsStillFiniteFlatEtale
section


/-! # Localization at an idempotent is a finite quotient and preserves the hypotheses -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Frames
open LinePaths.GeometricLine.Orbits
variable {B V A E G I : Type u} [CommRing B] [CommRing V] [CommRing A] [Algebra B V]
    [Algebra B A] [Field E] [Algebra B E] [Group G]
variable {D : Type u} [CommRing D] [Algebra A D] [Algebra B D] [IsScalarTower B A D]
    {d : A} [IsLocalization.Away d D]

omit [Algebra B D] [IsScalarTower B A D] in
theorem idempotent_one (D : Type u) [CommRing D] [Algebra A D] [IsLocalization.Away d D]
    (hd : IsIdempotentElem d) : algebraMap A D d = 1 := by
  apply (IsLocalization.Away.algebraMap_isUnit (S:=D) d).mul_left_cancel
  rw [mul_one]
  exact hd.map (algebraMap A D)

omit [Algebra B D] [IsScalarTower B A D] in
theorem summand_surj (D : Type u) [CommRing D] [Algebra A D] [IsLocalization.Away d D]
    (hd : IsIdempotentElem d) : Function.Surjective (algebraMap A D) := by
  intro y
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj d y
  rw [idempotent_one D hd,one_pow,mul_one] at ha
  exact ⟨a,ha.symm⟩

theorem summand_finite [Module.Finite B A] [Module.Flat B A] [Algebra.Etale B A]
    (hd : IsIdempotentElem d) :
    Module.Finite B D ∧ Module.Flat B D ∧ Algebra.Etale B D := by
  letI := IsLocalization.flat D (Submonoid.powers d)
  letI : Algebra.Etale A D := Algebra.Etale.of_isLocalization_Away d
  exact ⟨Module.Finite.of_surjective (IsScalarTower.toAlgHom B A D).toLinearMap
    (summand_surj D hd),Module.Flat.trans B A D,Algebra.Etale.comp B A D⟩


end Frames
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheGeometricPointsOfAnIdempotentSummandByRestriction
section


/-! # The points are precisely the homomorphisms taking the idempotent to one -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Frames
open LinePaths.GeometricLine.Orbits
variable {B V A E G I : Type u} [CommRing B] [CommRing V] [CommRing A] [Algebra B V]
    [Algebra B A] [Field E] [Algebra B E] [Group G]
variable {D : Type u} [CommRing D] [Algebra A D] [Algebra B D] [IsScalarTower B A D]
    {d : A} [IsLocalization.Away d D]

theorem summand_points (hd : IsIdempotentElem d) :
    Function.Injective (fun x : D →ₐ[B] E ↦ x.comp (IsScalarTower.toAlgHom B A D)) ∧
    ∀ y : A →ₐ[B] E, (∃ x : D →ₐ[B] E, x.comp (IsScalarTower.toAlgHom B A D) = y) ↔ y d = 1 := by
  constructor
  · intro x y he
    apply AlgHom.ext
    intro b
    obtain ⟨a,rfl⟩ := summand_surj D hd b
    exact DFunLike.congr_fun he a
  intro y
  constructor
  · rintro ⟨x,rfl⟩
    rw [AlgHom.comp_apply,IsScalarTower.toAlgHom_apply,idempotent_one D hd,map_one]
  · intro hy
    have hu : IsUnit (y.toRingHom d) := hy.symm ▸ isUnit_one
    let f : D →+* E := IsLocalization.Away.lift d hu
    have hf : ∀ a, f (algebraMap A D a) = y a := IsLocalization.Away.lift_eq _ hu
    have hfb : ∀ b, f (algebraMap B D b) = algebraMap B E b := by
      intro b
      rw [IsScalarTower.algebraMap_apply B A D,hf,y.commutes]
    exact ⟨⟨f,hfb⟩,AlgHom.ext hf⟩


end Frames
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.RealizingExactlyALabelledFamilyOnAnIntegralSummand
section


/-! # Canonical labelling of an integral summand by the chosen indices -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Frames
open LinePaths.GeometricLine.Orbits
variable {B V A E G I : Type u} [CommRing B] [CommRing V] [CommRing A] [Algebra B V]
    [Algebra B A] [Field E] [Algebra B E] [Group G]
variable [Module.Finite B A] [Module.Flat B A] [Algebra.Etale B A]
    {j : G → (A →ₐ[B] E)}

omit [Group G] in
theorem cut (hj : Function.Injective j) (d : A) (hd : IsIdempotentElem d)
    (ht : ∀ z : A →ₐ[B] E, z d = 1 ↔ ∃ i : G, j i = z) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra B D) (_ : Module.Finite B D)
      (_ : Module.Flat B D) (_ : Algebra.Etale B D)
      (f : A →ₐ[B] D) (e : G ≃ (D →ₐ[B] E)),
      Function.Surjective f ∧ ∀ i, (e i).comp f = j i := by
  let D := Localization.Away d
  obtain ⟨hf,hl,he⟩ := summand_finite (B:=B) (D:=D) hd
  obtain ⟨hi,hs⟩ := summand_points (B:=B) (D:=D) (E:=E) hd
  let f := IsScalarTower.toAlgHom B A D
  have h : ∀ i, ∃ x : D →ₐ[B] E, x.comp f = j i :=
    fun i ↦ (hs _).mpr ((ht _).mpr ⟨i,rfl⟩)
  choose u hu using h
  have hb : Function.Bijective u := by
    constructor
    · intro i k e
      apply hj
      rw [← hu,← hu,e]
    intro x
    obtain ⟨i,hi'⟩ := (ht _).mp ((hs (x.comp f)).mp ⟨x,rfl⟩)
    exact ⟨i,hi ((hu i).trans hi')⟩
  exact ⟨D,inferInstance,inferInstance,hf,hl,he,f,Equiv.ofBijective u hb,
    summand_surj D hd,hu⟩


end Frames
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.SeparatingAWholeGenericOrbitByAnIdempotentOnTheIntegralModel
section



/-! # Invariant unions of geometric points give finite flat étale integral summands -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical TensorProduct
open Polynomial
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
namespace Generic.Splitting
namespace Frames
open LinePaths.GeometricLine.Orbits
variable {B V A E G I : Type u} [CommRing B] [CommRing V] [CommRing A] [Algebra B V]
    [Algebra B A] [Field E] [Algebra B E] [Group G]
variable [Module.Finite B A] [Module.Flat B A] [Algebra.Etale B A]
    {j : G → (A →ₐ[B] E)}

variable [IsIntegrallyClosed B] [FaithfulSMul B E] [IsAlgClosed E] [Finite G]

omit [Group G] in
theorem select (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra L E] [IsScalarTower B L E] [IsGalois L E]
    (hj : Function.Injective j) (hs : ∀ (σ : E ≃ₐ[B] E) (i : G),
      ∃ k : G, j k = σ.toAlgHom.comp (j i)) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra B D) (_ : Module.Finite B D)
      (_ : Module.Flat B D) (_ : Algebra.Etale B D)
      (f : A →ₐ[B] D) (e : G ≃ (D →ₐ[B] E)),
      Function.Surjective f ∧ ∀ i, (e i).comp f = j i := by
  let T := (Set.finite_range j).toFinset
  have ht : ∀ z, z ∈ T ↔ ∃ i, j i = z := by
    intro z
    exact Set.Finite.mem_toFinset _
  have h : ∀ (σ : E ≃ₐ[B] E) (z : A →ₐ[B] E), z ∈ T → σ.toAlgHom.comp z ∈ T := by
    intro σ z hz
    obtain ⟨i,rfl⟩ := (ht z).mp hz
    exact (ht _).mpr (hs σ i)
  obtain ⟨d,hd⟩ := indicator T (partial_trace L T h)
  have hi : IsIdempotentElem d := by
    change d * d = d
    apply detect (R:=B) (A:=A) (Ω:=E)
    intro z
    rw [map_mul,hd]
    split <;> simp
  exact cut hj d hi (fun z ↦ by rw [hd]; simp [ht])


end Frames
end Generic.Splitting
end BUFM.PositiveBG.Specialization.RadicalCover

end
end
