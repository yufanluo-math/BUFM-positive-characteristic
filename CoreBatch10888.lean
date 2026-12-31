import CoreBatch10884
import CoreBatch10519


-- PrescribedOne
section



/-! # One designated place in the solvable prescription theorem -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000
namespace BUFM.PositiveBG.Completions
open Module NumberField Reduction Primes Induction PadicInt
open PlaceRing SinglePlace.Induction FiniteUnits Avoidance
open Specialization.CompletedPoints
open scoped NumberField Classical
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {v : Place K} {w w' : Place L}

theorem real_extensions (h : RealBase L) (σ : K →+* ℝ) :
    ∃ τ : L →+* ℝ, τ.comp (algebraMap K L) = σ := by
  letI : Algebra K ℂ := (Complex.ofRealHom.comp σ).toAlgebra
  let f : L →ₐ[K] ℂ := IsAlgClosed.lift
  refine ⟨realPoint f.toRingHom (h _), RingHom.ext fun x ↦ ?_⟩
  apply Complex.ofRealHom.injective
  exact (realPoint_comp f.toRingHom (h _) (algebraMap K L x)).trans (f.commutes x)

theorem matches_above [IsGalois K L] (E : LocalExtension (fieldAt v))
    (h : ∃ w : Place L, ∃ h : Reduction.below K w = v, E.matches h) :
    ∀ w : Place L, ∀ hw : Reduction.below K w = v, E.matches hw := by
  obtain ⟨a,ha,m,hm⟩ := h
  intro w hw
  obtain ⟨σ,c,_,hc⟩ := compare_places hw ha
  refine ⟨c.trans m,fun x ↦ ?_⟩
  exact (congrArg m (hc x)).trans (hm x)

def SolubleOne.{a} : Prop :=
  ∀ (K : Type a) [Field K] [NumberField K], RealBase K →
    ∀ B : AlgebraicField K, FiniteDimensional K B → IsGalois K B →
    ∀ S : Set (Place K), S.Finite →
    ∀ Z : ∀ v : S, LocalExtension (fieldAt v.val),
    ∃ (L : AlgebraicField K) (_ : FiniteDimensional K L),
      IsGalois K L ∧ IsSolvable (L ≃ₐ[K] L) ∧
      L ⊓ B = ⊥ ∧ RealBase L ∧
      letI := NumberField.of_module_finite K L
      ∀ v : S, ∃ w : Place L, ∃ hw : Reduction.below K w = v.val, (Z v).matches hw

theorem SolubleOne.all (T : SolubleOne.{u}) : SolubleCompletions.{u} := by
  intro K _ _ hK B fB gB S hS Z
  obtain ⟨L,hL,gal,sol,dis,real,localData⟩ := T K hK B fB gB S hS Z
  letI := NumberField.of_module_finite K L
  refine ⟨L,inferInstance,gal,sol,disjoint_of_intersection dis,real_extensions real,?_⟩
  exact fun v ↦ matches_above (Z v) (localData v)

end BUFM.PositiveBG.Completions

#print axioms BUFM.PositiveBG.Completions.SolubleOne.all

end
end


-- PrescribedEquivalence
section


/-! # All embeddings and the place of a point -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 400000
namespace BUFM.PositiveBG.Completions
open Module NumberField Reduction Primes Induction PadicInt
open PlaceRing SinglePlace.Induction FiniteUnits Avoidance
open Specialization.CompletedPoints
open scoped NumberField Classical
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {v : Place K} {w w' : Place L}

open ConjugateArtin

theorem select_place (hw : Reduction.below K w = v) (σ : L ≃ₐ[K] L) :
    ∃ a : Place L, ∃ ha : Reduction.below K a = v, ∃ d : fieldAt a ≃+* fieldAt w,
      (∀ z : L, d (intoField a z) = intoField w (σ z)) ∧
      ∀ y : fieldAt v, d (IdeleBase.fields ha y) = IdeleBase.fields hw y := by
  let J := σ.restrictScalars ℚ
  let a := source J w
  have h : Over J a w := source_over J w
  have he : Reduction.below K a = v := by
    refine Eq.trans ?_ hw
    apply Subtype.ext
    ext x
    change Split.basic K L x ∈ a.val ↔ Split.basic K L x ∈ w.val
    rw [h]
    have hx : RingOfIntegers.mapRingHom J (Split.basic K L x) = Split.basic K L x :=
      Subtype.ext (σ.commutes x.val)
    rw [hx]
  refine ⟨a,he,h.field,h.field_global,?_⟩
  have ht : h.field ∘ IdeleBase.fields he = IdeleBase.fields hw := by
    apply (SplitPlace.dense v).equalizer
      (h.field_continuous.comp (IdeleBase.fields_cts he)) (IdeleBase.fields_cts hw)
    funext x
    change h.field (IdeleBase.fields he (intoField v x)) = IdeleBase.fields hw (intoField v x)
    rw [IdeleBase.global,IdeleBase.global,Over.field_global]
    exact congrArg (intoField w) (σ.commutes x)
  exact congrFun ht

theorem SolubleCompletions.one (T : SolubleCompletions.{u}) : SolubleOne.{u} := by
  intro K _ _ hK B fB gB S hS Z
  obtain ⟨L,hL,gal,sol,dis,real,localData⟩ := T K hK B fB gB S hS Z
  refine ⟨L,inferInstance,gal,sol,dis.inf_eq_bot,totally_real hK real,?_⟩
  intro v
  obtain ⟨w,hw⟩ := IdeleBase.places_onto K L v.val
  exact ⟨w,hw,localData v w hw⟩

theorem soluble_iff : SolubleOne.{u} ↔ SolubleCompletions.{u} :=
  ⟨SolubleOne.all, SolubleCompletions.one⟩

end BUFM.PositiveBG.Completions

#print axioms BUFM.PositiveBG.Completions.soluble_iff
#print axioms BUFM.PositiveBG.Completions.select_place

end
end


-- AffineOrbits
section


/-! # A single completion and the orbit of an affine point

A point is checked on every Galois conjugate at the designated completion.
This is needed even when the local condition is invariant under changes of
the isomorphism with the prescribed local extension.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

open Completions Avoidance
open scoped TensorProduct

open SinglePlace.Induction.FiniteUnits Topology Filter
namespace CompletedPoints

variable (v : Place K)

open SinglePlace.Induction

namespace FiniteCoordinates
variable [Algebra K L] {ι : Type u} [Fintype ι] {x : ι → A}
variable {q : Place K} (V : OpenCondition (actual q) A x) (P : A →ₐ[K] L)

def EveryPoint : Prop :=
  ∀ (w : Place L) (hw : Reduction.below K w = q),
    ∃ e : fieldAt w ≃+* V.E,
      (∀ y : fieldAt q, e (IdeleBase.fields hw y) = algebraMap (actual q).F V.E y) ∧
      (fun i ↦ e (algebraMap L _ (P (x i)))) ∈ V.U

def AtOnePlace : Prop :=
  ∃ w : Place L, ∃ hw : Reduction.below K w = q, ∃ e : fieldAt w ≃+* V.E,
    (∀ y : fieldAt q, e (IdeleBase.fields hw y) = algebraMap (actual q).F V.E y) ∧
    ∀ σ : L ≃ₐ[K] L, (fun i ↦ e (algebraMap L _ (σ (P (x i))))) ∈ V.U

variable {V P}

omit [Fintype ι] in
theorem AtOnePlace.all [IsGalois K L] (h : AtOnePlace V P) : EveryPoint V P := by
  obtain ⟨a,ha,e,he,hP⟩ := h
  intro w hw
  obtain ⟨σ,d,hg,hd⟩ := compare_places hw ha
  refine ⟨d.trans e, fun y ↦ (congrArg e (hd y)).trans (he y), ?_⟩
  have ht : (fun i ↦ (d.trans e) (algebraMap L _ (P (x i)))) =
      (fun i ↦ e (algebraMap L _ (σ (P (x i))))) := funext fun i ↦ congrArg e (hg _)
  rw [ht]
  exact hP σ

omit [Fintype ι] in
theorem EveryPoint.one (h : EveryPoint V P) : AtOnePlace V P := by
  obtain ⟨w,hw⟩ := IdeleBase.places_onto K L q
  obtain ⟨e,he,_⟩ := h w hw
  refine ⟨w,hw,e,he,fun σ ↦ ?_⟩
  obtain ⟨a,ha,d,hg,hd⟩ := select_place hw σ
  obtain ⟨b,hb,hU⟩ := h a ha
  let f := b.symm.trans (d.trans e)
  have hf (y : (actual q).F) : f (algebraMap (actual q).F V.E y) = algebraMap (actual q).F V.E y := by
    change e (d (b.symm _)) = _
    rw [← hb y,b.symm_apply_apply,hd,he,hb]
  let τ : V.E ≃ₐ[(actual q).F] V.E := { f with commutes' := hf }
  let Q : A →ₐ[K] V.E :=
    { b.toRingHom.comp ((algebraMap L (fieldAt a)).comp P.toRingHom) with
      commutes' := by
        intro z
        change b (algebraMap L (fieldAt a) (P (algebraMap K A z))) = algebraMap K V.E z
        rw [P.commutes,IsScalarTower.algebraMap_apply K (actual q).F V.E,← hb]
        exact congrArg b (IdeleBase.global ha z).symm }
  have ht : (fun i ↦ τ (Q (x i))) = (fun i ↦ e (algebraMap L _ (σ (P (x i))))) := by
    funext i
    change e (d (b.symm (b (intoField a _)))) = e (intoField w _)
    rw [b.symm_apply_apply,hg]
    rfl
  rw [← ht]
  exact V.stable τ Q hU

omit [Fintype ι] in
theorem point_iff [IsGalois K L] : AtOnePlace V P ↔ EveryPoint V P :=
  ⟨AtOnePlace.all, EveryPoint.one⟩

def OneApproximation.{a} : Prop :=
  ∀ (K : Type a) [Field K] [NumberField K], RealBase K →
  ∀ (A : Type a) [CommRing A] [Algebra K A], Algebra.Smooth K A →
    IsDomain (A ⊗[K] AlgebraicClosure K) → (∀ σ : K →+* ℝ, ∃ P : A →+* ℝ, P.comp (algebraMap K A) = σ) →
  ∀ (ι : Type a) [Fintype ι] (x : ι → A), Algebra.adjoin K (Set.range x) = ⊤ →
  ∀ (S : Set (Place K)), S.Finite →
  ∀ (U : ∀ v : S, OpenCondition (actual v.val) A x),
  ∀ B : AlgebraicField K, FiniteDimensional K B → IsGalois K B →
    ∃ (L : AlgebraicField K) (_ : FiniteDimensional K L) (_ : IsGalois K L) (P : A →ₐ[K] L),
      RealBase L ∧ L ⊓ B = ⊥ ∧
      letI := NumberField.of_module_finite K L
      ∀ v : S, AtOnePlace (U v) P

theorem OneApproximation.all (M : OneApproximation.{u}) : Approximation.{u} := by
  intro K _ _ hK A _ _ hA hD hR ι _ x hx S hS U B fB gB
  obtain ⟨L,hL,hg,P,real,dis,h⟩ := M K hK A hA hD hR ι x hx S hS U B fB gB
  letI := NumberField.of_module_finite K L
  refine ⟨L,hL,hg,P,real_extensions real,disjoint_of_intersection dis,?_⟩
  exact fun w hw ↦ (h ⟨_,hw⟩).all w rfl

theorem Approximation.one (M : Approximation.{u}) : OneApproximation.{u} := by
  intro K _ _ hK A _ _ hA hD hR ι _ x hx S hS U B fB gB
  obtain ⟨L,hL,hg,P,real,dis,h⟩ := M K hK A hA hD hR ι x hx S hS U B fB gB
  letI := NumberField.of_module_finite K L
  refine ⟨L,hL,hg,P,totally_real hK real,dis.inf_eq_bot,?_⟩
  rintro ⟨q,hq⟩
  apply EveryPoint.one
  intro w hw
  change Reduction.below K w = q at hw
  subst q
  exact h w hq

theorem approximation_iff : OneApproximation.{u} ↔ Approximation.{u} :=
  ⟨OneApproximation.all,Approximation.one⟩

end FiniteCoordinates
end CompletedPoints
end BUFM.PositiveBG.Specialization

#print axioms BUFM.PositiveBG.Specialization.CompletedPoints.FiniteCoordinates.point_iff
#print axioms BUFM.PositiveBG.Specialization.CompletedPoints.FiniteCoordinates.approximation_iff


end
end
