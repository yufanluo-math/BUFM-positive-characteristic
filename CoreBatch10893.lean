import RedMRange
import CoreBatch10888


-- RedMPlace
section



/-! # Fields in a tower of places -/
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
open SinglePlace.Induction FiniteUnits CompletedPoints CompletedPoints.FiniteCoordinates
open Module Function
open scoped TensorProduct NumberField
variable {K E L N : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K E] [Algebra K L] [Algebra K N]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {ι κ : Type u} [Fintype ι] [Fintype κ]

variable [Algebra E L] [IsScalarTower K E L] {v : Place K} {t : Place E} {w : Place L}

theorem restrict_place (h : Reduction.below E w = t) (e : Reduction.below K t = v) :
    Reduction.below K w = v := by
  subst v
  subst t
  apply Subtype.ext
  change Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.val =
    Ideal.comap (algebraMap (𝓞 K) (𝓞 E)) (Ideal.comap (algebraMap (𝓞 E) (𝓞 L)) w.val)
  rw [IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 E) (𝓞 L)]
  rfl

theorem compose_place (h : Reduction.below E w = t) (e : Reduction.below K t = v)
    (y : fieldAt v) :
    IdeleBase.fields h (IdeleBase.fields e y) = IdeleBase.fields (restrict_place h e) y := by
  have eq : IdeleBase.fields h ∘ IdeleBase.fields e = IdeleBase.fields (restrict_place h e) := by
    apply (dense_at v).equalizer ((IdeleBase.fields_cts h).comp (IdeleBase.fields_cts e))
      (IdeleBase.fields_cts _)
    funext x
    change IdeleBase.fields h (IdeleBase.fields e (intoField v x)) =
      IdeleBase.fields (restrict_place h e) (intoField v x)
    rw [IdeleBase.global,IdeleBase.global,IdeleBase.global,IsScalarTower.algebraMap_apply K E L]
  exact congrFun eq y


theorem onto_completion [Normal K N] (d : N →ₐ[K] L)
    (hs : PairSpans (IsScalarTower.toAlgHom K E L) d)
    (h : Reduction.below E w = t) (e : Reduction.below K t = v) (a : N →ₐ[K] fieldAt v) :
    Surjective (IdeleBase.fields h) := by
  letI : NontriviallyNormedField (fieldAt t) := Valued.toNontriviallyNormedField
  refine onto_of_dense_range _ (IdeleBase.fields_cts h) (intoField w) (dense_at w) ?_
  refine hs.lies_in_range (intoField w) (IdeleBase.fields h)
    ((IdeleBase.fields e).comp a.toRingHom) (fun x ↦ ⟨intoField t x,IdeleBase.global h x⟩) ?_
  intro x
  change IdeleBase.fields h (IdeleBase.fields e (a (algebraMap K N x))) =
    intoField w (algebraMap K L x)
  rw [a.commutes,compose_place h e]
  exact IdeleBase.global (restrict_place h e) x

theorem same_completion [Normal K N] (d : N →ₐ[K] L)
    (hs : PairSpans (IsScalarTower.toAlgHom K E L) d)
    (e : Reduction.below K t = v) (a : N →ₐ[K] fieldAt v) :
    ∃ w : Place L, ∃ hw : Reduction.below K w = v, ∃ m : fieldAt w ≃+* fieldAt t,
      ∀ y, m (IdeleBase.fields hw y) = IdeleBase.fields e y := by
  obtain ⟨w,h⟩ := IdeleBase.places_onto E L t
  let m := RingEquiv.ofBijective (IdeleBase.fields h)
    ⟨(IdeleBase.fields h).injective,onto_completion d hs h e a⟩
  refine ⟨w,restrict_place h e,m.symm,fun y ↦ ?_⟩
  rw [← compose_place h e]
  exact m.symm_apply_apply _

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMMatch
section


/-! # The dense ground-algebra embedding supplied by a prescribed completion -/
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
open SinglePlace.Induction FiniteUnits CompletedPoints CompletedPoints.FiniteCoordinates
open Module Function
open scoped TensorProduct NumberField
variable {K E L N : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K E] [Algebra K L] [Algebra K N]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {ι κ : Type u} [Fintype ι] [Fintype κ]

variable {v : Place K} {t : Place E} {x : ι → A}
    (V : OpenCondition (actual v) A x)

def target : LocalExtension (fieldAt v) where
  E := V.E
  ground := inferInstanceAs (Algebra (actual v).F V.E)
  finite := V.finite
  normal := V.galois

def matched (e : Reduction.below K t = v) (b : fieldAt t ≃+* V.E)
    (h : ∀ y : fieldAt v, b (IdeleBase.fields e y) = algebraMap (actual v).F V.E y) :
    E →ₐ[K] V.E :=
  { b.toRingHom.comp (intoField t) with
    commutes' := by
      intro z
      change b (intoField t (algebraMap K E z)) = algebraMap K V.E z
      rw [← IdeleBase.global, h,IsScalarTower.algebraMap_apply K (actual v).F V.E]
      rfl }

theorem matched_dense (e : Reduction.below K t = v) (b : fieldAt t ≃+* V.E)
    (h : ∀ y : fieldAt v, b (IdeleBase.fields e y) = algebraMap (actual v).F V.E y) :
    DenseRange (matched V e b h) := by
  letI := (IdeleBase.fields e).toAlgebra
  letI : Algebra (actual v).F (fieldAt t) := (IdeleBase.fields e).toAlgebra
  haveI : ContinuousSMul (actual v).F (fieldAt t) :=
    cont_module (F:=(actual v).F) (T:=fieldAt t) (IdeleBase.fields_cts e)
  let m : fieldAt t ≃ₐ[(actual v).F] V.E := { b with commutes' := h }
  haveI : FiniteDimensional (actual v).F V.E := V.finite
  haveI : FiniteDimensional (actual v).F (fieldAt t) := m.symm.toLinearEquiv.finiteDimensional
  have hc : Continuous m := m.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  exact m.surjective.denseRange.comp (dense_at t) hc

theorem some_match (h : ∃ t : Place E, ∃ e : Reduction.below K t = v, (target V).matches e) :
    ∃ j : E →ₐ[K] V.E, DenseRange j := by
  obtain ⟨t,e,b,hb⟩ := h
  exact ⟨_,matched_dense V e b hb⟩

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMCompositum
section


/-! # Totally real composita and the auxiliary field of avoidance -/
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
open SinglePlace.Induction FiniteUnits CompletedPoints CompletedPoints.FiniteCoordinates
open Module Function
open scoped TensorProduct NumberField
variable {K E L N : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K E] [Algebra K L] [Algebra K N]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {ι κ : Type u} [Fintype ι] [Fintype κ]

open IntermediateField

theorem pair_real {e : E →ₐ[K] L} {d : N →ₐ[K] L} (h : PairSpans e d)
    (he : RealBase E) (hd : RealBase N) : RealBase L := by
  intro ψ
  apply h.all (fun x ↦ star (ψ x) = ψ x)
    (fun x ↦ he (ψ.comp e.toRingHom) x) (fun x ↦ hd (ψ.comp d.toRingHom) x)
  · intro x y hx hy
    rw [map_add,star_add,hx,hy]
  · intro x y hx hy
    rw [map_mul,star_mul,hx,hy,mul_comm]
  · intro x hx
    rw [map_inv₀,star_inv₀,hx]

theorem combine (U V H : AlgebraicField K)
    [FiniteDimensional K U] [FiniteDimensional K V] [FiniteDimensional K H]
    [IsGalois K U] [IsGalois K V] [IsGalois K H]
    (r : RealBase U) (s : RealBase V) (u : U ⊓ H = ⊥) (v : V ⊓ (U ⊔ H) = ⊥) :
    ∃ (L : AlgebraicField K) (_ : FiniteDimensional K L) (_ : IsGalois K L)
      (_ : Algebra U L) (_ : IsScalarTower K U L) (d : V →ₐ[K] L),
        PairSpans (IsScalarTower.toAlgHom K U L) d ∧ RealBase L ∧ L ⊓ H = ⊥ := by
  letI := NumberField.of_module_finite K U
  letI := NumberField.of_module_finite K V
  let L := U ⊔ V
  let e := inclusion (le_sup_left : U ≤ L)
  let d := inclusion (le_sup_right : V ≤ L)
  letI := e.toRingHom.toAlgebra
  haveI : IsScalarTower K U L := IsScalarTower.of_algebraMap_eq fun x ↦ (e.commutes x).symm
  letI := NumberField.of_module_finite K L
  have q := pair_spans U V
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,d,q,
    pair_real q r s,(disjoint_rank (disjoint_of_intersection u) (disjoint_of_intersection v)).inf_eq_bot⟩

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedMVisit
section


/-! # Split local tests and their pullback to affine Weil restriction -/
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
open SinglePlace.Induction FiniteUnits CompletedPoints CompletedPoints.FiniteCoordinates
open Module Function
open scoped TensorProduct NumberField
variable {K E L N : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra K E] [Algebra K L] [Algebra K N]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {ι κ : Type u} [Fintype ι] [Fintype κ]

structure Visit (v : Place K) (x : ι → A) where
  U : Set (ι → fieldAt v)
  openSet : IsOpen U
  point : ∃ P : A →ₐ[K] fieldAt v, P ∘ x ∈ U

def Visit.met {v : Place K} {x : ι → A} (U : Visit v x) (Q : A →ₐ[K] N) : Prop :=
  ∃ a : N →ₐ[K] fieldAt v, ∀ τ : N ≃ₐ[K] N, (fun i ↦ a (τ (Q (x i)))) ∈ U.U

variable {v : Place K} {x : ι → A} (V : OpenCondition (actual v) A x)
    [FiniteDimensional K E] [IsGalois K E] (W : Weil K E A B) (b : Basis κ K E)

def pull (j : E →ₐ[K] V.E) (h : DenseRange j) : Visit v (W.sample b x) where
  U := Weil.good (F:=(actual v).F) b j V.U
  openSet := Weil.good_open (F:=(actual v).F) (continuous_algebraMap _ _) b j V.openSet
  point := by
    haveI := V.finite
    haveI := V.galois
    obtain ⟨P,hP⟩ := V.point
    exact W.good_point b x j (dense_separates (X:=(actual v).F) j h) V.U P
      (fun τ ↦ V.stable τ P hP)

theorem push [Algebra E L] [IsScalarTower K E L] [Normal K N]
    (d : N →ₐ[K] L) (hs : PairSpans (IsScalarTower.toAlgHom K E L) d)
    (h : ∃ t : Place E, ∃ e : Reduction.below K t = v, (target V).matches e)
    (j : E →ₐ[K] V.E) (hj : DenseRange j) (Q : B →ₐ[K] N) (hm : (pull V W b j hj).met Q) :
    AtOnePlace V (W.project (IsScalarTower.toAlgHom K E L) (d.comp Q)) := by
  obtain ⟨t,e,c,hc⟩ := h
  obtain ⟨a,ha⟩ := hm
  obtain ⟨w,hw,m,hb⟩ := same_completion d hs e a
  let f : fieldAt w ≃+* V.E := m.trans c
  have hf (y : fieldAt v) : f (IdeleBase.fields hw y) = algebraMap (actual v).F V.E y :=
    (congrArg c (hb y)).trans (hc y)
  refine ⟨w,hw,f,hf,fun σ ↦ ?_⟩
  exact W.descend_condition (F:=(actual v).F) b x (IsScalarTower.toAlgHom K E L) d j a Q V.U ha
    ((matched V hw f hf).comp σ.toAlgHom)

end BUFM.PositiveBG.Specialization.Approx
end

end
