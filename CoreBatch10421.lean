import CoreBatch10420
import CoreBatch00134
import CoreBatch10405
import CoreBatch10415
import CoreBatch10362
import CoreBatch10317
import CoreBatch10404
import CoreBatch10356
import CoreBatch10364


-- Positive.LocalDimensionOfAGenericallyAlgebraicDomain
section


/-! # Local dimension of a generically algebraic domain at a closed point -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

open MvPolynomial
variable [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [IsDomain R] [IsDomain S] [J.IsMaximal]

theorem domain_dimension (H : LocalCohomology.{u}) (hf : f.FiniteType)
    (hi : Function.Injective f) (h : J.comap f = maximalIdeal R)
    (ha : ∀ x : S, ∃ p : Polynomial R, p ≠ 0 ∧ p.eval₂ f x = 0) :
    ringKrullDim (layer ⊥ J) = ringKrullDim R := by
  obtain ⟨w,hw,he,hg⟩ := coordinates_inside hf h
  let z := fun i : w ↦ i.val
  let g := eval₂Hom f z
  have hx (i : w) : X i ∈ J.comap g := by
    rw [Ideal.mem_comap,show g (X i) = i.val from eval₂Hom_X' _ _ _]
    exact hw i.2
  have hj : J ≤ (J.comap g).map g := by
    refine he.ge.trans (Ideal.span_le.mpr ?_)
    intro x hh
    let i : w := ⟨x,hh⟩
    have hh' := Ideal.mem_map_of_mem g (hx i)
    rwa [show g (X i) = x from eval₂Hom_X' _ _ _] at hh'
  have hc : (J.comap g).comap C = maximalIdeal R := by
    rw [Ideal.comap_comap,show g.comp C = f from RingHom.ext (eval₂Hom_C _ _),h]
  haveI := RingHom.ker_isPrime g
  have hle : RingHom.ker g ≤ J.comap g := by
    rw [RingHom.ker_eq_comap_bot]
    exact Ideal.comap_mono bot_le
  rw [dimension_unique_point hg hj]
  exact origin_dimension H hc hx hle (evaluation_height hi (fun i ↦ ha (z i)))

end BUFM.Incidence.Completion.Dim

end
end


-- Positive.AlgebraicityFromAFiniteResidueFieldExtension
section


/-! # From a spanning set with denominators to algebraicity over the domain -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

variable {E : Type u} [Field E] [IsDomain R] {k : R →+* E}

theorem algebraic_of_residue (hi : Function.Injective k) (h : FiniteResidue k) (x : E) :
    ∃ p : Polynomial R, p ≠ 0 ∧ p.eval₂ k x = 0 := by
  let L := FractionRing R
  let l : L →+* E := IsFractionRing.lift hi
  letI := k.toAlgebra
  letI := l.toAlgebra
  have he (r : R) : algebraMap L E (algebraMap R L r) = k r :=
    IsFractionRing.lift_algebraMap hi r
  haveI : IsScalarTower R L E := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r ↦ (he r).symm)
  haveI : Algebra.IsAlgebraic R L := IsLocalization.isAlgebraic L (nonZeroDivisors R)
  obtain ⟨d,v,hv⟩ := h
  let W := Submodule.span L (Set.range v)
  have hw : W = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨a,b,ha,hy⟩ := hv y
    have z : (algebraMap R L a) • y ∈ W := by
      rw [Algebra.smul_def,he,hy]
      refine W.sum_mem fun i _ ↦ ?_
      rw [← he,← Algebra.smul_def]
      exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
    have hn : algebraMap R L a ≠ 0 := fun e ↦ ha (by rw [← he,e,map_zero])
    exact (inv_smul_smul₀ hn y) ▸ W.smul_mem (algebraMap R L a)⁻¹ z
  haveI : Module.Finite L E := ⟨hw ▸ (show W.FG from Submodule.fg_span (Set.finite_range v))⟩
  obtain ⟨p,hp,he'⟩ := (IsAlgebraic.of_finite L x).restrictScalars R
  exact ⟨p,hp,he'⟩

end BUFM.Incidence.Completion.Dim

end
end


-- Positive.AlgebraicElementsInTheFiniteGenericFibre
section


/-! # Descent of the generic equations from the fraction field -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

theorem change_residue {E : Type u} [Field E] {k : S →+* E} (hf : FiniteResidue (k.comp f)) :
    FiniteResidue k := by
  obtain ⟨d,v,hv⟩ := hf
  refine ⟨d,v,fun y ↦ ?_⟩
  obtain ⟨a,b,ha,hb⟩ := hv y
  exact ⟨f a,f ∘ b,ha,hb⟩

theorem algebraic_elements [IsDomain R] [IsDomain S] (hi : Function.Injective f)
    (h : FiniteResidue ((algebraMap S (FractionRing S)).comp f)) (x : S) :
    ∃ p : Polynomial R, p ≠ 0 ∧ p.eval₂ f x = 0 := by
  have hj := IsFractionRing.injective S (FractionRing S)
  obtain ⟨p,hp,he⟩ := algebraic_of_residue (k:=(algebraMap S (FractionRing S)).comp f)
    (hj.comp hi) h (algebraMap S (FractionRing S) x)
  refine ⟨p,hp,hj ?_⟩
  rw [Polynomial.hom_eval₂,he,map_zero]

end BUFM.Incidence.Completion.Dim

end
end


-- Positive.MaximalPointOnAnAffineComponent
section


/-! # Passing to a component through the given closed point -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

variable [Q.IsMaximal]

theorem point_on_component (hi : I ≤ Q) :
    ∃ J : Ideal (R ⧸ I), ∃ _ : J.IsMaximal, J.comap (Ideal.Quotient.mk I) = Q ∧
      ringKrullDim (layer I Q) = ringKrullDim (layer ⊥ J) := by
  let t := Ideal.Quotient.mk I
  have ht : Function.Surjective t := Ideal.Quotient.mk_surjective
  let l := Ideal.Quotient.factor hi
  let J := RingHom.ker l
  letI := Ideal.Quotient.field Q
  have hs : Function.Surjective l := by
    intro a
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨t r,rfl⟩
  haveI : J.IsMaximal := RingHom.ker_isMaximal_of_surjective l hs
  have e : J.comap t = Q := by
    ext r
    exact Ideal.Quotient.eq_zero_iff_mem
  refine ⟨J,inferInstance,e,?_⟩
  have h := dimension_unique_point (RingHom.Finite.of_surjective t ht).to_isIntegral
    (J:=J) (Ideal.map_comap_of_surjective t ht J).ge
  have hk : RingHom.ker t = I := Ideal.mk_ker
  rw [hk,interval_dimension (hi.trans e.ge),e] at h
  rw [interval_dimension hi]
  exact h.symm

end BUFM.Incidence.Completion.Dim

end
end


-- Positive.FiniteTypeDimensionFromLocalCohomology
section



/-! # Local dimension of a generically finite component over a complete local ring -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

theorem finite_type (H : LocalCohomology.{u}) : FiniteTypeDimension.{u} := by
  intro R S _ _ _ _ _ f hf p q hq h hle hres
  haveI : q.asIdeal.IsMaximal := hq
  obtain ⟨J,hJ,he,hd⟩ := point_on_component (I:=p.asIdeal) (Q:=q.asIdeal) hle
  let t := Ideal.Quotient.mk p.asIdeal
  let k := Ideal.Quotient.mk (p.asIdeal.comap f)
  let j := Ideal.quotientMap p.asIdeal f (le_refl _)
  obtain ⟨hl,hc⟩ := Patch.CompleteAlgebra.complete_finite k
    (RingHom.Finite.of_surjective k Ideal.Quotient.mk_surjective)
  have hi : Function.Injective j := Ideal.quotientMap_injective
  have e : j.comp k = t.comp f := rfl
  have ht : j.FiniteType := RingHom.FiniteType.of_comp_finiteType (f:=k) (by
    rw [e]
    exact (RingHom.FiniteType.of_surjective t Ideal.Quotient.mk_surjective).comp hf)
  have hmax : J.comap j = maximalIdeal _ := by
    apply Ideal.comap_injective_of_surjective k Ideal.Quotient.mk_surjective
    rw [Ideal.comap_comap,e,← Ideal.comap_comap,show J.comap t = q.asIdeal from he,h]
    exact (eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective k
      Ideal.Quotient.mk_surjective)).symm
  rw [hd]
  apply domain_dimension H ht hi hmax
  apply algebraic_elements hi
  apply change_residue (f:=k)
  exact hres

end BUFM.Incidence.Completion.Dim

end
end


-- Positive.RemovingTheFiniteTypeDimensionInput
section


/-! # Dimension formulas from the local cohomology inputs -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ComponentSources.{a} (P : PlaceRing.DirectArtin.Family.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.ShiftedDuality P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : NormalAscent.{a} ∧ Fibres.RegularMaps.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem ComponentSources.closed {P : PlaceRing.DirectArtin.Family.{u}}
    (E : ComponentSources P) : ClosedSources P :=
  ⟨E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,E.regular,
    E.series,Incidence.Completion.Dim.finite_type E.cohomology,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.LocalLabelEvaluation
section



/-! # Evaluation of a labelled local factor using the map of completed fields -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace FiniteAvatar
open Coefficient Avoidance OrderedFlag
variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C]
    [Algebra ℤ_[p] C] {P : AdicPlace p C} {B : LocalEmbeddings L P}


open ArtinCoordinates
variable {y : ↥(aboveEll L p)} {Λ : Type u} {j : ℂ ≃+* C} {σ : Λ → (L →ₐ[ℚ] ℂ)}

variable {u₀ : Place F} (hy : Reduction.below F y.val = u₀)

/-- The label evaluated on the multiplicative group of the real base completion. -/
def localValue (hy : Reduction.below F y.val = u₀) (s : LocalEmb (atPlace y) C) :
    (panel u₀).Fˣ →* Cˣ :=
  (Units.map ((localMap (atPlace y) s).comp (IdeleBase.fields hy)).toMonoidHom).comp
    (IdeleOrder.identify u₀).toMonoidHom

theorem agrees_local (hB : Chosen P B)
    (d : Λ ≃ LocalEmb (atPlace y) C)
    (h : ∀ i, transfer j (σ i) = restrictAll ⟨y,d i⟩)
    (i : Λ) (u : (panel u₀).Fˣ) :
    B.eval (transfer j (σ i)) (CMNorm.putAt u₀ y.val u) = localValue hy (d i) u := by
  apply Units.ext
  rw [h,hB (⟨y,d i⟩ : AllLocal L C p)]
  exact congrArg (localMap (atPlace y) (d i)) (CMNorm.put_here hy u)

end FiniteAvatar
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.AllEmbeddingsOnASplitIdele
section



/-! # All factors of the p-adic correction on a split local element -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace FiniteAvatar
open Coefficient Avoidance OrderedFlag
variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C]
    [Algebra ℤ_[p] C] {P : AdicPlace p C} {B : LocalEmbeddings L P}


open ArtinCoordinates
variable {y : ↥(aboveEll L p)} {Λ : Type u} {j : ℂ ≃+* C} {σ : Λ → (L →ₐ[ℚ] ℂ)}

variable {u₀ : Place F} (hy : Reduction.below F y.val = u₀)

open CMNorm IdeleBase IdeleOrder ConjugateArtin
variable (E : Arithmetic.{u}) {Q : FieldView F L} {z : Frobenius F}

variable [IsAlgClosed C] [Algebra.IsAlgebraic ℤ_[p] C] [Fintype Λ]

attribute [local instance] finiteEmb

theorem factors_split (hB : Chosen P B) (d : Λ ≃ LocalEmb (atPlace y) C) (x : (panel u₀).Fˣ) :
    (∏ τ, B.eval τ (putAt u₀ y.val x)) = ∏ i, localValue hy (d i) x := by
  let t := putAt u₀ y.val x
  rw [← Equiv.prod_comp (allEmbeddings (K:=L) P) (fun τ ↦ B.eval τ t),
    Fintype.prod_sigma,Fintype.prod_eq_single y]
  · refine Eq.trans ?_ (d.prod_comp (fun s ↦ localValue hy s x)).symm
    apply Finset.prod_congr rfl
    intro s _
    apply Units.ext
    refine (hB ⟨y,s⟩ t).trans ?_
    exact congrArg (localMap (atPlace y) s) (put_here hy x)
  intro i hi
  refine Finset.prod_eq_one (fun s _ ↦ Units.ext ?_)
  refine (hB ⟨i,s⟩ t).trans ?_
  change localMap (atPlace i) s (component i.val t).val = 1
  have he : (component i.val t).val = 1 := put_off u₀ y.val x i.val (mt Subtype.ext hi)
  rw [he,map_one]

end FiniteAvatar
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ContentOfArbitrarySplitIdeles
section



/-! # Absolute value of the split idele with arbitrary order -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace FiniteAvatar
open Coefficient Avoidance OrderedFlag
variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C]
    [Algebra ℤ_[p] C] {P : AdicPlace p C} {B : LocalEmbeddings L P}


open ArtinCoordinates
variable {y : ↥(aboveEll L p)} {Λ : Type u} {j : ℂ ≃+* C} {σ : Λ → (L →ₐ[ℚ] ℂ)}

variable {u₀ : Place F} (hy : Reduction.below F y.val = u₀)

open CMNorm IdeleBase IdeleOrder ConjugateArtin
variable (E : Arithmetic.{u}) {Q : FieldView F L} {z : Frobenius F}

omit [Fact p.Prime] in
include E hy in
theorem content_split (hs : SplitAt Q u₀) (hd : finrank F L = 2) (x : (panel u₀).Fˣ) :
    ((content L)⁻¹ (putAt u₀ y.val x)).val =
      (Primes.norm u₀ : ℚ)⁻¹ ^ (panelVal u₀).order x := by
  obtain ⟨b,hb,r,rfl⟩ := (panelVal u₀).decompose x
  have hu : (content L)⁻¹ (putAt u₀ y.val b) = 1 := by
    obtain ⟨a,rfl⟩ := LocalWeil.unit_of_zero (panelVal u₀) b hb
    obtain ⟨c,rfl⟩ := (unitsCopy u₀).surjective a
    rw [MonoidHom.inv_apply,put_eq hy,up_unit,slot_unit,unit_content,inv_one]
  rw [(panelVal u₀).mul,(panelVal u₀).pow,hb,add_zero,map_mul,map_zpow,map_mul,map_zpow,
    hu,mul_one,Units.val_zpow_eq_zpow_val,put_size E hs hd hy]

end FiniteAvatar
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ClosedRelationFromLocalSymbols
section


/-! # Closed subgroups of a product defined by finite abelian tests -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin.FiniteComparison
open scoped Classical
universe u
set_option maxHeartbeats 880000
variable {M D : Type u} [CommGroup M] [CommGroup D] [TopologicalSpace M]
    [TopologicalSpace D] [IsTopologicalGroup M] [IsTopologicalGroup D]
    {S : Set (M × D)}

def graph (S : Set (M × D)) : Subgroup (M × D) := (Subgroup.closure S).topologicalClosure

theorem member {z : M × D} (hz : z ∈ S) : z ∈ graph S :=
  (Subgroup.closure S).le_topologicalClosure (Subgroup.subset_closure hz)

theorem closed (S : Set (M × D)) : IsClosed (graph S : Set (M × D)) :=
  (Subgroup.closure S).isClosed_topologicalClosure

theorem test {H : Type u} [CommGroup H] (f : M →* H) (g : D →* H)
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (he : ∀ x y, (x,y) ∈ S → f x = g y) {x : M} {y : D}
    (h : (x,y) ∈ graph S) : f x = g y := by
  let U := (f.comp (MonoidHom.fst M D)).eqLocus (g.comp (MonoidHom.snd M D))
  have hi : Subgroup.closure S ≤ U :=
    (Subgroup.closure_le U).mpr (fun z hz ↦ he z.1 z.2 hz)
  letI : TopologicalSpace H := ⊥
  haveI : DiscreteTopology H := ⟨rfl⟩
  have hc : IsClosed (U : Set (M × D)) :=
    isClosed_eq (hf.continuous.comp continuous_fst) (hg.continuous.comp continuous_snd)
  exact (Subgroup.closure S).topologicalClosure_minimal hi hc h

variable [CompactSpace D]

theorem onto (h : ∀ U : Subgroup M, IsClosed (U : Set M) →
    (∀ x y, (x,y) ∈ S → x ∈ U) → ∀ x, x ∈ U) (x : M) :
    ∃ y, (x,y) ∈ graph S := by
  let U := (graph S).map (MonoidHom.fst M D)
  have hc : IsClosed (U : Set M) := isClosedMap_fst_of_compactSpace _ (closed S)
  obtain ⟨⟨a,b⟩,he,e⟩ := h U hc (fun a b hab ↦ ⟨(a,b),member hab,rfl⟩) x
  change a = x at e
  exact ⟨b,e ▸ he⟩

end BUFM.PositiveBG.PlaceRing.DirectArtin.FiniteComparison

end
end


-- Positive.RealizingTheSymbolGraph
section


/-! # A continuous homomorphism from its closed graph -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin.FiniteComparison
open scoped Classical
universe u
set_option maxHeartbeats 880000
variable {M D : Type u} [CommGroup M] [CommGroup D] [TopologicalSpace M]
    [TopologicalSpace D] [IsTopologicalGroup M] [IsTopologicalGroup D]
    {S : Set (M × D)}

variable [CompactSpace D]

theorem realize (h : ∀ x, ∃ y, (x,y) ∈ graph S)
    (hv : ∀ y, ((1 : M),y) ∈ graph S → y = 1) :
    ∃ r : M →* D, Continuous r ∧ ∀ x y, (x,y) ∈ graph S ↔ r x = y := by
  choose f hf using h
  have uniq (x : M) (y : D) (hy : (x,y) ∈ graph S) : f x = y := by
    have hd : (1,f x / y) ∈ graph S := by
      have hm := (graph S).div_mem (hf x) hy
      change (x / x,f x / y) ∈ graph S at hm
      rwa [div_self'] at hm
    exact div_eq_one.mp (hv _ hd)
  let r : M →* D := {
    toFun := f
    map_one' := uniq 1 1 (graph S).one_mem
    map_mul' := fun x y ↦ uniq _ _ ((graph S).mul_mem (hf x) (hf y)) }
  refine ⟨r,continuous_iff_isClosed.mpr ?_,fun x y ↦ ⟨uniq x y,fun e ↦ e ▸ hf x⟩⟩
  intro s hs
  have he : r ⁻¹' s = Prod.fst '' ((graph S : Set (M × D)) ∩ Prod.snd ⁻¹' s) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x,f x),⟨hf x,hx⟩,rfl⟩
    rintro ⟨⟨x,y⟩,⟨hm,hy⟩,rfl⟩
    change f x ∈ s
    rwa [uniq x y hm]
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ ((closed S).inter (hs.preimage continuous_snd))

end BUFM.PositiveBG.PlaceRing.DirectArtin.FiniteComparison

end
end


-- Positive.TheUnitPartOfTheLocalSymbol
section




/-! # The unit part of local reciprocity for the chosen uniformizer -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 440000

open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {z : Frobenius K} {P : Family.{u}} {E : ArtinInputs.{u}}

open FiniteComparison

theorem order_inverse (v : Place K) : (panelVal v).order (panel v).uniformizer⁻¹ = -1 := by
  rw [(panelVal v).inverse,(panelVal v).uniformizer]

def unitPart (v : Place K) := angular (order_inverse v)

theorem unit_formula (x : (panel v).Fˣ) :
    toField v (unitPart v x) = x / (panel v).uniformizer ^ (panelVal v).order x := by
  change toField v (represents (order_inverse v) x).choose = _
  rw [(represents (order_inverse v) x).choose_spec,inv_zpow,div_eq_mul_inv]

def unitPairs (A : Symbol v w) : Set (ab w × (O v)ˣ) :=
  Set.range fun x ↦ (A.recMap x,unitPart v x)

theorem unit_graph_separated (A : Symbol v w) (y : (O v)ˣ)
    (h : ((1 : ab w),y) ∈ graph (unitPairs A)) : y = 1 := by
  apply Units.ext
  apply PlaceRing.eq
  intro n
  haveI : Finite (Jet v.val n) := jets_finite v n
  let f := (unitMod v n).comp (unitPart v)
  have hc : IsLocallyConstant (f.comp (toField v)) := by
    have he : f.comp (toField v) = unitMod v n :=
      MonoidHom.ext fun t ↦ congrArg (unitMod v n) (left (order_inverse v) t)
    rw [he]
    exact unit_smooth _ _
  obtain ⟨g,hg,he⟩ := A.completion f hc
  have e (x : ab w) (t : (O v)ˣ) (hxt : (x,t) ∈ unitPairs A) :
      g x = unitMod v n t := by
    obtain ⟨b,hb⟩ := hxt
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hb
    exact DFunLike.congr_fun he b
  have h' := (FiniteComparison.test g _ hg (unit_smooth _ _) e h).symm
  exact congrArg Units.val (h'.trans ((map_one g).trans (map_one (unitMod v n)).symm))

end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.TheContinuousUnitCharacter
section


/-! # Extending the unit projection from the Weil group by finite tests -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 440000

open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {z : Frobenius K} {P : Family.{u}} {E : ArtinInputs.{u}}

open FiniteComparison

theorem symbol_dense (E : ArtinInputs.{u}) (z : Frobenius K) (A : Symbol z.v z.w)
    (U : Subgroup (ab z.w)) (hc : IsClosed (U : Set (ab z.w)))
    (h : ∀ x, A.recMap x ∈ U) (y : ab z.w) : y ∈ U := by
  obtain ⟨x,rfl⟩ := (show Function.Surjective (proj z.w) from
    QuotientGroup.mk'_surjective _) y
  have hi : Continuous (proj z.w) := QuotientGroup.continuous_mk
  by_contra hx
  obtain ⟨g,hg,ht⟩ := LocalWD.approximate E z (hc.preimage hi).isOpen_compl x hx
  apply ht
  let t : group z := ⟨g.val,hg⟩
  have he := weil_value z A t
  change A.recMap (weilInverse z A t) = proj z.w g at he
  change proj z.w g ∈ U
  rw [← he]
  exact h _

theorem unit_character (E : ArtinInputs.{u}) (z : Frobenius K) (A : Symbol z.v z.w) :
    ∃ f : ab z.w →* (O z.v)ˣ, Continuous f ∧ ∀ x, f (A.recMap x) = unitPart z.v x := by
  haveI := units_compact (O z.v)
  have hg : ∀ x, ∃ y, (x,y) ∈ graph (unitPairs A) := by
    apply FiniteComparison.onto
    intro U hc h
    exact symbol_dense E z A U hc (fun t ↦ h _ _ ⟨t,rfl⟩)
  obtain ⟨f,hf,he⟩ := realize hg (unit_graph_separated A)
  exact ⟨f,hf,fun x ↦ (he _ _).mp (member ⟨x,rfl⟩)⟩

end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.TheLubinTateNormalization
section


/-! # The geometric symbol on units and a uniformizer characterizes the local line -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 440000

open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {z : Frobenius K} {P : Family.{u}} {E : ArtinInputs.{u}}

open FiniteComparison

/-- With geometric reciprocity the Lubin–Tate character is the identity
on units and trivial on the chosen uniformizer. -/
structure LTCharacter (A : Symbol v w) where
  χ : ab w →* (O v)ˣ
  continuous : Continuous χ
  units : ∀ u, χ (A.recMap (toField v u)) = u
  uniformizer : χ (A.recMap (panel v).uniformizer) = 1

namespace LTCharacter
variable {A : Symbol v w} (B : LTCharacter A)

def choose (E : ArtinInputs.{u}) (z : Frobenius K) (A : Symbol z.v z.w) :
    LTCharacter A := by
  let h := unit_character E z A
  refine ⟨h.choose,h.choose_spec.1,fun u ↦ (h.choose_spec.2 _).trans (left _ u),?_⟩
  rw [h.choose_spec.2]
  apply faithful z.v
  rw [unit_formula,(panelVal z.v).uniformizer,zpow_one,div_self',map_one]

theorem on_field (B : LTCharacter A) (x : (panel v).Fˣ) : B.χ (A.recMap x) = unitPart v x := by
  conv_rhs => rw [← B.units (unitPart v x)]
  rw [unit_formula,map_div,map_zpow,map_div,map_zpow,B.uniformizer,one_zpow,div_one]

theorem unique (E : ArtinInputs.{u}) (z : Frobenius K) {A : Symbol z.v z.w}
    (B B' : LTCharacter A) : B.χ = B'.χ := by
  apply MonoidHom.ext
  intro y
  exact symbol_dense E z A (B.χ.eqLocus B'.χ) (isClosed_eq B.continuous B'.continuous)
    (fun x ↦ (B.on_field x).trans (B'.on_field x).symm) y

end LTCharacter

end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.InverseLubinTateOnEveryWeilElement
section



/-! # One unit-valued Lubin–Tate character at every embedding -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 440000

open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {z : Frobenius K} {P : Family.{u}} {E : ArtinInputs.{u}}

open FiniteComparison

open Isobaric Periods.LocalComparison
variable {S F : Type u} [Field F] {D : S → (panel z.v).Fˣ →* Fˣ}
namespace LTCharacter
variable (B : LTCharacter (P.atPlace z.v z.w z.frob.1))

def inverseAt (B : LTCharacter (P.atPlace z.v z.w z.frob.1))
    (d : (panel z.v).Fˣ →* Fˣ) : decomp z.w →* Fˣ :=
  (d.comp ((toField z.v).comp (B.χ.comp (proj z.w))))⁻¹

theorem on_test (i : S) (g : decomp z.w) (n : ℤ) (x : S → Fˣ)
    (h : tests P.weilSystem z D g n x) :
    B.inverseAt (D i) g = D i (panel z.v).uniformizer ^ n / x i := by
  obtain ⟨b,rfl,rfl,rfl⟩ := h
  change (D i (toField z.v (B.χ (fromWeil z b))))⁻¹ = _
  rw [← P.formula z b,B.on_field,unit_formula,map_div,map_zpow,inv_div]

theorem continuous_at [TopologicalSpace F] (d : (panel z.v).Fˣ →* Fˣ)
    (hd : Continuous (fun t : (O z.v)ˣ ↦ (d (toField z.v t)).val)) :
    Continuous (values (B.inverseAt d)) := by
  have h := hd.comp (B.continuous.comp (show Continuous (proj z.w) from QuotientGroup.continuous_mk)).inv
  convert h using 1
  funext t
  change ((d (toField z.v (B.χ (proj z.w t))))⁻¹).val =
    (d (toField z.v (B.χ (proj z.w t))⁻¹)).val
  rw [map_inv,map_inv]

end LTCharacter

end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.RecoveringTheLocalCharacterFromTheDecompositionGroup
section




/-! # The normalized character through the identification of decomposition groups -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart

variable (A : CompleteSymbol (O v)) (C : Chart v w) (hw : Above w v)
    (U : LTCharacter (A.symbol C hw))

def LTCharacter.localize : LocalUnit (O v) A (π v) (π_irreducible v) where
  χ := U.χ.comp (abEquiv (C.onto hw)).toMulEquiv.toMonoidHom
  continuous := U.continuous.comp (abEquiv (C.onto hw)).continuous
  units u := by rw [unitsInto_place]; exact U.units u
  uniformizer := by rw [uniformizer_place]; exact U.uniformizer

theorem LTCharacter.localize_dual (g : decomp w) :
    (U.localize A C hw).dual ((C.onto hw).symm g) = ((toField v) (U.χ (proj w g)))⁻¹ := by
  change ((toField v) (U.χ (proj w (C.onto hw ((C.onto hw).symm g)))))⁻¹ = _
  rw [ContinuousMulEquiv.apply_symm_apply]
end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end
