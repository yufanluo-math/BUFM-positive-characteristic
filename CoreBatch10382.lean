import CoreBatch10376
import CoreBatch10004
import CoreBatch00198
import CoreBatch10353


-- Positive.FieldAtConjugatePlace
section


/-! # Extension of a conjugation map to the local fraction fields -/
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
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace ConjugateArtin

namespace Over
variable (h : Over J v w)

def field (h : Over J v w) : fieldAt v ≃+* fieldAt w :=
  IsFractionRing.ringEquivOfRingEquiv h.whole

theorem field_val (a : integers v) :
    h.field a.val = (h.whole a).val :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap h.whole a

theorem field_continuous : Continuous h.field := by
  have he : IsOpenEmbedding (Subtype.val : integers v → fieldAt v) :=
    (Valued.valuationSubring_isOpen (fieldAt v)).isOpenEmbedding_subtypeVal
  have hc : Continuous h.whole :=
    (equiv_continuous w).comp (h.continuous.comp (symm_continuous v))
  have hf : h.field ∘ (Subtype.val : integers v → fieldAt v) = fun a ↦ (h.whole a).val :=
    funext h.field_val
  apply continuous_of_continuousAt_zero h.field
  exact (he.continuousAt_iff (x:=(0 : integers v)) (g:=h.field)).mp
    (show ContinuousAt (h.field ∘ Subtype.val) (0 : integers v) by
      rw [hf]
      exact (continuous_subtype_val.comp hc).continuousAt)

theorem field_global (x : L) : h.field (intoField v x) = intoField w (J x) := by
  have he : h.field.toRingHom.comp (intoField v) = (intoField w).comp J.toRingHom := by
    apply IsFractionRing.ringHom_ext (A:=𝓞 L)
    intro a
    change h.field (intoRing v a).val = (intoRing w (RingOfIntegers.mapRingHom J a)).val
    rw [field_val,← equiv_incl,← equiv_incl]
    change (FiniteUnits.equiv w (h.ring ((FiniteUnits.equiv v).symm
      (FiniteUnits.equiv v (PlaceRing.incl v.val a))))).val = _
    rw [RingEquiv.symm_apply_apply]
    rfl
  exact DFunLike.congr_fun he x

end Over

end ConjugateArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.IdeleBaseLocalField
section



/-! # The canonical embedding of a finite completion in an extension -/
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
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace IdeleBase
variable {u₀ : Place F} {u₁ : Place L} (h : Reduction.below F u₁ = u₀)


def integral (h : Reduction.below F u₁ = u₀) : integers u₀ →+* integers u₁ :=
  (FiniteUnits.equiv u₁).toRingHom.comp
    ((Split.onO h).comp (FiniteUnits.equiv u₀).symm.toRingHom)

theorem integral_cts : Continuous (integral h) :=
  (equiv_continuous u₁).comp ((Split.cont h).comp (symm_continuous u₀))

theorem integral_inj : Function.Injective (integral h) :=
  (FiniteUnits.equiv u₁).injective.comp
    ((Split.injective h).comp (FiniteUnits.equiv u₀).symm.injective)

theorem integral_local : IsLocalHom (integral h) := by
  constructor
  intro x hx
  have hy : IsUnit (Split.onO h ((FiniteUnits.equiv u₀).symm x)) := by
    have e := hx.map (FiniteUnits.equiv u₁).symm
    change IsUnit ((FiniteUnits.equiv u₁).symm (FiniteUnits.equiv u₁ _)) at e
    rwa [RingEquiv.symm_apply_apply] at e
  have hz := (IsLocalHom.map_nonunit _ hy).map (FiniteUnits.equiv u₀)
  rwa [RingEquiv.apply_symm_apply] at hz

def fields (h : Reduction.below F u₁ = u₀) : fieldAt u₀ →+* fieldAt u₁ :=
  IsFractionRing.lift (g:=(algebraMap (integers u₁) (fieldAt u₁)).comp (integral h))
    ((IsFractionRing.injective (integers u₁) (fieldAt u₁)).comp (integral_inj h))

theorem on_integer (a : integers u₀) :
    fields h a.val = (integral h a).val :=
  IsFractionRing.lift_algebraMap (K:=fieldAt u₀)
    (g:=(algebraMap (integers u₁) (fieldAt u₁)).comp (integral h))
    ((IsFractionRing.injective (integers u₁) (fieldAt u₁)).comp (integral_inj h)) a

theorem fields_cts : Continuous (fields h) := by
  have he : IsOpenEmbedding (Subtype.val : integers u₀ → fieldAt u₀) :=
    (Valued.valuationSubring_isOpen (fieldAt u₀)).isOpenEmbedding_subtypeVal
  apply continuous_of_continuousAt_zero (fields h)
  apply (he.continuousAt_iff (x:=(0 : integers u₀)) (g:=fields h)).mp
  rw [show fields h ∘ Subtype.val = (fun a : integers u₀ ↦ (integral h a).val) from
    funext (on_integer h)]
  exact (continuous_subtype_val.comp (integral_cts h)).continuousAt

end IdeleBase
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.LocalIntegralReflection
section


/-! # Reflection of local integrality and the formula on the ground field -/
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
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace IdeleBase
variable {u₀ : Place F} {u₁ : Place L} (h : Reduction.below F u₁ = u₀)


theorem reflects (x : fieldAt u₀) :
    fields h x ∈ (spectrum u₁).adicCompletionIntegers L ↔
      x ∈ (spectrum u₀).adicCompletionIntegers F := by
  constructor
  · intro hx
    rcases ((spectrum u₀).adicCompletionIntegers F).mem_or_inv_mem x with hx' | hx'
    · exact hx'
    by_cases e : x = 0
    · rw [e]
      exact zero_mem _
    let a : integers u₀ := ⟨_,hx'⟩
    haveI := integral_local h
    have ha : IsUnit (integral h a) := by
      apply isUnit_iff_exists_inv.mpr
      refine ⟨⟨_,hx⟩,Subtype.ext ?_⟩
      change (integral h a).val * fields h x = 1
      rw [← on_integer,← map_mul]
      change fields h (x⁻¹*x) = 1
      rw [inv_mul_cancel₀ e,map_one]
    obtain ⟨b,hb⟩ := (IsLocalHom.map_nonunit _ ha).exists_right_inv
    have he : x⁻¹ * b.val = 1 := congrArg Subtype.val hb
    have hb' : x = b.val := by
      rw [← mul_one x,← he,← mul_assoc,mul_inv_cancel₀ e,one_mul]
    exact hb'.symm ▸ b.prop
  intro hx
  exact (on_integer h ⟨_,hx⟩).symm ▸ (integral h ⟨_,hx⟩).prop

theorem global (x : F) :
    fields h (intoField u₀ x) = intoField u₁ (algebraMap F L x) := by
  have he : (fields h).comp (intoField u₀) = (intoField u₁).comp (algebraMap F L) := by
    apply IsFractionRing.ringHom_ext (A:=𝓞 F)
    intro a
    change fields h (intoRing u₀ a).val = (intoRing u₁ (Split.basic F L a)).val
    rw [on_integer,← equiv_incl,← equiv_incl]
    change (FiniteUnits.equiv u₁ (Split.onO h ((FiniteUnits.equiv u₀).symm
      (FiniteUnits.equiv u₀ (PlaceRing.incl u₀.val a))))).val = _
    rw [RingEquiv.symm_apply_apply]
    rfl
  exact DFunLike.congr_fun he x

end IdeleBase
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.IdeleBaseExtension
section


/-! # The map of finite adeles for any number field extension -/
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
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace IdeleBase
variable {u₀ : Place F} {u₁ : Place L} (h : Reduction.below F u₁ = u₀)


theorem places_onto (F L : Type u) [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] : Function.Surjective (Reduction.below (L:=L) F) := by
  intro v
  let P : Ideal (𝓞 F) := v.val
  haveI : P.IsPrime := v.prop.1
  have hi : Function.Injective (algebraMap (𝓞 F) (𝓞 L)) :=
    fun _ _ h ↦ Subtype.ext ((algebraMap F L).injective (congrArg Subtype.val h))
  have hi' := Ideal.comap_bot_of_injective _ hi
  obtain ⟨q,_,hp,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P ⊥
    (hi'.le.trans bot_le)
  refine ⟨⟨q,hp,?_⟩,Subtype.ext he⟩
  rintro rfl
  exact v.prop.2 (he.symm.trans hi')

abbrev down (F : Type u) [Field F] [NumberField F] [Algebra F L] (i : HeightOneSpectrum (𝓞 L)) :=
  Reduction.below F (FiniteUnits.place i)

theorem restricted (F L : Type u) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x : FiniteAdeleRing (𝓞 F) F) :
    ∀ᶠ i : HeightOneSpectrum (𝓞 L) in cofinite,
      x (spectrum (down F i)) ∈ (spectrum (down F i)).adicCompletionIntegers F := by
  have hi : Function.Injective (spectrum (D:=F)) :=
    fun _ _ e ↦ Subtype.ext (congrArg (·.asIdeal) e)
  have hj : Function.Injective (FiniteUnits.place (D:=L)) :=
    fun _ _ e ↦ HeightOneSpectrum.ext (congrArg Subtype.val e)
  exact eventually_cofinite.mpr ((above_finite (L:=L)
    ((eventually_cofinite.mp x.property).preimage hi.injOn)).preimage hj.injOn)

abbrev send (F L : Type u) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (i : HeightOneSpectrum (𝓞 L)) : fieldAt (down F i) →+* fieldAt (FiniteUnits.place i) :=
  fields rfl

def adeles (F L : Type u) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] :
    FiniteAdeleRing (𝓞 F) F →+* FiniteAdeleRing (𝓞 L) L where
  toFun x := ⟨fun i ↦ send F L i (x (spectrum (down F i))),by
    filter_upwards [restricted F L x] with i hi
    exact (reflects (u₁:=FiniteUnits.place i) (u₀:=down F i) rfl _).mpr hi⟩
  map_one' := FiniteAdeleRing.ext L fun i ↦ map_one (send F L i)
  map_zero' := FiniteAdeleRing.ext L fun i ↦ map_zero (send F L i)
  map_mul' x y := FiniteAdeleRing.ext L fun i ↦
    map_mul (send F L i) (x (spectrum (down F i))) (y (spectrum (down F i)))
  map_add' x y := FiniteAdeleRing.ext L fun i ↦
    map_add (send F L i) (x (spectrum (down F i))) (y (spectrum (down F i)))

def base (F L : Type u) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] :
    Ideles F →* Ideles L := Units.map (adeles F L).toMonoidHom

end IdeleBase
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CMActionOnAdeles
section


/-! # An automorphism of the finite adeles induced by a field automorphism -/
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
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace ConjugateArtin

def source (J : L ≃ₐ[ℚ] L) (w : Place L) := moved J.symm.toRingEquiv w

theorem source_over (J : L ≃ₐ[ℚ] L) (w : Place L) : Over J (source J w) w :=
  (over_moved J.symm w).symm

abbrev before (J : L ≃ₐ[ℚ] L) (i : HeightOneSpectrum (𝓞 L)) :=
  spectrum (source J (FiniteUnits.place i))

theorem before_injective (J : L ≃ₐ[ℚ] L) : Function.Injective (before J) := by
  intro i j he
  have hi : source J (FiniteUnits.place i) = source J (FiniteUnits.place j) :=
    Subtype.ext (congrArg (·.asIdeal) he)
  have h := moved_injective J.symm.toRingEquiv hi
  exact HeightOneSpectrum.ext (congrArg Subtype.val h)

def send (J : L ≃ₐ[ℚ] L) (x : FiniteAdeleRing (𝓞 L) L) : FiniteAdeleRing (𝓞 L) L :=
  ⟨fun i ↦ (source_over J (FiniteUnits.place i)).field (x (before J i)),by
    have ha : ∀ᶠ i in cofinite, x (before J i) ∈ (before J i).adicCompletionIntegers L :=
      eventually_cofinite.mpr ((eventually_cofinite.mp x.property).preimage (before_injective J).injOn)
    filter_upwards [ha] with i hi
    exact ((source_over J (FiniteUnits.place i)).field_val ⟨_,hi⟩).symm ▸
      ((source_over J (FiniteUnits.place i)).whole ⟨_,hi⟩).prop⟩

def transform (J : L ≃ₐ[ℚ] L) : FiniteAdeleRing (𝓞 L) L →+* FiniteAdeleRing (𝓞 L) L where
  toFun := send J
  map_one' := FiniteAdeleRing.ext L fun i ↦ map_one (source_over J (FiniteUnits.place i)).field
  map_zero' := FiniteAdeleRing.ext L fun i ↦ map_zero (source_over J (FiniteUnits.place i)).field
  map_mul' x y := FiniteAdeleRing.ext L fun i ↦
    map_mul (source_over J (FiniteUnits.place i)).field (x (before J i)) (y (before J i))
  map_add' x y := FiniteAdeleRing.ext L fun i ↦
    map_add (source_over J (FiniteUnits.place i)).field (x (before J i)) (y (before J i))

def move (J : L ≃ₐ[ℚ] L) : Ideles L →* Ideles L :=
  Units.map (transform J).toMonoidHom

theorem move_on_components (h : Over J v w) (x : Ideles L) :
    (component w (move J x)).val = h.field (component v x).val := by
  have et : v = source J w := (source_over J w).symm.unique h.symm
  subst v
  rfl

end ConjugateArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CMActionLaws
section


/-! # Continuity and involutivity of CM conjugation on the finite ideles -/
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
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace ConjugateArtin

theorem on_diagonal (J : L ≃ₐ[ℚ] L) (x : Lˣ) :
    move J (diagonal L x) = diagonal L (Dwork.Hecke.conjugate J x) := by
  apply components
  intro w
  rw [move_on_components (source_over J w),component_diagonal,component_diagonal,
    Over.field_global]
  rfl

theorem twice (hr : ActsAsConjugation J) (x : L) : J (J x) = x := by
  let i := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
  apply i.injective
  rw [hr,hr]
  exact star_star _

theorem Over.back (h : Over J v w) (hr : ActsAsConjugation J) : Over J w v := by
  intro x
  rw [h]
  have he : RingOfIntegers.mapRingHom J (RingOfIntegers.mapRingHom J x) = x :=
    Subtype.ext (twice hr _)
  rw [he]

theorem Over.square (h : Over J v w) (hr : ActsAsConjugation J) :
    h.field ∘ (h.back hr).field = id := by
  apply (SplitPlace.dense w).equalizer (h.field_continuous.comp (h.back hr).field_continuous)
    continuous_id
  funext x
  change h.field ((h.back hr).field (intoField w x)) = intoField w x
  rw [field_global,field_global,twice hr]

theorem move_twice (hr : ActsAsConjugation J) : Function.Involutive (move J) := by
  intro x
  apply components
  intro w
  let h := source_over J w
  rw [move_on_components h,move_on_components (h.back hr)]
  exact congrFun (h.square hr) _

theorem move_continuous (J : L ≃ₐ[ℚ] L) : Continuous (move J) := by
  let f (t : ∀ v : Place L, (integers v)ˣ) := fun w ↦
    (source_over J w).units (t (source J w))
  have hc : Continuous f :=
    continuous_pi fun w ↦ (source_over J w).unit_map.comp (continuous_apply _)
  have he : move J ∘ integralUnits L = integralUnits L ∘ f := by
    funext t
    apply components
    intro w
    refine (move_on_components (source_over J w) (integralUnits L t)).trans ?_
    exact (source_over J w).field_val (t (source J w)).val
  haveI := top_ideles L
  apply continuous_of_continuousAt_one (move J)
  rw [← map_one (integralUnits L),← (integralUnits_open L).continuousAt_iff,he]
  exact ((integralUnits_open L).continuous.comp hc).continuousAt

end ConjugateArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.OrderOnIdeleFactors
section


/-! # The discrete order of an arbitrary local component -/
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
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace IdeleOrder

def identify (v : Place L) : (panel v).Fˣ ≃* (fieldAt v)ˣ :=
  Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv (K:=FractionRing (O v))
    (L:=fieldAt v) (FiniteUnits.equiv v)).toMulEquiv

theorem identifies (v : Place L) (x : (O v)ˣ) :
    (identify v ((panel v).unitEmbed (unitsCopy v x))).val = (onUnits v x).val.val :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (K:=FractionRing (O v))
    (L:=fieldAt v) (FiniteUnits.equiv v) x.val

def ord (v : Place L) (x : (fieldAt v)ˣ) : ℤ :=
  (panelVal v).order ((identify v).symm x)

theorem mul (v : Place L) (x y : (fieldAt v)ˣ) :
    ord v (x*y) = ord v x + ord v y := by
  rw [ord,map_mul,(panelVal v).mul]
  rfl

theorem inv (v : Place L) (x : (fieldAt v)ˣ) : ord v x⁻¹ = -ord v x := by
  rw [ord,map_inv,(panelVal v).inverse]
  rfl

theorem ord_zero (v : Place L) (x : (fieldAt v)ˣ) :
    ord v x = 0 ↔ ∃ a : (integers v)ˣ, x.val = a.val.val := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := LocalWeil.unit_of_zero (panelVal v) _ h
    obtain ⟨b,rfl⟩ := (unitsCopy v).surjective a
    refine ⟨onUnits v b,?_⟩
    rw [← identifies,ha,MulEquiv.apply_symm_apply]
  rintro ⟨a,ha⟩
  obtain ⟨b,rfl⟩ := (onUnits v).surjective a
  have he : x = identify v ((panel v).unitEmbed (unitsCopy v b)) :=
    Units.ext (ha.trans (identifies v b).symm)
  rw [he,ord,MulEquiv.symm_apply_apply,(panelVal v).zero_units]

end IdeleOrder
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.FiniteIdeleDivisor
section


/-! # Finite support of the valuations of a finite idele -/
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
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace IdeleOrder

def values (t : Ideles L) (v : Place L) := ord v (component v t)

theorem zero_iff (t : Ideles L) :
    values t = 0 ↔ t ∈ (integralUnits L).range := by
  constructor
  · intro h
    choose a ha using fun v ↦ (ord_zero v (component v t)).mp (congrFun h v)
    exact ⟨a,ConjugateArtin.components (fun v ↦ (ha v).symm)⟩
  rintro ⟨a,rfl⟩
  funext v
  exact (ord_zero v _).mpr ⟨a v,rfl⟩

theorem eventually_integral (t : Ideles L) :
    ∀ᶠ v : Place L in cofinite, (component v t).val ∈ (spectrum v).adicCompletionIntegers L := by
  apply eventually_cofinite.mpr
  have hi : Function.Injective (spectrum (D:=L)) :=
    fun _ _ e ↦ Subtype.ext (congrArg (·.asIdeal) e)
  exact (eventually_cofinite.mp t.val.property).preimage hi.injOn

theorem support (t : Ideles L) : (Function.support (values t)).Finite := by
  apply (eventually_cofinite (p:=fun v ↦ values t v = 0)).mp
  filter_upwards [eventually_integral t,eventually_integral t⁻¹] with v h k
  refine (ord_zero v (component v t)).mpr ⟨⟨⟨_,h⟩,⟨_,k⟩,?_,?_⟩,rfl⟩
  · apply Subtype.ext
    change (component v t).val * (component v t⁻¹).val = 1
    rw [map_inv,Units.mul_inv]
  · apply Subtype.ext
    change (component v t⁻¹).val * (component v t).val = 1
    rw [map_inv,Units.inv_mul]

def divisor (t : Ideles L) : Place L →₀ ℤ := Finsupp.ofSupportFinite (values t) (support t)

theorem same {x y : Ideles L} (h : divisor x = divisor y) :
    x / y ∈ (integralUnits L).range := by
  apply (zero_iff _).mp
  funext v
  have he : values x v = values y v := DFunLike.congr_fun h v
  change ord v (component v (x / y)) = 0
  rw [div_eq_mul_inv,map_mul,map_inv,mul,inv]
  rw [← sub_eq_add_neg]
  exact sub_eq_zero.mpr he

end IdeleOrder
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CountableIdeleCosets
section




/-! # A countable covering of the finite ideles by compact cosets -/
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
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace IdeleOrder

theorem countable_places (L : Type u) [Field L] [NumberField L] : Countable (Place L) := by
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion (fun d : ℕ ↦ (RationalSet.finite L
    (Set.finite_singleton d)).countable)).mono ?_
  exact fun v _ ↦ Set.mem_iUnion.mpr ⟨Primes.below v,Set.mem_singleton _⟩

theorem cosets (L : Type u) [Field L] [NumberField L] :
    ∃ s : Set (Ideles L), s.Countable ∧ ∀ t : Ideles L,
      ∃ x ∈ s, t / x ∈ (integralUnits L).range := by
  haveI := countable_places L
  let V := Set.range (divisor (L:=L))
  choose a ha using fun i : V ↦ i.prop
  refine ⟨Set.range a,Set.countable_range _,fun t ↦ ?_⟩
  let i : V := ⟨divisor t,t,rfl⟩
  exact ⟨a i,Set.mem_range_self i,same (ha i).symm⟩

theorem sigma_compact (L : Type u) [Field L] [NumberField L] : SigmaCompactSpace (Ideles L) := by
  obtain ⟨s,hs,h⟩ := cosets L
  haveI := hs.to_subtype
  haveI := top_ideles L
  let Y (x : s) := (fun u ↦ u*x.val) '' Set.range (integralUnits L)
  have he : (⋃ x, Y x) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨a,ha,ht⟩ := h t
    exact Set.mem_iUnion.mpr ⟨⟨a,ha⟩,t/a,ht,div_mul_cancel _ _⟩
  apply isSigmaCompact_univ_iff.mp
  rw [← he]
  exact isSigmaCompact_iUnion Y fun x ↦
    ((compact_range L).image (continuous_id.mul continuous_const)).isSigmaCompact

end IdeleOrder
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.BaseChangeOfIdeleUnits
section



/-! # Local coordinates, principal elements and the integral subgroup under base extension -/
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
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace IdeleBase
variable {u₀ : Place F} {u₁ : Place L} (h : Reduction.below F u₁ = u₀)


variable (t : Ideles F)
theorem at_above : (component u₁ (base F L t)).val = fields h (component u₀ t).val := by
  subst u₀
  rfl

theorem injective (F L : Type u) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] :
    Function.Injective (base F L) := by
  intro x y e
  apply ConjugateArtin.components
  intro v
  obtain ⟨w,h⟩ := places_onto F L v
  apply (fields h).injective
  rw [← at_above,← at_above,e]

theorem on_diagonal (F L : Type u) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (x : Fˣ) : base F L (diagonal F x) = diagonal L (realIn F L x) := by
  apply ConjugateArtin.components
  intro w
  rw [at_above (u₀:=Reduction.below F w) rfl,component_diagonal,component_diagonal,global]
  rfl

theorem recover (hb : base F L t ∈ (integralUnits L).range) :
    t ∈ (integralUnits F).range := by
  have hi (x : Ideles F) (hx : base F L x ∈ (integralUnits L).range) (v : Place F) :
      (component v x).val ∈ (spectrum v).adicCompletionIntegers F := by
    obtain ⟨w,h⟩ := places_onto F L v
    obtain ⟨a,ha⟩ := hx
    rw [← reflects h,← at_above,← ha]
    exact (a w).val.prop
  apply (IdeleOrder.zero_iff t).mp
  funext v
  have hx := hi t hb v
  have hy := hi t⁻¹ (by rw [map_inv]; exact (integralUnits L).range.inv_mem hb) v
  refine (IdeleOrder.ord_zero v (component v t)).mpr ⟨⟨⟨_,hx⟩,⟨_,hy⟩,?_,?_⟩,rfl⟩
  · apply Subtype.ext
    change (component v t).val * (component v t⁻¹).val = 1
    rw [map_inv,Units.mul_inv]
  · apply Subtype.ext
    change (component v t⁻¹).val * (component v t).val = 1
    rw [map_inv,Units.inv_mul]

end IdeleBase
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.IntegralPrincipalIdeles
section


/-! # Integral and invertible principal finite ideles -/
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
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace IdeleOrder

abbrev adele (L : Type u) [Field L] [NumberField L] :=
  algebraMap L (FiniteAdeleRing (𝓞 L) L)

theorem integral_of_local {x : L} (h : adele L x ∈ Set.range (inclusion L)) :
    ∃ a : 𝓞 L, a.val = x := by
  obtain ⟨t,ht⟩ := h
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one (R:=𝓞 L) L x
  intro i
  let v := FiniteUnits.place i
  have e : (t v).val = intoField v x :=
    congrArg (fun b : FiniteAdeleRing (𝓞 L) L ↦ b i) ht
  change (spectrum v).valuation L x ≤ 1
  rw [← global_value,← e]
  exact (t v).prop

theorem integral_unit {x : Lˣ} (h : diagonal L x ∈ (integralUnits L).range) :
    ∃ u : (𝓞 L)ˣ, asUnit L u = x := by
  have integer (y : Lˣ) (hy : diagonal L y ∈ (integralUnits L).range) :
      ∃ a : 𝓞 L, a.val = y.val := by
    obtain ⟨t,he⟩ := hy
    exact integral_of_local ⟨fun v ↦ (t v).val,congrArg Units.val he⟩
  obtain ⟨a,ha⟩ := integer x h
  obtain ⟨b,hb⟩ := integer x⁻¹ (by rw [map_inv]; exact (integralUnits L).range.inv_mem h)
  have hab : a*b = 1 := by
    apply RingOfIntegers.ext
    change a.val * b.val = 1
    rw [ha,hb,Units.mul_inv]
  exact ⟨⟨a,b,hab,(mul_comm b a).trans hab⟩,Units.ext ha⟩

end IdeleOrder
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CompactPreimageAtOne
section


/-! # An embedding criterion from a compact inverse image of an identity neighborhood -/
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
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace IdeleBase
variable {u₀ : Place F} {u₁ : Place L} (h : Reduction.below F u₁ = u₀)


variable {X Y : Type u} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
    [IsTopologicalGroup X] [IsTopologicalGroup Y] [T2Space Y]

theorem induced (f : X →* Y) (hf : Continuous f) (hi : Function.Injective f)
    {V : Set Y} (ho : IsOpen V) (h₁ : 1 ∈ V) {K : Set X} (hk : IsCompact K)
    (h : f ⁻¹' V ⊆ K) : IsInducing f := by
  apply isInducing_iff_nhds.mpr
  intro x
  refine le_antisymm (map_le_iff_le_comap.mp (hf.tendsto x)) ?_
  intro U hu
  obtain ⟨T,hT,ht,hx⟩ := mem_nhds_iff.mp hu
  let Z := (fun a ↦ x * a) '' K
  let W := (fun y ↦ (f x)⁻¹ * y) ⁻¹' V
  have hw : W ∈ 𝓝 (f x) :=
    (ho.preimage (continuous_const.mul continuous_id)).mem_nhds
      (show (f x)⁻¹ * f x ∈ V by rwa [inv_mul_cancel])
  have hc : IsCompact Z := hk.image (continuous_const.mul continuous_id)
  have he : (f '' (Z \ T))ᶜ ∈ 𝓝 (f x) := by
    apply ((hc.diff ht).image hf).isClosed.isOpen_compl.mem_nhds
    rintro ⟨a,ha,e⟩
    exact ha.2 ((hi e).symm ▸ hx)
  refine Filter.mem_comap.mpr ⟨_,inter_mem hw he,?_⟩
  intro a ha
  have ha' : x⁻¹ * a ∈ K := h (show f (x⁻¹ * a) ∈ V by rw [map_mul,map_inv];exact ha.1)
  apply hT
  by_contra hn
  exact ha.2 ⟨a,⟨⟨_,ha',mul_inv_cancel_left _ _⟩,hn⟩,rfl⟩

end IdeleBase
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.IdeleCongruenceNeighborhood
section


/-! # Integral principal ideles in a rational congruence neighborhood -/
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
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace IdeleOrder

theorem near_zero {S : Type u} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    (V : Set S) (h : IsOpen V) (h₀ : 0 ∈ V) (a : S) :
    {t : Sˣ | (t.val - 1) * a ∈ V} ∈ 𝓝 1 := by
  have hc : Continuous (fun t : Sˣ ↦ (t.val - 1) * a) :=
    (Units.continuous_val.sub continuous_const).mul continuous_const
  exact (h.preimage hc).mem_nhds (by simpa using h₀)

def congruence (L : Type u) [Field L] [NumberField L] (q : ℕ) : Set (Ideles L) :=
  {t | (t.val - 1) * adele L (q : L)⁻¹ ∈ Set.range (inclusion L)}

theorem congruence_mem (L : Type u) [Field L] [NumberField L] (q : ℕ) :
    congruence L q ∈ 𝓝 1 := by
  exact near_zero _ (inclusion_open L).isOpen_range
    ⟨0,FiniteAdeleRing.ext L (fun _ ↦ rfl)⟩ _

theorem congruence_on_units {q : ℕ} (hq : q.Prime) {x : Lˣ}
    (hu : diagonal L x ∈ (integralUnits L).range) (h : diagonal L x ∈ congruence L q) :
    ∃ u : (𝓞 L)ˣ, asUnit L u = x ∧ (q : 𝓞 L) ∣ u.val - 1 := by
  obtain ⟨u,rfl⟩ := integral_unit hu
  have hi : adele L ((u.val.val - 1) * (q : L)⁻¹) ∈ Set.range (inclusion L) := by
    rw [map_mul,map_sub,map_one]
    exact h
  obtain ⟨b,hb⟩ := integral_of_local hi
  refine ⟨u,rfl,b,?_⟩
  apply IsFractionRing.injective (𝓞 L) L
  rw [map_mul,map_natCast,map_sub,map_one]
  change u.val.val - 1 = (q : L) * b.val
  rw [hb,mul_comm (q : L),mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq.ne_zero),mul_one]

end IdeleOrder
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.IdeleBaseTopology
section


/-! # The finite idele embedding has the induced topology -/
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
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace IdeleBase
variable {u₀ : Place F} {u₁ : Place L} (h : Reduction.below F u₁ = u₀)


def localUnits (h : Reduction.below F u₁ = u₀) : (integers u₀)ˣ →* (integers u₁)ˣ :=
  Units.map (integral h).toMonoidHom

theorem unit_cts : Continuous (localUnits h) :=
  Units.continuous_iff.mpr
    ⟨(integral_cts h).comp Units.continuous_val,(integral_cts h).comp Units.continuous_coe_inv⟩

variable (F L)
theorem continuous_base : Continuous (base F L) := by
  let f (t : ∀ v : Place F, (integers v)ˣ) := fun w : Place L ↦
    localUnits (u₁:=w) (u₀:=Reduction.below F w) rfl (t (Reduction.below F w))
  have hc : Continuous f :=
    continuous_pi fun w ↦ (unit_cts _).comp (continuous_apply (Reduction.below F w))
  have he : base F L ∘ integralUnits F = integralUnits L ∘ f := by
    funext t
    apply ConjugateArtin.components
    intro w
    refine (at_above (u₀:=Reduction.below F w) rfl (integralUnits F t)).trans ?_
    exact on_integer rfl (t (Reduction.below F w)).val
  haveI := top_ideles F
  haveI := top_ideles L
  apply continuous_of_continuousAt_one (base F L)
  rw [← map_one (integralUnits F),← (integralUnits_open F).continuousAt_iff,he]
  exact ((integralUnits_open L).continuous.comp hc).continuousAt

theorem topology : IsInducing (base F L) := by
  haveI := top_ideles F
  haveI := top_ideles L
  exact induced (base F L) (continuous_base (F:=F) (L:=L)) (injective F L)
    (integralUnits_open L).isOpen_range ⟨1,map_one _⟩ (compact_range F)
    (fun t h ↦ recover t h)

end IdeleBase
end BUFM.PositiveBG.SinglePlace.Induction

end
end
