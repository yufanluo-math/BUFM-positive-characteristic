import CoreBatch10786
import CoreBatch10842
import CoreBatch10784
import CoreBatch10317
import Packed743.B0052
import CoreBatch10016
import CoreBatch00447
import Extended755.E056
import Packed743.B0063
import CoreBatch10835


-- Extended755.E261
section




/-! # Local twisting from the discrete correspondence for global characters -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open LocalSegments LocalComparison.Common LinearLabels LinearLabels.Simultaneous
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
open Infinity SinglePlace.Induction
open scoped Classical
universe u
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 850000
variable {K : Type u} [Field K] [NumberField K] {b : Place K} {n : ℕ} {z : Frobenius K}

/-- The discrete twist formula for global characters is enough to recover
the full local statement. The twist is fixed on the whole inertia group. -/
theorem discrete_twist (P : DirectArtin.Family.{u}) (E : ArtinInputs.{u})
    (M : Models.{u})
    (H : ∀ C : ClassChar K, discreteCharacter M P.weilSystem b C.fin)
    (D : Parameter (reference b) n) (hn : 0 < n) (hd : D.FrobeniusSemisimple)
    (hm : D.N ^ (n-1) ≠ 0) :
    ∃ (C : ClassChar K) (V : Parameter (reference b) n),
      V.FrobeniusSemisimple ∧ V.label.special ∧
      smoothTwist C.fin (onFin M V) (onFin M D) ∧
      parameterCode D = Scaling.automorphism
        (operatorCharacter P.weilSystem C.fin b) (parameterCode V) := by
  obtain ⟨C,hC,_⟩ := global_character P E D hn hm
  let χ := pull P.weilSystem C.fin (reference b)
  let V := strip D χ hC
  have hv := strip_normal D χ hC hd
  have he := recover_code P D C hC
  obtain ⟨U,_,ht,hu⟩ := H C hn V hv (full_indecomposable V hn hm)
  have eq := label_of_parameterCode (hu.trans he.symm)
  have hM : onFin M U = onFin M D := by
    unfold onFin finLabel
    rw [eq]
  rw [hM] at ht
  exact ⟨C,V,hv,strip_special D χ hC hn hm,ht,he⟩

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
end
end


-- Extended755.E262
section



/-! # The character on the determinant is smooth including at ramified places -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open LocalSegments LocalComparison.Common LinearLabels LinearLabels.Simultaneous
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
open Infinity SinglePlace.Induction
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents
open Primes.Marking.Ambient.Projection
open Jacquet Control.Steinberg DirectArtin FiniteUnits OrdinaryGrading
open scoped Classical
universe u
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 850000
variable {K : Type u} [Field K] [NumberField K] {b : Place K} {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]

theorem lc_from_open {G H Y : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [Monoid Y]
    (i : H →* G) (hi : IsOpenEmbedding i) (a : G →* Y)
    (ha : IsLocallyConstant (a.comp i)) : IsLocallyConstant a := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨U,hU,hu,h⟩ := (IsLocallyConstant.iff_exists_open _).mp ha 1
  refine ⟨(fun y ↦ y * x⁻¹) ⁻¹' (i '' U),
    (hi.isOpenMap U hU).preimage (continuous_id.mul continuous_const),
    ⟨1,hu,by change i 1 = x * x⁻¹; rw [map_one,mul_inv_cancel]⟩,?_⟩
  rintro y ⟨t,ht,he⟩
  have ht' : a (i t) = 1 := (h t ht).trans (map_one _)
  rw [show y = i t * x from (mul_inv_eq_iff_eq_mul.mp he.symm),map_mul,ht',one_mul]

def localScalar (C : ClassChar K) (b : Place K) : (panel b).Fˣ →* ULift.{u} ℂ where
  toFun x := ULift.up (C.fin (slot b x)).val
  map_one' := by rw [map_one,map_one]; rfl
  map_mul' x y := by rw [map_mul,map_mul]; rfl

theorem smooth_units_slot (b : Place K) :
    Continuous (fun x : (O b)ˣ ↦ single b (onUnits b x)) := by
  have hc : Continuous (onUnits b) := by
    apply Units.continuous_iff.mpr
    exact ⟨(FiniteUnits.equiv_continuous b).comp Units.continuous_val,
      (FiniteUnits.equiv_continuous b).comp Units.continuous_coe_inv⟩
  exact (integralUnits_open K).continuous.comp
    ((UnitProduct.continuous_single (U:=fun v : Place K ↦ (integers v)ˣ) b).comp hc)

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open LocalSegments LocalComparison.Common LinearLabels LinearLabels.Simultaneous
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
open Infinity SinglePlace.Induction
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents
open Primes.Marking.Ambient.Projection
open Jacquet Control.Steinberg DirectArtin FiniteUnits OrdinaryGrading
open scoped Classical
universe u
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 850000
variable {K : Type u} [Field K] [NumberField K] {b : Place K} {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]

theorem smooth_product (C : ClassChar K) (η : (panel b).Fˣ →* ULift.{u} ℂ)
    (hη : ∀ x : (panel b).Fˣ, x.val ∈ (panel b).O → x.inv ∈ (panel b).O → η x = 1) :
    letI := (placeTopology b).top
    IsLocallyConstant (localScalar C b * η) := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  apply lc_from_open (toField b) (openUnits b)
  have h : ⇑((localScalar C b * η).comp (toField b)) =
      (fun c : ℂˣ ↦ (ULift.up c.val : ULift.{u} ℂ)) ∘
        C.fin ∘ (fun x : (O b)ˣ ↦ single b (onUnits b x)) := by
    funext x
    have e : η (toField b x) = 1 :=
      hη _ ((unitsCopy b x).val.prop) ((unitsCopy b x).inv.prop)
    rw [MonoidHom.comp_apply,MonoidHom.mul_apply,e,mul_one]
    change ULift.up (C.fin (slot b ((panel b).unitEmbed (unitsCopy b x)))).val = _
    rw [slot_unit]
    rfl
  rw [h]
  exact (C.smooth.comp_continuous (smooth_units_slot b)).comp _

/-- The usual quotient on complete flags with a smooth character on the
determinant. The character may be ramified. -/
def SteinbergTwist (V : LocalSpace (panel b) ι) : Prop :=
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  ∃ χ : (panel b).Fˣ →* ULift.{u} ℂ, IsLocallyConstant χ ∧
    ∃ e : Rect.special (Control.Steinberg.lower ι (panel b).F) (Rect.steps ι (panel b).F) (ULift.{u} ℂ) ≃ₗ[ULift.{u} ℂ] V.space,
    ∀ g x, e (Rect.twisted _ _ (χ.comp GeneralLinearGroup.det) g x) = V.r g (e x)

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
end
end


-- Extended755.E263
section


/-! # Twisting the complete flag quotient and transporting it to the given representation -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open LocalSegments LocalComparison.Common LinearLabels LinearLabels.Simultaneous
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
open Infinity SinglePlace.Induction
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents
open Primes.Marking.Ambient.Projection
open Jacquet Control.Steinberg DirectArtin FiniteUnits OrdinaryGrading
open scoped Classical
universe u
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 850000
variable {K : Type u} [Field K] [NumberField K] {b : Place K} {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]

theorem twist_flags {V W : LocalSpace (panel b) ι} (C : ClassChar K)
    (hv : letI := (placeTopology b).top
          letI := (placeTopology b).ring
          Rect.IsSteinberg (panel b).O V.r)
    (h : smoothTwist C.fin V W) : SteinbergTwist W := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  obtain ⟨η,hη,e,he⟩ := hv
  obtain ⟨f,hf⟩ := h
  refine ⟨localScalar C b * η,smooth_product C η hη,e.trans f,fun g x ↦ ?_⟩
  have eq : Rect.twisted (Control.Steinberg.lower ι (panel b).F) (Rect.steps ι (panel b).F)
      ((localScalar C b * η).comp GeneralLinearGroup.det) g x =
      localScalar C b (GeneralLinearGroup.det g) •
        Rect.twisted _ _ (η.comp GeneralLinearGroup.det) g x := by
    rw [twisted_apply_one,twisted_apply_one _ _ (η.comp GeneralLinearGroup.det),
      smul_smul,MonoidHom.comp_apply,MonoidHom.mul_apply,MonoidHom.comp_apply]
  rw [eq,LinearEquiv.map_smul,LinearEquiv.trans_apply,he,LinearEquiv.trans_apply,hf]
  rfl

theorem SteinbergTwist.transport {V W : LocalSpace (panel b) ι}
    (h : SteinbergTwist V) (f : V.space ≃ₗ[ULift.{u} ℂ] W.space)
    (hf : ∀ g x, f (V.r g x) = W.r g (f x)) : SteinbergTwist W := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  obtain ⟨χ,hχ,e,he⟩ := h
  refine ⟨χ,hχ,e.trans f,fun g x ↦ ?_⟩
  rw [LinearEquiv.trans_apply,he,hf,LinearEquiv.trans_apply]

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
end
end


-- Extended755.E264
section



/-! # The actual local representation from its forward parameter -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open LocalSegments LocalComparison.Common LinearLabels LinearLabels.Simultaneous
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
open Infinity SinglePlace.Induction
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents
open Primes.Marking.Ambient.Projection
open Jacquet Control.Steinberg DirectArtin FiniteUnits OrdinaryGrading
open scoped Classical
universe u
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 850000
variable {K : Type u} [Field K] [NumberField K] {b : Place K} {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]

theorem special_fin {D : Parameter (reference b) n} (h : D.label.special) :
    (finLabel D).special := by
  have H {m l : ℕ} (e : m = l) (p : Parameter.LocalClass (reference b) m)
      (hp : p.special) : (cardChange e p).special := by
    subst l
    exact hp
  exact H _ _ h

/-- In the specified local correspondence a maximal monodromy operator
determines an actual smooth twist of the complete flag quotient. -/
theorem model_steinberg (P : DirectArtin.Family.{u}) (E : ArtinInputs.{u})
    (M : LocalFactors.Correspondence.{u})
    (H : ∀ C : ClassChar K, discreteCharacter M.models P.weilSystem b C.fin)
    (D : Parameter (reference b) n) (hn : 0 < n) (hd : D.FrobeniusSemisimple)
    (hm : D.N ^ (n-1) ≠ 0) : SteinbergTwist (onFin M.models D) := by
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨ULift.up ⟨0,hn⟩⟩
  obtain ⟨C,V,_,hv,ht,_⟩ := discrete_twist P E M.models H D hn hd hm
  exact twist_flags C ((M.local_test (ι:=ULift.{u} (Fin n)) b _).special (special_fin hv)) ht

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open LocalSegments LocalComparison.Common LinearLabels LinearLabels.Simultaneous
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
open Infinity SinglePlace.Induction
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents
open Primes.Marking.Ambient.Projection
open Jacquet Control.Steinberg DirectArtin FiniteUnits OrdinaryGrading
open scoped Classical
universe u
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 850000
variable {K : Type u} [Field K] [NumberField K] {b : Place K} {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]

/-- The flag quotient is identified with the initial representation
itself by the forward map for the same local correspondence. -/
theorem forward_steinberg (P : DirectArtin.Family.{u}) (E : ArtinInputs.{u})
    (T : Bijections P.weilSystem) (B : LocalTheorems.{u})
    (H : ∀ C : ClassChar K, discreteCharacter (T.inverse.all B).models P.weilSystem b C.fin)
    [Nonempty (ULift.{u} (Fin n))] (V : LocalSpace (panel b) (ULift.{u} (Fin n)))
    (hv : V.simple) (D : Parameter (reference b) n) (hn : 0 < n)
    (hd : D.FrobeniusSemisimple) (hm : D.N ^ (n-1) ≠ 0)
    (he : ((T.atPlace b).param V hv).label = finLabel D) : SteinbergTwist V := by
  obtain ⟨e,he'⟩ := DefiniteCatalogue.Intrinsic.Spherical.inverse_at_forward T B V hv _ he
  exact (model_steinberg P E (T.inverse.all B) H D hn hd hm).transport e he'

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
end
end


-- Extended755.E318
section



/-! # The composition factors for arbitrary orderings of equal blocks -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u
set_option maxHeartbeats 6600000
set_option synthInstance.maxHeartbeats 710000
open DescentPrime Completions PlaceRing LocalWeil Jacquet Jacquet.Parabolic
open SinglePlace.Induction SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
namespace LocalIndices.Roster.CMFactors
open CuspidalBlocks
namespace FullComponents
open LocalWD
namespace LocalFactors
namespace LocalSupport
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open SinglePlace.Induction.FiniteUnits DefiniteCatalogue.Intrinsic.Spherical
variable {N ι Λ : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    {n : ℕ} {b : Place N} {M : Models.{u}} [Fintype Λ]
    {U : Type u} [AddCommGroup U] [Module (ULift.{u} ℂ) U]

theorem codes_of_equiv {A : Type u} [Fintype A] (s : A ≃ Λ)
    (C : Λ → Parameter (reference b) n) :
    Finset.univ.val.map (fun i ↦ parameterCode (C (s i))) =
      Finset.univ.val.map (fun i ↦ parameterCode (C i)) := by
  have he : Finset.univ.map s.toEmbedding = Finset.univ := by
    ext y
    obtain ⟨x,rfl⟩ := s.surjective y
    exact iff_of_true (Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩) (Finset.mem_univ _)
  have hm : Finset.univ.val.map s.toEmbedding = Finset.univ.val :=
    congrArg Finset.val he
  rw [← hm,Multiset.map_map]
  rfl

/-- A stable series in a linearly equivalent model. -/
def hasLayers (M : Models.{u}) (b : Place N)
    (π : GL ι (panel b).F →* Module.End (ULift.{u} ℂ) U) (s : FactorsAt b) : Prop :=
  ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module (ULift.{u} ℂ) Y)
    (r : GL ι (panel b).F →* Module.End (ULift.{u} ℂ) Y)
    (e : U ≃ₗ[ULift.{u} ℂ] Y), (∀ g x, e (π g x) = r g (e x)) ∧
    ∃ (k : ℕ) (A : Fin k → Parameter (reference b) (Fintype.card ι))
      (Z : StableSeries r k), (∀ i, (A i).FrobeniusSemisimple) ∧
      (∀ i, Z.layer i (M.space (ι:=ι) b (A i).label).r) ∧
      s = Finset.univ.val.map (fun i ↦ parameterCode (A i))
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u
set_option maxHeartbeats 6600000
set_option synthInstance.maxHeartbeats 710000
open DescentPrime Completions PlaceRing LocalWeil Jacquet Jacquet.Parabolic
open SinglePlace.Induction SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
namespace LocalIndices.Roster.CMFactors
open CuspidalBlocks
namespace FullComponents
open LocalWD
namespace LocalFactors
namespace LocalSupport
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open SinglePlace.Induction.FiniteUnits DefiniteCatalogue.Intrinsic.Spherical
variable {N ι Λ : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    {n : ℕ} {b : Place N} {M : Models.{u}} [Fintype Λ]
    {U : Type u} [AddCommGroup U] [Module (ULift.{u} ℂ) U]

/-- At equal block sizes the common parabolic in the classification
may be used for every ordering and every choice of block coordinates. -/
theorem FixedParabolicClassification.equal_blocks_of_card [Nonempty ι] {A : Type u} [Fintype A]
    (ha : Fintype.card A = Fintype.card Λ) [LinearOrder Λ]
    (O : FixedParabolicClassification M b) (C : Λ → Parameter (reference b) n)
    (hn : 0 < n) (he : Fintype.card ι = Fintype.card Λ * n)
    (hc : ∀ i, (C i).FrobeniusSemisimple)
    (E : Blocks ι (blockAt (fun _ : Λ ↦ n))) :
    letI := (placeTopology b).top
    letI := (placeTopology b).ring
    hasLayers (ι:=ι) M b (translate (productAction M 0 C E))
      (O.ordered.composition.J (Finset.univ.val.map (fun i ↦ parameterCode (C i)))) := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  obtain ⟨l,D,hD⟩ := commonParabolic.all_at_once (ι:=ι) (O:=O.ordered)
    (d₀:=fun _ : A ↦ n) O.layers (fun _ ↦ hn) (by simp [ha,he])
  letI := l
  let s := (Fintype.orderIsoFinOfCardEq A ha).symm.trans (Fintype.orderIsoFinOfCardEq Λ rfl)
  have hz := hD (fun i ↦ C (s i)) (fun i ↦ hc _)
  rw [show Finset.univ.val.map (fun i ↦ parameterCode (C (s i))) = _ from
    codes_of_equiv s.toEquiv C] at hz
  obtain ⟨e,he'⟩ := Blocks.OrderedChange.induced D E s (panel b) (panelVal b)
    (fun i ↦ (onFin M (C i)).compact) (fun i ↦ (onFin M (C i)).r) (normScale b)
  exact ⟨_,_,_,_,e,he',hz⟩
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E319
section




/-! # A single layer in an equivalent model of a simple representation -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u
set_option maxHeartbeats 6600000
set_option synthInstance.maxHeartbeats 710000
open DescentPrime Completions PlaceRing LocalWeil Jacquet Jacquet.Parabolic
open SinglePlace.Induction SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
namespace LocalIndices.Roster.CMFactors
open CuspidalBlocks
namespace FullComponents
open LocalWD
namespace LocalFactors
namespace LocalSupport
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open SinglePlace.Induction.FiniteUnits DefiniteCatalogue.Intrinsic.Spherical
variable {N ι Λ : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    {n : ℕ} {b : Place N} {M : Models.{u}} [Fintype Λ]
    {U : Type u} [AddCommGroup U] [Module (ULift.{u} ℂ) U]

theorem hasLayers.singleton [Nonempty ι] {s : FactorsAt b}
    {π : GL ι (panel b).F →* Module.End (ULift.{u} ℂ) U}
    {V : LocalSpace (panel b) ι} (h : hasLayers (ι:=ι) M b π s)
    (hv : V.simple) (f : U ≃ₗ[ULift.{u} ℂ] V.space)
    (hf : ∀ g x, f (π g x) = V.r g (f x)) :
    ∃ A : Parameter (reference b) (Fintype.card ι), s = {parameterCode A} := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  letI := hv.nonzero
  obtain ⟨Y,y,m,r,e,he,k,A,Z,_,hz,hs⟩ := h
  have hk : k = 1 := by
    refine Z.length_of_simple (ρ:=V.r) (e.symm.trans f) ?_ hv.simple ?_
    · intro g x
      obtain ⟨x,rfl⟩ := e.surjective x
      simp only [LinearEquiv.trans_apply,← he,e.symm_apply_apply,hf]
    · intro i
      letI := (M.simple (ι:=ι) b (A i).label).nonzero
      exact Z.strict_step (hz i)
  subst k
  refine ⟨A 0,hs.trans ?_⟩
  simp

theorem hasLayers.sole [Nonempty ι]
    {π : GL ι (panel b).F →* Module.End (ULift.{u} ℂ) U}
    {A : Parameter (reference b) (Fintype.card ι)}
    (h : hasLayers (ι:=ι) M b π {parameterCode A}) :
    ∃ f : U ≃ₗ[ULift.{u} ℂ] (M.space (ι:=ι) b A.label).space,
      ∀ g x, f (π g x) = (M.space (ι:=ι) b A.label).r g (f x) := by
  obtain ⟨Y,y,m,r,e,he,k,C,Z,_,hz,hs⟩ := h
  have hk : k = 1 := by simpa using congrArg Multiset.card hs.symm
  subst k
  have h₀ : parameterCode (C 0) = parameterCode A := by
    apply Multiset.mem_singleton.mp
    rw [hs]
    exact Multiset.mem_map.mpr ⟨0,Finset.mem_univ _,rfl⟩
  have hZ := hz 0
  rw [label_of_parameterCode h₀] at hZ
  obtain ⟨g,hg⟩ := Z.only_layer hZ
  refine ⟨e.trans g,fun a x ↦ ?_⟩
  rw [LinearEquiv.trans_apply,he,hg,LinearEquiv.trans_apply]
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E320
section


/-! # Identifying two models from their common simple constituent -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u
set_option maxHeartbeats 6600000
set_option synthInstance.maxHeartbeats 710000
open DescentPrime Completions PlaceRing LocalWeil Jacquet Jacquet.Parabolic
open SinglePlace.Induction SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
namespace LocalIndices.Roster.CMFactors
open CuspidalBlocks
namespace FullComponents
open LocalWD
namespace LocalFactors
namespace LocalSupport
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open SinglePlace.Induction.FiniteUnits DefiniteCatalogue.Intrinsic.Spherical
variable {N ι Λ : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    {n : ℕ} {b : Place N} {M : Models.{u}} [Fintype Λ]
    {U : Type u} [AddCommGroup U] [Module (ULift.{u} ℂ) U]

theorem hasLayers.transfer [Nonempty ι] {s : FactorsAt b}
    {π : GL ι (panel b).F →* Module.End (ULift.{u} ℂ) U}
    {X : Type u} [AddCommGroup X] [Module (ULift.{u} ℂ) X]
    {ρ : GL ι (panel b).F →* Module.End (ULift.{u} ℂ) X}
    {V : LocalSpace (panel b) ι} (h : hasLayers (ι:=ι) M b π s)
    (hv : V.simple) (f : U ≃ₗ[ULift.{u} ℂ] V.space)
    (hf : ∀ g x, f (π g x) = V.r g (f x))
    (t : hasLayers (ι:=ι) M b ρ s) :
    ∃ q : X ≃ₗ[ULift.{u} ℂ] V.space, ∀ g x, q (ρ g x) = V.r g (q x) := by
  obtain ⟨A,rfl⟩ := h.singleton hv f hf
  obtain ⟨e,he⟩ := h.sole
  obtain ⟨u,hu⟩ := t.sole
  refine ⟨u.trans (e.symm.trans f),fun g x ↦ ?_⟩
  have hz : u x = e (e.symm (u x)) := (e.apply_symm_apply _).symm
  simp only [LinearEquiv.trans_apply,hu]
  rw [hz,← he,e.symm_apply_apply,e.symm_apply_apply,hf]
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E321
section



/-! # Induction of equal blocks that is simple in one order -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u
set_option maxHeartbeats 6600000
set_option synthInstance.maxHeartbeats 710000
open DescentPrime Completions PlaceRing LocalWeil Jacquet Jacquet.Parabolic
open SinglePlace.Induction SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
namespace LocalIndices.Roster.CMFactors
open CuspidalBlocks
namespace FullComponents
open LocalWD
namespace LocalFactors
namespace LocalSupport
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open SinglePlace.Induction.FiniteUnits DefiniteCatalogue.Intrinsic.Spherical
variable {N ι Λ : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    {n : ℕ} {b : Place N} {M : Models.{u}} [Fintype Λ]
    {U : Type u} [AddCommGroup U] [Module (ULift.{u} ℂ) U]

/-- When the induced representation is simple in one order, the
single Jordan--Hölder constituent gives an isomorphism in each order. -/
theorem FixedParabolicClassification.all_orders [Nonempty ι] [LinearOrder Λ]
    (O : FixedParabolicClassification M b) (C : Λ → Parameter (reference b) n)
    (hn : 0 < n) (he : Fintype.card ι = Fintype.card Λ * n)
    (hc : ∀ i, (C i).FrobeniusSemisimple)
    {V : LocalSpace (panel b) ι} (hv : V.simple)
    (E : Blocks ι (blockAt (fun _ : Λ ↦ n)))
    (h : letI := (placeTopology b).top
         letI := (placeTopology b).ring
         ∃ f : smoothVectors (productAction M 0 C E) ≃ₗ[ULift.{u} ℂ] V.space,
           ∀ g x, f (translate (productAction M 0 C E) g x) = V.r g (f x)) :
    realizedProduct (v:=b) M C V := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  obtain ⟨f,hf⟩ := h
  have ht := O.equal_blocks_of_card (A:=Λ) rfl C hn he hc E
  intro l D
  letI := l
  exact hasLayers.transfer ht hv f hf (O.equal_blocks_of_card (A:=Λ) rfl C hn he hc D)
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E323
section



/-! # All orders on the actual spaces of the inducing factors -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 510000

namespace DefiniteCatalogue

open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}

open LocalIndices LocalIndices.Roster

open CMFactors.CuspidalBlocks Completions

variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}

open LocalWD.LinearLabels

open CMFactors.FullComponents.LocalFactors

open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}

variable {ι κ : Type u} [Fintype ι] [Fintype κ]

open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic

variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods

open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}

open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical

open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 11800000

variable {v : Place K} {y : Place K'}

variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}

open SatakeChoice
variable {W : LocalWD.SatakeChoice.System.{u}}

open LocalWD.Infinity LocalWD.Infinity.LocalType LocalWD.Infinity.LocalType.Logarithm
open SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments

open LocalWD.LinearLabels.Simultaneous
variable {Λ : Type u} [Fintype Λ]

omit [IsGalois K K'] in
theorem oneInduction.all_on_models [Nonempty ι]
    {M₀ : LocalFactors.Models.{u}}
    (H : LocalSupport.FixedParabolicClassification M₀ v)
    {C : Λ → LocalWD.Parameter (reference v) n} {V : LocalSpace (panel v) ι}
    (h : oneInduction (v:=v) (fun i ↦ onFin M₀ (C i)) V) (hv : V.simple)
    (hn : 0 < n) (he : Fintype.card ι = Fintype.card Λ * n)
    (hc : ∀ i, (C i).FrobeniusSemisimple) :
    actualInduction (v:=v) (fun i ↦ onFin M₀ (C i)) V := by
  obtain ⟨l,D,hD⟩ := h
  letI := l
  exact H.all_orders C hn he hc hv D hD

omit [IsGalois K K'] in
theorem oneInduction.all_on_smooth_spaces [Nonempty ι]
    {M₀ : LocalFactors.Models.{u}}
    (H : LocalSupport.FixedParabolicClassification M₀ v)
    {C : Λ → LocalWD.Parameter (reference v) n} {V : LocalSpace (panel v) ι}
    {U : Λ → LocalSpace (panel v) (ULift.{u} (Fin n))}
    (h : oneInduction (v:=v) U V) (hv : V.simple)
    (hn : 0 < n) (he : Fintype.card ι = Fintype.card Λ * n)
    (hc : ∀ i, (C i).FrobeniusSemisimple)
    (ht : ∀ i, linkedSpaces (v:=v) (onFin M₀ (C i)) (U i)) :
    actualInduction (v:=v) U V := by
  have hx := h.change_representatives ht
  have hy := oneInduction.all_on_models H hx hv hn he hc
  apply hy.change_representatives
  intro i
  obtain ⟨f,hf⟩ := ht i
  refine ⟨f.symm,fun g x ↦ ?_⟩
  obtain ⟨x,rfl⟩ := f.surjective x
  rw [← hf,f.symm_apply_apply,f.symm_apply_apply]
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end
end
