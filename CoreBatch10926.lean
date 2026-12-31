import CoreBatch10917
import CoreBatch10009
import CoreBatch10919
import CoreBatch10412
import CoreBatch10382
import CoreBatch10918
import CoreBatch10395


-- RedILocalCopies
section




/-! # A simultaneous pure vector in an admissible adelic space -/

noncomputable section
namespace BUFM.PositiveBG.CuspidalTensor
open LinearMap Module Jacquet Jacquet.UnitaryForm
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 405000
variable {k G V W : Type u} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {r : G →* Module.End k V} {s : G →* Module.End k W} {H : Subgroup G}
    {U : Submodule k V} {x : V}


/-- A version of simple_of_detection retaining the inclusion in the given U. -/
theorem simple_inside_detection {D : Submodule k V}
    (h : ∀ M : Submodule k V, Preserved r M → M ≠ ⊥ → M ⊓ D ≠ ⊥)
    (hp : Preserved r U) (hu : U ≠ ⊥) (hf : FiniteDimensional k (U ⊓ D : Submodule k V)) :
    ∃ M : Submodule k V, M ≤ U ∧ SimplePart r M := by
  let P (d : ℕ) := ∃ M : Submodule k V, M ≤ U ∧ Preserved r M ∧ M ≠ ⊥ ∧
    finrank k ↥(M ⊓ D : Submodule k V) = d
  have hP : ∃ d, P d := ⟨_,U,le_rfl,hp,hu,rfl⟩
  obtain ⟨M,hm,hM,hne,hf'⟩ := Nat.find_spec hP
  let N := translates r (M ⊓ D)
  have lo : M ⊓ D ≤ N := le_translates _ _
  have hi : N ≤ M := translates_le hM inf_le_left
  refine ⟨N,hi.trans hm,fun he ↦ h _ hM hne (eq_bot_iff.mpr (lo.trans_eq he)),
    translates_preserved _ _,?_⟩
  intro R hR hr
  by_cases e : R = ⊥
  · exact .inl e
  have hmin := Nat.find_min' hP (m:=finrank k ↥(R ⊓ D : Submodule k V))
    ⟨R,hR.trans (hi.trans hm),hr,e,rfl⟩
  haveI : FiniteDimensional k ↥(M ⊓ D : Submodule k V) :=
    Submodule.finiteDimensional_of_le (inf_le_inf_right _ hm)
  have eq : R ⊓ D = M ⊓ D := Submodule.eq_of_le_of_finrank_le
    (inf_le_inf_right _ (hR.trans hi)) (hf'.le.trans hmin)
  exact .inr (le_antisymm hR (translates_le hr (eq.ge.trans inf_le_left)))


end BUFM.PositiveBG.CuspidalTensor
end
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {D : Type u} {X : Space D K n}

open Jacquet Jacquet.UnitaryForm
open SinglePlace.Induction.IdeleOrder
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice
open SinglePlace.Induction.CMNorm
namespace WhittakerProof
open BUFM.Jacquet.Whittaker

theorem separate (X : Space D K n) : Separate X.localAt := by
  intro v w hv g h x
  have he : projection w n (onePlace v n g) = 1 := Units.ext (atOnePlace_ne hv.symm g.val)
  exact DFunLike.congr_fun (((trivial_component _ he h).map X.action).eq) x

theorem fixed_at {v : Place K} {x y : X.functions} {L : FiniteLevel K n}
    (hx : ∀ g ∈ L.product, X.action g x = x)
    (hy : y ∈ translates (X.localAt v) (Submodule.span (ULift.{u} ℂ) {x}))
    (fy : y ∈ FixSpace ((X.localAt v).comp (L.group v).subtype)) :
    y ∈ FixSpace (X.action.comp L.product.subtype) := by
  rintro ⟨a,ha⟩
  let b := projection v n a
  have hb : b ∈ L.group v := Subgroup.mem_iInf.mp (show a ∈ ⨅ w : Place K, (L.group w).comap (projection w n) from ha) v
  have he : X.action (onePlace v n b) y = y := fy ⟨b,hb⟩
  have hu : a * (onePlace v n b)⁻¹ ∈ L.product :=
    L.product.mul_mem ha (L.product.inv_mem (L.one_mem_product v b hb))
  have hp : projection v n (a * (onePlace v n b)⁻¹) = 1 := by
    rw [map_mul,map_inv,projection_slot]; exact mul_inv_cancel b
  have e := X.fixes_translates hp (hx _ hu) y hy
  change X.action a y = y
  calc
    _ = X.action (a * (onePlace v n b)⁻¹) (X.action (onePlace v n b) y) := by
      rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel_right]
    _ = y := by rw [he,e]

theorem single (hX : X.simpleWithCommutant) (h : X.Admissible)
    (L : FiniteLevel K n) (v : Place K)
    (M : Submodule (ULift.{u} ℂ) X.functions) (hm : Preserved (X.localAt v) M)
    (hn : M ⊓ FixSpace (X.action.comp L.product.subtype) ≠ ⊥)
    (hf : FiniteDimensional (ULift.{u} ℂ)
      ↥(M ⊓ FixSpace (X.action.comp L.product.subtype) :
        Submodule (ULift.{u} ℂ) X.functions)) :
    ∃ y ∈ M ⊓ FixSpace (X.action.comp L.product.subtype),
      y ≠ 0 ∧ Pure (X.localAt v) y := by
  letI : CharZero (ULift.{u} ℂ) := (complexLift.{u}).symm.toRingHom.charZero
  obtain ⟨x,hx,hx₀⟩ := (Submodule.ne_bot_iff _).mp hn
  have hx' (g) (hg : g ∈ L.product) : X.action g x = x := hx.2 ⟨g,hg⟩
  let U := translates (X.localAt v) (Submodule.span (ULift.{u} ℂ) {x})
  have hle : U ≤ M := translates_le hm ((Submodule.span_singleton_le_iff_mem _ _).mpr hx.1)
  have hne : U ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨x,le_translates _ _ (Submodule.subset_span (Set.mem_singleton x)),hx₀⟩
  have hr := h.on_level v L
  have he := Space.invisible_eq hX hr
    ⟨x,hx₀,fun a ↦ hx' _ (L.one_mem_product v a.val a.property)⟩
  have hff : FiniteDimensional (ULift.{u} ℂ)
      ↥(U ⊓ FixSpace ((X.localAt v).comp (L.group v).subtype) :
        Submodule (ULift.{u} ℂ) X.functions) :=
    Submodule.finiteDimensional_of_le (S₂:=M ⊓ FixSpace (X.action.comp L.product.subtype))
      (fun y hy ↦ ⟨hle hy.1, fixed_at hx' hy.1 hy.2⟩)
  obtain ⟨N,hN,hs⟩ := simple_inside_detection (fun _ ↦ detected hr he)
    (translates_preserved _ _) hne hff
  obtain ⟨y,hy,hy₀⟩ := (Submodule.ne_bot_iff _).mp (detected hr he hs.2.1 hs.1)
  exact ⟨y,⟨hle (hN hy.1),fixed_at hx' (hN hy.1) hy.2⟩,hy₀,Or.inr ⟨N,hs,hy.1⟩⟩

theorem exists_pure (hX : X.simpleWithCommutant) (h : X.Admissible) :
    ∃ x : X.functions, x ≠ 0 ∧ AllPure X.localAt x := by
  obtain ⟨x,hx,hf⟩ := h.finite
  obtain ⟨L,hL⟩ := h.smooth x
  let U := translates X.action (Submodule.span (ULift.{u} ℂ) {x})
  have hc : Candidate X.localAt (FixSpace (X.action.comp L.product.subtype)) U :=
    ⟨(Submodule.ne_bot_iff _).mpr ⟨x,⟨le_translates _ _ (Submodule.subset_span
      (Set.mem_singleton x)),fun a ↦ hL a.val a.property⟩,hx⟩,
      hf L,fun v ↦ Or.inl fun g ↦ translates_preserved X.action _ (onePlace v n g)⟩
  obtain ⟨y,-,hy,hp⟩ := simultaneous (separate X) _ ⟨U,hc⟩ (single hX h L)
  exact ⟨y,hy,hp⟩

end WhittakerProof
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIBAction
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental

open NumberField IdeleBase ConjugateArtin FiniteUnits
open SinglePlace.BaseChange.Conjugation

lemma compose_over {s t : L ≃ₐ[ℚ] L} {a b c : Place L}
    (h : ConjugateArtin.Over s b c) (k : ConjugateArtin.Over t a b) :
    ConjugateArtin.Over (s * t) a c := by
  intro x
  exact (k x).trans (h (RingOfIntegers.mapRingHom t x))

lemma compose_field {s t : L ≃ₐ[ℚ] L} {a b c : Place L}
    (h : ConjugateArtin.Over s b c) (k : ConjugateArtin.Over t a b) :
    h.field ∘ k.field = (compose_over h k).field := by
  apply (SplitPlace.dense a).equalizer (h.field_continuous.comp k.field_continuous)
    (compose_over h k).field_continuous
  funext x
  change h.field (k.field (intoField a x)) = (compose_over h k).field (intoField a x)
  rw [k.field_global,h.field_global,(compose_over h k).field_global]
  rfl

lemma move_mul (s t : L ≃ₐ[ℚ] L) (x : Ideles L) :
    move s (move t x) = move (s*t) x := by
  apply ConjugateArtin.components
  intro w
  let h := source_over s w
  let k := source_over t (source s w)
  rw [move_on_components h,move_on_components k,move_on_components (compose_over h k)]
  exact congrFun (compose_field h k) _

lemma conjugate_mul (s t : L ≃ₐ[ℚ] L) (x : fullGroup L) :
    conjugateFull s (conjugateFull t x) = conjugateFull (s*t) x :=
  Prod.ext (move_mul _ _ _) rfl

lemma product_invariant (s : L ≃ₐ[K] L) (x : fullGroup L) :
    productFull K (conjugateFull (s.restrictScalars ℚ) x) = productFull K x := by
  unfold productFull
  exact Fintype.prod_equiv (Equiv.mulRight s) _ _ (fun t => conjugate_mul _ _ x)

lemma norm_invariant [IsGalois K L] (s : L ≃ₐ[K] L) (x : classes L) :
    normClass K L (conjugateClass (s.restrictScalars ℚ) x) = normClass K L x := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Infinity.principal L).range x
  change normClass K L (conjugateClass (s.restrictScalars ℚ) (project L x)) = normClass K L (project L x)
  rw [conjugate_project,normClass_project,normClass_project]
  apply congrArg (project K)
  apply extend_injective (L:=L)
  rw [normFull_spec,normFull_spec,product_invariant]

theorem conjugate_continuous (s : L ≃ₐ[ℚ] L) : Continuous (conjugateFull s) := by
  apply Continuous.prodMk
  · exact (move_continuous s).comp continuous_fst
  · apply Continuous.subtype_mk
    exact continuous_pi fun _ => (continuous_apply _).comp
      (continuous_subtype_val.comp continuous_snd)

theorem conjugateClass_continuous (s : L ≃ₐ[ℚ] L) : Continuous (conjugateClass s) := by
  apply (QuotientGroup.isQuotientMap_mk (Infinity.principal L).range).continuous_iff.mpr
  exact (project_cont L).comp (conjugate_continuous s)


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBLocal
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental

open NumberField ConjugateArtin FiniteUnits
open SinglePlace.BaseChange.Conjugation
variable {s : K ≃ₐ[ℚ] K} {v w : Place K}

def fieldShift (h : ConjugateArtin.Over s v w) :
    FractionRing (O v) ≃+* FractionRing (O w) :=
  IsFractionRing.ringEquivOfRingEquiv h.ring

def shift (h : ConjugateArtin.Over s v w) :
    (panel v).Fˣ →* (panel w).Fˣ := Units.map (fieldShift h).toMonoidHom

lemma shift_int (h : ConjugateArtin.Over s v w) (x : O v) :
    fieldShift h (into (O v) x) = into (O w) (h.ring x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap h.ring x

lemma shift_global (h : ConjugateArtin.Over s v w) (x : K) :
    fieldShift h (PlaceRing.atField v x) = PlaceRing.atField w (s x) := by
  have eq : (fieldShift h).toRingHom.comp (PlaceRing.atField v) =
      (PlaceRing.atField w).comp s.toRingHom := by
    apply PlaceRing.atField_ext
    intro a
    change fieldShift h (PlaceRing.atField v (algebraMap (OK K) K a)) =
      PlaceRing.atField w (algebraMap (OK K) K (RingOfIntegers.mapRingHom s a))
    rw [PlaceRing.atField_int,PlaceRing.atField_int,shift_int]
    rfl
  exact DFunLike.congr_fun eq x

def bridge (v : Place K) : FractionRing (O v) ≃+* fieldAt v :=
  IsFractionRing.ringEquivOfRingEquiv (FiniteUnits.equiv v)

lemma bridge_int (v : Place K) (x : O v) :
    bridge v (into (O v) x) = (FiniteUnits.equiv v x).val :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (FiniteUnits.equiv v) x

lemma shift_bridge (h : ConjugateArtin.Over s v w) (x : FractionRing (O v)) :
    h.field (bridge v x) = bridge w (fieldShift h x) := by
  have eq : h.field.toRingHom.comp (bridge v).toRingHom =
      (bridge w).toRingHom.comp (fieldShift h).toRingHom := by
    apply IsFractionRing.ringHom_ext (A:=O v)
    intro a
    change h.field (bridge v (into (O v) a)) = bridge w (fieldShift h (into (O v) a))
    rw [shift_int,bridge_int,bridge_int,h.field_val]
    change (FiniteUnits.equiv w (h.ring ((FiniteUnits.equiv v).symm (FiniteUnits.equiv v a)))).val = _
    rw [RingEquiv.symm_apply_apply]
  exact DFunLike.congr_fun eq x

lemma move_slot (h : ConjugateArtin.Over s v w) (x : (panel v).Fˣ) :
    move s (slot v x) = slot w (shift h x) := by
  apply ConjugateArtin.components
  intro b
  by_cases hb : b = w
  · subst b
    rw [move_on_components h]
    exact (congrArg h.field (slot_here v x)).trans
      ((shift_bridge h x.val).trans (slot_here w (shift h x)).symm)
  let k := source_over s b
  have hne : source s b ≠ v := by
    intro e
    have hj : ConjugateArtin.Over s v b := e ▸ k
    exact hb (h.unique hj)
  rw [move_on_components k,show (component _ (slot v x)).val = 1 from slot_off _ _ hne _,map_one]
  exact (slot_off w b hb _).symm

lemma conjugate_place (h : ConjugateArtin.Over s v w) (x : (panel v).Fˣ) :
    conjugateClass s (placeClass v x) = placeClass w (shift h x) := by
  change project K (finitePart K (move s (slot v x))) = _
  rw [move_slot h]
  rfl


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBNormTest
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental

open NumberField ConjugateArtin FiniteUnits
open SinglePlace.BaseChange.Conjugation
variable {s : K ≃ₐ[ℚ] K} {v w : Place K}

lemma norm_from_equiv {A B : Type u} [Field A] [Field B] (e : A ≃+* B) (x : Aˣ) :
    letI := e.toRingHom.toAlgebra
    Units.map (Algebra.norm A) (Units.map e.toMonoidHom x) = x := by
  letI := e.toRingHom.toAlgebra
  let f : A ≃ₐ[A] B := { e with commutes' := fun _ => rfl }
  apply Units.ext
  change Algebra.norm A (f x.val) = x.val
  rw [Algebra.norm_eq_of_algEquiv]
  simpa using Algebra.norm_algebraMap (L:=A) x.val

lemma localView {A B : Type u} [Field A] [Field B] (e : A ≃+* B) :
    letI := e.toRingHom.toAlgebra
    Nonempty (FieldView A B) := by
  letI := e.toRingHom.toAlgebra
  haveI : FiniteDimensional A B := RingHom.Finite.of_surjective _ e.surjective
  exact ⟨⟨IsAlgClosure.equiv A _ _⟩⟩

lemma norm_test (N : P.FiniteNorm) (h : ConjugateArtin.Over s v w) :
    letI := (fieldShift h).toRingHom.toAlgebra
    ∀ (J : FieldView (FractionRing (O v)) (FractionRing (O w))) (x : (panel v).Fˣ)
      (τ : LocalGroup (O w)), projection _ τ = (P.localMap (O w)).art (shift h x) →
      projection _ (J.emb τ) = (P.localMap (O v)).art x := by
  letI := (fieldShift h).toRingHom.toAlgebra
  intro J x τ hτ
  have hf : (fieldShift h).toRingHom.Finite :=
    RingHom.Finite.of_surjective _ (fieldShift h).surjective
  have hi : IsLocalHom h.ring.toRingHom := FiniteDVR.is_local (RingHom.Finite.of_surjective _ h.ring.surjective).to_isIntegral
  obtain ⟨σ,hσ⟩ := Global.projection_onto _ ((P.localMap (O v)).art x)
  have hx : Units.map (Algebra.norm (FractionRing (O v)) (S:=FractionRing (O w))) (shift h x) = x :=
    norm_from_equiv (fieldShift h) x
  have hσ' : projection _ σ = (P.localMap (O v)).art
      (Units.map (Algebra.norm (FractionRing (O v)) (S:=FractionRing (O w))) (shift h x)) := by rw [hx,hσ]
  exact (LocalSymbols.test (σ:=J.emb τ) (τ:=σ)
    (N h.ring.toRingHom (fieldShift h).toRingHom hf (shift_int h) J (shift h x) τ σ hτ hσ')).trans hσ


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBPlaces
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental

open FiniteUnits IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation

abbrev Locals (v : Place K) := (panel v).Fˣ

def localization (v : Place K) : Kˣ →* Locals v :=
  Units.map (PlaceRing.atField v).toMonoidHom

def localPart (v : Place K) : Ideles K →* Locals v :=
  (identify v).symm.toMonoidHom.comp (component v)

lemma component_local (v : Place K) (t : Ideles K) : identify v (localPart v t) = component v t :=
  (identify v).apply_symm_apply _

lemma local_here (v : Place K) (x : Locals v) : localPart v (slot v x) = x := by
  apply (identify v).injective
  rw [component_local]
  exact Units.ext (slot_here _ _)

lemma local_else {v w : Place K} (h : v ≠ w) (x : Locals w) : localPart v (slot w x) = 1 := by
  apply (identify v).injective
  rw [component_local,map_one]
  exact Units.ext (slot_off _ _ h _)

lemma bridge_global (v : Place K) (x : K) : bridge v (PlaceRing.atField v x) = intoField v x := by
  have he : (bridge v).toRingHom.comp (PlaceRing.atField v) = intoField v := by
    apply PlaceRing.atField_ext
    intro y
    change bridge v (PlaceRing.atField v (algebraMap (OK K) K y)) = _
    rw [atField_int,bridge_int,equiv_incl]
    rfl
  exact DFunLike.congr_fun he x

lemma local_principal (v : Place K) (a : Kˣ) :
    localPart v (Induction.diagonal K a) = localization v a := by
  apply (identify v).injective
  rw [component_local]
  exact Units.ext ((component_diagonal _ _).trans (bridge_global v a.val).symm)

lemma localPart_zero (v : Place K) (t : Ideles K) :
    values t v = 0 ↔ ∃ u : (O v)ˣ, localPart v t = unitsInto (O v) u := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := LocalWeil.unit_of_zero (panelVal v) (localPart v t) h
    obtain ⟨b,rfl⟩ := (unitsCopy v).surjective a
    exact ⟨b,ha.symm⟩
  rintro ⟨u,hu⟩
  change (panelVal v).order (localPart v t) = 0
  rw [hu]
  exact (panelVal v).zero_units (unitsCopy v u)

def unramifiedAt (v : Place K) {H : Type u} [CommGroup H] (r : classes K →* H) : Prop :=
  ∀ u : (O v)ˣ, r (placeClass v (unitsInto (O v) u)) = 1

def Supported (S : Finset (Place K)) {H : Type u} [CommGroup H] (r : classes K →* H) : Prop :=
  ∀ v : Place K, v ∉ S → unramifiedAt v r

def SUnit (S : Finset (Place K)) (x : Kˣ) : Prop :=
  ∀ v : Place K, v ∉ S → values (Induction.diagonal K x) v = 0

def Covers (S : Finset (Place K)) : Prop :=
  ∀ t : Ideles K, ∃ a : Kˣ, ∀ v : Place K, v ∉ S →
    values (t / Induction.diagonal K a) v = 0


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBCover
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental

open FiniteUnits IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
variable {H : Type u} [CommGroup H] {r : classes K →* H}
variable {S : Finset (Place K)}

lemma val_mul (v : Place K) (x y : Ideles K) :
    values (x*y) v = values x v + values y v := by
  simp only [values,map_mul,IdeleOrder.mul]

lemma val_one (v : Place K) : values (1 : Ideles K) v = 0 :=
  congrFun ((zero_iff _).mpr (integralUnits K).range.one_mem) v

lemma val_div (v : Place K) (x y : Ideles K) :
    values (x/y) v = values x v - values y v := by
  rw [div_eq_mul_inv,val_mul,sub_eq_add_neg]
  exact congrArg _ (by rw [values,map_inv,IdeleOrder.inv]; rfl)

lemma val_pow (v : Place K) (x : Ideles K) (n : ℕ) :
    values (x^n) v = n * values x v := by
  induction n with
  | zero => rw [pow_zero,val_one,Nat.cast_zero,zero_mul]
  | succ n ih => rw [pow_succ,val_mul,ih,Nat.cast_succ,add_mul,one_mul]

lemma val_integral {x : Ideles K} (hx : x ∈ (integralUnits K).range) (v : Place K) :
    values x v = 0 := congrFun ((zero_iff _).mpr hx) v

lemma covers_some (K : Type u) [Field K] [NumberField K] : ∃ S : Finset (Place K), Covers S := by
  obtain ⟨R,hR,h⟩ := principal_cases K
  let T := ⋃ t ∈ R, Function.support (values t)
  have ht : T.Finite := hR.biUnion fun t _ => IdeleOrder.support t
  refine ⟨ht.toFinset,?_⟩
  intro t
  obtain ⟨z,hz,a,ha⟩ := h t
  refine ⟨a,?_⟩
  intro v hv
  have he : values z v = 0 := by
    by_contra h₀
    exact hv (ht.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨z,hz,h₀⟩))
  have h' := val_integral ha v
  rwa [val_div,val_mul,he,zero_add,← val_div] at h'

def Coprime (S : Finset (Place K)) (n : ℕ) : Prop :=
  ∀ v : Place K, v ∉ S → IsUnit (n : O v)

lemma coprime_some (K : Type u) [Field K] [NumberField K] {n : ℕ} (hn : 0 < n) :
    ∃ S : Finset (Place K), Coprime S n := by
  let x := Units.mk0 (n : K) (Nat.cast_ne_zero.mpr hn.ne')
  let t := Induction.diagonal K x
  refine ⟨(IdeleOrder.support t).toFinset,?_⟩
  intro v hv
  have h : values t v = 0 := by
    by_contra hh
    exact hv ((IdeleOrder.support t).mem_toFinset.mpr hh)
  obtain ⟨u,hu⟩ := (localPart_zero v t).mp h
  rw [local_principal] at hu
  have he : PlaceRing.atField v (n : K) = into (O v) u.val := congrArg Units.val hu
  have h' : (n : O v) = u.val := (into_inj (R:=O v)) (by rw [map_natCast,← he,map_natCast])
  rw [h']
  exact u.isUnit


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBValuation
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental

open FiniteUnits IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation

variable {S T : Finset (Place K)} {a b : Kˣ}
def ord (v : Place K) (x : Kˣ) : ℤ := values (Induction.diagonal K x) v

lemma ord_mul (v : Place K) (x y : Kˣ) : ord v (x*y) = ord v x + ord v y := by
  rw [ord,map_mul,val_mul]
  rfl

lemma ord_div (v : Place K) (x y : Kˣ) : ord v (x/y) = ord v x - ord v y := by
  rw [ord,map_div,val_div]
  rfl

lemma ord_pow (v : Place K) (x : Kˣ) (n : ℕ) : ord v (x^n) = n * ord v x := by
  rw [ord,map_pow,val_pow]
  rfl

lemma ord_one (v : Place K) : ord v 1 = 0 := by rw [ord,map_one,val_one]

lemma SUnit.mono (h : SUnit S a) (he : S ⊆ T) : SUnit T a :=
  fun v hv => h v (fun e => hv (he e))

lemma SUnit.mul (ha : SUnit S a) (hb : SUnit S b) : SUnit S (a*b) := by
  intro v hv
  change ord v _ = 0
  rw [ord_mul,show ord v a = 0 from ha v hv,show ord v b = 0 from hb v hv,add_zero]

lemma SUnit.div (ha : SUnit S a) (hb : SUnit S b) : SUnit S (a/b) := by
  intro v hv
  change ord v _ = 0
  rw [ord_div,show ord v a = 0 from ha v hv,show ord v b = 0 from hb v hv,sub_self]

lemma SUnit.pow (ha : SUnit S a) (n : ℕ) : SUnit S (a^n) := by
  intro v hv
  change ord v _ = 0
  rw [ord_pow,show ord v a = 0 from ha v hv,mul_zero]

lemma SUnit.of_pow {n : ℕ} (hn : 0 < n) (h : SUnit S (a^n)) : SUnit S a := by
  intro v hv
  have h' : ord v (a^n) = 0 := h v hv
  rw [ord_pow] at h'
  exact (mul_eq_zero.mp h').resolve_left (Int.natCast_ne_zero.mpr hn.ne')

lemma periodic (x : Ideles K) :
    ∃ a : Kˣ, ∃ d : ℤ, d ≠ 0 ∧ ∀ v : Place K, ord v a = d * values x v := by
  obtain ⟨R,hR,h⟩ := principal_cases K
  haveI : Finite R := hR
  have ht (m : ℕ) : ∃ r : ↥R, ∃ a : Kˣ, x ^ m / (r.val * Induction.diagonal K a) ∈
      (integralUnits K).range := by
    obtain ⟨r,hr,a,ha⟩ := h (x ^ m)
    exact ⟨⟨r,hr⟩,a,ha⟩
  choose r a ha using ht
  obtain ⟨i,j,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite r
  refine ⟨a i / a j,(i:ℤ) - j,sub_ne_zero.mpr (by exact_mod_cast hn),?_⟩
  intro v
  have hv (m : ℕ) := val_integral (ha m) v
  simp only [val_div,val_mul,val_pow] at hv
  have hi := hv i
  rw [he] at hi
  rw [ord_div,ord,ord,sub_mul]
  linarith only [hi,hv j]

lemma single_order (v : Place K) :
    ∃ a : Kˣ, SUnit {v} a ∧ ord v a ≠ 0 := by
  let x := slot v (panel v).uniformizer
  obtain ⟨a,d,hd,h⟩ := periodic x
  refine ⟨a,?_,?_⟩
  · intro w hw
    change ord w a = 0
    rw [h]
    have he : values x w = 0 := (localPart_zero w _).mpr
      ⟨1,by rw [local_else (show w ≠ v from by simpa using hw),map_one]⟩
    rw [he,mul_zero]
  have hx : values x v = 1 := by
    change (panelVal v).order (localPart v (slot v _)) = 1
    rw [local_here,(panelVal v).uniformizer]
  rw [h,hx,mul_one]
  exact hd

def orderGroup (S : Finset (Place K)) (v : Place K) : AddSubgroup ℤ where
  carrier := {z | ∃ x : Kˣ, SUnit S x ∧ ord v x = z}
  zero_mem' := ⟨1,fun w _ => ord_one w,ord_one _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,hx.mul hy,ord_mul v x y⟩
  neg_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨1 / x,(show SUnit S (1:Kˣ) from fun w _ => ord_one w).div hx,
      by rw [ord_div,ord_one,zero_sub]⟩

lemma choose_step (v : Place K) (hv : v ∈ S) :
    ∃ a : Kˣ, SUnit S a ∧ ord v a ≠ 0 ∧ ∀ z, SUnit S z → ord v a ∣ ord v z := by
  obtain ⟨d,hd⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top
    (orderGroup S v)).mp inferInstance
  have hm (x : Kˣ) (hx : SUnit S x) : d ∣ ord v x :=
    Int.mem_zmultiples_iff.mp (by rw [hd]; exact ⟨x,hx,rfl⟩)
  have h : d ∈ orderGroup S v := by rw [← hd]; exact AddSubgroup.mem_zmultiples _
  obtain ⟨a,ha,he⟩ := h
  refine ⟨a,ha,?_,fun z hz => he.symm ▸ hm z hz⟩
  obtain ⟨b,hb,hb'⟩ := single_order v
  have h' := hm b (hb.mono (Finset.singleton_subset_iff.mpr hv))
  rw [he]
  exact ne_zero_of_dvd_ne_zero hb' h'


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBSequence
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental

open FiniteUnits IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation

open Counting

variable {n : ℕ} {ζ : K} {S : Finset (Place K)}

def Many (S : Finset (Place K)) (n d : ℕ) : Prop :=
  ∃ (I : Type u) (_ : Finite I) (_ : Nonempty I) (f : I → Kˣ), Nat.card I = d ∧
    (∀ i, SUnit S (f i)) ∧ Separated n f

lemma units_supported (S : Finset (Place K)) (u : (𝓞 K)ˣ) :
    SUnit S (Dwork.Hecke.asUnit K u) := by
  intro v _
  apply (localPart_zero v _).mpr
  refine ⟨Units.map (PlaceRing.incl v.val).toMonoidHom u,?_⟩
  rw [local_principal]
  exact Units.ext (atField_int v u.val)

lemma unit_preimage {x : Kˣ} (h : SUnit ∅ x) :
    ∃ u : (𝓞 K)ˣ, Dwork.Hecke.asUnit K u = x := by
  apply IdeleOrder.integral_unit
  exact (zero_iff _).mp (funext fun v => h v (Finset.not_mem_empty v))

lemma unit_injective : Function.Injective (Dwork.Hecke.asUnit K) := by
  intro x y h
  exact Units.ext (Subtype.ext (congrArg Units.val h))

lemma unit_many (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) :
    Many (∅ : Finset (Place K)) n (n ^ (NumberField.Units.rank K + 1)) := by
  obtain ⟨f,hf⟩ := unit_independent hn hζ
  haveI : NeZero n := ⟨hn.ne'⟩
  let I := ULift.{u} (Labels K n)
  let g (i : I) := Dwork.Hecke.asUnit K (f i.down)
  refine ⟨I,inferInstance,inferInstance,g,?_,fun _ => units_supported _ _,?_⟩
  · change Nat.card (ULift.{u} (Fin n × (Fin (NumberField.Units.rank K) → Fin n))) = _
    simp [Nat.card_eq_fintype_card,Fintype.card_fun,pow_succ,mul_comm]
  rintro i j ⟨x,hx⟩
  have h : SUnit ∅ (x^n) := hx.symm ▸ (units_supported _ _).div (units_supported _ _)
  obtain ⟨u,rfl⟩ := unit_preimage (h.of_pow hn)
  refine ULift.ext i j (hf i.down j.down ⟨u,unit_injective ?_⟩)
  rw [map_div,map_pow]
  exact hx

lemma extend_many {v : Place K} (hv : v ∉ S) (hn : 0 < n) {d : ℕ} (h : Many S n d) :
    Many (insert v S) n (d*n) := by
  obtain ⟨I,_,_,f,hc,hs,hf⟩ := h
  obtain ⟨a,ha,ha',ht⟩ := choose_step v (Finset.mem_insert_self v S)
  haveI : NeZero n := ⟨hn.ne'⟩
  let g (i : I × Fin n) := f i.1 * a ^ i.2.val
  have hu (i : I × Fin n) : SUnit (insert v S) (g i) :=
    ((hs i.1).mono (Finset.subset_insert _ _)).mul (ha.pow _)
  refine ⟨I × Fin n,inferInstance,inferInstance,g,?_,hu,?_⟩
  · rw [Nat.card_prod,hc,Nat.card_eq_fintype_card,Fintype.card_fin]
  rintro ⟨i,k⟩ ⟨j,l⟩ ⟨x,hx⟩
  have hu' : SUnit (insert v S) (x ^ n) := by rw [hx]; exact (hu _).div (hu _)
  obtain ⟨z,hz⟩ := ht x (hu'.of_pow hn)
  change x ^ n = f i * a ^ k.val / (f j * a ^ l.val) at hx
  have he := congrArg (ord v) hx
  rw [ord_pow,hz,ord_div,ord_mul,ord_mul,show ord v (f i) = 0 from hs i v hv,
    show ord v (f j) = 0 from hs j v hv,zero_add,zero_add,ord_pow,ord_pow,← sub_mul,
    mul_left_comm, mul_comm (ord v a)] at he
  have hk : k = l := residues_eq ⟨z,(mul_right_cancel₀ ha' he).symm⟩
  subst l
  rw [mul_div_mul_right_eq_div] at hx
  exact Prod.ext (hf i j ⟨x,hx⟩) rfl

theorem many (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (S : Finset (Place K)) :
    Many S n (n ^ (NumberField.Units.rank K + 1 + S.card)) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.card_empty,add_zero] using unit_many hn hζ
  | @insert v S hv ih =>
    rw [Finset.card_insert_of_not_mem hv,← add_assoc,pow_succ]
    exact extend_many hv hn ih


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBSupport
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental

open FiniteUnits IdeleOrder OrdinaryGrading
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
variable {H : Type u} [CommGroup H] {r : classes K →* H}
variable {S : Finset (Place K)}

def restrictFinite (r : classes K →* H) : Ideles K →* H :=
  r.comp ((project K).comp (finitePart K))

lemma localFinite (hr : IsLocallyConstant r) : IsLocallyConstant (restrictFinite r) :=
  hr.comp_continuous ((project_cont K).comp (continuous_finitePart K))

lemma unitSlot (v : Place K) (a : (O v)ˣ) :
    restrictFinite r (single v (onUnits v a)) = r (placeClass v (unitsInto (O v) a)) := by
  rw [← slot_unit]
  rfl

lemma finite_support (hr : IsLocallyConstant r) : ∃ S, Supported S r := by
  let f := (restrictFinite r).comp (integralUnits K)
  have hf : IsLocallyConstant f :=
    (localFinite hr).comp_continuous (integralUnits_open K).continuous
  have hn : (f.ker : Set (∀ v : Place K, (integers v)ˣ)) ∈ 𝓝 1 :=
    (hf.isOpen_fiber 1).mem_nhds (map_one f)
  rw [nhds_pi] at hn
  obtain ⟨S,t,ht,he⟩ := Filter.mem_pi'.mp hn
  refine ⟨S,?_⟩
  intro v hv a
  rw [← unitSlot]
  apply he
  intro w hw
  rw [Pi.mulSingle_eq_of_ne (show w ≠ v by rintro rfl; exact hv hw)]
  exact mem_of_mem_nhds (ht w)

lemma finite_prod (hr : IsLocallyConstant r) (t : ∀ v : Place K, (integers v)ˣ)
    (h : ∀ v, restrictFinite r (single v (t v)) = 1) : restrictFinite r (integralUnits K t) = 1 := by
  let f := (restrictFinite r).comp (integralUnits K)
  have hf : IsLocallyConstant f :=
    (localFinite hr).comp_continuous (integralUnits_open K).continuous
  have he := (supported_product t).eventually (hf.eventually_eq t)
  obtain ⟨s,hs⟩ := he.exists
  change f (∏ i ∈ s, Pi.mulSingle i (t i)) = f t at hs
  change f t = _
  rw [← hs,map_prod]
  exact Finset.prod_eq_one fun i _ => h i

lemma trivial_away (hr : IsLocallyConstant r) (hs : Supported S r) (t : Ideles K)
    (ha : ∀ v : Place K, v ∈ S → localPart v t = 1)
    (hb : ∀ v : Place K, v ∉ S → values t v = 0) :
    restrictFinite r t = 1 := by
  have h : values t = 0 := by
    funext v
    by_cases hv : v ∈ S
    · exact (localPart_zero v t).mpr ⟨1,by rw [ha v hv,map_one]⟩
    exact hb v hv
  obtain ⟨u,rfl⟩ := (zero_iff t).mp h
  apply finite_prod hr
  intro v
  obtain ⟨b,hb'⟩ := (onUnits v).surjective (u v)
  rw [← hb',unitSlot]
  by_cases hv : v ∈ S
  · have he := congrArg (identify v) (ha v hv)
    rw [component_local,map_one] at he
    have h₁ : u v = 1 := Units.ext (Subtype.ext (congrArg Units.val he))
    have h₂ : b = 1 := (onUnits v).injective (by rw [hb',h₁,map_one])
    rw [h₂,map_one,placeClass,map_one,map_one,map_one,map_one]
  exact hs v hv b

lemma arch_trivial (hr : IsLocallyConstant r) (hc : IsEmpty (K →+* ℝ)) (x : components K) :
    r (project K (1,x)) = 1 :=
  at_positive (f:=r.comp (project K)) (hr.comp_continuous (project_cont K))
    (x:=x) (fun i => (hc.false i).elim)


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBUnramified
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental

namespace Radical
variable {n : ℕ} {ζ : K} {a b : Kˣ}

variable {v : Place K}

lemma geometric {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    {x y : R} (hn : IsUnit (n : R)) (hx : IsUnit x)
    (he : residue R y = residue R x) (hy : y ^ n = x ^ n) : y = x := by
  have h₁ : (n : ResidueField R) ≠ 0 := by
    rw [← map_natCast (residue R)]
    exact (hn.map (residue R)).ne_zero
  have h₂ : residue R x ≠ 0 := (hx.map (residue R)).ne_zero
  have hv := geom_sum₂_mul y x n
  rw [hy,sub_self,mul_eq_zero] at hv
  apply sub_eq_zero.mp
  apply hv.resolve_left
  intro ha
  apply_fun residue R at ha
  simp only [map_sum,map_mul,map_pow,he,geom_sum₂_self,map_zero] at ha
  exact mul_ne_zero h₁ (pow_ne_zero _ h₂) ha

lemma fixed_local (hn : 0 < n) (hv : IsUnit (n : O v))
    (x : Ω v) (hu : ∃ u : (O v)ˣ, x ^ n = algebraMap (O v) (Ω v) u.val)
    (σ : LocalGroup (O v)) (hσ : ResiduePower (O v) σ 1) : σ x = x := by
  obtain ⟨u,hu⟩ := hu
  have hi : IsIntegral (O v) x := IsIntegral.of_pow hn (hu.symm ▸ isIntegral_algebraMap)
  let y : ValRing (O v) := ⟨x,hi⟩
  have hy : y ^ n = algebraMap (O v) (ValRing (O v)) u.val := Subtype.ext hu
  have hy' : IsUnit (y ^ n) := hy.symm ▸ (u.isUnit.map (algebraMap (O v) (ValRing (O v))))
  have h : integralAction σ y = y := by
    apply geometric (n:=n)
    · rw [← map_natCast (algebraMap (O v) (ValRing (O v)))]
      exact hv.map _
    · exact (isUnit_pow_iff hn.ne').mp hy'
    · exact (hσ y).trans (pow_one _)
    · rw [← map_pow,hy,over_ring]
  exact congrArg Subtype.val h

end Radical


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBWindow
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental

open FiniteUnits IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
variable {H : Type u} [CommGroup H] {r : classes K →* H}
variable {S : Finset (Place K)}

abbrev Window (S : Finset (Place K)) := (v : ↥S) → Locals v.val

def expansion (S : Finset (Place K)) : Window S →* Ideles K where
  toFun x := ∏ v : ↥S, slot v.val (x v)
  map_one' := by simp
  map_mul' _ _ := by simp only [Pi.mul_apply,map_mul,Finset.prod_mul_distrib]

def standard (S : Finset (Place K)) : Window S →* classes K :=
  (project K).comp ((finitePart K).comp (expansion S))

def restriction (S : Finset (Place K)) : Ideles K →* Window S where
  toFun t v := localPart v.val t
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

def atPlaces (S : Finset (Place K)) : Kˣ →* Window S :=
  (restriction S).comp (Induction.diagonal K)

lemma atPlaces_eval (a : Kˣ) (v : ↥S) :
    atPlaces S a v = localization v.val a := local_principal _ _

lemma expansion_here (x : Window S) (v : ↥S) :
    localPart v.val (expansion S x) = x v := by
  change localPart v.val (∏ i : ↥S, slot i.val (x i)) = _
  rw [map_prod,Finset.prod_eq_single v,local_here]
  · intro w _ hw
    exact local_else (fun h => hw (Subtype.ext h.symm)) _
  exact fun he => (he (Finset.mem_univ _)).elim

lemma expansion_else (x : Window S) {v : Place K} (h : v ∉ S) :
    localPart v (expansion S x) = 1 := by
  change localPart v (∏ i : ↥S, slot i.val (x i)) = _
  rw [map_prod]
  exact Finset.prod_eq_one (fun i _ => local_else (v:=v) (w:=i.val) (fun e => h (e.symm ▸ i.property)) (x i))

lemma remainder_in (t : Ideles K) (v : Place K) (h : v ∈ S) :
    localPart v (t / expansion S (restriction S t)) = 1 := by
  rw [map_div,div_eq_one,expansion_here _ (⟨v,h⟩ : ↥S)]
  rfl

lemma remainder_out (t : Ideles K) (v : Place K) (h : v ∉ S) :
    values (t / expansion S (restriction S t)) v = values t v := by
  change (panelVal v).order (localPart v _) = (panelVal v).order (localPart v t)
  rw [map_div,expansion_else _ h,div_one]

lemma standard_formula (r : classes K →* H) (x : Window S) :
    r (standard S x) = ∏ v : ↥S, r (placeClass v.val (x v)) := by
  change r (project K (finitePart K (∏ v : ↥S, slot v.val (x v)))) = _
  rw [map_prod,map_prod,map_prod]
  rfl


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBGenerators
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental

open FiniteUnits IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
variable {H : Type u} [CommGroup H] {r : classes K →* H}
variable {S : Finset (Place K)}

lemma Supported.monotone {T : Finset (Place K)} (h : Supported S r) (e : S ⊆ T) :
    Supported T r := fun v hv => h v (fun hv' => hv (e hv'))

lemma suitable {n : ℕ} (hn : 0 < n) (hr : IsLocallyConstant r) :
    ∃ S : Finset (Place K), Covers S ∧ Coprime S n ∧ Supported S r := by
  obtain ⟨A,hA⟩ := covers_some K
  obtain ⟨B,hB⟩ := coprime_some K hn
  obtain ⟨C,hC⟩ := finite_support hr
  refine ⟨A ∪ B ∪ C,?_,?_,hC.monotone (Finset.subset_union_right)⟩
  · intro t
    obtain ⟨x,hx⟩ := hA t
    refine ⟨x,fun v hv => hx v ?_⟩
    simp only [Finset.mem_union,not_or] at hv
    exact hv.1.1
  intro v hv
  simp only [Finset.mem_union,not_or] at hv
  exact hB v hv.1.2

lemma evaluate (hr : IsLocallyConstant r) (hs : Supported S r) (t : Ideles K)
    (ht : ∀ v : Place K, v ∉ S → values t v = 0) :
    restrictFinite r t = r (standard S (restriction S t)) := by
  have h := trivial_away hr hs (t / expansion S (restriction S t)) (remainder_in t)
    (fun v hv => (remainder_out t v hv).trans (ht v hv))
  rw [map_div,div_eq_one] at h
  exact h

lemma full_to_finite (hr : IsLocallyConstant r) (hc : IsEmpty (K →+* ℝ))
    (x : fullGroup K) : r (project K x) = restrictFinite r x.1 := by
  have e : x = finitePart K x.1 * (1,x.2) := Prod.ext (mul_one _).symm (one_mul _).symm
  conv_lhs => rw [e,map_mul,map_mul,arch_trivial hr hc,mul_one]
  rfl

lemma finite_diagonal (hr : IsLocallyConstant r) (hc : IsEmpty (K →+* ℝ))
    (a : Kˣ) : restrictFinite r (Induction.diagonal K a) = 1 := by
  have h := full_to_finite hr hc (Infinity.principal K a)
  rw [project_principal,map_one] at h
  exact h.symm

lemma atPlaces_kernel (hr : IsLocallyConstant r) (hc : IsEmpty (K →+* ℝ))
    (hs : Supported S r) {a : Kˣ} (ha : SUnit S a) :
    r (standard S (atPlaces S a)) = 1 :=
  (evaluate hr hs (Induction.diagonal K a) ha).symm.trans (finite_diagonal hr hc a)

lemma represented (hr : IsLocallyConstant r) (hc : IsEmpty (K →+* ℝ))
    (h : Covers S) (hs : Supported S r) (x : classes K) :
    ∃ y : Window S, r x = r (standard S y) := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Infinity.principal K).range x
  obtain ⟨a,ha⟩ := h x.1
  refine ⟨restriction S (x.1 / Induction.diagonal K a),?_⟩
  change r (project K x) = _
  rw [full_to_finite hr hc,← evaluate hr hs _ ha,map_div,finite_diagonal hr hc,div_one]

lemma window_range (hr : IsLocallyConstant r) (hc : IsEmpty (K →+* ℝ))
    (h : Covers S) (hs : Supported S r) : (r.comp (standard S)).range = r.range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := represented hr hc h hs x
  exact ⟨y,hy.symm⟩

lemma atPlaces_ext {s : classes K →* H} (hr : IsLocallyConstant r) (ht : IsLocallyConstant s)
    (hc : IsEmpty (K →+* ℝ)) (h : Covers S) (hs : Supported S r) (hu : Supported S s)
    (he : ∀ v : ↥S, ∀ y, r (placeClass v.val y) = s (placeClass v.val y)) :
    r = s := by
  apply MonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Infinity.principal K).range x
  obtain ⟨a,ha⟩ := h x.1
  have hr' := evaluate hr hs _ ha
  have hs' := evaluate ht hu _ ha
  rw [map_div,finite_diagonal hr hc,div_one] at hr'
  rw [map_div,finite_diagonal ht hc,div_one] at hs'
  change r (project K x) = s (project K x)
  rw [full_to_finite hr hc,full_to_finite ht hc,hr',hs',standard_formula,standard_formula]
  exact Finset.prod_congr rfl fun v _ => he v _


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBProduct
section





set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental


open Counting NumberField NumberField.InfinitePlace

lemma rank_bound (K : Type u) [Field K] [NumberField K] (hc : IsEmpty (K →+* ℝ)) :
    finrank ℚ K ≤ 2 * (NumberField.Units.rank K + 1) := by
  have hr : nrRealPlaces K = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun i => hc.false (InfinitePlace.embedding_of_isReal i.property)⟩
  unfold NumberField.Units.rank
  rw [← card_add_two_mul_card_eq_rank,card_eq_nrRealPlaces_add_nrComplexPlaces,hr]
  omega

lemma covered_window (S : Finset (Place K)) {n : ℕ} (hn : 0 < n)
    (hc : IsEmpty (K →+* ℝ)) :
    Covered n (n ^ (NumberField.Units.rank K + 1 + S.card) *
       n ^ (NumberField.Units.rank K + 1 + S.card)) (Window S) := by
  let m (v : ↥S) := n^2 * UnitCount.beta (O v.val) n
  have h : ∀ v : ↥S, Covered n (m v) (Locals v.val) :=
    fun v => UnitCount.field_covered (O v.val) hn
  obtain ⟨T,hT,ht⟩ := Covered.pi (M:=fun v : ↥S => Locals v.val) (d:=m) h
  refine ⟨T,hT.trans ?_,ht⟩
  unfold m
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,← pow_mul,
    ← pow_add]
  apply le_trans (Nat.mul_le_mul_left _ (UnitCount.product_bound S hn))
  rw [← pow_add]
  exact Nat.pow_le_pow_right hn (by have := rank_bound K hc; omega)


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBExtend
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4500
namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
namespace NormClasses
open AlgebraicUnits LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open LocalSymbols.Comparison AlgebraicUnits.Chart
attribute [local instance] local_top
namespace Fundamental

open NumberField IdeleBase ConjugateArtin FiniteUnits
open SinglePlace.BaseChange.Conjugation

lemma extend_over (s : K ≃ₐ[ℚ] K) (t : L ≃ₐ[ℚ] L)
    (h : ∀ x, t (algebraMap K L x) = algebraMap K L (s x)) {a b : Place L}
    (k : ConjugateArtin.Over t a b) :
    ConjugateArtin.Over s (Reduction.below K a) (Reduction.below K b) := by
  intro x
  change Split.basic K L x ∈ a.val ↔ Split.basic K L (RingOfIntegers.mapRingHom s x) ∈ b.val
  rw [k]
  have he : RingOfIntegers.mapRingHom t (Split.basic K L x) =
      Split.basic K L (RingOfIntegers.mapRingHom s x) := Subtype.ext (h x.val)
  rw [he]

lemma extend_fields (s : K ≃ₐ[ℚ] K) (t : L ≃ₐ[ℚ] L)
    (h : ∀ x, t (algebraMap K L x) = algebraMap K L (s x)) {a b : Place L}
    (k : ConjugateArtin.Over t a b) :
    k.field ∘ fields (u₀:=Reduction.below K a) (u₁:=a) rfl =
    fields (u₀:=Reduction.below K b) (u₁:=b) rfl ∘ (extend_over s t h k).field := by
  apply (SplitPlace.dense (Reduction.below K a)).equalizer
    (k.field_continuous.comp (fields_cts _))
    ((fields_cts _).comp (extend_over s t h k).field_continuous)
  funext x
  simp only [Function.comp_apply,IdeleBase.global,ConjugateArtin.Over.field_global,h]

lemma extend_move (s : K ≃ₐ[ℚ] K) (t : L ≃ₐ[ℚ] L)
    (h : ∀ x, t (algebraMap K L x) = algebraMap K L (s x)) (z : Ideles K) :
    move t (IdeleBase.base K L z) = IdeleBase.base K L (move s z) := by
  apply ConjugateArtin.components
  intro b
  let k := source_over t b
  rw [move_on_components k,at_above (u₀:=Reduction.below K (source t b)) rfl,
    at_above (u₀:=Reduction.below K b) rfl,move_on_components (extend_over s t h k)]
  exact congrFun (extend_fields s t h k) _

lemma extend_conjugate (s : K ≃ₐ[ℚ] K) (t : L ≃ₐ[ℚ] L)
    (h : ∀ x, t (algebraMap K L x) = algebraMap K L (s x)) (z : fullGroup K) :
    conjugateFull t (extendFull K L z) = extendFull K L (conjugateFull s z) := by
  refine Prod.ext (extend_move s t h z.1) ?_
  apply Subtype.ext
  funext j
  apply congrArg z.2.val
  ext x
  exact congrArg j (h x)

variable {M : Type u} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

lemma below_tower (a : Place M) :
    Reduction.below K a = Reduction.below K (Reduction.below L a) := by
  apply Subtype.ext
  ext x
  change Split.basic K M x ∈ a.val ↔ Split.basic L M (Split.basic K L x) ∈ a.val
  have he : Split.basic K M x = Split.basic L M (Split.basic K L x) :=
    Subtype.ext (IsScalarTower.algebraMap_apply K L M x.val)
  rw [he]

lemma fields_tower (a : Place M) :
    fields (u₀:=Reduction.below L a) (u₁:=a) rfl ∘
      fields (u₀:=Reduction.below K (Reduction.below L a)) (u₁:=Reduction.below L a) rfl =
      fields (below_tower (K:=K) (L:=L) a) := by
  apply (SplitPlace.dense _).equalizer ((fields_cts _).comp (fields_cts _)) (fields_cts _)
  funext x
  simp only [Function.comp_apply,IdeleBase.global,IsScalarTower.algebraMap_apply K L M]

lemma base_tower (z : Ideles K) :
    IdeleBase.base L M (IdeleBase.base K L z) = IdeleBase.base K M z := by
  apply ConjugateArtin.components
  intro a
  rw [at_above (u₀:=Reduction.below L a) rfl,
    at_above (u₀:=Reduction.below K (Reduction.below L a)) rfl,at_above (below_tower (L:=L) a)]
  exact congrFun (fields_tower a) _

lemma extend_tower (z : fullGroup K) :
    extendFull L M (extendFull K L z) = extendFull K M z := by
  refine Prod.ext (base_tower z.1) ?_
  apply Subtype.ext
  funext j
  apply congrArg z.2.val
  ext x
  exact congrArg j (IsScalarTower.algebraMap_apply K L M x).symm


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end
