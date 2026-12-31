import CoreBatch10926
import CoreBatch10919
import CoreBatch16104


-- RedINMap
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


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.BaseChange.Conjugation
variable {v : Place K} {w t : Place L}

namespace LocalBase

def incl (h : Reduction.below K w = v) : FractionRing (O v) →+* FractionRing (O w) :=
  IsFractionRing.lift (g:=(into (O w)).comp (Split.onO h))
    ((IsFractionRing.injective (O w) _).comp (Split.injective h))

lemma incl_int (h : Reduction.below K w = v) (a : O v) :
    incl h (into (O v) a) = into (O w) (Split.onO h a) :=
  IsFractionRing.lift_algebraMap (K:=FractionRing (O v)) (g:=(into (O w)).comp (Split.onO h))
    ((IsFractionRing.injective (O w) _).comp (Split.injective h)) a

lemma incl_global (h : Reduction.below K w = v) (a : K) :
    incl h (PlaceRing.atField v a) = PlaceRing.atField w (algebraMap K L a) := by
  have e : (incl h).comp (PlaceRing.atField v) =
      (PlaceRing.atField w).comp (algebraMap K L) := by
    apply PlaceRing.atField_ext
    intro b
    change incl h (PlaceRing.atField v (algebraMap (OK K) K b)) =
      PlaceRing.atField w (algebraMap (OK L) L (Split.basic K L b))
    rw [PlaceRing.atField_int,PlaceRing.atField_int,incl_int]
    rfl
  exact DFunLike.congr_fun e a

lemma incl_bridge (h : Reduction.below K w = v) (a : FractionRing (O v)) :
    fields h (bridge v a) = bridge w (incl h a) := by
  have e : (fields h).comp (bridge v).toRingHom = (bridge w).toRingHom.comp (incl h) := by
    apply IsFractionRing.ringHom_ext (A:=O v)
    intro b
    change fields h (bridge v (into (O v) b)) = bridge w (incl h (into (O v) b))
    rw [incl_int,bridge_int,bridge_int,on_integer]
    change (FiniteUnits.equiv w (Split.onO h ((FiniteUnits.equiv v).symm (FiniteUnits.equiv v b)))).val = _
    rw [RingEquiv.symm_apply_apply]
  exact DFunLike.congr_fun e a

lemma base_val (h : Reduction.below K w = v) (z : Ideles K) :
    (component w (IdeleBase.base K L z)).val = fields h (component v z).val := by
  subst v
  rfl

lemma fixed_int (h : Reduction.below K w = v) {s : L ≃ₐ[K] L}
    (hs : ConjugateArtin.Over (s.restrictScalars ℚ) w w) (a : O v) :
    hs.ring (Split.onO h a) = Split.onO h a := by
  have he : hs.ring ∘ Split.onO h = Split.onO h := by
    apply (PlaceRing.dense v.val).equalizer (hs.continuous.comp (Split.cont h)) (Split.cont h)
    funext b
    exact congrArg (PlaceRing.incl w.val)
      (show RingOfIntegers.mapRingHom (s.restrictScalars ℚ) (Split.basic K L b) = Split.basic K L b
        from Subtype.ext (s.commutes b.val))
  exact congrFun he a

lemma fixed (h : Reduction.below K w = v) {s : L ≃ₐ[K] L}
    (hs : ConjugateArtin.Over (s.restrictScalars ℚ) w w) (a : FractionRing (O v)) :
    fieldShift hs (incl h a) = incl h a := by
  have e : (fieldShift hs).toRingHom.comp (incl h) = incl h := by
    apply IsFractionRing.ringHom_ext (A:=O v)
    intro b
    change fieldShift hs (incl h (into (O v) b)) = incl h (into (O v) b)
    rw [incl_int,shift_int,fixed_int h hs]
  exact DFunLike.congr_fun e a

end LocalBase


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINGroup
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


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.BaseChange.Conjugation
variable {v : Place K} {w t : Place L}

namespace LocalBase

def D (K : Type u) [Field K] [NumberField K] [Algebra K L] (w : Place L) :
    Subgroup (L ≃ₐ[K] L) where
  carrier := {s | ConjugateArtin.Over (s.restrictScalars ℚ) w w}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {s t} h k => compose_over h k
  inv_mem' := fun {s} h => ConjugateArtin.Over.symm h

lemma fixes (s : D K w) : ConjugateArtin.Over (s.val.restrictScalars ℚ) w w := s.prop

lemma comp_shift {s t : L ≃ₐ[ℚ] L} {a b c : Place L}
    (h : ConjugateArtin.Over s b c) (k : ConjugateArtin.Over t a b)
    (x : FractionRing (O a)) :
    fieldShift (compose_over h k) x = fieldShift h (fieldShift k x) := by
  apply (bridge c).injective
  rw [← shift_bridge,← shift_bridge,← shift_bridge]
  exact (congrFun (compose_field h k) _).symm

def automorphism (h : Reduction.below K w = v) (s : D K w) :
    letI := (incl h).toAlgebra
    FractionRing (O w) ≃ₐ[FractionRing (O v)] FractionRing (O w) :=
  letI := (incl h).toAlgebra
  { fieldShift (fixes s) with commutes' := fixed h (fixes s) }

def action (h : Reduction.below K w = v) :
    letI := (incl h).toAlgebra
    D K w →* (FractionRing (O w) ≃ₐ[FractionRing (O v)] FractionRing (O w)) := by
  letI := (incl h).toAlgebra
  exact MonoidHom.mk' (automorphism h) (fun s t =>
    AlgEquiv.ext (comp_shift (fixes s) (fixes t)))

lemma action_global (h : Reduction.below K w = v) (s : D K w) (x : L) :
    letI := (incl h).toAlgebra
    action h s (PlaceRing.atField w x) = PlaceRing.atField w (s.val x) :=
  shift_global (fixes s) x

lemma action_injective (h : Reduction.below K w = v) :
    letI := (incl h).toAlgebra
    Function.Injective (action h) := by
  letI := (incl h).toAlgebra
  intro s t e
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  apply (PlaceRing.atField w).injective
  rw [← action_global h s,← action_global h t,e]

lemma source_same {s : L ≃ₐ[K] L} (a : Place L)
    (h : ConjugateArtin.Over (s.restrictScalars ℚ) a w) :
    Reduction.below K a = Reduction.below K w := by
  apply Subtype.ext
  ext x
  change Split.basic K L x ∈ a.val ↔ Split.basic K L x ∈ w.val
  rw [h (Split.basic K L x)]
  have he : RingOfIntegers.mapRingHom (s.restrictScalars ℚ) (Split.basic K L x) =
      Split.basic K L x := Subtype.ext (s.commutes x.val)
  rw [he]

end LocalBase


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINProject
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


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.BaseChange.Conjugation
variable {v : Place K} {w t : Place L}

namespace LocalBase

def lift (h : Reduction.below K w = v) : Locals v →* Locals w :=
  Units.map (incl h).toMonoidHom

lemma lift_injective (h : Reduction.below K w = v) : Function.Injective (lift h) := by
  intro x y e
  exact Units.ext ((incl h).injective (congrArg Units.val e))

lemma lift_part (h : Reduction.below K w = v) (x : Ideles K) :
    lift h (localPart v x) = localPart w (IdeleBase.base K L x) := by
  apply (identify w).injective
  rw [component_local]
  apply Units.ext
  rw [base_val h]
  rw [← component_local]
  exact (incl_bridge h (localPart v x).val).symm

lemma move_part {s : L ≃ₐ[ℚ] L} (h : ConjugateArtin.Over s t w) (x : Ideles L) :
    localPart w (move s x) = shift h (localPart t x) := by
  apply (identify w).injective
  rw [component_local]
  apply Units.ext
  rw [move_on_components h,← component_local]
  exact shift_bridge h (localPart t x).val

lemma local_ext {x y : Ideles K} (h : ∀ v, localPart v x = localPart v y) : x = y := by
  apply ConjugateArtin.components
  intro v
  rw [← component_local,← component_local,h]

lemma norm_part [IsGalois K L] (h : Reduction.below K w = v) (x : Ideles L) :
    lift h (localPart v (normFinite K x)) =
      ∏ s : L ≃ₐ[K] L, localPart w (move (s.restrictScalars ℚ) x) := by
  rw [lift_part,normFinite_spec]
  exact map_prod (localPart w) _ _

lemma norm_away [IsGalois K L] (h : Reduction.below K w ≠ v) (x : Locals w) :
    localPart v (normFinite K (slot w x)) = 1 := by
  obtain ⟨t,ht⟩ := places_onto K L v
  apply lift_injective ht
  rw [map_one,norm_part]
  apply Finset.prod_eq_one
  intro s _
  let H := source_over (s.restrictScalars ℚ) t
  have he := source_same (s:=s) _ H
  have hn : source (s.restrictScalars ℚ) t ≠ w :=
    fun e => h ((congrArg (Reduction.below K) e.symm).trans (he.trans ht))
  rw [move_part H,local_else hn,map_one]

lemma finite_part [IsGalois K L] (x : Ideles L) :
    normFull K (finitePart L x) = finitePart K (normFinite K x) := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  funext j
  change infinityAt (above L j) (productFull K (finitePart L x)) = 1
  rw [product_arch]
  exact Finset.prod_eq_one (fun s _ => rfl)

end LocalBase


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINDiagram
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


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.BaseChange.Conjugation
variable {v : Place K} {w t : Place L}

namespace LocalBase

def Aligned (V : FieldView K L) (h : Reduction.below K w = v)
    {l : RootIdeal K} {k : RootIdeal L} (A : Chart v l) (B : Chart w k) :
    letI := (incl h).toAlgebra
    FieldView (FractionRing (O v)) (FractionRing (O w)) → Prop :=
  letI := (incl h).toAlgebra
  fun J => ∀ x : AlgebraicClosure K, J.e (A.i x) = B.i (V.e x)

lemma align_chart (V : FieldView K L) (h : Reduction.below K w = v)
    {k : RootIdeal L} (B : Chart w k) :
    letI := (incl h).toAlgebra
    ∀ J : FieldView (FractionRing (O v)) (FractionRing (O w)),
      ∃ (l : RootIdeal K) (A : Chart v l), Aligned V h A B J := by
  letI := (incl h).toAlgebra
  intro J
  let i : AlgebraicClosure K →+* Ω v :=
    J.e.symm.toRingHom.comp (B.i.comp V.e.toRingHom)
  have hi (x : AlgebraicClosure K) : J.e (i x) = B.i (V.e x) := J.e.apply_symm_apply _
  have he (x : K) : i (algebraMap K _ x) = ground v x := by
    apply J.e.injective
    rw [hi,V.e.commutes,IsScalarTower.algebraMap_apply K L (AlgebraicClosure L),B.onK]
    change algebraMap (FractionRing (O w)) _ (PlaceRing.atField w (algebraMap K L x)) =
      J.e (algebraMap (FractionRing (O v)) _ (PlaceRing.atField v x))
    rw [J.e.commutes,← incl_global h]
    rfl
  exact ⟨AlgebraicUnits.prime i,⟨i,he,fun _ => Iff.rfl⟩,hi⟩

lemma Aligned.transfer {V : FieldView K L} {h : Reduction.below K w = v}
    {l : RootIdeal K} {k : RootIdeal L} {A : Chart v l} {B : Chart w k} :
    letI := (incl h).toAlgebra
    ∀ {J : FieldView (FractionRing (O v)) (FractionRing (O w))}, Aligned V h A B J →
      ∀ τ : LocalGroup (O w), V.emb (B.ρ τ) = A.ρ (J.emb τ) := by
  letI := (incl h).toAlgebra
  intro J e τ
  apply AlgEquiv.ext
  intro x
  apply V.e.injective
  apply B.i.injective
  rw [V.compat,← B.ρ_apply,← e,← e,← A.ρ_apply,J.compat]

lemma Aligned.ground {V : FieldView K L} {h : Reduction.below K w = v}
    {l : RootIdeal K} {k : RootIdeal L} {A : Chart v l} {B : Chart w k} :
    letI := (incl h).toAlgebra
    ∀ {J : FieldView (FractionRing (O v)) (FractionRing (O w))}, Aligned V h A B J →
      ∀ x : L, A.i (V.subfield x) = J.subfield (PlaceRing.atField w x) := by
  letI := (incl h).toAlgebra
  intro J e x
  apply J.e.injective
  rw [e,V.over,B.onK,J.over]
  rfl

end LocalBase


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINFixed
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


open IntermediateField

lemma stable_field {A B : Type u} [Field A] [Field B] [Algebra A B] {G : Type u} [Group G]
    [Finite G] (f : G →* (B ≃ₐ[A] B))
    (h : ∀ x : B, (∀ s, f s x = x) → ∃ y : A, algebraMap A B y = x) :
    FiniteDimensional A B ∧ IsGalois A B ∧ Function.Surjective f := by
  have he : IntermediateField.fixedField f.range = ⊥ := by
    apply bot_unique
    intro x hx
    exact IntermediateField.mem_bot.mpr
      (h x (fun s => (IntermediateField.mem_fixedField_iff f.range x).mp hx (f s) ⟨s,rfl⟩))
  letI : Finite f.range := Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective f)
  haveI : FiniteDimensional (IntermediateField.fixedField f.range) B :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield f.range B) B)
  haveI : FiniteDimensional A (IntermediateField.fixedField f.range) := by rw [he]; infer_instance
  haveI : FiniteDimensional A B := Module.Finite.trans (IntermediateField.fixedField f.range) B
  have hf := IntermediateField.fixingSubgroup_fixedField f.range
  rw [he,IntermediateField.fixingSubgroup_bot] at hf
  rw [← hf] at he
  refine ⟨inferInstance,IsGalois.of_fixedField_eq_bot A B he,?_⟩
  exact MonoidHom.range_eq_top.mp hf.symm


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINSum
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


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin
open SinglePlace.BaseChange.Conjugation

def sumLattice (K : Type u) [Field K] [NumberField K] [Algebra K L] (x : lattice L) :
    lattice L := ∑ s : L ≃ₐ[K] L, moved (s.restrictScalars ℚ) x

lemma principal_sum {I : Type u} (T : Finset I) (x : I → 𝓞 L) :
    CMNorm.principal (∑ i ∈ T, x i) = ∑ i ∈ T, CMNorm.principal (x i) := by
  funext v
  rw [Finset.sum_apply]
  exact map_sum (PlaceRing.incl v.val) _ _

lemma sum_principal [IsGalois K L] (x : 𝓞 L) :
    sumLattice K (CMNorm.principal x) ∈ Set.range (from_base K L) := by
  let b := ∑ s : L ≃ₐ[K] L, RingOfIntegers.mapRingHom (s.restrictScalars ℚ) x
  have hb : algebraMap K L (Algebra.trace K L x.val) = b.val := by
    rw [trace_eq_sum_automorphisms]
    exact (map_sum (algebraMap (𝓞 L) L) (fun s : L ≃ₐ[K] L => RingOfIntegers.mapRingHom (s.restrictScalars ℚ) x) Finset.univ).symm
  have hi : IsIntegral ℤ (Algebra.trace K L x.val) :=
    (isIntegral_algebraMap_iff (algebraMap K L).injective).mp (hb.symm ▸ b.prop)
  let z : 𝓞 K := ⟨Algebra.trace K L x.val,hi⟩
  have he : Split.basic K L z = b := Subtype.ext hb
  refine ⟨CMNorm.principal z,?_⟩
  unfold sumLattice
  simp_rw [moved_principal]
  rw [← principal_sum]
  funext v
  change PlaceRing.incl v.val (Split.basic K L z) = PlaceRing.incl v.val b
  rw [he]

lemma all_sums [IsGalois K L] (x : lattice L) :
    sumLattice K x ∈ Set.range (from_base K L) := by
  have hc : Continuous (from_base K L) :=
    continuous_pi fun v ↦ (Split.cont (v:=Reduction.below K v) (w:=v) rfl).comp
      (continuous_apply (Reduction.below K v))
  have hm (s : L ≃ₐ[ℚ] L) : Continuous (moved s) :=
    continuous_pi fun v => (source_over s v).continuous.comp (continuous_apply (source s v))
  have ht : Continuous (sumLattice K (L:=L)) :=
    continuous_finset_sum _ fun _ _ => hm _
  have he : Set.range (CMNorm.principal (L:=L)) ⊆
      (sumLattice K) ⁻¹' Set.range (from_base K L) := by
    rintro _ ⟨a,rfl⟩
    exact sum_principal a
  exact closure_minimal he ((isCompact_range hc).isClosed.preimage ht) (dense_principal L x)

end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINStable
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


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.BaseChange.Conjugation
variable {v : Place K} {w t : Place L}

namespace LocalBase

variable [IsGalois K L]

lemma source_mem {s : L ≃ₐ[K] L} :
    s ∈ D K w ↔ source (s.restrictScalars ℚ) w = w := by
  constructor
  · intro h
    have H : ConjugateArtin.Over (s.restrictScalars ℚ) w w := h
    exact H.symm.unique (source_over (s.restrictScalars ℚ) w).symm
  · intro h
    have H := source_over (s.restrictScalars ℚ) w
    rwa [h] at H

lemma moved_val {s : L ≃ₐ[ℚ] L} {v : Place L} (h : ConjugateArtin.Over s v w)
    (b : lattice L) : Fundamental.moved s b w = h.ring (b v) := by
  have he : v = source s w := (source_over s w).symm.unique h.symm
  subst v
  rfl

lemma sum_preimage (h : Reduction.below K w = v) (a : O w) :
    ∃ b : O v, Split.onO h b = ∑ s : D K w, (fixes s).ring a := by
  let b : lattice L := Pi.single w a
  obtain ⟨t,ht⟩ := all_sums (K:=K) b
  have eh : Split.onO h (t v) = sumLattice K b w := by
    subst v
    exact congrFun ht w
  refine ⟨t v,eh.trans ?_⟩
  unfold sumLattice
  rw [Finset.sum_apply]
  symm
  refine Fintype.sum_of_injective (fun s : D K w => s.val) Subtype.val_injective _ _ ?_ ?_
  · intro s hs
    have hn : source (s.restrictScalars ℚ) w ≠ w := fun e => hs ⟨⟨s,source_mem.mpr e⟩,rfl⟩
    rw [moved_val (source_over _ w),show b (source (s.restrictScalars ℚ) w) = 0 by simp [b,Pi.single_eq_of_ne hn],map_zero]
  · intro s
    rw [moved_val (fixes s),show b w = a by simp [b]]

lemma integral_preimage (h : Reduction.below K w = v) (a : O w)
    (ha : ∀ s : D K w, fieldShift (fixes s) (into (O w) a) = into (O w) a) :
    ∃ y : FractionRing (O v), incl h y = into (O w) a := by
  obtain ⟨b,hb⟩ := sum_preimage h a
  have eq (s : D K w) : (fixes s).ring a = a := by
    apply (IsFractionRing.injective (O w) (FractionRing (O w)))
    exact (shift_int (fixes s) a).symm.trans (ha s)
  simp_rw [eq] at hb
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
  haveI := (PlaceRing.atField w).charZero
  have hn : (Fintype.card (D K w) : FractionRing (O w)) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨into (O v) b / Fintype.card (D K w),?_⟩
  rw [map_div₀,incl_int,hb,map_mul,map_natCast,map_natCast,mul_comm,mul_div_cancel_right₀ _ hn]

lemma fixed_preimage (h : Reduction.below K w = v) (a : FractionRing (O w))
    (ha : ∀ s : D K w, fieldShift (fixes s) a = a) :
    ∃ y : FractionRing (O v), incl h y = a := by
  rcases ValuationRing.isInteger_or_isInteger (O w) a with ⟨b,hb⟩|⟨b,hb⟩
  · exact hb ▸ integral_preimage h b (by rw [hb];exact ha)
  have he (s : D K w) : fieldShift (fixes s) (into (O w) b) = into (O w) b := by
    rw [hb,map_inv₀,ha]
  obtain ⟨x,hx⟩ := integral_preimage h b he
  exact ⟨x⁻¹,by rw [map_inv₀,hx,hb,inv_inv]⟩

theorem local_galois (h : Reduction.below K w = v) :
    letI := (incl h).toAlgebra
    FiniteDimensional (FractionRing (O v)) (FractionRing (O w)) ∧
    IsGalois (FractionRing (O v)) (FractionRing (O w)) ∧ Function.Surjective (action h) := by
  letI := (incl h).toAlgebra
  exact stable_field (action h) (fixed_preimage h)

end LocalBase


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINNorm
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


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.BaseChange.Conjugation
variable {v : Place K} {w t : Place L}

namespace LocalBase

variable [IsGalois K L]

def localNorm (h : Reduction.below K w = v) : Locals w →* Locals v :=
  letI := (incl h).toAlgebra
  Units.map (Algebra.norm (FractionRing (O v)) (S:=FractionRing (O w)))

theorem norm_formula (h : Reduction.below K w = v) (x : Locals w) :
    lift h (localNorm h x) = ∏ s : D K w, shift (fixes s) x := by
  letI := (incl h).toAlgebra
  obtain ⟨hd,hg,ho⟩ := local_galois h
  let e := Equiv.ofBijective (action h) ⟨action_injective h,ho⟩
  apply Units.ext
  change algebraMap (FractionRing (O v)) (FractionRing (O w))
    (Algebra.norm (FractionRing (O v)) (S:=FractionRing (O w)) x.val) =
    (Units.coeHom _) (∏ s : D K w, shift (fixes s) x)
  rw [Algebra.norm_eq_prod_automorphisms,map_prod]
  exact (Fintype.prod_equiv e _ _ (fun s => rfl)).symm

theorem norm_here (h : Reduction.below K w = v) (x : Locals w) :
    localPart v (normFinite K (slot w x)) = localNorm h x := by
  apply lift_injective h
  rw [norm_part,norm_formula]
  symm
  refine Fintype.prod_of_injective (fun s : D K w => s.val) Subtype.val_injective _ _ ?_ ?_
  · intro s hs
    have hn : source (s.restrictScalars ℚ) w ≠ w := fun e => hs ⟨⟨s,source_mem.mpr e⟩,rfl⟩
    rw [move_part (source_over _ w),local_else hn,map_one]
  · intro s
    rw [move_part (fixes s),local_here]

theorem norm_slot (h : Reduction.below K w = v) (x : Locals w) :
    normFinite K (slot w x) = slot v (localNorm h x) := by
  apply local_ext
  intro a
  by_cases he : a = v
  · subst a
    rw [local_here,norm_here h]
  rw [norm_away (show Reduction.below K w ≠ a from fun e => he (e.symm.trans h)),local_else he]

theorem norm_place (h : Reduction.below K w = v) (x : Locals w) :
    normClass K L (placeClass w x) = placeClass v (localNorm h x) := by
  rw [placeClass,placeClass,normClass_project,finite_part,norm_slot h]

end LocalBase


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINDecomposition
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


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.BaseChange.Conjugation
variable {v : Place K} {w t : Place L}

namespace LocalBase
lemma choose_view {A B : Type u} [Field A] [Field B] [Algebra A B] [FiniteDimensional A B] :
    Nonempty (FieldView A B) := ⟨⟨IsAlgClosure.equiv _ _ _⟩⟩

variable [IsGalois K L]

lemma restriction_pair (V : FieldView K L) (h : Reduction.below K w = v)
    {l : RootIdeal K} {k : RootIdeal L} {A : Chart v l} {B : Chart w k} :
    letI := (incl h).toAlgebra
    letI := (local_galois h).2.1
    ∀ J : FieldView (FractionRing (O v)) (FractionRing (O w)), Aligned V h A B J →
      ∀ (a : LocalGroup (O v)) (s : D K w), Step.restriction J a = action h s →
        Step.restriction V (A.ρ a) = s.val := by
  letI := (incl h).toAlgebra
  letI := (local_galois h).2.1
  intro J e a s hs
  apply AlgEquiv.ext
  intro x
  apply V.subfield.injective
  apply A.i.injective
  change A.i (V.subfield (Step.restriction V (A.ρ a) x)) = A.i (V.subfield (s.val x))
  rw [Step.commutes,← A.ρ_apply,Aligned.ground (h:=h) e,
      Aligned.ground (h:=h) e,← Step.commutes,hs,action_global]

lemma restriction_range (V : FieldView K L) (h : Reduction.below K w = v) :
    ∃ (l : RootIdeal K) (A : Chart v l),
      ((Step.restriction V).comp A.ρ).range = D K w := by
  letI := (incl h).toAlgebra
  obtain ⟨hd,hg,ho⟩ := local_galois h
  obtain ⟨J⟩ := choose_view (A:=FractionRing (O v)) (B:=FractionRing (O w))
  obtain ⟨l,A,e⟩ := align_chart V h (chart w).2 J
  refine ⟨l,A,?_⟩
  ext s
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨z,hz⟩ := ho (Step.restriction J a)
    exact (restriction_pair V h J e a z hz.symm).symm ▸ z.prop
  · intro hs
    let z : D K w := ⟨s,hs⟩
    obtain ⟨a,ha⟩ := Step.onto J (action h z)
    exact ⟨a,restriction_pair V h J e a z ha⟩

variable {H : Type u} [CommGroup H] {q : GK K →* H}

lemma restriction_kernel (V : FieldView K L) (h : Reduction.below K w = v)
    (hq : q.ker = V.emb.range) {l : RootIdeal K} {k : RootIdeal L}
    {A : Chart v l} {B : Chart w k} :
    letI := (incl h).toAlgebra
    ∀ J : FieldView (FractionRing (O v)) (FractionRing (O w)), Aligned V h A B J →
      (q.comp A.ρ).ker = J.emb.range := by
  letI := (incl h).toAlgebra
  letI := (local_galois h).2.1
  intro J e
  ext a
  obtain ⟨s,hs⟩ := (local_galois h).2.2 (Step.restriction J a)
  change A.ρ a ∈ q.ker ↔ a ∈ J.emb.range
  rw [hq,← Step.kernel V,← Step.kernel J,MonoidHom.mem_ker,MonoidHom.mem_ker,
    restriction_pair V h J e a s hs.symm]
  change s.val = 1 ↔ Step.restriction J (show LocalGroup (O v) from a) = 1
  refine Iff.trans ?_ (show action h s = 1 ↔ _ from iff_of_eq (congrArg (· = 1) hs))
  exact ⟨fun h => by rw [show s = 1 from Subtype.ext h,map_one],
    fun h₀ => congrArg Subtype.val ((map_eq_one_iff (action h) (action_injective h)).mp h₀)⟩

end LocalBase


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINUnit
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


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.BaseChange.Conjugation
variable {v : Place K} {w t : Place L}

namespace LocalBase
variable [IsGalois K L]

lemma norm_integral (h : Reduction.below K w = v) {u : (O v)ˣ} {x : Locals w}
    (hx : localNorm h x = unitsInto (O v) u) (a : O w) (ha : into (O w) a = x.val) :
    IsUnit a := by
  have he : (∏ s : D K w, (fixes s).ring a) = Split.onO h u.val := by
    apply into_inj
    rw [map_prod,← incl_int]
    have hn := norm_formula h x
    rw [hx] at hn
    have he := congrArg Units.val hn
    change incl h (into (O v) u.val) = (Units.coeHom (FractionRing (O w)))
      (∏ s : D K w, shift (fixes s) x) at he
    rw [he,map_prod]
    exact Finset.prod_congr rfl fun s _ => by
      change into (O w) ((fixes s).ring a) = fieldShift (fixes s) x.val
      rw [← ha,shift_int]
  have hu : IsUnit (∏ s : D K w, (fixes s).ring a) := by
    rw [he]
    exact u.isUnit.map _
  have hd : ((fixes (1 : D K w)).ring a) ∣ (∏ s : D K w, (fixes s).ring a) :=
    Finset.dvd_prod_of_mem (fun s : D K w => (fixes s).ring a) (Finset.mem_univ (1 : D K w))
  have h₁ := isUnit_of_dvd_unit hd hu
  simpa only [RingEquiv.symm_apply_apply] using h₁.map (fixes (1 : D K w)).ring.symm

lemma norm_unit (h : Reduction.below K w = v) {u : (O v)ˣ} {x : Locals w}
    (hx : localNorm h x = unitsInto (O v) u) :
    ∃ b : (O w)ˣ, x = unitsInto (O w) b := by
  rcases ValuationRing.isInteger_or_isInteger (O w) (show FractionRing (O w) from x.val) with
    ⟨a,ha⟩|⟨a,ha⟩
  · exact ⟨(norm_integral h hx a ha).unit,Units.ext ha.symm⟩
  have he : localNorm h x⁻¹ = unitsInto (O v) u⁻¹ := by rw [map_inv,map_inv,hx]
  have he' : into (O w) a = (x⁻¹).val := ha.trans (Units.val_inv_eq_inv_val _).symm
  let b := (norm_integral h he a he').unit
  have hb : x⁻¹ = unitsInto (O w) b := Units.ext he'.symm
  exact ⟨b⁻¹,by rw [map_inv,← hb,inv_inv]⟩

end LocalBase


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINTransfer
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


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.BaseChange.Conjugation
variable {v : Place K} {w t : Place L}

namespace LocalBase
variable [IsGalois K L]

lemma norm_test (N : P.FiniteNorm) (h : Reduction.below K w = v) :
    letI := (incl h).toAlgebra
    ∀ (J : FieldView (FractionRing (O v)) (FractionRing (O w))) (x : Locals w)
      (τ : LocalGroup (O w)), projection _ τ = (P.localMap (O w)).art x →
      projection _ (J.emb τ) = (P.localMap (O v)).art (localNorm h x) := by
  letI := (incl h).toAlgebra
  intro J x τ hτ
  have hf : (incl h).Finite := (local_galois h).1
  haveI : IsLocalHom (Split.onO h) := Split.localMap h
  obtain ⟨σ,hσ⟩ := Global.projection_onto _ ((P.localMap (O v)).art (localNorm h x))
  exact (LocalSymbols.test (σ:=J.emb τ) (τ:=σ)
    (N (Split.onO h) (incl h) hf (incl_int h) J x τ σ hτ hσ)).trans hσ

theorem projected (N : P.FiniteNorm) (V : FieldView K L) (h : Reduction.below K w = v)
    (x : Locals w) (σ : GK L) (hσ : projection _ σ = P.contribution w x) :
    projection _ (V.emb σ) = P.contribution v (localNorm h x) := by
  letI := (incl h).toAlgebra
  haveI := (local_galois h).1
  obtain ⟨J⟩ := choose_view (A:=FractionRing (O v)) (B:=FractionRing (O w))
  obtain ⟨l,A,e⟩ := align_chart V h (chart w).2 J
  obtain ⟨τ,hτ⟩ := Global.projection_onto _ ((P.localMap (O w)).art x)
  have he : projection _ (V.emb σ) = projection _ (V.emb ((chart w).2.ρ τ)) :=
    congrArg (mapAb V.emb V.continuous) (hσ.trans (projected_at (chart w).2 hτ).symm)
  rw [he,Aligned.transfer (V:=V) (h:=h) e]
  exact projected_at A (norm_test N h J x τ hτ)

end LocalBase

lemma Matches.norm [IsGalois K L] (N : P.FiniteNorm) (V : FieldView K L)
    {H : Type u} [CommGroup H] {r : classes K →* H} {q : GK K →* H} (hm : Matches P r q) :
    Matches P (r.comp (normClass K L)) (q.comp V.emb) := by
  intro w x σ hσ
  let h : Reduction.below K w = Reduction.below K w := rfl
  rw [MonoidHom.comp_apply,LocalBase.norm_place h]
  exact hm _ _ _ (LocalBase.projected N V h x σ hσ)


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINCharacter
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


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.BaseChange.Conjugation
variable {v : Place K} {w t : Place L}

variable {H : Type u} [CommGroup H] {q : GK K →* H}

def localValue (P : LocalSymbols.{u}) (hq : IsLocallyConstant q) (v : Place K) :
    Locals v →* H :=
  (Global.abelian hq).choose.comp
    ((mapAb (chart v).2.ρ (chart v).2.cont).comp (P.localMap (O v)).art)

lemma evaluate_apply (hq : IsLocallyConstant q) {x : Locals v} {a : GK K}
    (h : projection _ a = P.contribution v x) : localValue P hq v x = q a := by
  change (Global.abelian hq).choose (P.contribution v x) = _
  rw [← h]
  exact (Global.abelian hq).choose_spec.2 a

lemma evaluate_chart (hq : IsLocallyConstant q) {x : Locals v} {g : LocalGroup (O v)}
    {l : RootIdeal K} (A : Chart v l) (h : projection _ g = (P.localMap (O v)).art x) :
    localValue P hq v x = q (A.ρ g) := evaluate_apply hq (projected_at A h)

lemma evaluate_comp (P : LocalSymbols.{u}) (hq : IsLocallyConstant q)
    {H' : Type u} [CommGroup H'] (f : H →* H') (v : Place K) :
    localValue P (q:=f.comp q) (hq.comp f) v = f.comp (localValue P hq v) := by
  apply MonoidHom.ext
  intro x
  obtain ⟨a,ha⟩ := Global.projection_onto K (P.contribution v x)
  rw [evaluate_apply _ ha,MonoidHom.comp_apply,MonoidHom.comp_apply,evaluate_apply _ ha]

lemma evaluate_mul (P : LocalSymbols.{u}) (hq : IsLocallyConstant q)
    {q' : GK K →* H} (hq' : IsLocallyConstant q') (v : Place K) :
    localValue P (q:=q*q') (hq.mul hq') v = localValue P hq v * localValue P hq' v := by
  apply MonoidHom.ext
  intro x
  obtain ⟨a,ha⟩ := Global.projection_onto K (P.contribution v x)
  rw [evaluate_apply _ ha,MonoidHom.mul_apply,MonoidHom.mul_apply,evaluate_apply _ ha,evaluate_apply _ ha]

lemma matches_evaluate (hq : IsLocallyConstant q) {r : classes K →* H} :
    Matches P r q ↔ ∀ (v : Place K) (x : Locals v), r (placeClass v x) = localValue P hq v x := by
  constructor
  · intro h v x
    obtain ⟨a,ha⟩ := Global.projection_onto K (P.contribution v x)
    exact (h v x a ha).trans (evaluate_apply hq ha).symm
  · intro h v x σ he
    exact (h v x).trans (evaluate_apply hq he)

lemma evaluate_eq (hq : IsLocallyConstant q) {l : RootIdeal K} (A : Chart v l)
    {c : TopologicalAbelianization (LocalGroup (O v)) →* H}
    (hc : ∀ a, c (projection _ a) = q (A.ρ a)) :
    localValue P hq v = c.comp (P.localMap (O v)).art := by
  apply MonoidHom.ext
  intro x
  obtain ⟨a,ha⟩ := Global.projection_onto _ ((P.localMap (O v)).art x)
  exact (evaluate_chart hq A ha).trans ((hc a).symm.trans (congrArg c ha))


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINEvaluation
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


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.BaseChange.Conjugation
variable {v : Place K} {w t : Place L}

variable {H : Type u} [CommGroup H] [Finite H] {q : GK K →* H}
variable (d : EveryField.{u})

theorem finite_evaluation (hq : IsLocallyConstant q) {l : RootIdeal K} (A : Chart v l) :
    ∃ B : Layer (FractionRing (O v)),
      B.E.fixingSubgroup = (q.comp A.ρ).ker ∧
      (localValue d.theorems.fields.allFields hq v).ker = B.normGroup ∧
      (localValue d.theorems.fields.allFields hq v).range = (q.comp A.ρ).range := by
  obtain ⟨c,hc,he⟩ := Global.abelian (χ:=q.comp A.ρ) (hq.comp_continuous A.cont)
  let t : FiniteComparison.Test (TopologicalAbelianization (LocalGroup (O v))) := { H := H, χ := c, locally := hc }
  have e : localValue d.theorems.fields.allFields hq v =
      (d (O v)).localData.toReciprocity.atTest t :=
    (evaluate_eq (P:=d.theorems.fields.allFields) hq A (c:=c) he).trans
      ((d (O v)).evaluations t)
  refine ⟨(FiniteComparison.FiniteExtensions.cut t).layer,?_,?_,?_⟩
  · rw [FiniteComparison.FiniteExtensions.Cut.ker]
    exact congrArg MonoidHom.ker (MonoidHom.ext he)
  · rw [e]
    exact (d (O v)).localData.toReciprocity.norm t
  · rw [e,(d (O v)).localData.toReciprocity.image]
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨g,rfl⟩ := Global.projection_onto _ a
      exact ⟨g,(he g).symm⟩
    rintro ⟨g,rfl⟩
    exact ⟨_,he g⟩

theorem evaluate_range (hq : IsLocallyConstant q) {l : RootIdeal K} (A : Chart v l) :
    (localValue d.theorems.fields.allFields hq v).range = (q.comp A.ρ).range :=
  (finite_evaluation d hq A).choose_spec.2.2

theorem evaluate_norm (hq : IsLocallyConstant q) {l : RootIdeal K} (A : Chart v l)
    {E : Type u} [Field E] [Algebra (FractionRing (O v)) E]
    (J : FieldView (FractionRing (O v)) E) (hJ : (q.comp A.ρ).ker = J.emb.range) :
    (localValue d.theorems.fields.allFields hq v).ker =
      (Units.map (Algebra.norm (FractionRing (O v)) (S:=E))).range := by
  obtain ⟨B,hB,hk,_⟩ := finite_evaluation d hq A
  have h : B.E = J.subfield.fieldRange := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup B.E,hB,hJ,J.range_eq,
      InfiniteGalois.fixedField_fixingSubgroup]
  let e : E ≃ₐ[FractionRing (O v)] B.E := h.symm ▸ AlgEquiv.ofInjectiveField J.subfield
  rw [hk]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨Units.map e.symm.toMonoidHom y,Units.ext (Algebra.norm_eq_of_algEquiv e.symm y.val)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨Units.map e.toMonoidHom y,Units.ext (Algebra.norm_eq_of_algEquiv e y.val)⟩


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINLocal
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


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.BaseChange.Conjugation
variable {v : Place K} {w t : Place L}

namespace LocalBase

variable [IsGalois K L] (d : EveryField.{u})
variable {H : Type u} [CommGroup H] [Finite H] {q : GK K →* H}

lemma local_kernel (V : FieldView K L) (hq : IsLocallyConstant q) (he : q.ker = V.emb.range)
    (h : Reduction.below K w = v) :
    (localValue d.theorems.fields.allFields hq v).ker = (localNorm h).range := by
  letI := (incl h).toAlgebra
  haveI := (local_galois h).1
  obtain ⟨J⟩ := choose_view (A:=FractionRing (O v)) (B:=FractionRing (O w))
  obtain ⟨l,A,e⟩ := align_chart V h (chart w).2 J
  exact evaluate_norm (E:=FractionRing (O w)) d hq A J (restriction_kernel V h he J e)

lemma local_range (V : FieldView K L) (hc : commutative K L) (h : Reduction.below K w = v) :
    letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := hc }
    (localValue d.theorems.fields.allFields (restrict_locally V) v).range = D K w := by
  letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := hc }
  obtain ⟨l,A,e⟩ := restriction_range V h
  exact (evaluate_range d (restrict_locally V) A).trans e

lemma integral_lift (V : FieldView K L) (hq : IsLocallyConstant q) (he : q.ker = V.emb.range)
    (v : Place K) (a : (O v)ˣ)
    (ha : localValue d.theorems.fields.allFields hq v (unitsInto (O v) a) = 1) :
    slot v (unitsInto (O v) a) ∈ ((normFinite K (L:=L)).comp (integralUnits L)).range := by
  obtain ⟨w,hw⟩ := places_onto K L v
  have hk : unitsInto (O v) a ∈ (localNorm hw).range := by
    rw [← local_kernel d V hq he hw]
    exact ha
  obtain ⟨x,hx⟩ := hk
  obtain ⟨b,hb⟩ := norm_unit hw hx
  refine ⟨Pi.mulSingle w (OrdinaryGrading.onUnits w b),?_⟩
  change normFinite K (single w _) = _
  rw [← slot_unit]
  change normFinite K (slot w (unitsInto (O w) b)) = _
  rw [← hb,norm_slot hw,hx]

end LocalBase


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINRamification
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


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.BaseChange.Conjugation
variable {v : Place K} {w t : Place L}

namespace Ramification

lemma multiply (z : L) : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : L) * z) := by
  have h : IsAlgebraic ℤ z := (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr
    (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨d,hd,hi⟩ := h.exists_integral_multiple
  exact ⟨d,hd,by rwa [← zsmul_eq_mul]⟩

lemma moved_integer {σ : L ≃ₐ[K] L} (hs : σ ≠ 1) : ∃ a : 𝓞 L, σ a.val ≠ a.val := by
  obtain ⟨x,hx⟩ : ∃ x : L, σ x ≠ x := by
    by_contra! h
    exact hs (AlgEquiv.ext h)
  obtain ⟨d,hd,hi⟩ := multiply x
  refine ⟨⟨_,hi⟩,?_⟩
  change σ (d * x) ≠ d * x
  rw [map_mul,map_intCast]
  exact fun e => hx (mul_left_cancel₀ (Int.cast_ne_zero.mpr hd) e)

lemma eventually_unit (K : Type u) [Field K] [NumberField K] {d : ℤ} (hd : d ≠ 0) :
    ∀ᶠ v : Place K in cofinite, IsUnit (d : O v) := by
  obtain ⟨S,hS⟩ := coprime_some K (Int.natAbs_pos.mpr hd)
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
  have h := hS v hv
  cases d with
  | ofNat n => simpa using h
  | negSucc n =>
    rw [Int.cast_negSucc]
    have hh : IsUnit ((n+1 : ℕ) : O v) := h
    simpa only [Nat.cast_add,Nat.cast_one] using hh.neg

lemma eventually_distinct (K : Type u) [Field K] [NumberField K] {x : L} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, ∀ (j : L →+* Ω v) (a : ValRing (O v)), a.val = j x →
      residue _ a ≠ 0 := by
  obtain ⟨d,hd,hi⟩ := multiply x⁻¹
  filter_upwards [eventually_unit K hd] with v hv
  intro j a ha
  let t : 𝓞 L := ⟨_,hi⟩
  let b : ValRing (O v) := ⟨j t.val,AlgebraicUnits.integral_image j t⟩
  have he : a*b = (d : ValRing (O v)) := by
    apply Subtype.ext
    change a.val * j ((d:L)*x⁻¹) = _
    rw [ha,← map_mul,mul_left_comm,mul_inv_cancel₀ hx,mul_one,map_intCast]
    exact (map_intCast (algebraMap (ValRing (O v)) (Ω v)) d).symm
  have hd' := hv.map (algebraMap (O v) (ValRing (O v)))
  rw [map_intCast,← he] at hd'
  exact ((isUnit_of_mul_isUnit_left hd').map (residue _)).ne_zero

end Ramification


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINUnramified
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


open NumberField IsDedekindDomain FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.BaseChange.Conjugation
variable {v : Place K} {w t : Place L}

namespace Ramification
variable [IsGalois K L]

lemma eventually_not_equal (V : FieldView K L) {σ : L ≃ₐ[K] L} (hs : σ ≠ 1) :
    ∀ᶠ v : Place K in cofinite, ∀ g : LocalGroup (O v), ResiduePower (O v) g 1 →
      Step.restriction V ((chart v).2.ρ g) ≠ σ := by
  obtain ⟨x,hx⟩ := moved_integer hs
  filter_upwards [eventually_distinct K (sub_ne_zero.mpr hx)] with v hv
  intro g hg he
  let A := (chart v).2
  let j := A.i.comp V.subfield.toRingHom
  let a : ValRing (O v) := ⟨j x.val,AlgebraicUnits.integral_image j x⟩
  have e : (integralAction g a - a).val = j (σ x.val - x.val) := by
    rw [map_sub,← he]
    change g (A.i (V.subfield x.val)) - j x.val =
      A.i (V.subfield (Step.restriction V (A.ρ g) x.val)) - j x.val
    rw [Step.commutes,← A.ρ_apply]
  exact hv j _ e (by rw [map_sub,hg,pow_one,sub_self])

lemma away (V : FieldView K L) :
    ∀ᶠ v : Place K in cofinite, ∀ g : LocalGroup (O v), ResiduePower (O v) g 1 →
      Step.restriction V ((chart v).2.ρ g) = 1 := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ σ : {z : L ≃ₐ[K] L // z ≠ 1},
      ∀ g : LocalGroup (O v), ResiduePower (O v) g 1 →
        Step.restriction V ((chart v).2.ρ g) ≠ σ.val :=
    eventually_all.mpr (fun σ => eventually_not_equal V σ.prop)
  filter_upwards [h] with v hv
  intro g hg
  exact Classical.byContradiction fun he => hv ⟨_,he⟩ g hg rfl

end Ramification

variable {H : Type u} [CommGroup H] {q : GK K →* H}

theorem evaluate_away (P : LocalSymbols.{u}) (hq : IsLocallyConstant q) :
    ∀ᶠ v : Place K in cofinite, ∀ u : (O v)ˣ,
      localValue P hq v (unitsInto (O v) u) = 1 := by
  obtain ⟨Y⟩ := realization (H:=q.ker) (hq.isOpen_fiber 1)
  haveI := galois (χ:=q) (Z:=Y.view) Y.image
  filter_upwards [Ramification.away Y.view] with v hv
  intro u
  obtain ⟨g,hg,he⟩ := ((P.localMap (O v)).image _).mp
    (show (P.localMap (O v)).art (unitsInto (O v) u) ∈
      ((P.localMap (O v)).art.comp (unitsInto (O v))).range from ⟨u,rfl⟩)
  rw [evaluate_chart hq (chart v).2 he]
  change (chart v).2.ρ g ∈ q.ker
  rw [← Y.image,← Step.kernel]
  exact hv g hg

theorem evaluate_lc (P : LocalSymbols.{u}) (hq : IsLocallyConstant q) (v : Place K) :
    IsLocallyConstant ((localValue P hq v).comp (unitsInto (O v))) := by
  exact (Global.abelian hq).choose_spec.1.comp_continuous
    ((continuous_mapAb (chart v).2.ρ (chart v).2.cont).comp (P.localMap (O v)).units_continuous)


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end
