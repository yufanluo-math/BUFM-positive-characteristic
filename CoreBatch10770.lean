import CoreBatch10394
import Packed743.B0042
import CoreBatch10750


-- NormExponent
section



/-! # The norm of an extended idele in every signature -/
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


open ConjugateArtin
namespace FixedBase
variable (hr : ∀ x : F, J (algebraMap F L x) = algebraMap F L x) {a b : Place L} (k : Over J a b)

include hr k in
theorem same_place : Reduction.below F a = Reduction.below F b := by
  apply Subtype.ext
  ext x
  change Split.basic F L x ∈ a.val ↔ Split.basic F L x ∈ b.val
  rw [k]
  have he : RingOfIntegers.mapRingHom J (Split.basic F L x) = Split.basic F L x :=
    Subtype.ext (hr x.val)
  rw [he]

include hr in
theorem commute (e : Reduction.below F a = u₀) (e' : Reduction.below F b = u₀) :
    k.field ∘ fields e = fields e' := by
  apply (SplitPlace.dense u₀).equalizer (k.field_continuous.comp (fields_cts e)) (fields_cts e')
  funext x
  change k.field (fields e (intoField u₀ x)) = fields e' (intoField u₀ x)
  rw [global,global,Over.field_global,hr]

include hr in
theorem fixed (t : Ideles F) : move J (base F L t) = base F L t := by
  apply components
  intro w
  let k := source_over J w
  have ee := same_place hr k
  rw [move_on_components k,at_above ee,at_above (u₀:=Reduction.below F w) rfl]
  exact congrFun (commute hr k ee rfl) _

end FixedBase
end IdeleBase
end BUFM.PositiveBG.SinglePlace.Induction

end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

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


def extendArch (L : Type u) [Field L] [NumberField L] [Algebra K L]
    (x : components K) : components L where
  val s := x.val (s.comp (IsScalarTower.toAlgHom ℚ K L))
  property s := x.property (s.comp (IsScalarTower.toAlgHom ℚ K L))

theorem extend_norm [IsGalois K L] (x : fullGroup K) :
    NormOf (x ^ finrank K L) (IdeleBase.base K L x.1,extendArch L x.2) := by
  constructor
  · change IdeleBase.base K L (x.1 ^ finrank K L) =
      ∏ σ : L ≃ₐ[K] L, ConjugateArtin.move (σ.restrictScalars ℚ) (IdeleBase.base K L x.1)
    rw [map_pow,← IsGalois.card_aut_eq_finrank K L,← Finset.card_univ,
      ← Finset.prod_const]
    exact Finset.prod_congr rfl fun σ _ ↦
      (IdeleBase.FixedBase.fixed (J:=σ.restrictScalars ℚ) (fun y ↦ σ.commutes y) x.1).symm
  · intro s
    let i := IsScalarTower.toAlgHom ℚ K L
    change (x.2.val (s.comp i)) ^ finrank K L =
      ∏ σ : L ≃ₐ[K] L, x.2.val ((s.comp (σ.restrictScalars ℚ).toAlgHom).comp i)
    rw [← IsGalois.card_aut_eq_finrank K L,← Finset.card_univ,← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro σ _
    apply congrArg x.2.val
    ext y
    exact congrArg s (σ.commutes y).symm

theorem power_in_norm (L : Type u) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (x : fullGroup K) : PrincipalNorm L (x ^ finrank K L) := by
  refine ⟨1,(IdeleBase.base K L x.1,extendArch L x.2),?_⟩
  rw [map_one,div_one]
  exact extend_norm x

end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- ClassConjugates
section

/-! Base extension and the action on idèle classes, with both infinite and finite factors. -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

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

def extendFull (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : fullGroup K →* fullGroup L where
  toFun a := (IdeleBase.base K L a.1,extendArch L a.2)
  map_one' := Prod.ext (map_one _) rfl
  map_mul' _ _ := Prod.ext (map_mul _ _ _) rfl

def conjugateFull (s : L ≃ₐ[ℚ] L) : fullGroup L →* fullGroup L where
  toFun a := (ConjugateArtin.move s a.1,⟨fun j ↦ a.2.val (j.comp s.toAlgHom),
    fun j ↦ a.2.property (j.comp s.toAlgHom)⟩)
  map_one' := Prod.ext (map_one _) rfl
  map_mul' _ _ := Prod.ext (map_mul _ _ _) rfl

theorem extend_diagonal (x : Kˣ) :
    extendFull K L (principal K x) = principal L (Units.map (algebraMap K L).toMonoidHom x) := by
  exact Prod.ext (IdeleBase.on_diagonal K L x) rfl

theorem conjugate_diagonal (s : L ≃ₐ[ℚ] L) (x : Lˣ) :
    conjugateFull s (principal L x) = principal L (Dwork.Hecke.conjugate s x) :=
  Prod.ext (ConjugateArtin.on_diagonal s x) rfl

def extendClass (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : classes K →* classes L :=
  QuotientGroup.map _ _ (extendFull K L) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(extend_diagonal x).symm⟩)

def conjugateClass (s : L ≃ₐ[ℚ] L) : classes L →* classes L :=
  QuotientGroup.map _ _ (conjugateFull s) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(conjugate_diagonal s x).symm⟩)

theorem extend_project (a : fullGroup K) :
    extendClass K L (project K a) = project L (extendFull K L a) := rfl

theorem conjugate_project (s : L ≃ₐ[ℚ] L) (b : fullGroup L) :
    conjugateClass s (project L b) = project L (conjugateFull s b) := rfl

def productFull (K : Type u) [Field K] [NumberField K] [Algebra K L] (b : fullGroup L) :=
  ∏ s : L ≃ₐ[K] L, conjugateFull (s.restrictScalars ℚ) b

def productClass (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : classes L →* classes L where
  toFun x := ∏ s : L ≃ₐ[K] L, conjugateClass (s.restrictScalars ℚ) x
  map_one' := by simp
  map_mul' _ _ := by simp only [map_mul,Finset.prod_mul_distrib]

theorem product_project (b : fullGroup L) :
    productClass K L (project L b) = project L (productFull K b) := by
  change (∏ s : L ≃ₐ[K] L, conjugateClass (s.restrictScalars ℚ) (project L b)) = _
  unfold productFull
  rw [map_prod]
  exact Finset.prod_congr rfl fun s _ ↦ conjugate_project _ _

def infinityAt (j : Emb L) : fullGroup L →* ℂˣ where
  toFun z := z.2.val j
  map_one' := rfl
  map_mul' _ _ := rfl

theorem product_finite (b : fullGroup L) :
    (productFull K b).1 = ∏ s : L ≃ₐ[K] L,
      ConjugateArtin.move (s.restrictScalars ℚ) b.1 := by
  exact map_prod (MonoidHom.fst _ _) _ _

theorem product_arch (b : fullGroup L) (j : Emb L) :
    infinityAt j (productFull K b) =
      ∏ s : L ≃ₐ[K] L, b.2.val (j.comp (s.restrictScalars ℚ).toAlgHom) :=
  map_prod (infinityAt j) _ _

end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- ClassNormDescent
section

/-! A principal discrepancy between an extended idèle and a norm descends to the base. -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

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

theorem extended_infinite_fixed (a : fullGroup K) (j : Emb L) (τ : L ≃ₐ[K] L) :
    infinityAt (j.comp (τ.restrictScalars ℚ).toAlgHom) (extendFull K L a) =
    infinityAt j (extendFull K L a) := by
  apply congrArg a.2.val
  ext x
  exact congrArg j (τ.commutes x)

theorem product_infinite_fixed (b : fullGroup L) (j : Emb L) (τ : L ≃ₐ[K] L) :
    infinityAt (j.comp (τ.restrictScalars ℚ).toAlgHom) (productFull K b) =
    infinityAt j (productFull K b) := by
  rw [product_arch,product_arch]
  exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun _ ↦ rfl)

theorem fixed_at_embedding (c : Lˣ) (j : Emb L) (τ : L ≃ₐ[K] L)
    (h : infinityAt (j.comp (τ.restrictScalars ℚ).toAlgHom) (principal L c) =
      infinityAt j (principal L c)) : τ c.val = c.val :=
  j.injective (congrArg Units.val h)

theorem discrepancy_fixed (a : fullGroup K) (b : fullGroup L) (c : Lˣ)
    (h : principal L c = (productFull K b)⁻¹ * extendFull K L a)
    (τ : L ≃ₐ[K] L) : τ c.val = c.val := by
  apply fixed_at_embedding c (IsAlgClosed.lift : L →ₐ[ℚ] ℂ) τ
  rw [h,map_mul,map_inv,map_mul,map_inv,extended_infinite_fixed,product_infinite_fixed]

open IntermediateField
variable [IsGalois K L]

theorem descend_unit (c : Lˣ) (h : ∀ τ : L ≃ₐ[K] L, τ c.val = c.val) :
    ∃ u : Kˣ, Units.map (algebraMap K L).toMonoidHom u = c := by
  have hc : c.val ∈ (⊥ : IntermediateField K L) := by
    rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K L),
      fixingSubgroup_bot,mem_fixedField_iff]
    exact fun τ _ ↦ h τ
  obtain ⟨x,hx⟩ := (IntermediateField.mem_bot.mp hc)
  have hx0 : x ≠ 0 := by
    intro e
    exact c.ne_zero (hx.symm.trans (by rw [e,map_zero]))
  exact ⟨Units.mk0 x hx0,Units.ext hx⟩

theorem norm_formula (a : fullGroup K) (b : fullGroup L) :
    NormOf a b ↔ extendFull K L a = productFull K b := by
  constructor
  · rintro ⟨h,f⟩
    refine Prod.ext (h.trans (product_finite b).symm) ?_
    apply Subtype.ext
    exact funext fun j ↦ (f j).trans (product_arch b j).symm
  · intro h
    refine ⟨(congrArg Prod.fst h).trans (product_finite b),fun j ↦ ?_⟩
    exact (congrArg (infinityAt j) h).trans (product_arch b j)

theorem norm_descent (a : fullGroup K) (b : fullGroup L)
    (h : extendClass K L (project K a) = productClass K L (project L b)) :
    ∃ u : Kˣ, NormOf (a / principal K u) b := by
  rw [extend_project,product_project] at h
  obtain ⟨c,hc⟩ := (QuotientGroup.eq (s:=(principal L).range)
    (a:=productFull K b) (b:=extendFull K L a)).mp h.symm
  obtain ⟨u,hu⟩ := descend_unit c (discrepancy_fixed a b c hc)
  refine ⟨u,(norm_formula _ _).mpr ?_⟩
  rw [map_div,extend_diagonal,hu,hc,mul_comm,← div_eq_mul_inv,div_div_cancel]

end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- AbelianViews
section



/-! The restriction to an abelian extension is independent of both choices. -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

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

variable [IsGalois K L]

omit [NumberField K] [NumberField L] in
theorem compare_views (Y Z : FieldView K L) :
    ∃ τ : L ≃ₐ[K] L, ∀ x, Z.subfield (τ x) = Y.subfield x := by
  letI : Algebra L (AlgebraicClosure K) := Z.subfield.toRingHom.toAlgebra
  letI : IsScalarTower K L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (Z.subfield.commutes x).symm
  exact ⟨Y.subfield.restrictNormal' L,fun x ↦ Y.subfield.restrictNormal_commutes L x⟩

theorem restrict_views (Y Z : FieldView K L) (hc : commutative K L) (σ : GK K) :
    Step.restriction Y σ = Step.restriction Z σ := by
  obtain ⟨τ,hτ⟩ := compare_views Y Z
  apply AlgEquiv.ext
  intro x
  apply τ.injective
  apply Z.subfield.injective
  change Z.subfield (τ (Step.restriction Y σ x)) = Z.subfield (τ (Step.restriction Z σ x))
  rw [hτ,Step.commutes]
  have he : τ (Step.restriction Z σ x) = Step.restriction Z σ (τ x) :=
    DFunLike.congr_fun (hc τ (Step.restriction Z σ)) x
  rw [he,Step.commutes,hτ]

theorem unique_symbol (Y Z : FieldView K L) (hc : commutative K L)
    {σ τ : GK K} (h : projection _ σ = projection _ τ) :
    Step.restriction Y σ = Step.restriction Z τ := by
  rw [restrict_views Y Z hc]
  exact DirectArtin.restrict_eq_of_projection Z hc h

end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end
