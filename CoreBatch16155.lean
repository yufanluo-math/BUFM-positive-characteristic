import CoreBatch16136
import CoreBatch16149
import ChRegular
import CoreBatch10123
import CoreBatch10926


-- RedIHrApprox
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
set_option maxHeartbeats 500000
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
open OrdinaryGrading
variable {m : ℕ} {S : Finset (Place K)}
variable {H : Type u} [CommGroup H]

def Limited (m : ℕ) (f : ∀ v : Place K, Locals v →* H) : Prop :=
  ∀ (v : Place K) (a : (O v)ˣ), (m : ↥(O v)) ∣ a.val - 1 → f v (unitsInto (O v) a) = 1

def rAt (r : classes K →* H) (v : Place K) := (restrictFinite r).comp (slot v)

lemma rAt_eval (r : classes K →* H) (v : Place K) (x : Locals v) :
    rAt r v x = r (placeClass v x) := rfl

lemma limited {r : classes K →* H} (hr : IsLocallyConstant r) :
    ∃ m : ℕ, m ≠ 0 ∧ Limited m (rAt r) := by
  obtain ⟨m,hm,h⟩ := RationalModulus.small ((localFinite hr).isOpen_fiber 1)
    (show (1 : Ideles K) ∈ restrictFinite r ⁻¹' {1} from map_one _)
  refine ⟨m,hm,fun v a ha => ?_⟩
  rw [rAt_eval,←unitSlot]
  apply h
  apply (in_base hm (Pi.mulSingle (f:=fun i : Place K => (integers i)ˣ) v (onUnits v a))).mpr
  intro w _
  by_cases he : w = v
  · subst w
    rw [Pi.mulSingle_eq_same]
    have e := map_dvd (FiniteUnits.equiv v) ha
    rw [map_natCast,map_sub,map_one] at e
    exact e
  rw [Pi.mulSingle_eq_of_ne he,Units.val_one,sub_self]
  exact dvd_zero _

def localUnit {v : Place K} (a : O v) (ha : a ≠ 0) : Locals v :=
  (Units.mk0 (into (O v) a) ((map_ne_zero_iff _ (IsFractionRing.injective (O v) (FractionRing (O v)))).mpr ha) : (FractionRing (O v))ˣ)

lemma approximate_integer {f : ∀ v : Place K, Locals v →* H} (hm : m ≠ 0) (hf : Limited m f)
    (a : ∀ v : ↥S, O v.val) (ha : ∀ v, a v ≠ 0) :
    ∃ x : Kˣ, (∀ j : K →+* ℝ, 0 < j x.val) ∧
      ∀ v : ↥S, f v.val (localization v.val x) = f v.val (localUnit (a v) (ha v)) := by
  by_cases hS : Nonempty ↥S
  · let z (v : ↥S) := a v * (m : O v.val) * (Primes.below v.val : O v.val)
    have hz (v : ↥S) : z v ≠ 0 := mul_ne_zero
      (mul_ne_zero (ha v) (Nat.cast_ne_zero.mpr hm)) (Nat.cast_ne_zero.mpr (RationalSet.prime v.val).ne_zero)
    obtain ⟨b,hb,hd⟩ := positive_approx a z hz
    choose u hu h using fun v : ↥S => almost_unit (a:=a v) (m:=m) (hd v)
    have hn : b.val ≠ 0 := by
      intro he
      have he' : b = 0 := Subtype.ext he
      have hw := hu hS.some
      rw [he',map_zero] at hw
      exact mul_ne_zero (ha _) (u _).ne_zero hw.symm
    refine ⟨Units.mk0 b.val hn,hb,fun v => ?_⟩
    have e : localization v.val (Units.mk0 b.val hn) = localUnit (a v) (ha v) *
        (show Locals v.val from unitsInto (O v.val) (u v)) := by
      apply Units.ext
      change PlaceRing.atField v.val (algebraMap (𝓞 K) K b) =
        into (O v.val) (a v) * into (O v.val) (u v).val
      rw [← map_mul,← hu]; exact PlaceRing.atField_int _ _
    rw [e,map_mul,hf _ _ (h v),mul_one]
  exact ⟨1,fun j => by rw [Units.val_one,map_one]; exact one_pos,
    fun v => (hS ⟨v⟩).elim⟩

lemma two_integers (v : Place K) (x : Locals v) :
    ∃ a b : O v, a ≠ 0 ∧ b ≠ 0 ∧
      x.val = into (O v) a / into (O v) b := by
  obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective (A:=O v)
    (show FractionRing (O v) from x.val)
  refine ⟨a,b,?_,?_,h.symm⟩
  · rintro rfl
    exact x.ne_zero (h.symm.trans (by rw [map_zero,zero_div]))
  rintro rfl
  exact x.ne_zero (h.symm.trans (by rw [map_zero,div_zero]))

lemma approximate {f : ∀ v : Place K, Locals v →* H} (hm : m ≠ 0) (hf : Limited m f)
    (x : Window S) :
    ∃ a : Kˣ, (∀ j : K →+* ℝ, 0 < j a.val) ∧
      ∀ v : ↥S, f v.val (localization v.val a) = f v.val (x v) := by
  choose a b ha hb he using fun v : ↥S => two_integers v.val (x v)
  obtain ⟨c,hc,h⟩ := approximate_integer hm hf a ha
  obtain ⟨d,hd,k⟩ := approximate_integer hm hf b hb
  refine ⟨c/d,fun j => ?_,fun v => ?_⟩
  · rw [Units.val_div_eq_div_val,map_div₀]
    exact div_pos (hc j) (hd j)
  have e : x v = localUnit (a v) (ha v) / localUnit (b v) (hb v) := by
    apply Units.ext
    rw [Units.val_div_eq_div_val]
    exact he v
  rw [e,map_div,map_div,map_div,h,k]
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrSplit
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
set_option maxHeartbeats 500000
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
variable {H : Type u} [CommGroup H] {r : classes K →* H}

lemma kill_if (hr : IsLocallyConstant r) (t : Ideles K)
    (h : ∀ v, rAt r v (localPart v t) = 1) : restrictFinite r t = 1 := by
  obtain ⟨S,hS⟩ := finite_support hr
  let U := S ∪ (IdeleOrder.support t).toFinset
  have hu (v : Place K) (hv : v ∉ U) : values t v = 0 :=
    by_contra fun e => hv (Finset.mem_union_right _ ((IdeleOrder.support t).mem_toFinset.mpr e))
  rw [evaluate hr (hS.monotone Finset.subset_union_left) t hu,standard_formula]
  exact Finset.prod_eq_one fun v _ => h v.val

lemma density (hr : IsLocallyConstant r) (h : ∀ᶠ v : Place K in cofinite, ∀ x, r (placeClass v x) = 1) :
    r = 1 := by
  let S := (eventually_cofinite.mp h).toFinset
  obtain ⟨m,hm,hf⟩ := limited hr
  have he (t : Ideles K) : restrictFinite r t = 1 := by
    obtain ⟨a,ha,he⟩ := approximate hm hf (restriction S t)
    have hg : restrictFinite r (Induction.diagonal K a) = 1 := narrow_trivial hr ⟨a,ha,rfl⟩
    have hw : ∀ v, rAt r v (localPart v (t / Induction.diagonal K a)) = 1 := by
      intro v
      by_cases hv : v ∈ S
      · rw [map_div,local_principal,map_div,div_eq_one]
        exact (he ⟨v,hv⟩).symm
      exact Classical.byContradiction (fun e => hv ((eventually_cofinite.mp h).mem_toFinset.mpr
        (fun u => e (u _))))
    have h₀ := kill_if hr _ hw
    rwa [map_div,hg,div_one] at h₀
  apply classes_ext hr
  · exact (IsLocallyConstant.iff_eventually_eq _).mpr fun _ => Eventually.of_forall fun _ => rfl
  exact fun v x => he (slot v x)

lemma density_ext {s : classes K →* H} (hr : IsLocallyConstant r) (hs : IsLocallyConstant s)
    (h : ∀ᶠ v : Place K in cofinite, ∀ x, r (placeClass v x) = s (placeClass v x)) :
    r = s := by
  apply div_eq_one.mp
  apply density (hr.div hs)
  filter_upwards [h] with v hv
  exact fun x => div_eq_one.mpr (hv x)

lemma some_place (hr : IsLocallyConstant r) (hn : r ≠ 1) (S : Finset (Place K)) :
    ∃ v : Place K, v ∉ S ∧ ∃ x : Locals v, r (placeClass v x) ≠ 1 := by
  by_contra! h
  apply hn
  apply density hr
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
  exact h v hv

variable [IsGalois K L]

lemma split_at (d : EveryField.{u}) (hc : commutative K L) {v : Place K} {w : Place L}
    (h : Reduction.below K w = v) (he : D K w = ⊥) (x : Locals v) :
    modNorm K L (placeClass v x) = 1 := by
  letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := hc }
  let V := FieldView.choose K L
  have hr := local_range d V hc h
  rw [he] at hr
  have hu : x ∈ (localNorm h).range := by
    rw [← local_kernel d V (restrict_locally V) (Step.kernel V) h]
    exact (show localValue d.theorems.fields.allFields (restrict_locally V) v x ∈
      (⊥ : Subgroup (L ≃ₐ[K] L)) from hr ▸ ⟨x,rfl⟩)
  obtain ⟨t,rfl⟩ := hu
  rw [← norm_place h,map_norm]

structure Normed (L : Type u) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (r : classes K →* H) : Prop where
  lc : IsLocallyConstant r
  ker : r.ker = classNorm K L

lemma Normed.one (e : Normed L r) (x : classes K) :
    r x = 1 ↔ modNorm K L x = 1 := by
  rw [modNorm_one,← MonoidHom.mem_ker,e.ker]

lemma Normed.proper (e : Normed L r) (d : EveryField.{u}) (hp : (finrank K L).Prime) : r ≠ 1 := by
  intro h
  apply nonsurjective d hp
  rw [← e.ker,h]
  exact MonoidHom.ker_one

lemma Normed.exponent (e : Normed L r) (x : classes K) : r x ^ finrank K L = 1 := by
  rw [← map_pow,e.one,map_pow]
  exact CyclicBound.exponent _

lemma classNorm_open (d : EveryField.{u}) (hc : commutative K L) :
    IsOpen (classNorm K L : Set (classes K)) := by
  have h : (classNorm K L : Set (classes K)) = {x | modNorm K L x = 1} :=
    Set.ext fun x => (modNorm_one x).symm
  rw [h]
  exact (modNorm_lc (K:=K) (L:=L) d hc).isOpen_fiber _

lemma normed_exists (d : EveryField.{u}) (hc : commutative K L) :
    ∃ (H : Type u) (_ : CommGroup H) (r : classes K →* H), Normed L r := by
  haveI := top_ideles K
  obtain ⟨A,i,t,h,k⟩ := quotient_target (G:=classes K) (classNorm K L) (classNorm_open d hc)
  exact ⟨A,i,t,h,k⟩

lemma norm_detect (d : EveryField.{u}) (hp : (finrank K L).Prime) (S : Finset (Place K)) :
    ∃ v : Place K, v ∉ S ∧ ∃ x : Locals v, modNorm K L (placeClass v x) ≠ 1 := by
  obtain ⟨A,i,t,e⟩ := normed_exists d (commutative_prime hp)
  obtain ⟨v,hv,x,hx⟩ := some_place e.lc (e.proper d hp) S
  exact ⟨v,hv,x,mt (e.one _).mpr hx⟩

theorem nonsplit_away (d : EveryField.{u}) (hp : (finrank K L).Prime) (S : Finset (Place K)) :
    ∃ v : Place K, v ∉ S ∧ D K (topOf L v) ≠ ⊥ := by
  obtain ⟨v,hv,x,hx⟩ := norm_detect d hp S
  exact ⟨v,hv,fun he => hx (split_at d (commutative_prime hp) (below_top L v) he x)⟩

theorem prime_split (d : EveryField.{u}) : PrimeSplit.{u} := by
  intro K _ _ L _ _ _ _ hp
  obtain ⟨v,_,h⟩ := nonsplit_away d hp ∅
  exact ⟨_,h⟩

#print axioms lower
#print axioms prime_split
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrCut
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
set_option maxHeartbeats 500000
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
variable {H : Type u} [CommGroup H] {q : GK K →* H}
variable {p : ℕ} {v : Place K} {w : Place L}

lemma full_degree (V : FieldView K L) [IsGalois K L] (he : V.emb.range = q.ker) :
    finrank K L = Nat.card q.range := by
  obtain ⟨f,hf,he'⟩ := Global.faithful (χ:=q) (Z:=V) he
  have h : q.range = f.range := by
    ext x
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨_,he' g⟩
    rintro ⟨g,rfl⟩
    obtain ⟨a,rfl⟩ := Step.onto V g
    exact ⟨a,(he' a).symm⟩
  let e := Equiv.ofBijective f.rangeRestrict
    ⟨(fun _ _ hx => hf (congrArg Subtype.val hx)),f.rangeRestrict_surjective⟩
  rw [h,← Nat.card_congr e,Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]

theorem character_field (hq : IsLocallyConstant q) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L)
      (V : FieldView K L), V.emb.range = q.ker ∧ finrank K L = Nat.card q.range ∧ commutative K L := by
  obtain ⟨Y⟩ := realization (H:=q.ker) (hq.isOpen_fiber 1)
  haveI := galois (χ:=q) (Z:=Y.view) Y.image
  obtain ⟨f,hf,_⟩ := Global.faithful (χ:=q) (Z:=Y.view) Y.image
  refine ⟨Y.E,inferInstance,inferInstance,inferInstance,inferInstance,Y.view,Y.image,
    full_degree Y.view Y.image,fun s t => hf ?_⟩
  rw [map_mul,map_mul,mul_comm]

variable [IsGalois K L]

lemma local_trivial (d : EveryField.{u}) (hq : IsLocallyConstant q) (V : FieldView K L)
    (he : V.emb.range = q.ker) (hc : commutative K L) (h : Reduction.below K w = v) :
    (∀ x : Locals v, localValue d.theorems.fields.allFields hq v x = 1) ↔ D K w = ⊥ := by
  letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := hc }
  let P := d.theorems.fields.allFields
  have h₀ (x : Locals v) : localValue P hq v x = 1 ↔ localValue P (restrict_locally V) v x = 1 := by
    obtain ⟨a,ha⟩ := Global.projection_onto K (P.contribution v x)
    rw [evaluate_apply _ ha,evaluate_apply _ ha,← MonoidHom.mem_ker,← MonoidHom.mem_ker,
      Step.kernel,he]
  rw [← local_range d V hc h]
  constructor
  · intro ht
    apply bot_unique
    rintro _ ⟨x,rfl⟩
    exact (h₀ x).mp (ht x)
  intro ht x
  exact (h₀ x).mpr (show localValue P (restrict_locally V) v x ∈
    (⊥ : Subgroup (L ≃ₐ[K] L)) from ht ▸ ⟨x,rfl⟩)

lemma contains_local (d : EveryField.{u}) (hq : IsLocallyConstant q) (V : FieldView K L)
    (he : V.emb.range = q.ker) (hc : commutative K L) (v : Place K) (x : Locals v)
    (hx : localValue d.theorems.fields.allFields hq v x = 1) :
    modNorm K L (placeClass v x) = 1 := by
  letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := hc }
  let P := d.theorems.fields.allFields
  obtain ⟨w,hw⟩ := places_onto K L v
  have h : x ∈ (localNorm hw).range := by
    rw [← local_kernel d V (restrict_locally V) (Step.kernel V) hw]
    obtain ⟨a,ha⟩ := Global.projection_onto K (P.contribution v x)
    rw [MonoidHom.mem_ker,evaluate_apply _ ha,← MonoidHom.mem_ker,Step.kernel,he]
    exact (evaluate_apply hq ha).symm.trans hx
  obtain ⟨y,rfl⟩ := h
  rw [← norm_place hw,map_norm]

theorem detect_away (d : EveryField.{u}) (hq : IsLocallyConstant q)
    (hp : (Nat.card q.range).Prime) (S : Finset (Place K)) :
    ∃ v : Place K, v ∉ S ∧ ∃ x : Locals v, localValue d.theorems.fields.allFields hq v x ≠ 1 := by
  obtain ⟨M,i,j,k,l,V,he,ht,hc⟩ := character_field hq
  obtain ⟨v,hv,h⟩ := nonsplit_away d (show (finrank K M).Prime from ht.symm ▸ hp) S
  exact ⟨v,hv,not_forall.mp (mt (local_trivial d hq V he hc (below_top M v)).mp h)⟩

lemma restrict_value (d : EveryField.{u}) (hq : IsLocallyConstant q) (V : FieldView K L)
    (h : Reduction.below K w = v) (x : Locals w) :
    localValue d.theorems.fields.allFields (q:=q.comp V.emb) (hq.comp_continuous V.continuous) w x =
      localValue d.theorems.fields.allFields hq v (localNorm h x) := by
  obtain ⟨a,ha⟩ := Global.projection_onto L (d.theorems.fields.allFields.contribution w x)
  rw [evaluate_apply _ ha,evaluate_apply _ (LocalBase.projected d.theorems.fields.test.norm V h x a ha)]
  rfl
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrDetect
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
set_option maxHeartbeats 500000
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
variable {v : Place K} {w : Place L} {S : Finset (Place K)}
variable {H : Type u} [CommGroup H] {q : GK K →* H}
variable [IsGalois K L]

lemma no_inert (hp : (finrank K L).Prime) (h : Reduction.below K w = v)
    (hu : multAt h = 1) (hf : D K w ≠ ⊥) (r : Locals v →* H)
    (hr : ∀ a : (O v)ˣ, r (unitsInto (O v) a) = 1)
    (he : ∀ x, r x ^ finrank K L = 1) (x : Locals w) : r (localNorm h x) = 1 := by
  have hm := (hp.eq_one_or_self_of_dvd _ ⟨_,(fiber_card h).symm⟩).resolve_left
    (mt (Subgroup.eq_bot_of_card_eq _) hf)
  have ht := lv_norm h x
  rw [hu,mul_one,hm] at ht
  rw [factors r hr,ht,_root_.zpow_mul, zpow_natCast, he, _root_.one_zpow]

lemma detects_split (d : EveryField.{u}) (hp : (finrank K L).Prime) (V : FieldView K L)
    (hq : IsLocallyConstant q) (ht : ∀ g, q g ^ finrank K L = 1)
    (hs : (Nat.card (q.comp V.emb).range).Prime) (hu : Unramified S L)
    (hf : ∀ v : Place K, v ∉ S → ∀ a : (O v)ˣ,
      localValue d.theorems.fields.allFields hq v (unitsInto (O v) a) = 1) :
    ∃ v : Place K, v ∉ S ∧ D K (topOf L v) = ⊥ ∧
      ∃ x : Locals v, localValue d.theorems.fields.allFields hq v x ≠ 1 := by
  obtain ⟨T,h⟩ := spread_exists S L
  obtain ⟨w,hw,x,hx⟩ := detect_away d (q:=q.comp V.emb) (hq.comp_continuous V.continuous) hs T
  let v := Reduction.below K w
  have hv : v ∉ S := mt (h w).mpr hw
  have he : Reduction.below K w = v := rfl
  rw [restrict_value d hq V he] at hx
  refine ⟨v,hv,?_,localNorm he x,hx⟩
  have h₀ : D K w = ⊥ := by
    by_contra hn
    apply hx
    apply no_inert hp he (hu _ hv _ he) hn _ (hf _ hv)
    intro y
    obtain ⟨a,ha⟩ := Global.projection_onto _ (d.theorems.fields.allFields.contribution v y)
    rw [evaluate_apply _ ha,ht]
  have e := fiber_card he
  rw [h₀,Subgroup.card_bot,one_mul] at e
  have e' := fiber_card (below_top L v)
  rw [e] at e'
  exact Subgroup.eq_bot_of_card_eq _ (mul_right_cancel₀ hp.ne_zero (e'.trans (one_mul _).symm))

lemma generator (hp : (finrank K L).Prime) (V : FieldView K L) :
    ∃ g : GK K, ∀ {U : Type u} [CommGroup U] (q : GK K →* U),
      q g = 1 → q.comp V.emb = 1 → q = 1 := by
  haveI : Fact (finrank K L).Prime := ⟨hp⟩
  haveI : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card (p:=finrank K L)
    (by rw [Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank])
  obtain ⟨σ,hσ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=L ≃ₐ[K] L)
  obtain ⟨g,hg⟩ := Step.onto V σ
  rw [Nat.card_eq_fintype_card] at hσ
  refine ⟨g,?_⟩
  intro U i q h₁ h₂
  have hk : (Step.restriction V).ker ≤ q.ker := by
    rw [Step.kernel]
    rintro _ ⟨x,rfl⟩
    exact DFunLike.congr_fun h₂ x
  obtain ⟨f,hf⟩ := Global.through _ (Step.onto V) q hk
  have ha : f σ = 1 := by rw [←hg,hf,h₁]
  apply MonoidHom.ext
  intro y
  obtain ⟨k,hk⟩ := (enumerate hσ rfl).surjective (Step.restriction V y)
  change σ ^ k.val = Step.restriction V y at hk
  rw [←hf,←hk,map_pow,ha,one_pow]
  rfl

variable {p : ℕ} {ζ : K} {a b : Kˣ}

lemma detect_difference (d : EveryField.{u}) (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p)
    (V : FieldView K L) (hd : finrank K L = p) (hu : Unramified S L) (hc : Coprime S p)
    (ha : SUnit S a) (hb : SUnit S b)
    (hn : ((kummerChar hp.pos hζ a / kummerChar hp.pos hζ b).comp V.emb) ≠ 1) :
    ∃ v : Place K, v ∉ S ∧ D K (topOf L v) = ⊥ ∧
      ¬ ∃ x : Locals v, x ^ p = localization v (a/b) := by
  let q := kummerChar hp.pos hζ a / kummerChar hp.pos hζ b
  have hq : IsLocallyConstant q := (kummer_lc hp.pos hζ a).div (kummer_lc hp.pos hζ b)
  have ht (g : GK K) : q g ^ p = 1 := by
    rw [show q g = _ from MonoidHom.div_apply _ _ _,div_pow,kummer_pow,kummer_pow,div_self']
  have hs : Nat.card (q.comp V.emb).range = p :=
    order_prime hp (fun g => ht (V.emb g)) hn
  let P := d.theorems.fields.allFields
  have hf (v : Place K) (x : Locals v) : localValue P hq v x =
      localValue P (kummer_lc hp.pos hζ a) v x / localValue P (kummer_lc hp.pos hζ b) v x := by
    obtain ⟨g,hg⟩ := Global.projection_onto _ (P.contribution v x)
    rw [evaluate_apply _ hg,evaluate_apply _ hg,evaluate_apply _ hg]
    rfl
  obtain ⟨v,hv,hs',x,hx⟩ := detects_split d (hd.symm ▸ hp) V hq
    (fun g => by rw [hd];exact ht g) (hs.symm ▸ hp) hu (by
      intro v hv u
      rw [hf,kummer_unramified P hp.pos hζ ha hc hv,kummer_unramified P hp.pos hζ hb hc hv,
        div_self'])
  refine ⟨v,hv,hs',fun e => hx ?_⟩
  rw [hf,pair_locals P hp.pos hζ e,div_self']
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrCompositum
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
set_option maxHeartbeats 500000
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
variable [IsGalois K L] {E : Type u} [Field E] [NumberField E] [Algebra K E] [IsGalois K E]
variable {M : Type u} [Field M] [NumberField M] [Algebra K M]
    [Algebra L M] [Algebra E M] [IsScalarTower K E M] [IsScalarTower K L M]

lemma field_degree (hp : (finrank K L).Prime) (hc : (finrank K L).Coprime (finrank K E))
    (he : finrank K M ≤ finrank K E * finrank K L) : finrank E M = finrank K L := by
  rw [← Module.finrank_mul_finrank K E M] at he
  have h : finrank K L ∣ finrank K E * finrank E M := by
    rw [Module.finrank_mul_finrank K E M,← Module.finrank_mul_finrank K L M]
    exact dvd_mul_right _ _
  have h' := (hp.dvd_mul.mp h).resolve_left (hp.coprime_iff_not_dvd.mp hc)
  exact le_antisymm (Nat.le_of_mul_le_mul_left he Module.finrank_pos)
    (Nat.le_of_dvd Module.finrank_pos h')

theorem compositum (hp : (finrank K L).Prime) (hc : (finrank K L).Coprime (finrank K E)) :
    ∃ (M : Type u) (_ : Field M) (_ : NumberField M)
      (_ : Algebra K M) (_ : Algebra L M) (_ : Algebra E M)
      (_ : IsScalarTower K L M) (_ : IsScalarTower K E M) (_ : IsGalois K M)
      (_ : IsGalois L M) (_ : IsGalois E M), finrank E M = finrank K L := by
  let V := FieldView.choose K E
  let W := FieldView.choose K L
  let A := V.subfield.fieldRange
  let B := W.subfield.fieldRange
  let f : E ≃ₐ[K] A := AlgEquiv.ofInjectiveField V.subfield
  let g : L ≃ₐ[K] B := AlgEquiv.ofInjectiveField W.subfield
  haveI : FiniteDimensional K A := f.toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional K B := g.toLinearEquiv.finiteDimensional
  haveI : IsGalois K A := IsGalois.of_algEquiv f
  haveI : IsGalois K B := IsGalois.of_algEquiv g
  let T := A ⊔ B
  haveI : NumberField T := NumberField.of_module_finite K T
  haveI : IsGalois K T := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  let a : E →ₐ[K] T := (IntermediateField.inclusion (show A ≤ T from le_sup_left)).comp f.toAlgHom
  let b : L →ₐ[K] T := (IntermediateField.inclusion (show B ≤ T from le_sup_right)).comp g.toAlgHom
  letI : Algebra E T := a.toRingHom.toAlgebra
  letI : Algebra L T := b.toRingHom.toAlgebra
  haveI : IsScalarTower K E T := IsScalarTower.of_algebraMap_eq fun x => (a.commutes x).symm
  haveI : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq fun x => (b.commutes x).symm
  haveI : IsGalois E T := IsGalois.tower_top_of_isGalois K E T
  haveI : IsGalois L T := IsGalois.tower_top_of_isGalois K L T
  refine ⟨T,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,field_degree hp hc ?_⟩
  rw [f.toLinearEquiv.finrank_eq,g.toLinearEquiv.finrank_eq]
  exact IntermediateField.finrank_sup_le A B
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrRoots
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
set_option maxHeartbeats 500000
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
lemma small_cyclotomic (K : Type u) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    ∃ (E : Type u) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (_ : IsGalois K E)
      (ζ : E), IsPrimitiveRoot ζ p ∧ p.Coprime (finrank K E) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) p
  obtain ⟨q,hq,hfix⟩ := Single.cyclo_character K p
  let t : GK K →* ULift.{u} (Single.cycloTarget K p) := MulEquiv.ulift.symm.toMonoidHom.comp q
  have ht : IsLocallyConstant t := hq.comp _
  obtain ⟨E,f,b,i,g,V,he,hd,_⟩ := character_field ht
  have hm : z ∈ V.subfield.fieldRange := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup V.subfield.fieldRange,
      IntermediateField.mem_fixedField_iff,← V.range_eq,he]
    intro a ha
    exact hfix z hz a (congrArg ULift.down (MonoidHom.mem_ker.mp ha))
  obtain ⟨ζ,hζ⟩ := hm
  have hl : finrank K E ≤ p - 1 := by
    rw [hd]
    apply (Nat.card_le_card_of_injective (fun x : t.range => x.val) Subtype.val_injective).trans
    rw [Nat.card_ulift]
    unfold Single.cycloTarget
    rw [hz.card_rootsOfUnity,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,
      Nat.totient_prime hp]
  refine ⟨E,f,b,i,g,ζ,IsPrimitiveRoot.of_map_of_injective
    (f:=V.subfield) (hζ.symm ▸ hz) V.subfield.injective,hp.coprime_iff_not_dvd.mpr ?_⟩
  exact Nat.not_dvd_of_pos_of_lt Module.finrank_pos (lt_of_le_of_lt hl (Nat.pred_lt hp.ne_zero))
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- ChAdelic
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
set_option maxHeartbeats 2400000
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
open OrdinaryGrading
open scoped nonZeroDivisors
open BUFM.Cheb
namespace Analytic
variable {S : Finset (Place K)} {m b : ℕ} {v : Place K} {J : Ideal (𝓞 K)}
variable {H₀ : Type u} [CommGroup H₀] {r : classes K →* H₀}

def idealMap (r : classes K →* H₀) : (Ideal (𝓞 K))⁰ →* H₀ :=
  (restrictFinite r).comp ((representative K).comp (FractionalIdeal.mk0 K))

theorem at_pid (r : classes K →* H₀) (v : Place K) :
    Cheb.value (idealMap r) v = r (placeClass v (panel v).uniformizer) := by
  change restrictFinite r (representative K (primeIdeal v)) = _
  rw [prime_representative]
  rfl

theorem at_integer (r : classes K →* H₀) {x : 𝓞 K} (hx : x ≠ 0) :
    principalValue (idealMap r) hx = restrictFinite r
      (representative K (Dwork.Hecke.principal K (CMNorm.asUnit hx))) := by
  unfold principalValue idealMap
  simp only [MonoidHom.comp_apply]
  congr 2
  apply Units.ext
  rw [FractionalIdeal.coe_mk0,Dwork.Hecke.principal,coe_toPrincipalIdeal,
    CMNorm.asUnit,Units.val_mk0,← FractionalIdeal.coeIdeal_span_singleton]
  rfl

theorem unit_div {x z : 𝓞 K} (hx : x ∈ J) (he : avoids pid S (idx J x)) (hz : z ∈ J)
    (hv : v ∈ S) : incl v.val x ∣ incl v.val z := by
  obtain ⟨a,ha,hd⟩ := regular_element hx he hv
  have h := map_dvd (incl v.val) (hd z hz)
  rw [map_mul] at h
  exact (IsUnit.dvd_mul_left (PlaceRing.integer_unit v ha)).mp h

theorem local_change {x t : 𝓞 K} (hx : x ∈ J) (he : avoids pid S (idx J x))
    (hv : v ∈ S) (hb : Primes.below v ∣ b) (ht : t ∈ modulus K m b * J)
    (hx0 : x ≠ 0) (hy0 : x + t ≠ 0) :
    ∃ u : (O v)ˣ, localization v (CMNorm.asUnit hy0 / CMNorm.asUnit hx0) = unitsInto (O v) u ∧
      (m : O v) ∣ u.val - 1 := by
  have hd : incl v.val x * (m : O v) * (Primes.below v : O v) ∣
      incl v.val (x+t) - incl v.val x := by
    obtain ⟨z,hz,hz'⟩ := Ideal.mem_span_singleton_mul.mp ht
    rw [map_add, add_sub_cancel_left, ← hz',map_mul,map_mul,map_natCast,map_natCast,
      mul_comm ((m:O v)*_), ← mul_assoc]
    exact mul_dvd_mul (mul_dvd_mul (unit_div hx he hz hv) dvd_rfl) (Nat.cast_dvd_cast hb)
  obtain ⟨u,hu,hm⟩ := almost_unit hd
  refine ⟨u,?_,hm⟩
  rw [map_div,div_eq_iff_eq_mul,mul_comm]
  apply Units.ext
  change atField v (algebraMap (𝓞 K) K (x+t)) =
    atField v (algebraMap (𝓞 K) K x) * into (O v) u.val
  refine (PlaceRing.atField_int v (x+t)).trans ?_
  rw [hu,map_mul]
  exact congrArg (fun c ↦ c * into (O v) u.val) (PlaceRing.atField_int v x).symm

theorem same_coords (v : Place K) (u : Kˣ) :
    localPart v (representative K (Dwork.Hecke.principal K u)) =
      (panel v).uniformizer ^ lv v (localization v u) := by
  rw [lv_localization,Fundamental.ord,← val_principal]
  apply (identify v).injective
  rw [component_local,at_component,map_zpow,
    ← component_local v (slot v _),local_here]

theorem ray (hr : IsLocallyConstant r) (hs : Supported S r)
    (hm : Limited m (rAt r)) {u : Kˣ} (hpos : ∀ τ : K →+* ℝ, 0 < τ u.val)
    (h : ∀ v ∈ S, ∃ a : (O v)ˣ, localization v u = unitsInto (O v) a ∧
      (m : O v) ∣ a.val - 1) :
    restrictFinite r (representative K (Dwork.Hecke.principal K u)) = 1 := by
  let t := representative K (Dwork.Hecke.principal K u)
  have hk : restrictFinite r (t / SinglePlace.Induction.diagonal K u) = 1 := by
    apply kill_if hr
    intro v
    rw [map_div,Fundamental.local_principal,map_div,div_eq_one]
    unfold t
    rw [same_coords,map_zpow]
    by_cases hv : v ∈ S
    · obtain ⟨a,e,ha⟩ := h v hv
      rw [e,lv_unit,hm _ _ ha,zpow_zero]
    exact (CyclicBound.factors (v:=v) (rAt r v) (hs v hv) (localization v u)).symm
  rwa [map_div,narrow_trivial hr ⟨u,hpos,rfl⟩,div_one] at hk

theorem admissible (hr : IsLocallyConstant r) (hs : Supported S r)
    (hm : Limited m (rAt r)) (hb : ∀ v ∈ S, Primes.below v ∣ b) :
    Admissible (idealMap r) S (modulus K m b) := by
  intro J _ x hx he t ht hc
  let u := CMNorm.asUnit hc.right / CMNorm.asUnit hc.left
  have hpos (τ : K →+* ℝ) : 0 < τ u.val := by
    unfold u
    rw [Units.val_div_eq_div_val,map_div₀]
    exact hc.real_pos τ
  have eq := ray hr hs hm hpos
    (fun v hv ↦ local_change hx he hv (hb v hv) ht hc.left hc.right)
  rw [at_integer,at_integer]
  unfold u at eq
  rw [map_div,map_div,map_div,div_eq_one] at eq
  exact eq.symm

theorem nontrivial_value (hr : IsLocallyConstant r) (hr' : Function.Surjective r)
    (hs : Supported S r) {χ : H₀ →* ℂˣ} (hχ : χ ≠ 1) (T : Finset (Place K)) :
    ∃ v ∉ T, χ (Cheb.value (idealMap r) v) ≠ 1 := by
  let ϕ : H₀ →* ULift.{u} ℂˣ := MulEquiv.ulift.symm.toMonoidHom.comp χ
  have hn : ϕ.comp r ≠ 1 := by
    intro e
    apply hχ
    ext y
    obtain ⟨x,rfl⟩ := hr' y
    exact congrArg (fun z : ULift.{u} ℂˣ ↦ z.down.val) (DFunLike.congr_fun e x)
  obtain ⟨v,hv,x,hx⟩ := some_place (r:=ϕ.comp r) (hr.comp ϕ) hn (S ∪ T)
  have hv' := not_or.mp (mt Finset.mem_union.mpr hv)
  refine ⟨v,hv'.2,?_⟩
  rw [at_pid]
  intro h
  apply hx
  change ϕ (rAt r v x) = 1
  rw [CyclicBound.factors (v:=v) (rAt r v) (hs v hv'.1) x,map_zpow,
    show ϕ (rAt r v (panel v).uniformizer) = 1 from congrArg (fun y : ℂˣ ↦ (ULift.up y : ULift.{u} ℂˣ)) h,_root_.one_zpow]

theorem regular (hr : IsLocallyConstant r) (hr' : Function.Surjective r)
    (hs : Supported S r) {χ : H₀ →* ℂˣ} (hχ : χ ≠ 1) (hbd : Cheb.bounded χ) :
    Cheb.Limit (LSeries (idealMap r) χ S) := by
  obtain ⟨m,hm,hl⟩ := limited hr
  obtain ⟨b,hb,h⟩ := exists_multiple S
  exact nontrivial_limit hbd (admissible hr hs hl h) (modulus_ne hm hb)
    (fun v hv ↦ modulus_le (h v hv)) (nontrivial_value hr hr' hs hχ)

end Analytic
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end





end


-- ChOver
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
set_option maxHeartbeats 2400000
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
open OrdinaryGrading
open scoped nonZeroDivisors
open BUFM.Cheb
namespace Analytic
variable {S : Finset (Place K)} {m b : ℕ} {v : Place K} {J : Ideal (𝓞 K)}
variable {H₀ : Type u} [CommGroup H₀] {r : classes K →* H₀}

variable [IsGalois K L]

theorem split_late (d : EveryField.{u}) (hc : commutative K L) (e : Normed L r) :
    ∀ᶠ w : Place L in cofinite, (Primes.norm w).Prime →
      Cheb.value (idealMap r) (Reduction.below K w) = 1 := by
  filter_upwards [only_identity K L] with w hw hp
  have h : LocalBase.D K w = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    exact hw g hp (fun x hx ↦ (fixes (K:=K) (w:=w) ⟨g,hg⟩ x).mp hx)
  rw [at_pid,e.one]
  exact split_at d hc rfl h _

theorem above_finite (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (v : Place K) :
    Nat.card (CyclicBound.Fiber L v) ≤ finrank K L := by
  have h := fiber_card (below_top L v)
  exact Nat.le_of_dvd finrank_pos (dvd_of_mul_left_eq _ h)

theorem upper (d : EveryField.{u}) (hc : commutative K L) (e : Normed L r)
    (hcard : Nat.card H₀ = finrank K L) (S : Finset (Place K)) :
    ∃ T : Finset (Place L),
      Nonempty (AboveMap (fun v : Cheb.outside S ↦ Cheb.value (idealMap r) v.val) T) := by
  obtain ⟨V,hV⟩ := spread_exists S L
  let F := eventually_cofinite.mp (split_late d hc e)
  let T := V ∪ F.toFinset
  have hdown (w : Cheb.outside T) : Reduction.below K w.val ∉ S :=
    fun h ↦ w.prop (Finset.mem_union_left _ ((hV _).mpr h))
  let down (w : Cheb.outside T) : Cheb.outside S := ⟨_,hdown w⟩
  refine ⟨T,⟨⟨down,?_,?_,?_⟩⟩⟩
  · intro v
    let k : ↥(down ⁻¹' {v}) → CyclicBound.Fiber L v.val :=
      fun w ↦ ⟨w.val.val,congrArg Subtype.val (show down w.val = v from w.prop)⟩
    have hi : Function.Injective k :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun a : CyclicBound.Fiber L v.val ↦ a.val) h))
    rw [hcard]
    exact ⟨Finite.of_injective k hi,(Nat.card_le_card_of_injective k hi).trans (above_finite L _)⟩
  · intro w
    exact Cheb.norm_mono (algebraMap (𝓞 K) (𝓞 L)) (fun _ ↦ Iff.rfl)
  · intro w
    exact Classical.byContradiction (fun h ↦ w.prop
      (Finset.mem_union_right _ (F.mem_toFinset.mpr h)))

end Analytic
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end



end


-- RedIHrWindow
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
set_option maxHeartbeats 500000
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
open Counting
variable {S : Finset (Place K)} {H : Type u} [CommGroup H] {r : classes K →* H}
variable {A B : Type u} [CommGroup A] [CommGroup B] {p m n : ℕ}

lemma covered_prod (h : Covered p n A) (k : Covered p m B) : Covered p (n*m) (A × B) := by
  obtain ⟨U,hU,u⟩ := h
  obtain ⟨V,hV,v⟩ := k
  refine ⟨U ×ˢ V,by rw [Finset.card_product]; exact Nat.mul_le_mul hU hV,?_⟩
  intro x
  obtain ⟨a,ha,b,hb⟩ := u x.1
  obtain ⟨c,hc,d,hd⟩ := v x.2
  exact ⟨(a,c),Finset.mem_product.mpr ⟨ha,hc⟩,(b,d),Prod.ext hb hd⟩

lemma covered_bound (h : Covered p n A)
    {I : Type u} [Finite I] [Nonempty I] {f : I → A} (hf : Separated p f)
    (g : A →* B) (hg : ∀ x, g x ^ p = 1) (he : ∀ i, g (f i) = 1) :
    Finite g.range ∧ Nat.card g.range * Nat.card I ≤ n := by
  choose t ht using (show ∀ a : g.range, ∃ x : A, g x = a.val from fun a => a.prop)
  let e (z : g.range × I) := t z.1 * f z.2
  have hs : Separated p e := by
    rintro ⟨a,i⟩ ⟨b,j⟩ ⟨x,hx⟩
    change x ^ p = t a * f i / (t b * f j) at hx
    have ha : a = b := by
      have hz := congrArg g hx
      rw [map_pow,hg,map_div,map_mul,map_mul,ht,ht,he,he,mul_one,mul_one] at hz
      exact Subtype.ext (div_eq_one.mp hz.symm)
    subst b
    rw [mul_div_mul_left_eq_div] at hx
    exact Prod.ext rfl (hf i j ⟨x,hx⟩)
  obtain ⟨hF,hc⟩ := hs.le h
  haveI : Finite g.range := Finite.of_injective (fun a : g.range => (a,Classical.arbitrary I))
    (fun a b e => congrArg Prod.fst e)
  rw [Nat.card_prod] at hc
  exact ⟨inferInstance,hc⟩

abbrev Box (S : Finset (Place K)) := Window S × components K

def restrictBox (S : Finset (Place K)) : fullGroup K →* Box S where
  toFun x := (restriction S x.1,x.2)
  map_one' := Prod.ext (map_one _) rfl
  map_mul' x y := Prod.ext (map_mul _ _ _) rfl

def enter (S : Finset (Place K)) : Box S →* classes K :=
  (project K).comp {
    toFun := fun x => (expansion S x.1,x.2)
    map_one' := Prod.ext (map_one _) rfl
    map_mul' x y := Prod.ext (map_mul _ _ _) rfl }

def boxUnit (S : Finset (Place K)) := (restrictBox S).comp (Infinity.principal K)

lemma box_eval (hr : IsLocallyConstant r) (hs : Supported S r)
    {x : fullGroup K} (hx : x ∈ supported S) :
    r (project K x) = r (enter S (restrictBox S x)) := by
  have he := evaluate hr hs x.1 hx
  have e : x = finitePart K x.1 * (1,x.2) := Prod.ext (mul_one _).symm (one_mul _).symm
  have e' : enter S (restrictBox S x) =
      standard S (restriction S x.1) * project K (1,x.2) := by
    rw [standard,MonoidHom.comp_apply,MonoidHom.comp_apply,← map_mul]
    exact congrArg (project K) (Prod.ext (mul_one _).symm (one_mul _).symm)
  rw [e',map_mul]
  conv_lhs => rw [e,map_mul,map_mul]
  exact congrArg (· * r (project K (1,x.2))) he

lemma box_range (hr : IsLocallyConstant r) (h : Covers S) (hs : Supported S r) :
    (r.comp (enter S)).range = r.range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,rfl⟩ := surjective_projectS h x
  exact ⟨restrictBox S a.val,(box_eval hr hs a.prop).symm⟩

lemma box_kernel (hr : IsLocallyConstant r) (hs : Supported S r)
    {x : Kˣ} (hx : SUnit S x) : r (enter S (boxUnit S x)) = 1 := by
  have he := box_eval hr hs (x:=Infinity.principal K x) (principal_iff x |>.mpr hx)
  rw [project_principal,map_one] at he
  exact he.symm

open NumberField.InfinitePlace
abbrev dimension (S : Finset (Place K)) := NumberField.Units.rank K + 1 + S.card

lemma box_bound (S : Finset (Place K)) (hp : p.Prime) :
    Covered p (p ^ (2 * dimension S)) (Box S) := by
  let m (v : ↥S) := p^2 * UnitCount.beta (O v.val) p
  have h : ∀ v : ↥S, Covered p (m v) (Locals v.val) :=
    fun v => UnitCount.field_covered (O v.val) hp.pos
  have h₀ : Covered p (∏ v, m v) (Window S) := Covered.pi (M:=fun v : ↥S => Locals v.val) (d:=m) h
  obtain ⟨T,hT,ht⟩ := covered_prod h₀ (covered_arch K hp.two_le)
  refine ⟨T,hT.trans ?_,ht⟩
  unfold m
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,← pow_mul]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (UnitCount.product_bound S hp.pos)))
  rw [← pow_add,← pow_add]
  have ht := rank_twice K
  rw [real_card] at ht
  unfold dimension
  exact Nat.pow_le_pow_right hp.pos (by omega)
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrPowerClasses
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
set_option maxHeartbeats 500000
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
variable {G H : Type u} [CommGroup G] [CommGroup H] {m n p : ℕ}
variable {S T : Finset (Place K)}
open Counting

abbrev PClass (n : ℕ) (G : Type u) [CommGroup G] := G ⧸ (power G n).range

def pc (n : ℕ) (G : Type u) [CommGroup G] : G →* PClass n G :=
  QuotientGroup.mk' (power G n).range

lemma pc_one {x : G} : pc n G x = 1 ↔ ∃ y : G, y^n = x := QuotientGroup.eq_one_iff _

lemma pc_same {x y : G} : pc n G x = pc n G y ↔ ∃ z : G, z^n = x/y := by
  rw [← div_eq_one,← map_div,pc_one]

lemma power_class (x : G) : pc n G x ^ n = 1 := by
  rw [← map_pow,pc_one]
  exact ⟨x,rfl⟩

lemma covered_index (h : Covered n m G) (f : G →* H) (hf : ∀ x, f x ^ n = 1) :
    Finite f.range ∧ Nat.card f.range ≤ m := by
  choose g hg using (show ∀ y : f.range, ∃ x : G, f x = y.val from fun y => y.prop)
  apply Separated.le h (f:=g)
  rintro a b ⟨x,hx⟩
  have he := congrArg f hx
  rw [map_pow,hf,map_div,hg,hg] at he
  exact Subtype.ext (div_eq_one.mp he.symm)

lemma covers_units {v : Place K} (hp : 0 < p) (hc : IsUnit (p : O v)) :
    Covered p p (O v)ˣ := by
  have e : UnitCount.beta (O v) p = 1 := by
    unfold UnitCount.beta UnitCount.small
    rw [Ideal.span_singleton_eq_top.mpr hc]
    exact Nat.card_unique
  simpa only [e,mul_one] using UnitCount.units_covered (O v) hp

def unitClass (n : ℕ) (v : Place K) : (O v)ˣ →* PClass n (Locals v) :=
  (pc n (Locals v)).comp (unitsInto (O v))

lemma unitBound {v : Place K} (hp : 0 < p) (hc : IsUnit (p : O v)) :
    Finite (unitClass p v).range ∧ Nat.card (unitClass p v).range ≤ p :=
  covered_index (covers_units hp hc) _ (fun a => power_class _)

def atClass (n : ℕ) (v : Place K) : Kˣ →* PClass n (Locals v) :=
  (pc n (Locals v)).comp (localization v)

lemma atClass_of_unit {v : Place K} {x : Kˣ} (hx : ord v x = 0) :
    atClass p v x ∈ (unitClass p v).range := by
  obtain ⟨a,ha⟩ := (localPart_zero v _).mp hx
  rw [local_principal] at ha
  exact ⟨a,congrArg (pc p (Locals v)) ha.symm⟩

lemma generates {v : Place K} (hp : p.Prime) (hc : IsUnit (p : O v))
    {x : Kˣ} (hx : ord v x = 0) (hn : atClass p v x ≠ 1)
    {t : PClass p (Locals v)} (ht : t ∈ (unitClass p v).range) :
    ∃ k : ℤ, atClass p v x ^ k = t := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hf,hm⟩ := unitBound hp.pos hc
  have he : orderOf (atClass p v x) = p := orderOf_eq_prime (power_class _) hn
  have h : Subgroup.zpowers (atClass p v x) = (unitClass p v).range :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (atClass_of_unit hx))
      (by rw [Nat.card_zpowers,he];exact hm)
  exact (show t ∈ Subgroup.zpowers (atClass p v x) from h.symm ▸ ht)

def RealizesUnits (S T : Finset (Place K)) (p : ℕ) : Prop :=
  ∀ y : ∀ v : ↥T, (unitClass p v.val).range,
    ∃ x : Kˣ, SUnit S x ∧ ∀ v : ↥T, atClass p v.val x = (y v).val

lemma RealizesUnits.empty (S : Finset (Place K)) (p : ℕ) : RealizesUnits S ∅ p :=
  fun _ => ⟨1,fun v _ => ord_one v,fun v => (Finset.not_mem_empty _ v.prop).elim⟩

lemma RealizesUnits.add {v : Place K} (h : RealizesUnits S T p)
    (hp : p.Prime) (hc : Coprime S p) (hv : v ∉ S) {a : Kˣ}
    (ha : SUnit S a) (hn : atClass p v a ≠ 1) (he : ∀ t : ↥T, atClass p t.val a = 1) :
    RealizesUnits S (insert v T) p := by
  intro y
  let i (t : ↥T) : ↥(insert v T) := ⟨t.val,Finset.mem_insert_of_mem t.prop⟩
  obtain ⟨x,hx,h⟩ := h fun t => y (i t)
  let b := y ⟨v,Finset.mem_insert_self v T⟩
  have hb := (unitClass p v).range.div_mem b.prop (atClass_of_unit (x:=x) (hx v hv))
  obtain ⟨k,hk⟩ := generates hp (hc v hv) (ha v hv) hn hb
  refine ⟨a ^ k * x,(unitsAt S).mul_mem ((unitsAt S).zpow_mem ha k) hx,?_⟩
  rintro ⟨t,ht⟩
  rw [map_mul,map_zpow]
  rcases Finset.mem_insert.mp ht with rfl | h'
  · exact (div_eq_iff_eq_mul.mp hk.symm).symm
  rw [he ⟨t,h'⟩,_root_.one_zpow,one_mul]
  exact h ⟨t,h'⟩
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrPair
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
set_option maxHeartbeats 500000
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
variable {S T : Finset (Place K)} {p : ℕ} {ζ : K}
open Counting

abbrev LabelsAt (p : ℕ) (T : Finset (Place K)) := ∀ v : ↥T, (unitClass p v.val).range

lemma label_count (hp : 0 < p) (hc : Coprime S p) (ht : ∀ v ∈ T, v ∉ S) :
    Finite (LabelsAt p T) ∧ Nat.card (LabelsAt p T) ≤ p ^ T.card := by
  have h (v : ↥T) := unitBound hp (hc v.val (ht v.val v.prop))
  haveI (v : ↥T) : Finite (unitClass p v.val).range := (h v).1
  refine ⟨inferInstance,?_⟩
  unfold LabelsAt
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ _ : ↥T, p := Finset.prod_le_prod' (fun v _ => (h v).2)
    _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_coe]

lemma pair (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p) (hc : Coprime S p)
    (ht : ∀ v ∈ T, v ∉ S) (hl : T.card + 1 < dimension S) (g : GK K) :
    ∃ a b : Kˣ, SUnit S a ∧ SUnit S b ∧
      (∀ v : ↥T, atClass p v.val a = atClass p v.val b) ∧
      kummerChar hp.pos hζ a g = kummerChar hp.pos hζ b g ∧
      kummerChar hp.pos hζ a ≠ kummerChar hp.pos hζ b := by
  obtain ⟨I,hI,hI',f,hi,hf,hs⟩ := many hp.pos hζ S
  obtain ⟨hF,hB⟩ := label_count hp.pos hc ht
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let c (i : I) : LabelsAt p T := fun v =>
    ⟨atClass p v.val (f i),atClass_of_unit (hf i v.val (ht _ v.prop))⟩
  let z (i : I) : rootsOfUnity p (AlgebraicClosure K) :=
    ⟨kummerChar hp.pos hζ (f i) g,kummer_pow hp.pos hζ _ _⟩
  let e (i : I) := (c i,z i)
  have hn : ¬ Function.Injective e := by
    intro ht'
    have he := Nat.card_le_card_of_injective _ ht'
    rw [hi,Nat.card_prod,Nat.card_eq_fintype_card (α:=rootsOfUnity p (AlgebraicClosure K))] at he
    have he' := he.trans (Nat.mul_le_mul hB (card_rootsOfUnity (AlgebraicClosure K) p))
    rw [← pow_succ] at he'
    exact (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt hl)) he'
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨i,j,hij,hn⟩ := hn
  refine ⟨f i,f j,hf i,hf j,?_,congrArg Subtype.val (congrArg Prod.snd hij),?_⟩
  · exact fun v => congrArg Subtype.val (congrFun (congrArg Prod.fst hij) v)
  intro e'
  exact hn (hs i j (Radical.separate hp.pos hζ _ _ e'))
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrVanishing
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
set_option maxHeartbeats 500000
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
variable {S T : Finset (Place K)} {p : ℕ} {H : Type u} [CommGroup H] {r : classes K →* H}

lemma via_finite (ha : ∀ a : components K, r (project K (1,a)) = 1) (x : fullGroup K) :
    r (project K x) = restrictFinite r x.1 := by
  have e : x = finitePart K x.1 * (1,x.2) := Prod.ext (mul_one _).symm (one_mul _).symm
  conv_lhs => rw [e,map_mul,map_mul,ha,mul_one]
  rfl

lemma realize_slots (u : RealizesUnits S T p) (hT : ∀ v ∈ T, v ∉ S) {x : fullGroup K}
    (hx : x ∈ supported S) :
    ∃ a : Kˣ, SUnit S a ∧
      ∀ v ∈ T, ∃ z : Locals v, z^p = localPart v (x.1 / Induction.diagonal K a) := by
  have h (v : ↥T) : pc p (Locals v.val) (localPart v.val x.1) ∈ (unitClass p v.val).range := by
    obtain ⟨a,ha⟩ := (localPart_zero _ _).mp (hx v.val (hT v.val v.prop))
    exact ⟨a,congrArg (pc p (Locals v.val)) ha.symm⟩
  obtain ⟨a,ha,he⟩ := u fun v => ⟨_,h v⟩
  refine ⟨a,ha,fun v hv => ?_⟩
  rw [map_div,local_principal,← pc_same]
  exact (he ⟨v,hv⟩).symm

lemma vanish (hr : IsLocallyConstant r) (h : Covers S) (hp : ∀ x, r x ^ p = 1)
    (ha : ∀ a : components K, r (project K (1,a)) = 1)
    (hs : ∀ v ∈ S, ∀ x, r (placeClass v x) = 1)
    (hu : Supported (S ∪ T) r) (u : RealizesUnits S T p) (hT : ∀ v ∈ T, v ∉ S) :
    r = 1 := by
  apply MonoidHom.ext
  intro t
  obtain ⟨b,rfl⟩ := surjective_projectS h t
  obtain ⟨a,h₁,h₂⟩ := realize_slots u hT b.prop
  have hd : restrictFinite r (Induction.diagonal K a) = 1 := by
    have he := via_finite ha (Infinity.principal K a)
    rw [project_principal,map_one] at he
    exact he.symm
  change r (project K b.val) = 1
  rw [via_finite ha,← div_one (restrictFinite r _),← hd,← map_div,hd]
  apply kill_if hr
  intro v
  by_cases hv : v ∈ S
  · exact hs v hv _
  by_cases ht : v ∈ T
  · obtain ⟨z,hz⟩ := h₂ v ht
    rw [←hz,map_pow]
    exact hp _
  have he : values (b.val.1 / Induction.diagonal K a) v = 0 := by
    rw [val_div,b.prop v hv,h₁ v hv,sub_zero]
  obtain ⟨y,hy⟩ := (localPart_zero _ _).mp he
  rw [hy]
  exact hu v (fun h' => (Finset.mem_union.mp h').elim hv ht) y

lemma slot_at_units (hr : IsLocallyConstant r) (hu : Supported S r)
    {t : Ideles K} (ht : ∀ v, v ∉ S → values t v = 0 ∨ ∀ x, r (placeClass v x) = 1) :
    restrictFinite r t = r (standard S (restriction S t)) := by
  have ha : restrictFinite r (t / expansion S (restriction S t)) = 1 := by
    apply kill_if hr
    intro v
    by_cases hv : v ∈ S
    · rw [remainder_in t v hv,map_one]
    rcases ht v hv with h₁|h₂
    · obtain ⟨a,he⟩ := (localPart_zero _ _).mp ((remainder_out t v hv).trans h₁)
      rw [he]
      exact hu v hv a
    exact h₂ _
  rw [map_div,div_eq_one] at ha
  exact ha

lemma expanded_kernel (hr : IsLocallyConstant r) (hu : Supported S r)
    (hs : ∀ v ∈ T, ∀ y, r (placeClass v y) = 1) {x : Kˣ} (hx : SUnit (S ∪ T) x) :
    r (enter S (boxUnit S x)) = 1 := by
  let t := Induction.diagonal K x
  have ht (v : Place K) (hv : v ∉ S) : values t v = 0 ∨ ∀ y, r (placeClass v y) = 1 := by
    by_cases he : v ∈ T
    · exact Or.inr (hs _ he)
    exact Or.inl (hx _ (fun e => (Finset.mem_union.mp e).elim hv he))
  have he := slot_at_units hr hu ht
  have h₁ : enter S (boxUnit S x) =
      standard S (restriction S t) * project K (1,Infinity.diagonalPart x) := by
    rw [standard,MonoidHom.comp_apply,MonoidHom.comp_apply,← map_mul]
    exact congrArg (project K) (Prod.ext (mul_one _).symm (one_mul _).symm)
  rw [h₁,map_mul,← he]
  change r (project K (finitePart K t)) * r (project K (1,Infinity.diagonalPart x)) = _
  rw [← map_mul,← map_mul,
    show finitePart K t * (1,Infinity.diagonalPart x) = Infinity.principal K x from
      Prod.ext (mul_one _) (one_mul _),project_principal,map_one]
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end
