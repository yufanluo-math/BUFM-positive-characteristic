import CoreBatch16107
import CoreBatch10926
import CoreBatch16104
import CoreBatch10039
import CoreBatch10919
import CoreBatch16108


-- RedINProduct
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

open OrdinaryGrading
variable {H : Type u} [CommGroup H] {q : GK K →* H}

lemma finite_evaluations (P : LocalSymbols.{u}) (hq : IsLocallyConstant q) (t : Ideles K) :
    (Function.mulSupport fun v : Place K => localValue P hq v (localPart v t)).Finite := by
  have h : ∀ᶠ v in cofinite, localValue P hq v (localPart v t) = 1 := by
    filter_upwards [evaluate_away P hq,(IdeleOrder.support t).compl_mem_cofinite] with v hv ht
    have hz : values t v = 0 := not_not.mp ht
    obtain ⟨a,ha⟩ := (localPart_zero v t).mp hz
    rw [ha,hv]
  exact eventually_cofinite.mp h

def ideleSymbol (P : LocalSymbols.{u}) (hq : IsLocallyConstant q) : Ideles K →* H where
  toFun t := ∏ᶠ v : Place K, localValue P hq v (localPart v t)
  map_one' := finprod_eq_one_of_forall_eq_one (fun v => by rw [map_one,map_one])
  map_mul' x y := by
    rw [← finprod_mul_distrib (finite_evaluations P hq x) (finite_evaluations P hq y)]
    exact finprod_congr fun v => by rw [map_mul,map_mul]

theorem symbol_slot (P : LocalSymbols.{u}) (hq : IsLocallyConstant q) (v : Place K) (x : Locals v) :
    ideleSymbol P hq (slot v x) = localValue P hq v x := by
  change (∏ᶠ w, localValue P hq w (localPart w (slot v x))) = _
  rw [finprod_eq_single _ v,local_here]
  intro w hw
  rw [local_else hw,map_one]

theorem symbol_principal (P : LocalSymbols.{u}) (hq : IsLocallyConstant q) (x : Kˣ) :
    ideleSymbol P hq (Induction.diagonal K x) = ∏ᶠ v, localValue P hq v (localization v x) :=
  finprod_congr fun _ => congrArg _ (local_principal _ x)

lemma unit_back (v : Place K) : Continuous (onUnits v).symm := by
  apply Units.continuous_iff.mpr
  exact ⟨(FiniteUnits.symm_continuous v).comp Units.continuous_val,
    (FiniteUnits.symm_continuous v).comp Units.continuous_coe_inv⟩

lemma part_integral (x : ∀ v : Place K, (integers v)ˣ) (v : Place K) :
    localPart v (integralUnits K x) = unitsInto (O v) ((onUnits v).symm (x v)) := by
  have h (u : (O v)ˣ) : identify v (unitsInto (O v) u) = component v (single v (onUnits v u)) := by
    rw [← slot_unit]
    exact Units.ext (slot_here _ _).symm
  apply (identify v).injective
  rw [component_local,h,MulEquiv.apply_symm_apply]
  exact Units.ext ((integralUnits_eval x v).trans (component_single v (x v)).symm)

theorem symbol_lc (P : LocalSymbols.{u}) (hq : IsLocallyConstant q) :
    IsLocallyConstant (ideleSymbol P hq) := by
  let f := ideleSymbol P hq
  let g := f.comp (integralUnits K)
  have hv (v : Place K) :
      IsLocallyConstant fun x : ∀ v : Place K, (integers v)ˣ =>
        localValue P hq v (localPart v (integralUnits K x)) := by
    simp_rw [part_integral]
    exact (evaluate_lc P hq v).comp_continuous ((unit_back v).comp (continuous_apply v))
  have hg : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    let S := (eventually_cofinite.mp (evaluate_away P hq)).toFinset
    have he : ∀ᶠ y in 𝓝 x, ∀ v : ↥S, localValue P hq v.val (localPart v.val (integralUnits K y)) =
        localValue P hq v.val (localPart v.val (integralUnits K x)) :=
      eventually_all.mpr (fun v => (hv v.val).eventually_eq x)
    filter_upwards [he] with y hy
    apply finprod_congr
    intro v
    by_cases h : v ∈ S
    · exact hy ⟨v,h⟩
    have ha : ∀ u, localValue P hq v (unitsInto (O v) u) = 1 := by
      by_contra h'
      exact h ((eventually_cofinite.mp (evaluate_away P hq)).mem_toFinset.mpr h')
    rw [part_integral,part_integral,ha,ha]
  haveI := top_ideles K
  apply BUFM.Marked.lc_of_open
  apply Subgroup.isOpen_of_mem_nhds _ (g:=1)
  have ho : IsOpen ((integralUnits K) '' (g.ker : Set (∀ v : Place K, (integers v)ˣ))) :=
    (integralUnits_open K).isOpenMap _ (hg.isOpen_fiber 1)
  exact mem_of_superset (ho.mem_nhds ⟨1,map_one _,map_one _⟩) (by rintro _ ⟨x,hx,rfl⟩; exact hx)


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINIntegrals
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

open OrdinaryGrading SinglePlace.Induction.GlobalArtin.RationalModulus
variable [IsGalois K L]
variable {H : Type u} [CommGroup H] [Finite H] {q : GK K →* H}

def normUnits (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] : Subgroup (Ideles K) :=
  ((normFinite K (L:=L)).comp (integralUnits L)).range

lemma normUnits_closed : IsClosed (normUnits K L : Set (Ideles K)) := by
  haveI := ConjugateArtin.separated K
  have hc := (FiniteUnits.compact_range L).image (normFinite_continuous (K:=K) (L:=L))
  rw [← Set.range_comp] at hc
  exact hc.isClosed

theorem normUnits_recover (d : EveryField.{u}) (V : FieldView K L)
    (hq : IsLocallyConstant q) (he : q.ker = V.emb.range)
    (t : ∀ v : Place K, (integers v)ˣ)
    (h : ∀ v, localValue d.theorems.fields.allFields hq v
        (unitsInto (O v) ((onUnits v).symm (t v))) = 1) :
    integralUnits K t ∈ normUnits K L := by
  apply (normUnits_closed (K:=K) (L:=L)).mem_of_tendsto
    (((integralUnits_open K).continuous.tendsto t).comp (supported_product t))
  apply Eventually.of_forall
  intro S
  simp only [Function.comp_apply,map_prod]
  apply Subgroup.prod_mem
  intro v _
  have ht := LocalBase.integral_lift d V hq he v _ (h v)
  change slot v ((panel v).unitEmbed (unitsCopy v ((onUnits v).symm (t v)))) ∈ normUnits K L at ht
  rw [slot_unit,MulEquiv.apply_symm_apply] at ht
  exact ht

theorem normUnits_open (d : EveryField.{u}) (V : FieldView K L)
    (hq : IsLocallyConstant q) (he : q.ker = V.emb.range) :
    IsOpen (normUnits K L : Set (Ideles K)) := by
  haveI := top_ideles K
  let P := d.theorems.fields.allFields
  let S := (eventually_cofinite.mp (evaluate_away P hq)).toFinset
  let f (v : Place K) (x : ∀ v : Place K, (integers v)ˣ) :=
    localValue P hq v (unitsInto (O v) ((onUnits v).symm (x v)))
  have hf (v : Place K) : IsLocallyConstant (f v) :=
    (evaluate_lc P hq v).comp_continuous ((unit_back v).comp (continuous_apply v))
  let T := ⋂ v : ↥S, {x | f v.val x = 1}
  have ht : IsOpen T := isOpen_iInter_of_finite (fun v => (hf v.val).isOpen_fiber _)
  have ht' : (1 : ∀ v : Place K, (integers v)ˣ) ∈ T := by
    apply Set.mem_iInter.mpr
    intro v
    change f v.val 1 = 1
    simp [f]
  apply Subgroup.isOpen_of_mem_nhds _ (g:=1)
  apply mem_of_superset (((integralUnits_open K).isOpenMap T ht).mem_nhds ⟨1,ht',map_one _⟩)
  rintro _ ⟨x,hx,rfl⟩
  apply normUnits_recover d V hq he
  intro v
  by_cases hv : v ∈ S
  · exact Set.mem_iInter.mp hx ⟨v,hv⟩
  by_contra h
  exact hv ((eventually_cofinite.mp (evaluate_away P hq)).mem_toFinset.mpr (fun a => h (a _)))


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedINPrincipals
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


/-- Product of finite-place local symbols on totally positive principal elements. -/
def PositiveIdentity (P : LocalSymbols.{u}) : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] {H : Type u} [CommGroup H] [Finite H]
    {q : GK K →* H} (hq : IsLocallyConstant q) (x : Kˣ),
    (∀ τ : K →+* ℝ, 0 < τ x.val) → (∏ᶠ v, localValue P hq v (localization v x)) = 1

def Transfer (P : LocalSymbols.{u}) : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] {H : Type u} [CommGroup H] [Finite H]
    {q : GK K →* H}, IsLocallyConstant q →
      ∃ r : classes K →* H, IsLocallyConstant r ∧ Matches P r q

theorem PositiveIdentity.transfer (h : PositiveIdentity P) : Transfer P := by
  intro K _ _ H _ _ q hq
  have hp : ∀ t ∈ GlobalArtin.narrow K, ideleSymbol P hq t = 1 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [symbol_principal]
    exact h K hq x hx
  obtain ⟨r,hr,he⟩ := descend_classes (symbol_lc P hq) hp
  refine ⟨r,hr,(matches_evaluate hq).mpr ?_⟩
  intro v x
  exact (he _).trans (symbol_slot P hq v x)

theorem Transfer.positive (h : Transfer P) : PositiveIdentity P := by
  intro K _ _ H _ _ q hq x hx
  obtain ⟨r,hr,hm⟩ := h K hq
  obtain ⟨f,hf,hh,he⟩ := from_idele_classes r hr
  let g := ideleSymbol P hq / f
  have hl : IsLocallyConstant g := (symbol_lc P hq).div hf
  have ha (v : Place K) (y : Locals v) : slot v y ∈ g.ker := by
    change ideleSymbol P hq (slot v y) / f (slot v y) = 1
    rw [div_eq_one,symbol_slot,he]
    exact ((matches_evaluate hq).mp hm _ _).symm
  have ht := SinglePlace.Induction.GlobalArtin.RationalModulus.generated
    g.ker (hl.isClosed_fiber 1) ha (Induction.diagonal K x)
  change ideleSymbol P hq (Induction.diagonal K x) / f _ = 1 at ht
  rwa [hh _ ⟨x,hx,rfl⟩,div_one,symbol_principal] at ht

theorem AllSymbols.positive (h : AllSymbols P) : PositiveIdentity P := by
  apply Transfer.positive
  intro K _ _ H _ _ q hq
  obtain ⟨r,hr,hm,_⟩ := (h K).to_classes q hq
  exact ⟨r,hr,hm⟩


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrSUnits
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField

namespace CyclicBound
variable {S T : Finset (Place K)} {a : Kˣ} {p : ℕ}

def unitsAt (S : Finset (Place K)) : Subgroup Kˣ where
  carrier := {x | SUnit S x}
  one_mem' := fun v _ => ord_one v
  mul_mem' := fun hx hy => SUnit.mul hx hy
  inv_mem' := by
    intro a ha
    have h : SUnit S (1 : Kˣ) := fun v _ => ord_one v
    simpa only [one_div] using h.div ha

lemma mem_units : a ∈ unitsAt S ↔ SUnit S a := Iff.rfl

lemma ord_zpow (v : Place K) (x : Kˣ) (m : ℤ) : ord v (x ^ m) = m * ord v x := by
  let f : Kˣ →* Multiplicative ℤ := {
    toFun x := Multiplicative.ofAdd (ord v x)
    map_one' := congrArg Multiplicative.ofAdd (ord_one v)
    map_mul' x y := congrArg Multiplicative.ofAdd (ord_mul v x y) }
  have h := congrArg Multiplicative.toAdd (map_zpow f x m)
  exact h.trans (zsmul_eq_mul _ _)

open NumberField.Units Counting

def combineUnits (K : Type u) [Field K] [NumberField K] :
    (torsion K × (Fin (NumberField.Units.rank K) → Multiplicative ℤ)) →* (𝓞 K)ˣ where
  toFun x := combine (x.1,fun i => Multiplicative.toAdd (x.2 i))
  map_one' := by simp [combine]
  map_mul' x y := combine_mul (x.1,fun i => Multiplicative.toAdd (x.2 i))
    (y.1,fun i => Multiplicative.toAdd (y.2 i))

lemma combineUnits_bijective (K : Type u) [Field K] [NumberField K] :
    Function.Bijective (combineUnits K) := by
  constructor
  · intro x y he
    have h : (x.1,fun i => Multiplicative.toAdd (x.2 i)) =
        (y.1,fun i => Multiplicative.toAdd (y.2 i)) := combine_injective (K:=K) he
    exact Prod.ext (congrArg Prod.fst h)
      (funext fun i => Multiplicative.toAdd.injective (congrFun (congrArg Prod.snd h) i))
  intro a
  obtain ⟨b,hb,_⟩ := exist_unique_eq_mul_prod K a
  exact ⟨(b.1,fun i => Multiplicative.ofAdd (b.2 i)),hb.symm⟩

def initial (K : Type u) [Field K] [NumberField K] :
    (𝓞 K)ˣ ≃* unitsAt (∅ : Finset (Place K)) :=
  MulEquiv.ofBijective ((Dwork.Hecke.asUnit K).codRestrict (unitsAt ∅) (units_supported ∅)) <| by
    constructor
    · exact fun _ _ e => unit_injective (congrArg Subtype.val e)
    intro a
    obtain ⟨u,hu⟩ := unit_preimage a.prop
    exact ⟨u,Subtype.ext hu⟩

lemma initial_rate (K : Type u) [Field K] [NumberField K] (hp : 0 < p) :
    Rate (power (unitsAt (∅ : Finset (Place K))) p) (p ^ NumberField.Units.rank K) := by
  have h := product_rate (finite_rate (power (torsion K) p))
    (lattice_rate (Fin (NumberField.Units.rank K)) hp)
  rw [one_mul,Nat.card_eq_fintype_card,Fintype.card_fin] at h
  exact pow_conj ((MulEquiv.ofBijective (combineUnits K) (combineUnits_bijective K)).trans
    (initial K)) h

def extend (S : Finset (Place K)) (v : Place K) (a : Kˣ) (ha : SUnit (insert v S) a) :
    (unitsAt S × Multiplicative ℤ) →* unitsAt (insert v S) where
  toFun x := ⟨x.1.val * a ^ Multiplicative.toAdd x.2, (unitsAt _).mul_mem
    ((mem_units.mp x.1.prop).mono (Finset.subset_insert _ _)) ((unitsAt _).zpow_mem ha _)⟩
  map_one' := Subtype.ext (by change (1:Kˣ) * a ^ (0:ℤ) = 1; simp)
  map_mul' x y := by
    apply Subtype.ext
    change (x.1.val*y.1.val) * a ^ (Multiplicative.toAdd x.2 + Multiplicative.toAdd y.2) =
      (x.1.val * a ^ Multiplicative.toAdd x.2) * (y.1.val * a ^ Multiplicative.toAdd y.2)
    rw [_root_.zpow_add]
    ac_rfl

lemma exists_extend {v : Place K} (hv : v ∉ S) :
    Nonempty ((unitsAt S × Multiplicative ℤ) ≃* unitsAt (insert v S)) := by
  obtain ⟨a,ha,hn,hm⟩ := choose_step v (Finset.mem_insert_self v S)
  refine ⟨MulEquiv.ofBijective (extend S v a ha) ?_⟩
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩ e
    have h : x.val * a ^ Multiplicative.toAdd i = y.val * a ^ Multiplicative.toAdd j :=
      congrArg Subtype.val e
    have he := congrArg (ord v) h
    rw [ord_mul,ord_mul,show ord v x.val = 0 from (mem_units.mp x.prop) v hv,
      show ord v y.val = 0 from (mem_units.mp y.prop) v hv,ord_zpow,ord_zpow,zero_add,zero_add] at he
    have : i = j := Multiplicative.toAdd.injective (mul_right_cancel₀ hn he)
    subst j
    exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
  intro x
  obtain ⟨i,hi⟩ := hm x.val x.prop
  have hx : SUnit S (x.val / a ^ i) := by
    intro w hw
    by_cases he : w = v
    · subst w
      change ord v _ = 0
      rw [ord_div,ord_zpow,hi,mul_comm,sub_self]
    exact (mem_units.mp ((unitsAt (insert v S)).div_mem x.prop
      ((unitsAt _).zpow_mem ha _))) _ (by simp [hw,he])
  exact ⟨(⟨_,hx⟩,Multiplicative.ofAdd i),Subtype.ext (div_mul_cancel _ _)⟩

abbrev placesRank (S : Finset (Place K)) := NumberField.Units.rank K + S.card

theorem units_power (S : Finset (Place K)) (hp : 0 < p) :
    Rate (power (unitsAt S) p) (p ^ placesRank S) := by
  induction S using Finset.induction_on with
  | empty => simpa [placesRank] using initial_rate K hp
  | @insert v S hv ih =>
    obtain ⟨e⟩ := exists_extend hv
    let e₀ : Multiplicative ℤ ≃* (Fin 1 → Multiplicative ℤ) := {
      toFun x _ := x
      invFun f := f 0
      left_inv x := rfl
      right_inv f := funext (fun i => by rw [Subsingleton.elim i 0])
      map_mul' _ _ := rfl }
    have h := pow_conj e₀.symm (lattice_rate (Fin 1) hp)
    rw [Nat.card_eq_fintype_card,Fintype.card_fin,pow_one] at h
    rw [placesRank,Finset.card_insert_of_not_mem hv,← add_assoc,pow_succ]
    exact pow_conj e (product_rate ih h)
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrLocalOrder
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
variable {v : Place K} {w t : Place L}

def orderAt (v : Place K) : Locals v →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd ((panelVal v).order x)
  map_one' := congrArg _ (panelVal v).toDiscrete.one
  map_mul' x y := congrArg _ ((panelVal v).mul x y)

def lv (v : Place K) (x : Locals v) : ℤ := (orderAt v x).toAdd

theorem lv_zpow (v : Place K) (x : Locals v) (m : ℤ) : lv v (x^m) = m * lv v x := by
  rw [lv,map_zpow,toAdd_zpow,zsmul_eq_mul]
  rfl

theorem lv_prod {ι : Type*} (v : Place K) (s : Finset ι) (x : ι → Locals v) :
    lv v (∏ i ∈ s, x i) = ∑ i ∈ s, lv v (x i) := by
  rw [lv,map_prod,toAdd_prod]
  rfl

theorem lv_pi (v : Place K) : lv v (panel v).uniformizer = 1 :=
  (panelVal v).uniformizer

theorem lv_unit (v : Place K) (a : (O v)ˣ) : lv v (unitsInto (O v) a) = 0 :=
  (panelVal v).zero_units (unitsCopy v a)

theorem lv_localization (v : Place K) (x : Kˣ) : lv v (localization v x) = ord v x := by
  rw [←local_principal]
  rfl

theorem lv_split (x : Locals v) :
    ∃ u : (O v)ˣ, x = (show Locals v from unitsInto (O v) u) * (panel v).uniformizer ^ lv v x := by
  have h : lv v (x / (panel v).uniformizer ^ lv v x) = 0 := by
    rw [div_eq_mul_inv]
    change (panelVal v).order _ = _
    rw [(panelVal v).mul,(panelVal v).inverse]
    change lv v x + -lv v (_ ^ _) = 0
    rw [lv_zpow,lv_pi,mul_one,add_neg_cancel]
  obtain ⟨a,ha⟩ := LocalWeil.unit_of_zero (panelVal v) _ h
  obtain ⟨b,rfl⟩ := (unitsCopy v).surjective a
  exact ⟨b,(div_eq_iff_eq_mul).mp ha.symm⟩

lemma factors {H : Type*} [Group H] (f : Locals v →* H)
    (h : ∀ u : (O v)ˣ, f (unitsInto (O v) u) = 1) (x : Locals v) :
    f x = f (panel v).uniformizer ^ lv v x := by
  obtain ⟨u,hu⟩ := lv_split x
  conv_lhs => rw [hu,map_mul,h,one_mul,map_zpow]

lemma lv_shift {s : L ≃ₐ[ℚ] L} (h : ConjugateArtin.Over s t w) (x : Locals t) :
    lv w (shift h x) = lv t x := by
  have e : ∀ a : (O t)ˣ, (orderAt w).comp (shift h) (unitsInto (O t) a) = 1 := by
    intro a
    have h' : shift h (unitsInto (O t) a) =
        unitsInto (O w) (Units.map h.ring.toMonoidHom a) := Units.ext (shift_int h a.val)
    rw [MonoidHom.comp_apply,h']
    exact congrArg Multiplicative.ofAdd (lv_unit _ _)
  obtain ⟨a,ha⟩ := h.maps_prime
  have hp : shift h (panel t).uniformizer = (panel w).uniformizer * (show Locals w from unitsInto (O w) a) := by
    apply Units.ext
    change fieldShift h (into (O t) (π t)) = into (O w) (π w) * into (O w) a.val
    rw [shift_int,← ha,map_mul]
  have he := congrArg Multiplicative.toAdd (factors _ e x)
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,hp,map_mul,toAdd_zpow,
    toAdd_mul,zsmul_eq_mul] at he
  exact he.trans (by change lv t x * (lv w _ + lv w _) = lv t x; rw [lv_pi,lv_unit,add_zero,mul_one])

def multAt (h : Reduction.below K w = v) := lv w (lift h (panel v).uniformizer)

lemma multAt_nonneg (h : Reduction.below K w = v) : 0 ≤ multAt h := by
  apply ((panelVal w).integral_iff _).mp
  exact ⟨Split.onO h (π v),(incl_int h (π v)).symm⟩

lemma lv_lift (h : Reduction.below K w = v) (x : Locals v) :
    lv w (lift h x) = lv v x * multAt h := by
  have e : ∀ a : (O v)ˣ, (orderAt w).comp (lift h) (unitsInto (O v) a) = 1 := by
    intro a
    have h' : lift h (unitsInto (O v) a) =
        unitsInto (O w) (Units.map (Split.onO h).toMonoidHom a) := Units.ext (incl_int h a.val)
    rw [MonoidHom.comp_apply,h']
    exact congrArg Multiplicative.ofAdd (lv_unit _ _)
  have he := congrArg Multiplicative.toAdd (factors _ e x)
  rw [toAdd_zpow,zsmul_eq_mul] at he
  exact he

variable [IsGalois K L]
lemma lv_norm (h : Reduction.below K w = v) (x : Locals w) :
    lv v (localNorm h x) * multAt h = (Nat.card (D K w) : ℤ) * lv w x := by
  rw [← lv_lift,LocalBase.norm_formula,lv_prod]
  simp only [lv_shift,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]

end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrUnramified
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
variable {v : Place K} {w t : Place L} [IsGalois K L]

lemma image_uniformizer {H : Type*} [Group H] (f : Locals v →* H)
    (h : ∀ u : (O v)ˣ, f (unitsInto (O v) u) = 1) :
    f.range = Subgroup.zpowers (f (panel v).uniformizer) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,(factors f h x).symm⟩
  exact (Subgroup.zpowers_le).mpr ⟨_,rfl⟩

theorem unramified {H : Type*} [Group H] (h : Reduction.below K w = v)
    (f : Locals v →* H) (hf : ∀ u : (O v)ˣ, f (unitsInto (O v) u) = 1)
    (hker : f.ker = (localNorm h).range) (hr : Nat.card f.range = Nat.card (D K w)) :
    multAt h = 1 := by
  let πw := (panel w).uniformizer
  have hn := lv_norm h πw
  rw [show lv w πw = 1 from lv_pi _,mul_one] at hn
  have hd : (Nat.card (D K w) : ℤ) ∣ lv v (localNorm h πw) := by
    rw [image_uniformizer f hf,Nat.card_zpowers] at hr
    rw [← hr,orderOf_dvd_iff_zpow_eq_one,← factors f hf,← MonoidHom.mem_ker,hker]
    exact ⟨_,rfl⟩
  obtain ⟨z,hz⟩ := hd
  rw [hz,mul_assoc] at hn
  have h₁ : z * multAt h = 1 :=
    mul_left_cancel₀ (Int.natCast_ne_zero.mpr Nat.card_pos.ne') (hn.trans (mul_one _).symm)
  have hu := Int.isUnit_iff.mp (isUnit_of_mul_isUnit_right (h₁.symm ▸ isUnit_one))
  have h₂ := multAt_nonneg h
  omega

theorem almost_all (d : EveryField.{u}) (V : FieldView K L) (hc : commutative K L) :
    ∀ᶠ v : Place K in cofinite, ∀ w : Place L, ∀ h : Reduction.below K w = v, multAt h = 1 := by
  letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := hc }
  filter_upwards [evaluate_away d.theorems.fields.allFields (restrict_locally V)] with v hv
  intro w h
  exact unramified h _ hv (local_kernel d V (restrict_locally V) (Step.kernel V) h)
    (congrArg (fun H : Subgroup (L ≃ₐ[K] L) => Nat.card ↥H) (local_range d V hc h))
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrFiber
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
variable {v : Place K} {w t : Place L}

def Fiber (L : Type u) [Field L] [NumberField L] [Algebra K L] (v : Place K) :=
  {w : Place L // Reduction.below K w = v}

def topOf (L : Type u) [Field L] [NumberField L] [Algebra K L] (v : Place K) :=
  (places_onto K L v).choose

lemma below_top (L : Type u) [Field L] [NumberField L] [Algebra K L] (v : Place K) :
    Reduction.below K (topOf L v) = v := (places_onto K L v).choose_spec

variable [IsGalois K L]
lemma transitivity (h : Reduction.below K t = Reduction.below K w) :
    ∃ s : L ≃ₐ[K] L, ConjugateArtin.Over (s.restrictScalars ℚ) t w := by
  obtain ⟨s,hs⟩ := PlaceRing.relate h
  refine ⟨s,fun x => ?_⟩
  have he := hs x 1
  rw [pow_one,pow_one] at he
  exact he

def slotAutomorphism (h : Reduction.below K w = v) (t : Fiber L v) : L ≃ₐ[K] L :=
  (transitivity (t.prop.trans h.symm)).choose

lemma slotOver (h : Reduction.below K w = v) (t : Fiber L v) :
    ConjugateArtin.Over ((slotAutomorphism h t).restrictScalars ℚ) t.val w :=
  (transitivity (t.prop.trans h.symm)).choose_spec

def fiberEquiv (h : Reduction.below K w = v) :
    (D K w × Fiber L v) ≃ (L ≃ₐ[K] L) := by
  apply Equiv.ofBijective (fun a => a.1.val * slotAutomorphism h a.2)
  constructor
  · rintro ⟨a,t⟩ ⟨b,u⟩ he
    change a.val * slotAutomorphism h t = b.val * slotAutomorphism h u at he
    have ht : ConjugateArtin.Over ((a.val * slotAutomorphism h t).restrictScalars ℚ) t.val w :=
      compose_over (fixes a) (slotOver h t)
    rw [he] at ht
    have hu : ConjugateArtin.Over ((b.val * slotAutomorphism h u).restrictScalars ℚ) u.val w :=
      compose_over (fixes b) (slotOver h u)
    have htu : t = u := Subtype.ext (hu.symm.unique ht.symm)
    subst u
    exact Prod.ext (Subtype.ext (mul_right_cancel he)) rfl
  intro s
  let e := source_over (s.restrictScalars ℚ) w
  let t : Fiber L v := ⟨_,(source_same (s:=s) _ e).trans h⟩
  have hm : s * (slotAutomorphism h t)⁻¹ ∈ D K w := compose_over e (slotOver h t).symm
  exact ⟨(⟨_,hm⟩,t),inv_mul_cancel_right s _⟩

instance fiber_finite (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (v : Place K) : Finite (Fiber L v) := by
  let h := below_top L v
  exact Finite.of_injective (fun t => fiberEquiv h (1,t))
    (fun _ _ e => congrArg Prod.snd ((fiberEquiv h).injective e))

lemma fiber_card (h : Reduction.below K w = v) :
    Nat.card (D K w) * Nat.card (Fiber L v) = finrank K L := by
  rw [← Nat.card_prod,Nat.card_congr (fiberEquiv h),Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]

def Spread (S : Finset (Place K)) (T : Finset (Place L)) : Prop :=
  ∀ w, w ∈ T ↔ Reduction.below K w ∈ S

lemma spread_exists (S : Finset (Place K)) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] : ∃ T : Finset (Place L), Spread S T := by
  have f : Set.Finite ((Reduction.below K : Place L → Place K) ⁻¹' S) :=
    S.finite_toSet.preimage' fun v _ => fiber_finite L v
  exact ⟨f.toFinset,fun w => f.mem_toFinset⟩

variable {S : Finset (Place K)} {T : Finset (Place L)}

def Spread.fiberEquiv (h : Spread S T) : ↥T ≃ Σ v : ↥S, Fiber L v.val where
  toFun w := ⟨⟨_,(h _).mp w.prop⟩,⟨w.val,rfl⟩⟩
  invFun a := ⟨a.2.val,(h _).mpr (a.2.prop.symm ▸ a.1.prop)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨v,hv⟩,⟨w,hw⟩⟩
    change Reduction.below K w = v at hw
    subst v
    rfl

lemma Spread.card (h : Spread S T) : T.card = ∑ v : ↥S, Nat.card (Fiber L v.val) := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr h.fiberEquiv,Nat.card_sigma]
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrField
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
variable {S : Finset (Place K)} {T : Finset (Place L)}
variable {v : Place K} {w t : Place L}

def inc (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    Kˣ →* Lˣ := Units.map (algebraMap K L).toMonoidHom

def op (s : L ≃ₐ[K] L) : Lˣ →* Lˣ := Units.map s.toMonoidHom

def nr (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    Lˣ →* Kˣ := Units.map (Algebra.norm K (S:=L))

lemma inc_inj : Function.Injective (inc K L) :=
  fun _ _ h => Units.ext ((algebraMap K L).injective (congrArg Units.val h))

lemma ord_inc (h : Reduction.below K w = v) (x : Kˣ) :
    ord w (inc K L x) = ord v x * multAt h := by
  have he : localization w (inc K L x) = LocalBase.lift h (localization v x) :=
    Units.ext (incl_global h x.val).symm
  rw [← lv_localization,he,lv_lift,lv_localization]

lemma ord_op {s : L ≃ₐ[K] L} (h : ConjugateArtin.Over (s.restrictScalars ℚ) t w) (x : Lˣ) :
    ord w (op s x) = ord t x := by
  have he : localization w (op s x) = shift h (localization t x) :=
    Units.ext (shift_global h x.val).symm
  rw [← lv_localization,he,lv_shift,lv_localization]

lemma Spread.mem_op (h : Spread S T) (s : L ≃ₐ[K] L) {x : Lˣ} (hx : x ∈ unitsAt T) :
    op s x ∈ unitsAt T := by
  intro w hw
  let e := source_over (s.restrictScalars ℚ) w
  change ord w (op s x) = 0
  rw [ord_op (s:=s) e]
  exact hx _ (fun ht => hw ((h _).mpr ((source_same (s:=s) _ e) ▸ (h _).mp ht)))

def Spread.action (h : Spread S T) (s : L ≃ₐ[K] L) : MulAut (unitsAt T) where
  toFun x := ⟨op s x.val,h.mem_op s x.prop⟩
  invFun x := ⟨op s.symm x.val,h.mem_op s.symm x.prop⟩
  left_inv x := Subtype.ext (Units.ext (s.symm_apply_apply x.val.val))
  right_inv x := Subtype.ext (Units.ext (s.apply_symm_apply x.val.val))
  map_mul' x y := Subtype.ext (map_mul (op s) x.val y.val)

lemma Spread.action_pow (h : Spread S T) (s : L ≃ₐ[K] L) (i : ℕ) (x : unitsAt T) :
    ((h.action s ^ i) x).val = op (s ^ i) x.val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',pow_succ',MulAut.mul_apply]
    exact congrArg (op s) ih

def Spread.embed (h : Spread S T) : unitsAt S →* unitsAt T :=
  ((inc K L).comp (unitsAt S).subtype).codRestrict (unitsAt T) (by
    intro x w hw
    change ord w (inc K L x.val) = 0
    rw [ord_inc (v:=Reduction.below K w) rfl,
      show ord (Reduction.below K w) x.val = 0 from x.prop _ (mt (h w).mpr hw),zero_mul])

lemma Spread.inj (h : Spread S T) : Function.Injective h.embed :=
  fun _ _ he => Subtype.ext (inc_inj (congrArg Subtype.val he))

def Unramified (S : Finset (Place K)) (L : Type u) [Field L] [NumberField L] [Algebra K L] : Prop :=
  ∀ v : Place K, v ∉ S → ∀ w : Place L, ∀ h : Reduction.below K w = v, multAt h = 1

lemma Spread.descend (h : Spread S T) (u : Unramified S L) {a : Kˣ}
    (ha : inc K L a ∈ unitsAt T) : a ∈ unitsAt S := by
  intro v hv
  obtain ⟨w,hw⟩ := places_onto K L v
  have he : ord w (inc K L a) = 0 :=
    ha w (fun hm => hv (hw ▸ (h w).mp hm))
  rwa [ord_inc hw,u v hv w hw,mul_one] at he

variable [IsGalois K L]

lemma inc_nr (x : Lˣ) : inc K L (nr K L x) = ∏ s : L ≃ₐ[K] L, op s x := by
  apply Units.ext
  change algebraMap K L (Algebra.norm K x.val) =
    (Units.coeHom L) (∏ s : L ≃ₐ[K] L, op s x)
  rw [Algebra.norm_eq_prod_automorphisms,map_prod]
  rfl

def Spread.norm (h : Spread S T) (u : Unramified S L) : unitsAt T →* unitsAt S :=
  ((nr K L).comp (unitsAt T).subtype).codRestrict (unitsAt S) (by
    intro x
    apply h.descend u
    rw [MonoidHom.comp_apply,inc_nr]
    exact Subgroup.prod_mem _ fun s _ => h.mem_op s x.prop)

lemma descend_fixed (x : Lˣ) (hx : ∀ s : L ≃ₐ[K] L, op s x = x) :
    ∃ a : Kˣ, inc K L a = x := by
  have h : x.val ∈ (⊥ : IntermediateField K L) := by
    rw [← InfiniteGalois.fixedField_bot,IntermediateField.mem_fixedField_iff]
    exact fun s _ => congrArg Units.val (hx s)
  obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp h
  refine ⟨Units.mk0 a ?_,Units.ext ha⟩
  rintro rfl
  exact x.ne_zero (ha.symm.trans (map_zero _))

lemma Spread.fixedPart (h : Spread S T) (u : Unramified S L) {σ : L ≃ₐ[K] L}
    (hs : orderOf σ = finrank K L) :
    (delta (h.action σ) 1).ker = h.embed.range := by
  ext x
  rw [delta_ker,pow_one]
  constructor
  · intro hx
    have he (s : L ≃ₐ[K] L) : op s x.val = x.val := by
      obtain ⟨i,hi⟩ := (enumerate hs (IsGalois.card_aut_eq_finrank K L).symm).surjective s
      change σ ^ i.val = s at hi
      rw [← hi,← h.action_pow]
      congr 1
      induction i.val with
      | zero => rfl
      | succ n ih => rw [pow_succ,MulAut.mul_apply,hx,ih]
    obtain ⟨a,ha⟩ := descend_fixed _ he
    exact ⟨⟨a,h.descend u (ha.symm ▸ x.prop)⟩,Subtype.ext ha⟩
  rintro ⟨a,rfl⟩
  exact Subtype.ext (Units.ext (σ.commutes a.val.val))

lemma Spread.formula (h : Spread S T) (u : Unramified S L) {σ : L ≃ₐ[K] L}
    (hs : orderOf σ = finrank K L) (x : unitsAt T) :
    h.embed (h.norm u x) = ∏ i ∈ Finset.range (finrank K L), (h.action σ ^ i) x := by
  apply Subtype.ext
  change inc K L (nr K L x.val) =
    (unitsAt T).subtype (∏ i ∈ Finset.range (finrank K L), (h.action σ ^ i) x)
  rw [inc_nr,map_prod,cyclic_prod hs (IsGalois.card_aut_eq_finrank K L).symm]
  exact Finset.prod_congr rfl fun i _ => (h.action_pow σ i x).symm
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrDescent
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
variable {S : Finset (Place K)} {T : Finset (Place L)}

lemma matching (c : Covers S) (d : Finset (Place K)) (z : Place K → ℤ)
    (hz : ∀ v, v ∉ d → z v = 0) :
    ∃ a : Kˣ, ∀ v, v ∉ S → ord v a = z v := by
  let t (v : Place K) := (panel v).uniformizer ^ z v
  let x := ∏ v ∈ d, slot v (t v)
  obtain ⟨a,ha⟩ := c x
  refine ⟨a,fun v hv => ?_⟩
  have he := ha v hv
  rw [val_div,sub_eq_zero] at he
  change values (Induction.diagonal K a) v = z v
  rw [← he]
  change lv v (localPart v (∏ w ∈ d,slot w (t w))) = _
  rw [map_prod,Finset.prod_eq_single v]
  · rw [local_here]
    unfold t
    rw [lv_zpow,lv_pi,mul_one]
  · intro w _ hw
    exact local_else (Ne.symm hw) _
  intro hv'
  rw [local_here,show t v = 1 by unfold t; rw [hz v hv',zpow_zero]]

variable [IsGalois K L] {σ : L ≃ₐ[K] L}

lemma Spread.symmetric (h : Spread S T) (hs : orderOf σ = finrank K L)
    {x : Lˣ} (hx : x / op σ x ∈ unitsAt T) (s : L ≃ₐ[K] L) :
    x / op s x ∈ unitsAt T := by
  obtain ⟨i,hi⟩ := (enumerate hs (IsGalois.card_aut_eq_finrank K L).symm).surjective s
  change σ ^ i.val = s at hi
  rw [← hi]
  induction i.val with
  | zero =>
    change x / x ∈ unitsAt T
    rw [div_self']
    exact (unitsAt _).one_mem
  | succ i ih =>
    have h₁ := (unitsAt T).mul_mem hx (h.mem_op σ ih)
    rw [map_div,div_mul_div_cancel] at h₁
    rw [pow_succ']
    exact h₁

lemma Spread.correction (h : Spread S T) (u : Unramified S L) (c : Covers S)
    (hs : orderOf σ = finrank K L) {x : Lˣ} (hx : x / op σ x ∈ unitsAt T) :
    ∃ a : Kˣ, x / inc K L a ∈ unitsAt T := by
  let d := (IdeleOrder.support (Induction.diagonal L x)).toFinset.image (Reduction.below K)
  let z (v : Place K) := ord (topOf L v) x
  have hz (v : Place K) (hv : v ∉ d) : z v = 0 := by
    by_contra he
    exact hv (Finset.mem_image.mpr ⟨topOf L v,
      (IdeleOrder.support (Induction.diagonal L x)).mem_toFinset.mpr he,below_top L v⟩)
  obtain ⟨a,ha⟩ := matching c d z hz
  refine ⟨a,fun w hw => ?_⟩
  let v := Reduction.below K w
  have hv : v ∉ S := mt (h w).mpr hw
  obtain ⟨s,he⟩ := transitivity (below_top L v : Reduction.below K (topOf L v) = Reduction.below K w)
  have he' : ord w (x / op s x) = 0 := h.symmetric hs hx s w hw
  rw [ord_div,ord_op he] at he'
  change ord w (x / inc K L a) = 0
  rw [ord_div,ord_inc (v:=v) rfl,u v hv _ rfl,mul_one,ha v hv]
  exact he'

lemma Spread.kernel (h : Spread S T) (u : Unramified S L) (c : Covers S)
    (hs : orderOf σ = finrank K L) : (h.norm u).ker = (delta (h.action σ) 1).range := by
  ext x
  rw [MonoidHom.mem_ker]
  constructor
  · intro hx
    have h₀ := h.formula u hs x
    rw [hx,map_one] at h₀
    have hz : ∏ i ∈ Finset.range (finrank K L), (σ ^ i) x.val.val = 1 := by
      let f := (Units.coeHom L).comp (unitsAt T).subtype
      rw [← show f 1 = 1 from map_one _]
      conv_rhs => rw [h₀,map_prod]
      exact Finset.prod_congr rfl fun i _ => congrArg Units.val (h.action_pow σ i x).symm
    obtain ⟨b,hb⟩ := cyclic_ninety hs Module.finrank_pos hz
    have hb' : b / op σ b = x.val := Units.ext (by
      rw [Units.val_div_eq_div_val]
      exact hb)
    obtain ⟨a,ha⟩ := h.correction u c hs (show b / op σ b ∈ unitsAt T by rw [hb']; exact x.prop)
    refine ⟨⟨_,ha⟩,?_⟩
    apply Subtype.ext
    change b / inc K L a / ((h.action σ ^ 1) ⟨_,ha⟩).val = x.val
    rw [h.action_pow,pow_one]
    change b / inc K L a / op σ (b / inc K L a) = _
    rw [map_div,show op σ (inc K L a) = inc K L a from Units.ext (σ.commutes a.val),
      div_div_div_cancel_right,hb']
  rintro ⟨y,rfl⟩
  change h.norm u (y / (h.action σ ^ 1) y) = 1
  rw [pow_one,map_div,div_eq_one]
  exact Subtype.ext (Units.ext (Algebra.norm_eq_of_algEquiv σ y.val.val).symm)

def Spread.cyclic (h : Spread S T) (u : Unramified S L) (c : Covers S)
    (hs : orderOf σ = finrank K L) : Action (unitsAt S) (unitsAt T) (finrank K L) where
  s := h.action σ
  embed := h.embed
  norm := h.norm u
  inj := h.inj
  period := by
    ext x
    have e : σ ^ finrank K L = 1 := hs ▸ pow_orderOf_eq_one σ
    rw [h.action_pow,e]
    rfl
  fixedPart := h.fixedPart u hs
  kernel := h.kernel u c hs
  formula := h.formula u hs
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrIdeles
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
variable {S : Finset (Place K)} {T : Finset (Place L)}
variable {v : Place K} {w t : Place L}

def supported (S : Finset (Place K)) : Subgroup (fullGroup K) where
  carrier := {x | ∀ v, v ∉ S → values x.1 v = 0}
  one_mem' := fun v _ => val_one v
  mul_mem' := by
    intro x y hx hy v hv
    exact (val_mul v x.1 y.1).trans (by rw [hx v hv,hy v hv,add_zero])
  inv_mem' := by
    intro x hx v hv
    change values (x.1)⁻¹ v = 0
    rw [← one_div,val_div,val_one,hx v hv,sub_zero]

def projectS (S : Finset (Place K)) : supported S →* classes K :=
  (project K).comp (supported S).subtype

lemma surjective_projectS (c : Covers S) : Function.Surjective (projectS S) := by
  intro a
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (Infinity.principal K).range a
  obtain ⟨x,hx⟩ := c b.1
  refine ⟨⟨b / Infinity.principal K x,hx⟩,?_⟩
  change project K (b / Infinity.principal K x) = project K b
  rw [map_div,project_principal,div_one]

lemma principal_iff (x : Kˣ) : Infinity.principal K x ∈ supported S ↔ x ∈ unitsAt S := Iff.rfl

variable [IsGalois K L]

lemma norm_principal (x : Lˣ) : normFull K (Infinity.principal L x) = Infinity.principal K (nr K L x) := by
  apply extend_injective (L:=L)
  rw [normFull_spec,extend_diagonal]
  change productFull K (Infinity.principal L x) = Infinity.principal L (inc K L (nr K L x))
  rw [inc_nr,map_prod]
  exact Finset.prod_congr rfl fun s _ => conjugate_diagonal _ _

lemma norm_local_part (h : Reduction.below K w = v) (x : Ideles L) :
    localPart v (normFinite K x) ∈ (localNorm h).range := by
  letI := Fintype.ofFinite (Fiber L v)
  let y (t : Fiber L v) := shift (slotOver h t) (localPart t.val x)
  refine ⟨∏ t, y t,lift_injective h ?_⟩
  rw [LocalBase.norm_formula,norm_part]
  let f (s : L ≃ₐ[K] L) := localPart w (move (s.restrictScalars ℚ) x)
  have e : ∏ s, f s = ∏ a : D K w × Fiber L v, f (fiberEquiv h a) :=
    (Fintype.prod_equiv (fiberEquiv h) _ _ (fun _ => rfl)).symm
  change _ = ∏ s, f s
  rw [e,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro s _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro t _
  have he : ConjugateArtin.Over ((fiberEquiv h (s,t)).restrictScalars ℚ) t.val w :=
    compose_over (fixes s) (slotOver h t)
  unfold f
  rw [move_part he]
  exact Units.ext (comp_shift (fixes s) (slotOver h t) (localPart t.val x).val).symm

lemma Spread.norm_supported (h : Spread S T) (u : Unramified S L)
    {x : fullGroup L} (hx : x ∈ supported T) : normFull K x ∈ supported S := by
  intro v hv
  obtain ⟨w,hw⟩ := places_onto K L v
  have he := lv_lift hw (localPart v (normFinite K x.1))
  rw [u v hv w hw,mul_one,norm_part,lv_prod] at he
  change lv v (localPart v (normFinite K x.1)) = 0
  rw [← he]
  apply Finset.sum_eq_zero
  intro s _
  let e := source_over (s.restrictScalars ℚ) w
  rw [move_part e,lv_shift]
  exact hx _ (fun ht => hv (((source_same (s:=s) _ e).trans hw) ▸ (h _).mp ht))

lemma Spread.lift_class (h : Spread S T) (u : Unramified S L) (c : Covers T)
    {x : fullGroup K} (hx : x ∈ supported S) (hn : project K x ∈ classNorm K L) :
    ∃ y : fullGroup L, ∃ a : unitsAt S, x = normFull K y * Infinity.principal K a.val := by
  rw [← normClass_range] at hn
  obtain ⟨b,hb⟩ := hn
  obtain ⟨y,rfl⟩ := surjective_projectS c b
  change project K (normFull K y.val) = project K x at hb
  obtain ⟨a,ha⟩ := (QuotientGroup.eq (s:=(Infinity.principal K).range)
    (a:=normFull K y.val) (b:=x)).mp hb
  have hu : a ∈ unitsAt S := by
    rw [← principal_iff,ha]
    exact (supported S).mul_mem ((supported S).inv_mem (h.norm_supported u y.prop)) hx
  exact ⟨y.val,⟨a,hu⟩,by rw [ha,mul_inv_cancel_left]⟩
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrCRT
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


open ArtinIndex
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
open SinglePlace.Induction.GlobalArtin.RationalModulus
open SinglePlace.BaseChange.Conjugation
open NumberField
open LocalBase
namespace CyclicBound
variable {v : Place K} {m n : ℕ} {S : Finset (Place K)}

lemma lift_multiple {a : O v} (ha : a ≠ 0) : ∃ n : ℕ, 0 < n ∧ a ∣ (n : O v) := by
  obtain ⟨q,hq⟩ := IsDiscreteValuationRing.exists_irreducible (O v)
  obtain ⟨k,hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (mt (Ideal.span_singleton_eq_bot (x:=a)).mp ha) hq
  rw [← Ideal.span_singleton_pow,← hq.maximalIdeal_eq] at hk
  refine ⟨Primes.below v ^ k,pow_pos (RationalSet.prime v).pos _,?_⟩
  rw [Nat.cast_pow,← Ideal.mem_span_singleton,hk]
  exact Ideal.pow_mem_pow (show (Primes.below v : O v) ∈ maximalIdeal (O v) from not_unit v) _

lemma common_multiple (a : ∀ v : ↥S, O v.val) (ha : ∀ v, a v ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ v, a v ∣ (n : O v.val) := by
  choose b hb h using fun v => lift_multiple (ha v)
  refine ⟨∏ v, b v,Finset.prod_pos (fun v _ => hb v),fun v => ?_⟩
  exact (h v).trans (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem b (Finset.mem_univ v)))

lemma make_positive (a : 𝓞 K) (hn : 0 < n) :
    ∃ b : 𝓞 K, (∀ j : K →+* ℝ, 0 < j b.val) ∧ ((n:𝓞 K) ∣ b-a) := by
  letI := Fintype.ofFinite (K →+* ℝ)
  choose m hm using fun j : K →+* ℝ => exists_nat_gt (-j a.val)
  let k := Finset.univ.sup m
  refine ⟨a + (n:𝓞 K) * k,fun j => ?_,by rw [add_sub_cancel_left]; exact dvd_mul_right _ _⟩
  have h₁ : m j ≤ n*k :=
    (Finset.le_sup (f:=m) (Finset.mem_univ j)).trans (Nat.le_mul_of_pos_left k hn)
  have h₂ := (hm j).trans_le (show (m j : ℝ) ≤ ((n*k:ℕ):ℝ) by exact_mod_cast h₁)
  change 0 < j (algebraMap (𝓞 K) K (a + (n:𝓞 K) * k))
  simp only [map_add,map_mul,map_natCast]
  rw [Nat.cast_mul] at h₂
  rw [add_comm]
  exact neg_lt_iff_pos_add.mp h₂

lemma positive_approx (x a : ∀ v : ↥S, O v.val) (ha : ∀ v, a v ≠ 0) :
    ∃ b : 𝓞 K, (∀ j : K →+* ℝ, 0 < j b.val) ∧
      ∀ v, a v ∣ PlaceRing.incl v.val.val b - x v := by
  obtain ⟨n,hn,h⟩ := common_multiple a ha
  obtain ⟨c,hc⟩ := UnitCount.chinese S hn x
  obtain ⟨b,hb,hd⟩ := make_positive c hn
  refine ⟨b,hb,fun v => (h v).trans ?_⟩
  have hm := map_dvd (PlaceRing.incl v.val.val) hd
  rw [map_natCast,map_sub] at hm
  have hc' := (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hc v)))
  have ht := dvd_add hm hc'
  rwa [sub_add_sub_cancel] at ht

lemma almost_unit {a b : O v} (h : a * (m : O v) * (Primes.below v : O v) ∣ b - a) :
    ∃ u : (O v)ˣ, b = a * u.val ∧ (m : O v) ∣ u.val - 1 := by
  obtain ⟨z,hz⟩ := h
  let y := (m : O v) * (Primes.below v : O v) * z
  have hy : ¬ IsUnit y := by
    intro h'
    exact not_unit v (isUnit_of_dvd_unit
      ((dvd_mul_left _ (m : O v)).trans (dvd_mul_right _ _)) h')
  have hu := isUnit_one_sub_self_of_mem_nonunits (-y) (by
    rw [mem_nonunits_iff,IsUnit.neg_iff]; exact hy)
  rw [sub_neg_eq_add] at hu
  refine ⟨hu.unit,?_,?_⟩
  · change b = a * (1+y)
    rw [sub_eq_iff_eq_add.mp hz]
    unfold y
    ring
  change (m:O v) ∣ 1 + y - 1
  rw [add_sub_cancel_left]
  exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrRadical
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
variable {n p : ℕ} {ζ : K} {v : Place K} {a b : Kˣ} {S : Finset (Place K)}
open Radical

lemma order_prime {G F : Type*} [Group G] [Field F] {q : G →* Fˣ}
    (hp : p.Prime) (h : ∀ g, q g ^ p = 1) (hq : q ≠ 1) : Nat.card q.range = p := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have he : q.range ≤ rootsOfUnity p F := by rintro _ ⟨x,rfl⟩; exact h x
  haveI : Finite q.range := Finite.of_injective _ (Subgroup.inclusion_injective he)
  have hu : Nat.card q.range ≤ p := by
    apply (Subgroup.card_le_of_le he).trans
    rw [Nat.card_eq_fintype_card]
    exact card_rootsOfUnity F p
  obtain ⟨x,hx⟩ := not_forall.mp (mt (fun h : ∀ x, q x = (1 : G →* Fˣ) x => MonoidHom.ext h) hq)
  have ho : orderOf (q x) = p := orderOf_eq_prime (h x) hx
  have hs : Subgroup.zpowers (q x) ≤ q.range := Subgroup.zpowers_le.mpr ⟨x,rfl⟩
  exact le_antisymm hu (by rw [←ho,←Nat.card_zpowers];exact Subgroup.card_le_of_le hs)

def kummerChar (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (a : Kˣ) :=
  Radical.character hn hζ (Radical.root hn a)

lemma kummer_lc (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (a : Kˣ) :
    IsLocallyConstant (kummerChar hn hζ a) := Radical.locally hn hζ _

lemma kummer_pow (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (a : Kˣ) (g : GK K) :
    kummerChar hn hζ a g ^ n = 1 := Radical.value_power _ _

lemma kummer_unramified (P : LocalSymbols.{u}) (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (ha : SUnit S a) (hc : Coprime S n) (hv : v ∉ S) (u : (O v)ˣ) :
    localValue P (kummer_lc hn hζ a) v (unitsInto (O v) u) = 1 := by
  obtain ⟨z,hz⟩ := (localPart_zero _ _).mp (ha v hv)
  rw [local_principal] at hz
  obtain ⟨τ,hτ,hp⟩ := ((P.localMap (O v)).image ((P.localMap (O v)).art (unitsInto (O v) u))).mp
    ⟨u,rfl⟩
  rw [evaluate_chart _ (chart v).2 hp]
  exact Radical.local_action hn (chart v).2 (Radical.root hn a) (hc _ hv) ⟨z,congrArg Units.val hz⟩ τ hτ

lemma pair_locals (P : LocalSymbols.{u}) (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (h : ∃ t : Locals v, t ^ n = localization v (a/b)) (x : Locals v) :
    localValue P (kummer_lc hn hζ a) v x = localValue P (kummer_lc hn hζ b) v x := by
  obtain ⟨τ,hτ⟩ := Global.projection_onto _ ((P.localMap (O v)).art x)
  rw [evaluate_chart _ (chart v).2 hτ,evaluate_chart _ (chart v).2 hτ]
  exact Radical.local_pair hn hζ (chart v).2 (Radical.root hn a) (Radical.root hn b) h τ

lemma kummer_local_zero (P : LocalSymbols.{u}) (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (h : ∃ t : Locals v, t ^ n = localization v a) (x : Locals v) :
    localValue P (kummer_lc hn hζ a) v x = 1 := by
  obtain ⟨τ,hτ⟩ := Global.projection_onto _ ((P.localMap (O v)).art x)
  rw [evaluate_chart _ (chart v).2 hτ]
  apply Units.ext
  change actOn ((chart v).2.ρ τ) (Radical.root hn a).z / (Radical.root hn a).z = 1
  rw [Radical.local_power hn hζ (chart v).2 _ h τ,div_self (Radical.root hn a).nz]

lemma kummer_zero (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (h : kummerChar hn hζ a = 1) : ∃ t : Kˣ, t ^ n = a := by
  let y : Radical.Root n (1 : Kˣ) := ⟨1,one_ne_zero,by rw [one_pow,Units.val_one,map_one]⟩
  have he : kummerChar hn hζ a = Radical.character hn hζ y := by
    rw [h]
    exact MonoidHom.ext fun x => Units.ext (show (1 : AlgebraicClosure K) = actOn x 1 / 1 by
      rw [map_one,div_one])
  simpa only [div_one] using Radical.separate hn hζ (Radical.root hn a) y he
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end
