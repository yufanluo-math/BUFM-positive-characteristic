import CoreBatch16159
import CoreBatch16104
import CoreBatch10412
import CoreBatch10306
import CoreBatch00154


-- RedIHrCompat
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
variable {H : Type u} [CommGroup H] {q : GK K →* H} {r : classes L →* H}
variable [IsGalois K L]

lemma norm_zero (d : EveryField.{u}) (hq : IsLocallyConstant q) (V : FieldView K L)
    (hr : IsLocallyConstant r) (hm : Matches d.theorems.fields.allFields r (q.comp V.emb))
    (t : Ideles L) : restrictFinite r t = ideleSymbol d.theorems.fields.allFields hq (normFinite K t) := by
  let P := d.theorems.fields.allFields
  let f := (restrictFinite r) / ((ideleSymbol P hq).comp (normFinite K (L:=L)))
  have hf : IsLocallyConstant f := (localFinite hr).div ((symbol_lc P hq).comp_continuous
    normFinite_continuous)
  have he (w : Place L) (x : Locals w) : slot w x ∈ f.ker := by
    change r (placeClass w x) / ideleSymbol P hq (normFinite K (slot w x)) = 1
    have hw : Reduction.below K w = Reduction.below K w := rfl
    rw [div_eq_one,norm_slot hw,symbol_slot,
      (matches_evaluate (hq.comp_continuous V.continuous) (q:=q.comp V.emb)).mp hm,
      restrict_value d hq V hw]
  have ht := SinglePlace.Induction.GlobalArtin.RationalModulus.generated
    f.ker (hf.isClosed_fiber 1) he t
  exact div_eq_one.mp ht

lemma corrected (d : EveryField.{u}) (hp : (finrank K L).Prime) (z : classes L)
    (hz : normClass K L z = 1) : ∃ y : fullGroup L, project L y = z ∧
    y.2 ∈ positives L ∧ normFull K y = 1 := by
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (Infinity.principal L).range z
  obtain ⟨b,hb⟩ := cancel_signs w.2
  let t := Infinity.principal L b * w
  have ht : project L t = project L w := by
    unfold t
    rw [map_mul,project_principal]
    exact one_mul (project L w)
  have hn : project K (normFull K t) = 1 := by rw [← normClass_project,ht]; exact hz
  have hm : normFull K t ∈ (Infinity.principal K).range := (QuotientGroup.eq_one_iff _).mp hn
  obtain ⟨x,hx⟩ := hm
  obtain ⟨a,ha,he⟩ := hasse_positive d hp x t hx.symm hb
  refine ⟨t / Infinity.principal L a,?_,(positives L).div_mem hb he,?_⟩
  · rw [map_div,project_principal,div_one,ht]
    rfl
  rw [map_div,norm_principal,ha,hx,div_self']

lemma norm_kernel (d : EveryField.{u}) (hp : (finrank K L).Prime)
    (hq : IsLocallyConstant q) (V : FieldView K L) (hr : IsLocallyConstant r)
    (hm : Matches d.theorems.fields.allFields r (q.comp V.emb)) :
    (normClass K L).ker ≤ r.ker := by
  intro z hz
  obtain ⟨y,rfl,hy,hn⟩ := corrected d hp z hz
  have h₀ : r (project L (1,y.2)) = 1 :=
    at_positive (f:=r.comp (project L)) (hr.comp_continuous (project_cont L)) hy
  have h₁ : restrictFinite r y.1 = 1 := by
    rw [norm_zero d hq V hr hm,show normFinite K y.1 = 1 from congrArg Prod.fst hn,map_one]
  have e : y = finitePart L y.1 * (1,y.2) := Prod.ext (mul_one _).symm (one_mul _).symm
  rw [MonoidHom.mem_ker,e,map_mul,map_mul,h₀,mul_one]
  exact h₁
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrStep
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
variable {G : Type u} [CommGroup G] {q : GK K →* G}

lemma first_prime (hq : IsLocallyConstant q) (hn : q ≠ 1) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L)
      (V : FieldView K L), q.ker ≤ V.emb.range ∧ (finrank K L).Prime := by
  haveI := finite_image hq
  have h : (⊥ : Subgroup q.range) ≠ ⊤ := by
    intro ht
    apply hn
    apply MonoidHom.ext
    intro g
    have he : q.rangeRestrict g ∈ (⊥ : Subgroup q.range) := ht.symm ▸ Subgroup.mem_top _
    exact congrArg Subtype.val (Subgroup.mem_bot.mp he)
  obtain ⟨M,_,hp⟩ := prime_quotient _ h
  let π := QuotientGroup.mk' M
  let a := π.comp q.rangeRestrict
  have ha : IsLocallyConstant a := (restrict_image hq).comp π
  obtain ⟨E,i,j,m,n,V,he,hd,_⟩ := character_field ha
  have ht : Function.Surjective a := (QuotientGroup.mk'_surjective M).comp q.rangeRestrict_surjective
  refine ⟨E,i,j,m,n,V,?_,?_⟩
  · rw [he]
    intro g hg
    change π (q.rangeRestrict g) = 1
    rw [show q.rangeRestrict g = 1 from Subtype.ext hg,map_one]
  rw [hd,onto_range ht]
  exact hp

variable [IsGalois K L] {M : Type u} [Field M] [NumberField M] [Algebra L M] [IsGalois L M]

lemma embed_tower [Algebra K M] [IsScalarTower K L M] (V : FieldView K L)
    (Y : FieldView L M) (he : q.ker ≤ V.emb.range) (hy : Y.emb.range = (q.comp V.emb).ker) :
    ∃ Z : FieldView K M, Z.emb.range = q.ker := by
  obtain ⟨Z,hz⟩ := compositeView V Y
  refine ⟨Z,?_⟩
  rw [hz,MonoidHom.range_comp,hy]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact hx
  intro g hg
  obtain ⟨x,rfl⟩ := he hg
  exact ⟨x,hg,rfl⟩

lemma next_layer (V : FieldView K L) (Y : FieldView L M) (he : q.ker ≤ V.emb.range)
    (hy : Y.emb.range = (q.comp V.emb).ker) :
    ∃ (_ : Algebra K M) (_ : IsScalarTower K L M) (_ : IsGalois K M) (Z : FieldView K M),
      Z.emb.range = q.ker ∧ commutative K M := by
  letI : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨Z,hz⟩ := embed_tower V Y he hy
  haveI := galois (χ:=q) (Z:=Z) hz
  obtain ⟨f,hf,_⟩ := Global.faithful (χ:=q) (Z:=Z) hz
  refine ⟨inferInstance,inferInstance,inferInstance,Z,hz,fun s t => hf ?_⟩
  rw [map_mul,map_mul,mul_comm]

lemma smaller [Algebra K M] [IsScalarTower K L M] [IsGalois K M] (hp : (finrank K L).Prime)
    (V : FieldView K L) (Y : FieldView L M) (Z : FieldView K M)
    (hy : Y.emb.range = (q.comp V.emb).ker) (hz : Z.emb.range = q.ker) :
    Nat.card (q.comp V.emb).range < Nat.card q.range := by
  rw [← full_degree Y hy,← full_degree Z hz,← Module.finrank_mul_finrank K L M]
  simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (show 0 < finrank L M from Module.finrank_pos)
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrCyclic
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
variable [IsGalois K L] {M : Type u} [Field M] [NumberField M] [Algebra L M] [IsGalois L M]
    [Algebra K M] [IsScalarTower K L M] [IsGalois K M]

lemma norm_index_step (d : EveryField.{u}) (hq : IsLocallyConstant q)
    (V : FieldView K L) (Y : FieldView L M)
    (hy : Y.emb.range = (q.comp V.emb).ker) (hc : commutative K M)
    (hp : (finrank K L).Prime) (h : Realized d.theorems.fields.allFields (q.comp V.emb)) :
    (classNorm K M).index = finrank K M := by
  obtain ⟨r,hr,hm⟩ := h
  have hn := norm_kernel d hp hq V hr hm
  have h₁ := hm.contains d.theorems.fields.test.norm Y hr hy.le
  have h₂ := hm.ranges d (prime_split d) hr (hq.comp_continuous V.continuous)
  apply Nat.dvd_antisymm ((prime_bound d).all hc)
  rw [classNorm_tower (L:=L)]
  have h₃ := Subgroup.index_dvd_of_le (Subgroup.map_mono (f:=normClass K L) h₁)
  rw [Subgroup.index_map,sup_of_le_left hn,Subgroup.index_ker,h₂,normClass_range,
    equality d hp,← full_degree Y hy,mul_comm,Module.finrank_mul_finrank] at h₃
  exact h₃

lemma at_index (d : EveryField.{u}) (D : Supply d K H)
    (hq : IsLocallyConstant q) [IsCyclic q.range] (V : FieldView K L)
    (he : V.emb.range = q.ker) (hc : commutative K L)
    (hi : (classNorm K L).index = finrank K L) :
    Realized d.theorems.fields.allFields q := by
  obtain ⟨A,i,r,e⟩ := normed_exists d hc
  apply normalize D hq e.lc (normed_weak d hq V he hc e)
  rw [← Subgroup.index_ker,e.ker,hi,full_degree V he]

variable {F : Type u} [Field F]

def AllSupplies (d : EveryField.{u}) (F : Type u) [Field F] : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K], Supply d K Fˣ

theorem cyclic_realized (d : EveryField.{u}) (D : AllSupplies d F)
    {a : GK K →* Fˣ} (ha : IsLocallyConstant a) : Realized d.theorems.fields.allFields a := by
  suffices ∀ n : ℕ, Nat.card a.range ≤ n → Realized d.theorems.fields.allFields a from this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing K with
  | h n ih =>
    intro hn
    by_cases h : a = 1
    · subst a
      exact ⟨1,(IsLocallyConstant.iff_eventually_eq _).mpr fun _ =>
        Eventually.of_forall fun _ => rfl,fun _ _ _ _ => rfl⟩
    haveI := finite_image ha
    obtain ⟨E,i,j,k,l,V,he,hp⟩ := first_prime ha h
    have hb : IsLocallyConstant (a.comp V.emb) := ha.comp_continuous V.continuous
    obtain ⟨U,jU,kU,lU,mU,Y,hy,_,_⟩ := character_field hb
    obtain ⟨iU,sU,gU,Z,hz,hc⟩ := next_layer V Y he hy
    have hs := (smaller hp V Y Z hy hz).trans_le hn
    have hstep := ih _ hs hb le_rfl
    exact at_index d (D K) ha Z hz hc (norm_index_step d ha V Y hy hc hp hstep)


end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrAbelian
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
variable {G H : Type u} [CommGroup G] [CommGroup H] {q : GK K →* G}

lemma map_symbol (P : LocalSymbols.{u}) (hq : IsLocallyConstant q) (f : G →* H) (t : Ideles K) :
    f (ideleSymbol P hq t) =
    ideleSymbol P (q:=f.comp q) (hq.comp f) t := by
  change f (∏ᶠ v, localValue P hq v (localPart v t)) =
    ∏ᶠ v, localValue P (q:=f.comp q) (hq.comp f) v (localPart v t)
  rw [f.map_finprod (finite_evaluations P hq t)]
  apply finprod_congr
  intro v
  obtain ⟨a,ha⟩ := Global.projection_onto _ (P.contribution v (localPart v t))
  rw [evaluate_apply _ ha,evaluate_apply _ ha]
  rfl

lemma Realized.narrow (h : Realized P q) (hq : IsLocallyConstant q) (t : Ideles K)
    (ht : t ∈ GlobalArtin.narrow K) : ideleSymbol P hq t = 1 := by
  obtain ⟨r,hr,hm⟩ := h
  let f := ideleSymbol P hq / restrictFinite r
  have hf : IsLocallyConstant f := (symbol_lc P hq).div (localFinite hr)
  have he (v : Place K) (x : Locals v) : slot v x ∈ f.ker := by
    change ideleSymbol P hq (slot v x) / r (placeClass v x) = 1
    rw [symbol_slot,div_eq_one]
    exact ((matches_evaluate hq).mp hm v x).symm
  have hz := SinglePlace.Induction.GlobalArtin.RationalModulus.generated
    f.ker (hf.isClosed_fiber 1) he t
  exact (div_eq_one.mp (show ideleSymbol P hq t / restrictFinite r t = 1 from hz)).trans
    (narrow_trivial hr ht)

variable {F : Type u} [Field F] [CharZero F] [IsAlgClosed F]

theorem positive_of_supply (d : EveryField.{u}) (D : AllSupplies d F) :
    PositiveIdentity d.theorems.fields.allFields := by
  intro K i j H h f q hq x hx
  rw [← symbol_principal]
  by_contra hn
  letI : NeZero (Monoid.exponent H : F) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨φ,hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity H F hn
  apply hφ
  rw [map_symbol]
  exact (cyclic_realized d D (a:=φ.comp q) (hq.comp φ)).narrow _ _ ⟨x,hx,rfl⟩

theorem arithmetic_of_supply (d : EveryField.{u}) (D : AllSupplies d F) : ArithmeticSymbols.{u} :=
  (iff_arithmetic d).mp
    (PositiveIdentity.full d (prime_bound d) (prime_split d) (positive_of_supply d D))


end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrAut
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
variable {n : ℕ} [NeZero n] {z : AlgebraicClosure K}

abbrev ResidueUnits.{v} (n : ℕ) := ULift.{v} (ZMod n)ˣ

def residueCyclo (h : IsPrimitiveRoot z n) : GK K →* ResidueUnits.{u} n :=
  MulEquiv.ulift.symm.toMonoidHom.comp (h.autToPow K)

lemma residue_spec (h : IsPrimitiveRoot z n) (g : GK K) :
    z ^ (residueCyclo h g).down.val.val = actOn g z := h.autToPow_spec K g

lemma residue_number (h : IsPrimitiveRoot z n) (g : GK K) (m : ℕ) (he : actOn g z = z^m) :
    (residueCyclo h g).down.val = m := by
  apply ZMod.val_injective
  apply h.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [residue_spec,he,ZMod.val_natCast]
  exact (show z ^ (m % n) = z ^ m by
    conv_rhs => rw [← Nat.mod_add_div m n,pow_add,pow_mul,h.pow_eq_one,one_pow,mul_one]).symm

lemma residue_fixed (h : IsPrimitiveRoot z n) (g : GK K) (he : residueCyclo h g = 1) :
    actOn g z = z := by
  rw [← residue_spec h g,he]
  change z ^ (1 : ZMod n).val = z
  rw [ZMod.val_one_eq_one_mod]
  conv_rhs => rw [← pow_one z,← Nat.mod_add_div 1 n,pow_add,pow_mul,h.pow_eq_one,one_pow,mul_one]

lemma residue_lc (h : IsPrimitiveRoot z n) : IsLocallyConstant (residueCyclo h) := by
  obtain ⟨q,hq,hf⟩ := Single.cyclo_character K n
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [hq.eventually_eq g] with a ha
  have he : q (a/g) = 1 := by rw [map_div,ha,div_self']
  have ht := residue_number h (a/g) 1 ((hf z h _ he).trans (pow_one _).symm)
  rw [Nat.cast_one] at ht
  apply div_eq_one.mp
  rw [← map_div]
  exact ULift.ext _ _ (Units.ext ht)
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrCycloLocal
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
variable {n : ℕ} [NeZero n] {z : AlgebraicClosure K} {v : Place K}

lemma geometric_power {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    (σ : R →+* R) (y : R) (m : ℕ) (hn : IsUnit (n : R))
    (hy : y ^ n = 1) (he : residue R (σ y) = (residue R y)^m) : σ y = y ^ m := by
  have hu : IsUnit y := (isUnit_pow_iff (NeZero.ne n)).mp (hy.symm ▸ isUnit_one)
  apply Radical.geometric hn (hu.pow m) (he.trans (map_pow _ _ _).symm)
  rw [← map_pow,hy,map_one,pow_right_comm y m,hy,one_pow]

lemma residue_acts (h : IsPrimitiveRoot z n) (hv : IsUnit (n : O v))
    (σ : LocalGroup (O v)) (m : ℕ) (hσ : ResiduePower (O v) σ m) :
    actOn ((chart v).2.ρ σ) z = z ^ m := by
  let C := (chart v).2
  have hz : C.i z ^ n = algebraMap (O v) (Ω v) 1 := by
    rw [← map_pow,h.pow_eq_one,map_one,map_one]
  have hi : IsIntegral (O v) (C.i z) := IsIntegral.of_pow (NeZero.pos n)
    (hz.symm ▸ isIntegral_algebraMap)
  let y : ValRing (O v) := ⟨C.i z,hi⟩
  have hy : y ^ n = 1 := Subtype.ext (hz.trans (map_one _))
  have ha : integralAction σ y = y ^ m := by
    apply geometric_power (integralAction σ) y m _ hy (hσ y)
    rw [← map_natCast (algebraMap (O v) (ValRing (O v)))]
    exact hv.map _
  apply C.i.injective
  rw [← C.ρ_apply,map_pow]
  exact congrArg Subtype.val ha

lemma digit_units (P : LocalSymbols.{u}) (h : IsPrimitiveRoot z n) (hv : IsUnit (n : O v))
    (a : (O v)ˣ) : localValue P (residue_lc h) v (unitsInto (O v) a) = 1 := by
  obtain ⟨σ,hσ,he⟩ := ((P.localMap (O v)).image _).mp
    (show (P.localMap (O v)).art (unitsInto (O v) a) ∈
      ((P.localMap (O v)).art.comp (unitsInto (O v))).range from ⟨a,rfl⟩)
  rw [evaluate_chart _ (chart v).2 he]
  have ht := residue_number h _ 1 (residue_acts h hv σ _ hσ)
  rw [Nat.cast_one] at ht
  exact ULift.ext _ _ (Units.ext ht)

lemma digit_uniformizer (P : LocalSymbols.{u}) (h : IsPrimitiveRoot z n) (hv : IsUnit (n : O v))
    (x : Locals v) (hx : lv v x = 1) :
    ((localValue P (residue_lc h) v x)⁻¹).down.val = Primes.norm v := by
  have hu := factors (localValue P (residue_lc h) v) (digit_units P h hv) x
  rw [hx,zpow_one] at hu
  obtain ⟨σ,hσ,he⟩ := LocalSymbols.Comparison.lift (P.localMap (O v)) (π_irreducible v)
  have he' : NormSymbol.projection _ σ = (P.localMap (O v)).art (panel v).uniformizer⁻¹ := by
    rw [map_inv];exact he
  have ht := evaluate_chart (residue_lc h) (chart v).2 he'
  rw [map_inv] at ht
  rw [hu,ht]
  rw [show Nat.card (ResidueField (O v)) = Primes.norm v from
    Nat.card_congr (residue_at v).toEquiv] at hσ
  exact residue_number h _ _ (residue_acts h hv σ _ hσ)
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrValue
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
variable {F : Type u} [Field F] {G H : Type u} [CommGroup G] [CommGroup H]
variable {A : Type*} [CommGroup A] {p : ℕ} [Fact p.Prime] {z : AlgebraicClosure K}
    {v : Place K}

lemma unit_away (hv : Primes.below v ≠ p) : IsUnit (p : O v) := by
  have e := Split.incl_mem v 1 (p : 𝓞 K)
  rw [pow_one,pow_one,map_natCast] at e
  exact Classical.byContradiction fun hn => Primes.below_ne.mp hv (e.mp hn)

lemma value_away (P : LocalSymbols.{u}) (h : IsPrimitiveRoot z p)
    (hv : Primes.below v ≠ p) (x : Locals v) (hx : lv v x = 1) :
    ((localValue P (residue_lc h) v x).down⁻¹).val = Primes.norm v :=
  digit_uniformizer P h (unit_away hv) x hx

def post (h : IsPrimitiveRoot z p) (u : (ZMod p)ˣ →* Fˣ) : GK K →* Fˣ :=
  u.comp (MulEquiv.ulift.toMonoidHom.comp (residueCyclo h))

lemma post_lc (h : IsPrimitiveRoot z p) (u : (ZMod p)ˣ →* Fˣ) :
    IsLocallyConstant (post h u) := (residue_lc h).comp (fun a => u a.down)

lemma post_full {m : GK K →* G} {h : IsPrimitiveRoot z p} (u : (ZMod p)ˣ →* Fˣ)
    (e : FullOnKernel m (residueCyclo h)) : FullOnKernel m (post h u) := by
  rintro _ ⟨g,rfl⟩
  obtain ⟨a,ha,he⟩ := e _ ⟨g,rfl⟩
  exact ⟨a,ha,congrArg (fun y => u y.down) he⟩

lemma linked_uniformizers (P : LocalSymbols.{u}) {s : classes K →* G} {q : GK K →* G}
    (hs : IsLocallyConstant s) (hq : IsLocallyConstant q)
    (he : ∀ᶠ v in cofinite, ∀ x : Locals v, lv v x = 1 →
      s (placeClass v x) = localValue P hq v x) : Linked P s q := by
  filter_upwards [he] with v hv
  have h : rAt s v = localValue P hq v := uniformizer_test _ _ hv
  intro x g hg
  exact (DFunLike.congr_fun h x).trans (evaluate_apply _ hg)

lemma post_slot (P : LocalSymbols.{u}) (h : IsPrimitiveRoot z p) (u : (ZMod p)ˣ →* Fˣ)
    (v : Place K) (x : Locals v) :
    localValue P (post_lc h u) v x = u (localValue P (residue_lc h) v x).down := by
  obtain ⟨g,hg⟩ := Global.projection_onto _ (P.contribution v x)
  rw [evaluate_apply _ hg,evaluate_apply _ hg]
  rfl

lemma elsewhere (K : Type u) [Field K] [NumberField K] (p : ℕ) :
    ∀ᶠ v : Place K in cofinite, Primes.below v ≠ p :=
  (RationalSet.finite K (Set.finite_singleton p)).compl_mem_cofinite
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrDefect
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
open Polynomial

variable {n m : ℕ} {G H : Type u} [CommGroup G] [CommGroup H]
    {q : GK K →* G} {a : GK K →* H}

structure Level (n : ℕ) (q : GK K →* G) : Prop where
  pos : 0 < n
  card : Nat.card G = n.totient
  lc : IsLocallyConstant q
  root : ∃ z : AlgebraicClosure K, IsPrimitiveRoot z n ∧ ∀ g, q g = 1 → actOn g z = z

lemma Level.product (h : Level n q) (k : Level m a) (e : n.Coprime m) :
    Level (n*m) (q.prod a) := by
  obtain ⟨x,hx,hf⟩ := h.root
  obtain ⟨y,hy,hg⟩ := k.root
  have hr := hx.pow_mul_pow_lcm hy h.pos.ne' k.pos.ne'
  rw [e.lcm_eq_mul] at hr
  refine ⟨Nat.mul_pos h.pos k.pos,by rw [Nat.card_prod,h.card,k.card,Nat.totient_mul e],
    lc_pair h.lc k.lc,_,hr,?_⟩
  intro g he
  rw [map_mul,map_pow,map_pow,hf g (congrArg Prod.fst he),hg g (congrArg Prod.snd he)]

lemma Level.bound [Finite G] (h : Level n q) : q.range.index ≤ finrank ℚ K := by
  obtain ⟨E,i,j,k,l,V,he,hd,_⟩ := character_field h.lc
  obtain ⟨z,hz,hf⟩ := h.root
  have hm : z ∈ V.subfield.fieldRange := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup V.subfield.fieldRange,
      IntermediateField.mem_fixedField_iff,← V.range_eq,he]
    exact hf
  obtain ⟨x,hx⟩ := hm
  have hp : IsPrimitiveRoot x n := IsPrimitiveRoot.of_map_of_injective
    (f:=V.subfield) (hx.symm ▸ hz) V.subfield.injective
  have ht : (minpoly ℚ x).natDegree ≤ finrank ℚ E := minpoly.natDegree_le x
  rw [← cyclotomic_eq_minpoly_rat hp h.pos,natDegree_cyclotomic,← h.card,
    ← Module.finrank_mul_finrank ℚ K E,hd,← Subgroup.card_mul_index q.range,
    mul_comm (finrank ℚ K)] at ht
  exact Nat.le_of_mul_le_mul_left ht Nat.card_pos

lemma Level.dvd [Finite G] [Finite H] (q : GK K →* G) (a : GK K →* H) :
    q.range.index * a.range.index ∣ (q.prod a).range.index := by
  rw [← Subgroup.index_prod]
  apply Subgroup.index_dvd_of_le
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨x,rfl⟩,⟨x,rfl⟩⟩

lemma residue_level [NeZero n] {z : AlgebraicClosure K} (h : IsPrimitiveRoot z n) :
    Level n (residueCyclo h) := by
  refine ⟨NeZero.pos n,?_,residue_lc h,z,h,residue_fixed h⟩
  unfold ResidueUnits
  rw [Nat.card_ulift,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrPadic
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
open Coefficient TameGeometry OrdinaryGrading
open GlobalArtin.Cyclotomy
variable {p : ℕ} [Fact p.Prime] {E F : Type u} [Field E] [Field F]
    [Algebra ℤ_[p] E] [TopologicalSpace E] [IsTopologicalRing E]

def digit (p : ℕ) [Fact p.Prime] : ℤ_[p]ˣ →* (ZMod p)ˣ :=
  Units.map PadicInt.toZMod.toMonoidHom

lemma is_zero_mod {a : ℤ_[p]} (ha : ¬ IsUnit a) : PadicInt.toZMod a = 0 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod]
  exact ha

lemma unit_of_digit {a : ℤ_[p]} (ha : PadicInt.toZMod a ≠ 0) : IsUnit a :=
  Classical.byContradiction fun h => ha (is_zero_mod h)

lemma principal_congruence (C : AdicField (algebraMap ℤ_[p] E)) (a : ℤ_[p]ˣ)
    (h : includeUnits p E a ∈ C.A.principalUnitGroup) : digit p a = 1 := by
  have ht : C.A.valuation (algebraMap ℤ_[p] E (a.val - 1)) < 1 := by
    rw [map_sub,map_one]
    exact h
  let j : ℤ_[p] →+* C.A := (algebraMap ℤ_[p] E).codRestrict C.A.toSubring C.bounded
  have hu : ¬ IsUnit (a.val - 1) := fun e =>
    ht.ne ((C.A.valuation_eq_one_iff (j _)).mp (e.map j))
  have he := is_zero_mod hu
  rw [map_sub,map_one,sub_eq_zero] at he
  exact Units.ext he

lemma open_principal (C : AdicField (algebraMap ℤ_[p] E)) :
    IsOpen (C.A.principalUnitGroup : Set Eˣ) := by
  have h := C.balls 1 one_ne_zero
  rw [map_one] at h
  exact h.preimage (Units.continuous_val.sub (continuous_const (y:=(1:E))))

lemma smooth_extension {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : Type*} [CommGroup U] [IsAlgClosed F]
    (B : Subgroup G) (hB : IsOpen (B : Set G)) (i : U →* G)
    (f : U →* Fˣ) (h : ∀ a, i a ∈ B → f a = 1) :
    ∃ φ : G →* Fˣ, IsLocallyConstant φ ∧ ∀ a, φ (i a) = f a := by
  let π := QuotientGroup.mk' B
  have hk : (π.comp i).ker ≤ f.ker := fun a ha => h a ((QuotientGroup.eq_one_iff _).mp ha)
  obtain ⟨g,hg⟩ := Dwork.Hecke.principal_extension (π.comp i) f hk
  exact ⟨g.comp π,smoothQuotient B hB g,hg⟩

lemma extend_digit [IsAlgClosed F] (C : AdicField (algebraMap ℤ_[p] E)) (f : (ZMod p)ˣ →* Fˣ) :
    ∃ φ : Eˣ →* Fˣ, IsLocallyConstant φ ∧ ∀ a, φ (includeUnits p E a) = f (digit p a) := by
  haveI := top_units E
  apply smooth_extension C.A.principalUnitGroup (open_principal C) (includeUnits p E)
    (f.comp (digit p))
  intro a ha
  exact (congrArg f (principal_congruence C a ha)).trans (map_one f)

lemma extend_units {U : Type*} [CommGroup U] [IsAlgClosed F] (x : U) (y : Fˣ)
    (hy : y ^ orderOf x = 1) : ∃ f : U →* Fˣ, f x = y := by
  have hk : (zpowersHom U x).ker ≤ (zpowersHom Fˣ y).ker := by
    rw [zpowersHom_ker_eq,Subgroup.zpowers_le]
    change y ^ (orderOf x : ℤ) = 1
    rw [zpow_natCast,hy]
  obtain ⟨f,hf⟩ := Dwork.Hecke.principal_extension _ _ hk
  have ht : f (x ^ (1 : ℤ)) = y ^ (1 : ℤ) := hf (Multiplicative.ofAdd 1)
  rw [zpow_one,zpow_one] at ht
  exact ⟨f,ht⟩
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrAdic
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
open Coefficient TameGeometry OrdinaryGrading
open GlobalArtin.Cyclotomy
variable {p : ℕ} [Fact p.Prime] {E F : Type u} [Field E] [Field F] [IsAlgClosed F]
    [CharZero E] [Algebra ℤ_[p] E] [TopologicalSpace E] [IsTopologicalRing E]
    [IsAlgClosed E] [Algebra.IsAlgebraic ℤ_[p] E]
    {P : AdicPlace p E} {z : AlgebraicClosure K}

lemma unit_lift {n : ℕ} (a : (ZMod p)ˣ) (h : a.val = n) :
    ∃ x : ℤ_[p]ˣ, x.val = n ∧ digit p x = a := by
  have hx : PadicInt.toZMod (n : ℤ_[p]) = a.val := (map_natCast _ _).trans h.symm
  let u := (unit_of_digit (hx.symm ▸ a.ne_zero : PadicInt.toZMod (n : ℤ_[p]) ≠ 0)).unit
  exact ⟨u,rfl,Units.ext hx⟩

lemma slot_compatibility (B : LocalEmbeddings K P)
    (p₀ : LocalSymbols.{u}) (h : IsPrimitiveRoot z p) (u : (ZMod p)ˣ →* Fˣ) (φ : Eˣ →* Fˣ)
    (hφ : ∀ a, φ (includeUnits p E a) = u (digit p a))
    {v : Place K} (hv : Primes.below v ≠ p) (x : Locals v) (hx : lv v x = 1) :
    φ (Cyclotomy.correction B (slot v x)) = localValue p₀ (post_lc h u) v x := by
  let m := (localValue p₀ (residue_lc h) v x).down
  have hm : (m⁻¹).val = Primes.norm v := value_away p₀ h hv _ hx
  obtain ⟨a,ha,he⟩ := unit_lift _ hm
  have hz : rationalUnits E (CMNorm.q v) = includeUnits p E a := by
    apply Units.ext
    change algebraMap ℚ E (Primes.norm v : ℚ) = algebraMap ℤ_[p] E a.val
    rw [ha,map_natCast,map_natCast]
  rw [Cyclotomy.away B hv,Cyclotomy.slot_content v x hx,hz,map_inv,hφ,he,map_inv,
    inv_inv,post_slot]

def Agreement (p₀ : LocalSymbols.{u}) (h : IsPrimitiveRoot z p) (u : (ZMod p)ˣ →* Fˣ) : Prop :=
  ∃ t : classes K →* Fˣ, IsLocallyConstant t ∧ ∀ v : Place K, Primes.below v ≠ p →
    ∀ x : Locals v, lv v x = 1 → t (placeClass v x) = localValue p₀ (post_lc h u) v x

lemma from_correction (p₀ : LocalSymbols.{u}) (h : IsPrimitiveRoot z p)
    (u : (ZMod p)ˣ →* Fˣ) (B : LocalEmbeddings K P)
    (C : AdicField (algebraMap ℤ_[p] E)) (hC : RayAvatar.SmallBalls C)
    (hB : Chosen P B) : Agreement p₀ h u := by
  obtain ⟨φ,hφ,he⟩ := extend_digit C u
  let t := φ.comp (Cyclotomy.correction B)
  have ht : IsLocallyConstant t := hφ.comp_continuous (Cyclotomy.continuous B C hC hB)
  have hn (x : Ideles K) (hx : x ∈ GlobalArtin.narrow K) : t x = 1 := by
    unfold t
    rw [MonoidHom.comp_apply,Cyclotomy.trivial B x hx,map_one]
  obtain ⟨a,ha,hu⟩ := descend_classes ht hn
  exact ⟨a,ha,fun v hv x hx => (hu (slot v x)).trans
    (slot_compatibility B p₀ h u φ he hv x hx)⟩

set_option maxHeartbeats 1700000 in
lemma agreement (p₀ : LocalSymbols.{u}) (h : IsPrimitiveRoot z p)
    (u : (ZMod p)ˣ →* Fˣ) : Agreement p₀ h u := by
  obtain ⟨v⟩ := pointAt K p
  let V := OrdinaryGrading.integral v
  let κ := OrdinaryGrading.scalar v
  haveI : CharZero V.D := PlaceRing.char_zero v.v
  obtain ⟨γ⟩ := comparison_exists V.D
  letI := Valued.mk' γ.A.valuation
  letI := ((Coefficient.base V).comp ((OrderedFlag.inc V).comp κ)).toAlgebra
  haveI : Algebra.IsAlgebraic ℤ_[p] (Closure V.D) := closed_point κ
  obtain ⟨W⟩ := AdicPlace.exists_place p (Closure V.D)
  obtain ⟨B,hB⟩ := choose_maps (K:=K) W
  obtain ⟨_,A,hA⟩ := RayAvatar.practical
    (AlgebraicComparison.localField V κ γ (RingEquiv.refl _))
  exact from_correction p₀ h u B A hA hB
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrMax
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
variable {n m : ℕ} {G H : Type u} [CommGroup G] [CommGroup H]
    {q : GK K →* G} {a : GK K →* H}

def Defect (K : Type u) [Field K] [NumberField K] (i : ℕ) : Prop :=
  ∃ (G : Type u) (_ : CommGroup G) (_ : Finite G) (q : GK K →* G) (n : ℕ),
    Level n q ∧ q.range.index = i

lemma largest (K : Type u) [Field K] [NumberField K] :
    ∃ i, Defect K i ∧ ∀ j, Defect K j → j ≤ i := by
  let A := (Finset.range (finrank ℚ K + 1)).filter (Defect K)
  have h : ∀ j, j ∈ A ↔ Defect K j := by
    intro j
    rw [Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
    refine ⟨And.right,fun hj => ⟨?_,hj⟩⟩
    obtain ⟨_,_,_,_,_,e,rfl⟩ := hj
    exact e.bound
  have ha : A.Nonempty := by
    obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) 2
    refine ⟨_,(h _).mpr ⟨_,inferInstance,inferInstance,residueCyclo hz,2,residue_level hz,rfl⟩⟩
  exact ⟨_,(h _).mp (A.max'_mem ha),fun j hj => A.le_max' _ ((h _).mpr hj)⟩

lemma independent_level (K : Type u) [Field K] [NumberField K] :
    ∃ n : ℕ, ∀ m : ℕ, m.Prime → n < m → ∀ (G : Type u) [CommGroup G] [Finite G]
      (q : GK K →* G), Level m q → Function.Surjective q := by
  obtain ⟨_,⟨H,i,j,a,n,h,rfl⟩,he⟩ := largest K
  refine ⟨n,?_⟩
  intro m hp hm G g k b hb
  have hc : n.Coprime m := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt h.pos hm)).symm
  have hprod := h.product hb hc
  have hl := he _ ⟨H × G,inferInstance,inferInstance,a.prod b,_,hprod,rfl⟩
  have hu := Nat.le_of_dvd (show 0 < (a.prod b).range.index from Nat.card_pos) (Level.dvd a b)
  have hz := Nat.le_of_mul_le_mul_left ((hu.trans hl).trans (mul_one a.range.index).symm.le)
    (show 0 < a.range.index from Nat.card_pos)
  exact MonoidHom.range_eq_top.mp (Subgroup.index_eq_one.mp
    (le_antisymm hz (show 0 < b.range.index from Nat.card_pos)))

lemma restricted_level (V : FieldView K L) [NeZero n] {z : AlgebraicClosure K}
    (h : IsPrimitiveRoot z n) : Level n ((residueCyclo h).comp V.emb) := by
  refine ⟨NeZero.pos n,(residue_level h).card,(residue_lc h).comp_continuous V.continuous,
    V.e z,h.map_of_injective V.e.injective,?_⟩
  intro g hg
  rw [← V.compat,residue_fixed h _ hg]

theorem residue_independence (hq : IsLocallyConstant q) :
    ∃ n : ℕ, ∀ m : ℕ, m.Prime → n < m → ∀ [NeZero m] {z : AlgebraicClosure K}
      (h : IsPrimitiveRoot z m), FullOnKernel q (residueCyclo h) := by
  obtain ⟨E,i,j,k,l,V,he,_,_⟩ := character_field hq
  obtain ⟨n,hn⟩ := independent_level E
  refine ⟨n,?_⟩
  intro m hp hm _ z h y _
  obtain ⟨a,ha⟩ := hn _ hp hm _ _ (restricted_level V h) y
  exact ⟨V.emb a,show V.emb a ∈ q.ker from he ▸ ⟨a,rfl⟩,ha⟩
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end
