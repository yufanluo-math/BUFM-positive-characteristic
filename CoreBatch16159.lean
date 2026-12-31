import CoreBatch16149
import CoreBatch16136
import CoreBatch16155


-- RedIHrRealLift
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
variable [IsGalois K L]

def mark (L : Type u) [Field L] [NumberField L] [Algebra K L] (a : components K) (j : Emb L) : ℂˣ :=
  if ∃ i : RealHom K, above L i.val = j ∧ realPart i a < 0 then -1 else 1

def signLift (a : components K) (h : ∀ i : RealHom K, Extends L i) : components L :=
  ⟨mark L a,by
    intro j
    have e (i : RealHom K) : above L i.val = mate j ↔ above L i.val = j := by
      have hi : mate (above L i.val) = above L i.val := h i
      refine ⟨fun he => hi.symm.trans ((congrArg mate he).trans (twice j)),?_⟩
      intro he
      rw [← he,hi]
    have he : mark L a (mate j) = mark L a j := by simp only [mark,e]
    rw [he]
    unfold mark
    split <;> simp⟩

lemma norm_signLift (a : components K) (h : ∀ i : RealHom K, Extends L i) (i : RealHom K) :
    realPart i (normFull K (1,signLift a h)).2 =
      if realPart i a < 0 then (-1 : ℝ) else 1 := by
  let j := above L i.val
  have he (s : L ≃ₐ[K] L) :
      (∃ k : RealHom K, above L k.val = prolong j s ∧ realPart k a < 0) ↔
      (s = 1 ∧ realPart i a < 0) := by
    constructor
    · rintro ⟨k,hk,h'⟩
      have hki : k = i := Subtype.ext ((above_spec (L:=L) k.val).symm.trans
        ((congrArg (under K) hk).trans ((prolong_restrict j s).trans (above_spec _))))
      subst k
      exact ⟨prolong_injective j hk.symm,h'⟩
    rintro ⟨rfl,h'⟩
    exact ⟨i,rfl,h'⟩
  change (infinityAt j (productFull K (1,signLift a h))).val.re = _
  rw [product_arch]
  change (∏ s : L ≃ₐ[K] L, mark L a (prolong j s)).val.re = _
  rw [Finset.prod_eq_single 1]
  · unfold mark
    simp only [he]
    by_cases hx : realPart i a < 0 <;> simp [hx]
  · intro s _ hs
    unfold mark
    simp [he,hs]
  exact fun e => (e (Finset.mem_univ _)).elim

lemma arch_onto (h : ∀ i : RealHom K, Extends L i) (a : components K) :
    modNorm K L (project K (1,a)) = 1 := by
  let b := normFull K (1,signLift a h)
  have hb : b.1 = 1 := map_one (normFinite K (L:=L))
  have hy : a * b.2 ∈ positives K := by
    intro j
    let i : RealHom K := ⟨complexify j,complexify_mate j⟩
    change 0 < realPart i (a*b.2)
    rw [realPart_mul,show realPart i b.2 = _ from norm_signLift a h i]
    rcases lt_or_gt_of_ne (realPart_ne i a) with h'|h'
    · rw [if_pos h',mul_neg_one]; exact neg_pos.mpr h'
    rw [if_neg (not_lt.mpr h'.le),mul_one]
    exact h'
  have e : ((1,a*b.2) : fullGroup K) = (1,a) * b :=
    Prod.ext (show 1 = 1 * b.1 by rw [hb,one_mul]) rfl
  have he := positive_kill (L:=L) _ hy
  have ht : modNorm K L (project K b) = 1 := map_norm (project L (1,signLift a h))
  rwa [e,map_mul,map_mul,ht,mul_one] at he
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrArchKummer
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
variable [IsGalois K L] {n : ℕ} {ζ : K} {a : Kˣ}

lemma real_root (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (i : RealHom K)
    {x y : ℂ} (e : x ^ n = y ^ n) (hy : y ≠ 0) (h : conj y = y) : conj x = x := by
  letI : Algebra K ℂ := i.val.toAlgebra
  have he : (x/y) ^ n = 1 := by rw [div_pow,e,div_self (pow_ne_zero _ hy)]
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨l,_,hl⟩ := (hζ.map_of_injective i.val.injective).eq_pow_of_pow_eq_one he
  let b := ζ ^ l
  have hb : i.val b = x/y := (map_pow i.val ζ l).trans hl
  have hx : x = i.val b * y := (div_eq_iff hy).mp hb.symm
  rw [hx,map_mul,h,show conj (i.val b) = i.val b from DFunLike.congr_fun i.prop b]

lemma root_in_view (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (V : FieldView K L)
    (he : V.emb.range = (kummerChar hn hζ a).ker) :
    ∃ x : L, V.subfield x = (Radical.root hn a).z := by
  let r := Radical.root hn a
  have h : r.z ∈ V.subfield.fieldRange := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup V.subfield.fieldRange,
      IntermediateField.mem_fixedField_iff,← V.range_eq,he]
    intro g hg
    have hg' := congrArg Units.val (MonoidHom.mem_ker.mp hg)
    exact (div_eq_one_iff_eq r.nz).mp hg'
  exact h

lemma kummer_real (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (V : FieldView K L)
    (he : V.emb.range = (kummerChar hn hζ a).ker) (c : components K)
    (hc : c ^ n = Infinity.diagonalPart a) (i : RealHom K) : Extends L i := by
  by_contra hi
  let b : Bad K L := ⟨i,hi⟩
  obtain ⟨s,hs,e⟩ := involution b
  obtain ⟨x,hx⟩ := root_in_view hn hζ V he
  have hx' : x ^ n = algebraMap K L a.val := by
    apply V.subfield.injective
    change V.subfield (x ^ n) = V.subfield (algebraMap K L a.val)
    rw [map_pow,hx,(Radical.root hn a).eq,AlgHom.commutes]
  let j := above L i.val
  have hx'' : j x ^ n = (c.val i.val).val ^ n := by
    rw [← map_pow,hx',← Units.val_pow_eq_pow_val]
    have hu : (c.val i.val)^n = (Infinity.diagonalPart a).val i.val :=
      congrArg (fun z : components K => z.val i.val) hc
    rw [hu]
    exact DFunLike.congr_fun (above_spec (L:=L) i.val) a.val
  have hfix : conj (j x) = j x :=
    real_root hn hζ i hx'' (c.val i.val).ne_zero
      ((c.prop i.val).symm.trans (by rw [i.prop]))
  have hsx : s x = x := j.injective ((DFunLike.congr_fun e x).trans hfix)
  obtain ⟨g,hg⟩ := Step.onto V s
  have hm : g ∈ (kummerChar hn hζ a).ker := by
    apply Units.ext
    change actOn g (Radical.root hn a).z / (Radical.root hn a).z = 1
    apply (div_eq_one_iff_eq (Radical.root hn a).nz).mpr
    rw [← hx,← Step.commutes,hg,hsx]
  rw [← he,← Step.kernel,MonoidHom.mem_ker,hg] at hm
  rw [hm,orderOf_one] at hs
  omega
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrSeparated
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
variable {S T : Finset (Place K)} {p : ℕ} {ζ : K}

lemma box_power (d : EveryField.{u}) (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p)
    (hS : Covers S) (hc : Coprime S p) (ht : ∀ v ∈ T, v ∉ S) (hu : RealizesUnits S T p)
    {a : Kˣ} (ha : SUnit (S ∪ T) a) (h : ∃ x : Box S, x ^ p = boxUnit S a) :
    ∃ y : Kˣ, y ^ p = a := by
  obtain ⟨x,hx⟩ := h
  by_cases hq : kummerChar hp.pos hζ a = 1
  · exact kummer_zero hp.pos hζ hq
  have ho := order_prime hp (kummer_pow hp.pos hζ a) hq
  have hl := kummer_lc hp.pos hζ a
  obtain ⟨M,fM,nM,iM,gM,V,he,hd,hM⟩ := character_field hl
  rw [ho] at hd
  obtain ⟨H,hH,r,e⟩ := normed_exists d hM
  have ec : Coprime (S ∪ T) p := fun v hv => hc v (fun h' => hv (Finset.mem_union_left _ h'))
  exfalso
  apply e.proper d (hd.symm ▸ hp)
  apply vanish e.lc hS (fun y => hd ▸ e.exponent y) _ _ _ hu ht
  · intro c
    have hc' : x.2 ^ p = Infinity.diagonalPart a := congrArg Prod.snd hx
    exact (e.one _).mpr (arch_onto (kummer_real hp.pos hζ V he _ hc') c)
  · intro v hv y
    apply (e.one _).mpr
    apply contains_local d hl V he hM v y
    have h₀ : x.1 ⟨v,hv⟩ ^ p = atPlaces S a ⟨v,hv⟩ :=
      congrArg (fun z : Box S => z.1 ⟨v,hv⟩) hx
    rw [atPlaces_eval] at h₀
    exact kummer_local_zero _ hp.pos hζ ⟨_,h₀⟩ y
  intro v hv u
  apply (e.one _).mpr
  apply contains_local d hl V he hM
  exact kummer_unramified _ hp.pos hζ ha ec hv u

lemma box_separated (d : EveryField.{u}) (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p)
    (hS : Covers S) (hc : Coprime S p) (ht : ∀ v ∈ T, v ∉ S) (hu : RealizesUnits S T p)
    {I : Type u} {f : I → Kˣ} (hf : ∀ i, SUnit (S ∪ T) (f i)) (hs : Separated p f) :
    Separated p (fun i => boxUnit S (f i)) := by
  rintro i j ⟨x,hx⟩
  apply hs i j
  apply box_power d hp hζ hS hc ht hu ((hf i).div (hf j))
  exact ⟨x,by rw [map_div];exact hx⟩
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrAux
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
variable [IsGalois K L] {S T : Finset (Place K)} {p : ℕ} {ζ : K}

structure Auxiliary (L : Type u) [Field L] [NumberField L] [Algebra K L]
    (S T : Finset (Place K)) (p : ℕ) : Prop where
  away (v) : v ∈ T → v ∉ S
  split (v) : v ∈ T → D K (topOf L v) = ⊥
  units : RealizesUnits S T p

lemma Auxiliary.increase (d : EveryField.{u}) (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p)
    (V : FieldView K L) (hd : finrank K L = p) (hu : Unramified S L) (hc : Coprime S p)
    (e : Auxiliary L S T p) (hl : T.card + 1 < dimension S) :
    ∃ v : Place K, v ∉ T ∧ Auxiliary L S (insert v T) p := by
  obtain ⟨g,hg⟩ := generator (show (finrank K L).Prime from hd.symm ▸ hp) V
  obtain ⟨a,b,ha,hb,he,h₁,h₂⟩ := pair hp hζ hc e.away hl g
  have hn : ((kummerChar hp.pos hζ a / kummerChar hp.pos hζ b).comp V.emb) ≠ 1 := by
    intro ht
    exact h₂ (div_eq_one.mp (hg _ (div_eq_one.mpr h₁) ht))
  have hu' : Unramified (S ∪ T) L :=
    fun v hv => hu v (fun h => hv (Finset.mem_union_left _ h))
  have hc' : Coprime (S ∪ T) p :=
    fun v hv => hc v (fun h => hv (Finset.mem_union_left _ h))
  obtain ⟨v,hv,hg',hn'⟩ := detect_difference d hp hζ V hd hu' hc'
    (ha.mono Finset.subset_union_left) (hb.mono Finset.subset_union_left) hn
  rw [Finset.mem_union,not_or] at hv
  refine ⟨v,hv.2,?_,?_,e.units.add hp hc hv.1 (ha.div hb) (mt pc_one.mp hn') ?_⟩
  · intro w hw
    exact (Finset.mem_insert.mp hw).elim (fun h => h.symm ▸ hv.1) (e.away w)
  · intro w hw
    exact (Finset.mem_insert.mp hw).elim (fun h => h.symm ▸ hg') (e.split w)
  intro t
  rw [map_div,he,div_self']

theorem auxiliary (d : EveryField.{u}) (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p)
    (hd : finrank K L = p) (hu : Unramified S L) (hc : Coprime S p)
    (n : ℕ) (hn : n < dimension S) :
    ∃ T : Finset (Place K), T.card = n ∧ Auxiliary L S T p := by
  induction n with
  | zero =>
    exact ⟨∅,rfl,fun _ h => (Finset.not_mem_empty _ h).elim,
      fun _ h => (Finset.not_mem_empty _ h).elim,RealizesUnits.empty _ _⟩
  | succ n ih =>
    obtain ⟨T,hT,e⟩ := ih (Nat.lt_of_succ_lt hn)
    obtain ⟨v,hv,he⟩ := e.increase d hp hζ (FieldView.choose K L) hd hu hc
      (by rw [hT]; exact hn)
    exact ⟨insert v T,by rw [Finset.card_insert_of_not_mem hv,hT],he⟩
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrUpper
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
variable [IsGalois K L] {p : ℕ} {ζ : K}
variable {H : Type u} [CommGroup H] {r : classes K →* H}

lemma rank_count {S T : Finset (Place K)} (h : ∀ v ∈ T, v ∉ S)
    (ht : T.card = dimension S - 1) :
    2 * dimension S = dimension (S ∪ T) + 1 := by
  have he : Disjoint S T := Finset.disjoint_left.mpr fun _ hv hw => h _ hw hv
  unfold dimension at *
  rw [Finset.card_union_of_disjoint he]
  omega

lemma upper_normed (d : EveryField.{u}) (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p)
    (hd : finrank K L = p) (e : Normed L r) :
    Finite r.range ∧ Nat.card r.range ≤ p := by
  have hl := commutative_prime (K:=K) (L:=L) (hd.symm ▸ hp)
  obtain ⟨A,_,ha,ht⟩ := suitable hp.pos e.lc
  obtain ⟨S,_,hA,_,_,hu,hS,_⟩ := spread_large d hl A ∅
  have hc : Coprime S p := fun v hv => ha v (fun h => hv (hA h))
  have hs := ht.monotone hA
  obtain ⟨T,hT,U⟩ := auxiliary d hp hζ hd hu hc (dimension S - 1) (by unfold dimension;omega)
  obtain ⟨I,i,j,f,hi,hf,he⟩ := many hp.pos hζ (S ∪ T)
  have hx := box_separated d hp hζ hS hc U.away U.units hf he
  have hk (v : Place K) (hv : v ∈ T) (y : Locals v) : r (placeClass v y) = 1 :=
    (e.one _).mpr (split_at d hl (below_top L v) (U.split v hv) y)
  have hm (x : Box S) : r (enter S x) ^ p = 1 := hd ▸ e.exponent _
  have hb := covered_bound (box_bound S hp) hx (r.comp (enter S)) hm
    (fun i => expanded_kernel e.lc hs hk (hf i))
  rw [box_range e.lc hS hs,rank_count U.away hT,pow_succ,mul_comm (_ ^ _),← show
    Nat.card I = p ^ dimension (S ∪ T) from hi] at hb
  haveI : Finite I := i
  exact ⟨hb.1,Nat.le_of_mul_le_mul_right hb.2 Nat.card_pos⟩

theorem equality_kummer (d : EveryField.{u}) (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p)
    (hd : finrank K L = p) : (classNorm K L).index = p := by
  obtain ⟨H,i,r,e⟩ := normed_exists d (commutative_prime (K:=K) (L:=L) (hd.symm ▸ hp))
  obtain ⟨hf,hc⟩ := upper_normed d hp hζ hd e
  have hb := lower d (K:=K) (L:=L) (hd.symm ▸ hp)
  rw [hd,← e.ker,Subgroup.index_ker] at hb
  rw [← e.ker,Subgroup.index_ker]
  exact le_antisymm hc (Nat.le_of_dvd Nat.card_pos hb)
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrBaseChange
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
variable {E M : Type u} [Field E] [Field M] [NumberField E] [NumberField M] [Algebra K E]
    [Algebra K M] [Algebra L M] [Algebra E M] [IsScalarTower K E M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K E] [IsGalois K M] [IsGalois L M] [IsGalois E M]
variable {H : Type u} [CommGroup H] {r : classes K →* H}

lemma retraction (e : Normed L r) (h : (finrank K L).Coprime (finrank K E)) :
    (r.comp (normClass K E)).range = r.range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  rintro _ ⟨x,rfl⟩
  let m := finrank K L
  let n := finrank K E
  have hz : (1 : ℤ) = m * Nat.gcdA m n + n * Nat.gcdB m n := by
    simpa only [show m.gcd n = 1 from h, Nat.cast_one] using Nat.gcd_eq_gcd_ab m n
  refine ⟨(extendClass K E x) ^ Nat.gcdB m n,?_⟩
  rw [MonoidHom.comp_apply,map_zpow,normClass_extend,map_zpow,map_pow]
  conv_rhs => rw [← zpow_one (r x),hz,_root_.zpow_add,_root_.zpow_mul,zpow_natCast,e.exponent,
    _root_.one_zpow,one_mul,_root_.zpow_mul,zpow_natCast]

lemma descend_index (e : Normed L r) (h : (finrank K L).Coprime (finrank K E)) :
    (classNorm K L).index ∣ (classNorm E M).index := by
  have hb : classNorm E M ≤ (r.comp (normClass K E)).ker := by
    rw [← normClass_range]
    rintro _ ⟨x,rfl⟩
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,normClass_tower,← normClass_tower (L:=L),
      ← MonoidHom.mem_ker,e.ker,← normClass_range]
    exact ⟨_,rfl⟩
  have hd := Subgroup.index_dvd_of_le hb
  rw [Subgroup.index_ker,retraction e h,← Subgroup.index_ker,e.ker] at hd
  exact hd
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrPrime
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
theorem prime_bound (d : EveryField.{u}) : PrimeBound.{u} := by
  intro K fK nK L fL nL iL gL hp
  obtain ⟨E,fE,nE,iE,gE,ζ,hζ,hc⟩ := small_cyclotomic K _ hp
  obtain ⟨M,fM,nM,iM,jM,kM,tM,uM,gM,hM,eM,hd⟩ := compositum hp hc
  obtain ⟨H,i,r,e⟩ := normed_exists d (commutative_prime hp)
  have hb := descend_index (M:=M) e hc
  rwa [equality_kummer d hp hζ hd] at hb

theorem equality [IsGalois K L] (d : EveryField.{u}) (hp : (finrank K L).Prime) :
    (classNorm K L).index = finrank K L :=
  Nat.dvd_antisymm (prime_bound d K L hp) (lower d hp)

#print axioms prime_bound
#print axioms equality
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrWeak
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
variable {G H A B : Type u} [CommGroup G] [CommGroup H] [CommGroup A] [CommGroup B]
variable {q : GK K →* G} {r : classes K →* H}

/-- The class map kills the local kernel of a character outside a finite set. -/
def Weak (P : LocalSymbols.{u}) (r : classes K →* H) (q : GK K →* G) : Prop :=
  ∀ᶠ v : Place K in cofinite, ∀ (x : Locals v) (g : GK K),
    NormSymbol.projection (GK K) g = P.contribution v x → q g = 1 → r (placeClass v x) = 1

/-- Equality on all local elements outside a finite set. -/
def Linked (P : LocalSymbols.{u}) (s : classes K →* G) (q : GK K →* G) : Prop :=
  ∀ᶠ v : Place K in cofinite, ∀ (x : Locals v) (g : GK K),
    NormSymbol.projection (GK K) g = P.contribution v x → s (placeClass v x) = q g

lemma Linked.weak {s : classes K →* G} (h : Linked P s q) : Weak P s q := by
  filter_upwards [h] with v hv
  exact fun x g hg he => (hv x g hg).trans he

lemma Weak.pair {s : classes K →* A} (h : Weak P r q) (h' : Weak P s q) :
    Weak P (r.prod s) q := by
  filter_upwards [h,h'] with v hv hv'
  exact fun x g hg he => Prod.ext (hv x g hg he) (hv' x g hg he)

variable [IsGalois K L]

lemma almost_below {φ : Place K → Prop} (h : ∀ᶠ v in cofinite, φ v) :
    ∀ᶠ w : Place L in cofinite, φ (Reduction.below K w) := by
  obtain ⟨T,e⟩ := spread_exists (eventually_cofinite.mp h).toFinset L
  filter_upwards [T.finite_toSet.compl_mem_cofinite] with w hw
  exact Classical.byContradiction fun h' => hw ((e w).mpr
    ((eventually_cofinite.mp h).mem_toFinset.mpr h'))

lemma Weak.restrict (N : P.FiniteNorm) (V : FieldView K L) (h : Weak P r q) :
    Weak P (r.comp (normClass K L)) (q.comp V.emb) := by
  filter_upwards [almost_below (L:=L) h] with w hw
  intro x g hg hc
  have he : Reduction.below K w = Reduction.below K w := rfl
  rw [MonoidHom.comp_apply,norm_place he]
  exact hw _ (V.emb g) (LocalBase.projected N V he x g hg) hc

lemma Linked.restrict {s : classes K →* G} (N : P.FiniteNorm) (V : FieldView K L)
    (h : Linked P s q) : Linked P (s.comp (normClass K L)) (q.comp V.emb) := by
  filter_upwards [almost_below (L:=L) h] with w hw
  intro x g hg
  have he : Reduction.below K w = Reduction.below K w := rfl
  rw [MonoidHom.comp_apply,norm_place he]
  exact hw _ (V.emb g) (LocalBase.projected N V he x g hg)

lemma Weak.kills (N : P.FiniteNorm) (V : FieldView K L) (h : Weak P r q)
    (hr : IsLocallyConstant r) (he : V.emb.range ≤ q.ker) :
    r.comp (normClass K L) = 1 := by
  apply density (r:=r.comp (normClass K L)) (hr.comp_continuous normClass_continuous)
  filter_upwards [h.restrict N V] with w hw
  intro x
  obtain ⟨g,hg⟩ := Global.projection_onto L (P.contribution w x)
  exact hw _ _ hg (he ⟨g,rfl⟩)

lemma Weak.bound (d : EveryField.{u}) (h : Weak d.theorems.fields.allFields r q)
    (hr : IsLocallyConstant r) (hq : IsLocallyConstant q) : Nat.card r.range ∣ Nat.card q.range := by
  obtain ⟨M,i,j,k,l,V,he,ht,hc⟩ := character_field hq
  have ha := h.kills d.theorems.fields.test.norm V hr he.le
  have hb : classNorm K M ≤ r.ker := by
    rw [← normClass_range]
    rintro _ ⟨x,rfl⟩
    exact DFunLike.congr_fun ha x
  rw [← ht,← Subgroup.index_ker]
  exact (Subgroup.index_dvd_of_le hb).trans ((prime_bound d).all hc)

lemma normed_weak (d : EveryField.{u}) (hq : IsLocallyConstant q) (V : FieldView K L)
    (he : V.emb.range = q.ker) (hc : commutative K L) (e : Normed L r) :
    Weak d.theorems.fields.allFields r q := by
  apply Eventually.of_forall
  intro v x g hg ht
  apply (e.one _).mpr
  exact contains_local d hq V he hc v x ((evaluate_apply hq hg).trans ht)
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrLinked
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
variable {G H A : Type u} [CommGroup G] [CommGroup H] [CommGroup A]
variable {q : GK K →* G} {r : classes K →* G} {f : classes K →* H}

lemma onto_range {B : Type u} [Group B] {s : B →* G} (hs : Function.Surjective s) :
    Nat.card s.range = Nat.card G := by
  rw [MonoidHom.range_eq_top.mpr hs,Subgroup.card_top]

lemma Linked.low (h : Linked P r q) (hr : IsLocallyConstant r) : r.range ≤ q.range := by
  let π := QuotientGroup.mk' q.range
  have he : π.comp r = 1 := by
    apply density (r:=π.comp r) (hr.comp π)
    filter_upwards [h] with v hv
    intro x
    obtain ⟨a,ha⟩ := Global.projection_onto K (P.contribution v x)
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a,(hv _ _ ha).symm⟩
  rintro _ ⟨x,rfl⟩
  exact (QuotientGroup.eq_one_iff _).mp (DFunLike.congr_fun he x)

lemma Linked.high (d : EveryField.{u}) (h : Linked d.theorems.fields.allFields r q)
    (hq : IsLocallyConstant q) : q.range ≤ r.range := by
  haveI := finite_image hq
  by_contra hn
  have hs : r.range.comap q.range.subtype ≠ ⊤ := by
    intro he
    apply hn
    intro y hy
    exact (show (⟨y,hy⟩ : q.range) ∈ r.range.comap q.range.subtype from he.symm ▸ Subgroup.mem_top _)
  obtain ⟨M,hM,hp⟩ := prime_quotient _ hs
  let π := QuotientGroup.mk' M
  let a := π.comp q.rangeRestrict
  have ha : IsLocallyConstant a := (restrict_image hq).comp π
  have ht : Function.Surjective a := (QuotientGroup.mk'_surjective M).comp q.rangeRestrict_surjective
  have he : (Nat.card a.range).Prime := by rw [onto_range ht];exact hp
  let S := (eventually_cofinite.mp h).toFinset
  obtain ⟨v,hv,x,hx⟩ := detect_away d ha he S
  obtain ⟨g,hg⟩ := Global.projection_onto K (d.theorems.fields.allFields.contribution v x)
  apply hx
  rw [evaluate_apply _ hg]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply hM
  change q g ∈ r.range
  exact ⟨placeClass v x,Classical.byContradiction fun e => hv ((eventually_cofinite.mp h).mem_toFinset.mpr
    (fun h' => e (h' x g hg)))⟩

lemma Linked.range_eq (d : EveryField.{u}) (h : Linked d.theorems.fields.allFields r q)
    (hr : IsLocallyConstant r) (hq : IsLocallyConstant q) : r.range = q.range :=
  le_antisymm (h.low hr) (h.high d hq)

lemma lc_pair {X : Type*} [TopologicalSpace X] {a : X → G} {b : X → H}
    (ha : IsLocallyConstant a) (hb : IsLocallyConstant b) : IsLocallyConstant (fun x => (a x,b x)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [ha.eventually_eq x,hb.eventually_eq x] with y hy hz
  exact Prod.ext hy hz

lemma Weak.factor (d : EveryField.{u}) (h : Weak d.theorems.fields.allFields f q)
    (a : Linked d.theorems.fields.allFields r q) (hr : IsLocallyConstant r)
    (hf : IsLocallyConstant f) (hq : IsLocallyConstant q) : r.ker ≤ f.ker := by
  haveI := finite_image hq
  have he := a.range_eq d hr hq
  have hb := (h.pair a.weak).bound d (lc_pair hf hr) hq
  rw [← he,← Subgroup.index_ker,← Subgroup.index_ker] at hb
  have hs : (f.prod r).ker ≤ r.ker := fun _ hx => congrArg Prod.snd hx
  have ht := Subgroup.relindex_mul_index hs
  have hp : r.ker.index ≠ 0 := by rw [Subgroup.index_ker,he];exact Nat.card_pos.ne'
  have hu : (f.prod r).ker.relindex r.ker ∣ 1 := by
    apply (mul_dvd_mul_iff_right hp).mp
    rw [ht,one_mul]
    exact hb
  have hk := Subgroup.relindex_eq_one.mp (Nat.eq_one_of_dvd_one hu)
  exact fun x hx => congrArg Prod.fst (show (f.prod r) x = 1 from hk hx)
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrGraph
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
variable {G H : Type u} [CommGroup G] [CommGroup H]
variable {q a b : GK K →* G} {s t : classes K →* G} {r : classes K →* H}

structure Witness (d : EveryField.{u}) (a : GK K →* G) (s : classes K →* G) : Prop where
  lc : IsLocallyConstant a
  smooth : IsLocallyConstant s
  link : Linked d.theorems.fields.allFields s a

variable {d : EveryField.{u}}
variable [IsGalois K L]

lemma Witness.up (h : Witness d a s) (V : FieldView K L)
    (he : V.emb.range ≤ (q/a).ker) (hq : IsLocallyConstant q) :
    Witness d (q.comp V.emb) (s.comp (normClass K L)) := by
  have eq : a.comp V.emb = q.comp V.emb := by
    apply MonoidHom.ext
    intro x
    exact (div_eq_one.mp (show q (V.emb x) / a (V.emb x) = 1 from he ⟨x,rfl⟩)).symm
  refine ⟨hq.comp_continuous V.continuous,h.smooth.comp_continuous normClass_continuous,?_⟩
  rw [← eq]
  exact h.link.restrict d.theorems.fields.test.norm V

lemma Witness.range_eq (h : Witness d a s) : s.range = a.range :=
  h.link.range_eq d h.smooth h.lc

lemma Witness.same (h : Witness d a s) (k : Witness d a t) : s = t := by
  apply density_ext h.smooth k.smooth
  filter_upwards [h.link,k.link] with v hv hv'
  intro x
  obtain ⟨g,hg⟩ := Global.projection_onto _ (d.theorems.fields.allFields.contribution v x)
  exact (hv _ _ hg).trans (hv' _ _ hg).symm

lemma Witness.agree (h : Witness d a s) (V : FieldView K L) (he : V.emb.range ≤ (q/a).ker)
    (hq : IsLocallyConstant q) (hr : IsLocallyConstant r)
    (hw : Weak d.theorems.fields.allFields r q) {x y : classes K}
    (hx : x ∈ classNorm K L) (hy : y ∈ classNorm K L) (e : s x = s y) :
    r x = r y := by
  have hv := h.up V he hq
  have hm := (hw.restrict d.theorems.fields.test.norm V).factor d hv.link hv.smooth
    (hr.comp_continuous normClass_continuous) hv.lc
  rw [← normClass_range] at hx hy
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  apply div_eq_one.mp
  rw [← map_div r,← map_div (normClass K L) u v]
  exact hm (show (s.comp (normClass K L)) (u/v) = 1 by
    rw [MonoidHom.comp_apply,map_div,map_div,e,div_self'])

def CoversImage (q a : GK K →* G) : Prop :=
  ∀ z ∈ q.range, ∃ g, q g = z ∧ a g = z

lemma coincide_range (V : FieldView K L) (he : V.emb.range = (q/a).ker)
    (h : CoversImage q a) : (q.comp V.emb).range = q.range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  intro z hz
  obtain ⟨g,hg,ha⟩ := h z hz
  have hm : g ∈ V.emb.range := by
    rw [he,MonoidHom.mem_ker,MonoidHom.div_apply,hg,ha,div_self']
  obtain ⟨x,rfl⟩ := hm
  exact ⟨x,hg⟩

lemma graph (h : Witness d a s) (V : FieldView K L) (he : V.emb.range = (q/a).ker)
    (hc : CoversImage q a) (hq : IsLocallyConstant q) (hr : IsLocallyConstant r)
    (hw : Weak d.theorems.fields.allFields r q) :
    ∃ f : q.range →* H, ∀ z ∈ classNorm K L, ∀ x : q.range, s z = x.val → r z = f x := by
  have hv := h.up V he.le hq
  have hm := (hw.restrict d.theorems.fields.test.norm V).factor d hv.link hv.smooth
    (hr.comp_continuous normClass_continuous) hv.lc
  have ht := hv.range_eq.trans (coincide_range V he hc)
  let c := (s.comp (normClass K L)).codRestrict q.range (fun y => ht ▸ ⟨y,rfl⟩)
  have ho : Function.Surjective c := by
    intro z
    obtain ⟨y,hy⟩ := (show z.val ∈ (s.comp (normClass K L)).range from ht.symm ▸ z.prop)
    exact ⟨y,Subtype.ext hy⟩
  obtain ⟨f,hf⟩ := Global.through c ho (r.comp (normClass K L))
    (fun _ hx => hm (congrArg Subtype.val hx))
  refine ⟨f,?_⟩
  rw [← normClass_range]
  rintro _ ⟨y,rfl⟩ x e
  rw [← show c y = x from Subtype.ext e,hf]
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


-- RedIHrJoint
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
variable {G H : Type u} [CommGroup G] [CommGroup H]
variable {q a b : GK K →* G} {s t : classes K →* G} {r : classes K →* H}
variable {d : EveryField.{u}} [IsGalois K L]
variable {M : Type u} [Field M] [NumberField M] [Algebra K M] [IsGalois K M]

lemma reverse_norm (d : EveryField.{u}) (hq : IsLocallyConstant q) (V : FieldView K L)
    (he : V.emb.range = q.ker) (hc : commutative K L) (W : FieldView K M)
    (hs : W.emb.range ≤ q.ker) : classNorm K M ≤ classNorm K L := by
  obtain ⟨A,i,z,e⟩ := normed_exists d hc
  have ha := (normed_weak d hq V he hc e).kills d.theorems.fields.test.norm W e.lc hs
  rw [← e.ker,← normClass_range]
  rintro _ ⟨x,rfl⟩
  exact DFunLike.congr_fun ha x

lemma joined (h : Witness d a s) (k : Witness d b t)
    (V : FieldView K L) (he : V.emb.range = (q/a).ker) (hc : commutative K L)
    (W : FieldView K M) (hf : W.emb.range = (q/b).ker) (hd : commutative K M)
    (hq : IsLocallyConstant q) {g : GK K} (ha : q g = a g) (hb : q g = b g) :
    ∃ y : classes K, y ∈ classNorm K L ∧ y ∈ classNorm K M ∧ s y = q g ∧ t y = q g := by
  let f := (q/a).prod (q/b)
  have hl : IsLocallyConstant f := lc_pair (hq.div h.lc) (hq.div k.lc)
  obtain ⟨F,j,l,m,n,U,hu,_,_⟩ := character_field hl
  have h₁ : U.emb.range ≤ (q/a).ker := fun z hz =>
    congrArg Prod.fst (MonoidHom.mem_ker.mp (show z ∈ f.ker from hu ▸ hz))
  have h₂ : U.emb.range ≤ (q/b).ker := fun z hz =>
    congrArg Prod.snd (MonoidHom.mem_ker.mp (show z ∈ f.ker from hu ▸ hz))
  have h₃ : g ∈ U.emb.range := by
    rw [hu]
    exact Prod.ext (div_eq_one.mpr ha) (div_eq_one.mpr hb)
  have A := h.up U h₁ hq
  have B := k.up U h₂ hq
  have hx : q g ∈ (s.comp (normClass K F)).range := by
    rw [A.range_eq]
    obtain ⟨u,rfl⟩ := h₃
    exact ⟨u,rfl⟩
  obtain ⟨y,hy⟩ := hx
  have hz : normClass K F y ∈ classNorm K F := by rw [← normClass_range];exact ⟨y,rfl⟩
  exact ⟨_,reverse_norm d (hq.div h.lc) V he hc U h₁ hz,
    reverse_norm d (hq.div k.lc) W hf hd U h₂ hz,hy,(DFunLike.congr_fun (B.same A) y).trans hy⟩

lemma slot_norm (d : EveryField.{u}) (hq : IsLocallyConstant q) (V : FieldView K L)
    (he : V.emb.range = q.ker) (hc : commutative K L)
    {v : Place K} {x : Locals v} {g : GK K}
    (hg : NormSymbol.projection _ g = d.theorems.fields.allFields.contribution v x)
    (ha : q g = 1) : placeClass v x ∈ classNorm K L :=
  (modNorm_one _).mp (contains_local d hq V he hc v x ((evaluate_apply _ hg).trans ha))

lemma compare_slot (h : Witness d a s) (k : Witness d b t)
    (V : FieldView K L) (he : V.emb.range = (q/a).ker) (hc : commutative K L)
    (hq : IsLocallyConstant q) (hr : IsLocallyConstant r)
    (hw : Weak d.theorems.fields.allFields r q)
    {f : q.range →* H} (hf : ∀ z ∈ classNorm K L, ∀ x : q.range, s z = x.val → r z = f x)
    {v : Place K} {x : Locals v} {g : GK K}
    (hg : NormSymbol.projection _ g = d.theorems.fields.allFields.contribution v x)
    (hb : b g = q g) (ht : t (placeClass v x) = q g)
    (u : GK K) (hu : q u = q g) (hu' : a u = q g) (hu'' : b u = q g) :
    r (placeClass v x) = f (q.rangeRestrict g) := by
  have hl : IsLocallyConstant (q/b) := hq.div k.lc
  obtain ⟨E,i,j,m,n,W,hw',_,hd⟩ := character_field hl
  obtain ⟨y,hy,hy',hs,hb'⟩ := joined h k V he hc W hw' hd hq
    (hu.trans hu'.symm) (hu.trans hu''.symm)
  have hx := slot_norm d hl W hw' hd hg (div_eq_one.mpr hb.symm)
  exact (k.agree W hw'.le hq hr hw hx hy' (ht.trans (hb'.trans hu).symm)).trans
    (hf y hy _ (hs.trans hu))
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrHasse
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
variable [IsGalois K L]

lemma nr_inc (x : Kˣ) : nr K L (inc K L x) = x ^ finrank K L := by
  apply inc_inj (L:=L)
  have he (s : L ≃ₐ[K] L) : op s (inc K L x) = inc K L x := Units.ext (s.commutes _)
  rw [inc_nr,map_pow]
  simp only [he,Finset.prod_const,Finset.card_univ,IsGalois.card_aut_eq_finrank]

lemma nr_op (s : L ≃ₐ[K] L) (x : Lˣ) : nr K L (op s x) = nr K L x := by
  apply inc_inj (L:=L)
  rw [inc_nr,inc_nr]
  exact Fintype.prod_equiv (Equiv.mulRight s) _ _ (fun _ => rfl)

theorem hasse (d : EveryField.{u}) (hp : (finrank K L).Prime) (x : Kˣ)
    (y : fullGroup L) (hy : normFull K y = Infinity.principal K x) :
    ∃ a : Lˣ, nr K L a = x := by
  let A := (IdeleOrder.support (Induction.diagonal K x)).toFinset
  obtain ⟨S,T,ha,_,h,u,c,t⟩ := spread_large d (commutative_prime hp) A ∅
  have hs : x ∈ unitsAt S := by
    intro v hv
    exact Classical.byContradiction fun e => hv (ha
      ((IdeleOrder.support (Induction.diagonal K x)).mem_toFinset.mpr e))
  obtain ⟨Q,i,r,e⟩ := projection_exists d hp S
  have hm : (⟨x,hs⟩ : unitsAt S) ∈ (h.norm u).range := by
    rw [← e.hasse hp h u c t (prime_bound d K L hp)]
    change r (Infinity.principal K x) = 1
    rw [← hy,e.kills]
  obtain ⟨a,he⟩ := hm
  exact ⟨a.val,congrArg Subtype.val he⟩

lemma real_norm (x : Kˣ) (y : fullGroup L) (hy : normFull K y = Infinity.principal K x)
    (h : y.2 ∈ positives L) (t : L →+* ℝ) : 0 < t (inc K L x).val := by
  have he := normFull_spec (K:=K) y
  rw [hy,extend_diagonal] at he
  have hu := congrArg (infinityAt (complexify t)) he
  rw [product_arch] at hu
  let a (s : L ≃ₐ[K] L) : L →+* ℝ := t.comp s.toRingEquiv.toRingHom
  have hm : (t (inc K L x).val : ℂ) =
      ((∏ s : L ≃ₐ[K] L, realEval (a s) y.2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine (congrArg Units.val hu).trans ?_
    rw [← Units.coeHom_apply,map_prod]
    exact Finset.prod_congr rfl fun s _ => (is_real (a s) y.2).symm
  rw [Complex.ofReal_inj] at hm
  rw [hm]
  exact Finset.prod_pos (fun s _ => h (a s))
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrSupply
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
variable {G H A : Type u} [CommGroup G] [CommGroup H] [CommGroup A]
variable {q a b : GK K →* G} {s t : classes K →* G} {r : classes K →* H}
variable {d : EveryField.{u}}

/-- The required independence of a character from a given finite image. -/
def FullOnKernel (m : GK K →* A) (b : GK K →* G) : Prop :=
  ∀ y ∈ b.range, ∃ g, m g = 1 ∧ b g = y

def Supply (d : EveryField.{u}) (K : Type u) [Field K] [NumberField K]
    (G : Type u) [CommGroup G] : Prop :=
  ∀ {A : Type u} [CommGroup A] (m : GK K →* A), IsLocallyConstant m →
    ∀ (v : Place K) (x : Locals v), lv v x = 1 →
    ∀ (z : G) (n : ℕ), 0 < n → z ^ n = 1 →
    ∃ (b : GK K →* G) (t : classes K →* G), Witness d b t ∧ FullOnKernel m b ∧
      t (placeClass v x) = z ∧
      ∀ g : GK K, NormSymbol.projection _ g = d.theorems.fields.allFields.contribution v x → b g = z

lemma FullOnKernel.align {m : GK K →* A} (h : FullOnKernel m b)
    (g : GK K) (y : G) (hy : y ∈ b.range) : ∃ u, m u = m g ∧ b u = y := by
  obtain ⟨u,hu,he⟩ := h _ (b.range.div_mem hy ⟨g,rfl⟩)
  exact ⟨u*g,by rw [map_mul,hu,one_mul],by rw [map_mul,he,div_mul_cancel]⟩

lemma reference (h : Supply d K G) (hq : IsLocallyConstant q) [IsCyclic q.range]
    (v : Place K) :
    ∃ (a : GK K →* G) (s : classes K →* G), Witness d a s ∧ CoversImage q a := by
  haveI := finite_image hq
  obtain ⟨z,hz⟩ := IsCyclic.exists_generator (α:=q.range)
  obtain ⟨a,s,ha,hm,hs,_⟩ := h q hq v _ (lv_pi v) z.val (Nat.card q.range) Nat.card_pos
    (congrArg Subtype.val (show z ^ Nat.card q.range = 1 from pow_card_eq_one'))
  have hit : z.val ∈ a.range := by rw [← ha.range_eq];exact ⟨_,hs⟩
  refine ⟨a,s,ha,?_⟩
  rintro _ ⟨g,rfl⟩
  apply hm.align g
  obtain ⟨m,hme⟩ := hz (q.rangeRestrict g)
  exact (show z.val ^ m = q g from congrArg Subtype.val hme) ▸ a.range.zpow_mem hit m

lemma coincident (ha : CoversImage q a) (hb : FullOnKernel (q.prod a) b)
    (g : GK K) (h : b g = q g) : ∃ u, q u = q g ∧ a u = q g ∧ b u = q g := by
  obtain ⟨t,ht,ht'⟩ := ha _ ⟨g,rfl⟩
  obtain ⟨u,hu,he⟩ := hb.align t _ ⟨g,h⟩
  exact ⟨u,(congrArg Prod.fst hu).trans ht,(congrArg Prod.snd hu).trans ht',he⟩

lemma uniformizer_test {v : Place K} (r s : Locals v →* H)
    (h : ∀ x, lv v x = 1 → r x = s x) : r = s := by
  let t := r/s
  have ht (x : Locals v) (hx : lv v x = 1) : t x = 1 := div_eq_one.mpr (h _ hx)
  have hp := ht _ (lv_pi v)
  have hu (a : (O v)ˣ) : t (unitsInto (O v) a) = 1 := by
    have he : lv v ((show Locals v from unitsInto (O v) a) * (panel v).uniformizer) = 1 :=
      ((panelVal v).mul _ _).trans (by
        change lv v (unitsInto (O v) a) + lv v (panel v).uniformizer = 1
        rw [lv_unit,lv_pi,zero_add])
    have hh := ht _ he
    rwa [map_mul,hp,mul_one] at hh
  apply div_eq_one.mp
  apply MonoidHom.ext
  intro x
  change t x = 1
  rw [factors t hu,hp,_root_.one_zpow]
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrTransfer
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
variable {G H : Type u} [CommGroup G] [CommGroup H]
variable {q : GK K →* G} {r : classes K →* H}
variable {d : EveryField.{u}}

def Realized (P : LocalSymbols.{u}) (q : GK K →* G) : Prop :=
  ∃ z : classes K →* G, IsLocallyConstant z ∧ Matches P z q

lemma realize_factor {f : q.range →* H}
    (hq : IsLocallyConstant q) (hr : IsLocallyConstant r)
    (hm : Matches d.theorems.fields.allFields r (f.comp q.rangeRestrict))
    (hc : Nat.card r.range = Nat.card q.range) :
    Realized d.theorems.fields.allFields q := by
  haveI := finite_image hq
  have he : r.range = f.range := by
    rw [hm.ranges d (prime_split d) hr ((restrict_image hq).comp f)]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨_,rfl⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨g,rfl⟩ := q.rangeRestrict_surjective x
    exact ⟨g,rfl⟩
  have hi : Function.Bijective f.rangeRestrict := by
    haveI : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
    letI := Fintype.ofFinite f.range
    letI := Fintype.ofFinite q.range
    rw [he] at hc
    exact (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨f.rangeRestrict_surjective,by simpa only [Nat.card_eq_fintype_card] using hc.symm⟩
  let u := MulEquiv.ofBijective f.rangeRestrict hi
  let s := r.codRestrict f.range (fun x => he ▸ ⟨x,rfl⟩)
  have hs : IsLocallyConstant s := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [hr.eventually_eq x] with y hy
    exact Subtype.ext hy
  let j := q.range.subtype.comp u.symm.toMonoidHom
  refine ⟨j.comp s,hs.comp j,?_⟩
  intro v x g hg
  have hx : s (placeClass v x) = u (q.rangeRestrict g) := Subtype.ext (hm _ _ _ hg)
  rw [MonoidHom.comp_apply,hx]
  exact congrArg Subtype.val (u.symm_apply_apply _)

lemma graph_match (D : Supply d K G) (hq : IsLocallyConstant q) [IsCyclic q.range]
    (hr : IsLocallyConstant r) (hw : Weak d.theorems.fields.allFields r q)
    (v₀ : Place K) : ∃ f : q.range →* H,
    Matches d.theorems.fields.allFields r (f.comp q.rangeRestrict) := by
  haveI := finite_image hq
  obtain ⟨a,s,h,ha⟩ := reference D hq v₀
  have hl : IsLocallyConstant (q/a) := hq.div h.lc
  obtain ⟨E,i,j,m,n,V,he,_,hc⟩ := character_field hl
  obtain ⟨f,hf⟩ := graph h V he ha hq hr hw
  have hh : IsLocallyConstant (f.comp q.rangeRestrict) := (restrict_image hq).comp f
  refine ⟨f,(matches_evaluate hh).mpr ?_⟩
  intro v
  suffices rAt r v = localValue d.theorems.fields.allFields hh v from DFunLike.congr_fun this
  apply uniformizer_test
  intro x hx
  obtain ⟨g,hg⟩ := Global.projection_onto _ (d.theorems.fields.allFields.contribution v x)
  rw [evaluate_apply _ hg]
  obtain ⟨b,t,k,hb,ht,hg'⟩ := D (q.prod a) (lc_pair hq h.lc) v x hx (q g) (Nat.card q.range)
    Nat.card_pos (congrArg Subtype.val (show q.rangeRestrict g ^ Nat.card q.range = 1 from pow_card_eq_one'))
  obtain ⟨u,hu,hu',hu''⟩ := coincident ha hb g (hg' g hg)
  exact compare_slot h k V he hc hq hr hw hf hg (hg' g hg) ht u hu hu' hu''

theorem normalize (D : Supply d K G) (hq : IsLocallyConstant q) [IsCyclic q.range]
    (hr : IsLocallyConstant r) (hw : Weak d.theorems.fields.allFields r q)
    (hc : Nat.card r.range = Nat.card q.range) : Realized d.theorems.fields.allFields q := by
  rcases isEmpty_or_nonempty (Place K) with hv|hvv
  · exact ⟨1,(IsLocallyConstant.iff_eventually_eq _).mpr fun _ =>
      Eventually.of_forall fun _ => rfl,fun v => isEmptyElim v⟩
  obtain ⟨f,hf⟩ := graph_match D hq hr hw hvv.some
  exact realize_factor hq hr hf hc
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIHrPositive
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
variable [IsGalois K L] {σ : L ≃ₐ[K] L}

lemma anti (hs : orderOf σ = 2) : ∃ b : L, b ≠ 0 ∧ σ b = -b := by
  have h : ∃ z, σ z ≠ z := by
    by_contra! h
    have ht : σ = 1 := AlgEquiv.ext h
    rw [ht,orderOf_one] at hs
    omega
  obtain ⟨z,hz⟩ := h
  have he : σ (σ z) = z := by
    have he : σ ^ 2 = 1 := hs ▸ pow_orderOf_eq_one σ
    rw [← AlgEquiv.mul_apply,← sq,he]
    rfl
  exact ⟨z - σ z,sub_ne_zero.mpr (Ne.symm hz),by rw [map_sub,he,neg_sub]⟩

lemma adjust_pair (hs : orderOf σ = 2) (a : Lˣ)
    (h : ∀ t : L →+* ℝ, 0 < t (a * op σ a).val) :
    ∃ c : Lˣ, ∀ t : L →+* ℝ, 0 < t (a*c/op σ c).val := by
  obtain ⟨b,hb,hσ⟩ := anti hs
  let S := Finset.univ.filter (fun t : L →+* ℝ => t a.val < 0 ∧ t b < 0)
  obtain ⟨c,hc⟩ := prescribed_signs S
  refine ⟨c,fun t => ?_⟩
  let u : L →+* ℝ := t.comp σ.toRingEquiv.toRingHom
  have h₁ : t ∈ S ↔ t a.val < 0 ∧ t b < 0 := by simp [S]
  have h₂ : u ∈ S ↔ u a.val < 0 ∧ 0 < t b := by
    have hu : u b = -t b := (congrArg t hσ).trans (map_neg _ _)
    simp [S,hu]
  have ha := h t
  rw [Units.val_mul,map_mul] at ha
  change 0 < t a.val * u a.val at ha
  rw [Units.val_div_eq_div_val,Units.val_mul,map_div₀,map_mul]
  change 0 < t a.val * t c.val / u c.val
  rcases mul_pos_iff.mp ha with ⟨ha,ha'⟩|⟨ha,ha'⟩
  · exact div_pos (mul_pos ha ((hc t).2 fun e => not_lt.mpr ha.le (h₁.mp e).1))
      ((hc u).2 fun e => not_lt.mpr ha'.le (h₂.mp e).1)
  rcases lt_or_gt_of_ne ((map_ne_zero t).mpr hb) with htb|htb
  · exact div_pos (mul_pos_of_neg_of_neg ha ((hc t).1 (h₁.mpr ⟨ha,htb⟩)))
      ((hc u).2 fun e => not_lt.mpr htb.le (h₂.mp e).2)
  exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ha
    ((hc t).2 fun e => not_lt.mpr htb.le (h₁.mp e).2)) ((hc u).1 (h₂.mpr ⟨ha',htb⟩))

lemma adjust_positive (hp : (finrank K L).Prime) (a : Lˣ)
    (h : ∀ t : L →+* ℝ, 0 < t (inc K L (nr K L a)).val) :
    ∃ b : Lˣ, nr K L b = nr K L a ∧ ∀ t : L →+* ℝ, 0 < t b.val := by
  rcases hp.eq_two_or_odd with h₂|h₃
  · haveI : Fact (finrank K L).Prime := ⟨hp⟩
    haveI : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card (p:=finrank K L)
      (by rw [Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank])
    obtain ⟨s,hs⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=L ≃ₐ[K] L)
    rw [Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,h₂] at hs
    have he : inc K L (nr K L a) = a * op s a := by
      rw [inc_nr,cyclic_prod hs (h₂.symm.trans (IsGalois.card_aut_eq_finrank K L).symm),
        Finset.prod_range_succ,Finset.prod_range_one,pow_zero,pow_one]
      rfl
    rw [he] at h
    obtain ⟨c,hc⟩ := adjust_pair hs a h
    exact ⟨a*c/op s c,by rw [map_div,map_mul,nr_op,div_eq_iff_eq_mul],hc⟩
  let m := finrank K L / 2
  have hm : finrank K L = 2*m + 1 := by unfold m;omega
  refine ⟨inc K L (nr K L a) / (a^2)^m,?_,?_⟩
  · rw [map_div,nr_inc,map_pow,map_pow,hm,pow_succ',pow_mul,div_eq_iff_eq_mul]
  intro t
  rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,map_div₀,map_pow,map_pow]
  exact div_pos (h t) (pow_pos (sq_pos_of_ne_zero ((map_ne_zero t).mpr a.ne_zero)) _)

lemma hasse_positive (d : EveryField.{u}) (hp : (finrank K L).Prime) (x : Kˣ)
    (y : fullGroup L) (hy : normFull K y = Infinity.principal K x) (h : y.2 ∈ positives L) :
    ∃ a : Lˣ, nr K L a = x ∧ ∀ t : L →+* ℝ, 0 < t a.val := by
  obtain ⟨a,rfl⟩ := hasse d hp x y hy
  exact adjust_positive hp a (real_norm _ y hy h)
end CyclicBound
end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end
