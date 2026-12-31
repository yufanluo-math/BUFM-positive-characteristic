import CoreBatch16104
import CoreBatch00331
import CoreBatch10926
import CoreBatch10918
import CoreBatch10919


-- RedIBInduction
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

variable (N : P.FiniteNorm) (S : AllSymbols P) (B : KummerBase.{u})
include N S B

theorem cyclotomic_descent {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) (m : ℕ)
    {C : Type} [CommGroup C] [Finite C] (p : GK K →* C) (hp : IsLocallyConstant p)
    (hm : Nat.card C ≤ m) (z : AlgebraicClosure K) (hz : IsPrimitiveRoot z n)
    (hfix : ∀ g, p g = 1 → actOn g z = z) : Realizes K n := by
  induction m using Nat.strong_induction_on generalizing K C with
  | h m ih =>
    rcases subsingleton_or_nontrivial C with hC | hC
    · have hi : z ∈ (⊥ : IntermediateField K (AlgebraicClosure K)) := by
        rw [← InfiniteGalois.fixedField_bot,mem_fixedField_iff]
        exact fun g _ => hfix g (Subsingleton.elim _ _)
      obtain ⟨x,hx⟩ := IntermediateField.mem_bot.mp hi
      intro H i f
      exact B K n hn h4 x (IsPrimitiveRoot.of_map_of_injective
        (f:=algebraMap K (AlgebraicClosure K)) (hx.symm ▸ hz)
        (algebraMap K (AlgebraicClosure K)).injective) (H:=H)
    obtain ⟨D,hD,cyc⟩ := BUFM.Kummer.cyclic_factor C
    let u := (QuotientGroup.mk' D).comp p
    have hu : IsLocallyConstant u := hp.comp _
    obtain ⟨L,f,b,a,g,c,V,hV⟩ := with_cyclic u hu
    have hsub (x : GK L) : p (V.emb x) ∈ D := by
      have h : V.emb x ∈ u.ker := by rw [← hV]; exact ⟨x,rfl⟩
      exact (QuotientGroup.eq_one_iff _).mp h
    let t : GK L →* D := (p.comp V.emb).codRestrict D hsub
    have ht : IsLocallyConstant t := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro x
      filter_upwards [(hp.comp_continuous V.continuous).eventually_eq x] with y hy
      exact Subtype.ext hy
    have htfix (x : GK L) (h : t x = 1) : actOn x (V.e z) = V.e z := by
      rw [← V.compat,hfix _ (congrArg Subtype.val h)]
    have hsm : Nat.card D < m := (Single.smaller D hD).trans_le hm
    have step : Realizes L n := by
      intro H i ht'
      exact ih _ hsm (K:=L) t ht le_rfl (V.e z) (hz.map_of_injective V.e.injective) htfix (H:=H)
    intro H i f
    exact descend N (S K) (S L) step (H:=H)

theorem all_laws (K : Type u) [Field K] [NumberField K] : ClassNormLaw P K := by
  apply (S K).law
  intro n hn h4
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) n
  obtain ⟨p,hp,hfix⟩ := Single.cyclo_character K n
  intro H i f
  exact cyclotomic_descent N S B hn h4 _ p hp le_rfl z hz (hfix z hz) (H:=H)

omit N S B in
theorem from_kummer (d : EveryField.{u}) (S : AllSymbols d.theorems.fields.allFields)
    (B : KummerBase.{u}) : FiniteArtin.{u} :=
  (FiniteArtin.iff_global d).mpr (all_laws d.theorems.fields.test.norm S B)

#print axioms from_kummer


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBRadical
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

structure Root (n : ℕ) (a : Kˣ) where
  z : AlgebraicClosure K
  nz : z ≠ 0
  eq : z ^ n = algebraMap K (AlgebraicClosure K) a.val

def root (hn : 0 < n) (a : Kˣ) : Root n a := by
  let hroot := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) a.val) hn
  let z := hroot.choose
  have hz : z ^ n = algebraMap K (AlgebraicClosure K) a.val := hroot.choose_spec
  have h : z ≠ 0 := by
    intro e
    rw [e,zero_pow hn.ne',eq_comm,map_eq_zero_iff _ (algebraMap K _).injective] at hz
    exact a.ne_zero hz
  exact ⟨z,h,hz⟩

def Root.div (x : Root n a) (y : Root n b) : Root n (a/b) where
  z := x.z / y.z
  nz := div_ne_zero x.nz y.nz
  eq := by rw [div_pow,x.eq,y.eq,Units.val_div_eq_div_val,map_div₀]

def value (x : Root n a) (g : GK K) : (AlgebraicClosure K)ˣ :=
  Units.mk0 (actOn g x.z / x.z)
    (div_ne_zero ((map_ne_zero_iff _ (actOn g).injective).mpr x.nz) x.nz)

lemma value_power (x : Root n a) (g : GK K) : value x g ^ n = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  change (actOn g x.z / x.z) ^ n = 1
  rw [div_pow,← map_pow]
  apply (div_eq_one_iff_eq (pow_ne_zero _ x.nz)).mpr
  rw [x.eq,AlgEquiv.commutes]

lemma fixed_unity {L : Type u} [Field L] [Algebra K L] (hn : 0 < n)
    (hζ : IsPrimitiveRoot ζ n) {z : L} (hz : z ^ n = 1) :
    ∃ y : K, algebraMap K L y = z := by
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i,_,hi⟩ := (hζ.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one hz
  exact ⟨ζ ^ i,by rw [map_pow]; exact hi⟩

lemma value_fixed (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (x : Root n a) (g k : GK K) : actOn g (value x k).val = (value x k).val := by
  have he : (value x k).val ^ n = 1 := by rw [← Units.val_pow_eq_pow_val,value_power,Units.val_one]
  obtain ⟨y,hy⟩ := fixed_unity hn hζ he
  rw [← hy,AlgEquiv.commutes]

def character (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (x : Root n a) :
    GK K →* (AlgebraicClosure K)ˣ where
  toFun := value x
  map_one' := Units.ext (div_self x.nz)
  map_mul' g k := by
    apply Units.ext
    rw [Units.val_mul]
    have hk : actOn g (actOn k x.z / x.z) = (value x k).val := value_fixed hn hζ x g k
    rw [map_div₀] at hk
    change actOn g (actOn k x.z) / x.z = (actOn g x.z / x.z) * (value x k).val
    rw [← hk,mul_comm,div_mul_div_cancel₀ ((map_ne_zero_iff _ (actOn g).injective).mpr x.nz)]

lemma locally (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (x : Root n a) :
    IsLocallyConstant (character hn hζ x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(NormSymbol.radical_lc x.z).eventually_eq g] with h hh
  exact Units.ext (congrArg (· / x.z) hh)

lemma fixed_ratio (x : Root n a) (y : Root n b) (g : GK K) :
    value x g = value y g ↔ actOn g (x.z / y.z) = x.z / y.z := by
  rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff _ (actOn g).injective).mpr y.nz) y.nz]
  rw [Units.ext_iff]
  change actOn g x.z / x.z = actOn g y.z / y.z ↔ _
  rw [div_eq_div_iff x.nz y.nz,mul_comm x.z]

lemma separate (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (x : Root n a) (y : Root n b) (h : character hn hζ x = character hn hζ y) :
    ∃ r : Kˣ, r ^ n = a/b := by
  have hx : (x.div y).z ∈ (⊥ : IntermediateField K (AlgebraicClosure K)) := by
    rw [← InfiniteGalois.fixedField_bot,IntermediateField.mem_fixedField_iff]
    exact fun g _ => (fixed_ratio x y g).mp (DFunLike.congr_fun h g)
  obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp hx
  have hr0 : r ≠ 0 := fun e => (x.div y).nz (by rw [← hr,e,map_zero])
  refine ⟨Units.mk0 r hr0,Units.ext ?_⟩
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [Units.val_pow_eq_pow_val,Units.val_mk0,map_pow,hr,(x.div y).eq]

end Radical


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBLocalRoots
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

variable {v : Place K} {l : RootIdeal K}

lemma local_action (hn : 0 < n) (C : Chart v l) (x : Root n a)
    (hv : IsUnit (n : O v))
    (hu : ∃ u : (O v)ˣ, PlaceRing.atField v a.val = into (O v) u.val)
    (σ : LocalGroup (O v)) (hσ : ResiduePower (O v) σ 1) : value x (C.ρ σ) = 1 := by
  apply Units.ext
  apply (div_eq_one_iff_eq x.nz).mpr
  apply C.i.injective
  rw [← C.ρ_apply]
  apply fixed_local hn hv _ _ σ hσ
  obtain ⟨u,hu⟩ := hu
  refine ⟨u,?_⟩
  rw [← map_pow,x.eq,C.onK,ground,RingHom.comp_apply,hu]
  rfl

lemma local_power (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (C : Chart v l)
    (x : Root n a) (h : ∃ y : (FractionRing (O v))ˣ, y ^ n = Units.map
      (PlaceRing.atField v).toMonoidHom a) (g : LocalGroup (O v)) :
    actOn (C.ρ g) x.z = x.z := by
  obtain ⟨y,hy⟩ := h
  let j := algebraMap (FractionRing (O v)) (Ω v)
  have hy' : y.val ^ n = PlaceRing.atField v a.val := by
    rw [← Units.val_pow_eq_pow_val,hy]
    rfl
  have hu : (C.i x.z / j y.val) ^ n = 1 := by
    rw [div_pow,← map_pow,← map_pow,x.eq,C.onK,hy']
    exact div_self ((map_ne_zero_iff _ (ground v).injective).mpr a.ne_zero)
  haveI : NeZero n := ⟨hn.ne'⟩
  have hζ' := (hζ.map_of_injective (PlaceRing.atField v).injective).map_of_injective j.injective
  obtain ⟨k,_,hk⟩ := hζ'.eq_pow_of_pow_eq_one hu
  let b := PlaceRing.atField v ζ ^ k
  have hb : j b = C.i x.z / j y.val := by rw [show b = PlaceRing.atField v ζ ^ k from rfl,map_pow]; exact hk
  have he : C.i x.z = j (b * y.val) := by
    rw [map_mul,hb,div_mul_cancel₀]
    exact (map_ne_zero_iff _ j.injective).mpr y.ne_zero
  apply C.i.injective
  rw [← C.ρ_apply,he]
  exact g.commutes _

lemma local_pair (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (C : Chart v l)
    (x : Root n a) (y : Root n b)
    (h : ∃ t : (FractionRing (O v))ˣ, t ^ n = Units.map (PlaceRing.atField v).toMonoidHom (a/b))
    (g : LocalGroup (O v)) : value x (C.ρ g) = value y (C.ρ g) :=
  (fixed_ratio x y _).mpr (local_power hn hζ C (x.div y) h g)

end Radical


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBRadicalArtin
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

variable {S : Finset (Place K)}
variable (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)

def Transfer (P : LocalSymbols.{u}) (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (a : Kˣ)
    (r : classes K →* (AlgebraicClosure K)ˣ) : Prop :=
  IsLocallyConstant r ∧ Matches P r (character hn hζ (root hn a))

theorem transfers (R : Symbols P K) (a : Kˣ) :
    ∃ r, Transfer P hn hζ a r ∧ ∀ x, r x ^ n = 1 := by
  obtain ⟨r,hr,hm,_,he⟩ := R.to_classes _ (locally hn hζ (root hn a))
  refine ⟨r,⟨hr,hm⟩,?_⟩
  intro x
  have hx : r x ∈ (character hn hζ (root hn a)).range := by rw [← he]; exact ⟨x,rfl⟩
  obtain ⟨g,hg⟩ := hx
  rw [← hg]
  exact value_power (root hn a) g

variable {hn hζ}
variable {r s : classes K →* (AlgebraicClosure K)ˣ}

lemma Transfer.supported (h : Transfer P hn hζ a r) (ha : SUnit S a) (hc : Coprime S n) :
    Supported S r := by
  intro v hv u
  obtain ⟨z,hz⟩ := (localPart_zero _ _).mp (ha v hv)
  rw [local_principal] at hz
  obtain ⟨τ,hτ,hp⟩ := ((P.localMap (O v)).image ((P.localMap (O v)).art (unitsInto (O v) u))).mp
    ⟨u,rfl⟩
  have ht := projected_at (chart v).2 (x:=unitsInto (O v) u) (P:=P) hp
  rw [h.2 v _ _ ht]
  exact local_action hn (chart v).2 (root hn a) (hc v hv)
    ⟨z,congrArg Units.val hz⟩ τ hτ

lemma Transfer.local_eq (ha : Transfer P hn hζ a r) (hb : Transfer P hn hζ b s)
    {v : Place K} (hv : ∃ t : Locals v, t ^ n = localization v (a/b)) (x : Locals v) :
    r (placeClass v x) = s (placeClass v x) := by
  obtain ⟨τ,hτ⟩ := Global.projection_onto _ ((P.localMap (O v)).art x)
  have ht := projected_at (chart v).2 (P:=P) (x:=x) hτ
  rw [ha.2 v _ _ ht,hb.2 v _ _ ht]
  exact local_pair hn hζ (chart v).2 (root hn a) (root hn b) hv τ

lemma Transfer.inject (R : Symbols P K) (ha : Transfer P hn hζ a r)
    (hb : Transfer P hn hζ b r) : ∃ y : Kˣ, y ^ n = a/b := by
  apply separate hn hζ (root hn a) (root hn b)
  apply R.agree (locally hn hζ _) (locally hn hζ _)
  intro v x
  obtain ⟨g,hg⟩ := Global.projection_onto _ (P.contribution v x)
  exact ⟨g,hg,(ha.2 _ _ _ hg).symm.trans (hb.2 _ _ _ hg)⟩

end Radical


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBFamilies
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

variable {H : Type u} [CommGroup H] {r : classes K →* H}
variable {S : Finset (Place K)}

open Counting
namespace Radical

variable {I : Type u} [Finite I] {n : ℕ} {ζ : K}
variable (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
variable {f : I → Kˣ} {ρ : I → classes K →* (AlgebraicClosure K)ˣ}

def gather {G A : Type u} [Group G] [CommGroup A] (ρ : I → G →* A) :
    G →* (I → A) where
  toFun x i := ρ i x
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem gather_lc {G A : Type u} [Group G] [CommGroup A] [TopologicalSpace G]
    {σ : I → G →* A} (h : ∀ i, IsLocallyConstant (σ i)) :
    IsLocallyConstant (gather σ) := smooth_pi _ h

theorem gather_supported {A : Type u} [CommGroup A] {σ : I → classes K →* A}
    (h : ∀ i, Supported S (σ i)) : Supported (H:=I → A) S (gather (G:=classes K) (A:=A) σ) :=
  fun v hv u => funext fun i => h i v hv u

variable {hn hζ}

lemma local_separated (R : Symbols P K) (hc : IsEmpty (K →+* ℝ)) (hS : Covers S)
    (hρ : ∀ i, Transfer P hn hζ (f i) (ρ i)) (hu : ∀ i, Supported S (ρ i))
    (hf : Separated n f) : Separated n (fun i => atPlaces S (f i)) := by
  rintro i j ⟨x,hx⟩
  have he : ρ i = ρ j := by
    apply atPlaces_ext (hρ i).1 (hρ j).1 hc hS (hu i) (hu j)
    intro v y
    apply (hρ i).local_eq (hρ j) _ y
    refine ⟨x v,?_⟩
    rw [← atPlaces_eval, map_div,← hx]
    rfl
  apply hf
  exact (hρ i).inject R (he.symm ▸ hρ j)


lemma separate_of_transfer (R : Symbols P K) (hρ : ∀ i, Transfer P hn hζ (f i) (ρ i))
    (hf : Separated n f) (i j : I) (he : ∀ x, ρ i x = ρ j x) : i = j := by
  have heq : ρ i = ρ j := MonoidHom.ext he
  exact hf i j ((hρ i).inject R (heq.symm ▸ hρ j))

def family (ρ : I → classes K →* (AlgebraicClosure K)ˣ) :
    classes K →* (I → (AlgebraicClosure K)ˣ) :=
  gather (G:=classes K) (A:=(AlgebraicClosure K)ˣ) ρ

lemma gathered (hρ : ∀ i, Transfer P hn hζ (f i) (ρ i)) :
    IsLocallyConstant (family ρ) ∧ ∃ q : GK K →* (I → (AlgebraicClosure K)ˣ), IsLocallyConstant q ∧ Matches P (family ρ) q := by
  refine ⟨gather_lc (G:=classes K) (A:=(AlgebraicClosure K)ˣ) (σ:=ρ)
    (fun i => (hρ i).1),?_⟩
  let t (i : I) := character hn hζ (root hn (f i))
  let q := gather (G:=GK K) (A:=(AlgebraicClosure K)ˣ) t
  have hq : IsLocallyConstant q := gather_lc (G:=GK K) (A:=(AlgebraicClosure K)ˣ)
    (σ:=t) (fun i => locally hn hζ (root hn (f i)))
  exact ⟨q,hq,fun v x g hg => funext fun i => (hρ i).2 v x g hg⟩

lemma sharpen_gather (R : Symbols P K) (hr : IsLocallyConstant r)
    (hρ : ∀ i, Transfer P hn hζ (f i) (ρ i))
    (hp : Finite (r.prod (family ρ)).range ∧ Nat.card (r.prod (family ρ)).range ≤ Nat.card I)
    (hf : Separated n f) : NormGroup r.ker := by
  obtain ⟨hu,q,hq,hm⟩ := gathered hρ
  have hk : (family ρ).ker ≤ r.ker := Counting.paired_kernel
    (G:=classes K) (A:=AlgebraicClosure K) (H:=H) (I:=I) r (family ρ)
    (separate_of_transfer R hρ hf) hp
  exact Counting.sharpen (G:=I → (AlgebraicClosure K)ˣ) (H:=H)
    (r:=family ρ) (q:=q) (f:=r) R hu hq hm hr hk

end Radical


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBCriterion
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

variable {H : Type u} [CommGroup H] {r : classes K →* H}
variable {S : Finset (Place K)}

open Counting Radical
variable {n : ℕ} {ζ : K} {I : Type u} [Finite I] [Nonempty I]

lemma joint_bound (hc : IsEmpty (K →+* ℝ)) (hS : Covers S) (hr : IsLocallyConstant r)
    (hu : Supported S r) (hp : ∀ x, r x ^ n = 1)
    {f : I → Kˣ} (hs : ∀ i, SUnit S (f i))
    (hf : Separated n (fun i => atPlaces S (f i)))
    (hw : Covered n (Nat.card I * Nat.card I) (Window S)) :
    Finite r.range ∧ Nat.card r.range ≤ Nat.card I := by
  rw [← window_range hr hc hS hu]
  exact hw.range_bound hf (r.comp (standard S)) (fun x => hp _)
    (fun i => atPlaces_kernel hr hc hu (hs i))

lemma joint_sharpen (R : Symbols P K) (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (hc : IsEmpty (K →+* ℝ)) (hS : Covers S) (ht : Coprime S n)
    (hr : IsLocallyConstant r) (hu : Supported S r) (hp : ∀ x, r x ^ n = 1)
    {f : I → Kˣ} (hs : ∀ i, SUnit S (f i)) (hf : Separated n f)
    (hw : Covered n (Nat.card I * Nat.card I) (Window S)) : NormGroup r.ker := by
  choose ρ hρ hpow using (fun i => transfers hn hζ R (f i))
  have hu' (i : I) := (hρ i).supported (hs i) ht
  have he := local_separated R hc hS hρ hu' hf
  let g := Radical.family ρ
  have hg : IsLocallyConstant g := gather_lc (G:=classes K) (A:=(AlgebraicClosure K)ˣ) (σ:=ρ) (fun i => (hρ i).1)
  have hsg : Supported S g := gather_supported (K:=K) (A:=(AlgebraicClosure K)ˣ) (σ:=ρ) hu'
  refine sharpen_gather R hr hρ ?_ hf
  have hs' : Supported S (r.prod g) := by
    intro v hv z
    exact Prod.ext (hu v hv z) (hsg v hv z)
  have hpow' (a : classes K) : (r.prod g) a ^ n = 1 :=
    Prod.ext (hp a) (funext fun i => hpow i a)
  exact joint_bound (r:=r.prod g) (f:=f) hc hS (hr.prodMk hg) hs' hpow' hs he hw

def half (K : Type u) [Field K] [NumberField K] (n : ℕ) (S : Finset (Place K)) :=
  n ^ (NumberField.Units.rank K + 1 + S.card)

theorem kummer (R : Symbols P K) (hn : 0 < n) (h4 : 4 ∣ n) (hζ : IsPrimitiveRoot ζ n)
    (bound : ∀ S : Finset (Place K), Covered n (half K n S * half K n S) (Window S)) :
    Realizes K n := by
  intro H g d r hr hp
  obtain ⟨S,hS,ht,hu⟩ := suitable hn hr
  obtain ⟨I,fI,hI,f,hc,hs,hf⟩ := many hn hζ S
  refine joint_sharpen R hn hζ (no_real hn h4 hζ) hS ht hr hu hp hs hf ?_
  rw [hc]
  exact bound S


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBExistence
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


theorem kummer_base (S : AllSymbols P) : KummerBase.{u} := by
  intro K _ _ n hn h4 ζ hζ H g f r hr hp
  exact kummer (S K) hn h4 hζ (fun T => covered_window T hn (Counting.no_real hn h4 hζ)) r hr hp
theorem AllSymbols.full (d : EveryField.{u}) (S : AllSymbols d.theorems.fields.allFields) : FiniteArtin.{u} :=
  from_kummer d S (kummer_base S)
theorem iff_symbols (d : EveryField.{u}) : FiniteArtin.{u} ↔ AllSymbols d.theorems.fields.allFields := by
  refine ⟨?_,AllSymbols.full d⟩
  intro h K _ _
  exact ClassNormLaw.symbols ((FiniteArtin.iff_global d).mp h K)
#print axioms kummer_base
#print axioms AllSymbols.full
#print axioms iff_symbols


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- RedIBArithmetic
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


/-- Exactly the first field of `ArithmeticClasses`, over all number fields. -/
def ArithmeticSymbols.{a} : Prop :=
  ∀ (K : Type a) [Field K] [NumberField K]
    (L : Type a) [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    commutative K L → ∃ Z : FieldView K L,
    InQuotient (T:=(L ≃ₐ[K] L)) (classNorm K L) (AtFiniteLayers Z)

theorem ArithmeticSymbols.geometric (d : EveryField.{u}) (S : ArithmeticSymbols.{u}) :
    AllSymbols d.theorems.fields.allFields := by
  intro K _ _ L _ _ _ _ Z hc
  obtain ⟨Y,hY⟩ := S K L hc
  have hQ : InQuotient (T:=(L ≃ₐ[K] L)) (classNorm K L) (fun f ↦
      ∀ (v : Place K) (x : (panel v).Fˣ) (σ : GK K),
        projection (GK K) σ = d.theorems.fields.allFields.contribution v x →
        f (project K (finitePart K (slot v x))) = Step.restriction Z σ) := by
    refine hY.inverse ?_
    intro f hf v x σ hσ
    obtain ⟨A,e,he,ha⟩ := hf v
    obtain ⟨g,hg,hr⟩ := (d (O v)).arithmetic A he x
    have hg' : projection _ ((chart v).2.ρ g) = d.theorems.fields.allFields.contribution v x :=
      congrArg (mapAb (chart v).2.ρ (chart v).2.cont) hg
    have h₀ := ha x g⁻¹ hr
    rw [map_inv,map_inv] at h₀
    exact ((congrArg Inv.inv h₀).trans (inv_inv _)).trans
      (unique_symbol Y Z hc (hg'.trans hσ.symm))
  obtain ⟨r,hl,hr,hq,hk⟩ := hQ.pull
  exact ⟨r,⟨hl,hr,hq⟩,Subgroup.ext hk⟩

theorem ArithmeticSymbols.full (d : EveryField.{u}) (S : ArithmeticSymbols.{u}) :
    FiniteArtin.{u} :=
  AllSymbols.full d (ArithmeticSymbols.geometric d S)

theorem iff_arithmetic (d : EveryField.{u}) : FiniteArtin.{u} ↔ ArithmeticSymbols.{u} :=
  ⟨fun h K _ _ ↦ (h K).symbol, ArithmeticSymbols.full d⟩

#print axioms ArithmeticSymbols.full
#print axioms iff_arithmetic


end Fundamental
end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end
