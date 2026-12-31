import CoreBatch10275
import CoreBatch10270
import CoreBatch10278
import CoreBatch00296
import CoreBatch10261
import CoreBatch00741
import BUFM.PlaceRestriction


-- Positive.StrongLocalChange
section




/-! # Strong base change on the finite local parameters -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

/-- Projections of the local parameters of a cuspidal representation.
The first coordinate consists of the power sums of the normalized
Satake parameters. It is read only outside a finite set. -/
structure Packet (N : Type u) [Field N] (n : ℕ) where
  powerSum : Place N → ℕ → ℂ
  finitePart : WeilInertia N n

def inertiaMap (Z : FieldView N K) (w : RootIdeal K) :
    inertia w →* inertia (Z.pullPrime w) where
  toFun x := ⟨Z.emb x.val,Z.inert_down x.prop⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

structure Strong (Z : FieldView N K) (P : Packet N n) (T : Packet K n) : Prop where
  powers : AtGood fun z : Frobenius K ↦ ∀ d, 0 < d →
    Primes.norm z.v = Primes.norm (Reduction.below N z.v) ^ d →
    ∀ m, 0 < m → T.powerSum z.v m = P.powerSum (Reduction.below N z.v) (d*m)
  inertia : ∀ v w (hw : Above w v), ∃ b : GL (Fin n) ℂ, ∀ g : Primes.inertia w,
    T.finitePart.act v w hw g =
      b * P.finitePart.act _ _ (Z.above_below hw) (inertiaMap Z w g) * b⁻¹

variable {P : Packet N n} {T : Packet K n}

theorem Strong.kernel (h : Strong Z P T) (g : GK K) (hg : P.finitePart.clean (Z.emb g)) :
    T.finitePart.clean g := by
  intro v w hw hi
  obtain ⟨b,hb⟩ := h.inertia v w hw
  have he : P.finitePart.act _ _ (Z.above_below hw) (inertiaMap Z w ⟨g,hi⟩) = 1 :=
    hg _ _ (Z.above_below hw) (Z.inert_down hi)
  rw [hb,he,mul_one,mul_inv_cancel]

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.TracesOnRestriction
section


/-! # Transport of all unramified power sums to a larger field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

structure Matches (c : Coefficient.Comparison V.D) (P : Packet N (Fintype.card ι))
    (r : GK N →* GL ι V.D) : Prop where
  adic : ∀ n, IsLocallyConstant (modLevel r n)
  powers : AtGood fun z : Frobenius N ↦ Primes.Unramified r z.v ∧ ∀ m, 0 < m →
    algebraMap V.D (Coefficient.Closure V.D) (r (z.φ⁻¹ ^ m)).val.trace = c.j (P.powerSum z.v m)

omit [CharZero V.D] [Fact p.Prime] in
theorem Matches.restrict (h : Matches c P r) (b : Strong Z P T) :
    Matches c T (r.comp Z.emb) := by
  refine ⟨fun n ↦ (h.adic n).comp_continuous Z.continuous,?_⟩
  obtain ⟨S,hS,hs⟩ := h.powers
  obtain ⟨U,hU,hu⟩ := b.powers
  refine ⟨_,(above_finite (L := K) hS).union hU,fun z hz ↦ ?_⟩
  obtain ⟨f,d,hd,he,hn,hr⟩ := RelativeFrobenius.downstairs Z z
  obtain ⟨ha,hb⟩ := hs f (by rw [he]; exact fun hx ↦ hz (Or.inl hx))
  rw [he] at hn ha hb
  refine ⟨fun w hw g hg ↦ ha _ (Z.above_below hw) _ (Z.inert_down hg),fun m hm ↦ ?_⟩
  rw [hu z (fun hx ↦ hz (Or.inr hx)) d hd hn m hm, ← hb _ (Nat.mul_pos hd hm)]
  rw [map_pow, hr r (by rw [he]; exact ha), pow_mul, ← map_pow]

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.BaseChangeCharacter
section


/-! # The faithful idèle class character on a prime degree quotient -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

omit [NumberField N] [NumberField K] in
theorem onto [IsGalois N K] (R : FieldView N K) :
    ∃ q : GK N →* (K ≃ₐ[N] K), Function.Surjective q ∧ q.ker = R.emb.range := by
  letI : Algebra K (AlgebraicClosure N) := R.subfield.toRingHom.toAlgebra
  letI : IsScalarTower N K (AlgebraicClosure N) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (R.subfield.commutes x).symm
  let q : GK N →* (K ≃ₐ[N] K) := AlgEquiv.restrictNormalHom K
  refine ⟨q, AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure N), ?_⟩
  ext g
  rw [MonoidHom.mem_ker,R.mem_range]
  have he (x : K) : R.subfield (q g x) = actOn g (R.subfield x) :=
    (actOn g).restrictNormal_commutes K x
  constructor
  · intro h x
    rw [← he,h]
    rfl
  intro h
  apply AlgEquiv.ext
  intro x
  exact R.subfield.injective ((he x).trans (h x))


theorem character [IsGalois N K] (Z : FieldView N K) (hp : (finrank N K).Prime) :
    ∃ χ : GK N →* ℂˣ, χ ≠ 1 ∧ χ.ker = Z.emb.range := by
  obtain ⟨q,hq,he⟩ := onto Z
  let d := finrank N K
  haveI : Fact d.Prime := ⟨hp⟩
  haveI : NeZero d := ⟨hp.ne_zero⟩
  have hw : Fintype.card (K ≃ₐ[N] K) = d := IsGalois.card_aut_eq_finrank N K
  haveI : Nontrivial (K ≃ₐ[N] K) :=
    Fintype.one_lt_card_iff_nontrivial.mp (hw.symm ▸ hp.one_lt)
  let e : (K ≃ₐ[N] K) ≃* rootsOfUnity d ℂ :=
    mulEquivOfPrimeCardEq (p := d) (by rw [Nat.card_eq_fintype_card,hw])
      (by rw [Nat.card_eq_fintype_card,Complex.card_rootsOfUnity])
  let f := (rootsOfUnity d ℂ).subtype.comp e.toMonoidHom
  have hi : Function.Injective f := Subtype.val_injective.comp e.injective
  refine ⟨f.comp q,?_,?_⟩
  · intro h
    obtain ⟨x,hx⟩ := exists_ne (1 : K ≃ₐ[N] K)
    obtain ⟨g,rfl⟩ := hq x
    exact hx (hi ((DFunLike.congr_fun h g).trans (map_one f).symm))
  rw [← he]
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, ← map_one f,
    hi.eq_iff]

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.BaseChangeVanishing
section


/-! # Self-twists force trace vanishing off the cyclic kernel -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

/-- The degree-one power sum in a packet fixed by an automorphic twist. -/
def FixedBy (P : Packet N n) (χ : GK N →* ℂˣ) : Prop :=
  AtGood fun z : Frobenius N ↦
    (χ z.φ⁻¹).val * P.powerSum z.v 1 = P.powerSum z.v 1

omit [CharZero V.D] [Fact p.Prime] [NumberField N] [NumberField K] in
theorem Matches.vanishing (h : Matches c P r) {χ : GK N →* ℂˣ} (hn : χ ≠ 1)
    (he : χ.ker = Z.emb.range) (ha : FixedBy P χ) : Vanishing Z r := by
  let χ' : GK N →* ULift.{u} ℂˣ := MulEquiv.ulift.symm.toMonoidHom.comp χ
  refine ⟨ULift.{u} ℂˣ,inferInstance,χ',?_,?_,?_⟩
  · intro h'
    exact hn (MonoidHom.ext fun g ↦ congrArg ULift.down (DFunLike.congr_fun h' g))
  · rw [← he]
    intro g hg
    exact congrArg ULift.up (MonoidHom.mem_ker.mp hg)
  obtain ⟨S,hS,hs⟩ := h.powers.pair ha
  refine ⟨S,hS,fun z hz hx ↦ ?_⟩
  have nh : (χ z.φ⁻¹).val ≠ 1 := fun e ↦ hx (congrArg ULift.up (Units.ext e))
  obtain ⟨⟨_,hm⟩,ht⟩ := hs z hz
  have hv : P.powerSum z.v 1 = 0 := by
    by_contra hh
    exact nh (mul_right_cancel₀ hh (ht.trans (one_mul _).symm))
  specialize hm 1 Nat.one_pos
  rw [pow_one,hv,map_zero] at hm
  exact closure_injective V.D (hm.trans (map_zero _).symm)

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.CuspidalPackets
section


/-! # Cyclic base change with unramified and ramified parameters kept separate -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

/-- The spectra of weight-zero conjugate self-dual cuspidal representations
whose components above p are twists of Steinberg. -/
structure Packets.{a} where
  cusp : ∀ {L N : Type a} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N],
    FieldView L N → (p : ℕ) → {n : ℕ} → Packet N n → Prop

namespace Packets
variable (D : Packets.{u})

/-- Projected form of Arthur--Clozel, Chapter 3, Theorems 4.2(a) and 5.1,
with local Langlands compatibility. A nonzero trace off the norm kernel
already rules out the self-twist. Degree one is change of realization. -/
def strongChange : Prop :=
  ∀ {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K]
    [Algebra A K] [IsGalois N K] {p : ℕ} [Fact p.Prime] {n : ℕ} (Q : FieldView L N)
    (W : FieldView A K) (Z : FieldView N K) {P : Packet N n}, CM Q → CM W → 0 < n →
    D.cusp Q p P → (finrank N K = 1 ∨
      ((finrank N K).Prime ∧ ∃ χ : GK N →* ℂˣ, χ.ker = Z.emb.range ∧ ¬ FixedBy P χ)) →
    ∃ T : Packet K n, D.cusp W p T ∧ Strong Z P T

def spectrum (A₀ : Spectra.{u}) : WeilSpectrum A₀ where
  occurs := fun {p} _ {_ N} _ _ _ _ _ {ι} _ _ {V} _ Q _ r T ↦
    ∃ (c : Coefficient.Comparison V.D) (P : Packet N (Fintype.card ι)),
      D.cusp Q p P ∧ Matches c P r ∧ P.finitePart = T

end Packets

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.PacketsUnderRestriction
section


/-! # Derivation of the cyclic step of the soluble tower -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

theorem Packets.cyclic (D : Packets.{u}) (h : D.strongChange) (A₀ : Spectra.{u}) :
    (D.spectrum A₀).cyclic := by
  intro p _ L N A K _ _ _ _ _ _ _ _ _ _ _ _ ι _ _ _ V _ Q W Z κ r S hQ hW hd hx
  obtain ⟨c,P,hP,hr,rfl⟩ := hx
  by_cases b : Vanishing Z r
  · exact Or.inr b
  have he : finrank N K = 1 ∨ ((finrank N K).Prime ∧
      ∃ χ : GK N →* ℂˣ, χ.ker = Z.emb.range ∧ ¬ FixedBy P χ) := by
    rcases hd with hd|hd
    · exact Or.inl hd
    obtain ⟨χ,hn,hχ⟩ := character Z hd
    exact Or.inr ⟨hd,χ,hχ,fun hb ↦ b (hr.vanishing hn hχ hb)⟩
  obtain ⟨T,hT,ht⟩ := h Q W Z hQ hW (Fintype.card_pos (α := ι)) hP he
  exact Or.inl ⟨T.finitePart,⟨c,T,hT,hr.restrict ht,rfl⟩,ht.kernel⟩

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.LatticePowerSums
section



/-! # Local power sums in a conjugate integral realization -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {E : Type u} [Field E] [TopologicalSpace E] {i : ℤ_[p] →+* E}
    {j : FractionRing V.D →+* E} {s : GK N →* GL ι E} {B : GL ι E}

structure Association (C : AdicField i) (P : Packet N (Fintype.card ι))
    (s : GK N →* GL ι E) : Prop where
  continuous : Continuous fun g ↦ (s g).val
  powers : AtGood fun z : Frobenius N ↦ Primes.Unramified s z.v ∧ ∀ m, 0 < m →
    (s (z.φ⁻¹ ^ m)).val.trace = C.fromC (P.powerSum z.v m)

omit [CharZero V.D] [Fact p.Prime] [NumberField N] [TopologicalSpace E] in
theorem unramified (hb : ∀ g, B * scalarExtension j r g * B⁻¹ = s g)
    {v : Place N} (h : Primes.Unramified s v) : Primes.Unramified r v := by
  intro w hw g hg
  let f := j.comp (inc V)
  have hi : Function.Injective f := j.injective.comp (IsFractionRing.injective V.D _)
  have he : B * scalarExtension j r g * B⁻¹ = B * 1 * B⁻¹ := by
    rw [hb, h w hw g hg, mul_one, mul_inv_cancel]
  have ht : f.mapMatrix (r g).val = f.mapMatrix (1 : Matrix ι ι V.D) := by
    rw [map_one]
    exact congrArg Units.val (mul_left_cancel (mul_right_cancel he))
  exact Units.ext (Matrix.ext fun i k ↦ hi (congrArg (fun a ↦ a i k) ht))

omit [CharZero V.D] [Fact p.Prime] [NumberField N] [TopologicalSpace E] in
theorem trace_identity (hb : ∀ g, B * scalarExtension j r g * B⁻¹ = s g) (g : GK N) :
    (s g).val.trace = j (inc V (r g).val.trace) := by
  rw [← hb, Units.val_mul, Units.val_mul, Matrix.trace_units_conj]
  exact trace_mapped (j.comp (inc V)) _

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.PacketsFromLattices
section


/-! # From an attached cuspidal representation to its finite parameter data -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {E : Type u} [Field E] [TopologicalSpace E] {i : ℤ_[p] →+* E}
    {j : FractionRing V.D →+* E} {s : GK N →* GL ι E} {B : GL ι E}

omit [NumberField N] in
theorem Association.matches_lattice [IsAlgClosed E] [IsTopologicalRing E]
    {C : AdicField (j.comp ((inc V).comp κ))} (h : Association C P s)
    (hb : ∀ g, B * scalarExtension j r g * B⁻¹ = s g) :
    ∃ c : Coefficient.Comparison V.D, Matches c P r := by
  obtain ⟨c,e,he,hc⟩ := C.comparison
  obtain ⟨S,hS,hs⟩ := h.powers
  refine ⟨c,C.lattice h.continuous hb,S,hS,fun z hz ↦ ?_⟩
  obtain ⟨hr,ht⟩ := hs z hz
  refine ⟨unramified hb hr,fun m hm ↦ ?_⟩
  rw [hc,← ht m hm,trace_identity hb,he,base_eval]

namespace Packets
variable (D : Packets.{u})

def collection : Collection.{u} where
  attached := fun {p} _ {_ N E} _ _ _ _ _ _ _ _ _ _ {ι} _ _ Q i s ↦
    IsTopologicalRing E ∧ Semisimple s.range ∧
      ∃ (C : AdicField i) (P : Packet N (Fintype.card ι)), D.cusp Q p P ∧ Association C P s

def projections (A₀ : Spectra.{u}) : Spectra.{u} where
  polarized := A₀.polarized
  selfDual := D.collection
  real := A₀.real

theorem lift (A₀ : Spectra.{u}) : (D.spectrum (D.projections A₀)).lift := by
  intro p _ L N _ _ _ _ _ ι _ _ V _ Q κ r _ h
  obtain ⟨E,_,_,_,_,_,j,s,⟨hE,_,C,P,hP,hs⟩,B,hb⟩ := h
  obtain ⟨c,hc⟩ := hs.matches_lattice hb
  exact ⟨P.finitePart,c,P,hP,hc,rfl⟩

end Packets

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.PacketTraceAgreement
section



/-! # Trace agreement at every group element from agreement at good primes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

/-- The Galois representation attached to a packet for the comparison c.
At almost all places only the first power sum is required here. -/
structure Attached (c : Coefficient.Comparison V.D) (P : Packet N (Fintype.card ι))
    (t : GK N →* GL ι (Coefficient.Closure V.D)) : Prop where
  semi : Semisimple t.range
  continuous : letI := Valued.mk' c.A.valuation
               Continuous fun g ↦ (t g).val.trace
  traces : AtGood fun z : Frobenius N ↦ (t z.φ⁻¹).val.trace = c.j (P.powerSum z.v 1)

omit [CharZero V.D] [Fact p.Prime] in
theorem Matches.all (h : Matches c P r) (a : Attached c P t)
    (C : Chebotarev N) (g : GK N) :
    (scalarExtension (base V) r g).val.trace = (t g).val.trace := by
  letI := Valued.mk' c.A.valuation
  obtain ⟨S,hS,hs⟩ := h.powers.pair a.traces
  refine dense_equality C ((Coefficient.adic c).continuous h.adic) a.continuous hS ?_ g
  intro z hz
  obtain ⟨⟨_,ht⟩,he⟩ := hs z hz
  specialize ht 1 Nat.one_pos
  rw [pow_one] at ht
  change ((base V).comp (inc V) |>.mapMatrix (r z.φ⁻¹).val).trace = _
  rw [trace_mapped,RingHom.comp_apply, base_eval, ht]
  exact he.symm

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.PacketLocalTransfer
section


/-! # Kernel inclusion and preservation of all local characteristic polynomials -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

variable [Nonempty ι]

omit [Fact p.Prime] in
theorem Matches.kernel (h : Matches c P r) (a : Attached c P t)
    (C : Chebotarev N) : r.ker ≤ t.ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply TracePairing.identity a.semi
  intro x
  have he : scalarExtension (base V) r g = 1 := by
    rw [scalarExtension,MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one]
  rw [← h.all a C,← h.all a C, map_mul, he, mul_one]

omit [Fact p.Prime] in
theorem Matches.polynomial (h : Matches c P r) (a : Attached c P t)
    (C : Chebotarev N) (g : GK N) :
    ((algebraMap V.D (Coefficient.Closure V.D)).mapMatrix (r g).val).charpoly =
      (t g).val.charpoly := by
  have he : (base V).comp (inc V) = algebraMap V.D (Coefficient.Closure V.D) :=
    RingHom.ext (base_eval V)
  rw [← he]
  change (scalarExtension (base V) r g).val.charpoly = _
  apply TracePairing.charpoly
  intro n _
  rw [← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,← map_pow,← map_pow]
  exact h.all a C _

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.RestrictAssociation
section




/-! # Power traces and continuity of Galois representations on restriction -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {E : Type u} [Field E] [TopologicalSpace E] {i : ℤ_[p] →+* E}
    {j : FractionRing V.D →+* E} {s : GK N →* GL ι E} {B : GL ι E}

variable {C : AdicField i}

theorem Association.restrict (h : Association C P s) (b : Strong Z P T) :
    Association C T (s.comp Z.emb) := by
  refine ⟨h.continuous.comp Z.continuous,?_⟩
  obtain ⟨S,hS,hs⟩ := h.powers
  obtain ⟨U,hU,hu⟩ := b.powers
  refine ⟨_,(above_finite (L := K) hS).union hU,fun z hz ↦ ?_⟩
  obtain ⟨f,d,hd,he,hn,hr⟩ := RelativeFrobenius.downstairs Z z
  obtain ⟨ha,hb⟩ := hs f (by rw [he]; exact fun hx ↦ hz (Or.inl hx))
  rw [he] at hn ha hb
  refine ⟨fun w hw g hg ↦ ha _ (Z.above_below hw) _ (Z.inert_down hg),fun m hm ↦ ?_⟩
  rw [hu z (fun hx ↦ hz (Or.inr hx)) d hd hn m hm, ← hb _ (Nat.mul_pos hd hm)]
  rw [map_pow, hr s (by rw [he]; exact ha), pow_mul, ← map_pow]

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.TransportCMPrimes
section



/-! # Transport of finite primes by an automorphism of the number field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open NumberField Dwork.Hecke
namespace Conjugation
variable (c : N ≃+* N) (b : AlgebraicClosure N ≃+* AlgebraicClosure N)
    {x : GK L} {φ : L →+* ℂ} {σ : GK N →* GK N}
    {v : Place N} {w : RootIdeal N}

omit [NumberField N]

abbrev onIntegers := RingOfIntegers.mapRingEquiv c

theorem transport_ne (v : Place N) : v.val.comap (onIntegers c).symm ≠ ⊥ := by
  intro h
  apply v.prop.2
  refine Eq.trans ?_ (Ideal.comap_bot_of_injective (onIntegers c) (onIntegers c).injective)
  have he := congrArg (Ideal.comap (onIntegers c)) h
  refine Eq.trans ?_ he
  ext a
  change _ ↔ (onIntegers c).symm (onIntegers c a) ∈ v.val
  rw [RingEquiv.symm_apply_apply]

def moved (v : Place N) : Place N :=
  ⟨v.val.comap (onIntegers c).symm,v.prop.1.comap _,transport_ne c v⟩

theorem moved_injective : Function.Injective (moved c) := by
  intro v u h
  apply Subtype.ext
  ext a
  have e : onIntegers c a ∈ (moved c v).val ↔ onIntegers c a ∈ (moved c u).val := by rw [h]
  change (onIntegers c).symm (onIntegers c a) ∈ v.val ↔
    (onIntegers c).symm (onIntegers c a) ∈ u.val at e
  rwa [RingEquiv.symm_apply_apply] at e

theorem norm_eq (v : Place N) : Primes.norm (moved c v) = Primes.norm v := by
  symm
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (onIntegers c)
    (Ideal.map_comap_of_equiv (onIntegers c)).symm).toEquiv

abbrev liftMove (w : RootIdeal N) : RootIdeal N :=
  w.comap (RingOfIntegers.mapRingEquiv b).symm

end Conjugation

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.PacketSelfTwist
section


/-! # A self-twist of unramified parameters would annihilate a coset -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {E : Type u} [Field E] [TopologicalSpace E] {i : ℤ_[p] →+* E}
    {j : FractionRing V.D →+* E} {s : GK N →* GL ι E} {B : GL ι E}

variable {C : AdicField i}

variable [T2Space E] [IsTopologicalRing E]
    {χ : GK N →* ℂˣ}

theorem Association.fixed_trace (h : Association C P s) (a : Chebotarev N) (he : χ.ker = Z.emb.range)
    (hf : FixedBy P χ) (g : GK N) :
    C.fromC (χ g).val * (s g).val.trace = (s g).val.trace := by
  haveI := top_group (K:=N)
  have hc : IsLocallyConstant χ := Marked.lc_of_open (by rw [he]; exact Z.opened)
  have hχ : Continuous (fun g ↦ C.fromC (χ g).val) :=
    (hc.comp (fun x ↦ C.fromC x.val)).continuous
  obtain ⟨S,hS,hs⟩ := h.powers.pair hf
  refine dense_equality a (hχ.mul h.continuous.matrix_trace) h.continuous.matrix_trace hS ?_ g
  intro z hz
  obtain ⟨⟨_,hp⟩,hv⟩ := hs z hz
  specialize hp 1 Nat.one_pos
  rw [pow_one] at hp
  rw [hp,← map_mul,hv]

theorem Association.no_self_twist [IsAlgClosed E] [CharZero E] [Nonempty ι]
    (A : Arithmetic.{u}) (h : Association C P s) (hs : Simple (s.comp Z.emb).range)
    (hn : χ ≠ 1) (he : χ.ker = Z.emb.range) : ¬ FixedBy P χ := by
  intro hf
  obtain ⟨g,hg⟩ := DFunLike.ne_iff.mp hn
  obtain ⟨x,hx⟩ := coset_nonzero A (RingHom.id E) (s:=s) Z.emb hs g
  have ht := h.fixed_trace (A.fields.split N) he hf (Z.emb x * g)
  rw [map_mul,MonoidHom.mem_ker.mp (he.symm ▸ (show Z.emb x ∈ Z.emb.range from ⟨x,rfl⟩)),one_mul] at ht
  have hj := mul_right_cancel₀ hx (ht.trans (one_mul _).symm)
  apply hg
  exact Units.ext (C.fromC.injective (hj.trans (map_one _).symm))

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ConjugationBelow
section




/-! # Contraction of places and the CM involution -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open NumberField Dwork.Hecke Conjugation
namespace Satake

variable {s : N ≃ₐ[ℚ] N} {t : K ≃ₐ[ℚ] K}

theorem compatible (hs : ActsAsConjugation s) (ht : ActsAsConjugation t) (x : N) :
    t (algebraMap N K x) = algebraMap N K (s x) := by
  let f := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  apply f.injective
  rw [ht f]
  exact (hs (f.comp (algebraMap N K)) x).symm

theorem below_moved (hs : ActsAsConjugation s) (ht : ActsAsConjugation t)
    (w : Place K) :
    Reduction.below N (moved t.toRingEquiv w) =
      moved s.toRingEquiv (Reduction.below N w) := by
  apply Subtype.ext
  ext x
  change (onIntegers t.toRingEquiv).symm (algebraMap (𝓞 N) (𝓞 K) x) ∈ w.val ↔
    algebraMap (𝓞 N) (𝓞 K) ((onIntegers s.toRingEquiv).symm x) ∈ w.val
  suffices e : (onIntegers t.toRingEquiv).symm (algebraMap (𝓞 N) (𝓞 K) x) =
      algebraMap (𝓞 N) (𝓞 K) ((onIntegers s.toRingEquiv).symm x) by rw [e]
  apply (onIntegers t.toRingEquiv).injective
  rw [RingEquiv.apply_symm_apply]
  apply Subtype.ext
  change algebraMap N K x.val = t (algebraMap N K (s.symm x.val))
  rw [compatible hs ht,AlgEquiv.apply_symm_apply]

theorem real_id (h : Completions.RealBase N) :
    ActsAsConjugation (AlgEquiv.refl : N ≃ₐ[ℚ] N) := fun f x ↦ (h f x).symm

theorem place_id (w : Place N) :
    moved (AlgEquiv.refl : N ≃ₐ[ℚ] N).toRingEquiv w = w := by
  apply Subtype.ext
  ext
  rfl

end Satake

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.OtherSpectra
section



/-! # The totally real and polarized spectra in common trace coordinates -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

/-- The real self-dual and the CM polarized spectra, both restricted
to weight zero and to Steinberg twists above p. The conjugate self-dual
CM spectrum is the one in Packets. -/
structure OtherSpectra.{a} where
  real : ∀ {N : Type a} [Field N] [NumberField N], ℕ → {n : ℕ} → Packet N n → Prop
  polarized : ∀ {L N : Type a} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N],
    FieldView L N → ℕ → {n : ℕ} → Packet N n → Prop

open Coefficient
namespace OtherSpectra
variable (Y : OtherSpectra.{u}) (D : Packets.{u})

/-- Real quadratic-to-CM specialization of strong cyclic base change. -/
def quadratic : Prop :=
  ∀ {N K : Type u} [Field N] [NumberField N] [Field K] [NumberField K] [Algebra N K]
    {p : ℕ} [Fact p.Prime] {n : ℕ} (Z : FieldView N K) (P : Packet N n), CM Z → 0 < n →
    Y.real p P → (∃ χ : GK N →* ℂˣ, χ.ker = Z.emb.range ∧ ¬ FixedBy P χ) →
    ∃ T : Packet K n, D.cusp Z p T ∧ Strong Z P T

def includes : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    {p : ℕ} [Fact p.Prime] {n : ℕ} (Q : FieldView L N) (P : Packet N n),
    D.cusp Q p P → Y.polarized Q p P

def collection : Collection.{u} where
  attached := fun {p} _ {_ N E} _ _ _ _ _ _ _ _ _ _ {ι} _ _ Q i s ↦
    IsTopologicalRing E ∧ Semisimple s.range ∧
      ∃ (C : AdicField i) (P : Packet N (Fintype.card ι)), Y.polarized Q p P ∧ Association C P s

def spectra : Spectra.{u} where
  polarized := Y.collection
  selfDual := D.collection
  real := fun {p} _ {N E} _ _ _ _ _ _ _ {ι} _ _ i s ↦
    0 < Fintype.card ι ∧ IsTopologicalRing E ∧ Semisimple s.range ∧
      ∃ (C : AdicField i) (P : Packet N (Fintype.card ι)), Y.real p P ∧ Association C P s

end OtherSpectra

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.SatakeComponents
section




/-! # Unramified Satake parameters with inertia and monodromy at finite places -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake

/-- These data record a local parameter at all finite places and the
normalized Satake matrices at good places. The Satake matrix is unused
on the finite exceptional set. Positive rank is part of the data. -/
structure Data (K : Type u) [Field K] (n : ℕ) where
  positive : 0 < n
  good : Place K → GL (Fin n) ℂ
  finitePart : WeilInertia K n
  monodromy : Place K → Matrix (Fin n) (Fin n) ℂ

namespace Data

def packet (R : Data N n) : Packet N n where
  powerSum v m := ((R.good v).val ^ m).trace
  finitePart := R.finitePart

def full (R : Data N n) (p : ℕ) : Prop :=
  ∀ v : Place N, (p : OK N) ∈ v.val →
    (R.monodromy v)^n = 0 ∧ ∀ i : ℕ, i < n → (R.monodromy v)^i ≠ 0

def dual (R : Data N n) (s : N ≃ₐ[ℚ] N) : Prop :=
  ∃ D : Set (Place N), D.Finite ∧ ∀ v, v ∉ D →
    (R.good (moved s.toRingEquiv v)).val.charpoly =
      ((Primes.norm v : ℂ) ^ (n - 1) • (R.good v)⁻¹.val).charpoly

def transfer (R : Data N n) (T : Data K n) : Prop :=
  ∃ D : Set (Place K), D.Finite ∧ ∀ v, v ∉ D → ∀ d : ℕ, 0 < d →
    Primes.norm v = Primes.norm (Reduction.below N v) ^ d →
    (T.good v).val.charpoly = ((R.good (Reduction.below N v)).val ^ d).charpoly

omit [NumberField N] in
theorem presents (R : Data N n) : GoodMatrices.Presents R.packet.powerSum R.good :=
  ⟨∅,Set.finite_empty,fun _ _ _ _ ↦ rfl⟩

end Data

end Satake

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end
