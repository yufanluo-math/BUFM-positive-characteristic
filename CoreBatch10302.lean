import CoreBatch10295
import CoreBatch00300
import CoreBatch10270
import CoreBatch10278


-- Positive.AverageOverSections
section


/-! # Averaging a coset formula over all translates of a section -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


namespace CyclicTransfer
open scoped Classical
variable {X P : Type u} [Group X] [Fintype X] [Group P]
    {U W : Subgroup X} {d : U →* P} {n : ℕ} {f F : GK K → ℤ_[ℓ]}
    {q : GK K →* X} {t : X → GK K}

variable {D : Type v} [CommRing D]

def split (d : U →* P) (s : d.range → U) (hs : Function.RightInverse s d.rangeRestrict) :
    d.ker × d.range ≃ U where
  toFun b := b.1.val * s b.2
  invFun x := (⟨x * (s (d.rangeRestrict x))⁻¹,by
    change d _ = 1
    rw [map_mul,map_inv,show d (s (d.rangeRestrict x)) = d x from
      congrArg Subtype.val (hs (d.rangeRestrict x)),mul_inv_cancel]⟩,d.rangeRestrict x)
  left_inv := by
    rintro ⟨b,r⟩
    have e : d.rangeRestrict b.val = 1 := Subtype.ext b.prop
    simp only [map_mul,e,one_mul,hs r,mul_inv_cancel_right]
  right_inv x := inv_mul_cancel_right _ _

theorem total (hW : W = d.ker.map U.subtype) (a : U → D) (b : D)
    (h : ∀ [Fintype d.range] (s : d.range → U), Function.RightInverse s d.rangeRestrict →
      ∑ x, a (s x) = b) : ∑ u, a u = (Nat.card W : D) * b := by
  haveI : Finite d.range := Finite.of_surjective _ d.rangeRestrict_surjective
  letI := Fintype.ofFinite d.range
  choose s hs using d.rangeRestrict_surjective
  rw [← Equiv.sum_comp (split d s hs) a,Fintype.sum_prod_type]
  have he : Nat.card W = Fintype.card d.ker := by
    rw [hW,← Nat.card_congr (d.ker.equivMapOfInjective U.subtype
      U.subtype_injective).toEquiv,Nat.card_eq_fintype_card]
  rw [he,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  change ∑ y, a (k.val * s y) = b
  refine h _ ?_
  intro x
  rw [map_mul,show d.rangeRestrict k.val = 1 from Subtype.ext k.prop,one_mul,hs]

end CyclicTransfer

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.SupportedInduction
section


/-! # Supports and continuity in the normalized character identity -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


namespace CyclicTransfer
open scoped Classical
variable {X P : Type u} [Group X] [Fintype X] [Group P]
    {U W : Subgroup X} {d : U →* P} {n : ℕ} {f F : GK K → ℤ_[ℓ]}
    {q : GK K →* X} {t : X → GK K}

open InductionSpectrum

def Supported (H : Subgroup (GK K)) (f : GK K → ℤ_[ℓ]) : Prop :=
  Continuous f ∧ ∀ g, g ∉ H → f g = 0

omit [NumberField K] in
theorem extend {H : Subgroup (GK K)} {ξ : H →* ℤ_[ℓ]ˣ}
    (ho : IsOpen (H : Set (GK K))) (hc : Continuous ((Units.coeHom ℤ_[ℓ]).comp ξ)) :
    Supported H (byZero ξ) := by
  refine ⟨continuous_iff_continuousAt.mpr ?_,fun g hg ↦ dif_neg hg⟩
  intro g
  by_cases hg : g ∈ H
  · have he : ContinuousOn (byZero ξ) (H : Set (GK K)) := by
      rw [continuousOn_iff_continuous_restrict]
      refine hc.congr ?_
      intro x
      change _ = byZero ξ x.val
      unfold byZero
      rw [dif_pos x.prop]
      rfl
    exact he.continuousAt (ho.mem_nhds hg)
  have he : ContinuousOn (byZero ξ) (H : Set (GK K))ᶜ :=
    continuousOn_const.congr (fun _ ha ↦ dif_neg ha)
  exact he.continuousAt ((H.isClosed_of_isOpen ho).isOpen_compl.mem_nhds hg)

omit [NumberField K] in
theorem nonzero (W : Subgroup X) (ℓ : ℕ) [Fact ℓ.Prime] :
    (Nat.card W : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'

omit [NumberField K] in
theorem continuous (hf : Continuous f)
    (ht : ∀ g, ∑ x : U, f ((t x.val)⁻¹ * g * t x.val) = (Nat.card W : ℤ_[ℓ]) * F g) :
    Continuous F := by
  have hm : Isometry (fun z : ℤ_[ℓ] ↦ (z : ℚ_[ℓ])) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm,PadicInt.norm_def,PadicInt.coe_sub]
  have hs : Continuous (fun g ↦ (Nat.card W : ℤ_[ℓ]) * F g) := by
    simp only [← ht]
    apply continuous_finset_sum
    intro x _
    exact hf.comp ((continuous_const.mul continuous_id).mul continuous_const)
  apply hm.isEmbedding.isInducing.continuous_iff.mpr
  have hh := (continuous_const (y := (↑(Nat.card W : ℤ_[ℓ]) : ℚ_[ℓ])⁻¹)).mul (hm.continuous.comp hs)
  refine hh.congr ?_
  intro g
  dsimp only [Function.comp_apply]
  rw [PadicInt.coe_mul,inv_mul_cancel_left₀ (PadicInt.coe_ne_zero.mpr (nonzero W ℓ))]

end CyclicTransfer

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.ConjugateSupport
section



/-! # Conjugate Frobenii and the zero part of induction -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


namespace CyclicTransfer
open scoped Classical
variable {X P : Type u} [Group X] [Fintype X] [Group P]
    {U W : Subgroup X} {d : U →* P} {n : ℕ} {f F : GK K → ℤ_[ℓ]}
    {q : GK K →* X} {t : X → GK K}

variable [IsCyclic X]
omit [NumberField K]

omit [Fintype X] in
theorem mem_iff (q : GK K →* X) (s g : GK K) (W : Subgroup X) :
    s⁻¹ * g * s ∈ W.comap q ↔ g ∈ W.comap q := by
  simp only [Subgroup.mem_comap,map_mul,map_inv]
  rw [IsCyclic.commutative.comm (q s)⁻¹ (q g),mul_assoc,inv_mul_cancel,mul_one]

theorem off (hf : Supported (W.comap q) f)
    (ht : ∀ g, ∑ x : U, f ((t x.val)⁻¹ * g * t x.val) = (Nat.card W : ℤ_[ℓ]) * F g)
    (g : GK K) (hg : g ∉ W.comap q) : F g = 0 := by
  apply mul_left_cancel₀ (nonzero W ℓ)
  rw [mul_zero,← ht]
  exact Finset.sum_eq_zero fun x _ ↦ hf.2 _ (fun h ↦ hg ((mem_iff q _ _ W).mp h))

theorem supported_step (hW : W = d.ker.map U.subtype)
    (hf : Supported (W.comap q) f)
    (ht : ∀ g, ∑ x : U, f ((t x.val)⁻¹ * g * t x.val) = (Nat.card W : ℤ_[ℓ]) * F g) :
    Supported (U.comap q) F := by
  refine ⟨continuous hf.1 ht,fun g hg ↦ off hf ht g ?_⟩
  rw [hW]
  rintro ⟨x,_,he⟩
  exact hg (show q g ∈ U from he ▸ x.prop)

omit [IsCyclic X] in
theorem move_power (z : Frobenius K) (s : GK K) (m : ℕ) :
    (z.moved s⁻¹).φ⁻¹ ^ m = s⁻¹ * (z.φ⁻¹ ^ m) * s := by
  rw [Frobenius.moved_geo,conj_pow,inv_inv]

end CyclicTransfer

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CyclicLocalTraces
section



/-! # Local power traces in a prime cyclic step -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


namespace CyclicTransfer
open scoped Classical
variable {X P : Type u} [Group X] [Fintype X] [Group P]
    {U W : Subgroup X} {d : U →* P} {n : ℕ} {f F : GK K → ℤ_[ℓ]}
    {q : GK K →* X} {t : X → GK K}

open Dwork.Hecke
variable {C : Type v} [Field C] [CharZero C]
    {j : ℤ_[ℓ] →+* C} {A B : Frobenius K → ℕ → C}

/-- For H the absolute Galois group of an intermediate field, a positive
power in H is a power of the geometric Frobenius for that field. -/
def AtH (H : Subgroup (GK K)) (j : ℤ_[ℓ] →+* C) (f : GK K → ℤ_[ℓ])
    (A : Frobenius K → ℕ → C) : Prop :=
  AtGood fun z : Frobenius K ↦ ∀ m, 0 < m → z.φ⁻¹ ^ m ∈ H →
    A z m = j (f (z.φ⁻¹ ^ m))

/-- The unramified local induction formula. In the split case take the
sum over the relative Galois group, with one lift for each element.
The vanishing clause is imposed only for powers in the lower field. -/
def Transfers (q : GK K →* X) (t : X → GK K) (W : Subgroup X) (d : U →* P)
    (A B : Frobenius K → ℕ → C) : Prop :=
  AtGood fun z : Frobenius K ↦ ∀ m, 0 < m → z.φ⁻¹ ^ m ∈ U.comap q →
    (z.φ⁻¹ ^ m ∉ W.comap q → B z m = 0) ∧
    (z.φ⁻¹ ^ m ∈ W.comap q →
      ∀ [Fintype d.range] (s : d.range → U), Function.RightInverse s d.rangeRestrict →
        ∑ x, A (z.moved (t (s x).val)⁻¹) m = B z m)

end CyclicTransfer

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.ComparisonUnderInduction
section


/-! # From relative prime induction to the normalized integral trace identity -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


namespace CyclicTransfer
open scoped Classical
variable {X P : Type u} [Group X] [Fintype X] [Group P]
    {U W : Subgroup X} {d : U →* P} {n : ℕ} {f F : GK K → ℤ_[ℓ]}
    {q : GK K →* X} {t : X → GK K}

open Dwork.Hecke
variable {C : Type v} [Field C] [CharZero C]
    {j : ℤ_[ℓ] →+* C} {A B : Frobenius K → ℕ → C}

omit [NumberField K] in
theorem descend [IsCyclic X] (hW : W = d.ker.map U.subtype)
    (hf : Supported (W.comap q) f)
    (ht : ∀ g, ∑ x : U, f ((t x.val)⁻¹ * g * t x.val) = (Nat.card W : ℤ_[ℓ]) * F g)
    (ha : AtH (W.comap q) j f A) (hb : Transfers q t W d A B) :
    AtH (U.comap q) j F B := by
  obtain ⟨R,hR,hr⟩ := ha
  obtain ⟨S,hS,hs⟩ := hb
  refine ⟨_,hR.union hS,fun z hz m hm hU ↦ ?_⟩
  obtain ⟨ho,hi⟩ := hs z (fun e ↦ hz (.inr e)) m hm hU
  by_cases hg : z.φ⁻¹ ^ m ∈ W.comap q
  · have e := total hW (fun x : U ↦ A (z.moved (t x.val)⁻¹) m) (B z m) (hi hg)
    have he := congrArg j (ht (z.φ⁻¹ ^ m))
    rw [map_sum,map_mul,map_natCast] at he
    apply mul_left_cancel₀ (show (Nat.card W : C) ≠ 0 from Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    rw [← e,← he]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    have h := hr (z.moved (t x.val)⁻¹) (show z.v ∉ R from fun a ↦ hz (.inl a)) m hm
    rw [move_power] at h
    exact h ((mem_iff q _ _ W).mpr hg)
  rw [ho hg,off hf ht _ hg,map_zero]

end CyclicTransfer

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.FirstRelativeReturn
section


/-! # First return to the two intermediate subgroups -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000
open Primes
namespace SinglePlace.Induction.CyclicTransfer

variable {G X P : Type u} [Group G] [Group X] [Fintype X] [IsCyclic X] [CommGroup P]
    {U W : Subgroup X} {d : U →* P} {q : G →* X} {g : G} {f : ℕ}


def FirstReturn (q : G →* X) (g : G) (U : Subgroup X) (f : ℕ) : Prop :=
  0 < f ∧ g^f ∈ U.comap q ∧ ∀ m : ℕ, g^m ∈ U.comap q → f ∣ m

theorem first_return (q : G →* X) (g : G) (U : Subgroup X) :
    ∃ f : ℕ, FirstReturn q g U f := by
  letI : CommGroup X := IsCyclic.commGroup
  let c := (QuotientGroup.mk' U) (q g)
  refine ⟨orderOf c,orderOf_pos c,?_,?_⟩
  · change q (g ^ orderOf c) ∈ U
    rw [map_pow,← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' U (q g ^ orderOf c) = 1
    rw [map_pow]
    exact pow_orderOf_eq_one _
  · intro m hm
    rw [orderOf_dvd_iff_pow_eq_one]
    change q (g^m) ∈ U at hm
    rw [map_pow,← QuotientGroup.eq_one_iff] at hm
    exact (map_pow (QuotientGroup.mk' U) (q g) m).symm.trans hm

omit [Fintype X] [IsCyclic X] in
def relative (d : U →* P) (hf : FirstReturn q g U f) : d.range :=
  d.rangeRestrict ⟨q (g^f),hf.2.1⟩

omit [Fintype X] [IsCyclic X] in
theorem upper_iff (hW : W = d.ker.map U.subtype) (hf : FirstReturn q g U f) (r : ℕ) :
    g^(f*r) ∈ W.comap q ↔ relative d hf ^ r = 1 := by
  let x : U := ⟨q (g^f),hf.2.1⟩
  change q (g^(f*r)) ∈ W ↔ d.rangeRestrict x ^ r = 1
  rw [hW,pow_mul,map_pow,← map_pow d.rangeRestrict]
  change (x^r).val ∈ d.ker.map U.subtype ↔ _
  constructor
  · rintro ⟨y,hy,he⟩
    have h : y = x^r := Subtype.ext he
    exact Subtype.ext (show d (x^r) = 1 from h ▸ MonoidHom.mem_ker.mp hy)
  · exact fun h ↦ ⟨x^r,MonoidHom.mem_ker.mpr (congrArg Subtype.val h),rfl⟩

end SinglePlace.Induction.CyclicTransfer
end BUFM.PositiveBG

end
end


-- Positive.MovedRelativeReturn
section


/-! # Translating the prolongation before taking the relative return -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000
open Primes
namespace SinglePlace.Induction.CyclicTransfer

variable {G X P : Type u} [Group G] [Group X] [Fintype X] [IsCyclic X] [CommGroup P]
    {U W : Subgroup X} {d : U →* P} {q : G →* X} {g : G} {f : ℕ}


omit [Fintype X] in
theorem moved_at_cyclic {K : Type u} [Field K] (z : Frobenius K)
    (q : GK K →* X) (s : GK K) (m : ℕ) :
    q ((z.moved s).φ⁻¹ ^ m) = q (z.φ⁻¹ ^ m) := by
  letI : CommGroup X := IsCyclic.commGroup
  rw [z.moved_geo,conj_pow,map_mul,map_mul,map_inv,mul_comm (q s),mul_inv_cancel_right]

omit [Fintype X] [IsCyclic X] in
theorem returning (d : U →* P) (hf : FirstReturn q g U f)
    (hW : W = d.ker.map U.subtype) :
    g ^ (f * orderOf (relative d hf)) ∈ W.comap q :=
  (upper_iff hW hf _).mpr (pow_orderOf_eq_one _)

omit [Fintype X] in
theorem moved_return {K : Type u} [Field K] (z : Frobenius K)
    {q : GK K →* X} (hf : FirstReturn q z.φ⁻¹ U f)
    (hW : W = d.ker.map U.subtype) (s : GK K) :
    (z.moved s).φ⁻¹ ^ (f * orderOf (relative d hf)) ∈ W.comap q := by
  rw [Subgroup.mem_comap,moved_at_cyclic]
  exact returning d hf hW

end SinglePlace.Induction.CyclicTransfer
end BUFM.PositiveBG

end
end


-- Positive.DeckSectionsDisjoint
section


/-! # Coset separation in the relative cyclic group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000
open Primes
namespace SinglePlace.Induction.CyclicTransfer

variable {G X P : Type u} [Group G] [Group X] [Fintype X] [IsCyclic X] [CommGroup P]
    {U W : Subgroup X} {d : U →* P} {q : G →* X} {g : G} {f : ℕ}


omit [Fintype X] [IsCyclic X] in
theorem different (hW : W = d.ker.map U.subtype) {x y : U}
    (h : d.rangeRestrict x ≠ d.rangeRestrict y) : x.val⁻¹ * y.val ∉ W := by
  rw [hW]
  rintro ⟨z,hz,he⟩
  have hz' : z = x⁻¹*y := Subtype.ext he
  apply h
  apply Subtype.ext
  change d x = d y
  change d z = 1 at hz
  rw [hz',map_mul,map_inv,inv_mul_eq_one] at hz
  exact hz

omit [Fintype X] [IsCyclic X] in
theorem index_product (hW : W = d.ker.map U.subtype) (s : d.range → U)
    (hs : Function.RightInverse s d.rangeRestrict) :
    Nat.card d.range * Nat.card W = Nat.card U := by
  rw [hW,← Nat.card_congr (d.ker.equivMapOfInjective U.subtype
    U.subtype_injective).toEquiv,mul_comm,← Nat.card_prod]
  exact Nat.card_congr (split d s hs)

end SinglePlace.Induction.CyclicTransfer
end BUFM.PositiveBG

end
end


-- Positive.DisjointLabelBijection
section


/-! # Label multiplicities in a cyclic isobaric sum -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000
open Primes
namespace SinglePlace.Induction.CyclicTransfer

variable {G X P : Type u} [Group G] [Group X] [Fintype X] [IsCyclic X] [CommGroup P]
    {U W : Subgroup X} {d : U →* P} {q : G →* X} {g : G} {f : ℕ}


omit [Fintype X] [IsCyclic X] in
theorem separate_blocks {n : ℕ} {ι : Type u} {a : U → Set (Fin n)} {b : Set (Fin n)}
    (hW : W = d.ker.map U.subtype) (s : d.range → U)
    (hs : Function.RightInverse s d.rangeRestrict)
    (ha : ∀ x, Nat.card ↥(a x) = Nat.card W) (hb : Nat.card ↥b = Nat.card U)
    (hd : ∀ x y : U, x.val⁻¹ * y.val ∉ W → Disjoint (a x) (a y))
    (hu : ∀ j, j ∈ b ↔ ∃ x : U, j ∈ a x)
    (e : ∀ x : U, ι ≃ ↥(a x)) :
    ∃ l : d.range × ι ≃ ↥b, ∀ p, (l p).val = (e (s p.1) p.2).val := by
  let f : d.range × ι → ↥b := fun p ↦
    ⟨(e (s p.1) p.2).val,(hu _).mpr ⟨_,(e _ _).property⟩⟩
  suffices h : Function.Bijective f from ⟨Equiv.ofBijective f h,fun _ ↦ rfl⟩
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨?_,?_⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩ he
    have h : (e (s x) i).val = (e (s y) j).val := congrArg Subtype.val he
    have hxy : x = y := by
      by_contra hn
      have hm : d.rangeRestrict (s x) ≠ d.rangeRestrict (s y) := by rwa [hs x,hs y]
      exact Set.disjoint_left.mp (hd _ _ (different hW hm)) (e (s x) i).property
        (h.symm ▸ (e (s y) j).property)
    subst y
    exact Prod.ext rfl ((e (s x)).injective (Subtype.ext h))
  · rw [Nat.card_prod,Nat.card_congr (e 1),ha,hb,index_product hW s hs]

end SinglePlace.Induction.CyclicTransfer
end BUFM.PositiveBG

end
end


-- Positive.ComparisonContraction
section



/-! # The place belonging to an embedding and its prolongation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

open Primes Reduction IsLocalRing
namespace SinglePlace.Induction

variable {ℓ : ℕ} [Fact ℓ.Prime] {C K L : Type u} [Field C] [CharZero C] [Algebra ℤ_[ℓ] C]
    [Field K] [Field L]
set_option synthInstance.maxHeartbeats 290000

namespace AdicPlace
variable (P : AdicPlace ℓ C)

def under (f : K →+* C) : Ideal (OK K) := P.P.comap (integers f)

omit [CharZero C] in
theorem contains (f : K →+* C) : (ℓ : OK K) ∈ P.under f := by
  rw [under,Ideal.mem_comap,map_natCast]
  exact P.above

def atField [CharZero K] (f : K →+* C) : Place K :=
  ⟨P.under f,P.prime.comap _,fun h ↦ by
    have hx := P.contains f
    rw [h,Ideal.mem_bot] at hx
    exact (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) hx⟩

omit [CharZero C] in
theorem over_l [CharZero K] (f : K →+* C) : Primes.below (P.atField f) = ℓ :=
  not_ne_iff.mp fun h ↦ (Primes.below_ne.mp h) (P.contains f)

def point [CharZero K] (f : AlgebraicClosure K →+* C) : PointAt K ℓ where
  v := P.atField (f.comp (algebraMap K _))
  w := P.under f
  char := P.over_l _
  above := (FieldView.above_contract_iff (P.prime.comap _)).mpr (Ideal.ext fun _ ↦ Iff.rfl)

end AdicPlace

end SinglePlace.Induction
end BUFM.PositiveBG

end
end
