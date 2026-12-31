import CoreBatch00297
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import CoreBatch00308
import CoreBatch00313


-- Positive.IntegerRingTopology
section


/-! # Topology on the integer ring in the compact subgroup estimates -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

set_option synthInstance.maxHeartbeats 260000

scoped instance separated_O (v : Place K) : T2Space (O v) := inferInstance

scoped instance topRing_O (v : Place K) : IsTopologicalRing (O v) := inferInstance


end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.PlaceValuedField
section




/-! # The v-adic topology of the fraction field of the completed integers -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

def closedPoint (v : Place K) : HeightOneSpectrum (O v) where
  asIdeal := maximalIdeal (O v)
  isPrime := inferInstance
  ne_bot := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (π_irreducible v)]
    exact fun h ↦ (π_irreducible v).ne_zero (Ideal.span_singleton_eq_bot.mp h)

scoped instance fieldValued (v : Place K) : Valued (FractionRing (O v)) ℤₘ₀ :=
  Valued.mk' ((closedPoint v).valuation _)

theorem in_range (v : Place K) (x : FractionRing (O v)) :
    x ∈ (into (O v)).range ↔ Valued.v x ≤ (1 : ℤₘ₀) := by
  constructor
  · rintro ⟨t,rfl⟩
    exact (closedPoint v).valuation_le_one t
  intro h
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one
  intro w
  have e : w = closedPoint v := HeightOneSpectrum.ext (eq_maximalIdeal w.isMaximal)
  rw [e]
  exact h

theorem image_open (v : Place K) : IsOpen ((into (O v)).range : Set (FractionRing (O v))) := by
  apply (into (O v)).range.toAddSubgroup.isOpen_of_mem_nhds (g:=0)
  refine Valued.mem_nhds_zero.mpr ⟨1, fun x hx ↦ (in_range v x).mpr ?_⟩
  exact le_of_lt hx

theorem cutoff (γ : ℤₘ₀ˣ) : ∃ n : ℕ, (↑(Multiplicative.ofAdd (-(n : ℤ))) : ℤₘ₀) < γ.val := by
  obtain ⟨z,hz⟩ := WithZero.ne_zero_iff_exists.mp γ.ne_zero
  refine ⟨z.toAdd.natAbs + 1,?_⟩
  rw [← hz,WithZero.coe_lt_coe]
  change -(((z.toAdd.natAbs+1 : ℕ) : ℤ)) < z.toAdd
  omega

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.OpenLocalIntegers
section



/-! # The completion embeds as an open compact ring of integers -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

theorem jet_bound (v : Place K) (n : ℕ) (x : O v) (hx : eval v.val n x = 0) :
    Valued.v (into (O v) x) ≤ (↑(Multiplicative.ofAdd (-(n : ℤ))) : ℤₘ₀) := by
  change (closedPoint v).valuation (FractionRing (O v)) (algebraMap _ _ x) ≤ _
  rw [HeightOneSpectrum.valuation_eq_intValuationDef,
    HeightOneSpectrum.intValuation_le_pow_iff_dvd,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
  change x ∈ maximalIdeal (O v) ^ n
  rwa [← eval_kernel,RingHom.mem_ker]

theorem into_continuous (v : Place K) : Continuous (into (O v)) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt,map_zero]
  intro U hU
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds_zero.mp hU
  obtain ⟨n,hn⟩ := cutoff γ
  change ∀ᶠ x in 𝓝 (0 : O v), into (O v) x ∈ U
  filter_upwards [(eval_lc (I:=v.val) (n:=n)).eventually_eq 0] with x hx
  rw [map_zero] at hx
  exact hγ (lt_of_le_of_lt (jet_bound v n x hx) hn)

theorem into_openEmbedding (v : Place K) : IsOpenEmbedding (into (O v)) :=
  ⟨((into_continuous v).isClosedEmbedding into_inj).isEmbedding,image_open v⟩

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.RegularLength
section



/-! # Regular sequences modulo a fixed ideal, in recursive form -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}


def aug (I : Ideal A) (a : A) := I ⊔ Ideal.span {a}

lemma le_aug : I ≤ aug I a := le_sup_left

lemma in_aug : a ∈ aug I a := (show Ideal.span {a} ≤ aug I a from le_sup_right)
  (Ideal.subset_span (Set.mem_singleton _))

lemma switch : aug (aug I a) b = aug (aug I b) a := sup_right_comm _ _ _

lemma mem_aug : t ∈ aug I a ↔ ∃ b, t-a*b ∈ I := by
  constructor
  · intro ht
    obtain ⟨z,hz,d,hd,rfl⟩ := Submodule.mem_sup.mp ht
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hd
    exact ⟨b,by simpa only [add_sub_cancel_right] using hz⟩
  · rintro ⟨b,hb⟩
    exact Submodule.mem_sup.mpr ⟨_,hb,_,Ideal.mem_span_singleton.mpr ⟨b,rfl⟩,sub_add_cancel _ _⟩

def RegularLength (I : Ideal A) : ℕ → Prop
  | 0 => I ≠ ⊤
  | n+1 => ∃ a, RegularMod I a ∧ RegularLength (aug I a) n

theorem RegularLength.proper (h : RegularLength I n) : I ≠ ⊤ := by
  induction n generalizing I with
  | zero => exact h
  | succ n ih =>
    obtain ⟨a,_,h⟩ := h
    exact ne_top_of_le_ne_top (ih h) le_aug

end BUFM.Geometry.FlatCut

end
end


-- Positive.AvoidForDepth
section


/-! # Choosing an element away from a finite list of nonmaximal primes -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}


variable [IsLocalRing A]

def Avoidable (S : Set (Ideal A)) : Prop :=
  S.Finite ∧ ∀ P ∈ S, P.IsPrime ∧ P ≠ maximalIdeal A

theorem Avoidable.pick (hs : Avoidable S) :
    ∃ y ∈ maximalIdeal A, ∀ P ∈ S, y ∉ P := by
  by_contra he
  have hc : (maximalIdeal A : Set A) ⊆ ⋃ U ∈ hs.1.toFinset, (U : Set A) := by
    intro y hy
    by_contra hu
    refine he ⟨y,hy,fun P hp h ↦ hu ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨P,hs.1.mem_toFinset.mpr hp,h⟩
  obtain ⟨Q,hQ,hq⟩ := (Ideal.subset_union_prime ⊥ ⊥
    (fun U hu _ _ ↦ (hs.2 U (hs.1.mem_toFinset.mp hu)).1)).mp hc
  obtain ⟨he,hn⟩ := hs.2 Q (hs.1.mem_toFinset.mp hQ)
  exact hn (le_antisymm (le_maximalIdeal he.ne_top) hq)

theorem proper_aug (h : I ≠ ⊤) (ha : a ∈ maximalIdeal A) : aug I a ≠ ⊤ :=
  ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
    (sup_le (le_maximalIdeal h) ((Ideal.span_singleton_le_iff_mem _).mpr ha))

theorem RegularLength.closed (h : RegularLength (aug I a) n) : a ∈ maximalIdeal A :=
  le_maximalIdeal h.proper in_aug

end BUFM.Geometry.FlatCut

end
end


-- Positive.InterchangeRegular
section


/-! # Interchanging a pair of successive regular elements -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}


theorem cancel_congruence (ha : RegularMod I a) (h : t*a-b*c ∈ I)
    (hc : c ∈ aug I a) : t ∈ aug I b := by
  obtain ⟨r,hr⟩ := mem_aug.mp hc
  apply mem_aug.mpr
  refine ⟨r,ha (mem_colon.mpr ?_)⟩
  convert I.add_mem h (I.mul_mem_left b hr) using 1
  ring

theorem second_after_swap (ha : RegularMod I a) (hb : RegularMod (aug I a) b) :
    RegularMod (aug I b) a := by
  intro t ht
  obtain ⟨c,hc⟩ := mem_aug.mp (mem_colon.mp ht)
  apply cancel_congruence ha hc
  apply hb
  rw [mem_colon,mul_comm]
  exact mem_aug.mpr ⟨t,by rw [mul_comm a t]; simpa only [neg_sub] using I.neg_mem hc⟩

theorem first_after_swap [IsLocalRing A] [IsNoetherianRing A] (ha : RegularMod I a)
    (hb : RegularMod (aug I a) b) (hm : a ∈ maximalIdeal A) : RegularMod I b := by
  unfold RegularMod
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (maximalIdeal_le_jacobson (⊥ : Ideal A))
  intro t ht
  have h₁ := mem_colon.mp ht
  have h₂ : t ∈ aug I a := hb (mem_colon.mpr (le_aug h₁))
  obtain ⟨r,hr⟩ := mem_aug.mp h₂
  have hd : r ∈ colon I b := by
    refine mem_colon.mpr (ha (mem_colon.mpr ?_))
    convert I.sub_mem h₁ (I.mul_mem_right b hr) using 1
    ring
  exact Submodule.mem_sup.mpr ⟨_,hr,_,Submodule.smul_mem_smul hm hd,sub_add_cancel _ _⟩

end BUFM.Geometry.FlatCut

end
end


-- Positive.ExcludeMaximal
section


/-! # Excluding a socle after a prescribed regular element -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}


theorem lift_socle (ha : RegularMod I a) (hb : RegularMod (aug I a) b)
    (hc : RegularMod I c) (hx : t*a ∈ aug I c) (hy : t*b ∈ aug I c) : t ∈ aug I c := by
  obtain ⟨s,hs⟩ := mem_aug.mp hx
  obtain ⟨r,hr⟩ := mem_aug.mp hy
  apply cancel_congruence ha hs
  refine hb (mem_colon.mpr (mem_aug.mpr ⟨r,hc (mem_colon.mpr ?_)⟩))
  convert I.sub_mem (I.mul_mem_right a hr) (I.mul_mem_right b hs) using 1
  ring

variable [IsLocalRing A] [IsNoetherianRing A]

theorem RegularLength.avoids (h : RegularLength I (n+1)) : Avoidable (associated I) := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨associated_finite _, fun P hp ↦ ⟨hp.1,fun he ↦ avoids_associated ha hp ?_⟩⟩
  exact he.symm ▸ h.closed

theorem RegularLength.avoids_cut (h : RegularLength I (n+2)) (hc : RegularMod I c) :
    Avoidable (associated (aug I c)) := by
  obtain ⟨a,ha,h⟩ := h
  have hx := h.closed
  obtain ⟨b,hb,h⟩ := h
  refine ⟨associated_finite _, fun P hp ↦ ⟨hp.1,?_⟩⟩
  obtain ⟨_,t,ht,rfl⟩ := hp
  intro he
  apply ht
  apply lift_socle ha hb hc
  · rw [mul_comm,← mem_colon,he]
    exact hx
  · rw [mul_comm,← mem_colon,he]
    exact h.closed

end BUFM.Geometry.FlatCut

end
end


-- Positive.ChooseFirstRegular
section


/-! # Starting a regular sequence off a finite union of nonmaximal primes -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

variable [IsLocalRing A] [IsNoetherianRing A]


theorem RegularLength.choose (h : RegularLength I (n+1)) (hs : Avoidable S) :
    ∃ a ∈ maximalIdeal A, (∀ P ∈ S, a ∉ P) ∧ RegularMod I a ∧ RegularLength (aug I a) n := by
  induction n generalizing I with
  | zero =>
    have ht : Avoidable (S ∪ associated I) :=
      ⟨hs.1.union h.avoids.1,fun P hp ↦ hp.elim (hs.2 P) (h.avoids.2 P)⟩
    obtain ⟨a,ha,he⟩ := ht.pick
    exact ⟨a,ha,fun P hp ↦ he P (.inl hp),regular_of_avoids (fun P hp ↦ he P (.inr hp)),
      proper_aug h.proper ha⟩
  | succ n ih =>
    obtain ⟨a,ha,h⟩ := h
    obtain ⟨b,hb,he,hr,hl⟩ := ih h
    rw [switch] at hl
    exact ⟨b,hb,he,first_after_swap ha hr h.closed,a,second_after_swap ha hr,hl⟩

end BUFM.Geometry.FlatCut

end
end


-- Positive.PrescribedNonzerodivisor
section


/-! # Depth bound after cutting by an arbitrary nonzerodivisor in the maximal ideal -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

variable [IsLocalRing A] [IsNoetherianRing A]


theorem RegularLength.drop (h : RegularLength I (n+1)) (hc : RegularMod I c)
    (hm : c ∈ maximalIdeal A) : RegularLength (aug I c) n := by
  induction n generalizing I with
  | zero => exact proper_aug h.proper hm
  | succ n ih =>
    obtain ⟨a,_,he,_,hl⟩ := h.choose (h.avoids_cut hc)
    have hr := regular_of_avoids he
    exact ⟨a,hr,switch (I:=I) (a:=a) (b:=c) ▸ ih hl (second_after_swap hc hr)⟩

omit [IsLocalRing A] [IsNoetherianRing A] in
theorem RegularLength.shorten (h : RegularLength I m) (hle : n ≤ m) : RegularLength I n := by
  induction n generalizing m I with
  | zero => exact h.proper
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨a,ha,h⟩ := h
      exact ⟨a,ha,ih h (by omega)⟩

end BUFM.Geometry.FlatCut

end
end


-- Positive.RegularLengthMap
section


/-! # Passing a regular list through a surjection whose kernel lies in the starting ideal -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}


theorem RegularLength.map (h : RegularLength I n) (hs : Function.Surjective f)
    (hk : RingHom.ker f ≤ I) : RegularLength (Ideal.map f I) n := by
  induction n generalizing I with
  | zero =>
    change Ideal.map f I ≠ ⊤
    intro ht
    apply h.proper
    have hc := Ideal.comap_map_of_surjective f hs I
    rw [ht,Ideal.comap_top,sup_eq_left.mpr (show Ideal.comap f ⊥ ≤ I from hk)] at hc
    exact hc.symm
  | succ n ih =>
    obtain ⟨a,ha,h⟩ := h
    refine ⟨f a,(regular_quotient hs).mpr ?_,?_⟩
    · rwa [sup_eq_left.mpr hk]
    · have hf := ih h (hk.trans le_aug)
      rwa [aug,Ideal.map_sup,Ideal.map_span,Set.image_singleton] at hf

theorem RegularLength.quotient (h : RegularLength I n) :
    RegularLength (⊥ : Ideal (A ⧸ I)) n := by
  have he := h.map (Ideal.Quotient.mk_surjective (I:=I)) (le_of_eq Ideal.mk_ker)
  rwa [Ideal.map_quotient_self] at he

end BUFM.Geometry.FlatCut

end
end


-- Positive.AvoidOnePrime
section


/-! # A product witness for a finite intersection outside a prime -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

variable {U : Finset (Ideal A)} {y : Fin n → A}
open Finset


theorem avoid_one (hp : P.IsPrime) (hi : ¬I ≤ P) (h : ∀ Q ∈ U, ¬ Q ≤ P) :
    ∃ t ∈ I, t ∉ P ∧ ∀ Q ∈ U, t ∈ Q := by
  induction U using Finset.induction_on with
  | empty =>
    obtain ⟨t,ht,hn⟩ := SetLike.not_le_iff_exists.mp hi
    exact ⟨t,ht,hn,by simp⟩
  | @insert Q U hq ih =>
    obtain ⟨t,ht,hn,hh⟩ := ih (fun R hr ↦ h R (mem_insert_of_mem hr))
    obtain ⟨b,hb,hb'⟩ := SetLike.not_le_iff_exists.mp (h Q (mem_insert_self _ _))
    refine ⟨b*t,I.mul_mem_left _ ht,fun ht ↦ (hp.mem_or_mem ht).elim hb' hn,?_⟩
    intro R hr
    rcases mem_insert.mp hr with rfl|hr
    · exact R.mul_mem_right _ hb
    · exact R.mul_mem_left _ (hh _ hr)

end BUFM.Geometry.FlatCut

end
end


-- Positive.CosetPrimeAvoidance
section


/-! # Prime avoidance for a coset of an ideal -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}
variable {r b c : A} {l k m : ℕ}

variable {U : Finset (Ideal A)} {y : Fin n → A}
open Finset


theorem avoid_coset (h : ∀ P ∈ U, P.IsPrime ∧ ¬ aug J a ≤ P) :
    ∃ t ∈ J, ∀ P ∈ U, a+t ∉ P := by
  induction U using Finset.strongInductionOn
  rename_i U ih
  ·
    by_cases hn : U.Nonempty
    swap
    · exact ⟨0,J.zero_mem,fun P hp ↦ (hn ⟨P,hp⟩).elim⟩
    obtain ⟨P,hp,hmin⟩ := Finset.exists_minimal _ hn
    obtain ⟨t,ht,ho⟩ := ih _ (erase_ssubset hp) (fun Q hq ↦ h Q (mem_of_mem_erase hq))
    by_cases ha : a+t ∈ P
    swap
    · refine ⟨t,ht,fun Q hq ↦ ?_⟩
      by_cases he : Q=P
      · exact he.symm ▸ ha
      · exact ho Q (mem_erase.mpr ⟨he,hq⟩)
    have hj : ¬ J ≤ P := by
      intro hj
      apply (h P hp).2
      exact sup_le hj ((Ideal.span_singleton_le_iff_mem _).mpr ((P.add_mem_iff_left (hj ht)).mp ha))
    obtain ⟨s,hs,hs',hall⟩ := avoid_one (U:=U.erase P) (h P hp).1 hj
      (fun Q hq he ↦ hmin Q (mem_of_mem_erase hq) (lt_of_le_of_ne he (mem_erase.mp hq).1))
    refine ⟨t+s,J.add_mem ht hs,fun Q hq ↦ ?_⟩
    rw [← add_assoc]
    by_cases he : Q=P
    · rw [he,P.add_mem_iff_right ha]
      exact hs'
    · have he' := mem_erase.mpr ⟨he,hq⟩
      rw [Q.add_mem_iff_left (hall Q he')]
      exact ho Q he'

end BUFM.Geometry.FlatCut

end
end


-- Positive.CompletionOverResidue
section


/-! # Extension respecting a prescribed map of residue fields -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace Completion
variable {P : Ideal A} {I : Ideal T} {M : Ideal Λ} {c : A →+* T} {f : A →+* Λ}

variable [IsLocalRing T] [IsLocalRing Λ]

theorem on_residue {f g : T →+* E} (h : SameJets c P (maximalIdeal T))
    [IsLocalHom f] [IsLocalHom g] (he : f.comp c = g.comp c) : f = g := by
  have h₀ (u : T →+* E) [IsLocalHom u] : maximalIdeal T ^ 1 ≤ RingHom.ker u := by
    rw [pow_one]
    intro x hx
    rw [RingHom.mem_ker,← ResidueField.lift_residue_apply u,
      (residue_eq_zero_iff _).mpr hx,map_zero]
  exact same_at h (h₀ f) (h₀ g) he

theorem over_residue (h : SameJets c P (maximalIdeal T))
    (hΛ : Coefficient p Λ) (r : ResidueField T →+* ResidueField Λ)
    (hf : (residue Λ).comp f = (r.comp (residue T)).comp c) :
    ∃ g : T →+* Λ, g.comp c = f ∧ (residue Λ).comp g = r.comp (residue T) := by
  haveI := hΛ.complete
  haveI := hΛ.residue
  have hi : P ≤ Ideal.comap f (maximalIdeal Λ) := by
    rw [← h.center]
    intro a ha
    rw [Ideal.mem_comap,← residue_eq_zero_iff,← RingHom.comp_apply,hf,
      RingHom.comp_apply,RingHom.comp_apply,(residue_eq_zero_iff _).mpr ha,map_zero]
  obtain ⟨g,hg⟩ := extend h hi
  haveI : Finite (ResidueField (ResidueField Λ)) := Finite.of_surjective _ residue_surjective
  haveI := Series.toward_finite ((residue Λ).comp g)
  haveI := Series.toward_finite (r.comp (residue T))
  exact ⟨g,hg,on_residue h (by rw [RingHom.comp_assoc,hg,hf])⟩

end Completion
end BUFM.Incidence

end
end


-- Positive.LocalPointsOnIncidence
section


/-! # Factoring a local flag through the incidence ring -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

namespace FrameOpen
variable (C : FrameOpen o l s)

variable [IsLocalRing Λ] [IsNoetherianRing Λ] {u : R →+* Λ} {a : S →+* Λ}
    {V : Frames J ι Λ}

theorem lifts (h : F.Lies l s u a V)
    (g : C.algebra F →+* ResidueField Λ) (hj : g.comp (C.base F) = (residue Λ).comp u)
    (hb : g.comp (C.aux F) = (residue Λ).comp a)
    (ht : transition o (change g (C.frame F)) (change (residue Λ) V)) :
    ∃ f : C.algebra F →+* Λ, f.comp (C.base F) = u ∧ f.comp (C.aux F) = a ∧
      (residue Λ).comp f = g ∧ transition o (change f (C.frame F)) V := by
  obtain ⟨d,hd,he,hr,hv⟩ := C.localPoint u a V h.comp (g.comp (C.quotient F)) hj hb ht
  have hi : C.closedEquations F ≤ RingHom.ker d := by
    rw [C.satisfies,hd,he]
    exact h.adapt hv.symm
  let f := Ideal.Quotient.lift _ d (fun _ hx ↦ RingHom.mem_ker.mp (hi hx))
  refine ⟨f,hd,he,Ideal.Quotient.ringHom_ext ?_,hv⟩
  exact hr

omit [IsLocalRing Λ] in
theorem corresponding (h : F.Lies l s u a V)
    (r : C.A →+* Λ) (hj : r.comp C.j = u) (hb : r.comp C.b = a)
    (ht : transition o (change r C.U) V) :
    ∃ f : C.algebra F →+* Λ, f.comp (C.quotient F) = r := by
  have hi : C.closedEquations F ≤ RingHom.ker r := by
    rw [C.satisfies,hj,hb]
    exact h.adapt ht.symm
  exact ⟨Ideal.Quotient.lift _ r (fun _ hx ↦ RingHom.mem_ker.mp (hi hx)),rfl⟩

end FrameOpen
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.CompletedIncidenceFunctor
section



/-! # The formal flag functor at a closed point in an arbitrary adapted basis -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

namespace FrameOpen
variable (C : FrameOpen o l s)

variable [IsLocalRing T] {c : C.algebra F →+* T}
    {P : Ideal (C.algebra F)} {U : Frames J ι T}

theorem formal (h : SameJets c P (maximalIdeal T)) (ht : Coefficient p T)
    (hw : transition o (change c (C.frame F)) U) :
    F.AtFlag p l s (c.comp (C.base F)) (c.comp (C.aux F)) U := by
  haveI := ht.noetherian
  refine ⟨ht,((C.universal F).map c).adapt hw,?_⟩
  intro Λ _ _ hΛ u a V hV r hu ha hr
  haveI := hΛ.noetherian
  let d := (r.comp (residue T)).comp c
  have hd : transition o (change d (C.frame F)) (change (residue Λ) V) := by
    rw [hr]
    exact (hw.map (residue T)).map r
  obtain ⟨b,hb,hb',h₀,hbV⟩ := C.lifts hV d hu.symm ha.symm hd
  obtain ⟨f,hf,hfr⟩ := Completion.over_residue h hΛ r h₀
  have hv : transition o (change (f.comp c) (C.frame F)) V := hf.symm ▸ hbV
  refine ⟨f,⟨by rw [← RingHom.comp_assoc,hf,hb],by rw [← RingHom.comp_assoc,hf,hb'],
    hfr,(hw.map f).symm.trans hv⟩,?_⟩
  rintro g ⟨hg,hg',_,hgV⟩
  apply Completion.unique_map h hΛ
  rw [hf]
  exact C.detects (hg.trans hb.symm) (hg'.trans hb'.symm)
    (((hw.map g).trans hgV).trans hbV.symm)

end FrameOpen
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.RestrictedFrameOpen
section



/-! # Affine opens and closed projection on the incidence subspace -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

def Covered.projection (h : X.Covered) (F : FlagFamily R o) : Projection R (X.locus F) where
  p := X.P.p ∘ Subtype.val
  cont := X.P.cont.comp continuous_subtype_val
  closed := X.P.closed.comp (h.closed F).isClosedEmbedding_subtypeVal.isClosedMap

namespace Trivialization
variable (H : Trivialization X) (F)

theorem range_quotient :
    Set.range (PrimeSpectrum.comap (H.C.quotient F)) = H.incl ⁻¹' X.locus F := by
  rw [PrimeSpectrum.range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker,H.on_open]

def includeClosed (z : PrimeSpectrum (H.C.algebra F)) : X.locus F :=
  ⟨H.incl (PrimeSpectrum.comap (H.C.quotient F) z),by
    change PrimeSpectrum.comap (H.C.quotient F) z ∈ H.incl ⁻¹' X.locus F
    rw [← H.range_quotient]
    exact Set.mem_range_self _⟩

theorem range_closed :
    Set.range (H.includeClosed F) = Subtype.val ⁻¹' Set.range H.incl := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨q,hq⟩
  have ht : q ∈ Set.range (PrimeSpectrum.comap (H.C.quotient F)) := by
    rw [H.range_quotient,Set.mem_preimage,hq]
    exact x.property
  obtain ⟨z,rfl⟩ := ht
  exact ⟨z,Subtype.ext hq⟩

theorem open_embedding : IsOpenEmbedding (H.includeClosed F) := by
  have h := PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ (H.C.quotient F)
    Ideal.Quotient.mk_surjective
  have cont : Continuous (H.includeClosed F) :=
    (H.emb.continuous.comp h.continuous).subtype_mk _
  refine ⟨IsEmbedding.of_comp cont continuous_subtype_val
    (H.emb.isEmbedding.comp h.isEmbedding),?_⟩
  rw [H.range_closed]
  exact H.emb.isOpen_range.preimage continuous_subtype_val

end Trivialization

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end
