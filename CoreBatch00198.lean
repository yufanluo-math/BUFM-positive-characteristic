import BUFM.RootPlace
import BUFM.AbsolutePlaces
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.NumberField.Embeddings
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import BUFM.LocalPrimes
import BUFM.ViewBelow
import BUFM.ResidualCut
import BUFM.FrobDescent
import BUFM.FrobeniusOrder
import BUFM.FiniteSeparation
import BUFM.InitialSigns
import BUFM.ViewConjugates
import BUFM.QuadraticSign
import Mathlib.NumberTheory.RamificationInertia.Galois


-- Positive.RationalFibres
section




/-! # Prime ideals in a rational fibre of the selected set of places -/
noncomputable section
namespace BUFM.PositiveBG
open Module NumberField Primes UniqueFactorizationMonoid
universe u v w
set_option maxHeartbeats 1200000

namespace Sites
open scoped Classical
variable {K T : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {S : Set (Place K)} {U : Catalogue S T} [Fintype T]

def rational (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}

theorem rational_ne (p : ℕ) [Fact p.Prime] : rational p ≠ ⊥ :=
  mt Ideal.span_singleton_eq_bot.mp (Int.ofNat_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

theorem rational_max (p : ℕ) [Fact p.Prime] : (rational p).IsMaximal :=
  ((Ideal.span_singleton_prime (Int.ofNat_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp Fact.out)).isMaximal (rational_ne p)

abbrev extendsTo (K : Type u) [Field K] (p : ℕ) :=
  Ideal.map (algebraMap ℤ (𝓞 K)) (rational p)

theorem fibre_factor (Q : Ideal (𝓞 K)) :
    Q ∈ factors (extendsTo K p) ↔ Q.IsPrime ∧ Q ≠ ⊥ ∧ (p : 𝓞 K) ∈ Q := by
  have he : extendsTo K p = Ideal.span {(p : 𝓞 K)} := by
    rw [extendsTo,rational,Ideal.map_span,Set.image_singleton,map_natCast]
  have hd : Q ∣ extendsTo K p ↔ (p : 𝓞 K) ∈ Q := by
    rw [Ideal.dvd_iff_le,he,Ideal.span_singleton_le_iff_mem]
  constructor
  · intro h
    have hq := prime_of_factor _ h
    exact ⟨Ideal.isPrime_of_prime hq,hq.ne_zero,hd.mp (dvd_of_mem_factors h)⟩
  rintro ⟨hq,hne,hp⟩
  have hn : extendsTo K p ≠ 0 := Ideal.map_ne_bot_of_ne_bot (rational_ne p)
  obtain ⟨Q',hu,ha⟩ := exists_mem_factors_of_dvd hn
    ((Ideal.prime_iff_isPrime hne).mpr hq).irreducible (hd.mpr hp)
  exact (associated_iff_eq.mp ha).symm ▸ hu

end Sites

end BUFM.PositiveBG

end
end


-- Positive.RationalDegreeSum
section


/-! # The sum of completion degrees above a selected rational prime -/
noncomputable section
namespace BUFM.PositiveBG
open Module NumberField Primes UniqueFactorizationMonoid
universe u v w
set_option maxHeartbeats 1200000

namespace Sites
open scoped Classical
variable {K T : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {S : Set (Place K)} {U : Catalogue S T} [Fintype T]

abbrev degree (v : Place K) :=
  let l := rational (Primes.below v)
  let Q : Ideal (𝓞 K) := v.val
  Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) l Q * Ideal.inertiaDeg l Q

def FullFibre (S : Set (Place K)) (p : ℕ) :=
  ∀ v : Place K, Primes.below v = p → v ∈ S

theorem sum_at (U : Catalogue S T) (p : ℕ) [Fact p.Prime] (h : FullFibre S p) :
    (∑ i ∈ Finset.univ.filter (fun j ↦ Primes.below (U.primes j).val = p),
      degree (U.primes i).val) = Module.finrank ℚ K := by
  haveI := rational_max p
  rw [← Ideal.sum_ramification_inertia (𝓞 K) (rational p) ℚ K (rational_ne p)]
  refine Finset.sum_bij (fun i _ ↦ (show Ideal (𝓞 K) from (U.primes i).val.val)) ?_ ?_ ?_ ?_
  · intro i hi
    have hb := (Finset.mem_filter.mp hi).2
    have hmem := not_iff_not.mp (Primes.below_ne (v := (U.primes i).val) (p := p)) |>.mp hb
    exact Multiset.mem_toFinset.mpr ((fibre_factor _).mpr
      ⟨(U.primes i).val.property.1,(U.primes i).val.property.2,hmem⟩)
  · intro i _ j _ he
    exact U.primes.injective (Subtype.ext (Subtype.ext he))
  · intro Q hQ
    obtain ⟨hq,hn,hp⟩ := (fibre_factor _).mp (Multiset.mem_toFinset.mp hQ)
    let v : Place K := ⟨Q,hq,hn⟩
    have hv : Primes.below v = p :=
      (not_iff_not.mp (Primes.below_ne (v := v) (p := p))).mpr hp
    obtain ⟨i,hi⟩ := U.primes.surjective ⟨v,h v hv⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hi]; exact hv⟩,
      congrArg (fun v : S ↦ v.val.val) hi⟩
  intro i hi
  have hb := (Finset.mem_filter.mp hi).2
  simp only [degree,hb]

end Sites

end BUFM.PositiveBG

end
end


-- Positive.RationalCount
section



/-! # The real count and the local degrees in the same universe -/
noncomputable section
namespace BUFM.PositiveBG
open Module NumberField Primes UniqueFactorizationMonoid
universe u v w
set_option maxHeartbeats 1200000

namespace Sites
open scoped Classical
variable {K T : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {S : Set (Place K)} {U : Catalogue S T} [Fintype T]

theorem embeddings (w : Primes.Infinity K) :
    Fintype.card w.W = Module.finrank ℚ K :=
  (Fintype.card_congr w.σ).trans (NumberField.Embeddings.card K ℂ)

theorem sum_by_place (U : Catalogue S T) (p : ℕ) [Fact p.Prime] (h : FullFibre S p) :
    (∑ i ∈ Finset.univ.filter (fun j ↦ Primes.below (U.primes j).val = p),
      degree (U.primes i).val) = Fintype.card U.real.W :=
  (sum_at U p h).trans (embeddings U.real).symm

end Sites

end BUFM.PositiveBG

end
end


-- Positive.RationalSet
section





/-! # Finite sets of full fibres over rational primes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes NumberField
variable {A K N : Type u} [Field A] [Field K] [Field N] [NumberField A] [NumberField K]
    [NumberField N] [Algebra A K] [Algebra N K] {d : Set ℕ} {p : ℕ}

namespace RationalSet

def atField (A : Type u) [Field A] (d : Set ℕ) : Set (Place A) :=
  Primes.below ⁻¹' d

theorem prime (v : Place A) : (Primes.below v).Prime := by
  haveI := v.property.1
  haveI := Ideal.finiteQuotientOfFreeOfNeBot (S := 𝓞 A) v.val v.property.2
  exact CharP.char_is_prime (𝓞 A ⧸ v.val) (ringChar (𝓞 A ⧸ v.val))

theorem finite (A : Type u) [Field A] [NumberField A] (hd : d.Finite) :
    (atField A d).Finite := by
  have h : ∀ p ∈ d, {x : Place A | Primes.below x = p}.Finite := by
    intro p _
    by_cases hp : p.Prime
    · haveI : Fact p.Prime := ⟨hp⟩
      exact (atPrime_finite A p).subset fun _ hx ↦ (not_iff_not.mp below_ne).mp hx
    exact Set.finite_empty.subset fun x hx ↦ False.elim (hp ((show Primes.below x = p from hx) ▸ prime x))
  exact (hd.biUnion h).subset fun x hx ↦ Set.mem_iUnion₂.mpr ⟨_,hx,rfl⟩

theorem same (A : Type u) [Field A] [NumberField A] [Algebra A K] (v : Place K) :
    Primes.below (Reduction.below A v) = Primes.below v := by
  haveI : Fact (Primes.below v).Prime := ⟨prime v⟩
  exact (not_iff_not.mp below_ne).mpr ((FieldView.residue_below v _).mpr
    ((not_iff_not.mp below_ne).mp rfl))

theorem down (A : Type u) [Field A] [NumberField A] [Algebra A K] (v : Place K) :
    Reduction.below A v ∈ atField A d ↔ v ∈ atField K d := by
  change Primes.below (Reduction.below A v) ∈ d ↔ Primes.below v ∈ d
  rw [same]

end RationalSet

end BUFM.PositiveBG

end
end


-- Positive.CyclotomicLevel
section






/-! # Finite normal subgroups prescribing a cyclotomic precision -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

def Precision (U : OpenNormalSubgroup (GK L)) (p b : ℕ) [Fact p.Prime] : Prop :=
  ∀ g ∈ U.toSubgroup, toZModPow b (cyclotomic L p g) = 1

theorem refine_level (U : OpenNormalSubgroup (GK L)) (p b : ℕ) [Fact p.Prime] :
    ∃ H : OpenNormalSubgroup (GK L), H.toSubgroup ≤ U.toSubgroup ∧ Precision H p b := by
  haveI := compact_galois (K := L)
  haveI := top_group (K := L)
  haveI : TotallyDisconnectedSpace (GK L) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L))
  have hc := finite_levels (show Continuous (cyclotomic L p) from
    Units.continuous_val.comp (epsilon_continuous L)) b
  have ho := U.toOpenSubgroup.isOpen'.inter (hc.isOpen_fiber 1)
  obtain ⟨H,hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one ho
    ⟨U.toSubgroup.one_mem,map_one _⟩
  exact ⟨H,fun _ h ↦ (hH h).1,fun _ h ↦ (hH h).2⟩

omit [Fact p.Prime] in
theorem positive_norm (v : Place L) : 1 < Primes.norm v := by
  haveI := res_finite v
  haveI := res_max v
  exact lt_of_le_of_ne (Nat.card_pos (α := residueAt v)) (norm_ne_one v).symm

end Completions

end BUFM.PositiveBG

end
end


-- Positive.ActivePrimes
section




/-! # The finite prime index after complete enlargement of the fibres -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes NumberField
variable {A K N : Type u} [Field A] [Field K] [Field N] [NumberField A] [NumberField K]
    [NumberField N] [Algebra A K] [Algebra N K] {d : Set ℕ} {p : ℕ}

namespace RationalSet

open Sites
open scoped Classical
variable [Fact p.Prime] {S : Set (Place A)}

theorem exists_place (A : Type u) [Field A] [NumberField A] (p : ℕ) [Fact p.Prime] :
    ∃ v : Place A, Primes.below v = p := by
  haveI := rational_max p
  have h := Ideal.sum_ramification_inertia (𝓞 A) (rational p) ℚ A (rational_ne p)
  obtain ⟨Q,hQ,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (h.trans_ne (Module.finrank_pos (R := ℚ) (M := A)).ne')
  obtain ⟨hq,hn,hp⟩ := (fibre_factor _).mp (Multiset.mem_toFinset.mp hQ)
  exact ⟨⟨Q,hq,hn⟩,(not_iff_not.mp below_ne).mpr hp⟩

def active (h : d.Finite) := h.toFinset.filter Nat.Prime

theorem mem_active {h : d.Finite} {q : ℕ} : q ∈ active h ↔ q ∈ d ∧ q.Prime := by
  simp [active]

theorem in_active (h : d.Finite) (v : Place A) :
    v ∈ atField A d ↔ Primes.below v ∈ active h :=
  (and_iff_left (prime v)).symm.trans mem_active.symm

theorem prime_in (h : d.Finite) (hs : S ⊆ atField A d) (hp : ContainsP S p) :
    p ∈ active h := by
  obtain ⟨v,hv⟩ := exists_place A p
  rw [← hv]
  exact (in_active h v).mp (hs (hp v ((not_iff_not.mp below_ne).mp hv)))

end RationalSet

end BUFM.PositiveBG

end
end


-- Positive.FibreAction
section




/-! # The action on prolongations and contraction to a finite field -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 135000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open NumberField
variable {y z : Place A} {m m' : RootIdeal A} {s t : GK L}

omit [NumberField A] [Fact p.Prime] in
theorem unique_below (h : Above m y) (h' : Above m z) : y = z :=
  Subtype.ext (((FieldView.above_contract_iff h.1).mp h).trans
    ((FieldView.above_contract_iff h'.1).mp h').symm)

abbrev moved (R : FieldView L A) (l : RootIdeal L) (s : GK L) : RootIdeal A :=
  R.transfer (l.comap (ringAt s⁻¹))

omit [NumberField L] [NumberField A] [Fact p.Prime] in
theorem moved_relation {g : GK A} :
    (∀ a : AInt A, applyInt g a ∈ moved R l s ↔ a ∈ moved R l t) ↔
      s⁻¹ * R.emb g * t ∈ decomp l := by
  constructor
  · intro h a
    have he := h (R.integers (applyInt t a))
    rw [← R.integral_compat,R.transfer_iff,R.transfer_iff] at he
    change applyInt s⁻¹ (applyInt (R.emb g) (applyInt t a)) ∈ l ↔
      applyInt t⁻¹ (applyInt t a) ∈ l at he
    rwa [← apply_mul,← apply_mul,← apply_mul,inv_mul_cancel,apply_one] at he
  intro h a
  obtain ⟨b,rfl⟩ := R.integers.surjective a
  rw [moved,moved,← R.integral_compat,R.transfer_iff,R.transfer_iff]
  have he := h (applyInt t⁻¹ b)
  rwa [← apply_mul,mul_assoc,mul_inv_cancel,mul_one,apply_mul] at he

omit [NumberField L] [NumberField A] [Fact p.Prime] in
theorem moved_same (T : TransitivePrimes A)
    (hy : Above (moved R l s) y) (hz : Above (moved R l t) z) :
    y = z ↔ ∃ g : GK A, s⁻¹ * R.emb g * t ∈ decomp l := by
  constructor
  · rintro rfl
    obtain ⟨g,hg⟩ := T y _ _ hz hy
    exact ⟨g,(moved_relation (R := R) (s := s) (t := t) (g := g) (l := l)).mp hg⟩
  rintro ⟨g,hg⟩
  have he : (moved R l s).comap (ringAt g) = moved R l t :=
    Ideal.ext (fun a ↦ (moved_relation (R := R) (s := s) (t := t) (l := l) (g := g)).mpr hg a)
  have hh := moved_above hy g
  rw [he] at hh
  exact unique_below hh hz

end Completions

end BUFM.PositiveBG

end
end


-- Positive.NormalFibre
section


/-! # Identifying the fibres of the action map by the decomposition subgroup -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open NumberField
variable {y z : Place A} {m m' : RootIdeal A} {s t : GK L}

open scoped Pointwise

theorem double_coset {G : Type u} [Group G] {H D : Subgroup G} [H.Normal] {s t : G} :
    (∃ y ∈ H, s⁻¹ * y * t ∈ D) ↔ s⁻¹ * t ∈ H ⊔ D := by
  constructor
  · rintro ⟨y,hy,h⟩
    have h₁ : s⁻¹*y*s ∈ H := by
      simpa only [inv_inv] using (inferInstance : H.Normal).conj_mem _ hy s⁻¹
    have h₂ : s⁻¹*y*s ∈ H ⊔ D := (show H ≤ H ⊔ D from le_sup_left) h₁
    apply ((H ⊔ D).mul_mem_cancel_left h₂).mp
    rw [mul_assoc (s⁻¹*y),mul_inv_cancel_left]
    exact (show D ≤ H ⊔ D from le_sup_right) h
  intro h
  change s⁻¹*t ∈ (↑(H ⊔ D) : Set G) at h
  rw [Subgroup.normal_mul] at h
  obtain ⟨y,hy,z,hz,he⟩ := h
  refine ⟨s*y⁻¹*s⁻¹,(inferInstance : H.Normal).conj_mem _ (H.inv_mem hy) s,?_⟩
  rwa [← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,mul_assoc,← he,inv_mul_cancel_left]

omit [NumberField L] [NumberField A] [Fact p.Prime] in
theorem moved_iff [R.emb.range.Normal] (T : TransitivePrimes A)
    (hy : Above (moved R l s) y) (hz : Above (moved R l t) z) :
    y = z ↔ s⁻¹ * t ∈ R.emb.range ⊔ decomp l := by
  rw [moved_same T hy hz,← double_coset]
  constructor
  · rintro ⟨g,h⟩
    exact ⟨_,⟨g,rfl⟩,h⟩
  rintro ⟨_,⟨g,rfl⟩,h⟩
  exact ⟨g,h⟩

end Completions

end BUFM.PositiveBG

end
end


-- Positive.FibreMap
section


/-! # Contracting all prolongations of one rationally marked place -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open NumberField
variable {y z : Place A} {m m' : RootIdeal A} {s t : GK L}

abbrev Fibre (A : Type u) [Field A] [NumberField A] [Algebra L A] (v : Place L) :=
  {y : Place A // Reduction.below L y = v}

def contract (R : FieldView L A) (h : Above l v) (s : GK L) : Fibre A v :=
  ⟨(R.transfer_above (moved_above h s⁻¹)).choose,R.below_eq (moved_above h s⁻¹)
    (R.transfer_above (moved_above h s⁻¹)).choose_spec⟩

omit [Fact p.Prime] in
theorem above_contract (R : FieldView L A) (h : Above l v) (s : GK L) :
    Above (moved R l s) (contract R h s).val :=
  (R.transfer_above (moved_above h s⁻¹)).choose_spec

omit [Fact p.Prime] in
theorem contract_surjective (R : FieldView L A) (h : Above l v) (T : TransitivePrimes L) :
    Function.Surjective (contract R h) := by
  intro y
  obtain ⟨m,hm⟩ := prime_above y.val
  have ha := R.above_below hm
  rw [y.property] at ha
  obtain ⟨x,hx⟩ := T v _ _ ha h
  have he : moved R l x⁻¹ = m := by
    rw [moved,inv_inv,show l.comap (ringAt x) = R.pullPrime m from Ideal.ext hx,R.transfer_back]
  have hb := above_contract R h x⁻¹
  rw [he] at hb
  exact ⟨x⁻¹,Subtype.ext (unique_below hb hm)⟩

end Completions

end BUFM.PositiveBG

end
end


-- Positive.FibreSize
section



/-! # Counting the finite primes over a given prime of a Galois extension -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open NumberField
variable {y z : Place A} {m m' : RootIdeal A} {s t : GK L}

omit [Fact p.Prime] in
theorem fibre_size (R : FieldView L A) [R.emb.range.Normal] (T₀ : TransitivePrimes L)
    (T₁ : TransitivePrimes A) (h : Above l v) :
    Nat.card (Fibre A v) = (R.emb.range ⊔ decomp l).index := by
  let H := R.emb.range ⊔ decomp l
  have eq (s t : GK L) : contract R h s = contract R h t ↔ (s : GK L ⧸ H) = t := by
    rw [QuotientGroup.eq,← moved_iff T₁ (above_contract R h s) (above_contract R h t)]
    exact Subtype.ext_iff
  let f : GK L ⧸ H → Fibre A v := Quotient.lift (contract R h)
    (fun s t e ↦ (eq s t).mpr (Quotient.sound e))
  have hb : Function.Bijective f := by
    constructor
    · intro u w
      obtain ⟨s,rfl⟩ := QuotientGroup.mk_surjective u
      obtain ⟨t,rfl⟩ := QuotientGroup.mk_surjective w
      exact (eq s t).mp
    intro y
    obtain ⟨s,hs⟩ := contract_surjective R h T₀ y
    exact ⟨s,hs⟩
  exact (Nat.card_congr (Equiv.ofBijective f hb)).symm

omit [Fact p.Prime] in
theorem fibre_mul (R : FieldView L A) [R.emb.range.Normal] (T₀ : TransitivePrimes L)
    (T₁ : TransitivePrimes A) (h : Above l v) :
    Nat.card (Fibre A v) * R.emb.range.relindex (decomp l) = Module.finrank L A := by
  rw [fibre_size R T₀ T₁ h,mul_comm,← Subgroup.relindex_sup_left,
    Subgroup.relindex_mul_index (show R.emb.range ≤ R.emb.range ⊔ decomp l from le_sup_left),R.index]

end Completions

end BUFM.PositiveBG

end
end


-- Positive.FibreRamification
section



/-! # Computing the same fibre cardinality by the fundamental identity -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open NumberField
variable {y z : Place A} {m m' : RootIdeal A} {s t : GK L}

abbrev idealOf (v : Place L) : Ideal (𝓞 L) := v.val

def asIdeals (A : Type u) [Field A] [NumberField A] [Algebra L A] (v : Place L) :
    Fibre A v ≃ (idealOf v).primesOver (𝓞 A) where
  toFun y := ⟨y.val.val,y.val.property.1,⟨congrArg Subtype.val y.property.symm⟩⟩
  invFun q := by
    have h : idealOf v = q.val.comap (algebraMap (𝓞 L) (𝓞 A)) := q.property.2.over
    have hn : q.val ≠ ⊥ := by
      intro he
      rw [he,Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 A))] at h
      exact v.property.2 h
    exact ⟨⟨q.val,q.property.1,hn⟩,Subtype.ext h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev relative (v : Place L) (y : Place A) :=
  Ideal.ramificationIdx (algebraMap (𝓞 L) (𝓞 A)) (idealOf v) (idealOf y) *
  (idealOf v).inertiaDeg (idealOf y)

omit [Fact p.Prime] in
theorem ideal_mul [IsGalois L A] (hy : Reduction.below L y = v) :
    Nat.card (Fibre A v) * relative v y = Module.finrank L A := by
  haveI : (idealOf v).IsMaximal := res_max _
  haveI : (idealOf y).IsPrime := y.property.1
  haveI : (idealOf y).LiesOver (idealOf v) := ⟨congrArg Subtype.val hy.symm⟩
  have he := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (p := idealOf v) v.property.2 (𝓞 A) L A
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ (idealOf y) L A,
    Ideal.inertiaDegIn_eq_inertiaDeg _ (idealOf y) L A] at he
  rw [Nat.card_congr (asIdeals A v)]
  exact he

end Completions

end BUFM.PositiveBG

end
end


-- Positive.AbsoluteDegree
section



/-! # Multiplicativity of local degrees over the rational prime -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open NumberField
variable {y z : Place A} {m m' : RootIdeal A} {s t : GK L}

open Sites
omit [Fact p.Prime] in
theorem lies (v : Place L) : (idealOf v).LiesOver (rational (Primes.below v)) := by
  haveI : Fact (Primes.below v).Prime := ⟨RationalSet.prime v⟩
  refine ⟨(rational_max _).eq_of_le ?_ ?_⟩
  · haveI : (idealOf v).IsPrime := v.property.1
    exact (Ideal.IsPrime.comap _).ne_top
  rw [rational,Ideal.span_singleton_le_iff_mem]
  change (algebraMap ℤ (𝓞 L)) (Primes.below v) ∈ idealOf v
  rw [map_natCast]
  exact (not_iff_not.mp below_ne).mp rfl

omit [Fact p.Prime] in
theorem absolute_degree (hy : Reduction.below L y = v) :
    degree y = degree v * relative v y := by
  haveI : (idealOf v).IsPrime := v.property.1
  haveI : (idealOf v).IsMaximal := res_max _
  haveI : (idealOf y).IsPrime := y.property.1
  haveI : (idealOf y).LiesOver (idealOf v) := ⟨congrArg Subtype.val hy.symm⟩
  haveI : Fact (Primes.below v).Prime := ⟨RationalSet.prime v⟩
  let r := rational (Primes.below v)
  haveI : r.IsMaximal := rational_max _
  haveI : (idealOf v).LiesOver r := lies v
  have he : Primes.below y = Primes.below v := by rw [← same L y,hy]
  have hr := Ideal.ramificationIdx_algebra_tower (Q := idealOf y)
    (Ideal.map_ne_bot_of_ne_bot (S := 𝓞 A) (show idealOf v ≠ ⊥ from v.property.2))
    (Ideal.map_ne_bot_of_ne_bot (S := 𝓞 A) (show r ≠ ⊥ from rational_ne _))
    (Ideal.map_le_iff_le_comap.mpr (congrArg Subtype.val hy.symm).le)
  rw [degree,he]
  change Ideal.ramificationIdx (algebraMap ℤ (𝓞 A)) r (idealOf y) * r.inertiaDeg (idealOf y) = _
  rw [hr,Ideal.inertiaDeg_algebra_tower _ (idealOf v),mul_mul_mul_comm]

end Completions

end BUFM.PositiveBG

end
end


-- Positive.LocalIndex
section


/-! # Making every prescribed local degree large by one cyclotomic test -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

omit [Fact p.Prime] in
theorem finite_index (U : OpenNormalSubgroup (GK L)) : 0 < U.toSubgroup.index := by
  haveI := top_group (K := L)
  haveI := compact_galois (K := L)
  haveI := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen'
  exact Nat.card_pos

theorem congruent_power (h : Precision U p b) {g : GK L} (hg : IsFrobenius l v g)
    (hvp : Primes.below v ≠ p) :
    (Primes.norm v) ^ U.toSubgroup.relindex (decomp l) ≡ 1 [MOD p^b] := by
  let K₀ := U.toSubgroup.subgroupOf (decomp l)
  haveI : U.toSubgroup.Normal := U.isNormal'
  haveI : K₀.Normal := U.isNormal'.subgroupOf _
  have hk : g ^ U.toSubgroup.relindex (decomp l) ∈ U.toSubgroup :=
    K₀.pow_index_mem ⟨g,frob_decomp hg⟩
  have he := h _ hk
  have hc : cyclotomic L p g = Primes.norm v :=
    frobenius_law L p ⟨_,_,g,hg⟩ hvp
  rw [map_pow,hc,map_pow,map_natCast] at he
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_one,Nat.cast_pow,he]

theorem index_large (h : Precision U p 1) (f : Catalogue.FrobeniusExists L) (hl : Above l v)
    (hp : Primes.below v ≠ p) (hb : Primes.norm v ^ t < p) :
    t ≤ U.toSubgroup.relindex (decomp l) := by
  obtain ⟨g,hg⟩ := f _ _ hl
  have hm := congruent_power h hg hp
  rw [pow_one] at hm
  haveI : U.toSubgroup.Normal := U.isNormal'
  have hi := Nat.pos_of_dvd_of_pos (U.toSubgroup.relindex_dvd_index_of_normal (decomp l))
    (finite_index U)
  by_contra! he
  have hk := (Nat.pow_le_pow_right (positive_norm v).le he.le).trans_lt hb
  have hh := hm.eq_of_lt_of_lt hk (Fact.out : p.Prime).one_lt
  exact (one_lt_pow₀ (positive_norm v) hi.ne').ne' hh

end Completions

end BUFM.PositiveBG

end
end


-- Positive.DecompositionDegree
section


/-! # Local Galois index equals relative ramification times residue degree -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

open NumberField
variable {y z : Place A} {m m' : RootIdeal A} {s t : GK L}

open Sites
omit [Fact p.Prime] in
theorem degree_positive (v : Place L) : 0 < degree v := by
  haveI : Fact (Primes.below v).Prime := ⟨RationalSet.prime v⟩
  let r := rational (Primes.below v)
  haveI : r.IsMaximal := rational_max _
  haveI : (idealOf v).LiesOver r := lies v
  refine Nat.mul_pos (Nat.pos_of_ne_zero ?_) (Ideal.inertiaDeg_pos r (idealOf v))
  exact Ideal.IsDedekindDomain.ramificationIdx_ne_zero
    (Ideal.map_ne_bot_of_ne_bot (rational_ne _)) v.property.1
    (Ideal.map_le_iff_le_comap.mpr (Ideal.over_def (idealOf v) r).le)

omit [Fact p.Prime] in
theorem degree_index (R : FieldView L A) [IsGalois L A] [R.emb.range.Normal]
    (T₀ : TransitivePrimes L) (T₁ : TransitivePrimes A)
    (h : Above l v) (hy : Reduction.below L y = v) :
    degree y = degree v * R.emb.range.relindex (decomp l) := by
  have h₀ := fibre_mul R T₀ T₁ h
  have h₁ := ideal_mul hy
  have hp : 0 < Nat.card (Fibre A v) :=
    Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ h₀) Module.finrank_pos
  rw [absolute_degree hy,Nat.eq_of_mul_eq_mul_left hp (h₁.trans h₀.symm)]

end Completions

end BUFM.PositiveBG

end
end


-- Positive.UniformLocalIndex
section


/-! # Uniform local index bounds while retaining all earlier conditions -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

def LargeOn (U : OpenNormalSubgroup (GK L)) (S : Set (Place L)) (t : ℕ) : Prop :=
  ∀ v ∈ S, ∀ l, Above l v → t ≤ U.toSubgroup.relindex (decomp l)

omit [NumberField L] [Fact p.Prime] in
theorem LargeOn.mono (h : LargeOn U S t) {V : OpenNormalSubgroup (GK L)}
    (hv : V.toSubgroup ≤ U.toSubgroup) (hz : 0 < V.toSubgroup.index) : LargeOn V S t := by
  haveI : V.toSubgroup.Normal := V.isNormal'
  intro v hvs l hl
  refine (h v hvs l hl).trans (Nat.le_of_dvd ?_ (Subgroup.relindex_dvd_of_le_left _ hv))
  exact Nat.pos_of_dvd_of_pos (V.toSubgroup.relindex_dvd_index_of_normal _) hz

omit [Fact p.Prime] in
theorem uniformly (U : OpenNormalSubgroup (GK L)) (h : S.Finite)
    (f : Catalogue.FrobeniusExists L) (t : ℕ) :
    ∃ H : OpenNormalSubgroup (GK L), H.toSubgroup ≤ U.toSubgroup ∧ LargeOn H S t := by
  obtain ⟨m,hm⟩ := (h.image (fun v ↦ max (Primes.below v) (Primes.norm v ^ t))).exists_le
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (m+1)
  haveI : Fact q.Prime := ⟨hp⟩
  obtain ⟨H,hu,hH⟩ := refine_level U q 1
  refine ⟨H,hu,fun v hv l hl ↦ ?_⟩
  have he := (hm _ (Set.mem_image_of_mem _ hv)).trans_lt (show m < q from hq)
  exact index_large hH f hl (lt_of_le_of_lt (le_max_left _ _) he).ne
    (lt_of_le_of_lt (le_max_right _ _) he)

end Completions

end BUFM.PositiveBG

end
end


-- Positive.PrecisionAction
section


/-! # The local consequences of prescribing a cyclotomic congruence subgroup -/
noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
universe u v w
set_option maxHeartbeats 1200000

namespace Completions
open RationalSet
variable {L A K : Type u} [Field L] [Field A] [Field K] [NumberField L] [NumberField A] [NumberField K]
    [Algebra L A] [Algebra A K] [Algebra L K] [IsScalarTower L A K]
    {v : Place L} {l : RootIdeal L} {p b t : ℕ} [Fact p.Prime]
    {S : Set (Place L)} {d : Set ℕ} {R : FieldView L A} {U : OpenNormalSubgroup (GK L)}

def TrivialOn (R : FieldView L A) (m : RootIdeal A) (U : OpenNormalSubgroup (GK L)) :=
  ∀ x ∈ decomp m, R.emb x ∈ U.toSubgroup

variable {m : RootIdeal A} {y : Place A}

omit [NumberField L] [NumberField A] in
theorem Precision.inherit (h : Precision U p b) (a : TrivialOn R m U)
    [CharZero L] [CharZero A] {g : GK A} (hg : g ∈ decomp m) :
    toZModPow b (cyclotomic A p g) = 1 := by
  change toZModPow b (epsilon A p g).val = 1
  rw [← R.cyclotomic]
  exact h _ (a _ hg)

omit [NumberField L] in
theorem Precision.old (h : Precision U p b) (a : TrivialOn R m U)
    [CharZero L] (F : Catalogue.FrobeniusExists A) (hm : Above m y)
    (hy : Primes.below y ≠ p) : ∃ k, Primes.norm y = 1 + p^b*k := by
  obtain ⟨g,hg⟩ := F _ _ hm
  have he := h.inherit a (frob_decomp hg)
  have hc : cyclotomic A p g = Primes.norm y := frobenius_law A p ⟨_,_,_,hg⟩ hy
  rw [hc,map_natCast] at he
  have hp : 1 ≡ Primes.norm y [MOD p^b] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_one,he])
  have ht := (positive_norm y).le
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' ht).mp hp
  exact ⟨k,by rw [← hk,Nat.add_sub_of_le ht]⟩

theorem Precision.roots (h : Precision U p b) (a : TrivialOn R m U) (hb : 0 < b) :
    ∃ z : AlgebraicClosure A, IsPrimitiveRoot z (p^b) ∧
      ∀ g ∈ decomp m, actOn g z = z := by
  obtain ⟨z,hz⟩ := integral_root A p b
  haveI : Fact (1 < p^b) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt hb.ne'⟩
  refine ⟨z.val,hz.map_of_injective (f := (OK (AlgebraicClosure A)).subtype)
    Subtype.val_injective,fun g hg ↦ ?_⟩
  have he : toZModPow b (epsilon A p g).val = 1 := h.inherit a hg
  exact (root_action g hz).trans (by rw [he,ZMod.val_one,pow_one])

end Completions

end BUFM.PositiveBG

end
end
