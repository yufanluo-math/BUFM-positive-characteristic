import CoreBatch00350
import CoreBatch00353
import CoreBatch00198
import BUFM.FixedPower
import CoreBatch00195


-- Positive.CatalogueBrauer
section



/-! # Local Brauer invariants indexed by the actual prolongations -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes
universe u v w
set_option maxHeartbeats 1200000

open Polar CompactSupport CompactSupport.AtReal PadicInt Induction
variable {G K T J M : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {L : Catalogue S T} {π : GK K →* G} {z : J → Frobenius K}
    {p a : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
open CompactSupport.Segment Reduction.Classes
set_option synthInstance.maxHeartbeats 110000
open NormSymbol

structure BrauerMaps (L : Catalogue S T) (z : J → Frobenius K) where
  inv : ∀ v, Invariant (L.subgroup z v).subtype
  inj : ∀ v, Function.Injective (inv v)

theorem subgroup_compact (L : Catalogue S T) (z : J → Frobenius K) (v) :
    CompactSpace (L.subgroup z v) := by
  rcases v with i|j|x
  · exact compact_decomp (L.w i)
  · exact compact_decomp (z j).w
  · haveI : Finite (L.infiniteGroup x) := RealLift.finite (L.real.lift x)
    exact inferInstanceAs (CompactSpace (L.infiniteGroup x))

variable {hπ : Continuous π} {t : ClassTrace (Tate K e a) (L.places z hπ)}
def BrauerMaps.Restricts (B : BrauerMaps L z)
    (t : ClassTrace (Tate K e a) (L.places z hπ)) : Prop :=
  ∀ v, Induced t v (L.subgroup z v).subtype (B.inv v)

theorem BrauerMaps.faithful {B : BrauerMaps L z} (hb : B.Restricts t)
    (he : ∀ g, e (π g) = cyclotomic K p g) (v) : FaithfulInvariant t v := by
  haveI : CompactSpace ((L.places z hπ).D v) := subgroup_compact L z v
  exact NormSymbol.faithful (B.inj v) continuous_subtype_val Subtype.val_injective
    (fun g ↦ he g.val) (hb v)

theorem BrauerMaps.matches {B : BrauerMaps L z} (hb : B.Restricts t)
    (he : ∀ g, e (π g) = cyclotomic K p g) (i : T)
    {R : NormSymbol.Reciprocity (L.w i)} (hn : Normalized (B.inv (old i)) R) :
    Matches t (old i) (decomp (L.w i)).subtype (MonoidHom.id _) R := by
  intro u x hx
  exact @norm_formula K _ p a _ _ G _ _ _ (L.places z hπ) (old i) e
    (decomp (L.w i)).subtype t x (B.inv (old i)) continuous_subtype_val
    (fun g ↦ he g.val) (hb (old i)) u.val u.property.2 (hn u x hx (p^a))

end BUFM.Primes.Catalogue

end
end


-- Positive.DualityWithBrauerInvariants
section


/-! # From class-formation reciprocity and ordinary arithmetic duality to all trace inputs -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes
universe u v w
set_option maxHeartbeats 1200000

open Polar CompactSupport CompactSupport.AtReal PadicInt Induction
variable {G K T J M : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {L : Catalogue S T} {π : GK K →* G} {z : J → Frobenius K}
    {p a : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
open CompactSupport.Segment Reduction.Classes
set_option synthInstance.maxHeartbeats 110000
open NormSymbol
variable [Fintype T]

structure DualityTheorem (L : Catalogue S T) (p : ℕ) [Fact p.Prime] where
  degree : T → ℕ
  reciprocity : ∀ i, NormSymbol.Reciprocity (L.w i)
  trace : ∀ {J : Type u} [Fintype J] (z : J → Frobenius K),
    Function.Injective (fun j ↦ (z j).v) → (∀ j, (z j).v ∉ S) → (∀ j, below (z j).v ≠ p) →
    ∃ B : BrauerMaps L z, (∀ i, Normalized (B.inv (old i)) (reciprocity i)) ∧
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : GK K →* G) (q : Restricted (expand S z) π)
      (e : G →* ℤ_[p]) (he : FiniteLevels e), (∀ g, e (π g) = cyclotomic K p g) →
      ∀ b, 0 < b →
      ∃ t : ClassTrace (Tate K e b) (L.places z q.quotient.continuous),
        B.Restricts t ∧
        ∀ (M : Type u) [AddCommGroup M] [Finite M] (A : Action G M),
          ∀ ha : IsLocallyConstant A, (∀ x, p^b • x = (0 : M)) →
          DegreeThreeInjective A (L.places z q.quotient.continuous) ∧
          CupDuality t ha (scale_lc (he b)) ∧
          FiniteAndGlobalEuler A (L.places z q.quotient.continuous) degree

def DualityTheorem.symbols (H : DualityTheorem L p) : SymbolSystem L p where
  degree := H.degree
  reciprocity := H.reciprocity
  trace := by
    intro J _ z inj out away G _ _ _ _ π q e he h b hb
    obtain ⟨B,hB,htr⟩ := H.trace z inj out away
    obtain ⟨t,ht,hm⟩ := htr π q e he h b hb
    exact ⟨t,⟨B.faithful ht h,hm⟩,fun i ↦ B.matches ht h i (hB i)⟩

def ClassicalDuality (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {S : Set (Place K)}, S.Finite → ContainsP S p →
    ∀ {T : Type u} [Fintype T] (L : Catalogue S T), Nonempty (DualityTheorem L p)

theorem units_of_duality (h : ClassicalDuality K p) (u : HilbertClass K)
    (l : LocalGeneration K) : DualityWithUnits K p := by
  refine units_of_symbols ?_ u l
  intro S hs hp T _ L
  obtain ⟨H⟩ := h hs hp L
  exact ⟨H.symbols⟩

end BUFM.Primes.Catalogue

end
end


-- Positive.ArithmeticEulerFactors
section



/-! # Arithmetic Euler factors at the actual places -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Module Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
variable {G K T J M : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {L : Catalogue S T} {π : GK K →* G} {z : J → Frobenius K}
    {p a : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}

def localDegree (p : ℕ) (v : Place K) : ℕ :=
  if below v = p then Sites.degree v else 0

theorem sum_localDegree [Fintype T] (L : Catalogue S T) (hp : ContainsP S p) :
    ∑ i, localDegree p (L.primes i).val = Fintype.card L.real.W := by
  have hf : Sites.FullFibre S p := fun v h ↦ hp v ((not_iff_not.mp below_ne).mp h)
  simpa only [Finset.sum_filter,localDegree] using Sites.sum_by_place L p hf

/-- The local Euler characteristic at any finite prime. -/
def FiniteEuler (K : Type u) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∀ (v : Place K) (w : RootIdeal K), Above w v →
    ∀ (b : ℕ), 0 < b → ∀ (M : Type u) [AddCommGroup M] [Finite M]
      (A : Action (decomp w) M), IsLocallyConstant A → (∀ x, p^b • x = (0 : M)) →
      h₁ A = h₂ A * h₀ A * Nat.card M ^ localDegree p v

abbrev atReal (π : GK K →* G) (R : Infinity K) (i : R.W) :=
  π.comp (R.lift i).subgroup.subtype

/-- The global Euler characteristic, prior to any enumeration
or partition of the finite ramification set. -/
def GlobalEuler (K : Type u) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p → ∀ (R : Infinity K)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (π : GK K →* G), Restricted S π →
    ∀ (b : ℕ), 0 < b → ∀ (M : Type u) [AddCommGroup M] [Finite M]
      (A : Action G M), IsLocallyConstant A → (∀ x, p^b • x = (0 : M)) →
      h₀ A * h₂ A * Nat.card M ^ finrank ℚ K = h₁ A * ∏ i, h₀ (A.comp (atReal π R i))

variable [IsTopologicalGroup G] [T2Space G] [Fintype T] [Fintype J]

omit [NumberField K] [Fact p.Prime] in
theorem full_set (hs : S.Finite) (hp : ContainsP S p) (z : J → Frobenius K) :
    (expand S z).Finite ∧ ContainsP (expand S z) p :=
  ⟨hs.union (Set.finite_range _),fun v hv ↦ Or.inl (hp v hv)⟩

theorem euler (l : FiniteEuler K p) (g : GlobalEuler K p)
    (hs : S.Finite) (hp : ContainsP S p) (L : Catalogue S T)
    (hz : ∀ j, below (z j).v ≠ p) (q : Restricted (expand S z) π)
    (ha : 0 < a) [Finite M] (h : IsLocallyConstant A) (hm : ∀ x, p^a • x = (0 : M)) :
    FiniteAndGlobalEuler A (L.places z q.quotient.continuous)
      (fun i ↦ localDegree p (L.primes i).val) := by
  let Ω := L.places z q.quotient.continuous
  refine ⟨sum_localDegree L hp,fun i ↦ ?_,fun j ↦ ?_,?_⟩
  · exact l _ _ (L.above i) a ha M (A.comp (Ω.i (old i))) (h.comp_continuous (Ω.cont _)) hm
  · have he := l _ _ (z j).frob.1 a ha M (A.comp (Ω.i (aux j))) (h.comp_continuous (Ω.cont _)) hm
    rwa [localDegree,if_neg (hz j),pow_zero,mul_one] at he
  · obtain ⟨hS,hP⟩ := full_set hs hp z
    rw [Sites.embeddings L.real]
    exact g _ hS hP L.real π q a ha M A h hm

end BUFM.Primes.Catalogue

end
end


-- Positive.LocalizationAtRealPlaces
section


/-! # Degree three only needs restriction to the real places -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Module Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
variable {G K T J M : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {L : Catalogue S T} {π : GK K →* G} {z : J → Frobenius K}
    {p a : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}

/-- Injectivity in Tate's high-degree localization theorem, in degree
three. Only the real decomposition groups occur here. -/
def RealLocalization (K : Type u) [Field K] (p : ℕ) : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p → ∀ (R : Infinity K)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (π : GK K →* G), Restricted S π →
    ∀ (b : ℕ), 0 < b → ∀ (M : Type u) [AddCommGroup M] [Finite M]
      (A : Action G M), IsLocallyConstant A → (∀ x, p^b • x = (0 : M)) →
      ∀ c, LC₃ c → (∀ g h k l, d₃ A c g h k l = 0) →
        (∀ i, ∃ f, LC₂ f ∧ ∀ g h k, d₂ (A.comp (atReal π R i)) f g h k =
          c (atReal π R i g) (atReal π R i h) (atReal π R i k)) → ∃ f, LC₂ f ∧ d₂ A f = c

variable [IsTopologicalGroup G] [T2Space G] [Fintype J]

omit [NumberField K] [Fact p.Prime] in
theorem localize_three (l : RealLocalization K p)
    (hs : S.Finite) (hp : ContainsP S p) (L : Catalogue S T)
    (q : Restricted (expand S z) π) (ha : 0 < a) [Finite M] (h : IsLocallyConstant A)
    (hm : ∀ x, p^a • x = (0 : M)) :
    DegreeThreeInjective A (L.places z q.quotient.continuous) := by
  obtain ⟨hS,hP⟩ := full_set hs hp z
  intro c hc hk hf
  exact l _ hS hP L.real π q a ha M A h hm c hc hk (fun i ↦ hf (infinity i))

end BUFM.Primes.Catalogue

end
end


-- Positive.FieldBrauerInvariants
section


/-! # Local Brauer maps chosen before the ramification set -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Module Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
variable {G K T J M : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {L : Catalogue S T} {π : GK K →* G} {z : J → Frobenius K}
    {p a : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}

open NormSymbol

/-- Invariants at the decomposition groups of the field. The Artin
homomorphism here has the convention of the cyclic algebra formula. -/
structure Invariants (K : Type u) [Field K] [NumberField K] where
  finite : ∀ (v : Place K) (w : RootIdeal K), Above w v → Invariant (decomp w).subtype
  finite_inj : ∀ v w hw, Function.Injective (finite v w hw)
  real : ∀ (σ : K →+* ℂ) (c : GK K) (h : RealLift σ c), Invariant h.subgroup.subtype
  real_inj : ∀ σ c h, Function.Injective (real σ c h)
  reciprocity : ∀ (v : Place K) (w : RootIdeal K), Above w v → NormSymbol.Reciprocity w
  cyclic : ∀ v w hw, Normalized (finite v w hw) (reciprocity v w hw)

namespace Invariants

variable (I : Invariants K) (R : Infinity K)

inductive At : Place K ⊕ R.W → (H : Subgroup (GK K)) → Invariant H.subtype → Prop
  | finite (v : Place K) (w : RootIdeal K) (h : Above w v) :
    At (.inl v) (decomp w) (I.finite v w h)
  | real (i : R.W) :
    At (.inr i) (R.lift i).subgroup (I.real (R.σ i) (R.c i) (R.lift i))

def listed (L : Catalogue S T) (z : J → Frobenius K) : BrauerMaps L z where
  inv v := by
    rcases v with i|j|k
    · exact I.finite _ _ (L.above i)
    · exact I.finite _ _ (z j).frob.1
    · exact I.real _ _ (L.real.lift k)
  inj v := by
    rcases v with i|j|k
    · exact I.finite_inj _ _ (L.above i)
    · exact I.finite_inj _ _ (z j).frob.1
    · exact I.real_inj _ _ (L.real.lift k)

def label (L : Catalogue S T) (z : J → Frobenius K) :
    T ⊕ J ⊕ L.real.W → Place K ⊕ L.real.W :=
  Sum.elim (fun i ↦ .inl (L.primes i).val) (Sum.elim (fun j ↦ .inl (z j).v) Sum.inr)

theorem listed_at (L : Catalogue S T) (z : J → Frobenius K) (v) :
    At I L.real (label L z v) (L.subgroup z v) ((I.listed L z).inv v) := by
  rcases v with i|j|k
  · exact .finite _ _ (L.above i)
  · exact .finite _ _ (z j).frob.1
  · exact .real k

end Invariants

end BUFM.Primes.Catalogue

end
end


-- Positive.PlacesForDuality
section


/-! # The finite and real places used for compact cohomology -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Module Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
variable {G K T J M : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {L : Catalogue S T} {π : GK K →* G} {z : J → Frobenius K}
    {p a : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}

open NormSymbol

namespace Invariants

variable {U : Type u} {R : Infinity K}

structure Enumeration (S : Set (Place K)) (R : Infinity K) (f : U → Place K ⊕ R.W) : Prop where
  inj : Function.Injective f
  finite : ∀ v, v ∈ S ↔ ∃ i, f i = .inl v
  real : ∀ i, ∃ j, f j = .inr i

omit [NumberField K] in
theorem enumerated (L : Catalogue S T) (z : J → Frobenius K)
    (hi : Function.Injective (fun j ↦ (z j).v)) (ho : ∀ j, (z j).v ∉ S) :
    Enumeration (expand S z) L.real (label L z) := by
  constructor
  · rintro (i|j|k) (i'|j'|k') h <;> simp only [label,Sum.elim_inl,Sum.elim_inr,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h ⊢
    · exact L.primes.injective (Subtype.ext h)
    · exact False.elim (ho j' (h ▸ (L.primes i).property))
    · exact False.elim (ho j (h.symm ▸ (L.primes i').property))
    · exact hi h
    · exact h
  · intro v
    constructor
    · rintro (hv|⟨j,rfl⟩)
      · refine ⟨.inl (L.primes.symm ⟨v,hv⟩),?_⟩
        simp only [label,Sum.elim_inl,Equiv.apply_symm_apply]
      exact ⟨.inr (.inl j),rfl⟩
    rintro ⟨i|j|k,h⟩
    · have he : (L.primes i).val = v := Sum.inl.inj h
      exact .inl (he ▸ (L.primes i).property)
    · exact .inr ⟨j,Sum.inl.inj h⟩
    · cases h
  · exact fun i ↦ ⟨.inr (.inr i),rfl⟩

end Invariants

end BUFM.Primes.Catalogue

end
end


-- Positive.CompactArithmeticDuality
section


/-! # Compact duality for one list of all places -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Module Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
variable {G K T J M : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {L : Catalogue S T} {π : GK K →* G} {z : J → Frobenius K}
    {p a : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}

open NormSymbol

variable {U : Type u} {R : Infinity K}

def collection (d : U → Subgroup (GK K)) {π : GK K →* G} (hπ : Continuous π) : Places G U where
  D i := d i
  i v := π.comp (d v).subtype
  cont _ := hπ.comp continuous_subtype_val

/-- Compact support duality in degrees two and three, with a trace
which gives the chosen invariant at each place. This formulation
does not distinguish the original primes from auxiliary ones. -/
def CompactDuality (I : Invariants K) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p → ∀ (R : Infinity K)
    {U : Type u} [Fintype U] (f : U → Place K ⊕ R.W), Invariants.Enumeration S R f →
    ∀ (d : U → Subgroup (GK K)) (φ : ∀ i, Invariant (d i).subtype),
      (∀ i, Invariants.At I R (f i) (d i) (φ i)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : GK K →* G) (q : Restricted S π)
      (e : G →* ℤ_[p]) (he : FiniteLevels e), (∀ g, e (π g) = cyclotomic K p g) →
      ∀ b, 0 < b →
      ∃ t : ClassTrace (Tate K e b) (collection d q.quotient.continuous),
        (∀ i, Induced t i (d i).subtype (φ i)) ∧
        ∀ (M : Type u) [AddCommGroup M] [Finite M] (A : Action G M),
          ∀ ha : IsLocallyConstant A, (∀ x, p^b • x = (0 : M)) →
          CupDuality t ha (scale_lc (he b))

structure ArithmeticDuality (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop where
  finite : FiniteEuler K p
  global : GlobalEuler K p
  three : RealLocalization K p
  compact : ∃ I : Invariants K, CompactDuality I p

theorem ArithmeticDuality.classical (H : ArithmeticDuality K p) : ClassicalDuality K p := by
  intro S hs hp T _ L
  obtain ⟨I,hI⟩ := H.compact
  refine ⟨⟨fun i ↦ localDegree p (L.primes i).val,
    fun i ↦ I.reciprocity _ _ (L.above i),?_⟩⟩
  intro J _ z hi ho hz
  refine ⟨I.listed L z,fun i ↦ I.cyclic _ _ (L.above i),?_⟩
  intro G _ _ _ _ π q e he hc b hb
  obtain ⟨hS,hP⟩ := full_set hs hp z
  obtain ⟨t,ht,hd⟩ := hI _ hS hP L.real _ (Invariants.enumerated L z hi ho)
    (L.subgroup z) (I.listed L z).inv (I.listed_at L z) π q e he hc b hb
  refine ⟨t,ht,?_⟩
  intro M _ _ A ha hm
  exact ⟨localize_three H.three hs hp L q hb ha hm,hd M A ha hm,
    euler H.finite H.global hs hp L hz q hb ha hm⟩

end BUFM.Primes.Catalogue

end
end


-- Positive.RealPlacesInCollection
section


/-! # The degree three localization test for an arbitrary enumeration of the places -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000
variable {G K M U : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
    {I : Invariants K} {R : Infinity K}

theorem subgroup_real {i : R.W} {J : Subgroup (GK K)} {φ : Invariant J.subtype}
    (h : Invariants.At I R (.inr i) J φ) : J = (R.lift i).subgroup := by
  cases h
  rfl

variable [IsTopologicalGroup G] [T2Space G] {f : U → Place K ⊕ R.W}
    {d : U → Subgroup (GK K)} {φ : ∀ i, Invariant (d i).subtype}

theorem all_real (hf : Invariants.Enumeration S R f)
    (hd : ∀ i, Invariants.At I R (f i) (d i) (φ i)) (v : R.W) :
    ∃ j, d j = (R.lift v).subgroup := by
  obtain ⟨j,hj⟩ := hf.real v
  have h := hd j
  rw [hj] at h
  exact ⟨j,subgroup_real h⟩

omit [NumberField K] [Fact p.Prime] in
theorem degree_three_collection [Finite M] (r : RealLocalization K p) (hs : S.Finite)
    (hp : ContainsP S p) (q : Restricted S π)
    (cov : ∀ i : R.W, ∃ j, d j = (R.lift i).subgroup)
    (hb : 0 < b) (ha : IsLocallyConstant A) (hm : ∀ x, p^b • x = (0 : M)) :
    DegreeThreeInjective A (collection d q.quotient.continuous) := by
  intro c hc hk hf
  apply r S hs hp R π q b hb M A ha hm c hc hk
  intro i
  obtain ⟨j,hj⟩ := cov i
  unfold atReal
  rw [← hj]
  exact hf j

end BUFM.Primes.Catalogue

end
end


-- Positive.RadicalUnitInertia
section


/-! # Inertia fixes prime-to-residue-characteristic roots of units -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

open NumberField
namespace Radical
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {w : RootIdeal K} {a b x y : AInt K} {m n : ℕ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 215000

omit [NumberField K] in
theorem ratio (hm : 0 < m) (hx : x ≠ 0) (hy : y ^ m = x ^ m) :
    ∃ z : AInt K, z ^ m = 1 ∧ y = x * z := by
  have hx' : x.val ≠ 0 := fun h ↦ hx (Subtype.ext h)
  have hz : (y.val/x.val)^m = 1 := by
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hx')]
    exact congrArg Subtype.val hy
  have hi : IsIntegral ℤ (y.val / x.val) := IsIntegral.of_pow hm (hz.symm ▸ isIntegral_one)
  exact ⟨⟨_,hi⟩,Subtype.ext hz,Subtype.ext (mul_div_cancel₀ _ hx').symm⟩

omit [NumberField K] in
theorem fixes_root (hw : w.IsPrime) (g : inertia w) (hm : (m:AInt K) ∉ w)
    (hx : x ∉ w) (h : (absAct K).act g.val (x ^ m) = x ^ m) :
    (absAct K).act g.val x = x := by
  haveI := hw
  let y := (absAct K).act g.val x
  let f := Ideal.Quotient.mk w
  have he : f y = f x := inert_eq.mp g.property x
  have hn : f x ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hx
  have hp : (m : AInt K ⧸ w) ≠ 0 := by
    rw [← map_natCast f]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp hm
  have hd : y ^ m = x ^ m := by rw [_root_.map_pow] at h;exact h
  have hv := geom_sum₂_mul y x m
  rw [hd,sub_self,mul_eq_zero] at hv
  apply sub_eq_zero.mp
  apply hv.resolve_left
  intro ha
  apply_fun f at ha
  simp only [_root_.map_sum,_root_.map_mul,_root_.map_pow,he,geom_sum₂_self,map_zero] at ha
  exact mul_ne_zero hp (pow_ne_zero _ hn) ha

omit [NumberField K] in
theorem fixes_unity (hw : w.IsPrime) (g : inertia w) (hm : (m:AInt K) ∉ w)
    (hm' : 0 < m) (hx : x ^ m = 1) :
    (absAct K).act g.val x = x := by
  apply fixes_root hw g hm _ (by rw [hx,map_one])
  intro he
  exact hw.ne_top ((Ideal.eq_top_iff_one w).mpr (hx ▸ (hw.pow_mem_iff_mem m hm').mpr he))

end Radical

end RootAction
end BUFM.PositiveBG

end
end


-- Positive.UniformizerPowerObstruction
section



/-! # A uniformizer times a unit is never a proper integral power -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

open NumberField
namespace Radical
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {w : RootIdeal K} {a b x y : AInt K} {m n : ℕ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 215000

variable {π : OK K}

omit [NumberField K] in
theorem no_power (hm : 1 < m) (hp : v.val.IsMaximal) (hπ : π ∈ v.val)
    (h₀ : π ∉ v.val^2) {z c : OK K} (hc : c ∉ v.val) (he : z^m = π*c) : False := by
  have hz : z ∈ v.val :=
    v.property.1.mem_of_pow_mem m (by rw [he];exact Ideal.mul_mem_right _ _ hπ)
  have hh : π*c ∈ v.val^2 := he ▸ Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow hz m)
  obtain ⟨d,i,hi,h⟩ := hp.exists_inv hc
  apply h₀
  have ht : d * (π*c) + π*i = π := by rw [mul_left_comm,← mul_add,h,mul_one]
  rw [← ht]
  exact (v.val^2).add_mem (Ideal.mul_mem_left _ _ hh) (by
    rw [sq];exact Ideal.mul_mem_mul hπ hi)

theorem rational_multiple (hw : Above w v) (hp : π ≠ 0) (h : x ^ m = emb K π)
    (hy : y ∉ w) (he : ∀ a, (absAct K).act a (x*y) = x*y) :
    ∃ z c : OK K, c ∉ v.val ∧ z ^ m = π*c := by
  have hn : emb K π ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr hp
  have hs (a : GK K) : (absAct K).act a (y^m) = y^m := by
    have hm := congrArg (fun z ↦ z^m) (he a)
    change ((absAct K).act a (x*y))^m = (x*y)^m at hm
    rw [← _root_.map_pow,mul_pow,h,_root_.map_mul,fixed_scalar] at hm
    exact mul_left_cancel₀ hn hm
  obtain ⟨z,hz⟩ := rational he
  obtain ⟨c,hc⟩ := rational hs
  refine ⟨z,c,fun hu ↦ hy (hw.1.mem_of_pow_mem m (hc ▸ (over hw c).mpr hu)),?_⟩
  apply emb_injective
  rw [_root_.map_pow,hz,mul_pow,h,_root_.map_mul,hc]

end Radical

end RootAction
end BUFM.PositiveBG

end
end


-- Positive.InertiaMovesRadical
section


/-! # A proper tame radical of a uniformizer cannot be inertia-fixed -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

open NumberField
namespace Radical
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {w : RootIdeal K} {a b x y : AInt K} {m n : ℕ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 215000

theorem no_fixed_radical {π : OK K} (hw : Above w v)
    (hp : π ∈ v.val) (hu : π ∉ v.val ^ 2)
    (hm : 1 < m) (ht : (m:AInt K) ∉ w) (h : x ^ m = emb K π)
    (hf : ∀ a : inertia w, (absAct K).act a.val x = x) : False := by
  haveI := compact_galois (K := K)
  haveI := hw.1
  have hn : π ≠ 0 := fun e ↦ hu (e.symm ▸ (v.val ^ 2).zero_mem)
  have hm' : 0 < m := by omega
  have hx : x ≠ 0 := by
    intro e
    rw [e,zero_pow hm'.ne'] at h
    exact hn (emb_injective (h.symm.trans (map_zero _).symm))
  have hr (y : (absAct K).Orbit x) : ∃ z : AInt K, z ^ m = 1 ∧ y.val = x * z := by
    apply ratio hm' hx
    obtain ⟨_,a,rfl⟩ := y
    change ((absAct K).act a x)^m = _
    rw [← _root_.map_pow,h,fixed_scalar]
  let f := Ideal.Quotient.mk w
  have hi (y : (absAct K).Orbit x) : (absAct K).inertiallyFixed f y.val := by
    intro a ha
    let u : inertia w := ⟨a,inert_eq.mpr ha⟩
    obtain ⟨z,hz,he⟩ := hr y
    rw [he,_root_.map_mul,hf u,fixes_unity hw.1 u ht hm' hz]
  have ht' (y : (absAct K).Orbit x) : ∃ z, f z ≠ 0 ∧ y.val = x*z := by
    obtain ⟨z,hz,he⟩ := hr y
    exact ⟨z,((IsUnit.of_pow_eq_one hz hm'.ne').map f).ne_zero,he⟩
  obtain ⟨y,hy,he⟩ := (absAct K).descent hi ht'
  obtain ⟨z,c,hc,hz⟩ := rational_multiple hw hn h (mt Ideal.Quotient.eq_zero_iff_mem.mpr hy) he
  exact no_power hm (res_max v) hp hu hc hz

end Radical

end RootAction
end BUFM.PositiveBG

end
end


-- Positive.IntegralRadicalFactors
section


/-! # Integral factors for the Kummer action -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

open NumberField
namespace Radical
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {w : RootIdeal K} {a b x y : AInt K} {m n : ℕ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 215000

variable {π : OK K} [NeZero m]

omit [NumberField K] in
theorem root_int (a : OK K) : ∃ r : AInt K, r ^ m = emb K a := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (emb K a).val (NeZero.pos m)
  exact ⟨⟨x,IsIntegral.of_pow (NeZero.pos m) (hx.symm ▸ (emb K a).property)⟩,Subtype.ext hx⟩

omit [NumberField K] in
theorem scalar_nonzero (hp : π ≠ 0) (hx : x ^ m = emb K π) : x ≠ 0 := by
  intro h
  rw [h,zero_pow (NeZero.ne _)] at hx
  exact hp (emb_injective (hx.symm.trans (map_zero _).symm))

omit [NumberField K] in
theorem acts_by (hp : π ≠ 0) (hx : x ^ m = emb K π) (g : GK K) :
    ∃ z : rootsOfUnity m (AInt K), (absAct K).act g x = x * z.val.val := by
  obtain ⟨z,hz,h⟩ := ratio (NeZero.pos m) (scalar_nonzero hp hx)
    (show ((absAct K).act g x)^m = x^m by rw [← _root_.map_pow,hx,fixed_scalar])
  exact ⟨rootsOfUnity.mkOfPowEq z hz,h⟩

omit [NumberField K] in
theorem factor_fixed (hw : w.IsPrime) (hm : (m : AInt K) ∉ w)
    (z : rootsOfUnity m (AInt K)) (g : inertia w) :
    (absAct K).act g.val z.val.val = z.val.val := by
  apply fixes_unity hw g hm (NeZero.pos m)
  rw [← Units.val_pow_eq_pow_val,z.property,Units.val_one]

theorem size_unity (K : Type u) [Field K] [NumberField K] (m : ℕ) [NeZero m] :
    Nat.card (rootsOfUnity m (AInt K)) = m := by
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) m
  let z : AInt K := ⟨x,hx.isIntegral (NeZero.pos m)⟩
  have hz : IsPrimitiveRoot z m :=
    ⟨Subtype.ext hx.pow_eq_one,fun i hi ↦ hx.dvd_of_pow_eq_one i (congrArg Subtype.val hi)⟩
  rw [Nat.card_eq_fintype_card,hz.card_rootsOfUnity]

end Radical

end RootAction
end BUFM.PositiveBG

end
end


-- Positive.IntegralTameCharacter
section


/-! # The Kummer character does not depend on the chosen radical -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

open NumberField
namespace Radical
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {w : RootIdeal K} {a b x y : AInt K} {m n : ℕ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 215000

variable [NeZero m] {π : OK K} (hw : w.IsPrime) (hm : (m : AInt K) ∉ w)
    (hp : π ≠ 0)

def factor (hp : π ≠ 0) (hx : x ^ m = emb K π) (g : GK K) := (acts_by hp hx g).choose

omit [NumberField K] in
theorem factor_eq (hx : x ^ m = emb K π) (g : GK K) :
    (absAct K).act g x = x * (factor hp hx g).val.val := (acts_by hp hx g).choose_spec

def character (hw : w.IsPrime) (hm : (m : AInt K) ∉ w)
    (hp : π ≠ 0) (hx : x ^ m = emb K π) : inertia w →* rootsOfUnity m (AInt K) where
  toFun g := factor hp hx g.val
  map_one' := by
    apply rootsOfUnity.coe_injective
    apply mul_left_cancel₀ (scalar_nonzero hp hx)
    change x * (factor hp hx 1).val.val = x * 1
    rw [← factor_eq,Action.one,mul_one]
  map_mul' g h := by
    apply rootsOfUnity.coe_injective
    apply mul_left_cancel₀ (scalar_nonzero hp hx)
    change x * (factor hp hx (g.val*h.val)).val.val =
      x * ((factor hp hx g.val).val.val * (factor hp hx h.val).val.val)
    rw [← factor_eq,Action.mul,factor_eq hp hx h.val,_root_.map_mul,
      factor_fixed hw hm _ g,factor_eq hp hx g.val,mul_assoc]

omit [NumberField K] in
theorem factor_at (hx : x ^ m = emb K π) (g : inertia w) :
    (absAct K).act g.val x = x * (character hw hm hp hx g).val.val :=
  factor_eq hp hx g.val

omit [NumberField K] in
theorem any_root (hx : x ^ m = emb K π) (hy : y ^ m = emb K π) (g : inertia w) :
    (absAct K).act g.val y = y * (character hw hm hp hx g).val.val := by
  obtain ⟨a,ha,rfl⟩ := ratio (NeZero.pos m) (scalar_nonzero hp hx) (hy.trans hx.symm)
  rw [_root_.map_mul,fixes_unity hw g hm (NeZero.pos m) ha,factor_at hw hm hp hx,mul_right_comm]

end Radical

end RootAction
end BUFM.PositiveBG

end
end


-- Positive.TameCharacterSurjective
section


/-! # Surjectivity at every finite Kummer level of a uniformizer -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

open NumberField
namespace Radical
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {w : RootIdeal K} {a b x y : AInt K} {m n : ℕ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 215000

variable [NeZero m] {π : OK K} (hw : w.IsPrime) (hm : (m : AInt K) ∉ w)
    (hp : π ≠ 0)

theorem onto (h : Above w v) (hπ : π ∈ v.val) (hu : π ∉ v.val ^ 2)
    (hx : x ^ m = emb K π) : Function.Surjective (character hw hm hp hx) := by
  let c := character hw hm hp hx
  let d := Nat.card c.range
  have hd : d ∣ m := by
    have ht := c.range.card_subgroup_dvd_card
    rw [size_unity K m] at ht
    exact ht
  obtain ⟨n,hn⟩ := hd
  have hn' : n ≠ 0 := by intro he;rw [he,mul_zero] at hn;exact NeZero.ne _ hn
  rw [← MonoidHom.range_eq_top]
  apply Subgroup.eq_top_of_card_eq
  rw [size_unity K m]
  by_cases he : n = 1
  · rw [he,mul_one] at hn;exact hn.symm
  have hh : (n : AInt K) ∉ w := by
    intro hc
    apply hm
    rw [hn,Nat.cast_mul]
    exact w.mul_mem_left _ hc
  have hz : (x ^ d)^n = emb K π := by rw [← pow_mul,← hn,hx]
  exfalso
  refine no_fixed_radical h hπ hu (by omega) hh hz (fun a ↦ ?_)
  let b : c.range := ⟨c a,a,rfl⟩
  have hb : (c a)^d = 1 := congrArg Subtype.val (pow_card_eq_one' (x:=b))
  have hb' : (c a).val.val^d = 1 :=
    congrArg (fun z : rootsOfUnity m (AInt K) ↦ z.val.val) hb
  rw [_root_.map_pow,factor_at hw hm hp hx,mul_pow,hb',mul_one]

omit [NumberField K] in
theorem locally_constant (hx : x ^ m = emb K π) :
    IsLocallyConstant (character hw hm hp hx) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro g
  have hl : IsLocallyConstant fun h : inertia w ↦ (absAct K).act h.val x :=
    ((absAct K).lc x).comp_continuous continuous_subtype_val
  refine ⟨_,hl.isOpen_fiber ((absAct K).act g.val x),rfl,fun a ha ↦ ?_⟩
  apply rootsOfUnity.coe_injective
  apply mul_left_cancel₀ (scalar_nonzero hp hx)
  exact (factor_at hw hm hp hx a).symm.trans (ha.trans (factor_at hw hm hp hx g))

end Radical

end RootAction
end BUFM.PositiveBG

end
end


-- Positive.TameRadicalLevels
section



/-! # The inverse system of prime-to-residue-characteristic radical covers -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

open NumberField
namespace Radical
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {w : RootIdeal K} {a b x y : AInt K} {m n : ℕ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 215000

def Level (w : RootIdeal K) := {m : ℕ // (m : AInt K) ∉ w}

namespace Level
def degree (i : Level w) := i.val

instance (i : Level w) : NeZero i.degree := ⟨by
  intro h
  have he : (i.degree:AInt K) ∈ w := by rw [h,Nat.cast_zero];exact w.zero_mem
  exact i.property he⟩

def join (hw : w.IsPrime) (i j : Level w) : Level w :=
  ⟨i.degree*j.degree,by
    rw [Nat.cast_mul]
    exact fun h ↦ (hw.mem_or_mem h).elim i.property j.property⟩

end Level

def Deck (w : RootIdeal K) : Subgroup (∀ i : Level w, rootsOfUnity i.degree (AInt K)) where
  carrier := {z | ∀ i j : Level w, ∀ n : ℕ, j.degree = n * i.degree → (z i).val = (z j).val ^ n}
  one_mem' := fun _ _ _ _ ↦ (one_pow _).symm
  mul_mem' := fun {x y} hx hy i j n hn ↦ by
    change (x i).val * (y i).val = ((x j).val * (y j).val)^n
    rw [hx i j n hn,hy i j n hn,mul_pow]
  inv_mem' := fun {x} hx i j n hn ↦ by
    change (x i).val⁻¹ = ((x j).val⁻¹)^n
    rw [hx i j n hn,inv_pow]

variable {π : OK K} (hp : π ≠ 0)

def component (hw : w.IsPrime) (hp : π ≠ 0) (i : Level w) :=
  character hw (m:=i.degree) i.property hp (root_int (m:=i.degree) π).choose_spec

omit [NumberField K] in
theorem component_at (hw : w.IsPrime) (i : Level w) (hx : x ^ i.degree = emb K π)
    (a : inertia w) :
    (absAct K).act a.val x = x * (component hw hp i a).val.val :=
  any_root (m:=i.degree) hw i.property hp (root_int (m:=i.degree) π).choose_spec hx a

end Radical

end RootAction
end BUFM.PositiveBG

end
end
