import CoreBatch00735
import CoreBatch00739
import CoreBatch00737
import CoreBatch00742
import CoreBatch00269
import BUFM.Stabilization
import CoreBatch00285
import CoreBatch00286
import CoreBatch00352
import CoreBatch00298
import BUFM.AbsolutePrimes


-- Positive.DescentFields
section





/-! # The CM extension for hyperspecial descent is everywhere unramified at finite places -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes NumberField
namespace DescentPrime
open Sites
variable {F K : Type u} [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]

open Polar
variable {ι Z T R : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Field R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {U : Catalogue S T} {p : ℕ} [Fact p.Prime]

open Completions
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] {W : FieldView K L}

structure Admissible (W : FieldView K L) (S : Set (Place K)) (ℓ : ℕ) : Prop where
  real : RealBase K
  complex : Nonreal L
  degree : finrank K L = 2
  four : 4 ∣ finrank ℚ K
  clean : ∀ x : Place K, ∀ w, Above w x → ∀ g, InertiaAt w g → g ∈ W.emb.range
  prime : ℓ.Prime
  odd : 2 < ℓ
  finite : S.Finite
  split : ∀ v ∈ S, SplitAt W v
  extra : ∀ v : Place K, Primes.below v = ℓ → v ∉ S ∧ SplitAt W v

omit [NumberField K] in
theorem real_base (B : Infinity K) : RealBase K := by
  intro φ x
  obtain ⟨i,rfl⟩ := B.σ.surjective φ
  obtain ⟨f,hf,he⟩ := (B.lift i).lift
  rw [← hf,← he,AlgEquiv.commutes]

omit [NumberField K] [NumberField L] in
theorem splits_at (h : PositiveField W ρ) {x : Place K} (a : Splits ρ x) :
    SplitAt W x :=
  fun w hw _ hg ↦ (h _).mp (a w hw hg)

omit [NumberField L] in
theorem Auxiliary.admissible (a : Auxiliary ρ S p) (B : Primes.Ground U p ρ)
    (h : PositiveField W ρ) (hc : Nonreal L) (hd : finrank K L = 2)
    (hf : 4 ∣ finrank ℚ K) (hS : S.Finite) : Admissible W S a.ℓ := by
  refine ⟨real_base U.real,hc,hd,hf,?_,a.prime,a.odd,hS,
    fun v hv ↦ splits_at h (a.old v hv),fun v hv ↦
      ⟨(a.above v hv).1,splits_at h (a.above v hv).2⟩⟩
  intro v w hw g hg
  by_cases hv : v ∈ S
  · exact splits_at h (a.old v hv) w hw (inertia_le _ hg)
  apply (h g).mp
  change d.δ (ρ g).tag = 1
  rw [B.unramified v hv w hw g hg,Point.tag_one,map_one]

end DescentPrime
end BUFM.PositiveBG

end
end


-- Positive.DefiniteSpectra
section


/-! # The split, spherical and archimedean parts of base change -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes NumberField
namespace DescentPrime
open Sites
variable {F K : Type u} [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]

open Polar Completions
variable {ι Z T R : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Field R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {U : Catalogue S T} {p : ℕ} [Fact p.Prime]
    {L : Type u} [Field L] [NumberField L] [Algebra K L] {W : FieldView K L}

/-- Indices for the irreducible automorphic representations on the definite
group, for isobaric sums on the linear group and for the isomorphism classes
of their local components. At a split place one retains both sides of the pair.
The base change map is used only when defined by the local comparison. -/
structure Definite (W : FieldView K L) (n : ℕ) where
  G : Type u
  linear : Type u
  component : Place K → Type u
  weight : Type u
  cusp : linear → Prop
  csd : linear → Prop
  regular : linear → Prop
  algebraic : linear → Prop
  atPlace : linear → ∀ v, component v
  unramified : ∀ v, component v → Prop
  weightAt : linear → weight
  unit : weight
  spherical : G → Place K → Prop
  trivialInfinity : G → Prop
  arch : G → weight
  localChange : G → ∀ v, component v

namespace Definite
variable {n : ℕ} (D : Definite W n)

def RACSDC (π : D.linear) : Prop :=
  D.regular π ∧ D.algebraic π ∧ D.csd π ∧ D.cusp π

def GoodAway (S : Set (Place K)) (π : D.linear) : Prop :=
  ∀ v ∉ S, D.unramified v (D.atPlace π v)

def Outside (S : Set (Place K)) (σ : D.G) (π : D.linear) : Prop :=
  ∀ v ∉ S, D.spherical σ v ∧ D.localChange σ v = D.atPlace π v

def Change (σ : D.G) (π : D.linear) : Prop :=
  D.arch σ = D.weightAt π ∧
    ∀ v, SplitAt W v ∨ D.spherical σ v → D.localChange σ v = D.atPlace π v

def TransferExists : Prop := ∀ σ, ∃ π, D.Change σ π

def StrongMultiplicityOne : Prop :=
  ∀ π π', D.cusp π → ∀ S : Set (Place K), S.Finite →
    (∀ v ∉ S, D.atPlace π v = D.atPlace π' v) → π = π'

def CompactWeight : Prop := ∀ σ, D.arch σ = D.unit → D.trivialInfinity σ

def FullMatch (S : Set (Place K)) (σ : D.G) (π : D.linear) : Prop :=
  D.trivialInfinity σ ∧ (∀ v ∉ S, D.spherical σ v) ∧
    ∀ v, D.localChange σ v = D.atPlace π v

omit [NumberField K] [NumberField L] in
theorem complete {π : D.linear} {σ : D.G} (hS : S.Finite) (hs : ∀ v ∈ S, SplitAt W v)
    (ht : D.TransferExists) (hm : D.StrongMultiplicityOne) (hc : D.CompactWeight)
    (hp : D.RACSDC π) (hw : D.weightAt π = D.unit) (hb : D.Outside S σ π) :
    D.FullMatch S σ π := by
  obtain ⟨π',ha,h⟩ := ht σ
  have he : π = π' := hm π π' hp.2.2.2 S hS (fun v hv ↦
    (hb v hv).2.symm.trans (h v (.inr (hb v hv).1)))
  subst π'
  refine ⟨hc σ (ha.trans hw),fun v hv ↦ (hb v hv).1,fun v ↦ h v ?_⟩
  by_cases hv : v ∈ S
  · exact .inl (hs v hv)
  exact .inr (hb v hv).1

end Definite

end DescentPrime
end BUFM.PositiveBG

end
end


-- Positive.HyperspecialDescent
section


/-! # From hyperspecial descent to compatibility at every split place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes NumberField
namespace DescentPrime
open Sites
variable {F K : Type u} [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]

open Polar Completions
variable {ι Z T R : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Field R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {U : Catalogue S T} {p : ℕ} [Fact p.Prime]
    {L : Type u} [Field L] [NumberField L] [Algebra K L] {W : FieldView K L}

/-- Hyperspecial subgroups and the split integral identification over p. -/
structure IntegralModel (a : Auxiliary ρ S p) where
  G : Place K → Type u
  [group : ∀ v, Group (G v)]
  [top : ∀ v, TopologicalSpace (G v)]
  [compact : ∀ v, CompactSpace (G v)]
  [mul : ∀ v, ContinuousMul (G v)]
  O : Type u
  [ring : CommRing O]
  [localRing : IsLocalRing O]
  [char : CharP (ResidueField O) p]
  iso : G a.special ≃* GL ι O
  lc : IsLocallyConstant ((GeneralLinearGroup.map (residue O)).comp iso.toMonoidHom)

attribute [instance] IntegralModel.group IntegralModel.top IntegralModel.compact
  IntegralModel.mul IntegralModel.ring IntegralModel.localRing IntegralModel.char

namespace Definite
variable {a : Auxiliary ρ S p} {D : Definite W (Fintype.card ι)}

/-- Shotton, Duke Math. J. 167 (2018), Lemma 5.6. The subgroup in the
conclusion is specified only outside the exceptional split places. -/
def SphericalDescent (D : Definite W (Fintype.card ι)) (a : Auxiliary ρ S p)
    (M : IntegralModel a) : Prop :=
  Admissible W S a.ℓ → ∀ V : Subgroup (∀ v, M.G v), Good a V →
    ∀ π, D.RACSDC π → D.GoodAway S π → ∃ σ, D.Outside S σ π

structure Inputs (D : Definite W (Fintype.card ι)) (a : Auxiliary ρ S p) where
  model : IntegralModel a
  spherical : D.SphericalDescent a model
  change : Admissible W S a.ℓ → D.TransferExists
  rigidity : D.StrongMultiplicityOne
  infinity : D.CompactWeight

omit [NumberField L] in
theorem Inputs.descent (h : D.Inputs a) (ha : Admissible W S a.ℓ)
    {π : D.linear} (hp : D.RACSDC π) (hw : D.weightAt π = D.unit) (hg : D.GoodAway S π) :
    ∃ σ, D.FullMatch S σ π := by
  obtain ⟨V,hV⟩ := a.good h.model.iso h.model.lc
  obtain ⟨σ,hσ⟩ := h.spherical ha V hV π hp hg
  exact ⟨σ,D.complete ha.finite ha.split (h.change ha) h.rigidity h.infinity hp hw hσ⟩

end Definite

end DescentPrime
end BUFM.PositiveBG

end
end


-- Positive.NonsplitFrobenius
section





/-! # Detecting nonsplitting by one arithmetic Frobenius -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Nonsplit
open NumberField Primes Completions
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {J : FieldView K L} {l : RootIdeal K} {g : GK K}
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2800000

def Clear (J : FieldView K L) (v : Place K) : Prop :=
  ∀ t, Above t v → ∀ a, InertiaAt t a → a ∈ J.emb.range

theorem moves (E : Arithmetic.{u}) [IsGalois K L]
    (hc : Clear J v) (hn : ¬SplitAt J v) :
    ∃ (l : RootIdeal K) (g : GK K), IsFrobenius l v g ∧ g ∉ J.emb.range := by
  unfold SplitAt at hn
  push_neg at hn
  obtain ⟨l,hl,ht⟩ := hn
  obtain ⟨g,hg⟩ := IntegralLevels.frobenius v l hl
  refine ⟨l,g,hg,fun he ↦ ht ?_⟩
  let x : Primes.Frobenius K := ⟨v,l,g,hg⟩
  have hex : ∃ r : ℕ, r.Prime ∧ Primes.below x.v ≠ r := by
    by_cases h : Primes.below x.v = 2
    · exact ⟨3,Nat.prime_three,by rw [h]; decide⟩
    exact ⟨2,Nat.prime_two,h⟩
  obtain ⟨r,hr,hr'⟩ := hex
  obtain ⟨b,⟨U⟩⟩ := E.theorems.tame K r hr x hr'
  obtain ⟨q,hq⟩ := CyclicTower.restriction J
  have hlc : IsLocallyConstant q := Marked.lc_of_open (by rw [hq]; exact J.opened)
  have hu : Primes.Unramified q v := fun t h a hi ↦
    MonoidHom.mem_ker.mp (hq.symm ▸ hc t h a hi)
  intro a ha
  rw [← hq,MonoidHom.mem_ker]
  exact U.trivial q hlc hu (MonoidHom.mem_ker.mp (hq.symm ▸ he)) ⟨a,ha⟩

end Nonsplit
end BUFM.PositiveBG

end
end


-- Positive.NonsplitNorm
section




/-! # Residue field growth at an unramified nonsplit prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Nonsplit
open NumberField Primes Completions
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {J : FieldView K L} {l : RootIdeal K} {g : GK K}
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2800000

omit [NumberField K] in
theorem norm_ne (hc : Clear J v) (hv : IsFrobenius l v g) (hg : g ∉ J.emb.range)
    (hw : Above (J.transfer l) w) : Primes.norm w ≠ Primes.norm v := by
  intro he
  obtain ⟨b,hb⟩ := IntegralLevels.frobenius _ _ hw
  let z : Primes.Frobenius L := ⟨w,_,b,hb⟩
  have hp : J.pullPrime (J.transfer l) = l := by
    ext x
    exact J.transfer_iff x
  have ha : RelativeFrobenius.Action l (J.emb b) (Primes.norm v) := by
    rw [← he,← hp]
    exact RelativeFrobenius.pull J z
  have ht := hc l hv.1 _ (RelativeFrobenius.coincident (frob_red hv) ha)
  apply hg
  simpa using J.emb.range.mul_mem ht (show J.emb b ∈ J.emb.range from ⟨b,rfl⟩)

theorem norm_eq (hw : Reduction.below K w = v)
    (ht : ∀ x : residueAt w, x ^ Primes.norm v = x) :
    Primes.norm w = Primes.norm v := by
  subst v
  let v := Reduction.below K w
  haveI : v.val.IsMaximal := res_max v
  haveI : w.val.IsMaximal := res_max w
  letI := Ideal.Quotient.field v.val
  letI := Ideal.Quotient.field w.val
  letI : Algebra (residueAt v) (residueAt w) :=
    Ideal.Quotient.algebraQuotientOfLEComap (R := 𝓞 K) (A := 𝓞 L) (p:=v.val) (P:=w.val) le_rfl
  haveI := res_finite v
  let f := algebraMap (residueAt v) (residueAt w)
  exact (Nat.card_congr (Equiv.ofBijective f
    ⟨f.injective,fun x ↦ power_descent f (ht x)⟩)).symm

end Nonsplit
end BUFM.PositiveBG

end
end


-- Positive.RestrictionToIntegers
section


/-! # Restriction of an absolute Frobenius at the level of integers -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Nonsplit
open NumberField Primes Completions
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {J : FieldView K L} {l : RootIdeal K} {g : GK K}
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2800000

def fromBase (J : FieldView K L) : OK L →+* AInt K :=
  J.integers.symm.toRingHom.comp (embedInt L)

def action (c : L ≃ₐ[K] L) : OK L ≃+* OK L := RingOfIntegers.mapRingEquiv c

omit [NumberField K] [NumberField L] in
theorem restrict_exists [IsGalois K L] (J : FieldView K L) (g : GK K) :
    ∃ c : L ≃ₐ[K] L, ∀ x : OK L, fromBase J (action c x) = applyInt g (fromBase J x) := by
  letI : Algebra L (AlgebraicClosure K) := J.subfield.toRingHom.toAlgebra
  letI : IsScalarTower K L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (J.subfield.commutes x).symm
  refine ⟨(actOn g).restrictNormal L,fun x ↦ Subtype.ext ?_⟩
  exact (actOn g).restrictNormal_commutes L x.val

omit [NumberField K] [NumberField L] in
theorem fromBase_mem (hw : Above (J.transfer l) w) (x : OK L) :
    fromBase J x ∈ l ↔ x ∈ w.val := by
  rw [(FieldView.above_contract_iff hw.1).mp hw]
  rfl

omit [NumberField K] [NumberField L] in
theorem reduction_power (hw : Above (J.transfer l) w) (hv : IsFrobenius l v g)
    {c : L ≃ₐ[K] L} (hc : ∀ x, fromBase J (action c x) = applyInt g (fromBase J x))
    (x : OK L) :
    Ideal.Quotient.mk w.val (action c x) = Ideal.Quotient.mk w.val x ^ Primes.norm v := by
  rw [← map_pow,Ideal.Quotient.eq,← fromBase_mem hw,map_sub,hc,map_pow,
    ← Ideal.Quotient.eq,map_pow,frob_red hv]

end Nonsplit
end BUFM.PositiveBG

end
end


-- Positive.QuadraticBranch
section


/-! # The unique nonidentity conjugation at a nonsplit place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Nonsplit
open NumberField Primes Completions
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {J : FieldView K L} {l : RootIdeal K} {g : GK K}
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2800000

omit [NumberField L] in
theorem twice (hd : finrank K L = 2) (c : L ≃ₐ[K] L) :
    Function.Involutive (action c) := by
  letI : Algebra.IsQuadraticExtension K L := ⟨hd⟩
  have he : c*c = 1 := by
    have h : c ^ Fintype.card (L ≃ₐ[K] L) = 1 := pow_card_eq_one
    rwa [IsGalois.card_aut_eq_finrank,hd,pow_two] at h
  exact fun x ↦ Subtype.ext (DFunLike.congr_fun he x.val)

omit [NumberField L] in
theorem preserved (hv : IsFrobenius l v g) (hw : Above (J.transfer l) w)
    {c : L ≃ₐ[K] L} (hc : ∀ x, fromBase J (action c x) = applyInt g (fromBase J x))
    (hs : Function.Involutive (action c)) :
    w.val.map (action c).toRingHom = w.val := by
  have hf (x : OK L) : action c x ∈ w.val ↔ x ∈ w.val := by
    rw [← fromBase_mem hw,← fromBase_mem hw,hc]
    exact frob_decomp hv _
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr (fun x hx ↦ (hf x).mpr hx)
  intro x hx
  have hu := Ideal.mem_map_of_mem (action c).toRingHom ((hf x).mpr hx)
  exact (hs x) ▸ (show action c (action c x) ∈ w.val.map (action c).toRingHom from hu)

structure Branch (J : FieldView K L) (v : Place K) where
  place : Place L
  above : Reduction.below K place = v
  c : L ≃ₐ[K] L
  invol : Function.Involutive (action c)
  stable : place.val.map (action c).toRingHom = place.val
  moves : ∃ x, action c x - x ∉ place.val

theorem branch (E : Arithmetic.{u}) (hd : finrank K L = 2)
    (hc : Clear J v) (hn : ¬SplitAt J v) : Nonempty (Branch J v) := by
  letI : Algebra.IsQuadraticExtension K L := ⟨hd⟩
  obtain ⟨l,g,hv,hg⟩ := moves E hc hn
  obtain ⟨w,hw⟩ := J.transfer_above hv.1
  obtain ⟨c,he⟩ := restrict_exists J g
  have h := J.below_eq hv.1 hw
  refine ⟨w,h,c,twice hd c,preserved hv hw he (twice hd c),?_⟩
  by_contra! ht
  apply norm_ne hc hv hg hw
  apply norm_eq h
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← reduction_power hw hv he,Ideal.Quotient.eq]
  exact ht _

end Nonsplit
end BUFM.PositiveBG

end
end


-- Positive.InertQuasiSplit
section




/-! # Integral quasi-split bases at every nonsplit finite place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Nonsplit
open NumberField Primes Completions
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {J : FieldView K L} {l : RootIdeal K} {g : GK K}
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2800000

open PlaceRing Hermitian

namespace Branch
variable (b : Branch J v)

def star : O b.place ≃+* O b.place := lift b.stable b.invol

omit [NumberField L] in
theorem involutive : Function.Involutive b.star := extend_twice b.stable b.invol

omit [NumberField L] in
theorem continuous_star : Continuous b.star := extend_cts b.stable

omit [NumberField L] in
theorem nontrivial : b.c ≠ 1 := by
  obtain ⟨x,hx⟩ := b.moves
  intro h
  have he : action b.c x = x := by rw [h]; rfl
  exact hx (by rw [he,sub_self]; exact b.place.val.zero_mem)

theorem quasi (n : ℕ) :
    ∃ A : GL (Fin n) (O b.place), gram b.star A.val = hyperbolicForm (O b.place) n := by
  have h : localAction b.stable ≠ 1 := by
    obtain ⟨x,hx⟩ := b.moves
    exact fun he ↦ action_moves b.stable x hx (DFunLike.congr_fun he _)
  exact quasi_of_reduction b.involutive h (action_residue b.stable b.invol) n

end Branch

end Nonsplit
end BUFM.PositiveBG

end
end


-- Positive.SplitByFrobenius
section




/-! # A split-place criterion using one unramified Frobenius -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Nonsplit
open NumberField Primes Completions
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {J : FieldView K L} {l : RootIdeal K} {g : GK K}
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2800000

variable {p : ℕ} [Fact p.Prime]

theorem from_one (C : ClassicalPrimes K p) (hd : finrank K L = 2) (x : Frobenius K)
    (hx : Primes.below x.v ≠ p) (hc : Clear J x.v) (hf : x.φ⁻¹ ∈ J.emb.range) :
    SplitAt J x.v := by
  letI : Algebra.IsQuadraticExtension K L := ⟨hd⟩
  obtain ⟨b,⟨U⟩⟩ := C.tame x hx
  obtain ⟨q,hq⟩ := CyclicTower.restriction J
  have hlc : IsLocallyConstant q := Marked.lc_of_open (by rw [hq]; exact J.opened)
  have hu : Primes.Unramified q x.v := fun t h a hi ↦
    MonoidHom.mem_ker.mp (hq.symm ▸ hc t h a hi)
  have hv : q x.φ = 1 := MonoidHom.mem_ker.mp (by
    rw [hq]
    exact J.emb.range.inv_mem_iff.mp hf)
  intro w hw g hg
  obtain ⟨a,ha⟩ := C.transitive _ _ _ x.frob.1 hw
  have hm : a⁻¹ * g * a ∈ decomp x.w := by
    intro t
    rw [← ha,← ha t,← apply_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,apply_mul]
    exact hg _
  have e : q (a⁻¹ * g * a) = 1 := U.trivial q hlc hu hv ⟨_,hm⟩
  rw [map_mul,map_mul,map_inv,mul_assoc,inv_mul_eq_one] at e
  rw [← hq,MonoidHom.mem_ker]
  exact mul_right_cancel (e.symm.trans (one_mul _).symm)

end Nonsplit
end BUFM.PositiveBG

end
end


-- Positive.LocalUnitaryFactors
section




/-! # Integral factors of the definite unitary group of the identity matrix -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace DescentPrime
open Nonsplit Hermitian PlaceRing Polar
open NumberField Primes Completions
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {J : FieldView K L} {l : RootIdeal K} {g : GK K}
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2800000

variable {ι Z R : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Field R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {p ℓ : ℕ} [Fact p.Prime] {a : Auxiliary ρ S p}

structure CompactFactor where
  G : Type u
  [group : Group G]
  [top : TopologicalSpace G]
  [compact : CompactSpace G]
  [mul : ContinuousMul G]

attribute [instance] CompactFactor.group CompactFactor.top CompactFactor.compact CompactFactor.mul

def unitaryFactor (ι : Type u) [Fintype ι] [DecidableEq ι]
    {B : Type u} [CommRing B] [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [IsTopologicalRing B] (σ : B ≃+* B) (s : Function.Involutive σ) (h : Continuous σ) :
    CompactFactor.{u} where
  G := matrices σ ι
  group := pointsGroup s
  compact := Hermitian.compact h
  mul := continuous_product

inductive LocalFactor (J : FieldView K L) (v : Place K)
  | split : SplitAt J v → LocalFactor J v
  | inert : ¬SplitAt J v → Branch J v → LocalFactor J v

namespace LocalFactor
variable (B : LocalFactor J v)

def atRank (B : LocalFactor J v) (ι : Type u) [Fintype ι] [DecidableEq ι] :
    CompactFactor.{u} :=
  match B with
  | .split _ => unitaryFactor ι (exchange (O v)) (fun _ ↦ rfl)
      (continuous_snd.prodMk continuous_fst)
  | .inert _ b => unitaryFactor ι b.star b.involutive b.continuous_star

def QuasiSplit (B : LocalFactor J v) (n : ℕ) : Prop :=
  match B with
  | .split _ => True
  | .inert _ b => b.c ≠ 1 ∧ ∃ A : GL (Fin n) (O b.place),
      gram b.star A.val = hyperbolicForm (O b.place) n

omit [Fact p.Prime] in
theorem quasi (n : ℕ) : B.QuasiSplit n := by
  cases B with
  | split => trivial
  | inert _ b => exact ⟨b.nontrivial,b.quasi n⟩

omit [Fact p.Prime] in
theorem projection (ι : Type u) [Fintype ι] [DecidableEq ι] (h : SplitAt J v) :
    ∃ e : (B.atRank ι).G ≃* GL ι (O v),
      IsLocallyConstant ((GeneralLinearGroup.map (residue (O v))).comp e.toMonoidHom) := by
  cases B with
  | split => exact ⟨identify (O v) ι,level_lc⟩
  | inert hn => exact (hn h).elim

end LocalFactor

end DescentPrime
end BUFM.PositiveBG

end
end


-- Positive.UnitaryAtEveryPlace
section


/-! # Putting the integral unitary factors together -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace DescentPrime
open Nonsplit Hermitian PlaceRing Polar
open NumberField Primes Completions
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {J : FieldView K L} {l : RootIdeal K} {g : GK K}
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2800000

variable {ι Z R : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Field R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {p ℓ : ℕ} [Fact p.Prime] {a : Auxiliary ρ S p}

abbrev Factors (J : FieldView K L) := ∀ v, LocalFactor J v

omit [Fact p.Prime] in
theorem integral_factors (E : Arithmetic.{u}) (h : Admissible J S ℓ) :
    Nonempty (Factors J) := by
  classical
  suffices ∀ v, Nonempty (LocalFactor J v) from ⟨fun v ↦ (this v).some⟩
  intro v
  by_cases hs : SplitAt J v
  · exact ⟨.split hs⟩
  obtain ⟨b⟩ := branch E h.degree (h.clean v) hs
  exact ⟨.inert hs b⟩

namespace Factors
variable (B : Factors J)

abbrev atPlace (B : Factors J) (ι : Type u) [Fintype ι] [DecidableEq ι] (v : Place K) :=
  (B v).atRank ι

abbrev G (B : Factors J) (ι : Type u) [Fintype ι] [DecidableEq ι] (v : Place K) :=
  (B.atPlace ι v).G

omit [Fact p.Prime] in
theorem quasi (n : ℕ) (v : Place K) : (B v).QuasiSplit n := (B v).quasi n

omit [Fact p.Prime] in
theorem model (h : Admissible J S a.ℓ) (B : Factors J) : Nonempty (IntegralModel a) := by
  obtain ⟨e,he⟩ := (B a.special).projection ι (h.split _ a.inSet)
  exact ⟨{ G := B.G ι
           group := fun v ↦ (B.atPlace ι v).group
           top := fun v ↦ (B.atPlace ι v).top
           compact := fun v ↦ (B.atPlace ι v).compact
           mul := fun v ↦ (B.atPlace ι v).mul
           O := O a.special
           char := residue_char a.special a.overPrime
           iso := e
           lc := he }⟩

end Factors

end DescentPrime
end BUFM.PositiveBG

end
end


-- Positive.UnitaryProductLevel
section


/-! # The product condition and the torsion-free auxiliary factor -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace DescentPrime
open Nonsplit Hermitian PlaceRing Polar
open NumberField Primes Completions
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {J : FieldView K L} {l : RootIdeal K} {g : GK K}
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2800000

variable {ι Z R : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Field R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {p ℓ : ℕ} [Fact p.Prime] {a : Auxiliary ρ S p}

open Sites
variable {G : Place K → Type u} [∀ x, Group (G x)] [∀ x, TopologicalSpace (G x)]
    [∀ x, ContinuousMul (G x)] [∀ x, CompactSpace (G x)]

structure ProductLevel (S : Set (Place K)) (ℓ : ℕ) (V : Subgroup (∀ v, G v)) : Prop where
  compact : IsCompact (V : Set (∀ v, G v))
  opened : IsOpen (V : Set (∀ v, G v))
  product : ∀ g, g ∈ V ↔ ∀ v, g v ∈ V.map (Pi.evalMonoidHom G v)
  spherical : ∀ v ∉ S, V.map (Pi.evalMonoidHom G v) = ⊤
  free : ∃ v ∈ S, ∀ g ∈ V.map (Pi.evalMonoidHom G v), g^ℓ = 1 → g = 1

variable {O : Type u} [CommRing O] [IsLocalRing O] [CharP (ResidueField O) p]

omit [NumberField K] in
theorem Auxiliary.product_level (a : Auxiliary ρ S p) (e : G a.special ≃* GL ι O)
    (h : IsLocallyConstant ((GeneralLinearGroup.map (residue O)).comp e.toMonoidHom)) :
    ∃ V : Subgroup (∀ v, G v), ProductLevel S a.ℓ V := by
  classical
  let f := (GeneralLinearGroup.map (residue O)).comp e.toMonoidHom
  let V := f.ker.comap (Pi.evalMonoidHom G a.special)
  have ho : IsOpen (V : Set (∀ v, G v)) :=
    (h.isOpen_fiber 1).preimage (continuous_apply a.special)
  refine ⟨V,((V.isClosed_of_isOpen ho).isCompact),ho,?_,?_,a.special,a.inSet,?_⟩
  · intro g
    refine ⟨fun hg v ↦ ⟨g,hg,rfl⟩,?_⟩
    intro h'
    obtain ⟨x,hx,hg⟩ := h' a.special
    change g a.special ∈ f.ker
    rw [← hg]
    exact hx
  · intro v hv
    apply (Subgroup.eq_top_iff' _).mpr
    intro t
    have hn : a.special ≠ v := fun he ↦ hv (he ▸ a.inSet)
    refine ⟨Function.update 1 v t,?_,Function.update_self _ _ _⟩
    change f (Function.update (1 : ∀ v, G v) v t a.special) = 1
    rw [Function.update_of_ne hn,Pi.one_apply,map_one]
  rintro _ ⟨t,ht,rfl⟩ he
  apply e.injective
  rw [map_one]
  exact no_torsion a.prime a.distinct _ ht (by rw [← map_pow,he,map_one])


end DescentPrime
end BUFM.PositiveBG

end
end


-- Positive.ClassicalDescent
section


/-! # The external descent and transfer theorems on the specified unitary group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace DescentPrime
open Nonsplit Hermitian PlaceRing Polar
open NumberField Primes Completions
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {J : FieldView K L} {l : RootIdeal K} {g : GK K}
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2800000

variable {ι Z R : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Field R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {p ℓ : ℕ} [Fact p.Prime] {a : Auxiliary ρ S p}

namespace Definite
variable {n : ℕ} (D : Definite J n)

/-- Shotton, Lemma 5.6. The chosen level is an actual product in the
integral matrices of the standard hermitian form. -/
def Shotton : Prop :=
  ∀ {S : Set (Place K)} {ℓ : ℕ}, Admissible J S ℓ →
    ∀ (B : Factors J), (∀ v, (B v).QuasiSplit n) →
    ∀ (ι : Type u) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      ∀ V : Subgroup (∀ v, B.G ι v), ProductLevel S ℓ V →
        ∀ π, D.RACSDC π → D.GoodAway S π → ∃ σ, D.Outside S σ π

/-- The transfer theorem in Guerberoff, Theorem 2.2, strong multiplicity
one for the linear group, and the compact highest weight classification. -/
structure ClassicalLaws : Prop where
  descent : D.Shotton
  transfer : ∀ B : Factors J, (∀ v, (B v).QuasiSplit n) → D.TransferExists
  uniqueness : D.StrongMultiplicityOne
  highestWeight : D.CompactWeight

variable {D' : Definite J (Fintype.card ι)}

theorem ClassicalLaws.inputs (h : D'.ClassicalLaws) (E : Arithmetic.{u})
    (ha : Admissible J S a.ℓ) : Nonempty (D'.Inputs a) := by
  obtain ⟨B⟩ := integral_factors E ha
  obtain ⟨M⟩ := B.model ha
  have hq := Factors.quasi B (Fintype.card ι)
  refine ⟨M,?_,fun _ ↦ h.transfer B hq,h.uniqueness,h.highestWeight⟩
  intro _ _ _
  obtain ⟨e,he⟩ := (B a.special).projection ι (ha.split _ a.inSet)
  haveI := residue_char a.special a.overPrime
  obtain ⟨V,hV⟩ := a.product_level (G := B.G ι) (O := O a.special) e he
  exact h.descent ha B hq ι rfl V hV

end Definite

end DescentPrime
end BUFM.PositiveBG

end
end


-- Positive.TransferAtTrivialWeight
section


/-! # Strong base change of an automorphic representation with trivial infinite component -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace DescentPrime
open NumberField Primes Completions Reduction
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {J : FieldView K L} {S V : Set (Place K)} {ℓ : ℕ}
namespace Definite
variable {n : ℕ} (D : Definite J n)

/-- Normalizations for the compact trivial representation at infinity
and for unramified local base change. -/
structure Normalized : Prop where
  infinity : ∀ σ, D.trivialInfinity σ → D.arch σ = D.unit
  spherical : ∀ σ v, D.spherical σ v → D.unramified v (D.localChange σ v)

/-- Retain the actual source of the transfer. Weight and the good
places alone would include unrelated isobaric representations. -/
def Cohomological (V : Set (Place K)) (π : D.linear) :=
  (D.weightAt π = D.unit ∧ ∃ σ, D.trivialInfinity σ ∧
    (∀ v ∉ V, D.spherical σ v) ∧ D.Change σ π) ∧ D.GoodAway V π

variable {D}

omit [NumberField K] [NumberField L] in
theorem Cohomological.all_places {π : D.linear} (h : D.Cohomological V π)
    (sp : ∀ v ∈ V, SplitAt J v) : ∃ σ, D.FullMatch V σ π := by
  obtain ⟨σ,ht,hs,hc⟩ := h.1.2
  refine ⟨σ,ht,hs,fun v ↦ hc.2 v ?_⟩
  by_cases hv : v ∈ V
  · exact .inl (sp v hv)
  exact .inr (hs v hv)

theorem ClassicalLaws.at_unit (E : Arithmetic.{u}) (ha : Admissible J S ℓ)
    (h : D.ClassicalLaws) (hc : D.Normalized) {σ : D.G} (hσ : D.trivialInfinity σ)
    (hs : ∀ v ∉ V, D.spherical σ v) :
    ∃ π : D.linear, D.Cohomological V π ∧ D.Change σ π := by
  obtain ⟨B⟩ := integral_factors E ha
  obtain ⟨π,hπ⟩ := h.transfer B (B.quasi n) σ
  refine ⟨π,⟨⟨hπ.1.symm.trans (hc.infinity σ hσ),σ,hσ,hs,hπ⟩,fun v hv ↦ ?_⟩,hπ⟩
  rw [← hπ.2 v (.inr (hs v hv))]
  exact hc.spherical σ v (hs v hv)

end Definite
end DescentPrime
end BUFM.PositiveBG

end
end
