import CoreBatch00281
import CoreBatch00737
import CoreBatch00202
import BUFM.RealOrigin


-- Positive.TowerAction
section




/-! # Resolving the two Galois steps without assuming normality of their composite -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace CyclicTower
variable {G H Y : Type u} [Group G] [Group H] [Group Y]

open Primes Completions
variable {L N A K : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra L N] [Algebra A K] [Algebra N K]
    {Q : FieldView L N} {R : FieldView L A} {V : FieldView A K} {Z : FieldView N K}

omit [NumberField L] [NumberField A] in
theorem restriction [IsGalois L A] (R : FieldView L A) :
    ∃ q : GK L →* (A ≃ₐ[L] A), q.ker = R.emb.range := by
  letI : Algebra A (AlgebraicClosure L) := R.subfield.toRingHom.toAlgebra
  letI : IsScalarTower L A (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (R.subfield.commutes x).symm
  let q : GK L →* (A ≃ₐ[L] A) := AlgEquiv.restrictNormalHom A
  refine ⟨q,?_⟩
  ext g
  rw [MonoidHom.mem_ker,R.mem_range]
  have he (x : A) : R.subfield (q g x) = actOn g (R.subfield x) :=
    (actOn g).restrictNormal_commutes A x
  constructor
  · intro h x
    rw [← he,h]
    rfl
  intro h
  apply AlgEquiv.ext
  intro x
  exact R.subfield.injective ((he x).trans (h x))

theorem soluble_of_cyclic (B : Type u) [Group B] [IsCyclic B] : IsSolvable B :=
  isSolvable_of_comm (IsCyclic.commGroup (α := B)).mul_comm

theorem steps (h : TwoSteps R) : Series (GK L) ⊤ R.emb.range := by
  cases h with
  | via Y Z _ hs hc he =>
    obtain ⟨u,hu⟩ := restriction Y
    obtain ⟨v,hv⟩ := restriction Z
    haveI := hs
    haveI := hc
    haveI := @soluble_of_cyclic _ _ hc
    have h₁ := Series.soluble (MonoidHom.id (GK L)) Function.injective_id u
    have h₂ := Series.soluble Y.emb Y.injective v
    rw [hu,Subgroup.map_id,
      MonoidHom.range_eq_top.mpr (show Function.Surjective (MonoidHom.id (GK L)) from Function.surjective_id)] at h₁
    rw [hv,← MonoidHom.range_comp] at h₂
    have e : Y.emb.comp Z.emb = R.emb := by
      subst R
      exact MonoidHom.ext fun g ↦ Y.tower_emb Z g
    rw [e] at h₂
    exact h₁.trans h₂

end CyclicTower
end BUFM.PositiveBG

end
end


-- Positive.TowerOnCM
section


/-! # The fibre product on Galois groups and the soluble tower over the CM field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace CyclicTower
variable {G H Y : Type u} [Group G] [Group H] [Group Y]

open Primes Completions
variable {L N A K : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra L N] [Algebra A K] [Algebra N K]
    {Q : FieldView L N} {R : FieldView L A} {V : FieldView A K} {Z : FieldView N K}

omit [NumberField N] [NumberField K] in
theorem full_square (hd : finrank L N = 2) (hn : Nonreal N) (hk : finrank A K = 2)
    {x : GK A} {φ : A →+* ℂ} (hx : RealLift φ x)
    (he : ∀ g, Q.emb (Z.emb g) = R.emb (V.emb g)) :
    Z.emb.range = R.emb.range.comap Q.emb := by
  let B := ((Q.quadratic hd).comp R.emb).ker
  have hb : B.index = 2 := Q.quadratic_preimage R hd hn hx
  have hi : V.emb.range ≤ B := by
    rintro _ ⟨g,rfl⟩
    change R.emb (V.emb g) ∈ (Q.quadratic hd).ker
    rw [FieldView.quadratic_kernel,← he]
    exact ⟨Z.emb g,rfl⟩
  have hl : B ≤ V.emb.range := by
    apply Subgroup.relindex_eq_one.mp
    have h := Subgroup.relindex_mul_index hi
    rw [hb,V.index,hk] at h
    omega
  ext g
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨V.emb y,(he y).symm⟩
  rintro ⟨t,ht⟩
  have ht' : t ∈ B := by
    change R.emb t ∈ (Q.quadratic hd).ker
    rw [FieldView.quadratic_kernel,ht]
    exact ⟨g,rfl⟩
  obtain ⟨y,rfl⟩ := hl ht'
  exact ⟨y,Q.injective ((he y).trans ht)⟩

omit [NumberField N] [NumberField K] in
theorem over_cm (hd : finrank L N = 2) (hn : Nonreal N) (hk : finrank A K = 2)
    {x : GK A} {φ : A →+* ℂ} (hx : RealLift φ x)
    (he : ∀ g, Q.emb (Z.emb g) = R.emb (V.emb g)) (h : TwoSteps R) :
    Series (GK N) ⊤ Z.emb.range := by
  rw [full_square hd hn hk hx he,← Subgroup.comap_top Q.emb]
  exact (steps h).pull Q.emb

end CyclicTower
end BUFM.PositiveBG

end
end


-- Positive.IntermediateCM
section



/-! # Each field in the real chain has its own compatible CM compositum -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace CyclicTower
variable {G H Y : Type u} [Group G] [Group H] [Group Y]

open Primes Completions
variable {L N A K : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra L N] [Algebra A K] [Algebra N K]
    {Q : FieldView L N} {R : FieldView L A} {V : FieldView A K} {Z : FieldView N K}

open NumberField.ComplexEmbedding

theorem subfield_real (hr : RealBase A) : RealBase L := by
  intro φ x
  have h := hr (lift A φ) (algebraMap L A x)
  rwa [lift_algebraMap_apply] at h

structure CM (Q : FieldView L N) : Prop where
  real : RealBase L
  imaginary : Nonreal N
  degree : finrank L N = 2

/-- The subgroup U occurs in the real tower above R. -/
inductive Realized {L N : Type u} [Field L] [Field N] [Algebra L N]
    (Q : FieldView L N) (U : Subgroup (GK L)) : Prop
  | field {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
      [Algebra A K] [Algebra N K] (V : FieldView A K) (Z : FieldView N K)
      (cm : CM V) (range : Z.emb.range = U.comap Q.emb)

theorem intermediate (h : CM Q) (hr : RealBase A)
    {U : Subgroup (GK L)} (hu : R.emb.range ≤ U) : Realized Q U := by
  obtain ⟨X⟩ := realization (Subgroup.isOpen_mono hu R.opened)
  obtain ⟨a,t,W,_⟩ := X.view.between R (X.image.symm ▸ hu)
  have ht : RealBase X.E := subfield_real hr
  have hw : 0 < Fintype.card (X.E →+* ℂ) := by
    rw [NumberField.Embeddings.card]
    exact finrank_pos
  obtain ⟨φ⟩ := Fintype.card_pos_iff.mp hw
  obtain ⟨x,hx⟩ := real_at (ht φ)
  obtain ⟨K,_,_,_,_,_,_,_,V,Z,hk,he⟩ := Q.cm_join X.view h.degree h.imaginary hx
  refine .field V Z ⟨ht,h.imaginary.over,hk⟩ ?_
  rw [full_square h.degree h.imaginary hk hx he,X.image]

end CyclicTower
end BUFM.PositiveBG

end
end


-- Positive.PrimeGalois
section


/-! # Degrees and normality for the induced steps of the CM tower -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace CyclicTower
variable {G H Y : Type u} [Group G] [Group H] [Group Y]

open Primes Completions
variable {L N A K : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra L N] [Algebra A K] [Algebra N K]
    {Q : FieldView L N} {R : FieldView L A} {V : FieldView A K} {Z : FieldView N K}

theorem degree_of_ker (R : FieldView L A) {B : Type u} [CommGroup B] (hp : (Nat.card B).Prime)
    (f : GK L →* B) (he : R.emb.range = f.ker) :
    IsGalois L A ∧ (finrank L A = 1 ∨ (finrank L A).Prime) := by
  constructor
  · have hg := R.opened
    have hn : R.emb.range.Normal := he.symm ▸ f.normal_ker
    rw [R.range_eq] at hn hg
    haveI := ((InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois R.subfield.fieldRange).mp ⟨hg,hn⟩).2
    let e : A ≃ₐ[L] R.subfield.fieldRange := AlgEquiv.ofInjectiveField R.subfield
    exact IsGalois.of_algEquiv e.symm
  rw [← R.index,he,Subgroup.index_ker]
  rcases (Nat.dvd_prime hp).mp f.range.card_subgroup_dvd_card with hx|hx
  · exact Or.inl hx
  right
  rwa [hx]

omit [NumberField L] [NumberField N] in
theorem step_degree (U : Subgroup (GK L)) {P : Type u} [CommGroup P]
    (hp : (Nat.card P).Prime) (q : U →* P)
    (hu : Z.emb.range = U.comap Q.emb) {K' : Type u} [Field K'] [NumberField K']
    [Algebra N K'] [Algebra K K'] (Z' : FieldView N K') (Y : FieldView K K')
    (hv : Z'.emb.range = (q.ker.map U.subtype).comap Q.emb)
    (hy : ∀ g, Z.emb (Y.emb g) = Z'.emb g) :
    IsGalois K K' ∧ (finrank K K' = 1 ∨ (finrank K K').Prime) := by
  let e := (Q.emb.comp Z.emb).codRestrict U (fun g ↦
    show Z.emb g ∈ U.comap Q.emb from hu ▸ (show Z.emb g ∈ Z.emb.range from ⟨g,rfl⟩))
  apply degree_of_ker Y hp (q.comp e)
  ext g
  have h : g ∈ Y.emb.range ↔ Z.emb g ∈ Z'.emb.range := by
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨b,(hy b).symm⟩
    rintro ⟨b,hb⟩
    exact ⟨b,Z.injective ((hy b).trans hb)⟩
  rw [h,hv]
  constructor
  · rintro ⟨x,hx,he⟩
    have h' : x = e g := Subtype.ext he
    change e g ∈ q.ker
    exact h' ▸ hx
  exact fun hg ↦ ⟨e g,hg,rfl⟩

end CyclicTower
end BUFM.PositiveBG

end
end


-- Positive.CyclicPropagation
section


/-! # Ordinary cyclic base change can be applied one prime step at a time -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace CyclicTower
variable {G H Y : Type u} [Group G] [Group H] [Group Y]

open Primes Completions
variable {L N A K : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra L N] [Algebra A K] [Algebra N K]
    {Q : FieldView L N} {R : FieldView L A} {V : FieldView A K} {Z : FieldView N K}

variable {A' K' : Type u} [Field A'] [NumberField A'] [Field K'] [NumberField K']
    [Algebra A' K'] [Algebra N K'] {V' : FieldView A' K'} {Z' : FieldView N K'}

/-- Z records an extension of the CM field N, V its maximal real subfield. -/
def Property (N : Type u) [Field N] :=
  ∀ {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra A K] [Algebra N K], FieldView A K → FieldView N K → Prop

def Transfer (P : Property N) : Prop :=
  ∀ {A K A' K' : Type u} [Field A] [NumberField A] [Field K] [NumberField K] [Algebra A K]
    [Algebra N K] [Field A'] [NumberField A'] [Field K'] [NumberField K'] [Algebra A' K']
    [Algebra N K'] [Algebra K K'] [IsScalarTower N K K'] [IsGalois K K']
    (V : FieldView A K) (Z : FieldView N K) (V' : FieldView A' K') (Z' : FieldView N K')
    (Y : FieldView K K'),
    CM V → CM V' → (finrank K K' = 1 ∨ (finrank K K').Prime) →
      (∀ g, Z.emb (Y.emb g) = Z'.emb g) → P V Z → P V' Z'

def AllAt (P : Property N) (Q : FieldView L N) (U : Subgroup (GK L)) :=
  ∀ {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra A K] [Algebra N K] (V : FieldView A K) (Z : FieldView N K),
    CM V → Z.emb.range = U.comap Q.emb → P V Z

variable {P : Property N} {U T : Subgroup (GK L)}

omit [NumberField L] in
theorem advance (h : Transfer P) (hu : Realized Q U)
    {B : Type u} [CommGroup B] (hp : (Nat.card B).Prime) (q : U →* B) (a : AllAt P Q U) :
    AllAt P Q (q.ker.map U.subtype) := by
  intro A' K' _ _ _ _ _ _ V' Z' hc' he'
  cases hu with
  | field V Z hc he =>
    have hl : Z'.emb.range ≤ Z.emb.range := by
      rw [he,he']
      exact Subgroup.comap_mono (Subgroup.map_subtype_le _)
    obtain ⟨i,t,Y,hY⟩ := Z.between Z' hl
    obtain ⟨hg,hd⟩ := step_degree U hp q he Z' Y he' hY
    exact h V Z V' Z' Y hc hc' hd hY (a V Z hc he)

omit [NumberField L] in
theorem Series.le (s : Series (GK L) U T) : T ≤ U := by
  induction s with
  | refl => exact le_rfl
  | prime => exact Subgroup.map_subtype_le _
  | trans _ _ x y => exact y.trans x

theorem propagate (h : Transfer P) (hc : CM Q) (hr : RealBase A)
    (s : Series (GK L) U T) (hl : R.emb.range ≤ T) (a : AllAt P Q U) : AllAt P Q T := by
  induction s with
  | refl => exact a
  | prime U hp q => exact advance h (intermediate hc hr (hl.trans (Subgroup.map_subtype_le _))) hp q a
  | trans _ t i j => exact j hl (i (hl.trans t.le) a)

end CyclicTower
end BUFM.PositiveBG

end
end


-- Positive.CyclicTransfer
section


/-! # Soluble transfer from the cyclic prime theorem and invariance under field isomorphism -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace CyclicTower
variable {G H Y : Type u} [Group G] [Group H] [Group Y]

open Primes Completions
variable {L N A K : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra L N] [Algebra A K] [Algebra N K]
    {Q : FieldView L N} {R : FieldView L A} {V : FieldView A K} {Z : FieldView N K}

variable {P : Property N}

theorem transfer_top (h : Transfer P) (hc : CM Q)
    (a : P Q (FieldView.identity N)) : AllAt P Q ⊤ := by
  intro A K _ _ _ _ _ _ V Z cm he
  rw [Subgroup.comap_top] at he
  have hd : finrank N K = 1 := by rw [← Z.index,he,Subgroup.index_top]
  have hg : IsGalois N K := by
    have ho := Z.opened
    have hn : Z.emb.range.Normal := by rw [he]; infer_instance
    rw [Z.range_eq] at hn ho
    haveI := ((InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois Z.subfield.fieldRange).mp
      ⟨ho,hn⟩).2
    let e : K ≃ₐ[N] Z.subfield.fieldRange := AlgEquiv.ofInjectiveField Z.subfield
    exact IsGalois.of_algEquiv e.symm
  exact h Q (FieldView.identity N) V Z Z hc cm (.inl hd) (fun x ↦ FieldView.id_point _) a

theorem transfer (h : Transfer P) (hc : CM Q) (hc' : CM V)
    (a : P Q (FieldView.identity N)) (t : TwoSteps R)
    (he : ∀ g, Q.emb (Z.emb g) = R.emb (V.emb g)) : P V Z := by
  have hs : 0 < Fintype.card (A →+* ℂ) := by rw [NumberField.Embeddings.card]; exact finrank_pos
  obtain ⟨φ⟩ := Fintype.card_pos_iff.mp hs
  obtain ⟨x,hx⟩ := real_at (hc'.real φ)
  exact propagate h hc hc'.real (steps t) (R := R) le_rfl (transfer_top h hc a)
    V Z hc' (full_square hc.degree hc.imaginary hc'.degree hx he)

end CyclicTower
end BUFM.PositiveBG

end
end
