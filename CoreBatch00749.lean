import CoreBatch00303
import CoreBatch00738
import CoreBatch00200
import CoreBatch00197
import CoreBatch00515
import CoreBatch00497
import BUFM.DiscriminantChange
import CoreBatch00524


-- Positive.PrescribedWittResidue
section



/-! # The complete unramified coefficient ring with prescribed residue field -/
noncomputable section
namespace BUFM.PositiveBG.CharacterPair
open Matrix Module IsLocalRing Reduction SinglePlace Coefficient
universe u
set_option maxHeartbeats 2650000
set_option synthInstance.maxHeartbeats 280000
variable {p m : ℕ} [Fact p.Prime] {k : Type u} [Field k] [Finite k] [CharP k p]
    {N : Type u} [Field N] [NumberField N] {ζ : N}

open WittVector

theorem witt_residue (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [Finite k] [CharP k p] :
    ∃ (V : Curves.Valuation.{u} p) (_ : CharZero V.D) (_ : k ≃+* ResidueField V.D),
      Nonempty (V.D ≃+* WittVector p k) := by
  let R := WittVector p k
  haveI : IsDiscreteValuationRing R := WittVector.isDiscreteValuationRing
  haveI : IsAdicComplete (maximalIdeal R) R := by
    rw [(WittVector.irreducible (k:=k) p).maximalIdeal_eq]
    exact WittVector.isAdicCompleteIdealSpanP
  let q : R →+* k := constantCoeff
  have hs : Function.Surjective q := fun a ↦ ⟨WittVector.mk p (fun _ ↦ a),rfl⟩
  have he := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective q hs)
  let j : ResidueField R ≃+* k :=
    (Ideal.quotEquivOfEq he.symm).trans (RingHom.quotientKerEquivOfSurjective hs)
  haveI : Finite (ResidueField R) := Finite.of_injective j j.injective
  haveI : CharP (ResidueField R) p :=
    ⟨fun n ↦ by rw [← (map_eq_zero_iff _ j.injective),map_natCast,CharP.cast_eq_zero_iff k p]⟩
  exact ⟨⟨R⟩,BaseChange.witt_zero,j.symm,⟨RingEquiv.refl _⟩⟩
end BUFM.PositiveBG.CharacterPair

end
end


-- Positive.CoefficientRootForAnyEmbedding
section



/-! # Choosing a root of unity over a prescribed coefficient ring -/
noncomputable section
namespace BUFM.PositiveBG.CharacterPair
open Matrix Module IsLocalRing Reduction SinglePlace Coefficient
universe u
set_option maxHeartbeats 2650000
set_option synthInstance.maxHeartbeats 280000
variable {p m : ℕ} [Fact p.Prime] {k : Type u} [Field k] [Finite k] [CharP k p]
    {N : Type u} [Field N] [NumberField N] {ζ : N}

omit [CharP k p] in
theorem primitive_unit {R : Type u} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (f : k ≃+* ResidueField R)
    (hd : m ∣ Nat.card k - 1) : ∃ x : Rˣ, IsPrimitiveRoot x m := by
  obtain ⟨χ,hχ,hf⟩ := lift_tame f.toRingHom (MonoidHom.id kˣ)
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := kˣ)
  have hu : IsPrimitiveRoot (χ x) (Nat.card kˣ) := by
    refine ⟨hχ x,fun n hn ↦ ?_⟩
    rw [← hx]
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    apply f.toRingHom.injective
    change f.toRingHom (x^n).val = f.toRingHom 1
    have h := hf (x^n)
    rw [map_pow χ,hn,Units.val_one,map_one] at h
    rw [map_one]
    exact h
  rw [← Nat.card_units] at hd
  obtain ⟨d,he⟩ := hd
  exact ⟨_,hu.pow Nat.card_pos (he.trans (mul_comm _ _))⟩

omit [CharP k p] [NumberField N] in
theorem realize_root [NeZero m] {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (f : k ≃+* ResidueField R)
    (hd : m ∣ Nat.card k - 1) (hz : IsPrimitiveRoot ζ m) (j : N →+* Closure R) :
    ∃ x : Rˣ, IsPrimitiveRoot x m ∧ j ζ = algebraMap R (Closure R) x.val := by
  have hi : Function.Injective (algebraMap R (Closure R)) := by
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) (Closure R)]
    exact (algebraMap (FractionRing R) (Closure R)).injective.comp (IsFractionRing.injective R (FractionRing R))
  obtain ⟨x,hx⟩ := primitive_unit f hd
  have hp := hz.map_of_injective j.injective
  have h := (IsPrimitiveRoot.coe_units_iff.mpr hx).map_of_injective hi
  obtain ⟨i,_,he⟩ := h.eq_pow_of_pow_eq_one hp.pow_eq_one
  have hd' := (h.pow_iff_coprime (NeZero.pos m) i).mp (he.symm ▸ hp)
  exact ⟨x ^ i,(hx.pow_iff_coprime (NeZero.pos m) i).mpr hd',by rw [Units.val_pow_eq_pow_val,map_pow,he]⟩
end BUFM.PositiveBG.CharacterPair

end
end


-- Positive.FinitenessOfEveryTruncationOfAFiniteWittAlgebra
section



/-! # The Witt residue field, adic completeness and finite truncations -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

open Patch Primes TameGeometry Series
set_option maxHeartbeats 3600000

open WittVector
attribute [local instance] WittVector.isDiscreteValuationRing
variable [Fact p.Prime] [Finite k] [CharP k p]

def wittResidue (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [Finite k] [CharP k p] :
    ResidueField (WittVector p k) ≃+* k := by
  let q : WittVector p k →+* k := constantCoeff
  have hs : Function.Surjective q := fun a ↦ ⟨WittVector.mk p (fun _ ↦ a),rfl⟩
  have he := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective q hs)
  exact (Ideal.quotEquivOfEq he.symm).trans (RingHom.quotientKerEquivOfSurjective hs)

theorem wittAdic :
    IsAdicComplete (maximalIdeal (WittVector p k)) (WittVector p k) := by
  rw [(WittVector.irreducible (k:=k) p).maximalIdeal_eq]
  exact WittVector.isAdicCompleteIdealSpanP

theorem wittResidueFinite : Finite (ResidueField (WittVector p k)) :=
  Finite.of_injective (wittResidue p k) (wittResidue p k).injective

theorem wittResidueChar : CharP (ResidueField (WittVector p k)) p :=
  ⟨fun n ↦ by
    rw [← (map_eq_zero_iff _ (wittResidue p k).injective),map_natCast,
      CharP.cast_eq_zero_iff k p]⟩

theorem finiteTruncations {w : WittVector p k →+* R} (hw : w.Finite) (a : ℕ) :
    Finite (R ⧸ Ideal.span {(p:R)^a}) := by
  haveI := wittResidueFinite (p:=p) (k:=k)
  let J : Ideal R := Ideal.span {(p:R)^a}
  let π := Ideal.Quotient.mk J
  have ha : (p : R ⧸ J)^a = 0 := by
    rw [← map_natCast π,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  haveI := finite_map (WittVector.irreducible (k:=k) p).maximalIdeal_eq hw π ha
  exact Finite.of_surjective (fun t : π.range ↦ t.val)
    fun x ↦ ⟨⟨x,Ideal.Quotient.mk_surjective x⟩,rfl⟩

end BUFM.PositiveBG.Deformation

end
end


-- Positive.DetectingFinitenessByTheReductionModuloPAndEqualCharacteristicSpecializations
section



/-! # Finiteness over the Witt vectors and specialization to arbitrary rings killed by a power of p -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type u} [Group G] {ρ : G →* GLn n R}

open Patch Primes TameGeometry Series
set_option maxHeartbeats 3600000

open WittVector
attribute [local instance] WittVector.isDiscreteValuationRing
variable [Fact p.Prime] [Finite k] [CharP k p]

/-- No topology, reducedness or finiteness assumption is needed on the target. -/
def FiniteSpecializations (p : ℕ) (ρ : G →* GLn n R) : Prop :=
  ∀ {A : Type u} [CommRing A] (f : R →+* A) (a : ℕ), (p : A)^a = 0 →
    ∀ (r : G →* GLn n A) (U : GLn n A),
      (∀ x, U * r x = change f ρ x * U) → (Set.range r).Finite

variable [IsLocalRing R] {w : WittVector p k →+* R} [IsLocalHom w]

theorem finite_iff_mod_p (h : OverRing w) (hn : 0 < n)
    (hi : ResiduallyAbsolutelyIrreducible ρ) (hl : UniqueOnFinite w ρ) :
    w.Finite ↔ (Set.range (change (Ideal.Quotient.mk (Ideal.span {(p : R)})) ρ)).Finite := by
  constructor
  · intro hw
    have hq := finiteTruncations hw 1
    rw [pow_one] at hq
    exact Set.toFinite _
  intro hf
  letI := wittResidueFinite (p:=p) (k:=k)
  letI := wittAdic (p:=p) (k:=k)
  letI := wittResidueChar (p:=p) (k:=k)
  apply base_finite_of_image (p:=p) h hn hi hl
  rw [(WittVector.irreducible (k:=k) p).maximalIdeal_eq,
    Ideal.map_span,Set.image_singleton,map_natCast]
  exact hf

theorem finite_iff_specializations (h : OverRing w) (hn : 0 < n)
    (hi : ResiduallyAbsolutelyIrreducible ρ) (hl : UniqueOnFinite w ρ) :
    w.Finite ↔ FiniteSpecializations p ρ := by
  constructor
  · intro hw A _ f a ha r U he
    letI := wittResidueFinite (p:=p) (k:=k)
    exact finite_specialization (WittVector.irreducible (k:=k) p).maximalIdeal_eq hw f ha ρ U he
  intro hf
  apply (finite_iff_mod_p h hn hi hl).mpr
  let f := Ideal.Quotient.mk (Ideal.span {(p : R)})
  refine hf f 1 ?_ (change f ρ) 1 (fun _ ↦ by rw [one_mul,mul_one])
  rw [pow_one,← map_natCast f]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

end BUFM.PositiveBG.Deformation

end
end


-- Positive.TheFullInertiaAndWittVectorConsequencesForAnUnframedDeformation
section




/-! # The inertia and Witt vector assertions on the canonical quotient Galois group -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

open Patch Primes TameGeometry Series
set_option maxHeartbeats 3600000

open Boston WittVector
attribute [local instance] WittVector.isDiscreteValuationRing
variable [Fact p.Prime] [Finite k] [CharP k p]

variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
    [IsLocalRing R] {w : WittVector p k →+* R} [IsLocalHom w] {r : GKS K S →* GLn n R}

/-- Finiteness of the entire ring. The subrings below use the topology
defined by the powers of the maximal ideal of the deformation ring. -/
structure WittConsequences (w : WittVector p k →+* R) (r : GKS K S →* GLn n R) : Prop where
  all : Module.Finite (coefficientRing w r (inertiaElements S p)) R
  list : ∃ t : Finset (GKS K S), (t : Set (GKS K S)) ⊆ inertiaElements S p ∧
    ∀ T : Set (GKS K S), (t : Set (GKS K S)) ⊆ T → Module.Finite (coefficientRing w r T) R
  local_algebra : ∀ (B : Type u) [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [IsAdicComplete (maximalIdeal B) B] [Finite (ResidueField B)] (b : B →+* R) [IsLocalHom b],
    (∀ x, w x ∈ b.range) → (∀ g ∈ inertiaElements S p, ∀ i, (r g).val.charpoly.coeff i ∈ b.range) →
      b.Finite
  away : Away S p → w.Finite
  truncations : Away S p → ∀ a : ℕ, Finite (R ⧸ Ideal.span {(p : R)^a})
  criterion : w.Finite ↔ (Set.range (change (Ideal.Quotient.mk (Ideal.span {(p : R)})) r)).Finite
  specializations : w.Finite ↔ FiniteSpecializations p r

theorem Statements.witt (H : Statements.{u}) (h : OverRing w) (hn : 0 < n) (hS : S.Finite)
    (hr : letI := (maximalIdeal R).adicTopology
          Continuous r)
    (hi : ResiduallyAbsolutelyIrreducible r) (hl : UniqueOnFinite w r) :
    WittConsequences w r := by
  letI := wittResidueFinite (p:=p) (k:=k)
  letI := wittAdic (p:=p) (k:=k)
  letI := wittResidueChar (p:=p) (k:=k)
  have C := H.ring (p:=p) h hn hS ((Boston.pullback_continuous r).mp hr)
    (Boston.factors_unramified r) (irreducible_pullback hi) hl.pullback
  refine ⟨C.allInertia, C.coefficientRings, ?_, C.away, fun hs ↦ finiteTruncations (C.away hs),
    finite_iff_mod_p h hn hi hl, finite_iff_specializations h hn hi hl⟩
  intro B _ _ _ _ _ b _ hb hc
  exact C.local_algebra B b hb fun g hg ↦ hc (projection S g) ⟨g,hg,rfl⟩

end BUFM.PositiveBG.Deformation

end
end


-- Positive.AnUnframedGaloisDeformationAndEveryLocalFramedCoefficientMap
section



/-! # The Witt corollary for an unframed representation and arbitrary local choices of basis -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

open Patch Primes TameGeometry Series
set_option maxHeartbeats 3600000

open Boston WittVector
attribute [local instance] WittVector.isDiscreteValuationRing
variable [Fact p.Prime] [Finite k] [CharP k p]

variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
    [IsLocalRing R] {w : WittVector p k →+* R} [IsLocalHom w] {r : GKS K S →* GLn n R}

/-- Every local matrix need only descend up to conjugation. In particular
one can use the images of the framed matrices in the completed tensor
product, with a separate choice of frame at every place. -/
def FramedConclusion (w : WittVector p k →+* R) (r : GKS K S →* GLn n R) : Prop :=
  ∀ (B : Type u) [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [IsAdicComplete (maximalIdeal B) B] [Finite (ResidueField B)] (b : B →+* R) [IsLocalHom b],
    (∀ x, w x ∈ b.range) →
    (∀ g ∈ inertiaElements S p, ∃ (U : GLn n R) (m : GLn n B),
      r g = U * GeneralLinearGroup.map b m * U⁻¹) → b.Finite

omit [Finite k] [CharP k p] [NumberField K] [IsLocalHom w] in
theorem WittConsequences.framed (h : WittConsequences w r) : FramedConclusion w r := by
  intro B _ _ _ _ _ b _ hb hm
  apply h.local_algebra B b hb
  intro g hg i
  obtain ⟨U,m,he⟩ := hm g hg
  have hchar : (r g).val.charpoly = Polynomial.map b m.val.charpoly := by
    rw [he]
    exact (Discriminant.poly_conj U (m.val.map b)).trans (Matrix.charpoly_map m.val b)
  exact ⟨m.val.charpoly.coeff i, by rw [hchar, Polynomial.coeff_map]⟩

/-- Representability supplies the strict uniqueness on finite tests. -/
def WittCorollary.{a} : Prop :=
  ∀ {K k R : Type a} [Field K] [NumberField K] [Field k] [Finite k] [CommRing R]
    [IsLocalRing R] {n p : ℕ} [Fact p.Prime] [CharP k p] {S : Set (Place K)}
    {w : WittVector p k →+* R} [IsLocalHom w] {r : GKS K S →* GLn n R},
    OverRing w → 0 < n → S.Finite →
    (letI := (maximalIdeal R).adicTopology
     Continuous r) →
    ResiduallyAbsolutelyIrreducible r → UniqueOnFinite w r →
    WittConsequences w r ∧ FramedConclusion w r

theorem Statements.corollary (H : Statements.{u}) : WittCorollary.{u} := by
  intro K k R _ _ _ _ _ _ n p _ _ S w _ r h hn hS hr hi hl
  have hw := H.witt h hn hS hr hi hl
  exact ⟨hw,hw.framed⟩

end BUFM.PositiveBG.Deformation

end
end


-- Positive.FinitenessOverTheChosenInertiaCoefficientsAndTheirLocalLifts
section



/-! # One choice of local embeddings suffices for all the deformation conclusions -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

open Patch Primes TameGeometry Series
set_option maxHeartbeats 3600000

open Boston WittVector
attribute [local instance] WittVector.isDiscreteValuationRing
variable [Fact p.Prime] [Finite k] [CharP k p]

variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
    [IsLocalRing R] {w : WittVector p k →+* R} [IsLocalHom w] {r : GKS K S →* GLn n R}


structure AtChosenPlaces (Z : Prolongations S p)
    (w : WittVector p k →+* R) (r : GKS K S →* GLn n R) : Prop where
  full : Module.Finite (coefficientRing w r Z.elements) R
  list : ∃ s : Finset (GKS K S), (s : Set (GKS K S)) ⊆ Z.elements ∧
    ∀ T : Set (GKS K S), (s : Set (GKS K S)) ⊆ T → Module.Finite (coefficientRing w r T) R
  local_algebra : ∀ (B : Type u) [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [IsAdicComplete (maximalIdeal B) B] [Finite (ResidueField B)] (b : B →+* R) [IsLocalHom b],
    (∀ x, w x ∈ b.range) → (∀ g ∈ Z.elements, ∀ i, (r g).val.charpoly.coeff i ∈ b.range) →
      b.Finite

omit [IsLocalHom w] [Finite k] [CharP k p] in
theorem WittConsequences.at_places (H : WittConsequences w r)
    (Z : Prolongations S p) : AtChosenPlaces Z w r where
  full := by rw [Z.same_ring]; exact H.all
  list := Z.finite_test H.list
  local_algebra B _ _ _ _ _ b _ hb hm :=
    H.local_algebra B b hb fun g hg ↦
      Prolongations.coefficients (w:=w) (r:=r) (T:=Z.elements) hb hm (Z.cover hg)
end BUFM.PositiveBG.Deformation

end
end


-- Positive.FramedComparisonAfterChoosingOnlyOneProlongationAtEachPlace
section


/-! # Conjugation at chosen prolongations and the Witt vector conclusions -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type v} [Group G] {ρ : G →* GLn n R}

open Patch Primes TameGeometry Series
set_option maxHeartbeats 3600000

open Boston WittVector
attribute [local instance] WittVector.isDiscreteValuationRing
variable [Fact p.Prime] [Finite k] [CharP k p]

variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
    [IsLocalRing R] {w : WittVector p k →+* R} [IsLocalHom w] {r : GKS K S →* GLn n R}

def AtChosenPlaces.framedMap (Z : Prolongations S p) (w : WittVector p k →+* R) (r : GKS K S →* GLn n R) : Prop :=
  ∀ (B : Type u) [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [IsAdicComplete (maximalIdeal B) B] [Finite (ResidueField B)] (b : B →+* R) [IsLocalHom b],
    (∀ x, w x ∈ b.range) →
    (∀ g ∈ Z.elements, ∃ (U : GLn n R) (m : GLn n B),
      r g = U * GeneralLinearGroup.map b m * U⁻¹) → b.Finite

omit [Finite k] [CharP k p] [NumberField K] [IsLocalHom w] in
theorem AtChosenPlaces.framed {Z : Prolongations S p}
    (h : AtChosenPlaces Z w r) : AtChosenPlaces.framedMap Z w r := by
  intro B _ _ _ _ _ b _ hb hm
  apply h.local_algebra B b hb
  intro g hg i
  obtain ⟨U,m,he⟩ := hm g hg
  have hchar : (r g).val.charpoly = Polynomial.map b m.val.charpoly := by
    rw [he]
    exact (Discriminant.poly_conj U (m.val.map b)).trans (Matrix.charpoly_map m.val b)
  exact ⟨m.val.charpoly.coeff i, by rw [hchar, Polynomial.coeff_map]⟩

def ChosenWittCorollary.{a} : Prop :=
  ∀ {K k R : Type a} [Field K] [NumberField K] [Field k] [Finite k] [CommRing R]
    [IsLocalRing R] {n p : ℕ} [Fact p.Prime] [CharP k p] {S : Set (Place K)}
    {w : WittVector p k →+* R} [IsLocalHom w] {r : GKS K S →* GLn n R},
    OverRing w → 0 < n → S.Finite →
    (letI := (maximalIdeal R).adicTopology
     Continuous r) →
    ResiduallyAbsolutelyIrreducible r → UniqueOnFinite w r →
    WittConsequences w r ∧ FramedConclusion w r ∧
      ∀ Z : Prolongations S p, AtChosenPlaces Z w r ∧ AtChosenPlaces.framedMap Z w r

theorem Statements.chosen_corollary (H : Statements.{u}) : ChosenWittCorollary.{u} := by
  intro K k R _ _ _ _ _ _ n p _ _ S w _ r h hn hS hr hi hl
  obtain ⟨hc,hf⟩ := H.corollary h hn hS hr hi hl
  exact ⟨hc,hf,fun Z ↦ ⟨hc.at_places Z,(hc.at_places Z).framed⟩⟩

end BUFM.PositiveBG.Deformation

end
end


-- Positive.DecompositionGroupsForTheFactorsOfTheLocalDeformationTensor
section



/-! # One unrestricted local factor at every place above the residue characteristic -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction Primes TameGeometry Boston LocalTensor
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

variable {K k R : Type u} [Field K] [NumberField K] [Field k] [Finite k] [CommRing R]
    [IsLocalRing R] {S : Set (Place K)} {n p : ℕ} [Fact p.Prime] [CharP k p]

structure LocalPlaces (K : Type u) [Field K] (p : ℕ) where
  place : atPrime K p → RootIdeal K
  above : ∀ v, Above (place v) v.val

def LocalPlaces.restrict (Z : LocalPlaces K p) (S : Set (Place K)) :
    Prolongations S p where
  place v := Z.place ⟨v.val,v.property.2⟩
  above v := Z.above ⟨v.val,v.property.2⟩

omit [NumberField K] [Fact p.Prime] in
theorem LocalPlaces.covers (Z : LocalPlaces K p) {g : GKS K S}
    (hg : g ∈ (Z.restrict S).elements) :
    ∃ i, ∃ y : decomp (Z.place i), projection S y = g := by
  obtain ⟨v,y,hy,rfl⟩ := hg
  let i : atPrime K p := ⟨v.val,v.property.2⟩
  exact ⟨i,⟨y,inertia_le _ hy⟩,rfl⟩

def localIndex (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Fintype (atPrime K p) := (atPrime_finite K p).fintype
end BUFM.PositiveBG.Deformation

end
end


-- Positive.ComparisonOfFramedLocalAndGlobalRepresentationsAtEveryPrimeOverP
section


/-! # The classifying maps in arbitrary local frames -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction Primes TameGeometry Boston LocalTensor
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

variable {K k R : Type u} [Field K] [NumberField K] [Field k] [Finite k] [CommRing R]
    [IsLocalRing R] {S : Set (Place K)} {n p : ℕ} [Fact p.Prime] [CharP k p]

attribute [local instance] WittVector.isDiscreteValuationRing localIndex
variable {Z : LocalPlaces K p} {r : GKS K S →* GLn n R}
    {A : atPrime K p → Type u} [∀ i, CommRing (A i)] [∀ i, IsLocalRing (A i)]
    [∀ i, Algebra (WittVector p k) (A i)] [Algebra (WittVector p k) R]
    {f : ∀ i, A i →ₐ[WittVector p k] R}
    {b : completed (WittVector p k) A →+* R}
    {θ : ∀ i, decomp (Z.place i) →* GLn n (A i)}

def FramedRestriction (Z : LocalPlaces K p) (r : GKS K S →* GLn n R)
    (f : ∀ i, A i →ₐ[WittVector p k] R)
    (θ : ∀ i, decomp (Z.place i) →* GLn n (A i)) : Prop :=
  ∀ i, ∃ U : GLn n R, ∀ x : decomp (Z.place i),
    r (projection S x) = U * GeneralLinearGroup.map (f i).toRingHom (θ i x) * U⁻¹

omit [NumberField K] [Finite k] [CharP k p] [IsLocalRing R] [∀ i, IsLocalRing (A i)] in
theorem FramedRestriction.coefficient (h : FramedRestriction Z r f θ) {g : GKS K S}
    (hg : g ∈ (Z.restrict S).elements) (j : ℕ) :
    ∃ i, ∃ x : A i, f i x = (r g).val.charpoly.coeff j := by
  obtain ⟨i,y,rfl⟩ := Z.covers hg
  obtain ⟨U,hu⟩ := h i
  have hchar : (r (projection S y)).val.charpoly =
      Polynomial.map (f i).toRingHom (θ i y).val.charpoly := by
    rw [hu]
    exact (Discriminant.poly_conj U ((θ i y).val.map (f i).toRingHom)).trans
      (Matrix.charpoly_map (θ i y).val (f i).toRingHom)
  exact ⟨i,_,by rw [hchar,Polynomial.coeff_map]; rfl⟩
end BUFM.PositiveBG.Deformation

end
end


-- Positive.RestrictionInAChosenLocalFrameOnTheArithmeticQuotient
section


/-! # Continuity of the restrictions in arbitrary local frames -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction Primes TameGeometry Boston LocalTensor
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

variable {K k R : Type u} [Field K] [NumberField K] [Field k] [Finite k] [CommRing R]
    [IsLocalRing R] {S : Set (Place K)} {n p : ℕ} [Fact p.Prime] [CharP k p]

def inFrame (r : GKS K S →* GLn n R) (z : RootIdeal K) (U : GLn n R) :
    decomp z →* GLn n R :=
  (MulAut.conj U⁻¹).toMonoidHom.comp ((r.comp (projection S)).comp (decomp z).subtype)

omit [IsLocalRing R] [NumberField K] in
theorem inFrame_spec (r : GKS K S →* GLn n R) (z : RootIdeal K) (U : GLn n R)
    (x : decomp z) : r (projection S x) = U * inFrame r z U x * U⁻¹ := by
  change _ = U * (U⁻¹ * r (projection S x) * U⁻¹⁻¹) * U⁻¹
  simp [← mul_assoc]

omit [NumberField K] in
theorem inFrame_continuous {r : GKS K S →* GLn n R}
    (hr : letI := (maximalIdeal R).adicTopology
          Continuous r) (z : RootIdeal K) (U : GLn n R) :
    AdicContinuous (inFrame r z U) := by
  letI := (maximalIdeal R).adicTopology
  haveI := (maximalIdeal R).nonarchimedean
  have h := (adic_iff _).mpr ((pullback_continuous r).mp hr)
  apply (adic_iff _).mp
  change Continuous (fun x : decomp z ↦ U⁻¹ * r (projection S x) * U⁻¹⁻¹)
  exact (continuous_const.mul (h.comp continuous_subtype_val)).mul continuous_const
end BUFM.PositiveBG.Deformation

end
end


-- Positive.FinitenessOfTheHomomorphismOutOfAllLocalFramedFactors
section


/-! # Module finiteness over the actual completed tensor product -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction Primes TameGeometry Boston LocalTensor
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

variable {K k R : Type u} [Field K] [NumberField K] [Field k] [Finite k] [CommRing R]
    [IsLocalRing R] {S : Set (Place K)} {n p : ℕ} [Fact p.Prime] [CharP k p]

attribute [local instance] WittVector.isDiscreteValuationRing localIndex
variable {Z : LocalPlaces K p} {r : GKS K S →* GLn n R}
    {A : atPrime K p → Type u} [∀ i, CommRing (A i)] [∀ i, IsLocalRing (A i)]
    [∀ i, Algebra (WittVector p k) (A i)] [Algebra (WittVector p k) R]
    {f : ∀ i, A i →ₐ[WittVector p k] R}
    {b : completed (WittVector p k) A →+* R}
    {θ : ∀ i, decomp (Z.place i) →* GLn n (A i)}

theorem FramedRestriction.finite (h : FramedRestriction Z r f θ)
    (H : AtChosenPlaces (Z.restrict S) (algebraMap (WittVector p k) R) r)
    (hR : OverRing (algebraMap (WittVector p k) R))
    (ha : ∀ i, OverRing (algebraMap (WittVector p k) (A i)))
    (hb : Induced f b) : b.Finite := by
  haveI := hR.complete
  haveI := H.full
  haveI := wittResidueFinite (k := k) (p := p)
  apply finite_if_larger b (coefficientRing (algebraMap (WittVector p k) R) r (Z.restrict S).elements)
  apply contains_closure (Induced.closed hb ha)
  rintro _ (⟨x,rfl⟩ | ⟨g,hg,j,rfl⟩)
  · exact ⟨_,hb.scalar x⟩
  obtain ⟨i,x,hx⟩ := h.coefficient hg j
  exact ⟨_,(hb.factor i x).trans hx⟩
end BUFM.PositiveBG.Deformation

end
end


-- Positive.TheFramedUniversalPropertyAndItsResidualBasisCondition
section


/-! # The framed universal property and equality of residue matrices -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction Primes TameGeometry Boston LocalTensor
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

variable {K k R : Type u} [Field K] [NumberField K] [Field k] [Finite k] [CommRing R]
    [IsLocalRing R] {S : Set (Place K)} {n p : ℕ} [Fact p.Prime] [CharP k p]

section
variable {G W D : Type u} [Group G] [TopologicalSpace G] [CommRing W] [IsLocalRing W]
    [CommRing D] [IsLocalRing D] [Algebra W D] [Algebra W R]

def SameReduction (W : Type u) [CommRing W] [Algebra W D] [Algebra W R]
    (d : G →* GLn n D) (s : G →* GLn n R) : Prop :=
  ∀ (x : G) (i j : Fin n), ∃ c : W,
    residue D ((d x).val i j) = residue D (algebraMap W D c) ∧
    residue R ((s x).val i j) = residue R (algebraMap W R c)

def FramesAll (W : Type u) [CommRing W] [IsLocalRing W] [Algebra W D]
    (d : G →* GLn n D) : Prop :=
  ∀ (T : Type u) [CommRing T] [IsLocalRing T] [Algebra W T] [IsLocalHom (algebraMap W T)],
    OverRing (algebraMap W T) → ∀ (s : G →* GLn n T),
    AdicContinuous s → SameReduction W d s →
    ∃! l : D →ₐ[W] T, IsLocalHom l.toRingHom ∧
      ∀ x, GeneralLinearGroup.map l.toRingHom (d x) = s x

omit [IsLocalRing W] [TopologicalSpace G] in
theorem SameReduction.of_map {d : G →* GLn n D} {s : G →* GLn n R}
    (hd : OverRing (algebraMap W D)) (l : D →ₐ[W] R) [IsLocalHom l.toRingHom]
    (h : ∀ x, GeneralLinearGroup.map l.toRingHom (d x) = s x) :
    SameReduction W d s := by
  intro x i j
  obtain ⟨c,hc⟩ := hd.onto (residue D ((d x).val i j))
  refine ⟨c,hc.symm,?_⟩
  rw [← h]
  have e := congrArg (ResidueField.map l.toRingHom) hc.symm
  rw [RingHom.comp_apply, ResidueField.map_residue,ResidueField.map_residue] at e
  rw [← l.commutes c]
  exact e
end
end BUFM.PositiveBG.Deformation

end
end


-- Positive.ClassifyingEveryRestrictionInThePrescribedFrame
section



/-! # Classifying the local restrictions by the framed deformation rings -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction Primes TameGeometry Boston LocalTensor
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

variable {K k R : Type u} [Field K] [NumberField K] [Field k] [Finite k] [CommRing R]
    [IsLocalRing R] {S : Set (Place K)} {n p : ℕ} [Fact p.Prime] [CharP k p]

attribute [local instance] WittVector.isDiscreteValuationRing localIndex
variable {Z : LocalPlaces K p} {r : GKS K S →* GLn n R}
    {A : atPrime K p → Type u} [∀ i, CommRing (A i)] [∀ i, IsLocalRing (A i)]
    [∀ i, Algebra (WittVector p k) (A i)] [Algebra (WittVector p k) R]
    {f : ∀ i, A i →ₐ[WittVector p k] R}
    {b : completed (WittVector p k) A →+* R}
    {θ : ∀ i, decomp (Z.place i) →* GLn n (A i)}

def Classifying (r : GKS K S →* GLn n R) (Z : LocalPlaces K p) (U : atPrime K p → GLn n R)
    (θ : ∀ i, decomp (Z.place i) →* GLn n (A i))
    (f : ∀ i, A i →ₐ[WittVector p k] R) : Prop :=
  (∀ i, IsLocalHom (f i).toRingHom) ∧ ∀ i x,
    GeneralLinearGroup.map (f i).toRingHom (θ i x) = inFrame r (Z.place i) (U i) x

variable {U : atPrime K p → GLn n R}

omit [IsLocalRing R] [∀ i, IsLocalRing (A i)] [Finite k] [CharP k p] [NumberField K] in
theorem comparison_of_frames (h : ∀ i x,
    GeneralLinearGroup.map (f i).toRingHom (θ i x) = inFrame r (Z.place i) (U i) x) :
    FramedRestriction Z r f θ := fun i ↦ ⟨U i,fun x ↦ by rw [h]; exact inFrame_spec _ _ _ _⟩

omit [NumberField K] in
theorem classify [IsLocalHom (algebraMap (WittVector p k) R)]
    (hR : OverRing (algebraMap (WittVector p k) R))
    (hr : letI := (maximalIdeal R).adicTopology
          Continuous r)
    (hd : ∀ i, FramesAll (WittVector p k) (θ i))
    (hU : ∀ i, SameReduction (WittVector p k) (θ i) (inFrame r (Z.place i) (U i))) :
    ∃! l : ∀ i, A i →ₐ[WittVector p k] R, Classifying r Z U θ l := by
  have hs := fun i ↦ hd i R hR _ (inFrame_continuous hr _ _) (hU i)
  choose l hl using fun i ↦ (hs i).exists
  exact ⟨l,⟨fun i ↦ (hl i).1,fun i ↦ (hl i).2⟩,fun y hy ↦
    funext fun i ↦ (hs i).unique ⟨hy.1 i,hy.2 i⟩ (hl i)⟩
end BUFM.PositiveBG.Deformation

end
end


-- Positive.TheCanonicalFiniteMapFromTheCompletedTensorOfFramedLocalRings
section


/-! # The canonical finite map determined by the chosen local frames -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction Primes TameGeometry Boston LocalTensor
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

variable {K k R : Type u} [Field K] [NumberField K] [Field k] [Finite k] [CommRing R]
    [IsLocalRing R] {S : Set (Place K)} {n p : ℕ} [Fact p.Prime] [CharP k p]

attribute [local instance] WittVector.isDiscreteValuationRing localIndex
variable {Z : LocalPlaces K p} {r : GKS K S →* GLn n R}
    {A : atPrime K p → Type u} [∀ i, CommRing (A i)] [∀ i, IsLocalRing (A i)]
    [∀ i, Algebra (WittVector p k) (A i)] [Algebra (WittVector p k) R]
    {f : ∀ i, A i →ₐ[WittVector p k] R}
    {b : completed (WittVector p k) A →+* R}
    {θ : ∀ i, decomp (Z.place i) →* GLn n (A i)}

def TensorMap (r : GKS K S →* GLn n R) (Z : LocalPlaces K p)
    (U : atPrime K p → GLn n R) (θ : ∀ i, decomp (Z.place i) →* GLn n (A i))
    (b : completed (WittVector p k) A →+* R) : Prop :=
  ∃ l : ∀ i, A i →ₐ[WittVector p k] R, Classifying r Z U θ l ∧ Induced l b

theorem AtChosenPlaces.tensor [IsLocalHom (algebraMap (WittVector p k) R)]
    (H : AtChosenPlaces (Z.restrict S) (algebraMap (WittVector p k) R) r)
    (hR : OverRing (algebraMap (WittVector p k) R))
    (hr : letI := (maximalIdeal R).adicTopology
          Continuous r)
    (ha : ∀ i, OverRing (algebraMap (WittVector p k) (A i)))
    (hd : ∀ i, FramesAll (WittVector p k) (θ i))
    (U : atPrime K p → GLn n R)
    (hU : ∀ i, SameReduction (WittVector p k) (θ i) (inFrame r (Z.place i) (U i))) :
    (∃! l : completed (WittVector p k) A →+* R, TensorMap r Z U θ l) ∧
      ∀ l : completed (WittVector p k) A →+* R, TensorMap r Z U θ l → l.Finite := by
  haveI := hR.complete
  obtain ⟨f,hf,hu⟩ := classify hR hr hd hU
  haveI := hf.1
  obtain ⟨b,hb,he⟩ := induced_exists f
  constructor
  · refine ⟨b,⟨f,hf,hb⟩,?_⟩
    rintro l ⟨g,hg,h⟩
    obtain rfl := hu g hg
    exact he l h
  rintro l ⟨g,hg,h⟩
  exact (comparison_of_frames hg.2).finite H hR ha h
end BUFM.PositiveBG.Deformation

end
end


-- Positive.TheSupportAndAllChoicesOfLocalInertiaInBostonStatements
section




/-! # The finite-image statements with arbitrary coefficient prime, support and inertia choices -/
noncomputable section
namespace BUFM.PositiveBG.Boston
open Matrix Module IsLocalRing Primes
universe u v
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)} {p n : ℕ}
    {A : Type v} [CommRing A] {r : GKS K S →* GLn n A}

structure FullResults.{a} : Prop extends Results.{a} where
  chosen : Selected.{a,a}

theorem Inertial.all_results (H : Inertial.{u,u}) : FullResults.{u} :=
  ⟨H.results,selected_iff.mpr H⟩
end BUFM.PositiveBG.Boston

end
end
