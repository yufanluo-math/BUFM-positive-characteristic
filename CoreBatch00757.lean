import CoreBatch00749
import BUFM.DisjointFields
import CoreBatch00737
import Mathlib.FieldTheory.LinearDisjoint
import CoreBatch00190
import CoreBatch00733
import CoreBatch00330
import CoreBatch00202


-- Positive.TheUniversalGlobalRingAsAModuleOverTheFramedCompletedTensor
section


/-! # The completed tensor product conclusion for an arbitrary structural map -/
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
    [∀ i, Algebra (WittVector p k) (A i)]
    [Algebra (WittVector p k) R]
    {f : ∀ i, A i →ₐ[WittVector p k] R}
    {b : completed (WittVector p k) A →+* R}
    {θ : ∀ i, decomp (Z.place i) →* GLn n (A i)}

def CompletedLocalConclusion (w : WittVector p k →+* R) (r : GKS K S →* GLn n R) : Prop :=
  letI := w.toAlgebra
  ∀ (Z : LocalPlaces K p) (A : atPrime K p → Type u)
    [∀ i, CommRing (A i)] [∀ i, IsLocalRing (A i)] [∀ i, Algebra (WittVector p k) (A i)]
    (θ : ∀ i, decomp (Z.place i) →* GLn n (A i)),
    (∀ i, OverRing (algebraMap (WittVector p k) (A i))) →
    (∀ i, FramesAll (WittVector p k) (θ i)) →
    ∀ U : atPrime K p → GLn n R,
    (∀ i, SameReduction (WittVector p k) (θ i) (inFrame r (Z.place i) (U i))) →
    (∃! l : completed (WittVector p k) A →+* R, TensorMap r Z U θ l) ∧
      ∀ l : completed (WittVector p k) A →+* R, TensorMap r Z U θ l → l.Finite

omit [Algebra (WittVector p k) R] in
theorem WittConsequences.completed_tensor {w : WittVector p k →+* R} [IsLocalHom w]
    (h : WittConsequences w r) (hR : OverRing w)
    (hr : letI := (maximalIdeal R).adicTopology
          Continuous r) : CompletedLocalConclusion w r := by
  letI := w.toAlgebra
  haveI : IsLocalHom (algebraMap (WittVector p k) R) := ‹IsLocalHom w›
  intro Z A _ _ _ θ ha hd U hU
  have H : AtChosenPlaces (Z.restrict S) (algebraMap (WittVector p k) R) r :=
    h.at_places _
  exact H.tensor hR hr ha hd U hU
end BUFM.PositiveBG.Deformation

end
end


-- Positive.TheWittVectorCorollaryIncludingTheCompletedTensorMap
section



/-! # All the conclusions at Witt coefficients, including the map of local rings -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction Primes TameGeometry Boston LocalTensor
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

variable {K k R : Type u} [Field K] [NumberField K] [Field k] [Finite k] [CommRing R]
    [IsLocalRing R] {S : Set (Place K)} {n p : ℕ} [Fact p.Prime] [CharP k p]

def FullWittCorollary.{a} : Prop :=
  ∀ {K k R : Type a} [Field K] [NumberField K] [Field k] [Finite k] [CommRing R]
    [IsLocalRing R] {n p : ℕ} [Fact p.Prime] [CharP k p] {S : Set (Place K)}
    {w : WittVector p k →+* R} [IsLocalHom w] {r : GKS K S →* GLn n R},
    OverRing w → 0 < n → S.Finite →
    (letI := (maximalIdeal R).adicTopology
     Continuous r) →
    ResiduallyAbsolutelyIrreducible r → UniqueOnFinite w r →
    WittConsequences w r ∧ FramedConclusion w r ∧ CompletedLocalConclusion w r ∧
      ∀ Z : Prolongations S p, AtChosenPlaces Z w r ∧ AtChosenPlaces.framedMap Z w r

theorem Statements.full_corollary (H : Statements.{u}) : FullWittCorollary.{u} := by
  intro K k R _ _ _ _ _ _ n p _ _ S w _ r h hn hS hr hi hl
  obtain ⟨hc,hf⟩ := H.corollary h hn hS hr hi hl
  exact ⟨hc,hf,hc.completed_tensor h hr,fun Z ↦ ⟨hc.at_places Z,(hc.at_places Z).framed⟩⟩
end BUFM.PositiveBG.Deformation

end
end


-- Positive.LinearDisjointnessAndTheEntireCyclotomicImage
section




/-! # A single finite Galois extension forcing disjointness and preserving all cyclotomic levels -/
noncomputable section
namespace BUFM.Reduction.Avoidance
open Module IntermediateField InfiniteGalois
universe u
set_option maxHeartbeats 1800000
variable {M N : Type u} [Field M] [NumberField M] [Field N] [NumberField N]
    [Algebra M N] (I : FieldView M N)
    {A B : AlgebraicField M}
omit [NumberField M] in
theorem fixed_compositum (A B : AlgebraicField M) :
    (A ⊔ B).fixingSubgroup = A.fixingSubgroup ⊓ B.fixingSubgroup := by
  apply le_antisymm
  · exact le_inf (IntermediateField.fixingSubgroup.antimono le_sup_left)
      (IntermediateField.fixingSubgroup.antimono le_sup_right)
  exact (IntermediateField.le_iff_le _ _).mp (sup_le
    ((IntermediateField.le_iff_le _ _).mpr inf_le_left)
    ((IntermediateField.le_iff_le _ _).mpr inf_le_right))

theorem field_disjoint [FiniteDimensional M B] [IsGalois M B]
    (hd : I.subfield.fieldRange ⊓ B = ⊥) :
    I.subfield.fieldRange.LinearDisjoint B := by
  have ht : I.subfield.fieldRange.fixingSubgroup ⊔ B.fixingSubgroup = ⊤ := by
    rw [← I.range_eq]
    apply sup_top ((isOpen_iff_finite B).mpr inferInstance)
    rwa [fixedField_fixingSubgroup]
  haveI : FiniteDimensional M I.subfield.fieldRange :=
    (AlgEquiv.ofInjectiveField I.subfield).toLinearEquiv.finiteDimensional
  apply IntermediateField.LinearDisjoint.of_finrank_sup
  rw [finrank_eq_fixingSubgroup_index,finrank_eq_fixingSubgroup_index,
    finrank_eq_fixingSubgroup_index,fixed_compositum,
    ← Subgroup.relindex_mul_index (inf_le_left (a:=I.subfield.fieldRange.fixingSubgroup)
      (b:=B.fixingSubgroup)),Subgroup.inf_relindex_left,
    ← Subgroup.relindex_sup_right,ht,Subgroup.relindex_top_right,mul_comm]
end BUFM.Reduction.Avoidance
end

noncomputable section
namespace BUFM.Reduction.Avoidance
open Module IntermediateField InfiniteGalois
universe u
set_option maxHeartbeats 1800000
variable {M N : Type u} [Field M] [NumberField M] [Field N] [NumberField N]
    [Algebra M N] (I : FieldView M N)
    {A B : AlgebraicField M}

open Primes

theorem protected_disjoint (p : ℕ) [Fact p.Prime]
    (A : AlgebraicField M) (hA : FiniteDimensional M A) :
    ∃ B : AlgebraicField M, FiniteDimensional M B ∧ IsGalois M B ∧ A ≤ B ∧
      ∀ (N : Type u) [Field N] [NumberField N] [Algebra M N]
        (I : FieldView M N), I.subfield.fieldRange ⊓ B = ⊥ →
        I.subfield.fieldRange.LinearDisjoint A ∧ (epsilon N p).range = (epsilon M p).range := by
  obtain ⟨C,hC,_,h⟩ := FieldView.protect M p A hA
  let W : AlgebraicField M := A ⊔ C
  let B := normalClosure M W (AlgebraicClosure M)
  haveI : FiniteDimensional M W := finiteDimensional_sup A C
  haveI : FiniteDimensional M B := by unfold B; infer_instance
  haveI : IsGalois M B := by unfold B; infer_instance
  have h₁ : A ≤ B := le_sup_left.trans (le_normalClosure _)
  have h₂ : C ≤ B := le_sup_right.trans (le_normalClosure _)
  refine ⟨B,inferInstance,inferInstance,h₁,?_⟩
  intro N _ _ _ I hd
  obtain ⟨-,he⟩ := h N I (bot_unique ((inf_le_inf_left _ h₂).trans hd.le))
  refine ⟨(field_disjoint I hd).of_le_right h₁,le_antisymm ?_ ?_⟩
  · rintro _ ⟨y,rfl⟩
    exact ⟨I.emb y,I.cyclotomic p y⟩
  rintro _ ⟨x,rfl⟩
  exact he x
end BUFM.Reduction.Avoidance

end
end


-- Positive.EnlargingTheInitialAvoidanceFieldWithoutChangingTheOpenSubgroup
section



/-! # Retaining the original open normal subgroup and the bad places while adding any finite extension -/

noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

def enlargeAvoidance (B : AlgebraicField M)
    (hB : FiniteDimensional M B) (hg : IsGalois M B) (hle : Y.prior.avoid ≤ B) :
    D.LaunchAny P J c η O :=
  { Y with prior := { Y.prior with
      avoid := B
      finite := hB
      normal := hg
      kept := fun K _ _ _ _ W V' hd ↦
        Y.prior.kept K W V' (bot_unique ((inf_le_inf_left _ hle).trans hd.le)) } }
end BUFM.Reduction.InductionDomain.LaunchAny
end


noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)


theorem enlarge_for (A : AlgebraicField M) (hA : FiniteDimensional M A) :
    ∃ Z : D.LaunchAny P J c η O, Z.lock = Y.lock ∧ Z.prior.N = Y.prior.N ∧
      Z.prior.bad = Y.prior.bad ∧ Y.prior.avoid ⊔ A ≤ Z.prior.avoid ∧
      ∀ (N : Type u) [Field N] [NumberField N] [Algebra M N] (I : FieldView M N),
        I.subfield.fieldRange ⊓ Z.prior.avoid = ⊥ →
        I.subfield.fieldRange.LinearDisjoint (Y.prior.avoid ⊔ A : AlgebraicField M) ∧
        (epsilon N p).range = (epsilon M p).range := by
  haveI := Y.prior.finite
  obtain ⟨B,hB,hg,hb,h⟩ := protected_disjoint p (Y.prior.avoid ⊔ A)
    (IntermediateField.finiteDimensional_sup _ _)
  exact ⟨Y.enlargeAvoidance B hB hg (le_sup_left.trans hb),rfl,rfl,rfl,hb,h⟩
end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.TheIntersectionWithTheFixedFieldOfTheCyclotomicKernel
section


/-! # Full cyclotomic image implies trivial intersection with the cyclotomic extension -/
noncomputable section
namespace BUFM.Reduction.Avoidance
open Module IntermediateField InfiniteGalois
universe u
set_option maxHeartbeats 1800000
variable {M N : Type u} [Field M] [NumberField M] [Field N] [NumberField N]
    [Algebra M N] (I : FieldView M N)
    {A B : AlgebraicField M}

open Primes
variable {p : ℕ} [Fact p.Prime]
theorem cyclotomic_intersection (h : (epsilon N p).range = (epsilon M p).range) :
    I.subfield.fieldRange ⊓ fixedField (epsilon M p).ker = ⊥ := by
  let B := I.subfield.fieldRange ⊓ fixedField (epsilon M p).ker
  have h₁ : I.emb.range ≤ B.fixingSubgroup := by
    rw [I.range_eq]
    exact IntermediateField.fixingSubgroup.antimono inf_le_left
  have h₂ : (epsilon M p).ker ≤ B.fixingSubgroup :=
    (IntermediateField.le_iff_le _ _).mp inf_le_right
  have ht : (⊤ : Subgroup (GK M)) ≤ B.fixingSubgroup := by
    intro g _
    have hg : epsilon M p g ∈ (epsilon N p).range := by rw [h]; exact ⟨g,rfl⟩
    obtain ⟨y,hy⟩ := hg
    have h₀ : (I.emb y)⁻¹ * g ∈ (epsilon M p).ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,I.cyclotomic,hy,inv_mul_cancel]
    simpa only [mul_inv_cancel_left] using B.fixingSubgroup.mul_mem
      (h₁ (show I.emb y ∈ I.emb.range from ⟨y,rfl⟩)) (h₂ h₀)
  change B = ⊥
  rw [← fixedField_fixingSubgroup B,top_unique ht,← fixingSubgroup_bot,fixedField_fixingSubgroup]
end BUFM.Reduction.Avoidance

end
end


-- Positive.SimultaneousBoundsAtTheOldAndCoefficientPlaces
section




/-! # Degree, residue and matrix bounds in the same final field -/

noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
open Primes.Catalogue Primes.Catalogue.FullSpace
open RationalSet Reduction.Avoidance
open scoped Classical
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 280000
namespace Completions
variable {L A : Type u} [Field L] [Field A] [NumberField L] [NumberField A]
    [Algebra L A] {p b t m D n h : ℕ} [Fact p.Prime] {d : Set ℕ}
    {R : FieldView L A} {U : OpenNormalSubgroup (GK L)} {B : AlgebraicField L}
    {T : Type u} [Fintype T]
omit [NumberField L]
variable (W : Catalogue (atField A d) T)
include W in
theorem Outcome.degree_ratio (a : Outcome B U d p t m D b h R)
    (hd : d.Finite) (hp : p ∈ d) (k : ℕ) (ht : (active hd).card * k ≤ t) :
    k * Fintype.card T ≤ finrank ℚ A := by
  apply size_from_degrees (active hd) (rationalBelow W) (fun i ↦ Sites.degree (W.primes i).val)
  · exact Finset.card_pos.mpr ⟨p,mem_active.mpr ⟨hp,Fact.out⟩⟩
  · intro i
    exact mem_active.mpr ⟨(W.primes i).prop,RationalSet.prime _⟩
  · intro q hq
    haveI : Fact q.Prime := ⟨(mem_active.mp hq).2⟩
    exact Sites.sum_at W q fun v hv ↦ (show Primes.below v ∈ d from
      hv.symm ▸ (mem_active.mp hq).1)
  · exact fun i ↦ ht.trans (a.large _ (W.primes i).prop)

include W in
theorem Outcome.degree_divisible (a : Outcome B U d p t m D b h R) (hp : p ∈ d) :
    m ∣ finrank ℚ A := by
  have h₁ := (catalogue_copies W hp a.copies).divides
  rw [sum_along_prime W p (fun i ↦ Sites.degree (W.primes i).val)] at h₁
  have hf := Sites.sum_at W p fun v hv ↦ (show Primes.below v ∈ d from hv.symm ▸ hp)
  exact hf ▸ h₁
end Completions
end BUFM.PositiveBG
end


noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
open Primes.Catalogue Primes.Catalogue.FullSpace
open RationalSet Reduction.Avoidance
open scoped Classical
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 280000
namespace Completions
variable {L A : Type u} [Field L] [Field A] [NumberField L] [NumberField A]
    [Algebra L A] {p b t m D n h : ℕ} [Fact p.Prime] {d : Set ℕ}
    {R : FieldView L A} {U : OpenNormalSubgroup (GK L)} {B : AlgebraicField L}
    {T : Type u} [Fintype T]
omit [NumberField L]
theorem Outcome.residue_congruence (a : Outcome B U d p t m D b h R)
    (E : Arithmetic.{u}) {v : Place A} (hv : v ∈ atField A d)
    (hv' : Primes.below v ≠ p) :
    Primes.norm v ≡ 1 [MOD p^(b+h)] := by
  obtain ⟨w,hw⟩ := prime_above v
  obtain ⟨g,hg⟩ := E.fields.frobenius A _ _ hw
  have hq := a.old v hv hv' w hw g (frob_decomp hg)
  have hc : Primes.cyclotomic A p g = Primes.norm v :=
    frobenius_law A p ⟨v,w,g,hg⟩ hv'
  rw [hc,map_natCast] at hq
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_one,hq]

theorem Outcome.matrix_bound (a : Outcome B U d p t m D b h R) (hp : p ∈ d)
    (ι : Type u) [Fintype ι] (hb : Control.sizeBound p D (Fintype.card ι) ≤ b)
    (v : Place A) (hv : Primes.below v = p) :
    Nat.card (Matrix ι ι (PlaceRing.O v ⧸ Control.modulus p (PlaceRing.O v)^2)) ≤ b := by
  have hs : v ∈ atField A d := (show Primes.below v ∈ d from hv.symm ▸ hp)
  exact (PlaceRing.bound_at_two v hv ι (a.upper v hs hv)).trans hb
end Completions
end BUFM.PositiveBG

end
end


-- Positive.AnArbitraryNumberOfEqualListsAtAnyPrescribedDepth
section



/-! # The two extensions with the degree ratio, list multiplicity and old depth chosen together -/

noncomputable section
namespace BUFM.PositiveBG
open Module Reduction Primes Induction PadicInt
open Primes.Catalogue Primes.Catalogue.FullSpace
open RationalSet Reduction.Avoidance
open scoped Classical
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 280000
namespace Completions
variable {L A : Type u} [Field L] [Field A] [NumberField L] [NumberField A]
    [Algebra L A] {p b t m D n h : ℕ} [Fact p.Prime] {d : Set ℕ}
    {R : FieldView L A} {U : OpenNormalSubgroup (GK L)} {B : AlgebraicField L}
    {T : Type u} [Fintype T]
/-- Fix the number of equal lists and both lower bounds before
choosing the depth at the old primes. The depth bounds the matrix
rings of the final field. -/
theorem SolubleLaws.simultaneous (Z : SolubleLaws.{u}) (E : Arithmetic.{u})
    (hr : RealBase L) {c : GK L} {φ : L →+* ℂ} (hc : RealLift φ c)
    (hB : FiniteDimensional L B) (hg : IsGalois L B) (U : OpenNormalSubgroup (GK L))
    (hd : d.Finite) (hp : p ∈ d) (ι : Type u) [Fintype ι]
    (k t b₀ h a : ℕ) (ha : 2 ≤ a) :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra L K)
      (R : FieldView L K) (D b : ℕ), b₀ ≤ b ∧
      Outcome B U d p (max t ((active hd).card * k)) (2^a) D b h R ∧
      4 ∣ finrank ℚ K ∧ k * Nat.card (atField K d) ≤ finrank ℚ K ∧
      (∀ v : Place K, Primes.below v = p →
        t ≤ Sites.degree v ∧
        Nat.card (Matrix ι ι (PlaceRing.O v ⧸ Control.modulus p (PlaceRing.O v)^2)) ≤ b) ∧
      (∀ v ∈ atField K d, Primes.below v ≠ p → Primes.norm v ≡ 1 [MOD p^(b+h)]) ∧
      ∃ W : Catalogue (atField K d) (atField K d), R.emb (arch W) = c := by
  obtain ⟨K,_,_,_,V,J,l,h₀,h₁,P⟩ := Z.real_field E hr B hB hg U hd hp
    (max t ((active hd).card * k)) (Fintype.card ι) b₀ h (m:=2^a) (by positivity)
  obtain ⟨W,hW⟩ := V.preferred hc P.totally (atField K d)
  letI := (RationalSet.finite K hd).fintype
  refine ⟨K,inferInstance,inferInstance,inferInstance,V,J,l,h₀,P,?_,?_,?_,
    fun v hv hy ↦ P.residue_congruence E hv hy,W,hW⟩
  · have h₄ : 4 ∣ (2:ℕ)^a := pow_dvd_pow 2 ha
    exact h₄.trans (P.degree_divisible W hp)
  · rw [Nat.card_eq_fintype_card]
    exact P.degree_ratio W hd hp k (le_max_right _ _)
  · intro v hv
    have hs : v ∈ atField K d := (show Primes.below v ∈ d from hv.symm ▸ hp)
    exact ⟨(le_max_left _ _).trans (P.large v hs),P.matrix_bound hp ι h₁ v hv⟩
end Completions
end BUFM.PositiveBG

end
end
