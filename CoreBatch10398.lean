import CoreBatch10350
import CoreBatch10380
import BUFM.DiscriminantChange
import CoreBatch10294
import CoreBatch10306
import CoreBatch10387
import CoreBatch10342
import BUFM.CyclicLift
import CoreBatch10360
import CoreBatch10278


-- Positive.LinearClassBySegments
section




/-! # Complex segment descriptions of a linear class -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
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
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
open LocalSegments
variable (Y : Classes.{u})


open DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators
variable {U : DefiniteCatalogue.{u}}

variable {Y} {P : Y.WeilTable} {D : Definite Q (Fintype.card ι)}
    {M : SplitComponents ι D} {σ : D.linear}
    {π : (Y.classes N (Fintype.card ι)).Rep}


/-- The multisegment of each component on the linear group and the
spherical Satake class in the normalization of geometric Frobenius. -/
structure SegmentDescription (P : Y.WeilTable)
    (π : (Y.classes N (Fintype.card ι)).Rep) (M : SplitComponents ι D)
    (σ : D.linear) where
  cusp : D.RACSDC σ
  weight : D.weightAt σ = D.unit
  pieces : Place N → Segments (Fintype.card ι)
  model : ∀ y, Realizes (pieces y) ((Y.classes N _).parameter π) y
  unramified : ∀ v, D.unramified v (D.atPlace σ v) ↔
    ∀ y, Reduction.below L y = v → (pieces y).Spherical
  principal : ∀ v, M.iwahori v (D.atPlace σ v) ↔
    ∀ y, Reduction.below L y = v → (pieces y).Principal
  special : ∀ v, M.steinberg v (D.atPlace σ v) ↔
    ∀ y, Reduction.below L y = v → (pieces y).Special
  roots : ∀ (z : Frobenius L) (f : Frobenius N),
    (pieces f.v).Spherical →
    f.w = Q.transfer z.w → Reduction.below L f.v = z.v → Primes.norm f.v = Primes.norm z.v →
      ∃ (e : Fin (Fintype.card ι) ≃ ι) (B : GL (Fin (Fintype.card ι)) ℂ),
        (P.values π).Φ f = B.val * Matrix.diagonal (fun k ↦
          ((Real.sqrt (Primes.norm f.v) : ℝ) : ℂ) ^ (Fintype.card ι - 1) *
            M.roots z (D.atPlace σ z.v) (e k)) * B.inv

omit [LinearOrder ι] in
theorem SegmentDescription.linear (h : SegmentDescription P π M σ) :
    LinearComponents P π M σ where
  cusp := h.cusp
  weight := h.weight
  unramified v := by
    rw [h.unramified]
    exact forall_congr' fun y ↦ forall_congr' fun _ ↦ (h.model y).spherical
  principal v := by
    rw [h.principal]
    exact forall_congr' fun y ↦ forall_congr' fun _ ↦ (h.model y).principal
  special v := by
    rw [h.special]
    exact forall_congr' fun y ↦ forall_congr' fun _ ↦ (h.model y).special
  roots z f hs hw hy hn := by
    obtain ⟨e,B,hB⟩ := h.roots z f ((h.model f.v).spherical.mpr hs) hw hy hn
    rw [hB,Discriminant.poly_conj,LocalBasis.diagonal_poly,hn]
    exact Fintype.prod_equiv e _ _ (fun k ↦ rfl)

def SegmentedSide (Y : Classes.{u}) (P : Y.WeilTable) (U : DefiniteCatalogue.{u}) : Prop :=
  ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.classes N (Fintype.card ι)).Rep), CM Q →
    (Y.classes N _).weightZero π → Y.ConjugateSelfDual π →
      ∃ σ, Nonempty (SegmentDescription P π (U.components Q ι) σ)

theorem SegmentedSide.linear (h : Y.SegmentedSide P U) : Y.LinearSide P U := by
  intro L N ι _ _ _ _ _ _ _ Q π hq hw hd
  obtain ⟨σ,⟨hσ⟩⟩ := h (ι:=ι) Q π hq hw hd
  exact ⟨σ,hσ.linear⟩

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.CMLatticeCoefficientField
section



/-! # Coefficient fields and rings of integers at the auxiliary prime -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 350000

open Reduction
variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]

open OrderedFlag SinglePlace

variable {E : Type u} [Field E] [IsAlgClosed E]

def LocalCoefficients (κ : ℤ_[p] →+* V.D) (j : FractionRing V.D →+* E) : Prop :=
  letI := κ.toAlgebra
  letI := (rationalScalar κ).toAlgebra
  letI := (j.comp (rationalScalar κ)).toAlgebra
  Module.Finite ℚ_[p] (FractionRing V.D) ∧
    IsIntegralClosure V.D ℤ_[p] (FractionRing V.D) ∧
    IsAlgClosure ℚ_[p] E

theorem local_coefficients (κ : ℤ_[p] →+* V.D) (j : FractionRing V.D →+* E)
    (h : AlgebraicAt (j.comp ((inc V).comp κ))) : LocalCoefficients κ j := by
  letI := κ.toAlgebra
  letI := (rationalScalar κ).toAlgebra
  letI := (j.comp (rationalScalar κ)).toAlgebra
  letI := (j.comp ((inc V).comp κ)).toAlgebra
  haveI : IsScalarTower ℤ_[p] ℚ_[p] E :=
    IsScalarTower.of_algebraMap_eq (R:=ℤ_[p]) (S:=ℚ_[p]) (A:=E) fun x ↦ congrArg j
      (IsFractionRing.lift_algebraMap (g:=(inc V).comp κ)
        ((IsFractionRing.injective V.D (FractionRing V.D)).comp (Coefficient.injective κ)) x).symm
  haveI : Module.Finite ℤ_[p] V.D := Coefficient.finite_scalar_map κ
  haveI : Algebra.IsAlgebraic ℤ_[p] E := h
  exact ⟨finite_extension κ, IsIntegralClosure.of_isIntegrallyClosed _ _ _,
    inferInstance, Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective ℤ_[p] ℚ_[p])⟩

end BUFM.PositiveBG.Crystalline

end
end


-- Positive.OrdinaryClassComparison
section



/-! # Matching an ordinary model to the attachment on its class -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.Intrinsic
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized Coefficient
open Seed Induction Dwork.Hecke OrdinaryGrading PlaceRing
universe u
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 370000

variable {Y : Intrinsic.{u}} {P : Y.data.WeilTable}
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {π : (Y.classes K (Fintype.card ι)).Rep} {Z : ReciprocitySystem.{u}}
    {κ : ℤ_[ℓ] →+* V.D} {c : Coefficient.Comparison V.D}
    {e : Closure V.D ≃+* Y.C} {y : GK K →* GL ι (Closure V.D)}

omit [Fact ℓ.Prime] in
/-- Equality of good traces suffices. Only continuity of the trace
is needed on the model furnished by induction. -/
theorem identify_real (E : Arithmetic.{u})
    (hy : letI := Valued.mk' c.A.valuation
          AutomorphicAt (Y.data.read ι π) ℓ e.toRingHom y)
    {t : GK K →* GL ι (Closure V.D)}
    (ht : Realization (P.values π) (atEmbedding (Y:=Y) c e) t) :
    ∃ X : GL ι (Closure V.D), ∀ g, X * y g * X⁻¹ = t g := by
  letI := Valued.mk' c.A.valuation
  obtain ⟨S,hS,hv⟩ := hy.good
  obtain ⟨T,hT,hw⟩ := FromGood.traces E ht
  apply TraceCriterion.conjugate hy.semi ht.semi
  refine dense_equality (f:=fun g ↦ (y g).val.trace) (g:=fun g ↦ (t g).val.trace)
    (E.fields.split K) hy.cont ht.continuous.matrix_trace (hS.union hT) ?_
  intro z hz
  refine Eq.trans ?_ (show (atEmbedding (Y:=Y) c e).j
    (((Y.classes K _).parameter π).good z.v).val.trace = (t z.φ⁻¹).val.trace by
      simpa only [pow_one] using ((hw z (fun h ↦ hz (.inr h))).2 1).symm)
  exact (e.symm_apply_eq.mpr (hv z (fun h ↦ hz (.inl h))).symm).symm

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.Intrinsic

end
end


-- Positive.ProcyclicResidueAndTameInertiaInTheExactSequence
section



/-! # Procyclic data in the exact sequence of tame ramification -/
noncomputable section
namespace BUFM.Tame
open Matrix Module IsLocalRing Reduction Topology
open scoped Classical
universe u v
variable {H D : Type u} [Group H] [TopologicalSpace H] [Group D] [TopologicalSpace D]
    {π : H →* D} {σ : H} {τ : π.ker} {q : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 270000

/-- The ordinary projections of a procyclic group to the allowed
finite cyclic quotients. The generator has coordinate one. -/
def hasDigit (a : H) (m : ℕ) : Prop :=
  ∃ c : H →* Multiplicative (ZMod m), IsLocallyConstant c ∧ c a = .ofAdd 1

structure CyclicSequence (π : H →* D) (σ : H) (τ : π.ker) (q : ℕ) : Prop where
  cont : Continuous π
  unramified : Dense (Subgroup.zpowers (π σ) : Set D)
  residue : ∀ m : ℕ, 0 < m → hasDigit (π σ) m
  inertia : Dense (Subgroup.zpowers τ : Set π.ker)
  tame : ∀ m : ℕ, 0 < m → m.Coprime q → hasDigit τ m
  action : σ * τ.val = τ.val ^ q * σ

theorem hasDigit.powers {a : H} {m : ℕ} (h : hasDigit a m) :
    ∃ c : H → ZMod m, IsLocallyConstant c ∧ c 1 = 0 ∧
      (∀ n : ℕ, c (a^n) = n) ∧ ∀ n : ℤ, c (a^n) = n := by
  obtain ⟨c,hc,h₀⟩ := h
  refine ⟨Multiplicative.toAdd ∘ c,hc.comp _,?_,?_,?_⟩
  · simp only [Function.comp_apply,map_one,toAdd_one]
  · intro n
    simp only [Function.comp_apply,map_pow,h₀,← ofAdd_nsmul,nsmul_one]
    rfl
  · intro n
    simp only [Function.comp_apply,map_zpow,h₀,← ofAdd_zsmul,zsmul_one]
    rfl

end BUFM.Tame

end
end


-- Positive.EveryArithmeticFrobeniusLiftsTheUnramifiedGroupInjectively
section


/-! # The procyclic group generated by Frobenius meets inertia trivially -/
noncomputable section
namespace BUFM.Tame
open Matrix Module IsLocalRing Reduction Topology
open scoped Classical
universe u v
variable {H D : Type u} [Group H] [TopologicalSpace H] [Group D] [TopologicalSpace D]
    {π : H →* D} {σ : H} {τ : π.ker} {q : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 270000

open Marked Relative
variable [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    [T2Space D]
namespace CyclicSequence
variable (C : CyclicSequence π σ τ q)

omit [T2Space D] in
include C in
theorem complement_ker {t : H} (ht : t ∈ cyclic σ) (h : π t = 1) : t = 1 := by
  apply detect_one
  intro A _ _ a ha
  obtain ⟨c,hc,h₁,_,hp⟩ := (C.residue (orderOf (a σ)) (orderOf_pos _)).powers
  have hd : IsLocallyConstant (c ∘ π) := hc.comp_continuous C.cont
  have h₀ : (c ∘ π) t = 0 := by rw [Function.comp_apply,h,h₁]
  obtain ⟨w,⟨hw,hb⟩,he⟩ := mem_closure_iff.mp
    (show t ∈ closure (Subgroup.zpowers σ : Set H) from ht) _
    ((hd.isOpen_fiber 0).inter (ha.isOpen_fiber (a t))) ⟨h₀,rfl⟩
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp he
  change c (π (σ ^ n)) = 0 at hw
  rw [map_zpow,hp] at hw
  rw [← (show a (σ^n) = a t from hb),map_zpow,← orderOf_dvd_iff_zpow_eq_one]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hw

omit [T2Space D] in
include C in
theorem complement_injective : Function.Injective (π.comp (cyclic σ).subtype) := by
  intro x y h
  apply Subtype.ext
  apply mul_inv_eq_one.mp
  refine C.complement_ker ((cyclic σ).mul_mem x.property ((cyclic σ).inv_mem y.property)) ?_
  rw [map_mul,map_inv,mul_inv_eq_one]
  exact h

end CyclicSequence

end BUFM.Tame

end
end


-- Positive.TheClosedGroupOfFrobeniusPowersCoversTheResidueGroup
section


/-! # Every unramified element has a unique Frobenius power lift -/
noncomputable section
namespace BUFM.Tame
open Matrix Module IsLocalRing Reduction Topology
open scoped Classical
universe u v
variable {H D : Type u} [Group H] [TopologicalSpace H] [Group D] [TopologicalSpace D]
    {π : H →* D} {σ : H} {τ : π.ker} {q : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 270000

open Marked Relative
variable [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    [T2Space D]
namespace CyclicSequence
variable (C : CyclicSequence π σ τ q)

omit [T2Space H] [TotallyDisconnectedSpace H] in
include C in
theorem complement_surjective : Function.Surjective (π.comp (cyclic σ).subtype) := by
  haveI : CompactSpace (cyclic σ) :=
    isCompact_iff_compactSpace.mp (Subgroup.zpowers σ).isClosed_topologicalClosure.isCompact
  have hc : Continuous (π.comp (cyclic σ).subtype) := C.cont.comp continuous_subtype_val
  have hl : (Subgroup.zpowers (π σ) : Set D) ⊆ Set.range (π.comp (cyclic σ).subtype) := by
    intro x hx
    obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    refine ⟨⟨σ ^ n,Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩)⟩,?_⟩
    exact map_zpow π σ n
  exact fun x ↦ closure_minimal hl (isCompact_range hc).isClosed (C.unramified x)

include C in
theorem complement_bijective : Function.Bijective (π.comp (cyclic σ).subtype) :=
  ⟨C.complement_injective,C.complement_surjective⟩

end CyclicSequence

end BUFM.Tame

end
end


-- Positive.TheContinuousSectionAttachedToAChosenFrobenius
section


/-! # The continuous section determined by a lift of Frobenius -/
noncomputable section
namespace BUFM.Tame
open Matrix Module IsLocalRing Reduction Topology
open scoped Classical
universe u v
variable {H D : Type u} [Group H] [TopologicalSpace H] [Group D] [TopologicalSpace D]
    {π : H →* D} {σ : H} {τ : π.ker} {q : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 270000

open Marked Relative
variable [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    [T2Space D]
namespace CyclicSequence
variable (C : CyclicSequence π σ τ q)

def split : D →* H :=
  (cyclic σ).subtype.comp
    (MulEquiv.ofBijective (π.comp (cyclic σ).subtype) C.complement_bijective).symm.toMonoidHom

theorem split_cont : Continuous C.split := by
  haveI : CompactSpace (cyclic σ) :=
    isCompact_iff_compactSpace.mp (Subgroup.zpowers σ).isClosed_topologicalClosure.isCompact
  have hc : Continuous (π.comp (cyclic σ).subtype) := C.cont.comp continuous_subtype_val
  apply (hc.isClosedMap.isQuotientMap hc C.complement_surjective).continuous_iff.mpr
  have he : C.split ∘ (π.comp (cyclic σ).subtype) = Subtype.val := by
    funext z
    let e := MulEquiv.ofBijective (π.comp (cyclic σ).subtype) C.complement_bijective
    exact congrArg Subtype.val (e.symm_apply_apply z)
  rw [he]
  exact continuous_subtype_val

theorem split_pi (x : D) : π (C.split x) = x :=
  (MulEquiv.ofBijective (π.comp (cyclic σ).subtype) C.complement_bijective).apply_symm_apply x

theorem split_frob : C.split (π σ) = σ := by
  let e := MulEquiv.ofBijective (π.comp (cyclic σ).subtype) C.complement_bijective
  let z : cyclic σ := ⟨σ,Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers σ)⟩
  exact congrArg Subtype.val (e.symm_apply_apply z)

theorem split_power (x : D) : C.split x ∈ cyclic σ :=
  ((MulEquiv.ofBijective (π.comp (cyclic σ).subtype) C.complement_bijective).symm x).property

end CyclicSequence

end BUFM.Tame

end
end


-- Positive.TheFirstCoordinateOfAnElementOfTheTameQuotient
section


/-! # Recovering the tame inertia coordinate from the continuous section -/
noncomputable section
namespace BUFM.Tame
open Matrix Module IsLocalRing Reduction Topology
open scoped Classical
universe u v
variable {H D : Type u} [Group H] [TopologicalSpace H] [Group D] [TopologicalSpace D]
    {π : H →* D} {σ : H} {τ : π.ker} {q : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 270000

open Marked Relative
variable [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    [T2Space D]
namespace CyclicSequence
variable (C : CyclicSequence π σ τ q)

def first (x : H) : π.ker :=
  ⟨x * (C.split (π x))⁻¹,MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,C.split_pi,mul_inv_cancel])⟩

theorem first_cont : Continuous C.first :=
  (continuous_id.mul (C.split_cont.comp C.cont).inv).subtype_mk _

theorem decompose (x : H) : (C.first x).val * C.split (π x) = x :=
  inv_mul_cancel_right x _

omit [TopologicalSpace H] [TopologicalSpace D] [IsTopologicalGroup H] [CompactSpace H]
  [T2Space H] [TotallyDisconnectedSpace H] [T2Space D] in
theorem second_word (a : ℕ × ℕ) : π (word σ τ.val a) = (π σ)^a.2 := by
  rw [word,map_mul,map_pow,map_pow,MonoidHom.mem_ker.mp τ.property,one_pow,one_mul]

theorem first_word (a : ℕ × ℕ) : C.first (word σ τ.val a) = τ ^ a.1 := by
  apply Subtype.ext
  change word σ τ.val a * (C.split (π (word σ τ.val a)))⁻¹ = _
  rw [second_word,map_pow,C.split_frob,Subgroup.coe_pow]
  exact mul_inv_cancel_right _ _

end CyclicSequence

end BUFM.Tame

end
end


-- Positive.TopologicalGenerationByFrobeniusAndOneTameInertiaElement
section


/-! # Topological generation from the two procyclic groups -/
noncomputable section
namespace BUFM.Tame
open Matrix Module IsLocalRing Reduction Topology
open scoped Classical
universe u v
variable {H D : Type u} [Group H] [TopologicalSpace H] [Group D] [TopologicalSpace D]
    {π : H →* D} {σ : H} {τ : π.ker} {q : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 270000

open Marked Relative
variable [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    [T2Space D]
namespace CyclicSequence
variable (C : CyclicSequence π σ τ q)

omit [T2Space D] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H] in
include C in
theorem tame_powers (b : π.ker) : b.val ∈ cyclic τ.val := by
  have he : Subtype.val '' (Subgroup.zpowers τ : Set π.ker) ⊆
      (Subgroup.zpowers τ.val : Set H) := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    exact Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩
  exact closure_mono he (image_closure_subset_closure_image continuous_subtype_val
    ⟨b,C.inertia b,rfl⟩)

include C in
theorem generated : Dense (Subgroup.closure ({σ,τ.val} : Set H) : Set H) := by
  let M := Subgroup.closure ({σ,τ.val} : Set H)
  have h₁ : cyclic σ ≤ M.topologicalClosure :=
    closure_mono (Subgroup.zpowers_le.mpr
      (show σ ∈ M from Subgroup.subset_closure (by simp)))
  have h₂ : cyclic τ.val ≤ M.topologicalClosure :=
    closure_mono (Subgroup.zpowers_le.mpr
      (show τ.val ∈ M from Subgroup.subset_closure (by simp)))
  intro x
  change x ∈ M.topologicalClosure
  rw [← C.decompose x]
  exact M.topologicalClosure.mul_mem (h₂ (C.tame_powers _)) (h₁ (C.split_power _))

end CyclicSequence

end BUFM.Tame

end
end


-- Positive.TheOrderOfTheInertialImageIsPrimeToTheResidueCardinality
section


/-! # The order constraint implied by the conjugation formula -/
noncomputable section
namespace BUFM.Tame
open Matrix Module IsLocalRing Reduction Topology
open scoped Classical
universe u v
variable {H D : Type u} [Group H] [TopologicalSpace H] [Group D] [TopologicalSpace D]
    {π : H →* D} {σ : H} {τ : π.ker} {q : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 270000

theorem prime_to_residue {F : Type v} [Group F] [Finite F] {x y : F}
    (h : x * y = y^q*x) : (orderOf y).Coprime q := by
  have he := (MulAut.conj x).orderOf_eq y
  change orderOf (x*y*x⁻¹) = _ at he
  rw [h,mul_inv_cancel_right,orderOf_pow] at he
  have hp := orderOf_pos y
  have hn := Nat.gcd_pos_of_pos_left q hp
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hc
  exact (Nat.div_lt_self hp (Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨hn.ne',hc⟩)).ne he

end BUFM.Tame

end
end


-- Positive.EveryCompatibleFinitePairDefinesALocallyConstantMap
section


/-! # A locally constant map from standard cyclic coordinates -/
noncomputable section
namespace BUFM.Tame
open Matrix Module IsLocalRing Reduction Topology
open scoped Classical
universe u v
variable {H D : Type u} [Group H] [TopologicalSpace H] [Group D] [TopologicalSpace D]
    {π : H →* D} {σ : H} {τ : π.ker} {q : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 270000

open Marked Relative
variable [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    [T2Space D]
namespace CyclicSequence
variable (C : CyclicSequence π σ τ q)

include C in
theorem finite_pair {F : Type v} [Group F] [Finite F] {x y : F}
    (h : x * y = y^q*x) :
    ∃ f : H → F, IsLocallyConstant f ∧ ∀ a, f (word σ τ.val a) = word x y a := by
  obtain ⟨c,hc,_,h₁,_⟩ :=
    (C.tame (orderOf y) (orderOf_pos _) (prime_to_residue h)).powers
  obtain ⟨d,hd,_,h₂,_⟩ := (C.residue (orderOf x) (orderOf_pos _)).powers
  let r : ZMod (orderOf y) × ZMod (orderOf x) → F := fun z ↦ y^z.1.val * x^z.2.val
  have hl := (hc.comp_continuous C.first_cont).prodMk (hd.comp_continuous C.cont)
  refine ⟨_,hl.comp r,fun a ↦ ?_⟩
  simp only [Function.comp_apply,r,C.first_word,second_word,h₁,h₂]
  exact congrArg₂ (· * ·) (residue_exponent (pow_orderOf_eq_one y) _)
    (residue_exponent (pow_orderOf_eq_one x) _)

end CyclicSequence

end BUFM.Tame

end
end


-- Positive.TheUniversalPropertyOfTheTamePresentationFromItsExactSequence
section


/-! # The presentation follows from the exact sequence and its finite cyclic coordinates -/
noncomputable section
namespace BUFM.Tame
open Matrix Module IsLocalRing Reduction Topology
open scoped Classical
universe u v
variable {H D : Type u} [Group H] [TopologicalSpace H] [Group D] [TopologicalSpace D]
    {π : H →* D} {σ : H} {τ : π.ker} {q : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 270000

open Marked Relative
variable [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    [T2Space D]
namespace CyclicSequence
variable (C : CyclicSequence π σ τ q)

include C in
theorem compatible {F : Type v} [Group F] {x y : F} (h : x * y = y ^ q * x)
    {f : H → F} (hf : IsLocallyConstant f)
    (he : ∀ a, f (word σ τ.val a) = word x y a) : ∀ a b, f (a * b) = f a * f b := by
  have hd := positive_words C.action C.generated
  letI : TopologicalSpace F := ⊥
  haveI : DiscreteTopology F := ⟨rfl⟩
  let l : H × H → F := fun a ↦ f (a.1 * a.2)
  let r : H × H → F := fun a ↦ f a.1 * f a.2
  have hl : Continuous l := hf.continuous.comp (continuous_fst.mul continuous_snd)
  have hr : Continuous r := ((hf.comp_continuous continuous_fst).mul
    (hf.comp_continuous continuous_snd)).continuous
  have hv : l = r := by
    apply (hd.prodMap hd).equalizer hl hr
    ext ⟨a,b⟩
    change f (word σ τ.val a * word σ τ.val b) = f (word σ τ.val a) * f (word σ τ.val b)
    rw [← word_mul C.action,he,he,he,word_mul h]
  exact fun a b ↦ congrFun hv (a,b)


include C in
theorem presentation : FullRelation q σ τ.val := by
  refine ⟨C.action,C.generated,?_⟩
  intro F _ _ x y h
  obtain ⟨f,hf,he⟩ := C.finite_pair h
  refine ⟨MonoidHom.mk' f (C.compatible h hf he),hf,?_,?_⟩
  · change f σ = x
    simpa only [word,pow_zero,pow_one,one_mul] using he (0,1)
  · change f τ.val = y
    simpa only [word,pow_zero,pow_one,mul_one] using he (1,0)

end CyclicSequence

end BUFM.Tame

end
end


-- Positive.TheTameConjugationLawForAnArbitraryLiftOfArithmeticFrobenius
section


/-! # Changing the lift of arithmetic Frobenius in the tame quotient -/
noncomputable section
namespace BUFM.Tame
open Matrix Module IsLocalRing Reduction Topology
open scoped Classical
universe u v
variable {H D : Type u} [Group H] [TopologicalSpace H] [Group D] [TopologicalSpace D]
    {π : H →* D} {σ : H} {τ : π.ker} {q : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 270000

open Marked Relative
variable [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    [T2Space D]
namespace CyclicSequence
variable (C : CyclicSequence π σ τ q)

omit [T2Space D] [CompactSpace H] [TotallyDisconnectedSpace H] in
include C in
theorem commute (b : π.ker) : Commute b.val τ.val := by
  let S : Set H := {x | x * τ.val = τ.val * x}
  have hc : IsClosed S := isClosed_eq (continuous_id.mul continuous_const)
    (continuous_const.mul continuous_id)
  have hs : (Subgroup.zpowers τ.val : Set H) ⊆ S := by
    intro x hx
    obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact (Commute.refl τ.val).zpow_left n
  exact closure_minimal hs hc (C.tame_powers b)

omit [T2Space D] [CompactSpace H] [TotallyDisconnectedSpace H] in
include C in
theorem change_lift {σ' : H} (he : π σ' = π σ) : CyclicSequence π σ' τ q := by
  refine ⟨C.cont,he.symm ▸ C.unramified,?_,C.inertia,C.tame,?_⟩
  · intro m hm
    rw [he]
    exact C.residue m hm
  let b : π.ker := ⟨σ⁻¹*σ',MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,he,inv_mul_cancel])⟩
  have hb : σ' = σ * b.val := (mul_inv_cancel_left _ _).symm
  rw [hb,mul_assoc,(C.commute b).eq,← mul_assoc,C.action,mul_assoc]

end CyclicSequence

end BUFM.Tame

end
end


-- Positive.TheWildKernelAndTheTwoProcyclicGroupsOfTheTameQuotient
section



/-! # A single tame exact sequence before the choice of Frobenius lift -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits
open IsLocalRing Primes Tame Topology Chart
universe u
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 250000
open scoped Classical


structure TameSequence (ℓ q : ℕ) {G : Type u} [Group G] [TopologicalSpace G]
    (inertial frobenius : G → Prop) where
  H : Type u
  [group : Group H]
  [top : TopologicalSpace H]
  [cont : IsTopologicalGroup H]
  [compact : CompactSpace H]
  [separated : T2Space H]
  [total : TotallyDisconnectedSpace H]
  β : G →* H
  quotient : IsQuotientMap β
  wild : ProResidue ℓ β.ker
  D : Type u
  [dgroup : Group D]
  [dtop : TopologicalSpace D]
  [dsep : T2Space D]
  π : H →* D
  σ : H
  τ : π.ker
  groups : CyclicSequence π σ τ q
  inertia : ∀ x, inertial x ↔ π (β x) = 1
  arithmetic : ∀ φ, frobenius φ → π (β φ) = π σ

attribute [instance] TameSequence.group TameSequence.top TameSequence.cont
    TameSequence.compact TameSequence.separated TameSequence.total
    TameSequence.dgroup TameSequence.dtop TameSequence.dsep

end BUFM.PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits

end
end


-- Positive.TheTamePresentationAtEveryLiftFromOneExactSequence
section


/-! # Derivation of the full tame presentation at each arithmetic lift -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits
open IsLocalRing Primes Tame Topology Chart
universe u
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 250000
open scoped Classical


theorem TameSequence.full {ℓ q : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
    {inertial frobenius : G → Prop} {φ : G}
    (S : TameSequence ℓ q inertial frobenius) (hφ : frobenius φ) :
    Nonempty (FullTame ℓ q inertial φ) := by
  obtain ⟨t,ht⟩ := S.quotient.surjective S.τ.val
  refine ⟨{ H := S.H
            β := S.β
            quotient := S.quotient
            wild := S.wild
            inside := ?_
            τ := t
            inert := ?_
            generated := ?_
            presentation := ?_ }⟩
  · intro x hx
    rw [S.inertia,MonoidHom.mem_ker.mp hx,map_one]
  · rw [S.inertia,ht]
    exact S.τ.property
  · intro x hx
    rw [ht]
    exact S.groups.tame_powers ⟨S.β x,(S.inertia x).mp hx⟩
  · rw [ht]
    exact (S.groups.change_lift (S.arithmetic φ hφ)).presentation

end BUFM.PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits

end
end


-- Positive.TheProcyclicExactSequenceOnlyForFiniteExtensionsOfTheRationalLocalField
section


/-! # The tame exact sequence restricted to rings of integers of finite extensions -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits
open IsLocalRing Primes Tame Topology Chart
universe u
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 250000
open scoped Classical


/-- The tame quotient and the unramified quotient over the ring of
integers of a finite extension of the rational local field. -/
def FiniteTameTheorem.{a} : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (R : Type a) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharP (ResidueField R) ℓ]
    [CharZero R], Nonempty (TameGeometry.PadicIntegers ℓ R) →
    Nonempty (TameSequence ℓ (Nat.card (ResidueField R))
      (fun α : LocalGroup R ↦ ResiduePower R α 1)
      (fun α : LocalGroup R ↦ ResiduePower R α (Nat.card (ResidueField R))))

theorem FiniteTameTheorem.localTame (h : FiniteTameTheorem.{u}) : LocalTameTheorem.{u} := by
  intro ℓ _ R _ _ _ _ _ _ _ φ hφ
  obtain ⟨S⟩ := h ℓ R (TameGeometry.padic_integers ℓ R)
  exact S.full hφ

end BUFM.PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits

end
end
