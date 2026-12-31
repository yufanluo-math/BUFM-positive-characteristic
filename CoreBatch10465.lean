import CoreBatch10397
import CoreBatch00270
import NonsplitFrame
import CoreBatch10341
import CoreBatch00635
import CoreBatch10441
import CoreBatch10378
import CoreBatch10398
import TensorResidueScalars
import CoreBatch10429
import CoreBatch00136
import CoreBatch00134
import CoreBatch10377
import Mathlib.LinearAlgebra.TensorProduct.Pi
import CoreBatch10401
import CoreBatch10438
import CoreBatch10414
import Mathlib.Data.List.OfFn


-- FermatHodgeSum
section



/-! # The integer-indexed Hodge number at the prime field -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization.FermatGround
open Module TensorProduct Finset
open scoped Classical TensorProduct
open BUFM.Periods.Weil.Splitting
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 420000

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {h : ℕ} {T : ℤ → Submodule K V}

def extendSteps (T : ℤ → Submodule K V) (j : ℤ) : Submodule K (K ⊗[K] V) :=
  (T j).comap (TensorProduct.lid K V).toLinearMap

theorem scalar_self (A : Submodule K V) :
    A.baseChange K = A.comap (TensorProduct.lid K V).toLinearMap := by
  rw [Submodule.baseChange, Submodule.span_eq, Submodule.comap_equiv_eq_map_symm]
  rfl

theorem ranks (A : Submodule K V) (j : ℤ) :
    finrank K ↥(A.baseChange K ⊓ extendSteps T j) = finrank K ↥(A ⊓ T j) := by
  rw [scalar_self, extendSteps, ← Submodule.comap_inf, Submodule.comap_equiv_eq_map_symm,
    LinearEquiv.finrank_map_eq]

theorem extend_anti (hT : Antitone T) : Antitone (extendSteps T) :=
  fun _ _ he ↦ Submodule.comap_mono (hT he)

theorem extend_zero (h₀ : T 0 = ⊤) : extendSteps T 0 = ⊤ := by
  rw [extendSteps, h₀, Submodule.comap_top]

theorem extend_end (hh : T ((h:ℤ)+1) = ⊥) : extendSteps T ((h:ℤ)+1) = ⊥ := by
  rw [extendSteps, hh, Submodule.comap_equiv_eq_map_symm, Submodule.map_bot]

variable [FiniteDimensional K V]
open Coefficient.Source.AllSteps in
theorem sum_steps (hT : Antitone T) (h₀ : T 0 = ⊤) (hh : T ((h:ℤ)+1) = ⊥)
    (A : Submodule K V) : Trivialization.hodge (extendSteps T) A =
      ∑ j ∈ range h, (finrank K ↥(A ⊓ T ((j:ℤ)+1)) : ℚ) := by
  let g := fun j : ℤ ↦ (j : ℚ) * size (A.baseChange K) (extendSteps T j) (extendSteps T (j+1))
  have hs : Function.support g ⊆ ((range (h+1)).image (fun i : ℕ ↦ (i : ℤ)) : Finset ℤ) := by
    intro j hj
    have hne : T (j+1) ≠ T j := by
      intro he
      have he' : extendSteps T (j+1) = extendSteps T j := by rw [extendSteps, he, extendSteps]
      exact hj (by simp only [g,he',same_size,Nat.cast_zero,mul_zero])
    have hn : 0 ≤ j := by
      by_contra! hx
      have H : ∀ i : ℤ, i ≤ 0 → T i = ⊤ :=
        fun i hi ↦ top_unique (h₀ ▸ hT hi)
      exact hne ((H _ (by omega)).trans (H _ (by omega)).symm)
    have hu : j < (h:ℤ)+1 := by
      by_contra! hx
      have H : ∀ i : ℤ, (h:ℤ)+1 ≤ i → T i = ⊥ :=
        fun i hi ↦ bot_unique (hh ▸ hT hi)
      exact hne ((H _ (by omega)).trans (H _ hx).symm)
    exact mem_image.mpr ⟨j.toNat,mem_range.mpr (by omega),Int.toNat_of_nonneg hn⟩
  let d := fun j : ℕ ↦ (finrank K ↥(A ⊓ T j) : ℚ)
  have hd : d (h+1) = 0 := by simp [d,hh]
  have hg (i : ℕ) : g i = (i : ℚ) * (d i - d (i+1)) := by
    have hle := extend_anti hT (show (i:ℤ) ≤ i+1 by omega)
    unfold g
    rw [Induced.dimension_sub hle,
      Nat.cast_sub (Submodule.finrank_mono (inf_le_inf_left _ hle)), ranks, ranks]
    simp only [d,Int.cast_natCast,Nat.cast_add_one,Int.natCast_add,Int.natCast_one]
    try rfl
  rw [Trivialization.hodge, finsum_eq_sum_of_support_subset g hs,
    sum_image (fun _ _ _ _ e ↦ Int.ofNat_inj.mp e)]
  simp_rw [hg]
  rw [Filtered.telescoping d, sum_range_succ,hd]
  simp [d,Nat.cast_add_one, Int.natCast_add, Int.natCast_one]
  try rfl

end BUFM.Periods.Weil.RationalDescent.Trivialization.FermatGround

end
end


-- RosterFrames
section



/-! # Integral hyperbolic models on the standard definite roster -/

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

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


open Primes.Marking.Ambient.Projection.LocalIndices


open SignedSatake.Reflection.Hyperbolic

def inert_model (A : Admissible J S ℓ) (C : Catalogue S T) (E : Arithmetic.{u})
    (c : L ≃ₐ[K] L) (hn : c ≠ 1) (n : ℕ) (hs : ¬SplitAt J v) :
    Model (atInert c C E A (ULift.{u} (Fin n)) hn hs).M.U (n/2) :=
  let b : Nonsplit.Branch J v := (Nonsplit.branch E A.degree (A.clean v) hs).some
  b.hyperbolic n

def factors_model (A : Admissible J S ℓ) (C : Catalogue S T) (E : Arithmetic.{u})
    (c : L ≃ₐ[K] L) (hn : c ≠ 1) (n : ℕ) (hs : ¬SplitAt J v) :
    Model (factors c C E A (ULift.{u} (Fin n)) hn v).M.U (n/2) := by
  have hv : v ∉ S := fun h ↦ hs (A.split v h)
  unfold factors
  rw [dif_neg hv,dif_neg hs]
  exact inert_model A C E c hn n hs

def standard_model (H : BorelTheorem E) (C : Catalogue S T) [Fintype T] (A : Admissible J S ℓ)
    (n : ℕ) [Nonempty (ULift.{u} (Fin n))] (v : Place K) (hs : ¬SplitAt J v) :
    Model ((standard H C A (ULift.{u} (Fin n))).B.K v) (n/2) :=
  letI := galois A
  factors_model A C E (involution A) (nontrivial A) n hs

end Definite
end PlaceRing

end BUFM.PositiveBG
end

end


-- TameCoordinateCharacters
section






/-! # Matching the characters on units to an arbitrary tame coordinate -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 310000
namespace FixedResidue
open Primes NormSymbol PositiveBG.PlaceRing.DirectArtin
attribute [local instance] local_top
namespace UnitType

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [TopologicalSpace R]
    {p ℓ q : ℕ} {φ : LocalGroup R} {g : (ResidueField R)ˣ}
    {T : FullTame ℓ q (fun x : LocalGroup R ↦ ResiduePower R x 1) φ}

/-- The local Artin map identifies any primitive tame coordinate with a
surjective character of units into the residue multiplicative group. -/
theorem unit_projection (D : ResidueCoordinate T g) (hg : ∀ z, z ∈ Subgroup.zpowers g)
    (C : CompleteSymbol R) :
    ∃ L : Rˣ →* (ResidueField R)ˣ, Function.Surjective L ∧
      ∀ (x : LocalGroup R) (u : Rˣ), Matches C u x → L u = D.d (T.β x) := by
  let δ := D.d.comp T.β
  have hc : IsLocallyConstant δ := D.lc.comp_continuous T.quotient.continuous
  let f : TopologicalAbelianization (LocalGroup R) →* (ResidueField R)ˣ :=
    QuotientGroup.lift (commutator (LocalGroup R)).topologicalClosure δ
      (Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker δ)
        (hc.isClosed_fiber 1))
  let L := f.comp (C.art.comp (unitsInto R))
  have match_unit (x : LocalGroup R) (u : Rˣ) (h : Matches C u x) :
      L u = D.d (T.β x) := by
    change f (C.art (unitsInto R u)) = _
    rw [h]
    rfl
  refine ⟨L,?_,match_unit⟩
  obtain ⟨u,hu⟩ := unit_for_inertia C T.inert
  intro z
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg z)
  exact ⟨u^n,by rw [map_zpow,match_unit _ _ hu,D.at_tau]⟩

variable {A ι : Type u} [CommRing A] [IsLocalRing A]
    [CharP (ResidueField A) p] [CharP (ResidueField R) ℓ] [Fact p.Prime] [Fact ℓ.Prime]
    {χ : ι → Rˣ →* Aˣ}

theorem compatible_characters (D : ResidueCoordinate T g)
    (hg : ∀ z, z ∈ Subgroup.zpowers g) (C : CompleteSymbol R)
    (hne : ℓ ≠ p)
    (hχ : ∀ i, (∀ u, residue A (χ i u).val = 1) ∧ (Set.range (χ i)).Finite) :
    ∃ η : ι → (ResidueField R)ˣ →* Aˣ,
      (∀ i z, residue A (η i z).val = 1) ∧
      ∀ (i : ι) (x : LocalGroup R) (u : Rˣ), Matches C u x →
        characters D η i x = (χ i u)⁻¹ := by
  obtain ⟨L,hl,he⟩ := unit_projection D hg C
  choose η hv hr using fun i ↦ ResidueDescent.factor_via hne L hl (χ i) (hχ i).1 (hχ i).2
  refine ⟨η,hr,?_⟩
  intro i x u hu
  change (η i (D.d (T.β x)))⁻¹ = _
  rw [← he x u hu,hv]

end UnitType
end FixedResidue
end BUFM.TameGeometry.MatrixTheorem
end

end


-- UnitPresentation
section


/-! # A representing complete local algebra for the unit-character functor -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 310000
namespace FixedResidue
open Primes NormSymbol PositiveBG.PlaceRing.DirectArtin
attribute [local instance] local_top
namespace UnitType

variable {A R ι : Type u} [CommRing A] [IsLocalRing A] [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R]
    {C : CompleteSymbol R} {χ : ι → Rˣ →* Aˣ}

/-- Transporting the universal property, with no compatibility required
between the choice of a tame generator and the Artin map. -/
theorem of_natural (X : Yoneda.Source A) (ψ : ι → LocalGroup R →* Aˣ)
    (ht : ∀ (i : ι) (x : LocalGroup R) (u : Rˣ), Matches C u x → ψ i x = (χ i u)⁻¹)
    (h : Natural X.l (fun x ↦ ResiduePower R x 1) ψ) : Presented C χ X := by
  obtain ⟨e,he⟩ := h
  have hc (Z : Test A) (t : LocalGroup R →* GL ι Z.R) :
      Framed (fun x ↦ ResiduePower R x 1) ψ Z t ↔ condition C χ Z t := by
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_,?_⟩
    · intro m x hx u hu
      simpa only [fun i ↦ ht i x u hu] using m x hx
    intro m x hx
    obtain ⟨u,hu⟩ := unit_for_inertia C hx
    rw [m x hx u hu]
    simp only [fun i ↦ ht i x u hu]
  exact ⟨fun Z ↦ (e Z).trans (Equiv.subtypeEquivRight (hc Z)),he⟩

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [CharP (ResidueField R) ℓ]
    [CharP (ResidueField A) p] [Finite (ResidueField R)] [Finite (ResidueField A)]
    [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [CharZero R]

/-- Representability for all finite characters trivial modulo the
coefficient maximal ideal. No distinctness hypothesis occurs. -/
theorem presentation (H : LocalTameTheorem.{u}) (C : CompleteSymbol R)
    (hne : ℓ ≠ p) (hq : (Nat.card (ResidueField R)).Coprime p)
    (hχ : ∀ i, (∀ u, residue A (χ i u).val = 1) ∧ (Set.range (χ i)).Finite) :
    ∃ X : Yoneda.Source A, Presented C χ X := by
  obtain ⟨φ,hφ⟩ := arithmetic_lift (A:=R) ℓ
  obtain ⟨T⟩ := H ℓ R φ hφ
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=(ResidueField R)ˣ)
  obtain ⟨d⟩ := residue_coordinate T g rfl
  obtain ⟨η,hr,he⟩ := compatible_characters d hg C hne hχ
  obtain ⟨hB,h⟩ := coefficient_algebra (Nat.card (ResidueField R)) g hr
  letI := h.noeth
  letI := h.complete
  obtain ⟨hl,hs⟩ := residue_fixed h
  let X : Yoneda.Source A := {
    R := ringOf (Nat.card (ResidueField R)) g η
    l := coeff (Nat.card (ResidueField R)) g η
    same := hs }
  have hp := (Nat.coprime_primes (Fact.out : ℓ.Prime) (Fact.out : p.Prime)).mpr hne
  exact ⟨X, of_natural X _ he (represents (represents_local d η hp hq)).natural⟩

end UnitType
end FixedResidue
end BUFM.TameGeometry.MatrixTheorem
end
#print axioms BUFM.TameGeometry.MatrixTheorem.FixedResidue.UnitType.presentation

end


-- ResidualProduct
section




/-! # BLGHT, Lemma 3.3, parts (2), (3) and (4)

The closed case in (4) uses completion over the valuation ring.
The tensor factors there carry actions through the residue field. -/
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry IsLocalRing
open scoped TensorProduct
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 350000

def MixedClosed (O F R K : Type u) [CommRing O] [Field F] [CommRing R] [CommRing K]
    [IsLocalRing R] [IsLocalRing K] [Algebra O R] [Algebra O K] [Algebra F R] : Prop :=
  letI := (residueMap O F R K).toAlgebra
  ClosedIntegral F (Completed O R K)

theorem field_product {O F R K : Type u} [CommRing O] [Field F] [CommRing R] [CommRing K]
    [IsLocalRing R] [IsLocalRing K] [Algebra O R] [Algebra O K] [Algebra F R] [Algebra F K]
    {π : O →+* F} (hs : Function.Surjective π)
    (hr : algebraMap O R = (algebraMap F R).comp π)
    (hk : algebraMap O K = (algebraMap F K).comp π) (h : MixedClosed O F R K) :
    ClosedIntegral F (Completed F R K) := by
  obtain ⟨e,he⟩ := completed_quotient hs hr hk
  letI := (residueMap O F R K).toAlgebra
  have g : GeoField (residueMap O F R K) := field_criterion.mpr
    (show ClosedIntegral F (Completed O R K) from h)
  apply field_criterion.mp
  intro A _ _ _
  exact (g A).transport e he

structure PublishedProducts.{a} : Prop where
  dimension : ∀ {O R K : Type a} [CommRing O] [CommRing R] [CommRing K]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [PerfectField (ResidueField O)]
    [IsLocalRing R] [IsLocalRing K]
    [IsDomain R] [IsDomain K] [Algebra O R] [Algebra O K],
    SameResidue (algebraMap O R) → SameResidue (algebraMap O K) →
    Module.Flat O R → Module.Flat O K → ∀ {d e : ℕ},
    ringKrullDim R = ↑(d+1) → ringKrullDim K = ↑(e+1) →
      ringKrullDim (Completed O R K) = ↑(d+e+1)
  integral : ∀ {O R K : Type a} [CommRing O] [CommRing R] [CommRing K]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [PerfectField (ResidueField O)]
    [IsLocalRing R] [IsLocalRing K]
    [IsDomain R] [IsDomain K] [Algebra O R] [Algebra O K],
    SameResidue (algebraMap O R) → SameResidue (algebraMap O K) →
    Module.Flat O R → Module.Flat O K → AllExtensions O R → AllExtensions O K →
      Module.Flat O (Completed O R K) ∧ AllExtensions O (Completed O R K)
  special : ∀ {O F R K : Type a} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Field F] [Finite F] [PerfectField F] (π : O →+* F)
    [CommRing R] [CommRing K] [IsLocalRing R] [IsLocalRing K] [IsDomain R] [IsDomain K]
    [Algebra F R] [Algebra F K] [Algebra O R] [Algebra O K],
    Function.Surjective π →
    algebraMap O R = (algebraMap F R).comp π →
    algebraMap O K = (algebraMap F K).comp π →
    SameResidue (algebraMap F R) → SameResidue (algebraMap F K) →
    ClosedIntegral F R → ClosedIntegral F K → MixedClosed O F R K

theorem PublishedProducts.three (h : PublishedProducts.{u}) : LemmaThree.{u} where
  dimension := h.dimension
  integral := h.integral
  special := by
    intro F R K _ _ _ _ _ _ _ _ _ _ _ hr hk cr ck
    let O := PowerSeries F
    haveI := BUFM.Reduction.FiniteDVR.complete_series F
    let π : O →+* F := PowerSeries.constantCoeff F
    have hs : Function.Surjective π := by
      intro t
      exact ⟨PowerSeries.C F t,PowerSeries.constantCoeff_C t⟩
    letI : Algebra O R := ((algebraMap F R).comp π).toAlgebra
    letI : Algebra O K := ((algebraMap F K).comp π).toAlgebra
    exact field_product (R:=R) (K:=K) hs rfl rfl (h.special π hs rfl rfl hr hk cr ck)

end BUFM.TameGeometry.TensorCompletion
end

end


-- JrRecResidue
section



/-! # Transport of the two geometric-integrality tests along a residue isomorphism -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry IsLocalRing
open scoped TensorProduct
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 360000

variable {F E R : Type u} [Field F] [Field E] [CommRing R]
    [Algebra F R] [Algebra E R]

theorem SameResidue.pullback [IsLocalRing R] (e : F ≃+* E)
    (he : algebraMap F R = (algebraMap E R).comp e.toRingHom)
    (h : SameResidue (algebraMap E R)) : SameResidue (algebraMap F R) := by
  obtain ⟨hn,hc,hl,_,hs⟩ := h
  haveI := IsLocalHom.of_surjective e.toRingHom e.surjective
  rw [he]
  refine ⟨hn,hc,inferInstance,(ResidueField.map _).injective,?_⟩
  intro t
  obtain ⟨y,rfl⟩ := hs t
  obtain ⟨z,rfl⟩ := residue_surjective y
  obtain ⟨x,rfl⟩ := e.surjective z
  exact ⟨residue F x,(ResidueField.map_residue _ _).trans (ResidueField.map_residue _ _).symm⟩

theorem ClosedIntegral.change (e : F ≃+* E)
    (he : algebraMap F R = (algebraMap E R).comp e.toRingHom)
    (h : ClosedIntegral F R) : ClosedIntegral E R := by
  intro A _ _ _
  letI : Algebra F E := e.toRingHom.toAlgebra
  letI : Algebra F A := ((algebraMap E A).comp e.toRingHom).toAlgebra
  letI : IsScalarTower F E A := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  haveI : Module.Finite F E := Module.Finite.of_surjective (Algebra.linearMap F E) e.surjective
  haveI : Module.Finite F A := Module.Finite.trans E A
  have hp : Pushout ((algebraMap E R).comp e.toRingHom) ((algebraMap E A).comp e.toRingHom)
      (firstMap F R A) (secondMap F R A) := by
    rw [← he]
    exact ordinary
  obtain ⟨w,_,_⟩ := pushout_equiv (pushout_quotient e.surjective hp) (ordinary (Λ:=E))
  haveI := h A
  exact Function.Injective.isDomain w.symm w.symm.injective

theorem ClosedIntegral.pullback (e : F ≃+* E)
    (he : algebraMap F R = (algebraMap E R).comp e.toRingHom)
    (h : ClosedIntegral E R) : ClosedIntegral F R :=
  ClosedIntegral.change e.symm (by ext x; rw [he]; simp) h

end BUFM.TameGeometry.TensorCompletion
end
#print axioms BUFM.TameGeometry.TensorCompletion.ClosedIntegral.change
#print axioms BUFM.TameGeometry.TensorCompletion.SameResidue.pullback

end


-- JrRecProducts
section


/-! # BLGHT, Lemma 3.3(2)–(4), with the actual residue field -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry IsLocalRing
open scoped TensorProduct
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 360000

structure LemmaThreeDVR.{a} : Prop where
  dimension : ∀ {O R K : Type a} [CommRing O] [CommRing R] [CommRing K]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [PerfectField (ResidueField O)]
    [IsLocalRing R] [IsLocalRing K]
    [IsDomain R] [IsDomain K] [Algebra O R] [Algebra O K],
    SameResidue (algebraMap O R) → SameResidue (algebraMap O K) →
    Module.Flat O R → Module.Flat O K → ∀ {d e : ℕ},
    ringKrullDim R = ↑d → ringKrullDim K = ↑e →
      ringKrullDim (Completed O R K) = ↑(d+e-1)
  integral : ∀ {O R K : Type a} [CommRing O] [CommRing R] [CommRing K]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [PerfectField (ResidueField O)]
    [IsLocalRing R] [IsLocalRing K]
    [IsDomain R] [IsDomain K] [Algebra O R] [Algebra O K],
    SameResidue (algebraMap O R) → SameResidue (algebraMap O K) →
    Module.Flat O R → Module.Flat O K → AllExtensions O R → AllExtensions O K →
      Module.Flat O (Completed O R K) ∧ AllExtensions O (Completed O R K)
  special : ∀ {O R K : Type a} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [PerfectField (ResidueField O)]
    [CommRing R] [CommRing K] [IsLocalRing R] [IsLocalRing K] [IsDomain R] [IsDomain K]
    [Algebra (ResidueField O) R] [Algebra (ResidueField O) K] [Algebra O R] [Algebra O K],
    algebraMap O R = (algebraMap (ResidueField O) R).comp (residue O) →
    algebraMap O K = (algebraMap (ResidueField O) K).comp (residue O) →
    SameResidue (algebraMap (ResidueField O) R) → SameResidue (algebraMap (ResidueField O) K) →
    ClosedIntegral (ResidueField O) R → ClosedIntegral (ResidueField O) K →
    MixedClosed O (ResidueField O) R K

theorem LemmaThreeDVR.products (h : LemmaThreeDVR.{u}) : PublishedProducts.{u} where
  dimension := by
    intro O R K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr hk fr fk d e hd he
    rw [h.dimension hr hk fr fk hd he,show d+1+(e+1)-1=d+e+1 by omega]
  integral := h.integral
  special := by
    intro O F R K _ _ _ _ _ _ _ π _ _ _ _ _ _ _ _ _ _ hs hr hk sr sk cr ck
    obtain ⟨e,he⟩ := EtaleConstruction.residue_equiv π hs
    haveI : Finite (ResidueField O) := Finite.of_injective e e.injective
    letI : Algebra (ResidueField O) R := ((algebraMap F R).comp e.toRingHom).toAlgebra
    letI : Algebra (ResidueField O) K := ((algebraMap F K).comp e.toRingHom).toAlgebra
    have hR : algebraMap O R = (algebraMap (ResidueField O) R).comp (residue O) := by
      rw [hr,← he]; rfl
    have hK : algebraMap O K = (algebraMap (ResidueField O) K).comp (residue O) := by
      rw [hk,← he]; rfl
    have h0 := h.special hR hK (sr.pullback e rfl) (sk.pullback e rfl)
      (cr.pullback e rfl) (ck.pullback e rfl)
    letI := (residueMap O (ResidueField O) R K).toAlgebra
    letI := (residueMap O F R K).toAlgebra
    exact ClosedIntegral.change (R:=Completed O R K) e rfl h0

end BUFM.TameGeometry.TensorCompletion
end
#print axioms BUFM.TameGeometry.TensorCompletion.LemmaThreeDVR.products

end


-- RationalSlots
section



/-! # Coordinates of an enlarged coefficient field in a rational period comparison -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.GroundChange
open Matrix Module TensorProduct
open scoped TensorProduct Classical
universe u v
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
variable {k : Type v} [Field k] {E D R K V : Type u} [Field E] [Field D] [Algebra E D]
    [Algebra k E] [Algebra k D] [IsScalarTower k E D]
    {ι J : Type u} [Fintype J] [DecidableEq J] (b : Basis J E D)

variable (k ι) in
def split : (ι → D) ≃ₗ[k] J → (ι → E) where
  toFun x i a := b.equivFun (x a) i
  invFun y a := b.equivFun.symm (fun i ↦ y i a)
  left_inv x := by funext a; exact b.equivFun.symm_apply_apply _
  right_inv y := by
    funext i a
    exact congrFun (b.equivFun.apply_symm_apply (fun j ↦ y j a)) i
  map_add' x y := by
    funext i a
    simp
  map_smul' r x := by
    funext i a
    exact congrFun (map_smul (b.equivFun.restrictScalars k) r (x a)) i

theorem split_apply (x : ι → D) (i : J) (a : ι) :
    split (k:=k) (ι:=ι) b x i a = b.repr (x a) i := rfl

def coeff (c : D) (i j : J) := b.repr (c * b j) i

theorem decompose (c x : D) (i : J) :
    b.repr (c * x) i = ∑ j, coeff b c i j * b.repr x j := by
  have h : c*x = ∑ j, b.repr x j • (c * b j) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [Finset.mul_sum,mul_smul_comm]
  rw [h,map_sum,Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem split_scalar (c : D) (x : ι → D) (i : J) :
    split (k:=k) (ι:=ι) b (scalarOp k ι c x) i =
      ∑ j, scalarOp k ι (coeff b c i j) (split (k:=k) (ι:=ι) b x j) := by
  funext a
  rw [Finset.sum_apply]
  exact decompose b c (x a) i

variable [Fintype ι] [DecidableEq ι] {G : Type u} [Group G]

theorem split_matrix (r : G →* Matrix ι ι E) (t : G →* Matrix ι ι D)
    (ht : ∀ g a d, t g a d = algebraMap E D (r g a d)) (g : G) (x : ι → D) (i : J) :
    split (k:=k) (ι:=ι) b (matrixOp k t g x) i =
       matrixOp k r g (split (k:=k) (ι:=ι) b x i) := by
  funext a
  change b.repr (∑ d, t g a d * x d) i = ∑ d, r g a d * b.repr (x d) i
  rw [map_sum,Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [ht,← Algebra.smul_def,map_smul,Finsupp.smul_apply,smul_eq_mul]

end BUFM.Periods.Weil.RationalDescent.GroundChange
end

end


-- ExtendedRationalComparison
section


/-! # Extension of a rational comparison by a finite basis -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.GroundChange
open Matrix Module TensorProduct
open scoped TensorProduct Classical
universe u v
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
variable {k : Type v} [Field k] {E D R K V : Type u} [Field E] [Field D] [Algebra E D]
    [Algebra k E] [Algebra k D] [IsScalarTower k E D]
    {ι J : Type u} [Fintype J] [DecidableEq J] (b : Basis J E D)
variable [CommRing R] [Algebra k R] [Field K] [Algebra K R]
    [AddCommGroup V] [Module K V]

variable (k ι R) in
def distribute : (R ⊗[k] (ι → D)) ≃ₗ[R] J → R ⊗[k] (ι → E) :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R)
    (split (k:=k) (ι:=ι) b)).trans (TensorProduct.piRight k R R _)

theorem distribute_tmul (s : R) (x : ι → D) (i : J) :
    distribute (R:=R) (k:=k) (ι:=ι) b (s ⊗ₜ[k] x) i =
      s ⊗ₜ[k] (split (k:=k) (ι:=ι) b x i) := by
  simp only [distribute,LinearEquiv.trans_apply,AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply,piRight_apply,piRightHom_tmul]

variable (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E)))

def comparison :
    (R ⊗[K] (J → V)) ≃ₗ[R] R ⊗[k] (ι → D) :=
  (TensorProduct.piRight K R R (fun _ : J ↦ V)).trans
    ((LinearEquiv.piCongrRight (fun _ : J ↦ e)).trans
      (distribute (k:=k) (R:=R) (ι:=ι) b).symm)

theorem slot (x : J → V) (i : J) :
    distribute (k:=k) (R:=R) (ι:=ι) b (value (comparison b e) x) i = value e (x i) := by
  rw [value,comparison,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  rfl

local notation "π₀" => distribute (k:=k) (R:=R) (ι:=ι) b

theorem compatible (σ : R →ₐ[k] R) (M : End k (ι → D)) (N : End k (ι → E))
    (h : ∀ (x : ι → D) i, split (k:=k) (ι:=ι) b (M x) i = N (split (k:=k) (ι:=ι) b x i))
    (z : R ⊗[k] (ι → D)) (i : J) :
    π₀ (operate σ M z) i = operate σ N (π₀ z i) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s x => rw [operate_tmul,distribute_tmul,distribute_tmul,operate_tmul,h]
  | add x y hx hy => rw [map_add,map_add,Pi.add_apply,hx,hy,map_add,Pi.add_apply,map_add]

theorem move (σ : R →ₐ[k] R) (M : End k (ι → D)) (N : End k (ι → E))
    (h : ∀ (x : ι → D) i, split (k:=k) (ι:=ι) b (M x) i = N (split (k:=k) (ι:=ι) b x i))
    (m : V → V) (hm : ∀ x, operate σ N (value e x) = value e (m x)) (x : J → V) :
    operate σ M (value (comparison b e) x) =
      value (comparison b e) (fun i ↦ m (x i)) := by
  apply (π₀).injective
  funext i
  rw [compatible b σ M N h,slot,hm,slot]

end BUFM.Periods.Weil.RationalDescent.GroundChange
end

end


-- ExtendedCoefficients
section


/-! # The coefficient action on the extended comparison -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.GroundChange
open Matrix Module TensorProduct
open scoped TensorProduct Classical
universe u v
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
variable {k : Type v} [Field k] {E D R K V : Type u} [Field E] [Field D] [Algebra E D]
    [Algebra k E] [Algebra k D] [IsScalarTower k E D]
    {ι J : Type u} [Fintype J] [DecidableEq J] (b : Basis J E D)
variable [CommRing R] [Algebra k R] [Field K] [Algebra K R]
    [AddCommGroup V] [Module K V]
variable (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E)))

def action (a : E → V → V) (c : D) (x : J → V) : J → V :=
  fun i ↦ ∑ j, a (coeff b c i j) (x j)

local notation "π₀" => distribute (k:=k) (R:=R) (ι:=ι) b

theorem distribute_scalar (c : D) (z : R ⊗[k] (ι → D)) (i : J) :
    π₀ (operate (AlgHom.id k R) (scalarOp k ι c) z) i =
    ∑ j, operate (AlgHom.id k R) (scalarOp k ι (coeff b c i j)) (π₀ z j) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s x =>
    simp only [operate_tmul,distribute_tmul,split_scalar,tmul_sum]
  | add x y hx hy =>
    simp only [map_add,Pi.add_apply,hx,hy,Finset.sum_add_distrib]

theorem coefficients (a : E → V → V)
    (h : ∀ c x, operate (AlgHom.id k R) (scalarOp k ι c) (value e x) = value e (a c x))
    (c : D) (x : J → V) :
    operate (AlgHom.id k R) (scalarOp k ι c) (value (comparison b e) x) =
      value (comparison b e) (action b a c x) := by
  apply (π₀).injective
  funext i
  rw [distribute_scalar,slot]
  simp_rw [slot,h]
  simp only [action,value,tmul_sum,map_sum]

end BUFM.Periods.Weil.RationalDescent.GroundChange
end

end


-- ProlongingLines
section




/-! # Transporting the lines of an ordinary flag to a new prolongation -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Induction PlaceRing
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 360000
variable {K ι E : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι] [Field E]
    [CharZero E] {ℓ : ℕ} [Fact ℓ.Prime]
    {v : PointAt K ℓ} {R : GK K →* GL ι E} {Z : ReciprocitySystem.{u}} {i : ℤ_[ℓ] →+* E}

open scoped Classical
open Periods Periods.Weil Crystalline


open DirectArtin

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart
variable {P : Place K} {l w : RootIdeal K} {h : Primes.below P = ℓ}
    {hl : Above l P} {hw : Above w P}

omit [NumberField K] [CharZero E] [Fact ℓ.Prime] in
def LinesAt.pull {s : GK K} (T : LinesAt R (ℓ:=ℓ) ⟨P,l,h,hl⟩)
    (q : decomp w →* decomp l)
    (hs : ∀ g : decomp w, s * (q g).val = g.val * s) (hw : Above w P) :
    LinesAt R (ℓ:=ℓ) ⟨P,w,h,hw⟩ := by
  let S := R.comp (MulAut.conj s⁻¹).toMonoidHom
  have comm (g : decomp w) : S g.val = R (q g).val := by
    change R (s⁻¹ * g.val * (s⁻¹)⁻¹) = _
    rw [inv_inv,mul_assoc,← hs,inv_mul_cancel_left]
  let L : LinesAt S (ℓ:=ℓ) ⟨P,w,h,hw⟩ :=
    ⟨T.Fil,T.start,T.stop,T.decreasing,fun j g x hx ↦ by
      rw [comm]
      exact T.stable j (q g) x hx,T.dim,fun j ↦ (T.χ j).comp q,
      fun j g x hx ↦ by
        rw [comm]
        exact T.graded j (q g) x hx⟩
  refine L.move (X:=R s) ?_
  intro g
  change R s * R (s⁻¹ * g * (s⁻¹)⁻¹) * (R s)⁻¹ = R g
  rw [← map_inv,← map_mul,← map_mul,inv_inv,← mul_assoc,mul_inv_cancel_left,
      mul_inv_cancel_right]


end BUFM.PositiveBG.SinglePlace.OrdinaryGrading
end

end


-- OrdinaryUnitTests
section


/-! # The local ordinary flag can be tested on units -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Induction PlaceRing
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 360000
variable {K ι E : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι] [Field E]
    [CharZero E] {ℓ : ℕ} [Fact ℓ.Prime]
    {v : PointAt K ℓ} {R : GK K →* GL ι E} {Z : ReciprocitySystem.{u}} {i : ℤ_[ℓ] →+* E}

open scoped Classical
open Periods Periods.Weil Crystalline


open DirectArtin

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart
variable {P : Place K} {l w : RootIdeal K} {h : Primes.below P = ℓ}
    {hl : Above l P} {hw : Above w P}

def fieldAtPoint (P : DirectArtin.Family.{u}) (i : ℤ_[ℓ] →+* E) (R : GK K →* GL ι E) (v : PointAt K ℓ) : Prop :=
    letI := structureMap v
    letI := (coeff i).toAlgebra
    letI := (placeTopology v.v).top
    haveI : FiniteDimensional ℚ_[ℓ] (localField v) := finite v
    ∃ (F : LinesAt R v) (U : OpenSubgroup (panel v.v).Fˣ)
      (b : (localField v →ₐ[ℚ_[ℓ]] E) → Fin (Fintype.card ι) → ℤ)
      (ψ : Fin (Fintype.card ι) → ab v.w →* Eˣ),
      (∀ τ, StrictMono (b τ)) ∧
      (∀ j g, ψ j (proj v.w g) = F.χ j g) ∧
      ∀ j, ∀ x ∈ U, (ψ j ((P.atPlace v.v v.w v.above).recMap x)).val =
        ∏ τ : localField v →ₐ[ℚ_[ℓ]] E, τ x.val ^ (b τ j)

def unitsAtPoint (Z : ReciprocitySystem.{u}) (i : ℤ_[ℓ] →+* E) (R : GK K →* GL ι E) (v : PointAt K ℓ) : Prop :=
    letI := structureMap v
    letI := (coeff i).toAlgebra
    haveI : FiniteDimensional ℚ_[ℓ] (localField v) := finite v
    ∃ (F : LinesAt R v) (U : OpenSubgroup (O v.v)ˣ)
      (b : (localField v →ₐ[ℚ_[ℓ]] E) → Fin (Fintype.card ι) → ℤ),
      (∀ τ, StrictMono (b τ)) ∧
      ∀ j, ∀ x ∈ U, ∀ g : inertia v.w, (reciprocity v Z).δ g = x →
        (F.χ j (AtCoefficient.incl v.w g)).val =
          ∏ τ : localField v →ₐ[ℚ_[ℓ]] E, τ (unitImage v x).val ^ (b τ j)

variable {B : DirectArtin.Family.{u}}

theorem fieldAtPoint.units (h : fieldAtPoint B i R v) :
    unitsAtPoint B.inertiaSystem i R v := by
  letI := structureMap v
  letI := (coeff i).toAlgebra
  letI := (placeTopology v.v).top
  haveI : FiniteDimensional ℚ_[ℓ] (localField v) := finite v
  obtain ⟨F,U,b,ψ,hb,hψ,hu⟩ := h
  refine ⟨F,OpenSubgroup.comap (toField v.v) (openUnits v.v).continuous U,b,hb,?_⟩
  intro j x hx g hg
  let A := B.atPlace v.v v.w v.above
  have he : proj v.w (AtCoefficient.incl v.w g) = A.recMap (toField v.v x) :=
    (A.allRepresentatives v.above x _).mpr ⟨g,hg,rfl⟩
  rw [← hψ,he]
  exact hu j (toField v.v x) hx

theorem unitsAtPoint.field (h : unitsAtPoint B.inertiaSystem i R v) :
    fieldAtPoint B i R v := by
  letI := structureMap v
  letI := (coeff i).toAlgebra
  letI := (placeTopology v.v).top
  haveI : FiniteDimensional ℚ_[ℓ] (localField v) := finite v
  obtain ⟨F,U,b,hb,he⟩ := h
  let m (j : Fin (Fintype.card ι)) (x : (panel v.v).Fˣ) :=
    ∏ τ : localField v →ₐ[ℚ_[ℓ]] E, τ x.val ^ (b τ j)
  have h₁ (j) : m j 1 = 1 := by simp [m]
  have u (j) := (B.atPlace v.v v.w v.above).factorCharacter v.above (F.χ j)
    U (m j) (h₁ j) (he j)
  choose ψ hψ hm using u
  exact ⟨F,atUnits v.v U,b,ψ,hb,hψ,hm⟩


end BUFM.PositiveBG.SinglePlace.OrdinaryGrading
end

end


-- ProlongingSymbols
section


/-! # Compatibility with reciprocity under the chart change -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Induction PlaceRing
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 360000
variable {K ι E : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι] [Field E]
    [CharZero E] {ℓ : ℕ} [Fact ℓ.Prime]
    {v : PointAt K ℓ} {R : GK K →* GL ι E} {Z : ReciprocitySystem.{u}} {i : ℤ_[ℓ] →+* E}

open scoped Classical
open Periods Periods.Weil Crystalline


open DirectArtin

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart
variable {P : Place K} {l w : RootIdeal K} {h : Primes.below P = ℓ}
    {hl : Above l P} {hw : Above w P}

def returnDecomp (hl : Above l P) (hw : Above w P) :
    decomp w →* decomp l :=
  ((chart_exists hl).some.onto hl).toMulEquiv.toMonoidHom.comp
    ((chart_exists hw).some.onto hw).symm.toMulEquiv.toMonoidHom

def returnSymbol (hl : Above l P) (hw : Above w P) :
    ab w →* ab l :=
  (abEquiv ((chart_exists hl).some.onto hl)).toMulEquiv.toMonoidHom.comp
    (abEquiv ((chart_exists hw).some.onto hw)).symm.toMulEquiv.toMonoidHom

theorem returnDecomp.conjugate (hl : Above l P) (hw : Above w P) :
    ∃ s : GK K, ∀ g : decomp w, s * (returnDecomp hl hw g).val = g.val * s := by
  let C := (chart_exists hl).some
  let C' := (chart_exists hw).some
  obtain ⟨s,hs⟩ := C.conjugating C'
  refine ⟨s,fun g ↦ ?_⟩
  obtain ⟨x,rfl⟩ := (C'.onto hw).surjective g
  change s * (C.onto hl ((C'.onto hw).symm (C'.onto hw x))).val = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  exact hs x

theorem returnSymbol.project (hl : Above l P) (hw : Above w P) (g : decomp w) :
    returnSymbol hl hw (proj w g) = proj l (returnDecomp hl hw g) := rfl

theorem returnSymbol.artin (Q : LocalSymbols.{u}) (hl : Above l P) (hw : Above w P)
    (x : (panel P).Fˣ) :
    returnSymbol hl hw ((Q.family.atPlace P w hw).recMap x) =
      (Q.family.atPlace P l hl).recMap x := by
  let e := abEquiv ((chart_exists hl).some.onto hl)
  let b := abEquiv ((chart_exists hw).some.onto hw)
  exact congrArg e (b.symm_apply_apply ((Q.localMap (O P)).art x))

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading
end

end


-- ChosenOrdinaryFlag
section



/-! # Moving one labelled ordinary flag over each prime -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Induction PlaceRing
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 360000
variable {K ι E : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι] [Field E]
    [CharZero E] {ℓ : ℕ} [Fact ℓ.Prime]
    {v : PointAt K ℓ} {R : GK K →* GL ι E} {Z : ReciprocitySystem.{u}} {i : ℤ_[ℓ] →+* E}

open scoped Classical
open Periods Periods.Weil Crystalline


open DirectArtin

open NormSymbol AlgebraicUnits AlgebraicUnits.Chart
variable {P : Place K} {l w : RootIdeal K} {h : Primes.below P = ℓ}
    {hl : Above l P} {hw : Above w P}

variable {Q : LocalSymbols.{u}}

theorem fieldAtPoint.transport (T : fieldAtPoint Q.family i R ⟨P,l,h,hl⟩) (hw : Above w P) :
    fieldAtPoint Q.family i R ⟨P,w,h,hw⟩ := by
  obtain ⟨F,U,b,ψ,hb,hψ,hU⟩ := T
  obtain ⟨s,hs⟩ := returnDecomp.conjugate hl hw
  refine ⟨F.pull (returnDecomp hl hw) hs hw,U,b,fun j ↦ (ψ j).comp (returnSymbol hl hw),hb,?_,?_⟩
  · intro j g
    exact hψ j (returnDecomp hl hw g)
  intro j x hx
  rw [MonoidHom.comp_apply,returnSymbol.artin]
  exact hU j x hx

def oneOrdinaryFlag (Q : LocalSymbols.{u}) (i : ℤ_[ℓ] →+* E) (R : GK K →* GL ι E) : Prop :=
  ∀ (P : Place K) (h : Primes.below P = ℓ), ∃ (w : RootIdeal K) (hw : Above w P),
    unitsAtPoint Q.family.inertiaSystem i R ⟨P,w,h,hw⟩

theorem oneOrdinaryFlag_iff :
    oneOrdinaryFlag Q i R ↔ OnField Q.family i R := by
  constructor
  · intro a v
    rcases v with ⟨P,l,h,hl⟩
    obtain ⟨w,hw,b⟩ := a P h
    exact (unitsAtPoint.field (B:=Q.family) b).transport hl
  intro a P h
  obtain ⟨w,hw⟩ := prime_above P
  exact ⟨w,hw,fieldAtPoint.units (B:=Q.family) (v:=⟨P,w,h,hw⟩) (a _)⟩

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading
end

end


-- JrRecLabuteWord
section



/-! # Labute's ordered relation and arbitrary handle sets -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.Labute
open Ordinary Primes Module
open AtCoefficient.Demushkin AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 290000

variable {X G H : Type u} [Group G] [Fintype H]

abbrev Block (n : ℕ) : Type u := ULift.{u} (Fin n)

/-- One initial pair followed by n ordered pairs. The commutator in
Ordinary.Relation is x⁻¹ y⁻¹ x y. -/
def ordered (n q : ℕ) : Relation (Letters (Block.{u} n)) :=
  ⟨(none,false),q,((none,false),(none,true)) ::
    (List.ofFn (fun i : Fin n ↦ (ULift.up i : Block n))).map handle⟩

abbrev listing (H : Type u) [Fintype H] := (Finset.univ : Finset H).toList

def order (H : Type u) [Fintype H] : Block (listing H).length ≃ H :=
  Equiv.ofBijective (fun i ↦ (listing H).get i.down)
    ((Fintype.bijective_iff_surjective_and_card _).mpr (by
      constructor
      · intro x
        obtain ⟨i,hi⟩ := List.mem_iff_get.mp (show x ∈ listing H by simp [listing])
        exact ⟨ULift.up i,hi⟩
      · simp [listing,Block]))

def relabel (H : Type u) [Fintype H] : Letters (Block (listing H).length) ≃ Letters H :=
  Equiv.prodCongr (Equiv.optionCongr (order H)) (Equiv.refl Bool)

theorem relabel_word (q : ℕ) (x : Letters H → G) :
    (ordered (listing H).length q).word (x ∘ relabel H) = (relation H q).word x := by
  let L := List.ofFn (fun i : Fin (listing H).length ↦ (ULift.up i : Block (listing H).length))
  have hL : L.map (order H) = listing H := by
    unfold L
    rw [List.map_ofFn]
    exact List.ofFn_get (listing H)
  have h (s : List (Block (listing H).length)) :
      Relation.handles (x ∘ relabel H) (s.map handle) =
        Relation.handles x ((s.map (order H)).map handle) := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,Relation.handles,Relation.handles,ih]
      rfl
  have he := h L
  rw [hL] at he
  unfold Relation.word
  change x (none,false) ^ q * (Relation.bracket (x (none,false)) (x (none,true)) *
    Relation.handles (x ∘ relabel H) (L.map handle)) = _
  rw [he]
  rfl

variable [TopologicalSpace G]

theorem reindex {p q : ℕ} (H : Type u) [Fintype H] {x : Letters (Block (listing H).length) → G}
    (h : Presented p (ordered (listing H).length q) x) :
    Presented p (relation H q) (x ∘ (relabel H).symm) := by
  have h₀ : (x ∘ (relabel H).symm) ∘ relabel H = x := by
    funext i
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
  constructor
  · unfold Marked.Generates
    rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
    exact h.dense
  · rw [←relabel_word,h₀,h.rel]
  · intro T _ _ hp y hy
    obtain ⟨f,hf,he⟩ := h.lift hp (y ∘ relabel H) ((relabel_word q y).trans hy)
    refine ⟨f,hf,?_⟩
    intro i
    exact (he ((relabel H).symm i)).trans (congrArg y ((relabel H).apply_symm_apply i))

end BUFM.PositiveBG.Journal.Labute
end

#print axioms BUFM.PositiveBG.Journal.Labute.reindex

end


-- JrRecLabute
section


/-! # From Labute's one-relator pro-p quotient to the universal finite tests -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.Labute
open Ordinary Primes Module
open AtCoefficient.Demushkin AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 290000

variable {I G U : Type u} [Group G] [Group U] [TopologicalSpace G] [TopologicalSpace U]
    [IsTopologicalGroup U] {p : ℕ} {r : Relation I} {x : I → U}

/-- The defining property of a free basis, restricted to finite p-groups. -/
def Free (p : ℕ) (x : I → U) : Prop :=
  Marked.Generates x ∧
  ∀ (T : Type u) [Group T] [Finite T], IsPGroup p T →
    ∀ y : I → T, ∃ f : U →* T, IsLocallyConstant f ∧ ∀ i, f (x i) = y i

theorem quotient (hx : Free p x) (π : U →* G) (hq : Topology.IsQuotientMap π)
    (hk : π.ker = (Subgroup.normalClosure {r.word x}).topologicalClosure) :
    Presented p r (π ∘ x) := by
  constructor
  · have hd : Dense (π '' (Subgroup.closure (Set.range x) : Set U)) :=
      hq.surjective.denseRange.dense_image hq.continuous hx.1
    change Dense (↑((Subgroup.closure (Set.range x)).map π) : Set G) at hd
    rw [MonoidHom.map_closure,←Set.range_comp] at hd
    exact hd
  · rw [←r.word_map,←MonoidHom.mem_ker,hk]
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_singleton _))
  · intro T _ _ ht y hy
    obtain ⟨f,hf,he⟩ := hx.2 T ht y
    have hl : π.ker ≤ f.ker := by
      rw [hk]
      apply Subgroup.topologicalClosure_minimal _ _ (hf.isClosed_fiber 1)
      apply Subgroup.normalClosure_le_normal
      rw [Set.singleton_subset_iff,SetLike.mem_coe,MonoidHom.mem_ker,r.word_map,
        show f ∘ x = y from funext he,hy]
    let a := MonoidHom.liftOfSurjective π hq.surjective ⟨f,hl⟩
    have ha : a.comp π = f := congrArg Subtype.val
      ((MonoidHom.liftOfSurjective π hq.surjective).symm_apply_apply ⟨f,hl⟩)
    refine ⟨a,?_,fun i ↦ (DFunLike.congr_fun ha (x i)).trans (he i)⟩
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro t
    apply hq.isOpen_preimage.mp
    change IsOpen (a.comp π ⁻¹' {t})
    rw [ha]
    exact hf.isOpen_fiber t

/-- Labute, Canadian Journal of Mathematics 19 (1967), Theorem 7,
the case of a nontrivial primary root group of order different from two.
The quotient is taken by the closed normal subgroup of the one relation. -/
def TheoremSeven.{a} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type a) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F],
    (∃ z : F, IsPrimitiveRoot z p) → ∀ m : ℕ, (∃ z : F, IsPrimitiveRoot z (p^m)) →
    (∀ n, (∃ z : F, IsPrimitiveRoot z (p^n)) → n ≤ m) → p^m ≠ 2 →
    ∀ n, n * 2 = finrank ℚ_[p] F →
      ∃ (U : Type a) (_ : Group U) (_ : TopologicalSpace U) (_ : IsTopologicalGroup U)
        (x : Letters (Block.{a} n) → U) (π : U →* Q p (GK F)),
        Free p x ∧ Topology.IsQuotientMap π ∧
        π.ker = (Subgroup.normalClosure {(ordered n (p^m)).word x}).topologicalClosure

theorem localPresentation (h : TheoremSeven.{u}) : LocalPresentation.{u} := by
  intro p _ F _ _ _ hp m hm hmax h₂ H _ hH
  have hdim : (listing H).length * 2 = finrank ℚ_[p] F := by
    simpa only [listing,Finset.length_toList,Finset.card_univ] using hH
  obtain ⟨U,g,t,hu,x,π,hx,hq,hk⟩ := h p F hp m hm hmax h₂ _ hdim
  exact ⟨_,reindex H (q:=p^m) (quotient (r:=ordered _ _) hx π hq hk)⟩

end BUFM.PositiveBG.Journal.Labute
end

#print axioms BUFM.PositiveBG.Journal.Labute.localPresentation

end
