import CofinalTransfer
import CoreBatch19322
import Mathlib.RingTheory.Ideal.Norm.RelNorm


-- CofinalSatake
section



/-! Propagation of compatible Frobenius systems to a further field. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

/-- A property of later CM fields with the two compatible embeddings. -/
abbrev GoalOver (N : Type u) [Field N] [NumberField N] :=
  ∀ {F K : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra N K], FieldView F K → FieldView N K → Prop

inductive BeyondCM (Q : FieldView L N) (B : AlgebraicField L)
    [Algebra L A] (Y : FieldView L A) (P : GoalOver N) : Prop
  | over {F K : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
      [Algebra A F] [Algebra L F] [IsScalarTower L A F]
      [Algebra F K] [Algebra N K] (W : FieldView A F)
      (T : FieldView F K) (Z : FieldView N K)
      (cm : CM T)
      (avoid : (Y.tower W).subfield.fieldRange ⊓ B = ⊥)
      (square : ∀ g, Q.emb (Z.emb g) = (Y.tower W).emb (T.emb g))
      (later : P T Z)

def Next (Q : FieldView L N) (P : GoalOver N) : Prop :=
  ∀ (B : AlgebraicField L), FiniteDimensional L B → IsGalois L B →
    ∃ (D : AlgebraicField L) (_ : FiniteDimensional L D) (_ : IsGalois L D),
      ∀ (A : Type u) [Field A] [NumberField A] [Algebra L A] (Y : FieldView L A),
        RealBase A → Y.subfield.fieldRange ⊓ D = ⊥ → BeyondCM Q B Y P

theorem Next.map {P P' : GoalOver N} (h : Next Q P)
    (h' : ∀ {F K : Type u} [Field F] [NumberField F] [Field K] [NumberField K]
       [Algebra F K] [Algebra N K] (T : FieldView F K) (Z : FieldView N K),
       CM T → P T Z → P' T Z) : Next Q P' := by
  intro B hf hg
  obtain ⟨D,hd,hn,hD⟩ := h B hf hg
  refine ⟨D,hd,hn,?_⟩
  intro A _ _ _ Y hr hy
  cases hD A Y hr hy with
  | over W T Z hc ha hs t => exact .over W T Z hc ha hs (h' T Z hc t)

def Ready (Ψ : Packets.{u}) : Prop :=
  ∀ A₀ : Spectra.{u}, FurtherTransfer (Ψ.spectrum (Ψ.projections A₀))

theorem Ready.apply (Ψ : Packets.{u}) (h : Ready Ψ) (A₀ : Spectra.{u}) :
    FurtherTransfer (Ψ.spectrum (Ψ.projections A₀)) := h A₀

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open Primes.Marking.Ambient.Projection
variable {S : Satake.Catalogue.{u}} {D : DefiniteCatalogue.{u}}
abbrev Arith := BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}

def WeakContinuation (S : Satake.Catalogue.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] {n : ℕ} (Q : FieldView L N) (R : Data N n), CM Q → S.polarized Q R →
    Next Q (fun {_ _} _ _ _ _ _ _ T _ ↦ ∃ U, S.polarized T U ∧ R.transfer U)

structure Operations (S : Satake.Catalogue.{u}) : Prop where
  twist : ∀ {N L : Type u} [Field N] [Field L] [NumberField N] [NumberField L] [Algebra L N]
    {n : ℕ} (Q : FieldView L N) (R : Data N n) (χ : GK N →* ℂˣ),
    S.polarized Q R → IsLocallyConstant χ →
    ∃ U, S.polarized Q U ∧ Data.Twist R U χ
  emptyReal : ∀ {N : Type u} [Field N] [NumberField N] {n : ℕ} (R : Data N n), S.real R → False
  later : ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] {n : ℕ} (Q : FieldView L N) (R : Data N n), CM Q → S.polarized Q R →
    Next Q (fun {_ _} _ _ _ _ _ _ T Z ↦ ∃ U, S.polarized T U ∧ Data.Restriction Z R U)
  primes : ∀ (N : Type u) [Field N] [NumberField N], TransitivePrimes N

theorem twists (S : Satake.Catalogue.{u}) (h : Operations S) : S.allForms.finiteTwist := by
  rintro N L _ _ _ _ _ n p _ Q P χ ⟨R,hr,hp,rfl⟩ hc
  obtain ⟨T,ht,hT⟩ := h.twist Q R χ hr hc
  exact ⟨R.positive,T.packet,R.good,T.good,⟨T,ht,hT.level hp,rfl⟩,R.presents,T.presents,hT.good⟩

theorem quadratic (S : Satake.Catalogue.{u}) (h : Operations S) (_ : S.DualityLaws) :
    S.allForms.quadratic S.cmForms := by
  rintro N K _ _ _ _ _ p _ n Z P _ _ ⟨R,hr,_⟩
  exact (h.emptyReal R hr).elim

theorem supports (S : Satake.Catalogue.{u}) (h : Operations S) (j : S.DualityLaws) :
    Ready S.cmForms := by
  intro A₀ p hp L N _ _ _ _ _ ι _ _ _ V _ Q κ r θ hq _ ha
  obtain ⟨_,c,_,⟨R,hr,hd,hs,rfl⟩,ht,rfl⟩ := S.cmForms.lift A₀ Q κ _ hq ha
  intro B hf hg H
  obtain ⟨D,hD,hG,hA⟩ := h.later Q R hq hr B hf hg
  obtain ⟨U,hU,hker⟩ := R.finitePart.uniform (h.primes N) H
  refine ⟨D,hD,hG,U,hU,?_⟩
  intro A _ _ _ Y hy hl
  cases hA A Y hy hl with
  | over W T Z hc hv he hu =>
    obtain ⟨P,hP,hp'⟩ := hu
    obtain ⟨s,hs'⟩ := cm_involution hq.real hq.imaginary hq.degree
    obtain ⟨t,ht'⟩ := cm_involution hc.real hc.imaginary hc.degree
    have hf' := Data.change_dual hs' ht' ((j.test Q R s hq hs' hr).mp hd) hp'.good
    have hcd := (j.test T P t hc ht' hP).mpr hf'
    exact .over W T Z hc.real hc.degree hv he P.finitePart
      ⟨c,P.packet,⟨P,hP,hcd,hp'.level hs,rfl⟩,ht.restrict hp'.strong,rfl⟩
      (fun g hg ↦ hp'.strong.kernel g (hker _ hg))

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open Primes.Marking.Ambient.Projection
variable {S : Satake.Catalogue.{u}} {D : DefiniteCatalogue.{u}}

structure Weak (S : Satake.Catalogue.{u}) : Prop where
  twist : ∀ {N L : Type u} [Field N] [Field L] [NumberField N] [NumberField L] [Algebra L N]
    {n : ℕ} (Q : FieldView L N) (R : Data N n) (χ : GK N →* ℂˣ),
    S.polarized Q R → IsLocallyConstant χ →
    ∃ U, S.polarized Q U ∧ FromGood.TwistGood R U χ
  emptyReal : ∀ {N : Type u} [Field N] [NumberField N] {n : ℕ} (R : Data N n), S.real R → False
  later : WeakContinuation S

theorem Weak.strong (i : Weak S) (h : Families S D)
    (E : Arith.{u}) (C : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F) :
    Operations S where
  twist := by
    intro N L _ _ _ _ _ n Q R χ hR hχ
    obtain ⟨ι,_,_,rfl⟩ := Satake.Catalogue.index_type.{u} n
    obtain ⟨U,hU,hg⟩ := i.twist Q R χ hR hχ
    exact ⟨U,hU,BUFM.FrameFull.BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.Common.FromGood.twist
      (ι:=ι) E (C N) (FromGood.at_cm h hR) (FromGood.at_cm h hU) hχ hg⟩
  emptyReal := i.emptyReal
  later := by
    intro L N _ _ _ _ _ n Q R hQ hR
    obtain ⟨ι,_,_,rfl⟩ := Satake.Catalogue.index_type.{u} n
    apply (i.later Q R hQ hR).map
    rintro F K _ _ _ _ _ _ T Z _ ⟨U,hU,hg⟩
    exact ⟨U,hU,FromGood.cofinal_restriction (ι:=ι) E (C K) Z
      (FromGood.at_cm h hR) (FromGood.at_cm h hU) hg⟩
  primes := E.fields.conjugate

end AfterPotential
end BUFM.PositiveBG
end



end


-- CofinalPrimes
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/-! Degree-one Frobenius density, with prime absolute norm. -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u v
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

open Rankin

open BUFM.PositiveBG.PrimeSums
namespace DegreeOne
open Primes.IntegralLevels
open scoped NumberField
open IntermediateField


open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NormClasses NormClasses.Fundamental CyclicBound
open Analytic
def primePlaces (E : Primes.IntegralLevels.Layer K) [FiniteDimensional K E] [IsGalois K E]
    (σ : E ≃ₐ[K] E) : Set (Place K) :=
  {v | v ∈ primesFor E σ ∧ (Primes.norm v).Prime}

def PrimeDegree (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ (E : Primes.IntegralLevels.Layer K) [FiniteDimensional K E] [IsGalois K E]
    (σ : E ≃ₐ[K] E), (primePlaces E σ).Infinite

theorem prime_descent {A : LocalSymbols.{u}} (d : EveryField.{u})
    (ha : ∀ F : Type u, ∀ [Field F] [NumberField F], NormClasses.ClassNormLaw A F)
    {E : Primes.IntegralLevels.Layer K} [FiniteDimensional K E] [IsGalois K E]
    (σ : E ≃ₐ[K] E) (M : IntermediateField K E) [IsCyclic (E ≃ₐ[M] E)]
    (τ : E ≃ₐ[M] E) (ht : ∀ x : E, τ x = σ x) :
    (primePlaces E σ).Infinite := by
  intro hn
  haveI := NumberField.of_module_finite K E
  haveI := NumberField.of_module_finite K M
  have hp : ∀ᶠ v : Place M in Filter.cofinite, Reduction.below K v ∉ primePlaces E σ := by
    exact Filter.eventually_cofinite.mpr
      (by simpa using (Reduction.above_finite (L:=M) hn))
  obtain ⟨v,hv,hp',Q,hQ,he,h⟩ := cyclic_arithmetic d (ha M) τ _ hp
  apply hv
  refine ⟨?_,?_⟩
  · refine ⟨Q,hQ,?_,fun x ↦ ?_⟩
    · change Q.comap (algebraMap (𝓞 K) (𝓞 E)) =
        v.val.comap (algebraMap (𝓞 K) (𝓞 M))
      rw [← he,IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 M) (𝓞 E)]
      rfl
    · rw [prime_down K v hp']
      apply h
      rw [ht]
      exact algebraMap_galRestrict_apply (𝓞 K) σ x
  · rw [prime_down K v hp']
    exact hp'

theorem prime_infinite {A : LocalSymbols.{u}} (d : EveryField.{u})
    (ha : ∀ F : Type u, ∀ [Field F] [NumberField F], NormClasses.ClassNormLaw A F)
    (K : Type u) [Field K] [NumberField K] : PrimeDegree K := by
  intro E _ _ σ
  let M := fixedField (Subgroup.zpowers σ)
  have he : M.fixingSubgroup = Subgroup.zpowers σ :=
    fixingSubgroup_fixedField (Subgroup.zpowers σ)
  haveI : IsCyclic M.fixingSubgroup := 
    M.fixingSubgroup.isCyclic_iff_exists_zpowers_eq_top.mpr ⟨σ,he.symm⟩
  haveI : IsCyclic (E ≃ₐ[M] E) :=
    isCyclic_of_surjective M.fixingSubgroupEquiv M.fixingSubgroupEquiv.surjective
  have hmem : σ ∈ M.fixingSubgroup := he.symm ▸ Subgroup.mem_zpowers σ
  exact prime_descent d ha σ M (M.fixingSubgroupEquiv ⟨σ,hmem⟩) (fun _ ↦ rfl)


theorem prime_degree (K : Type u) [Field K] [NumberField K] : PrimeDegree K :=
  let d := Single.normalizedSymbols.complete.every
  prime_infinite d (NormClasses.FiniteArtin.toGlobal d (CyclicBound.global_transfer d)) K

end DegreeOne
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open Primes IntegralLevels Marked
open Published.CuspidalModel.Adelic.CyclicForms.Journal.DegreeOne

/-- It suffices to compare traces where the absolute norm is prime. -/
theorem degree_one_density {E : Type u} [TopologicalSpace E] [T2Space E]
    {f g : GK K → E} (hf : Continuous f) (hg : Continuous g)
    {A : Set (Place K)} (ha : A.Finite)
    (h : ∀ z : Frobenius K, z.v ∉ A → (Primes.norm z.v).Prime → f z.φ⁻¹ = g z.φ⁻¹)
    (x : GK K) : f x = g x := by
  by_contra hx
  haveI := Reduction.compact_galois (K := K)
  haveI : TotallyDisconnectedSpace (GK K) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  let O := {y : GK K | f y = g y}ᶜ
  have ho : IsOpen O := (isClosed_eq hf hg).isOpen_compl
  obtain ⟨N,hN⟩ := separates (ho.preimage continuous_inv) (x := x⁻¹)
    (show (x⁻¹)⁻¹ ∈ O by rw [inv_inv]; exact hx)
  let q := QuotientGroup.mk' N.toSubgroup
  have hq : IsLocallyConstant q := lc_quot N.toOpenSubgroup.isOpen'
  obtain ⟨F,T,hF,hG,hT,hd⟩ := extension_for_quotient hq
  have hinf := prime_degree K F (AlgEquiv.restrictNormalHom F x⁻¹)
  obtain ⟨v,hv,ha'⟩ := Set.not_subset.mp
    (show ¬ _ ⊆ _ from fun h₀ ↦ hinf ((ha.union hT).subset h₀))
  obtain ⟨z,hz,he⟩ := lift_congruence (hd v (fun e ↦ ha' (.inr e))) hv.1
  exact hN z.φ he (h z (hz.symm ▸ (fun e ↦ ha' (.inl e))) (hz.symm ▸ hv.2))

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open Published.CuspidalModel.Adelic.CyclicForms.Journal.DegreeOne
open Cuspidal.LocalWD
variable [Algebra N K]

def TraceOne (R : Data N n) (U : Data K n) : Prop :=
  AtGood fun z : Frobenius K ↦ (Primes.norm z.v).Prime →
    (U.good z.v).val.trace = (R.good (Reduction.below N z.v)).val.trace

theorem degree_eq {v : Place K} (hv : (Primes.norm v).Prime)
    {d : ℕ} (hd : Primes.norm v = Primes.norm (Reduction.below N v) ^ d) : d = 1 := by
  exact (residuePower_eq hd).symm.trans (residuePower_eq (N:=N) (v:=v)
    (d:=1) (by rw [prime_down N v hv,pow_one]))

set_option maxHeartbeats 5000000 in
/-- A trace identity at degree one determines the Satake transfer at every
residue degree, without any Galois assumption on the field extension. -/
theorem TraceOne.transfer [LinearOrder ι] {R : Data N (Fintype.card ι)}
    {U : Data K (Fintype.card ι)} (E : Arith.{u}) (Z : FieldView N K)
    (a : FromGood.AttachedAll R) (b : FromGood.AttachedAll U)
    (h : TraceOne R U) : R.transfer U := by
  obtain ⟨p,hp,_,V,hV⟩ := BaseChange.auxiliary.{u} 1
  haveI := hp
  haveI := hV
  obtain ⟨c⟩ := Coefficient.comparison_exists V.D
  obtain ⟨W,ha⟩ := a
  obtain ⟨W',hb⟩ := b
  obtain ⟨t,ht⟩ := ha V c
  obtain ⟨r,hr⟩ := hb V c
  letI := Valued.mk' c.A.valuation
  obtain ⟨D,hD,hG⟩ :=
    BUFM.FrameFull.BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.Common.FromGood.traces E ht
  obtain ⟨S,hS,hF⟩ :=
    BUFM.FrameFull.BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.Common.FromGood.traces E hr
  obtain ⟨B,hB,hb⟩ := h
  have eq : ∀ g, (r g).val.trace = ((t.comp Z.emb) g).val.trace := by
    refine degree_one_density (f:=fun g ↦ (r g).val.trace)
      (g:=fun g ↦ ((t.comp Z.emb) g).val.trace) hr.continuous.matrix_trace
      (ht.continuous.matrix_trace.comp Z.continuous)
      (((above_finite (L:=K) hD).union hS).union hB) ?_
    intro z hz hn
    obtain ⟨f,d,_,hf,he,hdown⟩ := RelativeFrobenius.downstairs Z z
    obtain ⟨hu,hg⟩ := hG f (by rw [hf]; exact fun hx ↦ hz (.inl (.inl hx)))
    rw [hf] at he
    have hm := degree_eq hn he
    have hk := (hF z (fun hx ↦ hz (.inl (.inr hx)))).2 1
    rw [pow_one,pow_one] at hk
    dsimp only
    rw [hk,hdown t hu,hg,hm,pow_one,hf,hb z (fun e ↦ hz (.inr e)) hn]
  refine ⟨_,(above_finite (L:=K) hD).union hS,?_⟩
  intro v hv d _ hd
  let z := Cuspidal.LocalWD.reference v
  obtain ⟨f,k,_,hf,he,hdown⟩ := RelativeFrobenius.downstairs Z z
  change f.v = Reduction.below N v at hf
  obtain ⟨hu,hg⟩ := hG f (by rw [hf]; exact fun hx ↦ hv (.inl hx))
  rw [hf] at he
  have hk : k = d := (residuePower_eq he).symm.trans (residuePower_eq hd)
  haveI : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0,R.positive⟩⟩
  apply TracePairing.charpoly
  intro m _
  apply c.j.injective
  change c.j ((U.good z.v).val ^ m).trace = _
  rw [← (hF z (fun hx ↦ hv (.inr hx))).2 m,eq,map_pow,hdown t hu,
    ← map_pow,← pow_mul,hg,hk,hf,pow_mul]

end AfterPotential
end BUFM.PositiveBG
end



end


-- CofinalNorm
section



/-! Restriction of algebraic characters via the relative norm of fractional ideals. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open NumberField Dwork.Hecke
open scoped nonZeroDivisors
namespace Relative
variable [Algebra N K] {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

abbrev normI (N : Type u) [Field N] [NumberField N] [Algebra N K] :
    Ideal (𝓞 K) →*₀ Ideal (𝓞 N) :=
  Ideal.relNorm (𝓞 N)

theorem element (x : 𝓞 K) :
    Algebra.intNorm (𝓞 N) (𝓞 K) x = RingOfIntegers.norm N x := by
  apply RingOfIntegers.ext_iff.mpr
  exact Algebra.algebraMap_intNorm (K:=N) (L:=K) x

theorem transitive (x : 𝓞 K) :
    Algebra.norm ℤ (Algebra.intNorm (𝓞 N) (𝓞 K) x) = Algebra.norm ℤ x := by
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int, Algebra.coe_norm_int,element,RingOfIntegers.coe_norm,Algebra.norm_norm]

theorem size (I : Ideal (𝓞 K)) : Ideal.absNorm (normI N I) = Ideal.absNorm I := by
  by_cases hi : I = 0
  · simp [hi]
  let m := classNumber K
  have hm : m ≠ 0 := Fintype.card_ne_zero
  let J : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩
  have hc : (ClassGroup.mk0 J) ^ m = 1 := pow_card_eq_one
  rw [← map_pow] at hc
  haveI : Submodule.IsPrincipal (I^m) :=
    (ClassGroup.mk0_eq_one_iff (J^m).prop).mp hc
  apply (Nat.pow_left_inj hm).mp
  rw [← map_pow,← map_pow,← map_pow,← Ideal.span_singleton_generator (I^m)]
  rw [normI,Ideal.relNorm_singleton,Ideal.absNorm_span_singleton,
    Ideal.absNorm_span_singleton,transitive]

end Relative

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open NumberField Dwork.Hecke
open scoped nonZeroDivisors
namespace Relative
variable [Algebra N K] {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

open Published.CuspidalModel.Adelic.CyclicForms.Journal.DegreeOne

theorem at_prime (N : Type u) [Field N] [NumberField N] [Algebra N K]
    (w : Place K) (hw : (Primes.norm w).Prime) :
    normI N w.val = (Reduction.below N w).val := by
  let v := Reduction.below N w
  let J : Ideal (𝓞 N) := v.val
  change normI N w.val = J
  have he : Ideal.absNorm (normI N w.val) = Ideal.absNorm J := by
    rw [size]
    exact (prime_down N w hw).symm
  have hm : J.IsMaximal :=
    (show J.IsPrime from v.prop.1).isMaximal v.prop.2
  have hne : normI N w.val ≠ ⊤ := by
    intro hy
    exact norm_ne_one v (he.symm.trans (Ideal.absNorm_eq_one_iff.mpr hy))
  obtain ⟨P,hP,h⟩ := Ideal.exists_le_maximal _ hne
  have hv : J ≤ P := by
    intro x hx
    apply hP.isPrime.mem_of_pow_mem (finrank N K)
    rw [← RingOfIntegers.norm_algebraMap (K:=N) (L:=K),← element]
    apply h
    exact Ideal.intNorm_mem_spanNorm (𝓞 N) (S:=𝓞 K) (I:=(w.val : Ideal (𝓞 K))) (x:=algebraMap (𝓞 N) (𝓞 K) x) hx
  have h' : normI N w.val ≤ J := by rw [hm.eq_of_le hP.ne_top hv]; exact h
  obtain ⟨I,hi⟩ := Ideal.dvd_iff_le.mpr h'
  have h1 : Ideal.absNorm I = 1 := by
    apply Nat.mul_left_cancel (show 0 < Ideal.absNorm J from
      Nat.zero_lt_of_lt (positive_norm v))
    rw [← map_mul,← hi,he,mul_one]
  rw [hi,Ideal.absNorm_eq_one_iff.mp h1,Ideal.mul_top]

end Relative

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open NumberField Dwork.Hecke
open scoped nonZeroDivisors
namespace Relative
variable [Algebra N K] {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

open FractionalIdeal
abbrev Positive (K : Type u) [Field K] [NumberField K] := (Ideal (𝓞 K))⁰

def integral (K : Type u) [Field K] [NumberField K] :
    Positive K →* Ideals K where
  toFun I := Units.mk0 (↑I.val : FractionalIdeal (𝓞 K)⁰ K)
    (coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero I.prop))
  map_one' := by
    apply Units.ext
    change ((↑(1 : Ideal (𝓞 K))) : FractionalIdeal (𝓞 K)⁰ K) = 1
    rw [Ideal.one_eq_top,coeIdeal_top]
  map_mul' I J := Units.ext (coeIdeal_mul I.val J.val)

theorem embedding : Function.Injective (integral K) := by
  intro I J e
  exact Subtype.ext (coeIdeal_injective (K:=K) (congrArg Units.val e))

theorem fractions (I : Ideals K) : ∃ a b : Positive K, I = integral K a / integral K b := by
  obtain ⟨x,J,hx,he⟩ := exists_eq_spanSingleton_mul I.val
  have hJ : J ≠ 0 := by
    intro hh
    apply I.ne_zero
    rw [he,hh,show (0 : Ideal (𝓞 K)) = ⊥ from rfl,coeIdeal_bot,mul_zero]
  have hv : Ideal.span ({x} : Set (𝓞 K)) ≠ 0 := by simpa [Ideal.zero_eq_bot] using hx
  refine ⟨⟨J,mem_nonZeroDivisors_of_ne_zero hJ⟩,
    ⟨Ideal.span {x},mem_nonZeroDivisors_of_ne_zero hv⟩,Units.ext ?_⟩
  rw [Units.val_div_eq_div_val]
  change I.val = (↑J : FractionalIdeal (𝓞 K)⁰ K) / ↑(Ideal.span {x})
  rw [div_eq_mul_inv,coeIdeal_span_singleton,spanSingleton_inv,mul_comm]
  exact he

def normPos (N : Type u) [Field N] [NumberField N] [Algebra N K] :
    Positive K →* Positive N where
  toFun I := ⟨normI N I.val,mem_nonZeroDivisors_of_ne_zero
    (fun h ↦ nonZeroDivisors.ne_zero I.prop (Ideal.relNorm_eq_bot_iff.mp h))⟩
  map_one' := Subtype.ext (map_one (normI N))
  map_mul' I J := Subtype.ext (map_mul (normI N) I.val J.val)

end Relative

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open NumberField Dwork.Hecke
open scoped nonZeroDivisors
namespace Relative
variable [Algebra N K] {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

theorem lift_norm (N : Type u) [Field N] [NumberField N] [Algebra N K] :
    ∃ f : Ideals K →* Ideals N, ∀ a : Positive K, f (integral K a) = integral N (normPos N a) := by
  let g : Positive K →* Ideals N := (integral N).comp (normPos N)
  choose a b h using (fractions (K:=K))
  let f (x : Ideals K) := g (a x) / g (b x)
  have eq (u v : Positive K) :
      f (integral K u / integral K v) = g u / g v := by
    let x := integral K u / integral K v
    have hr : integral K (u * b x) = integral K (a x * v) := by
      rw [map_mul,map_mul,← div_eq_div_iff_mul_eq_mul]
      exact h x
    exact div_eq_div_iff_mul_eq_mul.mpr
      (by rw [← map_mul,← map_mul]; exact congrArg g (embedding hr).symm)
  have mk (x : Ideals K) : ∃ u v : Positive K, x = integral K u / integral K v := fractions x
  have prod (x y : Ideals K) : f (x*y) = f x * f y := by
    obtain ⟨u,v,rfl⟩ := mk x
    obtain ⟨s,t,rfl⟩ := mk y
    rw [eq,eq,div_mul_div_comm,← map_mul,← map_mul,eq,map_mul,map_mul,div_mul_div_comm]
  have unit : f 1 = 1 := by simpa using eq 1 1
  refine ⟨⟨⟨f,unit⟩,prod⟩,fun a ↦ ?_⟩
  change f (integral K a) = g a
  simpa using eq a 1

def norm (N : Type u) [Field N] [NumberField N] [Algebra N K] :
    Ideals K →* Ideals N := (lift_norm N).choose

theorem norm_integers (a : Positive K) :
    norm N (integral K a) = integral N (normPos N a) :=
  (lift_norm N).choose_spec a

theorem prime (N : Type u) [Field N] [NumberField N] [Algebra N K]
    (w : Place K) (hw : (Primes.norm w).Prime) :
    norm N (primeIdeal w) = primeIdeal (Reduction.below N w) := by
  let I : Positive K := ⟨w.val,mem_nonZeroDivisors_of_ne_zero (by
    rw [Ideal.zero_eq_bot]; exact w.prop.2)⟩
  change norm N (integral K I) = _
  rw [norm_integers]
  apply Units.ext
  exact congrArg (fun i : Ideal (𝓞 N) ↦ (i : FractionalIdeal (𝓞 N)⁰ N)) (at_prime N w hw)

end Relative

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open NumberField Dwork.Hecke
open scoped nonZeroDivisors
namespace Relative
variable [Algebra N K] {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

open SinglePlace.Induction.CMNorm FractionalIdeal

abbrev normU (N : Type u) [Field N] [NumberField N] [Algebra N K] : Kˣ →* Nˣ :=
  Units.map (Algebra.norm N)

theorem of_integer {a : 𝓞 K} (ha : a ≠ 0) :
    norm N (principal K (asUnit ha)) = principal N (normU N (asUnit ha)) := by
  let I : Positive K := ⟨Ideal.span {a},mem_nonZeroDivisors_of_ne_zero (by
    simpa [Ideal.zero_eq_bot] using ha)⟩
  have t : principal K (asUnit ha) = integral K I := by
    apply Units.ext
    rw [Dwork.Hecke.principal,coe_toPrincipalIdeal]
    exact (coeIdeal_span_singleton (P:=K) (S:=(𝓞 K)⁰) a).symm
  rw [t,norm_integers]
  apply Units.ext
  rw [Dwork.Hecke.principal,coe_toPrincipalIdeal]
  change (↑(Ideal.relNorm (𝓞 N) (Ideal.span {a})) : FractionalIdeal (𝓞 N)⁰ N) =
    FractionalIdeal.spanSingleton (𝓞 N)⁰ (Algebra.norm N (a:K))
  rw [Ideal.relNorm_singleton,coeIdeal_span_singleton,Algebra.algebraMap_intNorm (L:=K)]

theorem principal_map (N : Type u) [Field N] [NumberField N] [Algebra N K] (x : Kˣ) :
    norm N (principal K x) = principal N (normU N x) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := as_fraction x
  simp only [div_eq_mul_inv,map_mul,map_inv,of_integer]

end Relative

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open NumberField Dwork.Hecke
open scoped nonZeroDivisors
namespace Relative
variable [Algebra N K] {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

omit [NumberField K] [NumberField N] in
theorem reflect_divisor (K : Type u) [Field K] [Algebra N K] [CharZero K]
    {a b : 𝓞 N} (ha : a ≠ 0)
    (h : RingOfIntegers.mapRingHom (algebraMap N K) a ∣
      RingOfIntegers.mapRingHom (algebraMap N K) b) : a ∣ b := by
  obtain ⟨t,ht⟩ := h
  have eq : algebraMap N K ((b:N) / a) = t := by
    rw [map_div₀, div_eq_iff (map_ne_zero_iff _ (algebraMap N K).injective |>.mpr
      (RingOfIntegers.coe_ne_zero_iff.mpr ha)),mul_comm]
    exact congrArg (algebraMap (𝓞 K) K) ht
  have hi : IsIntegral ℤ ((b:N) / a) :=
    (isIntegral_algebraMap_iff (algebraMap N K).injective).mp
      (by rw [eq]; exact RingOfIntegers.isIntegral_coe t)
  refine ⟨⟨(b:N) / a,hi⟩,RingOfIntegers.ext ?_⟩
  exact (mul_div_cancel₀ (b:N) (RingOfIntegers.coe_ne_zero_iff.mpr ha)).symm

theorem ray_factor (N : Type u) [Field N] [NumberField N] [Algebra N K]
    {x : 𝓞 K} (hq : q ≠ 0) (h : (q : 𝓞 K) ∣ x - 1) :
    (q : 𝓞 N) ∣ RingOfIntegers.norm N x - 1 := by
  let F := AlgebraicClosure N
  apply reflect_divisor F (Nat.cast_ne_zero.mpr hq)
  let f := RingOfIntegers.mapRingHom (algebraMap N F)
  have eq : f (RingOfIntegers.norm N x) =
      ∏ σ : K →ₐ[N] F, RingOfIntegers.mapRingHom σ x := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_prod]
    exact Algebra.norm_eq_prod_embeddings N F (x:K)
  rw [map_natCast,map_sub,map_one,eq,← Ideal.mem_span_singleton,← Ideal.Quotient.eq,map_prod,map_one]
  apply Finset.prod_eq_one
  intro σ _
  rw [← map_one (Ideal.Quotient.mk _),Ideal.Quotient.eq,Ideal.mem_span_singleton]
  simpa only [map_natCast,map_sub,map_one] using map_dvd (RingOfIntegers.mapRingHom σ) h

end Relative

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open NumberField Dwork.Hecke
open scoped nonZeroDivisors
namespace Relative
variable [Algebra N K] {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

theorem ray (N : Type u) [Field N] [NumberField N] [Algebra N K]
    {x : Kˣ} (hq : q ≠ 0) (h : InRay q x) : InRay q (normU N x) := by
  obtain ⟨a,b,ha,hb,hu,hv,he⟩ := h
  refine ⟨RingOfIntegers.norm N a,RingOfIntegers.norm N b,?_,?_,ray_factor N hq hu,
    ray_factor N hq hv,?_⟩
  · rw [← element]
    exact Algebra.intNorm_ne_zero.mpr ha
  · rw [← element]
    exact Algebra.intNorm_ne_zero.mpr hb
  rw [RingOfIntegers.coe_norm,RingOfIntegers.coe_norm,he,map_mul]
  rfl

abbrev lower (N : Type u) [Field N] [NumberField N] [Algebra N K]
    (σ : K →ₐ[ℚ] Ω) := σ.comp (IsScalarTower.toAlgHom ℚ N K)

theorem emb_prod (φ : N →ₐ[ℚ] Ω) (x : K) :
    φ (Algebra.norm N x) =
      ∏ σ : {σ : K →ₐ[ℚ] Ω // lower N σ = φ}, σ.val x := by
  letI := φ.toAlgebra
  let e : (K →ₐ[N] Ω) ≃ {σ : K →ₐ[ℚ] Ω // lower N σ = φ} := {
    toFun f := ⟨f.toRingHom.toRatAlgHom,by ext y; exact f.commutes y⟩
    invFun σ := { σ.val.toRingHom with commutes' := fun y ↦ DFunLike.congr_fun σ.prop y }
    left_inv f := by ext; rfl
    right_inv f := by ext; rfl }
  exact (Algebra.norm_eq_prod_embeddings N Ω x).trans (Fintype.prod_equiv e _ _ (fun _ ↦ rfl))

theorem infinity (b : (N →ₐ[ℚ] Ω) → ℤ) (x : Kˣ) :
    monomial b (normU N x) = monomial (b ∘ lower N) x := by
  apply Units.ext
  rw [monomial_eval,monomial_eval,← Fintype.prod_fiberwise (lower N) (fun σ : K →ₐ[ℚ] Ω ↦ σ (x:K) ^ (b ∘ lower N) σ)]
  refine Finset.prod_congr rfl fun φ _ ↦ ?_
  change φ (Algebra.norm N (x:K)) ^ b φ = _
  rw [emb_prod,← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  simp only [Function.comp_apply,σ.prop]

end Relative

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Reduction.Avoidance SinglePlace CyclicTower Dwork.Correction
open SinglePlace.BaseChange Dwork.Hecke Satake LocalComparison.Common
open Reduction.InductionDomain.LaunchAny.AuxiliaryCM
variable {N : Type u} [Field N] [NumberField N] [Algebra L N]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {Q : FieldView L N} {S₀ : Spectra.{u}} {Φ : WeilSpectrum S₀} {n : ℕ}

open NumberField Dwork.Hecke
open scoped nonZeroDivisors
namespace Relative
variable [Algebra N K] {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

theorem pullback (K : Type u) [Field K] [NumberField K] [Algebra N K]
    {b : (N →ₐ[ℚ] Ω) → ℤ} {ψ : Ideals N →* Ωˣ}
    (hq : q ≠ 0) (h : InfinityType q b ψ) :
    InfinityType q (b ∘ lower N) (ψ.comp (norm N (K:=K))) := by
  intro x hx
  rw [MonoidHom.comp_apply,principal_map,h _ (ray N hq hx),infinity]

theorem value (w : Place K) (hw : (Primes.norm w).Prime) (ψ : Ideals N →* Ωˣ) :
    IdealValues (ψ.comp (norm N)) w = IdealValues ψ (Reduction.below N w) := by
  rw [IdealValues,IdealValues,MonoidHom.comp_apply,prime N w hw]

end Relative

end AfterPotential
end BUFM.PositiveBG
end




end
