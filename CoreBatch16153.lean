import JrAutoMultiplicity
import CoreBatch10009
import CoreBatch16125
import CoreBatch10029
import CoreBatch10018
import CoreBatch16128


-- RedIRankin
section



/-! # The individual Rankin–Selberg inputs for cuspidal spherical classes -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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

/-- The archimedean scalar 2, with trivial finite part. -/
def archTwo (F : Type u) [Field F] [NumberField F] : Idelic F :=
  (1, coordinates (Units.map (original F).toMonoidHom (Units.mk0 (2:F) (by norm_num))))

/-- For a twist by |det|^t of a unitary representation this is
-[K:ℚ] log(2) times t.  Only comparisons within the same field are used. -/
def growth (X : IntegralSpace K n) : ℝ :=
  -Real.log ‖((ClassicalSpace.central X.read).choose (archTwo K)).val‖ / n

def inversePower (s : ℝ) (v : Place K) : ℂ := ((Primes.norm v : ℝ) ^ (-s) : ℝ)

def rankinFactor {m : ℕ} {S : Set (Place K)}
    (a : (Sᶜ : Set (Place K)) → Ix.{u} n → ℂ)
    (b : (Sᶜ : Set (Place K)) → Ix.{u} m → ℂ)
    (s : ℝ) (v : (Sᶜ : Set (Place K))) : ℂ :=
  Rankin.factor (a v) (b v) (inversePower s v.val)

/-- These are statements for single representations and pairs.  No
linear combination of Euler coefficients occurs among the inputs. -/
structure RankinSelberg.{a} : Prop where
  diagonal : ∀ {F : Type a} [Field F] [NumberField F] {r : ℕ} (X : IntegralSpace F r),
    Admissibility X.minimal →
    ∀ S : Set (Place F), S.Finite →
    ∀ α : (Sᶜ : Set (Place F)) → Ix.{a} r → ℂ,
    (∀ v, (functions X.read).hecke v.val (α v)) →
    ProductLimit (rankinFactor α α) Rankin.pole
  distinct : ∀ {F : Type a} [Field F] [NumberField F] {r t : ℕ}
    (X : IntegralSpace F r) (Y : IntegralSpace F t),
    Admissibility X.minimal → Admissibility Y.minimal →
    ¬ Isomorphic (K:=F) ⟨r,X⟩ ⟨t,Y⟩ → growth X ≤ growth Y →
    ∀ S : Set (Place F), S.Finite →
    ∀ (α : (Sᶜ : Set (Place F)) → Ix.{a} r → ℂ)
      (β : (Sᶜ : Set (Place F)) → Ix.{a} t → ℂ),
    (∀ v, (functions X.read).hecke v.val (α v)) →
    (∀ v, (functions Y.read).hecke v.val (β v)) →
    ProductLimit (rankinFactor α β) 1

theorem RankinSelberg.independence (rs : RankinSelberg.{u}) : JacquetShalika.{u} := by
  intro F I _ _ _ d π ha hi S hs a hh
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  refine coefficients_zero a (fun s v ↦ inversePower s v.val) (fun i ↦ growth (π i))
    (fun i ↦ rs.diagonal _ (ha i) S hs _ (hh i))
    (fun i j hij hle ↦ rs.distinct _ _ (ha i) (ha j) (hi hij) hle S hs _ _ (hh i) (hh j))
    c ?_
  intro v m hm
  have h := congrFun hc (v, ⟨m,hm⟩)
  rw [Finset.sum_apply] at h
  exact h

theorem RankinSelberg.matrices (rs : RankinSelberg.{u}) (sh : Shalika.{u})
    {A : InfinityData.{u}} (U : A.characters.SpectrumLaws) : MatrixIndependence.{u} :=
  sh.matrices U rs.independence

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

#print axioms BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal.RankinSelberg.matrices


end


-- RedIRead
section






/-! # A common measure for Whittaker transforms and pointwise Fourier detection -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
local instance compact (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    CompactSpace ((traceCharacter K).unipotent n).Domain :=
  AdditiveBox.quotient_compact K n
variable {X Y : IntegralSpace K n} {ω : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


def archIntegral (X : IntegralSpace K n) (μ : Measure ((traceCharacter K).unipotent n).Domain)
    [IsProbabilityMeasure μ] (d : Adelic.Factor K n) : X.V →ₗ[Coefficient.{u}] Coefficient.{u} :=
  X.read.periods.integral μ (d,1)

theorem unit_norm (g : Point K n) : ‖((traceCharacter K).unipotent n).χ g‖ = 1 :=
  AdditiveBox.unitary K (simpleSum g.1,simpleSum g.2)

theorem integral_test (X : IntegralSpace K n) (hi : ((traceCharacter K).unipotent n).Invariant μ)
    (d : Adelic.Factor K n) (v : Place K) :
    archIntegral X μ d ∈ tests X.minimal.space v := by
  let p := traceCharacter K
  intro g hg hd x
  let h := onePlace v n g
  have lo (i j) (hij : j < i) : h.val i j = 0 := by
    dsimp only [h]
    rw [after_off v g i j (ne_of_gt hij),hg i j hij,map_zero]
  have hu : (1,h) ∈ (p.unipotent n).U := ⟨UnitUpper.one,lo,fun i ↦ after_diag v g i (hd i)⟩
  have ha : PeriodData.RightAction (fun b x ↦ X.minimal.space.action b x) := fun _ _ ↦ rfl
  apply ULift.ext
  have e := X.read.periods.equivariant ha hi d h hu x
  change _ = p.ρ (simpleSum (1 : Adelic.Factor K n)) * p.ψ (simpleSum h) * _ at e
  rw [simpleSum_one,p.zeroR,one_mul] at e
  change _ = (psi (insertEntry v (firstSuperdiagonal g.val))).val.down *
    (archIntegral X μ d x).down
  rw [← after_super]
  exact e

theorem all_places (X : IntegralSpace K n) (x : X.V) (g : Point K n) :
    (archIntegral X μ g.1 (X.minimal.space.action g.2 x)).down =
      ∫ z, X.read.periods.descend x g z ∂μ := by
  have ha : PeriodData.RightAction (fun b x ↦ X.minimal.space.action b x) := fun _ _ ↦ rfl
  change ∫ z, X.read.periods.descend (X.minimal.space.action g.2 x) (g.1,1) z ∂μ = _
  rw [X.read.periods.translate ha]

open AdditiveBox
theorem compare (hi : ((traceCharacter K).unipotent n).Invariant μ)
    (x : X.V) (y : Y.V) (c : Coefficient.{u})
    (h : ∀ g : Point K n, (∫ z, X.read.periods.descend x g z ∂μ) =
      c.down * ∫ z, Y.read.periods.descend y g z ∂μ) : x.val = c • y.val := by
  funext a b
  let g : Point K n := (a,b)
  have hx : X.read.Vanishing := fun z ↦ X.vanishing _ z.prop
  have hy : Y.read.Vanishing := fun z ↦ Y.vanishing _ z.prop
  apply ULift.ext
  exact BUFM.Fourier.Paired.compare (D:=datum K) (p:=traceCharacter K)
    rfl rfl hi X.read.periods Y.read.periods x y c.down g X.positive (nontrivial K)
    (continuous_translate (X:=X.read) x g) (continuous_translate (X:=Y.read) y g)
    (stable_translate (X:=X.read) x g) (stable_translate (X:=Y.read) y g)
    (cusp_translate hx x g) (cusp_translate hy y g) (fun _ ↦ h _)

theorem nonzero (X : IntegralSpace K n) (hi : ((traceCharacter K).unipotent n).Invariant μ) :
    archIntegral X μ ≠ 0 := by
  intro h
  obtain ⟨x,g,hx⟩ := nonzero_value X.minimal
  have he : x.val = (0:Coefficient.{u}) • x.val := by
    refine compare (X:=X) (Y:=X) hi x x 0 ?_
    intro p
    rw [← all_places X x p, h]
    exact (zero_mul _).symm
  rw [zero_smul] at he
  exact hx (congrArg (fun f ↦ value f g) he)

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIModels
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {ω : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


/-- An archimedean Whittaker model on a simple quotient. Its functions are
continuous and bounded. The covariance and derivative identities concern
only the archimedean group, and there is no cuspidality condition on them. -/
structure BoundedModel (X : IntegralSpace K n) (ω : Idelic K →* ℂˣ)
    (S : Submodule Coefficient.{u} X.V)
    (W : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}) : Prop where
  descend : ∀ d, ∀ x ∈ S, W d x = 0
  continuous : ∀ x, Continuous (fun d ↦ (W d x).down)
  bounded : ∀ x, ∃ B : ℝ, ∀ d, ‖(W d x).down‖ ≤ B
  unipotent : ∀ (b : Adelic.Factor K n), UnitUpper b → ∀ d x,
    (W (b*d) x).down = (traceCharacter K).ρ (simpleSum b) * (W d x).down
  central : ∀ (a : (realRing K)ˣ) d x,
    (W (d * Adelic.scalar n a) x).down = (ω (1,coordinates a)).val * (W d x).down
  compact : ∀ (k : Adelic.unitary K n) d x,
    W d (X.minimal.rotate k x) = W (d*k.val) x
  derivative : ∀ r : Arc K n, (∀ s t, r.path (s+t) = r.path s * r.path t) → ∀ d x,
    HasDerivAt (fun t ↦ (W (d*r.path t) x).down) (W d (X.minimal.direction r x)).down 0

/-- Uniqueness for bounded Whittaker models of an irreducible archimedean
module. S is any invariant subspace giving a simple quotient for the compact
and infinitesimal operators. The two models need not come from periods. -/
def InfiniteUniqueness.{a} : Prop :=
  ∀ {F : Type a} [Field F] [NumberField F] {m : ℕ}, 1 < m →
    ∀ (X : IntegralSpace F m) (ω : Idelic F →* ℂˣ), (∀ z, ‖(ω z).val‖ = 1) →
    ∀ h : UnitaryCusp X ω, ∀ S : Submodule Coefficient.{a} X.V,
    SimpleQuotient (arch h.admissible.model) S →
    ∀ W T : Adelic.Factor F m → X.V →ₗ[Coefficient.{a}] Coefficient.{a},
    BoundedModel X ω S W → BoundedModel X ω S T → T ≠ 0 →
    ∃ c : Coefficient.{a}, W = c • T

def transfer (μ : Measure ((traceCharacter K).unipotent n).Domain) [IsProbabilityMeasure μ]
    (X Y : IntegralSpace K n) (e : X.V ≃ₗ[Coefficient.{u}] Y.V)
    (d : Adelic.Factor K n) : X.V →ₗ[Coefficient.{u}] Coefficient.{u} :=
  (archIntegral Y μ d).comp e.toLinearMap

theorem countable_factor (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    FirstCountableTopology (Adelic.Factor K n) := by
  let P := Matrix (Ix.{u} n) (Ix.{u} n) (realRing K)
  letI : FirstCountableTopology P := inferInstanceAs
    (FirstCountableTopology (Ix.{u} n → Ix.{u} n → realRing K))
  letI : FirstCountableTopology Pᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M:=P)).symm.isEmbedding.firstCountableTopology
  exact (Units.isEmbedding_embedProduct (M:=P)).firstCountableTopology

theorem model (hi : ((traceCharacter K).unipotent n).Invariant μ)
    (hy : UnitaryCusp Y ω) {e : X.V ≃ₗ[Coefficient.{u}] Y.V} (he : Commutes X Y e) :
    BoundedModel X ω (kernel (tests X.minimal.space)) (transfer μ X Y e) where
  descend d x hx := by
    refine hx (transfer μ X Y e d) (fun v ↦ ?_)
    intro g hg hd y
    change archIntegral Y μ d (e (X.minimal.space.action (onePlace v n g) y)) = _
    rw [he.finite]
    exact integral_test Y hi d v g hg hd (e y)
  continuous x := by
    letI : FirstCountableTopology (SplitPhase.Mat (realRing K) n) := countable_factor K n
    obtain ⟨B,hB⟩ := hy.bounded (e x)
    exact Y.read.periods.continuous_integral μ unit_norm (e x) (B:=B) hB
  bounded x := by
    obtain ⟨B,hB⟩ := hy.bounded (e x)
    exact ⟨_,fun d ↦ Y.read.periods.bound_integral μ unit_norm (e x) (B:=B) hB (d,1)⟩
  unipotent b hb d x := by
    let p := traceCharacter K
    have hu : (b,1) ∈ (p.unipotent n).U := ⟨hb,UnitUpper.one⟩
    have h := Y.read.periods.left_equivariant hi (e x) (b,1) hu (d,1)
    have hz : p.ψ 0 = 1 := by
      have ht := p.diagonal_one 0
      rwa [map_zero,map_zero,p.zeroR,one_mul] at ht
    change _ = p.ρ (simpleSum b) * p.ψ (simpleSum (1 : FiniteGL K n)) * _ at h
    rw [simpleSum_one,hz,mul_one,show (b,(1:FiniteGL K n)) * (d,1) = (b*d,1) by simp] at h
    exact h
  central a d x := by
    have h (g : Point K n) : eval (e x).val (g*(Adelic.scalar n a,1)) =
        (ω (1,coordinates a)).val * eval (e x).val g := by
      have ht := hy.character.action a 1 (e x) g
      rw [map_one] at ht
      exact congrArg ULift.down ht
    symm
    have ht := Y.read.periods.right_scale μ (e x) (e x) (Adelic.scalar n a)
      (ω (1,coordinates a)).val⁻¹ (fun g ↦ by rw [h,inv_mul_cancel_left₀ (ω _).ne_zero]) d
    change (ω (1,coordinates a)).val * (Y.read.periods.integral μ (d,1) (e x)).down = _
    rw [ht,mul_inv_cancel_left₀ (ω _).ne_zero]
    rfl
  compact k d x := by
    change archIntegral Y μ d (e (X.minimal.rotate k x)) = _
    rw [he.compact]
    apply ULift.ext
    have ht := Y.read.periods.right_scale μ (e x) (Y.minimal.rotate k (e x))
      k.val 1 (fun g ↦ by
        rcases g with ⟨g,b⟩
        rw [one_mul,Prod.mk_mul_mk,mul_one]
        rfl) d
    rw [one_mul] at ht
    exact ht
  derivative r hr d x := by
    change HasDerivAt (fun t ↦ (archIntegral Y μ (d*r.path t) (e x)).down)
      (archIntegral Y μ d (e (X.minimal.direction r x))).down 0
    rw [he.derived]
    obtain ⟨B,hB⟩ := hy.bounded (Y.minimal.direction r (e x))
    exact Y.read.periods.derive_integral μ unit_norm r.path r.start hr _ _
      (Y.minimal.derive r (e x)).choose_spec (B:=B) hB d

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIACompact
section



/-! # The standard maximal compact group at infinity -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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


namespace LocalArch
open BUFM.Jacquet.Whittaker.AtInfinity
open TopologicalSpace
set_option linter.unusedSectionVars false

abbrev Mat (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  Matrix (Ix.{u} n) (Ix.{u} n) (realRing K)

theorem closed_compatible (K : Type u) [Field K] [NumberField K] :
    IsClosed (realRing K : Set (Emb K → ℂ)) := by
  have e : (realRing K : Set (Emb K → ℂ)) =
      ⋂ s, {f : Emb K → ℂ | f (mate s) = conj (f s)} := by
    ext f
    simp only [Set.mem_iInter,Set.mem_setOf_eq]
    exact Iff.rfl
  rw [e]
  exact isClosed_iInter fun s ↦ isClosed_eq (continuous_apply _)
    (Complex.continuous_conj.comp (continuous_apply s))

def limitSet (K : Type u) [Field K] [NumberField K] (n : ℕ) : Set (Mat K n) :=
  {x | ∀ i j s, ‖(x i j).val s‖ ≤ 1}

theorem compact_limit (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    IsCompact (limitSet K n) := by
  have hu : IsCompact {f : Emb K → ℂ | ∀ s, ‖f s‖ ≤ 1} := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      (isCompact_pi_infinite (s:=fun _ : Emb K ↦ Metric.closedBall (0:ℂ) 1)
        (fun _ ↦ isCompact_closedBall _ _))
  have he : IsCompact {r : realRing K | ∀ s, ‖r.val s‖ ≤ 1} :=
    (closed_compatible K).isClosedEmbedding_subtypeVal.isCompact_preimage hu
  exact isCompact_pi_infinite (s:=fun _ : Ix.{u} n ↦ {v : Ix.{u} n → realRing K | ∀ j s,
      ‖(v j).val s‖ ≤ 1}) (fun _ ↦ isCompact_pi_infinite
        (s:=fun _ : Ix.{u} n ↦ {r : realRing K | ∀ s, ‖r.val s‖ ≤ 1}) (fun _ ↦ he))

theorem compact_both (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    IsCompact {x : Factor K n | x.val ∈ limitSet K n ∧ x.inv ∈ limitSet K n} := by
  let D : Set (Mat K n × Mat K n) :=
    (limitSet K n ×ˢ limitSet K n) ∩ {p | p.1*p.2=1 ∧ p.2*p.1=1}
  have hc : IsCompact D := ((compact_limit K n).prod (compact_limit K n)).inter_right
    ((isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
      (isClosed_eq (continuous_snd.mul continuous_fst) continuous_const))
  let f : D → Factor K n := fun p ↦ ⟨p.val.1,p.val.2,p.prop.2.1,p.prop.2.2⟩
  have hf : Continuous f := Units.continuous_iff.mpr
    ⟨continuous_subtype_val.fst,continuous_subtype_val.snd⟩
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp hc
  have e : {x : Factor K n | x.val ∈ limitSet K n ∧ x.inv ∈ limitSet K n} = Set.range f := by
    ext x
    constructor
    · exact fun hx ↦ ⟨⟨(x.val,x.inv),hx,x.val_inv,x.inv_val⟩,Units.ext rfl⟩
    rintro ⟨p,rfl⟩
    exact p.prop.1
  rw [e]
  exact isCompact_range hf

theorem unitary_limits {x : Factor K n} (h : x ∈ Adelic.unitary K n) :
    x.val ∈ limitSet K n := by
  intro i j s
  have hn := congrArg (fun M : Mat K n ↦ evalAt s (M i i)) x.val_inv
  change evalAt s ((x.val * (x⁻¹).val) i i) = evalAt s ((1 : Mat K n) i i) at hn
  rw [Matrix.mul_apply,Matrix.one_apply_eq,map_one,map_sum] at hn
  have hs : ∑ k, ‖(x.val i k).val s‖^2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one,← hn]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul]
    change _ = (x.val i k).val s * ((x⁻¹).val k i).val s
    rw [(unitary_iff x).mp h s i k,(x.val i k).prop s,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hle := Finset.single_le_sum (f:=fun k ↦ ‖(x.val i k).val s‖^2)
    (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  rw [hs] at hle
  exact (sq_le_one_iff (norm_nonneg _)).mp hle

theorem closed_unitary (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    IsClosed (Adelic.unitary K n : Set (Factor K n)) := by
  have e : (Adelic.unitary K n : Set (Factor K n)) =
      ⋂ s, ⋂ i, ⋂ j, {g : Factor K n | ((g⁻¹).val j i).val s = (g.val i j).val (mate s)} := by
    ext g
    simp only [Set.mem_iInter,Set.mem_setOf_eq]
    exact unitary_iff g
  rw [e]
  exact isClosed_iInter fun s ↦ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq ((continuous_apply s).comp (continuous_subtype_val.comp
      (Units.continuous_coe_inv.matrix_elem j i)))
      ((continuous_apply (mate s)).comp (continuous_subtype_val.comp
        (Units.continuous_val.matrix_elem i j)))

theorem compact_unitary (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    CompactSpace (Adelic.unitary K n) :=
  isCompact_iff_compactSpace.mp ((compact_both K n).of_isClosed_subset (closed_unitary K n)
    (fun _ hx ↦ ⟨unitary_limits hx,unitary_limits ((Adelic.unitary K n).inv_mem hx)⟩))

end LocalArch
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIASlots
section


/-! # Independent archimedean coordinates -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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


namespace LocalArch
open BUFM.Jacquet.Whittaker.AtInfinity
open TopologicalSpace
set_option linter.unusedSectionVars false

open ArchAtPlace
variable {S T : Set (InfinitePlace K)} {v w : InfinitePlace K}
    {x y : Factor K n}

def evaluate (s : Emb K) : Factor K n →* GL (Ix.{u} n) ℂ := GeneralLinearGroup.map (evalAt s)

theorem same {x y : Factor K n} (h : ∀ s, evaluate s x = evaluate s y) : x = y := by
  apply Units.ext
  ext i j s
  exact congrArg (fun z ↦ z.val i j) (h s)

def cut (S : Set (InfinitePlace K)) (a b : realRing K) : realRing K :=
  ⟨fun s ↦ if site s ∈ S then a.val s else b.val s,by
    intro s
    simp only [site_mate]
    split
    · exact a.prop s
    exact b.prop s⟩

theorem cut_continuous (S : Set (InfinitePlace K)) (b : realRing K) :
    Continuous (fun a : realRing K ↦ cut S a b) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro s
  by_cases h : site s ∈ S
  · simp only [cut,if_pos h,Function.comp_def]
    exact (continuous_apply s).comp continuous_subtype_val
  simp only [cut,if_neg h,Function.comp_def]
  exact continuous_const

def cutMatrix (S : Set (InfinitePlace K)) (x : Mat K n) : Mat K n :=
  Matrix.of fun i j ↦ cut S (x i j) ((1 : Mat K n) i j)

theorem cut_read (S : Set (InfinitePlace K)) (x : Mat K n) (s : Emb K) :
    (evalAt s).mapMatrix (cutMatrix S x) =
      if site s ∈ S then (evalAt s).mapMatrix x else 1 := by
  split
  next h => exact Matrix.ext fun i j ↦ if_pos h
  next h =>
    apply Eq.trans _ (map_one (evalAt s).mapMatrix)
    exact Matrix.ext fun i j ↦ if_neg h

theorem cut_prod (S : Set (InfinitePlace K)) {x y : Mat K n} (h : x*y = 1) :
    cutMatrix S x * cutMatrix S y = 1 := by
  ext i j s
  have e : (evalAt s).mapMatrix (cutMatrix S x * cutMatrix S y) = (evalAt s).mapMatrix 1 := by
    rw [map_mul,cut_read,cut_read]
    split
    · rw [← map_mul,h]
    rw [one_mul,map_one]
  exact congrArg (fun z ↦ z i j) e

def restrictGL (S : Set (InfinitePlace K)) (x : Factor K n) : Factor K n :=
  ⟨cutMatrix S x.val,cutMatrix S x.inv,cut_prod S x.val_inv,cut_prod S x.inv_val⟩

theorem eval_restrict (S : Set (InfinitePlace K)) (x : Factor K n) (s : Emb K) :
    evaluate s (restrictGL S x) = if site s ∈ S then evaluate s x else 1 := by
  apply Units.ext
  change (evalAt s).mapMatrix (cutMatrix S x.val) = _
  rw [cut_read]
  split <;> rfl

def slot (S : Set (InfinitePlace K)) : Factor K n →* Factor K n where
  toFun := restrictGL S
  map_one' := same fun s ↦ by simp [eval_restrict]
  map_mul' x y := same fun s ↦ by rw [map_mul,eval_restrict,eval_restrict,eval_restrict,map_mul];split <;> simp

theorem eval_slot (S : Set (InfinitePlace K)) (x : Factor K n) (s : Emb K) :
    evaluate s (slot S x) = if site s ∈ S then evaluate s x else 1 := eval_restrict S x s

theorem entry_slot (S : Set (InfinitePlace K)) (x : Factor K n) (s : Emb K)
    (i j : Ix.{u} n) :
    ((slot S x).val i j).val s =
      if site s ∈ S then (x.val i j).val s else ((1 : Mat K n) i j).val s := rfl

@[simp] theorem slot_univ (x : Factor K n) : slot Set.univ x = x :=
  same fun s ↦ by rw [eval_slot,if_pos (Set.mem_univ _)]

@[simp] theorem slot_empty (x : Factor K n) : slot ∅ x = 1 :=
  same fun s ↦ by simp [eval_slot]

theorem slot_cancel (x : Factor K n) (S : Set (InfinitePlace K)) : slot S (slot S x) = slot S x :=
  same fun s ↦ by rw [eval_slot,eval_slot];split <;> rfl

theorem slot_union (x : Factor K n) (h : Disjoint S T) :
    slot (S ∪ T) x = slot S x * slot T x := by
  apply same
  intro s
  rw [eval_slot,map_mul,eval_slot,eval_slot]
  by_cases e : site s ∈ S
  · simp [e,show site s ∉ T from fun f ↦ Set.disjoint_left.mp h e f]
  simp [e]

theorem slot_parts (x : Factor K n) (S : Set (InfinitePlace K)) :
    x = slot S x * slot Sᶜ x :=
  (slot_univ x).symm.trans (by rw [← Set.union_compl_self S];exact slot_union _ disjoint_compl_right)

theorem slot_commute (x y : Factor K n) (h : Disjoint S T) :
    slot S x * slot T y = slot T y * slot S x := by
  apply same
  intro s
  rw [map_mul,map_mul,eval_slot,eval_slot]
  by_cases e : site s ∈ S
  · simp [show site s ∉ T from fun f ↦ Set.disjoint_left.mp h e f]
  simp [e]

theorem slot_special (S : Set (InfinitePlace K)) (hx : GeneralLinearGroup.det x = 1) :
    GeneralLinearGroup.det (slot S x) = 1 := by
  apply Units.ext
  apply Subtype.ext
  funext s
  have he : (GeneralLinearGroup.det (evaluate s (slot S x))) = 1 := by
    rw [eval_slot]
    split
    · apply Units.ext
      change ((evalAt s).mapMatrix x.val).det = 1
      rw [← RingHom.map_det,show x.val.det = 1 from congrArg Units.val hx,map_one]
    rw [map_one]
  change evalAt s (slot S x).val.det = 1
  rw [RingHom.map_det]
  exact congrArg Units.val he

theorem slot_unitary (S : Set (InfinitePlace K)) (hx : x ∈ Adelic.unitary K n) :
    slot S x ∈ Adelic.unitary K n := by
  rw [unitary_iff]
  intro s i j
  rw [← map_inv,entry_slot,entry_slot,site_mate]
  split
  · exact (unitary_iff x).mp hx s i j
  exact (unitary_iff (1 : Factor K n)).mp (Adelic.unitary K n).one_mem s i j

def slotK (S : Set (InfinitePlace K)) : Adelic.unitary K n →* Adelic.unitary K n :=
  ((slot S).comp (Adelic.unitary K n).subtype).codRestrict _
    (fun k ↦ slot_unitary S k.prop)

theorem slotK_continuous (S : Set (InfinitePlace K)) :
    Continuous (slotK (n:=n) S) := by
  apply continuous_induced_rng.mpr
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_matrix fun i j ↦ (cut_continuous _ _).comp
      ((Units.continuous_val.comp continuous_subtype_val).matrix_elem i j)
  exact continuous_matrix fun i j ↦ (cut_continuous _ _).comp
    ((Units.continuous_coe_inv.comp continuous_subtype_val).matrix_elem i j)

end LocalArch
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIAFlow
section




/-! # Supported one-parameter subgroups and their commuting infinitesimal actions -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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


namespace LocalArch
open BUFM.Jacquet.Whittaker.AtInfinity
open TopologicalSpace
set_option linter.unusedSectionVars false

open ArchAtPlace
variable {S T : Set (InfinitePlace K)} {v w : InfinitePlace K}
    {x y : Factor K n}
variable {X : IntegralSpace K n}
open BUFM.Jacquet.Whittaker

structure Flow (K : Type u) [Field K] [NumberField K] (n : ℕ) extends Arc K n where
  add : ∀ t u, path (t+u) = path t * path u

def On (S : Set (InfinitePlace K)) (x : Factor K n) : Prop := slot S x = x

theorem slot_on (S : Set (InfinitePlace K)) (x : Factor K n) : On S (slot S x) :=
  slot_cancel x S

theorem On.commute (h : Disjoint S T) (hx : On S x) (hy : On T y) : x*y = y*x := by
  have := slot_commute x y h
  rwa [show slot S x = x from hx,show slot T y = y from hy] at this

theorem slot_smooth (S : Set (InfinitePlace K)) {p : ℝ → Factor K n} (hp : SmoothEntry p) :
    SmoothEntry (fun t ↦ slot S (p t)) := by
  intro s i j
  simp only [entry_slot]
  by_cases h : site s ∈ S
  · simp only [if_pos h];exact hp s i j
  simp only [if_neg h]
  exact differentiableAt_const _

def Flow.project (r : Flow K n) (S : Set (InfinitePlace K)) : Flow K n where
  path t := slot S (r.path t)
  start := by rw [r.start,map_one]
  special t := slot_special S (r.special t)
  forward := slot_smooth S r.forward
  backward := by
    simp_rw [← map_inv]
    exact slot_smooth S r.backward
  add t u := by rw [r.add,map_mul]

def Flow.support (r : Flow K n) (S : Set (InfinitePlace K)) : Prop := ∀ t, On S (r.path t)

theorem Flow.project_support (r : Flow K n) (S : Set (InfinitePlace K)) :
    (r.project S).support S := fun _ ↦ slot_on _ _

theorem Flow.continuousAt (r : Flow K n) : ContinuousAt r.path 0 := by
  apply Units.isInducing_embedProduct.continuousAt_iff.mpr
  have h (p : ℝ → Factor K n) (hp : SmoothEntry p) :
      ContinuousAt (fun t ↦ (p t).val) 0 := by
    change ContinuousAt (fun t i j ↦ (p t).val i j) 0
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      (continuousAt_pi.mpr fun s ↦ (hp s i j).continuousAt)
  exact (h r.path r.forward).prodMk
    (MulOpposite.continuous_op.continuousAt.comp (h _ r.backward))

theorem Flow.traj (r : Flow K n) (X : IntegralSpace K n) (x : X.V) (d : Factor K n)
    (b : FiniteGL K n) (u : ℝ) :
    HasDerivAt (fun t ↦ (x.val (d*r.path t) b).down)
      ((X.minimal.direction r.toArc x).val (d*r.path u) b).down u := by
  have he := (X.minimal.derive r.toArc x).choose_spec (d*r.path u) b
  have hh : HasDerivAt (fun t ↦ (x.val (d*r.path u*r.path t) b).down)
      ((X.minimal.direction r.toArc x).val (d*r.path u) b).down (u-u) := by rw [sub_self];exact he
  apply (hh.comp_sub_const u u).congr_of_eventuallyEq
  filter_upwards with t
  rw [mul_assoc,← r.add,add_sub_cancel]

theorem Flow.exchange {r q : Flow K n} (h : Disjoint S T)
    (hr : r.support S) (hq : q.support T) (X : IntegralSpace K n) (z : X.V) :
    X.minimal.direction r.toArc (X.minimal.direction q.toArc z) =
      X.minimal.direction q.toArc (X.minimal.direction r.toArc z) := by
  apply Subtype.ext
  funext d b
  apply ULift.ext
  let c := X.minimal.direction r.toArc
  let e := X.minimal.direction q.toArc
  let val := fun (x : X.V) (s t : ℝ) ↦ (x.val (d*r.path s*q.path t) b).down
  have f (x : X.V) (s t : ℝ) : val x s t = (x.val (d*q.path t*r.path s) b).down := by
    simp only [val,mul_assoc,On.commute h (hr s) (hq t)]
  have dr (x : X.V) (s t : ℝ) : HasDerivAt (fun s ↦ val x s t) (val (c x) s t) s := by
    simp_rw [f]
    exact r.traj X x _ _ _
  have dq (x : X.V) (t s : ℝ) : HasDerivAt (fun t ↦ val x s t) (val (e x) s t) t :=
    q.traj X x (d*r.path s) b t
  have hc (x : X.V) : ContinuousAt (fun p : ℝ × ℝ ↦ val x p.1 p.2) (0,0) :=
    (X.read.vector x).1.continuous.continuousAt.comp
      (((continuousAt_const.mul (r.continuousAt.comp (f:=Prod.fst) (x:=(0,(0:ℝ))) continuousAt_fst)).mul
        (q.continuousAt.comp (f:=Prod.snd) (x:=((0:ℝ),0)) continuousAt_snd)).prodMk continuousAt_const)
  have he := AtInfinity.mixed (f:=val z) (a:=val (c z)) (x:=val (e (c z)))
    (b:=fun t s ↦ val (e z) s t) (y:=fun t s ↦ val (c (e z)) s t)
    (dr z) (fun s t ↦ dq (c z) t s) (dq z) (fun t s ↦ dr (e z) s t)
    (hc _) (ContinuousAt.comp (x:=((0,0):ℝ × ℝ)) (f:=Prod.swap) (g:=fun p ↦ val (c (e z)) p.1 p.2)
      (hc (c (e z))) continuous_swap.continuousAt)
  simpa only [val,r.start,q.start,mul_one] using he.symm

end LocalArch
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIAVel
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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


namespace LocalArch
open BUFM.Jacquet.Whittaker.AtInfinity
open TopologicalSpace
set_option linter.unusedSectionVars false

open ArchAtPlace
variable {S T : Set (InfinitePlace K)} {v w : InfinitePlace K}
    {x y : Factor K n}
variable {X : IntegralSpace K n}
open BUFM.Jacquet.Whittaker

open SmoothTest
variable {ω : Idelic K →* ℂˣ}

abbrev Tangent (K : Type u) [Field K] [NumberField K] (n : ℕ) := Entries (Ix.{u} n) (Emb K)

def vel (r : Arc K n) : Tangent K n :=
  fun i j s ↦ deriv (fun t ↦ ((r.path t).val i j).val s) 0

theorem vel_derivative (r : Arc K n) :
    HasDerivAt (fun t ↦ (placesModel K).read (r.path t)) (vel r) 0 := by
  rw [hasDerivAt_iff_hasFDerivAt]
  apply hasFDerivAt_pi''
  intro i
  apply hasFDerivAt_pi''
  intro j
  apply hasFDerivAt_pi''
  intro s
  exact (r.forward s i j).hasDerivAt.hasFDerivAt

theorem vel_compatible (r : Arc K n) :
    (placesModel K).project _ (vel r) = vel r := by
  have h := ((placesModel K).project (Ix.{u} n)).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) (vel_derivative r)
  apply h.unique
  have e : (placesModel K).project (Ix.{u} n) ∘ (fun t ↦ (placesModel K).read (r.path t)) =
      (fun t ↦ (placesModel K).read (r.path t)) := funext fun _ ↦ (placesModel K).project_read _
  rw [e]
  exact vel_derivative r

theorem vel_slot (r : Flow K n) (S : Set (InfinitePlace K))
    (i j : Ix.{u} n) (s : Emb K) :
    vel (r.project S).toArc i j s = if site s ∈ S then vel r.toArc i j s else 0 := by
  change deriv (fun t ↦ ((slot S (r.path t)).val i j).val s) 0 = _
  simp only [entry_slot]
  by_cases h : site s ∈ S <;> simp [h,vel]

theorem vel_all (r : Flow K n) : vel (r.project Set.univ).toArc = vel r.toArc := by
  funext i j s
  simp only [vel_slot,Set.mem_univ,if_true]

theorem vel_empty (r : Flow K n) : vel (r.project ∅).toArc = 0 := by
  funext i j s
  simp [vel_slot]

theorem vel_union (r : Flow K n) (h : Disjoint S T) :
    vel (r.project (S ∪ T)).toArc = vel (r.project S).toArc + vel (r.project T).toArc := by
  funext i j s
  simp only [vel_slot,Pi.add_apply]
  by_cases e : site s ∈ S
  · simp [e,show site s ∉ T from fun f ↦ Set.disjoint_left.mp h e f]
  simp [e]

theorem cover_velocities (P : Tangent K n → Prop) (hz : P 0)
    (ha : ∀ v w, P v → P w → P (v+w))
    (hs : ∀ (v : InfinitePlace K) (r : Flow K n), r.support {v} → P (vel r.toArc))
    (r : Flow K n) : P (vel r.toArc) := by
  have he (s : Finset (InfinitePlace K)) : P (vel (r.project s).toArc) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.coe_empty,vel_empty];exact hz
    | @insert v s hv ih =>
      have hh : Disjoint {v} (s : Set (InfinitePlace K)) := Set.disjoint_singleton_left.mpr hv
      rw [Finset.coe_insert,← Set.singleton_union,vel_union r hh]
      exact ha _ _ (hs v _ (r.project_support _)) ih
  simpa only [Finset.coe_univ,vel_all] using he Finset.univ

theorem axial {p : ℝ → Factor K n} {v : Tangent K n} (hp : (placesModel K).Axis p v)
    (hs : ∀ t, GeneralLinearGroup.det (p t) = 1) :
    ∃ r : Flow K n, vel r.toArc = v := by
  have h : SmoothEntry p := fun s i j ↦ (hp.smooth i j s).differentiable (by simp) 0
  have hi : SmoothEntry (fun t ↦ (p t)⁻¹) := by
    intro s i j
    simp only [hp.inverse]
    exact ((hp.smooth i j s).differentiable (by simp)).comp differentiable_neg _
  refine ⟨⟨⟨p,hp.start,hs,h,hi⟩,hp.add⟩,?_⟩
  funext i j s
  exact (hp.velocity i j s).deriv

end LocalArch
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIAAdmissible
section



/-! # Finite multiplicity at a fixed finite level and restriction to a single compact factor -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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


namespace LocalArch
open BUFM.Jacquet.Whittaker.AtInfinity
open TopologicalSpace
set_option linter.unusedSectionVars false

variable {X : IntegralSpace K n}
    {A : Subalgebra Coefficient.{u} (Module.End Coefficient.{u} X.V)}
    {E : Submodule Coefficient.{u} X.V}
open scoped TensorProduct
open BUFM.Jacquet.Whittaker

theorem bounded_motions (ha : Admissibility X.minimal)
    (p : Adelic.unitary K n →* Adelic.unitary K n) (hp : Continuous p) :
    Bounded (X.minimal.rotate.comp p) := by
  intro x
  let D := translates X.minimal.rotate (Submodule.span Coefficient.{u} {x})
  haveI : FiniteDimensional Coefficient.{u} D := ha.finite x
  have hx : x ∈ D := le_translates _ _ (Submodule.subset_span (Set.mem_singleton x))
  let f : Adelic.unitary K n → D := fun k ↦
    ⟨_,translates_preserved _ _ (p k) x hx⟩
  refine ⟨⟨D,inferInstance,fun k ↦ (f k).prop⟩,fun ℓ ↦ ?_⟩
  let eval : Point K n → Module.Dual Coefficient.{u} D := fun g ↦
    (CompactFamily.atAdele X.read g).comp D.subtype
  have sep (y : D) (h : ∀ g, eval g y = 0) : y = 0 :=
    Subtype.ext (CompactFamily.atAdele_separates X.read y.val h)
  have he (g : Point K n) : Continuous fun k ↦ (eval g (f k)).down :=
    (X.read.vector x).1.continuous.comp
      ((continuous_const.mul (continuous_subtype_val.comp hp)).prodMk continuous_const)
  exact all_coefficients f eval sep he (ℓ.comp D.subtype)

theorem detected (ha : Admissibility X.minimal)
    (h : SimplePart X.minimal.rotate E) (hf : FiniteDimensional Coefficient.{u} E)
    (hc : ∀ g, AtInfinity.Commutes A (X.minimal.space.action g)) :
    Detected A X.minimal.rotate E := by
  obtain ⟨y,hy,hy₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.1
  obtain ⟨L,hL⟩ := ha.smooth y
  let U : Submodule Coefficient.{u} X.V := FixSpace (X.minimal.space.action.comp L.product.subtype)
  let H : Submodule Coefficient.{u} (E →ₗ[Coefficient.{u}] X.V) := homs h.2.1 U
  letI : Module.Finite Coefficient.{u} H := ha.types E h hf L
  let f : (↥H ⊗[Coefficient.{u}] E) →ₗ[Coefficient.{u}] X.V := TensorProduct.lift H.subtype
  refine ⟨LinearMap.range f,Module.Finite.range _,fun T ht hc' z hz ↦ ?_⟩
  have htk : T.comp E.subtype ∈ homs h.2.1 ⊤ :=
    ⟨fun k u ↦ ht k u.val,fun _ ↦ Submodule.mem_top⟩
  have hu : Preserved X.minimal.rotate U := by
    intro k x hx g
    exact (ha.model.commute g.val k x).trans (congrArg (X.minimal.rotate k) (hx g))
  have he : T.comp E.subtype ∈ H := by
    apply whole_type h hu (z:=⟨y,hy⟩) hy₀ htk
    intro g
    exact (hc' _ (hc g.val) (fun k z ↦ ha.model.commute g.val k z) y).symm.trans
      (congrArg T (hL g.val g.prop))
  exact ⟨(⟨T.comp E.subtype,he⟩:H) ⊗ₜ[Coefficient.{u}] (⟨z,hz⟩:E),rfl⟩

theorem exists_simple (ha : Admissibility X.minimal)
    (p : Adelic.unitary K n →* Adelic.unitary K n) (hp : Continuous p)
    (hc : ∀ g, AtInfinity.Commutes A (X.minimal.space.action g))
    (hj : AtInfinity.Joint A) (hs : Splits A X.minimal.rotate (X.minimal.rotate.comp p)) :
    ∃ M, AtInfinity.Simple A M := by
  haveI : Nontrivial X.V := Submodule.nontrivial_iff_ne_bot.mpr X.minimal.nonzero
  haveI : IsAlgClosed Coefficient.{u} := LocalWD.copyClosed
  haveI := compact_unitary K n
  obtain ⟨E,hE,hf⟩ := finite_type ha.finite
  obtain ⟨D,hd,hs',hfd⟩ := AtInfinity.inside (X.minimal.rotate.comp p) hE.1 hf
    (fun k ↦ hE.2.1 (p k))
  exact one_factor hj hs' hfd hd (bounded_motions ha p hp) hs (detected ha hE hf hc)

end LocalArch
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIAAllFlows
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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


namespace LocalArch
open BUFM.Jacquet.Whittaker.AtInfinity
open TopologicalSpace
set_option linter.unusedSectionVars false

open ArchAtPlace
variable {S T : Set (InfinitePlace K)} {v w : InfinitePlace K}
    {x y : Factor K n}
variable {X : IntegralSpace K n}
open BUFM.Jacquet.Whittaker

open SmoothTest
variable {ω : Idelic K →* ℂˣ}
variable {M : Submodule Coefficient.{u} X.V}

theorem all_directions (h : Central X.V ω)
    (hs : ∀ (v : InfinitePlace K) (r : Flow K n), r.support {v} →
      ∀ z ∈ M, X.minimal.direction r.toArc z ∈ M) :
    ∀ (r : Arc K n), ∀ z ∈ M, X.minimal.direction r z ∈ M := by
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,X.positive⟩⟩⟩
  choose D hd using fun (z : X.V) (d : Factor K n) (b : FiniteGL K n) ↦
    (placesModel K).common_derivative (X.read.slice_tests h b)
      (fun a ↦ (z.val a b).down) ⟨z,rfl⟩ d
  intro r z hz
  let P := fun v : Tangent K n ↦ ∃ y ∈ M, ∀ d b, (y.val d b).down = D z d b v
  have h0 : P 0 := ⟨0,M.zero_mem,fun d b ↦ (map_zero _).symm⟩
  have hA : ∀ v w, P v → P w → P (v+w) := by
    rintro v w ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    refine ⟨x+y,M.add_mem hx hy,fun d b ↦ ?_⟩
    rw [map_add,← ex,← ey]
    rfl
  have hS (v : InfinitePlace K) (a : Flow K n) (ha : a.support {v}) : P (vel a.toArc) := by
    refine ⟨X.minimal.direction a.toArc z,hs _ _ ha _ hz,fun d b ↦ ?_⟩
    exact ((X.minimal.derive a.toArc z).choose_spec d b).unique
      (hd z d b a.path _ a.start (vel_derivative _))
  have hP : P (vel r) := by
    rw [← vel_compatible]
    apply (placesModel K).all_by_axes _ h0 hA
    · intro p v hp hs'
      obtain ⟨a,rfl⟩ := axial hp hs'
      exact cover_velocities _ h0 hA hS a
    intro p v hp hu
    choose u hu using hu
    let c (t : ℝ) := (ω (1,coordinates (u t))).val
    have e (x : X.V) (d : Factor K n) (b : FiniteGL K n) (t : ℝ) :
        (x.val (d*p t) b).down = c t * (x.val d b).down := by
      rw [hu]
      have he := h.action (u t) 1 x (d,b)
      rw [map_one,Prod.mk_mul_mk,mul_one] at he
      exact congrArg ULift.down he
    obtain ⟨x,⟨d,b⟩,hx⟩ := nonzero_value X.minimal
    have hx' : (x.val d b).down ≠ 0 := fun he ↦ hx (ULift.ext _ _ he)
    let a := D x d b v / (x.val d b).down
    have hc : HasDerivAt c a 0 := by
      apply ((hd x d b p _ hp.start ((placesModel K).axis_velocity hp)).div_const
        ((x.val d b).down)).congr_of_eventuallyEq
      filter_upwards with t
      rw [e,mul_div_cancel_right₀ _ hx']
    refine ⟨complexLift.{u} a • z,M.smul_mem _ hz,fun g m ↦ ?_⟩
    have ht := hd z g m p _ hp.start ((placesModel K).axis_velocity hp)
    simp_rw [e] at ht
    exact (hc.mul_const _).unique ht
  obtain ⟨y,hy,ey⟩ := hP
  suffices X.minimal.direction r z = y by rwa [this]
  apply Subtype.ext
  funext d b
  apply ULift.ext
  rw [ey]
  exact ((X.minimal.derive r z).choose_spec d b).unique
    (hd z d b _ _ r.start (vel_derivative r))

theorem all_rotations
    (hs : ∀ (v : InfinitePlace K) (k : Adelic.unitary K n), On {v} k.val →
      ∀ z ∈ M, X.minimal.rotate k z ∈ M) :
    ∀ (k : Adelic.unitary K n), ∀ z ∈ M, X.minimal.rotate k z ∈ M := by
  intro k z hz
  have e (s : Finset (InfinitePlace K)) : X.minimal.rotate (slotK s k) z ∈ M := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty,show slotK ∅ k = 1 from
        Subtype.ext (slot_empty k.val),map_one]
      exact hz
    | @insert v s hv ih =>
      have hh : Disjoint {v} (s : Set (InfinitePlace K)) := Set.disjoint_singleton_left.mpr hv
      rw [Finset.coe_insert,← Set.singleton_union,show slotK ({v} ∪ (s : Set (InfinitePlace K))) k =
        slotK {v} k * slotK s k from Subtype.ext (slot_union _ hh),map_mul]
      exact hs v _ (slot_on _ k.val) _ ih
  simpa only [Finset.coe_univ,show slotK Set.univ k = k from Subtype.ext (slot_univ k.val)]
    using e Finset.univ

end LocalArch
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- RedIAOperators
section




set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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


namespace LocalArch
open BUFM.Jacquet.Whittaker.AtInfinity
open TopologicalSpace
set_option linter.unusedSectionVars false

open ArchAtPlace
variable {S T : Set (InfinitePlace K)} {v w : InfinitePlace K}
    {x y : Factor K n}
variable {X : IntegralSpace K n}
open BUFM.Jacquet.Whittaker

open SmoothTest
variable {ω : Idelic K →* ℂˣ}
variable {M : Submodule Coefficient.{u} X.V}

abbrev Op (X : IntegralSpace K n) := Module.End Coefficient.{u} X.V

def gens (X : IntegralSpace K n) (S : Set (InfinitePlace K)) : Set (Op X) :=
  {f | (∃ k : Adelic.unitary K n, On S k.val ∧ f = X.minimal.rotate k) ∨
       (∃ r : Flow K n, r.support S ∧ f = X.minimal.direction r.toArc)}

def operators (X : IntegralSpace K n) (S : Set (InfinitePlace K)) :
    Subalgebra Coefficient.{u} (Op X) := Algebra.adjoin _ (gens X S)

theorem op_rotation {k : Adelic.unitary K n} (hk : On S k.val) :
    X.minimal.rotate k ∈ operators X S :=
  Algebra.subset_adjoin (show _ ∈ gens X S from Or.inl ⟨k,hk,rfl⟩)

theorem op_direction {r : Flow K n} (hr : r.support S) :
    X.minimal.direction r.toArc ∈ operators X S :=
  Algebra.subset_adjoin (show _ ∈ gens X S from Or.inr ⟨r,hr,rfl⟩)

theorem keeps_of_gens
    (hk : ∀ k : Adelic.unitary K n, On S k.val → ∀ z ∈ M, X.minimal.rotate k z ∈ M)
    (hd : ∀ r : Flow K n, r.support S → ∀ z ∈ M, X.minimal.direction r.toArc z ∈ M) :
    Keeps (operators X S) M := by
  intro f hf
  exact Algebra.adjoin_induction (R:=Coefficient.{u}) (s:=gens X S)
    (p:=fun g _ ↦ ∀ z ∈ M, g z ∈ M)
    (by rintro _ (⟨k,h,rfl⟩|⟨r,h,rfl⟩);exact hk k h;exact hd r h)
    (fun c z hz ↦ M.smul_mem c hz)
    (fun _ _ _ _ h g z hz ↦ M.add_mem (h z hz) (g z hz))
    (fun _ _ _ _ h g z hz ↦ h _ (g z hz)) hf

theorem commutes_of_gens {f : Op X} (h : ∀ g ∈ gens X S, ∀ z, f (g z) = g (f z)) :
    AtInfinity.Commutes (operators X S) f := by
  intro g hg
  exact Algebra.adjoin_induction (R:=Coefficient.{u}) (s:=gens X S)
    (p:=fun g _ ↦ ∀ z, f (g z) = g (f z)) h
    (fun c z ↦ map_smul f c z)
    (fun a b _ _ u v z ↦ (map_add f (a z) (b z)).trans (congrArg₂ (·+·) (u z) (v z)))
    (fun a b _ _ u v z ↦ (u (b z)).trans (congrArg a (v z))) hg

theorem rotation_direction (h : Disjoint S T) {k : Adelic.unitary K n} (hk : On S k.val)
    {r : Flow K n} (hr : r.support T) (z : X.V) :
    X.minimal.rotate k (X.minimal.direction r.toArc z) =
    X.minimal.direction r.toArc (X.minimal.rotate k z) := by
  apply Subtype.ext
  funext d b
  apply ULift.ext
  have e := (X.minimal.derive r.toArc z).choose_spec (d*k.val) b
  apply e.unique
  apply ((X.minimal.derive r.toArc (X.minimal.rotate k z)).choose_spec d b).congr_of_eventuallyEq
  filter_upwards with t
  change (z.val (d*k.val*r.path t) b).down = (z.val (d*r.path t*k.val) b).down
  rw [mul_assoc,mul_assoc,On.commute h hk (hr t)]

theorem op_commutes (h : Disjoint S T) (f : Op X) (hf : f ∈ operators X S) :
    AtInfinity.Commutes (operators X T) f := by
  apply commutes_of_gens
  intro g hg z
  symm
  refine commutes_of_gens (f:=g) (S:=S) ?_ f hf z
  rintro _ (⟨k,hk,rfl⟩|⟨r,hr,rfl⟩) z
  · rcases hg with ⟨j,hj,rfl⟩|⟨q,hq,rfl⟩
    · have e : j*k = k*j := Subtype.ext (On.commute h.symm hj hk)
      exact congrArg (fun a : Op X ↦ a z)
        ((map_mul X.minimal.rotate j k).symm.trans
          ((congrArg X.minimal.rotate e).trans (map_mul _ _ _)))
    exact (rotation_direction h hk hq z).symm
  rcases hg with ⟨j,hj,rfl⟩|⟨q,hq,rfl⟩
  · exact rotation_direction h.symm hj hr z
  exact Flow.exchange h.symm hq hr X z

theorem op_finite (ha : Admissibility X.minimal) (g : FiniteGL K n) :
    AtInfinity.Commutes (operators X S) (X.minimal.space.action g) := by
  apply commutes_of_gens
  rintro _ (⟨k,hk,rfl⟩|⟨r,hr,rfl⟩) z
  · exact ha.model.commute g k z
  exact (ha.model.differential _ ⟨r.toArc,rfl⟩ g z).symm

theorem op_splits (X : IntegralSpace K n) (S : Set (InfinitePlace K)) :
    Splits (operators X S) X.minimal.rotate (X.minimal.rotate.comp (slotK S)) := by
  refine ⟨fun k ↦ op_rotation (k:=slotK S k) (slot_on _ k.val),fun k ↦ ?_⟩
  refine ⟨X.minimal.rotate (slotK Sᶜ k),
    op_commutes disjoint_compl_left _ (op_rotation (k:=slotK Sᶜ k) (slot_on _ k.val)),fun z ↦ ?_⟩
  have e : k = slotK S k * slotK Sᶜ k := Subtype.ext (slot_parts _ _)
  exact congrArg (fun a : Op X ↦ a z) ((congrArg X.minimal.rotate e).trans (map_mul _ _ _))

end LocalArch
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end
