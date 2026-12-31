import CoreBatch19281



set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier
namespace Angular
open scoped FourierTransform RealInnerProductSpace
open Rankin.Harmonic
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
variable {m : ℕ} (T : Test K n) (W : Periodic.Window) (L : Arch K n →L[ℝ] V)
    (B : Fin (m+1) → Arc K n V) (P : Fin (m+1) → Window V)
    (d : Ambient K n)

lemma folded_expand (p : Ix.{u} n) (a b : Ambient K n) (x : X.V) (y : Y.V)
    (t : ℝ) (g : Ambient K n) :
    folded T W L B P d p a b x y t g = ∫ z : Fin (m+1) → V,
      conj (modulate (center L p g) (z (Fin.last m))) * (∫ u : Fin (m+1) → V,
        conj (tensor P z u) * same T p W a b (run B d z u) x y t g) := by
  simp only [folded_formula,cut,spread,blend,←integral_conj,map_mul,←integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z ↦ ?_
  simp only [same,densityAt,mul_assoc]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only;ring)

lemma folded_invariant {p : Ix.{u} n} (hp : idx p+1=n) {a : Ambient K n}
    (ha : CyclicForms.Journal.PrimeEval.Terminal.Flat a) (b : Ambient K n)
    (x : X.V) (y : Y.V) (t : ℝ) :
    CyclicForms.Journal.PrimeEval.Terminal.Invariant (folded T W L B P d p a b x y t) := by
  intro r hr g
  rw [folded_expand,folded_expand]
  have he : center L p (r*g) = center L p g := by rw [center,upper_row hr hp];rfl
  simp only [he,same,density_invariant T hp ha _ _ _ x y r hr g]

lemma arch_row (p : Ix.{u} n) (g : Ambient K n) :
    arch (g.val p) = (split K n g).1.val p := rfl
end Angular
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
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


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal
open Angular
universe q
variable {V : Type q} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
variable {m : ℕ} {S : Set (Place K)} {a b c : Ambient K n} {p : Ix.{u} n}
    {Y : ClassicalSpace K n} {T : Periodic.Test K n} (W : Periodic.Window)
    (L : Arch K n →L[ℝ] V) {R : Fin (m+1) → Angular.Arc K n V}
    (P : Fin (m+1) → Angular.Window V)

lemma run_standard (hc : Standard S c) (hR : ConstantFinite R)
    (t u : Fin (m+1) → V) : Standard S (run R c t u) := by
  have H (k : ℕ) : Standard S (Angular.chain R c t u k) := by
    induction k with
    | zero => exact hc
    | succ k ih =>
      rw [Angular.chain]
      split
      · refine Standard.mul (Standard.pure ?_) ih
        rw [Pure,Angular.Arc.atPoint,map_mul,Prod.snd_mul,(hR _ _).1,one_mul]
        exact congrArg Prod.snd ((Periodic.split K n).apply_symm_apply (_,1))
      exact ih
  exact H _

lemma folded_support (A : Seed X S) (ha : Aligned S p a) (hT : Basic S p T)
    (hb : Standard S b) (c : Ambient K n) (y : Y.V) (t : ℝ) (g : Ambient K n)
    (hne : folded T W L R P c p a b A.vector y t g ≠ 0) :
    ∃ l : Exponents S n, g ∈ Sector l := by
  have ht : T.eval (g.val p) ≠ 0 := fun he ↦ hne (by rw [folded_formula,he];simp)
  have hw : wh A.vector (a*(g*b)) ≠ 0 := fun he ↦ hne (by rw [folded_formula,he];simp)
  obtain ⟨l,hl⟩ := road_wh A ha.tuned (last_max ha.last) ((hT.support g ht).mul hb) hw
  exact ⟨l,by simpa only [mul_inv_cancel_right] using sector_right hl hb.inv⟩

lemma center_diag (p : Ix.{u} n) (g : Ambient K n) (l : Exponents S n) :
    center L p (diag n l * g) = center L p g := by
  rw [center,center,arch_row,arch_row,map_mul,Prod.fst_mul,diag_arch,one_mul]

lemma folded_step (A : Seed X S) (B : Seed Y S) (D : Seed Y.dual S)
    (ha : Aligned S p a) (hT : Basic S p T) (hb : Standard S b) (hc : Standard S c)
    (hX : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility X.discrete.toMinimal) (hY : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility Y.discrete.toMinimal)
    (hD : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility Y.dual.discrete.toMinimal) (hR : ConstantFinite R)
    (hy : OnUnitarySpectrum Y) (hz : Spherical X S) (hw : Spherical Y S)
    (t : ℝ) (l : Exponents S n) (g : Ambient K n) (hg : Standard S g) :
    (Real.exp (totalCost n l):ℂ) * folded T W L R P c p a b A.vector B.vector t (diag n l*g) =
      A.coefficient l * D.coefficient l * folded T W L R P c p a b A.vector B.vector (t-height l) g := by
  rw [folded_expand,folded_expand,center_diag]
  simp only [←integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun v ↦ ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun u ↦ by
    have he := equal_step A B D ha hT hb (run_standard hc hR v u) hX hY hD hy hz hw W t l g hg
    dsimp only
    linear_combination conj (modulate (center L p g) (v (Fin.last m))) * conj (tensor P v u) * he

theorem folded_fiber (F : Ascent.Cell K n) (U : Rankin.Stages.Window (F.Q 1))
    (A : Seed X S) (B : Seed Y S) (D : Seed Y.dual S)
    (ha : Aligned S p a) (hT : Basic S p T) (hb : Standard S b) (hc : Standard S c)
    (hX : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility X.discrete.toMinimal) (hY : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility Y.discrete.toMinimal)
    (hD : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility Y.dual.discrete.toMinimal) (hR : ConstantFinite R) (h₀ : Nonnegative T)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y) (hz : Spherical X S) (hw : Spherical Y S) :
    Fiber A D (U.base (Periodic.haar K n)) (folded T W L R P c p a b A.vector B.vector) where
  inv t := folded_invariant T W L R P c ha.last ha.keeps.1 b A.vector B.vector t
  meas t := by
    have hc := (folded_cont T W L R P c p a b hy A.vector B.vector).comp
      (show Continuous (fun g : Ambient K n ↦ (t,g)) from continuous_const.prodMk continuous_id)
    exact hc.measurable
  int t := folded_integrable F U T W L R P c ha.last ha.keeps hR h₀ hx hy A.vector B.vector b t
  supp := folded_support W L P A ha hT hb c B.vector
  localize := folded_step W L P A B D ha hT hb hc hX hY hD hR hy hz hw
end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

