import CoreBatch19326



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

open Rankin.Chamber BUFM.Fourier Ascent.Nest Angular Rankin.Tests.Line
variable {S : Set (Place K)} {m r : ℕ} {h : n ≤ m} {p : Ix.{u} n} {j : Ix.{u} m}
  {a c : Ambient K n} {b d : Ambient K m} {Y : ClassicalSpace K m}
  {B : Fin (r+1) → Track K m} (P : Fin (r+1) → Film K m) (W : Periodic.Window)

lemma dual_unitary (h : OnUnitarySpectrum Y) : OnUnitarySpectrum Y.dual := by
  obtain ⟨chi,hchi,hu⟩ := h
  refine ⟨_,Mirror.dual_central hchi,fun x ↦ ?_⟩
  rw [MonoidHom.inv_apply,Units.val_inv_eq_inv_val,norm_inv,hu,inv_one]

lemma mixed_support (h : n ≤ m) (hm : n < m) (A : Seed Y S) (hb : Tuned S b)
    (hd : Standard S d) (hB : ConstantFinite B) (a c : Ambient K n)
    (x : X.V) (t : ℝ) (g : Ambient K n)
    (hne : tilted h W a b c d B P x A.vector t g ≠ 0) :
    ∃ l : Exponents S n, g ∈ Sector l := by
  by_contra hno
  have he (z u : Fin (r+1) → Variables K m) :
      wh A.vector (b * grow h g * run B d z u) = 0 := by
    rw [mul_assoc]
    exact by_contra fun e ↦ hno (large_wh h hm A hb (run_standard hd hB z u) e)
  apply hne
  simp only [tilted,response,spread,blend,he,mul_zero,integral_zero,map_zero]

lemma mixed_extract (h : n ≤ m) (A : Seed Y S) (hb : Tuned S b) (hd : Standard S d)
    (hB : ConstantFinite B) (hY : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility Y.discrete.toMinimal)
    (hw : Spherical Y S) (l : Exponents S n) (g : Ambient K n) (hg : Standard S g) :
    response B P d wh A.vector (b*grow h (diag n l*g)) =
      (A.coefficient l * delta m l) * response B P d wh A.vector (b*grow h g) := by
  rw [map_mul,grow_diag]
  simp only [response,spread,blend,←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ integral_congr_ae (Eventually.of_forall fun u ↦ by
    dsimp only
    rw [mul_assoc b _ (run _ _ _ _),mul_assoc _ _ (run _ _ _ _),mul_assoc b (grow _ _) _,
      extract A hb hY hw ((grow_standard h hg).mul (run_standard hd hB z u)) h,mul_left_comm])

lemma mixed_step (A : Seed X S) (D : Seed Y S) (E : Seed Y.dual S)
    (hc : Coupled S h p a b) (ha : Standard S c) (hd : Standard S d) (hB : ConstantFinite B)
    (hX : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility X.discrete.toMinimal) (hY : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility Y.discrete.toMinimal)
    (hD : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility Y.dual.discrete.toMinimal)
    (hy : OnUnitarySpectrum Y) (hz : Spherical X S) (hw : Spherical Y S)
    (t : ℝ) (l : Exponents S n) (g : Ambient K n) (hg : Standard S g) :
    (Real.exp (totalCost n l):ℂ) * tilted h W a b c d B P A.vector E.vector t (diag n l*g) =
      A.coefficient l * D.coefficient l * tilted h W a b c d B P A.vector E.vector (t-height l) g := by
  have he : Periodic.level (diag n l) = height l := level_height le_rfl l
  rw [tilted,tilted,incline,incline,level_add,he,
    show Periodic.level a + (height l + Periodic.level g) - t =
      Periodic.level a + Periodic.level g - (t-height l) by ring,
    show excess n m * (Periodic.level a + (height l + Periodic.level g)) =
      excess n m * height l + excess n m * (Periodic.level a + Periodic.level g) by ring,
    Real.exp_add,Complex.ofReal_mul,mul_assoc (diag n l) g c,
    extract A hc.small.tuned hX hz (hg.mul ha) le_rfl,
    mixed_extract P h E hc.large hd hB hD hw.dual l g hg,
    map_mul,map_mul,delta_conj,paired_coefficient hy hY hD hw D E h,starRingEnd_self_apply]
  conv_rhs => rw [←one_mul (A.coefficient l * _ * _),←delta_balance n l]
  rw [←shift_delta h l]
  ring

theorem mixed_fiber (F : Ascent.Cell K n) (U : Rankin.Stages.Window (F.Q 1))
    (A : Seed X S) (D : Seed Y S) (E : Seed Y.dual S)
    (hc : Coupled S h p a b) (ha : Standard S c) (hd : Standard S d)
    (hj : idx j = n) (hB : ConstantFinite B) (hR : ∃ R, B (Fin.last r) = innerArc j R)
    (he : Periodic.level c = 0)
    (hX : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility X.discrete.toMinimal) (hY : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility Y.discrete.toMinimal)
    (hD : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility Y.dual.discrete.toMinimal)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y) (hz : Spherical X S) (hw : Spherical Y S) :
    Fiber A D (U.base (Periodic.haar K n)) (tilted h W a b c d B P A.vector E.vector) where
  inv := inv_tilted P W hc hB _ _
  meas t := (cont_tilted P W h (dual_unitary hy) A.vector E.vector t).measurable
  int := (tilted_estimate P W F U hc hj hB hR hx (dual_unitary hy) he _ _ _).1
  supp := mixed_support P W h (hj ▸ (show idx j < m from j.down.isLt)) E hc.large hd hB a c _
  localize := mixed_step P W A D E hc ha hd hB hX hY hD hy hz hw

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

