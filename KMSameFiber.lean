import CoreBatch19250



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
open Jacquet.Parabolic.Blocks
open Rankin.Chamber
variable {P : Panel.Place.{u}} {D : P.Valuation} {g : GL (Ix.{u} n) P.F}
  {α β : Ix.{u} n → ℤ}

open Rankin.Stages AdditiveBox BUFM.Fourier
variable {S : Set (Place K)} {a b c : Ambient K n} {p : Ix.{u} n}
    {Y : ClassicalSpace K n} {T : Periodic.Test K n}

structure Basic (S : Set (Place K)) (p : Ix.{u} n) (T : Periodic.Test K n) : Prop where
  support : ∀ g : Ambient K n, T.eval (g.val p) ≠ 0 → Road S p g
  invariant : ∀ (l : Exponents S n) (g : Ambient K n), Standard S g →
    T.eval ((diag n l*g).val p) = T.eval (g.val p)

lemma Road.mul {b : Ambient K n} (hg : Road S p b) (ha : Standard S a) : Road S p (b*a) := by
  intro v i
  rw [map_mul,Units.val_mul,Matrix.mul_apply]
  exact (panel v.val).O.sum_mem fun j _ ↦
    (panel v.val).O.mul_mem (hg v j) ((hyp_iff.mp (ha v)).1 _ _)

lemma supported (A : Seed X S) (ha : Aligned S p a) (hT : Basic S p T) (hb : Standard S b)
    (W : Periodic.Window) (c : Ambient K n) (y : Y.V) (t : ℝ) (g : Ambient K n)
    (hne : Ascent.same T p W a b c A.vector y t g ≠ 0) : ∃ l : Exponents S n, g ∈ Sector l := by
  have ht : T.eval (g.val p) ≠ 0 := fun he ↦ hne (by simp only [Ascent.same,densityAt,he,mul_zero,zero_mul])
  have hw : wh A.vector (a*(g*b)) ≠ 0 := fun he ↦ hne (by
    simp only [Ascent.same,densityAt,he,mul_zero,zero_mul])
  obtain ⟨l,hl⟩ := road_wh A ha.tuned (last_max ha.last) ((hT.support g ht).mul hb) hw
  exact ⟨l,by simpa only [mul_inv_cancel_right] using sector_right hl hb.inv⟩

lemma equal_step (A : Seed X S) (B : Seed Y S) (D : Seed Y.dual S)
    (ha : Aligned S p a) (hT : Basic S p T) (hb : Standard S b) (hc : Standard S c)
    (hX : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility X.discrete.toMinimal) (hY : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility Y.discrete.toMinimal)
    (hD : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility Y.dual.discrete.toMinimal)
    (hy : OnUnitarySpectrum Y) (hz : Spherical X S) (hw : Spherical Y S)
    (W : Periodic.Window) (t : ℝ) (l : Exponents S n) (g : Ambient K n) (hg : Standard S g) :
    (Real.exp (totalCost n l):ℂ) * Ascent.same T p W a b c A.vector B.vector t (diag n l*g) =
      A.coefficient l * D.coefficient l * Ascent.same T p W a b c A.vector B.vector (t-height l) g := by
  have he : Periodic.level (diag n l) = height l := level_height le_rfl l
  rw [Ascent.same,Ascent.same,densityAt,densityAt,level_add,he,
    show Periodic.level a + (height l + Periodic.level g) - t =
      Periodic.level a + Periodic.level g - (t-height l) by ring,
    hT.invariant _ _ hg,mul_assoc (diag n l) g b,mul_assoc (diag n l) g c,
    extract A ha.tuned hX hz (hg.mul hb) le_rfl,extract B ha.tuned hY hw (hg.mul hc) le_rfl,
    map_mul,map_mul,delta_conj,paired_coefficient hy hY hD hw B D le_rfl]
  conv_rhs => rw [←one_mul (A.coefficient l * _ * _),←delta_balance n l]
  ring

variable (F : Ascent.Cell K n) (U : Rankin.Stages.Window (F.Q 1))

theorem same_fiber (A : Seed X S) (B : Seed Y S) (D : Seed Y.dual S)
    (ha : Aligned S p a) (hT : Basic S p T) (hb : Standard S b) (hc : Standard S c)
    (he : Periodic.level b = 0)
    (hX : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility X.discrete.toMinimal) (hY : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility Y.discrete.toMinimal)
    (hD : BUFM.PositiveBG.Published.CuspidalModel.Adelic.Admissibility Y.dual.discrete.toMinimal)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y) (hz : Spherical X S) (hw : Spherical Y S)
    (W : Periodic.Window) :
    Fiber A D (U.base (Periodic.haar K n)) (Ascent.same T p W a b c A.vector B.vector) where
  inv t := density_invariant T ha.last ha.keeps.1 _ _ _ _ _
  meas t := (density_measurable T p (shifted_weight W t).1 _ _ _ _ _).measurable
  int t := F.density_integrable U T ha.last ha.keeps he (shifted_weight W t) hx hy _ _ _
  supp := supported A ha hT hb W c B.vector
  localize := equal_step A B D ha hT hb hc hX hY hD hy hz hw W

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end
