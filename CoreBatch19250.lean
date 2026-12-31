import CoreBatch19224
import CoreBatch10892
import BasedCuts
import CoreBatch16143
import CoreBatch10692
import CoreBatch16135
import CoreBatch10719


-- KMAlign
section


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

open AdditiveBox Rankin.Stages BUFM.Fourier
variable {S : Set (Place K)} {a b : Ambient K n} {p : Ix.{u} n}

def Keeps (p : Ix.{u} n) (a : Ambient K n) :=
  Flat a ∧ ∀ g : Ambient K n, (a*g).val p = g.val p

lemma Keeps.one (K : Type u) [Field K] [NumberField K] (p : Ix.{u} n) : Keeps p (1:Ambient K n) :=
  ⟨Flat.one _ _,fun g ↦ by rw [one_mul]⟩

lemma Keeps.mul (ha : Keeps p a) (hb : Keeps p b) : Keeps p (a*b) :=
  ⟨ha.1.mul hb.1,fun g ↦ by rw [mul_assoc,ha.2,hb.2]⟩

lemma keeps_dilation (v : Place K) (p : Ix.{u} n) (hp : idx p +1=n) (c : (panel v).Fˣ) :
    Keeps p (placeIn v n (dilation (panel v) c n)) := by
  refine ⟨flat_at _ _,fun g ↦ funext fun i ↦ ?_⟩
  let t := fun i : Ix.{u} n ↦ c^i.down.rev.val
  have h : t p = 1 := by
    rw [show t p = c^p.down.rev.val from rfl,Fin.val_rev,show p.down.val+1=n from hp,Nat.sub_self,pow_zero]
  have he : (atFinite v (t p)).val = 1 := by
    rw [h]
    change (1,(slot v 1).val) = _
    rw [map_one];rfl
  have hg : (placeIn v n (dilation (panel v) c n)).val =
      Matrix.diagonal (fun i ↦ (atFinite v (t i)).val) := global_torus v t
  rw [Units.val_mul,hg,diagonal_mul,he,one_mul]

lemma assemble_kept (p : Ix.{u} n) (f : ∀ v : Place K, LocalGL n v) (s : Finset (Place K))
    (h : ∀ v ∉ s, f v = 1) (hk : ∀ v, Keeps p (placeIn v n (f v))) :
    ∃ a : Ambient K n, Keeps p a ∧ (Periodic.split K n a).1 = 1 ∧ ∀ v, entry v n a = f v := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨1,Keeps.one _ _,by simp,fun v ↦ by rw [map_one,h v (by simp)]⟩
  | @insert v s hv ih =>
    let f' := fun w ↦ if w = v then (1:LocalGL n w) else f w
    have he (w : Place K) (hw : w ∉ s) : f' w = 1 := by
      unfold f';split
      · rfl
      next e => exact h w (by simp [hw,e])
    obtain ⟨r,hs,hr,e⟩ := ih f' he fun w ↦ by
      unfold f';split
      · rw [map_one];exact Keeps.one _ _
      exact hk w
    refine ⟨placeIn v n (f v)*r,(hk _).mul hs,?_,fun w ↦ ?_⟩
    · rw [map_mul,placeIn,MonoidHom.comp_apply,split_finite,Prod.fst_mul,hr,mul_one]
    rw [map_mul,e];by_cases hw : w=v
    · subst w;rw [entry_here,he v hv,mul_one]
    rw [entry_away hw,one_mul]
    exact if_neg hw

structure Aligned (S : Set (Place K)) (p : Ix.{u} n) (a : Ambient K n) : Prop where
  last : idx p + 1 = n
  tuned : Tuned S a
  keeps : Keeps p a
  arch : (Periodic.split K n a).1 = 1
  bad : ∀ v ∈ S, entry v n a = 1

theorem aligned_exists (S : Set (Place K)) (p : Ix.{u} n) (hp : idx p+1=n) :
    ∃ a : Ambient K n, Aligned S p a := by
  obtain ⟨s,c,hc,h⟩ := conductor_family K
  let f := fun v ↦ if v ∈ S then (1:LocalGL n v) else dilation (panel v) (c v) n
  have he (v : Place K) (hv : v ∉ s) : f v = 1 := by
    have hd : (fun i : Ix.{u} n ↦ (c v)^i.down.rev.val) = 1 := funext fun i ↦ by rw [h v hv,one_pow];rfl
    simp only [f,dilation,hd,map_one,ite_self]
  obtain ⟨a,hk,ha,hv⟩ := assemble_kept p f s he (fun v ↦ by
    unfold f;split
    · rw [map_one]; exact Keeps.one _ _
    exact keeps_dilation v p hp _)
  exact ⟨a,hp,fun v ↦ ⟨_,hc v.val,(hv v.val).trans (if_neg v.property)⟩,hk,ha,
    fun v he ↦ (hv v).trans (if_pos he)⟩
end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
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
open Jacquet.Parabolic.Blocks
open Rankin.Chamber
variable {P : Panel.Place.{u}} {D : P.Valuation} {g : GL (Ix.{u} n) P.F}
  {α β : Ix.{u} n → ℤ}

open Rankin.Stages
variable {m : ℕ} {Y : ClassicalSpace K m} {S : Set (Place K)}
   {f : ℝ → Ambient K n → ℂ}

def MainComponent (S : Set (Place K)) (μ : Measure (Ambient K n)) (f : ℝ → Ambient K n → ℂ)
    (t : ℝ) :=
  ∫ g in Sector (0:Exponents S n), f t g ∂μ

structure Fiber (A : Seed X S) (B : Seed Y S) (μ : Measure (Ambient K n))
    (f : ℝ → Ambient K n → ℂ) : Prop where
  inv : ∀ t, Invariant (f t)
  meas : ∀ t, Measurable (f t)
  int : ∀ t, Integrable (f t) μ
  supp : ∀ t g, f t g ≠ 0 → ∃ l : Exponents S n, g ∈ Sector l
  localize : ∀ t (l : Exponents S n) g, Standard S g →
    (Real.exp (totalCost n l):ℂ) * f t (diag n l * g) =
      A.coefficient l * B.coefficient l * f (t-height l) g

variable {A : Seed X S} {B : Seed Y S} {μ : Measure (Ambient K n)}

lemma Fiber.all_base (h : Fiber A B μ f) (t : ℝ) (l : Exponents S n)
    {g : Ambient K n} (hg : g ∈ Sector (0:Exponents S n)) :
    (Real.exp (totalCost n l):ℂ) * f t (diag n l * g) =
      A.coefficient l * B.coefficient l * f (t-height l) g := by
  obtain ⟨u,k,hu,hk,rfl⟩ := (sector_zero _).mp hg
  have e : diag n l * (u*k) = diag n l * u * (diag n l)⁻¹ * (diag n l*k) := by
    rw [mul_assoc (diag n l * u),inv_mul_cancel_left,mul_assoc]
  rw [e,h.inv t _ ((flat_diag _ _).upper hu),h.inv _ _ hu]
  exact h.localize t l k hk

lemma Fiber.evaluate (F : Ascent.Cell K n) (U : Rankin.Stages.Window (F.Q 1))
    (h : Fiber A B (U.base (Periodic.haar K n)) f) (hn : n ≤ m) :
    (fun t ↦ ∫ g, f t g ∂U.base (Periodic.haar K n)) =
      series A B (MainComponent S (U.base (Periodic.haar K n)) f) := by
  funext t
  rw [dissect F U (h.meas t) (h.int t) (h.inv t) (h.supp t)]
  unfold series sequence
  rw [min_eq_left hn]
  apply tsum_congr
  intro l
  dsimp only [MainComponent]
  rw [←integral_const_mul,←integral_const_mul]
  exact setIntegral_congr_fun (sector_open _).measurableSet fun g hg ↦ h.all_base t l hg

open Rankin.Tests.Line

theorem Fiber.packet (F : Ascent.Cell K n) (U : Rankin.Stages.Window (F.Q 1))
    (h : Fiber A B (U.base (Periodic.haar K n)) f) (hn : n ≤ m)
    (hk : CompactKernel (MainComponent S (U.base (Periodic.haar K n)) f))
    {φ : ℝ → ℂ} (hφ : Phase φ) {c : ℂ}
    (hc : Oscillatory (fun t ↦ ∫ g, f t g ∂U.base (Periodic.haar K n)) c φ)
    {P : Prop} (he : ¬P → (∀ t, φ t = 1) → c = 0) : Packet X Y S P := by
  rw [h.evaluate F U hn] at hc
  exact ⟨A,B,_,_,_,hk,hφ,hc,he⟩
end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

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

open CyclicForms.Journal.PrimeEval CyclicForms.Journal.PrimeEval.Terminal
variable {p : Ix.{u} n} {a b c : Ambient K n} {T : Periodic.Test K n} {W : Periodic.Window}

def densityAt (T : Periodic.Test K n) (p : Ix.{u} n) (w : ℝ → ℂ)
    (a b c : Ambient K n) (x : X.V) (y : Y.V) (g : Ambient K n) :=
  w (level a + level g) * T.eval (g.val p) * (wh x (a*(g*b)) * conj (wh y (a*(g*c))))

lemma density_measurable (T : Periodic.Test K n) (p : Ix.{u} n) {w : ℝ → ℂ}
    (hw : Continuous w) (a b c : Ambient K n) (x : X.V) (y : Y.V) :
    Continuous (densityAt T p w a b c x y) := by
  have hv : Continuous (fun g : Ambient K n ↦ g.val p) :=
    continuous_pi fun i ↦ Units.continuous_val.matrix_elem p i
  have hx := (wh_stage x).cont
  have hy := (wh_stage y).cont
  unfold densityAt
  exact ((hw.comp (continuous_const.add level_cont)).mul (T.continuous_eval.comp hv)).mul
    ((hx.comp (continuous_const.mul (continuous_id.mul continuous_const))).mul
    (Complex.continuous_conj.comp (hy.comp (continuous_const.mul (continuous_id.mul continuous_const)))))

lemma density_invariant (T : Periodic.Test K n) (hp : idx p+1=n) (ha : Flat a)
    (w : ℝ → ℂ) (b c : Ambient K n) (x : X.V) (y : Y.V) :
    Terminal.Invariant (densityAt T p w a b c x y) := by
  intro u hu g
  have hh (r : Ambient K n) : a*(u*g*r) = a*u*a⁻¹*(a*(g*r)) := by
    rw [mul_assoc (a*u),inv_mul_cancel_left,mul_assoc,mul_assoc]
  have hq : (datum K).phase (a*u*a⁻¹) * conj ((datum K).phase (a*u*a⁻¹)) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,show ‖(datum K).phase (a*u*a⁻¹)‖ = 1 from (datum K).unit _];simp
  rw [densityAt,densityAt,level_add,level_upper hu,zero_add,upper_row hu hp,hh,hh,
    wh_left x (ha.upper hu),wh_left y (ha.upper hu),map_mul,mul_mul_mul_comm
      ((datum K).phase _) _ (conj _) _,hq,one_mul]

lemma post_row (T : Periodic.Test K n) (p : Ix.{u} n) (g b : Ambient K n) :
    (T.post b⁻¹).eval ((g*b).val p) = T.eval (g.val p) := by
  rw [Test.post_eval]
  have he : move b⁻¹ ((g*b).val p) = ((g*b)*b⁻¹).val p := by
    funext i
    change ((g*b).val p ᵥ* (b⁻¹).val) i = _
    rw [Units.val_mul,Units.val_mul,Units.val_mul,vecMul,dotProduct,Matrix.mul_apply]
  rw [he,mul_inv_cancel_right]

lemma density_change (T : Periodic.Test K n) (ha : Keeps p a) (hb : level b = 0)
    (w : ℝ → ℂ) (c : Ambient K n) (x : X.V) (y : Y.V) (g : Ambient K n) :
    weighted (rowTest (T.post b⁻¹) p w) (raw x 1) (raw y (b⁻¹*c)) (a*g*b) =
      densityAt T p w a b c x y g := by
  rw [weighted,rowTest,Ascent.pair,raw,raw,densityAt,post_row,ha.2,
    level_add,hb,add_zero,level_add,mul_one,mul_assoc (a*g),mul_inv_cancel_left,mul_assoc a g b,mul_assoc a g c]

end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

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

open CyclicForms CyclicForms.Journal
open PrimeEval PrimeEval.Terminal
variable {p : Ix.{u} n} {a b c : Ambient K n}
namespace Cell

variable (F : Cell K n) (U : Rankin.Stages.Window (F.Q 1))
    (T : Periodic.Test K n) (hp : idx p+1=n) (ha : Keeps p a) (hb : level b = 0)
include hp ha hb

theorem density_transfer {w : ℝ → ℂ} (hw : Weight w)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (x : X.V) (y : Y.V) (c : Ambient K n) {r : ℝ} (hr : Rescale (F.Q 1) a r) :
    Integrable (densityAt T p w a b c x y) (U.base (Periodic.haar K n)) ∧
    (∫ g, weighted (rowTest (T.post b⁻¹) p w) (raw x 1) (raw y (b⁻¹*c)) g
      ∂U.base (Periodic.haar K n)) =
    (Real.exp r:ℂ) * ∫ g, densityAt T p w a b c x y g ∂U.base (Periodic.haar K n) := by
  have hs := rowTest_fixed (T.post b⁻¹) hp hw
  have hf := raw_stage x 1
  have hg := raw_stage y (b⁻¹*c)
  have hm := hs.measurable hf hg
  have hs' := hs.stationary hf hg F X.positive
  rw [F.J_final] at hs'
  have h := F.unfolded (T.post b⁻¹) (chart K n) hp hw hx hy x y 1 (b⁻¹*c)
  rw [F.J_final] at h
  have hi := Square.cross hs hf hg (h U).1 (h U).2.1
  have he := U.orbit_integral (μ:=Periodic.haar K n) b (F.Q_laws 1).1.symmetric hr hm hs'
  have hk := (U.orbit_integrable b (F.Q_laws 1).1.symmetric hr hm hs').mp hi
  simp only [density_change T ha hb] at he hk
  exact ⟨hk,he⟩

theorem density_integrable {w : ℝ → ℂ} (hw : Weight w)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (x : X.V) (y : Y.V) (c : Ambient K n) :
    Integrable (densityAt T p w a b c x y) (U.base (Periodic.haar K n)) := by
  obtain ⟨_,hr⟩ := ha.1.rescale F
  exact (F.density_transfer U T hp ha hb hw hx hy x y c hr).1

end Cell
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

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

open CyclicForms CyclicForms.Journal
open PrimeEval PrimeEval.Terminal
variable {p : Ix.{u} n} {a b c : Ambient K n}

def same (T : Periodic.Test K n) (p : Ix.{u} n) (W : Periodic.Window) (a b c : Ambient K n)
    (x : X.V) (y : Y.V) (t : ℝ) :=
  densityAt T p (fun s ↦ W.lifted (s-t)) a b c x y

lemma shifted_weight (W : Periodic.Window) (t : ℝ) : Weight (fun s ↦ W.lifted (s-t)) := by
  simpa only [sub_eq_add_neg] using W.weight.translate (-t)

variable (F : Cell K n) (U : Rankin.Stages.Window (F.Q 1))
    (T : Periodic.Test K n) (W : Periodic.Window) (hp : idx p+1=n) (ha : Keeps p a) (hb : level b = 0)

include hp ha hb in
theorem Cell.same_normalized (A B : IntegralSpace K n) (hg : growth A = growth B)
    (x : (Estimate.normalize A).V) (y : (Estimate.normalize B).V) :
    ∃ (φ : ℝ → ℂ) (h : Ambient K n → ℂ) (M : ℝ),
      Phase φ ∧ 0 ≤ M ∧ (¬ Isomorphic ⟨n,A⟩ ⟨n,B⟩ → (∀ t, φ t = 1) → ∀ c, h c = 0) ∧
      ∀ c : Ambient K n, ∀ t : ℝ, 0 ≤ t →
      ‖(∫ g, same T p W a b c x y t g ∂U.base (Periodic.haar K n)) -
        h c * Real.exp t * φ t‖ ≤ M := by
  have he := F.normalized_estimate (T.post b⁻¹) W hp
  rw [F.J_final] at he
  obtain ⟨φ,h,M,hφ,hM,hh,H⟩ := he U A B hg x y
  obtain ⟨r,hr⟩ := ha.1.rescale F
  let z := (Real.exp r:ℂ)⁻¹
  refine ⟨φ,fun c ↦ z*h (b⁻¹*c),‖z‖*M,hφ,mul_nonneg (norm_nonneg _) hM,?_,?_⟩
  · intro hn ht c;dsimp only;rw [hh hn ht,mul_zero]
  intro c t ht
  have hk := H (b⁻¹*c) t ht
  rw [chamber,(F.density_transfer U T hp ha hb (shifted_weight W t) (Estimate.norm_unitary A)
    (Estimate.norm_unitary B) x y c hr).2] at hk
  have hz : z * (Real.exp r:ℂ) = 1 := inv_mul_cancel₀ (by exact_mod_cast (Real.exp_pos r).ne')
  have hl := mul_le_mul_of_nonneg_left hk (norm_nonneg z)
  rw [←norm_mul,mul_sub,←mul_assoc,hz,one_mul,←mul_assoc z,←mul_assoc z] at hl
  exact hl

end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end



end


-- PencilPoleCircuit
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes NumberField
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial
open CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open IntegralLine
namespace Pole
variable {K : Type u} [Field K] [NumberField K]
    {m p : ℕ} [NeZero m] [Fact p.Prime] {U : Base K m}
    {P : PointedLine K m}

open CharacterPair CharacterPair.CyclicCover PadicInt PlaceRing
open Meridians Meridians.ComplexPoints
variable {β : AlgebraicClosure K →+* ℂ} (P : PointedLine K m)
    (s : Compass.AnalyticAt β m) (hm : 2 < m)

def around : P.pr.ker := transport ((Compass.standard P s hm).realize.circles P) ⟨infinity^m,closed_after m⟩

theorem circuit :
    Nonempty (AtInfinity (FieldView.identity K) (P.identify (around P s hm).val)) := by
  have h : Infinity.fixedLift (P.identify (around P s hm).val) := by
    intro B x
    exact (Compass.oriented P s hm).polygon.circuit P x
  exact (h.small.models.branches.common.inertia.local_points.overPole.onCompletions.rotations.test
    (FieldView.identity K)).puncture

variable {W L : Type u} [Fintype W] [DecidableEq W] [Field L] [NumberField L] [Algebra K L]
  {ρ : P.Γ →* Matrix W W ℤ_[p]} {v : Place L} {t : L}

include s hm in
theorem specialization
    (hρ : GroundLine.integralModels P ρ)
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))
    (Y : FieldView K L) (ht : t^m ≠ 1)
    (hv : ¬ Primes.below v ∣ m) (hp : Primes.below v ≠ p)
    (hx : atField v t ∉ (into (O v)).range) :
    ∃ w : RootIdeal L, Above w v ∧ ∃ d : ℕ, 0 < d ∧
      ∃ (g : inertia w) (u : P.Γ),
        ρ (P.sections.path Y t ht g.val) * ρ u = ρ u * (ρ (around P s hm).val)^d := by
  obtain ⟨ha⟩ := circuit P s hm
  exact pole_of_geometric hρ hc ha Y ht hv hp hx


end Pole
end BUFM.PoleProof
end


end


-- PencilPoleStalk
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes NumberField
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial
open CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open IntegralLine
namespace Pole
variable {K : Type u} [Field K] [NumberField K]
    {m p : ℕ} [NeZero m] [Fact p.Prime] {U : Base K m}
    {P : PointedLine K m}

open Meridians Meridians.ComplexPoints PadicInt PlaceRing
open BUFM.PositiveBG.Based CharacterPair
open IntegralLine.SeparateLevels IntegralLine.SeparateLevels.Levels
open IntegralLine.SeparateLevels.Levels.Transport
variable {β : AlgebraicClosure K →+* ℂ} {s : Compass.AnalyticAt β m}
    {hm : 2 < m} {W L : Type u} [Fintype W] [DecidableEq W] [Field L] [NumberField L] [Algebra K L]
    {V : Compass.Integral m W} {T : Levels β V p} {A : FiniteMonodromy P.Γ W p}
    {v : Place L} {t : L}
set_option maxHeartbeats 3200000

theorem integral (e : marks T s hm P A) :
    GroundLine.integralModels P A.action := by
  intro a ha
  exact ⟨(T a ha).V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    ((T a ha).over P s hm).generic, e a ha⟩

def pointPaths (P : PointedLine K m) : PointedLine K m :=
  { P with paths := {
      along := fun Y x hx ↦ basedPath P (Between.chosenPath Y x hx)
      compatible := fun Y x hx ↦ over P (Between.chosenPath Y x hx) } }

theorem at_stalk (e : marks T s hm P A) (c : T.Tower)
    (Y : FieldView K L) (ht : t^m ≠ 1)
    (hv : ¬ Primes.below v ∣ m) (hp : Primes.below v ≠ p)
    (hx : atField v t ∉ (into (O v)).range) :
    ∃ w : RootIdeal L, Above w v ∧ ∃ d : ℕ, 0 < d ∧
      ∃ (g : inertia w) (u : P.Γ),
        c.stalk (Between.chosenPath Y t ht) g.val * A.action u =
        A.action u * (A.action (around P s hm).val)^d := by
  obtain ⟨ha⟩ := circuit P s hm
  obtain ⟨w,hw,d,hd,g,u,hg⟩ := pole_of_geometric (P:=pointPaths P)
    (a:=(around P s hm).val) (ρ:=A.action)
    (integral (P:=P) e) A.continuous ha Y ht hv hp hx
  refine ⟨w,hw,d,hd,g,u,?_⟩
  rw [(c.entries _ g.val).unique (e.specialize _ g.val)]
  exact hg


end Pole
end BUFM.PoleProof
end


end


-- PencilPole
section



/-! Graded residues in the eigenbasis of the primitive Fermat tuples. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function

open BUFM.Singular.Central.Fourier
open BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open BUFM.Dwork.Fermat
open Ground Ground.Projective Ground.Projective.FermatRank.ScalarChange
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open ProjectiveBetti
open scoped TensorProduct
open Matrix Module Finset

open MvPolynomial
variable {J E N V : Type u} [Fintype J] [Field E] [Field N] [AddCommGroup V] [Module E V]
  {m : ℕ} [NeZero m]

theorem surviving_tuple (hc : Fintype.card J = m) {q : ℕ} (b : J →₀ ℕ)
    (hb : ∀ i, b i + 1 < m) (hd : (∑ i, b i) = q*m) :
    ∃ t : Characters J m, Residue.indices (numerator t) = b := by
  let f : J → ZMod m := fun i ↦ ↑(b i + 1)
  have hf (i) : (f i).val = b i + 1 := ZMod.val_natCast_of_lt (hb i)
  have hn (i) : f i ≠ 0 := (ZMod.val_ne_zero _).mp (by rw [hf]; omega)
  have hs : ∑ i, f i = 0 := by
    have hd' : (∑ i, (b i + 1)) = q*m + m := by
      simp only [sum_add_distrib,hd,sum_const,card_univ,hc,smul_eq_mul,mul_one]
    unfold f
    rw [←Nat.cast_sum,hd',Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero]
  refine ⟨⟨f,hn,hs⟩,?_⟩
  ext i
  change (f i).val - 1 = b i
  rw [hf,Nat.add_sub_cancel]

def coefficientMap (q m : ℕ) [NeZero m] :
    homogeneousSubmodule J E (q*m) →ₗ[E] (Characters J m → E) where
  toFun P t := coeff (Residue.indices (numerator t)) P.val
  map_add' _ _ := funext fun _ ↦ coeff_add _ _ _
  map_smul' _ _ := funext fun _ ↦ coeff_smul _ _ _

/-- The kernel on each graded piece is exactly the homogeneous Jacobian ideal.
This holds even for a numerator divisible by the denominator. -/
theorem coefficient_kernel [CharZero E] (hc : Fintype.card J = m) {q : ℕ}
    (P : homogeneousSubmodule J E (q*m)) :
    coefficientMap q m P = 0 ↔ P.val ∈ Residue.jac J E m := by
  constructor
  · intro hk
    refine jac_of_vanish P.val fun b hb ↦ ?_
    by_contra hn
    obtain ⟨t,ht⟩ := surviving_tuple hc b hb (degree_of_coeff P b hn)
    apply hn
    rw [← ht]
    exact congrFun hk t
  · intro hj
    exact funext fun t ↦ Residue.vanish (Residue.indices _) (jacobian_bound t) hj

theorem coefficient_index (hc : Fintype.card J = m) {q : ℕ}
    (P : homogeneousSubmodule J E (q*m)) (t : Characters J m)
    (hn : coefficientMap q m P t ≠ 0) :
    Ground.index t = (m:ℤ) - 2 - q := by
  have hd : (∑ i, numerator t i) = q*m :=
    degree_of_coeff P (Residue.indices (numerator t)) hn
  obtain ⟨k,_,hk,he⟩ := hodge_degree t hc
  have heq : k = q := Nat.eq_of_mul_eq_mul_right (NeZero.pos m) (hk.symm.trans hd)
  rwa [← heq]

theorem pole_of_diagonal [CharZero E] (hc : Fintype.card J = m)
    (j : N →+* E) (r : (J → rootsOfUnity m N) →* Module.End E V) (d : ℤ → Module.End E V)
    (U : V ≃ₗ[E] (Characters J m → E))
    (hr : ∀ z v t, U (r z v) t = Diamond.value (label j t.val) z * U v t)
    (hd : ∀ i v t, U (d i v) t = if i = Ground.index t then U v t else 0) :
    Residue.PoleReduction j r d := by
  haveI : Nonempty J := Fintype.card_pos_iff.mp (hc.symm ▸ NeZero.pos m)
  intro q _
  let T := U.symm.toLinearMap.comp (coefficientMap (J:=J) (E:=E) q m)
  have hT (P) : U (T P) = coefficientMap q m P := U.apply_symm_apply _
  refine ⟨T,fun P ↦ ⟨?_,?_,?_⟩⟩
  · intro _ hp
    exact (coefficient_kernel hc P).mp (by rw [←hT,hp,map_zero])
  · apply U.injective
    funext t
    rw [hd,hT]
    by_cases h : coefficientMap q m P t = 0
    · simp [h]
    rw [if_pos (coefficient_index hc P t h).symm]
  · intro z Q a _ h
    apply U.injective
    funext t
    rw [hr,hT,hT,←numerator_character]
    exact (scaled_forms a (Residue.indices (numerator t)) P.val Q.val h).symm

end BUFM.PoleProof
end


end


-- PencilDworkCoordinates
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Finset MvPolynomial Module BUFM.Singular.Central.Fourier
open BUFM.Dwork.DualPair.Integral.Diagonal BUFM.Dwork.Fermat
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
namespace Sand
variable {J : Type u} {m q : ℕ} [Fintype J] [NeZero m]
    {R : Type v} [CommRing R] (t : R)
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

theorem exponents_injective : Injective fun z : Characters J m ↦ expVec (numerator z) := by
  intro a b e
  apply Characters.ext
  funext i
  apply ZMod.val_injective
  have he : (a.val i).val - 1 = (b.val i).val - 1 :=
    congrArg (fun z : J →₀ ℕ ↦ z i) e
  have h₁ := (ZMod.val_ne_zero _).mpr (a.prop.1 i)
  have h₂ := (ZMod.val_ne_zero _).mpr (b.prop.1 i)
  omega

abbrev Terms (J : Type u) [Fintype J] (m q : ℕ) [NeZero m] :=
  {z : Characters J m // (∑ i, numerator z i) = q*m}

def coordinates (m q : ℕ) [NeZero m] (t : R) :
    homogeneousSubmodule J R (q*m) →ₗ[R] (Terms J m q → R) where
  toFun P z := coeff (expVec (numerator z.val)) (normal m t P.val)
  map_add' P Q := by
    funext z
    simp only [Submodule.coe_add,map_add,coeff_add,Pi.add_apply]
  map_smul' c P := by
    funext z
    simp only [Submodule.coe_smul_of_tower,map_smul,coeff_smul,Pi.smul_apply,RingHom.id_apply]

def monomialClass (R : Type v) [CommRing R] (z : Terms J m q) :
    homogeneousSubmodule J R (q*m) :=
  ⟨purePower R (numerator z.val),(mem_homogeneousSubmodule _ _).mpr
    (isHomogeneous_monomial 1 ((expDegree _).trans z.property))⟩

theorem coordinates_basis (z : Terms J m q) :
    coordinates m q t (monomialClass R z) = Pi.single z 1 := by
  funext w
  change coeff (expVec (numerator w.val)) (normal m t (purePower R (numerator z.val))) = _
  rw [normal_pure,resolve_stable _ _ (jacobian_bound z.val),purePower,coeff_monomial,Pi.single_apply]
  by_cases h : z = w
  · simp [h]
  rw [if_neg (fun e ↦ h (Subtype.ext (exponents_injective e))),if_neg (Ne.symm h)]

theorem coordinates_onto : Surjective (coordinates (J:=J) m q t) := by
  intro x
  refine ⟨∑ z, x z • monomialClass R z,?_⟩
  rw [map_sum]
  funext z
  simp only [map_smul,coordinates_basis,Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  simp [smul_eq_mul]

theorem coordinates_kernel (hm : Fintype.card J = m) (hu : IsUnit (1-t^m))
    (hc : IsUnit (m:R)) (P : homogeneousSubmodule J R (q*m)) :
    coordinates m q t P = 0 ↔ P.val ∈ gradient J m t := by
  rw [gradient_eq _ hc,← normal_iff _ hm hu]
  constructor
  · intro h
    apply MvPolynomial.ext
    intro b
    rw [coeff_zero]
    by_contra hn
    have hs : stable m b := of_not_not fun e ↦ hn (normal_reduced _ _ _ e)
    have he : b.degree = q*m := of_not_not fun e ↦ hn
      (((mem_homogeneousSubmodule _ _).mp (normal_degree t hm P)).coeff_eq_zero e)
    have hb : (∑ j, b j) = q*m :=
      (Finsupp.sum_fintype b (fun _ i ↦ i) (fun _ ↦ rfl)).symm.trans he
    obtain ⟨z,hz⟩ := surviving_tuple hm b hs hb
    have hd : expVec (numerator z) = b := hz
    have hw : (∑ i, numerator z i) = q*m := by
      rw [← expDegree,hd,he]
    apply hn
    rw [← hd]
    exact congrFun h (⟨z,hw⟩ : Terms J m q)
  intro h
  funext z
  change coeff _ (normal m t P.val) = _
  rw [h,coeff_zero,Pi.zero_apply]

end Sand
end BUFM.PoleProof
end


end


-- PencilDworkResidues
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Finset MvPolynomial Module BUFM.Singular.Central.Fourier
open BUFM.Dwork.DualPair.Integral.Diagonal BUFM.Dwork.Fermat
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
namespace Sand
variable {J : Type u} {m q : ℕ} [Fintype J] [NeZero m]
    {R : Type v} [CommRing R] (t : R)
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

variable {K E W : Type u} [Field K] [Field E] [Algebra K E] [Fintype W]
    {x : K} (hm : Fintype.card J = m)
    (U : ∀ r : ℕ, homogeneousSubmodule J K (r*m) →ₗ[K] (W → E))

def poleDegree (hm : Fintype.card J = m) (z : Characters J m) : ℕ :=
  (hodge_degree z hm).choose

theorem poleDegree_spec (z : Characters J m) :
    poleDegree hm z ≤ m-2 ∧ (∑ i, numerator z i) = poleDegree hm z*m ∧
      Ground.index z = (m:ℤ)-2-poleDegree hm z := (hodge_degree z hm).choose_spec

def term (z : Characters J m) : Terms J m (poleDegree hm z) :=
  ⟨z,(poleDegree_spec hm z).2.1⟩

def period (z : Characters J m) : W → E :=
  U (poleDegree hm z) (monomialClass K (term hm z))

theorem period_at (z : Terms J m q) : period hm U z.val = U q (monomialClass K z) := by
  obtain ⟨z,hz⟩ := z
  have he : q = poleDegree hm z :=
    Nat.eq_of_mul_eq_mul_right (NeZero.pos m) (hz.symm.trans (poleDegree_spec hm z).2.1)
  subst q
  rfl

def Descends (x : K) (U : ∀ r : ℕ, homogeneousSubmodule J K (r*m) →ₗ[K] (W → E)) : Prop :=
  ∀ q ≤ m-2, ∀ P, P.val ∈ gradient J m x → U q P = 0

def Spans (U : ∀ r : ℕ, homogeneousSubmodule J K (r*m) →ₗ[K] (W → E)) : Prop :=
  ∀ S : Submodule E (W → E), (∀ q ≤ m-2, ∀ P, U q P ∈ S) → S = ⊤

variable (hx : x^m ≠ 1) [CharZero K] (hd : Descends x U) (hs : Spans U)
include hx hd in
theorem classes_span (hq : q ≤ m-2) (P : homogeneousSubmodule J K (q*m)) :
    U q P ∈ Submodule.span E (Set.range (period hm U)) := by
  let L := coordinates m q x (J:=J)
  let Q := ∑ z : Terms J m q, L P z • monomialClass K z
  have he : L Q = L P := by
    dsimp only [Q,L]
    rw [map_sum]
    funext z
    simp only [map_smul,coordinates_basis,Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
    simp [smul_eq_mul]
  have hc : IsUnit (m:K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne m))
  have hu := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hx))
  have hp : (P-Q).val ∈ gradient J m x :=
    (coordinates_kernel x hm hu hc (P-Q)).mp (show L (P-Q) = 0 by rw [map_sub,he,sub_self])
  have h := hd q hq (P-Q) hp
  rw [map_sub,sub_eq_zero] at h
  rw [h]
  dsimp only [Q]
  rw [map_sum]
  refine Submodule.sum_mem _ fun z _ ↦ ?_
  rw [map_smul,← period_at hm U z]
  exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (Set.mem_range_self z.val))

include hx hd hs in
theorem period_basis (hw : Fintype.card (Characters J m) = Fintype.card W) :
    ∃ b : Basis (Characters J m) E (W → E), ∀ z, b z = period hm U z := by
  have h : ⊤ ≤ Submodule.span E (Set.range (period hm U)) :=
    (hs _ fun _ hq P ↦ classes_span hm U hx hd hq P).ge
  have he : Fintype.card (Characters J m) = finrank E (W → E) := by rw [finrank_pi,hw]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank _ h he,?_⟩
  exact fun z ↦ congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ h he) z


end Sand
end BUFM.PoleProof
end


end


-- PencilDworkPeriod
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Finset MvPolynomial Module BUFM.Singular.Central.Fourier
open BUFM.Dwork.DualPair.Integral.Diagonal BUFM.Dwork.Fermat
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
namespace Sand
variable {J : Type u} {m q : ℕ} [Fintype J] [NeZero m]
    {R : Type v} [CommRing R] (t : R)
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 420000

variable {K E W : Type u} [Field K] [Field E] [Algebra K E] [Fintype W]
    {x : K} (hm : Fintype.card J = m)
    (U : ∀ r : ℕ, homogeneousSubmodule J K (r*m) →ₗ[K] (W → E))

open BUFM.Dwork.DualPair.Integral
variable {N : Type u} [Field N] (j : N →+* K)
    (a : J → rootsOfUnity m N)

def scaleAt (i : J) : K := j (a i).val.val

theorem scale_product (ha : ∏ i, a i = 1) : ∏ i, scaleAt j a i = 1 := by
  have h := congrArg (j.toMonoidHom.comp ((Units.coeHom N).comp (rootsOfUnity m N).subtype)) ha
  rw [map_prod,map_one] at h
  exact h

theorem scale_character (ha : ∏ i, a i = 1) (z : Characters J m) :
    ∏ i, scaleAt j a i ^ numerator z i =
      Diamond.value (label j z.val) a := by
  rw [← numerator_character z j a]
  simp only [pow_succ,Finset.prod_mul_distrib]
  rw [show (∏ i, j (a i).val.val) = 1 from scale_product j a ha,mul_one]
  rfl

theorem scaled_class (ha : ∏ i, a i = 1) (z : Terms J m q) :
    Residue.substitute (scaleAt j a) (monomialClass K z).val =
      Diamond.value (label j z.val.val) a • (monomialClass K z).val := by
  change Residue.substitute _ (purePower K (numerator z.val)) = _
  rw [scale_pure,scale_character _ _ ha]
  rfl

theorem period_scale (ha : ∏ i, a i = 1)
    (M : Matrix W W E)
    (h : ∀ q ≤ m-2, ∀ P Q,
       (Q : homogeneousSubmodule J K (q*m)).val =
         Residue.substitute (scaleAt j a) (P : homogeneousSubmodule J K (q*m)).val →
       M *ᵥ U q P = U q Q)
    (z : Characters J m) :
    M *ᵥ period hm U z = (algebraMap K E (Diamond.value (label j z.val) a)) • period hm U z := by
  let P := monomialClass K (term hm z)
  let μ := Diamond.value (label j z.val) a
  have he := h _ (poleDegree_spec hm z).1 P (μ • P) (scaled_class j a ha (term hm z)).symm
  rw [map_smul] at he
  exact he.trans (by
    funext i
    change μ • U _ P i = algebraMap K E μ * U _ P i
    rw [Algebra.smul_def])

theorem period_tate (M : Matrix W W E) (σ : E →+* E) (χ : ℤ → E)
    (h : ∀ q ≤ m-2, ∀ P, M *ᵥ (σ ∘ U q P) = χ ((m:ℤ)-2-q) • U q P)
    (z : Characters J m) :
    M *ᵥ (σ ∘ period hm U z) = χ (Ground.index z) • period hm U z := by
  rw [(poleDegree_spec hm z).2.2]
  exact h _ (poleDegree_spec hm z).1 (monomialClass K (term hm z))

end Sand
end BUFM.PoleProof
end

end


-- PencilTwistedBasis
section



set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open MvPolynomial Module Finset 
namespace Sand
variable {J : Type u} [Fintype J] {K : Type v} [Field K] {m : ℕ} (x : K) (hm : Fintype.card J = m)
    (h₂ : 2 ≤ m) (hx : x^m ≠ 1)
set_option maxHeartbeats 640000

theorem deriv_swap (i j : J) (P : MvPolynomial J K) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  by_cases h : i = j
  · rw [h]
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | monomial a c =>
    simp only [pderiv_monomial,Finsupp.tsub_apply,Finsupp.single_eq_of_ne h,
      Finsupp.single_eq_of_ne (Ne.symm h),tsub_zero]
    rw [tsub_right_comm,mul_right_comm]

def delta (m : ℕ) (x : K) (i : J) : Module.End K (MvPolynomial J K) :=
  LinearMap.mul K _ (pderiv i (dwork J m x)) - (pderiv i).toLinearMap

theorem delta_apply (i : J) (P : MvPolynomial J K) :
    delta m x i P = pderiv i (dwork J m x) * P - pderiv i P := rfl

theorem delta_commute (i j : J) : Commute (delta m x i) (delta m x j) := by
  apply LinearMap.ext
  intro P
  simp only [Module.End.mul_apply,delta_apply,map_sub,pderiv_mul]
  rw [deriv_swap i j,deriv_swap i j]
  ring

variable {a b : J →₀ ℕ} {i j : J}
def leaf (m : ℕ) (i : J) : J →₀ ℕ := Finsupp.single i (m-1)

omit [Fintype J] in
theorem leaf_degree (i : J) : (leaf m i).degree = m-1 := Finsupp.degree_single _ _

omit [Fintype J] in
include h₂ in
theorem drop_degree (h : leaf m i ≤ a) : (a - leaf m i).degree < a.degree := by
  have h' := congrArg Finsupp.degree (tsub_add_cancel_of_le h)
  rw [Finsupp.degree_add,leaf_degree] at h'
  omega

def shifted (x : K) (h₂ : 2 ≤ m) (a : J →₀ ℕ) : MvPolynomial J K :=
  if h : ∃ i : J, leaf m i ≤ a then
    delta m x h.choose (shifted x h₂ (a - leaf m h.choose))
  else monomial a 1
termination_by a.degree
decreasing_by exact drop_degree h₂ h.choose_spec

theorem leaf_stable (a : J →₀ ℕ) : stable m a ↔ ¬∃ i, leaf m i ≤ a := by
  simp only [stable,leaf,Finsupp.single_le_iff,not_exists]
  exact forall_congr' fun i ↦ by omega

theorem shifted_stable (h : stable m a) : shifted x h₂ a = monomial a 1 := by
  rw [shifted,dif_neg ((leaf_stable a).mp h)]

theorem shifted_add (a : J →₀ ℕ) (i : J) :
    shifted x h₂ (a + leaf m i) = delta m x i (shifted x h₂ a) := by
  induction a using WellFounded.induction (measure (fun a : J →₀ ℕ ↦ a.degree)).wf generalizing i with
  | h a ih =>
    have hs : ∃ j, leaf m j ≤ a + leaf m i := ⟨i,le_add_self⟩
    rw [shifted,dif_pos hs]
    generalize hj : hs.choose = j
    have h : leaf m j ≤ a + leaf m i := hj ▸ hs.choose_spec
    by_cases e : j = i
    · rw [e,add_tsub_cancel_right]
    have ha : leaf m j ≤ a := by
      unfold leaf at h ⊢
      rw [Finsupp.single_le_iff,Finsupp.add_apply,Finsupp.single_eq_of_ne (Ne.symm e),add_zero] at h
      exact Finsupp.single_le_iff.mpr h
    have hb : a + leaf m i - leaf m j = (a - leaf m j) + leaf m i := by
      rw [add_comm,add_tsub_assoc_of_le ha,add_comm]
    have hr := drop_degree h₂ ha
    have hu := ih _ hr j
    rw [tsub_add_cancel_of_le ha] at hu
    rw [hb,ih _ hr i,hu]
    exact DFunLike.congr_fun (delta_commute x (m:=m) j i).eq _

include hm in
theorem binomial_degree (i : J) : (binomial m x i).IsHomogeneous (m-1) := by
  have h : (others i).degree = m-1 := by
    rw [others,expDegree,← hm]
    have h' : ∑ j : J, (if j = i then 0 else 1 : ℕ) = ∑ j ∈ univ.erase i, 1 := by
      rw [← add_sum_erase _ _ (mem_univ i),if_pos rfl,zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ if_neg (mem_erase.mp hj).1
    rw [h']
    simp
  rw [binomial,← C_mul']
  exact (isHomogeneous_monomial _ (Finsupp.degree_single i _)).sub
    ((isHomogeneous_monomial _ h).C_mul _)

theorem degree_sub (a b : J →₀ ℕ) : (a-b).degree ≤ a.degree := by
  obtain ⟨e,he⟩ := exists_add_of_le (tsub_le_self : a-b ≤ a)
  exact (Nat.le_add_right _ e.degree).trans_eq
    ((Finsupp.degree_add _ _).symm.trans (congrArg Finsupp.degree he.symm))

theorem deriv_degree (i : J) (P : MvPolynomial J K) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  rw [← mem_restrictTotalDegree]
  conv => rhs; rw [P.as_sum,map_sum]
  refine Submodule.sum_mem _ fun a ha ↦ ?_
  rw [mem_restrictTotalDegree,pderiv_monomial]
  exact le_trans (totalDegree_monomial_le _ _) ((degree_sub _ _).trans (le_totalDegree ha))

include hm in
theorem delta_degree (i : J) (P : MvPolynomial J K) :
    (delta m x i P).totalDegree ≤ P.totalDegree + (m-1) := by
  rw [delta_apply,dwork_partial,add_comm]
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
  · exact Nat.add_le_add_right (((binomial_degree x hm i).C_mul _).totalDegree_le) _
  exact (deriv_degree _ _).trans (Nat.le_add_left _ _)

include hm in
theorem shifted_degree (a : J →₀ ℕ) : (shifted x h₂ a).totalDegree ≤ a.degree := by
  induction a using WellFounded.induction (measure (fun a : J →₀ ℕ ↦ a.degree)).wf with
  | h a ih =>
    by_cases h : ∃ i, leaf m i ≤ a
    · obtain ⟨i,hi⟩ := h
      have he := tsub_add_cancel_of_le hi
      have h' := ih _ (drop_degree h₂ hi)
      conv => rw [← he,shifted_add,Finsupp.degree_add,leaf_degree]
      exact (delta_degree x hm _ _).trans (Nat.add_le_add_right h' _)
    rw [shifted,dif_neg h]
    exact totalDegree_monomial_le _ _

def expansionMap (x : K) (h₂ : 2 ≤ m) : Module.End K (MvPolynomial J K) :=
  Finsupp.lift _ K _ (shifted x h₂)

theorem expansion_monomial (a : J →₀ ℕ) (c : K) :
    expansionMap x h₂ (monomial a c) = c • shifted x h₂ a := by
  change Finsupp.lift _ K _ _ (Finsupp.single a c) = _
  rw [Finsupp.lift_apply,Finsupp.sum_single_index (by simp)]

theorem expansion_leaf (P : MvPolynomial J K) (i : J) :
    expansionMap x h₂ (P * monomial (leaf m i) 1) = delta m x i (expansionMap x h₂ P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [add_mul,map_add,map_add,map_add,hp,hq]
  | monomial b c => rw [monomial_mul,mul_one,expansion_monomial,expansion_monomial,
      shifted_add,map_smul]

include hm in
theorem expansion_degree (P : MvPolynomial J K) :
    (expansionMap x h₂ P).totalDegree ≤ P.totalDegree := by
  rw [← mem_restrictTotalDegree]
  conv => rhs; rw [P.as_sum,map_sum]
  refine Submodule.sum_mem _ fun a ha ↦ ?_
  rw [expansion_monomial]
  apply Submodule.smul_mem
  exact (mem_restrictTotalDegree _ _ _).mpr
    ((shifted_degree x hm h₂ a).trans (le_totalDegree ha))

end Sand
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open MvPolynomial Module Finset 
namespace Sand
variable {J : Type u} [Fintype J] {K : Type v} [Field K] {m : ℕ} (x : K) (hm : Fintype.card J = m)
    (h₂ : 2 ≤ m) (hx : x^m ≠ 1)
set_option maxHeartbeats 640000

variable [NeZero m]

include hm hx in
theorem span_stable (d : ℕ) (S : Submodule K (MvPolynomial J K))
    (hs : ∀ a : J →₀ ℕ, a.degree ≤ d → stable m a → monomial a 1 ∈ S)
    (hf : ∀ (a : J →₀ ℕ) (i : J), a.degree + (m-1) ≤ d → monomial a 1 * binomial m x i ∈ S)
    (P : MvPolynomial J K) (hp : P.totalDegree ≤ d) : P ∈ S := by
  let H := S.mkQ
  let f := fun y : J → ℕ ↦ if (∑ j, y j) ≤ d then H (purePower K y) else 0
  have he (y : J → ℕ) (i : J) (h : ready m y i) : f y = x • f (fire m i y) := by
    unfold f
    rw [fire_sum hm h]
    split
    next hy =>
      let b := expVec y - Finsupp.single i (m-1)
      have hb : b + Finsupp.single i (m-1) = expVec y :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (show m-1 ≤ y i by unfold ready at h;omega))
      have h' := hf b i (by
        have h₀ := congrArg Finsupp.degree hb
        rw [Finsupp.degree_add,Finsupp.degree_single,expDegree] at h₀
        exact h₀.trans_le hy)
      rw [binomial_mul,one_smul,hb] at h'
      rw [← map_smul,← sub_eq_zero,← map_sub]
      exact (Submodule.Quotient.mk_eq_zero S).mpr h'
    rw [smul_zero]
  have hz (y : J → ℕ) : f y = 0 := by
    rw [← resolve_unique x f hm (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hx))) he y]
    by_cases ht : terminates m y
    · obtain ⟨z,k,h⟩ := ht
      rw [resolve_finishes x f h]
      have hz : f z = 0 := by
        unfold f
        split
        next hd =>
          exact (Submodule.Quotient.mk_eq_zero S).mpr
            (hs (expVec z) ((expDegree z).trans_le hd) h.stable)
        rfl
      rw [hz,smul_zero]
    rw [resolve,dif_neg ht]
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun a ha ↦ ?_
  rw [monomial_unit]
  apply Submodule.smul_mem
  apply (Submodule.Quotient.mk_eq_zero S).mp
  have ha' : (∑ i, a i) ≤ d := by
    have h : a.degree = ∑ i, a i := Finsupp.sum_fintype a (fun _ i ↦ i) (fun _ ↦ rfl)
    rw [← h]
    exact (le_totalDegree ha).trans hp
  simpa only [f,if_pos ha'] using hz a

variable [CharZero K]

def stage (x : K) (h₂ : 2 ≤ m) (d : ℕ) : Submodule K (MvPolynomial J K) :=
  (restrictTotalDegree J K d).map (expansionMap x h₂)

theorem stage_mono {a b : ℕ} (h : a ≤ b) : stage (J:=J) x h₂ a ≤ stage x h₂ b := by
  apply Submodule.map_mono
  intro P hp
  rw [mem_restrictTotalDegree] at *
  exact hp.trans h

theorem stage_stable {a : J →₀ ℕ} {d : ℕ} (ha : a.degree ≤ d)
    (h : stable m a) : monomial a 1 ∈ stage x h₂ d := by
  refine ⟨monomial a 1,(mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_monomial_le _ _).trans ha),?_⟩
  rw [expansion_monomial,one_smul,shifted_stable _ _ h]

theorem stage_delta {P : MvPolynomial J K} {d : ℕ} (i : J)
    (h : P ∈ stage x h₂ d) : delta m x i P ∈ stage x h₂ (d+(m-1)) := by
  obtain ⟨Q,hQ,rfl⟩ := h
  refine ⟨Q * monomial (leaf m i) 1,?_,expansion_leaf _ _ _ _⟩
  change Q ∈ restrictTotalDegree J K d at hQ
  change _ ∈ restrictTotalDegree J K _
  rw [mem_restrictTotalDegree] at hQ ⊢
  refine (totalDegree_mul _ _).trans (Nat.add_le_add hQ ?_)
  exact (totalDegree_monomial_le _ _).trans_eq (leaf_degree _)

include hm hx in
theorem stage_all (d : ℕ) (P : MvPolynomial J K) (hp : P.totalDegree ≤ d) :
    P ∈ stage x h₂ d := by
  induction d using Nat.strong_induction_on generalizing P with
  | h d ih =>
    refine span_stable x hm hx d _ (fun _ ha hs ↦ stage_stable x h₂ ha hs) ?_ P hp
    intro a i ha
    have hr : a.degree < d := by omega
    let Q := monomial a (1:K)
    have hq : Q.totalDegree ≤ a.degree := totalDegree_monomial_le _ _
    have h₁ := stage_mono x h₂ ha (stage_delta x h₂ i (ih _ hr Q hq))
    have h₂' := stage_mono x h₂ hr.le (ih _ hr (pderiv i Q) ((deriv_degree i _).trans hq))
    have h₃ := (stage x h₂ d).add_mem h₁ h₂'
    rw [delta_apply,sub_add_cancel,dwork_partial,mul_assoc,C_mul',mul_comm (binomial m x i)] at h₃
    have hn : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have h₄ := (stage x h₂ d).smul_mem ((m:K)⁻¹) h₃
    rwa [inv_smul_smul₀ hn] at h₄

include hm hx in
theorem expansion_surjective : Surjective (expansionMap (J:=J) x h₂) := by
  intro P
  obtain ⟨Q,_,h⟩ := stage_all x hm h₂ hx P.totalDegree P le_rfl
  exact ⟨Q,h⟩

include hm hx in
theorem expansion_injective : Injective (expansionMap (J:=J) x h₂) := by
  intro P Q h
  let d := max P.totalDegree Q.totalDegree
  let T := restrictTotalDegree J K d
  have ht : ∀ P ∈ T, expansionMap x h₂ P ∈ T := by
    intro P hp
    exact (mem_restrictTotalDegree _ _ _).mpr
      ((expansion_degree x hm h₂ _).trans ((mem_restrictTotalDegree _ _ _).mp hp))
  let M : Module.End K T := (expansionMap x h₂).restrict ht
  have hM : Surjective M := by
    intro y
    obtain ⟨z,hz,hy⟩ := stage_all x hm h₂ hx d y.val
      ((mem_restrictTotalDegree _ _ _).mp y.property)
    exact ⟨⟨z,hz⟩,Subtype.ext hy⟩
  have hP : P ∈ T := (mem_restrictTotalDegree _ _ _).mpr (le_max_left _ _)
  have hQ : Q ∈ T := (mem_restrictTotalDegree _ _ _).mpr (le_max_right _ _)
  exact congrArg Subtype.val ((LinearMap.injective_iff_surjective.mpr hM)
    (show M ⟨P,hP⟩ = M ⟨Q,hQ⟩ from Subtype.ext h))

def expansionEquiv (x : K) (hm : Fintype.card J = m) (h₂ : 2 ≤ m) (hx : x^m ≠ 1) :
    MvPolynomial J K ≃ₗ[K] MvPolynomial J K :=
  LinearEquiv.ofBijective (expansionMap x h₂)
    ⟨expansion_injective x hm h₂ hx,expansion_surjective x hm h₂ hx⟩



end Sand
end BUFM.PoleProof
end


end


-- PencilTwistedCohomology
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open MvPolynomial Module Finset 
namespace Sand
variable {J : Type u} [Fintype J] {K : Type v} [Field K] {m : ℕ} (x : K) (hm : Fintype.card J = m)
    (h₂ : 2 ≤ m) (hx : x^m ≠ 1)
set_option maxHeartbeats 640000

variable [NeZero m] [CharZero K]
open BUFM.Singular.Central.Fourier
open BUFM.Dwork.Fermat BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces

def boundaries (J : Type u) [Fintype J] (m : ℕ) (x : K) : Submodule K (MvPolynomial J K) :=
  ⨆ i : J, LinearMap.range (delta m x i)

abbrev twisted (J : Type u) [Fintype J] (m : ℕ) (x : K) :=
  MvPolynomial J K ⧸ boundaries J m x

def toTwist (m : ℕ) (x : K) : MvPolynomial J K →ₗ[K] twisted J m x := (boundaries J m x).mkQ

theorem integration_by_parts (i : J) (P : MvPolynomial J K) :
    toTwist m x (pderiv i (dwork J m x) * P) = toTwist m x (pderiv i P) := by
  rw [← sub_eq_zero,← map_sub,← delta_apply]
  apply (Submodule.Quotient.mk_eq_zero (boundaries J m x)).mpr
  exact (le_iSup (fun j : J ↦ LinearMap.range (delta m x j)) i :
    _ ≤ boundaries J m x) ⟨P,rfl⟩

def residueMonomial (m : ℕ) [NeZero m] (x : K) (z : Characters J m) : twisted J m x :=
  toTwist m x (purePower K (numerator z))

def scan (x : K) (hm : Fintype.card J = m) (h₂ : 2 ≤ m) (hx : x^m ≠ 1) :
    MvPolynomial J K →ₗ[K] (Characters J m → K) where
  toFun P z := coeff (expVec (numerator z)) ((expansionEquiv x hm h₂ hx).symm P)
  map_add' P Q := funext fun z ↦ by rw [map_add,coeff_add]; rfl
  map_smul' c P := funext fun z ↦ by rw [map_smul,coeff_smul]; rfl

include hm hx in
theorem scan_boundaries : boundaries J m x ≤ LinearMap.ker (scan x hm h₂ hx) := by
  refine iSup_le fun i P hP ↦ ?_
  obtain ⟨P,rfl⟩ := hP
  obtain ⟨Q,hQ⟩ := expansion_surjective x hm h₂ hx P
  rw [← hQ,← expansion_leaf,LinearMap.mem_ker]
  funext z
  change coeff (expVec (numerator z)) ((expansionEquiv x hm h₂ hx).symm
    (expansionEquiv x hm h₂ hx (Q * monomial (leaf m i) 1))) = 0
  rw [LinearEquiv.symm_apply_apply,coeff_mul_monomial',if_neg]
  exact fun he ↦ (leaf_stable (expVec (numerator z))).mp (jacobian_bound z) ⟨i,he⟩

def scanTwist (x : K) (hm : Fintype.card J = m) (h₂ : 2 ≤ m) (hx : x^m ≠ 1) :
    twisted J m x →ₗ[K] (Characters J m → K) :=
  (boundaries J m x).liftQ (scan x hm h₂ hx) (scan_boundaries x hm h₂ hx)

theorem scan_monomial (z : Characters J m) :
    scanTwist x hm h₂ hx (residueMonomial m x z) = Pi.single z 1 := by
  let Q := purePower K (numerator z)
  have he : expansionEquiv x hm h₂ hx Q = Q := by
    change expansionMap x h₂ (monomial (expVec (numerator z)) (1:K)) = monomial (expVec (numerator z)) 1
    rw [expansion_monomial,one_smul,shifted_stable x h₂ (a:=expVec (numerator z)) (jacobian_bound z)]
  funext w
  change coeff (expVec (numerator w)) ((expansionEquiv x hm h₂ hx).symm Q) = _
  have hf : (expansionEquiv x hm h₂ hx).symm Q = Q := by
    rw [← he, LinearEquiv.symm_apply_apply,he]
  rw [hf]
  unfold Q
  rw [purePower,coeff_monomial,Pi.single_apply]
  by_cases h : z = w
  · simp [h]
  exact (if_neg (fun e ↦ h (exponents_injective e))).trans (if_neg (Ne.symm h)).symm

include hm hx h₂ in
theorem residues_independent : LinearIndependent K (residueMonomial (J:=J) m x) := by
  rw [linearIndependent_iff']
  intro s f hf z hz
  have h := congrArg (fun y ↦ scanTwist x hm h₂ hx y z) hf
  simp only [map_sum,map_smul,scan_monomial,Finset.sum_apply,Pi.smul_apply,
    Pi.single_apply,map_zero,Pi.zero_apply,smul_eq_mul] at h
  simpa [hz] using h

variable [NeZero m]

include hm hx in
theorem span_homogeneous (d : ℕ) (S : Submodule K (MvPolynomial J K))
    (hs : ∀ a : J →₀ ℕ, a.degree = d → stable m a → monomial a 1 ∈ S)
    (hf : ∀ (a : J →₀ ℕ) (i : J), a.degree + (m-1) = d → monomial a 1 * binomial m x i ∈ S)
    (P : MvPolynomial J K) (hp : P.IsHomogeneous d) : P ∈ S := by
  let H := S.mkQ
  let f := fun y : J → ℕ ↦ if (∑ j, y j) = d then H (purePower K y) else 0
  have he (y : J → ℕ) (i : J) (h : ready m y i) : f y = x • f (fire m i y) := by
    unfold f
    rw [fire_sum hm h]
    split
    next hy =>
      let b := expVec y - Finsupp.single i (m-1)
      have hb : b + Finsupp.single i (m-1) = expVec y :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (show m-1 ≤ y i by unfold ready at h;omega))
      have h' := hf b i (by
        have h₀ := congrArg Finsupp.degree hb
        rw [Finsupp.degree_add,Finsupp.degree_single,expDegree] at h₀
        exact h₀.trans hy)
      rw [binomial_mul,one_smul,hb] at h'
      rw [← map_smul,← sub_eq_zero,← map_sub]
      exact (Submodule.Quotient.mk_eq_zero S).mpr h'
    rw [smul_zero]
  have hz (y : J → ℕ) : f y = 0 := by
    rw [← resolve_unique x f hm (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hx))) he y]
    by_cases ht : terminates m y
    · obtain ⟨z,k,h⟩ := ht
      rw [resolve_finishes x f h]
      have hz : f z = 0 := by
        unfold f
        split
        next hd =>
          exact (Submodule.Quotient.mk_eq_zero S).mpr
            (hs (expVec z) ((expDegree z).trans hd) h.stable)
        rfl
      rw [hz,smul_zero]
    rw [resolve,dif_neg ht]
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun a ha ↦ ?_
  rw [monomial_unit]
  apply Submodule.smul_mem
  apply (Submodule.Quotient.mk_eq_zero S).mp
  have ha' : (∑ i, a i) = d := by
    have h : a.degree = ∑ i, a i := Finsupp.sum_fintype a (fun _ i ↦ i) (fun _ ↦ rfl)
    rw [← h]
    exact of_not_not fun hn ↦ mem_support_iff.mp ha (hp.coeff_eq_zero hn)
  simpa only [f,if_pos ha'] using hz a


include hm hx h₂ in
theorem homogeneous_reduction {q : ℕ} (S : Submodule K (twisted J m x))
    (hs : ∀ z : Characters J m, poleDegree hm z = q → residueMonomial m x z ∈ S)
    (hl : ∀ r < q, ∀ P : MvPolynomial J K, P.IsHomogeneous (r*m) → toTwist m x P ∈ S)
    (P : MvPolynomial J K) (hp : P.IsHomogeneous (q*m)) : toTwist m x P ∈ S := by
  change P ∈ S.comap (toTwist m x)
  refine span_homogeneous x hm hx _ _ ?_ ?_ P hp
  · intro a ha hb
    have he : (∑ j, a j) = q*m :=
      (Finsupp.sum_fintype a (fun _ i ↦ i) (fun _ ↦ rfl)).symm.trans ha
    obtain ⟨z,hz⟩ := surviving_tuple hm a hb he
    have hz' : expVec (numerator z) = a := hz
    have hq : poleDegree hm z = q := by
      apply Nat.eq_of_mul_eq_mul_right (NeZero.pos m)
      rw [← (poleDegree_spec hm z).2.1, ← expDegree,hz',ha]
    rw [← hz']
    exact hs z hq
  intro a i ha
  have hq : 0 < q := Nat.pos_of_ne_zero (by intro he; rw [he,zero_mul] at ha;omega)
  have he : (q-1)*m+1 = a.degree := by
    have hh : m ≤ q*m := by simpa using Nat.mul_le_mul_right m hq
    rw [Nat.sub_mul,one_mul];omega
  let Q := monomial a (1:K)
  have hd : (pderiv i Q).IsHomogeneous ((q-1)*m) := by
    unfold Q
    rw [pderiv_monomial]
    by_cases h : a i = 0
    · rw [h,Nat.cast_zero,mul_zero,map_zero]
      exact isHomogeneous_zero _ _ _
    have h₁ : Finsupp.single i 1 ≤ a := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h)
    have h' := congrArg Finsupp.degree (tsub_add_cancel_of_le h₁)
    rw [Finsupp.degree_add,Finsupp.degree_single,← he] at h'
    exact isHomogeneous_monomial _ (Nat.add_right_cancel h')
  have hr := hl (q-1) (by omega) _ hd
  rw [← integration_by_parts x i,dwork_partial,mul_assoc,C_mul',
    mul_comm (binomial m x i),map_smul] at hr
  have hn : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h₁ := S.smul_mem ((m:K)⁻¹) hr
  rw [inv_smul_smul₀ hn] at h₁
  exact h₁

include hx h₂ in
theorem filtered_span (S : Submodule K (twisted J m x)) {d : ℕ}
    (hs : ∀ z : Characters J m, poleDegree hm z ≤ d → residueMonomial m x z ∈ S)
    {q : ℕ} (hq : q ≤ d) (P : MvPolynomial J K) (hp : P.IsHomogeneous (q*m)) :
    toTwist m x P ∈ S := by
  induction q using Nat.strong_induction_on generalizing P with
  | h q ih =>
    refine homogeneous_reduction x hm h₂ hx S (fun z hz ↦ hs z (hz.trans_le hq)) ?_ P hp
    exact fun r hr ↦ ih r hr (hr.le.trans hq)

def polePart (J : Type u) [Fintype J] (m : ℕ) (x : K) (d : ℕ) :
    Submodule K (twisted J m x) :=
  Submodule.span K {v | ∃ q ≤ d, ∃ P : MvPolynomial J K, P.IsHomogeneous (q*m) ∧ toTwist m x P = v}

def projective (J : Type u) [Fintype J] (m : ℕ) (x : K) : Submodule K (twisted J m x) :=
  Submodule.span K {v | ∃ q : ℕ, ∃ P : MvPolynomial J K, P.IsHomogeneous (q*m) ∧ toTwist m x P = v}

theorem polePart_le (d : ℕ) : polePart J m x d ≤ projective J m x :=
  Submodule.span_mono fun _ ⟨q,_,h⟩ ↦ ⟨q,h⟩

theorem monomial_at_pole {z : Characters J m} {d : ℕ}
    (h : poleDegree hm z ≤ d) : residueMonomial m x z ∈ polePart J m x d :=
  Submodule.subset_span ⟨_,h,_,(mem_homogeneousSubmodule _ _).mp
    (monomialClass K (term hm z)).prop,rfl⟩

include h₂ hx in
theorem polePart_le_iff (S : Submodule K (twisted J m x)) {d : ℕ} :
    polePart J m x d ≤ S ↔
    ∀ z : Characters J m, poleDegree hm z ≤ d → residueMonomial m x z ∈ S := by
  refine ⟨fun h _ hz ↦ h (monomial_at_pole _ _ hz),fun h ↦ Submodule.span_le.mpr ?_⟩
  rintro _ ⟨q,hq,P,hp,rfl⟩
  exact filtered_span x hm h₂ hx S h hq P hp

include hm h₂ hx in
theorem projective_le_iff (S : Submodule K (twisted J m x)) :
    projective J m x ≤ S ↔
    ∀ z : Characters J m, residueMonomial m x z ∈ S := by
  refine ⟨fun h z ↦ h ((polePart_le _ _) (monomial_at_pole _ hm le_rfl)),
    fun h ↦ Submodule.span_le.mpr ?_⟩
  rintro _ ⟨q,P,hp,rfl⟩
  exact filtered_span x hm h₂ hx S (fun z _ ↦ h z) le_rfl P hp

include hm h₂ hx in
theorem pole_saturates : projective J m x = polePart J m x (m-2) := by
  refine le_antisymm ((projective_le_iff x hm h₂ hx _).mpr ?_) (polePart_le _ _)
  exact fun z ↦ monomial_at_pole _ _ (poleDegree_spec hm z).1

def projectiveMonomial (x : K) (hm : Fintype.card J = m) (z : Characters J m) :
    projective J m x := ⟨residueMonomial m x z,
      (polePart_le _ _) (monomial_at_pole _ hm le_rfl)⟩

include h₂ hx in
theorem projective_spans :
    ⊤ ≤ Submodule.span K (Set.range (projectiveMonomial x hm)) := by
  let B := projective J m x
  let A := Submodule.span K (Set.range (projectiveMonomial x hm))
  have h : B ≤ A.map B.subtype := by
    refine (projective_le_iff x hm h₂ hx _).mpr fun z ↦ ?_
    exact ⟨projectiveMonomial x hm z,Submodule.subset_span (Set.mem_range_self z),rfl⟩
  intro y _
  obtain ⟨z,hz,he⟩ := h y.prop
  exact (show z = y from Subtype.ext he) ▸ hz

def projectiveBasis (x : K) (hm : Fintype.card J = m) (h₂ : 2 ≤ m) (hx : x^m ≠ 1) :
    Basis (Characters J m) K (projective J m x) :=
  Basis.mk (LinearIndependent.of_comp (v:=projectiveMonomial x hm) (projective J m x).subtype
    (residues_independent x hm h₂ hx)) (projective_spans x hm h₂ hx)

theorem projectiveBasis_apply (z : Characters J m) :
    projectiveBasis x hm h₂ hx z = projectiveMonomial x hm z := Basis.mk_apply _ _ _



end Sand
end BUFM.PoleProof
end


end
