import DPeriodConstBridge
import CoreBatch18211



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 290000
variable {p : ℕ} [Fact p.Prime]
open BUFM.Periods.Truncated
namespace Radicals.Tilt
open IsLocalRing
attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants
namespace Division.Fontaine.LT
open BUFM.PositiveBG.Specialization.NormExtension UniformSpace
open BUFM.Periods.DivisionTower
open Fundamental BUFM.Periods
attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image

attribute [local instance] wint aint
variable {a : Inertial.O p} {f e : ℕ} {z : ℕ → Inertial.O p}

open scoped TensorProduct
variable {V : Type u} [CommRing V] [Algebra ℤ_[p] V] {ι : Type v} [Fintype ι] {π : V}

attribute [local instance] Unram.alg perfect_residue
local notation "Wi" => W₀ p
local notation "E" => residueClosure p
local notation "Rₜ" => Ext.right ℤ_[p] (Witt p) V
local notation "Lₜ" => Ext.left ℤ_[p] (Witt p) V

def digitLabel (r : V →+* E) : Witt p ⊗[ℤ_[p]] V →+* Ring p :=
  Ext.pair ℤ_[p] WittVector.constantCoeff ((c p).comp r)
    (Ext.prime_scalar (WittVector.constantCoeff.comp (algebraMap ℤ_[p] (Witt p)))
      (((c p).comp r).comp (algebraMap ℤ_[p] V)))

theorem label_left (r : V →+* E) (w : Witt p) :
    digitLabel r (Lₜ w)=WittVector.constantCoeff w := Ext.pair_left _

theorem label_right (r : V →+* E) (v : V) :
    digitLabel r (Rₜ v)=c p (r v) := Ext.pair_right _

theorem label_one (r : V →+* E) (z₀ : Vˣ) :
    digitLabel r (Ext.op V (constW p) (Unram.ratio p (r z₀.val) z₀))=1 := by
  have he : WittVector.constantCoeff (constW p (WittVector.teichmuller p (r z₀.val))) =
      c p (r z₀.val) := by
    change WittVector.constantCoeff (WittVector.map (c p) _) = _
    rw [WittVector.map_teichmuller]
    exact rep_digit _
  rw [Unram.ratio,map_mul,Ext.op_left,Ext.op_right,map_mul,label_left,label_right,he,
    ←map_mul,←map_mul,Units.mul_inv,map_one,map_one]

set_option maxHeartbeats 5100000 in
theorem ratio_action (z₀ : Vˣ) {x : E} (g : G p) (hg : Constants.residueAction g x = x) :
    Ext.op V (autoA g) (Ext.op V (constA p) (Unram.ratio p x z₀)) =
      Ext.op V (constA p) (Unram.ratio p x z₀) := by
  have he : autoA g (constA p (WittVector.teichmuller p x)) =
      constA p (WittVector.teichmuller p x) := by
    change autoA g (input p (constW p _)) = input p (constW p _)
    rw [auto_map]
    apply congrArg (input p)
    change Tilt.action g (Tilt.inclusion p _) = Tilt.inclusion p _
    rw [Tilt.natural,WittVector.map_teichmuller,hg]
  rw [Unram.ratio,map_mul,Ext.op_left,Ext.op_right,map_mul,Ext.op_left,Ext.op_right]
  exact congrArg (fun y ↦ Ext.left ℤ_[p] (Acris p) V y * Ext.right ℤ_[p] (Acris p) V (z₀⁻¹).val) he

theorem digit_orbit {d : Wi ⊗[ℤ_[p]] V} (r : V →+* E) {z₀ : Vˣ}
    (hd : Average (Unram.ratio p (r z₀.val) z₀) (p^f-1) d)
    (hP : Partition (fun i ↦ Ext.op V (Unram.frob p E ^ i) d) f)
    (hc : Ext.op V (Unram.frob p E ^ f) d = d) :
    let b := Ext.op V (constW p) d
    IsIdempotentElem b ∧ digitLabel r b=1 ∧ Ext.equiv V (frobW p ^ f) b=b ∧
    Partition (fun i ↦ Ext.op V (frobA p ^ i) (Ext.op V (input p) b)) f ∧
    ∀ g : G p, Constants.residueAction g (r z₀.val) = r z₀.val →
      Ext.op V (autoA g) (Ext.op V (input p) b) = Ext.op V (input p) b := by
  dsimp only
  refine ⟨(hd.map (Ext.op V (constW p))).idem,
    (hd.map (Ext.op V (constW p))).test _ (label_one _ _),?_,?_,?_⟩
  · have h : Ext.op V (frobW p ^ f).toAlgHom (Ext.op V (constW p) d) =
        Ext.op V (constW p) (Ext.op V (Unram.frob p E ^ f) d) :=
      Ext.op_commute _ _ _ (fun w ↦ const_frob w f) d
    rwa [hc] at h
  · simp only [op_const,op_const_frob]
    exact hP.map (Ext.op V (constA p))
  · intro g hg
    rw [op_const]
    exact (hd.map (Ext.op V (constA p))).fixed _ (ratio_action z₀ g hg)



end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end
