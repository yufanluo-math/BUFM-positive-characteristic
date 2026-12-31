import CoreBatch10623
import DPeriodLabelBridge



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

set_option linter.unusedSectionVars false
attribute [local instance] Unram.alg perfect_residue
variable [IsDomain V] [IsDiscreteValuationRing V]
    {j : V →+* Inertial.O p} [IsLocalHom j]
local notation "r" => RingHom.comp (ResidueField.map j) (residue V)
local notation "IT" => Acris p ⊗[ℤ_[p]] V
local notation "IR" => Ext.right ℤ_[p] (Acris p) V
local notation "IL" => Ext.left ℤ_[p] (Acris p) V
local notation "E" => residueClosure p

theorem action_marker {g : G p} (hg : ∀ v, onIntegral g (j v)=j v) (v : V) :
    Constants.residueAction g (r v) = r v := by
  haveI : IsLocalHom (onIntegral g).toRingHom :=
    IsLocalHom.of_surjective _ (onIntegral g).surjective
  rw [RingHom.comp_apply,ResidueField.map_residue,Constants.residueAction,
    ResidueField.map_residue]
  exact congrArg (residue _) (hg v)

theorem ratio_one (A : Marker p f r) (J : IT →+* (standardCp p).C)
    (hW : ∀ w, J (IL (input p w)) = theta p w)
    (hV : ∀ x : V, J (IR x) = emb (standardCp p) (j x).val) :
    J (Ext.op V (constA p) (Unram.ratio p (r A.z.val) A.z)) = 1 := by
  have ha : Constants.primeRoot (j A.z.val) := by
    have hm := Nat.one_lt_pow A.pos.ne' (Fact.out : p.Prime).one_lt
    refine ⟨p^f-1,by omega,?_,by rw [←map_pow,A.tors,map_one]⟩
    rw [Nat.cast_sub hm.le,Nat.cast_pow,Nat.cast_one,CharP.cast_eq_zero,
      zero_pow A.pos.ne',zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨z,hz,he⟩ := Tilt.lift_rep ha
  have hb : J (IL (constA p (WittVector.teichmuller p (r A.z.val))))=J (IR A.z.val) := by
    rw [RingHom.comp_apply,ResidueField.map_residue]
    change J (IL (input p (Tilt.inclusion p (Constants.lift (j A.z.val))))) = _
    rw [hW,hV,←he,Fontaine.eval,hz]
  rw [Unram.ratio,map_mul,Ext.op_left,Ext.op_right,map_mul,hb,←map_mul,←map_mul,
    Units.mul_inv,map_one,map_one]

theorem marker_one (A : Marker p f r) (J : IT →+* (standardCp p).C)
    (hW : ∀ w, J (IL (input p w)) = theta p w)
    (hV : ∀ x : V, J (IR x) = emb (standardCp p) (j x).val) :
    J (Ext.op V (constA p) A.d) = 1 :=
  (A.mean.map (Ext.op V (constA p))).test J (ratio_one A J hW hV)

theorem marker_idem (A : Marker p f r) : IsIdempotentElem (Ext.op V (constA p) A.d) :=
  (A.mean.map (Ext.op V (constA p))).idem

theorem marker_fix (A : Marker p f r) {g : G p} (hg : ∀ v, onIntegral g (j v)=j v) :
    Ext.op V (autoA g) (Ext.op V (constA p) A.d) = Ext.op V (constA p) A.d :=
  (A.mean.map (Ext.op V (constA p))).fixed _ (ratio_action A.z g (action_marker hg _))




end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end
