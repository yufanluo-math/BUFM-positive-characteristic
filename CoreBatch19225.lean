import CoreBatch10663
import CoreBatch18211
import DPeriodLabelBridge
import CoreBatch10623
import CoreBatch10564
import Packed743.B0025
import CoreBatch19183
import CoreBatch16111
import CFShift
import CoreBatch10675
import CoreBatch10566
import CoreBatch19113
import CoreBatch18210
import CoreBatch13109
import CoreBatch19180


-- DPeriodAt
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
attribute [local instance] perAlg cpBase wint aint

/-- The maps from the integral ring to the given crystalline and de Rham realizations. -/
structure At (P : ScalarPeriods.{u} D) (W : P.ValuationData) where
  j : Acris p →+* B.R
  inj : Function.Injective j
  scalar : ∀ z : ℤ_[p], j (algebraMap ℤ_[p] (Acris p) z) =
    algebraMap ℚ_[p] B.R (algebraMap ℤ_[p] ℚ_[p] z)
  frobenius : ∀ x, D.φ (j x) = j (frobA p x)
  action : ∀ g x, B.σ g (j x) = j (autoA g x)
  commute : ∀ g y, B.σ g (D.φ y) = D.φ (B.σ g y)
  t : B.Rˣ
  eigen : D.φ t.val=(p:B.R)*t.val
  tate : inField P t.val = W.t
  integral : ∀ x, inField P (j x)∈W.O
  residue : ∀ w, W.θ ⟨inField P (j (input p w)),integral _⟩=theta p w
  divides : ∀ z : W.O, W.θ z=0 → (⟨W.t,W.positive⟩ : W.O) ∣ z

namespace At
variable (T : At P W)

def prime (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ :=
  Units.mk0 p (Nat.cast_ne_zero.mpr (NeZero.ne p))

theorem eigen' : D.φ T.t.val=algebraMap ℚ_[p] B.R (prime p).val*T.t.val := by
  change _ = algebraMap ℚ_[p] B.R p * _
  rw [map_natCast,T.eigen]

def window (M : Type u) [Field M] [Algebra ℚ_[p] M] : Window ℚ_[p] M RootA B.R P.Y :=
  frame W M T.t (prime p) T.eigen'

theorem rational_iter (n : ℕ) (x : Acris p) : (D.φ^n) (T.j x) = T.j ((frobA p ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',pow_succ' (frobA p),AlgHom.mul_apply,AlgHom.mul_apply,ih,T.frobenius]

variable {V : Type u} [CommRing V] [Algebra ℤ_[p] V]
    [Algebra ℤ_[p] M] [Algebra V M] [IsScalarTower ℤ_[p] V M] [IsScalarTower ℤ_[p] ℚ_[p] M]

def extension (V M : Type u) [CommRing V] [Field M] [Algebra ℚ_[p] M]
    [Algebra ℤ_[p] V] [Algebra ℤ_[p] M] [Algebra V M] [IsScalarTower ℤ_[p] V M]
    [IsScalarTower ℤ_[p] ℚ_[p] M] : Ext.BasePair ℤ_[p] ℚ_[p] V M (Acris p) B.R where
  s := algebraMap ℤ_[p] ℚ_[p]
  j := algebraMap V M
  r := T.j
  sv x := by rw [←IsScalarTower.algebraMap_apply,←IsScalarTower.algebraMap_apply]
  sa := T.scalar

end At




end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- DPeriodReadAt
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 8400
variable [IsDomain B.R] [FiniteDimensional ℚ_[p] M]
    {V : Type u} [CommRing V] [Algebra ℤ_[p] V]
    [Algebra ℤ_[p] M] [Algebra V M] [IsScalarTower ℤ_[p] V M] [IsScalarTower ℤ_[p] ℚ_[p] M]
    {ι : Type v} [Fintype ι] {f : ℕ} {π : V}
local notation "IT" => Acris p ⊗[ℤ_[p]] V
local notation "IR" => Ext.right ℤ_[p] (Acris p) V
local notation "IL" => Ext.left ℤ_[p] (Acris p) V
local notation "E" => residueClosure p
namespace At
variable (T : At P W)
local notation "Q" => extension T V M
local notation "X" => window T M

include T in
theorem action_comm (g : G p) (x : Acris p) : autoA g (frobA p x) = frobA p (autoA g x) := by
  apply T.inj
  rw [←T.action,←T.frobenius,←T.frobenius,←T.action,T.commute]

def reduction (i : M →ₐ[ℚ_[p]] RootA) : IT →+* (standardCp p).C :=
  W.θ.toRingHom.comp ((X).evaluate Q T.integral i)

theorem reduction_left (w : Witt p) :
    T.reduction (V:=V) i (IL (input p w))=theta p w := by
  apply Eq.trans _ (T.residue w)
  apply congrArg W.θ
  apply Subtype.ext
  change read P i ((Q).apply (IL (input p w))) = _
  rw [(Q).onL,read_left]
  rfl

theorem reduction_right {j : V →+* Inertial.O p} (hj : ∀ x : V, i (algebraMap V M x) = (j x).val)
    (x : V) : T.reduction i (IR x)=emb (standardCp p) (j x).val := by
  obtain ⟨y,hy,h⟩ := W.closure (j x).val
  apply Eq.trans _ h
  apply congrArg W.θ
  apply Subtype.ext
  change read P i ((Q).apply (IR x)) = _
  rw [(Q).onR,read_right,hy]
  exact congrArg P.ι (hj x)

theorem closed_residue (p : ℕ) [Fact p.Prime] : IsAlgClosed (residueClosure p) :=
  residue_closed (Inertial.O p) (SinglePlace.Hodge.TateFixed.A p) Subtype.val_injective
    (fun x hx ↦ ⟨⟨x,isIntegral_trans x hx⟩,rfl⟩)

attribute [local instance] closed_residue

theorem scalar_period (hf : 0 < f) (u : ℤ_[p]ˣ) :
    ∃ v : Acris p, IsUnit v ∧ (D.φ ^ f) (T.j v) =
      algebraMap ℚ_[p] B.R (algebraMap ℤ_[p] ℚ_[p] (u⁻¹).val)*T.j v := by
  obtain ⟨s,hs,he⟩ := Unram.scalar_twist (k:=E) hf (u⁻¹)
  refine ⟨constA p s,hs.map _,?_⟩
  rw [T.rational_iter,const_frobA,he,map_mul,map_mul,←T.scalar]
  exact congrArg (fun x ↦ T.j x*T.j (constA p s)) ((constA p).commutes (u⁻¹).val)


variable [IsDomain V] [IsDiscreteValuationRing V] [CharZero V]
    [CharP (ResidueField V) p] [Finite (ResidueField V)] [IsAdicComplete (maximalIdeal V) V]
    [Module.Free ℤ_[p] V] [Module.Finite ℤ_[p] V]
    {j : V →+* Inertial.O p} [IsLocalHom j]
local notation "r₀" => RingHom.comp (ResidueField.map j) (IsLocalRing.residue V)

theorem norm_twist (hf : 0 < f) (hq : Nat.card (ResidueField V)=p^f) (hπ : Irreducible π) :
    ∃ u : ℚ_[p]ˣ, algebraMap ℤ_[p] ℚ_[p] (Algebra.norm ℤ_[p] π) = u.val * (prime p).val^f ∧
      ∃ v : Acris p, IsUnit v ∧ (D.φ ^ f) (T.j v) = algebraMap ℚ_[p] B.R (u⁻¹).val*T.j v := by
  obtain ⟨_,e,he,hp⟩ := parameter_data p hπ
  obtain ⟨u,hu⟩ := (parameter_norm hπ hp he hq).symm
  let m := Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom
  refine ⟨m u,?_,?_⟩
  · rw [←hu,map_mul,map_pow,map_natCast,mul_comm]
    rfl
  rw [←map_inv]
  exact T.scalar_period hf u




end At

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- DPeriodTransport
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open Constants
set_option maxRecDepth 8500
variable {V : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] [Finite (ResidueField V)] [CharZero V]
    [CharP (ResidueField V) p] {f : ℕ}
local notation "G₀" => LocalGroup V
local notation "K₀" => FractionRing V
local notation "A₀" => Coefficient.Closure V

theorem transport_frob (j : A₀ ≃+* RootA) (d : G₀ →* G p)
    (hd : ∀ g x, d g (j x) = j (g x)) {g : G₀}
    (hg : ResiduePower V g (p^f)) (x : residueClosure p) :
    Constants.residueAction (d g) x = x^(p^f) := by
  by_cases h : x=0
  · rw [h,map_zero,zero_pow (pow_pos (Fact.out : p.Prime).pos f).ne']
  obtain ⟨n,hn,hc,he⟩ := OverUnramified.residue_exponent h
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z,hz⟩ := rootsInTheIntegers p n hn
  obtain ⟨a,_,ha⟩ := (primitiveReduction hn hc hz).eq_pow_of_pow_eq_one he
  have hw : ¬ p ∣ n := fun hh ↦ hc ((CharP.cast_eq_zero_iff _ p n).mpr hh)
  have hx : (j.symm z.val)^n = 1 := by
    rw [← map_pow,show z.val^n=1 from congrArg Subtype.val hz.pow_eq_one,map_one]
  have h' : d g z.val = z.val ^ (p^f) := by
    simpa only [←hd g,map_pow,j.apply_symm_apply] using congrArg j (local_power_on_roots hg hn hw hx)
  have hg' : onIntegral (d g) z = z^(p^f) := Subtype.ext h'
  haveI : IsLocalHom (onIntegral (d g)).toRingHom :=
    IsLocalHom.of_surjective _ (onIntegral (d g)).surjective
  rw [←ha,map_pow,Constants.residueAction,ResidueField.map_residue]
  change residue _ (onIntegral (d g) z) ^ a = _
  rw [hg',map_pow,←pow_mul,mul_comm,pow_mul]

theorem transport_chain {π : V} (j : V →+* Inertial.O p) (hπ : j π ≠ 0)
    (s : A₀ ≃+* RootA) (h : s (algebraMap V A₀ π) = (j π).val)
    (Y : Chain (algebraMap V A₀ π) (p^f)) :
    ∃ z : ℕ → Inertial.O p, z 0=0 ∧ z 1≠0 ∧
      (∀ n, step (j π) (p^f) (z (n+1)) = z n) ∧ ∀ n, (z n).val = s (Y.x n) := by
  let a := algebraMap (Inertial.O p) RootA (j π)
  have ha : s (algebraMap V A₀ π) = a := h
  let C : Chain (algebraMap (Inertial.O p) RootA (j π)) (p^f) :=
    { index := Y.index
      x := fun n ↦ s (Y.x n)
      base := by rw [Y.base,map_zero]
      first := by rw [←map_pow,Y.first,map_neg,ha]
      recur := by
        intro n
        change step a (p^f) (s (Y.x (n+1))) = s (Y.x n)
        rw [←ha]
        exact (step.map s.toRingHom (algebraMap V A₀ π) (Y.x (n+1)) (p^f)).symm.trans (congrArg s (Y.recur n)) }
  let z : ℕ → Inertial.O p := fun n ↦ ⟨C.x n,isIntegral_trans _ (C.integral n)⟩
  refine ⟨z,Subtype.ext C.base,?_,?_,fun _ ↦ rfl⟩
  · intro hh
    exact C.nonzero_of (fun h₀ ↦ hπ (Subtype.ext h₀)) 0 (congrArg Subtype.val hh)
  intro n
  apply Subtype.ext
  exact (step.map (Inertial.O p).val.toRingHom _ _ _).trans (C.recur n)




end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- DPeriodCanonical
section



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

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
attribute [local instance] crystallineAlg cpBase perAlg
set_option maxHeartbeats 4900000
set_option maxRecDepth 9500

variable (Z : Frobenii) (hs : RationalSen.tensorCriterion) (hs' : senRational)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p)
    (h : Tilt.input (packageOf.{u} Z))

abbrev actual := Tilt.full (packageOf.{u} Z) hs hf h

abbrev actualP (p : ℕ) [Fact p.Prime] :=
  ((actual.{u} Z hs hf h).family.order p).asPeriods hs' (hf p)

abbrev actualW (p : ℕ) [Fact p.Prime] :=
  ((actual.{u} Z hs hf h).family.order p).asValuation hs' (hf p)

theorem actual_eval (a : Bcris p) :
    inField (actualP.{u} Z hs hs' hf h p) a = carried.{u} Z p a.val :=
  ((actual.{u} Z hs hf h).atPrime p).V.constant_copy a

theorem actual_integral (a : Acris p) :
    inField (actualP.{u} Z hs hs' hf h p) (intoB p a) ∈ (actualW.{u} Z hs hs' hf h p).O := by
  rw [actual_eval]
  exact ((datum p).mem_plus (carried.{u} Z p) a.val).mpr (inK a)

theorem actual_residue (w : Witt p) :
    (actualW.{u} Z hs hs' hf h p).θ ⟨inField (actualP.{u} Z hs hs' hf h p)
      (intoB p (input p w)),actual_integral.{u} Z hs hs' hf h _⟩=theta p w := by
  let A := actualW.{u} Z hs hs' hf h p
  let x := integralMapAt (packageOf.{u} Z) (integral.{u} Z p) w
  have he : (⟨inField (actualP.{u} Z hs hs' hf h p) (intoB p (input p w)),
      actual_integral.{u} Z hs hs' hf h _⟩ : A.O)=x :=
    Subtype.ext (actual_eval.{u} Z hs hs' hf h _)
  rw [he]
  exact restrict_eq.{u} Z w

theorem actual_divides :
    let W := actualW.{u} Z hs hs' hf h p
    ∀ z : W.O, W.θ z=0 → (⟨W.t,W.positive⟩ : W.O) ∣ z := by
  intro W z hz
  have he := ((actual.{u} Z hs hf h).atPrime p).generator
  have hm : z ∈ RingHom.ker ((actual.{u} Z hs hf h).atPrime p).θ := hz
  rw [he,Ideal.mem_span_singleton] at hm
  exact hm

def actualData (p : ℕ) [Fact p.Prime] :
    At (actualP.{u} Z hs hs' hf h p) (actualW.{u} Z hs hs' hf h p) where
  j := intoB p
  inj := fun {a b} h ↦ Subtype.ext (show (intoB p a).val = (intoB p b).val from congrArg Subtype.val h)
  scalar z := Subtype.ext (integral_map_base z).symm
  frobenius := frobB (Z p)
  action := actB
  commute := commuteB (Z p)
  t := tUnit p
  eigen := eigenB (Z p)
  tate := actual_eval.{u} Z hs hs' hf h _
  integral := actual_integral.{u} Z hs hs' hf h
  residue := actual_residue.{u} Z hs hs' hf h
  divides := actual_divides.{u} Z hs hs' hf h



end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- CFAt
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental BUFM.Periods.FilteredDescent AtCoefficient.PrimitiveDescent
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 8400
variable [IsDomain B.R] [FiniteDimensional ℚ_[p] M]

namespace At
variable (T : At P W)

theorem rationalUnit (q : ℚ_[p]) (hq : q ≠ 0) :
    ∃ u : ℤ_[p]ˣ, q = algebraMap ℤ_[p] ℚ_[p] u.val * (prime p).val ^ q.valuation := by
  let z := q * (p : ℚ_[p]) ^ (-q.valuation)
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hz : ‖z‖ = 1 := by
    have h' : z.valuation = 0 := by
      unfold z
      rw [Padic.valuation_mul hq (zpow_ne_zero _ hp),Padic.valuation_zpow,
        Padic.valuation_p,mul_one,add_neg_cancel]
    rw [Padic.norm_eq_zpow_neg_valuation (mul_ne_zero hq (zpow_ne_zero _ hp) : z ≠ 0),
      h',neg_zero,zpow_zero]
  refine ⟨PadicInt.mkUnits hz,?_⟩
  change q = q * (p : ℚ_[p]) ^ (-q.valuation) * p ^ q.valuation
  rw [mul_assoc,zpow_neg,inv_mul_cancel₀ (zpow_ne_zero _ hp),mul_one]

theorem degree_rational (q : ℚ_[p]) :
    degree p (algebraMap ℚ_[p] M q) = (q.valuation:ℚ) := by
  have hn : (finrank ℚ_[p] M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Module.finrank_pos (R:=ℚ_[p]) (M:=M)).ne'
  rw [AtCoefficient.PrimitiveDescent.degree,Algebra.norm_algebraMap,Padic.valuation_pow,Int.cast_mul,Int.cast_natCast,
    mul_comm,mul_div_cancel_right₀ _ hn]

theorem nonunit (W : P.ValuationData) : ¬ Clean W.O.toSubring W.t := by
  intro hc
  have hu : IsUnit (⟨W.t,W.positive⟩ : W.O) := hc.isUnit
  exact (hu.map W.θ).ne_zero W.zero

include T in
theorem correct (q : ℚ_[p]) (hq : q ≠ 0) : ∃ (s : B.R) (d : ℤ),
    (d:ℚ) = degree p (algebraMap ℚ_[p] M q) ∧ D.φ s = s * algebraMap ℚ_[p] B.R q ∧
    Clean W.O.toSubring (W.t^(-d)*inField P s) := by
  obtain ⟨u,hu⟩ := rationalUnit q hq
  obtain ⟨x,hx,he⟩ := T.scalar_period (f:=1) (by decide) u⁻¹
  rw [inv_inv,pow_one] at he
  have hc : Clean W.O.toSubring (inField P (T.j x)) :=
    Clean.of_unit ((inField P).comp T.j) T.integral hx
  obtain ⟨s,hs,ht⟩ := shifted_line T.eigen' q.valuation he T.tate hc
  rw [←hu] at hs
  exact ⟨s,q.valuation,(degree_rational q).symm,hs,ht⟩

include T in
theorem data {j : M →ₐ[ℚ_[p]] B.R} {σ : M ≃ₐ[ℚ_[p]] M}
    (he : ∀ y, D.φ (j y) = j (σ y)) (hm : ∀ y, inField P (j y) ∈ W.O) :
    ScalarData σ D.φ j (inField P) W.O.toSubring W.t (degree p) where
  comm := he
  mult := degree_mul p
  stable := degree_fixed σ
  mem := hm
  fixed := fixed_raw W
  t_ne := W.nz
  positive := W.positive
  proper := nonunit W
  correction := T.correct


end At
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- DPeriodTwistAt
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 8400
variable [IsDomain B.R] [FiniteDimensional ℚ_[p] M]
    {V : Type u} [CommRing V] [Algebra ℤ_[p] V]
    [Algebra ℤ_[p] M] [Algebra V M] [IsScalarTower ℤ_[p] V M] [IsScalarTower ℤ_[p] ℚ_[p] M]
    {ι : Type v} [Fintype ι] {f : ℕ} {π : V}
local notation "IT" => Acris p ⊗[ℤ_[p]] V
local notation "IR" => Ext.right ℤ_[p] (Acris p) V
local notation "IL" => Ext.left ℤ_[p] (Acris p) V
local notation "E" => residueClosure p
namespace At
variable (T : At P W)
local notation "Q" => extension T V M
local notation "X" => window T M

variable [IsDomain V] [IsDiscreteValuationRing V] [CharZero V]
    [CharP (ResidueField V) p] [Finite (ResidueField V)] [IsAdicComplete (maximalIdeal V) V]
    [Module.Free ℤ_[p] V] [Module.Finite ℤ_[p] V]
    {j : V →+* Inertial.O p} [IsLocalHom j]
local notation "r₀" => RingHom.comp (ResidueField.map j) (IsLocalRing.residue V)

attribute [local instance] closed_residue
include T
theorem one_generator (A : Marker p f r₀) {g : G p}
    (hg : ∀ x, Constants.residueAction g x = x^(p^f)) :
    ∃ w : B.R, (D.φ^f) w = w ∧ Bounded D.φ (inField P) W.O.toSubring w ∧
      Function.Injective (fun a : Fin f ↦ (D.φ^a.val) w) ∧
      ∀ n : ℕ, B.σ g ((D.φ^n) w)=(D.φ^n) w := by
  let a : E := r₀ A.z.val
  have ha : IsPrimitiveRoot a (p^f-1) :=
    A.gen.map_of_injective (f:=ResidueField.map j) (ResidueField.map j).injective
  let t := WittVector.teichmuller p a
  let w := T.j (constA p t)
  have hw : (D.φ^f) w = w := by
    have hm := Nat.one_lt_pow A.pos.ne' (Fact.out : p.Prime).one_lt
    unfold w t
    rw [T.rational_iter,const_frobA,Unram.atTeich,show p^f=p^f-1+1 by omega,
      pow_succ,ha.pow_eq_one,one_mul]
  refine ⟨w,hw,?_,?_,?_⟩
  · intro n
    unfold w
    rw [T.rational_iter]
    exact T.integral _
  · intro x y h
    dsimp only [w,t] at h
    rw [T.rational_iter,T.rational_iter,const_frobA,const_frobA,Unram.atTeich,Unram.atTeich] at h
    have ht := congrArg (fun s : W₀ p ↦ s.coeff 0) (constA_injective p (T.inj h))
    simp only [WittVector.teichmuller_coeff_zero] at ht
    exact Fin.ext (index_inj ha x.isLt y.isLt ht)
  · intro n
    induction n with
    | zero =>
      have h : B.σ g w = (D.φ^f) w := by
        unfold w
        rw [T.action,T.rational_iter,const_action hg]
      exact h.trans hw
    | succ n ih =>
      rw [pow_succ',AlgHom.mul_apply,T.commute,ih]

theorem one_twist (A : Marker p f r₀) (b : Basis ι ℤ_[p] V) (hπ : Irreducible π)
    (u : Vˣ) {g : G p} (hg : ∀ x, Constants.residueAction g x = x^(p^f)) :
    ∃ v : Abs, IsUnit v ∧ Ext.orbit D.φ v f = R₁ (algebraMap V M u.val)*v ∧
      (∀ n s, Clean W.O.toSubring (read P s (Ext.orbit D.φ v n))) ∧
      Ext.op M (B.σ g).toAlgHom v = R₁ (algebraMap V M u.val)*v := by
  obtain ⟨c,hc,he⟩ := A.twist b hπ u
  let v := Ext.op V (constA p) c
  have hv : IsUnit v := hc.map _
  have hh : Ext.orbit (frobA p) v f = IR u.val*v := by
    unfold v Ext.orbit
    rw [op_const_frob,he,map_mul,Ext.op_right]
  have hp : Ext.orbit D.φ ((Q).apply v) f = R₁ (algebraMap V M u.val)*(Q).apply v := by
    rw [(Q).orbit_apply (frobA p) _ T.frobenius,hh,map_mul,(Q).onR]
    rfl
  refine ⟨(Q).apply v,hv.map _,hp,(X).integral_unit Q T.integral T.frobenius hv,?_⟩
  rw [←hp,(Q).op_apply (autoA g) _ (T.action g),(Q).orbit_apply (frobA p) _ T.frobenius]
  exact congrArg (Q).apply (const_action_tensor hg c)



end At

end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- CFAtLines
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental BUFM.Periods.FilteredDescent AtCoefficient.PrimitiveDescent
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 8400
variable [IsDomain B.R] [FiniteDimensional ℚ_[p] M]

open BUFM.Periods.Weil.RationalDescent.Trivialization
namespace At
variable (T : At P W)

def inc (B : Model p) : B.R →ₐ[ℚ_[p]] Polynomial (ULift.{u} B.R) :=
  Polynomial.CAlgHom.comp (copy ℚ_[p] B.R).symm.toAlgHom

theorem inj_inc : Function.Injective (inc.{u} B) :=
  fun _ _ h ↦ congrArg ULift.down (C_injective h)

theorem killed (x : (Polynomial (ULift.{u} B.R))) (h : ((-Monodromy.derivation ℚ_[p] (ULift.{u} B.R))) x = 0) : ∃ y, x = inc B y := by
  haveI : IsDomain (ULift.{u} B.R) := (copy ℚ_[p] B.R).injective.isDomain (copy ℚ_[p] B.R).toRingEquiv.toRingHom
  haveI : CharZero (ULift.{u} B.R) := charZero_of_injective_algebraMap
    (algebraMap ℚ_[p] (ULift.{u} B.R)).injective
  have h₀ : -derivative x = 0 := h
  exact ⟨(x.coeff 0).down,eq_C_of_derivative_eq_zero (neg_eq_zero.mp h₀)⟩

theorem leibniz (x y : (Polynomial (ULift.{u} B.R))) : ((-Monodromy.derivation ℚ_[p] (ULift.{u} B.R))) (x*y) = x*(((-Monodromy.derivation ℚ_[p] (ULift.{u} B.R))) y) + (((-Monodromy.derivation ℚ_[p] (ULift.{u} B.R))) x)*y := by
  change -derivative (x*y) = x*(-derivative y) + (-derivative x)*y
  rw [derivative_mul]
  ring

theorem phi_inc (D : Logarithm B) (y : B.R) : copyOp.{u} (Change.frobenius D) (inc B y) = inc B (D.φ y) := by
  apply (down B).injective
  change down B (copyOp (Change.frobenius D) (C (ULift.up y))) = down B (C (ULift.up (D.φ y)))
  rw [down_copy,down_C,down_C,frobenius_C]

include T in
theorem lines {j : M →ₐ[ℚ_[p]] ULift.{u} B.R} {σ : M ≃ₐ[ℚ_[p]] M}
    (hσ : ∀ a, (copyOp.{u} (Change.frobenius D)) (C (j a)) = C (j (σ a))) [Algebra M P.Y]
    (i : letI := (C.comp j.toRingHom).toAlgebra; (Polynomial (ULift.{u} B.R)) →ₐ[M] P.Y)
    (hi : ∀ x, i x = P.j x) (hm : ∀ a : M, algebraMap M P.Y a ∈ W.O) :
    letI := (C.comp j.toRingHom).toAlgebra
    Lines ((-Monodromy.derivation ℚ_[p] (ULift.{u} B.R))) (copyOp.{u} (Change.frobenius D)) i W.t W.O.toSubring (AtCoefficient.PrimitiveDescent.degree p) := by
  letI := (C.comp j.toRingHom).toAlgebra
  let j' := (copy ℚ_[p] B.R).toAlgHom.comp j
  have he (a) : D.φ (j' a) = j' (σ a) := by
    apply inj_inc.{u}
    rw [←phi_inc]
    exact hσ a
  have hx (y : B.R) : i (inc B y) = inField P y := hi _
  have ha (a) : inField P (j' a) ∈ W.O := by
    rw [←hx]
    change i (algebraMap M _ a) ∈ W.O
    rw [i.commutes]
    exact hm _
  exact (T.data he ha).lines _ _ i (inc B) inj_inc killed (phi_inc D) hx (fun _ ↦ rfl)


end At
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- CFRawRatio
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental BUFM.Periods.FilteredDescent
attribute [local instance] perAlg cpBase wint aint
set_option maxRecDepth 8400
variable [FiniteDimensional ℚ_[p] M]
    {M₀ : Type u} [Field M₀] [Algebra ℚ_[p] M₀] {b : M →ₐ[ℚ_[p]] RootA}
    {e : M₀ →ₐ[ℚ_[p]] M}

def actions (P : ScalarPeriods.{u} D) (b : M →ₐ[ℚ_[p]] RootA) : Set (P.Y →+* P.Y) :=
  Set.range fun g : b.fieldRange.fixingSubgroup ↦ (P.ρ g.val).toRingEquiv.toRingHom

def basicRatios (P : ScalarPeriods.{u} D) : Prop :=
  ∀ (a : RootA) (x y : B.R), inField P y ≠ 0 → P.ι a * inField P y = inField P x →
    a ∈ maximalUnramified p

theorem fixed_label {b : M →ₐ[ℚ_[p]] RootA} {x : P.Y} (h : ∀ g ∈ actions (M:=M) P b, g x = x) :
    ∃ y : M, P.ι (b y) = x := by
  let L := b.fieldRange
  haveI : FiniteDimensional ℚ_[p] L :=
    (AlgEquiv.ofInjectiveField b).toLinearEquiv.finiteDimensional
  obtain ⟨z,rfl⟩ := P.algebraic L.fixingSubgroup L.fixingSubgroup_isOpen x
    (fun g hg ↦ h _ ⟨⟨g,hg⟩,rfl⟩)
  have hz : z ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L,IntermediateField.mem_fixedField_iff]
    intro g hg
    apply P.ι.injective
    exact (P.onClosure g z).symm.trans (h _ ⟨⟨g,hg⟩,rfl⟩)
  obtain ⟨y,hy⟩ := hz
  exact ⟨y,congrArg P.ι hy⟩

theorem ratio_algebraic [IsDomain B.R] (hr : basicRatios P) (a : RootA)
    (x y : rawRing.{u} B) (hy : P.j y ≠ 0) (hx : P.ι a * P.j y = P.j x) :
    a ∈ maximalUnramified p := by
  letI := (copy.{u} ℚ_[p] B.R).injective.isDomain (copy ℚ_[p] B.R).toRingEquiv.toRingHom
  have ha : IsAlgebraic ℚ_[p] (P.ι a) :=
    ((Algebra.IsIntegral.isIntegral (R:=ℚ_[p]) a).map P.ι).isAlgebraic
  obtain ⟨c,d,hd,he⟩ := algebraic_ratio (f:=rationalMap P.j) (a:=x) (b:=y)
    P.inclusion hy hx ha
  exact hr a c.down d.down hd he

theorem fixed_ratio {b : M →ₐ[ℚ_[p]] RootA} [IsDomain B.R] [Algebra M₀ M] [Algebra M₀ P.Y]
    [Algebra M₀ (rawRing.{u} B)] (hr : basicRatios P)
    (he : ∀ y, b y ∈ maximalUnramified p ↔ ∃ x, algebraMap M₀ M x = y)
    (i : rawRing.{u} B →ₐ[M₀] P.Y) (l : M →ₐ[M₀] P.Y)
    (hi : ∀ a, i a = P.j a) (hl : ∀ y, l y = P.ι (b y)) :
    RatioTest (algebraMap M₀ (rawRing.{u} B)) i.toRingHom (actions (M:=M) P b) := by
  intro x c d hd hx hg
  obtain ⟨y,rfl⟩ := fixed_label hg
  have h := ratio_algebraic hr (b y) c d (by rw [←hi];exact hd) (by rw [←hi,←hi];exact hx)
  obtain ⟨z,rfl⟩ := (he y).mp h
  exact ⟨z,(i.commutes z).trans ((l.commutes z).symm.trans (hl _))⟩

variable (Z : Frobenii) (hs : RationalSen.tensorCriterion) (hs' : senRational)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p)
    (h : Tilt.input (packageOf.{u} Z))

theorem actual_ratios (p : ℕ) [Fact p.Prime] : basicRatios (actualP.{u} Z hs hs' hf h p) := by
  intro a b c hc hb
  change inField _ (c : Bcris p) ≠ 0 at hc
  rw [actual_eval] at hc
  rw [actual_eval,actual_eval] at hb
  exact (IntermediateField.mem_fixedField_iff _ _).mpr
    (Gauss.local_ratio Z (actualP.{u} Z hs hs' hf h p).ι a b c hc hb)



end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- CFRawMotion
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental BUFM.Periods.FilteredDescent
attribute [local instance] perAlg cpBase wint aint
set_option maxRecDepth 8400
variable [FiniteDimensional ℚ_[p] M]
    {M₀ : Type u} [Field M₀] [Algebra ℚ_[p] M₀] {b : M →ₐ[ℚ_[p]] RootA}
    {e : M₀ →ₐ[ℚ_[p]] M}

open BUFM.Periods.Weil.RationalDescent.Trivialization
theorem commute_frobenius
    (hc : ∀ g x, B.σ g (D.φ x) = D.φ (B.σ g x))
    (ht : ∀ g, D.φ (D.c g) = (p:B.R)*D.c g)
    (g : G p) (x : (Polynomial (ULift.{u} B.R))) :
    (copyOp.{u} (Change.frobenius D)) (copyOp (act D g) x) = copyOp (act D g) ((copyOp.{u} (Change.frobenius D)) x) := by
  have he : (act D g).toRingHom.comp (Change.frobenius D).toRingHom =
      (Change.frobenius D).toRingHom.comp (act D g).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro x
      change act D g (Change.frobenius D (C x)) = Change.frobenius D (act D g (C x))
      rw [frobenius_C,Kummer.act_constant,Kummer.act_constant,frobenius_C,hc]
    · change act D g (Change.frobenius D X) = Change.frobenius D (act D g X)
      rw [frobenius_X,Kummer.act_X,map_mul,map_natCast,Kummer.act_X,
        map_add,frobenius_X,frobenius_C,ht,map_mul,map_natCast,mul_add]
  apply (down B).injective
  rw [down_copy,down_copy,down_copy,down_copy]
  exact (DFunLike.congr_fun he _).symm

theorem commute_derivative (g : G p) (x : Polynomial B.R) :
    derivative (act D g x) = act D g (derivative x) := by
  induction x using Polynomial.induction_on with
  | C a => rw [Kummer.act_constant,derivative_C,derivative_C,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | monomial n a ih =>
    have he : derivative (act D g X) = 1 := by
      rw [Kummer.act_X,map_add,derivative_X,derivative_C,add_zero]
    rw [pow_succ,←mul_assoc,map_mul,derivative_mul,ih,he]
    conv_rhs =>
      rw [derivative_mul,derivative_X,mul_one,map_add,map_mul]
    rw [mul_one]

theorem commute_delta (g : G p) (x : (Polynomial (ULift.{u} B.R))) :
    ((-Monodromy.derivation ℚ_[p] (ULift.{u} B.R))) (copyOp (act D g) x) = copyOp (act D g) (((-Monodromy.derivation ℚ_[p] (ULift.{u} B.R))) x) := by
  have he (y : (Polynomial (ULift.{u} B.R))) : down B (derivative y) = derivative (down B y) :=
    (Polynomial.derivative_map _ _).symm
  apply (down B).injective
  change down B (-derivative _) = down B (copyOp (act D g) (-derivative x))
  rw [map_neg,he,down_copy,commute_derivative,down_copy,map_neg,he,map_neg]

theorem motions [Algebra M₀ M] [Algebra M₀ P.Y] [Algebra M₀ (rawRing.{u} B)]
    (T : At P W) (ht : ∀ g, D.φ (D.c g) = (p:B.R)*D.c g)
    (i : rawRing.{u} B →ₐ[M₀] P.Y) (l : M →ₐ[M₀] P.Y)
    (b : M →ₐ[ℚ_[p]] RootA) (hi : ∀ a, i a = P.j a) (hl : ∀ y, l y = P.ι (b y)) :
    ∀ g ∈ actions P b, Nonempty (Motion ((-Monodromy.derivation ℚ_[p] (ULift.{u} B.R))) (copyOp.{u} (Change.frobenius D)) i l W.t W.O.toSubring g) := by
  rintro _ ⟨γ,rfl⟩
  let γ' := γ⁻¹
  have hu : Clean W.O.toSubring (algebraMap ℚ_[p] P.Y (SinglePlace.Hodge.TateFixed.χ γ'.val).val) :=
    Clean.of_field _ (fun c ↦ W.O.algebraMap_mem c)
      ((SinglePlace.Hodge.TateFixed.χ γ'.val).isUnit.map (algebraMap ℤ_[p] ℚ_[p])).ne_zero
  refine ⟨Motion.ofRing (u:=(P.ρ γ'.val).toRingEquiv.toRingHom)
    (τ:=(copyOp (act D γ'.val)).toRingHom) ?_ ?_ ?_ ?_
    (commute_frobenius T.commute ht γ'.val) (commute_delta γ'.val)
    (action_steps _ ?_ hu (W.tate γ'.val))⟩
  · intro x y h
    apply P.inclusion
    rw [←hi,←hi,h]
  · intro z
    change P.ρ γ.val (P.ρ γ.val⁻¹ z) = z
    rw [map_inv]
    exact (P.ρ γ.val).apply_symm_apply _
  · intro a
    rw [hi,hi]
    exact (P.onRing γ'.val _).symm
  · intro a
    rw [hl]
    change P.ρ γ'.val (P.ι (b a)) = P.ι (b a)
    rw [P.onClosure,(b.fieldRange.mem_fixingSubgroup_iff _).mp γ'.property _
      (AlgHom.mem_fieldRange.mpr ⟨a,rfl⟩)]
  intro z hz
  obtain ⟨y,hy,_⟩ := W.equivariant γ'.val ⟨z,hz⟩
  exact hy ▸ y.property


end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- CFDescent
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental BUFM.Periods.FilteredDescent
attribute [local instance] perAlg cpBase wint aint
set_option maxRecDepth 8400
variable [FiniteDimensional ℚ_[p] M]
    {M₀ : Type u} [Field M₀] [Algebra ℚ_[p] M₀] {b : M →ₐ[ℚ_[p]] RootA}
    {e : M₀ →ₐ[ℚ_[p]] M}

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open FilteredTest FilteredTest.Operators
open scoped TensorProduct
attribute [local instance] Canonical.restricted Canonical.tower
variable [FiniteDimensional ℚ_[p] M₀] [IsDomain B.R]
set_option maxHeartbeats 6500000

theorem descent_from_inequalities
    (T : At P W) (hr : basicRatios P) (ht : ∀ g, D.φ (D.c g) = (p:B.R)*D.c g)
    (b : M →ₐ[ℚ_[p]] RootA) (e : M₀ →ₐ[ℚ_[p]] M) (σ : M₀ ≃ₐ[ℚ_[p]] M₀)
    (he : ∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x = y)
    (j : M₀ →ₐ[ℚ_[p]] ULift.{u} B.R)
    (hσ : ∀ x, copyOp (Change.frobenius D) (C (j x)) = C (j (σ x))) :
    letI := e.toRingHom.toAlgebra
    letI := (C.comp j.toRingHom).toAlgebra
    ∀ [Algebra M₀ P.Y] (i : rawRing.{u} B →ₐ[M₀] P.Y) (l : M →ₐ[M₀] P.Y),
      (∀ a, i a = P.j a) → (∀ y, l y = P.ι (b y)) →
    ∀ {V : Type u} [AddCommGroup V] [Module M₀ V] [FiniteDimensional M₀ V]
      (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[M₀] V)
      (f : ℤ → Submodule M (M ⊗[M₀] V)),
      IsNilpotent (A : Module.End M₀ V) →
      Antitone f → (∃ a, f a = ⊤) → (∃ d, f d = ⊥) →
      inequalities (AtCoefficient.PrimitiveDescent.degree p) ψ A f →
      let S := space (Shared.compatibility j σ hσ) ψ A i l (steps W.t W.O.toSubring) f
      FiniteDimensional ℚ_[p] S ∧ descends S ∧
      (∃ U : Submodule M₀ V, ∃ hp : preserved ψ U, preserved A U ∧
        hodge f U = Trivialization.newton (AtCoefficient.PrimitiveDescent.degree p) ψ U hp ∧
        finrank ℚ_[p] S = finrank M₀ U ∧ Submodule.span (rawRing.{u} B)
          (S : Set (rawRing.{u} B ⊗[M₀] V)) = U.baseChange (rawRing.{u} B)) ∧
      (finrank ℚ_[p] S = finrank M₀ V → ∀ u : preserved ψ (⊤ : Submodule M₀ V),
        hodge f ⊤ = Trivialization.newton (AtCoefficient.PrimitiveDescent.degree p) ψ ⊤ u) := by
  letI := e.toRingHom.toAlgebra
  letI := (C.comp j.toRingHom).toAlgebra
  intro _ i l hi hl V _ _ _ ψ A f hn hf ha hd hw
  haveI : IsDomain (rawRing.{u} B) := P.inclusion.isDomain P.j
  have hi' : Function.Injective i := by
    intro x y h
    apply P.inclusion
    rwa [←hi,←hi]
  have hl' (a) : l a ∈ W.O := by rw [hl];exact algebraic_integral W _
  have hv (a : M₀) : algebraMap M₀ P.Y a ∈ W.O := by rw [←l.commutes];exact hl' _
  have h₁ := fixed_ratio (b:=b) hr (show ∀ y, b y ∈ maximalUnramified p ↔
    ∃ x, algebraMap M₀ M x = y from he) i l hi hl
  have h₂ := stable_rows (Shared.compatibility j σ hσ) ψ A f (motions T ht i l b hi hl)
  have h₃ := T.lines hσ i hi hv
  exact descent_and_degrees hi' h₁ h₂ h₃ At.leibniz hl' hf W.nz W.positive ha hd hn hw


end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- CFArithmetic
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.FixedField
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open Inertial.RationalSen
attribute [local instance] cpBase perfect_residue
variable [FiniteDimensional ℚ_[p] M]
local notation "C₀" => standardCp p

theorem unbounded_degree (p : ℕ) [Fact p.Prime] : ¬FiniteDimensional ℚ_[p] (A p) := by
  intro h
  let n := finrank ℚ_[p] (A p)
  have hn : 0<n := finrank_pos
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ_[p] (A p) p)
    (n:=n+1) (by omega)
  have hv := congrArg (fun x ↦ (Algebra.norm ℚ_[p] x).valuation) hz
  dsimp only at hv
  rw [map_pow,Algebra.norm_algebraMap,Padic.valuation_pow,Padic.valuation_pow,
    Padic.valuation_p,mul_one] at hv
  let a := (Algebra.norm ℚ_[p] z).valuation
  change ((n+1:ℕ):ℤ)*a=n at hv
  have hn' : 0 < (n:ℤ) := by omega
  rcases le_or_gt a 0 with ha|ha
  · have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ ((n+1:ℕ):ℤ) by omega) ha
    omega
  have := mul_le_mul_of_nonneg_left (show 1≤a by omega)
    (show 0 ≤ ((n+1:ℕ):ℤ) by omega)
  omega

theorem nr_norm {x : k₀ p} (hx : x ≠ 0) : ∃ n : ℤ, ‖nr p x‖ = (p:ℝ)^n := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A:=W₀ p) x
  have ha : a ≠ 0 := by intro e; rw [e,map_zero,zero_div] at hx;exact hx rfl
  obtain ⟨m,u,hu⟩ := WittVector.exists_eq_pow_p_mul' a ha
  obtain ⟨n,v,hv⟩ := WittVector.exists_eq_pow_p_mul' b (nonZeroDivisors.ne_zero hb)
  have hpn : ‖w p (p:W₀ p)‖ = (p:ℝ)⁻¹ := by
    rw [map_natCast,cast_norm C₀,Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (NeZero.ne _)),
      Padic.valuation_p,zpow_neg,zpow_one]
  refine ⟨-(m:ℤ)-(-(n:ℤ)),?_⟩
  rw [map_div₀,nr_witt,nr_witt,hu,hv,map_mul,map_mul,map_pow,map_pow,norm_div,norm_mul,norm_mul,
    unit_norm (w p) w_bound,unit_norm (w p) w_bound,norm_pow,norm_pow,hpn,mul_one,mul_one,
    zpow_sub₀ (by exact_mod_cast (NeZero.ne p)),zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,
    inv_pow,inv_pow]

theorem labels_norm (b d : M →ₐ[ℚ_[p]] RootA) (x : M) :
    ‖emb C₀ (b x)‖ = ‖emb C₀ (d x)‖ := by
  let e : M ≃ₐ[ℚ_[p]] b.fieldRange := AlgEquiv.ofInjectiveField b
  let f (a : M →ₐ[ℚ_[p]] RootA) := (emb C₀).comp (a.comp e.symm.toAlgHom).toRingHom
  have he (a : M →ₐ[ℚ_[p]] RootA) (c : ℚ_[p]) :
      ‖f a (algebraMap ℚ_[p] b.fieldRange c)‖ = ‖c‖ := by
    change ‖emb C₀ ((a.comp e.symm.toAlgHom) (algebraMap ℚ_[p] b.fieldRange c))‖ = _
    rw [AlgHom.commutes,rational_magnitude]
  have h := Norms.algebraic (F:=ℚ_[p]) (f b) (f d) (he b) (he d) (e x)
  change ‖emb C₀ (b (e.symm (e x)))‖ = ‖emb C₀ (d (e.symm (e x)))‖ at h
  rwa [e.symm_apply_apply] at h

theorem alg_norm (b : M →ₐ[ℚ_[p]] RootA) (x : M) :
    ‖Algebra.norm ℚ_[p] x‖ = ‖emb C₀ (b x)‖ ^ finrank ℚ_[p] M := by
  rw [←rational_magnitude C₀,Algebra.norm_eq_prod_embeddings ℚ_[p] RootA,map_prod,norm_prod]
  simp_rw [fun a ↦ labels_norm a b x]
  rw [Finset.prod_const,Finset.card_univ,AlgHom.card]

theorem unramified_degree (b : M →ₐ[ℚ_[p]] RootA) (hb : ∀ x, b x ∈ maximalUnramified p)
    (x : M) : ∃ n : ℤ, AtCoefficient.PrimitiveDescent.degree p x = (n:ℚ) := by
  unfold AtCoefficient.PrimitiveDescent.degree
  by_cases hx : x=0
  · exact ⟨0,by simp [hx,Padic.valuation_zero]⟩
  obtain ⟨z,hz⟩ := w_algebraic (p:=p) ⟨b x,hb x⟩
  have hne : z ≠ 0 := by
    intro e
    rw [e,map_zero] at hz
    exact ((map_ne_zero_iff _ (emb C₀).injective).mpr ((map_ne_zero_iff _ b.injective).mpr hx)) hz.symm
  obtain ⟨n,hn⟩ := nr_norm hne
  have he : ‖Algebra.norm ℚ_[p] x‖ = ((p:ℝ)^n)^finrank ℚ_[p] M := by
    rw [alg_norm b,←hn,hz]
  rw [Padic.norm_eq_zpow_neg_valuation (Algebra.norm_ne_zero_iff.mpr hx),
    ←zpow_natCast ((p:ℝ)^n),←zpow_mul] at he
  have hp : 1<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hd := (zpow_right_inj₀ (zero_lt_one.trans hp) hp.ne').mp he
  refine ⟨-n,?_⟩
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (finrank_pos (R:=ℚ_[p]) (M:=M)).ne'),Int.cast_neg]
  have hc := congrArg (fun x : ℤ ↦ (x:ℚ)) hd
  simp only [Int.cast_neg,Int.cast_mul,Int.cast_natCast] at hc
  linarith



end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- CFTwist
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental BUFM.Periods.FilteredDescent
attribute [local instance] perAlg cpBase wint aint
set_option maxRecDepth 8400
variable [FiniteDimensional ℚ_[p] M]
    {M₀ : Type u} [Field M₀] [Algebra ℚ_[p] M₀] {b : M →ₐ[ℚ_[p]] RootA}
    {e : M₀ →ₐ[ℚ_[p]] M}

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open FilteredTest FilteredTest.Operators
open scoped TensorProduct
attribute [local instance] Canonical.restricted Canonical.tower
variable [FiniteDimensional ℚ_[p] M₀] [IsDomain B.R]
set_option maxHeartbeats 6500000

theorem twists [Algebra M₀ M] [Algebra M₀ P.Y] [Algebra M₀ (rawRing.{u} B)]
    (T : At P W) (ht : ∀ g, D.φ (D.c g) = (p:B.R)*D.c g)
    (i : rawRing.{u} B →ₐ[M₀] P.Y) (l : M →ₐ[M₀] P.Y)
    (b : M →ₐ[ℚ_[p]] RootA) (hi : ∀ a, i a = P.j a) (hl : ∀ y, l y = P.ι (b y)) :
    Twisted ((-Monodromy.derivation ℚ_[p] (ULift.{u} B.R))) (copyOp.{u} (Change.frobenius D)) i l W.t W.O.toSubring (actions P b) := by
  rintro _ ⟨γ,rfl⟩
  obtain ⟨m⟩ := motions T ht i l b hi hl _ ⟨γ,rfl⟩
  let u := SinglePlace.Hodge.TateFixed.χ γ.val⁻¹
  refine ⟨m,algebraMap ℤ_[p] ℚ_[p] u.val,(u.isUnit.map _).ne_zero,?_⟩
  have ht' : m.u W.t = P.ρ γ.val⁻¹ W.t := by
    apply (P.ρ γ.val).injective
    apply Eq.trans (m.inverse W.t)
    rw [map_inv];exact ((P.ρ γ.val).apply_symm_apply _).symm
  rw [ht',hi]
  exact W.tate γ.val⁻¹

theorem period_eigen [Algebra M₀ P.Y] [Algebra M₀ (rawRing.{u} B)]
    (T : At P W) (i : rawRing.{u} B →ₐ[M₀] P.Y) (hi : ∀ a, i a = P.j a) :
    ∃ w : rawRing.{u} B, i w = W.t ∧ (copyOp.{u} (Change.frobenius D)) w = algebraMap M₀ (rawRing.{u} B) (p:M₀)*w := by
  refine ⟨At.inc B T.t.val,(hi _).trans T.tate,?_⟩
  rw [At.phi_inc,T.eigen,map_mul,map_natCast,map_natCast]



end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- ITwist
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 8400
variable [IsDomain B.R] [FiniteDimensional ℚ_[p] M]
    {V : Type u} [CommRing V] [Algebra ℤ_[p] V]
    [Algebra ℤ_[p] M] [Algebra V M] [IsScalarTower ℤ_[p] V M] [IsScalarTower ℤ_[p] ℚ_[p] M]
    {ι : Type v} [Fintype ι] {f : ℕ} {π : V}
local notation "IT" => Acris p ⊗[ℤ_[p]] V
local notation "IR" => Ext.right ℤ_[p] (Acris p) V
local notation "IL" => Ext.left ℤ_[p] (Acris p) V
local notation "E" => residueClosure p
namespace At
variable (T : At P W)
local notation "Q" => extension T V M
local notation "X" => window T M

variable [IsDomain V] [IsDiscreteValuationRing V] [CharZero V]
    [CharP (ResidueField V) p] [Finite (ResidueField V)] [IsAdicComplete (maximalIdeal V) V]
    [Module.Free ℤ_[p] V] [Module.Finite ℤ_[p] V]
    {j : V →+* Inertial.O p} [IsLocalHom j]
local notation "r₀" => RingHom.comp (ResidueField.map j) (IsLocalRing.residue V)

attribute [local instance] closed_residue

include T in
theorem principal_at {g : ℕ} (b : Basis ι ℤ_[p] V) (hf : 0 < f)
    (hπ : Irreducible π) (hq : Nat.card (ResidueField V) = p ^ g) (u : Vˣ) :
    ∃ v : Abs, IsUnit v ∧
      Ext.orbit D.φ v f = R₁ ((algebraMap V M u.val) ^ (p^g-1))*v ∧
      ∀ n s, Clean W.O.toSubring (read P s (Ext.orbit D.φ v n)) := by
  obtain ⟨c,hc,he⟩ := principal_twist (k:=E) b hf hπ hq u
  let v := Ext.op V (constA p) c
  have hv : IsUnit v := hc.map _
  have hh : Ext.orbit (frobA p) v f = IR (u.val ^ (p^g-1))*v := by
    unfold v Ext.orbit
    rw [op_const_frob,he,map_mul,Ext.op_right]
  refine ⟨(Q).apply v,hv.map _,?_,(X).integral_unit Q T.integral T.frobenius hv⟩
  rw [(Q).orbit_apply (frobA p) _ T.frobenius,hh,map_mul,(Q).onR,←map_pow]
  rfl


end At
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- CFIntegrate
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental BUFM.Periods.FilteredDescent
attribute [local instance] perAlg cpBase wint aint
set_option maxRecDepth 8400
variable [FiniteDimensional ℚ_[p] M]
    {M₀ : Type u} [Field M₀] [Algebra ℚ_[p] M₀] {b : M →ₐ[ℚ_[p]] RootA}
    {e : M₀ →ₐ[ℚ_[p]] M}

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open FilteredTest FilteredTest.Operators
open scoped TensorProduct
attribute [local instance] Canonical.restricted Canonical.tower
variable [FiniteDimensional ℚ_[p] M₀] [IsDomain B.R]
set_option maxHeartbeats 6500000


theorem integrate {E : Type u} [CommRing E] [Algebra ℚ_[p] E] (x : E[X]) :
    ∃ y, derivative y=x := by
  induction x using Polynomial.induction_on' with
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩
  | monomial n a =>
    have h₀ : (n:ℚ_[p])+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    let u := algebraMap ℚ_[p] E ((n:ℚ_[p])+1)⁻¹
    have h : u * ((n:E)+1) = 1 := by
      have h' := congrArg (algebraMap ℚ_[p] E) (inv_mul_cancel₀ h₀)
      rw [map_mul,map_add,map_natCast,map_one] at h'
      exact h'
    exact ⟨monomial (n+1) (a*u),by rw [derivative_monomial_succ,mul_assoc,h,mul_one]⟩

theorem rational_chain (D : Logarithm B) (x : B.R[X]) :
    derivative (Change.frobenius D x) = (p:B.R[X]) * Change.frobenius D (derivative x) := by
  have he : derivative (Change.frobenius D X) = (p:B.R[X]) := by
    rw [frobenius_X,derivative_mul,derivative_X,derivative_natCast,zero_mul,zero_add,mul_one]
  induction x using Polynomial.induction_on with
  | C a => rw [frobenius_C,derivative_C,derivative_C,map_zero,mul_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,mul_add]
  | monomial n a ih =>
    rw [pow_succ,←mul_assoc,map_mul,derivative_mul,ih,he,derivative_mul (g:=X),
      derivative_X,mul_one,map_add (Change.frobenius D),map_mul (Change.frobenius D) (derivative _) X,
      mul_add,mul_assoc,mul_comm _ (p:B.R[X])]

theorem soluble [Algebra M₀ (rawRing.{u} B)]
    (hs : ∀ x : B.R, ∃ y, D.φ y-y=x) :
    Soluble ((-Monodromy.derivation ℚ_[p] (ULift.{u} B.R)))
      (copyOp.{u} (Change.frobenius D)) (p:M₀) := by
  refine ⟨At.leibniz,?_,?_,?_⟩
  · intro x
    have he (y : (Polynomial (ULift.{u} B.R))) : down B (derivative y) = derivative (down B y) :=
      (Polynomial.derivative_map _ _).symm
    apply (down B).injective
    rw [map_natCast]
    change down B (-derivative _) = down B ((p:rawRing.{u} B)*copyOp (Change.frobenius D) (-derivative x))
    rw [map_neg,he,down_copy,rational_chain,map_mul,map_natCast,down_copy,map_neg,map_neg,he,mul_neg]
  · intro x
    obtain ⟨y,hy⟩ := integrate (p:=p) (-x)
    exact ⟨y,show -derivative y=x by rw [hy,neg_neg]⟩
  intro x hx
  obtain ⟨y,rfl⟩ := At.killed x hx
  obtain ⟨z,hz⟩ := hs y
  exact ⟨At.inc B z,show -derivative (C (ULift.up z))=0 by rw [derivative_C,neg_zero],
    by rw [At.phi_inc,←map_sub,hz]⟩


end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end
