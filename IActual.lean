import CoreBatch19249
import CoreBatch19240
import CoreBatch10650
import CoreBatch19225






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
open BUFM.Periods.FilteredDescent AtCoefficient.PrimitiveDescent
namespace At
variable (T : At P W) {K V : Type u} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[ℚ_[p]] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {j : K →ₐ[ℚ_[p]] B.R}

include T in
theorem fixed_vector (i : M →ₐ[ℚ_[p]] RootA) (m : SemiLinear.Model ψ M)
    (hj : ∀ a, D.φ (j a) = j (σ a)) (h : ∀ a, inField P (j a) ∈ W.O)
    {I : Type v} [Fintype I] [DecidableEq I]
    (b : Basis I K V) (hψ : Function.Injective ψ) {d : ℤ} (hd : AtCoefficient.PrimitiveDescent.degree p (b.det (ψ ∘ b)) = d) :
    ∃ y : Abs, read P i y ≠ 0 ∧ Ext.op M j m.m.val * Ext.op M D.φ y = y ∧
      ∀ s, weight i W.t s ^ d * read P s y ∈ W.O := by
  have he := m.order b (v:=AtCoefficient.PrimitiveDescent.degree p) ⟨degree_mul p,degree_fixed σ⟩ hψ
  rw [degree_rational,hd] at he
  have h₀ : (Algebra.norm ℚ_[p] m.a.val).valuation = orderOf σ * d := by exact_mod_cast he
  obtain ⟨n,hn,x,hx,hx',hc⟩ := T.scalar_periodic i m.a (orderOf_pos σ) d h₀
  obtain ⟨w,hw,hb,hi⟩ := T.any_generator (Nat.mul_pos (orderOf_pos σ) hn)
  have hm (r s) : weight i ((T.window M).r (T.window M).t.val) s ^ d *
      (T.window M).J s (Ext.orbit (T.window M).φ x r) ∈ (T.window M).U := by
    change weight i (inField P T.t.val) s ^ d * read P s (Ext.orbit D.φ x r) ∈ W.O
    rw [T.tate]
    exact (hc r s).integral
  rw [←T.tate]
  exact m.weighted_fixed (P:=T.window M) (j:=j) hj h hn hx hx' hm hw hb hi


end At
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end
