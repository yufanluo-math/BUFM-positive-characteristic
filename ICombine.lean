import IWeights


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical TensorProduct
open Module IsLocalRing IsDiscreteValuationRing
universe u v w
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
universe h z
variable {K : Type u} {M : Type v} {A : Type w} {D : Type z} {S : Type h}
    [Field K] [Field M] [Field A] [Field D] [CommRing S] [IsDomain S]
    [Algebra K M] [Algebra K A] [Algebra K S] [Module.Finite K M]
    [Algebra.IsSeparable K M] [IsAlgClosed A]
local notation "Ring₁" => S ⊗[K] M
local notation "R₁" => Ext.right K S M
local notation "L₁" => Ext.left K S M
local notation "E₁" => M →ₐ[K] A
variable {P : Window K M A S D} {i : M →ₐ[K] A} {b y z : S ⊗[K] M} {m a : Mˣ} {f g n : ℕ}

theorem combine_identity (a m : Mˣ) (f g n : ℕ) (d : ℤ) :
    ((m.val ^ (f*n)) ^ (-d)) * ((m.val ^ ((f:ℤ)*d) / a.val^g)^n) * a.val^(g*n) = 1 := by
  rw [mul_assoc,pow_mul a.val,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ a.ne_zero)),
    zpow_neg,←zpow_natCast m.val (f*n),←zpow_mul,←zpow_natCast _ n,←zpow_mul,Int.natCast_mul,
    mul_right_comm (f:ℤ),inv_mul_cancel₀ (zpow_ne_zero _ m.ne_zero)]

theorem Window.Line.combine (h : P.Line i b y m g) (a : Mˣ) (f n : ℕ) (d : ℤ)
    (hz : IsUnit z)
    (he : Ext.orbit P.φ z (f*(g*n)) = R₁ ((m.val ^ ((f:ℤ)*d) / a.val^g)^n)*z)
    (hc : ∀ j s, Clean P.U (P.J s (Ext.orbit P.φ z j))) :
    ∃ x : Ring₁, IsUnit x ∧ Ext.orbit P.φ x (f*(g*n)) * R₁ (a.val^(g*n)) = x ∧
      ∀ j s, Clean P.U (weight i (P.r P.t.val) s ^ d * P.J s (Ext.orbit P.φ x j)) := by
  let t := (h.unit.unit ^ (-d)).val
  refine ⟨t*z,(h.unit.unit ^ (-d)).isUnit.mul hz,?_,?_⟩
  · have ht : Ext.orbit P.φ t (f*(g*n)) = R₁ ((m.val^(f*n))^(-d))*t := by
      rw [mul_left_comm f]
      exact h.shift _ _
    rw [Ext.orbit,map_mul,←Ext.orbit,←Ext.orbit,ht,he,mul_mul_mul_comm,←map_mul,
      mul_right_comm,←map_mul,combine_identity,map_one,one_mul]
  intro j s
  rw [Ext.orbit,map_mul,map_mul,←mul_assoc]
  exact (h.weighted d j s).mul (hc j s)

#print axioms Window.Line.combine
end BUFM.Periods.DivisionTower
end
