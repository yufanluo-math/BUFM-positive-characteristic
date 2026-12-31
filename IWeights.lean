import DPeriodLine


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

theorem Clean.zpow {x : D} {H : Subring D} (hc : Clean H x) (d : ℤ) : Clean H (x^d) := by
  cases d with
  | ofNat n => simpa only [Int.ofNat_eq_coe,zpow_natCast] using hc.pow n
  | negSucc n => rw [zpow_negSucc]; exact (hc.pow _).symm

theorem Window.Line.multiple (h : P.Line i b y m g) (n : ℕ) :
    Ext.orbit P.φ y (g*n) = R₁ (m.val^n)*y := by
  induction n with
  | zero => rw [Nat.mul_zero,Ext.orbit_zero,pow_zero,map_one,one_mul]
  | succ n ih =>
    rw [Nat.mul_succ,Ext.orbit_add,h.period,Ext.orbit,map_mul,Ext.op_right,
      show Ext.op M (P.φ ^ (g*n)) y = _ from ih,pow_succ',map_mul,mul_assoc]

theorem Window.Line.shift (h : P.Line i b y m g) (n : ℕ) (d : ℤ) :
    Ext.orbit P.φ (h.unit.unit^d).val (g*n) = R₁ ((m.val^n)^d)*(h.unit.unit^d).val := by
  let α := Units.map (Ext.op M (P.φ ^ (g*n))).toMonoidHom
  let β := Units.map (R₁).toMonoidHom
  have hh : α h.unit.unit = β (m^n) * h.unit.unit := Units.ext (h.multiple n)
  change (α (h.unit.unit ^ d)).val = _
  rw [map_zpow,hh,mul_zpow,←map_zpow,Units.val_mul,←Units.val_pow_eq_pow_val,
    ←Units.val_zpow_eq_zpow_val]
  rfl

theorem shift_any {R : Type*} [CommRing R] (r : R →+* D) (b : Rˣ) (d : ℤ) :
    r (b^d).val = (r b.val)^d := by
  change ((Units.map r.toMonoidHom) (b^d)).val = _
  rw [map_zpow,Units.val_zpow_eq_zpow_val]
  rfl

theorem Window.Line.weighted (h : P.Line i b y m g) (d : ℤ) (n : ℕ) (s : E₁) :
    Clean P.U (weight i (P.r P.t.val) s ^ d *
      P.J s (Ext.orbit P.φ (h.unit.unit ^ (-d)).val n)) := by
  have hc := (P.orbit_simple h.idem h.first h.sharp n s).zpow (-d)
  rw [Ext.orbit,←RingHom.comp_apply,shift_any,RingHom.comp_apply]
  rw [lead,div_zpow,zpow_neg (weight _ _ _),div_inv_eq_mul,mul_comm] at hc
  exact hc

#print axioms Window.Line.shift
#print axioms Window.Line.weighted
end BUFM.Periods.DivisionTower
end
