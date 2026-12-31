import DPeriodLine


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical TensorProduct
open Module
universe u v w z k h
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 190000
variable {K : Type u} {M : Type v} {A : Type w} {D : Type z} {S : Type h}
    [Field K] [Field M] [Field A] [Field D] [CommRing S] [IsDomain S]
    [Algebra K M] [Algebra K A] [Algebra K S] [Module.Finite K M]
    [Algebra.IsSeparable K M] [IsAlgClosed A] {ι : Type k} [Fintype ι]
local notation "Ring₁" => S ⊗[K] M
local notation "R₁" => Ext.right K S M
local notation "L₁" => Ext.left K S M
local notation "E₁" => M →ₐ[K] A

namespace Window
variable {P : Window K M A S D} {i : M →ₐ[K] A} {d x y : S ⊗[K] M} {m : Mˣ} {f : ℕ}
local notation "orb" => Ext.orbit P.φ
local notation "δ" => algebraMap K S

theorem Line.stab (h : P.Line i d x m f) {g : S →ₐ[K] S}
    {c : Mˣ} (he : Ext.op M g x=R₁ c.val*x) :
    c=1 ↔ Ext.op M g x=x := by
  haveI := P.nonsingleton i
  constructor
  · intro hc
    rw [he,hc,Units.val_one,map_one,one_mul]
  intro hg
  apply Units.ext
  apply (R₁).injective
  apply h.unit.mul_right_cancel
  rw [←he,hg,Units.val_one,map_one,one_mul]

theorem Line.scaled {m' : Mˣ} (h : P.Line i d x m f) (h' : P.Line i d y m' f)
    {a : Ring₁} (ha : y=a*x) :
    ∀ n s, Clean P.U (P.J s (Ext.orbit P.φ a n)) := by
  intro n s
  have he : Ext.orbit P.φ y n = Ext.orbit P.φ a n * Ext.orbit P.φ x n := by
    unfold Ext.orbit
    rw [ha,map_mul]
  exact (P.orbit_simple h'.idem h'.first h'.sharp n).ratio
    (P.orbit_simple h.idem h.first h.sharp n) he s

theorem Line.change_parameter (h : P.Line i d x m f) (hf : 0 < f)
    {u : Mˣ} (h' : P.Line i d y (m*u) f)
    (w : S) (hw : (P.φ^f) w=w) (hb : Bounded P.φ P.r P.U w)
    (hi : Function.Injective (fun i : Fin f ↦ (P.φ^i.val) w))
    (v : Ring₁) (hv : IsUnit v) (hφ : Ext.orbit P.φ v f = R₁ u.val*v)
    (hv' : ∀ n s, Clean P.U (P.J s (Ext.orbit P.φ v n)))
    (g : S →ₐ[K] S) (hg : ∀ n : ℕ, g ((P.φ^n) w)=(P.φ^n) w)
    (hg' : Ext.op M g v = R₁ u.val*v)
    {c c' : Mˣ} (he : Ext.op M g x=R₁ c.val*x) (he' : Ext.op M g y=R₁ c'.val*y) :
    c'=c*u := by
  haveI := P.nonsingleton i
  let z := y*((hv.mul h.unit).unit⁻¹).val
  have hy : y=z*(v*x) := by
    unfold z
    rw [mul_assoc,show ((hv.mul h.unit).unit⁻¹).val*(v*x)=1 from Units.inv_mul (hv.mul h.unit).unit,mul_one]
  have hz : Ext.orbit P.φ z f=z := by
    have hy' := h'.period
    rw [hy] at hy'
    unfold Ext.orbit at hy' hφ
    have hx' := h.period
    unfold Ext.orbit at hx'
    rw [map_mul,map_mul _ v x,hφ,hx',Units.val_mul,map_mul R₁,mul_mul_mul_comm (R₁ u.val),
      mul_comm (R₁ u.val),mul_left_comm] at hy'
    exact (hv.mul h.unit).mul_right_cancel
      (((m.isUnit.map R₁).mul (u.isUnit.map R₁)).mul_left_cancel hy')
  have hz' : ∀ n s, P.J s (Ext.orbit P.φ z n)∈P.U := by
    intro n s
    have hh := h.scaled h' (a:=z*v) (hy.trans (mul_assoc _ _ _).symm) n s
    have ht := hh.mul (hv' n s).symm
    have hn := (hv' n s).nz
    unfold Ext.orbit at ht hn
    rw [map_mul,map_mul,mul_assoc,mul_inv_cancel₀ hn,mul_one] at ht
    exact ht.integral
  have he₀ := P.periodic_tensor (Module.Free.chooseBasis K M) hf hz hz' w hw hb hi g hg
  apply Units.ext
  apply (R₁).injective
  apply h'.unit.mul_right_cancel
  rw [←he',hy,map_mul,map_mul _ v x,he₀,hg',he,Units.val_mul,map_mul]
  ring

#print axioms Line.change_parameter

end Window
end BUFM.Periods.DivisionTower
end
