import DPeriodDescent
import DPeriodSharp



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

structure Line (P : Window K M A S D) (i : E₁) (d x : Ring₁) (m : Mˣ) (f : ℕ) : Prop where
  idem : IsIdempotentElem d
  unit : IsUnit x
  sharp : Simple P.J i (P.r P.t.val) P.U x
  first : Ext.op M P.φ x=patch d (R₁ m.val)*x
  period : Ext.orbit P.φ x f=R₁ m.val*x

theorem nonsingleton (P : Window K M A S D) (i : E₁) : Nontrivial (Ring₁) :=
  ⟨0,1,fun h ↦ zero_ne_one ((map_zero (P.J i)).symm.trans
    ((congrArg (P.J i) h).trans (map_one _)))⟩

theorem Line.multiplier (h : P.Line i d x m f) (g : S →ₐ[K] S)
    (hc : ∀ y, g (P.φ y) = P.φ (g y)) (hd : Ext.op M g d = d)
    (hs : Simple P.J i (P.r P.t.val) P.U (Ext.op M g x)) :
    ∃ c : Mˣ, Ext.op M g x=R₁ c.val*x := by
  haveI := P.nonsingleton i
  let b := Module.Free.chooseBasis K M
  let z := Ext.op M g x * (h.unit.unit⁻¹).val
  have he : Ext.op M g x=z*x := by
    unfold z
    rw [mul_assoc,show (h.unit.unit⁻¹).val*x=1 from Units.inv_mul h.unit.unit,mul_one]
  have ht : Ext.op M P.φ z = z := by
    have he' : Ext.op M P.φ (Ext.op M g x) = patch d (R₁ m.val) * Ext.op M g x := by
      rw [←Ext.op_commute P.φ g g hc,h.first,map_mul,patch_map,hd,Ext.op_right]
    rw [he,map_mul,h.first,mul_left_comm (Ext.op M P.φ z)] at he'
    exact h.unit.mul_right_cancel ((patch_unit h.idem (m.isUnit.map R₁)).mul_left_cancel he')
  have hu : ∀ j, P.J j z ∈ P.U := fun j ↦ (hs.ratio h.sharp he j).integral
  obtain ⟨c,hc⟩ := P.descends b ht hu
  have hc' : c≠0 := by
    intro hh
    apply (h.unit.map (Ext.op M g)).ne_zero
    rw [he,hc,hh,map_zero,zero_mul]
  exact ⟨Units.mk0 c hc',he.trans (congrArg (· * x) hc)⟩

theorem op_one (x : Ring₁) : Ext.op M (1 : S ≃ₐ[K] S).toAlgHom x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy]
  | tmul _ _ => rfl

theorem op_mul (g k : S ≃ₐ[K] S) (x : Ring₁) :
    Ext.op M (g*k).toAlgHom x = Ext.op M g.toAlgHom (Ext.op M k.toAlgHom x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul _ _ => rfl

universe a
theorem Line.character (h : P.Line i d x m f) {H : Type a} [Group H] (G : H →* (S ≃ₐ[K] S))
    (hc : ∀ g y, G g (P.φ y) = P.φ (G g y))
    (hd : ∀ g, Ext.op M (G g).toAlgHom d = d)
    (hs : ∀ g, Simple P.J i (P.r P.t.val) P.U (Ext.op M (G g).toAlgHom x)) :
    ∃ χ : H →* Mˣ, ∀ g, Ext.op M (G g).toAlgHom x = R₁ (χ g).val*x := by
  haveI := P.nonsingleton i
  choose c he using fun g ↦ h.multiplier (G g).toAlgHom (hc g) (hd g) (hs g)
  have hu : c 1=1 := by
    apply Units.ext
    apply (R₁).injective
    apply h.unit.mul_right_cancel
    rw [←he,map_one,op_one,Units.val_one,map_one,one_mul]
  have hm (g j : H) : c (g*j)=c g*c j := by
    apply Units.ext
    apply (R₁).injective
    apply h.unit.mul_right_cancel
    rw [←he,map_mul,op_mul,he j,map_mul,Ext.op_right,he g,Units.val_mul,map_mul,
      mul_left_comm,mul_assoc]
  exact ⟨⟨⟨c,hu⟩,hm⟩,he⟩

#print axioms Line.character

end Window
end BUFM.Periods.DivisionTower
end
