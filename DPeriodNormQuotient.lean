import DPeriodWindow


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

theorem eigen_pow (P : Window K M A S D) (n : ℕ) :
    (P.φ ^ n) P.t.val = δ (P.p₀.val^n) * P.t.val := by
  induction n with
  | zero => rw [pow_zero,pow_zero,map_one,one_mul,AlgHom.one_apply]
  | succ n ih =>
    rw [pow_succ',AlgHom.mul_apply,ih,map_mul,AlgHom.commutes,P.eigen,pow_succ,map_mul,mul_assoc]

def adjusted (P : Window K M A S D) (x : Ring₁) : S := Algebra.norm S x * (P.t⁻¹).val

theorem recover_norm (P : Window K M A S D) (x : Ring₁) :
    P.adjusted x * P.t.val = Algebra.norm S x := by
  rw [adjusted,mul_assoc,Units.inv_mul,mul_one]

theorem norm_ratio (P : Window K M A S D) (x : Ring₁) :
    P.r (P.adjusted x) = P.r (Algebra.norm S x) / P.r P.t.val := by
  apply (eq_div_iff (P.t.isUnit.map P.r).ne_zero).mpr
  rw [←map_mul,recover_norm]

theorem adjusted_orbit (P : Window K M A S D) (b : Basis ι K M) (x : Ring₁) (n : ℕ) :
    (P.φ ^ n) (P.adjusted x) * δ (P.p₀.val^n) =
      P.adjusted (Ext.orbit P.φ x n) := by
  apply P.t.isUnit.mul_right_cancel
  rw [mul_assoc,←eigen_pow,←map_mul,recover_norm,recover_norm,Ext.orbit,Ext.op_norm b]

theorem adjusted_bounded (P : Window K M A S D) (b : Basis ι K M)
    (hd : IsIdempotentElem d) (h : Ext.op M P.φ x = patch d (R₁ m.val)*x)
    (hx : ∀ s, lead P.J i (P.r P.t.val) x s ∈ P.U) :
    Bounded P.φ P.r P.U (P.adjusted x) := by
  obtain ⟨e⟩ := enumerate b A
  intro n
  have hu : P.r (P.adjusted (Ext.orbit P.φ x n)) ∈ P.U := by
    rw [norm_ratio,P.norm_read b e,←prod_lead P.J i]
    exact P.U.prod_mem fun j _ ↦ P.orbit_bounded hd h hx n (e j)
  have hk : Clean P.U (P.r (δ (P.p₀.val^n))) :=
    Clean.of_field (P.r.comp δ) P.base (pow_ne_zero _ P.p₀.ne_zero)
  rw [←P.adjusted_orbit b,map_mul] at hu
  have hh := P.U.mul_mem hu hk.inv
  rwa [mul_assoc,mul_inv_cancel₀ hk.nz,mul_one] at hh

theorem adjusted_eigen (P : Window K M A S D) (b : Basis ι K M)
    (h : Ext.orbit P.φ x f = R₁ m.val*x)
    (u : Kˣ) (hu : Algebra.norm K m.val = u.val * P.p₀.val^f) :
    (P.φ^f) (P.adjusted x) = δ u.val * P.adjusted x := by
  apply ((P.p₀.isUnit.pow f).map δ).mul_right_cancel
  rw [P.adjusted_orbit b,h,adjusted,adjusted,map_mul,Ext.change S b,hu,map_mul]
  ring

#print axioms adjusted_bounded

end Window
end BUFM.Periods.DivisionTower
end
