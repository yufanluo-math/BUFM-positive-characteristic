import DPeriodNormQuotient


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

/-- The determinant has exactly one simple zero. -/
theorem exact_order (P : Window K M A S D) (b : Basis ι K M)
    (hf : 0 < f) (hd : IsIdempotentElem d)
    (h : Ext.op M P.φ x = patch d (R₁ m.val)*x)
    (h' : Ext.orbit P.φ x f = R₁ m.val*x)
    (hn : Algebra.norm S x ≠ 0) (hx : ∀ s, lead P.J i (P.r P.t.val) x s ∈ P.U)
    (u : Kˣ) (hu : Algebra.norm K m.val = u.val * P.p₀.val^f)
    (v : S) (hv : (P.φ^f) v = δ (u⁻¹).val * v)
    (hv' : ∀ n : ℕ, Clean P.U (P.r ((P.φ^n) v))) :
    IsUnit x ∧ Simple P.J i (P.r P.t.val) P.U x := by
  have hn' : P.adjusted x≠0 := mul_ne_zero hn (P.t⁻¹).ne_zero
  have hv₀ : Clean P.U (P.r v) := hv' 0
  have hv₁ : v ≠ 0 := by
    intro he
    exact hv₀.nz (by rw [he,map_zero])
  have hf₀ : (P.φ^f) (v*P.adjusted x) = v*P.adjusted x := by
    rw [map_mul,hv,P.adjusted_eigen b h' u hu,mul_mul_mul_comm,←map_mul,Units.inv_mul,
      map_one,one_mul]
  have hb : Bounded P.φ P.r P.U (v*P.adjusted x) :=
    Bounded.mul (fun n ↦ (hv' n).integral) (P.adjusted_bounded b hd h hx)
  obtain ⟨h₁,h₂⟩ := periodic_clean P.fundamental P.base hf hf₀ hb (mul_ne_zero hv₁ hn')
  constructor
  · have h₃ := (isUnit_of_mul_isUnit_right h₁).mul P.t.isUnit
    rw [P.recover_norm] at h₃
    exact unit_of_norm (b.baseChange S) h₃
  · obtain ⟨e⟩ := enumerate b A
    apply sharp e hx
    have h₃ := hv₀.symm.mul h₂
    rwa [map_mul,←mul_assoc,inv_mul_cancel₀ hv₀.nz,one_mul,P.norm_ratio,P.norm_read b e] at h₃

#print axioms exact_order

end Window
end BUFM.Periods.DivisionTower
end
