import DPeriodSimple
import CoreBatch10564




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

structure Window (K : Type u) (M : Type v) (A : Type w) (S : Type h) (D : Type z)
    [Field K] [Field M] [Field A] [CommRing S] [Field D]
    [Algebra K M] [Algebra K A] [Algebra K S] where
  φ : S →ₐ[K] S
  r : S →+* D
  s : A →+* D
  U : Subring D
  J : (M →ₐ[K] A) → S ⊗[K] M →+* D
  left : ∀ i x, J i (Ext.left K S M x)=r x
  right : ∀ i x, J i (Ext.right K S M x)=s (i x)
  base : ∀ c, r (algebraMap K S c)∈U
  closure : ∀ x, s x∈U
  t : Sˣ
  p₀ : Kˣ
  eigen : φ t.val=algebraMap K S p₀.val*t.val
  fundamental : RationalFixed φ r U

namespace Window
variable {P : Window K M A S D} {i : M →ₐ[K] A} {d x y : S ⊗[K] M} {m : Mˣ} {f : ℕ}
local notation "orb" => Ext.orbit P.φ
local notation "δ" => algebraMap K S

theorem scalar (P : Window K M A S D) (a : K) : P.r (δ a)∈P.U := P.base a

theorem at_field (P : Window K M A S D) (m : Mˣ) (i : E₁) : Clean P.U (P.J i (R₁ m.val)) := by
  rw [P.right]
  exact Clean.of_field _ P.closure ((map_ne_zero_iff _ i.injective).mpr m.ne_zero)

theorem patch_clean (P : Window K M A S D) (hd : IsIdempotentElem d) (m : Mˣ) (i : E₁) :
    Clean P.U (P.J i (patch d (R₁ m.val))) := by
  have he : P.J i d * (P.J i d - 1) = 0 := by
    rw [mul_sub,mul_one,←map_mul,show d*d=d from hd,sub_self]
  rw [patch_map]
  rcases mul_eq_zero.mp he with h|h
  · rw [h,patch,sub_zero,zero_mul,add_zero]; exact Clean.one _
  · rw [sub_eq_zero.mp h,patch,sub_self,zero_add,one_mul]
    exact P.at_field _ _

theorem orbit_bounded (P : Window K M A S D) (hd : IsIdempotentElem d)
    (h : Ext.op M P.φ x = patch d (R₁ m.val)*x)
    (hx : ∀ s, lead P.J i (P.r P.t.val) x s ∈ P.U) (n : ℕ) (s : E₁) :
    lead P.J i (P.r P.t.val) (Ext.orbit P.φ x n) s ∈ P.U := by
  induction n with
  | zero => rw [Ext.orbit_zero]; exact hx s
  | succ n ih =>
    have he : Ext.orbit P.φ x (n+1) =
        patch (Ext.orbit P.φ d n) (R₁ m.val) * Ext.orbit P.φ x n := by
      rw [Ext.orbit_add,Ext.orbit,Ext.orbit,pow_one,h,map_mul,patch_map,Ext.op_right]
      rfl
    have hg : IsIdempotentElem (Ext.orbit P.φ d n) := by
      change Ext.op M (P.φ^n) d * Ext.op M (P.φ^n) d = Ext.op M (P.φ^n) d
      rw [←map_mul,show d*d=d from hd]
    rw [he,lead_mul]
    exact P.U.mul_mem (P.patch_clean hg m s).integral ih

theorem orbit_simple (P : Window K M A S D) (hd : IsIdempotentElem d)
    (h : Ext.op M P.φ x = patch d (R₁ m.val)*x)
    (hx : Simple P.J i (P.r P.t.val) P.U x) (n : ℕ) :
    Simple P.J i (P.r P.t.val) P.U (Ext.orbit P.φ x n) := by
  induction n with
  | zero => rw [Ext.orbit_zero]; exact hx
  | succ n ih =>
    have he : Ext.orbit P.φ x (n+1) =
        patch (Ext.orbit P.φ d n) (R₁ m.val) * Ext.orbit P.φ x n := by
      rw [Ext.orbit_add,Ext.orbit,Ext.orbit,pow_one,h,map_mul,patch_map,Ext.op_right]
      rfl
    have hg : IsIdempotentElem (Ext.orbit P.φ d n) := by
      change Ext.op M (P.φ^n) d * Ext.op M (P.φ^n) d = Ext.op M (P.φ^n) d
      rw [←map_mul,show d*d=d from hd]
    intro s
    rw [he,lead_mul]
    exact (P.patch_clean hg m s).mul (ih s)

theorem enumerate (b : Basis ι K M) (A : Type w) [Field A] [Algebra K A] [IsAlgClosed A] :
    Nonempty (ι ≃ (M →ₐ[K] A)) := by
  exact ⟨Fintype.equivOfCardEq ((finrank_eq_card_basis b).symm.trans (AlgHom.card K M A).symm)⟩

theorem norm_read (P : Window K M A S D) (b : Basis ι K M) (e : ι ≃ (M →ₐ[K] A)) (x : Ring₁) :
    P.r (Algebra.norm S x) = ∏ j, P.J (e j) x :=
  read_norm b e P.r P.s P.J P.left P.right x

end Window
end BUFM.Periods.DivisionTower
end
