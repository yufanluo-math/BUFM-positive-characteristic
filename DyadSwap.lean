import DyadOdd
import Mathlib.Algebra.Group.Conj



set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
variable {G : Type u} [Group G] {a b c g x y z : G}
open Matrix
variable {k : Type v} [Field k] [CharP k 2]
    {X Y Z : M₂ k}

theorem interchange_aux (h₁ : x*x=1) (h₂ : y*y=1) (r : ℕ) :
    x*(x*y)^r*x = ((x*y)^r)⁻¹ := by
  have e : x*(x*y)*x = (x*y)⁻¹ := by
    rw [_root_.mul_inv_rev,inv_eq_of_mul_eq_one_right h₁,inv_eq_of_mul_eq_one_right h₂,
      ← mul_assoc x x,h₁,one_mul]
  have p := conj_pow (i:=r) (a:=x) (b:=x*y)
  rw [inv_eq_of_mul_eq_one_right h₁,e,inv_pow] at p
  exact p.symm

theorem interchange (h₁ : x*x=1) (h₂ : y*y=1) (h : Odd (orderOf (x*y))) :
    ∃ g : G, g*x*g⁻¹=y ∧ g*y*g⁻¹=x := by
  obtain ⟨n,e⟩ := h
  have o := pow_orderOf_eq_one (x*y)
  rw [e,two_mul,pow_succ,pow_add] at o
  let g := (x*y)^n*x
  have hg : g*g = 1 := by
    unfold g
    rw [mul_assoc,← mul_assoc x,interchange_aux h₁ h₂,mul_inv_cancel]
  have hv : g⁻¹=g := inv_eq_of_mul_eq_one_right hg
  have he : g*x*g=y := by
    unfold g
    rw [mul_assoc _ x x,h₁,mul_one,← mul_assoc]
    exact (eq_inv_of_mul_eq_one_left (by rw [mul_assoc _ x y]; exact o)).trans
      (inv_eq_of_mul_eq_one_right h₂)
  refine ⟨g,by rw [hv,he],?_⟩
  calc
    g*y*g⁻¹ = g*(g*x*g)*g := by rw [he,hv]
    _ = x := by rw [← mul_assoc g (g*x) g,← mul_assoc g g x,hg,one_mul,mul_assoc,hg,mul_one]

namespace Rep
variable (ρ : Rep G k) [Finite G]

theorem odd_order (hx : ρ.tr x ≠ 0) : Odd (orderOf x) := by
  let y : cen x := ⟨x,mem_cen.mpr rfl⟩
  exact odd_dvd (ρ.odd_cen hx) (by simpa [y] using orderOf_dvd_natCard y)

include ρ in
theorem swap (hx : x*x=1) (hy : y*y=1) (e : x*y≠y*x) :
    ∃ g : G, g*x*g⁻¹=y ∧ g*y*g⁻¹=x := by
  apply interchange hx hy
  apply ρ.odd_order
  intro h
  apply e
  exact (inv_eq_of_mul_eq_one_right ((ρ.involution _).mpr h)).symm.trans
    (by rw [_root_.mul_inv_rev,inv_eq_of_mul_eq_one_right hx,inv_eq_of_mul_eq_one_right hy])

include ρ in
theorem invol_club (hx : x*x=1) (hy : y*y=1) (n : y ≠ 1) : y ∈ club x := by
  by_cases e : x*y=y*x
  · exact inside n (mem_cen.mpr e)
  obtain ⟨g,h,_⟩ := ρ.swap hx hy e
  exact ⟨n,g,by rw [← h,show g⁻¹*(g*x*g⁻¹)*g=x by group];exact mem_cen.mpr rfl⟩

theorem reg_out (hx : x*x=1) (hn : x ≠ 1) (he : ρ.tr y ≠ 0) : y ∉ club x := by
  rintro ⟨_,g,hg⟩
  have e : ρ.tr (g⁻¹*y*g) ≠ 0 := by simpa using (ρ.tr_conj y g⁻¹).trans_ne he
  apply ρ.cen_reg e hn (mem_cen.mpr (mem_cen.mp hg).symm)
  exact (ρ.involution x).mp hx

include ρ in
theorem residual (hx : x*x=1) (y : G) (hy : y ≠ 1) (out : y ∉ club x) :
    3 ≤ cn y ∧ nn y ≤ 2*cn y := by
  have e : ρ.tr y ≠ 0 := fun h ↦ out (ρ.invol_club hx ((ρ.involution _).mpr h) hy)
  refine ⟨ρ.large_cen e,?_⟩
  rcases ρ.norm_options e with h|h <;> omega

end Rep

end BUFM.Dwork.Pencils.Dyad
end

