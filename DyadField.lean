import DyadUpper
import Mathlib.Algebra.Field.Subfield.Basic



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

structure BasisPair (ρ : Rep G k) where
  x : G
  y : G
  b : k
  ne : b ≠ 0
  first : ρ.a x = U 1
  second : ρ.a y = V b

def upper (ρ : Rep G k) (a : k) : Prop := ∃ g : G, ρ.a g = U a

namespace BasisPair
variable {ρ : Rep G k} (p : BasisPair ρ)

theorem zero : upper ρ 0 := ⟨1,(map_one _).trans unit_upper.symm⟩

theorem add {a b : k} (ha : upper ρ a) (hb : upper ρ b) :
    upper ρ (a+b) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  exact ⟨x*y,by rw [map_mul,hx,hy,upper_add]⟩

variable [Finite G]

theorem duality {a : k} (ha : upper ρ a) (h : a ≠ 0) :
    ∃ (z : k) (g : G), z ≠ 0 ∧ ρ.a g = J z ∧ z^2*p.b=a := by
  obtain ⟨x,hx⟩ := ha
  have e : x*x=1 := ρ.inj (by rw [map_mul,hx,upper_invol,map_one])
  have f : p.y*p.y=1 := ρ.inj (by rw [map_mul,p.second,lower_invol,map_one])
  obtain ⟨g,hg,hg'⟩ := ρ.swap e f (fun h' ↦ noncomm h p.ne (by
    rw [← hx,← p.second,← map_mul,← map_mul,h']))
  have e₁ : ρ.a g * U a = V p.b * ρ.a g := by
    rw [← hx,← p.second,← map_mul,← map_mul,mul_inv_eq_iff_eq_mul.mp hg]
  have e₂ : ρ.a g * V p.b = U a * ρ.a g := by
    rw [← hx,← p.second,← map_mul,← map_mul,mul_inv_eq_iff_eq_mul.mp hg']
  obtain ⟨z,hz,w,r⟩ := anti h p.ne (ρ.det g) e₁ e₂
  exact ⟨z,g,hz,w,r⟩

include p in
theorem torus {a : k} (ha : upper ρ a) (h : a ≠ 0) :
    ∃ (z : k) (g : G), z ≠ 0 ∧ ρ.a g = D z ∧ z^2=a := by
  obtain ⟨z,g,hz,w,r⟩ := p.duality ha h
  obtain ⟨u,f,hu,v,t⟩ := p.duality ⟨_,p.first⟩ one_ne_zero
  refine ⟨z/u,g*f,div_ne_zero hz hu,by rw [map_mul,w,v,anti_mul],?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero _ hu),← r,mul_assoc,mul_comm p.b,t,mul_one]

theorem diagonal_scale {a b : k} {g : G} (hg : ρ.a g = D a)
    (h : a ≠ 0) (hb : upper ρ b) : upper ρ (a^2*b) := by
  obtain ⟨x,hx⟩ := hb
  refine ⟨g*x*g⁻¹,?_⟩
  rw [map_mul,map_mul,hx,hg,diag_upper h,← hg,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

include p in
theorem mul {a b : k} (ha : upper ρ a) (hb : upper ρ b) : upper ρ (a*b) := by
  by_cases e : a = 0
  · rw [e,zero_mul];exact zero
  obtain ⟨u,g,hu,w,rfl⟩ := p.torus ha e
  exact diagonal_scale w hu hb

include p in
theorem inv {a : k} (ha : upper ρ a) : upper ρ a⁻¹ := by
  by_cases e : a = 0
  · rw [e,_root_.inv_zero];exact zero
  obtain ⟨u,g,hu,w,rfl⟩ := p.torus ha e
  have e : ρ.a g⁻¹ = D u⁻¹ := by
    rw [← one_mul (D _),← map_one ρ.a,← inv_mul_cancel g,map_mul,mul_assoc,w,
      diag_inv hu,mul_one]
  simpa only [inv_pow,mul_one] using diagonal_scale e (inv_ne_zero hu) ⟨_,p.first⟩

def field : Subfield k where
  carrier := {a | upper ρ a}
  one_mem' := ⟨p.x,p.first⟩
  zero_mem' := zero
  add_mem' := add
  neg_mem' := fun {a} h ↦ (CharTwo.neg_eq a).symm ▸ h
  mul_mem' := p.mul
  inv_mem' := fun x h ↦ p.inv h

theorem square_mem {z : k} {g : G} (h : z ≠ 0) (e : ρ.a g = D z) :
    z^2 ∈ p.field := by
  simpa only [mul_one] using diagonal_scale e h ⟨_,p.first⟩

end BasisPair

end BUFM.Dwork.Pencils.Dyad
end

